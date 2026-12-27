import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (lf 12148088997) (lf 13758931077) (lf 16175177901)) (node (node (lf 11342520455) (lf 13087473688) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 7449862223) (lf 16712130791)) (node (node (lf 10182981044251920580612) (lf 117660629778496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 3557187603) (lf 1540278906820018198) (lf 141303956119745)) (node (lf 12684845197) (lf 106115557187765) (lf 14967070935) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 16175194319)) (node (node (lf 112711552868493) (lf 548899) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 53331750395921) (lf 16980599003)) (node (node (lf 14295670933) (lf 876611) (lf 14295670933) (lf 14295670933)) (lf 99517816152213) (lf 14967087323) (lf 3547567)) (node (lf 12819030159) (lf 9298023808194401697964) (lf 1153045214564942032) (lf 3178813))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 1695949) (lf 13577312605488242360368)) (node (node (lf 44533509398537) (lf 2031651) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605737) (lf 8855446076609906966672) (lf 1153060609606779068)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 106115288703145) (lf 12839492372788973043788) (lf 3293461)) (node (lf 1581217) (lf 1441187619047702576) (lf 61029942616103) (lf 3260743))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 14027432133) (lf 811091)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 1531274456545771588) (lf 17249050865)) (node (node (lf 828750302635278472) (lf 16644882534) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094124083) (lf 9298167940976811344076) (lf 3309861)) (node (lf 303139) (lf 811075) (lf 893035) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3342691) (lf 548883) (lf 548883)) (lf 11611185285) (lf 56630151012359) (lf 16980484301)) (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 16040730831) (lf 16577781975)) (node (node (lf 117108257235091) (lf 15772155968) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 118211661586583) (lf 3187075)) (node (lf 990895282853200020) (lf 139100906021045) (lf 1827031) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 13960265924) (lf 16040911023)) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 15101206735) (lf 16846119099)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 14967070875) (lf 3178761)) (node (lf 999903581619568782) (lf 1432179870104240174) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 101716705222823) (lf 1695939) (lf 141303419363505)) (node (node (lf 97316511015053) (lf 98967321215016) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446957) (lf 5704933395) (lf 17249034463)) (node (node (lf 18143619751945) (lf 131955757547606) (lf 18143619751945) (lf 18143619751945)) (lf 136901614280873) (lf 14832853205) (lf 3408153)) (node (lf 15100813465) (lf 106115557171377) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 22541129293831) (lf 123154966773776) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 15906480325) (lf 2056439)) (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 1531274456545656852) (lf 17249018081)) (node (node (lf 1269907) (lf 2031723) (lf 1269907) (lf 1269907)) (lf 12550824091) (lf 1576312652513886286) (lf 3326247)) (node (lf 1351843) (lf 1859779) (lf 1941739) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 3154452519) (lf 15503843527) (lf 9298240007368015970476)) (node (node (lf 10268844169) (lf 16644243480) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 13893165199) (lf 140754200477880)) (node (node (lf 10268876933) (lf 14227767363) (lf 10268876933) (lf 10268876933)) (lf 33538661720085) (lf 1108003719927611542) (lf 3260675)) (node (lf 10805797015) (lf 139101174472885) (lf 53332690051105) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 13960265864) (lf 62129856946257)) (node (node (lf 113809185431687) (lf 15033172003) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 15101206733) (lf 1711436586065690684)) (node (node (lf 5838659603) (lf 117661971955796) (lf 5838659603) (lf 5838659603)) (lf 846776247694688404) (lf 53332555817045) (lf 3326223)) (node (lf 35736342700049) (lf 12953575599) (lf 1892579) (lf 3473729))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (lf 828759099802173604) (lf 1679437) (lf 1153054011731837104)) (node (node (lf 6493974569610265067656) (lf 116559507521576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 14698586323) (lf 17248805055)) (node (node (lf 1261025489527685128) (lf 15033262176) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136902151184537) (lf 15101305045) (lf 3522841)) (node (lf 10805780625) (lf 9445602264933595545760) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 16644177936) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 15906480269) (lf 2056419)) (node (node (lf 29138736029715) (lf 12080472116) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 120960574963860) (lf 17248821441)) (node (node (lf 14698111123) (lf 16644964464) (lf 14698111123) (lf 14698111123)) (lf 68723839311931) (lf 15101321435) (lf 3457321)) (node (lf 1351717) (lf 14295867589) (lf 1941613) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 15503777927) (lf 13503516619794991923246)) (node (node (lf 9731940485) (lf 12080021539) (lf 9731940485) (lf 9731940485)) (lf 7449468967) (lf 1712209) (lf 8389615707)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 6376104027) (lf 3350935)) (node (lf 12819062935) (lf 12685058221) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (lf 57727112241161) (lf 647235) (lf 62129454063665)) (node (node (lf 13892706439) (lf 1925155) (lf 13892706439) (lf 13892706439)) (lf 26941189333009) (lf 132505178579089) (lf 141304224653501)) (node (node (lf 118207768879251) (lf 15772319828) (lf 118207768879251) (lf 118207768879251)) (lf 170428463464470) (lf 68725987057749) (lf 3391763)) (node (lf 1297071879269580816) (lf 1581121) (lf 15168209060) (lf 3178821))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 828759099802157192) (lf 6241755205) (lf 1153054011597390000)) (node (node (lf 7674638256168252833928) (lf 11275165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 14698569875) (lf 1153058959534047422)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764056) (lf 139103053717709) (lf 3211553)) (node (lf 15100813457) (lf 1597507) (lf 1108012517094375590) (lf 3375445))) (node (node (node (lf 92918464454791) (lf 92369177608216) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 6376005711) (lf 1859763)) (node (node (lf 46730922074117) (lf 138550545711156) (lf 46730922074117) (lf 46730922074117)) (lf 8855301943827497320592) (lf 1761367) (lf 141304224686273)) (node (lf 10805797013) (lf 68723839311917) (lf 15101321423) (lf 3195179)) (node (lf 99517413531813) (lf 14295801989) (lf 13429734148749316948012) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (lf 11342749829) (lf 14295801989) (lf 139104396091597)) (node (node (lf 84122371432581) (lf 116558433779736) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 6375989263) (lf 16712130775)) (node (node (lf 10182981059645083369476) (lf 123158187999296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 483379) (lf 1540282755446259734) (lf 141303419248833)) (node (lf 14832607387) (lf 12953559227) (lf 1827035) (lf 3408175))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 8486466157489704943750) (lf 16175194287)) (node (node (lf 11610988677) (lf 1597475) (lf 11610988677) (lf 11610988677)) (lf 11879702671) (lf 62128917192721) (lf 16980598971)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 14832853203) (lf 3358983)) (node (lf 855771900466610318) (lf 1564735) (lf 1013431976714698912) (lf 3309885))) (node (node (node (lf 1543577607) (lf 3277179) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 1679555) (lf 13577312604388730732592)) (node (node (lf 82209907429028706310520840) (lf 2031779) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941055115281) (lf 1728595) (lf 1139548160517701820)) (node (node (lf 14429642887) (lf 126458199326806) (lf 14429642887) (lf 14429642887)) (lf 106115288703129) (lf 123709890978005) (lf 3326229)) (node (lf 1843361) (lf 1441187619047702560) (lf 57731273252903) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417379) (lf 14832771277) (lf 811059)) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 1531274456545771540) (lf 17249050849)) (node (node (lf 828750302635262088) (lf 138553901154406) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819341499) (lf 1826911) (lf 3211559)) (node (lf 319523) (lf 1614019) (lf 909419) (lf 3539285)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148056197) (lf 56630687883271) (lf 16980484269)) (node (node (lf 10268778629) (lf 10201423896) (lf 10268778629) (lf 10268778629)) (lf 15906349229) (lf 14027448463) (lf 141303956299961)) (node (node (lf 12147925139) (lf 131954281152576) (lf 12147925139) (lf 12147925139)) (lf 12550824083) (lf 1108007568553951430) (lf 3195139)) (node (lf 990895282853200012) (lf 16980091067) (lf 1827023) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 783718705347707014) (lf 114362498449544) (lf 16040714415)) (node (node (lf 43431850270727) (lf 14228414548) (lf 43431850270727) (lf 43431850270727)) (lf 16040452263) (lf 16174948559) (lf 2072701)) (node (node (lf 1677910023) (lf 2031811) (lf 1677910023) (lf 1677910023)) (lf 846777897163571364) (lf 14698569883) (lf 3211529)) (node (lf 999903581619536014) (lf 12953575611) (lf 1153045214430625952) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 101716168335497) (lf 1794255) (lf 141303419347153)) (node (node (lf 114908697059469) (lf 105564391079976) (lf 114908697059469) (lf 114908697059469)) (lf 35737416572945) (lf 6107619411) (lf 17249001711)) (node (node (lf 10330320810210796666888) (lf 16644751446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614280857) (lf 16980353243) (lf 3424537)) (node (lf 12953329809) (lf 141300197728441) (lf 13208337187768711561254) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 126453501706256) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 13758931085) (lf 2023651)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 121510330785989) (lf 17249018049)) (node (node (lf 1532059) (lf 2031851) (lf 1532059) (lf 1532059)) (lf 9224227824150620029082) (lf 1576312102422495310) (lf 3375401)) (node (lf 1368227) (lf 1613893) (lf 1958123) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 13893165191) (lf 1957999)) (node (node (lf 11342585993) (lf 138548666662936) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 16040845519) (lf 16712122552)) (node (node (lf 12147957909) (lf 14228676692) (lf 12147957909) (lf 12147957909)) (lf 1387141674136125476) (lf 1108007568553853078) (lf 3293443)) (node (lf 14966595739) (lf 12953559213) (lf 53332689952801) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 13960249480) (lf 62129722695761)) (node (node (lf 11745239183) (lf 15033720928) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 16174948557) (lf 1711436586065559612)) (node (node (lf 5838659591) (lf 123159530176596) (lf 5838659591) (lf 5838659591)) (lf 846777897163456660) (lf 68725987057755) (lf 3408145)) (node (lf 53328528744465) (lf 1581247) (lf 15906414757) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 5436448837) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 117659019165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494582086001678942224) (lf 14295916691) (lf 1153058960071049438)) (node (node (lf 1261025489527668744) (lf 15772418144) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614182553) (lf 139103322218701) (lf 3162395)) (node (lf 12953329817) (lf 9445602264933595480224) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 138548129792016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094042157) (lf 8707854109071898083468) (lf 2056403)) (node (node (lf 46730922074131) (lf 15772057652) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 117112082825364) (lf 141304224751857)) (node (node (lf 12550627475) (lf 138554572243056) (lf 12550627475) (lf 12550627475)) (lf 68723570860085) (lf 123710025162959) (lf 3506473)) (node (lf 29140078370853) (lf 1679557) (lf 68727060930637) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 3154436103) (lf 127008023109831) (lf 16175194343)) (node (node (lf 112709673787525) (lf 12080930868) (lf 112709673787525) (lf 112709673787525)) (lf 4228243471) (lf 62128917192783) (lf 8389615675)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 6376087635) (lf 3416479)) (node (lf 14966546583) (lf 139100905971885) (lf 1585320401457348640) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 57727649128485) (lf 745551) (lf 13577312605488510992464)) (node (node (lf 13892968591) (lf 1925283) (lf 13892968591) (lf 13892968591)) (lf 62125695688745) (lf 16175079633) (lf 139104127525053)) (node (node (lf 10268893319) (lf 131955623329876) (lf 10268893319) (lf 10268893319)) (lf 170427658059798) (lf 68725987057741) (lf 3178773)) (node (lf 1297089471455625232) (lf 35738356260913) (lf 129757540286628) (lf 3293509))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 7315497029) (lf 1007715)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 8043744303020015894674) (lf 1153056760510791870)) (node (node (lf 720660063086346376) (lf 15435915366) (lf 720660063086346376) (lf 720660063086346376)) (lf 1116994424494424216) (lf 14832804045) (lf 3244321)) (node (lf 15101075617) (lf 565315) (lf 1108016365720617126) (lf 3391829))) (node (node (node (lf 9731907719) (lf 98966247473176) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 7449747535) (lf 1728691)) (node (node (lf 46732801155093) (lf 12885450816) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 52232641372183) (lf 141304224555201)) (node (lf 10403094669) (lf 68723570810925) (lf 15101321423) (lf 3244331)) (node (lf 95119098552453) (lf 1613957) (lf 13429788191944845393964) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (lf 99517413499013) (lf 1630279) (lf 139104396091565)) (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 14027448519) (lf 2023655)) (node (node (lf 10268876947) (lf 126456722931776) (lf 10268876947) (lf 10268876947)) (lf 417811) (lf 122609976631495) (lf 9482761497348356702400)) (node (lf 846764701211852940) (lf 139101174472891) (lf 14967038159) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 14027382981) (lf 132507191861423)) (node (node (lf 13758734477) (lf 1335363) (lf 13758734477) (lf 13758734477)) (lf 16040468655) (lf 12396644407632502292496) (lf 2056411)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 16846135515) (lf 3383707)) (node (lf 999887088542466190) (lf 4362592315) (lf 1153045214564941984) (lf 3211583))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 1794253) (lf 141303419363565)) (node (node (lf 82209907429036952849072140) (lf 16912449571) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695672361) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 963853893275631750) (lf 14362173526) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184565) (lf 15101305051) (lf 3277079)) (node (lf 10805780625) (lf 1441187619047604256) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 15906513101) (lf 679987)) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 1531270608053633044) (lf 17249050817)) (node (node (lf 155035032051730) (lf 16107044971) (lf 155035032051730) (lf 155035032051730)) (lf 12685107355) (lf 53332690034775) (lf 3227943)) (node (lf 417827) (lf 1630403) (lf 876643) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 15906480301)) (node (node (lf 11342520453) (lf 15771828248) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 14966972615) (lf 17181909238)) (node (node (lf 14295408787) (lf 16644571200) (lf 14295408787) (lf 14295408787)) (lf 837768498751226002) (lf 999917328870719638) (lf 3227907)) (node (lf 990895282450497676) (lf 106115557138605) (lf 1843297) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 1035923583015338118) (lf 114362498449544) (lf 8855513644349823500462)) (node (node (lf 1216014783430647814) (lf 14362001443) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226767) (lf 14027448465) (lf 68727732019261)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3326217)) (node (lf 999903581216882830) (lf 12953575611) (lf 1859683) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 101716168319113) (lf 1794243) (lf 141303419347121)) (node (node (lf 114908697059465) (lf 11274838056) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446953) (lf 5839151123) (lf 17248936159)) (node (node (lf 1261025489527685140) (lf 138552827412566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288604825) (lf 123709890928845) (lf 3473689)) (node (lf 15100813457) (lf 141300197695665) (lf 13208364209916567142438) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 15771762704) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430754) (lf 15906611405) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 117112149942421) (lf 17248952545)) (node (node (lf 1794203) (lf 16912449643) (lf 1794203) (lf 1794203)) (lf 1548349) (lf 123710025195735) (lf 3408169)) (node (lf 1466531) (lf 46734412128261) (lf 1925347) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 2751782919) (lf 15503909063) (lf 62129856897103)) (node (node (lf 11342651529) (lf 11274616867) (lf 11342651529) (lf 11342651529)) (lf 4228243495) (lf 16040714383) (lf 17181909176)) (node (node (lf 14295441557) (lf 14362001475) (lf 14295441557) (lf 14295441557)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 3318163)) (node (lf 12819112087) (lf 139101174472877) (lf 53332555735073) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 647245) (lf 62129722695729)) (node (node (lf 13892722831) (lf 15435874339) (lf 13892722831) (lf 13892722831)) (lf 1450033) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 10256777027746147745798) (lf 126458065109076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4228177943) (lf 68725718605909) (lf 3457297)) (node (lf 53330676293657) (lf 1564859) (lf 15839543492) (lf 3522881))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 828755251310133384) (lf 6241787981) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 123156577386536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 14698602707) (lf 1153058960071049406)) (node (node (lf 101715094462613) (lf 131956428636256) (lf 101715094462613) (lf 101715094462613)) (lf 864792845361676440) (lf 15101305037) (lf 3244315)) (node (lf 15100813465) (lf 9445602264933327044768) (lf 1108016365720846534) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 10200834072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 1695823) (lf 2056371)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320616) (lf 990909030104334484) (lf 141304224751841)) (node (node (lf 14698111123) (lf 16913465468) (lf 14698111123) (lf 14698111123)) (lf 35738221977645) (lf 15101321431) (lf 3522857)) (node (lf 29139809902597) (lf 13758931077) (lf 68727060930605) (lf 3293535)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 118211393151111) (lf 132507192058063)) (node (node (lf 11611021453) (lf 12885426211) (lf 11611021453) (lf 11611021453)) (lf 91277957943850287122137102) (lf 62127843434513) (lf 13946297033705294348346)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 101716973740197) (lf 8255168603) (lf 3449251)) (node (lf 12819062927) (lf 16980091061) (lf 1585320401457250336) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 745539) (lf 13577312605488510992432)) (node (node (lf 927837190414786694) (lf 16107044899) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 15101206673) (lf 1153060609606910172)) (node (node (lf 14429659287) (lf 16644735060) (lf 14429659287) (lf 14429659287)) (lf 170428463366166) (lf 68725718556749) (lf 3227925)) (node (lf 1319065) (lf 35738356260897) (lf 15839297700) (lf 3342661))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 7315628109) (lf 1007699)) (node (node (lf 82814444134824463330082835) (lf 131952670539816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607919) (lf 1744981) (lf 1126035162746568894)) (node (node (lf 828750302635278484) (lf 15772467302) (lf 828750302635278484) (lf 828750302635278484)) (lf 1116998273120665752) (lf 16980353237) (lf 3178789)) (node (lf 123708011454617) (lf 581699) (lf 62129454243881) (lf 3424597))) (node (node (node (lf 92919001325703) (lf 105563317338136) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 6375989319) (lf 1126035161941164210)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 434227) (lf 1540282755446358086) (lf 141303956250849)) (node (lf 12684845205) (lf 11658630518499585720364) (lf 1843423) (lf 3260715)) (node (lf 11611218085) (lf 14295867589) (lf 16980517101) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 12148121765) (lf 56630687948871) (lf 132507057627309)) (node (node (lf 9731907717) (lf 123155503644696) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 14966989007) (lf 2023639)) (node (node (lf 99516071190675) (lf 12885778496) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 122609976631447) (lf 3162371)) (node (lf 990879889287708812) (lf 12685107381) (lf 14967038159) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 127004935774343) (lf 13356277897) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 1597603) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 12396716465226540220432) (lf 2056379)) (node (node (lf 1677910035) (lf 16107724912) (lf 1677910035) (lf 1677910035)) (lf 101716973625493) (lf 14832853147) (lf 3457287)) (node (lf 999903581619568790) (lf 4362592303) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (lf 101716168335525) (lf 1925325) (lf 141303419363537)) (node (node (lf 82209907429036952849072136) (lf 16912769148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 6107603027) (lf 17249034479)) (node (node (lf 1253401) (lf 15772336214) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 139103053766869) (lf 3375385)) (node (lf 12953329817) (lf 1441187618913386528) (lf 13208364209916567371846) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 117657408552976) (lf 13745036271623) (lf 13745036271623)) (lf 1925293) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 13087703092) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 12544200348022960848916) (lf 17249018097)) (node (node (lf 155037179789339) (lf 16108052592) (lf 155037179789339) (lf 155037179789339)) (lf 12819325107) (lf 53332690001999) (lf 3309863)) (node (lf 811043) (lf 1728707) (lf 1007723) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 14430101703) (lf 139104127393965)) (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 16040714439) (lf 140754200477880)) (node (node (lf 117110136283283) (lf 138551351017536) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 1108007568553951382) (lf 3252619)) (node (lf 990895282853150860) (lf 12953559221) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 13289160840) (lf 1974385)) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (lf 16040583343) (lf 132505178595473) (lf 1711436586065690716)) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (lf 828761849185206420) (lf 1810525) (lf 3293455)) (node (lf 1318945) (lf 12953575599) (lf 13060772241828601151522) (lf 3440961))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 1153054011731837136)) (node (node (lf 114909770817673) (lf 13087604776) (lf 114909770817673) (lf 114909770817673)) (lf 62125695639569) (lf 14430150867) (lf 17248936127)) (node (node (lf 1261021641035644936) (lf 126458870415456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184553) (lf 139103322218709) (lf 3490073)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 13208364209366475784230) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 131951059927056) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14832738445) (lf 2023603)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 120960574963908) (lf 17248952513)) (node (node (lf 12550627475) (lf 16913358972) (lf 12550627475) (lf 12550627475)) (lf 35738222026805) (lf 15101321435) (lf 3424553)) (node (lf 1859747) (lf 1459208065340948484) (lf 2056427) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (lf 6912548903) (lf 14430036103) (lf 62129856897071)) (node (node (lf 6198790635083801870468) (lf 11275624488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154436111) (lf 8781650092566125265038) (lf 2056315)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 1794139) (lf 3326211)) (node (lf 10403111055) (lf 16980123837) (lf 1585320401457348688) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 745549) (lf 62129722499121)) (node (node (lf 11745222791) (lf 15436374118) (lf 11745222791) (lf 11745222791)) (lf 35737416622121) (lf 132506252353741) (lf 141304224653533)) (node (node (lf 10268893331) (lf 14227955796) (lf 10268893331) (lf 10268893331)) (lf 170428463464486) (lf 53332555767885) (lf 3358995)) (node (lf 53330676293649) (lf 1564847) (lf 15839543460) (lf 3547567))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 828759099802173576) (lf 7315529805) (lf 1153054011731607728)) (node (node (lf 7674638256168252850312) (lf 126455112319016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 14430134419) (lf 1153058960070918334)) (node (node (lf 101715094462601) (lf 16644833376) (lf 101715094462601) (lf 101715094462601)) (lf 1116998273120764072) (lf 16980386013) (lf 3293467)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 1108016365720846502) (lf 3244369))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 5436465223) (lf 1859795)) (node (node (lf 29138736029701) (lf 16644472884) (lf 29138736029701) (lf 29138736029701)) (lf 8855234388183685070992) (lf 120960574849172) (lf 141304224751809)) (node (lf 14698373275) (lf 68723839311925) (lf 15101321431) (lf 3162411)) (node (lf 10773096719422698307588) (lf 1745093) (lf 62129722466349) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 6912532487) (lf 127007486173319) (lf 132507192058031)) (node (node (lf 13758505101) (lf 12886237248) (lf 13758505101) (lf 13758505101)) (lf 11879702695) (lf 62128917192781) (lf 2072827)) (node (node (lf 14295408773) (lf 15436636262) (lf 14295408773) (lf 14295408773)) (lf 101716973740181) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 14966546575) (lf 16980091053) (lf 1585320401323032608) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 16174948497) (lf 1153060609606910140)) (node (node (lf 118207768879239) (lf 138552693194836) (lf 118207768879239) (lf 118207768879239)) (lf 1396149972701069334) (lf 12839492374438441861196) (lf 3277077)) (node (lf 1319057) (lf 35738356162593) (lf 1892455) (lf 3227975))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 6241755149) (lf 1007667)) (node (node (lf 10134659219) (lf 16644374568) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 51132995510293) (lf 17249050873)) (node (node (lf 828746454143238280) (lf 131956831289446) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228358203) (lf 16980353229) (lf 3227941)) (node (lf 1335331) (lf 680003) (lf 197919610052648) (lf 3473749))) (node (node (node (lf 10268778631) (lf 10201096216) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 7449731143) (lf 2040055)) (node (node (lf 10182836929063844724740) (lf 116561118134336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3959857203) (lf 1540282755446358038) (lf 141303956250817)) (node (lf 14832328853) (lf 11658900736126696767532) (lf 14967070935) (lf 3309867)) (node (lf 99517145063557) (lf 117111747289221) (lf 16175177933) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13f234ec5e70d39 0x2a4bbc4070ace 0x10fa4bcc1310266 0x167c2cd849f0aca) (w 0x25f62ae86c292f7 0x20f43ff497f86da 0x166c4c1c74b1303 0x261607d8539029a)) (q (w 0x47410283990665 0x4740ff8332930f 0x262626284fe83ff 0x262e14182850309) (w 0x2636357865d09c1 0xeb61d683b104d9 0xec603f808b0039 0x1d1c39287e50a05))) (q (q (w 0x29a4c8c151131f 0x3ec18a40a788d6 0x1614285499385fa 0x1f924cbc687132b) (w 0x214c3cb499990a6 0xce44cec7471337 0x3ec4cfc2fd029a 0x268e42488469343)) (q (w 0x269e35789a58ffa 0x1bc00549a98b36 0xac405e49ab80d6 0x11bc290844e935b) (w 0x5324d7c1850312 0x19cc36949b1825e 0x17f435e49b38cda 0x26de4cc8746936b)))) (q (q (q (w 0x724dcc66509fd 0x13bc278803b021a 0x26f633984f09377 0x1af24dfc2fd0671) (w 0x131427149c18d3e 0x2716343850e9387 0x42c0c249c7827a 0x4ec00e49c982d2)) (q (w 0x19b428949cb826e 0x2736207850d8a1a 0x20a24e7c3f909e5 0x18ec35789d19346) (w 0x24341a988ca93a7 0x270636f89c093ab 0x5824ebc3490d25 0x71c0b049d98392))) (q (q (w 0x1a7c37286c093b7 0x277e08d84f093bb 0x1f624f0c3530d29 0x24324f1c7e510a6) (w 0x1eb24f2c957039e 0xd444ea49e79092 0x1bac36f890e93d3 0x27b642087c893d7)) (q (w 0x27544f4834d11bd 0x27a634f86c093ab 0x1fea1c8c39113b9 0x20d433349ef90a6) (w 0xd2c46f48358e4a 0xedc13649f1868e 0x27d636f868c93e7 0x1b5a4fbc8410ef1))))) (q (q (q (q (w 0x24324fcc5890766 0x27ee4f589750dca 0x27f6408882f0fd1 0x1f6a4ffc99b0f15) (w 0x280e3fe8a019092 0x1f92502c5fd0b69 0x281e27e89ef93de 0x200a504c4150bb1)) (q (w 0x28363d98a0b900a 0x279c3c64a0f8b3a 0x1c6c3c683169423 0x21f41a788909427) (w 0x1f7250ac9d510f2 0x213c3594a17907a 0x23241a988f69433 0x1a7c35f4a1b93e2))) (q (q (w 0x162420b8512943b 0x105c28645138d0e 0x28861a48694943f 0x582511c8530f55) (w 0x266c3d54a25837a 0x28a60de81a2944f 0x9b2515c66f0659 0xa5c19b4a2d85c2)) (q (w 0xfc427b42978536 0x28c60de81a4945f 0xc5a519c4bb0b55 0x17f43624a3585fa) (w 0x28e651383c4946f 0x10fc3bf87f70f9d 0x188c1364a3b84be 0x1a0c3484a3d8bd6)))) (q (q (q (w 0x2906184832c947f 0xf52521c4170039 0x1e02522c1c70766 0x1a4a3c0c25f0e32) (w 0x133c2784a478d06 0x292e1ce86c09493 0x56a4e3c589138d 0x15742784a4d837a)) (q (w 0x15242ad844e949f 0x10bc230843094a3 0x2956424878c94a7 0x24ae461892b0039) (w 0x295e2af86030d89 0x1f8452cc8050f25 0x139452ec31714b7 0x167a530c2fd14bf))) (q (q (w 0x105c2884a639406 0x156c08684f694cb 0x28441e34a6787e2 0x29ae53184e894d3) (w 0x1a3a536c8050fc1 0x290a537c67f0dbe 0x74c4814a4387ca 0x7ac12a4a7183aa)) (q (w 0x15dc2864a7383d2 0x202e429880a94eb 0x97a53bc6a10a59 0x19fc3484a798efe) (w 0x7242be85a88d23 0x23541a9895694f7 0x29fe29385a494fb 0x113a540c5571495)))))) (q (q (q (q (q (w 0x16ac246852108ce 0x5c42964a838b52 0x245c4e5417189b2 0x272a542c13d115e) (w 0xf5a543c9131156 0xf0a544c1d3072e 0x29444dd4a8b944e 0xfc408f84f69377)) (q (w 0x134c227801d0ab6 0x28ba528c9bb09a2 0x13442278a2f8ab6 0x2a3e08a89bb151b) (w 0xfc4219846309ed 0x1344269844f0762 0x2a4e1fb84f29523 0x72548c3e51522))) (q (q (w 0xf9454881190212 0x2a5650883149523 0x2a1454bc09102b5 0x2a660d781b710ce) (w 0xf1c16686e71291 0x2a762f885b69537 0x6bc1e34a9f83e2 0x2a8e03284329543)) (q (w 0x1b72552c1c50355 0x2a9e2c489c70ce6 0x23a2554c4650b69 0xf3a555c8830696) (w 0x72556c2a7053e 0x23fa557c111020a 0x279c4234ab18dd6 0x1e34424876c93cf)))) (q (q (q (w 0x2ad608881629567 0x56c432817b01a1 0x1940d781b70346 0xcec11e83c7024a) (w 0x1c6c3cb876d0f5a 0xc4c3c5878d0e4a 0x11a4308417b85fa 0x7ac2088a90956f)) (q (w 0x20fc3bb4a9180c2 0x2ae6080825f0e76 0x16e255dca95078d 0x1aa433e4abd87ee) (w 0x1acc3908850957f 0x26ec0908a8c9583 0x104452849bb83d6 0x223403081eb07ca))) (q (q (w 0x2b0e0f8823e951b 0x1b4a562c1f10b6d 0x20ec3864ac78d3e 0x2b2e005877b1593) (w 0x17c4566c3eb0b69 0x16e41438610959f 0xa1c12c4ad18b6a 0x632569c6110502)) (q (w 0xe6c1364ad582de 0x2b6641e876e95af 0xe2456b4adb9056 0x2c56487ca8713) (w 0x269c2cb4ac9887e 0x2b5e4d286b2934f 0x2b7639287970675 0xc4a56fc40315a1))))) (q (q (q (q (w 0x17c42da4ae185fa 0x138456786ae95c7 0x2b9e14085b695cb 0x14b2574c16d0a59) (w 0x16d2575c16d0a96 0x18242db4aed8c12 0x2bc617e833695df 0x2bce1c5839f04d9)) (q (w 0x2ada38bc7190e2d 0x9642dc82810c9a 0x1c661a482010b6e 0x7255bc6a50cf9) (w 0x282c2cb4af58216 0x2b3656684e095ef 0x1faa57cc7fd0b35 0x2bf63ce8afb900a))) (q (q (w 0x197c1de833709fa 0xfac57186af0d6a 0x1fec42284e10b36 0x14e426284050fb2) (w 0x1c943f284fc95ff 0x21f42628aff95fe 0xfba580c4050dd6 0x1f1c581c7090f72)) (q (w 0x11445684b05887e 0x1c3438787cb087e 0xfac015850112f2 0x1f943ee84e109c6) (w 0x211442587250e3a 0x21d444685d1080a 0x14e4262887f1116 0x159c54688831126)))) (q (q (q (w 0x25e620a88850aca 0x7e44c38af50665 0xed4115826d0692 0xddc36e887b054e) (w 0x1abc35a869706da 0xd520fcc88d03d6 0x1364352867d063a 0x1a4c00e844f048e)) (q (w 0x2a74571803d07e6 0x14e4580897903f2 0x83c0f583e51126 0x104444685d100c2) (w 0x1bac43e86810ba6 0x2a344418415110a 0x25e60858a4083f3 0x7e2520c1ff003a))) (q (q (w 0x224a0fcc6e70dbe 0x174410786df15fe 0x21f426281f90ac6 0x220c20a88850dd6) (w 0x19f20fcc405151a 0x2b8c3574a8d8d42 0x2bd6340868c953b 0xfac2dc41f983f2)) (q (w 0x2c064d2859e95ff 0xf0a583c8450d65 0x166a584c59b141a 0x212c3574a07940e) (w 0x2c2e27187dd0e3a 0xf0a586c4c509f9 0x2c3e18a8a119422 0x193a56bcad70b35))))))) (q (q (q (q (q (q (w 0x8aa588c6570502 0x9b2124c29f0492 0x279c3584b138d4e 0xcea58ac377078e) (w 0xbf42818b1795fa 0x17d43584b19825e 0x1e3456283129637 0xf1c2f887ad0e36)) (q (w 0x1d4258ac377162a 0xe4c1d647518e42 0x2c760e083d707aa 0x1a3a58fc4a30b39) (w 0x12642cf4b218d02 0x2c9650b884a9647 0x17c41f586af09d2 0x138a593c5b70b72))) (q (q (w 0x212c3f086b30cba 0x1e3c3c9871d0e3e 0x1c3c386800a8f1f 0x1c743ee84e29653) (w 0x1acc18a884b0cca 0x2b3c2744b2b8f1e 0x7c42de4acf8d5e 0x16d2597c5f1165b)) (q (w 0x19942714b3188da 0x2cce3c687db062e 0x1aca59ac16b034d 0x197c19d4b3786da) (w 0x2cee03881509673 0x83259ec1250679 0xddc5954b3f807a 0x116c3574b4181f6)))) (q (q (q (w 0x1c2440c85f89687 0x13a240cc43f0f8e 0x26043b74b4581de 0x1dd24c0c59f0edf) (w 0x1c843cf47758e42 0x7fc184801c8f3f 0x8941364b47865a 0x2d2e0b5818a9693)) (q (w 0x1e5251ac0fb1469 0x2b2c12f47958e42 0x2d362f886ae9597 0x2bfa599c0fb1665) (w 0x1f6c59984e903e2 0x1e3c18a4aff81f6 0xddc07d8b338cbe 0x232c4648b419682))) (q (q (w 0x741b68ad4969f 0x11b423886b504da 0x2b442f882870406 0x2b5635585b50b72) (w 0x1aba5a8c77b04bd 0x1f6442284e30cba 0x197c3328b0a96a7 0x1f2e3e5843e96ab)) (q (w 0x9b25abc38f1481 0xe1c1364b598702 0xd245a383878732 0x2d6e4848386968f) (w 0x1aca5aec9e70d69 0x211c2708b5f8cba 0x20b25b0c71b0fb6 0x2d8e400882d905e))))) (q (q (q (q (w 0x1b725b2c59f0c86 0x1b9c4b94b678ac6 0x160c5744b698dbe 0x21243a44b6b8d4a) (w 0x1c844194b6d8f1a 0xc5a390c7b50c86 0xd3c3474b6f81f6 0x3a6074830c96e3)) (q (w 0xf12186c60b0d85 0x182c2db4b738f5e 0x2bfe4248afe96eb 0x267619e899d02a1) (w 0x2a5bbca010e91 0x6b2384c7090e0e 0xd245204b7982da 0x2dee0b481a69483))) (q (q (w 0x8aa5bec345121d 0x243c1c78b57155a 0x2ab60f581af036a 0xf1c47082cd16d1) (w 0xe3c1c3890f044a 0x534077832d06da 0x7ac340868f155a 0x12d45684b5792de)) (q (w 0x6fc06b84bf084a 0x1c4154829f10e6 0x2d5c1a488e10456 0x1eac3ce833b05f6) (w 0x1fac392871f0e8e 0xf9409785010fca 0x18410781eb080a 0x194262896f0ba2)))) (q (q (q (w 0x6d45be8aac96af 0x1f94392874702a2 0xf945ab812f0a02 0x13140fc8061080a) (w 0x1e2a556c415129a 0x20bc3b84b579332 0x1c1a5bec74d0ee3 0x1402383c00b1606)) (q (w 0x131409789b1136e 0x164457f87e69607 0x4bc58c8b030a02 0x13142e8820f080a) (w 0x23e407d8415129a 0x1402556c1f9155a 0x4bc17e8aff962e 0x2c4e2f78b129633))) (q (q (w 0x1acc2cd869716cd 0x1c6c38f88471006 0x2d9e1e387ad0f66 0x2dfe2628539140d) (w 0x2b963ed884715c9 0x2e062718b770299 0xcec1f5865f1539 0x1f64422879d09c2)) (q (w 0x1f943f587250e3e 0x83c262812f0a02 0x1c7e20285390ba2 0x2a760f081e516dd) (w 0x2e0e35285830db9 0x14e45a086eb1201 0x7e420a8af50e3e 0x2e1e34089d6970b)))))) (q (q (q (q (q (w 0x2ab438f8b8511d6 0x26aa5c4c1f9082a 0x2e2e0a68153024e 0x1c6c3ed8847159d) (w 0x1c3c3868b8b0e92 0xde41b8825f0ef6 0x1b9c4a482cd16ce 0x251445689150a72)) (q (w 0x2be2567c901036a 0x1f6c36e871b0ac6 0x2b3c32e869709c6 0x2b3e29c8901036a) (w 0x2b3c57cc3450d25 0x8ac469828f054e 0x1840f586811712 0x2e1447585d10ba6))) (q (q (w 0x10545568af50e3e 0x2d1c1154acf83f2 0xfac2704b4783d6 0x17c432e8acc96cf) (w 0x211c3ed86b50d66 0x2b8c2638b66959b 0x251448a8457087e 0x2b8c59c86ae95c7)) (q (w 0x13c2cd859f0906 0x1c7439187970ffe 0x5443a3874b0e4a 0x1f3c4d5800b0256) (w 0x1dfc38787150e1a 0xde41b8825f0ef6 0x14e43ed8847159a 0x6d44a288ad122a)))) (q (q (q (w 0x1c7609581508907 0x1c3c38689ab0016 0xde41b8825f0ef6 0x1c6c3a487ad1536) (w 0xd1448081b50906 0xa3c11288d30d26 0x3bc07980f9168e 0x251c5c288eb159e)) (q (w 0x1c7c48a88ad128a 0x83c340840507ca 0x10540fc85d100c2 0xf3a241caad15ea) (w 0x5b4227470d8396 0x1c7e41e874a8e1f 0x1d2e0a687238f5e 0x1b52241c6df0905))) (q (q (w 0x7ac124477b8d3e 0x1a04241868c8493 0x26ae51187e48907 0x24c2511c2fd0675) (w 0x1b7c57a4a9b882a 0x2b3e1f985b4955b 0x26ea571c4990865 0x26ee03083e50822)) (q (w 0x2ce628086650675 0x14025a3c4030b71 0x1f9459c4b678cca 0x9ac4dd4b398f2e) (w 0x1c8e3918150970b 0x2e141154b89878e 0x2e1603081eb170e 0x1ed25c5c12f1671))))) (q (q (q (q (w 0x11e44bd4ac19582 0x1c943fd859f0b36 0x29024bdc12f1672 0x29060f58225070e) (w 0xf1c1bc837104bd 0x1c9438a87ab0efe 0x4bc4bd8b390f9e 0x101416684151262)) (q (w 0x6d449b89111152 0x1c54373893a8e2b 0x120c49f8af5041e 0x1c3a38ac1f9155a) (w 0x6fc0c78189013e 0x1b9c57a470f90ca 0x3bc1b6870e8eff 0x5440a683c700e2))) (q (q (w 0x2ce439287470f56 0x10542088931025e 0x14bc3bf893b059a 0x2344115828f0e2a) (w 0x10141f281b51482 0x7e4030820f03d6 0x1c3e2418b851272 0x2e143878af911fd)) (q (w 0xc4a387c4830d02 0x1e2c42286b1153e 0x2ce4558872506ee 0xbf458c812f0cba) (w 0x1c9626c8ab68e2b 0x1c524bdc6810d25 0x7e42e8820f080a 0x24fc57a870f11d2)))) (q (q (q (w 0x1fca0fccaad0906 0x2a6a387c25f13ee 0x6220fcc48303f2 0xf94528448382d2) (w 0x1aca38ac06103d6 0x211c4fbc3150cbe 0x1ff438dc71b0f1a 0x20fc3a9478d8b3e)) (q (w 0x1a4c12385b68ea7 0x1c5413585e90456 0x174403081eb0d02 0xc520fcc1f90822) (w 0xcea123c74f14b2 0x27bc2ce4847824a 0x100c27b4a518a06 0x2a6e1fb843294b3))) (q (q (w 0x6aa54fc3f709dd 0xed436e4ab7824a 0x213c3c989f6970b 0x2e36506859e93ef) (w 0x7e41a586df11f1 0x1a0434686810d26 0x2e4604180d2971f 0x1e5e3cb88530ed5)) (q (w 0x56c1d881690345 0x24fc2628aff024a 0x10141078411151e 0xf940308aaf12de) (w 0x8ac15482a703d6 0x1840f5869306a6 0x2e3c34081f905fa 0x6f45568415129a)))))))) (q (q (q (q (q (q (q (w 0x6f40ae4a8f83f2 0x28465088312971f 0x1a4a5c9c1bd0355 0x133c2874b9586a6) (w 0x2e660928afe972f 0x3a428286c90cf9 0x9a409e81a30356 0x1f8440289f68a0b)) (q (w 0x1ad431b83c68d93 0x10fc4f687f28c6f 0x138426387e18ad6 0x10cc41e83eb0fba) (w 0x219c31b80911096 0x126423c849f0946 0x245429c859b0b3e 0xaa40684637928a))) (q (q (w 0x58c1a982490456 0x7ac54c80910132 0x1f760db8867035e 0x1f724f6c0991721) (w 0x1eb43fe8637155e 0x24041bb8acd1092 0x1841f281eb1292 0xd941d046378a72)) (q (w 0x1f760c3827f06cb 0x7254cc6a71709 0x6940ac81690112 0xd4c17e8aff024a) (w 0x101410782a70456 0x7ac1f28061155e 0xaa455b8b38959b 0xd4c422822b10a6)))) (q (q (q (w 0x1b7434b86930d66 0x2b3255bc1eb041e 0x101455b82a7017a 0x2f255bc37700c2) (w 0x2540b14acd8552 0xec25c8c353170b 0x4944d7815b02d2 0x9841348aff0742)) (q (w 0x2adc5c8822b05fa 0x83c4368aaf0822 0xf94202868103d6 0x1aac0fc85d300c2) (w 0x6dc0d7830f151e 0x12d45c1844e8763 0xa7c15482a701ae 0x8aa436c09104d6))) (q (q (w 0x7ac55789af9722 0x26ba5cdc06107ca 0x1b2427149af83d6 0x104443689af01de) (w 0x174c03083e50d02 0x1b26547853903f2 0x272c4d7c1690349 0x121424889ed003a)) (q (w 0x1b241d849cb891a 0x1bac31b84c50a72 0xddc2e881f90dce 0x272a1d8c1af151e) (w 0x21b45cd49cb87ca 0x71426286c8973b 0x1b9c375863703f2 0x2a3c1bb85d103f2))))) (q (q (q (q (w 0x20143d983c68d93 0xf1a5cfc59f1006 0xe8c5784ba18596 0x6f455b4ba38dba) (w 0x14e4401859b0ac6 0x158c5d14ab7898a 0x213c3598697140e 0x104455b88050f3a)) (q (w 0x83c1bb83b10d92 0x131429c85d3080a 0x2a3c37386eb0c6e 0xec634085d103f2) (w 0x1f6c27083eb15a9 0x20144248aaf109e 0x14e42cf88030ffa 0x2e6a364c909098a))) (q (q (w 0x1b24251885f038a 0xf940f582a70456 0x2a3c0fc85d100c2 0x92406c46c99216) (w 0x113c349843308d6 0x217c0e284110122 0x1ff42cf84990946 0x1a5c3528ae51092)) (q (w 0xf9434086c90dba 0x7e42e985d100c2 0x24242628a8f0a72 0x1a045ce46c99216) (w 0x10440fc85d307ca 0xbf45cc81aa8fb7 0x1f6c5668b9b054e 0x184202820f0822)))) (q (q (q (w 0x1b240d784c503f2 0x200e57e85008d93 0x1b2431b433f867e 0xec42e881f9151e) (w 0x2c32364c6e70dd6 0x165c3fd88530fca 0x6bc3ed885f0946 0x242c364856316fe)) (q (w 0x101429c86370762 0x1b9c54781f90ba2 0x2a4447f43b18dd6 0xec437581f91212) (w 0x6dc4e588648c6f 0xfcc22746c9835e 0x1b240f887db8b72 0x23441668b1502f6))) (q (q (w 0xddc1f2820f1276 0x8ac153826b05fa 0x2c1a364c06103d6 0x2ce427888530a5e) (w 0x1b245c9812502aa 0x1b7433986970d4a 0x92411582a9054e 0x1a040f5820f06a6)) (q (w 0x174c2e88061080a 0xddc1d886e703f2 0x1a043498637151e 0x24c44a38a908d93) (w 0x1b261d881f90d92 0x5ec0f885830fb5 0x2a4449d88d1059a 0x924115826b0552)))))) (q (q (q (q (q (w 0x17440f5820f06a6 0x18dc1bb83b10dce 0x1b2424686d1151e 0x1a4c0fc806107ca) (w 0xa9c553417b8d02 0x7ac34983530456 0x174c340817b00c2 0xd2c349417b83f2)) (q (w 0xa9c0de85048493 0x7ac1a9822b0552 0x1a04124869300c2 0x2a42135c1f90ba2) (w 0x1a5c57243b191e6 0x1ff42b188490dba 0x128c0db859f16fe 0x2172282c4c50a72))) (q (q (w 0x10440de850510da 0x1b9c47a83b111d2 0x23ac11588e3054e 0x7ac1a5835306a2) (w 0x1841f284050d02 0x2a3c0fc85d30ba2 0x1a04349826b02f6 0x7e61c68b5882f7)) (q (w 0x5ee340817b0d19 0xcf2135c9ff0629 0x8f21c6c3c5144e 0x15dc2d143b19546) (w 0x1a041aa86928a0b 0x2cfc2db45d3861e 0x90a31bc61115a2 0x22c21946c995b6)))) (q (q (q (w 0x16d410684650fb7 0x7ac31b83f30b72 0x984124822f12a6 0x18434081eb0456) (w 0x1b9c11786df0ba2 0x18de57a86e902f6 0x254c07d87151265 0x1d2c1e3471582f6)) (q (w 0x1bac31b85d28fcb 0xec2436c22f15ea 0x16e42da81f108ca 0x1c9400e43b195a2) (w 0xec41f983fb089e 0x1dac2628aff05f6 0x2e2c4dd88531266 0x1a040f58941025e))) (q (q (w 0x174403083e5080a 0x18dc44382cd12a6 0x1b7c37589030822 0x23b410786e712aa) (w 0x5ec57a86e910da 0x9ac19d43b1882a 0x83c1bb82fd0e2a 0x1bac48186df12b2)) (q (w 0x9ae57a86e902f6 0x4bc1358a4111d9 0x23544a9806107ca 0x2bd4374817b0762) (w 0x221c53e869284d7 0x5ec340841104d6 0x25041d88af50dd2 0x9ae0bd8af50dd2))))) (q (q (q (q (w 0x9aa1d8c5890a1d 0x2c94359426b882a 0x195c23286508ba3 0x140433085c68c6f) (w 0x17462e884e28e2b 0x1762392c0b301ad 0x63a436c6810b62 0x15b428549bb813a)) (q (w 0x278c27149cb89aa 0xe4c13649e39312 0x15f436b49ff8706 0x17344fe8500944f) (w 0x29f633085ca9483 0x203c31e883d1055 0xc4197480f8b92 0x172a415c11702c6))) (q (q (w 0x1fac33188051026 0x16aa19fc501067e 0xeb22a9c5530962 0x1fae1e883d705d2) (w 0x1692408c82f1021 0x2ad241ec56d0a8a 0xbc0ae4a8f8116 0x44c1994a9182c2)) (q (w 0x29f653e85009547 0xcca553c16b06d5 0x16ea557c02f0062 0x17f435f4ab78be2) (w 0x24d4262894295ab 0x2b9637d8a8095b7 0x190a57ec0550bb1 0x1b524e8c6af13a2)))) (q (q (q (w 0x19e41954b078ce2 0x2c9634285d8962b 0x2a59cc679065d 0x2cc0d547178e2e) (w 0x2d6605780d6967f 0x2dfe1d186130da9 0x1b725c5c4190861 0xb2c4374b998c26)) (q (w 0x1edc3da486f859a 0x1ede01a818e8f6b 0x125a5cdc27d05e9 0x2c4c36a4b9d816a) (w 0x21cc16789729747 0x2e9e25d8430974b 0x9b2567c5ff159d 0x10ca5d4c395070a))) (q (q (w 0x16c42ea4bab890a 0x278e26289e2975b 0x242a5d7c03309e5 0x2c4a5d8c85f059e) (w 0x2ece36d86d70c46 0x1a5c19c83a30dad 0x17cc5824bb58cbe 0x27ce4f98bb2976f)) (q (w 0x1b5a5dcc6710b75 0x2eee589826d076a 0x1b6636c86690db5 0x29a36dc4951359) (w 0x16456640a7806e 0x108e1f28422935b 0x136a316c5eb0c59 0x7ac11544db87ce))))))) (q (q (q (q (q (q (w 0x8b60f5822c8457 0x832308c5e90c21 0x1a0c346420d83d2 0x3a61b480e8959b) (w 0x17e21b4c5e10bf5 0x78c11045f98bc2 0xfbe1ed83ee8443 0x1862206c3dd0819)) (q (w 0x17942d745fb8bc6 0x7de0f081f68b5f 0x2d6a289c1430a25 0x7444f64619913e) (w 0x2a0e1f18a8293db 0x2eda569c5e915a5 0x1c4c0054b5b8bc2 0x1c2e385800a8e27))) (q (q (w 0x13a005c7110015 0x1cdc06e404f8e4e 0x37639c80dc8e23 0x97a393c77704bd) (w 0x1df412f47378ef2 0xa763c1829c84bf 0x10fa39cc7c7087d 0x1f3421f47778f92)) (q (w 0x1df63e7843e8ef3 0x147a21fc7d1087d 0x20242d7451f8fde 0x1e0e41b86668b5f) (w 0x1a72333c8390ccd 0x214c388469d9086 0x147e429851e8e23 0x1e0a06ec84901b9)))) (q (q (q (w 0x20bc39a47839092 0x13e417804e8e6b 0x1c9a3a7c8050e9d 0x20fc39c4727907e) (w 0x1c2e420870a8e73 0x1dda39bc8410e6d 0x20ec39e47779082 0x1d7e41d875e8e7b)) (q (w 0x1efa3b2c83b0ec9 0x20843e047bf9076 0x2e410800a8f83 0x1de212fc82104bd) (w 0x1fdc39747799042 0x1d063fb87408e5f 0x1eea3abc7f70ead 0x1fdc3e147bb8fee))) (q (q (w 0x1f1e3fb87f48f87 0x1df2389c7f70e25 0x1ea4398477d8fee 0x1da63d487688e63) (w 0x1d0a396c7a90e59 0x112400e47438f52 0xf9e1f3801c8893 0x721f1c3e30039)) (q (w 0xf6400e47a99146 0xf961f2801c87b3 0x721f4c3e90039 0x113400e44438886) (w 0x1f26467801c889b 0x723e6c9130039 0x24bc00e47cf91fa 0x1fbe493801c8fa3))))) (q (q (q (q (w 0x723fac9170039 0x220400e47f7923e 0x202648d801c900b 0x72410c8e70039) (w 0x6c227401d90c6 0x20be453844e8037 0x113a008c011089d 0x22ec4174017802e)) (q (w 0x3a60f680e8889f 0xf623d4c1df0f51 0x7bc1f443d9914a 0x16be0f385ae87d3) (w 0x1f323e4c8970f91 0x227c3e747cd9156 0x1f4646387d08f9f 0x1fd23f7c8bf0fdd))) (q (q (w 0x22dc3fb47f5915e 0x201643b88048fef 0x2082404c8b31011 0x216400e48219136) (w 0x20be1ed8b5a803b 0x14bc33b8ab70d69 0x2b2a41bc4f709e6 0xc540fa830105fe)) (q (w 0x6c49548398636 0x20ee4b58011002e 0x1eb241fc3fb0865 0x1e7c19c48418e36) (w 0x804184832e9087 0x277c26983e29093 0x29a4189485389ee 0x218e25a80d890b3)))) (q (q (q (w 0x2b22440c0390655 0x13a2264c4c9098e 0x2ccc595489f96ee 0x84c10c8aca9147) (w 0x229e34f86d68433 0x22ae17382db04d9 0x10fa45bc1271651 0x2a9a45dc49b093e)) (q (w 0x22ac35188cf860e 0xcd412148e787a6 0xc0c56548fd82a2 0x245e16683c69227) (w 0x246e2f085e30c79 0x247e0f181e1047d 0x1a842c084d515d5 0x135c0a080ec924f))) (q (q (w 0x42c0b4830901db 0x25ac4558870925f 0x1d4447e49df9186 0x206c1b448fd8eea) (w 0xc1419c4ab78efa 0x1382575c1271593 0x1a1c4534b2b8a62 0x1cfe005873e9667)) (q (w 0x142a5adc1bf10bd 0x85c2e54bb78b12 0x43c09183d8977b 0x2f06209842a977f) (w 0x265a5e1c46d0d81 0x160441d4bc5881e 0x6c3e74bc78b0e 0xcea5e4c011002e)))))) (q (q (q (q (q (w 0x21c06c4bcb842a 0x1b944534bcd8132 0x2d6603d8b58979f 0x3625e8c3b307a5) (w 0x21c0088bd3895a 0x2740684bd58132 0x167a5ecc0af17af 0x4ac45b4bdb893e)) (q (w 0x287e0a18a1e916f 0x25b25eec5390b3d 0x2f7e2f085e70d62 0x2f8639c87a106f9) (w 0xd7c1d4825f0f4d 0x1e9e2f386ae84bf 0x1432532c14314c9 0x1a6c3594be38b0e))) (q (q (w 0x2f9e34386dc97cb 0x2fa65e68b591255 0x2fae0a081431255 0x2fb61ef83db09c1) (w 0x2f425f7c35d0665 0x1bbc5e84bf18382 0x1e16393878497a3 0x1ce625387390fa5)) (q (w 0x172a3e9c6e1158d 0x17843d34bf38cc6 0x9ce13986b48f4f 0x2f425fac37117c9) (w 0x1cfc0814bf78396 0x2fe60e08bd08e7f 0xcda3c4cb290f11 0x3cc2a04bfb8746)))) (q (q (q (w 0x1f2c3bc8b290fe2 0x2ffe30d86d897fb 0xf8a600c4150ba9 0x1ac38e4c03807a) (w 0x9ce13a82728e3b 0x1b5c36e861b0e09 0x300e0f48c02980b 0x28725e4c9091791)) (q (w 0x3521cdc39b0c0a 0x27a2603c0b5095e 0x6c1f24c098dc2 0x2ecc17483d29817) (w 0x303637783b30382 0x175a607c98302a1 0xb0453c4c118c36 0x1b841cd42b7856e))) (q (q (w 0x4400b87f49827 0x2fa260ac9470036 0x19c436e4be9837e 0x12cc1f8842a982f) (w 0x14442bf80511076 0x133c3438bc50a16 0x133c28a4c19882e 0x307626384e09837)) (q (w 0x307e2af854b1075 0xba416e83ad1745 0x186c31b4ba38dde 0x2e8e377861b1746) (w 0x308609284050a19 0x308e25584b31075 0x2d425781bf01a5 0x309635186be895f))))) (q (q (q (q (w 0x2ccc56382af1775 0x2ddc270439b8736 0x5c6014c2782a2 0x30ae33885d69853) (w 0x30b6373861b0da6 0x5ec36986710ba9 0x30b63738c2d0c36 0x2eca617c79f1029)) (q (w 0xe641c38c31876e 0x2cae2638b2a9867 0x166a61ac6e71599 0x1b7c50e4c37941a) (w 0x90c5be81509873 0x1ed447e83c496fb 0x30ee166859d100e 0x167a61ec5390b35))) (q (q (w 0xb7413644a18942 0x19d41974c3f85d2 0x145433b85d89883 0x103c20b8c0a9887) (w 0x6c00b87ee9817 0x266c19c4c4592ce 0x43c1f24c478f56 0x12d41fa84329893)) (q (w 0x31361f58ae29897 0xde42fa8b5d078d 0x2656207899496bb 0x10c2627c07b0861) (w 0xaac1154c51895a 0x2dca629c5d90baa 0x21c6254b738e3e 0x10c452984c09897)))) (q (q (q (w 0x3154243843098ab 0x10c4019842898af 0x316e10b838c98b3 0x1ad262ec10f09e5) (w 0x280c2714c5f86da 0x22041964c618b36 0x318e157862c9103 0x30e2599cb33158e)) (q (w 0x12d42154bc39786 0x319e04383f518cb 0x352634c4d707cd 0xedc36a4c6b8166) (w 0x2bc0684c6d8c46 0x19fc373868c98df 0x31ce05a883a98e3 0x1b7263ac379078d))) (q (q (w 0x1eec40d4c778b12 0xb4a2fcc5f907de 0x87419b47858f0a 0x87c19d481b874e) (w 0x2d4438988b718f3 0x11dc2e34c7b94f2 0xb1c1e3447b88f6 0x31fe2bf850a98fb)) (q (w 0x19fc2ea826b0bad 0x320e1bb86b09903 0x9b436c82a507a5 0x321635385ef075a) (w 0x15ec643c4a90b51 0x322e37486909913 0x58a646c48d0845 0x1f22647c08b022e))))))))) (q (q (q (q (q (q (q (q (w 0x19f2648c1370276 0x153c27b4c9389b6 0x1fa4416863a992b 0x326629785a4992f) (w 0x2bf264dc5f10b79 0x17fc32c4afd80a6 0x1a463758690993b 0x327e2cd89ef09fd)) (q (w 0x68a650c6e50ef5 0x128c3214ca38166 0x329e03f83e6994b 0x32a616884a316c9) (w 0x4dc09d80830f91 0x32b609d81609957 0x167a657c1370f91 0xbda658c64116c6))) (q (q (w 0x1440b142f7854a 0x197464f4cb382ba 0x1bbc5224cb595ae 0x32e659c85b8996f) (w 0x1ad265dc4990859 0x10d42064b019602 0x32fe04e80d8997b 0x6aa660c66b0b71)) (q (w 0x81c19940bd817a 0x180410385b69987 0x17540bd85d6998b 0x331e2d885b682f7) (w 0x16d2664c6e70d1d 0x42c3e44ccb8b62 0x333e1fb84f6999b 0x2772668c6f30d1d)))) (q (q (q (w 0x5ea669c3970aba 0x13fa66ac6810b62 0x27f42e54cd7825e 0x336626784ee93fb) (w 0xf4436c82a513fd 0x336e58e81c10766 0xf3a66ec67f114d 0x1b5a66fc1cb1156)) (q (w 0x202c38a4ce18dd6 0x158c4c447159332 0x33964cc850099c7 0x327a666c11d1999) (w 0x339e29985650996 0xde4139c273078d 0x2bac10e891299d3 0x138a489c33d0672))) (q (q (w 0x140228dc5190a36 0x16c433e4ceb825e 0x33be17e831499db 0x33c6277803b09e1) (w 0x138244fc89f0299 0x14e45f64cf39402 0x33d61cb86c097db 0x1eaa67bc1b50299)) (q (w 0xf746754ce599ca 0x296c18a4cf987be 0x33f631186d899f7 0x33fe36c82b10355) (w 0x2962680c4bb0b41 0x2cdc1984a59823e 0x34161fb84f49a07 0x384683c11f07b1))))) (q (q (q (q (w 0x342e20885d49a13 0x1b4a686c6850c4e 0x271a687c6850c36 0x1a246004d11899e) (w 0xf742804c018b62 0x5a41ec4d1387be 0x15e62bc86d89a2b 0x441ec4d178c42)) (q (w 0x1bb453d4d198036 0x346e344851094f7 0x83268ec5b118a5 0x71c0ae4d1f850e) (w 0xf841ee8bbc9a43 0x34963728cf49a47 0x10ba693c57d0db1 0x162c36c4d29882a))) (q (q (w 0xe5435f4d2b8c42 0x7da696c60b0d3e 0x1a7c5404d2f8ebe 0x210e42187ec9a63) (w 0x1b7c699c67f0d19 0x63c04c88609a6b 0x31b269bc1af036e 0x34d44944d398d3e)) (q (w 0x2a0637a8a809a77 0xf42440c3451101 0x1a0c2874d3d838e 0x2a5e0e28a969a7f) (w 0x13da66ec6df19b9 0x1b9c56f84031662 0x66436b4b319246 0x6f40ad8b310336)))) (q (q (q (w 0xf646848d3b0116 0x19dc339866d1252 0x66e1ec8d09139e 0x2cc61ec8d09139d) (w 0x83c0f882b504a5 0xddc58c8313078e 0x2b8c2cf4b1985fa 0x1941fc84f70a5e)) (q (w 0x26643a887fb02a2 0x24540978ceb0fda 0xf740da8b31099e 0x21fc1ec8d0907be) (w 0x1b52571c9190336 0xe8c3758ce10926 0xbf43f6879f0672 0x4409788e519d6))) (q (q (w 0x60c2ad89151102 0x19b4339867b099e 0x248c1ee84f309ee 0x2b8c47d840307be) (w 0x66c43f83d91a12 0x2c620cdc16d1252 0x54403287950f6a 0xf7c67587ed0ea2)) (q (w 0x66a440c12f07ba 0x1a0c4ca419b82d2 0x122462c49959252 0xf0a571c1990dba) (w 0x14245714b19988e 0x19cc49486830a0e 0x22944ca84d707ce 0x14262c289cc8a0f)))))) (q (q (q (q (q (w 0x14224caca0117d9 0x2182283c9150a0e 0x34da284c4a31896 0x183401c820b0742) (w 0x16d42dc88fb08da 0x143c34686770dd6 0x14242cf84010d06 0x2fb450087fd0a72)) (q (w 0x31b413649cd925a 0x16d42de86710412 0x248c45284010bfe 0x22944f942098dce) (w 0x82449249f39246 0x2464341816b139a 0x5a41ec80111222 0x22ac1e949cd9246))) (q (q (w 0x23ec43086eb0726 0x14242cf81b50366 0x248c4528209124a 0x2cdc64242098d06) (w 0x23ec3758ce10d2e 0x2294284859f036a 0x27ca284c683125a 0x82428489250dce)) (q (w 0x21fc008816b0d06 0x4f40c8819907b2 0x14e449189cd01ce 0x213c50087fd122a) (w 0x24b448c8bed14da 0xd4469040e79222 0x24542c480e68323 0x8260778a4c81cf)))) (q (q (q (w 0x24a40b6850701cd 0x3452073cd3b0336 0x266467c887f0116 0x23ea283cbed0fb2) (w 0xd4447289f706ee 0x141c10486930492 0x33e443f8a6d0a72 0x266433f8d13024a)) (q (w 0x39c4968bed0fb2 0x24a448c819b1222 0x1ba434640e79a76 0x1e0a283c67f0337) (w 0x76c2d3450985fa 0x24a428380e6914b 0x7360e685a881cf 0x17e285805f0a1d))) (q (q (w 0x264a4e6c683099e 0x1bac47d49f386ee 0x1f8c3ca899306ee 0xf6c1ef80fb09ca) (w 0x2cc628980e695c7 0x143424384d5002d 0x1a0c2188a530a22 0x145259bc05300ba)) (q (w 0x1bf43464c858286 0x17f42db4d098d06 0x34de340819a9a2b 0x28041fb8bed1221) (w 0x33ac3f38419085e 0x16c457e83df07ba 0x18341064d3b8d02 0x5c1fe85b50b72))))) (q (q (q (q (w 0x3a433e852b09b6 0x34ec43f83530492 0x16c466a86270d8e 0x3400989230d26) (w 0x1a04598891501ce 0x1b7c4968d371232 0x70c2d2401395ea 0x34ee1a5868e81cf)) (q (w 0x16da6a0c6711901 0x19a45404d438646 0x318c36b4a818d1a 0x351633f8c638da6) (w 0x22026a3c5071231 0xd24472887f036a 0x24b4440c693172a 0x19fc37586df11f6))) (q (q (w 0x20dc07783149a93 0x23941fb82fd06ee 0x7c441bc92d0492 0xb345f6823f1222) (w 0x1bac36f88fb125a 0x2bec67c887f0cfe 0x1dd43ca8a011346 0x348c40a880d1026)) (q (w 0x85c37389250bba 0x351c6998d49119a 0x2cc448a8013123a 0x2cc608a815a8027) (w 0x293a58fc1b3163d 0xf3a6a3c4cf022a 0x12ac2194d49875a 0x35363358abc9a97)))) (q (q (q (w 0x2c92009c0131251 0x2c9620c85b1044e 0x5626a7c577143d 0x14a453f4d518276) (w 0x29fe25885a28a53 0x169a6a9c4bb0b4d 0x5c68c4d558afa 0x30962fe8c249a33)) (q (w 0x195268cc9231a31 0xa3430846558542 0x35662698a929aaf 0x13926adc5b10b71) (w 0x122436c4cfb99f6 0xfdc2144d5d890e 0x2c6e1bc8b1a9abf 0x7326b0c1c30b45))) (q (q (w 0xa2c30841cd8afa 0x35962a2852c9ac7 0x24a26b3c4d500bd 0x1bd43464d698336) (w 0x33b63408cec9ad7 0x35a6494867f1ad1 0x19026b6c5dd1a45 0x1bac6994d6f859a)) (q (w 0x39457e83d89ae3 0x333c27784330072 0x332c568846d08ca 0x2fb448883f7157a) (w 0x16c4496862f1246 0x1b7c33f8d691232 0xddc18943d99a66 0x1f9c50083d89247))))))) (q (q (q (q (q (q (w 0x35d623684f69ae7 0xf7c1ee8d7309f9 0x23344088d6c9aef 0xf7427e88810fd2) (w 0x24646b888fb07be 0x1b7c496867f1ad2 0x35b66bb891d1a66 0x7c4488883710fd)) (q (w 0x2bec11f8bed19f2 0x1dd43ca8a011346 0x348c40a880d1026 0x233416682170bba) (w 0x34cc36f892d1102 0x24646b888fb0cfe 0x2a840d348379ad2 0x344c3f181250f6a))) (q (q (w 0x35b42b1801307b2 0x23941bb8cd50d9e 0xd4c46682cd0492 0x24746b98cf910fe) (w 0x1b7c4968693106e 0x35a448c867f1a66 0x2ae2009cd7111f6 0x2fb41d283a703e6)) (q (w 0xf661e08313062a 0x20de0098a471229 0x2994549810d1a0d 0x23945718911099e) (w 0x34cc1a8834510fe 0x220600989150d06 0x1eac3c587d907b1 0x2400289211142)))) (q (q (q (w 0xddc17e8d691232 0x15ac0f9870e800b 0x165c1898bf5074e 0x1ff43ca884f0782) (w 0x2d843f18a6d0f5a 0x3444488853917da 0x10e44668355059a 0x10f41ed89211142)) (q (w 0x35a400989151232 0x23ec1bb82fd061e 0x14bc3c640099102 0xfdc54984ef01de) (w 0x6d45718911099e 0xddc0048b9510fe 0x24543418d691232 0x220447d8d330026))) (q (q (w 0x11b42bf8d188013 0xc9c5df85bd00be 0xfdc5e28a9309de 0x298c5f643d9899e) (w 0x6d41ec89110a72 0x10e6341824910fe 0x246421c800911c9 0x245441b888111f6)) (q (w 0x2032004cd690026 0xf642e58911132a 0xd2446682170bba 0x20dc34183e107ba) (w 0x35a448c8013122a 0x10e60498a9a87b3 0x51c57183551222 0x220425188610932))))) (q (q (q (q (w 0x35a448c8009106e 0x24741ec88e51a66 0x1440585ca887b 0x233416682170bba) (w 0x239421e887f172a 0xf841ee891d07b2 0x20dc44088fb0d06 0x3472002c013122a)) (q (w 0x1054218809300f6 0x12642518861000a 0x1a0c6b489190012 0x314a002c013122a) (w 0x1054341886d166e 0x24b2009c5b10013 0x1669980050dbe 0x24921ecc11302b9))) (q (q (w 0x2a4a002c00518e2 0x27c06c443d8cda 0xe7456a456b8972 0x12ac32b470f8d3e) (w 0x196424486508f1b 0x20de3708d38901b 0x1e1649088a10f09 0x19421cdc6e10735)) (q (w 0x4644e746518c4a 0x21fe1fb8cd890c3 0x143a002c0051251 0x143a440c4d50b02) (w 0x347c2da48a189aa 0x10ca47dc6770b72 0x4246ac49158976 0x17f437086bc8213)))) (q (q (q (w 0x41c197491d8d3e 0xa1410649218402 0x298e0b9836a932b 0x10aa532c3770785) (w 0x3ec4d84a9b810e 0x2ae64dc833a9543 0x5c008801b0f99 0xed44674ae39272)) (q (w 0x9b45898387166f 0x31a25dfc2eb05be 0x1a24286850f0842 0xe9406d8aca97db) (w 0x2b2e19b881b0676 0x33e610083070655 0x1752516c2d51459 0x146421f4d078d0a))) (q (q (w 0x1a142ed445d88ba 0x344601e820c8bb7 0x344e2db85b50506 0x1c5a5cec4ad1739) (w 0x2d8268cc0f501fa 0x6c4024d1d8a72 0x347e4468011002e 0x9b4140828d01a9)) (q (w 0x2b1c1db83b50912 0x2d42c5867f19ba 0x12a425880169a47 0x4bc4dc83389a73) (w 0x9b24dcc9991336 0x1af41458d6986c6 0x446224d6d8d82 0x135463f4c4592ce)))))) (q (q (q (q (q (w 0x4ec5264c7f8d0e 0x35de04881589ae7 0x1d7c0998bcb03ed 0x35e653c8b510e26) (w 0x18b26bdc2790d69 0xc4a158c2b1092a 0x268c52a837b1af6 0x98413483a09af7)) (q (w 0x11de23b840c8743 0x248e0f081e51245 0x22543b882cf0479 0x20c044879b10ae) (w 0x58c3d480650676 0x78c0e381370276 0x348409281e103ca 0x34861a886ff117a))) (q (q (w 0xb3442b808f1129 0x29a44914d7d85a2 0x2e3a534c89906ee 0x2acc4914b8f81de) (w 0xd4c44c8895047a 0x35fe0f081e30696 0x22740328d7d171e 0x1b9c45e80ef1a42)) (q (w 0x29a25c7c6df118a 0x56c0af81af0696 0x562534cd21113a 0x215c44a835303a2) (w 0x2e3c53482d1059a 0x1b9c36f88bd118a 0x29a60778d21113a 0x1e6c44a87710479)))) (q (q (q (w 0x4dc3d4833b0112 0x4940f081e503c6 0x22f25c7c05100ca 0x2e3c6be8d818dce) (w 0x58a5c7cd21113a 0x248c44c834b037a 0x348444e86df118a 0x78c19d879914aa)) (q (w 0x29a45c7812503ca 0x37c3d44b8f81de 0x35f620280629a43 0x247a6c1c07102a5) (w 0x6c3d44d85859a 0x23023d4c011002e 0x2a064608a810dea 0x13fa6c3c12f0675))) (q (q (w 0x348c61c4b17962e 0x6fc34f870f1a8a 0x77c4c48563073a 0x1a320efc12f1172) (w 0x215c0ef88a9087a 0x5340a880ef00e2 0xcec3ce874f15f6 0x6d40f281e3025e)) (q (w 0xd2c43a8345113a 0x22c451088950d2a 0x2b3445641df9502 0x81c5ba41df83be) (w 0x77e57a81de887b 0x1dea42bc4cf1525 0x2302540c61b0d0a 0x1b7c46041df83be))))) (q (q (q (q (w 0x351612488749a47 0x30820efcd2303bd 0x202c19d85cb0b12 0xb3448f876b1336) (w 0x22740f381e503c6 0xd14341868d1b02 0x22f2610c349112a 0x30842ee8d2398e2)) (q (w 0x22d2610c349112a 0xd246108d818026 0x19cc28a4c219172 0x19cc2874d898dba) (w 0x36360778b269b17 0x1e0a610cc21148d 0x1e0e0f381e5098a 0x138407783eb1971))) (q (q (w 0x78c6c34d8f89c6 0x2e5443a4d8783ca 0x1f8c3cf867f1b0e 0x22b429c84c51b1e) (w 0x22c40ef88c51842 0x363e10083490a0e 0x363c4548d4d13ad 0xd143484d4d8402)) (q (w 0x36466c38d449b1f 0x22746c2876b1336 0x19fc6a6889515f2 0x35d26a6cc21115a) (w 0x16c455e8ad1064e 0x17741fb88b51996 0x22e43498349112a 0x19fc6a6862f03be)))) (q (q (q (w 0x1e0c3cc8d90916b 0x308445688b51152 0x19465d47838cfe 0x13840a8859f07d6) (w 0x28043a78a0b080a 0x6d43cc879d15fe 0x7940f1812f1b0e 0x22a432e85391a8a)) (q (w 0x2be444e88b50f06 0x22b40ef88c50cfe 0x348c28388b11842 0x1e0e29c89c283bf) (w 0x33e245ac1c71a91 0x23021c0c3410702 0x45454941df83be 0x77c49188989387))) (q (q (w 0x156c2a487a895f3 0x18843c647a99172 0x89c20c85d88f1b 0x2be652a8af89843) (w 0x2272691cadd0ed5 0x2be64608af91ae2 0x351657c87991b0d 0x35fc0d780651661)) (q (w 0x31c445e82cd078e 0x22641bb8353112a 0x22a444e88c103be 0x4946a288750f5a) (w 0x78c57c87990676 0xd444604af983ca 0x2be66a2887515f2 0x16d4598c4650865)))))))) (q (q (q (q (q (q (q (w 0x353633f86929a93 0x1a3a57ccaf91182 0x29a43474d758dd6 0x77c44c85391146) (w 0x22c43748a268d1f 0x49441a86970d1e 0x248c1d1833b0f16 0x7940f1837715e2)) (q (w 0x13140ef889903ce 0x22720f1c67f15f2 0x78e33f81e31aea 0x1ba445885390f1d) (w 0xddc491868d171e 0x19fc0f18351113a 0x230457c81df1132 0x79e1a8869083c7))) (q (q (w 0x77c44c8923113a 0x78c460879914aa 0x78c6a2887483c7 0x1a3e04a815883c7) (w 0x10a2348c53717b5 0x248e1f584050932 0x21d2534cd331181 0x79454e8317171e)) (q (w 0x7860ef889903c2 0x29a40f186df1189 0xd3469e41e39182 0x29a616b872483cb) (w 0x16aa54ec09502b5 0xfac6654af9890e 0x78c61a88ac971f 0x34f6202842e97b7)))) (q (q (q (w 0x144401780511a41 0x34860f188ad085e 0x21fc690840f0f51 0x133c3418a9307ee) (w 0x36023d4c1e3115a 0x8bc166891f0bba 0x22f40f188ad1172 0x22e63c8877117b6)) (q (w 0xddc45ec5391145 0x1ba446288b1123f 0xd4c43a80fb0dbe 0x77c44c868d0d26) (w 0x22a40f188ad0d06 0x77e45c88950f52 0x1a340ef86eb1139 0x77e0f188ad0d06))) (q (q (w 0x77c3d481e11151 0x78c45686830d1a 0x7862af86bc83bf 0x23020f1cadd0f15) (w 0xf842d741df83be 0x16be2388d5687c3 0x34b23d4c4cf1a7d 0x1b8454048758dca)) (q (w 0x22663428cc8912b 0x30b2179c2f317ed 0x1a040bd489d8d0a 0x22a633f8ce082f7) (w 0x1172387c6e10e1d 0xd1c490445d8bc2 0x22c634f8bc2915b 0x2ada429c11b10a5))))) (q (q (q (q (w 0x1a145d148b98bc2 0x23163438b329183 0x3012490c2c916b9 0x7044734a818d0a) (w 0x2ade33f8cc891cf 0x22c2456c3091159 0x111c46048b18dbe 0xe6e343839a888f)) (q (w 0x30ea460c39711cd 0x24c43848e7836a 0x2044954b3391be 0x11ac0c54b5d91be) (w 0x14dc21f4ba388ce 0x6c6144bc38a62 0x1c1e0ef870697b7 0xc6a5fbc6e3158d))) (q (q (w 0x14bc1b684e314b6 0x278a52dc6bd0d7e 0x152c5254c05825e 0x266455c4c298d42) (w 0x4a42804ab99336 0x26dc4c44c2d899a 0x1e143c449b7829a 0x13fa3c2c1df05a6)) (q (w 0x1fcc2b447898252 0x48c62447f38eee 0x1a1c26a85149877 0x10fc29a84e09893) (w 0x33260ef87170e0e 0x338609883050675 0x280429e8b4309c1 0xa642fd4b439346)))) (q (q (q (w 0x1c2439d80fe9a43 0xd1c34740ff83be 0x1b2c363867c9a5b 0x34fe31486dc8d97) (w 0x262257ccaf90b49 0x27be29c859713de 0x4bc098813301fd 0x12dc2aa85a69a8b)) (q (w 0xa4414c8640896f 0x289e1d98a268533 0x18ec32082751171 0x22e61bc86b284eb) (w 0xf0263ec1b118f9 0xa246b44c47988e 0x28c40c38189055a 0x12c09a4289834e))) (q (q (w 0x143209ac339066e 0x272a156c05100aa 0x2a6a4e5c689082a 0x1f142064a9b87f2) (w 0x13d633b84f49aaf 0x35a62ce84550b35 0x86241cc1df1071 0x77c384421983be)) (q (w 0x2e0ef800a8e13 0x1322385c1df0e15 0x77c38b44c983be 0x2ca60ef8b288e2f) (w 0x29e2389c1df0e25 0x77c3c04a7983be 0x2d460ef8b508f03 0x1cda393c1df0e4d)))))) (q (q (q (q (q (w 0x77c51d473783be 0xade0ef82b69477 0x1cfa5fec1df17f9 0x77c12f473f83be) (w 0x22de0ef88b684bf 0x244a63dc1df18f5 0x77c565491383be 0x34660ef8d189597)) (q (w 0x24aa0efc1df1af1 0x8826bac1050222 0x1fc23b3c7130ece 0x1c4c53c4d798ef2) (w 0x1ce41638a3a9aff 0x360607d8b0e858f 0x1d46c2c7090e51 0x7dc38987609b0f))) (q (q (w 0x15942988c609b23 0x365609789b69b27 0x6c00880171011 0x12cc3274d9792a6) (w 0x1c5c21f4d998c06 0x157c2a58d1e9b37 0xf1c1d282b69b3b 0x198c2e44d9f8786)) (q (w 0x1e7c6d0c80b0676 0x6340c9818e9b47 0xa34145818e8327 0x2d260f58b489b4b) (w 0xc4c18a80291b21 0x159c2b287ca9b23 0xfe408c84f69b4f 0x19c433c836a9b53)))) (q (q (q (w 0xbf409783389b57 0x1f2c3df840c9b5b 0x36c62108c849b5f 0x2bc26d9c10502b9) (w 0xfdc2da4db5842e 0x8fa6dbc5ed0bd2 0x2b162f685e9158a 0x20c26dcc5f51475)) (q (w 0x19fc36a483195ee 0x101465d4af78dd6 0x2ace55983129977 0x90a6ddc12f1571) (w 0x1c5c22e4dbd80e2 0x355e38b8d569b7f 0x33aa49ccdb71271 0x16d26dbc33b0cca))) (q (q (w 0x99c688c5b71a22 0x3282133c5ed0bd2 0xd444bd4ca18d0a 0x370e1b683309b83) (w 0x3716270802b1a89 0x56c088810507c9 0xe8c63b41d183a2 0x31de34385eb0bde)) (q (w 0x371e1b783750f01 0x1ca6e4c5391681 0x4cc53e4d859b0a 0x6d41e24a7d8816) (w 0x1a6429a86ae9b97 0x202c5f983369b9b 0x4f42864bf38f3e 0x3746337832a9b9f))))) (q (q (q (q (w 0x16da6e9c6171475 0x36b22f4c5ed0bd2 0x2b645624a8b9516 0xb340da83c50f5e) (w 0xd4c1a5826695b3 0x37561648a3a84cf 0x335a133c2671a99 0x1b744a389990ac6)) (q (w 0x2b141d18c770ed6 0x177410b84c315b2 0xc7446d867d059a 0x35c448485ef0692) (w 0x35343458267111a 0x17b42f58c8112ba 0x1b9c4b386e912a6 0x24e22f4c5e91a66))) (q (q (w 0x254c2f488f31b92 0x25bc6b889090dd2 0x34cc133888d1a6a 0x17a608a84f284cf) (w 0x36b22f5cc37078d 0x3c463d45ed8746 0x1a2e1b683148bdf 0x3072446c303066d)) (q (w 0x85459448db8a6a 0x157443f48f396a2 0x24e616683c09213 0x166c2ce85331175) (w 0x4a40968716928f 0x1a6c1b986b092a7 0xde416483c092bb 0x25be45d859c92cf)))) (q (q (q (w 0x2992562c5371475 0x1fc429f4ad9836a 0x14fe23e84590ef2 0x4bc02380451b6d) (w 0x307625e85a68ef3 0x2d0a133c26712d5 0xcc27b496b898a 0x31de03b8d72986f)) (q (w 0x34b266bc3a703bd 0x196c2e44d2d8226 0x1c9c3d0837e9b6f 0x128629d84a086ff) (w 0x2d423d0c1331651 0x1c1c5954dd7874a 0x2d426ecc49f1176 0x87c53e4d2f9a5e))) (q (q (w 0xef43488a3a94fb 0x8c41894ddb874e 0x1e7c3ca83c115e2 0x2c3a242318f6a) (w 0x3f45944135826a 0x11c02682428e8b 0x11e43204ddd881a 0x11c6c34ddf8902)) (q (w 0x378e37188a69bc3 0x254c38b840b0a01 0x1d639680749bcb 0x2b92396c6ed0db1) (w 0x1c41224ae58d3e 0x37a6035814e9bcf 0x1ac26f5c04d0481 0xf6c3834ded8d36))))))) (q (q (q (q (q (q (w 0x37c616682429bdf 0x2c126f9c4590e0d 0x14040a7847d004a 0x139422c89890a36) (w 0xf4a6fac4c509c6 0x21d446086d905ee 0xecc1c786e50e1e 0xea217bc2670382)) (q (w 0x1e943d1837d04b6 0x2eca1bec70b0e26 0x34c21d4cc0d0726 0xedc3bd47a38dc6) (w 0x354a3d2c6850c52 0xdc46f648c18dda 0x34c63dd83ee981b 0x912692c69f1a49))) (q (q (w 0x20d2122c0210052 0x2cfa2f2c5e70bca 0xae45a84835876e 0x7cc1ba831a8573) (w 0x37b60578062967f 0x37ce2718df309c9 0xb1616282bb16a1 0x37de29e85350f95)) (q (w 0x90215cc2c30571 0x2d4415c82911b0a 0x86411f80051652 0x171431d4219800a) (w 0x2b614d80ac8523 0xcca14dc65f0d5d 0x11c6f542b98686 0x12c02182408587)))) (q (q (q (w 0x190a021c2c30a02 0xd44ca42c388b6 0x22ec161843e8b8b 0x1a142d88c108587) (w 0x304610b85cc932b 0x2fda6f5c6710b69 0x2b226fcc6850c52 0x182c1064ac98262)) (q (w 0x37f616686429bf7 0xeb26ffc2170819 0x99c13643ad84ce 0x2a0e1338a8284db) (w 0x2c7256fc26715bd 0x99c38c4b1d84ce 0x2bce1338af28e33 0x2b421c3c267070d))) (q (q (w 0x99c0fc4ad184ce 0x27fe13389fe83f3 0x2ea23f5c2670fd5 0x99c1c44ba984ce) (w 0x2eee1338bba8713 0x22aa008c2670021 0x99c00b48ab84ce 0x6e133801a802f)) (q (w 0x2f521cdc2670735 0x99c6194bd584ce 0x30fe1338c3e9867 0x337a605c2671815) (w 0x99c66d4cdf84ce 0x35b61338d6c99b7 0x28b2004c2670011 0x99c0094a2d84ce))))) (q (q (q (q (w 0x2efe1338bbe8027 0xa2269cc2671a71 0x99c45a428984ce 0x2f6e1338bda916b) (w 0x3fa133c2671691 0x1f4207fc02b000a 0x444104b49826e 0x380e23e87f29c03)) (q (w 0x1f42702c3a714f1 0x5c3fb4e078036 0x2d6a3fbc0110036 0x87c5204b5b8382) (w 0x25448a4a418816 0x2fe431189fe922b 0xecc37782ef0db2 0x6c00b8e009c13))) (q (q (w 0x7f430085b69c03 0x38366bd8d909c17 0x383e0fe86010b79 0x19e42f88c5f0661) (w 0x15a262fc5b90b7a 0xf3a708c435086e 0x6c3e44e13945a 0x28b41ea4e158022)) (q (w 0x31b66368bba87ab 0xe2467ec3b719f9 0x304c636866f065a 0xedc1364e178d3e) (w 0x386e3058a1c9c33 0x19d41838a3d0db9 0x2fd46748a78947b 0x387e04c803e9c3b)))) (q (q (q (w 0x32e2710c3770d69 0x197c1894cb98402 0x2e160e48b849c47 0x381e00880171c0d) (w 0xc4c6c882710781 0xdbc1ba8a789c4b 0x221c07d88ec9c4f 0x38ae3fc8e109c53)) (q (w 0x2e9a711ce230d65 0x1b8470b4ba7812a 0x7b40f4832e9c2f 0x38be11182549c5b) (w 0xed436c82b10355 0x38c65dd826d0d0a 0x1b6267fc3b719fd 0x34f42804e33876e))) (q (q (w 0xedc69f4e35824a 0x2a6470c4d3f8d0a 0x19ac0f781fd0dba 0x38c271bc5b50b7a) (w 0xdd451d4e3199fe 0x38ee1008d5a9c73 0x34271ec53d0fe5 0x63c0cb8af305ae)) (q (w 0x3420cbc099030e 0x19c0a84e3f8166 0x41408888089c83 0xb64172826c9c87) (w 0x2740b5826c9c8b 0x391e579818f0312 0x11643fc8d1909c9 0x15a628c87f30ad2)))))) (q (q (q (q (q (w 0x2a723fcc75d03ed 0x2545124e4981de 0x384e0b58e129c97 0x1234726c48f0da5) (w 0xb46f94e4f8846 0x394625181b89be7 0x34b23c6ce450f19 0xa941c44d2d837a)) (q (w 0x12cc6cc86bf0cb2 0x162c5e44e538c06 0x5b41444e558b06 0x1b440598a289caf) (w 0x6f40c4828915e6 0x63c16b8af28da3 0x396625a809f01b2 0x1b0272dc1690511))) (q (q (w 0x11942164e5d8712 0x42c08e88049cbf 0x398e2be8d009cc3 0x162c6cb4e658dda) (w 0x7247244e678b06 0x13946f983169c93 0x39a61cf86c29be7 0xf4a735c051049d)) (q (w 0x39b64ff816b145a 0x17ec69083a715e1 0x348600b8e1495e3 0x19026f9ca011be5) (w 0x32cc6574e158c2e 0x882657c15d191e 0x33845648e6f852a 0x6a402b81a69ce3)))) (q (q (q (w 0xe0451682589ce7 0x1f46a843818402 0x396e09b8e5a9aa3 0x7941eb82e10759) (w 0x3cc07c871683cb 0xf6e1ed8b0487af 0x7da73ac0191cb5 0x44c5c24e7784ee)) (q (w 0x39e616a89fe970b 0x39ee2de85af007d 0x190273ec3fb0406 0xac40d44b6396c6) (w 0x3a0605181849cff 0x2c9a4f4c6df13d1 0x7f45ba4e838b5a 0x3a1e02881449d0b))) (q (q (w 0x3a2609b813b1255 0x20ea30fc61f0bad 0x2c4c59b4e8b8a8a 0x18a46154b3784da) (w 0x30ae11286851a7e 0x13142728b771361 0x120464b8cea96ef 0x12063f9847d08f2)) (q (w 0x325e25e82e317d1 0x33aa746c2ed10e1 0x1d444d849fd93fa 0x15ee2bd883a9d1f) (w 0x3a4613682e301ad 0x21c2749c5831075 0x35c4384e9585a2 0xa9c2be872c9d2f))))) (q (q (q (q (w 0xe1c16c82510556 0x14c49542a79186 0x3914085825904a2 0xa9c67c833303fe) (w 0x93a153c2011186 0x1b7404482ab054a 0xb666a883b71256 0x93a396c6110b79)) (q (w 0xaac15281ab1d0e 0x19d469f86dd0562 0x804424832f0cde 0x39cc495424f876e) (w 0x93c085811d02fa 0xe1c0e183b70afa 0x255c127c4f91186 0x1d3c57d8df49ce7))) (q (q (w 0x3a1e3cc879d1402 0x1d9431685bf0441 0x9bc51d8b5108ea 0x39ac0d54e99966e) (w 0x1b7474c80b7054a 0xe9c10781c30afa 0xce419d83a3074a 0x19d449580411d0e)) (q (w 0x7fc077810b05f6 0x39cc1998dd10656 0x14d41538b851122 0x230c002822f0a7a) (w 0x1fca735c9570402 0x1ad46ef86990be6 0x213c1df83bd0d66 0x1f7c5368339105a)))) (q (q (q (w 0x278c2718b811d0e 0xccc19580ef05f6 0x22441538971049e 0x142628e6b170a) (w 0x24aa127c9570402 0x44c6a881590112 0x4bc44881c9115a 0x93e4ab824f024a)) (q (w 0x160c41d83f31971 0x22b40de82d90b16 0x19bc4618333070e 0x804089832f0cea) (w 0x28f438286d6854f 0xe643378675076e 0x158c199832f070e 0x6d45c08c9f01de))) (q (q (w 0x230c26282a71122 0x16341dc86ab0402 0x34b444842a78a72 0x93c1538125025e) (w 0x8bc5ae8380849f 0xccc08581ff1186 0x2f620ffc201071e 0x7fc48642a780f2)) (q (w 0xcaa127c24f03ff 0xb661ce833905f6 0x2a8a1c0c7a312e9 0x182c13648ad873a) (w 0x22b610088ac9547 0x20b41d18b9904e9 0xb6423e85630b1e 0x2c0c6ca85370e9a)))))))))) (q (q (q (q (q (w 0x364c5c08cf71d0e 0xccc6e8897101de 0x6d434f839d0e1e 0x7fc4488975098a) (w 0x141c08957115a 0x9b20ffc9750402 0x22b444842d996ea 0x93c4ba81ff025e)) (q (w 0x33e458a82d883ff 0x95412c829f0712 0xb661008095049f 0xf8c1368b5d1c5d) (w 0x16e45ba83090076 0x33e41998b150656 0x22b610088c3045e 0x10144038b230851))) (q (q (w 0x1c5a591c75107d6 0x2e164bb843f14fa 0x16dc5ecc4690c21 0x1ed44194cf98b72) (w 0x354616486429a5b 0x93e1008a73049d 0x355a539c3d7087d 0x2dcc4d84dd1809a)) (q (w 0x102c10f833e9c5f 0x39ae69c85a2867f 0x2e12153c2e3054d 0x542739c9991016) (w 0x26641eb8e998ef2 0x211445d879f0ea2 0x14e435a8b0110a2 0x3a6e09781b519ce)))) (q (q (q (w 0x159c24d840714a1 0x3a7e29c8b809d3b 0x6a2750c6eb1209 0xfcc6b14ea382d2) (w 0x17cc6dc4ea58b6e 0x1ad435986991b73 0x7fe6a681fe9d4f 0xf8a754c6f50d29)) (q (w 0x21267168cb91092 0x6a65cc1371041 0x2892716c5450aaa 0x19fc5ca4eab824a) (w 0x3abe0ff88f71d5b 0x322e0ff8c8b11ed 0xf42454c3b31151 0xecc58e81c11cf2))) (q (q (w 0x36ba73cc89b0dd6 0x33ac3488779170a 0x266440587fd02a2 0x1f64500879f0ea2) (w 0x2e1609784c50fc6 0x1e7c477833f1225 0x2d9440385b10776 0x114c3488e9b15a2)) (q (w 0xfac582882f08a2 0x23d44908b8509c2 0x3cc07c8567156e 0x6d474f8ce7193e) (w 0x23b429c8e7911c6 0x3abc43d812f1916 0x23dc00284c511f2 0x29bc47b4c8b83fe))))) (q (q (q (q (w 0x22ea0ffc1ff1916 0x5b441d4c8b87ae 0x2bac0228d869cf3 0x6c43cf814f067a) (w 0x26e46ca87ed0e8e 0xfa757c12f1312 0x70c4604eb18146 0x158c2978d609d67)) (q (w 0x2dac41d4d618976 0x16f433b83f31d6b 0x1fcc2f884750b6e 0x13146b089710902) (w 0xd244ab88910402 0x1429a853d0a5e 0xad459982528903 0x8bc1e183c10362))) (q (q (w 0x53c01284e49ac3 0xdb419880ef1d5e 0xce410782fb1ac2 0x1ed411784c5067a) (w 0x28043f687510f3e 0x3abe09789890fce 0x29a41c389bb166d 0x8bc4388b33097a)) (q (w 0x35fa75bc1c31186 0x5441e3806706f2 0x3e475b81b105a2 0x190a75bc0ef01e6) (w 0x25842d685f108f6 0x2c1471d85b90b7a 0x13941df802507d6 0xe9c75b8d95029e)))) (q (w 0x39944b88eaf074a 0x1d445008811105a 0x1fb43f387e90f6a 0x14f429a84811312) (w 0x4bc00284c50a5e 0x22441a0890d0402 0x23dc34912ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1121523315976626344),(5,1805979735667294212),(8,119860593524869),(9,136904701567144),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(33,846840451219166216171825692679),(39,128450951049373550557331463),(47,1108007568553951367),(58,15089616805076205092868),(83,108313439240333),(86,1216014784571498502),(94,549707644132965457773498335366),(110,126033542186047456325828627),(115,140752589668572),(116,12081062043),(118,968371786755506323),(127,2545884882548090355718),(132,14295441555),(154,6287759922768338561930628631150596),(184,1126021967399051411),(189,1121527164602957921),(200,1121502420356219028),(201,1004423675800354956),(203,42041297915283468525867320578510225541),(205,16712122593),(230,140752589553809),(232,60150036960040899428024454),(239,421967749017640905964050751747907429482500),(240,1153060609606910157),(241,169877902245910),(242,633883637721715633571864248473),(243,16711688345),(251,1315075283132653572),(252,869298644079460514),(255,55616823179208596810014772),(260,84122706968597),(262,810742502202318980),(268,3300654586388159879863221498903696558469988356),(272,10847144907794660253702),(277,95668787273862),(278,126455515504774),(280,130868618329269356206637097),(290,10920940892388331790341),(291,1265544484197122068),(292,136905707921561),(295,1139511872942579848),(303,3910998008641286946860),(307,1040433780048076967),(309,136904701436071),(310,102266259734690),(313,940931148534558564588571697184),(314,61147003104704681136571173945312116802),(324,549711874340253387154758221972),(328,911158025053409146512668680231),(331,170427658133519),(332,13577312602188096593959),(333,1711436585126035507),(334,125732343802867218601263118),(339,779215655006249095),(342,122060220211335),(344,131957436235919),(347,14905446628855839596585),(348,7121289988698641997972),(353,555401969594952438438998576675246869856304),(354,14610330271413866733609),(355,152464114477142015958780054190553332850734),(364,9334881263145614327961),(377,132504104698001),(379,9335052406529329528994),(390,1139548159443697837),(415,31435871731117794428895239),(434,9298023808193998979227),(436,1639378441399271468),(446,1338797509208871199600474637516804),(447,37480611406061045989883948),(448,136354542821500),(451,103915996954786),(452,1139514621721690274),(454,2398355979149968146454),(456,139102986444981),(461,9335137990867449979042),(464,1135012671898681519),(468,77380329338910101221130402),(470,106115691282594),(472,135254360342678),(490,633883637795511625312764182688),(491,15089819494548301324294),(492,828761847977156758),(493,3911115110478942609412),(496,27381252195),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(503,178125984538628),(518,1468229558850871302),(529,1035945575865442438),(540,117111948386449),(542,139103388999853),(543,15053020595190753755202),(545,923326993851793540),(547,1085494517548196002),(548,932334193106534532),(550,986377388634980484),(551,119860593524899),(558,15053034108739421585474),(571,1468229559052197894),(573,251839028733002691256439756512834301386837),(577,990895282853150867),(592,12987070831176427241489),(599,1085481319381696648),(603,9445818456959444689056),(612,262468981064678267941168398340),(621,981902380739747986),(634,1022438075987951764),(642,1013430876867526816),(643,2040033),(644,1878068121400131637),(646,122060220711062),(649,1761415),(653,1531276106215890964),(655,124826092304153396034289690),(660,1153045214363123867),(671,2515281263158860604197090915557442),(681,1153060607928934560),(692,462801633230767019114191646372634202382342),(693,8892253978219376681096),(700,1153052361591742654),(701,1117016417613070540),(727,138554573168781),(738,98967322140813),(744,37783433282889047305846804),(745,9187518985785671090229),(749,130857387475110),(754,227056332455986),(756,117112082825369),(757,29319919527907518755242016),(758,1396220893684211737),(759,3456759802610970293228242346074146392454111236),(764,4132561606656395673604),(765,1648378493358686254),(776,1135039063399170220),(780,864795044452089920),(783,9076883578784056729766),(790,1080995317645164718),(795,1153054011731583152),(808,9445818463005751771311),(810,77380144857966262831538351),(819,1909593318791725106),(837,1387212592636117012),(839,6789163015433339715732),(840,12987016787981436035104),(846,1801508028924248122),(868,13614165527149926465544),(869,1157556511042060466),(872,5213205732295255218896494363050129),(876,140753462083774),(877,131401304367238),(899,2804215883863232135172),(900,1751936540138848260),(901,1769950938648330244),(902,7121298999747529801873),(903,16980517045),(904,124824616366432827151122451),(905,1823994134176776196),(906,124825649627337670324174870),(907,1842008532686258180),(908,77682782190773638266167432),(909,15385147558008749203476),(910,1261030437799796743),(911,3449113),(912,11843318661460032880688),(913,1445673074249875464),(914,7674638264415596716168),(915,1751958533056086060),(918,9298239989223523713188),(919,3318031),(920,3350799),(922,3481873),(923,1769972931565568044),(924,277330608654923736974124138512),(926,3252501),(927,25389877416323669033009156),(928,3318037),(929,3350805),(930,119989023840511190087385094),(933,1445673074249875476),(935,3514649),(936,3547417),(937,3186971),(939,3318043),(943,3252517),(946,3252519),(947,252559716987521837668862312452),(948,3350823),(951,2892073),(952,3481897),(954,3547433),(955,14499618272979467206722),(956,12618969110132251762695),(957,1153060609338491070),(958,14942340130748496445506),(959,16712081639),(960,1842030525603495980),(961,12544348973408069525524),(962,18610368442077862137924355328336510980),(964,12617996332616565071891),(966,9445818447061423825058),(967,11400650838089163833364),(970,3547445),(971,2548009),(975,3547447),(976,14647106643978392584196),(977,16980385973),(978,140754468790447),(979,208915598762076),(980,1121518367436087446),(986,3547457),(987,8117414159882596286597),(989,3318085),(991,3252551),(992,3285319),(993,3318087),(995,3318111),(996,756685010740740136),(997,14610298737421724516418),(998,954843394345042004),(999,864771401797632064),(1000,1134987379439861884),(1001,1139545961830138078),(1005,114362363879557),(1006,5111711971772919535662975979520140),(1008,32040039506532928642973762),(1010,19647258394216945212899348),(1013,77380144655277889709949088),(1015,1080944183911415920),(1017,32040076422541273222185026),(1018,963850593599782998),(1019,1035947774888738918),(1020,1747420847360221188),(1025,1400667318371532822),(1026,684627416702812184),(1028,1008886589873487968),(1029,3383655),(1030,1153054011597381808),(1031,279807698323500495343442067494),(1032,3481959),(1036,277331515939624790701357154348),(1037,1396172513696170031),(1040,810728206269186100),(1045,6789217068524942598277),(1046,3481969),(1047,37783101318059662709923844),(1048,1661881595122647120),(1050,999895335282327697),(1051,139104731668655),(1052,51177427936563469212387987541813526534),(1053,136354073264332),(1054,1153045214363574432),(1055,13959757957),(1056,11843372695856515293204),(1057,188570405322774),(1059,170434436153382),(1060,6789217063576334811268),(1065,66498779207020608142491780),(1067,14430150804),(1068,19647258416744840498020384),(1072,117112082473093),(1073,7563957791725995524232),(1078,136904701427878),(1079,1080943079768596521),(1082,16980123821),(1087,14765711573),(1088,135254628819094),(1094,170428463538214),(1098,139104396042430),(1100,136905372786872),(1102,1121528813870366817),(1103,27808430103891370167156756),(1104,1108007568822427798),(1105,4612100396326377136148),(1106,9445746397716005126337),(1107,1153060609338359998),(1108,137455665397953),(1109,869296994543485073),(1110,9335169497371063525545),(1112,139104932700348),(1114,58337607600936672474448025),(1115,1787965337627713540),(1116,14020088513049064382509),(1117,123314603042287727034376258),(1118,4612122914324513988628),(1120,1085491220154384544),(1122,77380587588827933520355534),(1127,1126004373065261237),(1133,1531292598890307652),(1139,2292169806060729590867540364697608),(1145,2150098843603384418182525842767876),(1149,950367285595668612),(1150,1072087508416955247032837283848),(1156,16980304085),(1161,51509735027119074808493877274062405636),(1162,1085491218409136281),(1163,11806425149670160670752),(1165,1657386792460812336),(1166,16980517084),(1167,4612122914324849532948),(1168,4612194975767178092576),(1169,5436399685),(1171,16980336855),(1173,136349240836228),(1175,14429888659),(1180,11806425149670295044137),(1187,8276094665860639745236720700375072),(1193,15089828501747556081668),(1198,1711436585125765173),(1203,11806479219254303899693),(1205,15385147574503235821645),(1207,8276094662233603991441755060322336),(1211,12618036870511105556559),(1212,103366442524819),(1213,16711999672),(1214,1139548160517644476),(1215,1139548160517644349),(1216,1337622421817655328),(1217,2892057),(1218,309514329740841444447195701270),(1219,101167217877125),(1220,1540282755446382614),(1221,779213455983067284),(1222,114860497212369227316109380),(1223,1265563178176659478),(1224,28412966809682178847457288),(1225,1387155418501259289),(1226,16175128742),(1227,118211594543302),(1228,3383639),(1229,3383607),(1230,2287567419519688425480),(1231,2287634973514098982932),(1232,3136225744846726570006),(1233,3416445),(1234,3121505),(1235,37783433354953239219109968),(1236,37783433354953239219109920),(1237,2810177),(1238,113260906021007),(1239,999887088274006158),(1240,1261055726567235604),(1241,140753462083795),(1242,1153060609606951132),(1243,28412966877236173258014740),(1244,1860038328989499417),(1245,8117414164280642797713),(1246,138003474981012),(1247,170428463489046),(1248,139104932954332),(1249,14295908505),(1250,122060220809366),(1251,14430126233),(1252,846776246486589580),(1253,127008694296791),(1254,1121518367436087431),(1255,117112082432133),(1256,309521886228293921513503588400),(1257,309521886228302930912586989648),(1258,101715093749800),(1259,136905707921577),(1260,1013411081497002120),(1261,869295893421146248),(1262,139102986444988),(1263,1116998822943662096),(1264,140754199847065),(1265,3468402264857574031380),(1266,136350247157824),(1267,3121473),(1268,139104932823228),(1269,141303955292224),(1270,936832844864536709),(1271,37782510954693660796125206),(1272,101716973527080),(1273,11363757346092111798297),(1274,16980582646),(1275,15790975927630359339028),(1276,1153058960070860993),(1277,17247993920),(1278,257522661627167870579594543129),(1279,106115557081250),(1280,3416405),(1281,2892117),(1282,139104396001476),(1283,29319919527919614859722784),(1284,1108012517094514854),(1285,3514721),(1286,2892097),(1287,1445708813008764960),(1288,19647332235247982129479712),(1289,1878030185027371028),(1290,101709120864280),(1291,3449173),(1292,1927609368179343420),(1293,101715093651496),(1294,140754468831420),(1295,14899929223),(1296,140754199945385),(1297,170427859386390),(1298,101165338640520),(1299,1153058960070942913),(1300,855768601864618126),(1301,1112492474403037332),(1302,869296994543542434),(1303,14295867540),(1304,999883789940473998),(1305,1153054010859290784),(1306,1387155418031357977),(1307,1153060609002799292),(1308,1400655222401269792),(1309,262470492037476332793191841836),(1310,609139345300249028832202686626),(1311,140754200223928),(1312,33249297426088229769232391),(1313,968383332164452484),(1314,1153027619828400281),(1315,16711868600),(1316,120960709206164),(1317,1153060609606779061),(1318,84122707067016),(1319,139102516822164),(1320,29319919505397767626555414),(1321,13758939272),(1322,3416373),(1323,1153060609002676412),(1324,14765695109),(1325,5192923331761277002917761473871892),(1326,1535756613347213332),(1327,25692699239112873404039188),(1328,3136315825087020564500),(1329,9224227824150620029075),(1330,11806479192865823432736),(1331,14295867539),(1332,7674633757517434462344),(1333,29319845709414273399390228),(1334,3514709),(1335,16980582584),(1336,88520954478656),(1337,2150158272886700134584116373004294),(1338,123709488152726),(1339,9335052421375286984858),(1340,1819512527466643500),(1341,132506252345497),(1342,13209409045030117236743),(1343,1013431976714674336),(1344,623997346814183088106639982782),(1345,9445746390018014355616),(1346,84122774044758),(1347,954847243776589908),(1348,9445872482560236716185),(1349,26296534932603932594405401),(1350,9335160511064878760114),(1351,101165808427141),(1352,828750302635278469),(1353,14295908500),(1354,1445688469291941908),(1355,84122707067025),(1356,135255903944891),(1357,959381083127947397),(1358,761196308224721044),(1359,14765695186),(1360,10330568541177731350553),(1361,1139541010336301218),(1362,8191210136778948354190),(1363,1126004373065261234),(1364,124258841370820),(1365,9187433413538822389784),(1366,16980582631),(1367,846777897163235461),(1368,1157562007659642944),(1369,1337602078235050020),(1370,828750302635163781),(1371,16712081592),(1372,1860038328989302806),(1373,19647258416744840497987604),(1374,15168348324),(1375,9076816018191502762162),(1376,1445724208050700348),(1377,10921215642752396894246),(1378,17614238568165740802326436309092384812),(1379,1153060609338491102),(1380,170430141284371),(1381,421967749342159461738097653846165642330116),(1382,17181909207),(1383,16175087821),(1384,1135039062660972740),(1385,76171182140342292813521032),(1386,1153060609606951100),(1387,37783433305411993916112928),(1388,96718677692073663508422681),(1389,1035945576267300947),(1390,227052506890262),(1391,9298240001319292731525),(1392,169328817643556),(1393,981901280825409620),(1394,139103321989301),(1395,124256693624996),(1396,1126021967399051474),(1397,170428463259667),(1398,139103389196484),(1399,139103389196452),(1400,110628149976019908373782581),(1401,139100905914530),(1402,17181909223),(1403,1126036812013772990),(1404,1153045214430617760),(1405,3514711),(1406,1108012517093875847),(1407,3210102802481169088534),(1408,37782916796576829731733536),(1409,3210116313278843133972),(1410,32039854985043497856811012),(1411,1153056760510832830),(1412,29319919527907518889558048),(1413,37783433354950489835978772),(1414,1540282755446382662),(1415,19647332235247982129446932),(1416,1153054011731607725),(1417,138000387637410),(1418,1022420481855627428),(1419,3468379744108309430294),(1420,2398355985747843219478),(1421,14020088513050473668653),(1422,1153027619828400290),(1423,12987016787982039588881),(1424,140754200355000),(1425,10367507069170923118624),(1426,15503532167),(1427,68310359903299754909147156),(1428,1787965337157812228),(1429,1531277205727518788),(1430,15839297573),(1431,13154230309),(1432,130305886814344),(1433,136348636086288),(1434,999903583431557270),(1435,846776247426318498),(1436,1022418282630906004),(1437,10330361346455935041553),(1438,170434436251686),(1439,11363487112520941248532),(1440,4612100396326712680473),(1441,15385147574503101579341),(1442,1531305793096949828),(1443,124259109470341),(1444,9297848146914723266684),(1445,990895284665188492),(1446,1711498158918287452),(1447,475423382946137693177195593753),(1448,1783483730447679532),(1449,15200680126069894455316),(1450,4612172457770383466516),(1451,2810165),(1452,936845490254913671),(1453,10805051408),(1454,1116972981131706408),(1455,1711436584052219964),(1456,15385147558010427047996),(1457,13023910283276955811888),(1458,279807093712985204193264795680),(1459,1540278906014556182),(1460,141303955292272),(1461,14765744338),(1462,2531609),(1463,11363577184513824161817),(1464,1153058410314866857),(1465,1265547233580154912),(1466,139103388934308),(1467,3210116312179331506196),(1468,999919526551404686),(1469,999903581619536019),(1470,257506036793998641153001570312),(1471,1153058960070008895),(1472,27808430166941764950343700),(1473,135255903920318),(1474,255176816902271720902354773923619172612774898845237252),(1475,136904701288617),(1476,19647258394216945212899336),(1477,127007552766087),(1478,1445708812874547232),(1479,15839584325),(1480,1121489226686472340),(1481,999903581149773966),(1482,136905707823257),(1483,1108007568553975958),(1484,1126035161672564847),(1485,8855301943827497287845),(1486,1071978770998018193),(1487,29319845686888028388589600),(1488,11806208974137992675345),(1489,923346238124064922),(1490,9298239956233342033961),(1491,1085491218543354009),(1492,1139516821281816738),(1493,113812809744520),(1494,135255904018630),(1495,959382179284066437),(1496,8855301925678172479529),(1497,77380329338910101019656354),(1498,11438134382459358240790),(1499,135254360342726),(1500,138004548583588),(1501,9445840973305092604066),(1502,13208337187768711561257),(1503,1085467027878199441),(1504,936862535100989575),(1505,123314344747336099095494722),(1506,14430126287),(1507,136354408882380),(1508,981897982156210240),(1509,1396143375027191815),(1510,936845490254913669),(1511,1139545960554700990),(1512,1085473625686278304),(1513,7637744768020833730696),(1514,8043699247229109936261),(1515,6494033124651959435400),(1516,1135039063399112876),(1517,981897982156251301),(1518,12987070831176964505632),(1519,208924121587772),(1520,17614096554156082120664081284723015724),(1521,118211393142934),(1522,1711436584052031547),(1523,1126030763626258622),(1524,1117007068609527953),(1525,136353871487108),(1526,8523395679379461947524),(1527,614076294861681134167680811156),(1528,140750441906352),(1529,130881457452319483045068838),(1530,1711436584052072507),(1531,1139545961628704990),(1532,132504104698032),(1533,170437120507942),(1534,168797668150216573936684183442075429158916),(1535,1153054011261960382),(1536,15973802199),(1537,108312969494662),(1538,3468402264857574055956),(1539,8892262985418631422092),(1540,139104395952316),(1541,8043748802220791185540),(1542,1711436585125814331),(1543,1589788262325731336),(1544,13208364209916567142441),(1545,139104395632813),(1546,981902380337037398),(1547,1108016365452378302),(1548,1117025213169180807),(1549,9076798001594171441302),(1550,9445746397716004733073),(1551,139104865722574),(1552,1108012517094137991),(1553,136355616866513),(1554,1153060609002537147),(1555,227806659927749071908292968456),(1556,140754468692149),(1557,127008492609705),(1558,1540278906014343187),(1559,2941239),(1560,77380329338910100013023394),(1561,77380329338910100952621218),(1562,16712081623),(1563,990909025943101573),(1564,139104932954300),(1565,7859209291242790887558),(1566,12987070831177568526368),(1567,1085473625552068770),(1568,1130504673687797908),(1569,74357461301979076122427542),(1570,1080983771162443888),(1571,2398355985747843350550),(1572,999919528229519510),(1573,13758505093),(1574,9127469125),(1575,114362498031751),(1576,113812742217864),(1577,9076838540037124849798),(1578,8855446074960102162568),(1579,8855446084305950998664),(1580,13960265861),(1581,31132238211055851418157078),(1582,959382182505652371),(1583,114855184802308368181993564),(1584,29319919527918515347783700),(1585,77380476935390587122335950),(1586,923346788416626824),(1587,112713230590085),(1588,968389929234120836),(1589,7674638264415596716172),(1590,77380476935391136340869282),(1591,6493974569610130817159),(1592,2040049),(1593,1117012568046706831),(1594,11806479192864883843104),(1595,84122572824711),(1596,1396172512689307655),(1597,421967749342159459622477478531062644752388),(1598,11806208974138261053457),(1599,14698602694),(1600,136905171460322),(1601,14020088513050138124341),(1602,9076798001593970114695),(1603,1153045214564835488),(1604,140752589545632),(1605,18777495616067495370447636007959568390),(1606,1035950524204638342),(1607,828761847977156741),(1608,756688860172288040),(1609,619044376919506660841263349906),(1610,1139534415078654100),(1611,9150598465595194359953),(1612,1153045214564450397),(1613,13154680941),(1614,1153054009718317232),(1615,29319919527919614859411478),(1616,1139541563112169662),(1617,7010550965915685666961),(1618,111225344855152483302244369),(1619,7785255666367503343748),(1620,279807093712985204192258031633),(1621,6198795142532256833576),(1622,828750302635163783),(1623,55617266180320333491503144),(1624,279807698175895011507852148768),(1625,828750302635262087),(1626,309514329740872988338164072470),(1627,1085473625417842841),(1628,6641517000300547833908),(1629,107761266991175),(1630,1468229558783762438),(1631,7674638263316085088392),(1632,16577495204),(1633,846777897163530388),(1634,132506319233197),(1635,15839584420),(1636,462804790350056342200316504162916678811652),(1637,15839584452),(1638,815243901531111464),(1639,14765695124),(1640,1139547611433148600),(1641,16980287681),(1642,136905171460193),(1643,3456759799952514318992593759976812272085516292),(1644,120960709206212),(1645,1153043563351048354),(1646,139104932839614),(1647,58337681405932864185581713),(1648,170430141087763),(1649,1540353673946374166),(1650,1445703314645237782),(1651,4612122917624860639254),(1652,114859759342597481028755488),(1653,1540278906820018201),(1654,1126036811544150194),(1655,169328817643540),(1656,120960574963845),(1657,1878051627853299780),(1658,1153060609606779073),(1659,10330613566177009647636),(1660,1135039062660710564),(1661,25692699239116721896177684),(1662,140753663410351),(1663,1153043562142892182),(1664,1153054010859307228),(1665,940889140318006132845229064284),(1666,120960574963860),(1667,130857387704518),(1668,136905372737751),(1669,1108016365720846543),(1670,15503999183),(1671,1153058959735447774),(1672,1062973768954380456),(1673,1062973769558425768),(1674,139104396001444),(1675,1153054010859184318),(1676,15089819494550180372486),(1677,1040449725517054102),(1678,15385147560759206117436),(1679,981897982155882520),(1680,981897982156013608),(1681,163280832479254),(1682,16980345025),(1683,140753462108350),(1684,127008023019656),(1685,140753663287486),(1686,3023169),(1687,32038674249289998237212676),(1688,222656205463556),(1689,2097401),(1690,2072825),(1691,16711999713),(1692,123709689569415),(1693,1153058410314768537),(1694,13154451527),(1695,137454457438383),(1696,138005421342951),(1697,1062973769558466741),(1698,3210030734989714432004),(1699,139102651064473),(1700,124258572861576),(1701,132505044287624),(1702,2039992),(1703,15101255815),(1704,111225344855152482161532973),(1705,9445818456959444811936),(1706,1153045214430625952),(1707,30830486412040401280090116),(1708,14295400595),(1709,15503753380),(1710,140751515803838),(1711,14295892166),(1712,6490985142511261020656101757517849),(1713,1135039063399170237),(1714,9224385468831423414426),(1715,1108007568822427783),(1716,1585320401457225760),(1717,139104933036257),(1718,77380587633858430155210914),(1719,111225344864159681416273961),(1720,2040001),(1721,84122572750983),(1722,136349710721158),(1723,6789122479188201341073),(1724,12876304794493026664514),(1725,15385147558008279416877),(1726,6124994650490130194503),(1727,262463237744553761983627837444),(1728,210469454010749894714980565017),(1729,10330361346455935025169),(1730,19948161548430509430849540),(1731,19948751844240868136501252),(1732,74357719556396108056346774),(1733,1130538761300140182),(1734,68310360011387797246804053),(1735,16711688373),(1736,6247145584145743035067464222392326),(1737,29319808824936074953621524),(1738,3468379745756368805908),(1739,1008926177124515936),(1740,1153060609002946765),(1741,262470492037476332790507159556),(1742,1139532215585275928),(1743,122113314174702019414401056),(1744,124833028351989302738337814),(1745,130881457479341632779501590),(1746,1067474069577007252),(1747,119687567288493311217205314),(1748,120960574496901),(1749,1022421581635739802),(1750,1396163717401845785),(1751,262474119257666047147430658054),(1752,9076838537839242788999),(1753,828750302635278483),(1754,1396172513494868009),(1755,13208422760010325221414),(1756,2535581007852476998544656895000622),(1757,1860038328989302809),(1758,89464347790445215167488017),(1759,269899643983874462136911577092),(1760,136904701386905),(1761,815249400095998013),(1762,6896247072506069346554818867683349),(1763,15089914069593136472110),(1764,4612122914324849532953),(1765,11806353092076257017881),(1766,1711436585126027349),(1767,122060220711065),(1768,30830486412040402689474564),(1769,18777597050402363529304283675741339692),(1770,18777495598732707710884520403124232238),(1771,14610298723676822290476),(1772,555397317296967189117380466628168664530948),(1773,32154296157679423470242701413088021550129748590636),(1774,807226369962101599172454383657),(1775,13577312602189103489072),(1776,21460868448531279285133316),(1777,1139545960756265150),(1778,8296352310013454361379438493581316),(1779,89464347790445215033270289),(1780,10330361342607443001351),(1781,16846258372),(1782,7305658333200229924999),(1783,342311506039324676),(1784,89464680084053315413131272),(1785,69292256472921256682627201400486117382),(1786,56831393532348856878730946588411346964),(1787,119688268305299409180672066),(1788,1139537714419056815),(1789,9335119953376042066052),(1790,111225344855152482161532969),(1791,12027628455864977121286),(1792,981897982156111924),(1793,32040076422541273087926338),(1794,14905446628856175214636),(1795,1135026966690889852),(1796,1085489568940368034),(1797,132506319167657),(1798,567642165837492077691192826380495274262534),(1799,132504305901737),(1800,192420978090061),(1801,477902286077393007962693566619),(1802,111225344837137533896097839),(1803,76473450421169107798081684),(1804,105015844110498),(1805,140754468438189),(1806,8195034411023809472904516616962080),(1807,7231862348606625349765),(1808,14020088505352482988085),(1809,114859316620739711664037924),(1810,435612606275438937280907693534607654928390),(1811,14905446628856040955950),(1812,8264952076524132671509),(1813,224306815295565),(1814,123709890871443),(1815,26296534932597334115295252),(1816,77380107892385333915156630),(1817,140753462083759),(1818,12618455734966553337938),(1819,9224444023323361837225),(1820,17614096554156082120668584884350394414),(1822,2535563672762512274621039106441282),(1823,6494042131851214160008),(1824,10330320810210796642311),(1825,1008890439170834528),(1826,1085469776657326242),(1827,76472675441733133845823633),(1828,1013402835159793685),(1829,101166412406934),(1830,9445859000900963131591),(1831,77380476935385088490266758),(1832,87046828413307657308610584),(1833,77380587633869975966884002),(1834,122609238278208),(1835,549711876443191222055436730516),(1836,5131994385304842168997379719700616),(1837,67103500285675462232014995),(1838,77380587633858429484122274),(1839,1067465824917815432),(1840,815235105438089240),(1841,140753663434972),(1843,123160269258848),(1844,1139548160517701805),(1845,8302034753247484575879),(1846,633883637795457573870428749979),(1847,10847144917140509089798),(1848,93702598165064095688187910),(1849,4605248180502201430216288426346504338872090628),(1850,8191345248616261517459),(1851,1315084628981489668),(1852,136353267941531),(1853,76171181955672715442585733),(1854,9298239969978848706693),(1855,72544367756494956485935258),(1856,6936754982421592703109),(1857,49570570839711810090344468),(1858,139103388934313),(1859,770030744179842629739735072788),(1860,136349710737540),(1861,1117016417478754508),(1862,1116998822339616784),(1863,1950106469554921492),(1864,4219201763848670492047683966058632),(1865,136354408808652),(1866,1116971880008917041),(1867,74961075454363176883257360),(1868,846844688952788753830834782215),(1869,1393950400484740329232484092813572834941149205),(1870,34155954870289456265691158),(1871,309514329408786528776199782420),(1872,1157562008867749952),(1873,999903581619511438),(1874,9298240001318218866852),(1875,63140865380790449229001785191462027310),(1876,139104932864184),(1877,101165338525719),(1878,16711491737),(1879,337590185197108885240276842839172929011737),(1880,7231902889799566033029),(1881,132506252460252),(1882,1117013667961487564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340a240cb7302a1 0x3582681c2fb0cbe 0xce410782fb1b86 0x35863da879f067a) (w 0x214427083eb18bd 0x317e1008d610fc6 0x94c64b82d7166d 0xcf40d8820f10e2)) (q (w 0x4747438b8116ba 0x317c07783250216 0x4bc461822f098a 0x22441a0890d0402) (w 0x188441d43258692 0x230425b86d90a8a 0xc2464b44b78dda 0x29a41c38b370662))) (q (q (w 0x8bc4388b33097a 0x309a64bc1c31186 0x1c4c708806707de 0x248453c87bb0f8e) (w 0x3cc07c8c970362 0x3a9a3e3c95701de 0xefc416884f1bbe 0x2e043ef8a6d077a)) (q (w 0x12dc4b887c709c6 0xe8c44884c50ac6 0x1c4a3e3c9570386 0xcec70e8151008a) (w 0x268c64b8d030362 0x3e43da879f0ea2 0x1fb43f380ef01e6 0xe9c3e3898913c6)))) (q (q (q (w 0x255c23d8325074a 0x2434100812f000a 0xc961a488910682 0x6d474f80ef18bd) (w 0x11ee29c812f098a 0x33a43bc8c7b1aad 0x213c0a88ceb1a06 0x1ed43cf87511332)) (q (w 0x4bc3f187d914da 0x19e46e18b008f8f 0x2c142dc845308b6 0xe9c3e384e107d6) (w 0x3e42b3847b074a 0x3a7c64f80ef01e6 0xc940da853919ce 0xd044868005098a))) (q (q (w 0x8041a48891025e 0x63c16b80a6864b 0x2d740e1822304a6 0x16e413683fb1256) (w 0x19e4183830916ea 0x3bc1ce85570662 0x29e10088c3045e 0xcf2111c38112ad)) (q (w 0x1d344cd882d0522 0xf5c67b8b030e8e 0x2cdc6158961067e 0x30242f8860b12e2) (w 0x14bc2c78bc30d86 0x6d409788c3098a 0xe062b385630d3e 0x101424c8b5d0861))))) (q (q (q (q (w 0x16e4675859f07f6 0x19e418487ed100e 0x4bc11783311ac2 0x2e0223dc1b50402) (w 0x3abc1c0847b01de 0x25d410084c5073a 0x22440978223036a 0x11ee31586dc8703)) (q (w 0x19ec5b5883b0b16 0x354451d47c78cde 0x1d3423e858f105a 0x3bc67b8b031b2a) (w 0x182459b87c70662 0x25c436185f10c16 0x14dc298891d073a 0x6d409788c30a5e))) (q (q (w 0x1adc3e34c098d3e 0x2bbc5ba85b7166e 0xcc43378679114e 0x1a7c46180ef073a) (w 0x2c0c591889e96eb 0x327c2b18b7519ee 0xe8c1d283a71812 0x25d411181b50702)) (q (w 0x22440978201064a 0x13141a08349121a 0x8bc0ff8a1b000a 0x23dc28388ec8447) (w 0x155c07343258446 0x14e44fa88f88703 0x88c47b83250cfe 0x23bc32f8c7a93eb)))) (q (q (q (w 0x16c415f879f12d6 0x2b445b288070ffa 0x1144229869106e2 0xfac4178b051d36) (w 0x23d45c2892109c2 0x1aac64f85650ace 0x4bc74f80f901e6 0x244a591c4c5036a)) (q (w 0x1e7c4278bb51172 0x2eea45cc7e314da 0xfac70789139862 0x23bc19f88b909c2) (w 0x3e459186e7113a 0x19fc44d80051d3e 0x13144fa8c9f0ac6 0xd3c47181b5025e))) (q (q (w 0x7fc50d887b11ee 0xcfe1928223045e 0x6fc068819d0309 0x23d4654885d0126) (w 0x17c43028281051a 0x226c0778af31872 0x2e041db887b036a 0x1b7c66e83b71776)) (q (w 0x327c2b1833f11f2 0x6d444d84c513ea 0xd3c47183250cfe 0x7fc50d887b025e) (w 0x67611188f7045e 0x1ed474e8dd5078d 0x18a43f688f511de 0xdb45798989106e)))))) (q (q (q (q (q (w 0x33743bd86c10ac6 0x14c447c86df0d3e 0x226c29785390a6e 0x1c4a19fc67f036a) (w 0x9bc3098a791482 0x22745d986d911de 0x3cc07c8b230dce 0x158c66e88f91d3e)) (q (w 0xe941d3833f193e 0x6d433f819d0746 0xd3c09788e3064a 0x88c47b889b10f6) (w 0x131400281ff1436 0x1554745419d845e 0x7fc1da878c83ff 0x15f40e188c1096e))) (q (q (w 0xfcc2de42239186 0x15bc2bd43258bfe 0x12de2c58e92867f 0x15ee13682670c3d) (w 0x108a3bdc13b1691 0x1e362178433090a 0x20de0978e871b59 0x22e60d582b10db9)) (q (w 0x230610183fb0b79 0x27d60fe8ae704a5 0x2e400b83f30859 0x29064958b5d00b6) (w 0x3832573c4b11075 0x2fd466b4b2394aa 0x268c6bd83390626 0x1fb43f3879f0f2a)))) (q (q (q (w 0x38925a4c2fd06ee 0x3a225c2c7b50f2a 0x3ec44880951cfa 0x380c4c44bb581de) (w 0xc543c589990a02 0x131429e8535176a 0xbf44ba83771252 0x2ed44514c09824a)) (q (w 0x16343768bb59812 0x30264ba819d06ee 0x14044c4847d0ad1 0x1e4c020899914da) (w 0x228c18a892b0f16 0x2a740778111020a 0x24a42c684c503aa 0x37d22b4c2fd06ee))) (q (q (w 0x1e4c4cc874f14da 0x30ae4c98c278f16 0x24a42b4889101f6 0x19dc568456986ee) (w 0x13945b583eb1863 0x168c53684b11a72 0xc54495852f0f26 0x3bc08881051146)) (q (w 0x22440ea8a9d0afa 0x30243768569025e 0x13144ba837705fa 0xd4c4bd4569833a) (w 0x3ec0978c2a9813 0x15a637485689857 0x5fc0b68e6b1255 0x30e607081c90222))))) (q (q (q (q (w 0x317e10183fb1981 0x262419d847d1ba1 0x38d264bc4c50a02 0x3a245a4808907f6) (w 0x49445180f501fa 0x14e41bb8929098a 0x335e6e488911983 0x340e07780951499)) (q (w 0x14e44488cd71146 0x25d44ab8dc906ee 0x325a66bc569033a 0x3bc4514d5185fa) (w 0xd4c1bb809502be 0x32a60db8ca882bf 0x2e7e0db82d1173d 0xc526b0cb6d0299))) (q (q (w 0x3ab47148887184e 0xddc66b830f024a 0x6742b482fd000a 0x37461a98e4a9b87) (w 0x221c18a812f184d 0xbf46e18dd11c52 0xddc66b8569061e 0x8b26e1c005033a)) (q (w 0x96412a822d853e 0x37d67568cd69bab 0x10fc19d85f30521 0x34643cc88291176) (w 0x14e4117840b1646 0xa460ce80f505fa 0x268c68e882f1c41 0x3f407a8d510f32)))) (q (q (q (w 0x159c29c83771146 0x159414889890aca 0x2d2428089890ace 0x228c44780f501fa) (w 0x335c2628df50dce 0x372429c800506ee 0x3546092819d1b86 0xcea0afc53902bd)) (q (w 0x57c0ce4e03841e 0x26242b2829082bf 0x3d42628b490a02 0x14e41bb88a301fa) (w 0x1a6450c4291833a 0x346466488bb14da 0x127c24d82910266 0x228c07e80f5098a))) (q (q (w 0x28660ce853906ee 0xa464f785670521 0x190c42883bf1709 0x165c6d385f31c42) (w 0x2ca43fe88290b3e 0x8bc14881331646 0x228c07e80f505fa 0x28640ce853906ee)) (q (w 0x5a405788048523 0x6fc73e81a70356 0x128c5cf43bf8126 0x1b3436783bf10aa) (w 0x223c148888919aa 0x57c45180ef0dce 0x370c29c8dc91aa2 0x335c0ce8377000a))))))) (q (q (q (q (q (q (w 0x14dc0168b0482bf 0x309c5c08567146a 0x4bc4db8b771b26 0x37d444980fb036a) (w 0x13140af8959125a 0x39f2016c569033a 0x1bc4486415f811a 0x14d451d4291805a)) (q (w 0x1ba414843bf8a7a 0x255c37589028523 0x274a148c02d0522 0x2cc456945698c26) (w 0x3a2404a88c107f6 0x1bbc1178a151122 0x97a4e9c02d121a 0x286619d89ef852a))) (q (q (w 0x1f8c1bd879f1b5a 0x274c07d84e31146 0x25d429c84c505fa 0xb40ce8291024a) (w 0x230402c83e293a7 0x7c42f882550b7a 0x384a591c3190d6a 0x69c0708b2306da)) (q (w 0x38607788c30356 0x13f42cb83f31975 0x2540708563096e 0x26643fe884f05fa) (w 0x1f645008a6d0f2a 0x1a3c07784e30fc6 0x14e426283b3038e 0x8bc50a889112ea)))) (q (q (q (w 0x24340ce829113a6 0xa6412f40e1805a 0x264c19d859306f6 0xa6617e8dad1542) (w 0x1e543a8879f13c6 0x138c3ef882d0fc6 0x25d429c84c501f6 0xa4407086ef12e2)) (q (w 0x4bc016890d033a 0x3ab443e40e181c2 0x2622347c02d01c2 0x2664416812f0532) (w 0x1f7c3cf87510f2a 0x3ec27187e30fb2 0x14e4373890b0d1e 0xb40ce84c5121e))) (q (q (w 0x167a016c0e10522 0xb2148c1b30946 0x2452016c0e10dd6 0x2ed425d8ba71506) (w 0x24340ea8377005a 0x22444ab819d12ea 0xa661da8b3481c3 0xc543c7857d1931)) (q (w 0xbf40ea80e11c92 0x24341bb802d12ae 0x386448819d12ea 0x1a3e4ba8cc10339) (w 0x6741bb82091145 0x1a3c04a89750a72 0x386486889101c2 0x6741bb89291855))))) (q (q (q (q (w 0x38648680e112ea 0x826516838303c9 0x165a1c1c6851cfd 0x822347c4e31406) (w 0x22444618a45038e 0xee4016822f142a 0xdb44c9420981c2 0x7041778bd1122b)) (q (w 0x3ec27187e30f2a 0x274e4ab8539098a 0x274a501c4b30cb1 0x38401689750446) (w 0x289a111c19d0412 0x20ec35285290706 0x16942d484631aba 0xecc2be86d9039e))) (q (q (w 0x2dac3368a268707 0x169c258883b0d4a 0x14a62be81cf15f2 0x12544e9ce6d0351) (w 0x230c29481ff0c56 0xecc2be86d9039e 0x20ea294c0e1005a 0x24541e94a278ade)) (q (w 0x21c41d982ed0396 0x28043ca87fd0522 0x255c29c84e30fc6 0x3ec11189710a52) (w 0x67426280e10412 0x10b2070c975005a 0xb43464209880a 0x39a016c0e10cfe)))) (q (q (q (w 0xdec4f740e18afa 0xdbc1d38ac481cf 0x2e0423e856506ea 0x2c0c6ca8c2b1342) (w 0x101c6cd4223825e 0x29546f945298816 0x16e42d88dd4945b 0x3a2409d83fb0406)) (q (w 0xb441e24a83812a 0x14dc5824aa1836e 0x13942718003158b 0x1d7257cca01145a) (w 0x7dc29881670ea6 0x4c406e837506de 0xc5418b84e30006 0xbf452a8a01145a))) (q (q (w 0x2a0c7254b23898a 0x2d406b4a839122 0xc5c1ba81f6966b 0x10145864b49862a) (w 0xb43718956970b 0xad45ea892a973f 0x39641e2804102da 0x355c4388e5b0512)) (q (w 0x14bc29b85910a52 0x1eac27085011542 0x1e744cd8a0115f6 0x24a426283390f32) (w 0x158c0de80951186 0x190a144c5650ace 0x17dc16487df105a 0x22ec21f8b5109c2)))))) (q (q (q (q (q (w 0x3d468c8b291786 0x16c41584ba781fa 0x24ac62f867d0dba 0x5a426d8ba70082) (w 0x69c0d580e902da 0xa241d183a5074e 0x6f4494830f09ba 0x158c26284f905fa)) (q (w 0x25c434f85650ace 0x3f407a80ef005a 0x65c2604289833a 0x10bc35b8609090a) (w 0x3a241fd88c10866 0x65e0de80951186 0x2e7435b8e571075 0x140430984051c6e))) (q (q (w 0x1e744168afb0c76 0x1a7c0de88c30f36 0x31ca5dac6e112e2 0xe8c0d381ab02da) (w 0x32a44388bb50672 0x2c14228849f08b6 0x65c14483eb09be 0x163449480ef01fa)) (q (w 0x285444882fd037a 0x13140ce822f1506 0x25c42b285670ac6 0xa260168b9f0dc2) (w 0x1e7c3fe8ddb0671 0x1f8c500837506de 0x2c1617e84e519f6 0x138c562c0011589)))) (q (q (q (w 0x2ed62628a011646 0x182413a86131c6d 0x1264245883b08a2 0x69c0d5842d02da) (w 0x140471a83a3080a 0x1e643f388290672 0xa2458283eb176a 0x6f404a89290d56)) (q (w 0x2a0c50a889105fa 0x158c262819d045e 0x25c434f85650ace 0x9d60168b9f0dc2) (w 0x224413a81251a05 0xb8c16b826c8513 0xcdc438820f04a6 0x376c245c8c31542))) (q (q (w 0x29841ba836f03e2 0x298617e892919f6 0x21c40fe883504d9 0x20d64618aa10916) (w 0x2bc16480c310e1 0x29044958a3b0932 0x7c1f68025004e 0x2d42013c0a91252)) (q (w 0x1c5c59482c30592 0x6ac0b68169004e 0xe8c1d283a7034e 0x1ff44148a61106a) (w 0x2c8c3d687990e66 0x4cc09882990512 0x1b844b88275024a 0xb42b185670aca))))) (q (q (q (q (w 0xbf40de80951252 0x2a0c50a8891173e 0x9e262819d045e 0x2a82054c8431311) (w 0x39e2061c1b7141e 0x25446186d11cb2 0x30a13acc1f037a 0x29a474840c38946)) (q (w 0x162c25680b50532 0x494061887104ea 0x6f404a88c30152 0xbf437089710513) (w 0x376432143ed81de 0xdd4164831304f2 0x3d468c8b2916a2 0x28043f6879501fa))) (q (q (w 0x9e63f4882d0fce 0x1b3431482750179 0x16c42ec85d70822 0x10410f89610d0a) (w 0x1e7c19d820f04f2 0x6f449489890fda 0x25c41d383a50746 0x9c1f686e1032e)) (q (w 0x8bc50a82fd01de 0x2a0c5cf858d033a 0x199a05ec02d1122 0x11fc1f08641105a) (w 0x22ec34e8ba712ee 0x346401686ab098a 0x2ca45a882c90016 0x2e0ce80fd01ea)))) (q (q (q (w 0x184c13a858b1739 0x196c0db85c910e2 0x1ed4405851f078e 0x2cac6ab87e30fb2) (w 0x65c005843b0a62 0x59419a858d01de 0xb241ba84c50eaa 0x3f407a8b2916a2)) (q (w 0x4cc13c8b0d080a 0xe9c3708971017a 0x2e7c01683ed074a 0x24a41178a1505fa) (w 0x22445418027033a 0x127c41882c28017 0x137c3838435086e 0x2ca45a882c90016))) (q (q (w 0x25c405e81331a32 0xfb41d283a70dc2 0xb40ce80f501fa 0x2a0c1178a151252) (w 0x2e0138b9f1122 0x35f205ec6e10059 0x2bc19b8b0d041e 0x2c8c49587990fce)) (q (w 0x4cc43881050222 0x2a40618289024a 0xbf404a8929045e 0x1e046c9896e8187) (w 0x5962628375077a 0x59467d83eb085d 0x1f9c3fe8b0d080a 0xbf426280951252)))))))) (q (q (q (q (q (q (q (w 0x34ba13ac3a7074a 0xc5418b800106ea 0xe9c13a8a551646 0x2f44b880c3074a) (w 0xbf45cf80270016 0x8bc4488a83142a 0x2e494802d033a 0x1392013c6ab13f5)) (q (w 0x5343a48a01176a 0x3ec494822f098a 0x6d42b28567033a 0xb45cf80270016) (w 0x26da05ec00b025e 0x1aac4fd80fb036a 0x2c05e8b9f025e 0x255a005c02d033a))) (q (q (w 0x102c57f40bd8702 0xe9c6bf40c3843e 0x154c4ab4275874a 0xa266448a2684f3) (w 0x343c30d8d99096d 0xe9470242c38d3e 0xe141d683d4886f 0x7960e381e5072a)) (q (w 0x2f605e82790511 0x255c44882798392 0x19b43158eb48513 0x2bcc1db86d70db2) (w 0x230c35e86c10c12 0x2eac21743958d3e 0x2244744808907f6 0xe542af854b1076)))) (q (q (q (w 0xf562b1800b005a 0xa645798e1b04d9 0x6f41ea843b99fe 0x2c461802d0ac6) (w 0x391432843d59122 0x203223fc38b15e6 0x17f423f8c251c8a 0x1af430484b688ff)) (q (w 0x1b5a1cac69f072a 0x3a2405483a318be 0x157c25b843b024a 0xbf40de869f072a) (w 0x230c016819d07aa 0x1af21eac8910016 0x147e30483f31bd6 0x2c0c5c085170a7d))) (q (q (w 0x12a40d8883b16ee 0x30742d388710962 0x24a435584c50ac6 0x154e4ab81c3025e) (w 0xef43f687951325 0x3ec6ca89890152 0x154a328c12f05fa 0x194407d89570aae)) (q (w 0x1e041ba89928aa7 0x2f0c1d283a714aa 0x159c4d08b810e92 0x154c333c1b519ee) (w 0xb4262812f0ca2 0xf5407d800b1252 0x1a8467a469d833a 0x169c25884a91076))))) (q (q (q (q (w 0x155c4ab81cf0ac6 0x9dc1bf46d192ae 0x264c51a829506be 0x1fb43cf87950676) (w 0x4bc36889890152 0x2c01686ab05fa 0x1a74486819d07aa 0xac416a89d286ff)) (q (w 0x7041cb8e0907a6 0xecc5e786850db2 0xf4a368c8c30ac6 0x6bc0d983a31d1a) (w 0xe5c3688d950152 0x24341bf82fd025e 0x2c1ea80fb0d3a 0xb2005c02d033a))) (q (q (w 0x223a054c00b0dbe 0x2bcc360437f972a 0x1c1e2c58bba87ab 0x1cce07481691925) (w 0x1afc6ce860b0e0d 0x21dc34f8af30d82 0x347c6ce851e8e0f 0xedc66e85830b16)) (q (w 0xb44f0867f0e0e 0x199a383c0a90016 0x194407d8005098a 0x14fc6754667825e) (w 0x2bec27284e30a36 0x36b43cc879d1402 0x199c33f88a70746 0x1c1c07d86510ac6)))) (q (q (q (w 0x1aac0ce84c5000a 0xb6054800b005a 0x1fb436087951229 0x13144f184ff0a5e) (w 0x4cc06140a981f6 0x67652e84e28187 0x1754107840515fd 0x21d41d6453f8bae)) (q (w 0x1b5424988a68ca3 0x27ac69947078d3e 0x2cea421c6ab1063 0x6cc6c149158366) (w 0x20de07d8836936f 0xcea4e9c5211c01 0x4bc4f0c2fd1d0e 0x1d4e3a98166944f))) (q (q (w 0xedc1c48e1b1775 0x2e3c2704a41914e 0x1d4e3a987b894bb 0xeb23dcc0fb144d) (w 0x2a2450e83d10502 0x73c2d24a2783a6 0x29a6141820c94c3 0x9b2541cd1315a9)) (q (w 0x148441d4a89816e 0x2ea450e89dd08da 0x229c65087070c52 0x2c164618875075a) (w 0x16d401a86b7031d 0x85458b4b2b8b72 0x1a145824b3b8266 0xfec0888b2a960b)))))) (q (q (q (q (q (w 0x16d46fd85b89657 0x1aac4fd8b04971f 0x24aa582c84312c2 0x82c2dc4b9f80fe) (w 0x1742ec4ba787f6 0xfcc4068bda9757 0x16dc2da86a1187e 0x17f456a8c250ce2)) (q (w 0x2ea43148ca0901b 0x18a42eb4ba98ca2 0xfec1018d5a976b 0x2f56461880c979f) (w 0x3a2457f83fb1a79 0x12dc718812502ae 0x23dc17e88c3038e 0x21d450e86090686))) (q (q (w 0x237c44884c5042e 0x21d65ea89690016 0x21d44618a271121 0x1774406897090eb) (w 0x794448480d9186 0x203446f8a151186 0x27ec4218b0510ea 0xd6a0f2c3970d56)) (q (w 0x20da1adc22f061e 0xd0445648758746 0x233e1d588ce915b 0x1ee2513c6091439) (w 0x25a40f288f7042e 0x10aa3dcc8431252 0x1014256824100ca 0x172c43883eb03e2)))) (q (q (q (w 0x204448a84e10662 0x1dac3ec82fb0cc6 0x2ae458b87e90e8e 0x255c09782171312) (w 0x3bc6148ae51076 0x11b4297880d098a 0x14bc6028391143a 0x230c17b43918722)) (q (w 0x1ee411783910ac6 0x23da17bc1e51086 0x4bc0544391915a 0x237c34f83910da2) (w 0x9c42181e505ee 0x264a013c397160a 0x2a63ae8a351cee 0x1a1413682671769))) (q (q (w 0x99e1f98aec83cb 0x9e42180271219 0x1c9217bc60504d9 0x29441d439185be) (w 0x2960c4818f02da 0x22c5cf4605983e 0x1c9630e8d0a8da3 0x1962327c6250c9d)) (q (w 0x19ac541475d84fa 0x1ee637985fd0cd2 0x206c67083a503bd 0x7cc0fa879f1b6a) (w 0x1314271819d0fc6 0x1a32406c21705fa 0x16da3dcc6f30f72 0x19c46118d110eba))))) (q (q (q (q (w 0x17f436286bf0a96 0x344413e85b68ebb 0x308c327883a9087 0x19c44da855f0a96) (w 0x1d741cf8af31a22 0x1b843dc88c30bfa 0x1d761da8e188c9f 0x34a146c28d0309)) (q (w 0xa8c17a47b9895a 0x10a456c0d901a6 0xf02021c76d0fce 0x2cb452d4a358f5a) (w 0x147e28f860908ce 0x59252dc6a31545 0x1eb43fe83c5074e 0x1d4c1f7416586de))) (q (q (w 0x1394001813101ba 0xdbc0b28a01145a 0x318429b8d9305fa 0xe17e8abb098a) (w 0x2be42718ac509c9 0xe9471c41659402 0xf141e38691074e 0x78630481e08ea7)) (q (w 0x3652541c5831a41 0x274c3604aa3836a 0xdb466e87071162 0x1a7c6e583c70746) (w 0x5424e9c1b50cfe 0x1e945794abb80d6 0x296c3624ac58d82 0x389a52dcaf30d82)))) (q (q (q (w 0x25a43334ae5857e 0x152c6b64aed804e 0x1e9441d84b7114e 0x1a1434f88c30a3e) (w 0x16d228fc5b11a1a 0x152c2af85b717b6 0xa6413646b78d6e 0x182474484b71a7e)) (q (w 0x230c3618b2b0c16 0x16c468686b70d3e 0xe7c68846b7837a 0x22441cfc6b70d72) (w 0x25a42d8851f0cce 0x34d4262802711ee 0x199e30a8dd28a3f 0x25a417e80c30005))) (q (q (w 0xe01384c51252 0x5943d687fd0ea5 0x364c001856705fa 0x25c4166892912d2) (w 0x258426288f711be 0x9c3278d350a3e 0x12d404f84728007 0x59630483f30abe)) (q (w 0x20342c88eab162d 0x2441ab82fd042e 0x6d40db889110e2 0x24a44b483b90006) (w 0x258426288f711be 0xe69a80270a3e 0x25a401385530511 0xc28fc9570dc6))))))) (q (q (q (q (q (q (w 0xe52001cd3511ee 0x16c46868c1f073e 0x34d447b80fb1122 0x6dc50783c6873f) (w 0x21c41b684a30aa7 0x307c30481650d86 0x1a7c2b1858b096e 0x8fc3cb8aca8d73)) (q (w 0x85c17e831106ea 0x20360f983128f2f 0x1eb44cd8a551596 0x283e10b82fd0f56) (w 0x2d4412181f31565 0x6dc1d283a700e6 0x1e5c50783c70782 0x30c59487090e52))) (q (q (w 0x25842ee82fd042e 0x24a44b484c5073e 0x9c3278971059a 0x3ec07a80fd11be) (w 0xe7e69a88f70006 0xe7c4ab86e304f1 0x23dc00180fb1122 0x14ac26d40039a6a)) (q (w 0x15fc62440eb81d6 0xe7e1ef84c884f3 0x310a1cdc5890735 0x146c243df8d12) (w 0x136e1ee8d568993 0xb62295c387166d 0xf746d742d9868e 0x193e3378a3c868f)))) (q (q (q (w 0x14a2394c5e11b71 0x1bc41c143dd87ba 0x14a62f186668707 0xea2333c4cb1b25) (w 0x1c73843a98766 0x1f1e33a87c68f2f 0x2dd21bec35f06f9 0xe7c6644a0f99ba)) (q (w 0x28f60028c96873f 0xa9a559c39d12f1 0x7b432742a7837e 0x193e0828e7483db) (w 0x1f1a1d4c6ef0751 0x1a0466847c7876e 0x1bd637a8af495f3 0x229e4538df91ad9))) (q (q (w 0x90c34880231ce5 0x1dd43fe8ce1047e 0x1f8c3ec8a010f3e 0x85c26284e30cce) (w 0x158c5204b058bba 0x2cb61a58a6e9657 0x2cde2fe8d4315a9 0x372a5bace870679)) (q (w 0x1a8c17b4b9f857e 0xbde57986c10d8a 0x189625586250cad 0x23d232bce8504d9) (w 0x1cca360c8ef15f2 0x34d457646c582da 0x1cce69a889112ae 0x23dc399858d0a3d))))) (q (q (q (q (w 0x1b84161451f9a6a 0x1cce67e82f68587 0x16d2576c6710d85 0x62257cc6091746) (w 0x3a243138111183e 0x2be425b82991532 0x3a1436281e50716 0x6f446185b10d0a)) (q (w 0x11fc60f438b8d3e 0x11fe461891d0dc2 0xeec1de86670ea5 0xa643ca848b062a) (w 0x67425b87e303e2 0x24a4297855f09c6 0x34d426282fd12d2 0x59474a419d804e))) (q (q (w 0x24aa1dec4b70d72 0x19ac62f8e851512 0x6ac15886dd0917 0x193c14c88350746) (w 0x1a7c0de88c3033a 0x1ff43cc87ad012a 0x30c59187e712ee 0x2584117892905fa)) (q (w 0x137427c851f0716 0xc23f8971077a 0x9c47b8957098a 0x170c280419d9a6a) (w 0x1f9c0ce81250676 0x8bc4948b230f32 0x255c1c589610186 0x147c00189690d3a)))) (q (q (q (w 0x9c17e84dd09f2 0x6762628d3511ee 0x6742ab86e30729 0x12a4008419d9a6a) (w 0x2fcc3ec43958962 0x30bc2e5447f8fc6 0x16dc1948e168a3f 0x19ac2fe8ad5166e)) (q (w 0x394c60984b718da 0x25c4370869f1186 0xa22194cd35033a 0x189c5ce45cb825e) (w 0x1b8c2e5469d8b16 0x8c26445cb92ae 0x177435cc243047e 0x10ec35b8961042e))) (q (q (w 0x6dc3ba839d077a 0x138c63087e3035e 0x1ade44882cd1186 0x14ac05d83b71725) (w 0x11c40b6860b1076 0xef40c781890d86 0x14bc089839d037a 0xdaa05dc69f1186)) (q (w 0x5de1da830702ee 0x20ec69f838904da 0x343421e8267096e 0x230c2ee89610b62) (w 0x5dc41d47538d3e 0x10f4133838904da 0x230c2d88d3f1a1a 0x2ec35b41778d3e)))))) (q (q (q (q (q (w 0x49446f819d098a 0x4bc44881330262 0x9c1948d350b96 0x6dc3ba86b88d6f) (w 0x13142718b050fc6 0x258435cc217059a 0x158c05d875302ee 0x4cc44885cb0d6e)) (q (w 0x25a4092812f0262 0x34d446f819d1252 0x14aa2e5c329004e 0x369419886090f8e) (w 0x6f4089820b0d86 0x14bc05d8e89073a 0x278c05dc69f1186 0x2a8c4488329033a))) (q (q (w 0x8fa35bcd35004e 0x258410b88358bba 0x9bc13b852b1a7e 0x1dc440386911476) (w 0x1d343a883a5074e 0x6d467b8e2f0fca 0xb34461892912d2 0x338453e86b884ef)) (q (w 0x1f643cf89991016 0x85c26284e30fc6 0x1d4c05d817712c2 0x159c2b282771122) (w 0x24a44b486b70ac6 0x34d446f869f033a 0x9de2e58329004e 0x9dc2e5c7a312ad)))) (q (q (q (w 0x224213bcd35033a 0x230c09786b785b2 0x1ada35ccd35033a 0x67401388c31546) (w 0x2b235bc2771a6a 0xb4455080c70092 0x10bc39880651666 0x163c5e187350f66)) (q (w 0x1d343a7840507d6 0x33dc5818b771702 0x25a42628891036a 0x230c16c85671252) (w 0x9dc35c819d045e 0x34d435b80270652 0x12669a819d0b96 0xc5a063c16d034d))) (q (q (w 0x1b8c05e419d83ea 0x198c57f40bd92ae 0x21b213bc12f13fa 0x25ba16cc4190452) (w 0x327c4cc85310ff6 0x1c72194c4c509fe 0xca43f683d70ea2 0xca609784c509fe)) (q (w 0x120603881b10901 0x37ba2e5c3fb085d 0x1c74270859908a6 0x26e43a387d90ff6) (w 0x1c1c1d18b2b098a 0x30a433f8c45117e 0x1a7c525852f03c2 0x166601381b50dbe))))) (q (q (q (q (w 0xcf40a882390c79 0x1ec44cd871f105a 0x184c1e287ab0f5e 0x158c66e8ac70746) (w 0x1b7c33f82cd193e 0x3cc2cc812f036a 0x9c38784c501f2 0x17c434f8a4b0a5e)) (q (w 0x166636f839d143a 0x21dc68f858b1481 0x1a7c61481e10b32 0x2caa2ccc6df0cfe) (w 0x12235bc6df0cfe 0xc69d80030b32 0x327a2ccc6df0cfe 0x4bc525852f1656))) (q (q (w 0x1a7c2628879036a 0x1b7c33f8003004e 0xc5968599112e 0x114460f87c68b33) (w 0xf5c36e843f0c56 0xc1c020826d076e 0x158c2b385651256 0xca45158979065a)) (q (w 0x81c105897106ba 0x6d41ce8bef0e1e 0x1a7c02480ef1122 0x25a400180270772) (w 0x166446f88c31252 0x14ac25b8e328653 0x2e3455046b99186 0x11ea398c1b70946)))) (q (q (q (w 0x203a23dc58b076e 0xef40bb47538c26 0x1e8e041815a82ef 0x1664387817712e1) (w 0x1db20bbc003004e 0x3514015824519e6 0xa9417a47b1898a 0x24406980d7013a)) (q (w 0x32c424c84a310e2 0x25842ee86130562 0x28e23e3c97111be 0xbec36e833b0746) (w 0x3fc27048bf8cde 0x26644058ce114fa 0x1db43b58a011336 0x22fc19881f1047e))) (q (q (w 0x3bc26287b10f8e 0x51c494830f0772 0x177410b82cd037a 0x3fe4b888df12c2) (w 0xbec3b58ac30661 0x1ee23d8cb171572 0x181404e87b9816a 0xfec1058e1e8c0b)) (q (w 0xedc05981ab1d12 0x21c404886050a56 0x1a7c1de80ff036e 0xc0de839d1186) (w 0x9c4b8804901de 0x25c419481770176 0x166401380030e1e 0x16c43138c808177))))))))) (q (q (q (q (q (q (q (q (w 0x177435b87b081ff 0x365c07f894f042e 0x4bc1ce8c2903c2 0x1a7c07784c5110e) (w 0x255416686df1166 0xc59680270e1e 0x2ec4ab88d50092 0x19d41ae832c8007)) (q (w 0x23dc1dc839d1496 0x224407d8557004e 0x34d4001804901de 0xc2c682888177) (w 0x1b8c05d81471a6a 0x26e43d540038006 0x1c7c74c40bb9b96 0x1ebc0bbc99b1332))) (q (q (w 0xb0c4b042898f56 0x205c2ef42c39a6a 0x18bc16180c31a32 0x2c494822f098a) (w 0x12400182fd12d2 0x13741c5400b9a6a 0x3ec44884f90006 0xb0e69a804911ee)) (q (w 0x317c1fd8e4f085d 0x230c21d8e890276 0xca634f81bd012a 0x18145e1873110e1) (w 0xfb4579826d0ace 0x25a407783a3076e 0xc04a88c31252 0x12407d8891037a)))) (q (q (q (w 0x122a1c5c0271a6a 0x69c0d588b902d2 0xca40cb82990716 0x25840618d19077a) (w 0x131427c869f0586 0x6f4461892901de 0x255c001802705fa 0x12447b80fb1122)) (q (w 0x23dc0058d3512e2 0x65e387800b9a6a 0xb0e16482bf0f01 0x19e418383b70cad) (w 0x8041de8331141e 0x230c02480ef073a 0x25c469a8003004e 0x34d44ab800b032e))) (q (q (w 0x7542c680bc8017 0x12407d88910016 0x9e69a88f71a6a 0xc01380a70015) (w 0x32e2001cd350092 0x358418b400b8276 0x532013c3010252 0xfc468f4049931e)) (q (w 0x1b7c56240a78822 0xe464a40bd8d3e 0x16c41fb8abd171e 0x65e5b1859c8253) (w 0xc0608684d3149d 0x1674194c9830299 0xef65d489dc8717 0x2af45c780390f6d))))) (q (q (q (q (w 0xe5c2d8855d07ee 0x4a449e43ed835e 0x2b941e241298006 0x47c0c7443b8786) (w 0x2d40d5448b8132 0x177e2d88abc8b33 0x18162a385591075 0x2c82150c2a104d9)) (q (w 0x2d1a32bc34f0dee 0x1c3e2d886b78406 0x1a14371857d114d 0x19cc67a47b18d3e) (w 0x120a3dbc54f153e 0x4344954483821a 0x1bd446187b08f8f 0x157405e46f58aae))) (q (q (w 0x33dc4ab89331166 0x22c205ec003025e 0x1c1c2c18d970d16 0xf1a345c6df19ba) (w 0x1ec61ba831b04e2 0x2d2205ec6f50179 0x1d7c3b282210002 0x255c0da87b116a2)) (q (w 0x295411785bf12d2 0xe943a787b30e92 0xbf419d8dad074e 0x2f43a3899b0dea) (w 0x1f043f84221825e 0x132c026854108ee 0x140c2cd8d690b3a 0x6d466e856309fe)))) (q (q (q (w 0x1bd411086810d16 0x201c6d6833b0746 0x1d4452a899b1332 0x1aac05e87490e8e) (w 0xbf409785bf0006 0x2f469a890c817b 0x8861a78b20817b 0x2f432b8cd31279)) (q (w 0x34d447b40bd8006 0x22ec31f40bd817a 0x159c2b28af10caf 0x140a345c825000a) (w 0x17c4345859d08ee 0x25c416683c712fe 0x22543c087c30d3e 0xe941d38437042a))) (q (q (w 0x2cfc6d6833b0746 0x266441687b3100e 0x1d3c3a88a551336 0x33dc3a487470e9a) (w 0x24340948957036a 0xc4b4893d11be 0x25ec17e812f0b7e 0x1812094c0bd06aa)) (q (w 0x27ec34283bd0e0e 0x1d1c4cd8dad0746 0x24f446183b90d56 0xfb40a642158006) (w 0x4bc001893d042a 0x2bd210ac129017a 0x4a410a83ed8dee 0x1b7c3d989d28253)))))) (q (q (q (q (q (w 0xb344768cf70e9e 0x238c1aa86c11d52 0x232447b812f0b7e 0x23dc1f680bd0252) (w 0x209457840bd8252 0x85605e88908253 0xf563d2855d07a9 0x1a7c001888310ee)) (q (w 0x2f605e82150dbe 0x113c00b801b07c5 0xf0210ac40307fa 0x11c26d43ed8622) (w 0x11de0968aba87fb 0x157435084d115d1 0x24f42ae8cce8d17 0x1a8605e80ef0006))) (q (q (w 0xf920efc1f303bd 0xfc426984d1089e 0x13c4208841907f2 0xf9a360c4310866) (w 0x134c2ec8afd03d6 0x13dc01984270cee 0xce34086c109e2 0x77a11ec1f30479)) (q (w 0xf520efc00505fa 0x189c10a43d58d3e 0x14042b383fc8d83 0x183c13643fd89fe) (w 0x20ec579897d154e 0x14fc68686cf0c52 0x19ec261867709a2 0xf54342869f149e)))) (q (q (q (w 0xbf409780ef1186 0x2ab4001893d017a 0xf5626584fe817b 0x14384873b0201) (w 0x183e0df8e468a7f 0x1a8206dc0db0a7d 0x2bc06946a1955a 0x118424480168deb)) (q (w 0x1cee0998bca8def 0x293a328c6510e0d 0x2db467747658986 0x3bc3b247a5829a) (w 0x91e123814c8ecb 0x147a3e0c12f1229 0x147e57f833b0cc2 0x34aa330c2770cca))) (q (q (w 0x1e7c2f647f18766 0x198609786608bdb 0x113c1f34817842e 0x209602d81aa889f) (w 0x13c40ad84d3194d 0x4dc1f148779b52 0x36a443b84f70276 0x9b243bc1150aba)) (q (w 0x9fc17a42df85be 0x229e209842e912b 0xf1c1e182c9086d 0x2f345ac87c89167) (w 0x35e42a048bf837e 0x245603789528a83 0x348248ec11509ed 0x16ea4c7c4b5095a))))) (q (q (q (q (w 0x2d45c949d38cee 0x19f41908d0493bb 0x19f609887a08643 0x22ca3d0c0451651) (w 0x21da4fec77d1c4e 0x3c438b4877837a 0x12b459a4a0f81ee 0x1cce3708732943b)) (q (w 0x380a51cc3f70859 0x29065a882530cfa 0x292e0f481ef1579 0x2daa53ec11911f5) (w 0x1542144aa389a2 0x19f463c4aad8866 0xe9421b8b510e26 0x12ac25980109577))) (q (q (w 0x4b420585029587 0x1e262668788958b 0x2b56096840b0e29 0x202c38a83350b99) (w 0x17361678de6866b 0x1c5633b866d1841 0x5122d9c5b30661 0x1be44864ae580ba)) (q (w 0x15d428546f98de6 0x2bc6267850a95d3 0x53230ec61d1759 0x8444794af981f6) (w 0x2c162f88c8291e7 0x1e7c3ca81df0625 0x29f42774b2185fa 0x1841154a7d89ee)))) (q (q (q (w 0x2a9a591c5d70baa 0x2312553c6690cde 0x34b431f48c58dc6 0x16dc1428d109657) (w 0x15ce2b98c86965b 0x2b8e60a800315c5 0x2ba259ac68717ed 0x15dc1c04ae98d0e)) (q (w 0x1a7c2b043818df6 0x942744b378d4a 0x201c3a880f902a6 0x2a8a274c7fd1402) (w 0x106c6834b498a92 0x840a6441b8c4e 0x102c330402182a2 0x8438b4b59843e))) (q (q (w 0x1ebc4cd871f15d6 0x3042ce4b638f56 0x26e43a387fb02a2 0x1e840a840c1825e) (w 0x1d44575833d0042 0x10fc25088070f3e 0x2d443c080c10ace 0xf141bc8371057a)) (q (w 0x3060978ce70786 0x54425080451b35 0x2bac19e85670042 0x266c4dc871f1416) (w 0x3043d587af0f66 0x311a060c12f19ce 0x15d46f147a1886e 0x1a7c36149b98d0e))))))) (q (q (q (q (q (q (w 0x2e363408bac96ef 0x298a5c9c09110b9 0x20321c2c6a3070a 0x14cc21f46a386f6) (w 0xaf415f8738901b 0xf941f3850a857b 0x298e4ff818e8e73 0x2e8e34d86990e51)) (q (w 0x16f25d4c3770781 0xc540f8865f160a 0x176218dc3770636 0x38020f5c1eb03de) (w 0x33e2582c5850afe 0x7bc0f482631a6a 0x2cd20f7c8c318e2 0x155453f42638aea))) (q (q (w 0x3d407e813494ff 0x12546c4413585fa 0x12460d586870922 0x12560ae8a9d06ad) (w 0x11fa3a2c0f50e89 0x131474f447f8746 0x2cd65ab8cea953b 0xf1a2d2c5510b49)) (q (w 0x35525abc2d10362 0x53a5d6c6f1039e 0x4f453a4bb5808a 0x2f5629a86b29797) (w 0x22cc5f7c379086d 0xf943438bb697e7 0x1c4a5dbc1ef07ce 0x27fa5fbc0f301f2)))) (q (q (q (w 0x18bc5684c138166 0x110c60ec3e307d2 0x2740c24c2183de 0x30863558c20984b) (w 0xfa46108b8f0fa1 0x7bc117830f07c6 0xf9c1f184ee984f 0x24c2604c2983de)) (q (w 0xf8c3178429085e 0x7bc221844907ca 0x30a42a88c270f92 0x309c5718c1c984f) (w 0x1124221844d176e 0x1a046294c1d83de 0x2b8c09084f2984f 0xf9c1f18c210fa2))) (q (q (w 0x110c224844d176e 0x2b8e60e882103de 0x2b4260ec65d0a01 0x30862148aa99552) (w 0x119410680310859 0x30a656885b5050e 0x30ae08381170fe9 0x145648dad0e7d)) (q (w 0x38637480e0985f 0x3114621c01115c5 0x12c469c801b188f 0x31b603d86f49893) (w 0x2cd62628b351325 0x31ce35a89e7122d 0xc6432f86650ba1 0x6dc5d043198f1e))))) (q (q (q (q (w 0x29544d18e228ba3 0x2e8629d859e8f1f 0x4bc511c2171445 0x321e1fb88fa98f3) (w 0x1ff25e9c1d717a5 0x2db40a84c938f1e 0x2a4a5b6c12f15c2 0xb3441a4c87990e)) (q (w 0x28461bb8a10906b 0x143264ac4cf09e5 0x314a249c48f0926 0x15240084bab9756) (w 0x134c62e4c978ab6 0x32661b988f298bb 0x12921a3c47d068d 0x18f432085f31b4e))) (q (q (w 0x1efc41187d70bf6 0x8dc23e8ddd0f86 0x338414a8501042e 0x1cfc6178789099a) (w 0x8de037806b025e 0x1e1c0968e4105a5 0xa4c53c87370e26 0x193a169c3c70786)) (q (w 0xd940c744a5837a 0x286419c4365830e 0x8cc423815a8c83 0x15b4450423380ca) (w 0x193e2c082148adb 0x13c23c3c64b0865 0x100c70f47c38a92 0x208e2a885a28faf)))) (q (q (q (w 0x211e269810f09e1 0x280a50cc5b11901 0x2e4c43d46078c0e 0x42501c1b7036a) (w 0x3802605cc0b081e 0x30be290848708c6 0x16c4650c3fb15a1 0x32ee088815a9973)) (q (w 0x330609f81391041 0x16a2664cd3511f1 0x50439c45a9832a 0xd5239ccbed0286) (w 0x1c043464cd1827a 0x33ce6b888f699af 0x2c1e33f8b0702f5 0x211267ac9ff07a5))) (q (q (w 0x1aca422c8511b46 0x2e8e14786b51746 0xe7a421c2811085 0xc0c4794cf98fb2) (w 0x33ee2c483a891e7 0x33fe4d4865d18c1 0x340e24d849f0fc1 0x126c3f04d07898e)) (q (w 0x343e1678dbc9a17 0x6a2327c5870c9d 0x5b47004d1382da 0x1fac16e89fe9a5b) (w 0x335a3f5cb1d0382 0x12cc64e4b1d8d02 0x335e2ff8cca993b 0x208269dc3290b3d)))))) (q (q (q (q (q (w 0x2c4d74d438282 0x20c06780771042 0x17a203bcc2f019a 0x304c0d440cd8cee) (w 0x4f445040cf879e 0x26be73f86dc8bd3 0x38024cbc9b3132d 0x151447649b38952)) (q (w 0x26ce47684631366 0x304e2448485132d 0x302699cd3311ed 0x1a0c2f44d51836a) (w 0x2bc63418af08bd3 0x18b26aac9771475 0x3440d086dd1972 0x2640c283a1112a))) (q (q (w 0x6fc355800b02aa 0x4440578ae28343 0x6fc0ad8a31020a 0x2a3c5c881a08743) (w 0x21ec1d0800b0222 0x238c66481b51406 0x1b9c47a867f19e6 0x6a20d0c1bf11ee)) (q (w 0x61404e80cb0eba 0x159c41786b506da 0xac0778d45193e 0x28044d184e109c6) (w 0x6fc0d0859f0ffa 0x23942a488e9098a 0x145c617852f1136 0x130447a85270a4a)))) (q (q (q (w 0x12646648e010dce 0x16342318d3311ee 0x28345ab40cb9366 0x19dc2da41a18522) (w 0x31cc2f88a9307ee 0x21ec5ca81151192 0x30c20d0ccc90342 0x45444aca9307ee)) (q (w 0x28363178cc90d56 0xa6c2fd85c10675 0x20b431f8ca9103e 0x1ca439b879f1346) (w 0xe9c40387fd1002 0x4bc060829119ce 0xde41b88a0d10f6 0x12b442e82d10342))) (q (q (w 0x14bc24c88f111ca 0x112c2b0847511c6 0x33cc33f84630196 0x332435589b30b1a) (w 0x1b9c47b40c191ee 0x100c06641a19a66 0x1dc0ad800b15be 0x6d442e887b022a)) (q (w 0x23d406081af036e 0x32c22585610342 0x1aac67988e308c6 0x26cc2c688f71992) (w 0x1214578856080ef 0x21ea060c4630896 0x34c2065c1b50bd2 0x2c045b088b30be6))))) (q (q (q (q (w 0x6fc04c818506da 0x23a437388f50982 0x1d4467b80ef192a 0x167c40387fd0f6a) (w 0x34cc297849911e2 0x142c09284250a4e 0x7c2f4887b0a46 0x226c4508141089a)) (q (w 0x33cc47180cb1ace 0x23ac0608e010d06 0x1aac4d9858d00ee 0x118c61788f71992) (w 0x30601583da80ef 0x138a065c6870ca1 0x32a066c4e10182 0x302c28640cb8dca))) (q (q (w 0x73625e81cc8343 0x329a226c5751189 0x1a1c3e945c18116 0x143450f8d428bf7) (w 0x18842c285fa8ca3 0x1f4e2108d1a8bf7 0x207e269810d1a09 0x231604084131471)) (q (w 0x33626285650199 0x30da4d9c119175d 0x37c1f24a0d8232 0x37e57889cd0f52) (w 0x35256fc1431a85 0x27fc5a540d5815e 0x318a5a5c2db1156 0x1bbc5ff4baf8d4a)))) (q (q (q (w 0x35b41578ac697ff 0x2922617c69f0dae 0x30de2678cf101be 0x224a653c5b11d09) (w 0x356a678c8e106a6 0x92c12685d9084e 0xa82213c6810b62 0x31b2150c36304fe)) (q (w 0x26c2394d1b896a 0x11646f7409b87fe 0x2afa1ffc4e509c6 0xa2c198445989b2) (w 0xf8a239c2070b6e 0x1fba55fc5b9168e 0x2afc10587ef95c6 0x2a3626a8a8c957f))) (q (q (w 0x245a698c11d007d 0x37c44a447238e46 0x4743f74d3391a6 0xc4424d438216) (w 0x21bc5d84d579106 0x85610a85b490df 0x2ec649e80031295 0x11ae238846b1995)) (q (w 0x10641f98e5f1995 0x35762d8868115fa 0x10ba6b0c7db0419 0x28ea6b3c3e507c6) (w 0xf0c35a829308ae 0x115e6748bf5078e 0x2b8a6b6c4771651 0xccc105832d0612)))))))) (q (q (q (q (q (q (w 0x40c5da833c9af3 0x1cf639e88b71652 0x2ed619c8e6f0675 0x35f62a1854d1075) (w 0x131409788030679 0x35fe0b581a89007 0x399a3f8c6ef0fe1 0x1a0c1244d838afa)) (q (w 0x17a62c085e89b0b 0x304a1c2c3ab0709 0x162c24843ab8b0a 0x1f5e08f87d68923) (w 0x265a39cc6890e71 0x7bc71849978b0a 0x2d2e0eb8b4a9827 0x9a165c2cb0901))) (q (q (w 0x97415e402781e2 0x1409a425d858e 0xaf63d38456826b 0xb1e5928bcf1acd) (w 0x115e44980fb11f1 0x137c7108b2f0f1d 0x12061bb89a307d6 0x17141b28283031d)) (q (w 0x16bc6d2836489bf 0x138c3d380c08b8b 0xfcc66b40c189c2 0x2cbe1bc8c7c964b) (w 0x2292060c96b0181 0x5a462348a58de2 0x1a0c4eb496b82da 0x1a6428c86b293af)))) (q (q (q (w 0x54409583d68a33 0x4bc64f4c4782a6 0x10dc5844c7d836a 0x1c4c1bb82fd1af6) (w 0x2804270802b1a8a 0x327c3fe81330262 0x14e42628c3d18c2 0x63c141803e9613)) (q (w 0x3186231846106ca 0xce266bc3fb0b71 0x28221b0c36106be 0x1872504c6890b62) (w 0xf9c00b8ad1083e 0x13cc62e846d09a2 0x346a20fc5b109ee 0x2740c5461d813e))) (q (q (w 0x1a1c2ba805e9a37 0x33ac1a384fe9a8b 0x2fbc1e24347825e 0x26c45fb82b71b3e) (w 0x2fbe3a887b508ee 0x362603780f9029d 0x80c20184f50b71 0x3666579897c9b27)) (q (w 0xd8413d85f317c1 0x31a13dc6b30d5e 0x25ca1b0c583037a 0x11846654be198e2) (w 0x22c41f446188ca 0x32ee0458cba907f 0x2df26cdc3270bbd 0x7326cec0710362))))) (q (q (q (q (w 0x5a43e841cd8dd2 0x369653f8c0a9b47 0x2a7a6b2c16d1ac9 0x15822a1c4d10a86) (w 0x36be0c581a50a42 0x25d21ffc02507fd 0x368c0d34db98a0e 0x1b3c6d1c1bd1976)) (q (w 0x224c0928dbd95ea 0x25d42628ceb0a02 0x4bc6de88929b87 0x11ac6304dbd824a) (w 0x11ae65c83fb0fb6 0x368c0aa81570ef6 0x1f6e0de82490d26 0x33dc23b869114e5))) (q (q (w 0x29ce2b28567036a 0x224c57a86cf0fb5 0x1d443fd8dbd14e6 0x10146e187ed1332) (w 0x19fc496896d184e 0x335430d89730b62 0x243c6dc895912ea 0x1b3c5524a7391c2)) (q (w 0x2a9630d8af518aa 0x6d41c683a316f1 0x1645528893025e 0x381c5d585d9041e) (w 0x29cc57e8d5d0832 0x19fc470890f059a 0x186c4b985b101fe 0x36e44ac897519aa)))) (q (q (q (w 0x176402c8b7894e7 0x357420c8e071756 0x16c44ba80ff0cfe 0x29442988c8a954b) (w 0x31f40da8d9508ee 0x224a528c4c5025e 0x1fb43a88a510fb6 0x2a9461384051b86)) (q (w 0x16c433f892d12da 0x25d466a861b12e6 0x243c5398db912b2 0x1b3c57a47db91c2) (w 0x25644ba8cd50fb6 0x1f6e4ba88a91b72 0x381c30683f31995 0x3fc4638b130d4a))) (q (q (w 0x1f6c3668af48c1b 0x256466a86290c1a 0x25d2306c9751b72 0x85c4f047db98e2) (w 0x17745f049e1825e 0x23844ba860d12c6 0x1bfe37f8af494a3 0x902306c60d12c5)) (q (w 0x1dc45368ce107fe 0x1e2c3c887931336 0x30c10b8a5f062e 0x8fa1ffc4c505fa) (w 0x243c0db84a31302 0x2a5c0c88873174a 0x23846dc8959024a 0x6464ba862f14a2)))))) (q (q (q (q (q (w 0x90411f82cf0991 0x25dc5e181908483 0x1dac4cd89990676 0x3f407a8d190482) (w 0xffc077845701f6 0x85c528892d12da 0xbf430680c311c2 0x13146dc895911f2)) (q (w 0x27ec1a88a448323 0xffe15a82cd121e 0x266c51687ab07d9 0xb3421b83370f32) (w 0x7cc17e896d121e 0x7ce49681f50e26 0xd441f6c9fb0d29 0x85c09881f30772))) (q (q (w 0x25d426282fd0186 0x3d4272435191c2 0x1bac21781f307d6 0x19fc121868d00ca) (w 0x1e6c1ff8a010ee2 0x147c19d84050f32 0x30c10b8a5106a2 0x23844ba84c505fa)) (q (w 0x224c22b89e083e7 0x25b4306819103e6 0x64647c88e1125a 0x25ca0f9c81b1575) (w 0x2bd20c8c1910fb6 0x1c5c4b743518c8e 0x3e407987fb00d6 0x1fb44cc853111fa)))) (q (q (q (w 0x262463e80bb1b2a 0x6d409782cd098a 0x14dc5fe8e8e8177 0x2d646b78cb11066) (w 0x15942628277080e 0x1bc4b6892d0176 0x4bc16681b516fa 0x2564528860d042e)) (q (w 0x2e621ffc8e11b72 0x12b470383ff0d4a 0x294c21888730932 0xe8c5be806500e2) (w 0x2ec1c685630cfe 0x25b448782cd036a 0x10140978975125a 0x36e44ac84c504ee))) (q (q (w 0x2384528860d042e 0x6444ba8d8f12e6 0x9de1f98c648177 0xffe352816d135d) (w 0x92205dc7db0175 0x25d405d88930cfe 0x119c66540bb8322 0x1b9c30d8b068323)) (q (w 0x1a942c186d68c1b 0x2ec75688928fb7 0x1ecc4fe48f992ea 0x1d3c2b383a70a6e) (w 0x26c46ca89a11702 0x6d433384c5025e 0x24b44b6890f01f6 0x25cc47c8db912b2))))) (q (w 0xd3c1dc83ec8ccf 0xfb605d89750cce 0x6d407d84c50445 0x36e44ac892d12da) (w 0x22391f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,67),(4,1121523315976626344),(5,810732055700734004),(8,119860593524869),(9,136904701567144),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,1261025489527685125),(19,3209972179399069605907),(22,6235476935654773530689),(25,9187519001181854236820),(33,125732122554547016065908743),(36,28412966809682178847457300),(39,128450951049373550557331463),(47,1108007568553951367),(58,15089616805076205092868),(59,121510062096436),(77,71334740884036637108084869),(82,74961518311344329976971412),(83,69823509822537107462357016),(84,117277168079803543099482116),(86,1216014784571498502),(93,1134999473396310101),(94,76473081297118850762317849),(96,567654133250253927687893169769896221491278),(97,463918595878305799),(99,999919526551486614),(101,1139528917117837474),(102,6896281737849852866168106531799116),(103,4503172834296600617139017358721169),(106,7674638256168252833927),(109,3099161103420054618116),(110,126033542186047456325828627),(111,75263823593770421912248452),(112,16711950556),(115,37782842860965802996572199),(116,12081062043),(117,117661972979867),(118,968371786755506323),(127,16711999695),(132,14295441555),(148,123321871081973514708197429),(154,767548819398283229810902867974),(175,1135039058835308677),(178,16980222097),(184,1126021967399051411),(187,127254679916875366172639239),(189,1121527164602957921),(200,129757876035789),(201,1004423675800354956),(203,279807698175895012607363776544),(205,16712122593),(206,11363433067675876753413),(208,8191336271656999207062),(230,16711950481),(232,60150036960040899428024454),(239,51509734987502575367690101888523583492),(240,140754468946125),(241,169877902245910),(242,8523413677835724071074),(243,16711688345),(245,135255433986211),(246,8892330547111032938668),(247,163),(249,421967749342211455522532582618571519180804),(251,1315075283132653572),(252,869298644079460514),(255,136354543149262),(260,114362363740231),(262,810742502202318980),(266,1062973771504853198),(268,3300654586388159879863221498903696558469988356),(272,1153058409308233897),(273,9297717507337868550197),(277,95668787273862),(278,126455716831366),(280,130868618329269356206637097),(281,767571187035090602394961354761),(283,151403595324414949425911654926949393018403693481106030734463860745),(286,89462466222551896017911816),(288,49183728013831020999323606781685448708),(290,10920940892388331790341),(291,18135842874288826065534996),(292,136905707921561),(295,1139511872942579848),(302,18611342099260499994968268333807779889),(303,3910998008641286946860),(305,139104194666711),(307,16980394189),(309,136904701436071),(310,102266259734690),(313,940931148534558564588571697184),(314,262463238002884740209226858500),(315,112713230590088),(316,120410953269398),(317,34714120672276173033504160821674943897531067039766),(324,11843201526082977316871),(326,8744603462786767601812),(328,12987016787981905371153),(331,170427658133519),(332,122058341351574),(333,1711436585126035507),(334,125732343802867218601263118),(336,105016045478050),(339,95119098388615),(342,122060220211335),(344,131957436235919),(347,14905446628855839596585),(348,7121289988698641997972),(350,517282369375186869726752533728843304239136),(353,15089945617330784911409),(354,14610330271413866733609),(355,1040424433527963784),(357,2398355975300804952081),(361,1961803823414759016182111563419314597774636487886028029956),(364,136904701239431),(367,8892168410377017901201),(377,132504104698001),(379,9445872508950931685538),(384,16980287635),(390,1139548159443697837),(396,37782326446705681499455508),(397,114859316940513427484745748),(400,619044376919515667490628083877),(402,16174915748),(404,1589788262325731348),(410,124825649627337670324174911),(415,136354543165644),(419,6936846558568128991572802886901766),(424,1121528814407311569),(429,1116994422614433833),(432,120409275179158),(434,623988277804270929959900577932),(436,1639378441399271468),(446,163427430323348531806663131140),(447,9187586566168427495448),(448,139103322169537),(449,136355549814977),(450,1139516821147631763),(451,103915996954786),(452,1139514621721690274),(453,29319919473846178935914516),(454,2398355979149968146454),(456,8892267488468502978696),(458,123709689569413),(461,1139543211305771170),(463,56494725384528361937416607972364173316),(464,67101065274919837829759089),(468,1108018014384038050),(469,140751918473423),(470,106115691282594),(472,135254360342678),(478,1139537714083274914),(479,2535563671855448907461402672087084),(490,1540282755714834454),(491,15089819494548301324294),(492,828761847977156758),(493,3911115110478942609412),(494,262474421489161483201370275844),(495,8523395679381877997718),(496,27381252195),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(502,9298239945235743023157),(503,178125984538628),(510,6936836653536546730996887590084612),(511,74357793379405049613500576),(518,1468229558850871302),(525,127008761372879),(527,41875671926840750253942989003580145796),(529,1035945575865442438),(531,1121523313224786057),(539,1819512527936544812),(540,117111948386449),(541,1000352269977598010409617891360),(542,139103388999853),(543,15053020595190753755202),(545,923326993851793540),(547,1085494517548196002),(548,932334193106534532),(550,9335133491666540486862),(551,65894242622850078675615876),(555,9297969744653746610197),(556,9076816018189959184531),(558,15053034108739421585474),(560,15503859917),(565,41875550217516059628107385541311398021),(569,1017913033534840980),(571,10330568516987066195975),(573,137455463948463),(575,12581539702980259397670),(576,126035128763687424691183637),(577,990909028627644563),(581,8117526762517664243845),(584,968387732090126486),(585,131406069620886),(586,74960485176567217425399956),(592,12987070831176427241489),(594,122060555886739),(599,1085481319381696648),(603,16644825292),(612,885524789128048197636),(621,3763487110841554223108),(623,623988277804270927761212965012),(628,13023815693936053395461),(634,1022438075987951764),(642,1013430876867526816),(643,2040033),(644,1878068121400131637),(646,122060220711062),(649,1761415),(652,1711436584253612092),(653,1531276106215890964),(655,31435871731111196553953302),(660,279808000370424893023302664236),(661,99517480665250),(671,3099161102320341663748),(672,307041169708493863709275947074),(673,15101288661),(681,29319919473864323226796049),(692,591773122211789248687122382928),(693,8892253978219376681096),(694,1108009218089869462),(697,1153045214095073440),(700,1153052361591742654),(701,609139345632452554493869236386),(716,8191286718314249896081),(722,1153045214564884640),(724,9445746397715199680663),(727,138554573168781),(729,8744644003431160627348),(736,950348592085876873),(738,623994324093756124721187127444),(741,13288669317),(742,89464680084040120937947153),(744,11806353092076122742801),(745,9187518985785671090229),(749,130857387475110),(751,15503892644),(754,227056332455986),(756,136903896260761),(757,29319919527907518755242016),(758,1950163647850782745),(759,3456759802610970293228242346074146392454111236),(764,4132561606656395673604),(765,139104395911375),(770,1139547059999383758),(771,1153054009516753069),(774,1121528813870104673),(775,9335043388883439091857),(776,1135039063399170220),(780,864795044452089920),(782,112710680453255),(783,9076883578784056729766),(786,1153054009650970799),(790,1080995317645164718),(795,1153054011731583152),(800,93695662018141302076833814),(807,122609976647877),(808,8191322751510657400884),(810,77380144857966262831538351),(811,67798091991572551656319671906396028976),(816,3837386685926659637273),(830,1787976885251268612),(837,139103120875733),(839,29319919527918515348176916),(840,12987016787981436035104),(846,127007486165137),(848,1139537711398584407),(849,11363757328498919055401),(859,124259109511301),(860,9445849989302453706924),(864,1076487319166034117),(866,75566940541929766276989083),(868,13614165527149926465544),(869,1157556511042060466),(872,136349710696585),(876,140753462083774),(877,131401304367238),(890,7674566190327542120583),(891,1076480171736342663),(892,141304224686144),(895,136905372786881),(899,1153060609338237118),(900,1751936540138848260),(901,1769950938648330244),(902,7121298999747529801873),(903,127007888580741),(904,124824616366432827151122451),(905,1823994134176776196),(906,127007754363015),(907,1842008532686258180),(908,77682782190773638266167432),(909,15385147558008749203476),(910,1261030437799796743),(911,3449113),(912,11843318661460032880688),(913,279794096136858633875023380488),(914,1108018014988288207),(915,1751958533056086060),(916,309519165997544756919495245870),(918,9298239989223523713188),(919,3318031),(920,4169401060404111065105),(921,1139543211775852706),(922,3481873),(923,1769972931565568044),(924,1040453574143000708),(925,1396163716596441095),(926,65969227531075394087957179666027134980),(927,25389877416323669033009156),(928,3318037),(929,3350805),(930,14647097636781151133702),(933,1445673074249875476),(935,3514649),(936,3547417),(937,591769494917781035589902401574),(939,3318043),(942,12819202210),(943,3252517),(946,139102515781653),(947,252559716987521837668862312452),(948,3350823),(951,2892073),(952,3481897),(954,3547433),(955,14499618272979467206722),(956,12618969110132251762695),(957,1134991228871409788),(958,14942340130748496445506),(959,16712081639),(960,1842030525603495980),(961,12544348973408069525524),(962,18610368442077862137924355328336510980),(963,1157557611291771016),(964,1540282755445891091),(966,1035945575193837702),(967,15385147558008749203492),(970,3547445),(971,11438305440071300743187),(975,3547447),(976,1000287590675154022842518306838),(977,5903647236803349586053),(978,2213847997219260776468),(979,208915598762076),(980,1121518367436087446),(984,96725429056282854917668884),(986,3547457),(987,1153060607929000129),(988,932333093527847048),(989,3318085),(991,3252551),(992,10330613578272711319569),(993,120410819149972),(995,1117009815576559748),(996,756685010740740136),(997,14610298737421724516418),(998,954843394345042004),(999,864771401797632064),(1000,1134987379439861884),(1001,1040449725516660871),(1003,959356890315292805),(1005,140753998930110),(1006,5111711971772919535662975979520140),(1008,32040039506532928642973762),(1010,19647258394216945212899348),(1013,1153054008711512226),(1015,131951194325124),(1016,16174932161),(1017,32040076422541273222185026),(1018,963850593599782998),(1019,1035947774888738918),(1020,1747420847360221188),(1025,3210116313280856506393),(1026,684627416702812184),(1028,1008886589873487968),(1029,3383655),(1030,1010196854899879905402200621122),(1031,279807698323500495343442067494),(1032,3481959),(1035,3837386685926659661849),(1036,277331515939624790701357154348),(1037,1396172513696170031),(1039,14765695123),(1040,810728206269186100),(1041,1013431976244936864),(1042,8191250689517230932103),(1045,6789217068524942598277),(1046,3481969),(1047,37783101318059662709923844),(1048,16711123008),(1050,89464680079549715785760804),(1051,32039744336098754963087385),(1052,51177427936563469212387987541813526534),(1053,136354073264332),(1054,1153045214363574432),(1055,13959897221),(1056,11843372695856515293204),(1057,1017912483711918248),(1058,14056914437307206254614),(1059,120960574726291),(1060,6789217063576334811268),(1065,66498779207020608142491780),(1067,14430150804),(1068,19647258416744840498020384),(1072,117112082473093),(1073,7563957791725995524232),(1078,136904701427878),(1079,1080969473349263401),(1082,57730118988202070772195353),(1083,139102516428953),(1087,14765711573),(1088,135254628819094),(1094,170428463538214),(1098,1135039061788557460),(1100,136905372786872),(1102,1121528813870366817),(1103,27808430103891370167156756),(1104,1108007568822427798),(1105,4612100396326377136148),(1106,1013431976714698945),(1107,113812607926407),(1108,137455665397953),(1109,869296994543485073),(1110,4868293345967529398097962876371080),(1112,139104932700348),(1113,122113314206249757130063904),(1114,58337607600936672474448025),(1115,1787965337627713540),(1116,619044377436069542497229209750),(1117,123314603042287727034376258),(1118,4612122914324513988628),(1119,7674638260566366494760),(1120,15839076485),(1122,959381083732123783),(1127,1126006022332702901),(1133,1531292598890307652),(1139,2292169806060729590867540364697608),(1145,262463237486290336104581316612),(1149,950367285595668612),(1156,16980304085),(1161,9445840983753674293410),(1162,123615875086324775648419849),(1163,11806425149670160670752),(1165,1657386792460812336),(1166,120960574849177),(1167,4612122914324849532948),(1168,4612194975767178092576),(1169,5436399685),(1171,16980336855),(1173,136349240836228),(1175,14429888659),(1180,11806425149670295044137),(1187,8276094665860639745236720700375072),(1193,15089828501747556081668),(1198,1711436585125765173),(1203,11806479219254303899693),(1205,1080977173958058118),(1211,12618036870511105556559),(1212,103366442524819),(1213,16711999672),(1214,1139548160517644476),(1215,1139548160517644349),(1217,2892057),(1218,309514329740841444447195701270),(1219,101167217877125),(1220,1540282755446382614),(1221,779213455983067284),(1222,114860497212369227316109380),(1223,981899629007347752),(1224,28412966809682178847457288),(1225,1387155418501259289),(1226,16175128742),(1227,1153052360920654022),(1228,3383639),(1229,3383607),(1230,2287567419519688425480),(1231,2287634973514098982932),(1233,3416445),(1234,3121505),(1235,37783433354953239219109968),(1236,37783433354953239219109920),(1237,2810177),(1238,113260906021007),(1240,1261055726567235604),(1241,959382179619610757),(1242,1153060609606951132),(1243,10330613552982870097937),(1244,139103322169534),(1245,8117414164280642797713),(1246,138003474981012),(1247,170428463489046),(1248,139104932954332),(1249,14295908505),(1250,122060220809366),(1251,14430126233),(1252,846776246486589580),(1253,127008694296791),(1254,1121518367436087431),(1255,117112082432133),(1256,309521886228293921513503588400),(1257,129756533653668),(1258,101715093749800),(1259,136903627546793),(1260,1013411081497002120),(1261,869295893421146248),(1262,8191286718313780134033),(1263,1116998822943662096),(1264,2150190459932442673652468245798932),(1265,3468402264857574031380),(1266,136350247157824),(1267,3121473),(1268,139104932823228),(1269,141303955292224),(1270,936832844864536709),(1271,3910998008641286930471),(1272,101716973527080),(1273,11363757346092111798297),(1274,1017908634884292744),(1275,15790975927630359339028),(1276,1153058960070860993),(1277,17247993920),(1278,435580207154399965940830382033066099327008),(1279,106115557081250),(1280,3416405),(1281,6641444913015064789025),(1282,139104396001476),(1283,29319919527919614859722784),(1284,15503909030),(1285,3514721),(1286,990909026278645893),(1287,15089733919008555704326),(1288,37781330218939061262123040),(1289,1878030185027371028),(1290,101709120864280),(1291,3449173),(1292,16712057063),(1293,101715093651496),(1294,932341890627543176),(1295,14899929223),(1296,140754199945385),(1297,1396172512890789910),(1298,101165338640520),(1299,140754468577468),(1300,855768601864618126),(1301,1112492474403037332),(1303,14295867540),(1304,999883789940473998),(1305,1153054010859290784),(1306,1873533183275270192),(1307,1153060609002799292),(1308,117111948624008),(1309,262470492037476332793191841836),(1310,6937351638104046737235724407554052),(1311,140754200223928),(1312,28318556918921846706171016535249225577545542762500),(1313,968383332164452484),(1315,16711868600),(1316,120960709206164),(1317,1745059),(1318,84122707067016),(1319,139102516822164),(1321,13758939272),(1322,3416373),(1323,1153060609002676412),(1324,14765695109),(1325,1153060607593136290),(1326,12544848946634322255954),(1327,25692699239112873404039188),(1328,1153045214564942017),(1329,66498041305732462838710412),(1330,11806479192865823432736),(1331,14295867539),(1332,851279296895164548),(1333,29319845709414273399390228),(1334,3514709),(1335,16980582584),(1336,88520954478656),(1338,123709488152726),(1339,9335052421375286984858),(1340,1819512527466643500),(1341,132506252345497),(1342,8117526766917053120665),(1343,123709957972128),(1344,623997346814183088106639982782),(1345,1004415980292866088),(1346,84122774044758),(1347,954847243776589908),(1348,837764099563708551),(1349,26296534932603932594405401),(1350,9335160511064878801074),(1351,101165808427141),(1352,828750302635278469),(1353,14295908500),(1354,1445688469291941908),(1355,84122707067025),(1356,135255903944891),(1357,959381083127947397),(1358,309514329482587015869920100372),(1359,14765695186),(1360,11806425167262682431505),(1361,14765744341),(1363,135802438254779),(1364,1135039062661013700),(1365,9187433413538822389784),(1366,13960249479),(1367,846777897163235461),(1368,1157562007659642944),(1369,139100570427539),(1370,828750302635163781),(1371,16712081592),(1372,1860038328989302806),(1374,15168348324),(1375,72543888064565304504762502),(1376,1445724208050700348),(1377,132505782591621),(1378,12618036868861837647879),(1379,1153060609338491102),(1380,170430141284371),(1381,421967749342159461738097653846165642330116),(1382,17181909207),(1383,16175087821),(1384,1135039062660972740),(1385,76171182140342292813521032),(1386,124825649627337670323806215),(1387,37783433305411993916112928),(1388,96718677692073663508422681),(1389,1035945576267300947),(1390,227052506890262),(1391,968372886065676340),(1392,169328817643556),(1393,80273342496881),(1394,963862139679989906),(1395,1117016417277452494),(1396,123709488251078),(1397,170428463259667),(1398,1139540463332327612),(1399,139103389196452),(1400,1121518367436087494),(1401,139100905914530),(1402,17181909223),(1403,1126036812013772990),(1404,10330559516384881221654),(1405,3514711),(1406,1108012517093875847),(1407,3210102802481169088534),(1408,37782916796576829731733536),(1409,3210116313278843133972),(1410,1004420928095289396),(1412,2535563673064706809012201162547232),(1413,37783433354950489835978772),(1414,1540282755446382662),(1415,19647332235247982129446932),(1416,1153054011731607725),(1417,138000387637410),(1418,1022420481855627428),(1419,3468379744108309430294),(1420,2398355985747843219478),(1421,14020088513050473668653),(1422,136904701649089),(1423,12987016787982039588881),(1424,71946615422696261560994911438455848964),(1425,9076870067985174610088),(1426,16175128781),(1427,68310359903299754909147156),(1428,1787965337157812228),(1429,11843318662559812943920),(1430,1062973768954347661),(1431,11806479192864682352657),(1432,130305886814344),(1433,136348636086288),(1434,3210116313280722411545),(1435,1130526666605101260),(1436,1022418282630906004),(1437,3468379744108309454855),(1438,170434436251686),(1439,11363487112520941248532),(1440,4612100396326712680473),(1441,15385147574503101579341),(1442,1531305793096949828),(1443,124259109470341),(1444,1794261),(1445,8117436684477937098892),(1446,1711498158918287452),(1447,475423382946137693177195593753),(1448,1783483730447679532),(1449,15200680126069894455316),(1450,4612172457770383466516),(1451,11806425149670160539665),(1452,468430991934038023),(1453,10805051408),(1454,1116972981131706408),(1455,1711436584052219964),(1456,15385147558010427047996),(1457,1012731970867714597359175516166),(1458,279807093712985204193264795680),(1459,1540278906014556182),(1460,141303955292272),(1461,14765744338),(1462,26296350424617603303677960),(1463,11363577184513824161817),(1464,1153058410314866857),(1465,1265547233580154912),(1466,2150150845246021637378910003052564),(1467,139104060407996),(1469,999903581619536019),(1470,257506036793998641153001570312),(1471,1153058960070008895),(1472,27808430166941764950343700),(1473,135255903920318),(1474,1540340480276619349),(1475,136904701288617),(1476,19647258394216945212899336),(1477,127007552766087),(1478,136905171460294),(1479,9335070422577039343748),(1480,1121489226686472340),(1481,810732054760554512),(1482,136905707823257),(1483,1108007568553975958),(1484,1126035161672564847),(1485,8855301943827497287845),(1486,1071978770998018193),(1487,96718234970215894479134745),(1488,12987070831176628936736),(1489,940887324973692124717778485308),(1491,15168086149),(1492,11806479192865823432752),(1493,9076838540037124849815),(1494,123709823779009),(1495,77380329334410901586665678),(1496,139104865665236),(1497,77380329338910101019656354),(1498,93702598165043754723098630),(1499,118207298977924),(1500,138004548583588),(1501,9445840973305092604066),(1502,13208337187768711561257),(1503,1085467027878199441),(1504,936862535100989575),(1505,123314344747336099095494722),(1506,14430126287),(1507,136354408882380),(1508,981897982156210240),(1509,123709488152729),(1510,936845490254913669),(1511,15503532165),(1512,1085473625686278304),(1513,7637821338010592051336),(1514,14020088513048997437500),(1515,6494033124651959435400),(1516,1135039063399112876),(1517,981897982156251301),(1518,12987070831176964505632),(1519,208924121587772),(1521,118211393142934),(1522,1711436584052031547),(1523,1126030763626258622),(1524,1117007068609527953),(1525,136353871487108),(1526,8523395679379461947524),(1527,589389830844650403275100592957844497891353),(1528,140750441906352),(1529,1000352270420351415916228501536),(1530,1711436584052072507),(1531,14942245541958624911366),(1532,132504104698032),(1533,170437120507942),(1535,1085494518689046718),(1536,15973802199),(1537,108312969494662),(1538,3468402264857574055956),(1539,8892262985418631422092),(1540,136904701190297),(1541,981902929958592674),(1542,1711436585125814331),(1543,1589788262325731336),(1544,13208364209916567142441),(1545,9445813951707194065046),(1546,981902380337037398),(1547,1108016365452378302),(1548,1117025213169180807),(1549,9076798001594171441302),(1550,1540298698364862486),(1551,139104865722574),(1552,1135039062660923588),(1553,136355616866513),(1554,6936754982421592703121),(1555,9187519004479382159494),(1556,623994323687828678106798162085),(1557,7896021699202881994838),(1558,1540278906014343187),(1559,9445872511699845349538),(1560,1135039061654339780),(1561,77380329338910100952621218),(1562,16712081623),(1563,9187478468785342161058),(1564,9150598492532289773717),(1565,7859209291242790887558),(1566,12987070831177568526368),(1567,1085473625552068770),(1568,1130504673687797908),(1569,8043708269820587851889),(1570,1080983771162443888),(1571,123622995615119364820508680),(1572,1080987620258488526),(1573,13758505093),(1574,9127469125),(1575,114362498031751),(1576,113812742217864),(1577,9076838540037124849798),(1578,8855446074960102162568),(1579,8855446084305950998664),(1580,13960265861),(1581,31132238211055851418157078),(1582,117111143178387),(1583,16577273989),(1584,41874921398445464383484466132451131525),(1585,77380476935390587122335950),(1587,112713230590085),(1588,968389929234120836),(1589,7674638264415596716172),(1590,936836693155217543),(1591,6493974569610130817159),(1592,2040049),(1593,309519165960660268824102510624),(1594,11806479192864883843104),(1595,84122572824711),(1596,11437445244293854076953),(1597,421967749342159459622477478531062644752388),(1598,29319919527919614859681817),(1599,14698602694),(1600,136905171460322),(1601,14020088513050138124341),(1602,9076798001593970114695),(1603,959365687951917188),(1604,140752589545632),(1606,1035950524204638342),(1607,828761847977156741),(1608,756688860172288040),(1609,13023964316573926596644),(1610,118211795779732),(1611,121510330744965),(1612,20771337532983820851159295846537904132),(1613,13154680941),(1614,140753663271088),(1615,29319919527919614859411478),(1616,1135039062660972677),(1617,7010550965915685666961),(1618,111225344855152483302244369),(1619,139103724478633),(1620,34156139369260889183625233),(1621,6198795142532256833576),(1622,828750302635163783),(1623,55617266180320333491503144),(1624,279807698175895011507852148768),(1625,828750302635262087),(1626,309514329740872988338164072470),(1627,1085473625417842841),(1629,87971199107205),(1630,1468229558783762438),(1631,7674638263316085088392),(1632,7932910683750807928884),(1633,846777897163530388),(1634,132506319233197),(1635,15839584420),(1636,136901278269492),(1637,15839584452),(1638,815243901531111464),(1639,14765695124),(1640,7932964744540468871319),(1641,16980287681),(1642,136905171460193),(1643,15167946885),(1644,120960709206212),(1645,1153043563351048354),(1646,139104932839614),(1647,58337681405932864185581713),(1648,170430141087763),(1649,1540353673946374166),(1650,1445703314645237782),(1651,4612122917624860639254),(1652,114859759342597481028755488),(1653,1540278906820018201),(1654,1126036811544150194),(1655,169328817643540),(1656,9298280511169976664088),(1657,12953485364),(1658,77378373754329416970027168),(1659,10330613566177009647636),(1660,68457777346592604793550871514887274500),(1661,1108018013914276002),(1662,140753663410351),(1663,309517654397566402960363356180),(1664,1153054010859307228),(1665,279806488991811971548380274754),(1666,120960574963860),(1667,2292174757820923652909383079829570),(1668,136905372737751),(1669,2292174757820923670924331210866754),(1670,15503999183),(1671,89464680084040121072164881),(1672,1062973768954380456),(1673,999919526551486606),(1674,139104396001444),(1675,1153054010859184318),(1676,15089819494550180372486),(1677,8117414164280642846865),(1678,15385147560759206117436),(1679,981897982155882520),(1680,981897982156013608),(1681,163280832479254),(1682,16980345025),(1683,140753462108350),(1684,127008023019656),(1685,140753663287486),(1686,927853685505220660),(1687,32038674249289998237212676),(1688,7231938918596048126085),(1689,6004187518583481351833409825325064),(1690,2072825),(1691,16711999713),(1692,123709689569415),(1693,29319845686869884097708052),(1694,13154451527),(1695,137454457438383),(1696,138005421342951),(1697,131953543258246),(1698,123709488251015),(1699,139102651064473),(1700,124258572861576),(1701,132505044287624),(1702,2039992),(1703,15101255815),(1704,2535563673064448460008581669003281),(1705,9445818456959444811936),(1706,3813571725788089097428966604677465285943738412),(1707,1139528367697231896),(1708,14295400595),(1709,15503753380),(1710,136904701485191),(1711,14295892166),(1712,62871374554380113431273625),(1713,1135039063399170237),(1714,1126023616800710866),(1715,729663413110751364),(1716,1585320401457225760),(1717,139104933036257),(1718,8052809885368284702762095066890244),(1719,111225344864159681416273961),(1720,2040001),(1721,84122572750983),(1722,136349710721158),(1723,6789122479188201341073),(1724,6936804533561963102321),(1725,15385147558008279416877),(1726,1117016417478811854),(1727,999903583431557262),(1728,210469454010749894714980565017),(1729,14966947936),(1730,136903627546777),(1731,19948751844240868136501252),(1732,10330559509787341668357),(1733,1130538761300140182),(1734,68310360011387797246804053),(1735,16711688373),(1736,6247145584145743035067464222392326),(1737,990909027352477829),(1738,3468379745756368805908),(1739,1008926177124515936),(1740,9335178530960543432866),(1741,1040448624327565461),(1742,257511174986999934456344789009),(1743,122113314174702019414401056),(1744,124833028351989302738337814),(1746,68010268689594547740885152),(1747,119687567288493311217205314),(1748,120960574496901),(1749,1022421581635739802),(1750,1396163717401845785),(1751,41875225651924306781142901555891126412),(1752,9076838537839242788999),(1753,828750302635278483),(1754,1396172513494868009),(1755,13208422760010325221414),(1757,1860038328989302809),(1759,269899643983874462136911577092),(1760,136904701386905),(1762,6896247072506069346554818867683349),(1763,15089914069593136472110),(1764,4612122914324849532953),(1765,11806353092076257017881),(1766,1711436585126027349),(1767,122060220711065),(1768,136900540309654),(1771,14610298723676822290476),(1774,807226369962101599172454383657),(1775,13577312602189103489072),(1776,21460868448531279285133316),(1778,8296352310013454361379438493581316),(1780,10330361342607443001351),(1782,7305658333200229924999),(1783,342311506039324676),(1787,119688268305299409180672066),(1790,111225344855152482161532969),(1791,12027628455864977121286),(1792,981897982156111924),(1795,1135026966690889852),(1797,132506319167657),(1802,111225344837137533896097839),(1807,7231862348606625349765),(1808,14020088505352482988085),(1811,14905446628856040955950),(1812,8264952076524132671509),(1813,224306815295565),(1814,123709890871443),(1822,2535563672762512274621039106441282),(1823,6494042131851214160008),(1825,1008890439170834528),(1826,1085469776657326242),(1830,9445859000900963131591),(1832,87046828413307657308610584),(1834,122609238278208),(1838,77380587633858429484122274),(1839,1067465824917815432),(1840,815235105438089240),(1841,140753663434972),(1844,1139548160517701805),(1853,76171181955672715442585733),(1855,72544367756494956485935258),(1856,6936754982421592703109),(1857,49570570839711810090344468),(1859,770030744179842629739735072788),(1860,136349710737540),(1867,74961075454363176883257360),(1868,846844688952788753830834782215),(1870,34155954870289456265691158),(1871,309514329408786528776199782420),(1872,1157562008867749952),(1873,999903581619511438),(1874,9298240001318218866852),(1880,7231902889799566033029),(1881,132506252460252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c1a78ab707d9 0x88e4ba80bb0446 0x231c38c83871629 0xd2412c8255053e) (w 0x88c4ba8cc90402 0x288466443ed8176 0x199e05d822312ea 0x2340408d431091)) (q (w 0x33241a4866707da 0x2adc4ba80bb0446 0x88c05d8cc90692 0x19ec41540bb92ea) (w 0x58c3bd82239366 0x397c2da43ed82ba 0x46c1f6466787e6 0x46c1a589748237))) (q (q (w 0xd2c1ec411b837a 0x2ec4a6813d12ea 0x46e0de811b127e 0x54a1ecc4130861) (w 0x2e821f6c14d122a 0x159c2b2843f1176 0x12ec53d4719928e 0x20ae20c8c4e8ef7)) (q (w 0x23a2424c1b517b9 0x231e2978539123a 0x172630b82130b91 0x51c11783551a99) (w 0x378440148f999e6 0x380247ec12f133a 0x2ecc3ed82e50c0e 0x19fc44d86e71a56)))) (q (q (q (w 0x1d444cc8e98922b 0x1c6440387fb0f3e 0x248421b878117ee 0xe941d3891511ea) (w 0x2e0447c88c90746 0x2c242b184c50a72 0x238c664812f036a 0x245647288f119e6)) (q (w 0x2ca438c8045181d 0x2c6248ecb510f02 0x3392181c3710606 0x87410d8dcb09b6) (w 0x3e447e891d057e 0x2e04490856701e6 0x354429c84c51612 0x136e09781b50606))) (q (q (w 0x23f65058b630e31 0x372c1c687b30436 0x86e0da812f057e 0x23f609788fd0f65) (w 0x2b2401084db0e79 0x1c64403879f0ea2 0x23e44b38b510f02 0x86c09781b50606)) (q (w 0x23946648cf311c6 0x5dc47e44db91e2 0x6d426d87ab0f5e 0x238c66488e511e2) (w 0xa220bbc12f19e6 0x2d9c19c4289825e 0x23d226dc99b1332 0xbac16f473d98e2))))) (q (q (q (q (w 0xbae5fb8a7885bf 0x1354317896b0a59 0xfec046843291f3 0x23e403b8adf123b) (w 0x103c60588a10d4a 0x1a0c582889b082e 0x2b441fd865091f3 0x2c1447c850b0cee)) (q (w 0x1a0c66486ab0c5e 0x142c33b8c208ca3 0x93423285bc91f3 0x251e1f98a530852) (w 0x230646084651239 0x135c1d8865115be 0x251c20b88c1176e 0x1cf43418a470ca2))) (q (q (w 0x19461aa8a468763 0x6260c4846f0309 0x74620b809103a1 0x143447c83fb1981) (w 0x291c6798cd088df 0xfec6a448c18762 0x135c2e083e71816 0x23044e288a10cee)) (q (w 0x226c638846f082e 0x16243418cc90d56 0xec46798650882f 0x112c2b043b1882e) (w 0xc455e44178882 0x10ca237c67711f6 0x3bc03284f700ee 0x238c0da8cf702a2)))) (q (q (q (w 0x4bc28388ed19e6 0x31d2328c3b111d6 0x194244dc7810592 0x5dc48a88e907ee) (w 0xec4475850711da 0x226a328c71f11ea 0x1c640bb83a5074e 0x23d432887af0ffe)) (q (w 0x23ac66488e511e2 0x141c47681b50762 0x5de6388cf311c6 0x29f4277866d1729) (w 0x21ec1fb843300ee 0x3742328c06502ee 0x21ec5ca8c5f0016 0x12b469647ff82ee))) (q (q (w 0x158c0db885d0742 0x28043fe85970b3e 0xfac1fd84e10016 0x10c42178a530932) (w 0x14e4262817710f6 0x141c47683b111d6 0x2e67988e31992 0x6ac10b85dd08fd)) (q (w 0x208420c805b11de 0x4940ad8cbb020a 0x266458685010ac6 0x10140de84c50fb2) (w 0x1e3426f8d5a80b7 0x3bc2198d7300ee 0x16c27084e307d6 0x232435581bd0016)))))) (q (q (q (q (q (w 0x14e4262817710f6 0x141c47683b111d6 0x23d4005ccf31992 0x19443ff88e918e2) (w 0x55c1b0405b80ca 0xfcc4748e010016 0x189c367835307ee 0x21ec57a88ed19aa)) (q (w 0x3582005c50702ee 0x332c568828708ca 0x16c400580779ab6 0x18bc1a98cc90d56) (w 0x34f2005c17710f6 0x16b42cf8bbd1406 0x1dac40585b5118e 0x37f42f887731416))) (q (q (w 0x85c12187751066 0x23bc2ee805b059a 0x332428388ed0016 0x21ec50d8cf311c6) (w 0x131427043a182ee 0xfdc474847f8a72 0x141c4768cc907d6 0x128c5c9843289bf)) (q (w 0x280426f83a10932 0x177410b82430eda 0x238c166800b11de 0x23ac28388ed19e6) (w 0x21ec50d805b0762 0x2e6a6873d02ee 0x28043fd86910199 0x16e2b387e71332)))) (q (q (q (w 0x28ca005c00b11ed 0x11b456840cd839e 0xe8608887a282ef 0x1c9a1d8c1c31045) (w 0xe9c39444df874e 0x197426583390d5e 0xec2265cbf50cca 0x112c5d743b18afa)) (q (w 0x6140b58cde8ca3 0x88e11188528e4f 0x1a1430d85b11645 0x1e8e030842e8e7b) (w 0xebc1d681f91985 0xebe090885683f3 0x33123ffcce10e7d 0x1a9436b48218b62))) (q (q (w 0xe9c6eb48238d0a 0x1d7c3a081011592 0x7de01481f70ec2 0x1d064ff8b4b1c7d) (w 0x1d7e51d82bf1031 0x22ac17383ad1afd 0x206618288f28ec3 0x1fba429c07f1959)) (q (w 0x24fa42ec853026e 0x2a43dc94d0176 0x15fc328489b9b1e 0x230629c84e29143) (w 0x231e08f810d0fdd 0x22f2464c11f139d 0x17944f748bd81f6 0x4bc6d6837b0676))))) (q (q (q (q (w 0x1e7c26282fd19de 0x1e0c3ec87e30f2a 0x322468f45e581f6 0x23966a787ee91c7) (w 0x3b22b8c5711ac9 0x4340b48b970cde 0x23243f740ed8282 0x3b62678a1f01da)) (q (w 0x1a942bf81711485 0x16960ed85a491d3 0x1fba2fcc45b0bf1 0x23ae65d815b00fe) (w 0x10a2476c6871101 0xebc00548ef8826 0x23c62d88baa875f 0x181a479cd7112e1))) (q (q (w 0x46c449460785d2 0x16dc145828c8237 0x5bc571428b9316 0x11b46ae818d04da) (w 0x356c56885af040e 0x138407783eb1996 0x2e9c29c84c50f06 0x332a0b7c3870b62)) (q (w 0xfdc5d38327083e 0x25ec2d886810bbe 0xa3659583c6831b 0x2d8220fc4590035) (w 0x136467644598902 0x184468844818d4a 0x23d6649859a89b3 0x223c4b98dc91275)))) (q (q (q (w 0x31e2c180c691ef 0x208a47cc50712b1 0x148c67648238ade 0x372a354c6a90a47) (w 0x1bac110474b8e96 0x2456168828c8443 0x247652c881f15c5 0x142c288815718ad)) (q (w 0x1a0400484150cee 0x142e0a187d28013 0x1e02288c2bb1475 0x282c38c47d386f2) (w 0x2574161496f8e2e 0x1eb44288719078e 0x1e4c52a87951416 0x1c624c0c377036a))) (q (q (w 0x1574524498b8e2e 0x26866e485e4933b 0x53a4d7c0030176 0x26643a783470ef2) (w 0x1e4c29e85351336 0x3ec4c98b410f16 0x2ec1bb84c5025e 0xfac6ad49b38006)) (q (w 0x197c51e49cf83e2 0x3cc23e856504f6 0x36243c18ceb1312 0x1d4450089a31332) (w 0x201c3fe87fb0f3e 0xc05d84c5000a 0x1e0c05d427b825e 0x43c19847838006))))))) (q (q (q (q (q (q (w 0x48c1aa410f8612 0x2e7a4f7cda909ee 0xf52501ce27086e 0x10dc58c43d58aca) (w 0x288615b8dca943f 0xa6a516cd410db9 0xa4442f4a338be6 0x10c43ce84ad1416)) (q (w 0x176c107824b0676 0x156c5e484110c4e 0x1bda125c52f0a92 0x176c38a84ef16d6) (w 0x106404082270862 0x92e097824b123a 0x36b419d80e70629 0xbf4097879d0f26))) (q (q (w 0x23fc125897a81cf 0x243c00582fd0bca 0x1dfc69a8b871216 0x1e0438c82d28497) (w 0xc4c5ef83c704e2 0x268c3a78a0b0f56 0x1e643ce899b14aa 0xddc07b80f1036a)) (q (w 0x320c22e86b285a7 0x26645ef8c1d0f02 0x1d1c13885671346 0x2db45c489910e92) (w 0x1d9c022804d02a2 0xe9c1d282d30676 0x4bc00283771516 0x3dc07882fd036a)))) (q (q (q (w 0x11942ad8032808b 0x16c407f82151c0e 0x13e443d80ef1692 0x16fc117824b008a) (w 0xce0a3830f017a 0x1a04313858b1459 0x11445a48e06808b 0x1242b385650efa)) (q (w 0x1143b18bb5009a 0x25b443d84370e6e 0x13e411780050b7e 0x51c18780bd036a) (w 0xe9c1d182fd0676 0x1d1c4cd8dad074a 0x33ba026c12f19ee 0x1ec4026827186ee))) (q (q (w 0x1d243a78a550f66 0x6d4097803319ee 0xe9c10d40338496 0x6d400287190f02) (w 0x268c3d98272809b 0x86e1bc87490e9e 0x132125cb870015 0xa2447e8a0b074a)) (q (w 0x9ce0da80050f66 0x361a181c3a50605 0x840028d511592 0x1e7c3a881510ef2) (w 0x1343fd8999100e 0x117609781b50606 0xce11080330495 0xed468f8e450c6d))))) (q (q (q (q (w 0x18341a985830b16 0x1b9c30d8899113a 0x92e0f7868106fe 0x7da1bfc2d10aa5) (w 0x1d7a0fbc79f0592 0xb2435a8bf50be6 0x2c3c014867c876b 0xbf40028a111632)) (q (w 0x369c3be843706ee 0xb241da853b0b22 0x15942b38377000a 0x1d0c3cb81008aa7) (w 0x4a431f41018ed2 0x21340fb8101105a 0x1e7c29d85f31c42 0x1e5418a83130052))) (q (q (w 0x10fa094c37705fa 0x159c2b281290202 0xc4c014879f000a 0xddc17e8795062a) (w 0xa43cf81008253 0xbf43ca83150626 0x24c520410186ee 0xe9c1d282b50592)) (q (w 0x222c00283c3078e 0xa40f8879f0f6a 0xbf43ca83150626 0x214630809a8bcb) (w 0x61c1538169100a 0x156c04f85c506ca 0x26c0228d1e8137 0x7dc5a48ba90746)))) (q (q (q (w 0xdfc42a85e5035e 0x1aac11785bf0252 0xc4c441888b0c5e 0x3bc187824b0f6a) (w 0xddc17e8795062a 0x26e019822110fa 0x24c21980a70861 0x128c45d88550a2e)) (q (w 0x16fc080809b0932 0x222c125822f000a 0xcc441822110fa 0x128c21c88548137) (w 0x14b2053c8830932 0x134467680e90a92 0x85436686c70402 0x16c450c80ff0b6e))) (q (q (w 0x2bd401988830be2 0x176c37b84308203 0x1b0466a4129885e 0x10142a984fc83ef) (w 0x89c30985d90c7e 0x47c33b880502f6 0x19740fb84f709de 0x214405381011906)) (q (w 0x2c04d87ed1066 0x222c3408b87103e 0x220c297822110fa 0x14bc55180330496) (w 0x26c42881011c42 0x88443e8b870016 0x28544bd40339106 0xc0408f8ae28137)))))) (q (q (q (q (q (w 0x2214267850b133a 0x1ce2053c8830d42 0x221438781018b12 0xcc1a9888303de) (w 0x1dfc44780a719e2 0xce1a98349045e 0xd4c019819b110d 0x1b140d640338d02)) (q (w 0xce019897a814f 0x5ee69b8c09110d 0x14e41bb84591145 0xe9c2b387288337) (w 0x1eb43fe8ba90b2e 0x1a6431a86330336 0x1acc5fa86b5005a 0xddc29c80050f4e))) (q (q (w 0x7de3a28da6805b 0x285c18989cf09c1 0xb4428884b0f2a 0x14e417e83770496) (w 0x4d2016c033098a 0xb4005404b8096 0x2214110887d170e 0x13746048d571126)) (q (w 0x275c016c17b0066 0x14e469a8892826b 0x384443417b8066 0xcda070c52f02f6) (w 0x1e7c17e83390096 0xddc45188510097 0x13e409a800b01c2 0x29720bdc033005a)))) (q (q (q (w 0x17c432e804b0fc6 0x228c0bd8e210d66 0x4d400580e106ee 0x12e019802d09f2) (w 0x1acc2f8865d14b9 0xddc3f188511c42 0x8562f88cc682f7 0x11a4308826f1a5d)) (q (w 0x7c42d88d5b0b6e 0x18340bd87950626 0x12c1d183a7074a 0x228c07e8d37110e) (w 0xbf411786ab06ee 0x222c09a800b0066 0xd9c66e403381c2 0x2702025c57f151a))) (q (q (w 0x12c68f86090322 0xb434080ff03ca 0x224c0f78ca70b62 0x26a016cc090066) (w 0x1fba016c02d045e 0x37044434033827e 0x34dc443404b963a 0xce440c833c8137)) (q (w 0x189c2bc40e1800a 0x341d086da826b 0x40609e81010356 0x32ec0d38c870d89) (w 0x4dc2358d66827f 0x25ec721813f02ae 0x365a09fc6810b62 0x4fc6ae813b06c2))))) (q (q (q (q (w 0x1b3436381bd0202 0x1b7c18780ff1432 0x2bd450c86cf0dce 0x7bc4bd834b0016) (w 0x12e016804b0136 0x2a04dc2fd0461 0xcc5f641018492 0x12e69b804a8067)) (q (w 0x1da09fcd35121d 0x1de2d886810492 0xc4c002837b1931 0x3f4021824102f7) (w 0x131417e8a5f01ea 0x127c24d85108087 0x17c431d863d12ba 0x1402181f10b6e))) (q (q (w 0x1f8c3ca87751402 0x29b442787df105a 0x10e29c84c509c2 0x33842f887170cad) (w 0x7d411d82350b6e 0xbf439d800503e2 0xa2c0d787188323 0x64452f80ef1a32)) (q (w 0x1ff4137873b0086 0x280428b879f105a 0x13645e487e30fbe 0x1dc1f583f309c2) (w 0x3fc30986c70d8a 0x13142d88cd515ea 0x232c00288ff0a72 0x12c48586ab120e)))) (q (q (q (w 0x2c01682fd1202 0x10e09f86810492 0x10c0c8c3f700ed 0x10e09f86ab005a) (w 0x25ec00480911a51 0x10c025858d005a 0x4fe2f48bc88013 0xce019813917d9)) (q (w 0x1b340198401027d 0x7bc66a8af501fe 0x1dfc00480430096 0xce09e8be28013) (w 0x2bd2004cdc10011 0x26004887d0dd6 0x174a021cd7110f9 0x4e600483b9005a))) (q (q (w 0xe9c10882970539 0xa6c24f849b1476 0x854606863f1b9a 0x81c3cf882d109e) (w 0x1f7c5008a6d04de 0x140b7852b0fc6 0x14e4309862f1116 0x7bc355818d1106)) (q (w 0xb443c8009059a 0x2c0258cd50c52 0x1f0a09cc8850272 0x104434e413f89a2) (w 0x856588875c82df 0x4e609c877f111d 0x2bd4048864901b1 0x4e40e2804b19aa)))))))) (q (q (q (q (q (q (q (w 0x36442188ac8443 0x1a042d880910492 0x88400483b9005a 0x16ba110c139038a) (w 0x2bd41248b2d0c8a 0xb466a85b10d02 0x4e435582210096 0x8c657e8b8a8443)) (q (w 0x1b141f181370359 0x177c36686c70d9e 0x33542d881ef1ab6 0x1a041248af50096) (w 0x160c36781ac846b 0x332c1f98bdb02ea 0xf941068137050e 0x314c36d82350822))) (q (q (w 0x1a0457a82490462 0x16c409c81ef005a 0x4e441f804b19aa 0x1cec13a42218442) (w 0xbf4002879f0136 0x12c1a88cd4846b 0x1b3c02c80a68477 0x309c5d586cd0d8e)) (q (w 0x9241fb842510da 0x335411d807715ea 0xb434082210b62 0x4c09c86ab0096) (w 0xb40094077805a 0x34d40c8887a814f 0x29c3bf8077005a 0xc1c3548d1e814f)))) (q (q (q (w 0xe2472e826d1162 0x29bc3148355087a 0x335407f869f0dbe 0xb405388930b62) (w 0x241dc81ef0096 0x16c4133400980ee 0x12e36f8c2e805b 0x332a03bcb870025)) (q (w 0x1862053c1850b5e 0x5a4053836d1746 0xfac21980870f9e 0x28044d1882b09c2) (w 0x1f9c07784990936 0x144c489e30b2e 0xa445ad885f098a 0xd1409785391216))) (q (q (w 0x29e00486810d26 0x4e605983b70351 0x64629583871849 0x42e08581690272) (w 0x18745e48b370a45 0x2740c2818b1a86 0x1a4c1a281390a56 0x5bc3bf81ef0d02)) (q (w 0x312c30e87ce8317 0x62c18f81848443 0x34fc2958387013a 0x8845e486a502da) (w 0x5bc05385630216 0x9ec148885f16b6 0x16fc46589071216 0x7bc2c68d35170e))))) (q (q (q (q (w 0x1a0434983450efe 0x29e29c800b0012 0x1a940b68d3f0321 0x61404e852a8317) (w 0x187422141918272 0x5c62142219896 0x62c110823b988a 0x1dfc0f7816f0216)) (q (w 0x176c1db822a8317 0x442088627008a 0x3fc00b40458fde 0x11407f801a8443) (w 0x2122022c77f0442 0x201c2708ceb1246 0x1d1c3a88a011332 0x3fe26285390e92))) (q (q (w 0x1fec2708c4d1091 0xff43f389991402 0x3cc07f815100ca 0x29c0da8b8101f2) (w 0x4bc2df8539098a 0x26641a340a78012 0x31cc26687ab0a76 0xde42fa8717122e)) (q (w 0xc0c002804d0e32 0x1bc09781b519ce 0x8e467040ff80d6 0x20b467b873f046e) (w 0x1e7c3a887751332 0x3fc40387fb1002 0x14037806b00e2 0x201c026406b825e)))) (q (q (q (w 0x544391875106f2 0x24ec0da830300d6 0x29c47f88d1126e 0x242df812f0efe) (w 0x1a043498345170e 0xc8c1b5406b8016 0x11cc1f9826d1ab6 0x120407580e5182a)) (q (w 0x1b2c31486c70d9e 0x123c18485b1115e 0x16c45d387f5184e 0x29ac5fb8436814f) (w 0x248440387b51b96 0xfac4a48849059a 0x8c4217873d0932 0x10420c8afd05b2))) (q (q (w 0x14e42d88cd5014e 0x24c44698945036a 0x24002806b1202 0x1a4c1a28af5170e) (w 0x2c69a887b0d02 0x29e283894080d7 0x309a072c39518b1 0x3ae5c3882b0b62)) (q (w 0x27405788f11b5d 0x62c1c3852b1a86 0x360c0df816d1a7e 0x7bc69a8b870d02) (w 0x1a943bf8af50dd2 0x3ac25a80ff9b2e 0x6c443480eb82de 0x2bd437489030012)))))) (q (q (q (q (q (w 0x8863408693068a 0x2bd4374816f01fd 0x1304225804481ff 0x2bd43748b8701fe) (w 0x38f2022c4610efe 0x10a41f584e10a6a 0x1fb44c487e3098a 0xd14481830317de)) (q (w 0x2e1c46a86810d26 0x24097800512a2 0x1ba407540ff9266 0x362407040eb95ea) (w 0x1eac3a3879f12ce 0x101467584db0fda 0x2544165886901d6 0x1dfc4aa8b8711aa))) (q (q (w 0xd144818933098a 0x243408693025e 0x2862075caf50dd2 0x10646a1818b0d9a) (w 0x6bc0d8822110d2 0x254400287ed17de 0x24cc3bf8b8711aa 0x240c07583a50012)) (q (w 0x1a4c1a28af50dd2 0x11407f40eb8d02 0x33ac23e84050442 0x24cc26280eb1312) (w 0x1ac053812f0dd2 0x34d457a800910f6 0x11600580770016 0x1ae20c8afd085d)))) (q (q (q (w 0x156c03bc011089d 0x13ac0358c270822 0x2e1c33b84d109a6 0x7bc61d406b8d02) (w 0x7bc1f240a789e6 0x10641fb80a681d7 0xdb4639406b80d6 0x2bd436f818c814f)) (q (w 0x114035868103d6 0x174094406b8016 0xfe44f7405d80a2 0x134437b85d481ff) (w 0x366c27884f70cee 0x4a66af86810d26 0x211c09483e9184d 0x1a04349834501fe))) (q (q (w 0x10640754129970e 0x1ac42380ff0252 0x1a043498345008a 0x16ca022c00b170e) (w 0x8ea035c67b09da 0x3fe2aa8e2d0a8a 0x2b1a094c01b0475 0x1da0b7c6270b0a)) (q (w 0x17d414d4077802e 0x4a2070c33901c2 0x53a0c5c54b0abe 0x2c3a0a7c79d0e9e) (w 0x1564094418d86de 0x31fc09441eb8a8e 0x109c21886470912 0x10540098c01128e))))) (q (q (q (q (w 0x3152009caf512f6 0x27d4145826b037e 0x1b14071830b03ca 0x2b4409483f70902) (w 0x34340098d350d02 0xb1c2d88c810d8e 0x2bd43758355084e 0x51c4bd8045061e)) (q (w 0x332a009c1ef0012 0x109c00983f31662 0x240a386eb06aa 0x2bd44bd8045061e) (w 0x2bd43c38cca8027 0xc3c37f8355084e 0x25ec0048147008a 0x10943238b8c81c7))) (q (q (w 0x15ec185841e83cb 0x8c421880eb0032 0x2f3c70580e303ca 0x2c943928355084e) (w 0x25ec57a80130dfe 0xc3c0a386810b62 0x24c2004c009008a 0x141c00440139b92)) (q (w 0x1e540bd833a8013 0x2f72022c2fd0f3e 0x260c14840e38652 0x318a0bdc9b701d7) (w 0x16a424941e59c9a 0x15d422682630756 0x8c61a4800a8443 0x18f432184550a51)))) (q (q (q (w 0x724647885c846f 0x143a11cc00b13b2 0x2d0211dc4d70282 0x85c41a42418a5e) (w 0x98e1d284de8497 0x9243c6800d190d 0x24279866d0b82 0x454124c10907ee)) (q (w 0x2962135c8d1112e 0xe3c00542758aba 0xa5e1a2800a84f7 0x2433f856f0ca1) (w 0xa761c788ce8537 0x30da153c55b19b1 0x159c2cb42c78c9e 0x45451742cb8936))) (q (q (w 0x16240a08b7a85b3 0x302180c1c10766 0x30626289a31402 0x2fe2189c58b1505) (w 0x162c2cc431f987e 0x87410f82ea8647 0xce207803285d7 0xca624584830f91)) (q (w 0x248215ec5190579 0x2fcc026877d0a76 0x1d3c3a887b3100e 0x2c021a2c3a5036a) (w 0x2fca1a3cb650776 0x28ec3be82c90e42 0xe9439483470a76 0x128c03a4347874e))))))) (q (q (q (q (q (q (w 0x845ac83471176 0x339c74e834502a2 0x4bc46688d911ba 0x235a03ac8d5036a) (w 0x24319863115aa 0x140c2c788df0d5e 0x1d1c4d18999183a 0x2446f43478e92)) (q (w 0xd465ac834991ae 0x14e4280805b18f9 0x6d446c8103098a 0x1ac2003c12d000e) (w 0x1eb44cc89a3183a 0x1a02dc3c70f56 0xd1c0a6805b06ee 0x4b467388bb0e86))) (q (q (w 0x18e446c88cd036a 0x1e02388dd0c66 0x5441a3840b0691 0x40968351000e) (w 0x1f22003c1b50c5e 0x48400540478806 0x40e465837700b7 0x48631186550da9)) (q (w 0x22fa096c5891225 0x216c15a898f125e 0xd1e4658aa11b96 0x19c3e48c4b10b5) (w 0x5440a68bf7125e 0x2fcc1d38b51116e 0x268c5fa8513068e 0x1ff427487b50ea2)))) (q (q (q (w 0x2364466859f100e 0x6d44908b4f088a 0x23446b888cb0a72 0xd1e4708c7111ba) (w 0x21c01f82051159 0x6fc04f87c907ea 0x1f821a4c92f199a 0x144c1a443518a36)) (q (w 0xd1c24c84a310b6 0x14e45a78c7111ba 0xd1e4688d7111c2 0xd263e481bd1521) (w 0x4f41a482ad1449 0xab64e384d70b12 0x228c0de80ef11d5 0x135c1568a1b06ee))) (q (q (w 0x35c4465813d138e 0x238463888d10a72 0xa9a156c34710f2 0x28ba153c2ad07e2) (w 0xa4c6aa42ad80b6 0x2b641e3866505fe 0x1ecc18a87b10a66 0x1d3c52a871b1332)) (q (w 0x6d41bb87490e8e 0x28bc07789b10527 0x235c46c88cd036a 0x35c446584510012) (w 0xc5416c8878862b 0xa9c47082ad11a6 0xb666488a96855b 0x2463b842318ce))))) (q (q (q (q (w 0x232c0db885b0882 0x32ba18ac2a71ae2 0xd1e0058a1b037a 0xbf458480c303ed) (w 0x7de1bb88a3098a 0x232c46c88cd068e 0x2446b84511ae2 0xab446888e10a72)) (q (w 0xc5618a82a711a6 0x235c46c88cd03ed 0x14e46b888cb0012 0x19c00384a683ef) (w 0x1d443fd81511092 0x1ddc3f689990faa 0x159c6d38b290a02 0x327c07c80f307ba))) (q (q (w 0x6d40978b8119ce 0x2364466831510f2 0x235c2288d711196 0x238429c84c50012) (w 0xa9c46982ad11a2 0xc560da89b0800f 0x232c3c187e30ea2 0x2a1a3c8d31ae2)) (q (w 0xddc45143498226 0x44e089800b06cb 0x1c077834710f2 0xa9c15688d10a72) (w 0x1e6b888cb11c2 0x232c47085390225 0x2342089c0ef1ae2 0x3482089c113022a)))) (q (q (q (w 0x682153c5e90066 0x23b40d0cd210b0a 0x11e41a842ad912e 0x114c50088070b36) (w 0x53407187490ea2 0x23341568125113e 0x35c446581b511b2 0x33321a8c53909f2)) (q (w 0x107466643678286 0x220469085870a1a 0x23846e4800b06ce 0x232c0898879000e) (w 0x37a1b3c6831ae2 0x234444b8589023e 0x5e40d540df86ce 0x14ec38d4179835a))) (q (q (w 0x233402d87490526 0x232c00488d711b2 0xd1c468810311a6 0x234c4d88d7101de) (w 0x35c446581b501de 0x2384089887901be 0x2374519833a81bf 0xbac15686e7024a)) (q (w 0x268c6748bf50d1a 0x201c3fe87b50f3e 0x2446b88d9119a 0x35c429c86831196) (w 0x44e63888dc8207 0x682081c1030d22 0x38a0d0c8971102 0x684092889f08a6)))))) (q (q (q (q (q (w 0x40e29c86830206 0x6b624f85f31601 0x40c149c2a710f1 0xa4a081c8e1000e) (w 0xa4e6b888cb036a 0xab65e2867308f5 0x200403380ab009d 0x10140df8bdd10b6)) (q (w 0x31fc1ff843f1176 0x2ca41568d210a2e 0x14ac1478b510f02 0x225c46c88cd0eba) (w 0x50c3e4801f024a 0x23742c481a10282 0x6140ca86dc809f 0x19ec5e2896b0c5a))) (q (q (w 0x28c1cc83310cea 0xbac0278261040a 0xd4446e80f31242 0x23644668c710b12) (w 0x2d3c0a081430f92 0xc0c15388790a72 0x232c00488d70526 0x1a0c0d081251ae2)) (q (w 0xa4c47088d10206 0x3482027c00701be 0x11a051c5210b0e 0x28c3d489cd0282) (w 0x13c5248c95000e 0xc24005404781be 0x32cc1118162809f 0x6bc0da88791436)))) (q (q (q (w 0x2c6b888cb112e 0x1a642998ad68147 0x40e00383128157 0x234429780df199d) (w 0x3420d0c8e10a72 0x1f2450680370fba 0x129427b8329061e 0x40c63b81af0146)) (q (w 0x6dc42d81b510f2 0xde06f8d711196 0x9fc5188cab01a1 0x1f5a051c09d0306) (w 0x20c06884af1736 0x28c0c281690f92 0xdc63b8261013a 0x21e406f8103016a))) (q (q (w 0x6dc42d81af036a 0x27b201bcd711196 0xc8c64880a3931e 0x112c44b80370eba) (w 0x6bc0da8879016a 0x35c446581b710b6 0x21e463b87c8806f 0x232c0db885b036a)) (q (w 0x105c25280a31ae2 0x163422580b5006e 0x6dc42d80df0206 0x35c446581b510f2) (w 0x6a415080d0806f 0x1f6c37383fe8147 0x225c13683630cfe 0x191c1ff40d18012))))) (q (q (q (q (w 0x1e12102c6dd0fb6 0xf041da80c31036 0x197c33f82050746 0x213c4bb8bf50d66) (w 0x29b43d687990fce 0x3641f5847f16c2 0x9bc141827f007e 0x2c1b280f501a2)) (q (w 0xdb405180b3070e 0x2640c381850a4a 0x2364466801f0106 0x232c00488d7112e) (w 0x5b428b885b1ae2 0x21e2051c8d3098a 0x28c648809102b6 0x6dc42d81af11a2))) (q (q (w 0x232c69081b510f2 0xdc690813f1ae2 0x11c06f800711c2 0xb6201bc1a10206) (w 0x23440de80bf0146 0xe8c1ff40a3827e 0x31c446e867f0e62 0x232c00480a310b6)) (q (w 0x1de2051c1bd1ae2 0x5445fb879f1332 0xd1421b88070ff6 0x4bc490845d009a) (w 0x2c242b38113017f 0xc0c5a488d1068e 0x232c46c88cd025e 0x28c43c85171ae2)))) (q (q (q (w 0x34aa051cd2111a6 0x188437384ab042a 0x233418180be81a3 0x4bc67388cb11b2) (w 0x34446e40bf9ae2 0x225c43c8347017e 0x34205fc8d308ea 0x27c465740d1912e)) (q (w 0x6b40fb4113837a 0x2374089800b06ee 0x2fc6b888cb01a2 0x68401b80a311a6) (w 0x1c06f80470206 0x1b9c69540bf91c2 0x7cc49088dd01a3 0xe9c07b80f105a6))) (q (q (w 0x2a2c18187a50746 0x2364466812f05fa 0x232c1bb800911ae 0x2fc13588791ae2) (w 0x37c08180070146 0x23840d0804711a6 0x170c3ff4113806e 0x132c67580750ef2)) (q (w 0x33dc22e81510042 0x1e7c3a889a31332 0x13440387fd0ff6 0x236446689210606) (w 0x235c2c68d711196 0x11d4317812f0012 0x28c13588790226 0x40c0d08037000e))))))))) (q (q (q (q (q (q (q (q (w 0x234c05f80df11c2 0x6fc603404d808e 0xcc442d827d050a 0xe8c3ae86751aa2) (w 0x1b9c06886d31866 0x2364466867f0c42 0x23746b888cb112e 0x21e4089800b009a)) (q (w 0x1c05180bf04d6 0x37c02388d30206 0x1e01b81a111c2 0x95a01bc3430015) (w 0x2a023c253064e 0xd2c005404d8732 0x28e195800a80eb 0x2a05fc32f0015))) (q (q (w 0xcb400540d1930e 0x40e198800a81bf 0x2a089c3330015 0x474005415b9392) (w 0x41e083800a823b 0x2a08bc1170015 0xc9c00541238246 0x6861a0800a830f)) (q (w 0x2a0fbc31d0015 0x8040054205860e 0x81e103800a8403 0xd52105c20b0015) (w 0xc3c1ac4215861e 0x9ae18783568447 0x2a106c30f0419 0xe1c005427d873a)))) (q (q (q (w 0x3a618780e88507 0x2a142caaf0015 0x2ce4005428f962a 0xa86497800a8527) (w 0x2a153c39b0015 0xc3c47d42ad991e 0xb665df800a85a7 0x38a2183cc3b0015)) (q (w 0x7b40054309861e 0xc4e730800a83db 0x2a18ec52b0015 0x28ac005432792f2) (w 0x93e127800a8653 0x2a195c30f171d 0x1ae4005432d9566 0xcc65d3800a865f))) (q (q (w 0x2a05ec30f0179 0xc3c53e43218642 0xd0618786a08667 0x125215cc2b90015) (w 0x36140054343861e 0xd1e1878c28868b 0x2a1a5c30f14d1 0xc3c22b435198ba)) (q (w 0xd5e698800a86ab 0x2a1accabf0015 0x350c0054363998a 0xdae6bc800a86cf) (w 0x11ba1c3cc410015 0x46c005430f861e 0xe26615800a8237 0x2a0fcc1f90015))))) (q (q (q (q (w 0x2084005410f821e 0x42e085800a871f 0x2a0c8c1910015 0xa74005406b80d6) (w 0x2e023800a853b 0x8c272866516dd 0x12e406c4025804a 0x24f40048934808f)) (q (w 0x58403f8388872b 0x4ac6f4438982ba 0xe6e2d88cd68733 0x4a21cec1111c3d) (w 0x31ea1d0c5490ab6 0x53c19d43ab81ee 0x67607b819c829f 0x250a1dac1270e25))) (q (q (w 0x8821ddc3950006 0x24aa110c9b90dc6 0xa321e0c07b1536 0x210448b428d8c26) (w 0xfe62548c4887eb 0xc721fec36d0205 0x3a8a200c2831376 0xa8447244038386)) (q (w 0x20f457385aa8823 0x2a4a20bc57303fe 0x15418383590cee 0xc1e1a884290866) (w 0xfc27985af13a5 0xd44495820b0246 0xd6614985b8807f 0x107624c84a31d2d)))) (q (q (q (w 0x1f4a20fc6871835 0x16246e7437186e2 0x64409c8282884b 0x64629d81ac8273) (w 0x2f12213ca590f8d 0x23cc4854439899e 0x2ee00180ba887b 0x2f5a222c4d50ae1)) (q (w 0x996132887113be 0x110e08881050885 0x6bc08a8b910491 0x3bc1fa4115915e) (w 0x234c19982490a5e 0x34d45ca8949129a 0x22bc08a867f18e2 0x357a08ac93107ee))) (q (q (w 0x8042de42498826 0x112e56184328667 0x1fe2226c5071295 0x2a146e8426384c6) (w 0x113e4a58b9518be 0x1afc0c5847b15e5 0x252a22ac69f0d7a 0x1a344a5445798e2)) (q (w 0x11664a586df0cfe 0x1db469982330495 0xd94077819b0f32 0x11644a681bd0a72) (w 0x234c10b844d1282 0x252c0048943089e 0x45422b894905fa 0x252c22c894d06ee)))))) (q (q (q (q (q (w 0x177422b8948822b 0x252c0048943022a 0x2a1208ac44f11a6 0x1d40de8389055a) (w 0x240208ac94b022a 0x252c08a82339ae2 0x292c2e08432822b 0x3852156c3f70212)) (q (w 0x121403b43898576 0xfdc2da842f08ca 0x292c2e084d10cee 0x4a2156c2ad0212) (w 0x150c2a68d391782 0x1fbc03f8a9f07ee 0x42615688610212 0x270a226c4ad1781))) (q (q (w 0xc3c54942ad855a 0xc3e1fb808d005e 0x2b3c0408d4b002d 0x19dc26882d307ce) (w 0x292c2778a59103e 0x12ac462444f87ee 0x134c03b82d307ce 0x23ba22bc3f71496)) (q (w 0x24aa22cc0170956 0x192c04b824d0d2a 0x10a455e85b5097e 0x4341f283e9085e) (w 0xab452584571526 0x113c2ad854908b2 0xc3c225409787ee 0xfdc2278549012e)))) (q (q (q (w 0x11641988448812f 0x2a4c09f867700ee 0xd44525805b145e 0x1da04bc3f7012e) (w 0x1e9203bc4d309a2 0x2045e0413f825e 0x81c2de430f8892 0x19ac60b43518c02)) (q (w 0x85c4ca89608893 0x8c4a9444b841e 0x150c1fc83b08047 0x24340da844f92ae) (w 0x115e1568891012e 0x3562227c097089d 0x1ec2264459821a 0x12341e0842a889b))) (q (q (w 0x12b405a8be90ec2 0x247430e80768783 0x11641e083a109de 0x25c4b883f71496) (w 0x6cc4388457035e 0xf061568891089e 0x694169817f09dd 0x47c02d83f7090e)) (q (w 0x47c124892a82ff 0x2e4028817f021a 0x47c5ae892b045e 0x15746184051821a) (w 0x14427b8a93021b 0x14604b83f70882 0x63c040834b04f5 0x16d401884711256))))) (q (q (q (q (w 0x341427a8077157a 0x1441d0881f07ee 0xd1c55e4077812e 0x15404b83f704ce) (w 0x207c08f892b0102 0x16c04b80510742 0xcac568405580ee 0x20402d83f700aa)) (q (w 0x207c03b811f1256 0x15604b80510742 0xe8402a8677153d 0xfd2028c09700a2) (w 0x15744ba805586ee 0x13bc0778b5d0a5e 0x19dc22c8a931192 0xf0404b897107ee))) (q (q (w 0x15745684077921a 0x8bc5ae881f0ab6 0x16d40188287041a 0x25c1fb8077157a) (w 0x2a4c517810c8063 0xfdc018805b09ee 0x7040284031812e 0x11ec1d040318062)) (q (w 0x19e433d831d0642 0xca406f82070cea 0x292c02d827b0226 0xebc4a54051812e) (w 0x35f4209803e80ef 0x150c1fc842b0a9e 0xfe01883f7012e 0x292c2a183f9060d)))) (q (q (q (w 0x13da086c09707ee 0xf720bfc3f700b6 0x282c670859f093e 0x1eac3d985651336) (w 0x85c16689170bd6 0xbec691824a8493 0xdb408980df03e2 0x85c5be806f0492)) (q (w 0x4bc16685dd102e 0x16d40f5817680df 0x1bc4b085b11a1a 0x14bc1e0896907ee) (w 0x25c4028890d02fe 0x22440868957012e 0x14603b805b055a 0xccc127846d15a5))) (q (q (w 0xfdc0bf805111be 0x24aa028c031012e 0x43c00581230f46 0x18446b182810206) (w 0x229c495400b88da 0x1814081810f0246 0x19e4005806f8d76 0xfdc1008333157a)) (q (w 0x40a005c031012e 0xfdc0378d6300b6 0x1be2368031012e 0x1bc103855d0c21) (w 0x2af2037c46d012e 0xe8203bc67903ee 0x1dd42e68871095a 0x14bc24c859f100e))))))) (q (q (q (q (q (q (w 0x25c44ab89610bba 0x10b42028816821b 0x215c2ee894b021a 0x16c40f8818712c2) (w 0x1dc03785b50b7a 0x224404b897107ee 0x14401883c1055a 0x5fc00588df007e)) (q (w 0x11240b48e7e8017 0x1040e083b31256 0x1f2c2b1815f1652 0x32d407780f701e2) (w 0x24a4097813f19ce 0x25c44ba81ad12d2 0x339c51d403f8b62 0x2a2c0978303074e))) (q (q (w 0x2b4401f890d1242 0x6b44b4892907ee 0x25d400582ad1122 0xf04227809712e2) (w 0x369c38f8d6c807f 0x17ac07b80f10f5e 0x6b416683f5122e 0x18cc6f28ddc80a3)) (q (w 0x1acc2cf865d183a 0x26643b888070d6a 0x1d1c3a687511346 0x2ca44a984770e92) (w 0x1be3df80f701e2 0x1de4fb874f07d9 0xad41678a1d10e1 0x10fc0e0807700de)))) (q (q (q (w 0x6b423a85651b4e 0x24a44b48051121a 0x10fc4a98cb480a3 0x14447a80ab03ea) (w 0x252c0d6803f11be 0xe842ad84750872 0x25a415688911252 0x25c4b880310782)) (q (w 0x14bc0058975089e 0xfb423b8a0e807f 0x123c2448a3880a3 0x2b441d984b70892) (w 0x156c04b803107ee 0xfc1bb890d0742 0xfe0058975012e 0x298a037c40f085d))) (q (q (w 0x1de5408d3f0382 0x1d04438807116d9 0x2b82055c36d0382 0xdb4055890d1302) (w 0x24a43ae80770326 0x22444ba858d12d2 0x14438c407791be 0x341433980768157)) (q (w 0x207c3f7811f1b26 0x199c23885f10832 0x2b442da81f1050e 0xfdc52585b10bbe) (w 0x25c4b880310782 0xfc43f894b0016 0x39a03bc2ad089e 0xc6c097814d0e9e))))) (q (q (q (q (w 0xf044b48a551346 0xab4448800b12ea 0x13d4077887f1296 0x1c62086c03f07ee) (w 0x1ff40a9814d0046 0x25a4494810d0e92 0x25c4b889750782 0x2244227887f1296)) (q (w 0x2af427a80ef055a 0x8e01f83f703e2 0x4fc3c980f712dd 0x262a086c02715c2) (w 0x863a78a0b0042 0xcec18b82950755 0x843ce8793137e 0x9c086837306f6))) (q (q (w 0x284a013c12f05fa 0xcec682879901de 0x9c061821f0986 0x25c401182fd025e) (w 0xf044b48929012e 0x2244227800b12ea 0x252c03b8961055a 0x122011c03f10fe)) (q (w 0x12641c5402781ee 0xf0401384051472 0x2c22780f70062 0x224409782ad1122) (w 0x4bc4484027855a 0x314438403f855a 0xc3c22f82b5095a 0x2b4094859f04ae)))) (q (q (q (w 0x1cbc228849f11be 0x10dc4fe820f042e 0x4bc4cf83a70676 0xfdc525822305fa) (w 0x7c01889691252 0x159c05e89610002 0x1a2c2ae881f0aca 0x1cd43a3899b0ac6)) (q (w 0x1ec43a888070e9a 0x1ecc1e0874914aa 0x9c669890d0e9e 0x25c4b8844f0046) (w 0x2c156889101ee 0x113c669890d062a 0xab444880f70046 0x24244a540278016))) (q (q (w 0x1812013c023004e 0xc41fb887f00de 0x8a037c0230093 0x334c01140778aba) (w 0x3743ab8166815b 0xe940f98437099a 0xf544cd82fd133e 0x1ecc3d887471332)) (q (w 0x5343a48a550e9e 0x494056890d018b 0x252c01180bd12c2 0x2c227802700de) (w 0xab444889690782 0x1adc18740dd9252 0xda207bc3f71496 0xb3440e863d06ea)))))) (q (q (q (q (q (w 0x237c2ee8051122e 0x12640b2812901ee 0x35a458f859d10e2 0x113c35583c11252) (w 0x2f44b0809712e2 0x8c005806f1296 0x1d1c3d582ad1122 0x280a028c8270ff6)) (q (w 0x10438988b306ea 0x3c401387ab028a 0x3414669890d09a6 0x113c037807701de) (w 0x25c449489690782 0xab444880dd012e 0x245207bc0230016 0x206c2f888711c4e))) (q (q (w 0x11ec6cc860f05fa 0x22ec38984510252 0x14046f2840b07ba 0x3dc4cd899907aa) (w 0x19b407880271496 0x334c48684d10ce6 0x1dc0778d050986 0x252c05e8961024a)) (q (w 0x25a41e0844f00de 0x37404b89711252 0x8c00582ad1122 0xe8c4cd8dac81ef) (w 0x2c07b86130dba 0x1bc4a582ad1122 0x3bc68286730cda 0x1d72086c07701ba)))) (q (q (q (w 0x1eac1e1897f0c16 0x184c36e83a3021a 0x19cc669890d01ee 0x3740778d050cda) (w 0x8c1e08a4b00ee 0x3de256812881bb 0xad4438860917d2 0xf0c6e58aa112fe)) (q (w 0x25c4b8844f0782 0x207c1568891121a 0x18fa086c0230aba 0xb4403382911b7e) (w 0x6fc02888710946 0x19b436e88b90c26 0x3bc0788d0509ea 0xfdc74e814d02a2))) (q (q (w 0x113c01383c11252 0x2f44b0809712e2 0x1d1c06e806f1296 0x2c48688270ff6) (w 0x157440f82ad1122 0x1a2c34f810d0746 0x252c09787ab0046 0x334c156889100de)) (q (w 0xa3436e40518046 0x22ec16483750bee 0x1c5c63d866d087e 0x3c41d1821f1a0a) (w 0xcec40d83a501de 0x3a7417e80c5137e 0x24a403b83d50d3e 0x113c01383c112d2))))) (q (q (q (q (w 0x2f44b0809712e2 0x266c037894b0046 0x2b448680511332 0x4bc15688910016) (w 0xab4448806f1296 0x1bc01f894a80a3 0x13fc3b2814c807f 0x16744038751007e)) (q (w 0x25c41e089691176 0x9c3c48717012e 0x2f44b08ac51252 0x252c02885630046) (w 0x2244005844f00de 0x4bc1ea400b855a 0x1bc4a589990016 0x2e1568891089e))) (q (q (w 0x5942a085170251 0x1234355809709ba 0x21c424c849b1472 0x166c6b48b1f0b3a) (w 0x1442b1800b0ff6 0xf04018844f0046 0x25c4494889112d2 0x345a005c097055a)) (q (w 0x81c08140278dda 0xfe28388de8063 0x2352025c67f0095 0x1a94222403f807e) (w 0x19e60185b680a3 0xf6a031c0b900c5 0x1384271845301f2 0x11e41bb82bc80df)))) (q (q (q (w 0x2b65a2810280ef 0x1e46f8d35000d 0xfa05cc0c10175 0x1a0c6b54007800e) (w 0x295c0908af2807f 0x265a05ec4b30c06 0x2ec2060cc0b0c42 0x1bec3db83811ae2)) (q (w 0x3761a68006818b 0x43641d80090fed 0x230c09e88771761 0x47e34c8bd4821f) (w 0x486093812b0e11 0x2a609087950151 0x142cf80e3100e 0x268c4c6412181f6))) (q (q (w 0x105457441239402 0x5461008006829b 0x1c1c3ed81e10251 0x57e36f867f0d3e) (w 0x1a0bbc0fb048d 0x82c15c417f84b2 0x13c06f4117822e 0x19e406f4187820e)) (q (w 0x41c02780be8327 0x41e23f80ba817f 0xe4416c8cbf0639 0x7ae4d28596835b) (w 0x22d41e8864d0b69 0x81c0fc87ef07c6 0xdc0c981c71966 0xdc0c382b903d2)))))))) (q (q (q (q (q (q (w 0x2c49e4037822e 0xde13d8036822f 0xda03ec07d000d 0x1bac5b840378692) (w 0xefa0c3c0070cfe 0x9540034193880e 0x7ce08e810283d3 0x36429384630021)) (q (w 0xf340c7818517a6 0x36a0c7c0990796 0x6d443440db8052 0x6dc44341f790aa) (w 0xfac46d41f98362 0x15fc2c281288403 0x17f40338a048447 0x1fba033c3e90fde))) (q (q (w 0xf8c461824798e2 0x19e03387d08493 0x3a82127c4bb07f1 0xc2c1c242558012) (w 0x966374829a84af 0x18720fbc1f903ed 0x1a1c45041f9837e 0x5be342816e851b)) (q (w 0x2ea041c0830739 0x25c44a4295987a 0xae62ee85c88537 0xe22096c6870259) (w 0x7043b042bd8bba 0x42e00c810a85a7 0x1d02185c58307fd 0x128c1bf430f8396)))) (q (q (q (w 0x4e60df8138862b 0x115218dc1bf0801 0x7d40ef432183de 0x33e0e580ce83bf) (w 0x1c9a0e5c1b50e95 0x3e40124329837e 0xcae17e87a0804b 0x1a199c353000d)) (q (w 0xb8c00342e185c2 0xb96172800685c7 0x1a0fdc1fb000d 0xbb400342d585aa) (w 0xbbe177800685db 0x1a19dc34f000d 0xbc400341a18342 0xb5e16b800685e3))) (q (q (w 0x1a047c08f000d 0x25400340938126 0x2260448006812b 0x1a042c085000d) (w 0x204003407980f2 0x89611280068103 0x1a113c227000d 0x80c00341fd83fa)) (q (w 0x23604680068407 0x1a126c24d000d 0x94400342318462 0x1e129800684a3) (w 0x832115c22f0455 0x8bc1ae420d845e 0xbd611782f484a7 0x9aa10ac22f0429))))) (q (q (q (q (w 0x5442dc422f845e 0x16e4143820c84d7 0xccc34943478b6a 0xd3604a842e8697) (w 0xd321a7c0970fdd 0xd360f7824907ca 0xfa4124834700e9 0x1fbc55b834d1256)) (q (w 0xf942ea42499256 0xfa43f7861b03de 0x73400e434d8d0a 0x1fd407d813f0362) (w 0x37244048377176e 0x924402834f0f9a 0x24ac6b887cf00ce 0x2f7422983dc803b))) (q (q (w 0x1fb4403810719d6 0x2fbc07980f90fc6 0x339c26283031d3e 0x24aa033c1b5025e) (w 0xbc402341cd848e 0x6640268e80808f 0x65608e81950eba 0x3441c3847b0639)) (q (w 0x2dcc62340d1823a 0x2f1c2874199874e 0x16f42db83f30cd6 0x91e2de83fb17d6) (w 0xd3e4b4800912b5 0x2444481e71209 0xd7637c8a3686a7 0x31a21b4c5391c41)))) (q (q (q (w 0x13745d889c70a26 0x22ca1bfc9751186 0x4f45264381952a 0xdfc5d881110116) (w 0x39ea1bfc97509ba 0x2dda1c2c20307f6 0xb5c63543878c12 0xe2e64b8a588713)) (q (w 0xe2c63f854911d1 0x4dc0e643918872 0x135c0e6439d8276 0x6f44e385131976) (w 0x85452343ab827a 0x23404081cc875f 0x1d1403481ba8783 0xe9439b8b510eb2))) (q (q (w 0x90c3518cef074e 0x1dac3c589171272 0xbf44a889190f56 0xcaa034c2cd06ee) (w 0x6ee3e5877d0cfa 0x1acc35a86990be6 0xe940ef432b86ee 0xcdc670881b0496)) (q (w 0x1e2c3c8899b0ee2 0x2f9a0efc21705fa 0x2ef4309866317f6 0x85c4cd880b1822) (w 0xd2e33f834a866f 0x2d1a15ac2b5000d 0x1a4a1e5c5b10406 0xb3462d43d18676)))))) (q (q (q (q (w 0xd1e33b834687c7 0x8b60bf822d03d1 0x5a40b58a890399 0x2b2a1f2c1a70356) (w 0x30c03480fd1336 0x17740ef82710d46 0x24cc4aa8959098a 0x24641568c711a6a)) (q (w 0x79c481814712a2 0x353410b807505fa 0x1a6004894f0696 0xfa6280847d09fd) (w 0xb0415b84371119 0x1a60348956856f 0x13ba160c07918dd 0x33ea1a3c3f7068e))) (q (q (w 0x7ec00343ed8d0e 0xfd6112861e83f7 0x4400b801b0399 0x5e01e820c8023) (w 0x6e30082e50cb1 0x9b201ec1510b79 0xf4c353862905c2 0x4a2172c6d70db2)) (q (w 0x33d21fcc1351046 0x5400e43ff83b6 0x16da007c019001e 0x7200ac60b03fa) (w 0x5fa00cc07d0112 0x250200ec281050e 0xb0c21f406980d2 0x98e014826280fb)))) (q (q (q (w 0x4b43ae864517cd 0x9ac01e83510ce2 0x10242e3403d8b12 0x27c0588128825b) (w 0x1b6a058c0d501ae 0x2d400840d58276 0xc3c0428bb684d7 0x33c0c181810582)) (q (w 0x33e0eb82ed079e 0x420c0c1d31569 0x1b842fd8927017a 0x110c09440bd8d3e) (w 0x144c09e834311da 0x2f2007c00f0066 0x93c28240bd8d0e 0x14bc0e180510307))) (q (w 0xd841918010850f 0xfec70f42c1838a 0x19ec02f83668587 0x2b202fc0a30226) (w 0x16f42db83eb0cf2 0x15b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,67),(3,792724804889280552),(4,2040039),(5,2031829),(7,74962256221641873156153397),(8,14631420108),(9,529902414494705247877689942041),(10,139103388934184),(11,887303695665373225),(12,689131016530862120),(13,1153054009718054952),(14,1067454278367510568),(16,4783680005045774749157731231672740740323229702),(17,16913465557),(18,102770058244427991996243973),(19,132506252337342),(22,16980435149),(24,846774598091571252),(25,14430101657),(27,12953264180),(30,8892299025210900119592),(31,139104932864215),(33,136899398729752),(34,8782592875429484397964748338118660),(35,72845344517507293060857896),(36,139104865673429),(37,1139547609822363810),(38,12684992564),(39,12013690932),(40,15101288663),(42,309519165370242854677112946708),(45,14295408692),(46,1040451373978804359),(47,609139043068906719014219448372),(49,7637843850511506276487),(51,20771337624602265345217226194257518617),(52,123159664861280),(53,8744716073670656098356),(55,6896281736338511092681136528801817),(58,136901614051380),(59,63144820480370397701593152072028954656),(60,79723788034088),(62,2292174755704676234238833057022001),(64,9195020328),(65,882795697186939013),(66,79723788017704),(68,84121834528808),(70,9195003944),(71,84122371432488),(73,9731907624),(74,10268778536),(75,1974485),(77,15975173135897138208809),(81,846777896962129972),(82,74961518311344329976971412),(83,467979117951187301073590493216),(84,1072081766130015059434425999364),(85,3925312291963820732886496538083335138504343577),(86,102767402377213166832230452),(88,594277112988789785409853915271),(92,126035018114759726174216270),(93,8322211925),(94,139104395911330),(95,828752501658509364),(96,77380144767882725345034402),(97,463918595878305799),(98,16980385985),(99,120409275236502),(101,1139528917117837474),(102,1153054010859290817),(103,4503227304565244935539765395202088),(104,74356575687098712261173300),(106,1076444433715691663),(109,3099219650765100589062),(110,106115288473640),(111,846777896961998900),(112,63144617656279801867635549889936670724),(113,309514329408777521576945041428),(114,123709689479301),(115,1059714456471250064457295142932),(116,12013756469),(117,10367579129515149041681),(118,131956295262421),(123,1080983771363770513),(127,131956496638158),(128,136905707692084),(129,846774597487591476),(131,1531277205459083332),(132,131956496572569),(133,999887088072663092),(134,119860593524838),(135,139104865165463),(137,846777896022474804),(138,14362550358),(139,2031700),(141,138546787024920),(142,10000310324),(143,1711436583985127484),(144,20771155055677524580047654217815629828),(145,15385147566806989971524),(148,131956026753228),(150,108202919607636519910236167),(154,1153048513301045438),(156,8191084036539003576372),(159,3210003713942310035476),(166,127008694264018),(167,1844845557902167146504),(168,11073388584),(173,846764700742025268),(175,139104932987070),(178,16980222097),(183,1153060608331669711),(184,1126021967399051411),(187,25691887514817985297719318),(188,999903580948439182),(189,34155733486817281222803473),(191,828759099466383400),(192,869295893421031557),(193,1013430877068910752),(195,16711688232),(196,923341288442642580),(197,139104328851662),(198,19647332230744382502076436),(199,636359517689497831742335156357),(200,4612194978516762591264),(201,170158797820731854187705256459707433205804),(202,860276599404142644),(203,279807698175895012607363776544),(204,8295715997649886034610745036185608),(205,15385147560759206092853),(206,11363433067675876794373),(208,106115287646248),(214,72845455206987181245661236),(221,1182062011631151234645120477179426128735338500),(229,29318849481633906582274068),(230,9798992004),(232,7932996257091664658577),(239,765081100343942785383006642217),(240,140754468946125),(241,169877902245910),(242,77380476935390587122335943),(243,16711688345),(244,828753601908244520),(245,1715924790651093072),(246,8892330547110898663476),(247,163),(249,846774597487468596),(251,1008889889078911009),(252,13758505095),(253,6494033127949890265128),(254,11611185192),(255,136354543149262),(256,1531332183590658133),(257,11074052136),(258,12550823988),(259,11611185204),(260,114362363740231),(261,11074052148),(262,774709854475821097),(266,864792843481686057),(268,3300654586388159879863221498903696558469988356),(269,10367633169960086642720),(272,1139542662556950743),(273,131956362371276),(274,127005338427432),(275,127004801294376),(277,95668719894569),(278,8486331026406911295528),(279,1116998273119723561),(280,136901613223976),(281,136903559659584),(282,71946615422697772792056404920250810372),(283,500914421643819640010615308132436888911916),(284,8855450566462081663028),(285,135254830145683),(286,89462466222551896017911816),(288,8154023877266649817113),(290,10920940892388331790341),(291,1117022464390086820),(292,84122438516868),(293,10920981455023158665252),(294,101715899654184),(295,15101280465),(296,828759099600830504),(297,1116998273120534569),(298,141303955112000),(299,139101174456467),(300,136905305628891),(302,18611342099260499994968268333807779889),(303,3910998008641286946860),(305,32038932580268223836233749),(306,74960522038530166714597392),(307,16980394189),(309,119860458823823),(310,102266259734690),(312,1387177409069359124),(313,6510963001938073101909690027442201),(314,16980287621),(315,112713230590088),(316,120410953269398),(317,12953559092),(318,16980090932),(321,103915527094324),(322,846777894210412596),(323,15101255773),(324,1445703311289425927),(325,1017908634280214676),(326,1153053461439013079),(327,1022420481855488052),(328,12987016787981905371153),(329,1022418281489924148),(330,12986944728738264948768),(331,136902151184436),(332,122058341351574),(333,138552760959124),(334,137451907014708),(336,14429610036),(339,1139543211305615412),(342,1745049),(344,131957436235919),(346,747687707224186920),(347,122112945239820544485171238),(348,13208377720165357707305),(350,13577312601638340780073),(352,918838787857105041),(353,738671712481116293),(354,14610330271413866733609),(355,9187469458837174001826),(357,12987016787981905879119),(361,8191223660772775305358),(362,106114751782952),(363,97318524297256),(364,1085464827848171572),(367,1085469776657268881),(368,106114751766568),(369,97318390079528),(370,42540285909875206897979415621432246312),(373,2150190459327278751536607739977749),(374,106114751537192),(375,132504104607784),(376,132503030603816),(377,132504104698001),(378,8855301943827497320489),(379,9445872508950931685538),(384,14429986963),(385,562985691508899862),(387,8855396536463578644532),(388,8264825944947502260245),(389,9076879074634203906208),(390,1139548159443697837),(391,66498041373286456242569352),(393,684629065969598488),(394,4169401061503622676497),(396,37782326446705681499455508),(397,8117351107837740326964),(398,95669055668276),(399,1085473625686360226),(400,1153060609338507500),(401,932349587208978577),(402,16174915748),(403,103366442246196),(404,477902286077393004113463222412),(405,34712057837009096456689305059443140879224660131844),(406,139100570148916),(407,9445849989302453633076),(408,15167692852),(409,136901614051368),(410,124825649627337670324174911),(411,1022614038504772721218538749993),(413,136902151184424),(415,136354543165644),(416,1139537709519003701),(417,74960485086491376385949749),(418,136903627317300),(419,990909024868671529),(420,10268876852),(421,16711360552),(422,127003392000132),(423,876646),(425,136896043286552),(426,9297843628468399939605),(427,7231862344207974834228),(428,882806693041438772),(429,1116994422614433833),(430,1139543211641372736),(432,120409275179158),(433,132506319167540),(434,4612100396326712680468),(435,131951395651636),(436,114852565035850290759737397),(437,6936804515419081547828),(440,15089999660526313381934),(446,163427430323348531806663131140),(447,136349710516309),(448,8194373286363085913979190149120020),(449,136355549814977),(450,9298239958433171284008),(451,139102986543292),(452,7674633752568625463336),(453,14295875717),(454,2398355979149968146454),(455,132506654711860),(456,120410953392290),(458,14227914836),(460,1261030437329993735),(461,15503491205),(462,10268893316),(463,56494725384528361937416607972364173316),(464,131956228137166),(468,1108018014384038050),(469,1761433),(470,106115691282594),(471,9187446928190558609449),(472,15101239504),(474,14942159951025582161924),(477,1139537163924963430),(478,1139537714083274914),(479,2535563671855448907461402672087084),(480,9799016488),(485,127007888285736),(488,136905708019752),(490,1540284404982276118),(491,15089819494548301324294),(492,114363101937799),(493,3911115110478942609412),(494,262474421489161483201370275844),(495,8523395679381877997718),(496,27381252195),(497,34155954726160521744351254),(498,67102393526068135914029188),(499,950348591616016516),(500,1540278906820091926),(502,132505581133986),(503,178125984538628),(506,9076883578784056729640),(508,9445813956658553520318),(510,801730903558037556),(511,77379554359468629979152546),(513,1013431974700933262),(518,1468229558850871302),(520,1080987620056530996),(523,1153057859149947040),(525,127008761372879),(526,614071458125209349542170599505),(527,999917329072046230),(529,1035945575865442438),(530,14430027929),(531,1117013668162347142),(539,1819512527936544812),(540,14430150863),(541,1000352269977598010409617891360),(542,16107044928),(543,15053020595190753755202),(547,1085494517548196002),(548,130857119236286),(549,136355615416359),(550,113812608000135),(556,1745043),(573,137455463948463),(581,8117526762517664243845),(584,968387732090126486),(592,12987070831176427241489),(594,122060555886739),(603,16644825292),(612,885524789128048197636),(628,13023815693936053395461),(643,2040033),(644,1878068121400131637),(646,122060220711062),(649,1761415),(653,1531276106215890964),(655,31435871731111196553953302),(660,279808000370424893023302664236),(671,3099161102320341663748),(692,591773122211789248687122382928),(693,8892253978219376681096),(694,1108009218089869462),(696,137454054760658),(722,1153045214564884673),(727,138554573168781),(741,13288669317),(744,11806353092076122742801),(756,136903896260761),(757,29319919527907518755242016),(758,1950163647850782745),(759,3456759802610970293228242346074146392454111236),(764,504463086280081412),(771,1153054009516892333),(776,1135039063399170220),(786,1153054009650970799),(800,93695662018141302076833814),(816,3837386685926659637273),(819,124258572877960),(830,1787976885251268612),(839,29319919527918515348176916),(840,12987016787981436035104),(849,11363757328498919055401),(868,13614165527149926465544),(872,136349710696585),(876,140753462083774),(877,131401304367238),(890,7674566190327542120583),(899,1153060609338237118),(901,1769950938648330244),(902,7121298999747529801873),(904,124824616366432827151122451),(905,1823994134176776196),(909,15385147558008749203476),(910,1261030437799796743),(911,3449113),(912,11843318661460032880688),(916,309519165997544756919495245870),(918,9298239989223523713188),(920,4169401060404111065105),(921,1139543211775852706),(925,1396163716596441095),(930,14647097636781151133702),(935,3514649),(936,3547417),(937,591769494917781035589902401574),(942,12819202210),(951,2892073),(954,3547433),(957,16175079577),(958,14942340130748496445506),(961,1531277205459083284),(964,1540282755445891091),(966,1035945575193837702),(967,15385147558008749203492),(970,3547445),(975,3547447),(979,208915598762076),(984,96725429056282854917668884),(986,3547457),(988,932333093527847048),(989,3318085),(991,3252551),(992,10330613578272711319569),(997,14610298737421724516418),(1005,140753998930110),(1008,32040039506532928642973762),(1010,19647258394216945212899348),(1013,1153054008711512226),(1015,131951194325124),(1016,16174932161),(1017,32040076422541273222185026),(1025,3210116313280856506393),(1026,684627416702812184),(1029,3383655),(1030,1010196854899879905402200621122),(1031,279807698323500495343442067494),(1032,3481959),(1035,3837386685926659661849),(1037,1396172513696170031),(1042,8191250689517230932103),(1046,3481969),(1047,37783101318059662709923844),(1048,16711123008),(1051,32039744336098754963087385),(1052,51177427936563469212387987541813526534),(1053,136354073264332),(1058,14056914437307206254614),(1060,106390084249001693230407705),(1065,101165808427143),(1068,19647258416744840498020384),(1073,7563957791725995524232),(1079,1080969473349263401),(1082,57730118988202070772195353),(1085,138552828133500),(1087,14765711573),(1101,16711688244),(1105,4612100396326377136148),(1106,1013431976714698945),(1108,137455665397953),(1109,869296994543485073),(1113,122113314206249757130063904),(1115,1787965337627713540),(1116,619044377436069542497229209750),(1117,123314603042287727034376258),(1118,4612122914324513988633),(1120,12544348973407935283220),(1123,131955690741894),(1137,77379554472066316170887192),(1139,2292169806060729590867540364697608),(1141,8855157815443671122066),(1147,623994323171112632275012427829),(1148,138555176222816),(1163,11806425149670160670752),(1165,1657386792460812336),(1166,120960574341233),(1167,4612122914324849532948),(1168,4612194975767178092576),(1171,16980336855),(1180,11806425149670295044137),(1211,12618036870511105556559),(1214,1139548160517644476),(1218,309514329740841444447195701270),(1220,1540282755446382614),(1225,1387155418501259289),(1228,3383639),(1229,3383607),(1232,4612122915425703338009),(1233,3416445),(1235,37783433354953239219109968),(1236,37783433354953239219109920),(1237,2810177),(1238,113260906021007),(1239,436896998315434009),(1241,32040297747438611066167321),(1242,1153060609606951132),(1246,138003474981012),(1250,122060220809366),(1251,14430126233),(1253,127008694296791),(1256,309521886228293921513503588400),(1258,101715093749800),(1261,869295893421146248),(1262,8191286718313780134033),(1264,2150190459932442673652468245798932),(1265,3468402264857574031380),(1266,136350247157824),(1267,3121473),(1268,139104932823228),(1269,141303955292224),(1270,936832844864536709),(1273,11363757346092111798297),(1275,15790975927630359339028),(1276,1153058960070860993),(1277,17247993920),(1278,435580207154399965940830382033066099327008),(1279,106115557081250),(1280,3416405),(1283,29319919527919614859722784),(1284,15503909030),(1285,3514721),(1287,15089733919008555704326),(1291,3449173),(1293,101715093651496),(1295,1000287590675154022842249773078),(1296,8194885793540530675556662273974297),(1297,1396172512890789910),(1299,140754468577468),(1300,855768601864618126),(1303,14295867540),(1306,1873533183275270192),(1309,262470492037476332793191841836),(1311,140754200223928),(1313,968383332164452484),(1315,16711868600),(1319,139102516822164),(1321,13758939272),(1322,3416373),(1324,14765695109),(1325,1153060607593136290),(1328,1153045214564942017),(1330,11806479192865823432736),(1331,14295867539),(1333,29319845709414273399390228),(1334,3514709),(1336,88520954478656),(1338,123709488152726),(1339,9335052421375286984858),(1340,1819512527466643500),(1343,123709957972128),(1347,954847243776589908),(1350,9335160511064878801074),(1351,101165808427141),(1352,828750302635278469),(1355,84122707067025),(1356,135255903944891),(1358,309514329482587015869920100372),(1363,135802438254779),(1364,1135039062661013700),(1365,9187433413538822389784),(1366,13960249479),(1368,1157562007659642944),(1372,1860038328989302806),(1376,1445724208050700348),(1381,421967749342159461738097653846165642330116),(1382,17181909207),(1383,16175087821),(1387,37783433305411993916112928),(1388,96718677692073663508422681),(1389,1035945576267300947),(1390,227052506890262),(1392,169328817643556),(1394,963862139679989906),(1397,170428463259667),(1398,1139540463332327612),(1399,139103389196452),(1400,1121518367436087494),(1403,1126036812013772990),(1404,10330559516384881221654),(1405,3514711),(1407,3210102802481169088534),(1408,37782916796576829731733536),(1409,3210116313278843133972),(1413,37783433354950489835978772),(1414,1540282755446382662),(1417,138000387637410),(1419,3468379744108309430294),(1420,2398355985747843219478),(1421,14020088513050473668653),(1424,71946615422696261560994911438455848964),(1427,68310359903299754909147156),(1428,1787965337157812228),(1431,11806479192864682352657),(1433,136348636086288),(1434,3210116313280722411545),(1437,3468379744108309454855),(1438,170434436251686),(1439,11363487112520941248532),(1440,4612100396326712680473),(1441,15385147574503101579341),(1446,1711498158918287452),(1448,1783483730447679532),(1449,15200680126069894455316),(1450,4612172457770383466516),(1451,11806425149670160539665),(1452,468430991934038023),(1453,10805051408),(1455,1711436584052219964),(1456,15385147558010427047996),(1458,279807093712985204193264795680),(1460,141303955292272),(1461,14765744338),(1466,2150150845246021637378910003052564),(1467,139104060407996),(1469,999903581619536019),(1470,257506036793998641153001570312),(1471,1153058960070008895),(1472,27808430166941764950343700),(1473,135255903920318),(1474,1540340480276619349),(1476,19647258394216945212899336),(1484,1126035161672564847),(1486,1071978770998018193),(1492,11806479192865823432752),(1494,123709823779009),(1496,139104865665236),(1499,118207298977924),(1500,138004548583588),(1501,9445840973305092604066),(1505,123314344747336099095494722),(1506,14430126287),(1507,136354408882380),(1509,123709488152729),(1510,936845490254913669),(1512,1085473625686278304),(1513,7637821338010592051336),(1516,1135039063399112876),(1518,12987070831176964505632),(1522,1711436584052031547),(1523,1126030763626258622),(1524,1117007068609527953),(1525,136353871487108),(1527,589389830844650403275100592957844497891353),(1528,140750441906352),(1530,1711436584052072507),(1531,14942245541958624911366),(1535,1085494518689046718),(1536,15973802199),(1538,3468402264857574055956),(1541,981902929958592674),(1545,9445813951707194065046),(1548,1117025213169180807),(1551,139104865722574),(1553,136355616866513),(1558,1540278906014343187),(1562,16712081623),(1564,9150598492532289773717),(1566,12987070831177568526368),(1567,1085473625552068770),(1573,13758505093),(1576,113812742217864),(1590,936836693155217543),(1592,2040049),(1593,309519165960660268824102510624),(1596,11437445244293854076953),(1597,421967749342159459622477478531062644752388),(1598,29319919527919614859681817),(1602,9076798001593970114695),(1606,1035950524204638342),(1613,13154680941),(1614,140753663271088),(1615,29319919527919614859411478),(1616,1135039062660972677),(1617,7010550965915685666961),(1618,111225344855152483302244369),(1620,34156139369260889183625233),(1624,279807698175895011507852148768),(1626,309514329740872988338164072470),(1627,1085473625417842841),(1629,87971199107205),(1630,1468229558783762438),(1643,15167946885),(1644,120960709206212),(1645,1153043563351048354),(1647,58337681405932864185581713),(1648,170430141087763),(1649,1540353673946374166),(1651,4612122917624860639254),(1652,114859759342597481028755488),(1653,1540278906820018201),(1655,169328817643540),(1656,9298280511169976664088),(1659,10330613566177009647636),(1660,68457777346592604793550871514887274500),(1662,140753663410351),(1663,309517654397566402960363356180),(1664,1153054010859307228),(1665,279806488991811971548380274754),(1667,2292174757820923652909383079829570),(1668,136905372737751),(1669,2292174757820923670924331210866754),(1670,15503999183),(1671,89464680084040121072164881),(1673,999919526551486606),(1674,139104396001444),(1676,15089819494550180372486),(1677,8117414164280642846865),(1678,15385147560759206117436),(1682,16980345025),(1683,140753462108350),(1690,2072825),(1693,29319845686869884097708052),(1698,123709488251015),(1699,139102651064473),(1702,2039992),(1703,15101255815),(1704,2535563673064448460008581669003281),(1705,9445818456959444811936),(1713,1135039063399170237),(1719,111225344864159681416273961),(1720,2040001),(1722,136349710721158),(1723,6789122479188201341073),(1725,15385147558008279416877),(1727,999903583431557262),(1728,210469454010749894714980565017),(1729,14966947936),(1731,19948751844240868136501252),(1732,10330559509787341668357),(1733,1130538761300140182),(1734,68310360011387797246804053),(1736,6247145584145743035067464222392326),(1738,3468379745756368805908),(1742,257511174986999934456344789009),(1743,122113314174702019414401056),(1744,124833028351989302738337814),(1746,68010268689594547740885152),(1747,119687567288493311217205314),(1749,1022421581635739802),(1752,9076838537839242788999),(1753,828750302635278483),(1754,1396172513494868009),(1755,13208422760010325221414),(1757,1860038328989302809),(1762,6896247072506069346554818867683349),(1763,15089914069593136472110),(1764,4612122914324849532953),(1775,13577312602189103489072),(1782,7305658333200229924999),(1783,342311506039324676),(1787,119688268305299409180672066),(1790,111225344855152482161532969),(1791,12027628455864977121286),(1808,14020088505352482988085),(1813,224306815295565),(1832,87046828413307657308610584),(1834,122609238278208),(1841,140753663434972),(1844,1139548160517701805),(1853,76171181955672715442585733),(1857,49570570839711810090344468),(1859,770030744179842629739735072788),(1860,136349710737540),(1870,34155954870289456265691158),(1874,9298240001318218866852),(1880,7231902889799566033029),(1881,132506252460252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c3e585f30d69 0x30400843519bee 0x34040f785550a8a 0x2302060c5750dda) (w 0x14e450089a316be 0x7a4030822c8803 0x2f340588bb680c3 0x289c008440985da)) (q (w 0x7bc37280cb051a 0x102425a80f68197 0x37bc30a812c81ef 0x1acc2f9882f0cb6) (w 0x14e468e811f0d6a 0xbb4386412d9346 0x10262c18010851b 0xe6a034c069110d))) (q (q (w 0x294c094442b8406 0x135c02e83e6885b 0x10540a68a7501ca 0x62c1de405d9396) (w 0x396372816f03de 0x5740b181370031 0x204046834c829b 0x27417180d882df)) (q (w 0x89c1a6418b837e 0xe6e504839b069b 0x48e2f883eb0245 0x16c41c783f50639) (w 0x50c6f6438f8d0a 0x89e210822700f2 0xedc05982d70565 0x3a112c629044a)))) (q (q (q (w 0x101419b400f837a 0x1a1c287850d0ce6 0x4f46c588b88567 0x7042c483b30d0e) (w 0x6bc1d188b885af 0x32121dec9171272 0x63a1f3c7ef1486 0x7bc1f343f5810e)) (q (w 0xc6026803087cf 0xb0a1b5c36706d5 0xdaa161c20b010e 0x13c018442184f6) (w 0x106418e8367039a 0x1a142eb85d90c52 0x32a220c5b10662 0x102460940cb81ca))) (q (q (w 0x20c12440e58646 0xa0c18d815b08ce 0x7e406c80d30546 0x2440de8349013e) (w 0x160c0b681388107 0x4122883881b3 0x35ec2fc83688003 0x1ad401585f88273)) (q (w 0x14e44d184011a3a 0x91617e86a28057 0x9260cd83771469 0x33da191c37317c9) (w 0x143898bf7024e 0x67e0cf81848803 0x1fba04dc3770135 0x60203cc079010a))))) (q (q (q (q (w 0x299c60541818112 0x10e41c583911486 0x7bc1f6438b83de 0x15ac13580d68813) (w 0x3452135c2f1037e 0x3741e7444395da 0x80c2de40dd83a6 0x63617f818c888b)) (q (w 0x1b7c34f81e10445 0x1ec421b41e18096 0x1ed43a887950802 0x1d44200843a85ff) (w 0x1624025444f8f6a 0x1d741f2404b83de 0x11560f78099013a 0x22dc52a8a010049))) (q (q (w 0x10ec0e581990f5a 0x1df43e5807d1476 0x63429b85311786 0x6d46c0837501f6) (w 0x371c1c0402585fa 0x7bc05e418d8efa 0x2ccc1358870817b 0xe1c41d41999846)) (q (w 0x946c0847506da 0x14bc1bf89271122 0x25c449489690d56 0x2f0a0e5c2fd017a) (w 0xbf429b8531031a 0xdb40f88858831b 0x21c45bb85bd05a2 0x25c40b2860907e6)))) (q (q (q (w 0x3ec0c684751076 0xbf41bf89271122 0x24a44b486ab0a5e 0x72a135c0bd12e2) (w 0x10b20e5c26b074e 0x43c0e889270066 0x6d459988711122 0x7bc05e81cb036e)) (q (w 0x72e0f781e0821f 0x43e08b8d35021d 0x7bc6058c510251 0x43e69a810e83a3) (w 0xe442138a2f1075 0x7bc2678c19178a 0x9ae011893c83c3 0x43c1c3c9750a72))) (q (q (w 0xb1e1638cd8821f 0xfc4111442783de 0xb2401485ee87e3 0x206c5708271074a) (w 0x1e7c3ca8ad9078e 0xa617e83770f6a 0xb265b58bc50251 0xbf40bb83b50701)) (q (w 0xbf40bb812b01f6 0x119433b82c882ef 0x80c21985bd0b72 0x8ec5db808d07f6) (w 0x1a0c29785890a26 0x43e0878c35021e 0xe063418b690d19 0xeba1dac6ab04d5)))))) (q (q (q (q (q (w 0xed40a3842d8772 0x290a22bc10f0a72 0x4f421284a51976 0x109c4418589037a) (w 0x14bc29c83b508ae 0x3a454643b583de 0x106c00884d514ee 0x1b3434485b1005a)) (q (w 0x300450482ab14b6 0x14bc1da897512c2 0x5a40e6402d83de 0x9412d843681d3) (w 0x14c40da877d031a 0x65a012c0fb0a6e 0x6d4012849b0c2a 0x24f44b885dd059a))) (q (q (w 0x24a4087800b005a 0xcdc413402592d2 0x158c3f0847d1bbe 0xb342ee869f004a) (w 0x24a44b484f912e2 0x14c408783b512ea 0xb4005893d0a6e 0x961da8975017a)) (q (w 0xed44ba8d471279 0xdfa016c0251122 0xb40128891076a 0xb629781ca804b) (w 0x9400483b512c6 0x345400b85b4831b 0x9842fe89b50ce2 0x258c0c686f305ee)))) (q (q (q (w 0x241da810f0a5e 0x24fa00bc1ef004a 0xed429781cb10fe 0x8ec475418d804a) (w 0x1a0c2c481bd027a 0xb6016835501de 0xf1429485951add 0xef459f83a306de)) (q (w 0x1eac3c588271172 0x6f409e82b30ce6 0x24b42168589138e 0x14dc29886830012) (w 0xb62ee82cd005a 0x16f43388e690419 0x441f9860904ce 0x6f409e80331976))) (q (q (w 0x14bc016842d124e 0xb40258972805b 0xed4087818d0a5e 0x946388017004a) (w 0x109c6848932802f 0xb612785a2804b 0x9642ba824f0b41 0x9421389330dd2)) (q (w 0x12a012c0170a5e 0x31c44aa40338a5e 0xb2426a81d08097 0x24c11d8bb71896) (w 0x1eb45ab88690a26 0x1a0c2c4827114aa 0x18bc443830906ee 0x14bc025842d11f2))))) (q (q (q (q (w 0xeac00b80250066 0xce10a8692804b 0x15dc5e585e91b49 0x10b40f781d5021f) (w 0x80c66b418d804a 0x15c40e5c671032f 0x353c1278bb709aa 0x15dc2d186830476)) (q (w 0x14bc012818d0386 0x70c493802c804b 0xa1c4ab402d8aee 0x111200bc017004a) (w 0x19a42b8402587f6 0x243a0c6c4d50ada 0x74647f89030a72 0x9664b985391275))) (q (q (w 0x96e4b185391269 0x1aac133c9fb1599 0xb1c0e84287802e 0xa1c6b881ef0a5e) (w 0x95c13641d1802e 0x2fa420e818b0166 0x128c4388b3305da 0xa1e0f781c10932)) (q (w 0x5c486852f1a49 0x7444ab838703a2 0x36c41e581cc83a3 0xc3a155c4cf0d12) (w 0x7042458099010a 0x75c68d42b383de 0x209420f42c78726 0xc040e08beb039a)))) (q (q (q (w 0x2faa164c5890766 0x15c40c686711942 0x14bc53f818309aa 0x5c48681db018a) (w 0x3160e8857703a2 0x314381852f0199 0x3160e88017121a 0x2edc26a81cb0a59)) (q (w 0x353c0c1823b02da 0x15dc29786830386 0x2982066c1d1018a 0x744062852f0e02) (w 0x3341d781d10aee 0x29c408740cd818a 0x33406281d10b1a 0x2f4a00bc1ef002e))) (q (q (w 0x6ac5f58099010a 0x21617681c1016a 0x34ec40384e90151 0x328a054c0fb0b3e) (w 0x95c163826d075a 0x2ccc07b814102d2 0xa1c05481b310e2 0x24a400b81c1124e)) (q (w 0x24f44ab81ef12e2 0x992062c8910092 0x2d404283ad0126 0x161c05481b310e2) (w 0x24a400b81c1050e 0x255c024893d12e2 0x7bc0628c1f1122 0x2f7427481208093))))))) (q (q (q (q (q (q (w 0x2a62c480ec8127 0xb2415980850741 0x6cc43885890766 0x21c41768be8810b) (w 0xc0404984990946 0x5c4b880a9127a 0xc2c03c80f68127 0x6cc43883b30602)) (q (w 0x1244ba8093035e 0x24e343889112ae 0x3162c483010555 0x6ac1ef80f71359) (w 0x162420a82790922 0x3360e083010766 0x2e044c28d0701c5 0xc040b780cd024a))) (q (q (w 0x31449e80fb09f2 0x25c44948969002e 0x2b745a940c59122 0x4941078c9b01c7) (w 0xec01c80cd000e 0x7344ff82e5031e 0x89403c80cf01f6 0xecc18082ed044e)) (q (w 0x214438893d0b12 0x24c06281af0366 0x224400b82fd0d0e 0x7bc4ab804912ea) (w 0xee04681fa8073 0x2d4201cc4090071 0x42024c37306f6 0x78421c83910ab6)))) (q (q (q (w 0x4ac17f407983de 0xa4469d880709d2 0x3ec0da87310946 0x62c1c4826c810b) (w 0x167c22a82990932 0x162400f84e917d6 0x113a049c1ef037e 0x146c5c087e30256)) (q (w 0x167c24d87e1098e 0x3ec0da86910b36 0x2be40958400818b 0x201c3da87510876) (w 0x22ea062c1b5018a 0x22dc69d8b81098e 0xe9c1ba8dc716a2 0x24c0628177074a))) (q (q (w 0x3ec0da892909f2 0x25a44b8808510e2 0x24f40428b33002e 0x22444b480170016) (w 0x255c01c890d12e2 0x167c2638d0a8127 0x201c27186910b36 0x3163a487511402)) (q (w 0x3366e480bd12e9 0x24c4868079127a 0xe601c89571122 0x282203cc3970195) (w 0x2a6405782b10456 0xf3c66f82db05a6 0xecc34381d706b6 0x22f41b681ef0b12))))) (q (q (q (q (w 0x5ec438807912ea 0x2434005893d01f6 0xe44ab8891002e 0xabc17a407992e2) (w 0x1ee40d580d7013a 0x302c05a84ad092e 0x7bc0df883b178e 0x4940328165124e)) (q (w 0x13e40628af902a6 0x21c41dc892912d2 0x25c40da80fb02f6 0x37244ba8039002e) (w 0x1e4448800b127a 0x1a1c4fc403992ae 0x7bc1f6890c80f3 0x243420480388127))) (q (q (w 0xe4005893d019a 0xe1201cc9571122 0x7bc13640b5811a 0x33e0f783ac819b) (w 0xa0a06bc1ef1625 0x7bc5dd40ed83de 0x43e0f788aa81ef 0x30fa090c1ef088d)) (q (w 0x7bc66f414183de 0x5de0f78cda82cb 0xea20c1c1ef05b1 0x7bc18e418d83de) (w 0x7460f7875c8397 0x1faa0ebc1ef05bd 0x7bc19441e183de 0x8960f782d283f7)))) (q (q (q (w 0xc1a113c1ef063d 0x7bc18d422b83de 0x9960f78a4284af 0x6b2136c1ef0e65) (w 0x7bc1f241ad83de 0xa0e0f783fe84f3 0x34201ec1ef0079 0x7bc0ca40d183de)) (q (w 0x1760f7805c832b 0x1102143c1ef071d 0x7bc04142ab83de 0x3660f780d88107) (w 0x105a0f7c1ef054d 0x243401c81db0de2 0xabe1ad81e0854f 0x231a159cb411279))) (q (q (w 0x154426784f11a8a 0x224400b82b30072 0xb2153c975054e 0x30415380390aae) (w 0x41400c402d8072 0x243200cc16102ba 0xb201cc02d05ae 0x24c01c83b9001e)) (q (w 0x144c6ba8342801f 0xee401681bd027a 0xb8406e400f801e 0xb201cc17d04f2) (w 0x3e0078415084a 0xaf415d82130d91 0x24e30581d0805b 0x1e45f886a7021d)))))) (q (q (q (q (q (w 0x1e3c13183c280f3 0x201c3fe87b50e36 0x4161bb89210b3e 0x13ba09ecb411265) (w 0xe2c1d08af107e2 0x2ac419d8a3e82c3 0xb8c01d417d91fe 0x38c2608611041e)) (q (w 0x27142f88465024a 0x10cc20786770b7a 0x172c0cb820307f6 0x144c11d87ef011a) (w 0x34d428386830b12 0xbf4341868d13d6 0x1bac51f403b81f6 0xec43e408d8676))) (q (q (w 0x23400b80a902fa 0x10e40b0403b801e 0x7c6c340a9899e 0x54c3f7812b024e) (w 0x314289823b15f2 0x24fc1aa80850b12 0x6d400284f912da 0x1fbc2f88024810b)) (q (w 0x2144289823b1c42 0x24d449b80290b12 0x240da80851b92 0x2a40028d350d06) (w 0x9409e8958804b 0x960548d350a0e 0x10bc13285890475 0xfbc2de801f049a)))) (q (q (q (w 0x29e427387bb07d6 0x17c42f985f50cba 0x206c71083230d66 0x1e543cc8a6d10a2) (w 0xbf4138871b13ee 0x201200fc3771116 0xa62c485130476 0x291c00f80ef016a)) (q (w 0x220c69a88930d06 0x2401288890152 0x5e00780170076 0x242c4aa80a911ed) (w 0x141c69a808d002e 0x1bac10a4017801e 0x5c3418a470d1a 0x258a00bc3ab001e))) (q (q (w 0x3a00fc9351b92 0x25da007c01718e2 0x2c5d8401795f6 0xee007802592ea) (w 0x21601d86ab0045 0x9aa046c3b307f1 0x3c4a589751342 0x243437885a48153)) (q (w 0x2294258808c81c7 0x1f8a046c90d0de2 0x3fc27181350bda 0x3ec262808d0a5e) (w 0x3c4a580e3127a 0x15f448686f11122 0xd0444880a912ae 0x236007894b12c2))))) (q (q (q (q (w 0x2eb41588d13049d 0x76c378857d1a4e 0x25a449488370746 0x252c4d089570b7e) (w 0x14bc042893d001e 0x2244046803b121a 0x138c53680e6811b 0x21449e80fb098a)) (q (w 0x22444b4803b011a 0x45a042c00f1296 0x2244042803b1b92 0x2a639083c6811b) (w 0x101c4cc87f31311 0xddc4f98b350f16 0x24a44b080e38176 0x2d0429a853d12d2))) (q (q (w 0x39e007894b0176 0x25a407385bf1365 0x234097800f1296 0x2c49e80851122) (w 0x24f2042c00f1296 0x2144d7808d812e 0x39e007894b1122 0x1e2c6a9899919c5)) (q (w 0xdb4312899303fe 0x1c0c09783d30506 0x21404b893d05de 0x21d4448800f1296) (w 0x25a44948097127a 0x3c04288911296 0x255c4f28703055e 0x49e486808501ce)))) (q (q (q (w 0x9b2095c5511d65 0x158c4ba8bb10aba 0x22446e4808c826b 0x49c0078085026a) (w 0x224409f894a827b 0x3c042813506ee 0x24f444880fb024e 0x158c09e89570256)) (q (w 0x9042d34153810a 0x49c0078135035e 0x4ac49e86ed0976 0x2142b1813d12ae) (w 0x2fa2093c1531122 0x3012095c4bf05e2 0x15f449e85a70a5e 0x12ec4a581c30762))) (q (q (w 0x2244042800f0dda 0x39e0738957024e 0x232031c41300c5 0x21444880e701f6) (w 0x58c08c8e88810b 0x147a073c1c713b6 0xe207dc2fd042e 0x2540ac81a71522)) (q (w 0x44405a4039838e 0x158c01c8e890233 0x2144ea86ab0766 0x20ba093c90d0076) (w 0x1fec08f86b50596 0x1f9c4cc89a316c2 0x49c4f1898901fa 0x24f429c800f1296)))))))) (q (q (q (q (q (q (q (w 0x49e01d89710016 0x32da073c0e71279 0x2144ea812705de 0x20440964127921a) (w 0x177451187990f36 0x14e445180fd01ea 0x34743cc873a826b 0x3f46d383db0e8a)) (q (w 0x159417e85391146 0x63c36d413d8ace 0x2e0c6898e890276 0x114441d83610fb6) (w 0x25a44948563027a 0x3bc04283b3038e 0x3c4a585391146 0x268c1918b2082a7))) (q (q (w 0x2c5c3f687e70422 0x16c468681531312 0xbf409a89610d0a 0x25a445180f501fa) (w 0x252c08b8539098a 0x7c40224153801e 0x3a2442883fb1cf6 0x3f42f981590d6a)) (q (w 0x228c09e80ef01ea 0x1aac04289691252 0x14e4007894b12e2 0x2c8434d8508808b) (w 0x3f43f687e707c2 0x262468c821101ea 0x2cec58b89e3026a 0x4d629c84c505fa)))) (q (q (q (w 0x24a408b8153008a 0x3c4a5897112d2 0x2dea08bc085038e 0x24f409a83b30ac6) (w 0x1aac4b489290046 0x2140e3800f1296 0x22c03f8e890fde 0x24344b88085022e)) (q (w 0x78203fc1270076 0xac046408b8dde 0x288c3cc8a55048a 0x2ffa046c9610c5e) (w 0x2341d98121096e 0x243401d812700fe 0x16f41f984b680ff 0x1ad42f883b30072))) (q (q (w 0xc6453681f1109e 0x74c0ac80ef0f06 0x252c005893d0a72 0x21404a8125001e) (w 0x243404289d50076 0xf34609403980fe 0x5a4475408d85ce 0x228c0778563034e)) (q (w 0x8c49e80850a72 0xb2c1a841178d56 0x347453687fd109e 0x1ad2090c539020e) (w 0x37bc22d849f03d6 0x3f41d981170242 0x24f429c88a30e8a 0x25a449489710046))))) (q (q (q (q (w 0x71c0998131024a 0x2434007894b00fe 0x45e01d86ab010a 0xd40b581110309) (w 0x181c0a083c9041a 0xd8441d8c9d064a 0x45c37787f10766 0x4944868085038e)) (q (w 0x45a01ac03900fe 0xd648680350116 0x9e201cce8904f1 0x3546bf407f819e) (w 0x7ea045c2990dba 0xa6402b80c91aea 0xecc1e78165044a 0x2a9c0c640c983a6))) (q (q (w 0x33e2b183b3044e 0x35c0668aa70115 0xf3c17682d505c2 0x2140e3836d13aa) (w 0x190a045c90d0766 0x1e6c05c882d0d5a 0xcd441340d58f32 0x13ec12f82bd0c2e)) (q (w 0x14e406a8a231b6a 0x25a42ee8023127a 0xdec35585670aca 0x3c4a5808b059e) (w 0x8e25180350ac6 0x1a5c3568b990c7d 0x1e643cd882d0172 0x176420c86da8173)))) (q (q (q (w 0x16c468689ad0bae 0x49432040d58d0a 0x1a1406a80b90356 0x24f429c802312c2) (w 0x21c416784a30016 0x71c2b3856512d2 0xdec48683b3010a 0x3c4a5808b05fa)) (q (w 0x218a011c0350ac6 0x71c1608455011a 0x43a046c0910766 0x2645f8818502d6) (w 0x2340aa8e8907ea 0x8c046c1c70192 0x2140078563004a 0x25c401a836d121a))) (q (q (w 0x5ac07781888047 0x14e406684a30d1e 0xb541708871098a 0x37414680e7096e) (w 0xdb44ea80950116 0x8c007894b12e2 0xd401d8085038e 0x37ba012c90d0766)) (q (w 0x138458682bd197a 0x1f145008999105a 0x1ff43fd88010092 0x3d407e87451a32) (w 0x14e43478b3b0b2e 0xbf4005893d098a 0x252c01a89691252 0x9401d8023001e)))))) (q (q (q (q (q (w 0x67a011c9710946 0x12d40fc80d31aea 0x24404684b7013e 0x2140e3802310e2) (w 0x8e01a836d121a 0x36ac07b8acf096d 0xba416e8aa702d6 0x1bbc5e882270766)) (q (w 0x8c486808503a6 0x11a011c03506da 0x5d4066883b0142 0x6ac0d380b302e6) (w 0x9604781c513ba 0x35ec1d380010655 0x1dd43ca809b1346 0xddc16688331052))) (q (q (w 0x36c50f400185fa 0x1cec122827115c2 0x1eac3d6899b14aa 0xd61bb82fd1b3e) (w 0xddc1e389e70655 0x66c3d689fc8077 0xafc2b28105093e 0x3f449085670076)) (q (w 0x24f405d853906ca 0x25a4007894b0016 0x2d42023c0231252 0x32d434d82bf0cfa) (w 0x22e4908ad70bd6 0x159c02382cd0075 0x25a449489210116 0x8c1b280fd06ee)))) (q (q (q (w 0x3c4a580bb0a72 0x41a01dc00b127a 0x9744258453142e 0xf1c2cf83a500ee) (w 0x14e43d687fd14ca 0x159c2b280bb06ee 0x268c09c8b60808f 0x14e41b280fd06ee)) (q (w 0x1ff4023829480ef 0x25a4494803b00ee 0x24f405d802305fa 0xee007894b0016) (w 0x11e05a8e89152d 0x114045c1251aed 0x3bc1bb8047045e 0x2ec29c81bd06ca))) (q (q (w 0x21c4048894b127a 0xee4042803b036e 0x3c0058bb10046 0xd940778046808b) (w 0x252c49e80bb0a72 0x21401d81b710e2 0x3c0058bb10046 0x8bc0458134808f)) (q (w 0x24a44b88045008e 0x3bc1bb83b912d2 0x2ec29c81bd06ca 0x3c4a5800b127a) (w 0xec0db8871010a 0x74401240458046 0x244095818b026e 0x288c2064025897e))))) (q (q (q (q (w 0x346409287c50a02 0x94117873b1aee 0xee449485630ace 0x6f41b280ef098a) (w 0x6dc43880850a72 0x1dc3f387990076 0x24f405d80450c5e 0x3c4a582fd0016)) (q (w 0x160c01240478046 0x4940ac822f0332 0x1dc3f380471312 0x21c404880450c5e) (w 0x3bc0de803b036e 0x24f405d853906ca 0xee404282fd0016 0x2e007894b0046))) (q (q (w 0x275400c81811d11 0x255c042890d03ba 0x21441a840238016 0x214084893c804b) (w 0xad201dc00b12ae 0x74402c8ba903fa 0x30e40d381a50746 0x9c452a87ad0afa)) (q (w 0x3a241a180ef1aea 0x255c0ea83b90232 0xec05d80030016 0x252c0118085012a) (w 0x255c042877b001e 0x3a241a140238016 0x8bc4298a8f1aea 0x2c4ab81d50046)))) (q (q (q (w 0x2c4ab8383010a 0x2c4ab80850ef6 0x8e1d1815e8017 0xee44581e7120d) (w 0x19fc69a8cf10d25 0x11e1568892808b 0x10a042c2ad111d 0x79c47f408b855a)) (q (w 0x282c055408d9106 0x24608a8884811f 0x266005800f0465 0x85c677812f03c5) (w 0x34d44a6409b85fa 0x157413a83468143 0x2e6418800a8157 0x4bc1b680231631))) (q (q (w 0x42011c9e905fa 0x34d400540c9895a 0x13bc33b8aa881a7 0x20406bc3f70866) (w 0x126455640dd923a 0xa6c07788c71a76 0x39e297855b07ee 0x23e40da812f01ba)) (q (w 0x3c05080b901a6 0x11400540d38016 0x6f40a6404581a6 0x376055804481a7) (w 0x39c082ca59068d 0x28406e812f036a 0x2e4022800f0016 0x2c05588f881cf))))))) (q (q (q (q (q (q (w 0x11a022c04501ce 0x57a022c04501ba 0x19fc36f83210126 0x28405d8045127e) (w 0x25ca022c00f0016 0x24ec2ae81b50046 0x2e44aa89730176 0x2c022800f0142)) (q (w 0x2ec022893b010a 0x141c007800b0142 0x104c1d040238016 0xf0406b842f0f1a) (w 0x11600483f708b2 0x7e400884ad07b1 0x22cc1448a0e808f 0x1df421f8377027e))) (q (q (w 0x2c00780448127 0x1a32022c0230d56 0x23a055c67f04aa 0x51c019408f8e9e) (w 0x1140058d710cfe 0x6443be80348067 0x2c5a01ac377000a 0x22a05ccb3b01b6)) (q (w 0x7da045c00b0066 0x3bc4638055089a 0x14bc1d0855b0536 0xab435583f7020a) (w 0x21401180450116 0x41402240338066 0x23fa019c0330aa2 0x19fc1e88903135e)))) (q (q (q (w 0x4e0098940808b 0x1e6200fc01f129d 0x8d45658815025a 0x85c0ef80c3048a) (w 0x3d4262837705fa 0x15629c836501fa 0x26401980450015 0x16443c483dc808b)) (q (w 0x162c07b40858a76 0x9dc16d82e70022 0x53c1b6806517e2 0x85c09782fd0136) (w 0x22ec0168a788117 0x3c450781490e26 0xc2c04283230116 0xf540d788650766))) (q (q (w 0x23c122819d0f82 0x29544d1874f15f6 0x1e643ce84050cfe 0x31e440b8b591562) (w 0x244449b82fd025e 0x2449a85dd11fe 0x8c0058045135e 0x61a022c0990066)) (q (w 0x24cc481830913c2 0x1144a7891912a2 0x2c00481470132 0xd2c43e40458066) (w 0x3a0a042c00b030e 0x7c430b82b91b6e 0x202c6da831704be 0x1f641bd879f0f2a))))) (q (q (q (q (w 0x14e43c188a30fc6 0x22e10b82fd0bba 0x22ec2f986970ad1 0x15946d388a90db2) (w 0x23e1d986eb0ac6 0x2664d38e511351 0x1a6c57b82c50ea5 0xec04c86970cb6)) (q (w 0xecc3ad83530bba 0xc443ba82188137 0x41c09087e306e6 0x17742fa85f31bde) (w 0x143a280fd01ea 0x14047809a81af 0x35c1a985dd0076 0x30c0458d190e8a))) (q (q (w 0x14e426282fd042e 0xcc046803b06a6 0x8c002800f0122 0x22c1a9408f8016) (w 0xae45a8408b8076 0x196c34d8d7b1016 0x32944e88829104e 0x2c0204dc5dd059e)) (q (w 0x13240dc802d0092 0x142b288bb0136 0x26a016c75b0bba 0x2a5c34c885f1176) (w 0xb458b81250132 0x34643a280d70eb6 0x1417e82170186 0xd4c29c84c50076)))) (q (q (q (w 0x3f407a80ef10fa 0x234042808f0116 0x3c02280690122 0xb601980230016) (w 0x4bc74e8ce70125 0x24441bb81b50322 0x24355801f126e 0x3724019800f0026)) (q (w 0xee011800b005a 0x14d429e812f01c5 0x24644a889331682 0x3c009801f0076) (w 0xcc355800b0012 0x2a1a009c023005a 0x6f41998019151e 0x17cc0008dfc8033))) (q (q (w 0xd40dd85910b26 0x141bb85650ace 0x102c07d4001859a 0x133454b853f024a) (w 0x418a80b910ca 0x85c2ee82fd1106 0x7d413880ef048a 0xddc49b81df15c2)) (q (w 0x2449a88830032 0x24401180330016 0x1d140124001801e 0xe9c39d82cb1642) (w 0xbf43cc87fd074a 0x3d407e819b0492 0x22241a582cd06ca 0x141bb800912b6)))))) (q (q (q (q (q (w 0x247c00040198a72 0x4c0078069005a 0x9bc396401f8046 0x1e545708d9103e2) (w 0x10d4228835110a2 0x3f407a86ab07de 0x34643de874505fa 0x30c3a2812107d6)) (q (w 0x1314011837705fa 0x2c0118019003e 0x3c03480910002 0x7e0168013000a) (w 0xccc012c0ef01a5 0x17842f3888b1616 0x14e4262800b003e 0x3c03480910002))) (q (q (w 0x7e01680230026 0x47c4098017105d 0x268c0968d1d06d2 0x15200bc4c506ee) (w 0x3f400b88291236 0xb342ee836501ea 0x429c8019003e 0x4c00280690122)) (q (w 0x8c005800f005a 0xd92009c43d0003 0x9640058333004a 0x255400988f71276) (w 0x401980230d56 0xadc039823c802f 0x1db439585d11596 0x1c4c38587ad0f32)))) (q (q (q (w 0xbf4061821700ee 0x3d46e48377098a 0x4c00b836501fa 0x25244aa893b04b2) (w 0x44af892512ca 0x1aac0058009001e 0x2c28380330046 0x1a2000c00b18e2)) (q (w 0x2ab4211400b8a0e 0xecc693400f8852 0x4940d240138de2 0x6625a80c8802f) (w 0x2f340e6807b0161 0x8e00c810f003f 0x7a012c53b1019 0x19b42b8401f8032))) (q (q (w 0x413e897c805b 0xd616a80cc8067 0xee00082310d25 0x293c019806b09ed) (w 0x42ae805b04fa 0x42ae805b137a 0x19dc02d84f28067 0x41fb822b1552)) (q (w 0x16da019c033012e 0xfa46ff4045851e 0x2ca42668ce1185a 0x12609780050f7e) (w 0x16da02acbeb00fd 0xde411b405b9ac6 0x1fec41389170b36 0xb3410b8dbb0f56))))) (q (q (q (q (w 0x3a741f183a70e52 0x2a2035c1b5025e 0x962c7802506e2 0x31cc5b283711175) (w 0x96394806b004a 0x8b2035c99b1b41 0x252a039c1cd0112 0x243203bc8910756)) (q (w 0xc201bc891006e 0x1fe00083630cf2 0x6f422483310071 0x82201cc00103a2) (w 0x6dc0b48a070da2 0xa8c74488710346 0xfcc329820b03ae 0x12dc61185ff064a))) (q (q (w 0x188c01c85630b06 0x1fc0e581d104d2 0x14e42628349037a 0x4019893d0176) (w 0xd3201cc0771122 0x7402240858856 0x40a8817f04fe 0x71413b80e4803b)) (q (w 0x4ec00e81d105f2 0xa7c042807300c2 0x2fc04a817f03d2 0x1c1450d800102a2) (w 0xee401984f91762 0x1e0a022c0010b1a 0x158c5008ab91b8a 0x3a2413c876d0ed6)))) (q (q (q (w 0x81c105824b03a2 0x14e426281bd03e2 0x85c019893d0176 0x2dfc65840618002) (w 0x19bc0db84a30e62 0x20c2b040738cea 0x21c406c82570032 0xcc076810300e6)) (q (w 0x22600083490b1a 0xdb4045c9a3023d 0xe9408187fd0a52 0x167c4908cb10be6) (w 0x128c654873100e6 0x1ce0008539036e 0x20c74484b704f1 0x364059801913da))) (q (q (w 0x9841db807310e2 0x13e45d880610112 0x14e40de8349059a 0x4019893d0176) (w 0x16e41308bd880c3 0x1c144b880890b6e 0x1752039c58d0772 0x18a42b18999170a)) (q (w 0x8fc0e58c130ed6 0x3a2403981f1040e 0x1a141558331041e 0x6f403089610b62) (w 0x1c1449e80bb0a72 0xee401984f91762 0x44b882cd0b1a 0x18440b6828a80c3))))))))) (q (q (q (q (q (q (q (q (w 0x16dc2dc8469021a 0x8a40748a2880e7 0x81c0e581d10552 0x34341988e8900e6) (w 0x17744b085b10556 0x25c427c8bb100c2 0x401981bd0692 0x144488039008a)) (q (w 0xde000803700ee 0x9ec19382850399 0x9440bf80530002 0x40a881a105de) (w 0x6a40b480228073 0x7401a40459a26 0x28c040820502fe 0x6840a8827b0842))) (q (q (w 0x9f4221401d8002 0x14bc29c89750bfa 0x40a88033127a 0x268c5a680ac806b) (w 0x3632029c0011402 0x125a030c113051e 0x4403180590c42 0x145c5f581cd04ca)) (q (w 0xa843f083fb0782 0x158c4b484f9007a 0xf60008151064a 0xf5c21b8289165d) (w 0x35445c0877d087e 0x252c09784c50aca 0x12644b484a1007a 0x166c49e884908f2)))) (q (q (q (w 0x25c401a8033036a 0x40df81ac807b 0x25c401e88711666 0xcc49e88490932) (w 0x31ec07988c0807b 0x14c32f865d1036 0xac143836d12c2 0x28044b8815112d2)) (q (w 0xcc49e89a317ea 0x1e7c4d18ce90002 0x201c3fe84e90f6a 0x25c401a81b5007a) (w 0x91a015c033127a 0x252c2fe8d150cee 0x243401580bb12ea 0xcc49e81510072))) (q (q (w 0x252a015c00112e2 0x14e405d897503de 0xd60008033127a 0x37a01cc00100c1) (w 0x7b401ec0b702f2 0x72c0e881cd17d6 0x147401c82070416 0xcc49e84f90fc2)) (q (w 0x4193856312d2 0xe9c1818a3a8073 0x1f042b28d510436 0x25a4002894b025e) (w 0x2b042e84059836a 0xe43f0836d0a3a 0x14250805909f2 0x6d42cd847912d2))))) (q (q (q (q (w 0x51c1dc8253006a 0xdc019893d1092 0x6fc0858be88073 0x158c01c88710306) (w 0x6d4424859b0932 0xac019893d006a 0x44b88005006e 0x33a421b8a208073)) (q (w 0x268c38e840117ea 0x1ff427487b50ea2 0xe402cc1b5100e 0xd44b48033127a) (w 0xdc4b880050056 0x25d405e894a8057 0xcc49e802b0176 0xd744ba402b92e2))) (q (q (w 0xcc49e852f0a72 0x6cc1798870806b 0x13140678c9e8073 0x9ec01c894b025e) (w 0xcc49e84090002 0x243413d8035006e 0xae00089710056 0x19e433b81f307cd)) (q (w 0xd600082a10cd6 0x2f9a00ec62f0039 0x7440e580110c56 0xe6000869f124e) (w 0x1b0c18686090446 0x25d44a5869f04fa 0x24f429785390176 0x186000862f0066)))) (q (q (q (w 0xd457780150071 0x25d44a5827d0b12 0x544019893d0176 0x340c67f40158002) (w 0xfac2f8869914d6 0xe62dc85b7164e 0x19c433b81e50a29 0xe6c67b81250072)) (q (w 0x1a1c2c482a1018a 0x6d40a8862f09f2 0x4bc54e40398002 0x1aac38280391296) (w 0xcc49e858d002a 0x24340da862f12d2 0x5201cc061003a 0x16c08140158c5e))) (q (q (w 0x99433d86770cce 0x162415083e70782 0x405a81510d0e 0xce4010879c80b7) (w 0x1b5c0e683a30082 0x19bc17d8675009e 0x1f2010c001025e 0x40c1b683c70322)) (q (w 0x339c2b185670042 0x131463e82730606 0x248402d894b025e 0x543558705016a) (w 0x18401c80ef01e6 0x25a4019893d0b1a 0x24340da81510c5e 0x1401b802b003a)))))) (q (q (q (q (q (w 0x160401140158002 0x9ec3388035053a 0x8600081bf0542 0xcc41f98bc707cd) (w 0x72a01ac0010b72 0x81c33d81d1007a 0x16240a1805f07ce 0x94c196836b001a)) (q (w 0x252c13e86870196 0xcc49e80bb12ea 0x51c00a802b0c5e 0x16da006c001006e) (w 0xcba01cc5b90246 0x31b404e81cb054a 0x21c45f481bf03f2 0xa441b583270932))) (q (q (w 0x16412987051092 0x18bc4b4858d0772 0xdc0a380150056 0x24f400685390d56) (w 0xd201ec0010066 0x17c1e6801f09aa 0x162415080790042 0x8600081c10d0e)) (q (w 0xdf40b38b550e21 0x369c1a8835f0be6 0x362402480e10eaa 0x1d444cc884f0732) (w 0x1f8c3ec8a6d0ace 0x1e0c74389e30aca 0x844a5812f098a 0x25a4002817b10e2)))) (q (q (q (w 0xdc00a802b0c5e 0xcc49e800d0a72 0x86000803d121a 0x48201ac62f0069) (w 0x10419c804906fa 0x7343cc87e707d6 0x14e419880390b72 0xd44a58001025e)) (q (w 0xbec33c867b009e 0x3e407981030cde 0x25a4002802101de 0x3401b80150056) (w 0x401e8033127a 0x7042c480548043 0x158c0598044806b 0x18bc0bd89e310e2))) (q (q (w 0x1f0201cc2690382 0x27c0ad404181d6 0x11406c84b70046 0x3bc02088710166) (w 0xd44a5812f0072 0x81c10581cb04d2 0x24341d981c10042 0x54015862f007a)) (q (w 0x24f40068539006e 0x1f82010c0010066 0x1eb4139849b0116 0x245c5ee86910bd6) (w 0x6d416680591242 0x841b6827b121a 0x24f4002800d0a72 0x5401589690066))))) (q (q (q (q (w 0x572006c001006e 0x1d41a481bd073a 0x40433583310002 0x86000800d002b) (w 0x223a011cc710019 0x40068023002a 0x2ec1c080a08057 0xd6201ac0331276)) (q (w 0x3bc08982931d4a 0x252409784c51702 0x24ec0a88231148e 0x2e2201bc0010066) (w 0x2714437836d024a 0x194043802f0206 0xcc421986790cee 0x8ec0e6820b07f6))) (q (q (w 0x30f424c85630a26 0x1644a4867f1092 0x1aac29c803700ce 0x35c421e81b5006a) (w 0x24ec004895f12ca 0xac01180010066 0x3532011c00d000a 0x400680331556)) (q (w 0xbe69a811a8057 0xff201ac001001a 0x19e42f88c730626 0x82c1fd83310b7a) (w 0x291c11880290a26 0xa60008683068a 0x3401bc67f0075 0x16f450082008073)))) (q (q (q (w 0x17cc3fe86151476 0x32c41d383a50be2 0x128c3988ca90b3e 0x73201ec5391242) (w 0x10cc64683fb0216 0x640df80470862 0x158c14a40418002 0x7343b9810b1416)) (q (w 0x19403d80870486 0xf8a022c001037e 0xc4c1d180af002e 0x160c06c830b02da) (w 0x18bc0df80450082 0x22242ee8217059a 0x1dd412540178002 0xf42cf81f1100e))) (q (q (w 0x177416685390946 0xf400b8854807b 0x1d444588890cfe 0x14e401480910012) (w 0x1401c8d4d0002 0x34011802b006a 0xa6000802e802f 0x39ea00ac0010029)) (q (w 0xd9c10583fb010e 0x41508513039a 0x41c1f5800e805f 0x1db40858a010b16) (w 0x1ec0438243039a 0x400c804100ca 0x6943cf8b3c801f 0xe8c3c180af0fc6))))))) (q (q (q (q (q (q (w 0xc2c0b680ef0626 0x3c000858301b2 0x177401780910cfe 0x5444481f7042e) (w 0xe416680290d56 0x18bc00680090b1a 0x5c0d7802b0046 0x3c0108042801f)) (q (w 0x654224400f801a 0x17c44e2880f0c26 0xcc42de86770b5a 0x8ec0e6820b07f6) (w 0x85c2ee85890a26 0xb343418033072a 0x560008a470462 0x1dd43f088331bbd))) (q (q (w 0xb340388d0f11ce 0x25b401788730946 0x85c566862f0dbe 0x291c11884f90bba) (w 0x400a85370a62 0xa443b78d0e802f 0xa609289c48043 0x8436f802f10e5)) (q (w 0x85c566862f002e 0x452382310bba 0xae00082c2802f 0x19e42f880a70205) (w 0x82c1fd83310b7a 0x144c1508367039a 0x429c81b50c5e 0x545238231002e)))) (q (q (q (w 0xbc43540178002 0x258c12d80590522 0x5400b834f0dbe 0xcc5668a470462) (w 0x56000862f0012 0x1b7c3ed87070021 0x339c01240178cfe 0x219413b8017127e)) (q (w 0xe9c1d2806500e2 0xf8c5be84050746 0x24c40978e9d0cc2 0xb3400a8033126e) (w 0x5e0da85dd042e 0x732012c0bb0141 0x1e9a01ac07b010e 0x4bc03385e3108a))) (q (q (w 0x72a01ec539042e 0x2742098b9d054a 0xd40fc86f50022 0xd600081bf0216) (w 0xd41b3802b0399 0x40df810b003e 0x158c3f08517003f 0x30f434884990936)) (q (w 0x251443380591092 0x9429c8021007a 0xe410b85dd002e 0x3c00a81b50c5e) (w 0x5e002800d0046 0x2fbc42487e300dd 0x19fc2b3803b00b2 0x4bc6738c7d0606))))) (q (q (q (q (w 0x250c56d802504b6 0x5c1a789350776 0x240028033002a 0x3c01181b5001a) (w 0xcc6b888fe802b 0xae00082a0802f 0x7a01ac2670049 0x3cc67c40198032)) (q (w 0x278c6dd845101f2 0x4bc48385631caa 0x3bc1d18b74803f 0x7c00c80d90616) (w 0x4bc40b8b59080e 0x19fc0178b5b1202 0x18bc004890710be 0x177410b80210d56))) (q (q (w 0x400b80350a72 0xe405580011136 0x3c011800d000a 0x4026400d802a) (w 0x560008296801f 0x13a00bc0010205 0x4105401f8002 0x8e00081ca8043)) (q (w 0xd5a01ac0010661 0x403a40398002 0xf600083488077 0xd9a020c0010215) (w 0x408e40438002 0x11e0008344808b 0x8c2024c0010821 0x40a8404d8002)))) (q (q (q (w 0x1560008a1a809f 0x34202cc0010471 0x40ca405b8002 0xc6000803080bf) (w 0x1a52000c0010555 0x255a026c6fd009a 0x340348047808e 0x18e0e881a680c3)) (q (w 0x238a030c77b00c1 0x19b456785710386 0x1bf434686690cd6 0x3403088871122) (w 0xe746d981cc80c3 0x724032c853151e 0x255444789710076 0x255a01dc00d00c2))) (q (q (w 0xe7a025c00d0096 0x3cc1eb89891c56 0x102c5008afb01f2 0x1e643ce8e87080e) (w 0x85c097833d1006 0x19e060804a80c3 0x87417583bf1701 0x1be67e802280d3)) (q (w 0xc9419f86ed0036 0x6e02784bb009a 0xe8c01381ff1cc5 0x158c03740278dda) (w 0x2bec077898900fe 0x9c19e879d1d0e 0x252c09786ed0896 0x6c019893d12d2)))))) (q (q (q (q (q (w 0xec00280670a0e 0xdb4029401b8096 0x9e4d18535023e 0x16f433c8d63002d) (w 0x10c01083fb006a 0x353c0e1804914fe 0x25c200bc03f0aee 0x6e025801b0a0e)) (q (w 0xe7a01dc00d008d 0x25402c403f9b12 0x2ec2021c89100aa 0x2d2023c87b004a) (w 0x52a022c049008a 0x29e4175871300da 0xce4575865f1636 0x87c4cd89a30e3e))) (q (q (w 0x1eac3d687af043a 0xc0c16883c5071a 0x88402240498362 0x255c02e801b0c5e) (w 0x344a022c94b001a 0x2fa401181d10546 0x15f4020818b0032 0x2ccc43884bd03b2)) (q (w 0x24344b480050092 0x10c05d812f003a 0x24f44ab801b0c5e 0x1260228033001a) (w 0xa040b78085000d 0x4a430886a502e2 0x16dc0ff83f3067e 0x13c2d88d0d0b72)))) (q (q (q (w 0x1a42038b02800f 0x4bc26280bb05d6 0xf5c24e843e8097 0x1f94054853d0a6a) (w 0x6c41bc85f51242 0x64c5c0404d85a2 0x10dc0258bf70cc2 0x131405d8b59009a)) (q (w 0x6c41d283a7025e 0x2cbc4d58cea809b 0x131405d804b0b86 0x101c3f9404b8362) (w 0x2c0c6ca853d0a6a 0x4bc26280bb1702 0x173c597852880a7 0x1ed45a18811004e))) (q (q (w 0x1f9c3f4865f0cc6 0x146758aff0fda 0x4bc26280bb0036 0x29e46fb8920804f) (w 0x101c2058bf71652 0x14c07c80f3004e 0x140d8804d0096 0xe9c05d801b001a)) (q (w 0xa8c0114027874a 0x640c58be91a26 0x2ccc43884bd0082 0xe8c2be81c3004e) (w 0x243400389610092 0x255c4b48043003a 0x18bc00680450006 0xcc49e804f0036))))) (q (q (q (q (w 0xc40314007806e 0xf4475801f02d2 0x11ec1858128803b 0x8c2dd8bb90cd6) (w 0xfec01c8eb10b5e 0xe7402f81570042 0x15f40328a7f003a 0x16fc317803d03aa)) (q (w 0xe7400e40038006 0x16c401a81d50afa 0x24f4317800312c2 0x344ab889100ee) (w 0x42001c01b0066 0x70c028805b14fe 0x1a1c2ba823b039a 0x94c0e680211a9e))) (q (q (w 0x15d41c18d4f0476 0x1c00181470d0e 0x3400d862f12ae 0x1f64182803e8023) (w 0x7658b84510e8e 0x64352802d0615 0xe8c02681c310e2 0x25a4002890d00c2)) (q (w 0x15f449e894b008e 0x18bc4ab89610bba 0x1c019800d0036 0x6200fc0110006) (w 0x1dac68788711a26 0x73c30982b100d6 0x177400f80130766 0x4bc0038961042e)))) (q (q (q (w 0x442be80031296 0x3400d862f12ae 0x31c02b81448027 0x18bc00c80411a26) (w 0x100c57240198036 0x15f400c80d50356 0x3bc743401f8386 0x74419e800f014a)) (q (w 0x83c07f801f0746 0x51c00280011a1a 0x252c097893d12d2 0x4c2d880030022) (w 0x6c31789570386 0x3672000c033001a 0xd443486770052 0x144c36f81cd005e))) (q (q (w 0x177410b862f159a 0x16240008009129e 0x240c166803b110e 0x3401580070036) (w 0x1bac00a81768007 0xe00085890006 0x6c000862f002d 0x3400540038006)) (q (w 0x72005c0030002 0x642b18d831572 0x18443483a3037e 0x35c448182cd1b3a) (w 0x205c5ac812f080e 0x9426282170bba 0x24cc4a8894f1282 0x6c00680050066)))))))) (w 0x51c00180010012 0x428380070016 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z924 114),(R u114 Z1757 114),(R u114 Z2792 114)⟩,⟨⟨(R u100 Z177 100),Z3927,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u121 Z3027 121)⟩,⟨⟨(R Z481 u14 14),Z4069,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3309⟩,⟨(R u78 Z705 78),Z1527,(R u79 Z2421 79),Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,Z1811,(R u127 Z2840 127)⟩,⟨⟨Z289,Z3989,Z289,Z289⟩,(R u85 Z1157 85),Z2026,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z504 78),Z4091,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1322,(R u101 Z2304 101),Z3339⟩,⟨(R u79 Z767 79),Z1548,(R Z2482 u108 108),Z3598⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R Z1013 u28 28),(R u101 Z1889 101),(R Z2884 u64 64)⟩,⟨⟨Z372,(R Z4011 u60 60),Z372,Z372⟩,Z1193,Z2061,(R Z3207 u122 122)⟩,⟨⟨(R u79 Z551 79),Z4124,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1431,(R Z2354 u14 14),Z3418⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1628 u28 28) u64 64),Z2601,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R (R Z2138 u44 44) u58 58),(R u127 Z3292 127)⟩,⟨⟨(R Z616 u108 108),(R Z4151 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u21 Z1452 21),Z2376,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u114 Z928 114),Z1784,(R u114 Z2796 114)⟩,⟨⟨Z181,Z3933,Z181,Z181⟩,(R u85 Z1110 85),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨⟨Z489,Z4074,Z489,Z489⟩,(R u121 Z1271 121),Z2211,Z3318⟩,⟨(R u78 Z720 78),Z1533,(R u127 (R u79 Z2427 79) 127),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u127 Z2850 127)⟩,⟨⟨Z300,Z3995,Z300,Z300⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u121 Z3150 121)⟩,⟨⟨Z516,(R Z4097 u60 60),Z516,Z516⟩,Z1331,(R u101 Z2317 101),Z3351⟩,⟨(R u79 Z774 79),(R (R Z1577 u15 15) u63 63),(R Z2486 u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1020,(R u101 Z1894 101),Z2894⟩,⟨⟨Z382,Z4017,Z382,Z382⟩,Z1197,(R u57 Z2074 57),(R u127 Z3240 127)⟩,⟨⟨Z576,Z4129,Z576,Z576⟩,Z1435,(R u78 Z2362 78),Z3433⟩,⟨(R u79 Z810 79),Z1643,(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨Z147,Z3909,Z147,Z147⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z449 65),Z4039,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,(R (R Z2143 u44 44) u58 58),(R u127 Z3296 127)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4156 u60 60),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u85 Z1490 85),(R (R Z2406 u15 15) u63 63),Z3506⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z941 27),(R u100 Z1797 100),Z2803⟩,⟨⟨(R u100 Z185 100),(R Z3937 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u78 Z496 78),Z4081,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1305,(R Z2220 u108 108),Z3323⟩,⟨(R u79 Z751 79),Z1539,Z2439,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2862⟩,⟨⟨Z333,Z3999,Z333,Z333⟩,(R u85 Z1171 85),(R u100 Z2048 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4114,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1339 u122 122),Z2330,Z3390⟩,⟨Z794,(R u127 Z1588 127),(R u121 (R u114 Z2516 114) 121),Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1037 u116 116),Z1905,(R Z2907 u116 116)⟩,⟨⟨Z400,Z4023,Z400,Z400⟩,Z1202,(R u121 Z2096 121),(R u127 Z3247 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4135,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1439,(R u78 Z2368 78),Z3439⟩,⟨(R u78 Z814 78),Z1655,Z2636,Z3670⟩⟩,⟨⟨⟨Z158,(R Z3915 u60 60),Z158,Z158⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,Z1227,(R (R Z2166 u108 108) u122 122),(R u127 Z3300 127)⟩,⟨⟨(R u78 Z651 78),(R Z4162 u60 60),(R u78 Z651 78),(R u78 Z651 78)⟩,Z1504,(R u79 Z2412 79),Z3512⟩,⟨Z883,(R u100 Z1749 100),Z2753,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,(R u100 Z1801 100),(R Z2832 u63 63)⟩,⟨⟨(R u78 Z284 78),Z3983,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1142 21),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3328⟩,⟨(R u79 Z762 79),(R u78 Z1543 78),(R Z2457 u44 44),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,Z999,(R u37 Z1878 37),Z2878⟩,⟨⟨(R u79 Z344 79),Z4006,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1188,Z2053,Z3199⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2341,Z3403⟩,⟨(R (R Z798 u14 14) u15 15),Z1606,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u116 116),(R u37 Z1910 37),(R Z2911 u116 116)⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,Z1215,(R u121 Z2109 121),(R u127 Z3261 127)⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,(R Z1443 u91 91),Z2372,Z3470⟩,⟨(R u78 Z818 78),Z1659,(R Z2644 u116 116),Z3707⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1232,Z2170,Z3305⟩,⟨(R u78 Z698 78),Z1515,(R u127 Z2416 127),Z3519⟩,⟨Z920,(R u100 Z1753 100),(R Z2776 u50 50),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z925 114),(R u114 Z1758 114),Z2793⟩,⟨⟨Z178,Z3929,Z178,Z178⟩,(R u85 Z1107 85),(R u37 Z1973 37),(R u121 Z3028 121)⟩,⟨⟨(R Z484 u14 14),Z4070,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2195 u44 44) u59 59),Z3310⟩,⟨(R u78 Z707 78),(R u78 Z1529 78),(R u127 (R u79 Z2424 79) 127),Z3538⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,Z1817,(R u127 Z2841 127)⟩,⟨⟨(R u78 Z290 78),Z3990,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1158 85),Z2031,(R u121 Z3138 121)⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,Z1325,(R u101 Z2307 101),Z3340⟩,⟨(R u79 Z771 79),Z1553,(R Z2483 u108 108),Z3603⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3870,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u101 Z1890 101),(R Z2885 u64 64)⟩,⟨⟨Z376,(R Z4012 u60 60),Z376,Z376⟩,Z1194,Z2064,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z556 79),Z4126,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1432,Z2356,Z3420⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1629 u28 28) u64 64),Z2604,Z3649⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R (R Z2140 u44 44) u58 58),(R u127 Z3293 127)⟩,⟨⟨(R Z617 u108 108),Z4152,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u85 Z1475 85),Z2382,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z929 114),Z1785,(R u114 Z2797 114)⟩,⟨⟨(R u100 Z182 100),Z3934,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1111 85),(R u101 Z1988 101),Z3085⟩,⟨⟨(R u78 Z491 78),Z4075,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u121 Z1280 121),(R Z2217 u108 108),Z3319⟩,⟨(R u78 Z721 78),(R u78 Z1536 78),(R u127 (R u79 Z2428 79) 127),Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u91 91),(R (R u100 Z1866 100) u108 108),(R u127 Z2852 127)⟩,⟨⟨Z307,Z3996,Z307,Z307⟩,(R u85 Z1168 85),(R u100 Z2043 100),Z3158⟩,⟨⟨(R u27 Z520 27),(R Z4098 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R Z1336 u122 122),(R u101 Z2320 101),Z3352⟩,⟨(R u79 Z775 79),(R u79 Z1582 79),(R Z2487 u108 108),Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u101 Z1895 101),Z2899⟩,⟨⟨Z383,Z4019,Z383,Z383⟩,Z1199,(R u57 Z2076 57),(R u127 Z3242 127)⟩,⟨⟨(R Z586 u28 28),(R Z4130 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1436,(R u78 Z2365 78),Z3434⟩,⟨(R u79 Z811 79),Z1645,(R Z2618 u59 59),Z3665⟩⟩,⟨⟨⟨Z149,Z3911,Z149,Z149⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,Z2148,(R u127 Z3297 127)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4157 u60 60),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1496,(R (R Z2408 u15 15) u63 63),Z3508⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u101 (R u85 Z2742 85) 101),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u100 Z1798 100),Z2806⟩,⟨⟨(R u100 Z186 100),Z3938,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z497 78),Z4082,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R Z1310 u28 28) u58 58),(R Z2221 u108 108),Z3325⟩,⟨(R u79 Z754 79),(R u78 Z1540 78),Z2444,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2871⟩,⟨⟨(R u79 Z334 79),Z4000,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1180,(R u100 Z2049 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4115,(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1340 u122 122),Z2332,Z3393⟩,⟨Z795,(R u127 (R u79 Z1589 79) 127),(R u114 Z2586 114),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1038 u116 116),(R u37 Z1906 37),(R Z2908 u116 116)⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,Z1205,(R u121 Z2100 121),(R u127 Z3258 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4136,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1440,Z2369,Z3441⟩,⟨(R u78 Z815 78),Z1656,Z2639,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3916,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1078 21),Z1957,(R u121 Z2940 121)⟩,⟨⟨Z463,Z4045,Z463,Z463⟩,Z1228,(R (R Z2167 u108 108) u122 122),Z3301⟩,⟨⟨(R u79 Z656 79),Z4163,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1507,Z2413,Z3514⟩,⟨Z894,(R u114 (R u100 Z1750 100) 114),Z2767,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z953 27),Z1808,(R u127 Z2837 127)⟩,⟨⟨Z286,Z3984,Z286,Z286⟩,(R u21 Z1143 21),Z2019,(R u57 Z3112 57)⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3331⟩,⟨(R u79 Z763 79),Z1544,(R (R Z2458 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1002,(R u37 Z1879 37),(R Z2880 u64 64)⟩,⟨⟨(R u79 Z346 79),Z4008,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1189,(R u100 Z2054 100),Z3204⟩,⟨⟨(R u79 Z543 79),Z4120,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2343,Z3412⟩,⟨(R (R Z799 u14 14) u15 15),Z1608,(R (R u114 Z2592 114) u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2112,(R u127 Z3262 127)⟩,⟨⟨(R Z613 u108 108),Z4148,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1444 u91 91),(R u78 Z2373 78),Z3471⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1666 1) 37),(R Z2645 u116 116),Z3708⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3923,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨Z475,Z4065,Z475,Z475⟩,Z1235,Z2188,Z3306⟩,⟨(R u78 Z702 78),Z1518,(R u79 Z2417 79),Z3521⟩,⟨Z921,(R u114 (R u100 Z1754 100) 114),(R Z2778 u50 50),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,Z926,Z1765,Z2794⟩,⟨⟨Z179,Z3930,Z179,Z179⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u78 Z486 78),Z4072,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u57 (R u27 Z1251 27) 57),Z2207,Z3316⟩,⟨(R u78 Z718 78),Z1530,(R u127 Z2425 127),Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u100 Z1845 100),Z2842⟩,⟨⟨(R u78 Z293 78),Z3991,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1159 85),(R Z2033 u36 36),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1326,(R u101 Z2310 101),Z3341⟩,⟨(R u79 Z772 79),(R u27 Z1554 27),(R Z2484 u108 108),Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u101 Z1891 101),Z2887⟩,⟨⟨Z377,Z4013,Z377,Z377⟩,Z1195,(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨⟨(R Z562 u91 91),Z4127,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1433,(R u78 Z2359 78),Z3427⟩,⟨(R u79 Z808 79),(R (R Z1631 u28 28) u64 64),Z2613,Z3651⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1221,(R (R Z2141 u44 44) u58 58),(R u127 Z3294 127)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4154,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u85 Z1481 85),Z2383,Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,(R Z1788 u36 36),(R u114 Z2798 114)⟩,⟨⟨(R u100 Z183 100),Z3935,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z492 78),(R Z4076 u60 60),(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1282 u91 91),(R Z2218 u108 108),Z3321⟩,⟨(R u78 Z722 78),Z1537,Z2435,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z988 u91 91),(R (R u100 Z1867 100) u116 116),Z2855⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3997,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1169 85),(R u100 Z2044 100),Z3167⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,(R Z1337 u122 122),Z2325,Z3359⟩,⟨(R u79 Z776 79),(R u127 Z1583 127),Z2488,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1029,(R u101 Z1898 101),Z2900⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,Z1200,(R u57 Z2080 57),(R u127 Z3245 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4131,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1437,Z2366,Z3436⟩,⟨(R u79 Z812 79),Z1650,(R Z2619 u59 59),Z3666⟩⟩,⟨⟨⟨Z152,Z3913,Z152,Z152⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,Z1225,Z2152,(R u127 Z3298 127)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4158,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1500,Z2409,Z3509⟩,⟨(R u85 (R u65 Z873 65) 85),Z1730,(R u101 (R u85 Z2745 85) 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z944 27),(R u100 Z1799 100),Z2812⟩,⟨⟨(R u100 Z187 100),Z3981,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z498 78),Z4083,(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R Z1311 u28 28) u58 58),Z2222,Z3326⟩,⟨(R u79 Z756 79),Z1541,Z2450,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,Z993,(R u37 Z1873 37),Z2872⟩,⟨⟨(R u79 Z335 79),Z4003,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1182,(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4117,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u27 Z1358 27),Z2335,Z3395⟩,⟨Z796,(R u127 (R u79 Z1595 79) 127),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u116 116),(R u37 Z1907 37),Z2909⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,Z1213,(R u121 Z2102 121),(R u127 Z3259 127)⟩,⟨⟨Z594,Z4137,Z594,Z594⟩,(R Z1441 u91 91),(R u78 Z2370 78),Z3445⟩,⟨(R u78 Z816 78),Z1657,(R Z2641 u116 116),Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3920,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),Z1958,(R u121 Z2941 121)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1230,(R Z2168 u122 122),Z3302⟩,⟨⟨(R u79 Z657 79),(R Z4165 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1511,(R u127 Z2414 127),Z3515⟩,⟨Z897,(R u100 Z1751 100),Z2768,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z954 27),Z1809,Z2838⟩,⟨⟨(R u78 Z287 78),Z3987,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1154,Z2021,(R Z3129 u63 63)⟩,⟨⟨(R u78 Z502 78),Z4089,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1316,(R u37 Z2290 37),Z3333⟩,⟨(R u79 Z764 79),(R u78 Z1545 78),(R (R Z2460 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R u37 Z1882 37),(R Z2881 u64 64)⟩,⟨⟨(R Z349 u69 69),Z4009,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u100 Z2055 100),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z545 79),(R Z4121 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2346,Z3415⟩,⟨(R u79 (R u78 Z804 78) 79),Z1609,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨Z429,Z4030,Z429,Z429⟩,Z1217,Z2117,(R u127 Z3263 127)⟩,⟨⟨(R Z614 u108 108),Z4149,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1445 u91 91),(R u78 Z2374 78),Z3488⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2654,Z3710⟩⟩,⟨⟨⟨Z175,Z3925,Z175,Z175⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2191 u44 44) u59 59),Z3307⟩,⟨(R u78 Z703 78),(R Z1521 u14 14),(R u127 (R u79 Z2418 79) 127),Z3522⟩,⟨(R u114 Z922 114),(R u114 Z1755 114),(R u114 Z2790 114),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z927 114),Z1782,Z2795⟩,⟨⟨(R u100 Z180 100),Z3931,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,(R u121 Z1268 121),Z2209,Z3317⟩,⟨(R u78 Z719 78),(R u78 Z1532 78),(R u79 Z2426 79),Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,Z972,(R u100 Z1848 100),(R u127 Z2849 127)⟩,⟨⟨(R Z296 u69 69),Z3992,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R Z2034 u36 36),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u27 Z515 27),Z4096,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1328,(R u101 Z2311 101),Z3345⟩,⟨(R u79 Z773 79),(R u27 Z1558 27),Z2485,Z3610⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1017,(R u101 Z1892 101),Z2893⟩,⟨⟨Z378,Z4014,Z378,Z378⟩,Z1196,(R u57 Z2070 57),(R u127 Z3239 127)⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,Z1434,Z2361,Z3432⟩,⟨(R u79 Z809 79),(R (R Z1632 u28 28) u64 64),(R Z2615 u59 59),Z3661⟩⟩,⟨⟨⟨Z146,Z3908,Z146,Z146⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4037,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R Z2142 u58 58),(R u127 Z3295 127)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4155,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u85 Z1484 85),Z2387,Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u100 Z1796 100),Z2799⟩,⟨⟨Z184,Z3936,Z184,Z184⟩,Z1129,(R u101 Z1996 101),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z495,Z4077,Z495,Z495⟩,Z1288,(R Z2219 u108 108),Z3322⟩,⟨(R u78 Z723 78),(R u78 Z1538 78),Z2437,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2859⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1170 85),Z2047,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1338 u122 122),Z2329,Z3388⟩,⟨Z777,(R u79 Z1587 79),(R Z2511 u50 50),Z3616⟩⟩,⟨⟨⟨Z113,Z3878,Z113,Z113⟩,Z1036,(R u101 (R Z1904 u69 69) 101),(R Z2906 u116 116)⟩,⟨⟨Z397,Z4021,Z397,Z397⟩,Z1201,(R u121 Z2093 121),(R u127 Z3246 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4134,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1438,Z2367,Z3437⟩,⟨(R u79 Z813 79),Z1653,(R Z2620 u59 59),Z3668⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,Z1076,(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1226,(R (R Z2164 u108 108) u122 122),(R u127 Z3299 127)⟩,⟨⟨(R u78 Z650 78),Z4159,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1501,(R u127 Z2411 127),Z3510⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1735 u36 36) u50 50),(R u101 (R u85 Z2746 85) 101),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z945 27),(R u100 Z1800 100),Z2813⟩,⟨⟨Z188,Z3982,Z188,Z188⟩,(R u21 Z1141 21),Z2009,Z3105⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3327⟩,⟨(R u79 Z761 79),(R u78 Z1542 78),(R (R Z2456 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u37 Z1875 37),Z2875⟩,⟨⟨(R u79 Z343 79),Z4004,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1187,Z2051,Z3198⟩,⟨⟨(R u79 Z539 79),Z4118,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2340,Z3401⟩,⟨Z797,(R u127 (R u79 Z1599 79) 127),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1040 u116 116),(R u37 Z1908 37),(R Z2910 u116 116)⟩,⟨⟨Z404,Z4027,Z404,Z404⟩,Z1214,(R u121 Z2106 121),(R u127 Z3260 127)⟩,⟨⟨Z599,(R Z4138 u60 60),Z599,Z599⟩,(R Z1442 u91 91),(R u78 Z2371 78),Z3447⟩,⟨(R u78 Z817 78),Z1658,(R Z2642 u116 116),Z3691⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z473,(R Z4047 u60 60),Z473,Z473⟩,Z1231,(R (R Z2169 u108 108) u122 122),Z3303⟩,⟨(R u79 Z660 79),Z1513,(R u79 Z2415 79),Z3517⟩,⟨(R Z906 u50 50),(R u114 (R u100 Z1752 100) 114),Z2769,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R u27 Z956 27),Z1810,Z2839⟩,⟨⟨(R u78 Z288 78),Z3988,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1156 85),Z2025,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u78 Z503 78),Z4090,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1317,Z2299,Z3337⟩,⟨(R u79 Z765 79),(R u78 Z1546 78),(R (R Z2461 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,Z1191,(R u100 Z2056 100),(R Z3206 u122 122)⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,(R (R u27 Z1367 27) u59 59),(R Z2353 u14 14),Z3417⟩,⟨(R u79 (R u78 Z805 78) 79),Z1614,Z2594,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),(R Z4031 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2135,(R u127 Z3291 127)⟩,⟨⟨(R Z615 u108 108),Z4150,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u21 Z1449 21),(R u78 Z2375 78),Z3491⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2673 u36 36) u50 50) u60 60),Z3712⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3926,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R Z480 u14 14),Z4068,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3308⟩,⟨(R u78 Z704 78),(R Z1524 u14 14),(R u127 Z2420 127),Z3524⟩,⟨Z923,Z1756,(R u114 Z2791 114),Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
