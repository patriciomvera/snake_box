import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2743075 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 12684992677) (lf 16040845519) (lf 9445818463007429755056)) (node (node (lf 110512261111941) (lf 15435874334) (lf 110512261111941) (lf 110512261111941)) (lf 12819292327) (lf 12765696389844703002650) (lf 141304358985967)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866551) (lf 15504023779) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 15772418144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7896134315035445444742) (lf 68727060930605) (lf 3473751))) (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 1859763)) (node (node (lf 44533509398537) (lf 1597603) (lf 44533509398537) (lf 44533509398537)) (lf 4228341811) (lf 16980385949) (lf 17249067249)) (node (node (lf 10268893321) (lf 109964048269376) (lf 10268893321) (lf 10268893321)) (lf 106115557105825) (lf 61029808136231) (lf 3309867)) (node (node (lf 127004935774343) (lf 16108052592) (lf 127004935774343) (lf 127004935774343)) (lf 128107132035271) (lf 1957999) (lf 3457381))) (node (node (node (lf 2617319431) (lf 139648178307096) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 8855446076609906966672) (lf 17181884648)) (node (node (lf 29138736029715) (lf 16912449571) (lf 29138736029715) (lf 29138736029715)) (lf 68723839311925) (lf 52232909938719) (lf 3227907)) (node (node (lf 10537312397) (lf 15301640259) (lf 10537312397) (lf 10537312397)) (lf 11953832472922519257092) (lf 132506789404901) (lf 3350935)) (node (lf 11342766245) (lf 1794243) (lf 132507191861423) (lf 3375473))) (node (node (node (lf 40133852209159) (lf 15771861020) (lf 40133852209159) (lf 40133852209159)) (lf 1482805) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 12147990677) (lf 131952670539816) (lf 12147990677) (lf 12147990677)) (lf 9298023808194401697948) (lf 1144037465621479638) (lf 3178773)) (node (node (lf 319523) (lf 13422649416) (lf 319523) (lf 319523)) (lf 56630687899719) (lf 15638012073) (lf 3375433)) (node (lf 1925307) (lf 1695823) (lf 1657386792661942320) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 1712209) (lf 811091)) (node (node (lf 7379454317793297612932) (lf 16912449566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1499317) (lf 1794203) (lf 141304358887615)) (node (node (lf 963870386017198226) (lf 13423263816) (lf 963870386017198226) (lf 963870386017198226)) (lf 1144019871287689390) (lf 1603340847750594628) (lf 3309863)) (node (node (lf 125905424130181) (lf 126459138850916) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453701) (lf 110016824881924623630434348) (lf 3211615))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 132506252353743) (lf 2023655)) (node (node (lf 7674638256168252850316) (lf 14362632278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325107) (lf 1135030266031079580) (lf 141304358904001)) (node (node (lf 17044376608787) (lf 126456722931776) (lf 17044376608787) (lf 17044376608787)) (lf 1597507) (lf 1612349146650951718) (lf 3211569)) (node (node (lf 8486322024707362447522) (lf 17047576702) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 936859236700815496) (lf 69826572574799) (lf 3408231))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 7084346957107568115856) (lf 6107619411) (lf 8389615675)) (node (node (lf 29138736029701) (lf 98967321215016) (lf 29138736029701) (lf 29138736029701)) (lf 33538661785629) (lf 69825364418591) (lf 3326211)) (node (node (lf 52231030431771) (lf 1925187) (lf 52231030431771) (lf 52231030431771)) (lf 125907840344261) (lf 16175145191) (lf 3473729)) (node (lf 15637815465) (lf 7315529805) (lf 140203773255855) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 286750) (lf 40134925950981) (lf 40134925950981)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 17249050875)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 35738356244511) (lf 193520556818512) (lf 3375385)) (node (node (lf 1368227) (lf 139651399532616) (lf 1368227) (lf 1368227)) (lf 56630687883271) (lf 909419) (lf 3490121)) (node (lf 4094042157) (lf 6375989319) (lf 132507192074449) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 53331750395977) (lf 2056439)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1581237) (lf 15101288605) (lf 9445881521099733975230)) (node (node (lf 1261021641035644936) (lf 15436529766) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1441187619047702576) (lf 128108474179749) (lf 3424553)) (node (node (lf 8412526037914533249156) (lf 138553766936676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12101424440460528091144) (lf 139104396091597) (lf 3440993))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 114912724066449) (lf 17114783959)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 35738222026805) (lf 53332690034719) (lf 17249050817)) (node (node (lf 10404224882845128286226) (lf 138551351017536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 811075) (lf 127008828350631) (lf 3424565)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 110620845065368920025317422) (lf 3539303))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 1728659) (lf 16980599003)) (node (node (lf 10268876947) (lf 13087604776) (lf 10268876947) (lf 10268876947)) (lf 103916399665309) (lf 140202833862875) (lf 3482023)) (node (node (lf 123705863938201) (lf 16912449603) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 16175145189) (lf 3178821)) (node (lf 1433773) (lf 7315496973) (lf 9372022478413690945710) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 1490974) (lf 40134926082057) (lf 40134926082057)) (lf 12148170917) (lf 1108007568553951430) (lf 1153060609606910140)) (node (node (lf 47830433718279) (lf 117659824472116) (lf 47830433718279) (lf 47830433718279)) (lf 69823350956063) (lf 23623114832) (lf 3490073)) (node (node (lf 29140078370853) (lf 14362173526) (lf 29140078370853) (lf 29140078370853)) (lf 127007486189767) (lf 1958123) (lf 3244363)) (node (lf 7315234853) (lf 7449731087) (lf 141303419314385) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 62128917192777) (lf 2056419)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (lf 1581209) (lf 2072801) (lf 17249067261)) (node (node (lf 153933305790472) (lf 16912924796) (lf 153933305790472) (lf 153933305790472)) (lf 175926223011888) (lf 1044961022799544484) (lf 3162411)) (node (node (lf 10846892702916925472774) (lf 131956831289446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1477224663142137864) (lf 130307497500845) (lf 3539297))) (node (node (node (lf 13221666949) (lf 10201423896) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 123709085524113) (lf 16577650871)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 68723570860085) (lf 69825498701903) (lf 9482770506746634698944)) (node (node (lf 1279055281468424212) (lf 14362001475) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1859779) (lf 8781695141208057757862) (lf 3359035)) (node (lf 1333091880732508196) (lf 1679555) (lf 132507192058063) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550856883) (lf 1728709) (lf 16846119099)) (node (node (lf 10537345173) (lf 125355600674856) (lf 10537345173) (lf 10537345173)) (lf 103915996946589) (lf 140202699612375) (lf 3178761)) (node (node (lf 864779649611399312) (lf 117661166649416) (lf 864779649611399312) (lf 864779649611399312)) (lf 8412634141899923931268) (lf 15638241449) (lf 3211591)) (node (lf 1433763) (lf 1679557) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 110512261111943) (lf 13422362654) (lf 110512261111943) (lf 110512261111943)) (lf 846776247694688404) (lf 1108007568553853078) (lf 1720444884832075870)) (node (node (lf 10256777031044682629126) (lf 12080472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732696719070832476190) (lf 15101206689) (lf 3391773)) (node (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 127007083520135) (lf 68727060930661) (lf 3342673)) (node (lf 11879686309) (lf 16040730831) (lf 9445818464107210014896) (lf 83572547584016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 14966972559) (lf 1007715)) (node (node (lf 110512261177481) (lf 876574) (lf 110512261177481) (lf 110512261177481)) (lf 12819292311) (lf 1827035) (lf 141304358985951)) (node (node (lf 118209782145159) (lf 12886392896) (lf 118209782145159) (lf 118209782145159)) (lf 140200551833775) (lf 8634112179769926238370) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 131956428636256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486430125394151096454) (lf 68726792429645) (lf 3490135))) (node (node (node (lf 2483134469) (lf 92369177608216) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 123709085573321) (lf 1728691)) (node (node (lf 97317584773257) (lf 13422362659) (lf 97317584773257) (lf 97317584773257)) (lf 4228341787) (lf 2072781) (lf 17249067233)) (node (node (lf 10805780629) (lf 117660629778496) (lf 10805780629) (lf 10805780629)) (lf 12953460897) (lf 1612349146651181126) (lf 3326251)) (node (node (lf 127005875364007) (lf 16912449643) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 69826572574823) (lf 3506533))) (node (node (node (lf 4764803079) (lf 10469228572) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 8855446076609906933904) (lf 2056315)) (node (node (lf 29139004465171) (lf 16912769148) (lf 29139004465171) (lf 29139004465171)) (lf 35738221912093) (lf 69825364451359) (lf 3252619)) (node (node (lf 12684861581) (lf 15302418532) (lf 12684861581) (lf 12684861581)) (lf 11953940559313576148996) (lf 15638257893) (lf 3375425)) (node (lf 11879653543) (lf 1053962173398220994) (lf 140203773452495) (lf 3408241))) (node (node (node (lf 40134925950983) (lf 131951865233436) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 1540282755446358086) (lf 208915598884924)) (node (node (lf 12147925125) (lf 138549740404776) (lf 12147925125) (lf 12147925125)) (lf 9298023808194401632412) (lf 1144037465621479630) (lf 3277077)) (node (node (lf 417827) (lf 15772221512) (lf 417827) (lf 417827)) (lf 47833655336967) (lf 8855486620552901755048) (lf 3408201)) (node (lf 1053944579064430754) (lf 5436465223) (lf 1657386792527724592) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 53331750412361) (lf 811059)) (node (node (lf 1155085) (lf 17046683678) (lf 1155085) (lf 1155085)) (lf 1581239) (lf 16846151899) (lf 141304358756543)) (node (node (lf 963870386017198214) (lf 14362787926) (lf 963870386017198214) (lf 963870386017198214)) (lf 1581121) (lf 1603340847750594596) (lf 3326247)) (node (node (lf 125906229436549) (lf 15301697636) (lf 125906229436549) (lf 125906229436549)) (lf 40136939708425) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 62126769446959) (lf 123709085573265) (lf 2023639)) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16845856923) (lf 1826911) (lf 141304358772929)) (node (node (lf 32437673631771) (lf 12885778496) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 128108608643271) (lf 3227955)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560226109437932765320) (lf 69826572574767) (lf 3424615))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 8855301943827497320616) (lf 5839151123) (lf 8523833435)) (node (node (lf 29139004465157) (lf 12215189544) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 69825364353055) (lf 3350935)) (node (node (lf 52231030431767) (lf 1597547) (lf 52231030431767) (lf 52231030431767)) (lf 112713432342661) (lf 132506789404873) (lf 3506497)) (node (lf 8560081976655523119240) (lf 5436448781) (lf 9372026984762366017742) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 1335326) (lf 22541666230281) (lf 22541666230281)) (lf 11363464594523139899412) (lf 122609976631495) (lf 17249050861)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956091) (lf 23623114846) (lf 3408153)) (node (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 98530627489893313900199942) (lf 876643) (lf 3539273)) (node (lf 3288702989) (lf 7449731143) (lf 141303419363537) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 62127843418185) (lf 2023651)) (node (node (lf 95118293082253) (lf 12080930868) (lf 95118293082253) (lf 95118293082253)) (lf 1482921) (lf 2072795) (lf 9445881521099197104318)) (node (node (lf 1261021641035644936) (lf 1491051) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 175926223028284) (lf 130307497435301) (lf 3457321)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 12101424440460528091144) (lf 139104396091565) (lf 3473761))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (lf 62126769446957) (lf 132506252353741) (lf 17114783927)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 35738222026781) (lf 53332690001999) (lf 17248952545)) (node (node (lf 10404369013426501148690) (lf 139650862661696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1614019) (lf 131407143297191) (lf 3473717)) (node (lf 22542605918217) (lf 745549) (lf 110621361578709332567638062) (lf 3178861))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 11289668610479358230546) (lf 14698602707) (lf 16980598971)) (node (node (lf 10537312403) (lf 109962437656616) (lf 10537312403) (lf 10537312403)) (lf 139100906021045) (lf 123710025162959) (lf 3514795)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 15369609413) (lf 132506789388489) (lf 3227973)) (node (lf 1417379) (lf 14027432133) (lf 1974385) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 12885426206) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12148170901) (lf 999917328870719638) (lf 2089087)) (node (node (lf 47830836371475) (lf 123157382692916) (lf 47830836371475) (lf 47830836371475)) (lf 69823216705567) (lf 17248821471) (lf 3522841)) (node (node (lf 24741763391493) (lf 15772336214) (lf 24741763391493) (lf 24741763391493)) (lf 113812943986823) (lf 1925347) (lf 3293515)) (node (lf 7315365933) (lf 100949364644900102929432590) (lf 141303419314353) (lf 3473791)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 11745419407) (lf 53331750363153) (lf 2056403)) (node (node (lf 113261375774854) (lf 12886237248) (lf 113261375774854) (lf 113261375774854)) (lf 1384601) (lf 1843357) (lf 141304359002353)) (node (node (lf 153933305774088) (lf 17047142526) (lf 153933305774088) (lf 153933305774088)) (lf 12953575613) (lf 1062975421309026468) (lf 3195179)) (node (node (lf 10847144907794593103878) (lf 138553901154406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912455614661) (lf 8855504637150434525356) (lf 3375461))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 132505178546321) (lf 2105591)) (node (node (lf 7748434236364146507923) (lf 1925283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860061) (lf 53332689936415) (lf 3162371)) (node (node (lf 1279055281468375052) (lf 14362894422) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1613893) (lf 9076843046387410583718) (lf 3211583)) (node (lf 1333088032240467976) (lf 1794253) (lf 132507192058031) (lf 3244399))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 1613973) (lf 9372081034554964132026)) (node (node (lf 10268876933) (lf 126455112319016) (lf 10268876933) (lf 10268876933)) (lf 139100905971885) (lf 140202699579599) (lf 3178765)) (node (node (lf 1008911880453062808) (lf 123158724870216) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1630279) (lf 128108474212521) (lf 3227975)) (node (lf 1532079) (lf 15906480325) (lf 62129722499121) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 14362001438) (lf 84122371432581) (lf 84122371432581)) (lf 12819292339) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 118207768879251) (lf 15772057652) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117051) (lf 1153045214564843680) (lf 3490077)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 127008023109831) (lf 62129722662989) (lf 3359063)) (node (lf 12685025453) (lf 14966972615) (lf 8892402629997261095088) (lf 9663922192))))) (node (node (node (node (node (lf 1106053) (lf 12214992912) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 16040714383) (lf 1007699)) (node (node (lf 110512261243017) (lf 1925150) (lf 110512261243017) (lf 110512261243017)) (lf 12282290327) (lf 1794259) (lf 141304358953199)) (node (node (lf 819738705199775878) (lf 1491011) (lf 819738705199775878) (lf 819738705199775878)) (lf 864796144299327662) (lf 1876069) (lf 3211559)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 68726792429613) (lf 3539287))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (lf 35737416622121) (lf 132505178595529) (lf 1126035161941164210)) (node (node (lf 7674566190327676371080) (lf 13423108168) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 94905178124558541550665754) (lf 1679517) (lf 17249067201)) (node (node (lf 10268876937) (lf 123158187999296) (lf 10268876937) (lf 10268876937)) (lf 17248559281) (lf 1612349146651181094) (lf 3391789)) (node (node (lf 127005875298439) (lf 16913358972) (lf 127005875298439) (lf 127005875298439)) (lf 128106595131529) (lf 62129856897103) (lf 3539301))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 8855446076609772716176) (lf 8523849851)) (node (node (lf 15944596496389) (lf 17046683683) (lf 15944596496389) (lf 15944596496389)) (lf 68723839311917) (lf 69825364418639) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 15435874371) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11953940561512599404548) (lf 128108608659657) (lf 3408193)) (node (lf 11342766217) (lf 1679437) (lf 140203773452463) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808193998979228) (lf 1144037465621446862) (lf 3211543)) (node (node (lf 811043) (lf 131954818023496) (lf 811043) (lf 811043)) (lf 56629748359175) (lf 1925227) (lf 3424585)) (node (lf 1417261) (lf 6376005711) (lf 132507192107241) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 62127843434569) (lf 679987)) (node (node (lf 24740957921293) (lf 11274616867) (lf 24740957921293) (lf 24740957921293)) (lf 1499305) (lf 1843419) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 15033876576) (lf 1253401) (lf 1253401)) (lf 35738356260913) (lf 1603336999258325028) (lf 3375401)) (node (node (lf 6641602578041397330052) (lf 15772450916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120437257) (lf 132507057823949) (lf 3375457))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 123709085556937) (lf 2023607)) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 53332690034775) (lf 17249050865)) (node (node (lf 50029859676187) (lf 15772155968) (lf 50029859676187) (lf 50029859676187)) (lf 581699) (lf 131407277777095) (lf 3375413)) (node (node (lf 8486322021408760414342) (lf 139654083887216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1044945627757707400) (lf 69826438291535) (lf 3457383))) (node (node (node (lf 11208302727) (lf 12215091228) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 1761491) (lf 8523833403)) (node (node (lf 10182728842672787832836) (lf 105564391079976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 68723570810909) (lf 105785658228184424664121374) (lf 3416479)) (node (node (lf 10551960982613777399830) (lf 16107044931) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15369576645) (lf 15638257865) (lf 3522881)) (node (lf 385069) (lf 7315497029) (lf 8855513644349823500462) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 11274616862) (lf 40133852274697) (lf 40133852274697)) (lf 1387141674136010772) (lf 118211661586583) (lf 17249050813)) (node (node (lf 17044108140551) (lf 13087703092) (lf 17044108140551) (lf 17044108140551)) (lf 35738356146207) (lf 193520556818512) (lf 3424537)) (node (node (lf 1859747) (lf 125358687682646) (lf 1859747) (lf 1859747)) (lf 98531217785703672605851654) (lf 1007723) (lf 3162443)) (node (lf 7315267629) (lf 5302181903) (lf 132507057856689) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 62128917192781) (lf 2023635)) (node (node (lf 918820095555379332) (lf 1490979) (lf 918820095555379332) (lf 918820095555379332)) (lf 1482905) (lf 1794205) (lf 9445881518900173848766)) (node (node (lf 153933305790484) (lf 1925302) (lf 153933305790484) (lf 153933305790484)) (lf 1441187619047702576) (lf 1062977070778040516) (lf 3506473)) (node (node (lf 56628003282983) (lf 15435915366) (lf 56628003282983) (lf 56628003282983)) (lf 1477220814650114056) (lf 139104127590605) (lf 3490145))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 123709085556881) (lf 16577781975)) (node (node (lf 12013707411) (lf 15436374118) (lf 12013707411) (lf 12013707411)) (lf 68723839311931) (lf 69825498701911) (lf 17248952513)) (node (node (lf 119859250954395) (lf 13422362691) (lf 119859250954395) (lf 119859250954395)) (lf 1630403) (lf 9076870068535266394310) (lf 3506485)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3309933))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 12550840499) (lf 14430134419) (lf 17114816731)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (lf 139100906021021) (lf 140202833862871) (lf 3547567)) (node (node (lf 123708011454621) (lf 17046683715) (lf 123708011454621) (lf 123708011454621)) (lf 13758931077) (lf 132506789388457) (lf 3293509)) (node (lf 1532077) (lf 1712333) (lf 62129856946257) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 548894) (lf 110510650499207) (lf 110510650499207)) (lf 12685058213) (lf 1108007568553951382) (lf 69827243663423)) (node (node (lf 47830836371463) (lf 125356405981236) (lf 47830836371463) (lf 47830836371463)) (lf 69823216607263) (lf 15101321377) (lf 3277083)) (node (node (lf 55528357437477) (lf 131955757547606) (lf 55528357437477) (lf 55528357437477)) (lf 127008023060679) (lf 2056427) (lf 3342667)) (node (lf 7315234829) (lf 14027448519) (lf 141303419117745) (lf 3506559)))) (node (node (node (node (lf 1409359877) (lf 10200793112) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 62127843385361) (lf 2056371)) (node (node (lf 1187857) (lf 1597475) (lf 1187857) (lf 1187857)) (lf 864791196094234776) (lf 16980385997) (lf 141304359002337)) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (lf 12953575585) (lf 1062977070777794724) (lf 3244331)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 128106595147973) (lf 9298240007368015970476) (lf 3391845))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 91882494649641645491191824) (lf 132506252353681) (lf 2023657)) (node (node (lf 1220629) (lf 16107044899) (lf 1220629) (lf 1220629)) (lf 35738221977645) (lf 69825498701855) (lf 3187075)) (node (node (lf 10805813389) (lf 15033172035) (lf 10805813389) (lf 10805813389)) (lf 55530505183301) (lf 9076870068535266164902) (lf 3277119)) (node (lf 1333091880732508168) (lf 1695939) (lf 140203907735759) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 12550824083) (lf 14094467220) (lf 2072701)) (node (node (lf 12147957909) (lf 11275165736) (lf 12147957909) (lf 12147957909)) (lf 139100905906333) (lf 9371954918371161194702) (lf 3293453)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 47834058006599) (lf 16175145161) (lf 3293511)) (node (lf 1925295) (lf 1941709) (lf 1657386792662171728) (lf 3375485))) (node (node (node (lf 110510650499205) (lf 15033171998) (lf 110510650499205) (lf 110510650499205)) (lf 12282388647) (lf 6376087635) (lf 1720444884831944766)) (node (node (lf 118207768879239) (lf 131953475846196) (lf 118207768879239) (lf 118207768879239)) (lf 140200686117047) (lf 1859683) (lf 3522845)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 127007486173319) (lf 62129722662957) (lf 3408215)) (node (lf 11879686285) (lf 16040714439) (lf 9445818464107209818288) (lf 9663963152))))) (node (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 6198790635083801870468) (lf 16107044894) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 9076653868811560468630) (lf 2056411) (lf 141304358887647)) (node (node (lf 963853893275631750) (lf 1597622) (lf 963853893275631750) (lf 963853893275631750)) (lf 1144019871287689398) (lf 59930162274341) (lf 3227943)) (node (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 110016382146554406048989228) (lf 3359067))) (node (node (node (lf 2483200005) (lf 12215058456) (lf 2483200005) (lf 2483200005)) (lf 26941189333009) (lf 114912858284177) (lf 2089207)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 2072733) (lf 141304358904033)) (node (node (lf 720660063086346376) (lf 125357211287616) (lf 720660063086346376) (lf 720660063086346376)) (lf 17248559265) (lf 1612345298024710182) (lf 3178801)) (node (node (lf 6715398561535624495238) (lf 17046683755) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1044949476249747652) (lf 62129856897071) (lf 3359079))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 132504104607889) (lf 1728595) (lf 8389615707)) (node (node (lf 29139004497941) (lf 17046986878) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311901) (lf 52232641437727) (lf 3293443)) (node (node (lf 34636696870935) (lf 15436636262) (lf 34636696870935) (lf 34636696870935)) (lf 13758963909) (lf 128108608659625) (lf 3440961)) (node (lf 11342749833) (lf 5436448837) (lf 131407143362735) (lf 3457393))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 1237015) (lf 12215287860) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 1843297) (lf 3277079)) (node (node (lf 1351843) (lf 138551887888456) (lf 1351843) (lf 1351843)) (lf 56630687948871) (lf 893035) (lf 3457353)) (node (lf 3288703013) (lf 7449747535) (lf 141303419363565) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 62128917192783) (lf 1666398938913718322)) (node (node (lf 42333143932933) (lf 11275624488) (lf 42333143932933) (lf 42333143932933)) (lf 1499289) (lf 16980386011) (lf 9445881521099734106302)) (node (node (lf 13745439023113) (lf 15302312036) (lf 13745439023113) (lf 13745439023113)) (lf 1441187619047702576) (lf 1603340847750348836) (lf 3408169)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1477224663142154308) (lf 132507057823917) (lf 3408225))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 26941055115281) (lf 132505178579145) (lf 17114783975)) (node (node (lf 1812127763) (lf 15301640227) (lf 1812127763) (lf 1812127763)) (lf 1548349) (lf 69825498701915) (lf 17249050849)) (node (node (lf 50029725442067) (lf 131954281152576) (lf 50029725442067) (lf 50029725442067)) (lf 680003) (lf 128108608413863) (lf 3391797)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 1044949476249747592) (lf 69826438291503) (lf 3506535))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 1794259) (lf 17114833147)) (node (node (lf 10182836931262867980292) (lf 11274838056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472891) (lf 123710025195735) (lf 3449251)) (node (node (lf 88521223381137) (lf 16107724912) (lf 88521223381137) (lf 88521223381137)) (lf 13490495621) (lf 15638257833) (lf 3547567)) (node (lf 10994736881380318609442) (lf 5167947789) (lf 9372026984762365821102) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 12080021534) (lf 40134926016521) (lf 40134926016521)) (lf 12685058227) (lf 122609976533143) (lf 16980484285)) (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956079) (lf 193520556818512) (lf 3473689)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 118211393167559) (lf 1941739) (lf 3195211)) (node (lf 4094009381) (lf 7449862223) (lf 141303419347153) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 53331750395921) (lf 2023603)) (node (node (lf 918828892453707908) (lf 1491107) (lf 918828892453707908) (lf 918828892453707908)) (lf 1581225) (lf 1843405) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 16107618416) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 175926223028272) (lf 1062977070778040484) (lf 3522857)) (node (node (lf 56627600613383) (lf 15772467302) (lf 56627600613383) (lf 56627600613383)) (lf 1477224663142154248) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 132506252353737) (lf 16577781943)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 53332690001951) (lf 17248821441)) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 9076870068535266394278) (lf 3522869)) (node (lf 10920688686960707141640) (lf 1695949) (lf 140203907735783) (lf 3342701))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 12148170899) (lf 14698569875) (lf 17114816699)) (node (node (lf 86321931657349) (lf 123156577386536) (lf 86321931657349) (lf 86321931657349)) (lf 139101174472877) (lf 140202833862863) (lf 3383707)) (node (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (lf 15369543813) (lf 15638241481) (lf 3342661)) (node (lf 1925293) (lf 15906513101) (lf 62129856946225) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 1597470) (lf 110511187370119) (lf 110511187370119)) (lf 12148056213) (lf 1108003719927611542) (lf 69826438225983)) (node (node (lf 10256524826167014998022) (lf 126455917625396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11732417495893935505438) (lf 17248821457) (lf 3293467)) (node (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 118210990497927) (lf 1941613) (lf 3359055)) (node (lf 90673421238059478307602444) (lf 14966989007) (lf 9445818464107210014928) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 62128917192721) (lf 1859795)) (node (node (lf 26939175837705) (lf 1335363) (lf 26939175837705) (lf 26939175837705)) (lf 4228358203) (lf 15101173917) (lf 141304359002305)) (node (node (lf 10805780631) (lf 13087801408) (lf 10805780631) (lf 10805780631)) (lf 12953559201) (lf 1892455) (lf 3260715)) (node (node (lf 127005875314855) (lf 16107044971) (lf 127005875314855) (lf 127005875314855)) (lf 110514274869385) (lf 9298226494919463764140) (lf 3424613))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (lf 132504104607919) (lf 8855446076609906966728) (lf 2105577)) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (lf 35738221977629) (lf 69825364451415) (lf 3195139)) (node (node (lf 12684894365) (lf 15033983072) (lf 12684894365) (lf 12684894365)) (lf 55530236715013) (lf 9076870067985174806694) (lf 3309887)) (node (lf 1333091880732491784) (lf 1794255) (lf 140203907735727) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 10469859356) (lf 22541666164743) (lf 22541666164743)) (lf 6863008549520194945170) (lf 1761367) (lf 208915598884972)) (node (node (lf 10537312389) (lf 15771959336) (lf 10537312389) (lf 10537312389)) (lf 7084401006900703232156) (lf 1008928926708973774) (lf 3326221)) (node (node (lf 303139) (lf 126457259802696) (lf 303139) (lf 303139)) (lf 56630151028807) (lf 16175145129) (lf 3342663)) (node (lf 1532067) (lf 1679501) (lf 1657386792662171696) (lf 3391869))) (node (node (node (lf 110511187370117) (lf 15301640222) (lf 110511187370117) (lf 110511187370117)) (lf 12282388631) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 140200686117039) (lf 6913040483) (lf 3359007)) (node (node (lf 55528894275589) (lf 15033262176) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 68727060930637) (lf 3424599)) (node (lf 15906250925) (lf 13893165199) (lf 9445818464106941382832) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e424d8c36108c5 0x26d637689b38fae 0x191433e49b789d6 0xbec17f81e29373) (w 0x26ee302867c85f7 0x26f603b807f002d 0x1f0c3cec7e10f39 0x1b5c3bd8468937f)) (q (w 0x270e08c89c18dd2 0x12dc23449c5896e 0x18c426d8470938f 0x272e3f6877a9393) (w 0x1f843ef49cd8ec2 0x197c4e8c78f139f 0x160c4eac4eb13a7 0x17c032800293af))) (q (q (w 0x185c310853693b3 0x27762d1867a93b7 0x277e30a861b0d19 0x278623289cb0dd1) (w 0x11d24f1c60d08c9 0x18d41c149e58c62 0x1faa4f3c47308ea 0x27ae3ee89e98fda)) (q (w 0x191426486630cfa 0x11cc30a847893db 0x11e6269836f08e7 0x38c4f7c34f08b9) (w 0x27ce4e787c293e3 0x99a4fac5dd0cbe 0x27e615f89f7818e 0x3bc4e349fb8c1a)))) (q (q (q (w 0x1ac43578924938f 0x261435b893093fb 0x13fc29149ff93fa 0x1be63f086f89403) (w 0x1f843a24a038f1e 0x1a9434c8930940b 0x26bc3588932940f 0x1fb43c64a09940e)) (q (w 0x13bc506c7eb1417 0x1b5c3e7860e941f 0x284634c86408f9f 0x1e02509c7d70e61) (w 0x143250ac7ad0f92 0x155c41a4a178c12 0x156c28a4a19905e 0x282e505877a9437))) (q (q (w 0x1e5250ec6d70e59 0x28863a58a1f8f2e 0x289618a8a2389de 0x13b2513ca050e5d) (w 0xdd423b4a29943e 0x28b630286789457 0x193c3384a2f88c6 0x28ce3f687429463)) (q (w 0x3da51ac7ed0fb9 0x19e417c40f78dca 0x25e2372c607049e 0x232251bc6270c56) (w 0x1fb43e04a3981ba 0x1bea51ec7a71477 0xd3447a4a3f8da6 0x290e3c684ee9483))))) (q (q (q (q (w 0xed4390878b0ee5 0x35400b4a45839e 0xfb41f88a2e948f 0x73c365872287db) (w 0x1c8e4dd846287e3 0xc5a517c60b0a19 0x12941e14a4985ce 0x288418b4a4b892a)) (q (w 0xf4c1d74a4d89de 0x1f8439743d3875a 0x29463cb8734949f 0x1faa529c30103c5) (w 0x295618b8a339466 0x1e9a52bca270631 0x296e3cd8a598fda 0x73a52ec64b0cf9))) (q (q (w 0x28ec3f547218e42 0x19ea52fc5e11477 0xf641e14a619476 0x1e9c2914a638906) (w 0x28cc4ee4a658dae 0x29a64dd846494cf 0x29ae07e80fb002d 0x21de4358877002d)) (q (w 0x2562536c2050bf1 0x97a537c37b06e2 0xa5c14881a703b6 0xa144844a7182d2) (w 0x1f8a539c44d13ce 0x198c1338a139426 0x1f8a53ac0c7059a 0x284c3314a778fae)))) (q (q (q (w 0x190c53dc26d14f3 0x9f4469862502f2 0x29f61668909051a 0x23bc523c0e3148d) (w 0x11744ae80bd14fa 0xf741ec89670a2a 0x215424183c30946 0x5a44b1844d1496)) (q (w 0x8dc52b826c94fb 0x29f45394a7f82f2 0x15c31483350702 0x242a539c5310a5e) (w 0x19143314a7d833e 0x2a0e4bc89771503 0x2a0a542c6a10d5a 0x29fc49186a50d62))) (q (q (w 0x1b3c3f18a8512ea 0x23540bc826d0e62 0x1ac44914a7d94fa 0x2a0e16682bf12ee) (w 0x117422783dd0785 0x704102818d006e 0x25b41a685150a32 0x23c40638a8314fa)) (q (w 0x18a4320897302d2 0xec4017827894fb 0xd1c25183d505c6 0x113c22883c3002e) (w 0x121c3124a838c46 0x5c1e18257150b 0x2a0c22e834f068e 0x7440ed8a83948e)))))) (q (q (q (q (q (w 0xa441498289034e 0x25cc0b4813714fa 0x292c42b4a878c52 0xf541d84a89950e) (w 0xf0c4de8a8b868e 0x1ae24dec44f08a2 0x121c34b859f0bf6 0xe6c1e184830926)) (q (w 0x26f422e8347069a 0x34400b49bd866a 0xcd44de8a8d81b6 0xd5424384a8937b) (w 0x18941aac45d1496 0x11d2547ca6b04be 0x3ec5474a91889a 0x298c22e4a8f823a))) (q (q (w 0x17ea546ca8d14c7 0x2a3423a4a938b3e 0xd545354a95889a 0x209a1aac44d023a) (w 0x239a535c8250512 0x29ac54bc28f052a 0x2a540ed8a8e94d7 0x5a41478915034e)) (q (w 0x163441a4a8f889a 0x88c20481790bf6 0x1cc418c84ed04da 0x1b3436787450f1e) (w 0x1ae41e187df0fc6 0x122c3218663017a 0x18942558a630d06 0xb04142827d13ce)))) (q (q (q (w 0x2a3c41d883f104e 0xc2c0d784e7089a 0x1892547ca6b04c2 0x3ec12f8a998cd2) (w 0x76c0ee844d152a 0x298c4f34a9b834e 0x15e428b8834953b 0x67c4134a9f8aee)) (q (w 0x28143ef4aa19046 0x1c3a551c313140b 0x6e4552c72f0fc2 0x2a9e0bc823704ca) (w 0x2aa638887d70e8d 0xdc44de4aab8632 0x14cc297805702d2 0x2ab61a68518937b))) (q (q (w 0x2abe0b78179106a 0x1892558c44f0785 0x29e441f4ab38cb2 0x117405e84a304da) (w 0x76c5258a82956b 0x992541c1a703a2 0x20f253cc2cd14f2 0x2ab43508835154e)) (q (w 0x2a2c322802f1082 0x128c41f8aaf14f2 0x1a5c4204a79857e 0x1dec23184ab096a) (w 0x181c33187dd0dae 0xafc251883f14f2 0xa3414088291046 0x64c41288270516))))) (q (q (q (q (w 0xa245414ab78c82 0x2a0e0b482910526 0x183455a861b156d 0xd1c0c98a790c0e) (w 0x2abc1458829057e 0x1904413828d1046 0x190c55a4a79904a 0x29e400b84510c4a)) (q (w 0x20a441182bf155e 0x209c145828d04fa 0x5a41ad8335068e 0x209a53cc82500ae) (w 0x121c557c62504fa 0x2a0c53c83c3089e 0xdc44188a4b1036 0x15c314833506ea))) (q (q (w 0x20ec29885330a5e 0x2ad63c684ea94f3 0x118c55bc77b0dae 0x210455dc4b51573) (w 0x111c41382810d2e 0x9b2557c35b155e 0x2af6366816f0e5e 0x187430d8a990c81)) (q (w 0x2b0625b881c957f 0xfec5578abf0951 0xcd422f8381077e 0x2abe09b805709ce) (w 0x29c405c80b51539 0x1894538c27d053a 0x2a841e181af090e 0x2abc418837b089a)))) (q (q (q (w 0x14c42998057066a 0x14bc3148a791076 0x29c62268a70953b 0xa2c41484a3151d) (w 0x2a3e1db8641104e 0x2abe35281db0cb5 0xedc1c08a8f1541 0x14cc02b8335153a)) (q (w 0x14bc3148a790a62 0xa7455781a6951f 0x5bc54f4a9d82d2 0x106411b81b90bc6) (w 0x2afe25a84ea955f 0x2abc41e86a11082 0x1b34387878f0f86 0x208c16086630fbe))) (q (q (w 0x209c145828d1052 0xdec2538831107e 0x64c19a86431496 0x29e4417883b0a62) (w 0x209429786290c82 0x198a557ca8f1036 0x118c3bd86d70fba 0x1a5c42084b50c8a)) (q (w 0x1134418838107f6 0xa0413e8625088e 0xcd418582c1053a 0x209441f805706b6) (w 0x175c0b781b89587 0x1fd432f8679153e 0x1f8436987df0e2a 0x12d4274878f0f2a))))))) (q (q (q (q (q (q (w 0x2a7e322837b1062 0x2a7a562c3351495 0x210441f883d0832 0xa7435286b10d6a) (w 0x190441785310326 0x206c562852f0c52 0x6bc41d8a79151e 0x2b1e19d838e953f)) (q (w 0xa2c41484a71585 0x14c429981af153e 0x2a3c40d8aaf0c52 0x1dfa53ccaa114f2) (w 0x118c3f8877f8fae 0x2a7e1308a6a951f 0xbc418b4a7994f2 0x2abe3eb87649543))) (q (q (w 0x2b261cb8ac38f22 0x193c3464acb89de 0x2b3e3ea86c0959b 0x1672568c0030e3a) (w 0x2b4e28a8519040a 0x1c4216dc2db03c5 0x2b5e3e28ad58fae 0x1dc216dc2d305b5)) (q (w 0x274c2744acf959e 0x1b343ef866293a7 0x2b6e4e8866295b3 0xd5c5694add89e2) (w 0x2b3e56783b495bf 0x118a570c6030a15 0x165428a4ae3896a 0xb5416e81e28b2b)))) (q (q (q (w 0x2b960bc850c85ab 0x13bc573ca0d0cf9 0x1b22574c2f1097a 0x95c05d46c98d96) (w 0x2bae3c784ea8d97 0xec23c1c7970f05 0x5e40dc4aed80fa 0x1946328862495df)) (q (w 0xc4a578c9d109e1 0x245a579c4eb1442 0x198a57ac90f0af2 0x289c1894af79546) (w 0x13c257dc26715f3 0x2b6c2754afd8832 0x221c4e3897495b7 0x17fc0ff85f695ff))) (q (q (w 0x2c0655b89c683ff 0x14bc581c6290c81 0x17dc0ff859e960b 0x85c0e181a683ff) (w 0x2c2632b81e2960f 0xc64585ca050cc1 0x271c4384b0d8582 0x1b5c588c77b161f)) (q (w 0x1c41cb87611627 0x2c5e1ad8b158832 0x271258cc5810cc1 0x2c6e43989c581de) (w 0x1c44e24b1d80e2 0x2c86464886f163f 0x1c543b4c7970ed1 0x10640de83971647))))) (q (q (q (q (w 0x1b543794b25846e 0x2c32593c11b0de7 0x462594c2370af2 0x107c2774b2b81ce) (w 0x1b0c3608002965b 0x1b0e375811a8d83 0x167a597c9b70235 0x2cc62fc85ff07ae)) (q (w 0x462599c0711649 0x114c5594b3580d6 0x2cde03883949567 0x17ea59cc3f10f7d) (w 0x45259dc4090aee 0xf3432f4b3d81ce 0x13c44d98710967f 0x1c5e36a87169367))) (q (q (w 0xe462788ac30721 0xe5a0cec19d03c5 0x2d0e0388b418832 0x73a5a2c6d50e6d) (w 0x2b0c2784ad195a2 0x1c420c8390968f 0xe4649088cd125e 0x106c4d9c9b3036d)) (q (w 0x1c45928815046a 0x1ac20f89b29693 0x2d244b2880b046e 0x26ce20c838e9017) (w 0x197a38ec71d039d 0x180c2844b498c0a 0x1dc63b883b49697 0xb4616c82d103c5)))) (q (q (q (w 0x1f1a16cca050ccd 0x2d363c987c78f92 0x1a5a5a7c4f10bc6 0x2d1c5a04b518956) (w 0x2b0c1c74b538832 0x264434c899296ab 0x1a6435089aa96af 0x26bc35689ac96b3)) (q (w 0x1f843754b5b96b2 0x8dc5774b5d8e5e 0x1dac38b81ba96bf 0x233449780711682) (w 0x1e743874b619242 0x178c36a87cc96c7 0xbc04446d58e9a 0x2d963e487668113))) (q (q (w 0x2da608d8b678dde 0x232a5b5cac309dd 0xc5a5b6c9031666 0x1b44004b6f8e8e) (w 0x2da45a04b7180e2 0x165c28b4b6980e2 0x2dd6303867c96e7 0x1aee35e86bb0005)) (q (w 0x1c4a35ec7450631 0x2de63778b778f92 0x5bc0bc85191321 0x2df6073846896f7) (w 0x2c22580c4b71601 0x190c5a84b098aea 0x1e5433184eb16a3 0x1d2c36686d30fbe)))))) (q (q (q (q (q (w 0x2baa5bfc3190e8a 0x1bb2575c6cd0956 0x2e063a386ed8fae 0x2f408a4b83822a) (w 0x2e1e327868e970b 0x222a583c169160d 0x19e25c4c979138e 0xa2c4854b8b8c0e)) (q (w 0x21c25c7c923171b 0xbac59c4b9181de 0x19e433e82150b62 0x2e4e4e288869673) (w 0x8dc18b82f110f1 0x9a25cac37111a6 0x46a5cbc11b16ba 0x2dac5a04b9980ce))) (q (q (w 0x2c4c3c64b6b8832 0x21ea5cdc41909de 0xf0a5cec4bd096a 0x124c5cfc25f03c2) (w 0x117454c83d90172 0x124c5cf86249743 0x2e8405886690946 0xcd41bd844d08ea)) (q (w 0x19a629881690c52 0x2e72543ca8710ad 0x2562334c4ab0cd2 0x23545998a6f1512) (w 0xcd4491897312ea 0x14bc02b819306b6 0x11344f34a898a62 0xa14544837506f6)))) (q (q (q (w 0x2e760cf8057066a 0x25d446a8b3312b1 0x2e743344b9f9246 0x1ab435884ab096a) (w 0x1dec4e3886c8cd3 0x1d0c5ca4ba18dae 0x25940388b92972b 0x271c43c4b9391c2)) (q (w 0x2e545d1c6d70ef6 0x21225cac35b1666 0x2b8c4fd8ba5894e 0x1b5c366877b0e5e) (w 0x1064277878d0f1e 0xd6c5ca88c911a6 0x2e5619a845f0702 0x2334490807116d5))) (q (q (w 0x2dae1ad8b93172a 0x2e745cf846b1531 0x15c0c9835b16d6 0x19a435686b10a62) (w 0x9f40cf8a79160a 0x111c55d4b6b8c52 0x2a625cac35b1532 0x2e545444a999562)) (q (w 0x67c13e8b6b06ea 0x1ab435885310c52 0x13ba558ca79160a 0x1d143c783190bb2) (w 0x27ec33c872f0d9a 0x1dec3f58ae30c0a 0xd1c1d84b6b857e 0x13bc12684091532))))) (q (q (q (q (w 0x1b5c396878d04ce 0x245c15f80c716d6 0xcd4481884d11ce 0x24545258a8706b6) (w 0x18a419a837506e2 0x1ab4298852f00ae 0x23ba543c6b10cd2 0xbc44384b6b8832)) (q (w 0x1b4c3a58313172b 0xafc20c84ef0f2a 0x21344738909122e 0x1ac448186ad0cd2) (w 0x19a60e28a87094e 0xa72543c4a71099 0x2c143588ab10cd2 0x2e6c48b466994f2))) (q (q (w 0x2ac61ad890b1212 0x246a5cdc41912e9 0x2c143348b9d8d32 0x9f42518a98974f) (w 0x2394599896906e2 0x2d6c4d48ba7033e 0xd6c19a86691412 0x29e429881930c52)) (q (w 0x19a658286990cba 0x18a419a83711505 0x2a0e298852f00ae 0x11741ec84930785) (w 0x2a6619a8381089a 0x2e7c4848b17122d 0x64c144835b035e 0x1ac45418a9906f6)))) (q (q (q (w 0x5a402b8a470d5a 0x29e45828669066a 0x2c5e14481a69533 0x5a40d78a9903ba) (w 0x2db254cc66900ae 0x238454188d30512 0xa4c0c9835b11be 0x1ac435686691532)) (q (w 0x232a334ca79160a 0x2db61498a998512 0xe444438b3310f1 0x2a2422e833b1602) (w 0x186c32d86950d42 0x14cc0c9862906b6 0xfec1df866914f2 0xe4602b83350702))) (q (q (w 0x1902544c3570a31 0x2a242cf85fb0d72 0x189434b8451002e 0xa4413782750722) (w 0x14c4299852f0c52 0x19a41498169148e 0x76c0e88b6d09ce 0xfd41db82170432)) (q (w 0x2a0c19a838107f6 0xb8a13ac05703ba 0x9d41bd8a4b0522 0x76c0e88669066a) (w 0x95c082427583ba 0xf641e184870c4a 0x1134531845d08ea 0x291c298862906f6)))))))) (q (q (q (q (q (q (q (w 0x68c19a816900ae 0x2a24549439183ba 0x95c34b80170d72 0x1ae2549c61d04e2) (w 0x167c30d85fb0d2e 0x2cce01d818b08ba 0x202c055813d014d 0x117428985fb16c2)) (q (w 0x2ccc00b818f08a2 0x2a4c13c816f0112 0x18a41ad84a90c82 0x14c4299852f0326) (w 0xa4c0b48a4714f2 0x7445b684e70cd2 0x9d410b82190436 0xfec1fa83bf076e))) (q (q (w 0x2a0c19a83910702 0x226148805703ba 0x46209ecb810231 0x22458b427580e2) (w 0x22602b81690526 0x46a1c8c2371619 0x88c59d45138192 0x1f7418c84ef0cc2)) (q (w 0x6ea405c7430f1a 0x292c4274a9382f2 0x121c54e4b17925a 0x240c14b8a710c4a) (w 0x113402b8335122a 0x39c255847494e3 0x1bac3c7811509d6 0x31c33187df0d9a)))) (q (q (q (w 0x24541608a4b109a 0xcd4538844d1232 0x29c4322891894e3 0x14c4314837506f6) (w 0x29c6044866914f2 0x2b4c484833b1365 0x24541ad83b706e2 0x198254ec7610ba6)) (q (w 0x14544268577059a 0x2a741c0834d1496 0x14bc02b83350fba 0x292e48a86690a62) (w 0x2a76485835b1621 0x213456283711561 0x292c57a8661059a 0x174c54e86d70fba))) (q (q (w 0x29e433489190c8a 0x29c448584b5122a 0xb04589880a9497 0x292c48b86b51206) (w 0x2464322890b096a 0x14cc297835b14e2 0x2c3a525c66914f2 0x2a2538c90b06b6)) (q (w 0x12dc43840938126 0x1b5c3c684ef153b 0x10644858a710ef6 0x181c3314a71922e) (w 0x1f7c587c2671563 0x1e3c588c6cd0e5e 0xdc453889089627 0xb9c57d4a7186f6))))) (q (q (q (q (w 0x19543128697049a 0x1d141894b33889e 0x1cbc34b86cd05ce 0xb0453a82670c86) (w 0x29c4024b3b818e 0x28411184090116 0xc64278813b00b6 0x1d143c786fb0236)) (q (w 0x1f9c36686d30dd6 0x2bac397408b8fbe 0x31c16082671676 0x22c10d809a8143) (w 0x31c05086070cc6 0x2b14426408b8582 0x1a844818a710116 0x246448a891b0d4a))) (q (q (w 0x29e429980570c52 0x29ba045ca4b0cd2 0x99a04dc37b1736 0x13ba050c6f114a2) (w 0x292e23486d39416 0x26c20c8b0110f1 0x2d9c08c409b86b6 0x29be077887894a3)) (q (w 0x191453a860d1575 0x2bae145808a94e3 0xd6c4918b0110e5 0x2b62580caeb14f2) (w 0x46c31286eb0c86 0x1c413e80c7059a 0xdec2268921162e 0x2bac4668b0106ea)))) (q (q (q (w 0x29e42988629066a 0x24c2575c08b033e 0x19a45758b018516 0x27144444aeb8116) (w 0xd6c1b8896700e2 0x22c0cf88e314f2 0x2b8a58bc66912ee 0x1b343bd872f13f6)) (q (w 0x2cee37486eb0dae 0x1dec3d08a1715c5 0x1cb439986d70da2 0xd344c8817904da) (w 0x205c21d83b10676 0x2cec08d805b00d6 0x31c15f89ab16b6 0x1d1455e8aac942f))) (q (q (w 0x8dc53f83191322 0x219415f80c7142e 0x25dc58b8ac50702 0x14bc02b835b066a) (w 0x269453c8aeb0a62 0x19a4045819f11c6 0x2dec1a98990942f 0x1cbc389826d1526)) (q (w 0x1bbc1e186cd0da2 0x189408d84870dd6 0x219413e82bf018e 0x11344b38ac500e2) (w 0x238c50b837506f6 0x64c3148335134a 0x67c33485310a5e 0x1b4653c8aeb0116)))))) (q (q (q (q (q (w 0x1894255864315b5 0x1134142827d08ea 0xb0404585310c52 0x1b0a397caeb0da2) (w 0xec43ef805b0d9a 0x11741ea80bd0cc6 0x285e321861b068e 0xf0a55ec78f09dd)) (q (w 0xcd41c08a17090e 0x285e2ba82c100ae 0x9b40a581b510d9 0x45408d83130632) (w 0x1b3c37587450e62 0x2b6c3ef87e30d9a 0x1b4432182c10cc6 0x29e4045819f15d6))) (q (q (w 0x1b3e3218662836b 0x1cc643c807110d9 0x271c5c486a1173d 0x1cc6185873105e2) (w 0x17ec32d81d50b3d 0xc4a58bc5750d42 0x1bac3a281190e62 0x1f7c36b86cd0ef6)) (q (w 0xd6c07386cf0fba 0x2ec00b46cf8582 0x2c5c32d83570556 0x187430d85750d42) (w 0xd6c04d8afe8557 0x13c411182ab06e2 0x1dec3a2878f0632 0x1f743ef86d70d9a)))) (q (q (q (w 0x2f4367845d0cc6 0xefc1fa8371036a 0x186c3218a17076e 0x15c0c98169066a) (w 0x67c33485330a5e 0x1b441608a790116 0x1a5a04dc72f15d6 0xc2c27386b90502)) (q (w 0xbc425e89b8836b 0x9f431242ab90f6 0xaac57184470d9b 0xd6c3bd87eb1712) (w 0x2c7c4b442ab8a62 0x191444588e512f2 0x88c2fd85770cc2 0x1b5c3a187dd0632))) (q (q (w 0x14cc297835b0556 0xdc41fa82c1033e 0x1f843c78abe8557 0x26c15546cf8fbe) (w 0x22c53c837b0c52 0x139c334830b0d72 0x1c454942ab8da2 0x1a8404d81b48daf)) (q (w 0x19a429986290556 0x23920dac08b07f6 0x1892155c8d5096a 0x23ba398c45104b6) (w 0xd6c0da88f11642 0xdc41bd808914f2 0x1e044e3886e836b 0x23f45a187670f92))))) (q (q (q (q (w 0x23a447788c90d6a 0xd6c0da8aeb11e2 0xdc41bd808914f2 0x1d9e25b886e836b) (w 0x67c045c08b11cd 0x6d65828089036a 0x2f43bdcb270f31 0x12ac53187df89d6)) (q (w 0xa1446489e700e2 0xcd41c0844d051a 0x1cbc47388fb00ae 0x29e419a838114e6) (w 0x14bc0da86410112 0x22a397c62900ae 0x14bc31486410112 0x23f411b8b7e8117))) (q (q (w 0x279e25a89010d42 0x24042bb86450cc9 0x23f421d86a10bf6 0x88c11a82371006) (w 0x1e5c3a587e70632 0xb1c4f384eb0f2a 0x23244748ac51096 0x22429988f111f6)) (q (w 0xa341ba81b50c82 0x1cbc04582810516 0x2c3a332c52f0c52 0x27624f3c7e70e6a) (w 0x269c4628955159e 0xd1c1e18b330556 0x102425584b30762 0x16c075847f0796)))) (q (q (q (w 0x4e409d84f109d6 0x1bec3ca811b022a 0x29c44f387970de2 0xcd41ad80c714fa) (w 0xdd404485330a62 0xb0453c808b051a 0x1cbc0da864115d6 0x11fe332852f0c52)) (q (w 0x1a845bf823710c5 0x18942238abb10ce 0x11fc04d884910ae 0x14cc298835b158a) (w 0xa0413e828d06ea 0x190457582c10116 0x14bc314872f036a 0x8dc4d0409b8cca))) (q (q (w 0x2aec4d486a116fe 0x25cc46f8625088e 0x2bac160809b0aea 0x14cc298835b0cca) (w 0x9f414683750c82 0x18a4397808b0502 0x1b4447f408b8a5e 0x19a404486410116)) (q (w 0x2a5c044c52f0c52 0x26e0378b248117 0x1c320dac28f0111 0xa6c54d447f8fda) (w 0x18a40b4837b0c82 0x14c42978057066a 0x6d404582610112 0x19a614d80888ccb))))))) (q (q (q (q (q (q (w 0x21c415f82f11449 0x2014055814f109a 0x2c9420c805b00de 0x242c11b84b51212) (w 0xffc1fa835b122e 0x1b4435685fe8da3 0x19a40d388cb042e 0x14cc29781690326)) (q (w 0xfd40da808b0112 0x15c19a86650702 0x19043588902842f 0x6d42978629042e) (w 0x19040da8b9c842f 0x85e2978629042e 0x7440ee82191379 0xa6c14c8b07034e))) (q (q (w 0x18a40b482170c82 0x224273852f00ae 0x85e0da8919036a 0x2b6a332caf904c9) (w 0x15e432f4669859a 0x6d60da88708da3 0x1bee19a837b1529 0x202a397c28f10e1)) (q (w 0xb04178867d13d2 0x139c14c86b91206 0x14bc25e86450cba 0x6d410b80890a66) (w 0x16041658660836b 0x22414781b48f2b 0x202e147891a836b 0x1a5a0dac1b50112)))) (q (q (q (w 0x76c32b81a70602 0x8ec18a430182d2 0x285e11a831893b3 0x240a531c2cd109d) (w 0x1a940448a71851e 0x53c2544a73836a 0x2c94402805b0156 0x24241db83f50136)) (q (w 0x1a5c4de86550702 0x232c0e8821b0432 0x2c1c48b8915034e 0x5a40c9828f0536) (w 0x15c19a835b0c52 0x197404484e70a66 0x6d435286a1042e 0x7744de409b94e6))) (q (q (w 0xa6c58381a703a2 0x139c3148169051e 0xe040da868b0d4a 0x15c19a809b07f6) (w 0x1f243f2409b8112 0x2d7c30387130cc2 0x1a2e2bc82c1154e 0x1a5a4dec419110d)) (q (w 0x86437d8a8d06aa 0xa3c14d81a703ba 0xcd43148169089a 0x1974273853300ae) (w 0x26c1bd8089042e 0xb92044c08b036a 0x177a045c2e103aa 0x190204dc6791476))))) (q (q (q (q (w 0x22629786290112 0x6f20dac7470631 0xb044b480711556 0x24cc4d788e5046e) (w 0x63210bc193135a 0x145428c802f0b32 0xb8621683490762 0x85c170834d15a5)) (q (w 0x64c472868b1326 0x26a4298852f02d2 0x24cc13086b3135a 0x261c35789af0d6e) (w 0x246a10bcb050112 0x145a10bc217033e 0x2102170c51907b6 0x85e10b82e59016))) (q (q (w 0xb1c1aac49b10cd 0x1c443eb87470632 0x2a0c4b48071037a 0x1abc4d789a90326) (w 0x239411b82951082 0x26b410b89010526 0x261c35b89330d66 0x6e210bcb050112)) (q (w 0xa3c48646fb8e2e 0x85c35180890e23 0x1bbc08c4a73960a 0x6f4389c7130f92) (w 0x249411b807114f3 0x256c35089830d4a 0x64c539883306e2 0x2c1410b86a30112)))) (q (q (q (w 0x2a0e077887c94fb 0x20cc1bd896b14fa 0x2c1410b86a314e6 0xd241c04a7d8112) (w 0xf0c2cc89e50a2a 0x1a5c0f1861b0caa 0xcd431481690602 0x14cc298852f00ae)) (q (w 0x2c1410b86a31302 0x68c53e81af0112 0x20cc541896a80af 0x2c1410b86a314e6) (w 0x11ac36643018112 0x18a402b86830602 0x1a2c4bd80e70a62 0x249434c898511e6))) (q (q (w 0x64c35089830d4a 0x22458282170d46 0x216202bc2890502 0x2244c080c7158a) (w 0x11ae5c183188603 0x1a644c282c10602 0x24943508983046e 0x1a8c53988330d4a)) (q (w 0x29f40448b05042e 0xa24479405780ae 0x2c1410b86a300ae 0x85c351890d0112) (w 0x117202bc089160a 0xb1c18c4301889a 0x235c0cf890c8a5f 0x2c1410b86a300ae)))))) (q (q (q (q (q (w 0x1fb43cd40578112 0x1324178867c842f 0x14ce305850a8a63 0x1cdc3cf868384d2) (w 0x1fa43f1874f0fae 0x6f45bc811a8d17 0x1c40de46cd80e2 0x298653085de8e6f)) (q (w 0x41e009800f020d 0x119c539c6090a45 0x2a3620e839694fb 0x291254ac5a30cf1) (w 0x1faa54dc12b025a 0x297c33c4217842e 0x2a9e3eb87f094bf 0xc260e881d50611))) (q (q (w 0x18a42a185010a75 0x29de53b879e958b 0x134c2384acf8cc2 0x114c267847095d7) (w 0x2bfe22a847695f3 0x11da582c6390202 0x39c0894b0f889a 0x28d651a87a68227)) (q (w 0x148a58bc0ef10e5 0xff42e74a35946a 0x16b42d78a44963f 0x2c9e30485269643) (w 0x148a523c335148d 0x1f12599c5df147a 0x1eac2ef8b3b8fae 0x2db63e085e096c3)))) (q (q (q (w 0x177a5b0cb610a49 0x180c2914b7b937e 0x1e7e3eb879e96ff 0x2e0e4b1855d1341) (w 0x1faa5c4c7970f45 0x2a9c3d547eb943a 0x297e3228a5e943b 0x4e23d6c7c90f59)) (q (w 0x10a427d4aa78292 0x10a426984fa9737 0x11fe23f87a6973b 0x143a3d3c5790cc1) (w 0x1f243d04b9f959e 0x1d9659d87648f43 0x25923e4c58b0ce1 0x117259dc97506c2))) (q (q (w 0x168c52f4ba781ba 0x197c4f985e294bf 0x2eae30c868e9753 0xa5d6c44d174d) (w 0x18bc29b46c98d92 0x2ec63228ba8975f 0x27b25d9c4d508e5 0xc0c52949ed85e2)) (q (w 0x294e519867e8607 0xe5a5dac5a3062a 0x10742d185e10eca 0x2ee627f8524976f) (w 0x2ed25ddc4d513c9 0x168c2ef4bbd846e 0x8dc11a8814977f 0x1d363a7874c902b))))) (q (q (q (q (w 0x2f061b084ff0a4d 0x1bc25e1cb090d1d 0x340844b899712 0x287433f41098216) (w 0x1eae3eb87aa8217 0xb3e16b82cf03c5 0xc523ebc5010a69 0x24ba18ac57905b2)) (q (w 0x14c25e2c8070472 0xb1c4264bc78c8a 0x16fc5844bc99232 0xc5a5e5c6950d22) (w 0xbc452a4bcd8e9a 0x184434a4a55978e 0x80c0c746938d26 0x6b201ac167006a))) (q (q (w 0x5a40d441ad82d2 0x80e0b5825e8353 0x174212fc5750cb5 0x15c42e545d18ae2) (w 0xe1619a83848b97 0xe0a2e6c5710b99 0xce42814383866a 0xe0619a83808a07)) (q (w 0x69a1acc33306b1 0x5a40d541a782d2 0x173e2b885ce8357 0x16722cdc56f0b35) (w 0x15bc2cf459d8ade 0x63e0b3818e8b3f 0x6420c6c1670319 0x18ac320419182ce)))) (q (q (q (w 0x1a562b88b1e8cb7 0x161a2c4c5670b11 0x5840cc45878ace 0x66e0b0819a8333) (w 0xd0a129c16304a5 0xcac1a243438656 0xdae196836a868b 0x6021b6c32d06d9)) (q (w 0x15a42d9418182be 0xd0619583408b67 0x16c22dac5690b69 0x57c0c145b18ad2) (w 0xfb626283ec8307 0xa58fc5691641 0x1afc00146c78d8e 0xe36280028d7f))) (q (q (w 0x73a362c719039d 0x1c7c0e747198e36 0x7de39281f6839f 0xa92129c72b04a5) (w 0x1db41da42a58e72 0x1c7e3b783b48e37 0xed2392c7730769 0x1ddc1f943b58eea)) (q (w 0x12063c3848087e7 0x183a395c7d10c1d 0x1fb437f460f8fa6 0xa963f682a48dff) (w 0x12021f9c7ed07e5 0x1f840fb44818fda 0x1cae3f0872a83ef 0x1bf2378c7970de1))))))))) (q (q (q (q (q (q (q (q (w 0x1f6436246fd8e9e 0x1c6e3ec871a8d8b 0x1c6235fc7db0d7d 0x1f6c38f47198fb6) (w 0x1c063ea87008e3f 0x1d4a383c7d50e0d 0x1f543ad47398faa 0x94e3ea82528e9f)) (q (w 0x73a001c7bd0005 0x1e2c36e41cf8f7a 0x1bde3c586f68dbb 0x1d723a9c78b0ea9) (w 0x1e2c36347558f16 0x1c963c587248d8f 0x1b7a385c7410e15 0xef400b46df8e82))) (q (q (w 0xcde19b8016877b 0x5a199c333002d 0x252c00b4741913a 0xca619480168eb7) (w 0x5a19ac335002d 0xee400b43398672 0xf061e080168773 0x5a3aec8d1002d)) (q (w 0x24dc00b476d9286 0x1dce48f80168edf 0x5a3bac953002d 0x253c00b477792ae) (w 0x1e2e49d80168f0f 0x5a3cbc907002d 0x20b400b47bd928e 0x1f4e49f80168fa3)))) (q (q (q (w 0x5a3eac8ed002d 0x214c00b47d99012 0x5600a83c2802f 0xf0a3edc8a10785) (w 0x441e1400b8016 0xf0e45d87da8023 0x1d02281c16d0a05 0x22e43ad415d82ba)) (q (w 0xca644f83288e83 0x1d7219cc16d0671 0x22c43b6475b911e 0x1db6452876e8ebb) (w 0x1dd23b7c89b0ee5 0x231c3bb47739186 0x1dde45f87868eeb 0x1e5a3c3c8a90f15))) (q (q (w 0x22d43de478b912e 0x1ef641087d08f2f 0x1f523e8c8ad0fa5 0x1ffc3ec47d39126) (w 0x5e42380168fab 0x146a341c1790d05 0x117430f86670aee 0x1f6e0bc850e8fb3)) (q (w 0x1f860bc8a2f04c9 0x1fb615f82c110c9 0x1ffe128824f15a1 0x2026136826702ee) (w 0x10dc2a9834d0761 0x293c3ce87e0905b 0x214e3ce850a8fc3 0x2ca418c86030e8a))))) (q (q (q (q (w 0x99244ec1790af2 0x1f8c5a2879f0a66 0x5e42bc86610fd2 0x34406d875a9143) (w 0x7b41e68a449177 0x2346285850d0ace 0x23b6477836111ed 0x2b34348821f0609)) (q (w 0xd8c36049078c9e 0x247e23284690896 0x24de47e85a311ed 0x212a49dc2f11235) (w 0x178a49fc2c1058e 0x1ac20f81bf15ae 0x1e8428549438472 0x99430189478e66))) (q (q (w 0x252e2bc81791142 0x22724a7ca5704c9 0x252a44ec2370582 0x11da450c8a10c0e) (w 0x273c333494b81ce 0x255e16c831892a7 0x197a517c2370af2 0x1e744e7850b0c06)) (q (w 0x2c8620c839895af 0x2b42594cb470731 0x1a425a3c195032e 0x64c0dc4bcf8c9e) (w 0x2f4e2578a5c97a3 0x2f5620784150769 0x46a5ebc61b08ed 0x12c42754bd9818a)))) (q (q (q (w 0x1684255868c97b7 0x178433b84ee97bb 0x2f8611b831897bf 0x2f8e2b385690bbd) (w 0x2f960b0815f0371 0x2f7e3cc87cd17bd 0x3e607c80030dcd 0x13aa373ca0d09d5)) (q (w 0xbf44454be7895e 0x16c0df4be990e2 0xc3714beb82de 0x2fb61b983a88dc7) (w 0x13aa5f7c36f1391 0x2fce2388bf18956 0x148a5fac0bf0d8d 0x2fe627f8bf78b46))) (q (q (w 0x2c00880150edd 0x2c008877497f7 0x1a7c5e74bfd9352 0xbce179867c97ff) (w 0x30062b385690bb9 0x57c0b2850b115d 0x30164a581189807 0x197a603c5790a11)) (q (w 0x19243314c098ada 0x117215dc2bb1817 0x83c33d4c0d817a 0x1ecc2c44c0f841a) (w 0x1ece0f685670e36 0x1c9e11e86c50e4d 0x304631a837508e1 0x1d5a2c4c1ed0b11)))))) (q (q (q (q (q (w 0xcac01483410d92 0x305625388669827 0x2cda60bc69b1599 0x142a60cc32d0656) (w 0x94c38e4c1b8ad6 0x4043b942538542 0x159c60442a18206 0x307627f872a9813)) (q (w 0x307e0b0815f0375 0x302a610c1e90ccd 0x2d2c32f4c0b856a 0x33a5a5c583078e) (w 0x11c29340cf8dc6 0x83c1058bb88dc7 0xfa41f785229847 0x1b8e02286e2984b))) (q (q (w 0x1422613c3c70681 0x1c40dd4c2989fe 0x30b61e580909857 0x159c2c483f10f6d) (w 0x15b42b486788b13 0xbac326867c8f6f 0x30c627f86e2985f 0xe5a619c4fd0a15)) (q (w 0xf9c33c4c3580e2 0x306a61bc4b909de 0x7a43304c1b8ace 0xbac1894c398b0a) (w 0x30f620583969877 0xcca067c0ad019d 0xba41894c3f8076 0x2b8461c4c41856a)))) (q (q (q (w 0x443ae4c438b0a 0x3082622c00b002a 0x1940df4c2183da 0x11345154c4782f6) (w 0x46c5bc81be9893 0x312e3018c3696f3 0x2fea61fc167187d 0x91c4024bfb925a)) (q (w 0x1b7c3bc4247922e 0x10861e580910842 0x12a236fc64d0cf5 0x2b323bcc45d07b2) (w 0x5419a4c4d8b7a 0x1c943da8586989f 0x1ed63df85b08b0f 0x462628c74f0ee1))) (q (q (w 0x31562758c53936a 0x1c8261dc2b51875 0x14da62bc225045a 0x1e1a62cc5bb0346) (w 0x25cc00a800b0022 0x13bc561839898b7 0x31763a68c3a9587 0x317e3a189e90cf9)) (q (w 0x2caa17cc73d05f1 0x2aa40de4c6180e2 0x40c23b4c63862e 0x13c2632c63906ee) (w 0x317c1894ac99592 0x30be6178a4498bf 0x319e37687470625 0x19fa634cb810235))))) (q (q (q (q (w 0x294c18b4c6b93d2 0x1bbc5b2839894a7 0x2f0a636c1190836 0x1aa4121823f05f6) (w 0x90e19f8394847f 0x142a5e1ca770a11 0x11346084c6f83da 0x31c62d086789823)) (q (w 0x31ce2a58375075d 0x117463ac3d906b1 0x31e600380d518ef 0x19c2551caa31501) (w 0x31e408246538ca6 0x113423a847100aa 0x1b9c4dc4c7b8c56 0x31ee0868c7a98fb))) (q (q (w 0x31fe14480711211 0x19c25c4cb890235 0x32060f182db0b26 0x11d423880550209) (w 0x31ee1448c7a9907 0x2b6a642c33b0729 0x322625e8c878c8a 0x2b6a645c7df08b9)) (q (w 0x2c1ac4c8d9792 0x322c648c3d9191f 0x245425584d909b6 0x3846464c93889a) (w 0x11da646c91908ba 0xd641fd8005020a 0x323424183d909c6 0x12ac27389190c8a)))) (q (q (q (w 0x323648d844d18f2 0x1fdc1fd86f31809 0x190c245867d09c6 0x6b41104c058956) (w 0xd6464780050806 0x16442f685e50906 0x9bc139867108ba 0x189412a83071902)) (q (w 0x196c2a48503180a 0x246c49d8c8d0d5a 0x139c08688711926 0x225c48a89030c56) (w 0x324422e426f889a 0xc1e008878a84e7 0x6bc63d828904dd 0x186429b426f98fe))) (q (q (w 0x152435085b70d1a 0x1a3430c85348b23 0x15242c885b70112 0xb1c57b45918d42) (w 0x2bde58583128bdb 0x301625c84af0e49 0x320625c84af0ee1 0x1432187caa9061d)) (q (w 0x57c0b28c1f16c6 0x26a400a8bfc983f 0x31ae635878c97fb 0x252a645c44d1915) (w 0x1a8432d494b86b6 0x324632285ec991b 0x13aa649c9e91371 0x1a645184c959442))))))) (q (q (q (q (q (q (w 0x32661448908992f 0x1064645833b1585 0x322c14489169917 0x31ec2558c7f1932) (w 0xff434b426f84de 0x31ee1fa843e8d2f 0x15c42ba868d1351 0x322e4da84ee98ff)) (q (w 0xa441374c9b8236 0x384071801684df 0xdbc1bb8c4e993b 0x9e4102859e989f) (w 0x28e09f80a30bf6 0x21c209fc2c7145d 0xd40a24c9f8512 0x904054403584f2))) (q (q (w 0x28c01a82d10286 0x1d43c58257016e 0xebc27184010806 0x1294627847108ee) (w 0x245444b80e1092a 0x10ec22689f1109a 0x201431581af09ce 0x18fc14486ad0d42)) (q (w 0x44199403584de 0x1254252845d002a 0x213448a889701c2 0x443bb40a3889a) (w 0x28a054c9a1002a 0x2de22689f117de 0x139c05b8c150d71 0x19cc54386b8816f)))) (q (q (q (w 0xd405bc4e7016e 0x246a01ac26f0512 0x24ec64841438d42 0x50c0a2c9031232) (w 0x245a0a1c6ad0d42 0x240c4878919027e 0x3044343853c8807 0x2d342764c9186ea)) (q (w 0x1a642014ca18bc6 0x2b42651c2890286 0x4ac094805f02ea 0x64c0a68c630372) (w 0x311c23b853d01ce 0x244437f8ad506ea 0x168c2d587430e8e 0x8dc52983170b42))) (q (q (w 0x244c44a893b097a 0x246c4878917120a 0x50c651814d9206 0x18fc144862b089a) (w 0xd61378035193e 0x197a0a1c44d13e1 0x16044ab46ff8c8e 0x281418c4ad1858a)) (q (w 0x328e03a83ae993f 0xf0a64ec0d51939 0x329600b8335092a 0x14ec29a821d034d) (w 0x2dbe3768b6e994f 0x1a8434c8403016d 0x12c0434ca984de 0xdbc2128477075e))))) (q (q (q (q (w 0x6bc08680b70146 0x2de0a1844d0c56 0x2dc0a286ad0299 0x32a448d862b089a) (w 0x18fc144826f10e2 0x140a01ac035013a 0xc41d3409d8ae6 0x12f452940b7875e)) (q (w 0x246c11b85a31276 0x240c48b891110e2 0x53606a845c828b 0x18942498257060d) (w 0x28c201864f0946 0x11345f78143122a 0x153404e855d0512 0x1732051c62b0c82))) (q (q (w 0xf7464b421f843e 0x9bc01a80a284af 0x191453383168147 0x15741448144860f) (w 0x18ac01a86410a9a 0x177a01ac0a304de 0x1f1c2858bb90362 0xddc08184728147)) (q (w 0x9be22a8336828b 0x100e2758a0d0cf1 0x19e201ac2910069 0xa2448545038c8a) (w 0xbc45294035806a 0x1902533c4bd141b 0x2842654c6270d42 0xfe42e74cab8c4e)))) (q (q (q (w 0x308e6118316995b 0x32be19e85830a11 0x148a612cc2509dd 0x1241b54cb18b66) (w 0xf9c1f185229967 0x16ca612cc25196b 0xe3c49a4cb78f72 0x13ba65cc32d0656)) (q (w 0x13642384cbb8976 0x14d402b8536997b 0x198202bc6270ce6 0xff41c14cbf8582) (w 0xcd2661c52d1983 0x125c24680b10016 0x21b2662c05508ba 0x106c2774cc7896e))) (q (q (w 0x105e20b84ec9993 0x332e2d1864513e9 0x26e2d186450135 0xcc1ef8141012d) (w 0xce05280ab03fa 0x25e2bc864514c1 0x1782052c633170d 0x16dc11f41418f8e)) (q (w 0x330c34641fd8c5e 0xf7e1b08bb6847f 0x1192530c3611595 0x2f0c3334bb78c0a) (w 0x11925e1c2c10af2 0x19a2666c4eb1416 0x181456d4ccf8c8a 0x334e34f8b8699a3)))))) (q (q (q (q (q (w 0x178a66ac9cb1361 0x1dc19b4cd7883e 0x11d41fd838299b3 0x18ac22a8cdb88ee) (w 0x16941af852299bb 0x33862d1867e99bf 0x13c2671c2f1097a 0x3332672c5e1169a)) (q (w 0x199a673cadb0c0a 0x33a620f8af195e2 0x14da593cb271361 0x13ba675c5350112) (w 0x272c2324ced896e 0x150c280851499df 0x1d6a679c57719e3 0x2b1267ac0e301aa))) (q (q (w 0x18146774cf7834a 0x33be2778ae90f1a 0x33e62bb84090bf9 0x33aa573cae709d5) (w 0x33ee31485430a02 0x247c07580f10d91 0xfca67ec771076a 0x272c2d4835d07da)) (q (w 0x285429143ed93d2 0x285627f8c0687e7 0x2f3a603c375074d 0x1a943484cff8c4e) (w 0xf7e03683de9a03 0x29f64e58a5914f9 0x2a32681c4370c01 0x40c5874a8d80da)))) (q (q (q (w 0x341e27f850a9a0b 0x342625684491999 0x342e57e89d10ccd 0x308418c4d0d8afe) (w 0x10dc27d4c21858a 0x344628086249a1f 0x452689c55d1985 0xdc429a4d15818e)) (q (w 0x346631785c31a2f 0x16f468dc4d70d25 0x347e31a84769a3b 0x3486198832b15c9) (w 0x28aa691c2050319 0xd3422e4a2b8c6a 0x349e1ba83ac9a4b 0x165c32782d70ce1))) (q (q (w 0x34ae5a282669a53 0x1e9237dc6fb0f49 0xfec23b4d2d968a 0x18ac23a4d2f88ea) (w 0x34ce2ae8ca89a63 0x34d623b83fb09c5 0x2c0a67fc69919fd 0xf6422e4d378a9a)) (q (w 0x1ccc3d0850c9a73 0x34f63ce8d209a77 0x34c269fc37b1391 0x15341e94d4189b6) (w 0x287429143d386ea 0x18a42a486409a87 0x351e2a18b029a8b 0x1a8c6a4c6270c81))))) (q (q (q (q (w 0x353622684709a97 0x353e238805508e9 0x19026a8c62b089a 0x35563158d538d66) (w 0x2b2a6abc58b0a2d 0x26fc2ee4d5980e2 0x16640c64d5b8a12 0x1a3410f86909abb)) (q (w 0x14526b0c6271abf 0x6a402c4d63869a 0x359e29389449acb 0x353a6b4c5bd0d25) (w 0x194a6b5c6110c36 0x114469246538b16 0xfdc1fc86929adb 0x2c661628b189adf))) (q (q (w 0x19026b8c4531a9d 0x2abc3a34d738abe 0x35de11b85e09aeb 0x32e26bcc2c104c9) (w 0x24d420c89b1139a 0x2abc1c74cb9865e 0x35f622a8a2a9af7 0x154c6bfc34d074d)) (q (w 0xeba6c0c36f084a 0x12dc2754d8386e2 0x361e1c184709b0b 0x14526c4c45308e9) (w 0x348c28a4d8b8c3e 0x363630f8d238a32 0x35b26c7c28f1209 0x1d3418c4d9181a2)))) (q (q (q (w 0x36561dd84e29b27 0x1a325e6c2e71799 0x135c6264d9789aa 0xcc41968bf6989b) (w 0x3666383819a97ef 0xea26cdc2c10625 0xdfc1374d9d80fa 0x9be31a847308ea)) (q (w 0xec41fe804f0709 0x18d46244d9f874e 0x368601d818c9893 0x80628b85150402) (w 0x148c29382130331 0x4400a87bc9b47 0x1b2a6d2c83b0016 0x42365c45101aa))) (q (q (w 0x2926d3c423085a 0x129c43140a58606 0x2c0544da9818e 0x129424a80a99342) (w 0x1ffe3ff82669b57 0x32f631884531979 0x36b632282cd0cc5 0x142a6d7c2cb0cc5)) (q (w 0x58c6bc4db18af2 0x2c8c1cc4d7982be 0x36d61638ada9b67 0x2712633cc670229) (w 0x197a6dbc07106c2 0x22bc2bc8c0314ee 0x57c0b08c2a94ef 0x30ae17888689807)))))))) (q (q (q (q (q (q (q (w 0x23126dcc43b0761 0x28b42324dbb8c8a 0xd3428688ae945b 0x5940af83b10676) (w 0x36fe035811a9b7b 0x2c008801502b9 0x3706144889482bb 0x2e1a6e1c44d1a49)) (q (w 0x14926e2c5b70c5e 0x214c387410b8216 0x371e25a867890a7 0xff41c04dc98c8a) (w 0x35e44484dcb8a6e 0x12540ae4dcd9b82 0x22620aec8b7094a 0x293c6e688b78516))) (q (q (w 0x1a943204dcf912a 0xa2c44a4dd18c4e 0x21a26eac8991ba7 0x15746de4869896e) (w 0x16c3fe88bd0876 0x6ec11a82371146 0x57c0b08be51806 0x35e439987a10e1e)) (q (w 0x22346e78dc11122 0x22541458899051a 0x207c14788948ffb 0xf5c28a47fd8ffa) (w 0x373e2db80569b7b 0x375e15f84a71089 0x22440af816304ca 0x13ac3cc8b451b82)))) (q (q (q (w 0x21a63fe88c110d2 0x230443484991155 0x1ff644a88b70ffa 0xc4a434c5bf059d) (w 0x181457148b785e2 0x373a1f1cc3707c6 0x1fa45404dcf8a92 0xb046bc8dd9968a)) (q (w 0x1ab435088c1118a 0x149a6edcdc11122 0x1e840dd850d0716 0x1cb43998a5916ee) (w 0x5860b2815f02c2 0x35e41328dd71181 0x22bc45188b302c2 0x196c2a8855d0a92))) (q (q (w 0x22440af81631bb6 0x5963fe88a71b82 0xe2e446828d1129 0x157c32d416582ca) (w 0x226435a87fd114e 0xcec6064d7982ca 0x58460f82691baf 0x22bc45188b300e2)) (q (w 0x15442ae8549103e 0x2234226865b0532 0x59444c86b51af2 0x3704448815f02c6) (w 0x300a0b0c7fd114e 0x59620c80711b66 0x155c5f78dbb14ed 0x230445581651146))))) (q (q (q (q (w 0xcec253815d0936 0x2f4063845d108a 0x58445e8dc11122 0x9a43fe88a7089a) (w 0x229c0af81630cb6 0x5766e088910ffa 0x1a644628c2b062d 0x2f945bb874902ba)) (q (w 0x23040b088bd046e 0x5766e988991b9a 0x58445e82371ba9 0x5743998b7717ca) (w 0xa3c40f415d8716 0x35f20aec89502ba 0x287454a415f81f6 0x58e6c7882a82c3))) (q (q (w 0x34a20b2c44d1a61 0x1a6c6e2438b8d3e 0x207e60c81628ffb 0x33aa2c8c62f0b21) (w 0x11346a0482b8c52 0x22363138d00908b 0x3412448c6291a21 0x3466e48958c72)) (q (w 0x228e31a8c909133 0x2b42453c1e71885 0x13141f648ab8466 0x22be25a8cee87db) (w 0x110e22283b70885 0x111627083bf09c9 0x138629c86130a79 0xfb2272c45118f1)))) (q (q (q (w 0x2c457f43ed881a 0x14f627f8ae48a73 0x57415c82cb0e4d 0x5740628bf49167) (w 0x1dc439c8340917b 0x23160bf82689183 0x29de0cb805f0375 0x119a568c2891205)) (q (w 0x2bfe1b0844b01d6 0xe5c285822319f1 0x2ddc5b287a1037e 0x2fd669d826897cb) (w 0x144601d851106b1 0x300e20c857915e1 0x13fc60cc3610a45 0x30ae4c68c44983f))) (q (q (w 0x310e32786330c49 0x46c08c80ad1825 0x3ac2324c4582ba 0x1c7c3c484cc98f3) (w 0x1e261b08466899b 0x182419e857b0a11 0x16d610985b49923 0x337625e84b712f1)) (q (w 0x337443d84b51115 0x1a14340862499bb 0x282e50584688d0b 0x2b32675c5791995) (w 0x84c2f04cef8d32 0x1e743414cf98416 0x34165078a949a03 0x142c1e6857d1489)))))) (q (q (q (q (q (w 0x2be2694c15d0a1a 0x3672698c63506ea 0x12fc33c4d3b869e 0x13042324d418c96) (w 0x1d7c1b64d7981de 0x12fc2628a4486db 0x3bc08c475f82ba 0x363e35686409afb)) (q (w 0x57459c4d9d8c56 0x2a6e0ae8a9a9673 0x202258fc15d163d 0x5745a3480982ba) (w 0x23460ae88d0968f 0xa35dc15d0d75 0x57435f400382ba 0x1b260ae86c88d7f))) (q (q (w 0x1b1a360c15d0d81 0x57439046c782ba 0xfc60ae83f08e43 0x1b1238ec15d0e39) (w 0x57438c46c582ba 0x73e0ae81ce8e33 0x3e248fc15d123d 0x57461740f982ba)) (q (w 0x29160ae8a44985f 0x315a129c15d04a5 0x5743934c5782ba 0x304e0ae8c128e4f) (w 0x1622067c15d019d 0x57467e458982ba 0x5760ae87fe99fb 0x24423ffc0d30eb5)))) (q (q (q (w 0x287c2754db38c52 0xfec24184e29b77 0x1b1c3904dc188ee 0x37361b285269b8b) (w 0xd8c2d886c10f75 0x374e4d88ae307d6 0x375625e82f115e5 0x31241ba828509c1)) (q (w 0x25b40bc88d49bb7 0x376e2a68dda9bbb 0x7e610281f90bf5 0x42e27f85a30215) (w 0x1c0e0c186c70e05 0x66638e87070331 0x1782677c62719dd 0x12d433f4ddf8832))) (q (q (w 0x189c314899c9bc3 0x2c00887d09bc7 0xed26f2c981002a 0x40423a4de78d92) (w 0x9a26f4c4550c72 0x21a46694deb82f2 0x334e1ea83a890d3 0x37b61a38d39005a)) (q (w 0x1c0a0cec1690339 0x1c0e1328267004e 0x181c32282671201 0x1afc07b4def8cc6) (w 0x7440ed82de81ef 0x6841bf853a9be3 0x12b43b841a18c6a 0xb41d44df38966))))) (q (q (q (q (w 0x15bc2ba86709beb 0x37e60bc81be9bef 0x27726fdcdf71349 0x15bc6b14dfd8c8a) (w 0x168c04b4d638ae6 0x35442268d86812f 0x16045224dff8c56 0x380e14589149c03)) (q (w 0x142a702c0c11825 0xd841c746fb8df6 0x113431c86249c0f 0x1a3a704c5730aea) (w 0x13244424e0b8c5e 0xdb6364836c9c1b 0x2df6143835b16f9 0x21864d284a710c1))) (q (q (w 0x1452707c5790bbd 0x75c6d0c5171b42 0x1caa708c5730ade 0x10f42fb472b8896) (w 0x15c441589810d66 0x2212709c5730ade 0x384c1244e1585e2 0x77470181d70496)) (q (w 0xabc1608dfa8493 0x92c2a482489bf7 0x92670181dd03ae 0x218616082bf10c1) (w 0x18a42a781c30a6d 0x70e12485730ae2 0x9264e589e90e45 0x7be0f781f30a15)))) (q (q (q (w 0x15c42ba86311b2d 0x365e25382de8e47 0x1a8c3204e138526 0xac415e83f09c2f) (w 0x27a44dd89b09c33 0xa3448a4e1b9396 0x93c1288b469c3b 0x99462381b91c3f)) (q (w 0x1d1c2c28a4f15aa 0x5e418c8b0d0e8a 0x26944c686450582 0x25242b286ad1c22) (w 0x70c4cb892d0446 0x380c0eb824b11be 0x20ec32088fb03ba 0x2454316828f0512))) (q (q (w 0x1c46314e219c3a 0x388e25a8a6098c7 0x1c72712c2c51489 0x7741824e278b5e) (w 0x2c9a714ce0303c2 0x32a44d44b2786c2 0x75c70e824b1c42 0x38a2710ce0303ba)) (q (w 0x15d4313868f051e 0xa2447d4e2b8ae2 0x38a456a81bf02f2 0x1c44c682230e8e) (w 0x380c4968223062e 0x38ac41d4e2985ce 0x189c2a8868f1c52 0x92c71085710aea))))))) (q (q (q (q (q (q (w 0x77470181d7035e 0x6bc12585d31706 0x388470181dd03ae 0x38ae2bc89a49c53) (w 0xabc3e38c970bc6 0x10642778a250f26 0x1a344d082e70956 0x157c4c689630d1e)) (q (w 0x237c2ac85610c4e 0x15bc2b885751c52 0x3884701892d0446 0x1a64715898c944b) (w 0x15841254e298ab2 0x75c7108a250be6 0x2d3a715c1dd1c06 0x38ac4b184191c52))) (q (q (w 0x17cc12589a10446 0x380c0eb8e21144a 0x1a8c4c04a2583ba 0x3bc4e14e29944a) (w 0xa3c41d80711c57 0x92c2e98b8306c2 0x221418281c911be 0x189c347868d0956)) (q (w 0x2604714872312e6 0x15c42ba81d7144a 0x265c70181e103ba 0x33f2512ce210386) (w 0x112419f833d0b5a 0x2964231850d183e 0x1c3c38687810f3a 0x1c40bc81bf17ca)))) (q (q (q (w 0xa3c144883b11f6 0x88c4a485650ae2 0x17cc46f8a251352 0xd842a8898d09fe) (w 0x75c12585d31706 0x265c71081dd1c06 0x26a448a8e0d0386 0xa3c48a41c3944a)) (q (w 0x382412682648be7 0x6fc3878a4f10c2 0x26341118179122a 0x24b40e189730aa2) (w 0x237c2f9883b00e2 0x75c12585d31706 0x70e71081dd1c06 0x23ec125c2891229))) (q (q (w 0x38840e481c30f03 0x72603881be8387 0x28964e58a59164d 0xc62593c5a71489) (w 0x18b43204be584c6 0x15cc2b785169c13 0x2bbc23f8bb89c1b 0x382670489149c43)) (q (w 0x1e343018a591831 0x168c20c84ef1a0a 0x15f46834e29896a 0xbac3a28b470f3a) (w 0xc6471080c10192 0x8dc0bc8a7f177a 0x23ec46f898d10c2 0x258c144828d1ac6))))) (q (q (q (q (w 0x159425a8e29122a 0x20ac4cb85a31292 0x1ab44d085730ae2 0x17cc41d86991352) (w 0x1abc4c08e03125a 0x383401a45659c12 0x2604149827111be 0x18942f9883b0d5e)) (q (w 0x15d42b28973089a 0x9c6704863b0ae6 0x21842b2cdd51109 0x1a644d48e03125a) (w 0x1abc4c0827111f6 0x15ec5a742719c12 0x21864e587888c77 0x25266d186c70e11))) (q (q (w 0x23ec44e8e1d11bd 0x9c44d28bbd8496 0x24b470486a11342 0x38747084d639c06) (w 0x358c706c98d0496 0x23ec16085649ac7 0x26a449689a50496 0x358e7018d6304e2)) (q (w 0x26947018bbd1259 0x260435989a104e2 0x9c67068e091ac6 0x1eac68381b10a49) (w 0x1e7c0514bbd8f3a 0x1f743f187e514b2 0x182460c40a389fe 0xc344ee4d639362)))) (q (q (q (w 0x1f043f987a70bbe 0x1ea452c87ad139e 0x1eb632285a30af2 0x291251eca3d1831) (w 0x3642544e098c8e 0x18344d84e0d88ba 0x325664a83189c23 0x3282716c4df1ac1)) (q (w 0x15ec5224e2f8956 0x31a418c4e318afa 0x38ce051865e98d3 0x3062547ca8f1529) (w 0x2a3c3f886090f56 0x1eae1b085a3152a 0x1d3447d8dfb0625 0x13bc1b08799006a))) (q (q (w 0xb9c63f84ab1596 0x10242a489970aa2 0x24b40e1856f0bfa 0x18f44d4868f1c06) (w 0x1c42b885750c7e 0x26842af88df1706 0xd847154a8f84e2 0x26043918973110a)) (q (w 0x31fc2558071151e 0x265c2af88df1706 0x18f44d489a10a92 0x20ea547c2710c7e) (w 0x2a3e5478e358be6 0xb9c63f84ab15e5 0x24b42b8863d0d1e 0x26a451882af1c06)))))) (q (q (q (q (q (w 0x9c431f85750ade 0xc1414482de9c6f 0x28c471b89810942 0x15bc0f081dd03ae) (w 0x18fc31e89a90d1e 0x380c2b8857504e2 0x77414683049c6f 0x18f44d4868f03c2)) (q (w 0x15c42ba82710c7e 0x22743c04e399c06 0x38dc4d28781931a 0x24b45478e3911be) (w 0x10645264e3b9c06 0x8dc71d855712c6 0x31fc2558e3911be 0x18f44d4868f05ce))) (q (q (w 0x15c42ba82710c7e 0x2936701892d151e 0x1d0c4cb886112c5 0x263418985430aae) (w 0x189444e8dfb088e 0xa3413d88fb11be 0x221418280ef0512 0x29344c0872312e6)) (q (w 0x7840ee8e37134a 0x26a434782e70ae6 0x15d4138863f0c7a 0x380c4968a8f0ae2) (w 0x15ce0bc826483bb 0x15920eec1dd1c69 0x388c01a88fb1bf6 0x18fc2b885fd0812)))) (q (q (q (w 0x380c49681c30ade 0x265c2a8883b00e2 0x26842af88df0a92 0x15960ee82711706) (w 0x15d618c8aa9037d 0xa2447d8dfb02f2 0x10f44098235122a 0x380c49685651302)) (q (w 0x17f446f898d00e2 0x26845c1855f0aa2 0x18fc0e1856f0ae2 0x2bf20e1c83b04e2) (w 0x75c709443d8ef6 0x18fc6fb8e0303c2 0x38143f0456584e2 0x15ec14488fb14fe))) (q (q (w 0x14942ef89150092 0x265c27f85a317f2 0x287c57e89630a9a 0x1d243a58a590f8e) (w 0x77418c87430e8a 0x18fc6fb82af1076 0x159446f823704e2 0x15be0e18e03125a)) (q (w 0x15be2b784991301 0x15c657e8b4d1bbd 0x2604250824b05bd 0x265c4b185a30ae2) (w 0x15bc4c685430aae 0x37dc2b288df046e 0x9c431f81e103ae 0x380c49681c303ba))))) (q (q (q (q (w 0x9c42a1878083af 0x387446f81d7134a 0x7860e18e03125a 0x92e6fe8a330621) (w 0x92a028c0510705 0xa2447d8dfb1c2a 0x8dc0f08997122a 0x75c4d28e1d11be)) (q (w 0x18fc0e18e03125a 0x70e2f981dd04e2 0x75e27f81791b61 0x9920eec0c11bcd) (w 0x22cc39381e1849e 0x12e42d6867884e3 0x15be01480ce8acb 0xd8422484bf08c5))) (q (q (w 0x17ce3638c568ae3 0x1c8e0ba822d037d 0x1b7a3bdc41109e1 0x1c41cc478185d6) (w 0x20ee22586c09027 0x1b22430c9e304d1 0x1b02442c0eb01e2 0xae433048b380ca)) (q (w 0x23ee52288df8c92 0x13ba48ac6451529 0xcf41c7492d97aa 0x25ce38c870492c7) (w 0x260617782eb0e41 0x14924c6cb7f13b9 0x168c54a89978c06 0x1aec37080cc9343)))) (q (q (q (w 0x84410a8524819b 0x269620c84e88dc3 0x26a602f80f1022d 0xfbe1f783e50bc1) (w 0x2214364836908cd 0x118c1f58502949b 0x16143304a8f898a 0x6fc105819a9707)) (q (w 0x1240dd4c7f8376 0x37de32486609b63 0x2d7a6fdc5dd133d 0xafc1364e03968e) (w 0x5f41364e0582f2 0xb145c14e13857a 0x37de15a8df69707 0x14ea70acd990e39))) (w 0x9c0df4e1d834a 0x27803a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,1333091880732368901),(25,7674566192526900969608),(26,8412530502476195242009),(40,1035941177416278159),(43,1148548762434330850),(68,127006949040225),(69,1135012671898681500),(73,62870636653085369849487502),(75,38388006967746293205024816),(77,38388006967749042118574128),(78,15436906723),(80,1265544484197122068),(81,115154353777909426801123369),(82,633902378470239620021729198242),(84,1080983771162443888),(91,1044949476249747589),(102,19948309149407446254534660),(103,19949194611138482535448580),(123,19948382936384840604368900),(124,25994340227052891329839108),(131,117658684162199),(132,117659959230615),(133,38387564200851427920691238),(137,1261090910469521416),(158,176473294159880),(159,4612194980714980384797),(160,1914091971422060592),(161,118210990350469),(162,999917328266616967),(166,115461875736723),(174,51177427936563469212387987540404125700),(175,1040449724912705683),(176,13245334269153927553118),(177,548888),(178,14899929238),(192,10773132750418941878276),(193,10773348923201055662084),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(204,32038674249289998237229062),(205,1324114368627269638),(206,8634116660276118233255),(208,8560329705974398263431),(211,819750800968704134),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981128999046),(218,230901804400688),(225,235),(228,10920801280799883427865),(231,1806001728584532012),(235,107599010140683813456879657),(238,17614096554156082120614521895129235460),(240,1387141674538803236),(247,1603336999258267693),(251,126034501461787381667758092),(252,8892402627796626940069),(254,77077913385045457242562722),(255,5192920853161189796119410466488524),(256,71335183677961894706446504),(257,837769598330101906),(267,3137893),(271,1080995317645164735),(287,5192928283521803745930055792517254),(289,12101519016052702380037),(291,869294795519819792),(292,15237582613719651237950),(293,314474553079777614144354091056),(297,32038858743756181790359570),(299,140204712763580),(303,1144052860663316666),(311,8523395679379461947524),(312,419248647505922664539475915849179544715280),(313,70730573144653599589597332),(314,1261048030589820950),(336,9298127387684947132540),(338,124826092160020613624643610),(341,9371909852130196578344),(349,208915598368797),(359,9335106449725394895010),(360,8633927506343123763357),(362,9335106447525364908189),(364,176480005750844),(365,9335106447525834768546),(368,1044961022799618212),(370,17046683672),(377,14093884496543291498527),(380,14757962747159198941214),(381,9408893426020367302818),(384,14430011540),(385,9408893424920318804130),(387,38388006967746290789105712),(388,139650863194285),(391,1337604827618181168),(394,37783101282017120721797168),(404,80273342496835),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459208065542299652),(417,1459221259681832964),(418,1459221259950268420),(426,139653077254172),(428,1026932878649892996),(437,12027664488512367419398),(438,252563344724350999821138575364),(448,963883583378350214),(449,1035941177416278150),(450,1035945575865442438),(453,1148557008569901229),(456,37783433377477282723438633),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,119860593524899),(489,1040449725181534344),(495,314470925933311835585707712529),(497,945892588104301574292467490895),(502,15237582624165011775561),(503,1657386791655301168),(504,1842030525603495980),(505,1544795152240623686),(513,572024230268117086),(523,1585320401457225745),(528,277323052425788736680382013444),(542,4169401049956065902600),(545,1080987069898621072),(546,139653010940118),(565,2398346971949840908308),(569,122060220711062),(572,1013428127551529110),(575,2941225),(576,15237560095721782919194),(614,2555846082366163931527589801771038),(624,1071984270166769830),(626,125357748822163),(641,1720444885033402462),(648,1049450876786745509),(649,1261037034399662085),(663,1441220604597764125),(664,14093884496542821785631),(665,1603340847750209572),(668,1108003719121903763),(670,13134545706772720951337),(690,14093884496543895789647),(695,20856405592772658254225414),(696,12618144960200965808201),(697,11363649245956354228265),(698,2398346971950914764808),(707,2271899778577775274351287710793772),(708,307042983687456031321362907180),(712,1148550411634589793),(714,9335097462319832735940),(717,1080994217999302828),(718,1135039063399170220),(719,1135037413527748780),(728,13503521126143398363182),(729,13503584177088541343790),(730,13503584176538181550119),(741,1144046262788341966),(742,1080995317645164718),(743,1144046262788145326),(744,1144045712428351662),(758,563017027993190429),(761,2150098845719447346883892655210500),(775,1945622115810689074),(797,4169419077552406372400),(808,9335160511064878760114),(809,9445872508951535780027),(813,17181769943),(818,2398355985748044693540),(820,4612235510914549719069),(833,107605761626495690282967060),(834,9482775003198496850098),(837,14056905428455328612372),(841,1153061708313116862),(842,1144046262788087982),(843,77078245480477032680317118),(861,1751936540138848260),(862,228702781145136),(863,1769950938648330244),(864,1787965337157812228),(865,228700096462856),(866,1751958533056086060),(867,1823994134176776196),(868,1842008532686258180),(869,99516138307731),(870,2693440830086247030804),(871,209465488711767),(872,1711436586065731685),(873,188572754493520),(874,1445717610041311280),(875,89464237222577360865640473),(878,3318029),(879,1720444884026376251),(880,1612345298024652847),(881,1612345298024325127),(882,7748667831708851914846762539794462),(883,25703489630),(886,3449113),(888,3514649),(889,3547417),(891,3318043),(892,3416349),(893,32644723813277031559643172),(894,3547421),(895,208915598770267),(896,3252517),(897,51177306242105847302383458256748167174),(899,3252519),(901,3350823),(904,15033639008),(905,163279154626568),(907,3547433),(908,1769972931565568044),(909,14352044320389790793794),(910,1783483730447679532),(911,14499618272979467206722),(912,1819512527466643500),(913,10920927390935567114248),(914,14942340130748496445506),(915,277330607695589446404865884176),(917,15385134050510213890067),(919,1253406),(920,1126035161940942995),(923,10920801280799883444249),(924,3252549),(928,80273342496875),(934,3547457),(935,3252551),(937,3318085),(938,3318087),(941,756685010740740136),(942,1026900988382969956),(943,2576128491667288936085707345477676),(946,3023177),(947,810701265616691252),(948,3514697),(950,900800198816596040),(951,864771401797632064),(952,14610298737421724516418),(953,1134987379439861884),(954,1143994578694602878),(955,1080944183911415920),(956,9298167939327006572692),(957,193520556679241),(959,3449175),(960,1720444884026400827),(961,3514711),(963,963850593599782998),(964,12618036865013211799574),(965,100065357119620),(970,14020088513050473570349),(971,1035908187637710950),(974,3416421),(975,3449189),(976,3481957),(979,14020088513050473963580),(981,38387896287281850478157897),(982,108505778346419773397311553),(985,307042983687519092713074475057),(986,15053047628335000698926),(987,210015244607582),(990,684627416702812184),(995,3481969),(996,9445872513900143747260),(999,1860053722890649650),(1000,1008886589873487968),(1001,810728206269186100),(1002,657604719426961424),(1003,9076870068535266418886),(1004,114856402354971227422957628),(1005,13134568224770857803817),(1007,671089677100589064),(1008,15385039458423552778281),(1013,3137845),(1014,1134992872366907445),(1022,1148557009375518910),(1023,6198813155830516449320),(1028,51177427936563469212387987541813526534),(1029,17046904958),(1033,12101424440460393652249),(1034,1080943079768596521),(1039,180324806451241),(1045,1071984270166999137),(1046,1085493419378811016),(1053,14647106653327127003140),(1058,140202162643094),(1065,1337628469735735332),(1072,846844077627690162641904517140),(1076,5172640920948884651417298712109218),(1083,80273342496798),(1090,15089828501747556081668),(1094,1148555358832697534),(1096,1126026915805282482),(1098,118210789040263),(1100,1035946125218201747),(1102,4612194980714980483113),(1104,4612194980714644938793),(1105,77682892794679637919211686),(1107,14021128846212858257453),(1109,68727060570157),(1111,38386973832971928358608918),(1113,119988322751631005075972102),(1115,1441221704109490207),(1117,756688860038086696),(1118,14942159953224739758086),(1120,262470492037476336092465086468),(1122,11363649242107861958661),(1128,59152694578462176571797440854736879652),(1135,1711436585125765173),(1142,8486403092793753395252),(1149,517249969098023311461261407400700556984364),(1155,633902378470275642222282490038),(1162,14093884498193834369118),(1167,983027757818548728225922727940),(1174,1010265461698437987236542365762),(1179,8855473082259450224692),(1181,1144014365272825887),(1183,810733703222796349),(1185,34156139337704901708029969),(1187,1391671665264181284),(1188,7261357683376656222098046144528388),(1189,1108003719926571031),(1191,2398346974700297912356),(1193,229256563884092),(1195,563009331411779632),(1201,12101519019901463371846),(1209,1328620168083259436),(1216,14905541226988472623148),(1222,945894393560868001294238400574),(1227,1612356293946564646),(1232,115465624213973144219402278),(1234,1585329197751713865),(1236,10330568516986596392967),(1240,12618036868861838114889),(1241,12101573072442572193860),(1242,2892057),(1243,18858385502),(1244,1720444885033271358),(1245,1720444882952806462),(1246,1080917242319282206),(1247,3023205),(1248,1265563178176659478),(1249,3468379737509561810952),(1250,3579060201952221798408),(1251,12618009843414641926169),(1252,1148536116574019782),(1253,3383639),(1254,2810185),(1255,3416445),(1256,3121505),(1257,4612235516962065334352),(1258,563017030879158366),(1259,4612235513113774637133),(1260,11806425149670295044113),(1261,1071984270166614182),(1262,14093884496544566927422),(1263,1153061708313116883),(1264,1265563178176757782),(1265,1540282755446104086),(1266,1148539965200285846),(1267,1927609364018274324),(1268,3383679),(1269,3137917),(1270,4686035992508765798431),(1271,115462211010693),(1272,115462211281029),(1273,3121521),(1274,4612235519711716933712),(1275,11363464594523139842073),(1276,11363487112521276694553),(1277,11363568183911840456729),(1278,141304223498304),(1279,141295566454848),(1280,1612349146651205702),(1281,2892061),(1282,3121473),(1283,141304357945408),(1284,141295700901952),(1285,1589822351347335190),(1286,4685968442362645839903),(1287,210562987049040),(1288,140204713099496),(1289,3121461),(1290,13134644792563942072388),(1291,1441187618913329169),(1292,1049422282772512792),(1293,8707894651363880632489),(1294,3137895),(1295,3514721),(1296,2892097),(1297,176478126587984),(1298,15237474527328594370598),(1299,2629941),(1300,235851754487888),(1301,1040449725517078678),(1302,115465033918161135642271766),(1303,4612194980714980540457),(1304,1153061709319864508),(1305,3137857),(1306,1715931938080702534),(1307,16576921686),(1308,756688860037414952),(1309,3137905),(1310,13614192578988086059081),(1311,3514653),(1312,905331839077220404),(1313,226505905651792),(1314,262470492037476332793191841836),(1315,896315842521899142),(1316,175934678769712),(1317,3579091736498750930966),(1318,8296352310013454361379438493581316),(1319,3416373),(1320,180871340670984),(1321,4685968442362645954608),(1322,4686035992508765700127),(1323,169878909059120),(1324,3383655),(1325,2941285),(1326,1720444882952871998),(1327,38388006967746292735410224),(1328,31133418946813199999639560),(1329,7084252354570109820981),(1330,1860047126156558406),(1331,4685968444011913281567),(1332,115465033918152339079282710),(1333,426008),(1334,77380144857964061660651685),(1335,900767759061950487),(1336,12886155328),(1337,1612349146651058246),(1338,4612235486722340921369),(1339,10920936384940078211079),(1340,1771072099553237975048),(1341,4612235490570833002516),(1342,15237506057473788264470),(1343,34155880939183128199897108),(1344,208915733127228),(1345,1008859098927800343),(1346,1108009767845642418),(1347,16980033564),(1348,1044961022799282309),(1349,127557107785864),(1350,12101573059248230965265),(1351,115465033918169381509677135),(1352,135254830145686),(1353,10920927384338228887560),(1354,14093884496544566927454),(1355,1253428),(1356,12148080680),(1357,2150128559605231334346751075393563),(1358,100062068465751),(1359,1482776),(1360,1441221704109391903),(1361,572025876515373116),(1362,2531625),(1363,85837238357772440172732436),(1364,2629929),(1365,163281839292464),(1366,1044961022799585444),(1367,3449161),(1368,208915598377011),(1369,9076816018191838306482),(1370,27649646686),(1371,23019135070),(1372,436900846740586566),(1373,572010484829143110),(1374,228704928907344),(1375,193522570109015),(1376,684600476050317336),(1377,3579091732649990455304),(1378,127008962560166),(1379,1477288985042165830),(1380,436893149219569672),(1381,3579091732649990471688),(1382,9445881522749001547998),(1383,1607853794636169276),(1384,12886384704),(1385,623994323983129723818510745796),(1386,3449129),(1387,1878069771338817572),(1388,229256563998780),(1389,563017030140936252),(1390,563017030140821564),(1391,623994323983129723818510745733),(1392,1603349094557589540),(1393,12618144956902162448454),(1394,13134536697924198768681),(1395,572024229395677246),(1396,4686022487208448499743),(1397,9076811512392852299974),(1398,8560226109437798129797),(1399,10920927384338698674214),(1400,563009333559427132),(1401,436900845264027708),(1402,1080989267109322861),(1403,4612235516959917588540),(1404,1108009218089869510),(1405,2398355985748044693524),(1406,193521630584905),(1407,12618036865012607426579),(1408,138550747037760),(1409,17181769959),(1410,118210789040275),(1411,100067437764742),(1412,1148555905367113890),(1413,1445724208050831420),(1414,4612235516959917514800),(1415,135254360244374),(1416,1878069768117198868),(1417,1589839391965487124),(1418,450644330033342736941573283865),(1419,864738961506115607),(1420,14020088513050473668653),(1421,58032018401704154822287368),(1422,475398294746773950404212629529),(1423,314470321470415540720478142508),(1424,12101573072442572177416),(1425,2695465),(1426,279803768023161519357078847496),(1427,18777597050402363529304283675741339692),(1428,436893149219553288),(1429,153941761531912),(1430,1585329197751713809),(1431,436900842579329032),(1432,5192920853161189796119410466226348),(1433,34156213174254881468891184),(1434,1261030437330010129),(1435,12101392913613734617113),(1436,63473212966840620113051787592276123692),(1437,8855401035659521876039),(1438,153941761531924),(1439,1711436586065436741),(1440,12101573072442572193800),(1441,99136086609449551411879961),(1442,3547445),(1443,2150190453584585897409895756611588),(1444,208915598770259),(1445,14021128846212858519629),(1446,3023201),(1447,508966138030981168),(1448,9408947493954839863391),(1449,508960089106333704),(1450,1589814653826416708),(1451,1157550457016516708),(1452,141304357945456),(1453,141295700902000),(1454,2531609),(1455,89464680070542517336350758),(1456,34156213174254881468710950),(1457,2924841),(1458,3481929),(1459,2695449),(1460,34155733401264832295149588),(1461,7379508339545664528436),(1462,1855545176266244144),(1463,154485746286640),(1464,756683907134595081),(1465,9335097462319832473764),(1466,1720444882952634419),(1467,3481897),(1468,1771072098453726330888),(1469,1607847196761096240),(1470,6937193211099269804917620864696407),(1471,1612356293946564678),(1472,2629913),(1473,14020088513049668362285),(1474,153941627314198),(1475,9445881522749001547966),(1476,196264503443464),(1477,1720444884026638387),(1478,14362878038),(1479,14362001472),(1480,100061396803607),(1481,594271671346573728667142766617),(1482,100064081485887),(1483,1955580071587468181512),(1484,1261048029516038149),(1485,9445818456959444705440),(1486,9445818456958974943392),(1487,37783433354955436497272868),(1488,124827789418116226006450201),(1489,124828970009736943552217113),(1490,139099495530524),(1491,115461875736729),(1492,4612235519711582486576),(1493,9445881518900173889726),(1494,118210654806169),(1495,9408911461862038323366),(1496,4686036006805302804528),(1497,1148541614467629206),(1498,314470925933343356385992605744),(1499,1540298698834763798),(1500,1612349146651205670),(1501,1148541614467727510),(1502,8539926918379562255679575762018345),(1503,13577375657532561612848),(1504,13208332683068834390054),(1505,37783101282035263066349621),(1506,8855301925678172479529),(1507,14093884498192089227295),(1508,1135007172125007933),(1509,633902378211998707192077582498),(1510,238057085739056),(1511,9445881522749001416894),(1512,1333157302144147492),(1513,1720444883154198590),(1514,123314603042287727034376258),(1515,1130538760830238870),(1516,1261023840260128773),(1517,193520556793887),(1518,9445881521099733065823),(1519,130568674500334762670415920),(1520,1441214007528095785),(1521,202317723689008),(1522,11806208970290171781141),(1523,193522570109019),(1524,106115690905630),(1525,1333156208605265961),(1526,7674777890300112208007),(1527,1148536116574019785),(1528,23624147041),(1529,12987615831611451949153),(1530,30528992813381748808515604),(1531,1612358493171146819),(1532,13208440776058035019846),(1533,981897982156210240),(1534,1144034165945630846),(1535,9408979023552426025150),(1536,202317723689040),(1537,4612194980717128130620),(1538,122408425186410819356295234),(1539,8560329699926614810820),(1540,25502392427),(1541,208915598417979),(1542,14094467093),(1543,1720444884831576111),(1544,127008492937417),(1545,2804229396311583113222),(1546,139654956302364),(1547,9408979023553701462238),(1548,13208364209366475923529),(1549,195720251220004),(1550,15385134053259932745778),(1551,13208364209366677250121),(1552,1711543788650373165),(1553,108210667235642776568184879),(1554,13209454080476299665487),(1555,1459210814321369092),(1556,1603340847884836932),(1557,1026940575633997924),(1558,9887819639268466335748),(1559,519972560299795235629690440237428496515116),(1560,1612345298225651719),(1561,1603406269162233892),(1562,12101424440460527869977),(1563,14094897809210108289103),(1564,14020088513049668231213),(1565,1441221708136063035),(1566,12101501004952929615880),(1567,108312969494662),(1568,1441220604597854239),(1569,9408979012556504359090),(1570,84627611602420354080899078),(1571,10920927381589449711621),(1572,127008023060630),(1573,14094897809208564785231),(1574,77380661434359820882550991),(1575,579421832775745762476176982148),(1576,12064648055249806393410),(1577,194065480204296),(1578,436900842579345416),(1579,14905446628855839596585),(1580,74357830281905344559374511),(1581,981902380337037398),(1582,1950128466028929083),(1583,4686022485558174400572),(1584,1261090913690918937),(1585,22065294563946132607909913),(1586,968389382095954055),(1587,2398355985746165415956),(1588,2398346971949840891912),(1589,1589840494832894014),(1590,29319144656548039114235912),(1591,13134536697922923634724),(1592,1720506457818873950),(1593,8892371093253386739848),(1594,125357748953220),(1595,1026936177184374916),(1596,12617996332616565071891),(1597,8855446076609772716231),(1598,572025878663118910),(1599,89471357796387604540751878),(1600,119688342092277903713206338),(1601,74357129229057802105979026),(1602,1477288984572379144),(1603,572025878663118908),(1604,572025878662840351),(1605,154487894032464),(1606,140203907678423),(1607,70730573144651400432124101),(1608,13134590742770001485897),(1609,1860056473481756734),(1610,436900845264011312),(1611,140204713017532),(1612,13423255624),(1613,3579091732646768836616),(1614,99515802632220),(1615,209461327659056),(1616,4169450602750737514544),(1617,8560226109437932347527),(1618,62267206878032075183652892),(1619,609136625549358428175966994566),(1620,17114734824),(1621,17114833128),(1622,1144046262788169902),(1623,13134644785966536564809),(1624,7424248318089935559899494610419758),(1625,12027664488512367419431),(1626,1612345298024800335),(1627,14462814868921438027822),(1628,60450460408816211336028227),(1629,1585320400517718047),(1630,140202431144134),(1631,14020088513050138124341),(1632,1076486768202145926),(1633,1076488417469587590),(1634,579423948211471653439678988439),(1635,756658070088245288),(1636,1585320401457192977),(1637,4686036006805302992976),(1638,436900846740586518),(1639,4686035998008270037021),(1640,563003286044172348),(1641,923348437818704008),(1642,15237474527328594444361),(1643,13577312604388260708369),(1644,63778253305456582278062212),(1645,74357424376962982666748038),(1646,139652338819167),(1647,13208377720165357969481),(1648,14093884491596093440062),(1649,115457101755155197662339103),(1650,508967237542608944),(1651,4612122919274128310294),(1652,4612194984565418721297),(1653,4686036006804967432272),(1654,1585320400987488287),(1655,140204713033950),(1656,129757876101316),(1657,127008962543725),(1658,815243901531111464),(1659,1040457421293019271),(1660,1657386790648406055),(1661,130857387728993),(1662,465523892125557326400555437718122614956036),(1663,140204712902846),(1664,126041880375618785197236244),(1665,77380144848956865694474416),(1666,38387896287281850679541840),(1667,1603340847884836900),(1668,53332421566486),(1669,4612194984565418827836),(1670,4612194978516762697788),(1671,9445818456959444656288),(1672,9224480049372071608498),(1673,1085498917473804422),(1674,1261037034668236822),(1675,74357719601440902302261449),(1676,9408884439714182586569),(1677,9445881514501254799550),(1678,9445881516150522241214),(1679,1040449725517054102),(1680,1603336997177827369),(1681,70126147164355531113824388),(1682,125908175888532),(1683,8560329699926145007752),(1684,484580867991042345405566264820243863289892),(1685,1950091627557437460),(1686,2924853),(1687,1108003719927685270),(1688,1040455223679312073),(1689,17114734793),(1690,628947897160025246942979834006),(1691,17181761737),(1692,14094540948),(1693,936859236700397701),(1694,1878056574447427625),(1695,1148544913002610895),(1696,1720444884026613847),(1697,1724939137335443526),(1698,17181843687),(1699,17181761765),(1700,17181958376),(1701,17114661089),(1702,135254830145734),(1703,1108007568553951367),(1704,14899929223),(1705,135256105353441),(1706,132506722246871),(1707,9335137996365948010660),(1708,29319919473868721944338457),(1709,34156213174253781957345348),(1710,71637304344289428509073540),(1711,633902378359595187678180262094),(1712,77380661420845722727334094),(1713,108211478923908318638039113),(1714,4665444488107986224187216522969223),(1715,13208904638571102101542),(1716,9445881516150320914622),(1717,138003609215111),(1718,125907571474579),(1719,1153061706366836926),(1720,1108007568822427783),(1721,140753999110313),(1722,2695489),(1723,13577312605486631624745),(1724,12617982821817683009561),(1725,1896059428487610436),(1726,1261055726500126728),(1727,1044961021591625926),(1728,1085493418707771593),(1729,8560329696078257004680),(1730,193520556761119),(1731,609136020754357694537387278470),(1732,1108007568822427798),(1733,1062977070777917636),(1734,70126147096801536703266948),(1735,139104731668712),(1736,125907571515539),(1737,238048629981232),(1738,1144037465621381325),(1739,9334917296341820801196),(1740,1787985130246430726),(1741,1441220604597878837),(1742,139104396050647),(1743,72241878047169870420320452),(1744,71335183677961894102401192),(1745,108209708004949294739423238),(1746,981897982155882520),(1747,8634089656273023344775),(1748,9335133426783810166805),(1749,131955221045360),(1750,1711437685778194461),(1751,1711436586065240109),(1752,10920792269752002215943),(1753,16577380454),(1754,4612235510914549817373),(1755,31133418915280303409061913),(1756,8892375589155626950792),(1757,28790497374),(1758,8560320698774741164228),(1759,1261030437329993745),(1760,76775866352542144200851606),(1761,125908511432852),(1762,262463237744553761983627837444),(1763,14093884496544365551703),(1764,14093884498193632993367),(1765,4990047236500344315685013342699654),(1766,13208332681418627137543),(1767,140203907670242),(1768,17114661057),(1769,31241013747733101957821688735509081228391831715844),(1770,572010483352567839),(1771,14093426709),(1772,169883070341180),(1773,1071983719337238711),(1774,8412679160296561352741),(1775,13577312605487772540976),(1776,14093884489946423287870),(1777,16576921702),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1780,122060220588179),(1781,11363649242107862130708),(1782,945868635180155013),(1783,114859317201752446468587540),(1784,864795044384989340),(1785,119687567288493311217205314),(1786,7674750867053080649861),(1787,1711436585125814331),(1788,10920927384338698674184),(1789,13577884562641187070032),(1790,14093884498193834369086),(1791,1035949974515990728),(1792,20771479616327491572077834781940203566),(1793,27039040427022260400586103174857123343236390338564),(1794,93091014645392451370721300),(1795,12101528030949210136644),(1796,2535605765745535260714062871642156),(1797,9445881521099197178046),(1798,76170591758966841065111705),(1799,13577366650333441073200),(1800,12618036868861838041139),(1801,11363649248705133256724),(1802,32040297616812779986280454),(1803,140204243222753),(1804,15089914069593136472110),(1805,124826276812127629019258942),(1806,74357498236005667501957255),(1807,2150190453584401461496005454520324),(1808,33249260523574189116170278),(1810,20771337592410081520240230993746149422),(1811,119688342114800850189107244),(1812,4685981958111478079561),(1813,3468379737509964488712),(1814,5192928283521582371491473115496654),(1815,8227756823012491001904),(1816,2292182188181463838263381710028846),(1817,309521886228302930912519954473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743075,get4 s2743075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b2711c70518fd 0xbca71ac171057a 0x192c1da42f38c9a 0x38e62d5867e9c6f) (w 0x1936326829f0cf9 0xc0a71dc633050d 0x38f60e182fd1136 0x38fe11882290e39)) (q (w 0x215271ece3d1c75 0x782720c95b0942 0xbb438e41e18572 0x1c2c0cd4e4385d2) (w 0x1c2e1ae8361076a 0x36c2722c6070cbd 0xfc0dd4db18086 0x36c66d88467008a))) (q (q (w 0x2f541da83cd0bc5 0x18cc17e8bfe9c8f 0x39265a3852497ff 0x392e0b882c904d9) (w 0x632726c5410a29 0x14047264e4f8b2e 0xbee0e182fa9c9b 0x2b7a0f1c1c303c5)) (q (w 0x70c5984adf8386 0xb560e182d49663 0x2b4a168c1c305a1 0x70c0ff4ad38386) (w 0xc0e0e1830283ff 0xb6a167c1c3059d 0x70c00542db8386 0x460e180108017)))) (q (q (q (w 0x9ca00ac1c30029 0x70c64742738386 0x33160e18cc4991f 0x313a0fec1c303f9) (w 0x70c0524c4f8386 0x369e0e18da6814b 0x21a20cec1c30339 0x2b407b41c38386)) (q (w 0x2c3e9486982c6 0x394e11b85e29ca3 0x1e2a72ac2111c29 0x1dca72bc00b002a) (w 0x369c0058e59802a 0x2ff272dc42d0846 0x394272ec42d0846 0x145a728c0150022))) (q (q (w 0x15562aa81850b1e 0x397e00580150eb5 0x199a371c6e31b45 0x181c1324da38582) (w 0x2c0088e589cc3 0xac415e87209cb3 0x399616388489cc7 0x143a730ce610cc5)) (q (w 0x3bc68a4e678af2 0x39ae1fe868c9cd3 0x2f3c5c3840109bd 0x5400880169cdb) (w 0x3bc4214e6f8016 0x397e0088e5e9ce3 0x178272bc0111cad 0x372c29d4e738b4e))))) (q (q (q (q (w 0x178273ac54f1b97 0x6145b94e77969a 0x39e64f987a696e7 0x2dfa2ddc5bb0a6d) (w 0x8ec18a4e7b8b46 0x145c1ed859c862b 0x1f3273fc5191cfb 0x166c64b4e818e9a)) (q (w 0xd9c525459b84ae 0x2672741c4b3081e 0x3802742c9290d4a 0x3a0418b4e018afe) (w 0x3a1e25b8ccc9d03 0x462694c6031a51 0x1b6036823b16de 0x221a5b7cb65072d))) (q (q (w 0xd2428e4e8981de 0x6742dd4e8b8b1a 0x18408b419d83c6 0xfd41c245bb81e2) (w 0x1382746c3ad0762 0xd845fc4e8f8b42 0x3a4e44283b49d23 0x156c0c483510a39)) (q (w 0x3a5e1b18de69d2b 0xc6274cc6130a31 0x45274dc4f11442 0x1b4c4d84e9d96ba) (w 0xcec67946d38832 0x180c1f94cf38bba 0xfce3d583611362 0x390a74fc41f09e1)))) (q (q (q (w 0x18a473a4ea18d82 0xda41b38de69ceb 0x3a3e1ad8e8e9d47 0x338266bc23b19ad) (w 0xa3c4884ea585e2 0xfce2d183f29d4f 0x452754c2af15e5 0x31c44154eab81de)) (q (w 0x3ab63c1846298e3 0x3abe4888d371211 0x3ac64878551122d 0x3ace4848557121d) (w 0x2f3a1c5c38b05f5 0x1a3e327868f0802 0x377a154c2a90c49 0x10ec3004eb58f8e))) (q (q (w 0xd6c0c98ac49d6f 0x6fc3838e3e9d73 0x392c4044ebb98fe 0xa4414588e69013) (w 0x3af62ab86409c97 0xbea75fc5b909c1 0x164c1814ec18b26 0x3b1656888e89d87)) (q (w 0x19f42d585a91a51 0x1462179c2f30cfe 0x17e2694c5151c9e 0x7f42db87fd1d82) (w 0xd440c5851883fb 0x14e029853a9c9f 0x268652c89e91341 0x5400580110ed9)))))) (q (q (q (q (q (w 0x3b1e5ae826c9d83 0x165275fc3711d7d 0x7ec2fc45958692 0x16e468b4ec98b26) (w 0x3b2e5ba82689a2f 0x292766c27b0c49 0xb5616a82dd0b7e 0x17da16ec7a11a0d)) (q (w 0x28cc5ba45bf8b82 0x184c10087c88b83 0x1544356858b0c22 0x3b3e4f486788403) (w 0x20da768c1931525 0xa3c48b4ed39d4e 0x31c276bc83d1dab 0x2e1a30cc6190c86))) (q (q (w 0x2dec68345cd8b9a 0x1edc10b8c1a96f7 0x31c60358b78842f 0x221a76cc6c71cc5) (w 0xfc44964edb896e 0x168c67d8910925b 0x17c08c4edd8b42 0x168467d88f49dbf)) (q (w 0x3b8e0388c9a9dc3 0xb7a2e6c68f0b99 0x106477142df854e 0x31a60388c689dcb) (w 0x15ac5f18a3d1329 0x28ec5f14a3d8ad2 0x26fc7294a3b8f6e 0xfb42d48b6c9dcf)))) (q (q (q (w 0xcec6944b6d881a 0x3bae1158e629dd3 0x3bb65508a2119d9 0x740138b231641) (w 0xbb46cc8e429647 0x2c9e2d28b269b33 0x6fc15e80411b31 0x1c5c18c831716be)) (q (w 0x36660bc82370e9a 0x992777ca230631 0x170457d4ef182e2 0x293c5ba82668b83) (w 0xc443a1874513d2 0x3a2e2a98e8a96eb 0x313275fc54b1d7d 0x1acc687469d8d3a))) (q (q (w 0x316631b8c58989b 0x1622687c54b1a2d 0x11246bc458983da 0x3de0b180f69a2f) (w 0x7f21b6c32d06d9 0x1a6c16a41fd8d52 0x1aa62b38e0085ab 0x3a8a6bcc5671c61)) (q (w 0x15a45934e01865a 0x1c2e1b1870a964f 0x391a59cc7b71671 0x3bc7434e318656) (w 0x1c2e196870a9c8f 0x34da718cbe31c61 0x2f343cc4e878d5e 0x3a8e1468826979b))))) (q (q (q (q (w 0xb743994ef38536 0x210450c8d4a85bb 0x25a42ab89929deb 0x3be62648ea49def) (w 0xdb277dc2991205 0x3b2a77ec5a90b46 0x1d143fb8ecb949e 0xbc411b83171b32)) (q (w 0x5dc1344eff82f2 0x3b2e4f48eca9e03 0x1c32781c7430e8a 0x3b2e0bc870f1d96) (w 0x6da2e0c5c10625 0xa1c363819318ae 0x6de073810f01e2 0x15a03dc07b024d))) (q (q (w 0x49e28085430b86 0x294a782c5770df5 0x265c4ee4f078b56 0x3c2e3568d449e13) (w 0x3c36119822b07e1 0xc0c2c98ec90ce1 0x193c34d87fd0b6e 0xa1c173867e8ffb)) (q (w 0x14ec27086210b42 0x2b8c232835b01ce 0x12d431b89cb13d2 0x231c2db8bae9d93) (w 0xce25d7c16902da 0x3c3e00880150016 0x27826ddcdbb0e69 0x363a788ceab01de)))) (q (q (q (w 0xac42c44d8f8c6e 0x9b4341877b1e27 0x894527879d0f32 0x46c5bc86eb0de6) (w 0x13aa341c07102f2 0x18dc3204f158f32 0x2e5e0bc8b969e2f 0x15246c74f1980e2)) (q (w 0x4526c7c30b053a 0x293c43049e193c2 0x3bc6cc86eb0f0a 0x5e466e888b1d56) (w 0x117c4d68993134e 0x3c0c18b48618a3e 0x3ac74e82689b33 0x30dc59c4e9d84a2))) (q (q (w 0x1e6471a82690c0e 0x1ba43798a4f13d2 0x366261bc1790dd6 0xac415e8c571302) (w 0x315c35e4f0382f2 0x170413682eb149e 0x26a403286c71e06 0x25344cf8c370236)) (q (w 0x30de0bc8e9d096a 0x1b1c196832f1571 0x2de4781805f00ca 0x30dc11b8a7f042e) (w 0x30de25a81791d3a 0x26047318a571c69 0x3a746cc86c705de 0x295e032805f096a))))))) (q (q (q (q (q (q (w 0x3c0e4c08f070e41 0x278622580eb13c1 0x260478182b116e9 0x19452b81710d8e) (w 0x12d44f0823700be 0x1d2c550887e96eb 0x3c1e4c782370de2 0x3c6e15882bd1e05)) (q (w 0x263c7838b750235 0x218461b89411316 0xbc443648618a3e 0xaac472801f1b32) (w 0x27064e08114803f 0x1b1a021c0f10086 0x23744678f1b003e 0x7e47082ab11ca))) (q (q (w 0x18344dd87eb1189 0x1fac788886c8fd7 0x8ac1868e630d8e 0x238446e88cf003e) (w 0xaac02188e513c2 0x5fc0ae401f88be 0x36ec3f5ce1304da 0x7c6ddc5c105de)) (q (w 0x239446e88cf0086 0x3c6a00fc45f0556 0x26042e040439dd6 0xaac00f8b2e9e0f) (w 0x117c34c886111b2 0x21865278d00803f 0x340618b821115dd 0x294c3a18efd0491)))) (q (q (q (w 0x21ba124c4b5062e 0x1941248efd85e2 0x240447e823700be 0x240425a89e1165e) (w 0xe1c00f88c90d32 0x259200fcd8f1e2e 0x215278bc98f0d06 0xafc0388f1b894e)) (q (w 0x8dc0bc8a7f16f2 0x3b8c25b887e9e3b 0x3c7678e895d0832 0x3c8632e8f1f9e2e) (w 0x21b2791c9810625 0x3c963cc86f31d56 0x10647928ced10d9 0x3c8446988e11e4b))) (q (q (w 0x1bbc2d081409e43 0xd6c08d819309c2 0x2da403884190d9a 0x23f446488ef046e) (w 0x7e6c7801f1e42 0x21820a0ce871305 0xc5c1da87450af6 0x10c4c084bf098a)) (q (w 0x24f44c386c70d92 0x29fc15e823712fe 0x2de402f80650932 0x3c8611b81791d3a) (w 0x3c82793ce8712f5 0x18dc0a08f271422 0x3c8635786408283 0x3c844ad4f279306))))) (q (q (q (q (w 0x3ca40388b789e53 0x25ea795c23702f2 0x5047954f2d9e42 0x50631b8f2d1e4e) (w 0x23ca795cf2111ad 0x7c79581411e42 0x3c7a00fc6371b1e 0x234a0a0c65d0a9a)) (q (w 0x504470854d1e4a 0x3c7e038843c8283 0x23f4464854d11de 0x12644c141418282) (w 0xafc0388e409e4b 0x3c9411b8a7f16f2 0x12644bd4e4182f2 0x5042a68e411e4b))) (q (q (w 0x3cbe24c88d69c83 0x23ca720c1411c82 0x5047208f318932 0x66a00fcd8f003e) (w 0x175437241418082 0x21844f48bdf04d2 0x1c3c3868717149e 0x5040df4e4182f2)) (q (w 0x1cf43828e4116be 0x366417781cf0e32 0x29fc77f82b1057a 0x5026ccc23702f2) (w 0x3662720c7190e0a 0x129c40d4d99896a 0x29fc799c2bf1dff 0xaf41088e409e6b)))) (q (q (q (w 0x12644194e418562 0x20d479a883c9e6f 0x363c00f88251046 0x145200fc30b053a) (w 0x363e1a686410cd6 0x1e6471a8d411259 0x1ba43798a4f13d2 0x46c17582ef0dd6)) (q (w 0x2dd625a8b7514a6 0x150c31485011b1d 0x1bcc3cc8abe9e73 0x13aa79dc11b157f) (w 0x46c37987991db6 0x1b3279ec96500e2 0x3ae611b8b691d72 0x3c6a5bac23716e9))) (q (q (w 0x29bc2354f3f857e 0x3cf411b8eb91e7e 0x321279ecf391e16 0x2b1428c8c8586b6) (w 0x1bbc0c9816f16ca 0x140408d86cd16f2 0x3c9c11b80710a86 0x3cf479c8f291e16)) (q (w 0x3cf600f85430c52 0xbbc3638e6304cd 0x19fc07880670c0e 0x27a408a811b0cf2) (w 0x1e643c686f3168a 0x239415584ef13c2 0x3cfe46e88cf08be 0x3d0624984a31cbd)))))) (q (q (q (q (q (w 0x238420c8f3f024e 0x20ac4698f0b0b42 0x18a42a18f2b1b1e 0x3cae00f85011e7a) (w 0x3c2c4798eb911f9 0x150c6c78f2111de 0x140479588c90c52 0x33b440e4eb9803e)) (q (w 0x17843e58a1f1e57 0x33ec11b84190b42 0x20bc7858833107a 0x18a42a18d8f1e42) (w 0x7c2808eb91046 0x39de73b84ee803f 0x2d144f48b8b04d1 0x12d427587990f1a))) (q (q (w 0x17545ef4b8b82f2 0x2bbc37d87171d96 0x19436387090336 0x16ac0bc8b7900be) (w 0x17644308abc8337 0x20ac27e819b0bae 0x147c74e8b8b0b42 0x5e425a891d0a9a)) (q (w 0x1ab4497865d1412 0x18a42a686410d62 0x1904358892711d2 0x66e314801f0a9a) (w 0x1ff408d8abf1265 0x24bc44d890300e2 0x3cec48d45d79242 0x225c48481fd00e2)))) (q (q (q (w 0x7f62eb828b122e 0x2d0c27784ad0e15 0x2d943cc857b1526 0x1bcc114886116ee) (w 0x46c5bc86eb0dde 0x249c038841902f2 0x24222ebc9211256 0x175c1458abd9e3e)) (q (w 0xa2c47441fd83fa 0x7f60fe8b8b91ce 0x1dec127820b0b11 0x2ddc3cc82691526) (w 0x1bbc3798a4f10c2 0x1c408d8b790dd6 0x19744b2898f02f2 0x3ae617e868e8b13))) (q (q (w 0x1e643798e6910f1 0x3ae44b484b509d6 0x124c25188551d82 0x2af43588f1f094e) (w 0x326a2c4c5890bae 0x23f403884190ece 0x7f42a4858911de 0x66e314801f0336)) (q (w 0x7f632e89ff1605 0x24322c4c4991249 0x162414585d78932 0x4520cdc01f0336) (w 0x3bc2778589936a 0xa2c4664767896e 0x1d9c4394abd9196 0x7f449789210832))))) (q (q (q (q (w 0x18a42808d8f0a86 0x2fa467f4ecb8a86 0x326c25584b51236 0x242403884190ece) (w 0x3c2c765828b122e 0x14042a181fd1b1e 0x18a400f8abd0336 0x7f614588288337)) (q (w 0x7c0cd8be9904e 0x66e50f8d84803f 0x13ba423c4a7108d 0xcbc57143e387c6) (w 0xfac1b64c9b865a 0x124c2518da49d97 0x3bac18b4f3b9d72 0xdb2775c9810626))) (q (q (w 0x14321b6c46707d2 0x9a42bd860b0682 0x1514556446790c2 0x3bc4374f3d8a02) (w 0x14c42648bb69e7f 0xbe60e782f8976f 0x2c0a7a1c28d003d 0x26dc08a4f458a9e)) (q (w 0x1a6448d84b51722 0x7c7a1890d1e8a 0x2dbe5b786ee9e87 0x39ba7a1c4991e85) (w 0x129c7a2c4930946 0x3d2611989809e8f 0x62628081891511 0x168427089db16f9)))) (q (q (q (w 0x18144dd867905ce 0x272c31b84b51d92 0xb0c39049bb93d2 0x3d2418c49db8566) (w 0x32443b84b7d8626 0xfb4232891f0892 0x21c21f6c9cb096a 0xd1c72b4c918992)) (q (w 0x2df40e68e629d93 0x99a0e6c6c71dd6 0x3d0c7514b7d849e 0x10e41d8401f803e) (w 0x3d0e06987d29dd7 0xc627a4c6291e41 0x3d2e15e826d03ce 0xe041ca80051dd1))) (q (q (w 0x2b1429b835b07fa 0x18a44bd85010a86 0x2d146f54ee9870e 0x3d3e11a81be9e9b) (w 0xf0c00880150665 0x7327a8c35706a6 0x3d4e06080c900be 0x7320cfc19f1375)) (q (w 0x73606080c901e2 0xe641cb833d1d2d 0xcb419784628733 0x1841b189c2865f) (w 0x2f4c1778dd29d2f 0x102c67e84491a82 0x1afc7114dd3896a 0x3d561e383949c47)))))))) (q (q (q (q (q (q (q (w 0x28b4038805f1d95 0x3b7a765c11908d2 0x3c474b4edf81e2 0x21340cf88589d2f) (w 0x2ede5db887c9eaf 0x2ad27acc28d10e1 0x21647ab8f5b896a 0x7c0638f49094e)) (q (w 0x2f940df4f498a9e 0x1bc45bb874b17cb 0x2eda7abc1190dde 0x2ede4f489cb0932) (w 0x150c0df817912f5 0x64c0bc8ee89ebb 0x3ba646b8737037e 0x3ca479c8df91e59))) (q (q (w 0x2b54774cf5d1dd2 0x43c0e68747155e 0x24f4314801f08be 0x3ca646b823712fe) (w 0x1c343b08f531dd1 0x8dc7948bb70e86 0x25fc4c1892511ae 0x7c22f8499127a)) (q (w 0x2ede7858f490c52 0x3b2a774c2371ead 0x27a406080c9136e 0x129c42489cb096a) (w 0x288a794c0c70a3e 0x238446981cd0832 0x288e25a88cf119a 0xcac3cc874d0399)))) (q (q (q (w 0x12d420c8ac309de 0x27a43db8879021e 0x13ba796c0ef096a 0x1edc50f877b1ba6) (w 0x5c47914dd3896a 0x1d2c38a8c7f04c6 0x1b1c25a87b71ba6 0x32406086bf0e0a)) (q (w 0x147c796894d12ca 0x43c07889e91396 0x31fe253884e84c7 0x1edc0638a2304c6) (w 0x98e79484b513d2 0x260456a8171036d 0x734124874705d6 0x3c406486c7046e))) (q (q (w 0x326c6d48c7f0182 0x26ec13e828110da 0x3bc13183870a9a 0x272c4f487b71e52) (w 0x3d6c25a80c70c52 0x2edc7a4801f053a 0xa2c48641b79e16 0x9261458a86839b)) (q (w 0x922131c28b1211 0xa2c48b4249818e 0x7c12481b69447 0x926253884a836f) (w 0x23e41f68ee11459 0x27a44e584b511d6 0x1e3c3c6879d1e7e 0x31425a841909de))))) (q (q (q (q (w 0xfb624c88f30492 0x3c0c76580f11179 0xacc37989cb13d2 0x32543cc878d0586) (w 0x2324474823709d6 0x1534320828d0d62 0x2fc06283ed11de 0x23e4314851f0492)) (q (w 0x126447984b511d6 0xcec59b424991ce 0xc4c1758c5687db 0x3c2c47e4bb78632) (w 0x6dc00f824918ff 0x9261088ed8836f 0x2f92765c0711dd1 0x13ba5f2c74d0e2e))) (q (q (w 0x1dac3cc8b4308c2 0x106411b8ecb17ca 0x6dc60a4ecb80e2 0x216276cc01f018e) (w 0x322c08c4ee1894e 0x12dc03884191dd3 0x210c424885501de 0x3c8e06384a710c6)) (q (w 0x3c8c2a48baf0ff9 0x1264063828d1dc2 0x3b6454386991a6e 0x2ebe00f80c7036e) (w 0x124c76cc4a31ca1 0xa3413a88c89e47 0x13bc3cc86f311ce 0x1a6469b88ef0832)))) (q (q (q (w 0x21bc25b80ef1202 0x2ebc24c88f3036e 0x11920dbcbaf18fe 0x58c0664c7f8892) (w 0x1b0407a891e819b 0x67c3c68f2a9e53 0x126441984190a9e 0x11a40228b24833f)) (q (w 0x1192031c36300c6 0x2c9606688690896 0x2f7a591c0291645 0x2c9453482bf1b26) (w 0x272c4f4806310d2 0x2c8c20c8eed096a 0x106425a8a43046e 0x67c41181fd107a))) (q (q (w 0x209441e84991066 0x209c0db801f1082 0xafc64a401f836e 0x129c411881b046e) (w 0x20a424c8833051a 0x20bc4138d370d62 0x12d4412883d003e 0x6dc42084991066)) (q (w 0x1a7c79d401f9e16 0x8dc777419f8c5e 0x15243fe48698832 0x20a47998869107a) (w 0x2084146819f1046 0x209c34c8d37105e 0x126441988251582 0x200200fc1b7003e)))))) (q (q (q (q (q (w 0x1ed20cfc2370476 0x2a9413647b587e2 0x3ae2534c1bf0ffb 0x362c6924aa58c66) (w 0x2c8e2c5834d0aa6 0x304a592c4931cd9 0x27ea6c5c26d04a2 0x39a478886eb149e)) (q (w 0x41c71e4d93818e 0x74c0b58169112e 0x2860508114820f 0x293c4e589e304cd) (w 0x345471ec6eb0dd2 0x38f408a4eb9818e 0x3bb61118aee9c7b 0x70a4b1c41112c5))) (q (q (w 0x18920e1c2d705f6 0x5ac0b683c3089e 0xbec2c98c9685af 0xaa20e1c6270386) (w 0x2c0088907066e 0x193c16b84df002a 0x129c6f842a99cda 0xbee14782a7060a)) (q (w 0x2d144e58e110ae5 0xafc68387a50f36 0x232c426890902f2 0x174c77d8eb11222) (w 0x129c473855d0abe 0x12ac17d8c970aee 0x39b415485bd19de 0xa3c2a88493013a)))) (q (q (q (w 0x139c22f86411e16 0x38f2154c4a30c4e 0x21dc06380ef096e 0x5400580111b4a) (w 0xa7416a84931e8a 0x189c25182d70552 0x189c6b982af0c9e 0x44181878a85ab)) (q (w 0x124c73680150016 0xb5c16a8c970b26 0x189c32784e708be 0x7ec2fe42d58946) (w 0xa9c6cb81fb8b26 0x33bc1fb86270d1e 0x213216bc2d50b7a 0x7ea17dc903057e))) (q (q (w 0x117c59241fb87ee 0x41a26fc62709ce 0x2184375410788be 0x243c0778d15018e) (w 0x21c441388cb109a 0x325c2bb838b05fa 0x129c14c8107059e 0x41e26f82ff0616)) (q (w 0xb3e0e881d50609 0x37aa17ec2df0b35 0xc160638d1516ba 0x2b8a26fc28b1195) (w 0x272c2b9859b8c1a 0x241e3d2879b168a 0x278a68ac28b104d 0x3bc37483051396))))) (q (q (q (q (w 0xa2c4264d739cd2 0x21c26f8cd731b2f 0x117c66e8df10516 0x37c4145890e9be3) (w 0x19026f8c4df1a2a 0x36dc4844e118aba 0x129c6f84e6d90e2 0x80610086409be3)) (q (w 0x37c614c8df10aa2 0x36ca5b7cb6f0235 0x82c3934db38c5a 0x21046db89689ddf) (w 0x11fc5494f119116 0x3b1c08d4f2b9782 0xafc796c0c71d8f 0x294652883969e73))) (q (q (w 0x32a279dca4f1189 0x39b44654f498aa2 0x3c2c4884e6d8512 0x189c7088e6d0512) (w 0xa445684e6d953e 0x3d4e696826c95a3 0x18cc05281fb1599 0x1c46be41fb8b7a)) (q (w 0x5ec19f850c9eb7 0x3d7e21283ae9ebb 0x3d8624984a31bc9 0x346e2e482ff1a35) (w 0x3927b1c4491bcd 0x5e479c4f658162 0x3da616782fc9ecf 0x189c3478295051e)))) (q (q (q (w 0x3db614c8d149ed7 0x3db4538ca711051 0x3dc6147890e9edf 0x1e221e1c3c3066d) (w 0x13247154f738c1a 0x129c05282fa9c57 0x3dd61578a310b26 0x3dde27584111be5)) (q (w 0x3d3a7bcc225062d 0x132443e4f4f80de 0x3de61778f789ef7 0x221a120c24103c5) (w 0x18141f94f7d9afa 0x3cc79443f38f56 0x362c3f047ab923e 0x15ca48fc1790ae6))) (q (q (w 0xcfc5904d8b849e 0x1944424f2980d2 0x2f660328bd89eff 0xf8a7c0c0650a25) (w 0x37aa1f1c9e91396 0x398c6c54f839826 0x394c5af8cf91af2 0xb0c11683189b17)) (q (w 0x19e410a85b09f0b 0x19e635d87508b63 0x3e1e21884271cbd 0xd8430486e308d1) (w 0x12dc43c4f899362 0x35062d18d409f17 0x112438385650ee1 0x272c4d88f890c0a))))))) (q (q (q (q (q (q (w 0x1c1e4f487b714b2 0x3e262b48c1f1329 0x37ee2b385691bf5 0x2f0438f8213196d) (w 0xd1265bcf89183e 0xe3e1cb838f0042 0x2ffe4388bff10e5 0x1b227c4c4271b05)) (q (w 0xeaa7c6c0c90182 0x2ab21d5c55b069a 0x7c41b4f8f8ab6 0x3e4e00583369f23) (w 0x3e560b3816d1f1d 0x26c27cbc361166d 0x272c29884c90c0a 0x112c07b44c993d2))) (q (q (w 0xfb61b083ec81ef 0x21ba298c2eb168d 0x3e6e0388f999afa 0x21f27bdcf7b07e5) (w 0x22143ab4f9d9afa 0x3e7e5ec8119068a 0x3e861d8804f074d 0x2a7d1c2bf0625)) (q (w 0x90a7d2c425085e 0x324363424380ce 0x3c41b484689f4f 0x31e62258c789f53) (w 0x25261b08aff1291 0x260a7d5cbf71299 0x287460c4fad9ef6 0x3ebe0e383b09833)))) (q (q (q (w 0x1c2435f88bd1731 0x2e6436347098e0a 0xfcc49748bd917a 0x2e6625a89291242) (w 0x197450489fd0d62 0xa3c77d49fd8d5a 0x23841f988e49df7 0x117c46b88db0556)) (q (w 0x3b9e7738d069f63 0x293c56a87c71b15 0x1d143a387490e4a 0x21a418c84b3095a) (w 0x3da6c5c2370832 0x26c42348c3100d2 0x132470d830d037e 0x241c38b89cb14b2))) (q (q (w 0xd840bc87a50f36 0xd8455d4069896a 0xbac17788d081ef 0xf842e08449192a) (w 0xbec72b80bd01ee 0x185425384a308ba 0x1ab4249833b0c82 0xfcc03489170a1a)) (q (w 0x246c27f8179096a 0x239c4658909121e 0xa3c655890d1222 0x3bec185810d02c6) (w 0xaa635682a8861b 0xf8464a84490f65 0xbec72b80f781ee 0x341c19e84a70946))))) (q (q (q (q (w 0x246c25a80690a7a 0x232c48481790552 0x3ac4486891111ce 0x174c08681630cba) (w 0xc342b1828f0926 0x21ca154cefb0616 0x41c186c8291b6e 0x41e55e89fd0552)) (q (w 0x2442264c1cd1249 0x41c2e0c9290516 0x37c418641078992 0x245c714891a861b) (w 0x24cc714892e8f67 0xaa418687b30516 0x13240838abd13fa 0x98c49041078b82))) (q (q (w 0x21ba083c107061b 0x23cc47788c91b6e 0x41c468c8f7104a 0x3b0c64b41078552) (w 0x189c22f82d7164a 0x272c52c894885af 0x184033878d120f 0x25261b08acb09de)) (q (w 0xb5c4708419198e 0x223c41188cb09fe 0x27f618588d9119e 0x2bcc15f88471ee9) (w 0x16f41738acd0956 0xc2c31382d50d1e 0x3b9c2bd8d8a85ab 0x3ccc41e81790832)))) (q (q (q (w 0x2af60b188351072 0x1c41b089bd1595 0x3b2c5b449bd9b6e 0x2af44de8edb164b) (w 0x3c724dec36113fa 0x266446d88371d96 0xaa408382d5137a 0x1c47b38ee085ab)) (q (w 0xb544bd88d71066 0x2ad216ac1070552 0x13fc4a484110e0e 0x233c41182ab11ca) (w 0x1c1e22f88db11b2 0x206c6d282bf01ed 0xcf425384930946 0x12d40348d070a1a))) (q (q (w 0x20d442084ff02f2 0x341a034c65d02c6 0x1e6c18983171e26 0x6540bc8e1b0e86) (w 0xd8456584111e56 0x21447b140f780e2 0x3c4410b84a71576 0xd84565840b0822)) (q (w 0x3240608f6702f2 0x65c32e85d30d06 0x117c66e80711e56 0x174c0348db710fe) (w 0x1a0e253885c80d3 0x20dc0bc80711e72 0x1a638380691312 0x1c1e4208e291079)))))) (q (q (q (q (q (w 0x2c9432e8da91e2d 0x30da4a4c3610e0e 0x267441b89991d96 0x1a47d889491312) (w 0x3a4423f81be80d3 0x11fe2b18f27046e 0xd840388e2b10f9 0x25f446b89871066)) (q (w 0xaa408382d500d2 0x1a64356870680d3 0x315c555872285ab 0x1b1c17589811cc6) (w 0x12d406080c901ee 0x25344cf89ad1e2e 0x1c47958195032e 0x1a647d88b25131e))) (q (q (w 0x19741b082d50d5a 0x3de03482a9020e 0x26744cc8ecb1b31 0x236c41b86990d5a) (w 0x41c07b89951312 0x261a07bc0690552 0x1a64356862d08fe 0x2434419817900e2)) (q (w 0x3dc4be897b11ae 0x1a6154810700d2 0x3c6a07bcdd510f1 0x31c78d42d59ece) (w 0x1b1c7318f0688ff 0x295c74e8225045a 0x258416a806508fe 0x12d44178179126a)))) (q (q (q (w 0x270a16ac95b12d2 0x1c1e078805f06d2 0xb5c4b484b505aa 0x256c41788a50616) (w 0xb5e23f8f1c85ab 0x304064857d0a61 0x2dd45bd8a531c42 0xb5416b896488ff)) (q (w 0x2574469895f1212 0x1a44ad82a9105e 0x8dc23f42d5820e 0x25a44b284b50b46) (w 0x5e416a86990d5a 0x258449a88d3105e 0x1a44af895b12ba 0x2ae2034c2a9020e))) (q (q (w 0x22141da81078892 0x2f9c58f40c5818a 0x1e6460f82eb0e46 0x1bcc52c8e1b16ee) (w 0x31408d86e90dde 0xaa403488d085ab 0xaa6715886e80d3 0x2a7c034c49900d1)) (q (w 0x4347368f1085af 0x244c16a884c88ff 0x104420589c3120a 0x1c41b084b51596) (w 0x1a4253847f0512 0x11fe144890c85ab 0x2b4416b8a9905aa 0xa2448742d580d2))))) (q (q (q (q (w 0x245a16ac06905aa 0x232c038890d16a6 0x1a416a828905ae 0xb5e35682d586c2) (w 0x1a6423f82890f65 0xb5603482d505ae 0x244216bc40b185d 0xb5616a80690512)) (q (w 0x1a2298c2eb1489 0x1a624c82d51932 0x120216acabf0231 0x19d46bc844b025e) (w 0x18c7948e530d82 0x2abc3e3871d062e 0xb0c159874d1396 0x1e343c887930b56))) (q (q (w 0x13bc73b88690f32 0x8dc5b684b50832 0x16842558e7680c7 0x18bc3278e0b179e) (w 0x37ac7ae80cc825f 0x181c3018b450f3a 0x1e643c780f501e6 0x33667688af15d2)) (q (w 0xbac0a082bd12e5 0xc5c0df8aef0632 0x1d347bc871702f2 0x2ce43258c2e81eb) (w 0x5063a689e91ef2 0x1e643c6833d06ba 0x12d42778ac31596 0x1e640a0878c8b57)))) (q (q (q (w 0x3de44ed83128283 0x2f9c11282d68c5f 0x6fc391877b09de 0x1d2c4f48ad5143e) (w 0x18ba16bc7430e8e 0x5045f387251302 0x12d42d5840b0822 0x5ec6e941419f0a)) (q (w 0x1d2c16b89cb13d2 0x50403884b50e86 0x3ac4878913109a 0x1a20a0c90500e2) (w 0x6fa16bc6ad1a8a 0x8dc5908e530a0e 0x1f1c5b28b770832 0x4bc3a48a488a0f))) (q (q (w 0x246c20c82370a0e 0xa240388917121e 0x13bc5e6812e8b57 0x210420c82371582) (w 0x2a6400f85ab107a 0x7c16b8c99003e 0x1a400f847f00d2 0x129c7b58f60825f)) (q (w 0x362a2d5c2d70616 0xafc20c82370c76 0x3d1476080a90e82 0x2c0088f411ca2) (w 0x128c7b58c2b002a 0xa5418584a70926 0xb5c2d5810d02c6 0xc6451385728b57))))))))) (q (q (q (q (q (q (q (q (w 0x16ac48d462f857e 0x3aba097c12f051e 0x5e410b884d00c6 0x16ae0868163096a) (w 0x23bc31dc0631095 0x4340b185ab11f2 0x216c15f88688b57 0x16ac4ae88f50ceb)) (q (w 0xa3c4658917096a 0xb5c253851f003e 0xb522d5c12f00d2 0x206a0a0c0710282) (w 0x20f441a883900c6 0x18c42642d5905e 0x2414484890f1226 0x1ecc0a089648f67))) (q (q (w 0x2a640a0c90505aa 0x147c2d582950512 0x1a416b84a7025e 0x1c4423f801e825f) (w 0x4be034812f05ab 0x1a2179ca5d05e5 0x50448d42d585aa 0x7c25382891196)) (q (w 0x50634c80690a3e 0x1af223fcdd5110d 0x1af615f85ab8fc2 0xafc35e833d1b15) (w 0x269c43382371202 0x210a35ecb5b16ae 0x5e410b8063019a 0x106425a810d02c6)))) (q (q (q (w 0x11fa031c4b50cea 0x85e43180cd857e 0x18ec47e406380c6 0x1af403188f511f2) (w 0x58c34c865d094e 0x37544364063821a 0x2e9423fc8e5057e 0xa5434c80631192)) (q (w 0x4bc16b82d50282 0x18ee147890880c7 0x215407bc2bf01ed 0x504031863a8ceb) (w 0x18e16b812f05aa 0x1a40318ad1003d 0x18e24c80631df6 0x37ea034c4d51521))) (q (q (w 0x2bda097c99f0832 0xe444cf41418582 0x159c34c86a11346 0x5465242d58ada) (w 0x136423b800b0022 0x594422844d1a72 0x323a16bc0bd018e 0xd3c1ab84951a7e)) (q (w 0x217c226845d1a72 0x40c41c8741018e 0xe4605e80ff0202 0xe4416b828f1071) (w 0x25c431c828911f2 0x177a1c8c9a71226 0x159c43087c3046e 0x152465446bd8ad2))))) (q (q (q (q (w 0x24ac35e899f0f67 0xb5449546bd8516 0x1af44c58d470516 0x269c489828d11ba) (w 0x1af414488f88d7b 0x2a421c8c9130722 0x265235ec4d50c72 0x1a1c69b43918722)) (q (w 0x32fa343cc111bb6 0x5e460d87a10fca 0x267a457c56d0ace 0x352c1c182370aba) (w 0x1a4c4d183fd161a 0x11c46a7828319fe 0x18e42b685671776 0xa3446e86a309aa))) (q (q (w 0xa2c495828911f2 0x1e9416b8f4c91a3 0x310c60d824d04fe 0x18e44c5809d02f2) (w 0xa2447c828d11ba 0x1bcc5f2811a85af 0x106411b8c010f9a 0x15444b0899f00e2)) (q (w 0x22bc4d149498aae 0x196c4a4898b05ae 0x23e449582d5089a 0xa34144828b11ba) (w 0x244c4b889a70a3e 0x25fa16bc8390722 0x234235ec9130d7a 0x18e46a6851f08da)))) (q (q (q (w 0x25fc35e891309aa 0xe444d3897105ae 0xe46147891285af 0x32fc49542d785ae) (w 0xbc4441446d91f2 0x1f5a33dc9e90cf6 0x19ec3ee46bd8b72 0x15a42b685670cbe)) (q (w 0x1264145892b1346 0x50233dc91305ae 0x12f4441414185e2 0x39c2558c548faf) (w 0x18e4226847708e2 0x3412468c8dd00e2 0xa3446849498832 0x25ce6a187b691a3))) (q (q (w 0x26f62b6856713a9 0x27f62b5856912e5 0x10642778b4d025d 0x27f44ca8f0b133e) (w 0x25843eb89bd1346 0x1f5e4b088d106b6 0x5e45008a5b1835 0x8dc59948d18ad2)) (q (w 0x204403e8db8937b 0x1ab44d18b0d046a 0xd444de8641133e 0x24ac468898b0aae) (w 0x159c146828b11ba 0x18e42b585690ada 0x20461ba899506b6 0x1d046f484ab12e5)))))) (q (q (q (q (q (w 0xdd41bb89951022 0x20462b5856906b6 0x1edc3f789cf0cbd 0x15b42b384710956) (w 0x25ce22686391022 0x2c22e83f71be9 0x1d04251834f0926 0x268c2268c6508e2)) (q (w 0x204431c8b0512e6 0x25fc14488f90fae 0xb5c1c888390cf6 0xe1216bc91312e2) (w 0xefc24183c11bd2 0xec4254804f005a 0x187c2f78d25074e 0x2ab4745851d02da))) (q (q (w 0x12a21c8c34d1e7a 0x187c22785150b1a 0x7e233dc34d1a4a 0x7441db842f0ba2) (w 0x6ac18482868ba3 0x2c40e8858f19e2 0x3940c6800d04b6 0x1a8414e8391006e)) (q (w 0x6320d5c67b069a 0x3a6428a80370b1e 0x19ec1a681ab0c26 0x59444883848357) (w 0x12a41df8483090e 0xcd422880b1016a 0xe9c1d88081009e 0x19ec1a685ef0b1a)))) (q (q (q (w 0x11d2184cf950d66 0x10bc00a83850906 0x2c41d683b107ea 0xa6c07281c7001a) (w 0x1474309861f030e 0xc2474a8cf10a2a 0x61e359867b069a 0x2d1453582fb04d9)) (q (w 0x243466e84ed0f32 0xeb41d883770812 0xa3c06881250672 0xdc13b81ab021a) (w 0x1a8428a851d02de 0x19ec05e834d0d6a 0x232a068c1870d66 0x32fa092c319046e))) (q (q (w 0x1acc4d541878aee 0x24ec55141ab930a 0x2434351891b10e2 0x2a5c3f6828f1232) (w 0xe465938e488613 0x30c28b85011222 0x994133816f02ee 0x15fc30386030c8e)) (q (w 0x199c3318c0b0aee 0x1d1452c8a4f139e 0x494455890f0e86 0x246c3508917145e) (w 0x213448c88711baa 0x4963f688cb1226 0x49233dc57912a5 0x18fc14d810d02c6))))) (q (q (q (q (w 0x4961848a97051e 0x2b4a1e8c3d10121 0x5b431248118c26 0xdbc238495382d6) (w 0x2a4c10581be92e7 0x30a24dec17900e2 0x14ac04e49fd8f3a 0x251e4a38dea944f)) (q (w 0xcda4b9c4d312e5 0x25cc0a28de9016e 0x134c31c842306de 0xfd40088382828b) (w 0x295e3088bd692e7 0x41252dc2971195 0x1c46294a5d800a 0x12e42d4867e9523))) (q (q (w 0xd342ad851c8b53 0x40c0808332953f 0x140c74784629557 0x46400e8114957b) (w 0x8b41628574803b 0xb1415a875e8aeb 0x1fbc5de87f0957f 0x13fc48a85a30136)) (q (w 0xb2c7784ac18af2 0x188e3118d389587 0x2b463208d1308e1 0x1462574c2bf1ba9) (w 0xb046ea4b4d8a86 0x1bc18781be96af 0x191c354430f846a 0x2dd615d866316db)))) (q (q (q (w 0x17725b6c64916d9 0x8dc1254bbd964e 0x29f45ee8468979b 0x11f465b4bcf9396) (w 0x272c52c8caf0f12 0x1bac37483e50f3a 0x147c4e1811914a2 0x147223ec36109fe)) (q (w 0x99c0b78607030e 0x1e220c3c2c104da 0x1ba452789cb13f6 0x2f5e06381150dd6) (w 0x2f760b4816d0a75 0x3006454863506ea 0x30c626d84d91ca1 0x348a61bc6b31a89))) (q (q (w 0xa3c3c54c558aa2 0x3c00480131933 0x22c42a18e7e994b 0x59c0e9865d113a) (w 0x254a663c8bf02da 0xc42676c64f089a 0x1a642e64d058582 0x8dc3ad45cd8c4e)) (q (w 0xd8420c8a4a9a27 0x329665288209a47 0x5b40b4800f1b95 0x366649f8a809b17) (w 0x36e62bc85db071d 0x21aa6e5c4d51a99 0x18c46764dd385e2 0x193c34d87c899db))))))) (q (q (q (q (q (q (w 0x59c2c5851a8f93 0x154c556451b82da 0x36b26f8c16d02ce 0xfd41c14df59426) (w 0x224c64e82789bf7 0x5b40b382e0993b 0x382e7408dde85c3 0xb8628b82e10b39)) (q (w 0x24710c28d0f15 0xc5a736c013001e 0x35d611b8b431aea 0x39fe3c38ced118d) (w 0x382a740cc051301 0x12dc4354e8f9a26 0x3c00480131cfe 0x39fc25e886a9cff))) (q (q (w 0xd6c6ba875a9cff 0x4c29b853f0a9e 0x5b40b4800f0012 0x153c7474e91994a) (w 0x3a3e00780090026 0x3a3c33f8cab118d 0x19fe3148e910b42 0x26c4747cced0f0d)) (q (w 0x189c3278953088e 0x19fc3cb8ce1118e 0x13bc3c689cb13d2 0x3c00480131cfe) (w 0x344c18b467f8832 0x3c00480130526 0x1e643a68d9b1126 0x19fe57e867f1186)))) (q (q (q (w 0x224c670c2890f15 0x20ac342865a9a27 0x39fe226816d02d6 0x1d6c66380351125) (w 0x24009854f0a86 0x1a52663cca5001e 0x5b44158bdd1cfe 0x2f7a5eec62903b2)) (q (w 0x33b43e988c701ea 0x1d744618237006a 0x153c2a18cc70eb6 0x2400985d317ba) (w 0x22d465288b9001e 0x3d633f841908be 0x1c4283879315f9 0x39d42a1875b0eba))) (q (q (w 0x22d431480f51b16 0x5a400780090026 0x3d6652838702da 0x3c004801319c1) (w 0x223a5eec893116b 0x2f745928cc79c42 0x3c004801306c2 0x11aa5eec0f5194a)) (q (w 0x1d6c03882371eae 0x4c143828d01ce 0x5a4007800902d6 0x230c160878b194a) (w 0x18ac6e988c70b9a 0x4c0048bdd0f0e 0x174c33f82e7001e 0x344c0ec80f50a3e))))) (q (q (q (q (w 0x3d600780090026 0x1e2c07a828b1135 0x3d600780090026 0x5b40b381d305c1) (w 0x74e16688a082db 0x37fc4a983bf04bd 0xb8622681df0c56 0xdaa33fc5a314cd)) (q (w 0x227e45c889f18a2 0x22e62928cb30a45 0x5b25eec7570681 0x14cc4624c518aae) (w 0x14ce0bf8a4f0f3a 0x1e2a462c23716f1 0x240098cb38516 0x7c6004ced801e))) (q (q (w 0xa244494d138a9a 0xa344474d8b8582 0x230c3b78d8b145e 0x3d44528c510eba) (w 0x3c00480130ba6 0x72c04187d49b17 0x2400982230476 0x72e0b48167001e)) (q (w 0x246768d8b0f15 0x32723eac013001e 0x327615782c1058e 0x8dc44785610395) (w 0x344a0e5c0f5114a 0x43407a88a5116a 0x362e0cd874a9a27 0x2400988771d1e)))) (q (q (q (w 0x12444f4e75801e 0x17842918525082a 0x27742d186031bc2 0x39d44638bd30b52) (w 0x1f54689879701ea 0x1f1c3a189e914b2 0x1dbc0e583170e92 0x33b400780090026)) (q (w 0x17346e988c681eb 0x1f5468980f505ce 0x4c2e98ced0ede 0x32940ec800f0012) (w 0xb84267825e81eb 0x18ac226895303be 0x7662698d4c8397 0x168c3228e790bbd))) (q (q (w 0x227466341df8af2 0x240098ced0ede 0x230c45a87d3001e 0xb8600780090026) (w 0x59c007816b1939 0x3d424d88ac82d7 0x5c0638c688a47 0x8dc45a87d30a46)) (q (w 0x1db40b685590eb6 0x5ac65285d318a2 0x1dbc46182e11162 0x3c004801319da) (w 0x3d607a88ad0932 0x11c20b6c23b0631 0x14fc3cb42e18c56 0x11dc07f878a8a47)))))) (q (q (q (q (q (w 0x3d419a8dca8a7f 0xa3408245a98c62 0x1a6432d45cd88ee 0x9fc08e81048fab) (w 0xce4312847708ba 0x3d419b83350666 0x41244fc64f0c62 0xa243188477175a)) (q (w 0x3d419b83350666 0x1ef46068c669163 0x11dc3c580e701fe 0xccc45887d30582) (w 0x1dcc3188337066a 0x197a44fc0f5113e 0x15e40c148b18afe 0x273c00e82651b46))) (q (q (w 0x181c38086f3168a 0x390c11b87990f1e 0x22ac64a84eb15b6 0x21dc3de87410582) (w 0x11dc25580e701fe 0x18c419b833508e2 0xee41de85a91bca 0x1f4c44f80f50782)) (q (w 0x18920c1c78b19c2 0xcdc19c810504fe 0x1dcc32780f50c62 0xcd423b810d0306) (w 0x1ef407a8631066e 0x168c29141839932 0x1d6c11b8a530b42 0xbc419c85cd050a)))) (q (q (q (w 0x11dc0c1877510ee 0xcdc17084ab0c56 0x14220c1c0f5066a 0x4340c1427f8712) (w 0xcd429f41838f16 0xee40c18da5066e 0x18ac07a83c1077a 0x14d410e85ce8307)) (q (w 0x17c45945238a76 0x6ec128824f1c7e 0x14fe0bc8deb15de 0x60c2d4c28b17f5) (w 0x3d41de83b90782 0x11dc14c81048b9b 0x60c5fd8337066a 0x3d41dc83c1077a))) (q (q (w 0xb820c1c5cd0c56 0x153465345cd89aa 0x22ce2ab8ad2913f 0x1b447228603128d) (w 0x1d742bc81790d16 0xce42e9865d1166 0xcdc22e80bd0772 0x39245ac0f50666)) (q (w 0x1dcc25389479932 0xcdc199845d116a 0xf0476080f504c2 0x22d607a83b9077a) (w 0xe9c1d680830881 0xcd419985d30ac2 0xee41de83c11d82 0x277645a875b01ea))))) (q (q (q (q (w 0x39404285610759 0xccc22e89dd0936 0x9847608337066a 0xee41de88b50eb6) (w 0x227a45ac0f50782 0xa243e9489f8c52 0x30aa45ac78b116a 0x27762bb857919e2)) (q (w 0x126c670894708b9 0x251e07a8333066e 0x1dcc32289dd13a5 0x18a4291854300c6) (w 0x1dd471484b50f2e 0xcd419983390ba6 0x60c62d8e21070e 0xef44a38de50832))) (q (q (w 0x22d407a83c10772 0x17742908eba93a7 0x1c44d48a931682 0x1bac38787630f86) (w 0x2f406c88610f7a 0x10640c18c5b0e82 0xee41de89471bca 0x5e445a80f50782)) (q (w 0x38843ad8ce10fa6 0xb3415c8e6f08ba 0xef419b83331142 0x1f4c07a83c10772) (w 0x15e4710875b19c2 0x2c942d4878a93bb 0x1e5c1b08e0d0f7a 0x27746158ad30a86)))) (q (q (q (w 0xccc19c85d30cba 0x316c4a38de5066e 0x38843ad88b50306 0xef41dc8ce10fa6) (w 0x38b22d4c0f50782 0x193c34c8d290a86 0x274c2d4877300c6 0x174c6708e21128e)) (q (w 0x60c62d83330672 0x3d41e083b9077a 0x46a0c1c8b5070e 0xb8a2b7c1190ade) (w 0xa9e15381d105fe 0xe9c17fcdbd15a5 0x22d606d845c8b53 0x308a4a3c0c10d7d))) (q (q (w 0x1472370c4ff0dc2 0x264c1a683b117d6 0x2b5433385770af2 0x2f843a28747139e) (w 0x239435989ad046e 0x2776316891a93a7 0x26b24e9c9d30c82 0x274c2ae8ef7145e)) (q (w 0x12344338e5d058e 0x274e47283870936 0x199c5d6ca0517c1 0x11725f5c2c717a7) (w 0x15ca288cd390a22 0x2ac652789cf1562 0x303652789cf1cc1 0x308e06081791d39)))))))) (q (q (q (q (q (q (q (w 0x241e0338061120d 0x3ba2615c713037d 0xdec35e4c5180e2 0x2404144891a98b7) (w 0x126c79c8866993b 0x1c448d828b1266 0x26ba663c8e502de 0x331c4b4849913a6)) (q (w 0xa2c48d49d39082 0x274c670c933198f 0x344e5f08b5a93a7 0x384477b8a7f1359) (w 0xf42694c3870c82 0x34436d81910032 0x8944d682a30d8a 0x2f84189865d0aee))) (q (q (w 0x368c50b83191f0a 0x269c694863f1a26 0x293c3a288e504c2 0x4ec09c8b450fd2) (w 0x5bc1368735147e 0x210443380c7057e 0x361444549dd93ba 0x360469d81909a53)) (q (w 0x10ec694897906de 0x2f8450b89ad1032 0xb0460687450f1e 0x125425289af17fa) (w 0x5bc67089dd094e 0x274c4c388e504c2 0x5941fd8bfc9033 0x39c24a84a508ee)))) (q (q (q (w 0x113479c811910ce 0x2ff6145893293bb 0x18b403886eb13ba 0x26bc1608c0c93bb) (w 0x2ff479c8867094e 0x1c40b789dd17fb 0x210440c896911ca 0x1c40b78bfc93bb)) (q (w 0x210440c896911ca 0x1b047bb84f097fb 0x46428980c101e2 0x2ff4375878f0236) (w 0x25544d389dd12f2 0x20644b488e500e2 0x246c4e989871082 0x274e1a68d8c9033))) (q (q (w 0x1e3a4eec2c11d8d 0x34a657e8bfd981a 0x382a4e9c9d31a49 0x8dc6824dbd846e) (w 0x206640588189a0b 0x292a5fac4ff17e9 0x1e9a525c4b30816 0x2d143f282650c0e)) (q (w 0x15e468387a50f42 0x374e3f48da29b97 0x113401d803708b9 0x382e146891a9bc3) (w 0x25ca40ccc9d1032 0x25ce27d848d092e 0x11dc24183fb1ea1 0x383631a844d04de))))) (q (q (q (q (w 0x18d429a840108e1 0xff420084729c5b 0x18402281189c8b 0x14e0298ca6808b) (w 0x1c4e03887131525 0x397625284950015 0x2bae31a837b15d5 0x398606382cd04d9)) (q (w 0x13aa0a6c4510299 0xf1c1a24e6f99ba 0x2fd60bc8bf4868b 0x2d3273ac4cf1b11) (w 0x273c0c34b4d8a02 0x22d61a788b4830f 0x155c692861f0a31 0x1ab41004e79869a))) (q (q (w 0x15746ce42018aa2 0x7a40f3826c9cff 0xa0c2968bb283cf 0x14b626a86910d1a) (w 0x330c5d9c2830d25 0x186c6b58bbb0b9a 0x1a8c3168d370a5a 0x24fc5e9452d89aa)) (q (w 0x23d42bc849f1d1f 0xff42ab88fd1ca2 0xa0c3498cc315a2 0x193c5dd85cd11fe) (w 0x18b430d8d6b0caa 0xa3446484d50d46 0x59224fc28b11d2 0x18b424f86910506)))) (q (q (q (w 0x127e6a584d50d46 0x2b461db83bf0951 0x321a5ddc5571afd 0x7c4784c87896a) (w 0xfdc2204d7f86ea 0x313c1b7800a9d23 0xfdc1ea8e50989f 0x2f1c4374e958906)) (q (w 0x3ac62468e509d5f 0x3b0621a842b1ca1 0x22ca761c28f11cd 0x3b2e3098497069a) (w 0x2a8a16cc2d90a5d 0x18ac6a64ee785e2 0x3bc61638ee69dd3 0x23dc77bc7ad17f1))) (q (q (w 0x3c4607f88e69e0f 0x1902789cc271ca5 0x136476c4f178ac2 0x189c76cccff0d1e) (w 0x35d278ec8ff0d32 0xa0c479847706b6 0x189c412829d093e 0x3b0c47482e71192)) (q (w 0x23f44778f1d0716 0x224c2a885590aae 0x23fc34c865b089a 0x33bc26d8e508717) (w 0x95c51885e50926 0x129c16782df05fa 0x23fc34c865b051e 0x129c7b442df8716)))))) (q (q (q (q (q (w 0x1a6432d829d0abe 0xb7e16f838b11fe 0xa0c3128a2708ed 0xdec2b142fd84f6) (w 0x124c7288bef1392 0xa5c0e1831b04ae 0x189c44982fd05be 0x23fc34c865b0c9e)) (q (w 0x189c76c838b089a 0x3c8a0e1c8ff0d32 0x23fc34c86270d1e 0xb7e14688e684af) (w 0x27462184471c8d 0x29ac147827b036e 0x23cc43788ff11ce 0x95c0e188f10932))) (q (q (w 0x12dc75441b791fe 0x23a42cb886f192e 0x1a3c55282e70606 0x224c24c8f2311e6) (w 0x6dc47386990c4e 0x6de47f81c311e2 0x239a0e1ca1f0f45 0x168412bc4e1050a)) (q (w 0x192c54a427b94ce 0x1d643a7871f1902 0x177c0ca8d7885fb 0x27a43e38bb90dbe) (w 0x1d2426184cb14b2 0xbc418b8a530e86 0x1ab4708431b846e 0x23cc13d8c488717)))) (q (q (q (w 0x3a1c2a68d7f11e2 0x6dc48088ff003e 0x1abc75e427b91de 0x338c18d88f311ea) (w 0x27a413d88f7126e 0x21bc17883170e86 0x18b41c588fd046e 0x240447f88eb053a)) (q (w 0x23a446488ef036e 0x9ee16f8e4b152e 0x2404714820111f9 0xe1c47f8063036e) (w 0x2a5c00f41b784f6 0xb7c47f81b711ee 0x130e25e886e836f 0x11c4073835b14a1))) (q (q (w 0x132e226862b02ca 0x12ac628894b1595 0x1b7e20c85e58996 0x113413d807111fa) (w 0x23c431582df1192 0x14072474f836e 0x22641c182731297 0x113431584771a5e)) (q (w 0xb40ad8032944f 0x200c1808e4b1eca 0xe0c20d833b07fe 0x1546fd8c35072a) (w 0x2d9403884e706b6 0x289c07382750dde 0x1d3c78582010926 0x232413d8387021a))))) (q (q (q (q (w 0x23fc0db88f105be 0x28c67b28c768067 0x1bcc3cc803317e5 0x124c51380e704ea) (w 0x11343a78f0b0402 0x9ec1c388ff021a 0x23240db88f10c56 0x3c44412403385be)) (q (w 0xce0db88f10066 0x11340198d2f1e45 0x6dc478862b11fe 0xcc25388fe8067) (w 0x1cdc022856e8067 0x23ac41280711026 0x1bcc46482370832 0x1f1455787cd0e2e))) (q (q (w 0x14245b181bc836f 0x10a42198e508403 0x23fc0198f3084f7 0x24fc585852e8067) (w 0x2404322849b1096 0x8dc2b1829d0a5a 0x174c1c38ec3035e 0xcc47a857911d2)) (q (w 0x142616f88c88867 0xc1a219c65b0866 0x127c480874f9dfa 0x1564464829d046e) (w 0x10cc6a3864111ee 0x23a43158ec30066 0xa742af8d548867 0x2a8a24fcec3093e)))) (q (q (q (w 0x240424d893f1dfa 0x23a421988fd093e 0x127e72584338066 0x23dc01982370e9d) (w 0x330c2e6474f9192 0x1354513c61b1ad6 0x2d8e2a88d4a9617 0x280224fc49f11dd)) (q (w 0x1f8c52c879f04fe 0x225213fc4ff0fba 0x2b044644bb986fe 0x189c5d5882a97e7) (w 0x5ec4298c469757 0x314425584ca82f7 0x154432044cb80e2 0x132a621c6b510a7))) (q (q (w 0xcec18044cb8832 0xbf445c4c81817a 0x178a17eca5913d2 0x122c3124ce38462) (w 0x2c405a84751aeb 0x35fe05c8624816b 0x2d422e84871c1a 0x2d62808635089a)) (q (w 0x393262dc63518b5 0x38367a88dfb8b1a 0x30441ba8e95074d 0x16262c484f09d53) (w 0x3b6665e8d710705 0x3c4603380610d81 0x272278ec4951ca1 0x15e45d44f2393be))))))) (q (q (q (q (w 0xf7c47b8d4711ea 0x23f440188ef0476 0x394413d8ec10846 0x209427b83d50812) (w 0x392c47486451d86 0x23ba1efc48d0066 0x123472884230866 0x392c1ea83df11e2)) (q (w 0xc5440143df89ee 0x3af421c88fd11ea 0xcc49f84f9189a 0x189c243869105ce) (w 0x13dc74a83df1202 0xc5672588e90922 0x1b2248c48d11e5 0x200c47782e71e7e))) (q (q (w 0x3b042118d6f11fa 0xf542488e5104f6 0x209427b8e4b11d2 0x23cc1ef89011d86) (w 0xfe41fa8f2280db 0xe1c6618d4a84f7 0x124418a88ee8923 0x121c6b88cbd0d1a)) (q (w 0x1b4478827b1ca2 0x13dc1ef89010c4e 0x1b61ea8e9511e6 0x17a421f854d1abd) (w 0x121c6a486270d1a 0xf5403684e7077e 0x324c3c643159d2a 0xf7e25e82f109da)))) (q (q (q (w 0x2404204843f90de 0x23a40368033062a 0x3b0c41243159c96 0x3b7c2b788128923) (w 0x23bc28484f780e2 0x12a409b88eb084e 0x1e4455787990de6 0xfd477488f109e2)) (q (w 0x12442048e951ca2 0xf5403684e7062a 0x232227cc0330cba 0x23bc22184f70abe) (w 0x1bcc254813711d6 0x13c43c88aaf0f32 0x39441fa8ee911e2 0x19741ea84e7062a))) (w 0x1b424884091d2a 0x4438066 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,153933305790469),(15,1139537711398584407),(19,1333091880732368901),(25,12080611380),(26,8412530502476195242009),(33,1000293939306801620495058313269),(34,1261048030455603207),(40,1035941177416278159),(41,609136625549358428175966994583),(43,1148548762434330850),(49,1139536063473451095),(52,1148553160010948758),(54,114911045484596),(61,5903647236803349586053),(68,127006949040225),(69,1135012671898681500),(73,62870636653085369849487502),(75,38388006967746293205024816),(77,38388006967749042118574128),(78,15436906723),(80,2213848007114865426452),(81,115154353777909426801123369),(82,77380661434355418943291554),(84,1080983771162443888),(90,69823915677937120580886660),(91,1044949476249747589),(98,1182071540700682063875114361678087732961927189),(102,72540235154328961650434077),(103,19949194611138482535448580),(104,636377351411714803534938054812),(122,1335409),(123,60450976890614931597467677),(124,25994340227052891329839108),(131,436900847009062982),(132,117659959230615),(133,38387564200851427920691238),(137,1261090910469521416),(146,1157563653169553473),(147,140203236565199),(151,1657456611449118793),(158,176473294159880),(159,4612194980714980384797),(160,38388007008281436214435871),(161,118210990350469),(162,70125999540869394259697826),(166,13154820243),(174,51177427936563469212387987540404125700),(175,1040449724912705683),(176,13245334269153927553118),(177,548888),(178,14899929238),(181,89618586804285),(182,1441214007528095761),(189,32644723813277031559536645),(192,10773132750418941878276),(193,80273342496881),(195,8458527445913093390243843558252564),(196,1044962122512277637),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(204,32038674249289998237229062),(205,235851754430495),(206,4990069519723467428909853051265186),(207,756683909819277361),(208,8560329705974398263431),(211,819750800968704134),(212,1035927981531660455),(213,1157563651021733984),(214,1035927981128999046),(218,230901804400688),(219,61314292555301698488798589394157469724),(225,2924897),(228,10920801280799883427865),(229,76776087740493725991239843),(230,15033966688),(231,1806001728584532012),(233,4612194980714175078429),(235,107599010140683813456879657),(236,1108009217821368518),(238,17614096554156082120614521895129235460),(239,38388006967746293205008432),(240,1387177408666705956),(241,102266259734690),(243,1387137825576951828),(247,1603336999258267693),(251,126034501461787381667758092),(252,8892402627796626940069),(253,633902378470253115977607078050),(254,100615515013144),(255,633901471333153050184327495884),(256,267425577478455518377636315144),(257,837769598330101906),(267,72541305133047479699775541),(271,1080995317645164735),(287,5192928283521803745930055792517254),(288,8892168410377017901201),(289,12101519016052702519301),(291,869294795519819792),(292,17613609744135224265723279428187897860),(293,314474553079777614144354091056),(297,32038858743756181790359570),(299,71939646596761014781534260),(303,1144052860663316666),(305,13423353928),(311,8523395679379461947524),(312,419248647505922664539475915849179544715280),(313,8412697197792869286036),(314,1261048030589820950),(317,9445881505704490705103),(319,115154243088435036375621705),(336,9298127387684947132540),(338,124826092160020613624643610),(339,9408974489714014150812),(340,54406347747504689065959432),(341,9371909852130196578344),(349,208915598368797),(359,105565935550637),(360,851279847053607069),(362,9482774930619923603497),(363,876630),(364,4612172442925298745373),(365,1139514621721690274),(366,1391671665398423588),(367,12080980020),(368,122060220809414),(370,17046683672),(377,520010609877152227081282144818567894564895),(380,38085074311363110877102110),(381,864791194482745397),(382,37726427264749947154098793598728608058268772270146),(383,76171182117838041390915780),(384,14430011540),(385,1148522920622260386),(386,30527332525343723177058326),(387,38388006967746290789105712),(388,9482761446764982304833),(390,13422362688),(391,22065294563952729677660177),(394,1153041915157315636),(397,2576145827361901163364765198000159),(404,80273342496835),(407,188022797295683),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459208065542299652),(417,1459221259681832964),(418,1459221260285812740),(426,139653077254172),(428,1026932878649892996),(437,12027664488512367419398),(438,56826565860819630663410164219372421124),(448,963883583378350214),(449,1035941177416278150),(450,1035945575865442438),(453,139104731668681),(455,99143871148963304418385990),(456,32702359271679509147837577537404581389164253167620),(460,3657466509065925752195006043365936717879115780),(469,8449545644995675234440),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,65894242622850078675615876),(488,9887945740058032709636),(489,1040449725181534344),(495,4686035998007330611231),(497,124834577955048839111696463),(502,99139185689483229163495449),(503,1657386791655301168),(504,1842030525603495980),(505,4685981958111276752969),(513,572024230268117086),(523,1585320401457225745),(528,277323052425788736680382013444),(537,77379554458548921560539188),(542,4169401049956065902600),(543,54406347918656320192389172),(545,77379849579436901196234804),(546,139653010940118),(563,4650189989824111432634163584393999357374005252),(565,2398346971949840908308),(566,114855037223830736656498795),(569,122060220711062),(572,1013428127551529110),(574,171523084387472046681721807486919905558536),(575,76772988088422620543123485),(576,15237560095721782919194),(584,12080021528),(591,9445746393866372022324),(609,810717758425391156),(612,15033172032),(613,64983932205336275280142358),(614,2555846082366163931527589801771038),(623,12953387048),(624,1071984270166769830),(626,125357748822163),(635,54504027117296321302345156044850954265),(636,1153036415652732980),(641,1720444885033402462),(643,1052283189273656539128162230280),(644,12080021544),(648,1049454175321366676),(649,1261037034399662085),(653,1139543212245418147),(657,628947897750361596845895565510),(662,9408888943313742913719),(663,1441220604597764125),(664,21103644591356310488466182758950354988),(665,15385071001762416197637),(668,1108003719121903763),(670,13134545706772720951337),(671,419277059774614987902954369941925930410004),(682,1085493419445690537),(690,14093884496543895789647),(696,12618144960200965808201),(697,11363649245956354228265),(698,4611978777144930369544),(707,2271899778577775274351287710793772),(708,436893145997950996),(712,1148550411634589793),(714,9335097462319832735945),(717,12618144956902162350131),(718,1135039063399170220),(719,1135037413527748780),(724,623994323909329235073845215428),(725,30527885995230375845429289),(728,7748786679091591283086777245089855),(729,13503584177088541343790),(730,13503584176538181550119),(733,10330568534578782437383),(735,77380144848956864553672879),(736,15435874368),(741,1144046262788341966),(742,1148541614467727558),(743,1144046262788145326),(744,628946386297930151885490462885),(747,16980033632),(754,4990005140187388196255666880585736),(758,563017027993190429),(761,2150098845719447346883892655210500),(775,1945622115810689074),(780,115461677083684204045934686),(785,13758783636),(791,30527775260717240165933085),(797,13423026248),(806,1720444882952626235),(808,9335160511064878760114),(809,9445872508951535780027),(813,17181769943),(818,2398355985748044693540),(820,4612235510914549719069),(826,60452046936892939937783861),(828,1463706163987136516),(829,1878069771674361916),(831,38387564200849226951163935),(833,139103656787996),(834,9482775003198496850098),(835,1148544913002537143),(837,14056905428455328612372),(839,9445881522749001294014),(841,1153061708313116862),(842,1144046262788087982),(843,77078245480477032680317118),(846,9408979023553701355727),(852,309519165997544756919495245870),(861,1751936540138848260),(862,74357830281905344760897734),(863,1769950938648330244),(864,1787965337157812228),(865,228700096462856),(866,1751958533056086060),(867,1823994134176776196),(868,1842008532686258180),(869,99516138307731),(870,2693440830086247030804),(871,209465488711767),(872,1711436586065731685),(873,34155954870293305093668937),(874,1445717610041311280),(875,89464237222577360865640473),(878,3318029),(879,4990005140187978568627219251535880),(880,13209309965288424874031),(881,108209708004949294739423255),(882,7748667831708851914846762539794462),(883,25703489630),(886,3449113),(888,3514649),(889,3547417),(891,3318043),(892,3416349),(893,32644723813277031559643172),(894,3547421),(895,208915598770267),(896,3252517),(897,51177306242105847302383458256748167174),(899,3800452665380647936007),(900,730469250679269274514310184966),(901,262470492369517729969126883367),(904,15033639008),(905,30528070408617471045214230),(907,3547433),(908,1769972931565568044),(909,14352044320389790793794),(910,1783483730447679532),(911,14499618272979467206722),(912,1819512527466643500),(913,10920927390935567114248),(914,14942340130748496445506),(915,277330607695589446404865884176),(917,15385134050510213890067),(919,1253406),(920,1126035161940942995),(923,10920801280799883444249),(924,3252549),(928,80273342496875),(934,3547457),(935,69519876212382276954628148),(937,3318085),(938,3318087),(941,756685010740740136),(942,1026900988382969956),(943,2576128491667288936085707345477676),(946,3023177),(947,3579060207449779937300),(948,3514697),(950,900800198816596040),(951,864771401797632064),(952,14610298737421724516418),(953,1134987379439861884),(954,1143994578694602878),(955,1080944183911415920),(956,9298167939327006572692),(957,193520556679241),(959,3449175),(960,1720444884026400827),(961,3514711),(963,963850593599782998),(964,12618036865013211799574),(965,100065357119620),(970,14020088513050473570349),(971,1035908187637710950),(974,3416421),(975,3449189),(976,3481957),(979,14020088513050473963580),(981,983027757818548728225922801668),(982,108505778346419773397311553),(985,17114734823),(986,277332120402588641210264829996),(987,210015244607582),(990,684627416702812184),(995,3481969),(996,1148557009375502524),(999,1860053722890649650),(1000,1008886589873487968),(1001,810728206269186100),(1002,140204712984791),(1003,64987142326144359939711001),(1004,114856402354971227422957628),(1005,13134568224770857803817),(1007,671089677100589064),(1008,15385039458423552778281),(1013,51177428023221085793878941840464576518),(1014,1134992872366907445),(1022,1337602078234935316),(1023,6198813155830516449320),(1028,51177427936563469212387985891740778502),(1029,17046904958),(1032,76171440408285519812329668),(1033,12101424440460393652249),(1034,1080943079768596521),(1036,17047003262),(1039,180324806451241),(1045,1071984270166999137),(1046,1085493419378811016),(1053,14647106653327127003140),(1058,140202162643094),(1059,16979877916),(1065,140753999110373),(1072,15385071001762416369684),(1076,34155733495842075348271145),(1083,80273342496798),(1090,15089828501747556081668),(1094,1148555358832697534),(1096,1126026915805282482),(1098,118210789040263),(1100,1035946125218201747),(1102,4612194980714980483113),(1103,69823804916398540524421254),(1104,4612194980714644938793),(1105,77682892794679637919211686),(1107,14021128846212858257453),(1109,68727060570157),(1111,4612167959117216260137),(1112,1711436586065731661),(1113,76171182104325591764902084),(1114,115462211051653),(1115,1441221704109490207),(1116,886463599641378489965073776712),(1117,756688860038086696),(1118,1002816059322052934992117514246),(1120,262470492037476336092465086468),(1122,34154552665510234036535304),(1128,3948067158065498464297),(1135,1711436585125765173),(1142,8486403092793753395252),(1149,517249969098023311461261407400700556984364),(1155,8376890211578125316253143609319433),(1162,14093884498193834369118),(1167,8458527406315127535696094236581894),(1174,58488323989294119294544935839466897452),(1179,8855473082259450224692),(1181,1144014365272825887),(1183,810733703222796349),(1185,34156139337704901708029969),(1187,118779396986059571631013892),(1188,38387896287281850679541833),(1189,6641530511650192507015),(1191,2398346974700297912356),(1193,137455463973027),(1195,563009331411779632),(1201,12101519029247312207942),(1209,77379738971042148947386528),(1216,14905541226988472623148),(1222,945894393560868001294238400574),(1227,1612356293946564646),(1232,15237582624166085640230),(1234,1585329197751713865),(1236,10330568516986596392967),(1240,12618036868861838114889),(1241,12101573072442572193860),(1242,2892057),(1243,18858385502),(1244,1720444885033271358),(1245,1022608598670481767612419940439),(1246,89464237222577361268318233),(1247,3023205),(1248,3468379737509561810964),(1249,3468379737509561810952),(1250,3579060201952221798408),(1251,12618009843414641926169),(1252,1148536116574019782),(1253,3383639),(1254,2810185),(1255,3416445),(1256,3121505),(1257,70126147051756743531069572),(1258,563017030879158366),(1259,4612235513113774637133),(1260,11806425149670295044113),(1261,14905446628856040898589),(1262,37781330178397317089099784),(1263,1153061708313116883),(1264,423386195406520339),(1265,1540282755446104086),(1266,1148539965200285846),(1267,1927609364018274324),(1268,3383679),(1269,3137917),(1270,4686035992508765798431),(1271,115462211010693),(1272,115462211281029),(1273,3121521),(1274,4612235519711716933712),(1275,11363464594523139842073),(1276,11363487112521276694553),(1277,11363568183911840456729),(1278,1878060425154437188),(1279,141295566454848),(1280,1612349146651205702),(1281,2892061),(1282,3121473),(1283,141304357945408),(1284,141295700901952),(1285,1589822351347335190),(1286,4685968442362645839903),(1287,210562987049040),(1288,140204713099496),(1289,3121461),(1290,13134644792563942072388),(1291,1441187618913329169),(1292,1049422282772512792),(1293,8707894651363880632489),(1294,3137895),(1295,3514721),(1296,2892097),(1297,16107708528),(1298,15237474527328594370598),(1299,631425288949317887835567218888),(1300,235851754487888),(1301,1040449725517078678),(1302,115465033918161135642271766),(1303,4612194980714980540457),(1304,564564133899171536574528807044),(1305,3137857),(1306,1715931938080702534),(1307,16576921686),(1308,756688860037414952),(1309,572019282264440880),(1310,8486011239493997764656),(1311,3514653),(1312,905331839077220404),(1313,226505905651792),(1314,262470492037476332793191841836),(1315,896315842521899142),(1316,175934678769712),(1317,3579060206902843064342),(1318,8296352310013454361379438493581316),(1319,3416373),(1320,2951807853050911178760),(1321,4685968442362645954608),(1322,4686035992508765700127),(1323,138003139313814),(1324,3383655),(1325,12953501736),(1326,819738705199775877),(1327,38388006967746292735410224),(1328,31133418946813199999639560),(1329,7084252354570109820981),(1330,1860047126156558406),(1331,4685968444011913281567),(1332,18135842865286575351300104),(1333,426008),(1334,77380144857964061660651685),(1335,900767759061950487),(1336,12885426200),(1337,1612349146651058246),(1338,4612235486722340921369),(1339,10920936384940078211079),(1340,1771072099553237975048),(1341,4612235490570833002516),(1342,15237506057473788264470),(1343,34155880939183128199897108),(1344,208915733127228),(1345,1008859098927800343),(1346,1108009767845642418),(1347,16980033564),(1348,1044961022799282309),(1349,127557107785864),(1350,12101573059248230965265),(1351,115465033918169381509677135),(1352,1589810803387867158),(1353,10920927384338228887560),(1354,14093884496544566927454),(1355,1253428),(1356,12148080680),(1357,2150128559605231334346751075393563),(1358,100062068465751),(1359,1062975419631083684),(1360,1441221704109391903),(1361,572025876515373116),(1362,9445881522746383933623),(1363,85837238357772440172732436),(1364,2629929),(1365,7932987261437885997188),(1366,1044961022799585444),(1367,3449161),(1368,15385147562956551528489),(1369,9076816018191838306482),(1370,27649646686),(1371,23019135070),(1372,436900846740586566),(1373,572010484829143110),(1374,63477573957288181621832027826392064082),(1375,21104029996757999467943174895263260718),(1376,38388006967746293205286953),(1377,11363757328498919055401),(1378,127008962560166),(1379,1477288985042165830),(1380,436893149219569672),(1381,3579091732649990471688),(1382,9445881522749001547998),(1383,1607853794636169276),(1384,138553499181212),(1385,76171182117838041390874820),(1386,3449129),(1387,1878069771338817572),(1388,229256563998780),(1389,563017030140936252),(1390,563017030140821564),(1391,76171182117838041390874757),(1392,1603349094557589540),(1393,12618144956902162448454),(1394,13134536697924198768681),(1395,572024229395677246),(1396,4685909879623765975069),(1397,1040455223410835663),(1398,8560226109437798129797),(1399,10920927384338698674214),(1400,563009333559427132),(1401,436900845264027708),(1402,1080989267109322861),(1403,4612235516959917588540),(1404,1108009218089869510),(1405,2398355985748044693524),(1406,193521630584905),(1407,12618036865012607426579),(1408,138550747037760),(1409,17181769959),(1410,118210789040275),(1411,100067437764742),(1412,1148555905367113890),(1413,77078282342446031229870280),(1414,4612235516959917514800),(1415,135254360244374),(1416,1878069768117198868),(1417,1589839391965487124),(1418,450644330033342736941573283865),(1419,864738961506115607),(1420,14020088513050473668653),(1421,58032018401704154822287368),(1422,475398294746773950404212629529),(1423,314470321470415540720478142508),(1424,12101573072442572177416),(1425,1139543212245459092),(1426,2292152471877090238220027570757657),(1427,279808000370424893023302664236),(1428,436893149219553288),(1429,153941761531912),(1430,1585329197751713809),(1431,436900842579329032),(1432,633901471333153050184327233708),(1433,34156213174254881468891184),(1434,1261030437330010129),(1435,12101392913613734617113),(1436,7748194942241286616875219410231340),(1437,8855401035659521876039),(1438,153941761531924),(1439,1711436586065436741),(1440,12101573072442572193800),(1441,99136086609449551411879961),(1442,3547445),(1443,2150190453584585897409895756611588),(1444,208915598770259),(1445,14021128846212858519629),(1446,127008962543780),(1447,508966138030981168),(1448,9408947493954839863391),(1449,508960089106333704),(1450,1589814653826416708),(1451,4686035998006323879967),(1452,141304357945456),(1453,141295700902000),(1454,2531609),(1455,89464680070542517336350758),(1456,34156213174254881468710950),(1457,140203907653857),(1458,3481929),(1459,2695449),(1460,34155733401264832295149588),(1461,7379508339545664528436),(1462,37783470270965980770877486),(1463,2951807853050911162376),(1464,756683907134595081),(1465,9335097462319832473769),(1466,7707625168553632251807081982967837),(1467,3481897),(1468,1771072098453726330888),(1469,34156213174254881670037540),(1470,1387141674538803220),(1471,1612356293946564678),(1472,2629913),(1473,14020088513049668362285),(1474,153941627314198),(1475,9445881522749001547966),(1476,196264503443464),(1477,12080119860),(1478,14362878038),(1479,14362001472),(1480,100061396803607),(1481,594271671346573728667142766617),(1482,100064081485887),(1483,30527332525343722908581896),(1484,594280739471172763566899650624),(1485,9445818456959444705440),(1486,9445818456958974943392),(1487,37783433354955436497272868),(1488,124827789418116226006450201),(1489,124828970009736943552217113),(1490,139099495530524),(1491,115461875736729),(1493,77380661366798129219223649),(1494,1715933584797696041),(1495,76473081297118850762317849),(1496,4686036006805302804528),(1497,9445881514501053276311),(1498,314470925933343356385992605744),(1499,122113314269300151913250857),(1500,127008022913159),(1501,125908041670854),(1502,61146779985817524438604509915531132972),(1503,13577375657532561612848),(1504,13208332683068834390054),(1505,37783101282035263066349621),(1506,8855301925678172479529),(1507,14093884498192089227295),(1508,1135007172125007933),(1509,633902378211998707192077582498),(1510,314474553079777614144354091049),(1511,8377269068686499480202566817071126),(1512,1333157302144147492),(1513,4612194984563271237673),(1514,123314603042287727034376258),(1515,255041944922882352690147565590),(1516,1261030437598470149),(1517,193520556793887),(1518,1837510434241421316),(1519,130568674500334762670415920),(1520,1441214007528095785),(1521,202317723689008),(1522,130868618288730361684992008),(1523,193522570109019),(1524,10201071640),(1525,4612194984563271082013),(1526,7674777890300112208007),(1527,1148536116574019785),(1528,23624147041),(1529,3651249714898507531829164542509108),(1530,31133566403653505653219348),(1531,1612358493171146819),(1532,13208440776058035019846),(1533,981897982156210240),(1534,1589839391965487140),(1535,1148557008099082270),(1536,1044962120633180246),(1537,4612194980717128130620),(1538,122408425186410819356295234),(1539,8560329699926614810820),(1540,25502392427),(1541,208915598417979),(1542,1878069768117198884),(1543,1720444884831576111),(1544,127008492937417),(1545,2804229396311583113222),(1546,139654956302364),(1547,9408979023553701462238),(1548,14130701413051953504329),(1549,195720251220004),(1550,15385134053259932745778),(1551,13208364209366677250121),(1552,1711543788650373165),(1553,3726634145196720463891),(1554,13209454080476299665487),(1555,1459210814321369092),(1556,1603340847884836932),(1557,1771072098453726347272),(1558,9887819639268466335748),(1559,519972560299795235629690440237428496515116),(1560,9408843898519966613556),(1561,1603406269162233892),(1562,12101424440460527869977),(1563,16175128801),(1564,14020088513049668231213),(1565,1441221708136063035),(1566,12101501004952929615880),(1567,108312969494662),(1568,1441220604597854239),(1569,135256105328833),(1570,84627611602420354080899078),(1571,10920927381589449711621),(1572,127008023060630),(1573,14094897809208564785231),(1574,1085491220154228896),(1575,8043748802220925706402),(1576,29319919473868719998050326),(1577,194065480204296),(1578,72846230258488446756913284),(1579,14905446628855839596585),(1580,8892375605650314944687),(1581,8892375605650516533455),(1582,1950128466028929083),(1583,4686022485558174400572),(1584,1261090913690918937),(1585,22065294563946132607909913),(1586,968389382095954055),(1587,2398355985746165415956),(1588,22065294554938933353062420),(1589,1589840494832894014),(1590,29319144656548039114235912),(1591,13134536697922923634724),(1592,1771072098453726330897),(1593,8892371093253386739848),(1594,125357748953220),(1595,1026936177184374916),(1596,1540282755445891091),(1597,8855446076609772716231),(1598,572025878663118910),(1599,1540282755714834454),(1600,14428971029),(1601,74357129229057802105979026),(1602,1477290092405530632),(1603,572025878663061564),(1604,572025878662840351),(1605,154487894032464),(1606,140203907678423),(1607,8412697195593711812805),(1608,100064081731671),(1609,1860056473481756734),(1610,436900845264011312),(1611,140204713017532),(1612,84122438516868),(1613,1540300898059345987),(1614,17046683700),(1615,209461327659056),(1616,4169450602750737514544),(1617,8560226109437932347527),(1618,1335320),(1619,609136625549358428175966994566),(1620,17114734824),(1621,17114833128),(1622,1144046262788169902),(1623,13134644785966536564809),(1624,7424248318089935559899494610419758),(1625,106112671072388),(1626,1612345298024800335),(1627,3992146471252161624255490651304732565120294978),(1628,60450460408816211336028227),(1629,1585320400517718047),(1630,140202431144134),(1631,14020088513050138124341),(1632,1076486768202145926),(1633,1076488417469587590),(1634,68009825913684786888851607),(1635,17047232638),(1636,1585320401457192977),(1637,4686036006805302992976),(1638,436900846740586518),(1639,4686035998008270037021),(1640,563003286044172348),(1641,923348437818704008),(1642,15237474527328594444361),(1643,13577312604388260847633),(1644,63778253305456582278062212),(1645,74357424376962982666748038),(1646,139652338819167),(1647,13208377720165357969481),(1648,17046683712),(1649,13577312604387119833129),(1650,508967237542608944),(1651,4612122919274128310294),(1652,4612194984565418721297),(1653,4686036006804967432272),(1654,1581219),(1655,140204713033950),(1656,129757876101316),(1657,111229698831694382343258181),(1658,815243901531111464),(1659,1040457421293019271),(1660,1657386790648406055),(1661,130857387728993),(1662,465523892125557326400555437718122614956036),(1663,140204712902846),(1664,792371089379829924499756015657),(1665,77380144848956865694474416),(1666,96718677764131257546350633),(1667,1603340847884836900),(1668,53332421566486),(1669,4612194984565418827836),(1670,4612194978516762697788),(1671,9076883578784056991945),(1672,9224480049372071608498),(1673,96723547763145947818197033),(1674,12953255960),(1675,1540281106178498585),(1676,9408884439714182586569),(1677,9445881507353221144751),(1678,9445881516150522241214),(1679,1040449725517054102),(1680,1603336997177827369),(1681,34155954870293305093595158),(1682,125908175888532),(1683,8560329699926145007752),(1684,37783101264007120124551204),(1685,1950091627557437460),(1686,2924853),(1687,1108003719927685270),(1688,1040455223679312073),(1689,17114734793),(1690,628947897160025246942979834006),(1691,17181761737),(1692,14094540948),(1693,936859236700397701),(1694,1878056574447427625),(1695,1148544913002610895),(1696,14093884491596093415511),(1697,1724939137335443526),(1698,17181843687),(1699,17181761765),(1701,17114661089),(1702,135254830145734),(1703,1108007568553951367),(1704,14899929223),(1705,135256105353441),(1706,132506722246871),(1707,9335137996365948010660),(1708,29319919473868721944338457),(1709,34156213174253781957345348),(1710,71637304344289428509073540),(1711,633902378359595187678180262094),(1712,77380661420845722727334094),(1713,108211478923908318638039113),(1714,4665444488107986224187216522969223),(1715,13208904638571102101542),(1716,9445881516150320914622),(1717,138003609215111),(1718,125907571474579),(1721,250092300902379941463010287641),(1722,9076816020391130185906),(1723,13577312605486631624745),(1724,279807395833728110513388732462),(1725,1896059428487610436),(1726,1261055726500126728),(1727,9224480046622016987283),(1728,1085493418707771593),(1729,8560329696078257004680),(1730,193520556761119),(1731,609136020754357694537387278470),(1732,1108007568822427798),(1733,176478126530591),(1734,70126147096801536703266948),(1735,9335160514364084863177),(1736,125907571515539),(1737,28412966787175725985407001),(1738,1144037465621381325),(1739,12953288732),(1740,14020336229722616733761),(1741,1441220604597878837),(1742,139104396050647),(1743,72241878047169870420320452),(1744,71335183677961894102401192),(1745,1711436585125814325),(1746,981897982155882520),(1747,1013429776953188487),(1748,9335133426783810166805),(1749,131955221045360),(1750,1711437685778194461),(1751,1711436586065240109),(1752,103374078441400680801665031),(1753,2023526),(1754,4612235510914549817373),(1755,31133418915280303409061913),(1756,6653432572926306143524798847303729),(1757,172881056715544448323342376539369727229958),(1758,34156213124698790678741033),(1759,1261030437329993745),(1760,76775866352542144200851606),(1761,125908511432852),(1762,262463237744553761983627837444),(1763,14093884496544365551703),(1764,14093884498193632993367),(1765,37783101291044111051563044),(1766,13208332681418627137543),(1767,140203907670242),(1768,17114661057),(1769,1945623765749080117),(1770,572010483352567839),(1771,14093426709),(1772,169883070341180),(1773,1071983719337238711),(1774,8412679160296561352741),(1775,13577312605487772540976),(1776,14429757573),(1777,16576921702),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1780,122060220588179),(1781,11363649242107862130708),(1782,945868635180155013),(1783,114859317201752446468587540),(1784,132506520723619),(1785,119687567288493311217205314),(1786,1391682112234889245),(1787,1711436585125814331),(1788,10920927384338698674184),(1789,1085494519158907076),(1790,14093884498193834369086),(1791,1035949974515990728),(1792,262474421489161483201370275844),(1793,27039040427022260400586103174857123343236390338564),(1794,93091014645392451370721300),(1795,12101528030949210136644),(1796,2535605765745535260714062871642156),(1797,17047036030),(1798,8892371100950639263949),(1799,13577366650333441073200),(1800,140753999110345),(1801,11363649248705133256724),(1802,32040297616812779986280454),(1803,140204243222753),(1804,15089914069593136472110),(1805,124826276812127629019258942),(1806,74357498236005667501957255),(1807,2150190453584401461496005454520324),(1808,92918531539076),(1809,6003845802397697481859374094794756),(1810,20771337592410081520240230993746149422),(1811,119688342114800850189107244),(1812,4685981958111478079561),(1813,4685864846374794895368),(1814,70126220951342273326080198),(1815,8227756823012491001904),(1816,1010270297401675909507230244912),(1817,309521886228302930912519954473),(1818,11363487112520941248532),(1819,123315119627687931564097602),(1820,14093884491595489198127),(1821,9408695262138332397718),(1822,28412966764657727445843988),(1823,14610330271413866733609),(1824,262474118335261281219997130761),(1825,14610298723676822274079),(1826,131406069620886),(1827,436896998113927193),(1828,487302628465916385529092530473523625476100),(1829,1581108),(1830,1085497268072390852),(1831,8560320698774204096645),(1832,981897982156111924),(1833,13577312604387119996969),(1834,32040297639337375192899590),(1835,119860593524918),(1836,1135026966690889852),(1837,9298172442926567202940),(1838,13825712261),(1839,981897982156013608),(1840,11363757328497979400217),(1841,14905446628856040955950),(1842,6198808639032118452264),(1843,13134644792563807584292),(1844,10330568523584068886553),(1845,77380661420849020725223623),(1846,1384611),(1847,193531093893217),(1848,702609372504858647),(1849,13577312601638340788271),(1850,1108009218089869462),(1851,4169459609949992255536),(1852,125907571605652),(1853,13208440781556264263750),(1854,623994323909329235073576566948),(1855,139104395911369),(1856,2576128492272046993798201755557932),(1857,4169428084752130891798),(1858,1157551556527964224),(1859,139103724904649),(1860,1080925489058750487),(1861,1085493418036633764),(1862,70126184003803232857030790),(1863,54407417829821393318453289),(1864,8855446084306689687696),(1865,2150158273491163044391430960373764),(1866,122609573724212),(1867,423386198627786759),(1868,1112516666678870180),(1869,436893148682616880),(1870,3209972179398599802899),(1871,193521630584849),(1872,2150098845719631791801134055735300),(1873,11342643224),(1874,115457101755155197461012511),(1875,15436292198),(1876,70126220901794979903864884),(1877,1261055726500126740),(1878,1932095923027591238),(1879,115459057173089499614814260),(1880,1013423179547705396),(1881,128105319268424),(1882,15680241429890661425200),(1883,77380144848956864083656849),(1884,28412966764657727714304022),(1885,6003873049170070558240544252821510),(1886,140753999012041),(1887,1085494517682479270),(1889,12080848948),(1890,12885426228),(1891,2213847999418284015624),(1892,981897981954924726),(1893,9298271534214339633353),(1894,9224480046622017314999),(1895,1860056473280561246),(1896,10921224648302719737864),(1897,15435874328),(1898,16107380848),(1899,16107044888),(1900,631423777459952433327421112520),(1901,1080925489730412631),(1902,8449428510717728645217),(1903,1261055727171215367),(1904,139103254085660),(1905,29319919473868719998050324),(1906,34155733495842073737371668),(1907,572025876515356703),(1908,14899929286),(1909,8560302670631463428232),(1910,10921269684298993442854),(1911,277330607695589446404731625488),(1912,572025876515119133),(1913,1384472),(1914,8301719449588602568728),(1915,38388006967746293205090369),(1916,115457101755155196991250463),(1917,1253440),(1918,810717756277645364),(1919,139098421690392),(1920,11363433067675876753413),(1921,8194407950801318875095517500932140),(1922,71632581495848822443917348),(1923,4665399905642033902152023093551156),(1924,945894393560868001294238335014),(1925,16980517095),(1926,15089945617330784911409),(1927,124809201172684),(1928,14647043593583743614985),(1929,7464728953445410867561029238595588),(1930,28991823966),(1931,140753998782633),(1932,30528070408622419048865812),(1933,139101643276316),(1934,927853685505237044),(1935,4169401049957139685396),(1936,139104731594977),(1937,77380661366792630587482310),(1938,139103522553952),(1941,255046176679795866753950859272),(1942,2213847999418552492040),(1943,139099495989288),(1945,9334737084178615410712),(1946,5131825997651696312041503012880404),(1947,139098422247448),(1948,2398315440155648008200),(1949,15385039450176544210949),(1950,127008962584740),(1951,810695765172363287),(1952,139102046715944),(1953,6641535013599545688116),(1955,16980230172),(1956,17114734821),(1957,11807303351597028188180),(1959,10920801290145732263953),(1960,125908712800453),(1961,1607818055877165076),(1962,12101428946259380060168),(1964,1384478),(1965,10330568534579856269337),(1966,13134536697924534214661),(1967,8892375592454497812616),(1970,6641530511650326749316),(1971,30527775260712291088408584),(1974,1581080),(1975,524312),(1976,15302074468),(1977,12618036865012607639574),(1980,1441221704109383721),(1981,67704531880377345194516553),(1982,10331257606766407655432),(1983,123615875086324775648419849),(1984,1261037035473543173),(1985,51177326549277879107529656045695811590),(1986,1441187617906696221),(1987,8043721778971679006760),(1988,8560329695528098078856),(1989,900773258164101192),(1990,15089733919008555704326),(1991,1031448572972048548),(1992,9334863232799689334808),(1993,65894242622850079749456006),(1995,99135717629532080812924953),(1996,10330987377042521268232),(1997,84631448592743880913657881),(1998,10331185540376276705288),(1999,46525008308856959690852429910967001096),(2000,1044949476249731207),(2001,1441187619047645213),(2002,1085487370991116421),(2003,122406174444903459155230726),(2004,12618036868861837647879),(2005,1612420616517640259),(2006,72543813890236556329541705),(2007,8560226109437798326437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743075 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f447a857919ad 0x200c22184250aae 0x1e4c3e3864109f2 0xf5418a8e5109e2) (w 0x23a4019806d0812 0x18b447343159c96 0x163c7264315862a 0x23d42bc8e528887)) (q (w 0x17c42ab88fd09f3 0x392c47480330812 0xb145a3456f862a 0x1ac63c81bd004e) (w 0x30ec11a8dbf142e 0x10ec4808803096a 0x1d3447c88eb1952 0x272c3cc87170de6))) (q (q (w 0x1e4c3e3856f0f1a 0xcc036840909e2 0x1aa2013ce4b11d2 0x169c2d282f91a2e) (w 0x19cc18b82c5056a 0x8dc5f08d771ca6 0x23ac01388fd0d72 0x1f1c273865d11f2)) (q (w 0x272c14688c90f26 0x13c43cc874d0f1a 0x1b447380330812 0x9e18a8e4b11d2) (w 0x3a542c88eaf1201 0x1024278878d13d2 0x392c474803300da 0x14ec13e86848bd3)))) (q (q (q (w 0x22cc728839b090a 0xf5467d8501024e 0x139c72586b90c5a 0xc54019865d00da) (w 0x23dc2f488fd09f2 0xa34464856f004e 0x13c43c987c711ce 0x23a4019806d0812)) (q (w 0x1bcc7cd40279c96 0x1b420484f10f32 0xa3446444f991de 0x239c01384f90adf) (w 0x187c459402794d6 0x3ba227ccd25069a 0x3ba22f4c3d518f6 0x10fc01945f187ea))) (q (q (w 0xc542f486a11202 0x392c474802711e2 0x1b427384091d2a 0x17a605e8300887f) (w 0x24fc05e8aa70625 0xcc24a83011096 0x1d3437e8a1f09da 0x392c47487e90fce)) (q (w 0x15e428e88f49167 0x3d9401b86670aee 0x1254180893f152e 0x240435088fd1166) (w 0xe841cd886f07be 0x121421f84711b12 0x23c431585f11ca2 0x23a40368315004e))))) (q (q (q (q (w 0x3a541ea8e4b0066 0x1ce41c740278812 0xefc2678dfe80db 0x29644f4898c862b) (w 0x3d7c728438f8b46 0xe9a1cdc893189e 0xf7e251834d189e 0x14042a2821d0a75)) (q (w 0x172c2e7863506ea 0x10fe03b83a8843b 0x365203fc07f19b1 0x18c460b4485876e) (w 0xca267c5bd09b6 0x150462d453b8cba 0x16c62d8867c8a8b 0x347a2e5c02709f5))) (q (q (w 0xdcc1d5463586fe 0x20ec3b843ab80f2 0x12d42d689b11077 0x23bc63288e69167) (w 0x27f43e1498d889a 0x3c5c3a788fc93fb 0x10cc4778d371c22 0x2a9e72588e90c56)) (q (w 0x24dc47a87ad1401 0xcc69b855711ee 0x2ea647e8e4b11d2 0x15642a78f0711e9) (w 0x2ea447784cb1192 0x209432d803311fa 0xd6c72588e91d86 0x132e0b280e71dd2)))) (q (q (q (w 0x1ba417884bd1925 0x23bc464827510de 0x39c2658e110abe 0x196c019862b02ca) (w 0x3b0c4128aa711e6 0x9ca265ce4b11d2 0x39c05e8d2f0906 0x1c44db82750236)) (q (w 0x157c2a888ef1192 0x196c315844d1c22 0x3b0c4128aa711e6 0x23d25d4c4cb0956) (w 0x23bc2ab8f1717e6 0x252601986451292 0x1c427785070f25 0x23bc46488f50832))) (q (q (w 0x23dc2a6854f1a8e 0x12ac5d488fd1292 0x196c55388f30996 0x23a43158ec3104a) (w 0x13cc35c44cb9c96 0x19cc32e84cb1c96 0xf6475849498066 0x25241708165198a)) (q (w 0x1ae4226889315d6 0xcc32e84cb1c96 0xb7c3a743d98ce6 0xf6472588fd11d2) (w 0x25265f888f287b3 0x1e344f48efd0cf9 0xcc3228949154f 0x23a426583d90d66)))))) (q (q (q (q (q (w 0x3d0a4a4c4ab1c96 0x2cdc0c04ba981be 0x1e7455787010a1a 0x1e3c3c882b50e3a) (w 0x13ac56d81f30b5e 0x13fc32289d50806 0x23bc63b80190986 0xcc44988f9189e)) (q (w 0x132c1ec86b311e6 0x392c4748ec3104a 0xcec69c835b11ea 0x1f4a0c0c44d08ba) (w 0x37fc312834f0172 0x11740c083bf090e 0x27447b862b089a 0x25240b28d511dd2))) (q (q (w 0x37fc2ae83b08173 0xe4016802715a2 0x59405c8ba91eca 0x197476189491aa2) (w 0x132c1ec86b30066 0x2e6103859e8073 0x12a47b284831b11 0x3441d883dd005a)) (q (w 0xd344c68ba9004e 0x18ac76183871b86 0x154435980330cba 0x594058833481a3) (w 0x14220c0cee91aa2 0x1e64379811b00e2 0x2ea456841f389d6 0x7cc2558d511bfe)))) (q (q (q (w 0x19747618825017a 0x23bc35988f30066 0x132c1ec803901a2 0x59455588e681a3) (w 0x2a9c27542079126 0x11741ab82070956 0xcc322844d01a2 0x23cc01c8e4b11d2)) (q (w 0xe626583d90d66 0x116c0f98ea911dd 0x23cc76188250956 0xe42a484cb0d66) (w 0x319a068c0bd07b2 0x2ea4073893f1dfa 0x2f40688d5102ca 0x23a476188250066))) (q (q (w 0x322443740d19c96 0xdec7288495127e 0x392c47480331dd2 0xfec2dc825683e7) (w 0x7cc2418e511a5e 0xe42a480d11a72 0x132c1ec86b311e6 0x13aa01cc44d0c56)) (q (w 0xb1417b40d1897a 0x140c10a864d148a 0x1c9439f86450cfa 0x81e006894a83e7) (w 0x389212bc6551abd 0x310418b831905da 0x121e2058cba87b3 0x2bf2219c6a30865))))) (q (q (q (q (w 0x23f436884c393a2 0xa742ac855f11ea 0x1a3434986430506 0xcc4778cc30c7e) (w 0x2f456383008997 0x1e443798aaf022a 0x23f457e84190f32 0x240476188251952)) (q (w 0x23cc26580e70072 0x35440b2835b0866 0x18c47618e4b1dd2 0x132e47780391202) (w 0x168c326c9fd0bbd 0xd3c5558c488cfb 0x3a9450e8bf88e03 0x238c14d883e8e7f))) (q (q (w 0x251e06489469293 0x215a1f1c4b507c5 0x23c44a5c831018e 0x287628f8cb693fb) (w 0x1b8a1a0c0210681 0x272c23484630c12 0xfec34b46e394b2 0x3b475046978702)) (q (w 0x3b43604aa781d2 0xba43624ac781d2 0xde470e4b3785da 0x115c5424bf18c6e) (w 0x1464544833288af 0x1dde0c18776950b 0x38720c5ca850316 0x22fa542c63706fe)))) (q (q (q (w 0x114c32840f581ea 0x22fe09e8be08ca3 0x173a288c51104f1 0x25925f9c25f077e) (w 0x305e4ba88e11eb6 0x316e115823305f1 0x2f1209ec13d1541 0x3d4428a4815902a)) (q (w 0x81a63dc599178b 0x33c2311c623094a 0x188c14383030b32 0x3d414486371ea2) (w 0x1ddc02a8011034a 0x12541034287851e 0x2d322ccc44f08ba 0x14047a88bc51aba))) (q (q (w 0x125c72f46238a86 0x187c22e4c93891a 0x17ac043802d1056 0x152c1d383ad0876) (w 0x330e11a852e996f 0x2912221c34d0885 0xc4c333820d0792 0x33166108c0b0632)) (q (w 0x335e1db83bb09b9 0x2f665ec8edf0d81 0x140a034c63100d1 0x69a66cc9b9042a) (w 0x146c07a421b8436 0x347e6f880f48a37 0x62234fc69f1549 0x1aac68d41898a8e))))))) (q (q (q (q (q (q (w 0x7d60fa83d08a8f 0x1af21e8c0e11751 0x136c13d45418a82 0x7ee34d81fa84f7) (w 0x3c8a34dc37b1c59 0xfdc2f846ab89b6 0x1af62b487b48be3 0x31c23dac35d1495)) (q (w 0x30474e4a4b846a 0xcbe19787aa954b 0x241a16cc2c705b1 0x293c48f47ab80e2) (w 0x247e1958f9e920f 0xbca0f9c7b703e5 0x302466242f39836 0x11b62b3846c9753))) (q (q (w 0x2f2a604c3491bf5 0x1dda181c6330606 0x12fc2d846338016 0x16c671b87bf076a) (w 0xe9a5e5c6470cc5 0x20ac1b885c7195a 0x19143684c1b8a9a 0x27de16689f698e3)) (q (w 0x44569837d0a81 0x5341ee844f066e 0x353a1bec50108ba 0x35522a0c63109aa) (w 0x3bdc4874cc58aa2 0x346e48c891b1206 0x2bf26a4cf110e39 0xd141ca4a919522)))) (q (q (q (w 0xa3c48c4345872e 0x35be2ae8d549abb 0xb8213dc27b09f5 0x186c32a8b0b189e) (w 0x352c14186910d26 0x246426a86a30c56 0xb8646184d502ca 0xb82585c3d509f5)) (q (w 0xe3c3a142e1892e 0x35c65558476871f 0x3656471828d1231 0x24626f8c4971cb1) (w 0x126c4324dfb8512 0x37ec47f80c71c3b 0xca712cd5d107e 0x3d9c70e4e2d8512))) (q (q (w 0x259c038828911fe 0x26446ae883f1b2a 0xd1270ec9191602 0x2bfc0cb86798cf2) (w 0x1a8c6a3899b06c2 0x2d9439b813d135e 0x1bbc0bb89cb16ee 0x3bc6be8c2b0dd2)) (q (w 0x20fc03889511112 0x8dc4b385051aba 0x365448c8e1d1602 0x37c271bcdfb11fe) (w 0x31c08880e71a5e 0x1bb424d8865091a 0x26bc4448aa10e8e 0x38dc4bb82e1089a))))) (q (q (q (q (w 0x1c43168dfb11fe 0x8dc6ae883f12ce 0x37c66ca89191602 0x37c44d581ab10a5) (w 0x246431684e71c3a 0x26ac0d58e109be3 0x37c448c862d09ce 0x387607788889bf7)) (q (w 0x357441f8eab1111 0x387c02f836c9c6f 0x6fc306825113c6 0x37ac709853f188e) (w 0x1bbc52789cb16ee 0x268c71b86eb0dd2 0x37ec11b838712a2 0x2c040bc8d5d107e))) (q (q (w 0x38746ca89191be2 0xdb64bb8d5d107e 0x14744cd8577177d 0x1f1c136816f1e7a) (w 0x2f843a28749149e 0x126c1a682370fda 0x24645808dfb1b2a 0x37c42ab8d4b135e)) (q (w 0x22221b6c36d1322 0xdb47164bbf8636 0xe3c550436d9232 0x8dc1ad888905e2) (w 0x37ec17089af1b2a 0x39641a483a6871f 0x5141c78af91cb6 0x246431688c30aae)))) (q (q (q (w 0x2efc4c8438f9be2 0x26bc4a885a3071e 0xdb46ca8dfb05c2 0x2dc6b883a6871f) (w 0x5142918e5b0c3e 0x230c2a683751a62 0x174c6f889190c5a 0x2c020a2c2e11bf6)) (q (w 0x5144cd8919071e 0x28b20a2ce2506da 0x1e641f142e18a42 0x31ba1b6c6e90de6) (w 0x16dc5d5438f82ea 0x5dc3644b018d42 0x266c71489669757 0x19642278d10977f))) (q (q (w 0x343c0f18e5904b2 0x1404461863718b2 0x2612221cc090886 0x1c45974637828a) (w 0x31be11b8c94965f 0x34cc1e888fd127e 0x2f459788ef131a 0x5942558c311a72)) (q (w 0x39c22680391202 0x4547bf811a931b 0x34c669988ee9a23 0x8b4162858512ad) (w 0x12b45ea84f092af 0x34e46274d7189d6 0x2f5405e8ee908f6 0x13ac27881150956)))))) (q (q (q (q (q (w 0x1d2c50f87470dda 0x23c44778893089a 0x23ac3a58a1f1ae2 0x23c44c68afd11f2) (w 0x23ac3a58a1f1ae2 0xe44804df191f2 0xe469889009bf7 0x38b625a8cd89c4b)) (q (w 0x1c7c7888f55072d 0xe5e2d987b90f76 0x21ba3ddc23b0a5d 0x8dc52ac8f114aa) (w 0x1acc48088fd0072 0x14ec47f86411a96 0x232472588e90c5a 0x2f4429b453b851a))) (q (q (w 0x1c8a47fc6290a9a 0x168447f88ef071a 0x142c70785e309fa 0x1e7c3e388f71cce) (w 0x1f8c3f281df0e2e 0x2c640ba82c50fd2 0xa721c6c6450af2 0x1bcc7cc48ff8a76)) (q (w 0x22fa58ccec3104a 0x104c7044bd181de 0x394c368821307ce 0x29e43e687e91c1e) (w 0x22ac07782b51632 0x14b403888f117a6 0x34dc14e886f11de 0x23ac47c86a31a96)))) (q (q (q (w 0x209411b830b035e 0xf9e01985791d86 0xf9c480803914a9 0x2daa01cc2370066) (w 0x240435c8bb11a6e 0xf9e479865d0ba6 0x80252ac3791945 0x13f40c9805b0676)) (q (w 0x346427083af074e 0x125472885c306e2 0x1064477854d094a 0x80601985790812) (w 0x12ac25b8c1111e1 0x1f2c50f886f09da 0x23ba53cc2370bc6 0x1f2c50f8a7915fa))) (q (q (w 0xf9c74782010bc6 0xc2c2bc803911e6 0xe647b82370066 0xd02100c54d180d) (w 0x304c6228d110eae 0xe45c543e79dbe 0x1a341e38e2e8073 0x328253cc5a1164e)) (q (w 0x2f5417c836b0976 0xfc418b8d710eaa 0x6543a68a1f0e42 0x14943e687cb032e) (w 0x1b443218a791c1e 0xb1415a823709fe 0xdae2bc86ff145e 0xdac3218a791401))))) (q (q (q (q (w 0xe42bc86ff0da2 0xb1415a8901046e 0xcc47c88eb145e 0x1c843a98c2686d7) (w 0x394c70782150f9b 0x1c5c3e38317188e 0xdac3f487e50e9a 0x23e451782b5058a)) (q (w 0xcc76188250af2 0x37dc3e6436b846e 0x169c0ca852494f3 0x2dae24d88f29633) (w 0x392c474862d06d6 0xfa4458872486d7 0x2b0405189810dfe 0xe345fc8937012e))) (q (q (w 0x174c47588f90c8a 0xcc01c851f0af2 0x2fac4254097846e 0x392c474809706d6) (w 0x29e21b5c0330af2 0x394c70781750b4e 0x1e744e787c11a0e 0x8dc2bc87a914b2)) (q (w 0x6bc1b5829c871b 0x209411b817b071a 0xe42bc84ff1d86 0x392c47488f90066) (w 0x1f943e38f1286d7 0x1b445a88ca09163 0xc5c17388b10f9a 0x1c841f887531be2)))) (q (q (q (w 0x25c48085a10b4e 0x13fc11b817b071a 0xb1415a80390af2 0x23e47618825145e) (w 0xfa427647538066 0x1d546b88bd51172 0x2c64500872107e2 0x1f2c4e78a1f0dfe)) (q (w 0xb143a98e0f0f86 0x1a8c4798a2f056a 0xe3404b890106d6 0xa7431688eb11f2) (w 0x23a411b817b035e 0x13fc76188251c96 0xdae01985790072 0x2dac2bc86ff17a9))) (q (q (w 0x212c47588f907e2 0x23a411b80330a5e 0xb145f0438d9c96 0x1f947298df7071a) (w 0x1e842d3874d0f86 0x30a432687a50f3a 0xcc01c857906d6 0xdae72588e9046e)) (q (w 0x3a3c7298137036d 0x15e45c58419035e 0x6de761836b0066 0x25a1c6c62d1c2d) (w 0x25e01c80330f5a 0xa7404b838d1201 0x158c7618e4b11d2 0x6bc2e9836b070e)))))))) (q (q (q (q (q (q (q (w 0x23cc28280390a3e 0x354c47e4039836e 0x6de79f847c812f 0x16c41d98b4b0731) (w 0xd7461e436b8d92 0xe662a48d52871b 0x23f42ab803911e9 0x4340d7829c8767)) (q (w 0x150c29d43e99c96 0x8dc18388f511ee 0x23a414688c90072 0x14ee47380331c96) (w 0xac209891f019d 0x3b7c61a81190236 0x1bb47cb80710392 0x23b44778aaf15aa))) (q (q (w 0x351c75e874711ee 0xe411b88f5062e 0x2404351828d1192 0x392c47488eb0a76) (w 0x2d3229dc8e70c5a 0x64c0b78ac5190a 0x2abc56a81bd0392 0x14ec412464d80e2)) (q (w 0x3bf4474453b9d86 0x29423a9c53b1c96 0x200c0778755883a 0x270a3e6c15310de) (w 0x1172401c4ab1e7e 0x1d1c05e8aaf07da 0x212c49f852f18d2 0x1a442e5861b0f9a)))) (q (q (q (w 0x23bc47680711006 0x1d4c48086a31d7a 0x8dc29d82e711ee 0xfa43168e4b11d2) (w 0x23d476188250066 0xfb616f88c90072 0x150c6a58efd1201 0x232401c88f507da)) (q (w 0x14ec72588e905be 0x906122824087db 0x18b41f6839911f9 0x18b41f68096848b) (w 0x209403882a8812f 0x23b416f88c91d86 0x23d40db8387048a 0x91447b80970aa2))) (q (q (w 0xfb447e803311d6 0x2324761882500e2 0x3b0c41283e905be 0x23fa04bc2df1192) (w 0xb7c04b88ef0aba 0x3b0c72583ed11fa 0x23c4359849e812f 0x25c4788d6f012e)) (q (w 0x10cc3a78900848b 0x23d475e8d4711de 0x23a416f88c90072 0x25c478862b1c96) (w 0x37ea122c24511fa 0x25c47882450d46 0x11c430f85a8812f 0xaa625e8ae6848b))))) (q (q (q (q (w 0xaa211fc63f047d 0x60463b42a985e2 0xe447e4399889a 0x11345c28d3887d3) (w 0xb7c4648825131a 0x30c427587990de6 0x37ec255809711e6 0xa3c0198e4b11d2)) (q (w 0xe1c71243ed91ce 0xa746f487d28867 0x23f401c88f506a2 0x232472583770866) (w 0x10ce76183ed05be 0xd2c47a839b07d1 0xa7455583510062 0x10cc238847308a6))) (q (q (w 0x23243158e4b1126 0xe6e76183ed05be 0xec41f4c02d0601 0xddc6f487d3004e) (w 0xe447a8245053a 0x18ac019865d11fa 0x392c76183ed1192 0xe1c712839b05be)) (q (w 0xe6e2ae83b2848b 0x91616f88c9048a 0x91612283ed0995 0x23f21d9cca91201) (w 0x2aec4808ca916a6 0x25c479824511e2 0x22f462b43ed80e2 0x46c605852f017e)))) (q (q (q (w 0x1bcc4e78aaf09ee 0x1e643c787910e9a 0x23e41b1838909e2 0x25c479803311d6) (w 0xe260388e4b11d2 0x2da425a83b311f9 0x111c22e80bd165e 0x23cc12288f107da)) (q (w 0x23c419d8389012e 0x2f646f943b3848a 0x9d406780c501d6 0x23ac47c8edf0236) (w 0x316038809711e6 0x302c57f8b471781 0x1ba44e789cb14b2 0x255c19f80c50dd6))) (q (q (w 0x15442a488f511ee 0x1044205841911fa 0x23e41d983891592 0x392c47488f111d6) (w 0x25c4798033048a 0x9c1d840c580e2 0x2ab2067c39b00b6 0xe2630f8d8d005e)) (q (w 0x212c378874b0a5d 0x117405e83d10236 0x2eec1d8804f0712 0xe411b88f5004e) (w 0xcc72588e9035e 0xd0a1d9c0cf0736 0xa444289d70eae 0x3b7c08d8119188a)))))) (q (q (q (q (q (w 0x12d427587990de6 0x23f465489010c8a 0x23bc1cd80cf0766 0x23cc01988eb018a) (w 0xcec12288f1012e 0x204c2b740c58a12 0x31457e8791155e 0x23f404b88f30832)) (q (w 0x29041d940c591ce 0x31447788fd0072 0x94c60e40398a12 0x3ac3c783eb0d7a) (w 0x13ac55c82b505de 0x255c6438ae7199a 0x31625a86450806 0x30bc5228c5d0fed))) (q (q (w 0x8b464f8b8284a7 0x23e40624343858a 0x392c474809711e6 0x28cc716439b8066) (w 0x287c1f143b39ef2 0x3c721e8c7430e96 0x19408d80bd1a72 0xf4461d871d0d82)) (q (w 0x94c1f0836d1dbe 0x111c224844b0766 0x36d442583430736 0x23e432284b513ae) (w 0xe42e988f111d6 0x392c47482df1192 0xcc04b88f3048a 0x23dc03881b68737)))) (q (q (q (w 0xe6c48087b31a62 0x23c401c85d311d6 0xcc12282df1192 0x22cc0b98574836f) (w 0x3ea45658411148a 0x5ce5718449096a 0x5cc47787df1a49 0x23ac47c8ae3088e)) (q (w 0x26e417589cb0766 0x168467d88f70aca 0x191447884b50a06 0x1544654890113d2) (w 0x232401c81b711ea 0x91472588e905be 0x5ce04b88f30066 0xd6c47680271775))) (q (q (w 0x140c2d08cfb02e6 0x32a448084b513d2 0xe40db88f50aa2 0x23c404b88f30066) (w 0x240425a8ab5048a 0x6dc47a85511952 0x23c404b88f30072 0xd340674027848a)) (q (w 0x23d4013807111de 0x124416f88c9036e 0xce1638c02804f 0x361201cc2c71d35) (w 0x2b6204bc4b71416 0x329a067c78f0c0a 0x19343e241738d2e 0x106467d85a11aee))))) (q (q (q (q (w 0xd7456541b7846e 0x94e12982458816 0x1e32083c4ad020d 0x35c03d42df8f56) (w 0x35e24d8d9880f7 0xc4c106814b05f1 0xe6e6058c210632 0x197a1e8c01d1c01)) (q (w 0xf421e4c4e90792 0x12dc4e380ef18f2 0xf8e2c08ce287a3 0x6721f6c0bd04e5) (w 0x10ce28086590aaa 0x14212bc3bf04ad 0x135c5cd405187fe 0x8bc04681f688e7))) (q (q (w 0x1e742c281ef02ea 0x142c1e683e6811b 0xa446041758a1a 0x7be25b8c508053) (w 0x7de522822b0b0d 0x1dda117ce0d17f5 0x39ec54a43e78c6a 0x37c06987768923)) (q (w 0x132e06f89ee893f 0x275c20182cb163d 0x12d43228adb1a12 0x2ab401b8c548a07) (w 0x14262ae834d1a4a 0x38443098615121e 0x380229dc2610d6a 0x11240dd83c900ca)))) (q (q (q (w 0x287c3f4846918f2 0x2d144e587cf16ee 0xf2639687330e6a 0x12d41e481e10a05) (w 0xf2632284ff02f2 0x2cd40df8ac304e1 0x9c63798717168a 0x1e143fb82e108d1)) (q (w 0x1940608b4685c3 0x9c46f58ac303c2 0xf240ca82e1168a 0xc1442684a71232) (w 0x5e425a89050616 0x15dc75b42719226 0x2cd46838805048e 0x1e143be86f30f3a))) (q (q (w 0x5e425a827113c6 0x13fc4828174848f 0x1ac0f3872682eb 0x16bc0dd8aef021e) (w 0x27a45718dc70a42 0x2d140ba879b1396 0x5e418586f30e2e 0x183430380eb1226)) (q (w 0x2ddc77641e7849e 0x1bbc2d085210bf2 0x341c0ba8dc70aee 0x1e143d287f715c6) (w 0x5e4303860d03ce 0x304c79d41e781d6 0x11241e686eb1182 0x183c683853d02ea))))))) (q (q (q (q (q (q (w 0x13fc0bc89050f4a 0x105c1da42719226 0x6fc22481e9047a 0x1f3c50f86c90e52) (w 0x1e8c0648947021e 0x5d42b98deb0f36 0x9c43798717168a 0x13fc0bc89050616)) (q (w 0x43e07580f11226 0x1cd43d086f102e9 0x27a466c41758e66 0xf843cd8645021e) (w 0x129c72b853d1232 0x34e442684950676 0x37ac05e80c708ba 0x91c07581e702ea))) (q (q (w 0x14ec0bc84b50c2a 0x1ad46e88e111236 0x288c14b828b0aba 0x1ad47088db31c96) (w 0xa5c14588cb1446 0x197a087c30b171e 0x196c08741758d16 0x98c51186b50aba)) (q (w 0x184c30a8508821f 0x43c68a41e79886 0x2eec0ff410f8532 0x395c20083fb0932) (w 0x10dc6268483092e 0xa2c2ae86b5121a 0x43e1318a23021e 0x341c0e1c1c309d5)))) (q (q (q (w 0x24345c78911096a 0xa2c73f830b02f2 0x34dc6e8891b0a76 0x232c35a855d0516) (w 0x184433885770932 0xa2c35a8e11063e 0x98c13081e683ff 0x15dc16e8e6083cf)) (q (w 0x5e40aa8d03109a 0x24345c88246847b 0x243c4888b8f047a 0x374448d83230616) (w 0x1ad4145865b1a6e 0xa2c48c88cb0aba 0x98c08781ff03ce 0x43e14c8d15052e))) (q (q (w 0x12d4666860515cd 0x43e0878e4a83cf 0x288a0ffcdf51cc1 0x13646c4423d821e) (w 0xdcc1d342478c62 0xb7605e8dc284e3 0xb862268bef1b55 0x1dda182c2510e55)) (q (w 0x218a080c1030202 0xdbc0ec431f8936 0xc8e0e8859e83b3 0xbda1b7c54b1801) (w 0x21c217bc7190e76 0x246c32283c98282 0x24640c285170aee 0x9c2a1850116e6))))) (q (q (q (q (w 0xf3614b89030526 0x24347c78d0b1211 0x15dc16083cd1a96 0x155428b8919122e) (w 0x150c280818516e6 0xa5c4818293004e 0x140473e8b4c830b 0xf742ce43cd8a86)) (q (w 0xd346948908882f 0xf340b784170a2a 0x32ac48689190582 0x9c2a185011a96) (w 0x61414b89030526 0x123435c4503922e 0x14ee28182971a8e 0x1ae429d84971cad))) (q (q (w 0xff428182971a8e 0x150c0e08537158a 0x2f12281c5010c52 0x60c05a8e5707ba) (w 0x140c00f890b0342 0x704562853707fa 0x225c2a185010c52 0x62448b82930536)) (q (w 0x145c33583cc8343 0x351c2a185010342 0x372448541a1830a 0x1e2c396837f13d2) (w 0x1894126825d04ca 0x704219844f158a 0x145c5e2818902de 0x20ac2d085e70b72)))) (q (q (q (w 0x246c48c890d0582 0x1a8435686b3033a 0x9c48181850342 0x14043148293052e) (w 0x6166a388970a86 0x24a0c4c18d0799 0x74465685cf080a 0x67620b8da08127)) (q (w 0x287c59688050126 0x372433487f5109a 0x245c48d8645096a 0x1ad43528325064e) (w 0x6146a3810d053a 0x20ac2d08919004e 0x395a049c5430a02 0x340b941a198f6))) (q (q (w 0x2b4c342834d0406 0x7540d083bb089e 0x67434486810a02 0x351c31486b9024e) (w 0x150c280882b030a 0x243404988270532 0x2d5c43841739216 0x1a840d0c91b033b)) (q (w 0x209c14c890302e6 0x242c6a3890d0126 0xc22049c919004e 0x1adc14e89030936) (w 0x6146a3809309ce 0x9dc1be8cf08127 0x18a479e834d1c9e 0x21c20b9c5430a02)))))) (q (q (q (q (q (w 0x1d1c48d81c19542 0x6dc486864d0d46 0x8dc1308a6b1a8e 0x61446582911206) (w 0x225c48b81731212 0x168420140938126 0x243432284b51056 0x24c35086b31236)) (q (w 0x351c2a185011216 0x14c31a40939232 0x534311405386fe 0x1e2c05a8e571ea2) (w 0x1134029869b112e 0x18a42808543030a 0x14c6f08a8880a7 0x14e04985430a02))) (q (q (w 0x232c11b8a6710e1 0x1ab448b8edd030a 0x1abc48686b11206 0x14c655891b1a8e) (w 0x3240ee40538a86 0x1dfc2cd82648127 0x37243fb87f1168a 0x6160ce890282e7)) (q (w 0x168420c8cf31641 0x7762a185011056 0x38d43c08f7907e1 0x293c4f4874b0b62) (w 0x1ba4378836d0822 0x1c408d8ee30dd6 0x398c5db4203896a 0x150c221425d9ef2)))) (q (q (q (w 0x219424a8bc48613 0x5bc2dc80711e72 0x179c28b830912ce 0x150c280882b1a8e) (w 0xa344718289004e 0x21ea184c28f107e 0x2d5c40e432596ae 0xa240138841064f)) (q (w 0x3ce424a885686fb 0xd345e2895900e2 0xdfe28b816f11aa 0x11d41e6c48b04bd) (w 0x30fc12d84551122 0x321c1bf8a851556 0xec0ea837d1032 0x145428b8da102ce))) (q (q (w 0xa341478d470bce 0x373c2dc83090582 0x20ac14480270c52 0x23520b3c5430a02) (w 0x25644ba8309836e 0x150c2808bf1150a 0xd5c1ee8cf086fb 0xdfe2a1850115be)) (q (w 0x1cc41be83dd8eee 0x20ac340828d0c52 0x351c35c85430a02 0x105e18584e702ce) (w 0x1d0a219c16706fd 0xb045f081b71746 0x99c0608702836f 0x110c5d0872c8887))))) (q (q (q (q (w 0xb0428281b7119e 0xd6c71d824d1726 0x6945f88cf700aa 0x1cc40f28777007a) (w 0x18a420b84330312 0x1a241448027051a 0x150c280882b0d02 0x139c0b38d470d72)) (q (w 0xd6c59240558616 0x2fc467b837d12ce 0xa2401385430a02 0x62647181671356) (w 0x1404314873107b9 0xa3402a8189036f 0x150c280882b0d02 0x139c0b38d470d72))) (q (q (w 0x1a040db40558616 0x351c35c85011056 0x150c0b3830b09ce 0x1f1419d8d7a8313) (w 0xa1c20c8ddf0b32 0x2fc467b882f06b6 0x8dc0c4800d000a 0x49c02a883d1046)) (q (w 0xa341478d470d72 0x20ac2d084e70512 0x59c18585430a02 0x156147883e801b) (w 0x13aa093c59d1b41 0xc244ac416797fa 0x19ac6d04189851a 0x113434d85cf03a2)))) (q (q (q (w 0x150c144828d0cb6 0x6244ba42878a02 0xa24006801f1062 0x6243ea82868313) (w 0x20ac314828f1b1e 0x14c00685430a02 0x36029800d1e16 0x30fc12d84551121)) (q (w 0x6262a18501150a 0x1fdc3798b1704e9 0x2d461f42879b92 0xd5c1438b8f150a) (w 0x351c2f385150a2e 0x3c2c11788291262 0x16e42d08921051e 0x233444d8dcf1266))) (q (q (w 0x150c280882b051a 0x2d6029828b001a 0x1422117c28508ed 0x2d46048bfb089e) (w 0xa2414585b9051a 0x150c280882b00a6 0x1a0435c40b5801a 0x14045f88d37036e)) (q (w 0xd6c58d42878a86 0x351c34081b719ee 0x248414688cd00e2 0xa24086801f050e) (w 0x139c2a185011056 0x195463d8bfa8613 0x1f1c0ee437d9612 0x7763f887f3155e))))))))) (q (q (q (q (q (q (q (q (w 0x7746e483091265 0x248414688cd00e2 0x20ac2d084e7050e 0x24c449785430a02) (w 0x776144810d003e 0x7760ee828f1051 0x10642ee87651685 0x148c2bb892106b6)) (q (w 0x17142e38da1043a 0x24bc2d0850103a2 0x32ac0db421d919a 0x1a6c10e85cf06fa) (w 0xa3c414844d051a 0x18a40ee8923150a 0x140441580530512 0x2d407a800d0a86))) (q (q (w 0x632006c0530516 0x33c45a682051bc2 0xd5c08040b58512 0x39d435c41dd816a) (w 0x351c13e8f510ca2 0x14dc0ee80b50516 0x18a429a837b00ae 0x1a5210ec5010a86)) (q (w 0x6240e88a570d02 0x150c28085171b42 0x21f2184cd470512 0x36244c384ab141a) (w 0x249411b8de5048e 0x1a521bec8d71306 0x352c093852303a2 0xc241ed837d0d5e)))) (q (q (q (w 0x8742d08d471c8a 0x140431480b503ba 0x3414582890a86 0x33dc0db40b580a6) (w 0x7440ea869517e6 0x1404357812703bb 0x8766a382890a86 0xc264b5801f0d71)) (q (w 0x368210ec3db0439 0xc24357821d03ba 0x150c1478d470a02 0x32fa0eec2890516) (w 0x19340da421d8c0e 0x8dc160828712b6 0x235c4c189251066 0x77465586a3130a))) (q (q (w 0x9c1458543051e 0x6320dacd470512 0xa24678820506fe 0x1abc4b541dd969a) (w 0x97c0db4287803e 0xedc1df812703aa 0x150c14485010702 0x15c0d281dd069a)) (q (w 0x7740da85370a6a 0x18a41478d47050e 0x2d414485430a02 0x21f202bc053001a) (w 0x261c16080b593da 0x2aac1e6826e824f 0x145428b803b0312 0x373c2a181d50b1e))))) (q (q (q (q (w 0x2acc6f2403b8a02 0x36840f1858d04b2 0xa2431485450076 0x3c2c280854318b2) (w 0x25aa01dcc37115a 0x261c160803b016a 0x3c2c31b8c37124a 0x140414580571b9e)) (q (w 0x340298289004e 0x11a2006c053051a 0xb04601403b956e 0x1bac4e78df680a7) (w 0x2d6149801e80af 0xa5c48180531231 0x344878293004e 0x626146890d122e))) (q (q (w 0x34bc06386f31679 0x2bf472b884d0f32 0x113425184a70926 0x245c0c480b51216) (w 0x2434314829b104e 0x2d61468293004e 0x20120c4c0c7150d 0x102420f83af0106)) (q (w 0x30442558c8a836b 0x395a0dbc375036a 0x16c1d783f70926 0x39c0c481b70222) (w 0x31241ba84a31822 0x209c48b801f1216 0x9c486854f0536 0xa3405a89090526)))) (q (q (q (w 0x32f41e98e56836f 0xdd42268bef038a 0x7562a78b031146 0x22120dac1b515e1) (w 0x2d1408a826d02fe 0x1fa45ea80c70de6 0x12546d18af1109a 0x15e4489890508f6)) (q (w 0x395a0eec2c1121e 0x20120eec1dd1516 0x15e40ee808319d2 0x6d41b882c1121e) (w 0x15e416081d51216 0x24240db89190d72 0x209c1498027016a 0x153c486829b1606))) (q (q (w 0x240c48b800d121e 0x1faa05ac28d052e 0x15e41e441b58b76 0x246c01389190c8a) (w 0x2c0c6a582930d5e 0x245c006890f0a9e 0x2d414682971206 0x2d0c24d890c816b)) (q (w 0x7844268ebb0092 0x2d143b48a931cc2 0x142c3d287a30e2e 0x15e4489802702f2) (w 0x21320dbc8cb00e2 0x15e4465849b17d6 0x2abc27b41d5921e 0x141c72986ef0f8a)))))) (q (q (q (q (q (w 0x15e401a84190066 0x24320eec26100e2 0xa4448181dd03aa 0x232c4878905036e) (w 0x1e9c502852e836f 0x75624d8bc9109a 0x240c11b81dd121a 0x3448789050522)) (q (w 0x21320eec65d1196 0x9c0e982598936 0x5e456b425f921e 0x3aec0248b4284df) (w 0x1c438787631526 0xa1e15c826f02f2 0x9c12f890d1142 0x147c0db860303ba))) (q (q (w 0x15e405a88cb1226 0x6de006890f122e 0xdc43cf8c33113d 0x12543688e570fc6) (w 0x344878579094a 0x9440608dea83bb 0x38fc3d286c1168a 0x19419d85e30fb6)) (q (w 0x295475d83ad0812 0x77401e837900ea 0x2014426870f0f86 0x250c16682b904de) (w 0x241428f81791142 0x243c2bc88cb1226 0x143a01ec54d001a 0x102419d8e53137e)))) (q (q (q (w 0x201403a8a55075a 0x395a12fc3791286 0x12943108d19092a 0x5bc12f81dc8613) (w 0x2f24070830904f2 0x240c35c8a2f055e 0x232c01e80271c96 0x245c2bc865d016a)) (q (w 0x34dc2a6800d121e 0xf627381b71212 0x2b5c2da87c31c1d 0x1c7c0b787b90df6) (w 0xc2420a840f04f2 0xabc5e480e1169e 0x240c14e8237145e 0x1914323891b0d4a))) (q (q (w 0x241428f803d0c06 0x43405a88cb1226 0x243c48b85790cba 0x242469b854d001a) (w 0x19140ea403d836e 0x352c481891b046e 0x34dc01e890d0d6e 0x19740db89090a9a)) (q (w 0x232c48b800d121e 0x12d464a403d816a 0x311c76f86c6836f 0x272c56a86ed18f2) (w 0x2f620eac7430e8e 0x1e3437989cb18f2 0x3de438e84eb0f32 0xacc1618f0303aa))))) (q (q (q (q (w 0xd442684b5036e 0x240c14e8237094e 0x32ac48686b11236 0x24142a68e871a6e) (w 0x245c05a88cb1226 0x2464086800d121e 0xd42eb41b7807a 0x62421e890c83ab)) (q (w 0x1c40ea80270932 0x232c0db890900c6 0x24640068917016a 0x704481403d807a) (w 0x241449d82f28313 0x1d143ce874313d2 0x246c481817910e2 0x243448d84b50312))) (q (q (w 0x18c2a68e871956 0x240c44e8919046e 0x243c05a88cb122e 0xd3c0c14189801a) (w 0x57c07e8121075a 0x57e2a68c4906ea 0x246c0dbcae910e1 0x18a47908cab121a)) (q (w 0x227448c84a7109a 0x3448788cb1206 0x19441f641c18532 0x14ac317824d14fe) (w 0x113411b84771a5e 0x246425382fb109a 0x243c48b8903113a 0x170c1bd86aa83ab)))) (q (q (q (w 0x37542498c8f1236 0x21c42518301121a 0x18fc0ea811d0932 0x129c17d815f0382) (w 0x227448c81891216 0x209c53582991206 0x344878629007a 0xf605a88cb122e)) (q (w 0x47632384ad13a9 0x7f20afc2890079 0xa3c4114189851e 0x9c0c4889d0383) (w 0x75605a803d02be 0xf20eec2c507e1 0x340ea8835051e 0x7f610e826683ab))) (q (q (w 0x2394322814110d9 0x87614589268283 0x324a126c289004d 0x6d446a844d15d6) (w 0x1bcc5a2852f0456 0x31c46788dd0e9a 0x6d62bc8dd3059a 0x234c2a68d4b0281)) (q (w 0x15e414588cd036a 0x37ba0a0c8d91092 0x14bc3a28a4f139e 0xa2c6a58927046e) (w 0xb34450895d0a9a 0x213a0dac027018e 0x6d442d889d0516 0x227442741b5804e))))))) (q (q (q (q (q (q (w 0x8dc634425f90b6 0xc2616680c705e7 0xb3418488a1124d 0x5040da828b04be) (w 0x75405a803d001a 0x5060af80270936 0x5040afc4990289 0x34dc2798c108283)) (q (w 0x7564f68886836b 0x352c4d681b512ea 0xa2c49782c10a9a 0xc2645b8886836b) (w 0x221a1bcc7450582 0xdf66a5852d182e 0x1bac1be83791359 0xa3c41e828b125e))) (q (q (w 0x9c24c8145036a 0x293c730831e836b 0x514147883d036a 0x263c01381790932) (w 0x340a0828911c2 0x1c2a0a0c03d016a 0xf9a0dac9d70416 0x1004054431f8202)) (q (w 0x30446ed8ded0906 0x3182054c44d06ea 0xb045588d2f0dd6 0x218c2538e5d1356) (w 0x2a44b280711ece 0x1134497898f0c52 0x34c7b388628153 0x28ac4b28c7700e2)))) (q (q (q (w 0x11340548101063e 0x3df2054c92f131e 0xb044708ab10dd6 0xb045584379925e) (w 0x8b4721888686fb 0xdf43a283191b36 0xde4032805f0d82 0x24bc1608179154a)) (q (w 0x26ac4a6899f11c2 0x20f40548975175e 0xa24013828f0516 0x2d4006898f11c2) (w 0x118445f40a9807a 0x1c45928a1f09de 0x25744b6874b0832 0xde644e82c117c2))) (q (q (w 0x30ac230879309dd 0x10640388b250a0e 0x26444bb896702f2 0x27f21bcc379046e) (w 0x1c4462837d894e 0xde400f89591bba 0x15e41434379804e 0x2ebc143c9311142)) (q (w 0x249c4958921171e 0x2a405a851f06f2 0xa24013828b051e 0x20fa1bcc00d007a) (w 0x624418889d003e 0x341bc837f906a 0xa24013828f0152 0x14c4714379807a))))) (q (q (q (q (w 0x233446988d5175e 0x341bc88d91046 0xa2c14780a9016a 0x14e01e8289004e) (w 0x8ac3798eab05f1 0x2bdc3308b0d0fd2 0x99c7098607049e 0x360a1bcc5790582)) (q (w 0x200424a8e5f1f0e 0x287c6b8438180b6 0x5b402e874b0d92 0x31c42484a50702) (w 0x233c46e80c90182 0x237c786405d8582 0x1d143f48d710632 0x1cd45278b45143e))) (q (q (w 0x15c08c43818582 0xbe202bc88507e2 0x1bcc4e78d7d11be 0x15c6b887990f1e) (w 0xc646cd822b0466 0x22146b840578582 0x1bb450f81190793 0x17402b87470e96)) (q (w 0x19cc1c083790192 0x238c2bc8d370d72 0x208c46688d5175e 0x3446e88cf11b2) (w 0xa3c0548141016a 0xf414480270516 0x30aa02bc0530a9a 0x17644286c900be)))) (q (q (q (w 0xc5c76f824916bd 0x1d34379871717c2 0x268c02e8d710f32 0x3040648237175e) (w 0x176013889d02f2 0x227402e837d12ed 0x1761448027051e 0x3b7c1bcc6c91ae1)) (q (w 0x1d2c3768a1f06fb 0x26441608be10e8e 0x1744c5896d175e 0x9c06080c9051e) (w 0x2ebc4a8405d8512 0x9c4a08939113a 0x12947c48e588703 0x1fb440b805b092a))) (q (q (w 0x5e453f8a4b118a 0x9c5d7854d1322 0x35c21e6c289051e 0x1bb450f83d39a22) (w 0x262c5f087470e96 0x9c1e6889d0582 0xf3614782890702 0x1d14527879d08cd)) (q (w 0x2ddc72a8b5e87b7 0x3e412882690e66 0x4541ed8317154e 0xaf415882d7046e) (w 0x231402f806514fe 0xc5c128824881f3 0x2ddc3a58deb0a7e 0x1bac37786f1149e)))))) (q (q (q (q (q (w 0x17c0328a7f046e 0x2ddc3a28d008493 0x9441348733149e 0xac411b86bb0d8a) (w 0x3e21edca7f057a 0x17c12483db0ea2 0x25b416b88c500ca 0xe0402e83cd1bba)) (q (w 0x2a405a800d0a3e 0xf41448027051e 0x14e02b8053070e 0x2184375878f07a5) (w 0x24c42bc891d1256 0xa3c5c78baf0152 0xa24013800d124e 0x14c01e828b00ae))) (q (q (w 0x1bac3c7837c80bb 0x17406480c104de 0x2e3c5d789310af2 0x14c493892b123a) (w 0xa2c14780a9001a 0x15c01e8289004e 0x2a4006805706fe 0xf41448027051e)) (q (w 0x2d7c72081be80a7 0x1d143878be1062e 0x20fa02bc23702f2 0x1f8441a889d1e66) (w 0xb5c28f80571902 0xa24013805308be 0x2a40c4800d106a 0x2d401e828f1046)))) (q (q (q (w 0x62444e883f1e6a 0x2d40068823106a 0xa24013828f0152 0x1004270405d807a) (w 0x11c418f82850016 0x110207ccb0508ee 0xce403e83f7090a 0x349c1008b0508e2)) (q (w 0x18a42a6837518ca 0x1d2418b407d8c3e 0x1c45f2850717be 0x325a124c2370832) (w 0x29fc43082af0aee 0x2ba443f405780ae 0x9c15f8a7f1326 0x15345488854863f))) (q (q (w 0xdec69780f901ce 0xc7c24984a31e8e 0xa24054800d0c52 0x17401e8053089a) (w 0x1c04124885481f3 0x31c180885b10ce 0x3d400680f9017a 0xf414480270152)) (q (w 0x212207cc05d00a6 0x9c05a80f908fe 0x3e601e84a70512 0x2484380807d1835) (w 0x124c2518ee517f6 0x213c0638873097a 0x3d407c88cd1266 0x9c0548141016a))))) (q (q (q (q (w 0xa2c02984a70512 0x3c7a03ec05d007a 0x23344278921018e 0x257415f8c6881f3) (w 0x15e11b805710b6 0xcec20c80711651 0x2f4063830110aa 0x15e22f82d700ae)) (q (w 0x3e402b8d3f1e81 0x129c03e86991a6e 0x2d4006851f089a 0xa24013828b0152) (w 0x15e02e8053007a 0x287c57e868711a5 0x238c2bc8da30fce 0x259a03ec8d9119a))) (q (q (w 0x1b7a07cc95d113a 0x3e607c824980e2 0x3e449382871241 0x1a1c07cc45f05ae) (w 0x1f4314851f089a 0x9c029805d00ae 0xf4054828b0512 0x179203ec00d016a)) (q (w 0x34dc07c428780e2 0x34314851f089a 0x14c14480270152 0x50403e86b900ba) (w 0x14e01e828b00ae 0x34dc50f8afd11a5 0xb042bc86610fce 0x233447288e30c8a)))) (q (q (q (w 0x1f435c805311b2 0xa24145802700ae 0x50401e80b5001a 0xd401340538152) (w 0x17607781ee80af 0x1f6491889d12ed 0x29fa07cc4b710d1 0x16aa0f7c2bf018e)) (q (w 0x8dc0138a7f1902 0x22744c2801f12d6 0xafc770401f804e 0x249444e8985003e) (w 0xa3c144828b004e 0x2a4029897b11ae 0x3405a803d0282 0xf645b887c803f))) (q (q (w 0x32a44c38ab10e8a 0x174c32d81ab0582 0x1524006897b1b3a 0x49c0d54053803e) (w 0x256c708838b1952 0x7c2a485d30c52 0x388a054c05312d6 0x2d608b89a901d6)) (q (w 0x1c44b586eb1f39 0xa3c4198179181a 0x25ec03186370582 0x34029896b121a) (w 0x14e0d780a9070e 0x14c054c28b1249 0xa3446b4053921a 0x2434126890d00a6)))))))) (q (q (q (q (w 0x7c2a486291aa6 0xa5401a882680a7 0x7c3d9891a824f 0x1da47ae836a8283) (w 0x1e744e7830513d2 0x2a4c387870d0e2a 0xd741b184e10326 0x1c4322851f06b6)) (q (w 0x33241c787268357 0x1e344de81c903c2 0x272c38b8b450f3a 0x6ac57187850efa) (w 0x15242e9882b09fa 0x5e44898905003e 0x50425a800d121e 0x30e470a41ab80a6))) (q (q (w 0x72454981e11b62 0x2d144e7877f137a 0x1fdc3f787f10e2e 0x321a182c07102f2) (w 0x16840d5831f8582 0x244c28f83051b92 0x1914029800d121e 0x8b457741ab8282)) (q (w 0x2a3c55e8b390326 0x2ac4387877d0fde 0x209c14c89030582 0x50432284b50356) (w 0x7c2a485d30a3e 0x6ae006890f00a6 0x1ecc35a81851235 0x15240d5890b0cb6)))) (q (q (q (w 0x9a0c2c053003e 0x271443841ab824e 0x9e45368b3086bb 0x86463182d10446) (w 0xd741ad84e10326 0x16dc038889701c2 0x2f24579419385ce 0x12ac31082e70326)) (q (w 0x246c2c88dcf1602 0x174c14a8827018a 0x6ac32e890f1226 0x9c1488903001a) (w 0x14c00f8549030a 0x240c48980c48433 0x864350891b14d6 0x61401381ab0522))) (q (q (w 0x243c029801f0ba6 0x275c12940c5801a 0x6161a184b50766 0x18846da81931099) (w 0x1a846e78b010956 0x1c40c2891b0b22 0xa44224890314d6 0x7c2a480270356)) (w 0x1974489890500a6 0x314302800d121e 0x30b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,1892581),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,153933305790469),(15,1966311),(19,1474612),(20,262470492037476336092465086485),(25,37783101282034713646080029),(26,8412530502476195242009),(28,4612122911576070422557),(29,436900846740488214),(30,11806925083316075372604),(33,1000293939306801620495058313269),(34,1261048030455603207),(40,126457260597391),(41,1892448),(42,138550747037720),(43,8412152194057900466201),(46,29319661219451688064376857),(49,1139536063473451095),(52,140202833797270),(54,119997989111268247358480454),(61,5903665252851260727429),(62,623986464415239727803475075113),(63,7785431311701242953865),(68,127006949040225),(69,1135012671898681500),(70,1032479775422553786822154231825),(73,2150158270771006118239077379776518),(75,436896997308620822),(77,38388006967749042118574128),(78,15436906723),(80,2213848007114865426452),(81,115154353777909426801123369),(82,77380661434355418943291554),(84,123157584019520),(90,402940847483264813884282026655532842024964),(91,1044949476249747589),(92,1135037413527748749),(98,8523215485910974537769),(102,72540235154328961650434077),(103,194072191590460),(104,193522570108959),(107,14020538904899987939393),(122,1966243),(123,60450976890614931597467677),(124,279803768539683864221103497247),(128,1080982120351064196),(131,53332421566534),(132,117659959230615),(133,38387564200851427920691238),(135,132504104075336),(137,1261090910469521416),(142,563009333559517271),(146,1157563653169553473),(147,8412535052256049545257),(151,1657456611449118793),(158,38385793065683884760547336),(159,4612194980714980384797),(160,15503638654),(161,118210990350469),(162,16913277052),(166,13154820243),(174,51177427936563469212387987540404125700),(175,1843324),(176,13245334269153927553118),(177,548888),(178,14899929238),(179,4612122919272316313636),(181,89618586804285),(182,1441214007528095761),(185,2576175537922622588514282166984740),(186,37783433354955435490443284),(189,32644723813277031559536645),(192,999917325649092740),(193,80273342496881),(194,8523215485910370385961),(195,8458527445913093390243843558252564),(196,12281446424),(197,594281345004146879235148103814),(198,810742502202318980),(199,1026915284316102788),(200,1026919682362613892),(204,32038674249289998237229062),(205,235851754430495),(206,6715186868708939669557),(207,756683909819277361),(208,9371765713302620479541),(211,819750800968704134),(212,1035927981531660455),(214,1035927981128999046),(218,1393962650317541072025037352467715206381183015),(219,6715186853313629298717),(224,100616588558360),(225,23958659166),(228,10920801280799883427865),(229,76776087740493725991239843),(230,15033966688),(231,1806001728584532012),(233,4612194980714175078429),(234,72540235212884004619952188),(235,107599010140683813456879657),(236,1108009217821368521),(238,123617277219031559224901678),(239,38388006967746293205008432),(240,1387177408666705956),(241,102266259734690),(243,572010484828979222),(247,34155880939179279103795225),(249,63473212974262819592171896764212158494),(250,1207024624592855044),(251,148380726276937133354443399985792811409452),(252,8892402627796626940069),(253,77078356138415229255475362),(254,940927521757171778295085572116),(255,4686035973815121715225),(256,1040449725382860996),(257,95042914203951230266087134462209335562234463837691924),(259,810733705035423879),(267,72541305133047479699775541),(269,819747502366515334),(270,125356607307840),(271,1080995317645164735),(279,9076766473646994022567),(286,12952928328),(287,631424986976117399559463297158),(288,1085469776657268881),(289,12101519016052702519301),(290,3579091736498683846664),(291,140202431144086),(292,609131486839352852615627350041),(293,314474553079777614144354091056),(294,1499188),(299,77380661402831324217852123),(300,15100985372),(302,122113314269300151913193513),(303,564558692109422070631152033820),(305,13423353928),(311,15385147566807593689129),(312,8560226112736668975239),(313,8412697197792869286036),(314,1261048030589820950),(317,77380661308245835431665824),(319,115154243088435036375621705),(323,609131486839280785675740586009),(336,9298127387684947132540),(338,124826092160020613624643610),(339,9408974489714014150812),(340,572024229395439647),(341,9371909852130196578344),(349,208915598368797),(359,105565935550637),(362,9482774930619923603497),(363,876630),(364,563009331411681309),(365,1139514621721690274),(366,125908511432725),(367,874016801191287242531287539721),(368,9408920459713430397040),(370,17046683672),(377,34154847921514999659569172),(379,32038895686787773401235486),(380,38085074311363110877102110),(381,864791194482745397),(382,37726427264749947154098793598728608058268772270146),(383,76171182117838041390915780),(384,14430011540),(385,77380661380303427321823394),(386,4270762866974951924544072476629522787133104153),(387,38388006967746290789105712),(388,11806997140911187042364),(390,13422362688),(391,22065294563952729677660177),(394,1035951624051941576),(397,2576145827361901163364765198000159),(399,4686035998007800373301),(401,1135037413527748783),(402,64682217385380668580044853),(403,45943867181353914962714648),(404,80273342496835),(407,119998505593084561550729220),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459208065542299657),(417,4612235513111626752041),(418,99143871148959455724503044),(426,139653077254172),(428,1026932878649892996),(438,1265581320789745743),(439,1085494517279514710),(444,7139687986974379765158985110437892),(449,1035941177416278150),(450,1035945575865442438),(452,574473397017020715468198314121),(453,139104731668681),(454,12101501009351378804744),(456,32702359271679509147837577537404581389164253167620),(459,29962188664695962821613673931158798998296909258770),(460,8412715214939754872964),(461,7708107969098552885788928985497623),(469,8449545648294411444359),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,65894242622850078675615876),(484,7139687986974379765158985580339204),(488,56830176156968597781785874137180528665),(492,53171655395067583412431608611286155295),(495,626467786025530756280291500194),(497,13577366650331427348521),(500,118210654445701),(503,1657386791655301168),(504,1842030525603495980),(505,4685981958111276752969),(513,572024230268117086),(528,277323052425788736680382013444),(543,7674750867053080682631),(546,139653010940118),(555,1108009767845380243),(565,2398346971949840908308),(566,14020390286112150470763),(569,9445881516150522241184),(572,1013428127551529110),(574,171523084387472046681721807486919905558536),(576,15237560095721782919194),(578,139653010940109),(579,1585320400450560031),(584,115465624213973144219402310),(591,131951932645510),(609,209464549187657),(612,15033172032),(613,115462211084421),(614,2555846082366163931527589801771038),(615,1148557009375387855),(623,12953387048),(624,1071984270166769830),(626,125357748822163),(636,9298240002967956168852),(648,70427677525886399153586324),(649,1261037034399662085),(653,139103590449315),(663,1441220604597764125),(664,21103644591356310488466182758950354988),(665,15385071001762416197637),(668,1108003719121903763),(670,13134545706772720951337),(672,1148541614467727495),(675,1148541613930717359),(690,14093884496543895789647),(696,12618144960200965808201),(697,11363649245956354228265),(698,4611978777144930369544),(707,2271899778577775274351287710793772),(708,436893145997950996),(712,1148550411634589793),(714,9335097462319832735945),(716,986396082614501511),(725,30527885995230375845429289),(728,67798375979969928268801065987965812802),(729,13503584177088541343790),(735,77380144848956864553672879),(736,15435874368),(742,1148541614467727558),(744,628946386297930151885490462885),(747,16980033632),(756,14430011413),(758,563017027993190429),(760,14430118095),(761,2150098845719447346883892655210500),(780,115461677083684204045934686),(793,8855419053362740609158),(795,16912449632),(797,13423026248),(809,9445872508951535780027),(813,17181769943),(818,2398355985748044693540),(820,4612235510914549719069),(826,60452046936892939937783861),(828,6652877960071084024494451570294788),(829,1878069771674361916),(830,38387564223370526038982704),(831,38387564200849226951163935),(833,139103656787996),(839,9445881522749001294014),(841,1153061708313116862),(846,9408979023553701355727),(847,1148557007093506231),(852,309519165997544756919495245870),(861,1751936540138848260),(862,33854018585804027250196524),(863,1769950938648330244),(864,1787965337157812228),(865,228700096462856),(867,1823994134176776196),(868,1842008532686258180),(869,99516138307731),(870,2693440830086247030804),(871,209465488711767),(872,1711436586065731685),(873,34155954870293305093668937),(874,1445717610041311280),(875,89464237222577360865640473),(878,3318029),(880,13209309965288424874031),(881,124832438024648248009474088),(882,7748667831708851914846762539794462),(883,25703489630),(886,3449113),(888,3514649),(889,3547417),(891,3318043),(892,3416349),(894,3547421),(895,208915598770267),(896,8523364146487838040226),(899,3800452665380647936007),(900,730469250679269274514310184966),(904,15033639008),(905,30528070408617471045214230),(907,3547433),(909,14352044320389790793794),(910,1783483730447679532),(912,1819512527466643500),(913,10920927390935567114248),(914,14942340130748496445506),(919,1253406),(923,10920801280799883444249),(924,3252549),(927,314470925933374897526839713823),(928,80273342496875),(934,3547457),(938,34154847944013755067801608),(941,756685010740740136),(942,1026900988382969956),(943,2576128491667288936085707345477676),(947,3579060207449779937300),(948,3514697),(950,900800198816596040),(951,864771401797632064),(952,14610298737421724516418),(953,1134987379439861884),(954,1143994578694602878),(955,131951194325124),(956,9298167939327006572692),(957,193520556679241),(959,3449175),(960,1720444884026400827),(961,3514711),(963,963850593599782998),(964,12618036865013211799574),(965,100065357119620),(970,14020088513050473570349),(971,1035908187637710950),(974,3416421),(975,3449189),(976,3481957),(982,108505778346419773397311553),(985,17114734823),(986,436896997912944662),(987,210015244607582),(989,11806479219254303629329),(990,684627416702812184),(995,3481969),(996,1148557009375502524),(1000,1008886589873487968),(1003,64987142326144359939711001),(1004,114856402354971227422957628),(1005,13134568224770857803817),(1008,15385039458423552778281),(1014,1134992872366907445),(1022,1337602078234935316),(1023,6198813155830516449320),(1028,51177427936563469212387985891740778502),(1029,17046904958),(1032,76171440408285519812329668),(1034,1080969473349263401),(1039,180324806451241),(1045,1071984270166999137),(1046,1085493419378811016),(1053,2150158273491347520844867620093956),(1058,140202162643094),(1059,16979877916),(1065,140753999110373),(1076,34155733495842075348271145),(1083,80273342496798),(1090,15089828501747556081668),(1094,1148555358832697534),(1098,118210789040263),(1100,1035946125218201747),(1102,4612194980714980483113),(1104,4612194980714644938793),(1107,14021128846212858257453),(1109,68727060570157),(1111,4612167959117216260137),(1114,115462211051653),(1115,1441221704109490207),(1116,886463599641378489965073776712),(1117,756688860038086696),(1118,1002816059322052934992117514246),(1119,34154552751081375735660552),(1120,262470492037476336092465086468),(1122,34154552665510234036535304),(1128,3948067158065498464297),(1149,517249969098023311461261407400700556984364),(1155,1032472520945181810018459394054),(1162,14093884498193834369118),(1174,58488323989294119294544935839466897452),(1187,14499438108649850052614),(1188,138546786926616),(1189,7895909108658213396501),(1191,2398346974700297912356),(1193,137455463973027),(1195,563005483120959529),(1201,12101519029247312207942),(1209,77379738971042148947386528),(1216,14905541226988472623148),(1227,1612356293946564646),(1232,15237582624166085640230),(1234,1585329197751713865),(1240,12618036868861838114889),(1241,12101573072442572193860),(1242,2892057),(1243,18858385502),(1244,1720444885033271358),(1245,1022608598670481767612419940439),(1246,89464237222577361268318233),(1248,3468379737509561810964),(1249,3468379737509561810952),(1252,1148536116574019782),(1253,3383639),(1254,2810185),(1255,3416445),(1256,3121505),(1257,70126147051756743531069572),(1259,4612235513113774637133),(1260,11806425149670295044113),(1261,14905446628856040898589),(1262,37781330178397317089099784),(1263,1153061708313116883),(1264,423386195406520339),(1265,1540282755446104086),(1266,1148539965200285846),(1267,1927609364018274324),(1268,3383679),(1269,3137917),(1270,4686035992508765798431),(1272,115462211281029),(1273,3121521),(1274,4612235519711716933712),(1275,11363757328498918924313),(1276,11363487112521276694553),(1277,11363568183911840456729),(1279,141295566454848),(1280,1612349146651205702),(1281,2892061),(1282,3121473),(1283,141304357945408),(1284,141295700901952),(1287,210562987049040),(1288,140204713099496),(1289,3121461),(1290,13134644792563942072388),(1291,1441187618913329169),(1292,1049422282772512792),(1293,8707894651363880632489),(1294,487305287043602413890328299680920874065986),(1295,3514721),(1296,2892097),(1297,16107708528),(1298,15237474527328594370598),(1299,631425288949317887835567218888),(1300,235851754487888),(1302,115465033918161135642271766),(1304,564564133899171536574528807044),(1305,3137857),(1306,1715931938080702534),(1307,16576921686),(1308,756688860037414952),(1309,572019282264440880),(1310,8486011239493997764656),(1311,3514653),(1313,226505905651792),(1314,262470492037476332793191841836),(1315,896315842521899142),(1316,175934678769712),(1318,8296352310013454361379438493581316),(1319,3416373),(1320,2951807853050911178760),(1321,4685968442362645954608),(1324,3383655),(1325,12953501736),(1326,819738705199775877),(1327,38388006967746292735410224),(1328,31133418946813199999639560),(1329,7084252354570109820981),(1330,1860047126156558406),(1332,18135842865286575351300104),(1333,426008),(1335,900767759061950487),(1336,12885426200),(1337,1612349146651058246),(1338,4612235486722340921369),(1339,10920936384940078211079),(1341,4612235490570833002516),(1342,15237506057473788264470),(1343,34155880939183128199897108),(1344,208915733127228),(1345,1008859098927800343),(1346,8560329705974398378119),(1347,16980033564),(1350,12101573059248230965265),(1353,10920927384338228887560),(1354,14093884496544566927454),(1355,1253428),(1356,12148080680),(1357,2150128559605231334346751075393563),(1358,100062068465751),(1359,1062975419631083684),(1361,572025876515373116),(1362,391842307055493139),(1363,2150098845719631791801134525636612),(1364,2629929),(1365,7932987261437885997188),(1366,1044961022799585444),(1367,3449161),(1368,15385147562956551528489),(1370,27649646686),(1372,436900846740586566),(1375,21104029996757999467943174895263260718),(1376,38388006967746293205286953),(1377,11363757328498919055401),(1379,14647012049144898576388),(1380,436893149219569672),(1381,3579091732649990471688),(1382,9445881522749001547998),(1383,1607853794636169276),(1384,138553499181212),(1386,3449129),(1389,563017030140936252),(1390,563017030140821564),(1392,1603349094557589540),(1394,13134536697924198768681),(1396,4685909879623765975069),(1398,8560226109437798129797),(1400,563009333559427132),(1401,436900845264027708),(1402,1080989267109322861),(1403,4612235516959917588540),(1404,1108009218089869510),(1405,2398355985748044693524),(1406,193521630584905),(1407,12618036865012607426579),(1410,118210789040275),(1411,100067437764742),(1412,1148555905367113890),(1413,1153045214564819104),(1414,4612235516959917514800),(1415,135254360244374),(1416,1878069768117198868),(1417,1589839391965487124),(1418,450644330033342736941573283865),(1419,864738961506115607),(1420,13208377720165357707305),(1422,475398294746773950404212629529),(1423,314470321470415540720478142508),(1425,1139543212245459092),(1426,2292152471877090238220027570757657),(1427,279808000370424893023302664236),(1429,153941761531912),(1431,3579091728799551922196),(1433,34156213174254881468891184),(1435,14352044306644888551455),(1437,8855401035659521876039),(1439,1711436586065436741),(1440,12101573072442572193800),(1441,99136086609449551411879961),(1442,3547445),(1443,2150190453584585897409895756611588),(1444,208915598770259),(1449,508960089106333704),(1450,1589814653826416708),(1451,4686035998006323879967),(1452,141304357945456),(1453,141295700902000),(1454,2531609),(1455,89464680070542517336350758),(1456,34156213174254881468710950),(1457,140203907653857),(1458,3481929),(1459,2695449),(1460,34155733401264832295149588),(1462,37783470270965980770877486),(1463,2951807853050911162376),(1464,756683907134595081),(1466,7707625168553632251807081982967837),(1467,3481897),(1468,1771072098453726330888),(1469,34156213174254881670037540),(1470,1387141674538803220),(1471,1612356293946564678),(1472,2629913),(1475,9445881522749001547966),(1476,196264503443464),(1478,14362878038),(1479,14362001472),(1480,100061396803607),(1482,100064081485887),(1483,30527332525343722908581896),(1484,594280739471172763566899650624),(1486,9445818456958974943392),(1487,37783433354955436497272868),(1490,139099495530524),(1491,115461875736729),(1492,7708107968795030046200775557259324),(1493,123615100264526885496700934),(1494,1715933584797696041),(1497,9445881514501053276311),(1498,314470925933343356385992605744),(1500,127008022913159),(1501,125908041670854),(1502,61146779985817524438604509915531132972),(1503,623991300413729154540505931863),(1504,13208332683068834390054),(1505,37783101282035263066349621),(1506,8707908163813708087502),(1507,14093884498192089227295),(1508,1135007172125007933),(1509,208915598630972),(1510,314474553079777614144354091049),(1511,8377269068686499480202566817071126),(1512,279800745413419528413704822792),(1513,4612194984563271237673),(1514,123314603042287727034376258),(1515,255041944922882352690147565590),(1516,983009019209995691254937231378),(1517,193520556793887),(1518,1837510434241421316),(1520,1441214007528095785),(1521,202317723689008),(1522,130868618288730361684992008),(1523,193522570109019),(1524,10201071640),(1525,4612194984563271082013),(1526,7674777890300112208007),(1527,1148536116574019785),(1530,31133566403653505653219348),(1531,1612358493171146819),(1532,13208440776058035019846),(1533,981897982156210240),(1535,1148557008099082270),(1537,4612194980717128130620),(1538,122408425186410819356295234),(1542,1878069768117198884),(1543,1720444884831576111),(1544,127008492937417),(1546,139654956302364),(1548,14130701413051953504329),(1551,13208364209366677250121),(1553,3726634145196720463891),(1554,13209454080476299665487),(1555,1459210814321369092),(1556,1603340847884836932),(1557,1771072098453726347272),(1558,9887819639268466335748),(1562,12101424440460527869977),(1567,108312969494662),(1568,1441220604597854239),(1569,135256105328833),(1570,84627611602420354080899078),(1572,127008023060630),(1573,14094897809208564785231),(1575,8043748802220925706402),(1576,29319919473868719998050326),(1577,194065480204296),(1578,72846230258488446756913284),(1581,311995045965322454789477769246),(1583,4686022485558174400572),(1586,968389382095954055),(1587,2398355985746165415956),(1589,1589840494832894014),(1590,29319144656548039114235912),(1591,4169401061503622676521),(1592,1711437685778686053),(1593,8892371093253386739848),(1594,125357748953220),(1595,1026936177184374916),(1596,1540282755445891091),(1598,572025878663118910),(1599,1540282755714834454),(1601,74357129229057802105979026),(1603,572025878663061564),(1604,572025878662840351),(1606,140203907678423),(1608,100064081731671),(1609,123708883927080),(1610,436900845264011312),(1611,140204713017532),(1612,84122438516868),(1613,1540300898059345987),(1614,17046683700),(1618,1335320),(1620,17114734824),(1621,17114833128),(1623,13134644785966536564809),(1624,7424248318089935559899494610419758),(1625,106112671072388),(1626,1612345298024800335),(1627,42706337997293956447681746303615811681),(1628,60450460408816211336028227),(1629,1585320400517718047),(1630,140202431144134),(1631,14020088513050138124341),(1632,1076486768202145926),(1633,11806479192864413949969),(1634,132506520920279),(1635,17047232638),(1637,4686036006805302992976),(1638,436900846740586518),(1639,4686035998008270037021),(1640,563003286044172348),(1641,923348437818704008),(1642,15237474527328594444361),(1643,1144037465621446861),(1644,1720444885033271343),(1645,74357424376962982666748038),(1646,139652338819167),(1647,13208377720165357969481),(1648,17046683712),(1650,508967237542608944),(1651,4612122919274128310294),(1653,4686036006804967432272),(1654,1581219),(1655,140204713033950),(1658,815243901531111464),(1660,1657386790648406055),(1662,465523892125557326400555437718122614956036),(1663,140204712902846),(1666,96718677764131257546350633),(1667,1603340847884836900),(1668,53332421566486),(1670,4612194978516762697788),(1671,9076883578784056991945),(1672,123622995624126564679229460),(1673,96723547763145947818197033),(1674,12953255960),(1675,1540281106178498585),(1677,628949710696188990089914540102),(1678,9445881516150522241214),(1679,15369576611),(1680,1603336997177827369),(1681,34155954870293305093595158),(1682,125908175888532),(1685,1950091627557437460),(1686,2924853),(1687,1108003719927685270),(1689,17114734793),(1690,628947897160025246942979834006),(1692,14094540948),(1693,936859236700397701),(1694,1878056574447427625),(1696,14093884491596093415511),(1697,1724939137335443526),(1698,17181843687),(1700,2150116177182228783602249391816713),(1701,17114661089),(1702,135254830145734),(1703,1108007568553951367),(1704,14899929223),(1705,135256105353441),(1706,132506722246871),(1707,9335137996365948010660),(1708,29319919473868721944338457),(1709,34156213174253781957345348),(1710,16912687228),(1711,633902378359595187678180262094),(1712,77380661420845722727334094),(1713,108211478923908318638039113),(1714,4665444488107986224187216522969223),(1715,13208904638571102101542),(1716,9445881516150320914622),(1717,138003609215111),(1718,125907571474579),(1719,132506252402889),(1720,123323420617485105863778370),(1721,250092300902379941463010287641),(1722,9076816020391130185906),(1723,13577312605486631624745),(1724,279807395833728110513388732462),(1726,1261055726500126728),(1727,9224480046622016987283),(1728,1085493418707771593),(1730,193520556761119),(1731,609136020754357694537387278470),(1733,176478126530591),(1734,70126147096801536703266948),(1736,125907571515539),(1737,28412966787175725985407001),(1738,16912449576),(1739,12953288732),(1741,1441220604597878837),(1742,139104396050647),(1743,72241878047169870420320452),(1745,1711436585125814325),(1746,981897982155882520),(1747,1013429776953188487),(1748,9335133426783810166805),(1750,1711437685778194461),(1751,1711436586065240109),(1754,4612235510914549817373),(1755,31133418915280303409061913),(1756,6653432572926306143524798847303729),(1757,172881056715544448323342376539369727229958),(1758,34156213124698790678741033),(1759,1261030437329993745),(1760,76775866352542144200851606),(1761,125908511432852),(1762,262463237744553761983627837444),(1764,14093884498193632993367),(1765,37783101291044111051563044),(1766,13208332681418627137543),(1768,17114661057),(1770,572010483352567839),(1771,14093426709),(1772,169883070341180),(1777,16576921702),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1782,945868635180155013),(1785,119687567288493311217205314),(1787,1711436585125814331),(1788,10920927384338698674184),(1790,14093884498193834369086),(1791,1035949974515990728),(1792,262474421489161483201370275844),(1793,27039040427022260400586103174857123343236390338564),(1794,93091014645392451370721300),(1795,12101528030949210136644),(1797,17047036030),(1800,140753999110345),(1804,15089914069593136472110),(1805,124826276812127629019258942),(1806,1134975281656963095),(1807,2150190453584401461496005454520324),(1808,92918531539076),(1809,6003845802397697481859374094794756),(1811,119688342114800850189107244),(1812,4685981958111478079561),(1813,4685864846374794895368),(1816,1010270297401675909507230244912),(1817,309521886228302930912519954473),(1818,11363487112520941248532),(1820,14093884491595489198127),(1822,28412966764657727445843988),(1823,14610330271413866733609),(1825,14610298723676822274079),(1826,131406069620886),(1827,436896998113927193),(1828,487302628465916385529092530473523625476100),(1829,1581108),(1831,8560320698774204096645),(1833,13577312604387119996969),(1835,119860593524918),(1838,13825712261),(1839,981897982156013608),(1840,11363757328497979400217),(1841,14905446628856040955950),(1842,6198808639032118452264),(1844,10330568523584068886553),(1845,77380661420849020725223623),(1846,1384611),(1847,193531093893217),(1848,702609372504858647),(1849,13577312601638340788271),(1850,1108009218089869462),(1851,4169459609949992255536),(1852,125907571605652),(1855,139104395911369),(1856,2576128492272046993798201755557932),(1857,4169428084752130891798),(1858,1157551556527964224),(1860,1080925489058750487),(1861,1085493418036633764),(1862,70126184003803232857030790),(1863,54407417829821393318453289),(1864,8855446084306689687696),(1865,2150158273491163044391430960373764),(1867,423386198627786759),(1868,1112516666678870180),(1871,193521630584849),(1873,11342643224),(1874,115457101755155197461012511),(1875,15436292198),(1877,1261055726500126740),(1878,1932095923027591238),(1881,128105319268424),(1882,15680241429890661425200),(1884,28412966764657727714304022),(1886,140753999012041),(1887,1085494517682479270),(1890,12885426228),(1891,2213847999418284015624),(1892,981897981954924726),(1893,9298271534214339633353),(1894,9224480046622017314999),(1895,1860056473280561246),(1896,10921224648302719737864),(1897,15435874328),(1898,16107380848),(1899,16107044888),(1900,631423777459952433327421112520),(1901,1080925489730412631),(1902,8449428510717728645217),(1903,1261055727171215367),(1904,139103254085660),(1907,572025876515356703),(1908,14899929286),(1909,8560302670631463428232),(1911,277330607695589446404731625488),(1912,572025876515119133),(1913,1384472),(1914,8301719449588602568728),(1915,38388006967746293205090369),(1916,115457101755155196991250463),(1917,1253440),(1919,139098421690392),(1920,11363433067675876753413),(1922,71632581495848822443917348),(1924,945894393560868001294238335014),(1925,16980517095),(1926,15089945617330784911409),(1927,124809201172684),(1928,14647043593583743614985),(1930,28991823966),(1932,30528070408622419048865812),(1933,139101643276316),(1936,139104731594977),(1938,139103522553952),(1941,255046176679795866753950859272),(1942,2213847999418552492040),(1943,139099495989288),(1945,9334737084178615410712),(1947,139098422247448),(1948,2398315440155648008200),(1952,139102046715944),(1956,17114734821),(1957,11807303351597028188180),(1959,10920801290145732263953),(1960,125908712800453),(1961,1607818055877165076),(1964,1384478),(1965,10330568534579856269337),(1966,13134536697924534214661),(1971,30527775260712291088408584),(1974,1581080),(1975,524312),(1976,15302074468),(1977,12618036865012607639574),(1980,1441221704109383721),(1981,67704531880377345194516553),(1984,1261037035473543173),(1985,51177326549277879107529656045695811590),(1986,1441187617906696221),(1987,8043721778971679006760),(1989,900773258164101192),(1990,15089733919008555704326),(1992,9334863232799689334808),(1993,65894242622850079749456006),(1995,99135717629532080812924953),(2000,1044949476249731207),(2001,1441187619047645213),(2002,1085487370991116421),(2003,122406174444903459155230726),(2004,12618036868861837647879),(2005,1612420616517640259),(2006,72543813890236556329541705),(2007,8560226109437798326437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743075 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a5c12280c91bcd 0x12d40388b9713ae 0x14c0a0844b0892 0x18143068913120a) (w 0x614006890f018a 0x196c35a829c8283 0x152408681411216 0x61413081af003e)) (q (w 0xb046ec85728283 0xa643d989031236 0x18340c28141104e 0x34487801f018a) (w 0x21320a0ca5b018b 0x64e06981859b6a 0xa4c01387b30341 0x31446581411206))) (q (q (w 0x395a062c053003e 0xa720a0c425085e 0x3afc0e288cb024e 0x31cc1a381211cae) (w 0x14c00681410402 0x312400f85d3047a 0x3044241890b1212 0x48606289091216)) (q (w 0xec41d783711d91 0x714026821a824f 0x395c2dc8ebf080e 0x50409383a7068e) (w 0x7c2a480c51212 0x11742238ab88357 0x64c19a4219896a 0x13c1cf8219005a)))) (q (q (q (w 0x152409381ab06b6 0x174c11e8903112e 0x164448d84b50c8a 0x24240a080530242) (w 0x6120c9c01f018a 0x12d40c981ab892a 0x240c2c8891b0c8a 0x7c2e980c5047a)) (q (w 0x240a0c9c12100a6 0x14c2e9823d0356 0x246c32281930956 0x24243148e110d42) (w 0x17ea0d5c01f018a 0x71458381a70646 0x16e475f8127009a 0x335c0d584dd0282))) (q (q (w 0x343148e110d42 0x197402984e70a92 0x117c00f80c51212 0x2462026c1930242) (w 0x13600f804d1e16 0x316275877b1809 0x224117412184ba 0x49e02680530c52)) (q (w 0x287c364877b0b61 0x1c3438a80c913d2 0x5e455281c916f2 0x1c425a82451d2e) (w 0xb0455886ea8283 0x2a4c0228e228327 0x3b444dd404580e2 0x69e3b587610e2e))))) (q (q (q (q (w 0x1c4a0d5cd45003d 0x3bc6158d09036a 0x12d4439817900e2 0x213a0dac6451256) (w 0x138433485b91cba 0x225409384ab0ede 0x2e3c2268ee9160a 0x249c2a4835b036a)) (q (w 0x14c35689310c8a 0x1ad40268289004e 0x6d6006801f0356 0x7162dc837b09c1) (w 0x39743b780d318ed 0x213c1668f2c8393 0x1ba438680b48433 0x2e3c0d389bb0486))) (q (q (w 0x31dc0d28bb9017a 0x152428f8e5d0392 0x8640da8387123a 0x9c006892702f2) (w 0x24c4038804d0512 0x7c0d586b50d5a 0xc146e440b580a6 0x11344158b8f0b42)) (q (w 0x152428f84470c3e 0x24c4322892b124e 0xa2401380530d5a 0x7c0d586b5009a) (w 0x49c0e241a7801a 0x69c05a8b1d171e 0x6ac35a8549036a 0x233205ac053003e)))) (q (q (q (w 0x6ac35a80b5051a 0x80205ac04d003e 0x2fec2f5876f0696 0x114c4158a851a1e) (w 0x14c2a486290c3e 0x2c1400f81ab0d6a 0x13820d3c04d06ea 0x1dbc05b85eb024e)) (q (w 0xdd458281a718ca 0x6ac35a804d0a92 0x343c72e41a7803e 0x1af20dac4cb0c3e) (w 0x36bc15c821507d6 0x198c20181e70076 0x9c43980ef0d9e 0x69c49184b50512))) (q (q (w 0x174c28f80b51242 0x24c4322804d00a6 0x7c0d586b50d5a 0x13201dc04d0312) (w 0xa3402640b5851e 0x7265ab8878834f 0x1340298289004e 0x207c02242018076)) (q (w 0x5e4375870f0ec6 0x287c3a481208433 0x64c022871516ee 0x32410c879d1a42) (w 0x1c40bc8ec70182 0x9c5ab887f0582 0xb5c006851f006a 0x21b2022c0530076)))))) (q (q (q (q (q (w 0xa24013812196ae 0xec0268053008a 0x1141938a6a808b 0xa3c100803b00a6) (w 0x1dca022c04d034e 0x71472e8c7701a6 0x219422681271772 0xd403880271ece)) (q (w 0x344c8804d0a92 0x259c4bb80b5107e 0x14c00f81ab0d5a 0xd414688e2806b) (w 0x6ac356804d008a 0x1af201ac03b003e 0x9141018b97049e 0x89411684b500e2))) (q (q (w 0xcec73187e0808b 0x32422e82190d8e 0x5041128045017a 0x2a9425a8e970c3e) (w 0x2aa412e404582f2 0x80c06486c71c46 0x2a94022882b0b42 0x3a5c144802702f2)) (q (w 0x1540d388e300e2 0x26444a889a312ce 0x15242e9800d0a3e 0x7c0d586ad009a) (w 0x14c01a84b50076 0x11418f803a808b 0x13201ac053006a 0xd401380458512)))) (q (q (q (w 0x2d651989b8806b 0x2ee41b78701196d 0x6ac029845f06ea 0x13400f828d051e) (w 0x14c1928976824f 0x9c01d81ab0d5a 0xd4093801f008a 0x69e4dd8ab48283)) (q (w 0x7c2a4804d034a 0x6960298141096a 0x13400f8549034d 0x69e0298141096a) (w 0x78a0e2cab500a5 0x22c04a82ad0412 0x2ea045c0d30166 0x17bc00a808b0912))) (q (q (w 0x1144212843b0bea 0x35f418f88888117 0x9c27587990de6 0x186404583af00b6) (w 0x12d401d81c513d2 0x340c883330282 0xa3465b834f068e 0xa1413e828f034a)) (q (w 0x5a402681a30502 0x6ac35686b5008a 0x152402981a70112 0x20fa01ac035003e) (w 0xa3c01a8089864e 0x1340298045004e 0xec00f81ab0d5a 0x1c40bc89dc806b))))) (q (q (q (q (w 0x31dc4728027017a 0x25a4226828d0512 0x174c5ad804d024e 0xd4499800d1326) (w 0x7c0d586b50d42 0x2ac43c78e6e8077 0x2394006899300a6 0xa2401382c1051a)) (q (w 0x24cc2e98b5b009a 0x6ac35a86a1006a 0x13aa01dc03b003e 0x1e3c3f481150736) (w 0x2ac45a287450dd6 0x5e416080c71cc2 0x2ac40568218808b 0x1c40c981191d8e))) (q (q (w 0x11443381b512d2 0xa3400c88e502f2 0x264c029851f0076 0x9c16089a7001a) (w 0x2d6c314804d0512 0x1a8401a89330ba6 0x3600f81ab0d6a 0x3401dc28f1081)) (q (w 0x6ac3508035009a 0x1bc44f3400d803e 0xd61518a44803f 0x31da022c4ad18fd) (w 0xa4c013404d9cba 0x22e3ca88fa80a7 0x207204ac2610539 0x9a056c82f01f2)))) (q (q (q (w 0x191415440b38d96 0x37606e802681f3 0x215a093cae1197d 0x369c7c94141894e) (w 0xf0a0b4c42d0846 0x399447141918016 0x68e11b852e8327 0x23320d2c4d50731)) (q (w 0x2640ac41938326 0x18ca0d3c4fb080e 0x187428841ab8022 0x6aa0dac68d13be) (w 0x38401341ab802a 0x646008819081c3 0x1dc20e2cc6b09d5 0x128c0d541e3867a))) (q (q (w 0x12ac0b242018926 0x82621681aa8407 0x8663ed83c70bc5 0x49a10dc23d1241) (w 0x1ccc5a287a10fd2 0x3c42093c2c104ca 0x3a7a112c1190182 0x462117cdbf136a)) (q (w 0x126c42742439e22 0x9f67358d5e84a7 0x189c3488a270d25 0x2422140c4d50d46) (w 0xa166a58561051a 0x382a148c4ff1785 0x28cc6fe4285850a 0x3d6214ec2f1116e))))))) (q (q (q (q (q (q (w 0x35c3f4874d116e 0xa3448180270582 0x35e1498297050a 0xa1648b816d1009) (w 0x35c149c4990c6d 0x3ebc74540d789ce 0xbf2154c42f0692 0x1b444fa87dd082a)) (q (w 0x191427f85a30af2 0x2dea156c6450aca 0xb46119857d02fa 0x239217ec64b0805) (w 0x274a182c8d71a96 0x1fc14a8e8d000a 0xd342ab800d08ba 0xa3c46542959b22))) (q (q (w 0xc9e3158af88647 0xcf64008b7118d9 0x3ba21a5c00714b9 0x7621aec00d12e6) (w 0x134412b41d98c56 0x31c212bc00d0c4e 0x2b32156c2ad13d6 0x18c426d89c907fa)) (q (w 0xf541bb843e86c7 0xd1c22687791176 0xdbe30d845c86d7 0x13ec1b8c4d71925) (w 0xdec2148c9286f7 0xdf65e58ba886f7 0x2e21bfc0df0ffd 0x17fc2fe80a70aa2)))) (q (q (q (w 0xd8437140a78482 0x37b429c875a8173 0x3e1a1c0c44d1a72 0x334a1c7cd3b0906) (w 0x2c3c1a383810096 0x11345f786311cbe 0x67c5294381997a 0x404436838f05e2)) (q (w 0x12ac3158b0f119a 0x168c2e984df1dd2 0x3446d838111ca 0x3821c7c35b1196) (w 0x233432e81930582 0x91c6978e5e8737 0x9c58984ea873f 0x2f41cd88cb0512))) (q (q (w 0x38446ff8d390956 0x137c00686a1089a 0x2392144c62b076e 0x12940c941218242) (w 0x26e43fb874d116e 0x239443682f1097a 0x137c46688e30512 0x279c20c8a288513)) (q (w 0x35441b584ab11a6 0x139c51c88bb01b2 0x2f414488e10776 0x137c2268d390736) (w 0x27a4372436b91c6 0x1cf432387dd14ea 0x73c54d8a450cce 0xa8c11585db0bb2))))) (q (q (q (q (w 0x103c4558d9b0632 0x640c084ab09da 0x8ac39086dd0122 0x366c0b683190546) (w 0x4ec09c8b110e8a 0x22ac4248a3f143e 0x237446784a513ce 0xe6c05e83c5111e)) (q (w 0x137c466844d1a72 0x24654c80268033 0x23841b588230032 0x144a00cc8e30512) (w 0x6c36041cf9e22 0x4ec07880eb1be6 0x28fc08a811b09d6 0x2c444f386eb0f1e))) (q (q (w 0xb0400f4289818e 0xa242528848803f 0xb041e288dd119e 0xd2144c4df119a) (w 0x83425684b303d6 0xc64275813b0272 0x1d143c78a3f0626 0xd61608b1113ce)) (q (w 0xa241b5c3231045 0x64471809111aa 0x13c41e5813a8033 0x2c444f3878f147e) (w 0xe6c06c8849006a 0x238c46e88cf1472 0xd605e84df119a 0x34bc72f84d90241)))) (q (q (q (w 0x113445d8d4f01fa 0xd446a862b1472 0x6426f88cd11c6 0xbc425e80b4806b) (w 0xe6c466886d116e 0x52449640b589be 0xc6409c823305da 0x28fc4708d9b1882)) (q (w 0x279c69987450f1e 0x11ec26c8dff1622 0x37c42484a915a2 0x40c67a875b004e) (w 0x3446e88cf0162 0xe6c46680bd09ce 0x239443688cb09be 0xe7c4718019016a))) (q (q (w 0x18ac22680b511ca 0x93205ac01911c6 0x3bc25b88cb1c7a 0x137c05e839b11aa) (w 0xd441180b510da 0x15fc578403591c6 0x35fc3ad40b5882a 0x397c1bb8655048e)) (q (w 0x2fbc1a78381013a 0x3b6207ec44d1b86 0x2d52090c3bf09b2 0x234c4708afd0832) (w 0x223c1cc8f49048f 0x29c32b868c8513 0x223c123833d0d42 0xffc1fe80e70be2)))))) (q (q (q (q (q (w 0x27241ad82890062 0x397c42284db089a 0x3f4469833b0242 0x6401a862b0602) (w 0x3fc46540a7801a 0x397c42280a71046 0x6400680fd0242 0x6601a83010c56)) (q (w 0x233447180f910d9 0x6600c88e509be 0x46a01accd11571 0x191c56d40a7803e) (w 0xb046688e4681fb 0xdac26f88cd096e 0x6446a886d0122 0x181c57d424791c6))) (q (q (w 0x3d2a144c2bf0bda 0x9e4013433d818e 0x39613080e484f3 0x9a06ac0d5004d) (w 0x9dc01340e381c6 0x95612a802684ef 0x632169c2d3004d 0x2e9c013418d84c2)) (q (w 0xb6e16d802686d7 0x9a1ccc4e5004d 0x33d4013439b93e2 0xebe1308d8c873f) (w 0x9a0a1c143004d 0x393c01343b3948e 0xefe1308f908777 0x9a1e1c26118a9)))) (q (q (q (w 0x984518414d829a 0xf361308e8e8797 0x9a1e9c26108d9 0x9842cc418b8316) (w 0x81e130820687b7 0x274a1c4c2610711 0x6d4013426184c2 0x13fc2d188b8804f)) (q (w 0xf760b8826c836b 0xf9e2c389bd1489 0xfae24a84a50355 0x29d21f6c0c91e01) (w 0x2fac5f443ff8c8a 0x20fc2bc849b1036 0x35c411883d0932 0x1a8c75e8835070e))) (q (q (w 0x197427c44018c4e 0x199a203c49702be 0x15e461487a10fca 0x277c22e42c7858e) (w 0x5b63a2816c882f 0xe9405d80590eed 0xff42028135069e 0x186c30e865706de)) (q (w 0xc740d4888d0d26 0xe1c06b800d0a8e 0x108c27d86270c82 0x95c0d584d70936) (w 0x189202cc6a3092e 0x359205dc65704aa 0x1ddc0d380990b92 0xe9405d81350166))))) (q (q (q (q (w 0x5641a78459073a 0x135c21184fb0936 0xea403a87768133 0x2ce4ef83fd1a76) (w 0x56404c845d029a 0x340848059012a 0x189c320838701ae 0x126c21184fb03b2)) (q (w 0x125c12b81ab09ae 0x166006809d0d46 0x126c211815909f5 0x125c12b81ab09ae) (w 0x212204cc6a30516 0x236c46c88cd058e 0x2f8458887448177 0x15e40bc8b9e8213))) (q (q (w 0xb340638109124e 0x398205dc0bb04be 0x5e429e81359a5a 0x23844c7899910c6) (w 0x190c766869082b3 0xcec22c81590176 0x114405940bb813a 0x93404c80bb08ba)) (q (w 0x108c24d80590516 0x189c12b81ab09ae 0x101c00686a301ae 0x57c2008387092e) (w 0x266211820880b3 0x3492059c9cf1501 0x13c1d9818b0c3e 0x13e0a683a70762)))) (q (q (q (w 0xb8c15383210441 0x12d44d040bb83b6 0x62e15a81dc82b3 0x69e165817d1b95) (w 0x27820d4c44d17dd 0x18146da40bf817e 0x293c4e781fc83b7 0x7f611e892e83bb)) (q (w 0x125c24681d90355 0x82649281d99ade 0x1452110c4d504f5 0x9561a4858d0aa6) (w 0x63213dc0bd0211 0x145422e8037040a 0xa9e30986151d32 0xb0415f814112ed))) (q (q (w 0x10ec6cf81f8856b 0x2f8450b8975101a 0x6341368a4f0e8a 0x149a0fcc8d502de) (w 0x2eec136835b0362 0x1fa42f78319168a 0x368c4ba87450f52 0x19ac4bb81091622)) (q (w 0x2ab428e84fd0aee 0xd342ab800d12de 0xdc0fc41b1856a 0x235400680bd0362) (w 0xd3415a82a70c82 0xbc74641b18aae 0x6c41308e79000a 0x6c61a68557001a)))))))) (q (q (q (q (q (q (q (w 0x242a0fcc24d1215 0xb8e46a82c7851a 0xad4253894b14fd 0xc860598744856b) (w 0x3121b7c2c10cc5 0x9741b787e7143e 0xdbe16086450642 0xe762a98fa50761)) (q (w 0x242a1d2c16f0fb1 0xbc443d43b3851e 0x8e611c8e768803 0x165c43482af192d) (w 0x1a6467780a50956 0x101e7088958814b 0x32aa052c8a90149 0x3e14298441f8aa2))) (q (q (w 0x3492211c3131ef2 0x155c1d8442981b2 0xd346c8807f085b 0xb3448c44339a3e) (w 0xf54254443d909a 0x113c2198169087f 0xa520b4cd1f1b22 0x113468f816901b2)) (q (w 0xfd400541698536 0x182c58c815c8883 0x9b4133817102ee 0x114e1148e728887) (w 0x64222ac2cd1621 0x286c1d683d707ea 0x113c30f834d0ab6 0x10cc6c88d1f00fe)))) (q (q (q (w 0xebc2ca844087af 0x5a42ab861f075a 0x347c219807f069a 0x1fe1eb8d91089e) (w 0xf5c03f80dd0529 0x6aa03fcd1f089a 0x123424b8da717da 0x36443bb8077069a)) (q (w 0x2fb206ec07f116a 0x4944814169884e 0x3af414c828f024b 0xe841fa82011022) (w 0x1fc1ea834d0852 0xa542ab83ac852b 0x22d46c8877700ee 0x1dc216834d00fe))) (q (q (w 0x22d41a68d910eee 0x1dc19a429580fe 0xf0a03bc3b1074e 0xcd419c83ad010a) (w 0xd341b58d911a3e 0xa542a9807f116a 0xa9c0928640810b 0xe1c087828f0536)) (q (w 0x124c2e9842906d6 0x1dc21283d50022 0x1fc68f8d91116a 0x2141a682950aa6) (w 0x3c3c2c58bc480ef 0x71c556407f8952 0x17bc70840858aa6 0x43c0e38a9e821f))))) (q (q (q (q (w 0xb404380850c26 0x109403f844f1a4a 0xe9c1ea84370876 0x154c03b834d075a) (w 0x43e249807e810b 0x4966c085530946 0x20401683891a49 0x17bc32d4295869a)) (q (w 0xb401b83b10a3a 0x6046e18553069a 0x632016cdc31a3e 0x154c69985d10552) (w 0x3a2c1d8802f1d16 0xb424184a9087e 0xd340ec8375024a 0x3842016c0850aa6))) (q (q (w 0xe1c06b86b3054e 0x17da01bc553069a 0xdc568858b0d5a 0x3a341c283a307fa) (w 0xd34042802d001a 0x20b4254402d8aa6 0x98430f807904aa 0x81c1ed8d251646)) (q (w 0x1dc1a6802d000a 0x10941d540058aa6 0x11440c883af066e 0xb62a9834d1a3e) (w 0xde008842504e1 0x2ab421d81c7010d 0xcd419c83ad074e 0x347c0168d2501a6)))) (q (q (q (w 0x129424a803700ee 0xb61a68553000a 0x125401682950739 0x162a9834d000a) (w 0x64401b83bb0779 0x129469284950c3e 0x5342a98d1f01c2 0x1fa016c34d000a)) (q (w 0xee41de83a7086e 0x5342a98d1f066a 0xb6016834d000a 0xde01b842f1f41) (w 0x1fe1dd861f0735 0x1fc1a680370059 0x1472016c553000a 0x2e44485408584ee))) (q (q (w 0x19042f78084810f 0x1fc1e08fa10c26 0x113c692814d1a3e 0xd342a98005005a) (w 0x1fc13b8aac80ff 0x14016844f1a4a 0x129c08740058aa6 0x19b42df82da805b)) (q (w 0x2160698d6c80ff 0x28b203ac07502d1 0x42206bc9cb13d2 0x3543bb410f8582) (w 0x4960028dc30286 0x2d140cb81951011 0x198c3d487e90a52 0xb342d186451622)))))) (q (q (q (q (q (w 0x198c2ea8b7e8287 0x3b7c7c6414d8cce 0x345c1e841699a22 0x71e0b48d708323) (w 0x1b243778b7714ed 0x29cc231425582d2 0x16941b389cb14b2 0x741bc42618966)) (q (w 0x391a138c6f1143e 0x9c213bc57f1692 0x9da138c7831f52 0x9de25b84eb13a2) (w 0xa562758a030271 0x35e25a85a301ad 0xa9e72180c10d81 0x181c5a289f90499))) (q (q (w 0x168c27584030f32 0xb9c7d1824c8553 0x1b9c77c42db99fe 0x3446d82db11ca) (w 0x232c25b84df119a 0x1a9c68e42db90da 0xdae2678f40866b 0x2ba41268a970209)) (q (w 0x31dc4248d2f000e 0x137c46684a704e6 0x1544436862b089a 0x2122003c4931b3a) (w 0x23341bf839f15d2 0x283c752410589be 0x1c470841906eb 0x3446d84bd020a)))) (q (q (q (w 0x234c43684df119a 0xd8e1b18200800f 0x1c472836b0d32 0x1e226849911ae) (w 0xe041bcc493189d 0x23621bfc4a3111e 0x12f4082873f1a4a 0x235c1c7837f11ca)) (q (w 0x1c1c581d911c2 0x137c466800d11b6 0x1e436862b089a 0x138c69781031195) (w 0x18ac0038d4f09ce 0x3cbc2498673089a 0xdac26d8200820b 0x1c6a7810511ca))) (q (q (w 0x232a003c62b089a 0xc1403482810506 0x6446b81d911ca 0x3b9c4364105800e) (w 0x64c08288e3119a 0x137c00c88d70936 0x18b47084007800e 0x234c1b08a8c8033)) (q (w 0x15e455788d90aae 0x67c3dd82d90e8e 0x137c466800d11b6 0x416400800711aa) (w 0x67e4008b710ea9 0x2124048cbd70121 0x234c1b0819f02a6 0x137c466800d11b6))))) (q (q (q (q (w 0x238400388d501de 0xdec08288e0833f 0xc1464984fb0856 0xc8c41186a309ce) (w 0x23540c989ed11ca 0x233424d8849000e 0x21b424c88e309be 0x1b841e78a9a820b)) (q (w 0x1bf452c813b0272 0x1fa43ee82910e9a 0x232c4558667049a 0x16446c80bd0af2) (w 0x2374470819f0aae 0xc1400688db119e 0x2394191882309ce 0x233400388d513da))) (q (q (w 0x234a0cfc8e309be 0x4140cf8e110122 0x1a8c191882301de 0x64c4f688e50c4e) (w 0x126c1f088e31092 0x236c4368c930932 0x235426f88cd001a 0x362c16d4091800e)) (q (w 0x238400388d510da 0x91c6778f410b7a 0x18a082c09111ae 0x1ab41c586410aa2) (w 0x64c15488e08327 0x3446d88cb0c5a 0x2334123800711aa 0x1c15581c109be)))) (q (q (q (w 0x414472809111ae 0x235c1238ba51196 0x364c43640918122 0x1c46a84df119a) (w 0x70442480910956 0x232c12684a71196 0x91c1b888d6820b 0x21b2048c091020a)) (q (w 0xb0404888e513da 0x137c46688cb049a 0x414471800711aa 0x24607789c0800f) (w 0x8cc13281f10bbd 0x1240cc4105857a 0x64e1778e388093 0x265a0ccc40d0bb9))) (q (q (w 0x82c4cb419f99f2 0x3418a41c1981e 0xf94160837c83e3 0x91e2ab8d4a8417) (w 0x842bd86c917b9 0x2fe2140c50d0a16 0x1b1c12e416182c2 0x2f1c40e42919f02)) (q (w 0x29644f48f088553 0x3a8c00342ab8b46 0x126115804885b3 0x5dc2218b471b99) (w 0x9b4305824f04a2 0x277c4f242db84ce 0xc1635184d50506 0xc141418e45043d))))))) (q (q (q (q (q (q (w 0x3d9c0a0421f801a 0x25b402b895900e2 0x12644b585510aba 0x2520a0c3b31062) (w 0x3b1a182c6410c5a 0xa4218ac0c900ca 0x1d34379871714ee 0xc2c35683048647)) (q (w 0x7e40a083b3035e 0x14e02980068283 0x5065c7814105c5 0x6c40fcc2b512d9) (w 0x339420c81b192b2 0x248c1d98007046e 0x5044ba85a3171a 0x6c215ac00d12de))) (q (q (w 0x1c0a089750766 0x7e20d8cb8d1246 0x1c0a089750766 0x33920fccb8d1246) (w 0x10640fc80a50b42 0x25d400382370362 0x25e45c689230282 0x1bba052c24d056a)) (q (w 0x1b3408d85211d6a 0x50611b807116d2 0x242c052849912d5 0x3a441d440a5858e) (w 0x22620d8c46f090a 0xb6a07dc00d01f6 0xd5c18041f9817a 0x243c03b8908856b)))) (q (q (q (w 0xc160068880858f 0xdae77988a1000d 0xdc60bc87fd1bf1 0x1e3a1bdc2cd0ccd) (w 0x116c01b437d88aa 0x128c1bc437f8926 0xbac11683f086f3 0x3de470c83130632)) (q (w 0xe1620c8cea8703 0x256a1c4c57f1995 0x11c41bc838f8932 0x136c0d5439d889a) (w 0xe0c2e641ab89b2 0xd640e5844d076e 0xccc32e800d198a 0x230a0e5c77703b2))) (q (q (w 0xccc0e5839f8932 0xe8673680628397 0x3e5c0b58ab10ec5 0x1e5c44d824d000e) (w 0x34145828d194a 0x1dcc3ae833b0f16 0xd1c1a9876d0742 0xd4e19981cb0f0e)) (q (w 0x21aa1d0cced0665 0x72c3c3816b13da 0x72e19983a11136 0xe7a1d0cd330eed) (w 0xd641d087750396 0x1e2a0e5c33306a6 0x154432083538c5a 0x72e0e587770d66))))) (q (q (q (q (w 0x1f9444d816b0cc5 0x14f444b87a10516 0xcec710800700ae 0x1e5c3ae81cb0fa2) (w 0x11344a98643001a 0x5ae19987870c56 0x5ac4618e7f18e9 0x32943c383330eee)) (q (w 0x3294199416b8666 0xe1c0c1823c86b3 0x308c19187a4873f 0x225c12681790a7a) (w 0x3469987970eea 0x1d043bb839f1136 0x1d74199833b0652 0x9321cfc16b06b2))) (q (q (w 0x1d8c44b879d0a7a 0xcec00687971f2e 0xd640b5875d0666 0x1a0b5c39f0eda) (w 0x5ae0b583599c42 0xcca1cfcca9118d 0xdbc1cf43a19cda 0xca43a0828b1136)) (q (w 0x355c3b981cb0fa2 0x30fc19c87770aa2 0x5ac1998d1f0eda 0x5ae3c583a1000e) (w 0x5ac0e5c24d0f15 0x1c47b3884682d7 0x226c24c87d100ae 0x146c3ae8ca508be)))) (q (q (q (w 0x39fc452433382d6 0xcce00387770666 0x1e1c03183530715 0xccc0b5851b0eee) (w 0xa5c199ce210ee6 0x5ac072830086a7 0x1e1c02b810d026e 0x5ac28d838700c6)) (q (w 0x8f424c87d1000e 0xa6441040638306 0x1dcc1a9884700c6 0x129c07240638666) (w 0x5ac0e5833388ba 0x32643b98063066e 0xa5e14b800680c7 0x3a1204cc4370131))) (q (q (w 0x1a8c12b4337801a 0xd4e0068dfe84af 0xf4a1cfc00d1d4d 0x53c03d43a18ada) (w 0x486318812080f7 0x3b2a0a7c00d1ac1 0x1427c43a3800a 0xd760ec835c8753)) (q (w 0x23021d5cd1f07bd 0xcac01443af8656 0x91625982448053 0x702016c4990059) (w 0xb040ee41c1841e 0x83e6898a0883bb 0x1fa11fc63d047d 0x74405d407f8cde)))))) (q (q (q (q (q (w 0x7462bf8db88177 0x8620f6c1ed03ed 0x7640d241f78af6 0x8662d1831a834b) (w 0x1a14dc29b000d 0x1564003431b8abe 0xeee2b080068773 0x1a146c28d000d)) (q (w 0x1e400340838106 0x1e040800680f3 0x63a040c1af0359 0x6bc0c6418f835e) (w 0x6b60d78562831b 0x111204ac1af0129 0x15a41cb41af8362 0x1464102818c8363))) (q (q (w 0x1dc490418d8a2a 0x15440c64205924e 0x18c7738876872f 0x1dd435a876f0582) (w 0x1ddc0318c8d0cb6 0x2774659876e877b 0xef42ae876d00e2 0xd641cb875d02f2)) (q (w 0x1ddc0318301017a 0x32643de833902d6 0x6ec4538eee877b 0x1c479c43c1837e) (w 0xc6c3b6875d02f2 0x18543208e110aa2 0x39400b845d0d66 0x32643de816b0eee)))) (q (q (q (w 0x5e24d8cb30ede 0x1e5c14b8db710ed 0x60c3b7800d047a 0xef43c38c990f7a) (w 0x49a072c0170fa2 0x9141da8e1f0b06 0x1c408385751e56 0xc54552825506c2)) (q (w 0xa420c1c2c102f2 0x1dd43a286eb1dbe 0x2a943b68d331562 0xe5c3ae81790306) (w 0xca4006879706b2 0xce40b587770e82 0x32643de83bd0f0e 0x5c3e880e50582))) (q (q (w 0xa9a00bc1cb00c6 0x45400e8edf057a 0x1d0c374820f062e 0x18e07789a312a2) (w 0x743638e631929 0x11943048b19136e 0x272c52c8fa918f2 0x934146823700c6)) (q (w 0x12dc07789a312a2 0x19045ac89190c6e 0x79a00ec6270ce6 0x24c400e89af05e2) (w 0x344cd863701de 0x259c4d5823d0aba 0x18e11e892a803b 0x24c44918e7f1241))))) (q (q (q (q (w 0x2802072c1fd047a 0x1ebc248416b8b5a 0x103c65d41838fea 0x4400580168397) (w 0xac33c400b802a 0x2bfc39b81bf032e 0x1c41b0877f15aa 0x662008caaf1f2e)) (q (w 0x29bc41740158b4a 0x123424b8da48057 0x79e2bc826e8333 0x956060825104d1) (w 0x27412d8d75189d 0x1c0423a87d1161e 0x22b41a783471556 0x9a62268c650c72))) (q (q (w 0x1e0038079002d 0x243203cc16d101d 0x12946f2416d851a 0x34090884504df) (w 0x9be26d826e854f 0x2eca194c0df0301 0x24945e189830d42 0x13fc63b834b0516)) (q (w 0xce6006897d0a0a 0x3d241ab81011219 0xd4c1fe833912f6 0xc0419d8ee9089a) (w 0x484456826f0652 0x2432137c2a7001a 0x9be13782a7849a 0x5b4194c89d0991)))) (q (q (q (w 0x1e219ccd331306 0xb041f58b1100ea 0x3af41a686a5124a 0x34c00b833912f6) (w 0x189c05e80e101be 0xe9203ccd331306 0x2b541c98f4f0676 0xd8a069c06f155e)) (q (w 0x2a6c09c40df889a 0xddc0258b0e8673 0x34e410383828097 0x293c0c34207876e) (w 0x37444928be10e8a 0xca44bd834d0aae 0xb340638d331306 0x13220c3c95b02da))) (q (q (w 0x3af41dd897b03de 0x61c4c286991956 0x256c69989830c4e 0xd1e1ad8142830f) (w 0xda1abc61f0319 0x25418d403787b6 0x34d46a843599b3a 0x124c226862b0206)) (q (w 0xd8e2268cda8207 0x3702018c03107d1 0x113418081810162 0x1ae475e40b18c56) (w 0xe4e7d6897c8707 0xed21cbc2b916f9 0x1aa42bf81e11756 0x4060815c874b))))))))) (q (q (q (q (q (q (q (q (w 0x1940bb8a688003 0xaac3c08b46876f 0x2604188874313d2 0xa42155c5a3046e) (w 0x1cd452786f10e8a 0xedc36382ab1c6a 0x5f428542ab846e 0x1614567817d8b0a)) (q (w 0x123c00543118596 0x15046c343b7893a 0x1cb21e1c63109aa 0x93c0f0812b054a) (w 0x375c13642a5859a 0x1ec43d48b450fc2 0xff41e143cf82f2 0x13542268d4d0d26))) (q (q (w 0xf4e24b800a87a3 0xf4a1eac48d0015 0x33f21ebcb9d091a 0x26c4306844907da) (w 0xf7e246809887b7 0x25821f2c4d70015 0x3c341da43e9825e 0x35ac660847087db)) (q (w 0x18c434886930c36 0x10361d089a287eb 0x19e1198067154d 0x2a214c7111065) (w 0xeda110cb0b0442 0xde46a643b78d3a 0x3d431884a30356 0xde6249800a81eb)))) (q (q (q (w 0x4c004800f002d 0x3e1f0800a8013 0xce2009c34b0795 0xbb43c78a3f0396) (w 0xb041448b1113ce 0xf2e1608a628673 0x12bc20883810769 0x3fe07f881c8703)) (q (w 0x246c31583bb1421 0xa6c413442d9212 0x1d345a28f4a885f 0x1fdc6258c248867) (w 0x196a21bc7990f62 0x245a21dc6ad0636 0x28846cd443f851a 0x8961128c668883))) (q (q (w 0x89407481cf158d 0x1bb450f84870ee2 0xb046cd87470e96 0x5439c81d081d3) (w 0x8cc1f68e4306be 0x1d3455787c70632 0xba43cc87910f26 0x73e146884c802b)) (q (w 0xb04074801509dd 0x1b541ec40158832 0xbb417483ed0d52 0x106400a80e90976) (w 0x33e406083a4802b 0x46c2f183ef008e 0x1bb43e38b410e6e 0x1d245278aaf15aa))))) (q (q (q (q (w 0x2f8443487450e8e 0xb0411b8419117e 0x5c42ba404780e2 0x5e47a9853c83a3) (w 0x6ae7a481aa844b 0x20bc11b841914bd 0x1bcc1484233907a 0x1c5c70143a58e9a)) (q (w 0x16ac3d282bd0562 0x22021ecc2370a7a 0x15446ce43ed95d2 0x1116250897c8887) (w 0x25410083fb1129 0xc6c6aa816c87f7 0x10ac21a800a889f 0x20741788bcc8857))) (q (q (w 0x2e545e64435907a 0xa3414e887088a3 0x454033811a88b3 0x1d1437583130632) (w 0xf7616583dc80cf 0x116e29e80711711 0x24a230c28d1205 0xf02049c35f06ca)) (q (w 0x1e744e78b7703c2 0xd7e37586ef149e 0x14642bb84fd1665 0xec41ad802f0a3a) (w 0x2992017c351016e 0xc9c27e87c106b6 0x102404c82ff0bc2 0x2de2ab8351005e)))) (q (q (q (w 0x1c72193c6ff1779 0x35221b2c2b90596 0x46c10682a3015e 0xcf409c83190b12) (w 0x2be15f80c70626 0xc4c275877b1d01 0x293c3a58799067a 0xafc37586f10de6)) (q (w 0x13ac10584f0841b 0x1bcc4e7874b0f32 0x90a105c6eb0de2 0x2f6c07487710296) (w 0x82c275877b090e 0x197c3bd83e681d3 0x2ddc3cc83dd072e 0x1bbc3798a4f139e))) (q (q (w 0x46c25784b90dd6 0x52e3228071165e 0x26e2121c17906bd 0x9d4563836505ea) (w 0x1e643c686f313d2 0x32425e80d11912 0xcf60b88c0c85eb 0xe921afcc5301a1)) (q (w 0x3441af879901da 0x3b626d8d6881a3 0xd9623c8e750015 0x313a1cbc0091611) (w 0x240fd43b18012 0xf060048aaa83f7 0xc0a0c0c0090301 0x2412043038012)))))) (q (q (q (q (q (w 0x69600481a48483 0x1fa027c009009d 0x241ce407f8012 0x2600480b0873b) (w 0x2a6a058c0db0569 0x4e42768f850816 0x28fc50f874505da 0xafc4f384550512)) (q (w 0x59e0bc816681b7 0x2c421bac4bd06e9 0x281468243dd817a 0xf9e16082f11502) (w 0x118e5a286fd015d 0x6f2233c2cd15b9 0xe020dec1950382 0x46c20581c19702))) (q (q (w 0x29245c34381965e 0x33943cc85a10e9a 0x130c638446d89e2 0x26644ce899b1312) (w 0xe14487446f801a 0x2bc34143859236 0x106437989450e9a 0x2bf43cc8b450dfa)) (q (w 0x2be00689951332 0x11bc238c3b90c81 0x3449480af0d72 0x802057c4e70c56) (w 0x10642c480e71a5e 0x210a237c62b089a 0x129c427886706ea 0x2bc20c846f018e)))) (q (q (q (w 0x2462237c43f052e 0x11c421f828d070a 0x18ac057846f0d72 0x2be16c829709ce) (w 0x2bc06fc69901bd 0x24641608b10870b 0x2722237cafd0f1e 0x3d4423cc9b306b6)) (q (w 0x11bc05e845d0676 0x118457e8791155e 0x48414b828d089a 0x11ee1c2800d015e) (w 0x273c3e38caf064d 0x1e4c15c82cb0f3a 0x106457e8c030f1e 0x24c4493857909fe))) (q (q (w 0xb2e006891d1252 0x11e2193c28d08dd 0x2f422e82730676 0x2bf43c88aaf064e) (w 0x34090844d0596 0xe14057847b052e 0x39c10184ea815f 0x80e58881150f1e)) (q (w 0xa1a057c0af087d 0xb2e22684190c56 0xa2c4978381050d 0x2534038862b122e) (w 0x36a44d6844d133e 0x52a193c2cb01be 0x221a1c0c99f129a 0x267c4a6838105ea))))) (q (q (q (q (w 0x82c511892e8703 0x26ac4a680710236 0xe545b38274870b 0x2724422835b01ce) (w 0x2f422e833b1ea2 0xe044d68121070a 0x11344d58071001a 0x190451186b88703)) (q (w 0xe56315800d035a 0x9cc1058b2b1089 0xe1435280bd125e 0x6b432083950242) (w 0x18ac006844d0702 0x26ac4a6807109ce 0x2072165c3270596 0x20dc68a882906ea))) (q (q (w 0x2102193c83d001a 0x20f420c832701be 0x3a0412543278596 0x20a411b82c10466) (w 0x332c2c088270516 0x20e40b188410712 0x20f420c800d106e 0x8ce1658327107e)) (q (w 0x211400584a5040d 0x484226862b161e 0xb0413d4207801a 0x40441482b50497) (w 0x81c413883d0516 0xb2c193883f0466 0x20d444e8be88467 0x20f4193883f0466)))) (q (q (q (w 0x2422057c0af0596 0xb2e0578233851a 0x21e2193c2970d71 0x24841c0c2370cfe) (w 0x344af89090516 0xe1605782cb12ca 0x2bc1c280df12d1 0xb045d68a80870b)) (q (w 0x25944b4830d0713 0x404484430d92ce 0xb0408480bd056a 0x259410382631242) (w 0x2482103c30d12ce 0x2574320889d0d4a 0x18ac0068207035a 0xe14186896712ca))) (q (q (w 0x5b2057c0af0596 0x1162103c0af0932 0x244448d89030582 0xb2e0068297051a) (w 0x15e4638827f1995 0x24cc494827f8b46 0x3bdc43f430d924e 0x24542558d4d06b6)) (q (w 0x2a0414e87dd13d2 0xb2e1658636853b 0x2a043f4874d0611 0xe1649782c10613) (w 0x18dc16589ad052e 0xee41a581a48597 0x2c44033887c834b 0x9bc1608859018e))))))) (q (q (q (q (q (q (w 0x19e31b893d124a 0x240c173864315ed 0xee411f83cb15ea 0x173424d828d07ea) (w 0x13546a586a30a82 0x3422f82d700ce 0xb2c14b844d0c6e 0x8fe16c80af040e)) (q (w 0x1a46a5828d0349 0x2bc165823f1306 0x3b82034c233040e 0x4f443e41a5818e) (w 0xfec1b1413d81ce 0x249411b813d02ca 0x344c18987039a 0x21f209ec4990c56))) (q (q (w 0x2434145892507ce 0x4f431b8983130e 0x134c1e9420780e2 0x24440638142847f) (w 0x241448b891b109a 0x26741f3888084df 0x2d1416d42cb9252 0x1ea43f4817117ee)) (q (w 0x1914588866314f6 0xb6c084893285b7 0x24ba16dc3cb0596 0x2f416d89ad0612) (w 0xa2c08083cb056a 0x126c1ad82d704de 0x7c411f81651a9a 0x117c09e8637040e)))) (q (q (q (w 0x1c400680af0c56 0x694462413d80d2 0x5e413f898513fe 0x25f44c1898712f6) (w 0x264a0d2c071001a 0xc3444e82c1053a 0xe144d642078596 0x3c8435b8637040e)) (q (w 0x4f40d68641034a 0x3403480af0c56 0xad40808826827b 0x206c31b8143017a) (w 0x353424d849906b6 0x58c315823f02ca 0x20dc419883d1072 0x9fc31b4143801a))) (q (q (w 0x7c40a188350932 0x20dc41e88331082 0x3403480af027a 0x12ac1ce8144827b) (w 0x21e41788a53060e 0x18ac1318921046e 0x25944b485a312b6 0x2bc09e800d12be)) (q (w 0x734033413d80d2 0x37c419898312fe 0x882033c0af027a 0xfd410f8095063a) (w 0x3409084d50d46 0x50c033895a8287 0x19e0578069027a 0x19a034c3ed10b9))))) (q (q (q (q (w 0xdd443840af8536 0x1064006891b1222 0x4f63888efb051e 0x12640a283e70e5d) (w 0x2bc09e8efb1016 0x4f60338ed500ce 0xef469c81ab1aa1 0x42448780b1017a)) (q (w 0xa3c48c889d0582 0x3bec06f80fb089a 0x2bc033813d1daa 0x196a033c0670c76) (w 0x1182057c3bb064e 0xab448740b1852e 0x3ba207dc2d7120a 0x8041d583b107ee))) (q (q (w 0x12209ec4a30926 0x19fc39f810b0562 0xb4425e82f11baa 0xeec09e890f10e2) (w 0x24442d1845f05ae 0x10b4486800d051a 0x2bc0338387051a 0x3baa024c0670162)) (q (w 0x76402440838106 0xdea024c43f00ce 0xfaa057c9f71426 0x32ac6ca410b8352) (w 0x105427641438776 0xa8c17c83390292 0x28fc18c81390456 0x11544f387450f1e)))) (q (q (q (w 0x241442680c70512 0xb5c339828d0216 0x50c45582c108be 0xb641dd8d4b02da) (w 0x10fc03380490162 0x127c2f88fa08093 0x1adc04a410b87d6 0x17020a1c62b1d7a)) (q (w 0xa2c48c41a5801a 0x155c09e81ab9262 0x87e10e890e840f 0x2622680090665) (w 0x14f43038ecf0f35 0xd2c004833b17ea 0x12f4249800b1a5e 0x1134273862b10e2))) (q (q (w 0xd3c69d81ae8013 0x3ba408083f70062 0x124c10083b11a5e 0x139c31584a30012) (w 0x11341c381fd0b46 0x26103821f0356 0x3ba40da8483001d 0x3eac4a3835b0eb2)) (q (w 0x1c5c52c8a7717f2 0xcec29e87a50f36 0x2405e83011a72 0x1134103821f02f2) (w 0x6941c381fd08be 0x155c085400999c2 0x3922007c34d1b86 0x9440b881770f52)))))) (q (q (q (q (q (w 0x7fc22a860b049e 0x2414007884d07fe 0x370c35c80bd0516 0x117c16b862b1d7a) (w 0x5d2018c65d09ce 0x191410e81790af2 0x96c22b83b08217 0xf043bb8b0f02eb)) (q (w 0x2f41808d39069e 0x27407d8c650216 0x18ac00685a30062 0xe1c0fe81a508be) (w 0x2fa40048ce1089a 0xc62eb86368013 0x24018828b0411 0x340ec897c8063))) (q (q (w 0x2bd4719890e81f7 0x2bb20a1c90d0286 0xd4405b88150872 0x350c48a40b78aae) (w 0x11dc23a835b0956 0x63427e861f0b46 0x2dc08083650692 0x18ac2ab828b124a)) (q (w 0xe1c0fe85a30cba 0x42c13485e8816f 0x168c0a180b703b2 0x19141c381fd01f6) (w 0x3ee0ec8986816f 0x19c0048031016e 0x19fc43840098092 0x155c09e86b88063)))) (q (q (q (w 0xc2c273862b1d7a 0x7bc341899a816f 0x3441b89890712 0x222425388428203) (w 0xe2443f81ef0217 0x19fc40e82370cfe 0x40611b80b70202 0x221a0a1c4a7042d)) (q (w 0x4040a189ab16ae 0x40600480670092 0x22740f78c15135d 0x21044d680b71326) (w 0x19c02480090202 0x4062ab813c816f 0x3af408081d90d71 0x21f2080c30b0c56))) (q (q (w 0x3c944be893d0432 0x2dc080800d03b2 0x4f603380490012 0x18dc44e83e710fd) (w 0x19c0248101027a 0x20ca004c009016e 0x7644c1410183b2 0x3ec05b80670012)) (q (w 0x442004c067016e 0x23c3608ac700be 0x8a41188e3f148a 0x177c20a8b26811f) (w 0x5c428e85770bc6 0x1aa405740b782de 0x29ec0dc8607032a 0x4b4094808f016e))))) (q (q (q (q (w 0x72c09d81390256 0x1c3c3c787c3147e 0x21cc22a89e70dd6 0x3c05e884f0796) (w 0x24742ab8dc3069a 0xcdc50386a51256 0x7f4339862b1d7a 0xfac21e408f870e)) (q (w 0x6a448c890f1142 0x23c07a838703fa 0x6a41f583ca815f 0xa2c49389311142) (w 0x7f407a808f015e 0x3d441f408f870e 0x23c0ec84c8815f 0x4b405b408f97d2))) (q (q (w 0x1f1c09c826d0256 0x1d143a486f9149e 0x2194444820f046e 0x344cd89ab12a2) (w 0x19461640b78fda 0x2cdc08884ed0db6 0x3e1466181470292 0x1d14144813b0272)) (q (w 0x221c3788a3f143e 0x4244f38b1110c6 0x3c05e87ed016e 0x155c3398dc3069a) (w 0x18ac75e82d50d32 0xfac42d400f811e 0xb0444e8109018e 0x7bc1f58864816f)))) (q (q (q (w 0x7d207dc9ab1322 0x181c09d8127004a 0x279c1128a7b147e 0x1d1450b8179018e) (w 0x218a012c2c11562 0x2cdc36d802505c2 0x255c55887451b36 0x2dc4cc898f110e)) (q (w 0x6a407a80fb0582 0x3c22f82d7001a 0xca44bd400f811e 0x18da012c1d91306) (w 0xb7434c8983021e 0x23c3158ebd048e 0x9431b40b7801e 0x3e05b800f01ea))) (q (q (w 0x154160827b1b85 0x2543158ebd0d32 0x23c007883d0616 0x20d444e80ae804b) (w 0x23c007883d004a 0x2603380490012 0x246a007c06700ee 0xe7c11b828f0062)) (q (w 0x2432012cefb0536 0x24012803183b2 0x3b54004828f00ce 0x3d448c40258012) (w 0x3bec147890f113a 0x3c0128ed50536 0x1c4a004c0670012 0xb2412880e7168e)))))))) (q (q (q (q (q (q (w 0x3c64697833f056e 0x31c005845b1d8e 0x129c249884d0946 0x113422f82d70c56) (w 0x1c40068911120a 0x242e9823d104e 0x2c4145890f02f2 0xb5c2e9814a801f)) (q (w 0x21c2012c90508be 0x3c0d5802505ea 0xa2c48288271236 0x15442e9823d0162) (w 0x3e22f82d70012 0x1bbc70f8b770dad 0x46c78c833f03d2 0x5e422d8ec716f2))) (q (q (w 0x3c32d402580e2 0x592007c0090d6a 0xf5c0aa84f50026 0xa2c486844d0d6a) (w 0x1ad4007865b0aa2 0x31c012400f8012 0x4e495891d109e 0x24c40a582f510e5)) (q (w 0x249c00984a70093 0x24ac48e80090ba6 0x2c400689291266 0x4e00789211052) (w 0x4c2a88d9d0091 0x24ac48e80090ba6 0x248441480b11266 0x31c1294013801e)))) (q (q (q (w 0x59437881128093 0x398427a80558e6a 0x126c4148049109e 0x5e41eb84990c6e) (w 0x249466286b3124e 0x248441480710026 0x3e0588009001e 0x4e26784a30015)) (q (w 0x31dc139834b1089 0x1260068121089a 0x244416b8025121d 0x209c482800d08be) (w 0x310c1458049017a 0x8f400780b10c56 0x2112024c0090ba6 0x19e35080ed0506))) (q (q (w 0x19c13980bd0049 0x249c2268121012a 0x2474494892b1e92 0x3c02489211052) (w 0x3e004800d0162 0x12648d819d1231 0x331421d828d121a 0x26741b7899a811f)) (q (w 0x70408d40af928a 0x2de2058071165e 0x2dc06080d11111 0xb5c4a889af016f) (w 0x28d2068c07108be 0xcb41988adb0cee 0xdbc3228aa31502 0x125427140fb8582))))) (q (q (q (q (w 0x39c43381651a5e 0x82c1018275018e 0x34416080fb12aa 0x18ac00680af050e) (w 0x15446ce844d198a 0x259a068c45f05ae 0x367406889690392 0xf2047c08f0aa2)) (q (w 0xb0433187e90e9a 0x23c4c386370c8a 0xf62a88cc51b3a 0x20cc2a88d9d0111) (w 0xf601e8841198a 0x19dc52c80931401 0x1f742088203095e 0x82c56d82d7121e))) (q (q (w 0x19145408add1546 0x241422f89190582 0x246c047c00d1222 0xf421d828d1212) (w 0x832049c2d9089e 0x9d41af884310ea 0xd8c073867500e2 0xd6408187d7094e)) (q (w 0x24c185862b001a 0x34600784e70012 0x3ec1438951016d 0x1c404787d7015e) (w 0x23e226862b001a 0x26043878a770d8d 0x2a8c60680c90182 0x255c160864514f6)))) (q (q (q (w 0x257c4ae896702f2 0x344047893512c2 0x24049803d001a 0x82c13a408f801e) (w 0x34bc4d780e7015f 0x2f4433804d094e 0x264c03880251ece 0x26744aa89a712d2)) (q (w 0x18ac006844d011e 0x3c0048093007a 0x11147b3885c809b 0x1264770408f9312) (w 0x2d1a05bcf251ece 0x78412a8f5d1a42 0x5e427f86d70e46 0x1e7c45b888110fe))) (q (q (w 0xb5c3a68717168a 0xb0454087e90fc6 0x117c03880b70c6e 0xb0477340b7801a) (w 0x256c43c84990c6e 0x24049803d016e 0x398205bc04d001e 0x219c27a80c700aa)) (q (w 0x12640bc86370936 0x264c03886b307ae 0xf405b8969130e 0x13400780090126) (w 0x2ba407f8362807b 0x129c1ac881b0206 0xc2c004862b001a 0x139c01e8841001e)))))) (q (q (q (q (w 0x1566978272809b 0xf4420804d0111 0x3b9c40e404d801e 0x126424d883f0fda) (w 0xf4420804d1066 0x32d45d4403d801e 0x2d1432384ed0fd2 0x9b453d87450f1e)) (q (w 0x13fc1608ab1079e 0x257c4ae896702f2 0x92026cb2f126a 0x25ec4ad897d127a) (w 0x9cc25580bd009a 0x19c16b83530786 0x48418d80950026 0x117c2268c8d1e92))) (q (q (w 0xf4007830b001a 0x129440d404d8012 0x20cc05e83c501b6 0xf0c139800b0956) (w 0x19c41f881d06a6 0x48418d80950026 0x342268c8d1e92 0x20bc41c81630616)) (q (w 0x24007803d009a 0xe1c11e8460801f 0x5d201ec0090ba6 0x132c00b8b05094a) (w 0x5e463281ff109e 0x113404e8927012a 0x8f4315800d000a 0xe1c22f85d301ca)))) (w 0x174c11e8933007a 0xf600783870012 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51177427936563469212387987540739776516),(1,1805979735667294212),(2,16175112393),(3,110510717607976),(4,16107888693),(5,14631420108),(6,231),(7,118210923003957),(8,8539149489011801589452036743962649),(9,1148557009375412439),(10,11419241678048235381214007557580329948852114415641),(11,9798992004),(12,140753663238327),(14,76166901932702909828685849),(15,1265580219130355732),(18,2150190464163240320445901328031764),(19,42540468488704678120736745594020855860),(20,32039854985043498058162197),(21,900803494196871191),(22,9335137996365947846860),(23,4706086067456739052640894651785264),(24,118210990358624),(25,37783101282034713646080029),(26,4612122919274128392252),(27,72846340826362896450641973),(28,4612122911576070422557),(29,139650258681880),(30,9371914346931515990041),(33,1000293939306801620495058313269),(34,1540284404982276118),(35,170159960956085299226614961939580748898329),(36,9372080996612617805877),(37,1108003719323132039),(39,72544109497566629081940020),(40,126457260597391),(41,426024),(42,609135416143873934632720449684),(43,8412152194057900466201),(44,9408920465210988494996),(46,29319661219451688064376857),(49,61579832393792),(52,69518990584005409204871221),(54,119997989111268247358480454),(58,932355636938809479),(59,15369576601),(60,77077286047087478531137632),(61,707149264204210309),(62,623986464415239727803475075113),(63,76473450466218299956371508),(64,1035927981061619753),(65,8560302670631463428136),(66,125907571548307),(67,117659958190103),(68,76167935017930529062690840),(69,4237311749177297981555786200275051154778791982),(70,1032479775422553786822154231825),(71,42041500885438293429381609814940131336),(72,3468379737509964488724),(74,864791194214244393),(75,436896997308620822),(76,123709689569481),(77,38388006967749042118574128),(78,15436906723),(80,2213848007114865426452),(81,115154353777909426801123369),(82,16980295766),(83,4611978781541903007752),(84,123157584019520),(86,4056858288658010304705499165433880),(87,2535541382889411637714564528939030),(88,524328),(89,229256698241084),(90,563012082338471996),(92,124832438024648248009498664),(93,5172638442649035714316601402818702),(95,423386195674996755),(98,122416726315824528765820994),(102,72540235154328961650434077),(103,194072191590460),(105,4694824131540569483231481366167281460345905169),(106,10000425012),(107,124826276857168573766492182),(109,11419163613188379507411274806897335695118463901716),(110,1080989819751440537),(111,140204713050327),(112,10537312308),(113,10000310324),(116,479138343962291096286975468908812605530130),(118,9445881516149851152574),(122,1148557009308278985),(123,60450976890614931597467677),(124,572025878662881311),(126,563003286044237884),(128,968384431004581912),(130,911216960371609801127262306349),(131,53332421566534),(132,37783101119884784753254420),(133,8321744924),(135,4612194960922965778452),(142,563009333559517271),(144,1148544363515273416),(146,1031442525657808948),(151,1657456611449118793),(154,13171538247721515458585),(159,4612194980714980384797),(160,279805582297348167637781389332),(162,16913277052),(166,940942633329939500050036604988),(167,9445881521099331322062),(172,124826276857168573766492198),(174,51177427936563469212387987540404125700),(175,1843324),(176,38387896287281850947977286),(177,548888),(178,14899929238),(179,37782658542160895967404073),(180,123622995624126565484666905),(181,13208440770560342483014),(182,15033172008),(185,2576175537922622588514282166984740),(189,32644723813277031559536645),(190,13134644785966536368173),(192,122060220309636),(193,15790984946377372188742),(194,55011880739633654970171457),(195,77077285574162781969817625),(196,12281446424),(197,15089999660526313381934),(199,1026915284114505769),(200,6937277362911205783907758458003481),(201,14093884491595489222703),(204,123708883795992),(205,235851754430495),(207,911232072313303401007386591279),(208,9371765713302620479541),(209,11806479219254303727645),(210,835648),(211,4612194981816908029997),(213,16912449600),(214,8855486620552901754921),(216,3657493733483393859505054711977691660207464466),(219,6715186853313629298717),(222,945894399795930544750801002504),(225,23958659166),(226,572017632325910590),(227,58491711169031809867262145437702103065),(230,15033966688),(231,10469310492),(232,4611978781543245357064),(233,4612194980714175078429),(234,72540235212884004619952188),(235,107599010140683813456879657),(236,15101255881),(237,4612122919273859915805),(238,15385147566805177770004),(239,38388006967746293205008432),(241,980480551374888635134881865794),(243,15385147569556372758569),(246,18112881625602677411431079099828224049),(248,123709756727496),(249,63473212974262819592171896764212158494),(251,911231467481404650877782196265),(252,3992252643172191734775572081789325490893717545),(253,9408979020802640289975),(254,131948912115776),(256,16980508878),(257,693311406374740140841798672404),(258,864775247806136384),(261,10367633172708932984885),(269,109958679560256),(271,15301640256),(274,31133566403657354145243156),(279,4169401032363879858193),(281,13422362664),(284,34156213124710336557293585),(286,12952928328),(287,123710025187543),(288,132503634845841),(289,46691668930476235555224748054582263816),(290,436896997912944648),(292,609131486839352852615627350041),(293,5497692746045637173289),(294,1499188),(298,1387137824704372755),(299,140203840512219),(300,15100985372),(302,122113314269300151913193513),(303,564558692109422070631152033820),(304,15237519568273341603919),(305,13423353928),(312,583943319131961328194944951292746591813650),(313,8412697197792869286036),(314,1261048030589820950),(315,37783101264014817846616089),(316,846774597487591476),(318,633902378359595187678180262087),(320,59152937974807478257833098148273266694),(322,11806997171149904289852),(326,1499176),(328,435607955214782188190436114303638191620102),(329,15100510304),(330,3579091721651921043476),(331,1581096),(333,1253416),(336,9298127387684947132540),(338,309521884346505321572083163165),(339,15033172020),(340,115458024155421371879923736),(341,11601929382714597617172868610062552336751147499526),(346,125908510998661),(349,208915598368797),(355,100065826603080),(359,105565935550637),(361,139100906020916),(363,876630),(367,874016801191287242531287539721),(369,14362001448),(370,17046683672),(377,34154847921514999659569172),(379,32038895686787773401235486),(380,38085074311363110877102110),(381,864791194482745397),(382,572017632325910619),(383,76171182117838041390915780),(385,9445881516150320717996),(386,835614),(387,38388006967746290789105712),(391,22065294563952729677660177),(392,4612235513113841410093),(394,2213848002167801323525),(397,16175145000),(399,4686035998007800373301),(400,176480140107836),(401,589390163151688957842891360368228628111378),(402,64682217385380668580044853),(407,119998505593084561550729220),(410,1148550411231813822),(414,15385147540416093331497),(416,1459208065542299657),(417,4612235513111626752041),(418,99143871148959455724503044),(419,270885868099081109402000380721875573252116),(425,122060220776648),(426,139653077254172),(427,70126147096801533481099305),(430,1153045214564901024),(437,4612194980714644938776),(438,1265581320789745743),(440,30527590793275403088855048),(444,16980230348),(445,1711436585125715997),(446,1589839391495528468),(447,9335137996364068331655),(448,495214403278352959187070754857),(449,628949711360487975371545321664),(453,139104731668681),(454,12101501009351378804744),(455,139101643472968),(456,32702359271679509147837577537404581389164253167620),(457,72544035688027798838632521),(459,140204578291884),(460,125357748543540),(461,115462210887732),(464,1711473419906539573),(465,1135042911153168585),(466,71947041400341473385902101002742546438),(468,1135033013870600340),(471,32039854985043498058162180),(473,14362550358),(474,15053020595190753755202),(475,1148557009711145185),(477,15638011944),(479,9334737104521325355032),(484,7139687986974379765158985580339204),(485,864776898751209525),(486,47152719159955101084721193),(488,633902378211949169247121899710),(490,15101182156),(491,1153054010859249824),(492,153825244208546609238993194914345671344132),(493,31243031957005462884253126987209399862195376168985),(494,1878082966618865717),(495,15101206729),(497,13577366650331427348521),(498,1148541615004664012),(500,1657456617690325089),(501,16107815069),(503,1657386791655301168),(504,1842030525603495980),(505,4685981958111276752969),(506,77380661330763833568460990),(512,963840145017544767),(513,572024230268117086),(515,9445840983753136717896),(518,1711506409751666741),(523,9445881514501053382804),(527,140204713058533),(528,277323052425788736680382013444),(529,435582533303392589543607963695422059651101),(532,15033171992),(533,123709689569425),(535,12214140952),(537,1950094376336465940),(538,4868154677036350580040313101164568),(539,1945624864925425743),(542,1135007172124975157),(543,16107044904),(544,1589839392301105205),(545,139104396026071),(551,132505580339240),(552,450648562306846166354070306857),(553,13577312601638340780073),(554,1878069767647240212),(555,1108009767845380243),(561,4828546943436668739450307585502042436413923353),(563,4612235510913610194973),(565,2398346971949840908308),(566,5192928284428497570140344858189872),(568,140753999011880),(569,9445881516150522241184),(574,171523084387472046681721807486919905558536),(576,15237560095721782919194),(584,115465624213973144219402310),(591,131951932645510),(612,15033172032),(613,115462211084421),(614,2555846082366163931527589801771038),(649,1261037034399662085),(663,1441220604597764125),(665,15385071001762416197637),(670,13134545706772720951337),(696,12618144960200965808201),(697,11363649245956354228265),(708,436893145997950996),(729,13503584177088541343790),(747,16980033632),(761,2150098845719447346883892655210500),(795,16912449632),(797,13423026248),(809,9445872508951535780027),(818,2398355985748044693540),(820,4612235510914549719069),(829,1878069771674361916),(830,38387564223370526038982704),(831,38387564200849226951163935),(839,9445881522749001294014),(847,1148557007093506231),(852,309519165997544756919495245870),(861,1751936540138848260),(863,1769950938648330244),(864,1787965337157812228),(865,228700096462856),(867,1823994134176776196),(868,1842008532686258180),(873,34155954870293305093668937),(880,13209309965288424874031),(881,124832438024648248009474088),(886,3449113),(888,3514649),(889,3547417),(891,3318043),(894,3547421),(899,3800452665380647936007),(900,730469250679269274514310184966),(904,15033639008),(907,3547433),(909,14352044320389790793794),(913,10920927390935567114248),(914,14942340130748496445506),(919,1253406),(924,3252549),(934,3547457),(943,2576128491667288936085707345477676),(947,3579060207449779937300),(948,3514697),(957,193520556679241),(961,3514711),(964,12618036865013211799574),(974,3416421),(976,3481957),(982,108505778346419773397311553),(986,436896997912944662),(987,210015244607582),(995,3481969),(996,1148557009375502524),(1008,15385039458423552778281),(1029,17046904958),(1032,76171440408285519812329668),(1053,2150158273491347520844867620093956),(1065,140753999110373),(1076,34155733495842075348271145),(1090,15089828501747556081668),(1102,4612194980714980483113),(1109,68727060570157),(1111,4612167959117216260137),(1118,1002816059322052934992117514246),(1122,34154552665510234036535304),(1128,3948067158065498464297),(1155,1032472520945181810018459394054),(1162,14093884498193834369118),(1188,138546786926616),(1189,7895909108658213396501),(1191,2398346974700297912356),(1201,12101519029247312207942),(1216,14905541226988472623148),(1234,1585329197751713865),(1240,12618036868861838114889),(1244,1720444885033271358),(1249,3468379737509561810952),(1253,3383639),(1254,2810185),(1255,3416445),(1256,3121505),(1259,4612235513113774637133),(1260,11806425149670295044113),(1261,14905446628856040898589),(1264,423386195406520339),(1265,1540282755446104086),(1267,1927609364018274324),(1268,3383679),(1270,4686035992508765798431),(1273,3121521),(1277,11363568183911840456729),(1283,141304357945408),(1290,13134644792563942072388),(1291,1441187618913329169),(1292,1049422282772512792),(1294,487305287043602413890328299680920874065986),(1295,3514721),(1298,15237474527328594370598),(1307,16576921686),(1309,572019282264440880),(1310,8486011239493997764656),(1311,3514653),(1313,226505905651792),(1314,262470492037476332793191841836),(1318,8296352310013454361379438493581316),(1319,3416373),(1320,2951807853050911178760),(1321,4685968442362645954608),(1324,3383655),(1325,12953501736),(1328,31133418946813199999639560),(1333,426008),(1336,12885426200),(1339,10920936384940078211079),(1341,4612235490570833002516),(1342,15237506057473788264470),(1343,34155880939183128199897108),(1344,208915733127228),(1345,1008859098927800343),(1347,16980033564),(1354,14093884496544566927454),(1355,1253428),(1358,100062068465751),(1361,572025876515373116),(1362,391842307055493139),(1363,2150098845719631791801134525636612),(1367,3449161),(1368,15385147562956551528489),(1370,27649646686),(1372,436900846740586566),(1375,21104029996757999467943174895263260718),(1376,38388006967746293205286953),(1377,11363757328498919055401),(1380,436893149219569672),(1381,3579091732649990471688),(1386,3449129),(1389,563017030140936252),(1394,13134536697924198768681),(1396,4685909879623765975069),(1400,563009333559427132),(1401,436900845264027708),(1402,1080989267109322861),(1406,193521630584905),(1407,12618036865012607426579),(1414,4612235516959917514800),(1416,1878069768117198868),(1417,1589839391965487124),(1418,450644330033342736941573283865),(1419,864738961506115607),(1420,13208377720165357707305),(1423,314470321470415540720478142508),(1426,2292152471877090238220027570757657),(1427,279808000370424893023302664236),(1431,3579091728799551922196),(1437,8855401035659521876039),(1439,1711436586065436741),(1441,99136086609449551411879961),(1442,3547445),(1443,2150190453584585897409895756611588),(1449,508960089106333704),(1451,4686035998006323879967),(1452,141304357945456),(1454,2531609),(1455,89464680070542517336350758),(1456,34156213174254881468710950),(1457,140203907653857),(1458,3481929),(1462,37783470270965980770877486),(1463,2951807853050911162376),(1466,7707625168553632251807081982967837),(1467,3481897),(1468,1771072098453726330888),(1475,9445881522749001547966),(1478,14362878038),(1480,100061396803607),(1484,594280739471172763566899650624),(1498,314470925933343356385992605744),(1503,623991300413729154540505931863),(1504,13208332683068834390054),(1505,37783101282035263066349621),(1507,14093884498192089227295),(1508,1135007172125007933),(1509,208915598630972),(1510,314474553079777614144354091049),(1511,8377269068686499480202566817071126),(1512,279800745413419528413704822792),(1513,4612194984563271237673),(1514,123314603042287727034376258),(1515,255041944922882352690147565590),(1516,983009019209995691254937231378),(1520,1441214007528095785),(1521,202317723689008),(1522,130868618288730361684992008),(1523,193522570109019),(1524,10201071640),(1525,4612194984563271082013),(1535,1148557008099082270),(1542,1878069768117198884),(1548,14130701413051953504329),(1551,13208364209366677250121),(1555,1459210814321369092),(1556,1603340847884836932),(1557,1771072098453726347272),(1562,12101424440460527869977),(1568,1441220604597854239),(1570,84627611602420354080899078),(1576,29319919473868719998050326),(1581,311995045965322454789477769246),(1583,4686022485558174400572),(1586,968389382095954055),(1587,2398355985746165415956),(1591,4169401061503622676521),(1595,1026936177184374916),(1596,1540282755445891091),(1598,572025878663118910),(1601,74357129229057802105979026),(1603,572025878663061564),(1606,140203907678423),(1608,100064081731671),(1610,436900845264011312),(1611,140204713017532),(1613,1540300898059345987),(1614,17046683700),(1620,17114734824),(1621,17114833128),(1624,7424248318089935559899494610419758),(1628,60450460408816211336028227),(1633,11806479192864413949969),(1634,132506520920279),(1635,17047232638),(1638,436900846740586518),(1639,4686035998008270037021),(1642,15237474527328594444361),(1644,1720444885033271343),(1646,139652338819167),(1647,13208377720165357969481),(1650,508967237542608944),(1651,4612122919274128310294),(1655,140204713033950),(1660,1657386790648406055),(1663,140204712902846),(1667,1603340847884836900),(1670,4612194978516762697788),(1675,1540281106178498585),(1677,628949710696188990089914540102),(1681,34155954870293305093595158),(1682,125908175888532),(1685,1950091627557437460),(1687,1108003719927685270),(1689,17114734793),(1694,1878056574447427625),(1696,14093884491596093415511),(1701,17114661089),(1704,14899929223),(1705,135256105353441),(1708,29319919473868721944338457),(1709,34156213174253781957345348),(1710,16912687228),(1713,108211478923908318638039113),(1715,13208904638571102101542),(1719,132506252402889),(1721,250092300902379941463010287641),(1723,13577312605486631624745),(1724,279807395833728110513388732462),(1730,193520556761119),(1739,12953288732),(1750,1711437685778194461),(1755,31133418915280303409061913),(1757,172881056715544448323342376539369727229958),(1758,34156213124698790678741033),(1759,1261030437329993745),(1762,262463237744553761983627837444),(1765,37783101291044111051563044),(1768,17114661057),(1772,169883070341180),(1777,16576921702),(1785,119687567288493311217205314),(1787,1711436585125814331),(1792,262474421489161483201370275844),(1794,93091014645392451370721300),(1795,12101528030949210136644),(1800,140753999110345),(1805,124826276812127629019258942),(1806,1134975281656963095),(1807,2150190453584401461496005454520324),(1811,119688342114800850189107244),(1812,4685981958111478079561),(1813,4685864846374794895368),(1816,1010270297401675909507230244912),(1822,28412966764657727445843988),(1825,14610298723676822274079),(1827,436896998113927193),(1829,1581108),(1833,13577312604387119996969),(1841,14905446628856040955950),(1844,10330568523584068886553),(1848,702609372504858647),(1851,4169459609949992255536),(1852,125907571605652),(1855,139104395911369),(1857,4169428084752130891798),(1860,1080925489058750487),(1862,70126184003803232857030790),(1865,2150158273491163044391430960373764),(1867,423386198627786759),(1877,1261055726500126740),(1878,1932095923027591238),(1881,128105319268424),(1884,28412966764657727714304022),(1886,140753999012041),(1890,12885426228),(1891,2213847999418284015624),(1897,15435874328),(1899,16107044888),(1901,1080925489730412631),(1902,8449428510717728645217),(1903,1261055727171215367),(1907,572025876515356703),(1908,14899929286),(1912,572025876515119133),(1914,8301719449588602568728),(1917,1253440),(1919,139098421690392),(1922,71632581495848822443917348),(1928,14647043593583743614985),(1930,28991823966),(1933,139101643276316),(1936,139104731594977),(1941,255046176679795866753950859272),(1945,9334737084178615410712),(1947,139098422247448),(1948,2398315440155648008200),(1956,17114734821),(1959,10920801290145732263953),(1965,10330568534579856269337),(1966,13134536697924534214661),(1971,30527775260712291088408584),(1974,1581080),(1975,524312),(1976,15302074468),(1977,12618036865012607639574),(1980,1441221704109383721),(1981,67704531880377345194516553),(1984,1261037035473543173),(1985,51177326549277879107529656045695811590),(1989,900773258164101192),(1990,15089733919008555704326),(1995,99135717629532080812924953),(2000,1044949476249731207),(2003,122406174444903459155230726),(2004,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743075 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6841468e7f1231 0x138a026c44f051a 0x594697825b08ae 0x219426582a1002e) (w 0x18ac4d7888915d2 0x19e2268c6509ce 0x29ec53b82551f4d 0x5e44c08717168a)) (q (w 0x21d444083430fd2 0x19145518a8110fe 0x17ca049c2c116ae 0x30418c8c4114ee) (w 0x2ac410187450e1e 0x222c1058f8102f2 0x24c4ce89551326 0x25416b80670582))) (q (q (w 0x3422f8005013a 0x174c1c3823d1cfe 0x3b9c43e404d809a 0x18dc16081d9130e) (w 0x3c01e804d1cfe 0x39fc044403d8012 0x174c1c3823d1052 0x3c01e81011082)) (q (w 0x3c2ae8c8d0012 0x2ba4426400f8012 0x129c147891b10e2 0xf41478048807b) (w 0x48c02a403d9df6 0x331435983d7023e 0x1c44226862b03e2 0x2132026c03d0093)))) (q (q (q (w 0xf1405e80d901b6 0xfd400582730956 0x1d1418982e701da 0x21c448782c11562) (w 0x3bec16b89191212 0xa3c64680130636 0x4340b1845f089a 0x1340908f490d42)) (q (w 0xc2009c049001a 0x3234009803d051e 0x2400780130aba 0x60c3028eac8013) (w 0x443e2400f82c2 0xbda009c2371aee 0x27a468b89b919b2 0x2852018c4bf1396))) (q (q (w 0x1bac3ce8533075e 0x22a01ec579022a 0x169c59387e50c92 0x15e46148d5b0f42) (w 0x1bac289404989fe 0xa41d783410a66 0x1262bc81a70092 0x30a201ece830079)) (q (w 0x30401482710f46 0xa67418579007a 0x1ed41da8f8d1c79 0x7c08a403d9d2e) (w 0x29441da80611f1a 0x7e1b081070f6a 0xed47888f8d014d 0xd8408384b31be6))))) (q (q (q (q (w 0x15615f8eb8809b 0x186130840f1485 0x319c235824f18b5 0x1c45e840678142) (w 0x22142d683b48117 0x3f470089c302e6 0x19140bc806b13ae 0xc45224093896a)) (q (w 0x1ba41b682b9044e 0x1ac6df8ec716f2 0xc421b81f2813b 0x6ec386871713d2) (w 0x32404982b9168e 0x1ac55289d7013a 0x191418884b502f2 0x18144eb403189fe))) (q (q (w 0x12dc077819108ca 0x24e25b8d7280d7 0x3ea44f185831f05 0x1e744e5853d1a0e) (w 0x5e437586e9149e 0x272c4fd89b0813b 0x28637586e9149e 0x1e3421989811c35)) (q (w 0x28445e84eb0f32 0x3ac07880c7096a 0x3e3459740a197ae 0x1e1205bc411076a) (w 0x3ac05b8571074a 0x12d474b89c31596 0x346038824506c2 0x31c06dc20b0235)))) (q (q (q (w 0x2ce05986ea81cb 0x293c4e58f7304cd 0x3b608b86eb0dd2 0x1d1207dc2eb0be5) (w 0x1b1c12e8981067a 0x317c05380c90182 0x29e32282c11d2e 0x3c5207fc2bf1b75)) (q (w 0x40606081790646 0x40e6d689d11349 0x106427480cf0da5 0x1bc20d8a60819f) (w 0x45e0ed8ab88227 0x2b0c7218177065d 0x2d144e5831304ca 0xb043cc878d0e9a))) (q (q (w 0x241a08fc4b71b0a 0x7dc5af81bf0082 0x1d243ce8ad50f8e 0xafc5f087450e8e) (w 0x245a020c179046e 0x3448841219dba 0x219c71488548247 0x20ba093c86310ba)) (q (w 0x2562094c83d1c52 0x25d44bc88570206 0x242405089108207 0x2e6441389051226) (w 0x1d9a095c1271236 0x344cc88810832 0x244443412d818e 0x31c0968e2906c2)))))) (q (q (q (q (q (w 0x4a609488368123 0x4e644580ef1a45 0x344cc88690519 0x267c050413d857e) (w 0x12d409e8e29129a 0x2594155828c827b 0x4f449a896112be 0x31c02a80eb01e2)) (q (w 0x4a415f84b5001a 0x118a094c00d1732 0x4f63cc874d0de6 0x50e15f82f30519) (w 0x261c0a3cf7b12f9 0x25a20a4c98312b6 0x333c4ce89ad019e 0x240818127059a))) (q (q (w 0x1064233414b801a 0x19144ba885712b2 0x25e44bb8103096a 0x52c5df89aa8207) (w 0x24081800d096a 0x264a0aaccc70297 0x504019862d08e2 0x26bc09586b9018e)) (q (w 0x26744d689691266 0x52c0aa81271082 0x40e00680090206 0xefa034ce2900d1) (w 0x240528e29025a 0x4ac048883c8257 0x49c00480a5096a 0x2460068009014a)))) (q (q (q (w 0x24448482630251 0x3400480a5024e 0x4a666e81388123 0x25a2095c13d15f9) (w 0x21044ce89ad0252 0x24052800d0122 0x3400480a50292 0x2d4c30182de8123)) (q (w 0x24604881028253 0x261c4b5800d028d 0x24048898312b6 0xecc00680688123) (w 0x2e6457488870012 0x241d98299001a 0xecc00681271016 0x2e6449940698012))) (q (q (w 0x1a407b89688207 0xecc09382990206 0x244388800d0012 0x1b8c379870880d3) (w 0x3ac07887990f1a 0xd8469184ef1ab2 0x344138911153a 0x29448b8419120a)) (q (w 0x1a7c10040918012 0x31c3b3888081ef 0x24052800d077e 0x12ac25b8bfe8207) (w 0x49c6ac828c824f 0x1fea093c3611052 0x88c11d805b0156 0x56c1fc8ce516a6))))) (q (q (q (q (w 0x33bc0a785a1080a 0x193c34c84ab096e 0x8dc03940ab8832 0xb9c71886d913b2) (w 0x845c386c90d76 0x112422589fb0b42 0x1f1c4d88d631c0e 0x2d144e58a59155e)) (q (w 0x1e443c9803f0e9a 0x18456587990f1a 0x2ac2778cb91a46 0x40c1b08127057e) (w 0x294313841901ee 0x1a404880090d32 0x2ae7448bd680e7 0x266441e828b125e))) (q (q (w 0x294006809100e6 0x1e3457e40738012 0x193c34c8627179e 0x206c4318e7106c2) (w 0x24052800d10ba 0x152039c06900e6 0xa2c4908f8b0056 0x1cc41788551212)) (q (w 0xa6a039c009014a 0x33bc17385a11b7a 0x21a414d409199fe 0x240c17d80910956) (w 0x245c03480730532 0xa3c4848073051e 0x31c0a1406980e6 0x256c42c890d0152)))) (q (q (q (w 0x1a603484291306 0x1ce20c837d09e1 0x25d41d9894b12ee 0x4a423340918012) (w 0x2a61b0841909e2 0x7b43e38b270bc1 0x1e4c32485810afe 0xcc278846715e2)) (q (w 0x2a441382991206 0x106406784ad0966 0x245c4888919087a 0x3448280911226) (w 0x2c9c0cf403380d2 0x29643e38cdf0d52 0x180c32386490b02 0x2bc4686878d0f26))) (q (q (w 0x106416684f108ce 0x25d449c896f12ee 0x1ca048c00d0012 0x3441b899b018e) (w 0xa5c0388b6e80e7 0x3de20c8361018e 0x2a6498891d0151 0x10644a889a30255)) (q (w 0x40c58984f08207 0x31c07b80a9057e 0x33e429240a98832 0x1aa45938a590f8e) (w 0x15fc3c687930966 0x33c30186490b02 0x119c0838af109e2 0x2a40b1883f059a))))))) (q (q (q (q (q (q (w 0x1ce20c807306c2 0x31c03884550d85 0x1e3c3bd804c8153 0x45c22a80eb01e2) (w 0x2a414b892f17ae 0x2459d899f129a 0x20f4063800d1332 0x1a404880731356)) (q (w 0x210a019c033051e 0x544214073896e 0x365c42783cb1a1a 0xd8442f8851020e) (w 0x2442b800d10ba 0x33a048c86510c6 0x206c14c83cb00e6 0x218c42e88650122))) (q (q (w 0x34004803310ae 0x8c001403380d2 0x1bf437a826b0276 0x3c40778133168a) (w 0x1e64303864901d6 0x3f43348ce7052a 0x20bc0638f8b09d6 0xb340048959126a)) (q (w 0x2dd458c829a8007 0xd9c4e78a5906f6 0x45c3c7878d0c06 0x257c49a84eb15b6) (w 0xb340048959001a 0x3e2c14c892112ca 0x2154001800912b2 0xe034803312ce)))) (q (q (q (w 0xa2c4928a8317ad 0x2164486800d12fa 0x24214895b12d6 0x2448540038006) (w 0x25dc084828c8047 0x248a019c009014a 0xb3401180330516 0xecc4a580a512ee)) (q (w 0x246a019c00912ea 0x5dc18a4069896a 0x46c0d9826c80e7 0x1e343798b4502b2) (w 0x24606384eb0f32 0x2a608a80d70dd1 0x1e3417b821102b1 0x2a407784eb038a))) (q (q (w 0x296c04882b70592 0x168c48980c71206 0x34aa067c00d1222 0x13ac20187990c0e) (w 0x24442d180cf057e 0x33e00680c71236 0x209c14c81b71205 0xcc03480cf1236)) (q (w 0x24c4384069922e 0x240c32082971d66 0x33e3138387140e 0x1a6432080950775) (w 0x33c18586271232 0x32ac4a440cf821a 0x1dc4c840d78776 0x10448140f7907e))))) (q (q (q (q (w 0x245c4138299058e 0x1a41c380cf01ae 0x712034c0330006 0x56455a40cf8b46) (w 0xb2406782f7032a 0x2a404880ef056e 0x24cc494892b096a 0x7f4146828b018e)) (q (w 0x2552048c387001a 0x287c5f183c91936 0x1d243a589cb0f8e 0x8dc5f0846b0e86) (w 0x33e15f8073018e 0x2bcc64a80f101f5 0x12d402a80bf01af 0x33c4a6899f135a))) (q (q (w 0x24415f828d00e6 0x2622067c1890123 0x291203bc83700ee 0x181c1b38415020a) (w 0x2a5424885e105d6 0x1dc5da85a31a82 0xec25a87b70326 0x29644f48a4f0f8e)) (q (w 0x2f843a187450e92 0xe1c0068041046e 0x3ee14682bf02c6 0x33c07d80cd1359) (w 0x24c43940918122 0x18b41458ebd043e 0x336048828d140e 0xf2419683311acd)))) (q (q (q (w 0x9b408d81b317c6 0x293c37687c7143e 0x1d1c3a4874b14b2 0x2f8423587430e8a) (w 0xafc03980c7046e 0x263c0498886819f 0xa343168b591d7a 0xa3400680cd019e)) (q (w 0xa3c50c40938122 0x3361c380f71956 0x62406680411dad 0xe1c048828d0126) (w 0x106019800300d2 0x1a61668c871235 0xa5c0e98eb31ba1 0xe1c0fe80691206))) (q (q (w 0x4ec00d83c88123 0x28fc489891700ce 0x82c0728eab0f1e 0xb34063845513ce) (w 0x244339842f120a 0x5bc73c8af480cf 0x2f8405e8745181a 0x245c1668109079a)) (q (w 0xc048806900ce 0x71a033c0330082 0x1e3c145891d1256 0x7f414684550dd6) (w 0xa32034c0c7070e 0x6c2598421019e 0x13c409d809f03d6 0x28fc297811b09d6)))))) (q (q (q (q (q (w 0x279c3a286eb0f1e 0x34063806908aa 0x62400dc2cd070e 0x180c323839080d3) (w 0x29644e786630576 0x15fc03b87430e8a 0x22ac06180cb0ace 0x4241e6889d17c2)) (q (w 0x58c166800d051a 0x244147883c8123 0xcc001801b00d2 0x213a00dc0670082) (w 0x5dc46240339b2e 0xaac02186c700ca 0x12d405489e101e2 0x349401783568083))) (q (q (w 0x40442d8557069a 0x39dc2048041017a 0x217c42884b50b46 0x21341468033046e) (w 0x3c12017c00d10ba 0xac40328c97168e 0x29fc46282af057a 0x1060bc84ff046e)) (q (w 0x11742238e471085 0x2f406483d90676 0x216c0bc8aa50082 0xbc43386991d7a) (w 0x217c4288865051a 0x18b4019800d10ba 0x71a017c863109a 0x1d2c3768041943e)))) (q (q (q (w 0xb041468be10e8e 0x218c019884d005e 0x2132017c85f10a2 0xc017881b051e) (w 0x6e00d800910ae 0x261c07580f10555 0xa3411b818708d6 0x25f44bf893d070e)) (q (w 0x132415f890d001a 0x24214896b018e 0xc00d898310b2 0x6e0048b8c8007) (w 0x240a017c0091246 0x57c0014033852e 0x1c404380ec8087 0x31c00489091222))) (q (q (w 0xcc166800d005e 0x2c5c07640658086 0xa2c490892900e2 0x57c166800d051a) (w 0xc03280c7005e 0x19e1d9883080cb 0x240c0328299104d 0x2f5a032c0650312)) (q (w 0x24444848009010e 0x1a6032800d0046 0x31c0af810f0519 0x3405589988123) (w 0x244004897512ca 0x1a6032800300d2 0x1242048c00d1da5 0x15fc52c89e90ebe))))) (q (q (q (q (w 0x2f8458687430b02 0xbbc1758645046e 0xafc2284093979a 0x34c1f181f8813f) (w 0x1d0c52c8747083a 0x1f1c3a289cf149e 0xf9427d40a98e92 0x1a8c0ab842b092e)) (q (w 0x20140548cc28157 0x246c48782570156 0x48c1b0809f104e 0x28f444e8163057e) (w 0x57c217800d046e 0x1a403380650006 0x20ba04fc9090012 0xa3c41b40a9851e))) (q (q (w 0xafc04940ab801a 0x114c5b640cd86c2 0xf843318bd3029a 0x273c3e384970016) (w 0x1d0c3a2874914b2 0xafc420825717c2 0x3451e80cd06c2 0x58c0048067046e)) (q (w 0x57c14680ab051e 0x194001809f0152 0x1960348ed700d2 0x2622034c3a31d79) (w 0x24a435b806903a6 0x190204fc65d001a 0xe1c759890f0746 0x5e409a81d68153)))) (q (q (q (w 0x240c35b80a90157 0x81204fc65d013e 0x209c14c80a983a6 0x7f40198387013e) (w 0xd1c1d34033870e 0xd346a580991266 0x24a448e8557091a 0x27e063892b001a)) (q (w 0x24a404f80ab124d 0x2a4414409f801a 0xa341c3828b013e 0x1941c381fd0066) (w 0xa12019c0430006 0xd340418b110e8a 0x37641b4815c8107 0x1b84489891b1a36))) (q (q (w 0x7740bf87450f52 0x243c2bc8dcb034e 0x197406389110106 0x20e482830b059a) (w 0xdac48780dd104d 0x346a580230106 0x1941dd82cd0006 0xa3448b80330086)) (q (w 0x27e06e80948107 0x27c48b889d121d 0xc2c02180650006 0x42204fc0830066) (w 0x3403b80a9818e 0x2a203bc89d059a 0xa3c21a40a9859a 0x1dc16680a90076)))))))) (q (q (q (q (q (q (q (w 0xa3c0548ef48077 0x1941c3803b0ce6 0xcc44e809f0006 0x26b201dc0830086) (w 0xd0203bc2cd03aa 0x3bc72181110e72 0x267c1c38313110e 0x1d140be850b0b06)) (q (w 0x1cd452787a10de2 0x5e470282250e66 0x1a8c034898f09fe 0xa3c41e80c700ee) (w 0x344cc82cd0cba 0x20c04f803b12ea 0x2403280430066 0xee0e780338006))) (q (q (w 0x210a032c0331099 0x1de431884f0116 0xb0403b828f1035 0xd6c0494077909e) (w 0x1a8c04c83a710ce 0x1a42ab848d069a 0x215c032807710aa 0x197442f88510012)) (q (w 0x365c12f884f0582 0x218c01d80430006 0xe006803310ba 0x2202019c0a512ed) (w 0x10e20c803b80ba 0x1964b38db71111 0x6ac034c4a70005 0x20e213800a80ef)))) (q (q (q (w 0x127c2c484091f41 0x24e1a683a9017a 0xc14684a71231 0x112c01086be8133) (w 0x2abc4d887051c0e 0x1e343c889cb0172 0xd8456584ef007e 0xa3421740218832)) (q (w 0x27e1b08b24807f 0x24a022c9cb0089 0x66c44440938aae 0x30ac02f82810f46) (w 0x264427f8179154a 0x8dc00184a50126 0x266c04f896712a2 0x38740048033001a))) (q (q (w 0x264004803300d2 0x129c31b405f80ee 0x20fa02fc00300be 0x17c03480779aba) (w 0xc25389aa80bf 0x84691405f80be 0x3a341b983ea8043 0xd340428007075a)) (q (w 0x21ea003c3bb001a 0x12c400a40698012 0x25bc4b8893900d2 0x244ac8d0d001a) (w 0x1a6058805f0582 0x1a407e801510f5 0x25c44b789591a1a 0x17c160800d1272))))) (q (q (q (q (w 0xc1200ac0090162 0x132034c015096e 0x7e00f80eb01e2 0x1361d089f307d1) (w 0x34340268875003d 0x17c160830b0832 0x1a425b8879096e 0x220200fc0b1002a)) (q (w 0x257c01e806981de 0x540068945132a 0xb0400f80fd016a 0x8ca01ec05f0162) (w 0x7c01e8cb90042 0x309c5e14015802a 0x13fc6e5804902fe 0x24146f98739121e))) (q (q (w 0x12cc25682c1016a 0xa40bf8e92803f 0x3f44878dcb00c2 0x2d44888913003e) (w 0xa3400389050046 0x340048015070e 0x17c05882c10006 0x3b6c4ba400782da)) (q (w 0x1c21f40158012 0x2f943f48bca800f 0xb0411b8141008e 0x2564038801b1246) (w 0x25bc4b8893900be 0xea200fc009001a 0x25b4010c4a50496 0x7c00d892300fa)))) (q (q (q (w 0x17c32e80030012 0x34021895e8037 0x4bc43a81c6803f 0x2d9437987cb0f26) (w 0x1745a1876b0ed2 0x3e2c011c3610832 0xed437681688053 0x2f8405a803d8e8e)) (q (w 0x8c13140478582 0x2d407e803c8093 0x24841608be100c2 0x258449a80290092) (w 0x6c02f801f0046 0x11c0d2401f800e 0x26544a284ad0966 0x1e3c0e34023801a))) (q (q (w 0xb0463740298dd6 0x246a011c023034a 0xa2c1c38eb31ba2 0x1063788040807b) (w 0xa40f3803d10e5 0x2472023c4b5096e 0x17648280498516 0x1d44034047808e)) (q (w 0xea405e849f045e 0x249c1a683eb094a 0x79c3fa8915007a 0x8c32e80290082) (w 0x6c00f805d008e 0x7e001805f000e 0x7c495828b1225 0x71c0c88874803f)))))) (q (q (q (q (q (w 0x273c3768a1f0742 0x1d143a3874b1396 0xb045f080b50e86 0x6c011801f0616) (w 0x394a00dc00700be 0x2a0426684130afe 0x1f8c3e28bcb07de 0x8dc44e808b0022)) (q (w 0x24f40e689250582 0x256c006897d12fe 0x2d144e583da803f 0x1dac3b085a50afe) (w 0xd8461a80131ca6 0x227411b80110f8a 0x1ebc3c189b08027 0x4c331814d0c0a))) (q (q (w 0x8dc44e80110fc6 0x7c0e689250582 0x25fc49e895b06c2 0xe0a009c00d12fa) (w 0x12941d4881100f2 0x22744bd834d0aae 0x25ac009865d124a 0x17c003801b0012)) (q (w 0x4e00d81cd0006 0x221a00dc4111591 0x26644b2801f9b6e 0x8e0048975001a) (w 0x13ac1d483dd0f1d 0x263a014c65d094a 0xb0400a802902ce 0x260c011838703fa)))) (q (q (q (w 0x17c00180070026 0x1b2009c03f000f 0x2d43a38df3155e 0xb041b0841917c2) (w 0x1c5f44015913a 0x2b403340239df6 0xa602f82c10012 0xb040b1801510d1)) (q (w 0x19c185804d0122 0x10a4009802300be 0xa431d80070012 0x4c00384290046) (w 0xa61638826802b 0x227432e80211069 0x8c44e8029051e 0xc0098015070e))) (q (q (w 0x1c76b800700be 0x4e00482e2800f 0x1a00ac9ed1101 0xca001c0030936) (w 0x1e0178009064a 0x1102010c07101b5 0x9d443d80e9154e 0x8406081d10416)) (q (w 0x38444ac807100e6 0x1c4bc8a370d42 0x4c4b889390006 0x24019802f0582) (w 0x126c79c8856800f 0x15444b6817900e2 0xbc485862d0c82 0xc003896b0d66))))) (q (q (q (q (w 0x18b420380130012 0x1c4b586b31216 0x2a1a003c0090006 0x3448889050142) (w 0x1c48680b11226 0x15407880fe8027 0x243c253884d018e 0x12d40098909000a)) (q (w 0x244c00389050006 0xde2009c0b1121a 0x862518cef0b7a 0x12ac5c88055150d) (w 0x2464009891b0042 0x4e05880070006 0x2c41608c87000d 0xd454e80068047))) (q (q (w 0x189c708890906c2 0x4c16080231236 0x2c4001890d1222 0x21c2009c00d000e) (w 0x18dc160802393da 0x139c654891b0932 0xc18d80070026 0x2432009c28d0162)) (q (w 0x1acc48c82c1190e 0x1c00180130d5a 0x4c350891b0162 0x21c2009c28d0006) (w 0x4c091802f9b6e 0x8f4481403d800e 0x1c464889c28083 0x4c004808706c2)))) (q (q (q (w 0x252023c123000e 0x174c023804d847a 0x11e009810d0006 0x243c02ec08708f9) (w 0x243448285d316c6 0x175c48c81231236 0x1c0018009007a 0x1340098071008e)) (q (w 0x43400980030ba6 0x25a40028992807b 0xf41458928808f 0x11405b404d801a) (w 0x1ed413a8c510dd2 0x265425a80691d2e 0x340038013128a 0x266c1608014808b))) (q (q (w 0x19042a8808f002b 0x134022897d0d66 0x1c001800d00e2 0x11601e862d0026) (w 0x257c494838b0029 0x174c0068045047a 0x1c01e862d0006 0x116145803c802b)) (q (w 0xd840388e2b10e5 0x540098007008a 0x326c4e68f9680bf 0x30643db40698656) (w 0x1a406885690ad6 0xf1c3924069896a 0x2d943a58f9704ba 0x294408c86ef0de2))))))) (q (q (q (q (q (q (w 0x131425f836100e2 0xf4316885280db 0x38ac43f80030d5a 0x4c00a807106c2) (w 0x5ac0f14075800e 0x1ec43608f970ae2 0x65c064876b0f0a 0x3cac0128aa50646)) (q (w 0x4c038807502f2 0x17c00a800706c2 0x3c4190829080eb 0xb0403680b301d6) (w 0x1d431b8071014e 0x4c00a805f00d2 0x2b944a0406d800e 0x19043b185510f3a))) (q (q (w 0xcc449e8f970d66 0x4c00380030656 0x214a03ac03d0c5a 0x23444c580798d66) (w 0x1a403a806d12fe 0x4c001836100be 0x54003803d0c5a 0x2a9404e811880bf)) (q (w 0xc4121406982f2 0x1a407880ef188a 0xcec01b8e8d00b6 0x244eb81c30a1a) (w 0x2474031810d001a 0x13fc00981790aba 0x191400a8005124e 0x249425a838b1262)))) (q (q (q (w 0x18b44908e110d66 0x174c02f823d007a 0x35a00ac0070006 0xafc02a80bf00e6) (w 0xe2c78d4031896a 0x17c01e862d0006 0x1c00980150062 0xc400e88888063)) (q (w 0x17c00185d3063e 0x250200ec015000e 0x326c002877d1a7a 0x273c2064031926a) (w 0x25843db838b0fde 0x4c25a8031003a 0x8f4003803d0c5a 0x7600185d300be))) (q (q (w 0x18b4001838b071d 0xc600e805f007a 0xc64148822d0001 0x1fa43a68b451ef2) (w 0x1cc0598edf1502 0x354c4ad40018582 0x384201bc0050aa2 0x25744bd805b8d66)) (q (w 0x40034037806e 0xc431b8013002a 0x16c49e4001803a 0x22bc0004063926a) (w 0xc431b803700c6 0xc02f8015003a 0x601e862d0026 0x1d5c38d84491499))))) (q (q (q (q (w 0x2d9457f83450ea2 0x1bbc208840b1396 0x1cc08d8b6f0dd2 0xd8403880c7004a) (w 0xf41458872802b 0x1c009804d1b6e 0xc6024803c803b 0x24cc4928b63124d)) (q (w 0x3bc23e40498516 0x249424c863710e6 0x740d28049008a 0xc2e980710062) (w 0x401e8013000e 0xc63508e10803b 0x7411e89211266 0xf431680030ba6))) (q (q (w 0x47c4cd401d8002 0x21744e584a713c6 0x12dc7ad80550dd2 0x4c003888101de) (w 0x1160068995003a 0x7444182bf0029 0x1c00980451b6e 0x273c20683b4802b)) (q (w 0x1d5c1a287630036 0x2bc0398245110a 0xc2c32e82c1020e 0x54085401b80e2) (w 0x1141b0801b1b6e 0x560038013003a 0x2d143918e1f0ae5 0xe34658401b8e2e)))) (q (q (q (w 0x398c00d876b0f62 0x32436486c70f7e 0x945528195032e 0x5e427f8f2b11a2) (w 0x400185d3002a 0xd84009801d00e2 0x36dc43a8007008a 0x560098007008a)) (q (w 0x26247b3849b10b9 0x344ce897d16c6 0x1c400e80010006 0x261a00dc0150026) (w 0x21fa012c99300f2 0x3bc022c87d16c6 0x12601084ab1386 0x18b400080450049))) (q (q (w 0x11600a8003007a 0x6c430482130a4d 0x296453e8b650f12 0x131c26080c11396) (w 0x270c07686e90dde 0xb0402280ef1eb6 0x742e980490c6e 0x6c1b0801300e2)) (q (w 0x400a8025000e 0x96001803d0c5a 0x210a022c355130d 0x18da024c87d0936) (w 0x270c23e84ab0042 0x3d9c022804901de 0x400185d3004a 0x4c00a8071003a)))))) (q (q (q (q (q (w 0x1d4003801b06c2 0x257a00ac0150036 0x6e006899d0062 0x1bac3be806b1115) (w 0xe2c4d782c11562 0x4c4d38969008e 0x18b400080150036 0x740038003007a)) (q (w 0x259c1608ce68037 0x12dc02a8855094e 0x43470888790056 0x1c01e862d002a) (w 0xc00d86a1003a 0x261c02d89688037 0x39a45ae8e04804b 0x126c42a402b818e))) (q (q (w 0x38444ad88790056 0x1c01b80250d42 0x400a801d0026 0x6c001803d0c5a) (w 0x2d1a003c03f0003 0x47b740139eba 0x2245748efe802b 0x2a1a00dc001103a)) (q (w 0x76147887115d2 0x1cba012c00100ed 0x6c00e802516ae 0x6e00082e5002a) (w 0x7600680011da5 0x128c3e481fb0059 0x207425b8034804b 0x94015c83f0582)))) (q (q (q (w 0x19c1b080030aa2 0x9600088270012 0x4a016c361012d 0xba41168a250f42) (w 0x19944a7872d0e66 0x403381630ae6 0x4e27f81790012 0x3cc009860d1571)) (q (w 0x3ccc255881d005a 0x19c1b080030042 0x9441a88390012 0x19c1b0802b0002) (w 0x3dc2009c0090002 0x5400e80131e92 0x96001801b000e 0xae25684b31439))) (q (q (w 0x111c06c807b18ed 0x11a44d8884d01ce 0x20144b1802b022e 0x1d8c3be87a9142e) (w 0x174c1608ab10e8a 0xd841c381630006 0xae004800100ce 0xc4c3068cd50e85)) (q (w 0x129c17d40318cca 0x12ac34782e70062 0x128c01084930016 0x940bc802b1232) (w 0x19c009828f1e92 0x1a8433980090002 0xc2c00d86270006 0x1e00e8007002a))))) (q (q (q (q (w 0x4e2e9823d14e1 0x20ba00ac28f0051 0xc00d8d330c76 0x209a003c001000e) (w 0xa6c18d86410c5a 0x421480030d66 0x414984288037 0x2ac43f782a8803b)) (q (w 0x18b43208551106a 0x240338841104e 0x1acc7b68a710582 0x246a010c0010006) (w 0xb04010828f0046 0x19c00e8f6d14e2 0x400384290036 0x16f420b401d8012))) (q (q (w 0xcec0cc84f5017a 0x1acc52787e104da 0xc7a4883502f2 0xa941f840218002) (w 0xb9c32181e50f7e 0xcd434683030b66 0x206c0cc84f507c2 0x1fe42d0821302a6)) (q (w 0x1ea47a78c1f1782 0x19c2e980210e1e 0x189c33986b30012 0x20d440e81791072) (w 0x3441b80031e92 0x662010c0010582 0x29c4413802108e6 0x400186b31eda)))) (q (q (q (w 0x32c0468dc48043 0xbb417481970186 0xc3c79583710e1e 0x201403782351e9e) (w 0x58c0a88157109a 0x403389130582 0x243c27f81790012 0xf52012c00d1222)) (q (w 0x21c4012849708e6 0xedc31b8021051e 0x189c7a48f6d14e2 0xc359801b003a) (w 0x6e00080070852 0x664178019104d 0xb045e38ab10fdd 0x7469982e4803b))) (q (q (w 0x242443884990c6e 0xfc00c8015051e 0x1acc033801b0026 0x2400080070852) (w 0x128c1bc40018006 0x35e45ea85e28007 0x260ec8964800f 0xa009c4310105)) (q (w 0x31e409840159a5e 0x12b422486470902 0x276c21140199396 0x454b401b818a) (w 0x86000824c803b 0xeb2012c00100a5 0x4941bb85570096 0xa6000862b069a))))))))) (q (q (q (q (q (q (w 0xae000824d1231 0x37a018c0e30569 0x19fc40e40358886 0x3cdc11b800d106e) (w 0x110c41e80351082 0x94015801d1052 0x2f9c3bd801a803b 0x1d2c3cc8437037a)) (q (w 0x1bcc52c89e916ee 0x6e37486ef0de2 0x24844b2838112bd 0xd4014800d12d2) (w 0x39c00a40378886 0x2664497801b04ea 0x253443189ad133e 0x18ac01b80710492))) (q (q (w 0x110c01a844d094e 0x12641534015801a 0x94015801d002a 0x560008e4b0002) (w 0x76038836116a5 0x194a01ac00114d5 0x180201bc00105a6 0x298440284090482)) (q (w 0x12d448880710226 0x9344848037121a 0x162c00286ad0aa2 0xde0008499001a) (w 0x102400982391009 0x245c1a6804f0926 0x93400089090242 0x3aca009c001096a)))) (q (q (q (w 0x42828013049a 0x4e0008499054e 0x7e25a83f3003d 0x3400f80431331) (w 0x9401b80130726 0x540198035001a 0x3272009c02b0932 0x246a00fc001083e)) (q (w 0x42ab824d1956 0xdc1268908806f 0x2c5448b40378002 0xd8400f8025049a) (w 0xac01a8013006e 0xa9c00080150066 0xf6000802b0932 0x1a6420c803b08e1))) (q (q (w 0x26746f1897d1332 0x4c00f8037007a 0xcc0158499006a 0x25d2009c015001a) (w 0x401840098012 0x454b8826802b 0x243407c8870803f 0x2f2422840318026)) (q (w 0x331424d8911122e 0x34009865d0062 0x3d2448d4031804a 0x92448b40378062) (w 0x18ac2268909121a 0x9c05d83968077 0x19041ae827d059e 0x126c31586a307a2))))) (q (q (q (q (w 0x3ba41fe800d00a2 0x20448d800106a6 0x7c411f8d510302 0x5401880370076) (w 0x4c32e8029004a 0x7c485830b001a 0x9e7258902802b 0x13a00ac001002a)) (q (w 0x41a6855707be 0x1c471588708053 0x34018c91106c2 0x2d8c017890c806f) (w 0x1448480371236 0x344888025002a 0x3846924005806a 0xbfc01c861f109a))) (q (q (w 0x3acc1a6804f0812 0x4c32e85051212 0x940028917046e 0x9400a801d0002) (w 0x245c01a800d1222 0x68c12c402f800a 0xa448480110e8e 0x245c11b802f121a)) (q (w 0x944888035000a 0x241400680130a0a 0x160008027002a 0x25bc4bc8401060d) (w 0x9340024011801a 0x472540058002 0x5600082788027 0x352013c00101c1)))) (q (q (q (w 0x407140298002 0xde0008398805f 0x15a01cc0010735 0x4762403b8002) (w 0x6000807e807b 0x5a01fc0ef1999 0xd200bc029005e 0xa601280050076)) (q (w 0xa4017c0211219 0x10e01089168053 0x3252022c593031d 0x11e25a822d0586) (w 0x2bcc0e282b31c4d 0x1e32024c047096a 0x12d458f84eb0032 0x19c402280148033))) (q (q (w 0xe400184250002 0xdfc00b4001800a 0x184430a86170002 0x8448c86ad0716) (w 0x266a000c0430aba 0x122001c00d00ca 0x6c45e8bd91302 0x1c474b80bf008e)) (q (w 0x24244898911109a 0x129c01084b5120a 0xd40008003001a 0x601e80250052) (w 0x260437b80190805 0xd0c07c8c7d05d6 0x244c488813713ae 0x19144828185121e)))))) (q (q (q (q (q (w 0x340108005096a 0x9401a80038052 0x6009803d0002 0x243a00ac0211221) (w 0x291200bc0050042 0x6625a804705fa 0xbac00c80211099 0x39dc529841505de)) (q (w 0x129c25a82371476 0x5c007832d007a 0x5425a85a300c2 0xa40158025001a) (w 0x2bd404d400f8002 0x9401082371222 0x342e984b514e2 0xc4814015800a))) (q (q (w 0x40078015004a 0xbc00980210052 0xe0ec81ac8003 0x1422680371905) (w 0x261c38008801f 0x200ac15f0001 0x12ac00740178936 0xbc400b8bc918be)) (q (w 0x35bc01088711206 0x434000862b0026 0x54322865d006a 0x6b200ac0211216) (w 0x25d43158f210012 0x512004c005001a 0x5c43180091de2 0x4c4978887004a)))) (q (q (q (w 0x8a004c0150002 0x126c24c81451792 0x10200ac0010012 0x86a00bc015070e) (w 0x3400480170062 0x8400a801f004a 0x56002890e8013 0x3c8200bc4990001)) (q (w 0x174c0a280250006 0x4315800d0012 0xc1c4884003800a 0x21c4004823705e2) (w 0x84001800d004a 0x242a00cc0330007 0x6200dc28d0006 0xc00d82370022))) (q (q (w 0x240a001c0090ce6 0x8400180118026 0x2c6459f8abe8007 0x19f456081df0146) (w 0x24442d184ff0f5a 0x1914482800d1226 0x5c31b80150af2 0xc004823709ce)) (q (w 0x840088001004a 0x1354318800e8003 0x26010891a8007 0x448d400f8002) (w 0x245c699800e8023 0x5601089090042 0x34438802d1221 0x1400a803b1722))))) (q (q (q (q (w 0x8401a890d004a 0x434001890a802f 0x1744884019870e 0x243c0068499028a) (w 0x4341c380030032 0x4012890500e2 0x3c01a8015000a 0x1902001c021002e)) (q (w 0x3431386a3035a 0x261200ac025000a 0xec4ad896b01ea 0x64200bc025000a) (w 0x1e3420a86f31396 0x8dc6c2846d0f32 0x1a643138913004a 0xac438800d1222))) (q (q (w 0x174c01a800f002e 0x3e010890d0006 0x9dc01f87071075 0x14012803b096e) (w 0x37dc0c58006802f 0x273c33d87c71632 0x1d0c3a2874914b2 0x1e01284ff046e)) (q (w 0xbe410a821116c1 0x2f8418b829f058a 0x5ec1f08017000e 0x125425284ff0016) (w 0x474006884d1222 0x244c4878af517d6 0xd411b85d30076 0x44828003001e)))) (q (q (q (w 0x844868005004a 0x2e00a8968800f 0x243a007c15f000d 0x21340028025027e) (w 0x174c0088059004e 0x3c0038035021a 0x1c00580210006 0x1e00080030ba6)) (q (w 0x9401d801d1221 0x84006890d000a 0x160038003006a 0x1400080150011) (w 0xc2e98007070e 0x980211206 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743075 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z2911⟩,⟨⟨Z183,(R Z3974 u79 79),Z183,Z183⟩,(R u92 Z1372 92),(R Z2299 u46 46),Z3239⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1592,(R u121 Z2516 121),Z3491⟩,⟨⟨Z904,Z4136,Z904,Z904⟩,Z1813,Z2768,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2034,(R u121 Z2943 121)⟩,⟨⟨Z372,Z3992,Z372,Z372⟩,(R u21 Z1458 21),(R u110 Z2371 110),(R u124 Z3295 124)⟩,⟨⟨(R u92 Z599 92),Z4067,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1646,Z2613,Z3524⟩,⟨⟨Z972,Z4155,Z972,Z972⟩,Z1850,Z2806,Z3780⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3939,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,Z2061,(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z462,Z4013,Z462,Z462⟩,Z1513,Z2395,Z3321⟩,⟨⟨(R u110 Z715 110),Z4087,(R u110 Z715 110),(R u110 Z715 110)⟩,(R Z1734 u42 42),Z2674,Z3613⟩,⟨(R u92 Z1017 92),(R u101 Z1898 101),Z2842,Z3826⟩⟩,⟨⟨⟨Z150,Z3956,Z150,Z150⟩,Z1288,Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4030,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1549,(R Z2431 u79 79),Z3412⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4108,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1773,(R u124 Z2693 124),Z3652⟩,⟨(R u85 Z1073 85),Z1958,(R (R Z2884 u52 52) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z191,(R Z3979 u79 79),Z191,Z191⟩,(R u124 (R u92 Z1424 92) 124),(R u110 (R u101 Z2311 101) 110),Z3246⟩,⟨⟨(R Z561 u79 79),(R Z4053 u27 27),(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1603 u79 79),(R (R Z2562 u52 52) u58 58),Z3505⟩,⟨⟨Z925,Z4141,Z925,Z925⟩,Z1819,Z2777,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,Z2045,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,(R u85 Z1484 85),(R u110 Z2379 110),Z3299⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1659,(R (R Z2619 u52 52) u59 59),Z3546⟩,⟨⟨Z984,Z4161,Z984,Z984⟩,(R Z1866 u108 108),Z2814,Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1229,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,Z1517,Z2401,Z3327⟩,⟨⟨Z740,Z4092,Z740,Z740⟩,Z1750,(R u124 Z2678 124),Z3617⟩,⟨(R u92 Z1033 92),(R u37 Z1908 37),Z2852,Z3830⟩⟩,⟨⟨⟨Z157,(R Z3961 u79 79),Z157,Z157⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R u110 Z3187 110)⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,Z1556,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3432⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4113,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1785,(R u37 (R u21 Z2716 21) 37),Z3658⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2891,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2022,(R u121 Z2935 121)⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u124 (R u92 Z1433 92) 124),(R u110 Z2359 110),Z3260⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4058 u27 27),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R (R Z1628 u28 28) u64 64),Z2583,Z3510⟩,⟨⟨Z933,Z4146,Z933,Z933⟩,(R Z1840 u44 44),Z2793,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,Z2050,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1501,Z2386,(R u124 Z3303 124)⟩,⟨⟨(R Z639 u5 5),Z4077,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2636,Z3566⟩,⟨Z990,(R Z1870 u108 108),Z2829,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z489 106),Z4021,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1532,Z2411,Z3335⟩,⟨⟨Z816,Z4099,Z816,Z816⟩,Z1754,(R u124 Z2684 124),Z3632⟩,⟨(R u85 Z1060 85),(R u37 Z1915 37),Z2858,Z3835⟩⟩,⟨⟨⟨Z161,(R (R Z3965 u27 27) u79 79),Z161,Z161⟩,(R u92 Z1316 92),(R Z2217 u108 108),(R Z3206 u122 122)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,Z1563,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3437⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1797,(R u101 (R u85 Z2742 85) 101),Z3665⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),Z2902,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3917,Z35,Z35⟩,(R u85 Z1166 85),Z2028,(R u121 Z2939 121)⟩,⟨⟨Z333,Z3987,Z333,Z333⟩,(R u124 (R u92 Z1439 92) 124),(R u110 (R u106 Z2367 106) 110),(R u124 Z3291 124)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4063 u27 27),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2591 u122 122),Z3517⟩,⟨⟨(R Z957 u27 27),Z4150,(R Z957 u27 27),(R Z957 u27 27)⟩,(R (R Z1844 u44 44) u52 52),Z2798,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,Z2055,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1507,Z2390,Z3314⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4083,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u101 (R u65 Z1704 65) 101),Z2643,Z3589⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1890 101),Z2838,Z3820⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R u121 Z1274 121),(R u110 (R u106 Z2148 106) 110),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z498 106),Z4026,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1543,Z2420,Z3351⟩,⟨⟨(R Z824 u79 79),Z4104,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1761,(R u124 Z2688 124),Z3644⟩,⟨(R u85 Z1065 85),(R u110 (R u101 Z1936 101) 110),Z2869,Z3866⟩⟩,⟨⟨⟨Z177,(R Z3969 u79 79),Z177,Z177⟩,(R Z1339 u122 122),(R Z2221 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z538 u27 27),Z4044,(R Z538 u27 27),(R Z538 u27 27)⟩,(R Z1579 u27 27),(R u110 Z2476 110),Z3452⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,Z1801,Z2764,Z3696⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2907,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨Z186,(R Z3975 u79 79),Z186,Z186⟩,(R u92 Z1373 92),(R u110 (R u101 Z2304 101) 110),Z3240⟩,⟨⟨Z558,(R Z4050 u27 27),Z558,Z558⟩,Z1597,Z2537,Z3495⟩,⟨⟨Z906,Z4137,Z906,Z906⟩,Z1814,Z2770,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3922,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2042,(R u121 Z2944 121)⟩,⟨⟨Z396,Z3993,Z396,Z396⟩,(R u21 Z1461 21),(R u110 (R u106 Z2372 106) 110),(R u124 Z3296 124)⟩,⟨⟨(R u92 Z603 92),Z4069,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1649 92),(R (R Z2615 u52 52) u59 59),Z3525⟩,⟨⟨Z980,Z4158,Z980,Z980⟩,Z1851,Z2811,Z3782⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3940 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,Z2062,Z3105⟩,⟨⟨Z465,Z4014,Z465,Z465⟩,Z1514,Z2398,Z3322⟩,⟨⟨(R u110 Z717 110),Z4088,(R u110 Z717 110),(R u110 Z717 110)⟩,(R Z1736 u42 42),(R u124 Z2675 124),Z3614⟩,⟨(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),Z2849,Z3827⟩⟩,⟨⟨⟨Z151,Z3957,Z151,Z151⟩,Z1305,(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4032,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1550,(R Z2432 u79 79),Z3417⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4109,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1774,Z2696,Z3653⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R (R Z2885 u52 52) u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),Z2016,(R u57 Z2927 57)⟩,⟨⟨Z247,(R Z3980 u79 79),Z247,Z247⟩,(R u124 (R u92 Z1427 92) 124),(R u101 Z2316 101),Z3247⟩,⟨⟨(R Z563 u79 79),(R Z4055 u27 27),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1606,(R (R Z2563 u52 52) u58 58),Z3506⟩,⟨⟨Z929,Z4142,Z929,Z929⟩,Z1822,Z2790,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1191,Z2046,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z404,Z3999,Z404,Z404⟩,(R u85 Z1493 85),Z2382,Z3300⟩,⟨⟨Z621,Z4073,Z621,Z621⟩,(R u37 (R u1 Z1666 1) 37),Z2623,Z3557⟩,⟨⟨Z985,Z4163,Z985,Z985⟩,Z1867,Z2815,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1230,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z476,(R Z4018 u27 27),Z476,Z476⟩,Z1518,Z2402,Z3328⟩,⟨⟨Z743,Z4093,Z743,Z743⟩,Z1751,Z2679,Z3618⟩,⟨Z1038,(R u37 Z1909 37),Z2853,Z3831⟩⟩,⟨⟨⟨Z158,(R Z3962 u79 79),Z158,Z158⟩,(R Z1313 u58 58),Z2207,(R u110 Z3198 110)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,Z1557,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3433⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4124,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1787,(R u37 (R u21 Z2719 21) 37),Z3660⟩,⟨(R u21 Z1079 21),(R u37 Z1970 37),Z2893,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),Z2023,(R u121 Z2936 121)⟩,⟨⟨Z287,Z3984,Z287,Z287⟩,(R u124 (R u92 Z1435 92) 124),(R u110 (R u106 Z2361 106) 110),Z3261⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4059 u27 27),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2586,Z3512⟩,⟨⟨Z936,Z4147,Z936,Z936⟩,(R Z1841 u52 52),Z2794,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1197,Z2051,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1503,Z2387,(R u124 Z3307 124)⟩,⟨⟨(R Z644 u5 5),Z4078,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2639,Z3568⟩,⟨Z992,(R u37 Z1875 37),Z2830,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1256 u27 27),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨(R u106 Z492 106),Z4022,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1533,Z2413,Z3337⟩,⟨⟨Z818,Z4100,Z818,Z818⟩,(R u106 Z1755 106),Z2685,Z3635⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),Z2859,Z3841⟩⟩,⟨⟨⟨Z162,(R Z3966 u79 79),Z162,Z162⟩,(R u92 Z1317 92),(R Z2218 u108 108),Z3211⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1569,(R u110 Z2464 110),Z3439⟩,⟨⟨Z895,Z4128,Z895,Z895⟩,Z1798,(R u101 (R u85 Z2745 85) 101),Z3668⟩,⟨(R u21 Z1085 21),Z1983,Z2903,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3918,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1167 85),Z2029,(R u121 Z2940 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3988,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u124 (R u92 Z1440 92) 124),(R u110 (R u106 Z2368 106) 110),Z3292⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4064 u27 27),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u92 Z1633 92),(R Z2592 u122 122),Z3519⟩,⟨⟨(R Z962 u27 27),Z4152,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1845,Z2802,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2056,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,Z1510,Z2391,Z3317⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4084,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,Z1712,Z2644,Z3608⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1891 101),Z2839,Z3821⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u121 Z1277 121),(R u110 (R u106 Z2161 106) 110),Z3155⟩,⟨⟨(R u106 Z500 106),Z4027,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1544,Z2425,Z3372⟩,⟨⟨(R Z826 u79 79),Z4105,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1765,Z2689,Z3645⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),Z2875,Z3868⟩⟩,⟨⟨⟨Z178,(R Z3971 u79 79),Z178,Z178⟩,(R u92 Z1368 92),Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z542,Z4045,Z542,Z542⟩,Z1583,(R Z2486 u108 108),Z3456⟩,⟨⟨Z899,Z4133,Z899,Z899⟩,Z1808,Z2765,Z3716⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2908,(R Z3897 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3902 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨Z187,(R Z3976 u79 79),Z187,Z187⟩,(R u92 Z1375 92),(R u110 (R u101 Z2307 101) 110),Z3242⟩,⟨⟨(R Z559 u79 79),(R Z4051 u27 27),(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1600 u79 79),Z2541,Z3500⟩,⟨⟨Z922,Z4139,Z922,Z922⟩,Z1817,Z2771,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1187,Z2043,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z401,Z3994,Z401,Z401⟩,Z1470,(R u110 (R u106 Z2373 106) 110),(R u124 Z3297 124)⟩,⟨⟨(R u92 Z605 92),Z4070,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1650 92),(R (R Z2616 u52 52) u59 59),Z3528⟩,⟨⟨Z982,Z4159,Z982,Z982⟩,Z1860,Z2812,Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2063,(R u57 Z3106 57)⟩,⟨⟨Z470,Z4015,Z470,Z470⟩,Z1515,Z2399,Z3323⟩,⟨⟨Z718,Z4089,Z718,Z718⟩,(R Z1737 u42 42),Z2676,Z3615⟩,⟨(R u92 Z1023 92),Z1905,Z2850,Z3828⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,Z1552,(R Z2433 u79 79),Z3424⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4110,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1775,Z2700,Z3654⟩,⟨Z1076,(R u37 Z1960 37),Z2886,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2017,(R u57 Z2928 57)⟩,⟨⟨Z261,Z3981,Z261,Z261⟩,(R u124 (R u92 Z1429 92) 124),(R u110 (R u106 Z2356 106) 110),Z3258⟩,⟨⟨Z565,(R Z4056 u27 27),Z565,Z565⟩,Z1608,(R (R Z2565 u52 52) u58 58),Z3508⟩,⟨⟨Z930,Z4143,Z930,Z930⟩,Z1831,Z2791,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,Z2048,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1496,Z2383,(R u124 Z3301 124)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R u37 (R u1 Z1672 1) 37),Z2626,Z3563⟩,⟨⟨Z986,Z4164,Z986,Z986⟩,(R Z1868 u108 108),Z2823,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3945 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R u121 (R u106 Z2093 106) 121),(R u57 Z3118 57)⟩,⟨⟨(R Z481 u42 42),Z4019,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1519,Z2406,Z3331⟩,⟨⟨(R Z747 u16 16),Z4095,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u106 Z1752 106),(R u124 Z2681 124),Z3619⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z2855,Z3832⟩⟩,⟨⟨⟨Z159,(R Z3963 u79 79),Z159,Z159⟩,(R (R Z1314 u28 28) u58 58),Z2211,(R u110 Z3200 110)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,Z1561,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3434⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4125,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1788,(R u37 (R u21 Z2720 21) 37),Z3661⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2898,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2025,(R u121 Z2937 121)⟩,⟨⟨(R Z295 u69 69),(R Z3985 u27 27),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u124 (R u92 Z1436 92) 124),(R u110 (R u106 Z2362 106) 110),Z3262⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4060 u27 27),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R Z1630 u16 16) u64 64),(R Z2588 u122 122),Z3514⟩,⟨⟨Z943,Z4148,Z943,Z943⟩,(R (R Z1842 u44 44) u52 52),Z2796,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,Z2052,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1504,Z2388,(R u124 Z3308 124)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4079,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2641,Z3569⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),Z2832,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4024,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1536,Z2414,Z3339⟩,⟨⟨Z819,Z4101,Z819,Z819⟩,(R u106 Z1756 106),Z2686,Z3639⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z1933 101) 110),Z2862,Z3854⟩⟩,⟨⟨⟨Z174,(R Z3967 u79 79),Z174,Z174⟩,(R u92 Z1325 92),(R Z2219 u108 108),Z3226⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,Z1573,(R u110 Z2465 110),Z3446⟩,⟨⟨Z896,Z4129,Z896,Z896⟩,Z1799,(R u101 (R u85 Z2746 85) 101),Z3670⟩,⟨(R u21 Z1086 21),(R u101 Z1985 101),Z2905,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3919 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2030,(R u121 Z2941 121)⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,(R u92 Z1441 92),(R u110 Z2369 110),Z3293⟩,⟨⟨(R u92 Z594 92),Z4065,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1638 92),(R Z2593 u122 122),Z3521⟩,⟨⟨Z969,Z4153,Z969,Z969⟩,Z1847,Z2803,Z3776⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,Z1206,Z2057,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z459,Z4009,Z459,Z459⟩,Z1511,Z2392,Z3318⟩,⟨⟨(R u110 Z712 110),Z4085,(R u110 Z712 110),(R u110 Z712 110)⟩,Z1724,Z2645,Z3610⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1894 101),Z2840,Z3823⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,(R u121 Z1280 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3158⟩,⟨⟨(R u106 Z501 106),Z4028,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1546,Z2429,Z3378⟩,⟨⟨Z830,Z4106,Z830,Z830⟩,Z1770,(R u124 Z2690 124),Z3649⟩,⟨(R u85 Z1068 85),(R u110 (R u101 Z1939 101) 110),(R (R Z2880 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨Z180,(R Z3972 u79 79),Z180,Z180⟩,(R u92 Z1369 92),(R u37 Z2287 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,Z1586,Z2488,Z3458⟩,⟨⟨Z901,Z4134,Z901,Z901⟩,Z1810,Z2766,Z3718⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z2909,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z2009,(R u57 Z2925 57)⟩,⟨⟨Z188,(R Z3977 u79 79),Z188,Z188⟩,Z1393,(R u110 (R u101 Z2310 101) 110),Z3245⟩,⟨⟨(R Z560 u79 79),(R Z4052 u27 27),(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1602 u79 79),Z2560,Z3501⟩,⟨⟨Z924,Z4140,Z924,Z924⟩,Z1818,Z2776,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3924 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1188,Z2044,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,(R u85 Z1475 85),(R u110 (R u106 Z2374 106) 110),Z3298⟩,⟨⟨(R Z613 u108 108),Z4071,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u92 Z1651 92),(R (R Z2618 u52 52) u59 59),Z3545⟩,⟨⟨Z983,Z4160,Z983,Z983⟩,(R Z1865 u108 108),Z2813,Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1228,Z2064,(R u57 Z3111 57)⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,Z1516,Z2400,Z3325⟩,⟨⟨Z736,Z4090,Z736,Z736⟩,(R u106 Z1749 106),Z2677,Z3616⟩,⟨(R u92 Z1029 92),(R u37 Z1906 37),Z2851,Z3829⟩⟩,⟨⟨⟨Z156,Z3960,Z156,Z156⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z512,(R Z4034 u27 27),Z512,Z512⟩,Z1553,Z2435,Z3427⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4112,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1782,(R u37 (R u21 Z2710 21) 37),Z3656⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2887,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z265,Z3982,Z265,Z265⟩,(R u124 (R u92 Z1430 92) 124),(R u110 Z2358 110),Z3259⟩,⟨⟨Z567,(R Z4057 u27 27),Z567,Z567⟩,(R (R Z1627 u16 16) u28 28),(R (R Z2567 u52 52) u58 58),Z3509⟩,⟨⟨Z932,Z4144,Z932,Z932⟩,(R (R Z1839 u44 44) u52 52),Z2792,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3928,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1194,Z2049,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z417 1),Z4001,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1500,Z2385,(R u124 Z3302 124)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R u37 (R u1 Z1677 1) 37),Z2630,Z3564⟩,⟨⟨Z989,Z4167,Z989,Z989⟩,(R Z1869 u108 108),Z2824,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨⟨(R Z484 u42 42),Z4020,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1530,Z2409,Z3333⟩,⟨⟨Z814,Z4096,Z814,Z814⟩,(R u106 Z1753 106),(R u124 Z2682 124),Z3620⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),Z2856,Z3833⟩⟩,⟨⟨⟨Z160,(R Z3964 u79 79),Z160,Z160⟩,(R u92 Z1315 92),Z2214,(R u110 Z3204 110)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,Z1562,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3436⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,Z1796,(R u101 (R u85 Z2736 85) 101),Z3663⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2899,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2026,(R u121 Z2938 121)⟩,⟨⟨(R Z298 u69 69),(R Z3986 u27 27),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u124 (R u92 Z1438 92) 124),(R u110 (R u106 Z2366 106) 110),Z3263⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4061 u27 27),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2589 u122 122),Z3515⟩,⟨⟨Z946,Z4149,Z946,Z946⟩,(R (R Z1843 u44 44) u52 52),Z2797,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,Z2054,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,Z2389,(R u124 Z3309 124)⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2642,Z3570⟩,⟨(R Z1010 u28 28),(R u101 Z1889 101),Z2837,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,Z1541,Z2416,Z3341⟩,⟨⟨Z821,Z4102,Z821,Z821⟩,(R u106 Z1758 106),(R u124 Z2687 124),Z3641⟩,⟨(R u85 Z1064 85),(R u101 Z1934 101),Z2863,Z3861⟩⟩,⟨⟨⟨Z176,(R Z3968 u79 79),Z176,Z176⟩,(R u92 Z1328 92),(R Z2220 u108 108),Z3231⟩,⟨⟨(R Z533 u27 27),Z4043,(R Z533 u27 27),(R Z533 u27 27)⟩,(R Z1574 u27 27),(R u110 Z2475 110),Z3447⟩,⟨⟨Z897,Z4131,Z897,Z897⟩,Z1800,Z2753,Z3680⟩,⟨Z1102,(R u101 Z1986 101),Z2906,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),Z2031,(R u121 Z2942 121)⟩,⟨⟨Z365,Z3991,Z365,Z365⟩,(R u21 Z1449 21),(R u110 Z2370 110),Z3294⟩,⟨⟨(R u92 Z597 92),Z4066,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1644 92),Z2594,Z3522⟩,⟨⟨Z971,Z4154,Z971,Z971⟩,Z1848,Z2804,Z3778⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1217,Z2058,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,Z1512,Z2394,Z3319⟩,⟨⟨(R u110 Z713 110),Z4086,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1728,Z2646,Z3611⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1895 101),Z2841,Z3825⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,Z1282,Z2170,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u106 Z503 106),Z4029,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1547,(R Z2430 u79 79),Z3380⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4107,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1771,(R u124 Z2691 124),Z3651⟩,⟨(R u85 Z1069 85),(R u110 (R u101 Z1940 101) 110),(R (R Z2881 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨Z182,(R Z3973 u79 79),Z182,Z182⟩,(R u92 Z1370 92),(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1588,(R u57 Z2490 57),Z3460⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,Z1811,Z2767,Z3719⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2910,Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
