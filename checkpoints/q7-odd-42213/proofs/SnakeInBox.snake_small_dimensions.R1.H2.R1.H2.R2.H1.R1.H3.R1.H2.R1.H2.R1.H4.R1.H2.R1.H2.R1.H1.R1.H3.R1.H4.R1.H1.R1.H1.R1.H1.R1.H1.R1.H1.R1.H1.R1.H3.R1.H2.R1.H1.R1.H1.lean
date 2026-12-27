import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (lf 1384489) (lf 7315628109) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 136354743648356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622097) (lf 50583239802948) (lf 8389615675)) (node (lf 100615582834835) (lf 8254890043) (lf 68725987057693) (lf 3293467)) (node (lf 10625612834976674545680) (lf 106115624206496) (lf 1013431976714764496) (lf 3318163))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 7449731143) (lf 69826438291535)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 51682885648406) (lf 68727664771132)) (node (lf 2147688456) (lf 68723839311925) (lf 123709890928797) (lf 3326247)) (node (lf 1351717) (lf 125908377182341) (lf 486445941139456068) (lf 3187075))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 1712209) (lf 16040927441)) (node (lf 86321931657363) (lf 12282388627) (lf 136904298930389) (lf 572024230268092478)) (node (lf 1269787) (lf 69823350956079) (lf 53332690001999) (lf 3277117)) (node (lf 99517413499013) (lf 127008023044231) (lf 61029808136231) (lf 138548129792016))) (node (node (node (lf 2751537157) (lf 126458065109076) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 1728595) (lf 2056419)) (node (lf 7822122132367603810436) (lf 34638307581975) (lf 14967087323) (lf 3293443)) (node (lf 8117288054694580748428) (lf 864796144299327662) (lf 1144037465621479630) (lf 3260747)) (node (lf 10846928735012546469894) (lf 57179973926920) (lf 8121032807) (lf 1277980)))) (node (node (node (node (lf 1106053) (lf 1867876) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 14832738501) (lf 1639378441399271468)) (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 121510599237781) (lf 17114833147)) (node (lf 118209782161559) (lf 12819325083) (lf 68725718491165) (lf 3277089)) (node (lf 106113677893785) (lf 5704884293) (lf 1013431976446263456) (lf 3342691))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 7449731087) (lf 1648386740299874350)) (node (lf 7674638256168252850312) (lf 12953460881) (lf 122609976533143) (lf 16980590828)) (node (lf 119307817394327) (lf 33538661785629) (lf 139103053717709) (lf 3260715)) (node (lf 55528894308389) (lf 1630279) (lf 128108474179749) (lf 3342715))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5436448785) (lf 130857723297968)) (node (lf 117108525670547) (lf 32988906012708) (lf 1117015867454570708) (lf 140204511707358)) (node (lf 102814874558611) (lf 96114251527134608856891438) (lf 69825364418639) (lf 3277119)) (node (lf 810742502202318980) (lf 5436399685) (lf 495453140528185382) (lf 92369177608216))) (node (node (node (lf 2751668233) (lf 123159664394326) (lf 2751668233) (lf 2751668233)) (lf 12819243183) (lf 6107619411) (lf 1859763)) (node (lf 1237015) (lf 34088551759894) (lf 1810525) (lf 3211529)) (node (lf 990879889489035404) (lf 35738356260913) (lf 53332689952801) (lf 3293521)) (node (lf 100617059377319) (lf 745551) (lf 66527500738601) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 2080894) (lf 1089541) (lf 1089541)) (lf 468400752277356552) (lf 14832738445) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 139654889193596) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 972894631594852500) (lf 17114816699)) (node (lf 963853893275631750) (lf 35738222026805) (lf 123709890978005) (lf 3195173)) (node (lf 123708011454621) (lf 5704818693) (lf 194620404039779) (lf 3309933))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 16040730831) (lf 17114718415)) (node (lf 3422740499) (lf 3557187603) (lf 999917878962077846) (lf 2089087)) (node (lf 119307280490633) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 3211569)) (node (lf 10773348923201055662084) (lf 6912925767) (lf 1044961022799544484) (lf 92368640737296))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 15101206735) (lf 129757943038128)) (node (lf 117108525703317) (lf 99517816152213) (lf 1117015867454554264) (lf 1148555359906676926)) (node (lf 119859250954395) (lf 11732696719070832541742) (lf 123710025195735) (lf 3227973)) (node (lf 30239724216359) (lf 5436399625) (lf 1071984270166999206) (lf 116558433779736))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 14430150867) (lf 16712007896)) (node (lf 47830433718279) (lf 104465887019158) (lf 68725718605909) (lf 3211543)) (node (lf 53328528777241) (lf 35738289143856) (lf 53332622835744) (lf 3178845)) (node (lf 127005875314855) (lf 1794255) (lf 128108608659625) (lf 125354795368476)))) (node (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 5436465223) (lf 139104127590573)) (node (lf 44533509398537) (lf 106114751766697) (lf 52232641470487) (lf 68727731888189)) (node (lf 17593863946248) (lf 68723570860085) (lf 121510733455517) (lf 3162407)) (node (lf 123708011454609) (lf 11953940565911115702276) (lf 59930162520133) (lf 3285391))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 13893165199) (lf 140203773452463)) (node (lf 14161191059) (lf 12282405043) (lf 119311441764505) (lf 69827176546398)) (node (lf 972865490711134356) (lf 35738356244535) (lf 9298167940976408625308) (lf 3326257)) (node (lf 125905692598437) (lf 56630687883271) (lf 61029942616135) (lf 117657408552976))) (node (node (node (lf 13745036271621) (lf 139650862661696) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 123709085556881) (lf 811091)) (node (lf 99516339626117) (lf 99517749035156) (lf 8255152219) (lf 3219847)) (node (lf 51131384569883) (lf 140200686117047) (lf 140202833862863) (lf 3227975)) (node (lf 56628540153895) (lf 7047094281) (lf 1908841) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 136354475212896) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 14430134419) (lf 16712007896)) (node (lf 10256632912558071889926) (lf 1531963) (lf 68725987057749) (lf 3326231)) (node (lf 35736342700049) (lf 106115691323553) (lf 123709890961617) (lf 3293533)) (node (lf 127005875298439) (lf 6241787981) (lf 15638241449) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 1736788) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 14027432133) (lf 68726792429645)) (node (node (lf 9887797121271134789636) (lf 138553766936676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416605737) (lf 6174711890) (lf 8523833435)) (node (lf 118207768879251) (lf 4228341811) (lf 68725718556749) (lf 3326235)) (node (lf 10625756950164750401552) (lf 106115624206496) (lf 8302034753247350751392) (lf 3162467))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 5302181903) (lf 69826438291503)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 47834259308566) (lf 68726725247036)) (node (lf 88520954929301) (lf 35738221912093) (lf 139103322218701) (lf 3162411)) (node (lf 29140078370853) (lf 116561924366468) (lf 486445941139456036) (lf 3219847))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 6510223439) (lf 16040927409)) (node (lf 99516071190675) (lf 12550824083) (lf 123709622493337) (lf 140204578824383)) (node (lf 1270064574820999186) (lf 69823216705591) (lf 69825498701911) (lf 3326269)) (node (lf 125906229502117) (lf 126458200178887) (lf 495453140528414790) (lf 139647641436176))) (node (node (node (lf 22541666230281) (lf 136353669906516) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 5839167571) (lf 2056403)) (node (lf 7822230220957885309074) (lf 34088551858214) (lf 14832853147) (lf 3318163)) (node (lf 990879889489084564) (lf 1144019871287689390) (lf 1843297) (lf 3293515)) (node (lf 10847144907794660253702) (lf 57179973910536) (lf 66527500754985) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (lf 468400752277372964) (lf 15906480325) (lf 16980484325)) (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 121510330671253) (lf 16980599003)) (node (lf 118209782145171) (lf 16845889723) (lf 105180088500219139439820828) (lf 3293473)) (node (lf 123705863938201) (lf 6778626117) (lf 1013430876934635680) (lf 3178861))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 4058707078566841466894) (lf 17114718439)) (node (lf 7674638256168252833928) (lf 1466419) (lf 999917878962176198) (lf 16980590812)) (node (lf 119307280507017) (lf 68723570810925) (lf 121510330736797) (lf 3309867)) (node (lf 55528088969221) (lf 5839118407) (lf 130307497435301) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 116561118134336) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 53331750395921) (lf 1071986469257216176)) (node (lf 117110136283283) (lf 4026966066) (lf 1008925627905638552) (lf 140204511707326)) (node (lf 120407060603027) (lf 11732696719620923932726) (lf 12913153249393756520526) (lf 3309887)) (node (lf 1026915284316102788) (lf 7047012421) (lf 128108608413863) (lf 98966247473176))) (node (node (node (lf 79790579942186610048679940) (lf 125358687682646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 5839151123) (lf 1728691)) (node (lf 30238247673875) (lf 105015642841239) (lf 53332555817045) (lf 3178765)) (node (lf 1318945) (lf 35738356260897) (lf 53332555735073) (lf 3227987)) (node (lf 96218610196615) (lf 181425459019852) (lf 7047258153) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 15906480269) (lf 16980484269)) (node (lf 113809185431687) (lf 106114751783057) (lf 990909030104334484) (lf 16846119099)) (node (lf 963870385950048390) (lf 35738222026781) (lf 139103322218715) (lf 3227941)) (node (lf 106113677861009) (lf 6778560517) (lf 15504023779) (lf 3342701))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 14027448463) (lf 17114718383)) (node (lf 5570224147) (lf 3959873587) (lf 999917328870719638) (lf 69827243663423)) (node (lf 119307817394313) (lf 95509714830349899919622172) (lf 9298167940976811344028) (lf 3244337)) (node (lf 10773348927599370608644) (lf 5839052807) (lf 1062975421309026468) (lf 100065222246416))) (node (node (node (lf 22541666164743) (lf 126456722931776) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 123709085573265) (lf 1007715)) (node (lf 99516071190661) (lf 12148162724) (lf 1794139) (lf 3162371)) (node (lf 119859250946194) (lf 106115691405495) (lf 140202833862875) (lf 3293509)) (node (lf 25841275035655) (lf 7047094341) (lf 1044962122311188646) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 139652339056726) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 14698586323) (lf 2040040)) (node (lf 47832447000599) (lf 100617260679318) (lf 51133398294557) (lf 3227927)) (node (lf 35736342732817) (lf 35738289143840) (lf 53332488618016) (lf 3195229)) (node (lf 127004935774343) (lf 14631420108) (lf 16712016103) (lf 126454307012636)))) (node (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957412) (lf 6376005711) (lf 130307497500845)) (node (lf 44533509529617) (lf 11879686313) (lf 47834326425623) (lf 68726792364093)) (node (lf 2147688470) (lf 68723570860061) (lf 139103053766813) (lf 3211559)) (node (lf 864779649611399312) (lf 125908377247941) (lf 59930162520101) (lf 3309935))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 16040845519) (lf 1144045712428351662)) (node (lf 10403111059) (lf 12550840499) (lf 136904298930391) (lf 69827176546366)) (node (lf 972861642219094152) (lf 69823350956091) (lf 1826911) (lf 3227955)) (node (lf 99517145063557) (lf 12027736550504854511622) (lf 61029808365639) (lf 125353990062096))) (node (node (node (lf 1140924421) (lf 117661971955796) (lf 1140924421) (lf 1140924421)) (lf 4228243495) (lf 14027432081) (lf 811059)) (node (lf 117110136348821) (lf 12148048020) (lf 6376087635) (lf 3227907)) (node (lf 51131384602653) (lf 140200686117039) (lf 140202699612375) (lf 3162443)) (node (lf 56627600613383) (lf 57179973926980) (lf 66527500755045) (lf 136349643374616))) (node (node (node (lf 684626317392527492) (lf 138553498501216) (lf 684626317392527492) (lf 684626317392527492)) (lf 1450033) (lf 14698569875) (lf 2056315)) (node (lf 10256777027746147745798) (lf 4228358203) (lf 53332555767837) (lf 3162395)) (node (lf 53328528744465) (lf 106115624206496) (lf 123709890961569) (lf 3342685)) (node (lf 819750800968704134) (lf 7315529805) (lf 136904835899561) (lf 1376296))))) (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 14832771277) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605713) (lf 5704925252) (lf 8523833403)) (node (lf 100615582834823) (lf 4228341787) (lf 51132995575837) (lf 3178785)) (node (lf 10625756967207516209168) (lf 12953452704) (lf 1013431976714764448) (lf 3228003))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 7449862223) (lf 69826438094895)) (node (lf 7674638247921714299016) (lf 12953460905) (lf 51682885550102) (lf 139105067180253)) (node (lf 119307280507029) (lf 68723839311917) (lf 123709890863261) (lf 3195179)) (node (lf 55528357437477) (lf 125358017388676) (lf 468429893160960036) (lf 3277179))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 53331750412305) (lf 15906709713)) (node (lf 117108257235091) (lf 1482805) (lf 136903762026649) (lf 140204578693311)) (node (lf 1270064576834273307) (lf 69823216672815) (lf 69825498701903) (lf 3162431)) (node (lf 125905692565637) (lf 117661570228358) (lf 495453140528414758) (lf 85772107743256))) (node (node (node (lf 1677860873) (lf 138552693194836) (lf 1677860873) (lf 1677860873)) (lf 4058562945784431820814) (lf 6107603027) (lf 2056371)) (node (lf 7822230218758660702340) (lf 34088551858198) (lf 14967070875) (lf 3326211)) (node (lf 990879889489084556) (lf 1144019321196298414) (lf 53332690051153) (lf 3342667)) (node (lf 10847144912192706764806) (lf 647245) (lf 7047274537) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 13758931085) (lf 15906676941)) (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 990910679573217476) (lf 16980598971)) (node (lf 118209782145159) (lf 16845856923) (lf 105181121531399715726917660) (lf 3326241)) (node (lf 106113677893777) (lf 5167947781) (lf 1859683) (lf 3195245))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 14027448519) (lf 16040911055)) (node (lf 1204243) (lf 3691421747) (lf 999917878962176150) (lf 139105000063196)) (node (lf 88520954912905) (lf 68723570810909) (lf 139103053717661) (lf 3326251)) (node (lf 55528894341157) (lf 6912860231) (lf 1062977070778040516) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 6510223377) (lf 130857723101360)) (node (lf 86321931657349) (lf 3557179428) (lf 1117012018962530456) (lf 140204511576254)) (node (lf 102265051635858) (lf 11732696719620923932718) (lf 12913288357932669026382) (lf 3326271)) (node (lf 1026919682631049348) (lf 4765294601) (lf 131407143297191) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 6107586579) (lf 137454121795762)) (node (lf 47830433718291) (lf 105015642742935) (lf 68725987057755) (lf 3244301)) (node (lf 18143888220177) (lf 35738356162593) (lf 53332622934096) (lf 3277139)) (node (lf 127005338443943) (lf 1695949) (lf 8121032745) (lf 117658213859356)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 8707854109071898083468) (lf 15906480301)) (node (lf 113811198713999) (lf 12953460911) (lf 990910679573102740) (lf 2072701)) (node (lf 1253401) (lf 68723839311931) (lf 123709890977949) (lf 3309861)) (node (lf 123705863905425) (lf 55531042086981) (lf 15436906723) (lf 3211631))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 14966972615) (lf 16040714415)) (node (lf 369322658980085779) (lf 3691405331) (lf 123709622509781) (lf 69827243532351)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 3260721)) (node (lf 99517413531813) (lf 6912794631) (lf 1062977070777794724) (lf 105562780467216))) (node (node (node (lf 1677795335) (lf 136352327729216) (lf 1677795335) (lf 1677795335)) (lf 3288719399) (lf 14027448465) (lf 1007699)) (node (lf 117108257235077) (lf 12148162708) (lf 6376104027) (lf 3187075)) (node (lf 1286173) (lf 140200686117051) (lf 123710025162959) (lf 3342661)) (node (lf 56628003282983) (lf 5436383241) (lf 1071984270166769830) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 14295916691) (lf 2040024)) (node (lf 47832446984211) (lf 104465886920854) (lf 68725718605853) (lf 3277079)) (node (lf 53328528777233) (lf 35738289045536) (lf 123710025212065) (lf 3244381)) (node (lf 127005875364007) (lf 1679437) (lf 15638257833) (lf 136349911810076)))) (node (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 7449747535) (lf 1135037413527748780)) (node (lf 2951695233922430500872) (lf 106114751766673) (lf 52232641372183) (lf 68727664902236)) (node (lf 1677901832) (lf 35738221977645) (lf 123709890928845) (lf 3227943)) (node (lf 1008894837687255184) (lf 117111747289221) (lf 55531981545509) (lf 3342703))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 14966972559) (lf 16040960233)) (node (lf 14161207443) (lf 12148170899) (lf 123709622509721) (lf 69827176415294)) (node (lf 972865490711134344) (lf 35738356211759) (lf 53332690034775) (lf 3309875)) (node (lf 125906229469349) (lf 127008023109831) (lf 61029808365607) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 123159530176596) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 15101206673) (lf 679987)) (node (lf 117110136283269) (lf 1499191) (lf 8255168603) (lf 3252619)) (node (lf 270233571774644236) (lf 140200551866551) (lf 140202699579599) (lf 3195211)) (node (lf 56628540203047) (lf 43985163288584) (lf 7047274597) (lf 138548666662936))) (node (node (node (lf 756683911430455428) (lf 139653010145376) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416622121) (lf 1744981) (lf 8523849851)) (node (lf 10256777044238889312262) (lf 4094124083) (lf 68725987057741) (lf 3244315)) (node (lf 53330676293657) (lf 12953567408) (lf 123709890896033) (lf 3211615)) (node (lf 1035923583082487942) (lf 6241755205) (lf 16712016041) (lf 1474612))))) (node (node (node (node (node (lf 141838207991812) (lf 1835104) (lf 141838207991812) (lf 141838207991812)) (lf 26940786663433) (lf 15906513101) (lf 1639370194458083372)) (node (node (lf 95117487743109) (lf 136354877866086) (lf 95117487743109) (lf 95117487743109)) (lf 35737416572945) (lf 6174711876) (lf 13946306041455445753914)) (node (lf 118207768879239) (lf 4501284810151336230938) (lf 68725718556701) (lf 3211553)) (node (lf 88521223381137) (lf 1613893) (lf 1013431976714698912) (lf 3309923))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 6375989263) (lf 1648378493358686254)) (node (lf 7674638256168252850316) (lf 11879653521) (lf 119311441649815) (lf 139105000063196)) (node (lf 88520954929289) (lf 68723839311901) (lf 139103322218653) (lf 3244331)) (node (lf 29139809902597) (lf 125358554259588) (lf 486445941139210276) (lf 3309947))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 6510223437) (lf 130857723298000)) (node (lf 99516339626131) (lf 33538661834789) (lf 136904298930329) (lf 140203773386943)) (node (lf 1270064576834265106) (lf 11732417495893935570990) (lf 69825364451415) (lf 3211583)) (node (lf 125906229436549) (lf 126457663250566) (lf 468430992672604198) (lf 1245208))) (node (node (node (lf 2751602697) (lf 139652204838996) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 5704933395) (lf 1859795)) (node (lf 7822230220957885309060) (lf 30239925518358) (lf 9224371956933029675162) (lf 3350935)) (node (lf 990878240020267148) (lf 1581121) (lf 53332690051105) (lf 3211601)) (node (lf 10847144912193109417990) (lf 745549) (lf 8121032805) (lf 100066027552796)))) (node (node (node (node (lf 9798992004) (lf 2064508) (lf 9798992004) (lf 9798992004)) (lf 468400752277372936) (lf 15906611405) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 139654620758136) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 990910679573217428) (lf 17114816731)) (node (lf 819738705199775878) (lf 1126004372998078618) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 123705863938193) (lf 6778691653) (lf 6913040483) (lf 3244397))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 14966989007) (lf 16040911023)) (node (lf 1812127763) (lf 3959857203) (lf 972895731106496662) (lf 16980476124)) (node (lf 119307817394325) (lf 68723570745373) (lf 139103053652125) (lf 3178801)) (node (lf 55528894275589) (lf 5302181895) (lf 1062977070778040484) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 12396644407632502292496) (lf 130857454665904)) (node (lf 99516339658901) (lf 4026966052) (lf 1117015867454570648) (lf 140203706269886)) (node (lf 119857237680274) (lf 11732696719620923899950) (lf 12913288357382577635406) (lf 3350935)) (node (lf 1368103) (lf 7047094343) (lf 1071984270166999238) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 12470404365078758055954) (lf 2039929)) (node (lf 30238247673863) (lf 104465887019174) (lf 53332555816989) (lf 3162391)) (node (lf 35736342732825) (lf 35738221944865) (lf 53332622934048) (lf 3342675)) (node (lf 100616656707719) (lf 1794253) (lf 15638257893) (lf 123155772080156)))) (node (node (node (node (lf 4630618117) (lf 105564391079976) (lf 4630618117) (lf 4630618117)) (lf 128104447402149) (lf 1695823) (lf 139104127590605)) (node (lf 113261375774854) (lf 11879702673) (lf 1761367) (lf 68727732019293)) (node (lf 18143619768329) (lf 33539064504349) (lf 139103053766869) (lf 3326245)) (node (lf 123708011454617) (lf 55531042021381) (lf 1876069) (lf 3244399))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 16040714439) (lf 140203773452495)) (node (lf 10134659219) (lf 11289668611578937106450) (lf 136903762043093) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 1564735) (lf 9298154428528259072156) (lf 3309873)) (node (lf 95119098552453) (lf 56630687948871) (lf 1892455) (lf 116557896908816))) (node (node (node (lf 2751537159) (lf 138551351017536) (lf 2751537159) (lf 2751537159)) (lf 4228259887) (lf 15101206733) (lf 1007667)) (node (lf 117110136316053) (lf 99517749035156) (lf 6241869907) (lf 3195139)) (node (lf 33537319477275) (lf 106115691372719) (lf 140202833862871) (lf 3211591)) (node (lf 30239321546759) (lf 7046995977) (lf 1071983720075411622) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 126458870415456) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 14698602707) (lf 16712007896)) (node (lf 47832446984199) (lf 855784546461073558) (lf 53332555767885) (lf 3293463)) (node (lf 53330676293661) (lf 35738154827808) (lf 123710025179297) (lf 3277149)) (node (lf 127005338427527) (lf 5436448837) (lf 16712016101) (lf 138548935098396)))) (node (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 6375989319) (lf 1957999)) (node (lf 2951695242168969052168) (lf 12953460909) (lf 51682885648454) (lf 68727664902204)) (node (lf 17593863946248) (lf 35738221977629) (lf 139103322218709) (lf 3309863)) (node (lf 1008911880453062800) (lf 125907840311429) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 3020201997) (lf 16040714383) (lf 16040960177)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 136903762043033) (lf 69826371108926)) (node (lf 972865490711117960) (lf 69823350956087) (lf 69825498701915) (lf 3178813)) (node (lf 125905424130181) (lf 118211393151111) (lf 56631493189671) (lf 136349106503696))) (node (node (node (lf 1677795333) (lf 125358553464916) (lf 1677795333) (lf 1677795333)) (lf 7449468967) (lf 1008921229322190992) (lf 67076786634802)) (node (lf 6641530511650192507012) (lf 30239992635415) (lf 4501428942933745877018) (lf 3260675)) (node (lf 720662262378037388) (lf 140200551833775) (lf 1008928926708973774) (lf 3244363)) (node (lf 56628540137479) (lf 57179302821896) (lf 57731273498665) (lf 139648178307096))) (node (node (node (lf 756688309476966532) (lf 126459138850916) (lf 756688309476966532) (lf 756688309476966532)) (lf 26941189333009) (lf 51132995625029) (lf 8389615707)) (node (lf 10256777044238822162438) (lf 4094124059) (lf 53332555702301) (lf 3277083)) (node (lf 53330676293649) (lf 12953567392) (lf 123709622460577) (lf 3293535)) (node (lf 1035927981531652230) (lf 7315497029) (lf 1117020816129425576) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb6a449c3b1093d 0xbc244ac0d90382 0x6ec16d48978572 0x1af244dc0d91133) (w 0x118c250489d8cfa 0x1a7432a8480913f 0xd541ad82329143 0x229632a86bc9147)) (q (w 0xb2a453c40d011d 0x157425548a9855a 0x171c32d82e69157 0x22be1d884a4915b) (w 0x8ac1a281d105c5 0x1b7438787270362 0x1c36986db0daa 0x22ce33485d09163))) (q (q (w 0x1b2245ac0f30235 0xa41d248b78cc6 0x1a9c246848f0c16 0xb9245cc4730d16) (w 0x197425048bb8cae 0x1a9c331848e917b 0x230615682e4917f 0x120a461c6890d4d)) (q (w 0x34c00748c588c6 0xc7c16548c78186 0x20ba465c65d1193 0x170a466c8350c16) (w 0x1a2435548cf8b1e 0x234e06b848e91a3 0x214446ac60b1185 0x1d7246bc85710b2)))) (q (q (q (w 0x65c40348d98f46 0x213c46ec13d11b7 0x23860cb880091bf 0x169246fc13d11be) (w 0x195435c48e38cb2 0x1aa2473c49f11cb 0xcfc35e48e98d12 0x23b60c487e091d7)) (q (w 0x1bc407c48ef9002 0x1f9406b87ea91e3 0x23ce06787fc8fcb 0x8ca47ac6f101f5) (w 0x97417148f78532 0xa941c248f984c2 0x23f6046816491f7 0x218a47fc2ad0599))) (q (q (w 0x1aba480c83301ae 0x1b8c37b49038c16 0x1bde33286a88dc7 0xfac39587810ec5) (w 0x18cc11949058456 0x24260f782f2920f 0x32c485c2bd05a9 0x243e065800e921b)) (q (w 0x108e211842911cd 0xb6a214c2a506f9 0x1b9c39648e7836a 0x11c4247472d8456) (w 0x244e452849e9223 0x8ca48ac65b0b49 0xcdc1ba49178d1a 0x1bce3cf86f29233))))) (q (q (q (q (w 0x1f9406780d11051 0x246e296848e8fcb 0x247628c852b07e5 0x3e437cc6e70df1) (w 0x24861228232923f 0x14bc491c6110d5d 0x249e29688d0924b 0x8ca494c1e905e9)) (q (w 0x13e43ee492b86ba 0x20b40cb8826925b 0x21740cb884a925f 0x24ce15282229263) (w 0x24d60c58189109d 0x1aba49bc18b100d 0x118c24249398c02 0x24f60c581369277))) (q (q (w 0xbca49fc6830d79 0x1a2c27349418cd6 0x251629185809287 0xfca4a3c2ab05e5) (w 0x197424249498a36 0x1cae395822a9297 0xfca4a6c4370c75 0x52c273494f8812)) (q (w 0x2294250495188f6 0x41c081800e92a7 0xb524abc80512ab 0x40400749598572) (w 0x6241c2495b820a 0x140419686a092bb 0x243e06e890e92bf 0x3a4b0c1a9059d)))) (q (q (q (w 0x1eba4b1c0d5018a 0x19f43504965850e 0x25a619f837492cf 0xdea4b5c33f05c5) (w 0x3a4b6c26d04ce 0x25c6066896f8182 0x19b24b9c0cd027d 0x197416546938d26)) (q (w 0xfac46c879492eb 0x23aa4bcc62712ef 0x150c4b5897b8cae 0x25fe34486c892fb) (w 0x1b6a4c0c0670f55 0x6a410549838f3e 0x1c4c1875e930b 0x1b64478498387d6))) (q (q (w 0xb2236cc0070dae 0xae416b48f1855a 0x26262a1849e930f 0x262e161868d0cd9) (w 0x25224c6c2ad05c5 0x6a42d2452f8a5e 0x1b9637386e4931f 0x1682373c2bd017d)) (q (w 0x264e24089918cb2 0x242a4cac0c7001d 0x19ec35e490b818e 0xafc1194997866e) (w 0x266e06c89589333 0x26324cec463093d 0x1a2c336499f867e 0x268e27d84829343)))))) (q (q (q (q (q (w 0xfca4d2c4410c9d 0x26a634589a78c22 0x15ba4d5c35306fd 0x172c33949ad82fa) (w 0x26be1c788508b97 0x16b24d8c3371319 0x18541f949b38c1a 0x26d63278649085a)) (q (w 0x26de32782490c8d 0x18724dcc4b70ce1 0xf124ddc647136e 0x26d411949bd886a) (w 0x27063488232937f 0x12924e1c32106ed 0x271e2a189c581e6 0x47a4e4c42d0c9d))) (q (q (w 0x17ac10649cb81d2 0x273e1c78480939b 0x1a724e8c67d0d39 0xc8445449d38c02) (w 0x275e19086a093ab 0x8aa4ecc67d09f2 0x1b6c36e87278e4e 0xe3c24349db800e)) (q (w 0x1b7436d800693bb 0x1b7632e84828db7 0x277e136826706f9 0xb324f0c29f0465) (w 0x101c30e46dd8dba 0xf7a4f1c6490c9e 0x22824f2c0690bd6 0x16bc2d88601070e)))) (q (q (q (w 0x27a61c783de93cf 0xe8a4f5c0690bd6 0x11dc34949ed8806 0x72601581c893df) (w 0x1e724f8c38f105d 0x3a408d49f38e5a 0x27de1c7884093eb 0xbc24fcc3ff0d39)) (q (w 0xe9a4fdc1f51332 0xae416949fd8056 0x2806034820e93ff 0x27ec15f830b0cd9) (w 0x3a501c1f50466 0x7b41194a05857a 0x28260e189fe940f 0x1a72505c40b0745))) (q (q (w 0x11342b94a0d8cf6 0x284632b82ca941f 0x19b24ebc9d70642 0x196c1714a138586) (w 0x120c32a869c942b 0x286632985a0942f 0xfaa50dc06907bd 0x1954350475f8ebe)) (q (w 0xd8250fc481143b 0x13ec2434a21845e 0x289630585ae9447 0xb52513c94b0599) (w 0x2241284a29804e 0x1a403287b09457 0x28b630c85ae8f63 0x28be0be81710fd1))))) (q (q (q (q (w 0x1202518c6570d79 0x1b4c0034a3389ee 0x1b5607786d38daa 0x15ba51ac4fb0add) (w 0x3cc2514a3782e2 0x28ee07484a49473 0x15ba51ec4631471 0x3bc08f4a3f8a76)) (q (w 0x290e34486ca9483 0x27ca522c4fb0fcd 0x1af413186270676 0x17c0904a478d72) (w 0x292e15682e69493 0x3a4e6c1a91399 0x19741734a4d88ea 0xe842d84a4f8946))) (q (q (w 0x294e32e84a294a3 0x29a52ac069023d 0x195c3504a578112 0xb2a52dc2cb14b3) (w 0x1e8437d4a5d8556 0x297e0798a4e8df7 0x29a530c2ab05e1 0xe8424a4a638542)) (q (w 0x299e034812094cb 0x2732534c0690ff5 0x150c41149cd80d2 0xb043364a6b9036) (w 0x150c2b74a6d88ea 0x20e40f8881694df 0x29ce3c5860894e3 0x4d2051c0730145)))) (q (q (q (w 0x13143384a7581d2 0x29e6475880094ef 0x98c53dc9f30c4d 0x11c42564a7d883a) (w 0xfac46c877c94ff 0x28a2a7c54f11b3 0x3a425140a3810a 0x2a0e14383769503)) (q (w 0x161a542c32d0fd1 0x201a543c4e902d6 0x11c42484a898aae 0x2a360b783769517) (w 0x196c2d14a8f864e 0x141c4624a91859a 0x193c20386489527 0x128c32c85c2952b))) (q (q (w 0x2a6605b80e0952f 0x228a54dc5f70ce5 0x2a761bf8385053a 0xb4a54fc4bb0ce9) (w 0x9243548665048a 0x2a8e28384829543 0x19ca552c4c10ce9 0x8bc1b14aa78be6)) (q (w 0xd5c1194aa9845a 0x240884aab86a6 0x15542554aad8016 0xae451489fe955f) (w 0x11dc2a884aa9453 0x42c23c84ae9563 0x23f629288fc9567 0x2ad61c788e30909))))))) (q (q (q (q (q (q (w 0xb6a55bc10b001d 0x1b3255cc385048a 0x12ba55dc3590aae 0xe122bbc4b30aee) (w 0x26bc2424abd853e 0xaec0e582d2957f 0x6441c24ac1845e 0x12c02682f29587)) (q (w 0x18843118904958b 0x2b2632c85c6958f 0x1742565c5f30cf1 0x10409e4acd8b26) (w 0x4fc00f82d6959f 0x26ac1194ad181a6 0x26ae1c2829f052a 0x1622569c4510b11))) (q (q (w 0x161256ac4510aaa 0x175a56bc5510a2a 0xbca56cc61f0752 0x4e256dc1cf01d2) (w 0xb6a56ec13d003a 0x199416a4adf819e 0xd4c1ab89e095c3 0x2b8e56484a293c3)) (q (w 0x8ca572c3a90b8d 0xd641774ae786a6 0x2bae2bd84ac95d3 0xb6a576c4b514fd) (w 0x7ea577c01d003e 0x2bc613682ed0092 0x128a579c60b0d51 0x9a44904af58762)))) (q (q (q (w 0xb5416d82bb1243 0x35c2484af7870a 0x2bee33086ca95f3 0x19a41694afd8bae) (w 0x2c0631586c895ff 0x2be2581c66905ad 0x9ac3654af988e2 0x2c16203858a84d7)) (q (w 0x174a372c6e5000d 0xf8a583c5930bde 0x7e41794b0980ce 0x2c361d885c89617) (w 0xb5a495c35f1255 0x9c41774b0f838e 0x225c13682f29623 0x1a341198b138572))) (q (q (w 0x2c5e2c785c4962b 0x44a58cc5570959 0x225a089c00b0012 0x163c2e34b1b9256) (w 0x1ab258fc3b1163b 0x9343574b218cf6 0x2c961ac88969647 0x382593c9c10d95)) (q (w 0xbba594c00d0012 0x147c2474b2b8092 0x2cbe2c985b2965b 0x1242598c5930b9d) (w 0x19f435d4b338042 0x211c19387e6966b 0x1b3431989c0966f 0xc9c3f94b398d9e))))) (q (q (q (q (w 0x19842d94b3b9112 0xdfa59fc6a7167b 0xe3c4414af795ee 0x8c12581ca9683) (w 0x229e01288a69687 0xb5257cc4b915f1 0x61c0514b45819e 0x2c7e2ee8b1e8147)) (q (w 0x1a211c5490845 0x1b5c00346e18dc2 0x1e36f80068daf 0x8aa36fc7230455) (w 0x1ca411547238e4a 0x1c9639d82b68457 0xfaa15bc73d056d 0x1d741f547298eb6))) (q (q (w 0x1cf63b083ea8e77 0xfaa3adc76307d5 0x1dac23743eb8eca 0x1d863b6846e8ebb) (w 0x1642237c76f08dd 0x1e242c847638f0a 0x1dae3c385908ecb 0x1a1a2c8c7830b21)) (q (w 0x1ea4343476d8f4a 0x1a1e3d386868edf 0x1bba3a2c7a10e89 0x1e8438c46ef8f42) (w 0x1b7e3d086de8e33 0x1642394c7a10e51 0x1e8c38845918f42 0x1dce3d187728e23)))) (q (q (q (w 0x1b5a3c1c7a30f19 0x1e8c39146d78f46 0x1cee3d1873a8e47 0x1c72389c79f0e25) (w 0x1e7c3a8471d8f3e 0x1d663cf87588ea3 0x1d72392c79f0e49 0x1e7c3b1475d8f3e)) (q (w 0x1cd63cc87348ec7 0x8aa003c799000d 0x1e6439e422b8f32 0x1c063c087008e7b) (w 0x1d4a385c7810e15 0x1e043b447538f02 0x1de63c087788ed3 0x1b823bfc7810efd))) (q (q (w 0x1e043ad46e18f02 0x1d363a7874c8eb7 0x1c0a38bc74f0e2d 0x1d3c39047038e9e) (w 0x1d0e3a787428e43 0x1ce2386c74f0e19 0x27ec17a47398e9e 0x1e061f788b88e9f)) (q (w 0x2a423c2c65b0599 0x18c41f947878352 0x169a3c6c8b70f13 0x15641f947998352) (w 0x11cc308878d0f3f 0x1e3628f848f117e 0x1e8618f83210fed 0x1e8e15882af13b5)))))) (q (q (q (q (q (w 0x1e9616782cb034e 0x191a3d3c1f10ba5 0x1e7a3d4c60d08ae 0x24ac178479f8aa6) (w 0x27ee18f83769173 0x2412548c0d5001d 0x168c2d2823b07fe 0x2d261d88830968f)) (q (w 0x2d2e2fa862b0c91 0x25fc366827506c1 0xecc36d4b4d8d12 0x2d3e25084a508d6) (w 0x2d4615c81bb05ad 0x20225a9c5e71109 0x179c4204b558bce 0x2d66228858096af))) (q (q (w 0x14b43574b5b8ab2 0x2d7e1ad838296bb 0xdfc149829d15cd 0xe1c2494ae7870a) (w 0x9a413980a096c3 0x2d9601382d296c7 0x8cc560cac10576 0xe141bf8aa104d2)) (q (w 0x2d0c0b44aa195ee 0x11944c14b6785b6 0x252c1654b6988ce 0x1aac124891696d7) (w 0x12dc33a49178d5e 0x7540ed89da96db 0x2dc634486cc96df 0xb54013824d0395)))) (q (q (q (w 0x1abc355866505a6 0xaec56082d496e7 0xa7414982329583 0x2dde07586da96eb) (w 0x24fa5bcc33706f5 0x1acc32f493f8a7e 0x2be05781428d67 0x2c5a0a1c663095d)) (q (w 0x1c37a4b7b83b2 0x2dfe01b8b7d81fe 0xb925c0c0eb0235 0x2e160758b83856a) (w 0x15ba5c3c4eb0901 0x2e2e2758b898a7e 0xd3a5c6c4e91271 0x20421a5c34b0452))) (q (q (w 0xb921a7c7ff06b2 0x166432f4b8f8cba 0x2e4634686aa8b33 0xcd43a0c22b0e81) (w 0x2e262778b88866b 0xe92048c40d0121 0x2e562058b938056 0x123a5cbc1d90b8d)) (q (w 0x145c1f94b9981b6 0x2e7632b82e29737 0x2e7e034838f07c5 0x1f825d0c1d705cd) (w 0x6343d74ba382e2 0x2dde0778b76974b 0xcc25d3c4f90ae5 0x1d22198c6df0e7e))))) (q (q (q (q (w 0xd361a68ba98456 0x941d24bab85f6 0x36c0b48493081a 0x2ebe34086a0975b) (w 0x1b8438a4bb18636 0x2ade0868ab69767 0x2ed612b82590d75 0x2ede12b82590d7d)) (q (w 0x23a25dcc8e91021 0x2ef64518bbb8c26 0x2efe35d861f0c99 0x23a430988a316e1) (w 0x2f0e39d87669783 0x29ca5e2c6131145 0x2f1e11d8a738e52 0x95c12a8b9d1769))) (q (q (w 0x2f2636f872e973b 0xd0c1714bcb8516 0x2f3e11d8608979b 0x1d525e6c2b31799) (w 0x18ac4bf4bd18dca 0x29a6534812097a7 0xdf25e0cbc11091 0x196c2e34bd586b2)) (q (w 0x2f6639c83ea97af 0xba25edc34f06f5 0xb8a5eec25704aa 0x18c0904bdf84ae) (w 0x2f8e11c86a297c3 0x2f9630183951325 0x1a725f3c315175d 0x2fa630183f71432)))) (q (q (q (w 0x171a2cdc59b0cbd 0x95458b4beb8072 0x1740904bed84b2 0x2fc62c785a297df) (w 0x120c243839516d1 0x107c21285c297e7 0x2fae01b8bea97eb 0xb8a399c6db0e65)) (q (w 0x18ac3274bf7866e 0x2fee2c785a097f3 0xfca5fec4430ebd 0x2f04270840f0aba) (w 0x20e442488d111d2 0x10841f04bc1908e 0xb6433286aa97ff 0x300e39687929803))) (q (q (w 0x110c4824bcf979e 0xcec34286bc980b 0x302620085a0980f 0x2042605c62b0d9d) (w 0x163c5f54c0d91a2 0x30462388492981f 0xf82609c17d14cd 0x107435c4c1580d2)) (q (w 0xdca60bc5450ae2 0x1a5c2cd4c198676 0x306e015800e8b37 0xf8a60ec69b0b4d) (w 0x14c5204c1f889a 0x308e05984829843 0x1b425f1c23b17c5 0x8141734c258c56)))))))) (q (q (q (q (q (q (q (w 0x30a60e7820e984f 0x15c2615c53b1139 0xa541194c2d8886 0x11c406d8492985f) (w 0x30ce0be88009863 0x169a61ac3370d79 0xfec4c94c378342 0x151435e499387ee)) (q (w 0x30ee34286ba9873 0x200c61ec52d0fc1 0x3106318897e987f 0x228214bc2970465) (w 0x181a621c3f707f6 0x90c622c75b0f22 0x31261fd8c44988f 0x2412625c79d0c4d))) (q (q (w 0xc5460c4c4d87f6 0x9f4141872a9833 0x31461a08374989f 0x314e31781f50ba1) (w 0xd645ea829f1671 0x315e1ab837c98ab 0xd4262cc35106e5 0x13442564c5b8e92)) (q (w 0x317e19e837498bb 0x12b2630c6610da1 0x24ac3664c63956e 0x12ca632c6891776) (w 0xc8c3954c6788e2 0x31ae19d834118d3 0x1202636cc071209 0x1a343564c6f88ca)))) (q (q (q (w 0x31ce3708c4e98e3 0x2ce24bdc97b05c9 0x228c5934c759146 0xf7a593c29f052a) (w 0x163c2d24c778726 0x31ee06d895898f3 0xb9263ec1d90419 0x11842404c7f8566)) (q (w 0x320e30f86b89903 0x12c2642c10f0965 0x32260748c878752 0xe92645c62d07e5) (w 0x323624784910812 0x1aa2647c00b0196 0xcfc44e4c918d1a 0x27fc51481ca9927))) (q (q (w 0x325e30986a8992b 0x12c0874c998466 0x83a64dc4ad0956 0x2aa464a4c9d83a6) (w 0x13a42b74c9f912e 0x123c4a784909943 0x151429f875a929f 0x317e13e8c5e9947)) (q (w 0x32962a2853f0ebd 0x2e1a653c61f0d7d 0xacc1714b8788ca 0x13dc22385729953) (w 0x32b632b896a9957 0x1b42657c68b07e5 0x13e42b74cb1886e 0x112e22585729967))))) (q (q (q (q (w 0x30ba65ac5010add 0x11343db4c2f853e 0x32e61d484b2996f 0x199c2e94cbb81d2) (w 0x13e44234cbd8966 0x204454e87ae997f 0x330e15483849983 0x30cc0bd816b0f5e)) (q (w 0x2d0c0af4cc594ce 0xcfc4bd4cc785b2 0x2d965b282d492f7 0x1ae2664c1d90415) (w 0x18c44dd4ccb8cfa 0x333604581689377 0x333e30885291185 0x27fa668c0db05a9))) (q (q (w 0x1a2464a86a9049a 0x335633582d899a7 0x122c16c4cd79686 0x190e3218b2699b3) (w 0x307a5eccbd90511 0x107c2b84c1f80ca 0x47a66dc44307b6 0x2fb41ba4cdd87a2)) (q (w 0xe2c30185a099bf 0x338e20583a499c3 0x15c2672c3a907b9 0x1d4c3c84ce797ea) (w 0x180c1ca88a099d3 0xcf40ee82e2872b 0x33ae0ef82e69143 0x1cac39386e116ee)))) (q (q (q (w 0x107420c85c299db 0x18a2673cce719df 0x18ac3254cf18f2a 0xa16142837699e7) (w 0x12aa67ac6010d45 0x187c2e24cf78ab6 0x1a8433d86530da2 0x173c2e585d099f3)) (q (w 0x33ee190869e8b97 0xfca67ec437078d 0xf1267fc51d0a22 0x12a602584350952) (w 0x19d2680c0bb02a5 0xfbc2994d03897e 0x1e2c30345338a72 0x15c2682c6df0a73))) (q (q (w 0x34260bd8d07889a 0x28d2685c0f703c5 0xcfc1b94d0d82ee 0x2ae655c88a29a1f) (w 0x127a688c5750d55 0x131c33a4d138a76 0x345e28f84949a2b 0x1a2c68cc60b0d4d)) (q (w 0x34761ac837e9a37 0xf1a68fc62b164d 0x12b425785550086 0x348e22b83f29a43) (w 0x12b2692c6010b41 0x18fc4744d278212 0x325a31fca4306fa 0x184c3574d298cf6)))))) (q (q (q (q (q (w 0x34b6039813e9a57 0x25060848941095d 0x12b4697c435078d 0x34ce23c84af1a63) (w 0xdfa69ac5f70cf1 0x34e655e8d379146 0x4fa69dc5e11041 0x224a69ec139007e)) (q (w 0xbd40e78ac99592 0x34fe457833701d2 0x35061d885e1113a 0x350e30781c30b5d) (w 0x4d26a2c5930b5d 0x2c426a3c0cd00e6 0x11c42574b1184ea 0xae459588969a93))) (q (q (w 0x18fe5de863e9657 0x29ca6a5c04903f9 0x3c43724d4d8482 0xfac5a78d4f81da) (w 0x108c2154b4f8ebe 0x6345ba83848847 0x2dd6389875e8857 0x9cc0e58aef0149)) (q (w 0x1b3458889c09aa3 0x1692588c92b0d9e 0x12d44884d53871e 0x355e13381fc9aab) (w 0x2b9a6acc51f0d5d 0x4346a44ae78332 0x13b429e856e9ab7 0xc945f183769abb)))) (q (q (q (w 0x135426d84829abf 0x358e2c9866c9ac3 0x35962468029091d 0x306a6b3c1970b09) (w 0x35a616d82d5057a 0x46a6b5c1710235 0x130c4694d6d82fa 0x35c622e85869adf)) (q (w 0xfca6b9c1bd05b5 0x15643674d7588a2 0x23a26bcc6311aef 0x6c09b4d7b8c32) (w 0x12ba6bec0cd02d2 0x15826bfc4ad086a 0x360625684af086a 0x360e24784090921))) (q (q (w 0xdd26c2c3bd1155 0x187c2e14d87850e 0xc3418486cc9b13 0x362e0c88586861b) (w 0x12b26c6c51d0929 0x12c26c7c4ab0096 0x12ec3384d91877e 0x365602484ae9b27)) (q (w 0xe926cbc4570b15 0x47a6ccc60b0c22 0x7644be4d9b80ca 0x36762a18c9292fb) (w 0x246a6cfc2ad1191 0x246e23884b901a2 0x15ba6d0c32d0595 0x1aaa6d1c4e902d6))))) (q (q (q (q (w 0x198c6c74da58cc6 0x2c1658286ae9b4f 0x160a6d4c16f06e5 0xab46d04dab88ae) (w 0x36be15286509b5b 0x30c15e8479017d 0x155c2c04db18206 0x36d623a848e9b67)) (q (w 0x3642648c60b1921 0x36de2aa8d91820e 0x250a6dcc5930b61 0x14409b49438aa2) (w 0xdc26dec0e91b77 0x1a3c2734dbf867e 0x10c43674dc18aa6 0x11cc6e04dc3885e))) (q (q (w 0x371e33186a69b8b 0xb9233cc5fd0cf1 0x11dc6c74dc9867e 0x373604580aa9b97) (w 0x2140af4dcf88b6 0x374e0d085b49ba3 0x17fa6eac6350c91 0x5dc1b94dd78402)) (q (w 0x376e318864e9bb3 0x24426eec3c70955 0x12b2488c0d70972 0x62c09c4ddf88ee) (w 0x378e30785b49bc3 0xbd26f2c25f0c51 0x131433a4de7986a 0x37ae1ac82f49bd3)))) (q (q (q (w 0x230a6f6c51f0919 0x7c41794def8a3e 0x37ce06b82d69be3 0x250602080431281) (w 0x1ab26fac3ef0ac1 0x100c3254df789d2 0x6f406182d69bf3 0x31062ac8c409bf7)) (q (w 0x261a6fec71d03cd 0xc841b94dff837a 0xfb422889ba9c03 0x380e45e82e69377) (w 0x3816292808b02c1 0x19de2fb84bf0ced 0x381e0de82bb05a5 0x88247bc28d11ed))) (q (q (w 0x128a704c1ed0522 0x13541f54e0b88c6 0x18ac2ea4e0d8802 0xd0c1a289049c1f) (w 0x19c626086709c23 0x170c2e3825f03c1 0x38562c987a69c27 0x1f1a70bc17f0f5d)) (q (w 0x31c41194e1982fa 0x386e27c8a1e98e3 0x250e28984771285 0xb9270ec92b1485) (w 0x86270fc0f3117a 0xb2a00dc0230036 0x11dc67b40238f46 0x33de33e895e8f47))))))) (q (q (q (q (q (q (w 0x1b62710c32b0d41 0xb3c15682b10032 0x12f42584e238596 0x17c470a4e258212) (w 0x3dc5d081b09c2b 0x1cac39386e10e26 0x38a612086a29c4f 0x128a715c32b0592)) (q (w 0x38b607b82e70076 0x2bd2717c75b0d0d 0x13a44b34e3188c6 0x38d606b82d49c67) (w 0x389271bc10d1211 0xc9c1b94e398aae 0x6ec00e821e9c77 0x2b360fa8acc9c7b))) (q (q (w 0x128271fc6010b45 0x250409e48e591ca 0x390e30888e89c83 0x290a722c51f1221) (w 0xffc1ed4e478c56 0x187c29d86ce9c93 0x17f62fe86729c97 0x1b44726c6630965)) (q (w 0x19f42a186b89c9f 0x394e27c88c49ca3 0x12ca72ac6070d3d 0x5b40904e5781d2) (w 0x396e1e4856c9cb3 0x18a272ec16b147d 0x10dc1e24e5f92ee 0x17d41104e618ba2)))) (q (q (q (w 0x39843d34e63854a 0x39960c683809cc3 0x150c4e2c3b11389 0x147c6d28b2c9ccf) (w 0x10bc2c54da58986 0x39ae341865e9cd3 0x26b2736c3f90a1d 0x19544c449ad8a86)) (q (w 0x15c2737cc170832 0x10c431d4e718882 0xe8a739c6490ca2 0x18ac70e4e758056) (w 0x115c3284e778c26 0x148c5824e798c22 0x65422e8588960b 0x11c425a8b2c9cf7))) (q (q (w 0x39fe31583c69cfb 0x2c5a58ec5db1639 0x176c6074e818bb6 0x38262fa8e089d07) (w 0x1e02702c18f1c09 0x176c5f847818a2e 0xe5628183949d0b 0x2e7a699c00d1a65)) (q (w 0x11446914b9f8bd6 0x3a260c48d1c9d0f 0x39a745c1791b0d 0x37ea071c0e30016) (w 0x177c5bd40e7857a 0x323e23a8c8e96f7 0x264a5f2c50317c9 0xfe45f4499387f2))))) (q (q (q (q (w 0x310e2818c4297d3 0x37ee2f185e910fd 0x27fa746c1a911fd 0x13dc1f54e8f836a) (w 0x163c4c74e9189d6 0x3a4e2938902931f 0x36c74acae10d55 0x17b469d4e978a5a)) (q (w 0x260603489809a77 0x1e6274cc5db131d 0x179c3ccc9cf171a 0x3a6e1a28d04971b) (w 0x83274ec1af0599 0xb9a74fc1db00a6 0x3cc44f4ea183b2 0x3a9623189ce9d47))) (q (q (w 0x2e6a753c40b0d5d 0x187c4d24b9b8a52 0x3aa6034811c934b 0x102473a4eab81e6) (w 0x11ac07684a29d5b 0x13342c24eaf8762 0x3ace39982889d63 0x3ad617d82fd05c5)) (q (w 0x95c50aca150b89 0x16a41d24eb784b2 0x1c40074eb98056 0x3af61d885c29d77) (w 0x11845b04ebf8b1e 0x472760c49f07b6 0x148c1f94ec381e6 0x39ea763c5131d8b)))) (q (q (q (w 0x120a764c557097a 0x3b42504ecb8cb2 0x1cec3be854c9d9b 0x3b4623b84b29d9f) (w 0x3b4e07a82b505cd 0x3b5628189f90901 0xeac4ce841b07c1 0x3b6611b81b29daf)) (q (w 0x34b276dc70f0365 0x30c09c4d2d81a6 0x3cc7014edd8206 0x130c0cb813e9dbf) (w 0x226606b88989dc3 0x140422681750ae5 0x14d629a84929dc7 0x2042772c2a50431))) (q (q (w 0x3ba64028ee78a86 0x15bc775c5010fc1 0xfc41d285349ddb 0x3c02783c307da) (w 0x13a4774856e8787 0x9cc70483c30d56 0x62409481331146 0x23ec1be89df02d6)) (q (w 0xaec0da82a50466 0xb6c332866b057a 0x226406b8d7305aa 0xb6a094c8070972) (w 0x19ac64643c381ae 0x226406b82d50a6b 0x4a61e181bd0252 0xf0e3d781750fc1)))))) (q (q (q (q (q (w 0x16942d082410c11 0x39a42c248998cb2 0x3bbe2ab84b29cd3 0x3bc622b85250b0d) (w 0x1d82779c4b51bd9 0xc94350476189b6 0x3bde0bc82849deb 0xb94171803701f5)) (q (w 0x12402684b09df3 0xfc02184b09df7 0x1a0c2a386b89dfb 0x3c0645d86ba9dff) (w 0x3c0e2a385491209 0xb2a782c5e707b5 0x114c1f94f07855e 0x18643534f0988b2))) (q (q (w 0x15c41fc856e9e17 0x1f6c25c886e9e1b 0x12dc26287d29e1f 0x246c3f944b79e1e) (w 0x3c4639e87769e1f 0x171a789c4e10ac1 0x22cc1794f15876a 0x7c42f885d09e2f)) (q (w 0x7a41794f198b26 0x3c6e3568c710cca 0x7825d9cbb30361 0x38ba0f0c7270e3a) (w 0x2fce32f8bf309b2 0x4f2717c5430d7d 0x354a78ec00f00e2 0xce46274f1f8b1e)))) (q (q (q (w 0x32d2790c37306ee 0x2bbc5024cb582ee 0x76458f4a0585a6 0xb9c32d85c49e47) (w 0x11e408584ac9e4b 0x3a9e2048ea69e4f 0x1aa4357868b0a61 0x3cae0d482cc9e53)) (q (w 0x3cb6110801f0435 0x162a797c6650d4d 0x1752798c197097a 0x3bf409b4f33940e) (w 0x42453f4f35820e 0x1ca43b8850a9e6f 0x39fe2168e7e8a17 0x127a79cc38f0909))) (q (q (w 0x8a79dc5490756 0xb3c0788013046e 0x316a79ec11b0242 0x6b41644c5b8456) (w 0x150429e875e9e7f 0x3d0e12c86269e83 0xbd445c81e91331 0x3d1e2838a5a9e8b)) (q (w 0x1b427a4c0d3161d 0xe244c14f4b9256 0xab407982e49e9b 0x3d460d486dc9e9f) (w 0x17427a9c0430789 0x6a41084f558bde 0x174402685ce9eaf 0x3d6e08482f29eb3))))) (q (q (q (q (w 0x26327aec5bd05c5 0x7641074f5f83b2 0xbbc6a582f09ec3 0x3d8e35b82e89a97) (w 0x4fa770c0d51dc1 0xea42ea4f6581aa 0xbdc1d48a3a9ecf 0xe8a7b4c5d71477)) (q (w 0x197451c4f6b8052 0x7242d64f6d85ce 0x11ac32f41c98b5e 0x3dc63b1865e9edf) (w 0x2b3a7b9c0f50941 0x31409d4acf8092 0x42409e4f758206 0x150c079897a9eef))) (q (q (w 0x3dee15c8e349ef3 0x260a7bec6d90945 0x14842c34f7f8836 0x3e0e51882e29f03) (w 0x3e160798b8f1471 0x3592779c4711de5 0x1c8a7c3c51f08e2 0xbba7c4c71b047a)) (q (w 0x12741744f8b8572 0x8f412185a29f1b 0xc4418e872c9f1f 0x3e4e45288929f23) (w 0x3e5615782b116dd 0xdd27cbc4f913ad 0x2f5c4b54f9982fa 0xc944824f9b83b2)))) (q (q (q (w 0x3e7e1c7898e9f3b 0xad447ac6d711e9 0xcdc07482f69f43 0x2b261d88ac89f47) (w 0x2b8e1dc80f715c5 0x1a727d2c7130e4d 0xb8a7d3c67f09e2 0xbd25ebc1d917ae)) (q (w 0x14ec7c14fa98212 0x3eb60ec82e89f57 0x3e0a7d7c0690421 0x76419f8f9b1f1a) (w 0x36560268d949f1b 0x1a7a7d8c04d078d 0x1b8438f4fb38cfa 0x2b1a7dbce131f6b))) (q (q (w 0x150c2b64fb989da 0x3ef632e88929f77 0x4f27dfc0d10271 0x6a41644fc180da) (w 0x3f1623084829f87 0x27727e3c047078d 0x150c6a04fc989f2 0x3f2e372846e9a83)) (q (w 0x2f2a7e6c2af0591 0x188435c4bcd979a 0xe3c5b54fcf8a8a 0x3f4e2788c6e9fa3) (w 0x151c24f4fd5871e 0x2df27ebc3b108d2 0xa0c1084fd98562 0x2f0c22741a5834a))))))))) (q (q (q (q (q (q (q (q (w 0x6ac1cb85a49787 0x76c1dc8b1c9fb7 0xe2c60485729fbb 0x1543994c09888e) (w 0x30ea399c28900be 0x97c3964fdf8676 0x3f8e18c8f069fc3 0x83a7f2c06907c5)) (q (w 0x75c36d4fe784b6 0x135434e4fe98e4e 0xc6434f4feb8cfe 0x12c1e24fed8d02) (w 0x38060be8e009fdf 0xf6a51bc501146d 0xcc7b64ff18716 0x5127f9c0f3006a))) (q (q (w 0x1c8c38d4305860a 0xcec3954ff583c6 0x3a0c7054ff78682 0x3fee2318ed49ff3) (w 0xba27fec42107d5 0xa1c4fd4fff839e 0x400e32985c4a003 0x2b22802c06707c1)) (q (w 0x14f4482500783b2 0x112e27e844aa013 0x1b6a805c53d07d5 0x80c4c6500d81ee) (w 0x77c571500f86e2 0x96c13185c495c7 0x404e06a813aa023 0x73278ac1db1e29)))) (q (q (q (w 0xe4424350158bf2 0x3efe0c48fbea02f 0x12ca471c38f11c5 0x5fc6c350198cd6) (w 0x232432e89a29b0f 0x14c078811ca037 0x31ae6358376a03b 0x128a80fc0190421)) (q (w 0x40866a786e50772 0x408e1f58547180d 0x1432812c4d90cbd 0x108466550279e22) (w 0x40ae2a4849f2053 0x14327fcc3b91ff1 0x127c6a78d610ef6 0x120c24283fd0946))) (q (q (w 0xfa4286502d88c6 0x40c62318f38a05f 0x1a82819c41f0e51 0x1a7a81ac4f10cfe) (w 0x2edc7f350378c0a 0x84412a81e69fcf 0x14941f95039841a 0x213a81ec5152077)) (q (w 0x38281fc7b51ae2 0x41064ac89ff004e 0x143481690330ee1 0x120c24283fd1ac2) (w 0x353c748502d88c6 0x120c2b385410236 0x14c08e503388c6 0x41166a786e52087))))) (q (q (q (q (w 0x1432823c03b0419 0x89c15b50498ee2 0x136481c865f0366 0xeac5a7871b0e2a) (w 0x1b5c370876500d2 0x3c407680f31a9e 0x21f2825c3fd093e 0x1f8446888851d26)) (q (w 0xec41c8904aa09b 0x39563408e54a09f 0x13c439489050f16 0x414e340869ea0a3) (w 0xb14241904f0909 0x413e44f8463093e 0x6cc107822503cd 0x201a82ad0391db2))) (q (q (w 0x41363f0904d0a4e 0x412a827d031209d 0xfaa825c49f0762 0x12746a78c150836) (w 0x41342a48728a0af 0x159c34a850d0ee2 0x1ca48289048a0b3 0x1b7c0578306a093)) (q (w 0x1a7c303878b0df6 0x170c407865b0ca6 0xa0c1b69049084a 0x127482c880106de) (w 0x40fa82cc2550ace 0x14ec82c816f02da 0x64108820d09d2 0x2fbc2b3816b002a)))) (q (q (q (w 0x12146b083fd20ae 0x413c23184832062 0x5bc826880ea07f 0xa0c303872320a6) (w 0x1cec2a4880106de 0x40fc81c871b0f06 0x9545f7856701e6 0x5400c8211041a)) (q (w 0x407424183fd20ae 0x1214818904f1ac2 0x5ac13d838508c6 0x5400c8bef0422) (w 0xff48278d6120ae 0x3aa42318483090a 0x395618a8e54a07f 0x1aea826c191100d))) (q (q (w 0x1a1c32f504f867e 0x1c6c38a90548d0f 0xfaa82cc6d70dc2 0x3b64107505b8a8e) (w 0xf3408e4ed9841a 0x54090505d8946 0x121424190330ace 0x40fc3fd503388c6)) (q (w 0x118c82e8484a07f 0x41863058b3ea0bf 0x313c500825b06e1 0xabc163872b1002) (w 0x1dec28684d90cbe 0x1b843b58155208a 0x1c6c1d890390346 0x3c407683cd0dae)))))) (q (q (q (q (q (w 0x412c07983fd093e 0x118c44f84850906 0x41142788b4ea08b 0xff424f90310756) (w 0x41162318483090a 0x31ae6278c6b06e9 0x418e0d4831f059d 0xeac832c4f3169d)) (q (w 0x41143f08463093e 0x118c241848507fa 0x1d063a08332a08b 0xb3c3fe50678472) (w 0x56c167506986de 0x8448348800a0d7 0x411400a801917de 0x411681f8463090a))) (q (q (w 0x6a416782430c11 0x1e4c3fe90698f0e 0x12141fe889f1a9e 0x272836c4630906) (w 0x1cac13f820f04ba 0x61426c865f055e 0x68c832850d0106 0xf241d5876b2072)) (q (w 0x412c1e681210762 0x1b841b380f320da 0x1c6c3838d4f0ef6 0x3b436986eb0dae) (w 0xff444f80f1093e 0x20e2318483090a 0x20c27883ab169d 0x127c241848507fa)))) (q (q (q (w 0x56c833408388c6 0x1ff416682cf055e 0x1084482425d86ce 0xcac5ed86eb9996) (w 0x1ff416682cf055e 0x9ec12a825d09e2 0xff400c820d0422 0x2fbc241848502d6)) (q (w 0x3cc822808300ba 0x40fc231889f093e 0x358482b905c8107 0x118c241848507fa) (w 0x1b8415b425d8106 0x19f47fd83ea856f 0x1ff25edc5470a92 0x170c81c5045a07e))) (q (q (w 0x241439184250e36 0x412e106821104aa 0xb3c32d82af0472 0x12741089045059a) (w 0x3b0c08e83fd0032 0x17424184851ac2 0x118c041825d0002 0x353c1d583ea8107)) (q (w 0x8e412a874084bb 0xb3c1068211055e 0x5f412e8019059a 0x13dc27c83cd0242) (w 0x268c241848509d6 0x118c44f849f0ffa 0x20e81f80832066 0x40fe18e81ad059d))))) (q (q (q (q (w 0x1af435f84d91ff9 0x1baa7fec6e11fee 0x1bae665889d04c6 0x40da822c0830ff5) (w 0x41143e35037864a 0x1c3c38e9054a0af 0x256282ec7290ebe 0xb7c76c5065819e)) (q (w 0x1c8482a50678cbe 0x16462c887650e1e 0x4172653cca70ba9 0x2c42c8865f09b2) (w 0x13648335059a0b2 0x1b841f587650e2a 0xec482c80f50dca 0xff423183ab079a))) (q (q (w 0x235441750598072 0x3e282ec835106e 0x41b638f90678dc6 0x127c44f839120b1) (w 0xc54824505988c6 0x414a824c4f1120a 0x3954391506f862a 0x40e438d87838f06)) (q (w 0x9541419049076e 0x5400c8211041a 0xeac4c14e5587fa 0x416424249838722) (w 0x412681884630906 0x3ff282cc2b905e5 0x13a43554ffd8dca 0xedc0ea8904a0e3)))) (q (q (q (w 0x37f66fe8726a0e7 0x41d63fc90651091 0x407a83bc3010cbd 0x18fc3ef501f802a) (w 0xd6417850798fba 0x41f60fc85d2a0f7 0x30da83fcaab05e1 0x30063578c010c02)) (q (w 0x1eba61bd067189d 0x41d43ef5067832a 0x420638d9038a0eb 0x127c841c0390db1) (w 0x1a0c31386c0a10b 0x118c84246c187d2 0x65c1c25085913e 0x68c18e82cea10f))) (q (q (w 0x8441b48a30a113 0x5400c82cd059e 0x121484483fd1ffa 0x68c11c82ce9ffb) (w 0x423634183eaa117 0x423e35f86bd0842 0x2142848c23b0421 0x1cb484750939206)) (q (w 0x409a84ac27d06d2 0x1af435f86830842 0xec40f3820ea12f 0xd04393871d079a) (w 0x301c4649095212e 0x6a40d1909303cf 0x421415882cd0596 0x1a5444f849f0072))))))) (q (q (q (q (q (q (w 0x120c24283fd09d2 0xd0c360509588c6 0xec445889830452 0x1b940d481a30f3a) (w 0xe415680f511fe 0x12141fe889f093e 0x4254360c4630906 0xe5c7fe9092a12b)) (q (w 0x121427490950006 0x118c24f80390906 0x424e8229049113e 0x1b0647f81a70d81) (w 0x240c84ac9ab1081 0xb340d49099832e 0x120c27490850562 0xe5c84c509b88c6))) (q (q (w 0x120c27484852136 0x40e284cc6c108c6 0x1c6c84dc3cd0762 0xe3c5c6509d8dae) (w 0xab40d188b0971b 0x411484c90569163 0x22c2849d0492126 0x424c40348b18352)) (q (w 0xe40f38856a127 0x12141fe889f093e 0x79e16584630906 0x426627883190dd5) (w 0x421415882cb03ce 0xff424f81a70346 0x79e2318483090a 0x215c278832b0dd5)))) (q (q (q (w 0xb3c15882af1ffa 0x127c01c81e7059a 0x120c24283fd113e 0x426440741e788c6) (w 0xff424f82b10596 0x1bae2318483090a 0x41cc66584f30665 0x1c7439f90390b82)) (q (w 0x95484587270dbe 0xb3c1068211055e 0xe40d38015059a 0x12141fe889f093e) (w 0x1baa84cc4630906 0x421415882cd0346 0x1b040f383672132 0x79e82290932092))) (q (q (w 0x1c9c839871d2071 0xbec35e46eb841a 0x97c35f50738d0a 0x2edc199820f1fee) (w 0x1d6c4828743079a 0x13e427b84eb1d22 0xac416583ab20e6 0x127c0d381a3210a)) (q (w 0x118c24184851346 0x3ff484c9084a127 0x120c84982cd0562 0x227c231849f0072) (w 0x79c82290490d82 0x212446a89f683cf 0x21fc73b88c28d83 0xe1c3609061110a))))) (q (q (q (q (w 0x17bc3158b308d83 0xe40d386d89cef 0x5461b82109ffb 0x3ff416682af2106) (w 0x41ec42b4c378072 0xaac3608891108e 0x1dac26c84f10cbe 0x6a437083b11306)) (q (w 0x13a423181a1034e 0x427424246c187fa 0x227c231849f0072 0x13cc27883329ffb) (w 0x95436f86eb0e7e 0x5410682112116 0xb3416782af1ffa 0xff40748c370d82))) (q (q (w 0x127c01c8483090a 0x1ca2360c89f08c6 0xff428687710756 0x30de3ad876a8e53) (w 0x197c7fec3ab0762 0x41861fe87290d32 0x41842788c0d101d 0x1a1a841c4e908c6)) (q (w 0x1a1e1d58ffd0eb6 0x420c55184f3062e 0xac416682cb0352 0x120c24283fd0d82) (w 0x41148248463093e 0x13c43af46c183ce 0x149c3f850838a06 0xc647e6508590ea)))) (q (q (q (w 0x40be1f2902e9f9b 0xff44c1876b2049 0x23fc24184850352 0x422e1d88463055a) (w 0x136626c83010edd 0x424e40785270fc1 0x422a84cc1a711fd 0x3d407b90990dc2)) (q (w 0x427e1ff86a2a13b 0x4122850c6570d39 0x1b0444f849f213a 0x396c24046c188c6) (w 0x1a1c83b82caa13b 0x118c7fe89830562 0x13ac27b84850d0f 0x127c01c909d08c6))) (q (q (w 0x4272851c463113e 0x118c24f90a309f2 0x425684a8850a13b 0x412436081e72139) (w 0x120472d849e83cf 0x1e4c8344e5b88c6 0x13e41cb82b10dca 0x120c24282cd09ee)) (q (w 0x127c44f80390352 0x79e0f386c108c6 0x4122360c2db0ff9 0x235440441e783ce) (w 0x41a61578c4ea093 0x203a343c3b30d0d 0x118c24184e92092 0x428e4818884a13b)))))) (q (q (q (q (q (w 0x120c274909d1122 0xecc4c1509d88c6 0xd482350a58712 0x118c1c78798a08f) (w 0x2f4e5e9880a8f33 0x203a853c0310419 0xdc85347998f32 0x4272823d0470946)) (q (w 0x41a41b850a78f32 0x1ddc286831f1192 0xff43ad873d1fee 0x152424184852112) (w 0x429c0f385430a8e 0x65c428477788c6 0x240c3eb909510ea 0x150c24184e9101e))) (q (q (w 0x1ddc3cc8463213a 0x2dc23bbd04503ce 0x2dbc2e2479986b2 0x68c19482cea0d3) (w 0x429e15886e4a13b 0x1e1c16683971c1a 0x38360d48483090a 0xe5c158841f1ef9)) (q (w 0x118c24282cd1c1a 0x3d43694e0d8352 0x143439487710946 0x3d405a50a987fa) (w 0x10942e4876aa157 0x422c1f581d10cbe 0x1b944588e270eda 0x56485580070dc2)))) (q (q (q (w 0x35847169099062e 0x12141fe82ad0596 0x23fc0d184630906 0x422e07a84a28edb) (w 0x150c7a086db0d0e 0x35841fe876d2152 0x38b484c8483090a 0x1b2a343c463055a)) (q (w 0x1a1c0f3476d8c56 0x1a1e3bb8e8d0eee 0x69c84486d30a71 0x14e616582b1059e) (w 0x241402b8c4f1939 0x9f436f47778eb6 0xdc303820f0f16 0x1ddc20f84a30062))) (q (q (w 0x195c157869f0a72 0x14e619090890596 0x118c15889831ef9 0x153456385c88eef) (w 0x24143b1877d03aa 0xf824c1c75f0e76 0x32763b285c9040a 0xf84104820504c9)) (q (w 0x32743a6872d0696 0x106c21384250a92 0x1a64830865f1306 0xb3416581a30632) (w 0x14e427c8aa30eee 0x12146b084830a06 0x9fc227453988c6 0x1d9c0e983e1041e))))) (q (q (q (q (w 0x1cec48283b300ae 0x3df601883e08eef 0x107c854c41b0946 0x68c1578777215b) (w 0x42a43bb50afa08e 0x42bc165831920c2 0x2a8c29c90470346 0x3584241850309f2)) (q (w 0x412a29cc463090a 0xabc19582550dd6 0xb3c10682110cb6 0x40d38015059a) (w 0x12146b085030a72 0x181a29cc4630906 0x1dde35186eb87fe 0x3d562c9862b1ea9))) (q (q (w 0x4142825c3590d99 0x1532828c50304fa 0x1df482883711fee 0x135427c875b0e76) (w 0x60c62c50518a06 0x1cac115870b0e92 0x181c3b1878e98b3 0x14e2854c65f0d3e)) (q (w 0x14e634381e7208a 0x14e40d490471c19 0x14e60f3904508c6 0x106c21286e51939) (w 0x197c251898301ea 0x68c18c869920c2 0x358416584f90a06 0x2a8c241848511fe)))) (q (q (q (w 0x118c1568e2d2132 0x38360ec85c8993b 0x411e20f841b07b5 0x14e43438c9d03cd) (w 0x415229cc5391d1a 0x2c42518af5079a 0x3ac43ea46878dca 0x41561fe8ece993b)) (q (w 0x34ac68c8b151091 0x203c074880911aa 0x415420f84a30ffa 0x2334357505589d2) (w 0x2c5484d8a80919b 0x34ac68c8b3f0342 0x1ffc27483870c16 0x1c7c27488cd1012))) (q (q (w 0x118c29c83fd0eb6 0x415440781e70a92 0x12140f38d610a72 0x1c5238fc4630906) (w 0xdc25148cd8ea6 0x1c541d980571db2 0x2a0600090ad0eb6 0x1c7a59fc9031081)) (q (w 0x358424183fd1502 0x118c0f38539090a 0x417482490748e3f 0x118c24184e909f6) (w 0x411438f8543101e 0xfca38fc53903ce 0x415628985231882 0x209a82ecc650ffd)))))))) (q (q (q (q (q (q (q (w 0x1e6641b88250f32 0x197a83ac6610b59 0x17bc2d6509b8d6a 0x42be2c9860b215b) (w 0x383482488851116 0x42c6767841f084a 0x426c5c1c0f51705 0xe44372509b856a)) (q (w 0x426e231876b2136 0x1b9400c80150419 0x76484d50b39da6 0x1d6c1f5909ba166) (w 0x42c42a484631502 0xff41c384e91ac2 0x203c2318483090a 0x65c55c837ea163))) (q (q (w 0x7647aa88889573 0xd476c50b5839e 0x1b5c07b81d70946 0x14e43fe47118e22) (w 0x196c5fb86cea16f 0x76470685c70c3e 0x42ee28983f2a173 0x14e4858d0b10e3d)) (q (w 0x164c85650bd83ce 0xfe61fc83daa15b 0x202285fc2b30cbd 0x118c24184e91206) (w 0x430e1599076a183 0x431607b83b30945 0x42fa863cf5510ed 0x31543e650bf8d02)))) (q (q (q (w 0x432e46d87c6a193 0x43360c481970fdd 0x433e86589ab0ffd 0x433409a805107c1) (w 0x33c69c87f8a1a3 0x106c25180e921a2 0x79c6b08ecf083e 0x120c72990cd0a06)) (q (w 0x2a4c400820108c6 0x1f140c88c9ca1a3 0x125c23e90d10faa 0x79c29d80830cde) (w 0x2a4c72988010402 0x4346231848309d2 0x203c8688201216d 0x2a0484d50b7a182))) (q (q (w 0x14e42318bdb0eb6 0x8040f385490a8e 0x1214867909b8a06 0x20040418463118a) (w 0x8040f390b70a86 0x79c85b85432162 0x1bc2858c2010a72 0x1c9a07cc0f90f06)) (q (w 0xc5434c87839ee2 0x60c3858c4e9ee3 0x3dc485483730d02 0xdd285bc2df05c2) (w 0x19c12d90cf8306 0x1c5c38681b30416 0x16447b8876504fa 0x164634c865f064a))))) (q (q (q (q (w 0xf840338207219d 0x8ac385874906a2 0x16442e481d50e56 0x109425186d90162) (w 0x2a04767841f0836 0x31622c8c325062a 0x60a3a4c27d050e 0x1c543858c5980ce)) (q (w 0x3dc6105820f0366 0xddc7b8825b1bf9 0x42a4340874906e2 0x81c0c183768e93) (w 0x1e4c38683e100ce 0x1724329869f0c0e 0x60a103c7490b86 0xd443a5870b200a))) (q (q (w 0x894141837106ee 0x1b640588207044e 0x107c20d84250946 0x14e42c88a811d9e) (w 0x394c0f38d610106 0x118c24185031526 0x3e2103c2012162 0x844251827d0506)) (q (w 0xc00c80151caa 0x12145408a931ca6 0x42c46b084830a06 0x80404181e70a72) (w 0xc944c140f988c6 0x31641084225862a 0x1a7c141824106ee 0x197c7fe822520a2)))) (q (q (q (w 0x1c5c390870d0d0e 0x81c2a4867d17b6 0x20c29c8a8101f2 0x394c0f38d61090a) (w 0x118c24185031526 0x1caa07cc2012162 0xdd41928207867a 0x42fc0c18c4f1e42)) (q (w 0x3b5c383876b00ce 0x2a0454987110dc2 0x3d42128e0d0a72 0x426c767841f0946) (w 0x140c7298d61090a 0x42c40f380830906 0x60e07c84630402 0x9f41418287216d))) (q (q (w 0x6400a8211041a 0x10942518e0d0306 0x121484d8ecf083e 0x140c5498e531ac2) (w 0x42c407c84630906 0x20e100808303ce 0x3e644890b51105 0x3e42428a812165)) (q (w 0x14f446284f71d22 0x1c7c85e85410a86 0x79c23190c10106 0x2cd2041c2010a72) (w 0x166207cc25f04b6 0x40c404141838d2e 0x79e7088ece8107 0x1a8a112c6570d3d)))))) (q (q (q (q (q (w 0x1e6441a43518a0e 0x16462fa8e0e8a73 0x38b22ccc0830ff5 0xa6469b4687855a) (w 0x41343f04697870a 0x17e40dc8de28e23 0x1d264958b388e3f 0x10a23a5caf70ff9)) (q (w 0x23b434b4799977a 0xdfc1a988f6906b 0xaec5a64983870a 0xaec48386d09503) (w 0x2fac70949078cca 0xb6042802c977b 0x1a8a62cc59f0361 0x273c4044de38642))) (q (q (w 0x38b632b82c89bfb 0x107c3ff8a390f8d 0xf342404e559d9e 0x36e62f88db89ee3) (w 0x1caa2dfc5bf03c5 0x1a827fec311063a 0x379458e50059c5a 0x182c2da4de5919e)) (q (w 0x187c36750518bf2 0x24de49b87e0a137 0x42a63f081870f5d 0x42c634a909311a1) (w 0x13a4859c8d1101d 0x42de46290b589f2 0x140c26a84631ca9 0x231272ac80f118a)))) (q (q (q (w 0x42dc72a868920e2 0x41c61fe84849cab 0x135423190bd9d9e 0x3b5a860d0b7118a) (w 0x24dc067813500a2 0x1f8420f8e0b01d2 0x395672a90b72182 0x13a472a85072165)) (q (w 0xc541b94e55918a 0x36e60de8db89daf 0x2d9a860d0b7100d 0x33c0c58b111412) (w 0xae404190570fc6 0x73c2e4880a9623 0x382c07482f31be2 0x1354767841f084a))) (q (q (w 0x2c4415c88c50a06 0x14ec46284e90a0e 0x2c4686090b71caa 0x42ca473c8e71255) (w 0x2c4646284e91622 0x135427c85031d9d 0x28f651e841f118a 0x201a588cb110ff9)) (q (w 0x8ca5b3c8c509f2 0x42aa72ac2910536 0x6436d8b83060a 0x1a1c15682cd090a) (w 0x1f1a182c70308c6 0x210a819c8072066 0x1a248248ff91602 0x347440050b7908e))))) (q (q (q (q (w 0x3fe45e950c191de 0xc445f94ff9a092 0x210c165858f17e7 0xe5c36d8b010562) (w 0x211c34484852092 0xac45f982caa19f 0x12141cb858f0db6 0x14ec23190ce97e7)) (q (w 0x205441a883909d2 0x1d7c1828b670106 0x40cc2a08e9109ee 0x2c4446284d509f6) (w 0x2d9c274853b216e 0x3a4427b875f060a 0x135458884fb0a82 0x2fcc5e94835918a))) (q (q (w 0x430440784632092 0x2c4427b875f16ce 0x13a427d854109aa 0x14ec8198835118a) (w 0x231440784e91ff2 0x20d6403853b16ce 0x1dd25f9c4d52179 0x2fcc817877b060a)) (q (w 0x2002182c46309aa 0x11f475887758322 0x13a429d866f092e 0x3ac63f088c5106a) (w 0xddc3e382571e79 0x327279ec16b06e6 0x6c264ec5630a76 0x167c1208ff98e1e)))) (q (q (q (w 0x195c00c869f0da6 0x3b45b582cb059e 0x3272819c08301e2 0xc8470590331e7a) (w 0x11f4767841f1d62 0x1354274866f092e 0x140c41a85631622 0x8e41994c9d918a)) (q (w 0x1c340c282af013a 0x48416682cf0e86 0x5400c80170ef6 0x121420d8427205e) (w 0x2314231902d17e6 0x5e41a85631622 0x1c6436f81e504c9 0x170c1b7836b063a))) (q (q (w 0x109c2128771055e 0xb343c282cf083e 0x4813850d0242 0x40b41fe80150032) (w 0x32743e38485002e 0x231426a808308c6 0x5e41a85631622 0x1a24400904b0ffd)) (q (w 0xa044fd409d901e 0x57411f80230102 0x1b6c37686fd028e 0x5bc78382cf0032) (w 0x3c4076809d063e 0x1214767841f0946 0x135429d84630f8e 0x141c58888350ac6))))))) (q (q (q (q (q (q (w 0x5e46280170a0a 0x20640a88fb1071 0x7963f18e89102d 0x2040f288fb1001) (w 0x202213c563126e 0x2062b187e7126a 0x14360cb818b0fd1 0x109a376ce1510a5)) (q (w 0x109e41a80170106 0x128c2428f7d1c45 0x118c767841f0836 0x5c08a856309aa) (w 0xc844628503106a 0x2fca00bc4271622 0x42c44074427a08e 0x27200bc835002e))) (q (q (w 0x231400b85070a76 0x10942e18bd2813b 0x14ec4078ecf083e 0x274464865b0ac6) (w 0x141c588883509aa 0x5e46280170a0a 0x3fe204ec6971071 0x388c47f86d30656)) (q (w 0x3d4213838f0722 0x20c767841f0946 0x118c343856309aa 0x2c4400b8a3d0a06) (w 0x197a213c835118a 0x109c18245bf8b7e 0x5c41a8563118a 0x16740d843059622)))) (q (q (q (w 0x1b4c3b7870f0cbe 0x56419490ab0dca 0xb2c2428019062e 0xab4182850711fe) (w 0x118c58880170d0e 0x5e46284d50106 0x384a0acc1bd13fd 0x5c40843058b1e)) (q (w 0x109e0c88982802f 0x227a37ec1bd20a1 0x41e43e7476f81d2 0x20d659288008ee3) (w 0x10a251ecea30f8d 0x10ec2af4b1186b2 0x3d12521cb711486 0x184c4614bd39256))) (q (q (w 0x167426c865e97e7 0xb341658e9d0dca 0x42d472d44d9890a 0x13e44074c9d802e) (w 0x396e4db892a9c27 0x20d63fe80e91069 0x1f8444a899511cd 0x2f4c44b82f303de)) (q (w 0x415c28387ff0572 0x13a4859889f01d2 0x26563fe8017118a 0x2652744c67f09bd) (w 0x24224cac017147a 0x85458149098572 0x17d431585cf1c1e 0x4d41d483b11016))))) (q (q (q (q (w 0x33c3f0421581d2 0x141c49b8599042a 0x246613d8918842b 0x227c2318215093d) (w 0x202210ac7fd118a 0x118c68c8ea39e72 0x85440784e90d12 0x231400b8c9d132a)) (q (w 0x21dc70a8874842b 0x3ac664e8806932b 0x13c432f859d20c1 0x120c242849f0d32) (w 0x3cf647f82cb1546 0xb2c24282b12149 0x3d16190903508c6 0x222279fc31d1e7d))) (q (q (w 0x20225a0cb411c2a 0xec41c7880b1c2a 0x121424f83a920ae 0x28f400b87ff08c6) (w 0xe1c38f4ff9802e 0x23ec2318485157e 0x40b6286808103ca 0x40ce1ac82990705)) (q (w 0x7943b7902d17a5 0x118c55180830102 0x2067fc8eb1002e 0x118c04082ad1e79) (w 0x20610a8c9d002e 0x205c40a81971a39 0x2afc2748f0a83cb 0x1dbc5e98c9d8906)))) (q (q (q (w 0x65c41c88570d12 0x1dbe04181e508c6 0x40cc42b86891939 0x27444f80e917a6) (w 0x20c23181e50ede 0x8f426c8bb2813b 0xb2c24184850032 0x1a1c44f80f511fe)) (q (w 0x118c040809d055a 0x3ac410a80170106 0xa6c32440819ff2 0x388a04ec5f50c56) (w 0x2d0442341e5863e 0x2d0627488d08edf 0x120c1d483b10ede 0x3d142cc8463090a))) (q (q (w 0x2042318017093e 0xc745d9476f842a 0x23fc16584d90032 0x12143b782ad01ea) (w 0x127c01c8f450906 0x118c10a8081113e 0x5e40880170106 0x1e9a040c4fb0ff1)) (q (w 0x8566f886690bea 0x78a26cc2b91be1 0x3b4c5c1876f84b6 0x163c0d08e3e97a7) (w 0x1f5c4ff8e8f1e36 0x56426c87dd0fb2 0x3cec1c88b4f0f9a 0x394c2a1889f01d2)))))) (q (q (q (q (q (w 0x13ac274848507fa 0x166400b84630906 0x5c2a18a3d0ffa 0x327645a87fe947b) (w 0x2bdc0b590cb12b2 0x202478f880a95ef 0x5640d080b709b2 0x413423e89ff2082)) (q (w 0x23ec0b590cb193a 0x20042cc8a3d15ee 0xd142df4a3d8ffa 0x16fe17282e70d6a) (w 0x60c32f85bb0ed5 0x1ae483990530606 0x18042d341838cfa 0x231427d88ec95ef))) (q (q (w 0x166447d8a3d11b6 0x7ac0388218947b 0x28f651e8800993b 0x347610c90150441) (w 0x38fe0f187211895 0xba42e0825f0076 0x152423184a31e02 0x3ac60418017067e)) (q (w 0x3d32785c3910909 0x97c71f4f1b8722 0x1afc7c184210b82 0x127c01c8083067e) (w 0x3c7e00b889f08c6 0x16643ff8dff1d45 0x417c3e34dff88c6 0x3cf678d84849d47)))) (q (q (q (w 0x3fe62a38f4d88c6 0x1f1c07680f11e79 0x15242a384631d46 0x38543eb4ea3802e) (w 0x2a4c3f04f3d8fb2 0x40560ac88089527 0x40544fb86fd108d 0x118c2428387071e)) (q (w 0x16646ff80cf1526 0x3d3237ecea3019f 0x28f400b833f1706 0x152437e8eb101ee) (w 0x1bf600b8a3d0a8e 0x1f62549c2630c4d 0x39aa6ffc7cd09b2 0x353c15b8e6b8eca))) (q (q (w 0x3b41c8838f214a 0x16641d88dff1276 0x127c01c80e9180e 0x28f437e889f08c6) (w 0x1bf478f80cf002e 0x26aa067c7fd147a 0xb2215bc80111b6 0x3d0c1b845998482)) (q (w 0x11442c346fd8d76 0x1a7c12081b0947b 0xf826ffc321059e 0x5740188173089e) (w 0x42940a3823f0946 0xac415781b11e36 0x118c18f88c9059e 0x1d9c2a180cf0106))))) (q (q (q (q (w 0x1c5c39e86ff0e76 0x15242a383fd07d6 0x51e1c78391002e 0x37fc0aec9ab1001) (w 0x33c0418391071e 0x141c49b80170cfa 0xff41f587170a86 0x8fe00b85490a8e)) (q (w 0x15248138147056d 0x8fc2a1854707fa 0x2ed41b84147802e 0x23140a3893a847f) (w 0x6462c41478ffe 0xc8434f82cf0482 0x20043ba89aa856f 0xadc2318aa30fc2))) (q (q (w 0x5c33e8bdb0e2e 0x201c04180cf1276 0x48237fc0170a86 0x353c00a801920d6) (w 0xff41f580cf20be 0x1f1c00b85490a8e 0x151c2a183fd204e 0x51c49d80170a92)) (q (w 0x51e3ff88c50dfe 0x1d1c0c182b7068d 0x420c39d875b0e26 0x98c33e8ffb09e2) (w 0x127c6658421090a 0x118c44e848308c6 0x51c06780170106 0x1fcc21388528307)))) (q (q (q (w 0xac43c142b783e2 0x1a0c71186d9063a 0x118c84b87290682 0xe44603803907fa) (w 0x379a37fc3b1071e 0x158c39482b70d06 0x17e43059074856f 0x312c77f473d9a32)) (q (w 0x1bfc39483411a9e 0xec41c883fd212e 0x13cc12e81e48dff 0x1bfc1c8803907fa) (w 0x118c24f80171e76 0x7960678147113e 0x1bb455f425d8ac6 0x260c5a790ca8ddb))) (q (q (w 0xec437682b709e6 0x158c1fe83911e76 0x118c24f83a901d2 0x51c00b889f04ba) (w 0xb3212ec93b0306 0x1c5c18e82b10362 0x7947488e230db2 0x227c01c80cf0106)) (q (w 0x5c79d838f0722 0x7960a38463093e 0x23b40568add1e39 0x13ec07481150db2) (w 0x13240f286ed132a 0x11f41c8838f0762 0x24ec0c1866f092e 0xe41d4811504ba)))))))))) (q (q (q (q (q (q (w 0x51c44f8463093e 0x13ac5a78f3c8307 0x3cec1d483b1132a 0xe441c78463093e) (w 0x60c12e801707fa 0x23143ff81471276 0x3d140f284848307 0x118c24f9045019e)) (q (w 0x26aa0f2c1470306 0x79440b825d832e 0x20c0c1881520ae 0x6c20f2c4630906) (w 0xb3416582b7847a 0x429474882b10e2e 0x118c79d8391071e 0x127c00b893b09d6))) (q (q (w 0x118c0f2881d028e 0x120c0418183019e 0x3ce43b2414788c6 0xb9439086b50cbe) (w 0x118c24e83b10b7e 0xfe41f54183855a 0x3c2c07a86e51e36 0x1a1c04181830946)) (q (w 0x151c067814708c6 0x39aa041c0170a92 0xe441c78f1b0dca 0x5c79d83b11276) (w 0x26742318687055a 0x51c067889f01ea 0x152478d40178106 0x5c24140838a8e)))) (q (q (q (w 0x6444d5401788c6 0x62c2638138819f 0x60e00b880c828f 0x98c0f2c2430661) (w 0x16fe1fe90268947 0x38235ac4f914dd 0x1bb605b8009020a 0x120a37fcf530441)) (q (w 0x6e4516472989f2 0x1e0e2a1889e8ecf 0xfca4cac62f0ba1 0x33742b9499d8a2a) (w 0x2afe079817d1472 0x162a507c17f141d 0xfec1ed4bdb88ba 0x182c2fc85ae9897))) (q (q (w 0x2bfc516823298b3 0x87c11182671c0e 0x33760b7811a945b 0x121a6f3c4c70cf1) (w 0x14ec4494dff89f2 0x388e03b8eba9c0f 0x28b2735ca0b0b5d 0x1e0a516ce23037a)) (q (w 0x3cc718478381e6 0x16bc0148a0a9c47 0x150c44e4a0b8b62 0x3ac612f86ba9d47) (w 0xe8a75dc18f1ae1 0x17e45164f1d837e 0x164c62c40e781ce 0x3c7e29d8b00945b))))) (q (q (q (q (w 0x103c298c4e10a61 0x35cc57f8a0a9e7b 0x10dc72a86fe9ae7 0x37c410a82bf1166) (w 0xd0411f421583e2 0x1bfe02a811c847f 0xfaa7a2c61f0ba9 0x18dc1e24f4d9a9e)) (q (w 0x409e19f88c0a02b 0x386a816c01916d5 0x2b140075033871e 0x411e24e85c6a08b) (w 0x2412824c26703fd 0x1212826c50309e2 0x96c5d5459d8b3a 0x3d4a829c2e720a3))) (q (q (w 0x409a82bc64f08a2 0x22a43ff505f81e6 0x41ae40090618642 0x40ca841cf97100d) (w 0x141c3e250338642 0x42ae0c48696a12f 0x40c4858ca9b1011 0x42d60ef89daa167)) (q (w 0x6c27a2c3a91e89 0x42de16582cd063a 0x120a7d2cfa50361 0x3fda85ec4850b7e) (w 0x184c11950c18dc2 0x81a867c6af2197 0x265411942078672 0x434e00982cea1a3)))) (q (q (q (w 0xbec86ac23d0e81 0x184c555837ca1af 0x436e35790d9854a 0x202286ec3b11311) (w 0x3e240f15031a062 0x22c60d388b09f13 0xe141bf8269122d 0x13ac852849ea1bf)) (q (w 0x150c07a8483090a 0x227e2a1889f08c6 0x2bca852c44707c5 0x113458450e18cc2) (w 0x163c0d485a29613 0x35ee6bd88a2a1c7 0x2dc2872caa71041 0x439e34486cb0876))) (q (q (w 0x43a6550857b16e5 0xbca875c17b17c1 0x3ce442050ed816e 0xbbc4ef8d4aa1df) (w 0x43c627083f29a97 0x292a879d09d0f49 0x18cc70e50f581e6 0x43e649c8786a1ef)) (q (w 0xe8a878c40f21e1 0x16b42d7802b1d4e 0x43ee2c9860b0bde 0x1922859d0b31019) (w 0x347c3158e47178a 0x19243458c8a978b 0x17a443a50fd95e6 0x17a43fd50ff903a)))))) (q (q (q (q (q (w 0x18e42e851019012 0x20bc2f48812a207 0x28b60de8a2ca20b 0x5a79ecf3d11d1) (w 0x76487a51078bc2 0x44267478aaaa1eb 0x29ba885c03f00f5 0x3cc3ff4a6f89d2)) (q (w 0x23fc15b88a8a21b 0x44466488c2ea21f 0x444e0e18aab06fa 0x43f26b9c1bd1ae5) (w 0x7242d682451d4e 0x214c30585930b5e 0x8042f485e310a2 0x184c04e41c98bb2))) (q (q (w 0x8cc5039102813b 0x172c3178232940f 0x172e30986610d1a 0x19843468c53219d) (w 0x177c87150cf8d56 0x2fc62ef8bf0a1c7 0x1fba87ec33f1ebd 0x73c7a2510382de)) (q (w 0x445e6298232a22b 0x15c26a2c5ef1a89 0x1b847fe4445888a 0x446e3ad8ff6a233) (w 0x4f2029c053023d 0xabc482511d92b6 0x44860c38134a23f 0xb22566c6391599)))) (q (q (q (w 0x13940a951238346 0x449e02b820ea24b 0x242894c06d001d 0x156c7684091804a) (w 0x3cde25c8f369da3 0x3e1a7a4c2b91e91 0x5544774f87896a 0x263e2ef898e91df)) (q (w 0x2f3a7bac4b91ee9 0x178c7b04bcf8476 0x3e7e2f58f9e9ec3 0x2a022e5c5f30b95) (w 0x77475b45f38572 0x2f4e0028bd29503 0x3afa10ac5f50429 0xcb47a34eb78bba))) (q (q (w 0x3d1e27d85729d7f 0x1aa2895c52716e5 0x1a34865512d849a 0x16d2865c6ab0d5e) (w 0x3b1c46a512f8746 0x19409051319882 0xbda89ac1792267 0x198435651378cca)) (q (w 0x85421b8feea273 0x1ab210acf191c2a 0x3fbe274838720ea 0xb3217fc2ff0289) (w 0x5f43e25075834e 0x1e244bf513b82ee 0x3d5289ec53b0f13 0x1cc09b513f84da))))) (w 0x5862728160a283 0x2082272c1971541 0x37ee6fd881f0bb6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,66527433515093),(13,792726454290980997),(17,2213848004917117108228),(22,59243416400319521383055493),(41,184665178586136583),(64,9371648620262064889941),(65,38386900045998382567800838),(72,108313439338637),(78,1148557008703955113),(81,7674552683927042113669),(87,1270064574820999191),(103,123708011634845),(113,954862087519273109),(115,1139536611954204825),(124,69827377356839),(137,117659959222405),(148,8265100717857529208985),(161,1130522268155822230),(163,9187491944945446731924),(172,125906363785385),(174,12282232896),(176,67405731997284298554245260),(193,136346421878869),(210,3837377666631099293704),(228,76471642451064060195110953),(240,17531416839961858464342022),(242,32945590042491546430193692),(243,237713202851774116047855476780),(259,1819489987813892140),(266,1040457422366761129),(274,68726724984883),(277,220455974060076),(287,572024227247915055),(302,123708011634841),(309,1148555356685082799),(322,292766964148076561),(331,102266461061265),(347,10773348932546904498180),(383,1270064577035599899),(386,727940178971597763232290635782),(390,140202632241307),(408,19345063877848428137775132),(410,37478951172067865758367772),(421,1432213955031851062),(422,4648867771589467684908),(423,106115690905654),(424,563009332753956893),(458,68726255427661),(481,85771571437601),(501,224306412503116),(508,468425493705179204),(529,38387453479846891496267846),(531,1013416031312748701),(532,12953567401),(533,106115355615377),(546,436900846203306001),(549,563003284902903825),(567,15052948535398095282194),(593,274855634311405921422960656412),(596,14966907031),(603,977398225181523992),(620,1040432131384615062),(626,76472970819338938034225305),(645,29017651170518961356374044),(646,1013398437112578076),(663,139103053660317),(664,8265145769249046364316),(665,1135030266232471708),(666,8412688192241069621380),(668,67102024384000181699788852),(679,4649007398023202455628),(699,8302003222551192674454),(712,1148544911861424294),(716,490925348289396781),(717,37782953708079925550268453),(718,454917993894920229),(735,37480242601799905253564444),(741,1139548711146070247),(761,9408979010356273127603),(766,2039977),(799,17114833089),(801,140203370487985),(824,136904768757973),(827,136904567349401),(828,16711876777),(835,391858251249393671),(841,1017933926403367090),(843,140200685936800),(857,4685972948162437439538),(858,4686035998007800537120),(864,11007066164),(873,213856219611140),(874,14351814601070975533060),(875,216055242866692),(876,1992356458997280194564),(877,218254266122244),(878,50583239565348),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,7748447747163028619411),(885,1639370194458026028),(886,7822243731756700311687),(887,3186967),(889,3252503),(891,16980476083),(892,3350807),(893,3186971),(894,906210496653136089734894305340),(895,1677901831),(896,3318043),(897,3350811),(901,3318049),(902,3350817),(904,106113677393948),(905,3252517),(907,3350821),(908,3186983),(910,3252519),(911,125907236135081),(912,3350823),(913,216057927548972),(914,14646976032994075500562),(915,217707194990636),(916,68725986992210),(917,222105241501740),(918,224854020571180),(921,121332028120386471392262094857),(922,3285297),(924,3350833),(925,216060075294796),(926,1139536614571671721),(928,37479061866046405432672284),(929,3350845),(930,3187007),(932,140202632208556),(933,106113610711092),(934,3350847),(935,1040435979809554582),(936,3252549),(937,3318085),(940,3252551),(941,222657145061452),(942,14647120165776485146642),(943,217709342736460),(944,14757823148216879308818),(945,218259904036963),(946,224307217989731),(947,9335097462319832473769),(948,3318097),(949,222108194734179),(950,140204511649982),(951,10847144917140509089798),(952,684616420914888728),(953,3219805),(954,123705863938112),(955,110016861721360227189096492),(956,3318109),(959,3318111),(960,139102919524565),(961,4685909891720541560857),(962,6644211748),(963,486445941139087401),(964,1148557008100344012),(966,9408979012007151444116),(972,140204712665257),(975,140202833862860),(976,1134992872366907445),(977,1148538315999994054),(978,2213848004917117394950),(979,8560329705973257527465),(980,1071984270032773325),(984,92368640614409),(1010,689132662241525788),(1050,1148518514588811287),(1097,56631157776466),(1098,99517413433477),(1099,104465887043734),(1100,110016824845891427021455428),(1101,99517144998021),(1102,69827377741886),(1103,572010484829167671),(1104,463906499438460975),(1105,140200686117036),(1106,69825297276990),(1107,108313439240333),(1108,4026982453),(1109,9408812373322977894598),(1110,3837386676579804168214),(1111,56631157776406),(1112,314454301432251563378183651334),(1113,1071984270166614182),(1114,47832447057945),(1115,140203706269907),(1116,1148518522240204950),(1117,67624126308374),(1118,51682885394454),(1119,9335115471769868869780),(1120,34088551882774),(1121,140204713017564),(1122,6174728277),(1123,99516071190662),(1124,35737685082141),(1125,45634095063069),(1126,2662693),(1127,495453140528439366),(1128,17114833116),(1129,8117540287063797440665),(1130,140204712960220),(1131,8117432152838212714560),(1132,192970331111500),(1133,106113677860960),(1134,7969862718693315772512),(1135,7969682573058013659200),(1136,123705863905344),(1137,468429892288667684),(1138,572017632124526614),(1139,9408699765738161119380),(1140,17114833132),(1141,572024229194113079),(1142,106113677860892),(1143,88521223381056),(1144,32989040255012),(1145,86321931657268),(1146,3172948079714691497988),(1147,106115355779241),(1148,30239925592079),(1149,12953395360),(1150,8301958166211403686042),(1151,3691421732),(1152,9150274193224595308596),(1153,16980418780),(1154,3320765255823988736044),(1155,9408839381174900383916),(1156,824258248953741447),(1157,12147990675),(1158,14295670931),(1159,117110136283270),(1160,990910129817165977),(1161,572008835561603134),(1162,468429891147554852),(1163,139102986313902),(1164,105015239254048),(1165,1139528917520195737),(1166,121510330744989),(1167,15089679859869974413318),(1168,105015844151461),(1169,16980345037),(1170,16980222109),(1171,140204712829085),(1172,855784546259771542),(1173,140200551833772),(1174,9297843613625530097688),(1175,6641553030194527731764),(1176,7822144650911939199040),(1177,1044941227764777096),(1178,725165861937872960),(1179,88520954478620),(1180,16980344941),(1181,5839167556),(1182,68010047053911997807755400),(1183,69825498669118),(1184,7969961814377993674887),(1185,1139534415481462938),(1186,9335065933273479381197),(1187,100616455241779),(1188,1139532215585702045),(1189,5704810547),(1190,1144045712428294318),(1191,8043753310768959438996),(1192,9224371956933029240979),(1193,572008835561537558),(1194,118207768879236),(1195,84122774044758),(1196,12282405012),(1197,100615582834820),(1198,106114684526745),(1199,563017030140600349),(1200,55529364168745),(1201,117108257235078),(1202,79169199677481),(1203,69827377725500),(1204,571992890495336480),(1205,571992890495352870),(1206,106114617499808),(1207,707149264137011332),(1208,86321931657350),(1209,7969714102104837128325),(1210,5570527285),(1211,201766424133708),(1212,4095636601008770613294),(1213,572008834085085206),(1214,38387195238940657437827113),(1215,140204713033950),(1216,83572547723273),(1217,106115154387104),(1218,3837377660034230853670),(1219,100617461989524),(1220,572010484829143110),(1221,1139534964633067667),(1222,34088551882790),(1223,463926291520200745),(1224,486445941139333188),(1225,468429892288651341),(1226,1044962122311000230),(1227,138001528119390),(1228,100617327853740),(1229,100617461932165),(1230,1013431426019328157),(1231,571992890495377446),(1232,1139534965237235890),(1233,53332018872349),(1234,127555160891473),(1235,139104127500494),(1236,139105067180238),(1237,12953510048),(1238,4685909894469454929945),(1239,1026926273861558336),(1240,105007051874342),(1241,1044961022799618244),(1242,8781695134059420057773),(1243,130857454665901),(1244,136904768676053),(1245,9408974512256620175567),(1246,122609909424262),(1247,71939646538214769784389806),(1248,140204578291884),(1249,562985691106377760),(1250,463922444504588313),(1251,4685909891719534927897),(1252,1071984268556165296),(1253,83015275585544),(1254,454892702174330905),(1255,55531511914578),(1256,69827377856604),(1257,130300517498972),(1258,68723839262773),(1259,68725651284021),(1260,4686035998007666155573),(1261,2140029502323630850052),(1262,6778749013),(1263,12953444519),(1264,106115691372721),(1265,9298230997419579277484),(1266,454902049835130905),(1267,70126147164337935236169813),(1268,468429892288561160),(1269,454910296306556953),(1270,116562259910788),(1271,1017933926738911410),(1272,1026919676791791668),(1273,201764276387884),(1274,10133700633),(1275,1026920776303419446),(1276,563017029805252677),(1277,292763116058705949),(1278,125358554259621),(1279,12282405028),(1280,468400752277372953),(1281,69823804956922690162450582),(1282,99516809289862),(1283,77077581330138582339649705),(1284,125906363785389),(1285,8560320698774942154901),(1286,137997098778716),(1287,53332488495121),(1288,8254881845),(1289,1126024165750956179),(1290,4058752127206357917734),(1291,68726725247061),(1292,554002134774620228),(1293,468412848717242393),(1294,68725651431484),(1295,563000536661000252),(1296,864796144030826669),(1297,53332018757661),(1298,1139538264443338916),(1299,46733808017444),(1300,12282404997),(1301,8707655931444088512657),(1302,1139537714687156393),(1303,864776896871931929),(1304,69825297104947),(1305,436895898602676292),(1306,436900846605959197),(1307,563003286043729945),(1308,391858252256043033),(1309,60151070112832410555760727),(1310,1013431976714690720),(1311,122602056810528),(1312,247715573369208839),(1313,9408979011457529856190),(1314,6715317457704702353462),(1315,38387896237737305700835372),(1316,2147688453),(1317,30240126844950),(1318,117112149426308),(1319,391851654179504150),(1320,8560320698775009263749),(1321,47833453846550),(1322,22542136057878),(1323,62870636653085369849487502),(1324,68725651243059),(1325,68725651243061),(1326,12012978229),(1327,391851654179504153),(1328,104465886789683),(1329,7674624745369370738828),(1330,8449599696438547349637),(1331,2751725593),(1332,11274551321),(1333,9371909852130196578344),(1334,1126024165952250003),(1335,995365343147515936),(1336,8523260544995784310824),(1337,4575283472122610548780),(1338,720660062952030231),(1339,136904768659609),(1340,864760955631550519),(1341,4095636594410358423596),(1342,4095636596059961507884),(1343,999917878962200726),(1344,468430989786751023),(1345,292766963879641105),(1346,7084252354570109820981),(1347,1013431975908450337),(1348,140202699579488),(1349,972895731307806868),(1350,292766964349378585),(1351,562985690770677785),(1352,959350843269857414),(1353,1648378493358686271),(1354,130857454641328),(1355,4058752127208035762198),(1356,7822122132367738052740),(1357,2040037),(1358,140200685863057),(1359,16711950551),(1360,9335079428127093751968),(1361,68725181661213),(1362,16711950549),(1363,2040039),(1364,139650863194285),(1365,106115691372716),(1366,117657945956485),(1367,8302007728900404797638),(1368,1013430327178879174),(1369,972895730301067411),(1370,57181383335972),(1371,118209782145156),(1372,9408852893623049724052),(1373,9408965501208202059959),(1374,12953428128),(1375,29319845718422571964620825),(1376,125356876406952),(1377,123708011577501),(1378,109413689344135),(1379,38387490413869084560539692),(1380,468430992404308006),(1381,16711999704),(1382,9408884439714383716527),(1383,972869339471618183),(1384,7969808689242353901701),(1385,1013431976446255264),(1386,1013428677844263072),(1387,8302021240249377882269),(1388,1040455769877504071),(1389,100617259638807),(1390,972865490711134341),(1391,99516809453721),(1392,16845807764),(1393,468430991934283783),(1394,896273507364388902),(1395,123708011634833),(1396,1148524020133937318),(1397,68010268703105347361185942),(1398,1013431976379195542),(1399,12147826821),(1400,105014636109975),(1401,16980590821),(1402,56630687973398),(1403,1067410293070004260),(1404,968391031027835033),(1405,140203706310846),(1406,9408911461310067622054),(1407,15235195044),(1408,140204511650014),(1409,124806717800596),(1410,1139534415280054432),(1411,127008962560166),(1412,468427692124217361),(1413,1040432131183132807),(1414,495453140528324646),(1415,1031423832416747653),(1416,140200686051497),(1417,100617462079638),(1418,9335183005420965167254),(1419,495453140528439334),(1420,9408852906269715611798),(1421,1148518522441531542),(1422,544992186539229222),(1423,56631627538470),(1424,139104060407931),(1425,139102986281125),(1426,1148524020133961878),(1427,140203706032305),(1428,954848893111279751),(1429,104465887043719),(1430,9335065929974743187604),(1431,1062976521021980836),(1432,1071984270167023814),(1433,7969952822021810364549),(1434,69827377872958),(1435,9297978754048064987190),(1436,140202632265900),(1437,9298194926832661831741),(1438,1130533264211607716),(1439,1139531664218423350),(1440,17114832989),(1441,125355601207437),(1442,99517748977817),(1443,2109620692289712716710386317246500),(1444,1035926876180766772),(1445,1148547662855143593),(1446,9408979010356273168566),(1447,28413077566733106960080900),(1448,824258248953725061),(1449,1144039658134380649),(1450,15301812329),(1451,1026920778719633462),(1452,1013431976714764495),(1453,1148541614803321039),(1454,139104060350621),(1455,1148524019664150688),(1456,990909030103941189),(1457,7047444454062500708488),(1458,12148162693),(1459,123153691631701),(1460,3136320334185749331972),(1461,46733808074805),(1462,16711868629),(1463,31131979875570177766735876),(1464,140204712902846),(1465,1139536064815734952),(1466,161084493905996),(1467,1787959290313760772),(1468,106114684551231),(1469,495452590638030889),(1470,3173083187703512612868),(1471,3173083196499941277700),(1472,30238717452307),(1473,47832917008403),(1474,34088551653395),(1475,53332421550148),(1476,572010485097168925),(1477,572010485097603104),(1478,76469022657601430123618345),(1479,45633893752854),(1480,16980345019),(1481,125358017388709),(1482,130307430326437),(1483,3837386691973973729321),(1484,8117540287063797440669),(1485,139103053717710),(1486,69822679752751),(1487,454910296977645593),(1488,247725470047715335),(1489,85768416796697),(1490,106113677893648),(1491,563003285440167968),(1492,175375997321260),(1493,4648867771589669011500),(1494,68916889244808476659810461),(1495,68725651243067),(1496,68725651234845),(1497,30224768984008543076139012),(1498,69827176046639),(1499,69825296998447),(1500,16980476030),(1501,17114833069),(1502,727940178971584252433408524311),(1503,8707800048278948495422),(1504,7932919676104843198518),(1505,3542180230654153293840),(1506,1148557008771539137),(1507,4575283472122610548785),(1508,167679415926828),(1509,2361444477154332344336),(1510,314456114820962973672685223952),(1511,4575283464424686755886),(1512,178671847522308),(1513,10847144930335655264275),(1514,140200686051504),(1515,3837386676580274069545),(1516,222852783928976735628062687248),(1517,1013430876934242449),(1518,30239858483222),(1519,247725470584791078),(1520,22542136057873),(1521,68725651152941),(1522,563007134804648013),(1523,68725651284027),(1524,563007134804615245),(1525,468430992672219143),(1526,468430992873758767),(1527,22542136057861),(1528,486445391383175204),(1529,140204712886445),(1530,468430992672809039),(1531,105007051849766),(1532,1148545463832150192),(1533,486445941273698372),(1534,1783478784793124940),(1535,499956738612125704),(1536,76472675473250630897541188),(1537,200664764760108),(1538,29319771904421380357472300),(1539,69825297129531),(1540,3837377684776531107872),(1541,140203236507838),(1542,16980344958),(1543,468430992873545735),(1544,990910129817288852),(1545,53330676359193),(1546,468418346409599001),(1547,572024229395554336),(1548,572025876515348512),(1549,108312969494662),(1550,37782769240639187515318308),(1551,468427692124086289),(1552,247720521641435143),(1553,50583239319571),(1554,1148555359436914878),(1555,2029367050631890780169),(1556,752158315597078536),(1557,122604070346814),(1558,53332622827552),(1559,12953534641),(1560,8117535783463230546077),(1561,105559626096665),(1562,105011884277854),(1563,3763586205431351590988),(1564,572024229395554366),(1565,69826370846779),(1566,139103053717532),(1567,139103052660764),(1568,140204712927439),(1569,68725181653069),(1570,4021840617514677665836),(1571,4021840617514677665853),(1572,4021840617514879008812),(1573,490949539155984452),(1574,32946549363266367393218604),(1575,1819489987478298665),(1576,571992890025566240),(1577,1044962122311065775),(1578,140202632290487),(1579,106115154444463),(1580,1139536614974103716),(1581,4648863265240792809516),(1582,614085967522769794793001386134),(1583,292764215503298592),(1584,1148548762098712766),(1585,8191327264458147291268),(1586,140204712902839),(1587,999917329072046230),(1588,14905261979072094126109),(1589,122106193546838133239447581),(1590,314465183056012789434441646124),(1591,50583642480708),(1592,1139540462862188716),(1593,19647184611749197334495236),(1594,140202632290476),(1595,468429891281420293),(1596,468430992873914404),(1597,117110270763165),(1598,3837386668332527419400),(1599,34088820334614),(1600,116004651442244),(1601,131400163344478),(1602,549710364954037452123342520454),(1603,999917878961684551),(1604,999917878961037335),(1605,131407143452876),(1606,8412688192243149996164),(1607,1026939476591943827),(1608,16980418747),(1609,572025878461554743),(1610,1026921332502528168),(1611,16980590765),(1612,139104999653550),(1613,67103352950441142543122578),(1614,6494042136800291659911),(1615,76775202125618310066536598),(1616,121502545199136),(1617,1824027674583752780),(1618,1783495277937418316),(1619,70126220825214540153864254),(1620,34088820334630),(1621,53332018831392),(1622,572024777003687974),(1623,139105066926284),(1624,9408965499558397796542),(1625,563003286044188704),(1626,563003286044024861),(1627,954842292349993041),(1628,999917328870326343),(1629,999917328869679127),(1630,70126220933327874010955926),(1631,9297978721614351212598),(1632,106113610530832),(1633,12953321617),(1634,6509895705),(1635,564555368375268550273622294676),(1636,3837386668332997222436),(1637,69827377872990),(1638,8117490718327281189009),(1639,140204712829133),(1640,117110136520861),(1641,9408979013654204031144),(1642,116010624778388),(1643,8412665656650008526989),(1644,8154420255614295228580),(1645,468427692862636064),(1646,35736074264598),(1647,31435871794158843363450912),(1648,563007134804754509),(1649,130307430326404),(1650,109406776229896),(1651,3837386691975785865248),(1652,2990405),(1653,463901001544548359),(1654,2089231806845254059076751080964100),(1655,468430992672694351),(1656,1765480330611507246),(1657,9408902454662783434928),(1658,130300517253180),(1659,572025878662783005),(1660,5172564151737207253092909745405990),(1661,563017030878896181),(1662,131407076188294),(1663,123709890928846),(1664,119859250946199),(1665,16711868569),(1666,4021840609816753848364),(1667,53332622442513),(1668,53332622385169),(1669,727939573918184966781059522583),(1670,436900846606229533),(1671,571992890830938144),(1672,1139548159779528865),(1673,122601385640006),(1674,16711950489),(1675,9335065929974743072916),(1676,139105000005852),(1677,139103590645979),(1678,54408155911284314405404804),(1679,140203236270257),(1680,69521536635570077949935753),(1681,123709689569486),(1682,1067410293070250052),(1683,8191327264458147291289),(1684,16979959931),(1685,16980345005),(1686,7969808679346279424133),(1687,126458804101254),(1688,69521204589670402033369222),(1689,1035946675980648595),(1690,16711983320),(1691,140200685961376),(1692,17114341536),(1693,126455112474729),(1694,972865490711117959),(1695,55312193634059060834254911),(1696,55313042283380487756718167),(1697,1044961022799421613),(1698,129757876101284),(1699,5903665252851260727429),(1700,972895731307823254),(1701,8486371573100363268264),(1702,4575283472122610548773),(1703,1842020078028251140),(1704,310372082434174708282176697775766365151372),(1705,468429893161099300),(1706,1013430876867567764),(1707,1035925232349929606),(1708,139104060448981),(1709,7969961830873688367239),(1710,563003285842878496),(1711,563000535318634528),(1712,6376087637),(1713,1126026915805282482),(1714,990910679573217413),(1715,8302034753247350628505),(1716,108314043252870),(1717,53328260309014),(1718,53330676228118),(1719,8302025742199402438809),(1720,1013431976714305681),(1721,1044961021859897513),(1722,123709689569484),(1723,1148548761964372158),(1724,140202833731774),(1725,1148557008569901247),(1726,66498889792906709446082693),(1727,972895731106570390),(1728,76775054668777454925660310),(1729,972894631594926228),(1730,9408879927867479834831),(1731,436884902143926289),(1732,1076417492459208774),(1733,8302034753246813757597),(1734,8302007727800557535380),(1735,999917878962176135),(1736,8191327264457945718919),(1737,136904768757975),(1738,972895731106242695),(1739,1013430876934611104),(1740,139104127328388),(1741,17593863946257),(1742,4686035998007800373303),(1743,35737819324445),(1744,68723033915421),(1745,121506840191070),(1746,1139534415078301844),(1747,1130525566757953671),(1748,292768064666312729),(1749,8302034753247350726816),(1750,68723168157725),(1751,1062977069368484009),(1752,968373436022988947),(1753,9408852908468806017232),(1754,990910679572709523),(1755,8302007728900203028615),(1756,1040457421158785193),(1757,7969714099905612644361),(1758,7969714099905477402633),(1759,571992890830938160),(1760,9408852908469007302810),(1761,140201759989950),(1762,9408852908469007327386),(1763,139104060408019),(1764,571992890495352854),(1765,999919528296767623),(1766,62871706577752443885592712),(1767,7563957791726800871560),(1768,5903665253400882323589),(1769,1062977070777794597),(1770,1062977069301235887),(1771,1117020816129425449),(1772,436884902144081949),(1773,1148545462288638128),(1774,69521425955105635693084806),(1775,999919528296767638),(1776,8302007697010741919892),(1777,563009333223759925),(1778,906210194384796718875747663942),(1779,136904298537113),(1780,16711852185),(1781,1148524020133838998),(1782,9335065929974743187652),(1783,1148557009039925461),(1784,1040432131183288470),(1785,959366238378950809),(1786,1144037465621381325),(1787,139105000063069),(1788,8781713156154913759408),(1789,1035953269896061033),(1790,125350500278354),(1791,68725986992196),(1792,4612122903329531928601),(1793,423386197419933718),(1794,8301958157414907936913),(1795,122602459422802),(1796,127005338443912),(1797,47834460635158),(1798,4058752127206894788649),(1799,1148545463832068262),(1800,38386715538020300621275180),(1801,138544975421525),(1802,1040457421293019305),(1803,79171347292193),(1804,83569393803297),(1805,563003285440069692),(1806,1148557009173799084),(1807,423386197889835033),(1808,563017029805056045),(1809,463918596079673369),(1810,8302034750497363517593),(1811,16617114660564635238629881849370001412),(1812,563000534983090213),(1813,563000534513369133),(1814,67623992074276),(1815,572017632325853246),(1816,56630687997974),(1817,121504558719036),(1818,117110136520857),(1819,968374537145360519),(1820,9408852905718818726041),(1821,562985691710226461),(1822,8560104494653659848837),(1823,33551454981403058733637638),(1824,65289927183388373549236359),(1825,17114833101),(1826,9335065929424987136153),(1827,140204712976574),(1828,490949539357368390),(1829,140200484135007),(1830,1130525566690705558),(1831,77077802650529023699435670),(1832,572025879535558743),(1833,68725987008597),(1834,12483698857),(1835,999917328870719511),(1836,15944596463624),(1837,9408911461860494532791),(1838,122606351818844),(1839,4649079455616703496238),(1840,574474002033391384641664237702),(1841,1040437628137422984),(1842,869299193499590801),(1843,4685936918815998140441),(1844,1013430876934627488),(1845,70126147164364328347664516),(1846,105181121517887267174752284),(1847,4685909891720273322016),(1848,114905475432480),(1849,9372008966515296960686),(1850,116561924366501),(1851,140203236565190),(1852,1139538264174731440),(1853,1013431976445812881),(1854,1139534415213011092),(1855,1148549310646378630),(1856,544996034964398118),(1857,544992186538844167),(1858,544994935452770340),(1859,15101280465),(1860,4612109407376003186714),(1861,292768063391211537),(1862,55529028624425),(1863,100617462063273),(1864,1837521980522930254),(1865,139103590686877),(1866,139102986346644),(1867,139102516584605),(1868,4464575992129231691817),(1869,314469716896762211421487816748),(1870,55528894382085),(1871,3837386660635610390535),(1872,463901001544704022),(1873,572025878663061566),(1874,55531511930965),(1875,16980222149),(1876,2751668246),(1877,47832447131673),(1878,121510263562405),(1879,56630687506451),(1880,572024227046481959),(1881,121332028120386467543837097988),(1882,33539064520742),(1883,60480052568151),(1884,128106796458149),(1885,1013431976714281105),(1886,495453140528414807),(1887,68725181423645),(1888,544757998046166471821327204422),(1889,47832447000584),(1890,1139534415615705294),(1891,139103322218702),(1892,1148541614467260561),(1893,6644531285),(1894,423386199231766547),(1895,4649011904371877331020),(1896,1148538315932745878),(1897,47832447107091),(1898,563017029335531597),(1899,562985691710447648),(1900,722988418703555085364703068164),(1901,14315123789751604518916),(1902,7969961813278951940243),(1903,423386197419933721),(1904,8301994206003068993669),(1905,68725986533393),(1906,869287647956467848),(1907,139644487065687),(1908,139652338819167),(1909,85770296369245),(1910,702630267856863264),(1911,9408852905719624155286),(1912,1013431975707672733),(1913,1139534415213011140),(1914,563017029805154349),(1915,292766964148019217),(1916,84023517582450822507331602),(1917,999917878961823879),(1918,999917878961578119),(1919,69826371084375),(1920,572017629976780822),(1921,38386900045993434027507756),(1922,544991085618315332),(1923,4027015221),(1924,123709689569425),(1925,5704925189),(1926,53332622811168),(1927,76473044561290229835415580),(1928,191870819483724),(1929,1144037465621504206),(1930,468430992672366599),(1931,8781695141205171814550),(1932,1071983720276615337),(1933,3320796782121629925382),(1934,8449563661043385049253),(1935,140204511649887),(1936,14905261978522136944672),(1937,463926292795285545),(1938,4058752127205888016406),(1939,999917878961954963),(1940,9335115473968623616156),(1941,55528894382121),(1942,1044931881915957381),(1943,139104060407987),(1944,8302025743298779947161),(1945,71939646596761015184359593),(1946,67103352950413652806238343),(1947,999917329071923353),(1948,6778691666),(1949,69824827506767),(1950,77078356061862833830920348),(1951,454899300049502253),(1952,1783478785128718412),(1953,1648378493358686257),(1954,1044962118283944007),(1955,436895898468089885),(1956,1031424932129742981),(1957,9408965508355497320620),(1958,27204041026120535947534340),(1959,391847256133115929),(1960,454914145603985449),(1961,117661570228361),(1962,140203236565158),(1963,3837377660034230853640),(1964,1071984270166999175),(1965,968374537145335961),(1966,4095641109555126394930),(1967,463904850171043881),(1968,4464575966839121977352),(1969,4685972946511357853718),(1970,7969952794534355206277),(1971,1071984270166507591),(1972,4827785482278566801817606686490711),(1973,116561924366485),(1974,3210048751038498021398),(1975,549493036447842323),(1976,414377900465774601),(1977,423386199232012307),(1978,968391028141875336),(1979,7969961814378463568008),(1980,4685909891719199383577),(1981,117110270763161),(1982,468418346409451527),(1983,28715308994614063085436932),(1984,8302034749398522790045),(1985,572008833883758630),(1986,391851654649405465),(1987,1139534415213011077),(1988,252558206272996199300352745478),(1989,104465887043750),(1990,38387232159450402621153321),(1991,468429893160902701),(1992,1842007985816510510),(1993,572013783833829438),(1994,31131795439656287464644612),(1995,563003285440045109),(1996,436884902143983641),(1997,38387232159441056772317225),(1998,309512213530320782689804173358),(1999,463926292661051433),(2000,25993934493259411985842180),(2001,824256599484260375),(2002,30225285519868054475153412),(2003,68726725238869),(2004,968378385771577497),(2005,1004372540053184550),(2006,463904850170945558),(2007,468400752277356569),(2008,126457663250599),(2009,69827377856572),(2010,162179173105668),(2011,2109625644049131880372248789434372),(2012,2576175538225075449395465706487852),(2013,572010485164728400),(2014,56631157776435),(2015,7969952812676565639318),(2016,7969714099905612619911),(2017,454896551270432809),(2018,14160724053),(2019,126457663250575),(2020,68726255525973),(2021,27204004159657834113449988),(2022,68723436593188),(2023,572024229798355023),(2024,55531041947701),(2025,68725584339012),(2026,68726255476821),(2027,69825901322327),(2028,25993897608793307228454916),(2029,3837377684775725506565),(2030,4464575992130506661895),(2031,69826370871355),(2032,1842033274382549031),(2033,8389091381),(2034,468418346275381273),(2035,38387232118904810627211272),(2036,143617668984422448746939432964),(2037,68726725271643),(2038,68726724976693),(2039,9335115478367810068549),(2040,468429891953074246),(2041,391843405828792327),(2042,30829748429675369062522886),(2043,1819524072808636460),(2044,38386900045998383171780614),(2045,563017029469773901),(2046,1819489987679658030),(2047,91813382119446),(2048,2398315442904628437009),(2049,554003234286264358),(2050,563000534983155748),(2051,3837386689776091324457),(2052,240189082819664412155060797484),(2053,15052980065543490486348),(2054,14647106637931078631428),(2055,19647332235249081842475045),(2056,468430992672546863),(2057,7969952790685863182469),(2058,9408915964910768808070),(2059,6174711813),(2060,999917328065257622),(2061,436895897461628957),(2062,47831507476487),(2063,468412297619251205),(2064,123616465476733266517180420),(2065,123315119465542951681663035),(2066,441403896880578610),(2067,571992890495377430),(2068,572025878461669447),(2069,572025877991931983),(2070,382838957232398341),(2071,12839492374438441771036),(2072,15301533781),(2073,4612140935321771057205),(2074,68725584339004),(2075,563017030409134125),(2076,727940178934492589958258294790),(2077,1013431426824650909),(2078,123709890871453),(2079,55529699713069),(2080,7822243745500931227794),(2081,22541666271239),(2082,896316943107244164),(2083,31435871780664538833403927),(2084,1035927981732978822),(2085,1148555358832697527),(2086,37782363340203724858834988),(2087,572024230267854903),(2088,4648867771589668995111),(2089,311980235037594166445973274646),(2090,140204712927453),(2091,71939646569748214385606793),(2092,100617462005910),(2093,15053115173532311601228),(2094,140204712902710),(2095,4685864843627626668057),(2096,100063947268149),(2097,454899300049428509),(2098,100617461932185),(2099,123705863905296),(2100,2231322579063310783879495375011844),(2101,105565331103797),(2102,10883822211064196644870),(2103,68726725025851),(2104,51132995616845),(2105,69825297096763),(2106,29140413915141),(2107,441397847553171506),(2108,869278299422949400),(2109,1148524020133937302),(2110,8560329705973257527431),(2111,869295345343234198),(2112,970576426634427123838486642694),(2113,1008875041712513077),(2114,9335079443514820132892),(2115,123708011577497),(2116,35737685041193),(2117,391858252256043027),(2118,1837538475210555468),(2119,15053115172981817532478),(2120,4021858607171692167176),(2121,123709890199580),(2122,1026908682682105910),(2123,5756068766866458976280),(2124,30240126869509),(2125,140202632265839),(2126,29140078370845),(2127,563000536124137532),(2128,68726725247027),(2129,1144053408338002020),(2130,468427692728418312),(2131,1842001388075270148),(2132,88520953921552),(2133,1148524019194241177),(2134,129757876101316),(2135,139103724937412),(2136,2039908),(2137,8053776469),(2138,255033179546521786635035754500),(2139,88255274473445787856863236),(2140,77077211823232327721869353),(2141,1139534415615606988),(2142,37480242588286357860892700),(2143,563003834994483255),(2144,38385793133245025526792196),(2145,441397847553171511),(2146,47834259185671),(2147,9408870925062982385760),(2148,9408839382822220644376),(2149,16980345006),(2150,869283249036984348),(2151,1139538264577507511),(2152,8560329705972452130982),(2153,32988905676805),(2154,37479061866046405432614940),(2155,37479061875055253954797596),(2156,1139541010806137001),(2157,1139531664957300905),(2158,572013784035156050),(2159,139102986444960),(2160,16980418787),(2161,486445391383273513),(2162,136900472782888),(2163,140204712779966),(2164,76472970819352132979171496),(2165,53329065615377),(2166,824256599484965011),(2167,1026920776303525942),(2168,130307094978766),(2169,2213848004916915970054),(2170,3800421122591875735577),(2171,1148557005482746028),(2172,9335043350396437700649),(2173,139103724937428),(2174,4685936901221664596009),(2175,8412724196295184293984),(2176,125355600846953),(2177,8264843959344669401113),(2178,8412526037911579992116),(2179,66527366406229),(2180,869299743725363369),(2181,684630166153011332),(2182,100061396803607),(2183,10773348929249242054660),(2184,139103590424753),(2185,9335083931726855446693),(2186,1044962114592628775),(2187,8560329705972452221100),(2188,19647295310230786880356356),(2189,38386715538020300755558444),(2190,7969817686545534091396),(2191,27203708975707367282163756),(2192,5792966772361092276360),(2193,270245118056177705),(2194,122608030015634),(2195,468400752277372935),(2196,689131017068421252),(2197,9335079445719279796381),(2198,139104999547045),(2199,71335183677954199131553924),(2200,140204712960225),(2201,2147688465),(2202,4362280977),(2203,1130507972356915350),(2204,139104060465372),(2205,702645111263600673),(2206,1148557007831793759),(2207,1148544913941979311),(2208,65287897906426778783719557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c49d8fef0905 0x3fbe85980170bb2 0x1afa508c36b1421 0x150c4c48f83222a) (w 0x450e33482f0a167 0x276723809d1255 0x281e72a89b5140d 0x451644285db1115)) (q (w 0x187c17b83370d7d 0x3a42e985d50cd2 0x150c4c484a10752 0x45265aa8016a28f) (w 0x2d2a8a5c5e110fd 0x182c6a28f550426 0x2d2e3058fee8427 0x40c22dcc5b9093d))) (q (q (w 0x17844214b4b9696 0x40c62f088309fdf 0x262255fc463157d 0x5f449d8121079a) (w 0x2e44119514d88c6 0x452e2f3914a9723 0x3cca8a7c5e70fad 0xa443178e0920ae)) (q (w 0x3162704cb910462 0x1aaa62cc1bd21c2 0xc441654f338cc2 0x454615882cca0af) (w 0x8a8a9c0ed0235 0x455681f82cf035e 0x2032013c0270929 0xa4c48b5157954e)))) (q (q (q (w 0x2d2c40142938702 0x2d3c2348988922f 0x456602f844307a2 0xe0261fcb4b187d) (w 0x1aaa8add0cb052a 0x1ebc2a18293132e 0x5ac6198c3f181a 0xa4e534817102f6)) (q (w 0xdcc165833714c1 0x298615582f6932f 0x24ac29d8ca117e5 0x29a63448e471602) (w 0x18043eb91010f0d 0x1e1e3e486af1206 0x280a149c2930f8d 0x198c33282f30c26))) (q (q (w 0x147c6ac8f330d56 0x40e2501c803100e 0xa4c5014c3f834e 0x1fec75480e91696) (w 0x17b487c8b3e9407 0x20fc40a88250a3e 0x455c1498a031076 0x1ec40904a039696)) (q (w 0x2cfe0b581990f63 0x1e1a81cc9030fad 0x1f2c5a587d10a3e 0x455c50182930faa) (w 0x3cb412681cc8527 0x172c35547878436 0x280e0f88e608b97 0x2aac354824d0435))))) (q (q (q (q (w 0x37c417a866506f2 0x1fe2730c98303e2 0x13a429687ef135a 0x27418f89ada19e) (w 0x433c0be8a6e9e5b 0xdca537c82d106e 0x33760b78cdd1f46 0x3cb416582ab135a)) (q (w 0x26b604e81f114de 0x13a42968a2f0add 0x213c42c90cf0a86 0x27604e8917135a) (w 0x26b618f8a5d19b9 0x187c2ea88b31475 0x195445286b9066e 0xa4a51dc543228e))) (q (q (w 0x149c3f5409d813a 0x9d41b14a5d8a3e 0x3ccc34691370ba2 0x29be52e81f10d56) (w 0x3ccc3d3804b1405 0x2d2c52e849714de 0x297446881f1135a 0x1ff40f88b4b135a)) (q (w 0x27604e82931002 0x45523d3cffd22a9 0x31a24d6c34106d6 0x1a0c26f4a6f8626) (w 0x1caa26fc54708d2 0x2452634c3170652 0x24560d78e9d0726 0xe9266ec2b10169)))) (q (q (q (w 0x17d404e4f2d8806 0x3a4730409d8526 0x17d44c1816b0236 0x169204ec293013a) (w 0x2743ff4293802a 0x35c40b987aa813b 0x27604e87c69ae3 0x39860f885f51475)) (q (w 0xcdc2eb866905dd 0x239445283a90c3e 0x3e127d1c4a1094a 0x3cc780861f1ece) (w 0x3fd27b3c0f31ffe 0x96c7f9823d05f6 0x3d3c1738ec31152 0x3fce07982ad11fe))) (q (q (w 0x271c701911511c9 0x23fc6138ff29fff 0x3b0c3fe80f3055a 0xdda04ec09d0b6e) (w 0x309e18e82cf046e 0x3ffe2a180f31ffd 0x42ca04ec09d0f8d 0x1292859c543114a)) (q (w 0x445607b82e70076 0x342e8138d0b133d 0x199433d8c831ed1 0x320e33d8c350cc2) (w 0x432a8a3c39b07e5 0x5f41b9515783ea 0x457e02a811ea2bb 0x420286fc19121bd)))))) (q (q (q (q (q (w 0xfdc1ef50818dae 0x14e0788052a2c3 0x320a8afc0f122bd 0x320e29686ab22ae) (w 0x389e0d481a31c4d 0x172e29685cb16b9 0xddc1b9833b189d 0x389e1568e26a2af)) (q (w 0x157a4a8c95107e5 0x12828b1c3ed07de 0x459e2a3916588d2 0x342e393871d1a15) (w 0x3dca6b8c16b1ae1 0x2e245fe4f7388d6 0x26225fecf0d0ae2 0x229435f81cf1e8a))) (q (q (w 0x45a619f854312d6 0x45ae1a281d11319 0x5a256ccad9093d 0x2b6435f516d804a) (w 0x2c8435e4ad9914a 0x1f846cf87fea2df 0x2e8607b8ba0a2e3 0x162c73487811a45)) (q (w 0x433a8b9c4c30a3e 0x24da867c51f0bea 0x25941bb5175863e 0x25960b587fb22ea) (w 0x2748679173032a 0x21440e490f8a2eb 0x147c8678903102e 0x72604e917504ba)))) (q (q (q (w 0x1f84408831f1a1d 0x5ac0e487ff11c2 0x203404e91730316 0x1d3e555874e8393) (w 0x7263fe81c9100d 0x2b2a470c3a51bd9 0x245c04e81c9098a 0x297473483f28393)) (q (w 0x123a52ec31f160a 0x44346b54acb818a 0x3a826b5c7e105ba 0x145c4684ea1855a) (w 0x45d67468808a19f 0x1a243cc87fb15e6 0x433c52151779002 0x158c24b834f219f))) (q (q (w 0x6a474251798d62 0x20048bb9178a2f7 0x45e633582eea2ef 0xe0a8bec659093d) (w 0x11343de517f8326 0x460e22687aea303 0x234428b88a31485 0x125c2b188e90c26)) (q (w 0x46160da82d29487 0xd922d9ccd90b65 0x202266cc22d045e 0x438e40587fb21c6) (w 0x1aac28b855f0f11 0x333c3448563092e 0x20e418f87e68abf 0x28861168a208f13))))) (q (q (q (q (w 0x438a30bc61707e5 0x35ac3e350e38c02 0x172c87186ae9ad7 0x2c7a6b5cd6b0a5a) (w 0x1932871c2ef039e 0x14a41f984551b12 0x2aac30986af0a2e 0x67415483b106fa)) (q (w 0x1f342c785df1356 0x299a6c4c5630fae 0x36243f0918782e2 0x202a6c4cd6b0ff6) (w 0x36266c49189954e 0x19943ff8aab1a95 0x172c35786ab0c26 0x2a6c6b58d890a5a))) (q (q (w 0x1943d945cb9bd2 0x221473387d69ad7 0x1a2c8a34d899082 0x2bd239ecd190e7a) (w 0x399e0ec82e70cba 0x1fea8c5cde90f8d 0x399e8c580f31cce 0x3a5c5178a5521c9)) (q (w 0x462c733863f01e6 0x28bc66987fe945f 0x35440ce4a2f9536 0x1aa464c86130c8a) (w 0xb5416d86651686 0x19cc617848906fa 0x3a5c5508ac116e6 0x200454d86751bd2)))) (q (q (q (w 0x21d48bd88768c8b 0x35464168879103a 0x43e2733c19722e5 0x269460a50e58a3e) (w 0x17fc4188b491d6e 0x20cc882882f1026 0x2696331848c9067 0x203440485e921c9)) (q (w 0x10ec3264b498ff6 0x45ee2a98b00a20b 0x3002272c4e50f8d 0x2d86355866316c2) (w 0x1394600ceab0ffd 0x147c6958c950ff6 0x1e347bd884889cb 0x2e423c6c0d70986))) (q (q (w 0x1e343ef87cd21ee 0xb6a3c6c51f1a56 0xfcc2398493172a 0x37bc667851f1882) (w 0x5346e283f2972b 0x333c28f8e971882 0x20445608b950196 0x37161018b46972b)) (q (w 0x19ac3088b9305ad 0x147c59688bf1a2e 0x6ac1c985a49727 0x3dee0b78a669bdf) (w 0xec42528adb163d 0x43de234889295b7 0x1d9c72a8dd50465 0x17e430586610d1a))))))) (q (q (q (q (q (q (w 0x375634586aa8ecf 0x115c326518d8a3e 0xa948c683f30c22 0x1a9c31e8786a31b) (w 0x1f6231ec51f0d16 0x18446ac47879d6e 0x9c431e918f87e6 0x147c86582a5231a)) (q (w 0x46360b68d9a8c7b 0x24a4556910b1a39 0xa945738aab03d2 0x1e048c74d1d845a) (w 0x2342885c7c70986 0x1e5a8c7c8110a3e 0x310440851918e3a 0x147c6b288e0a327))) (q (q (w 0x1cf63b3873c91c3 0x297a3b3ce4b152d 0x39a252fc1d90762 0xb4a8cac4c3032e) (w 0x465e35581bd0cca 0x3e1454b83372135 0x2dc06f509b81e6 0x466e0b78120a333)) (q (w 0x1fea8ced0e5104d 0x17dc338519fa1ca 0x185c6e38deca343 0x129230bc51f228e) (w 0x3e3c5394dc78a76 0x263c7e18e850716 0x37b62c785e70352 0x371e0798dc72135)))) (q (q (q (w 0x23a284dc3430e55 0x6a48d1c5a30c02 0x290c40351a58b1e 0x1fea8d4c801234f) (w 0x20242db8d3b234a 0x1aac29687f2a34b 0x46ae4108fc3063e 0xc7c61ecc3d0d55)) (q (w 0x202434487fb1f86 0x196c8d151ad855a 0x34ec41091ab0352 0x38743c451a38d12) (w 0x23a435586130a5a 0x25843fd47898d12 0x469c8d1862b0f12 0x1e268d491a5235a))) (q (q (w 0x29a449381770fe1 0x1e2443a887f1082 0x1e268d491a5235a 0x15ba534cf230ff5) (w 0x1f840bb8b419682 0x1ff45808e970a76 0x29a48d1c6891016 0x187c70e4a699012)) (q (w 0x29a43ff8bbb1d6e 0x468c8d48789100e 0x38768d48789100e 0x38744208cd3105d) (w 0x1e2440391a914d2 0x224c17088a48f13 0x29ac534cac9115e 0x3a3440e84971046))))) (q (q (q (q (w 0x3a343fd4cd38bb6 0x468e0c989aa9c3b 0x197423486211bd9 0x1a548d2c8931d6e) (w 0x125c77487fb1022 0x46a68c18570a34f 0x1ffc4d591a302d6 0x125c774880b013a)) (q (w 0x469e8d38801058a 0x151c1f590a71bd9 0x3f748d283ff0726 0x105c43b8d511d32) (w 0x43e45cd887d0392 0x38748d3881d21fe 0xb143c4866f0d2a 0x3a344114d519012))) (q (q (w 0x108412f8a7a9bdb 0x301c45286bf1312 0x37b42a1833f133e 0x334e1568cd31e7e) (w 0x197470ecf3f03c1 0x224c3118c0f1d33 0x176c58f8eb7115e 0x20442a191a5180e)) (q (w 0x320c3f04c0f8d2a 0x418c2a1880b0ffe 0x334c60788110ff6 0x1fba607cd510f12) (w 0x43fc87c852d20c6 0x20246a88c0f103a 0x2d846d18aa0981f 0x5c43ec4b6181ae)))) (q (q (q (w 0x2d844004c838fe6 0x461c3e34b618a86 0x1ff474b8b610fc2 0x303c40887fb0bd2) (w 0x3c825b0c8070f12 0x13fc2b94cd394de 0x9f41ba4d51888e 0x317e62f8cd29b47)) (q (w 0x31ae5c4875b18d5 0x168c1e486591311 0xddc5e782370b4e 0x2e44129890514de) (w 0x110c274875b1a56 0x2e246a885710ade 0x29ac3f18c0702ee 0x179c24b86951046))) (q (q (w 0x110c63587e08793 0x150c74b8f0d0ae2 0x31ae0bb87e0979f 0x20442a18c07179e) (w 0x2d843fe8e970792 0x20244038789181e 0x1e26565800e8793 0x2002565c16b1355)) (q (w 0x2f3e4088b619486 0x1ff2607c2031d01 0x303c5a34cd39d2e 0xddc1b9833b0d6e) (w 0xd046d14c0f8b1e 0x187c888864c9e43 0x182c579867b0d72 0x13a42b684411002)))))) (q (q (q (q (q (w 0xf245e785431206 0x2ee63058bb8979f 0x2ee42a18c6b0add 0x2f3c481852d09d2) (w 0x1aaa1e4c8070792 0x76479249a5934a 0x2f3e06b84929773 0x3c342b891590241)) (q (w 0x2eb466b81689e4b 0x143e788850e975b 0x15c202ec05d1a9d 0x39be2a18cd79cde) (w 0x3c46191828306ed 0x2294549ca930d71 0x1d6c3cd90a78caa 0x19645de84a4a1ff))) (q (q (w 0x15ba8d2c8930762 0xf228d3c53d09de 0x397c75e51ab8ac6 0x224c0ee865908d2) (w 0x45dc44551ad9592 0x18bc86551af86ce 0xa942fa91b18c9e 0x46cc8d78830a367)) (q (w 0x110422184e9235a 0x46ac2b8856f1e1a 0x46be0b58384a35b 0x4a48d691ab054a) (w 0x46c28d6d1ab0ac6 0x15c42b7844109d2 0x46ce0b58382a363 0x17d485983372362)))) (q (q (q (w 0xa948d68a691016 0xd9c8bb4a69a356 0x20428dac811235b 0x56c45451b79486) (w 0x46ee22383eaa373 0x39863ff8e611015 0x8045fe871d234a 0x1f9c8d187aca37b)) (q (w 0xa944ae844d237a 0x29a48da91af0ae2 0x4a43fe91ab054a 0x1ffa534d1ab0ac6) (w 0x30328d7c16b1306 0x30f2606c56f09d2 0x3034344880102ee 0x29e2606c81114d2))) (q (q (w 0x2d2c34a850f0d06 0x1afc12f8d0a8a1f 0x22a44cf833f063a 0x11a487f4a79980e) (w 0x224c79d8e3e987b 0x1afc45280f704be 0x200419f897b1f06 0x303453491ab0402)) (q (w 0xdc235906c92f7 0x2b2444991a5115e 0x1c6c3b98e6c94d3 0x1dce44991a508d2) (w 0x432a685d0cf1021 0x342c3f0835f0a5a 0x3f3c3af4d0b8ffe 0x469432a84690e3a))))) (q (q (q (q (w 0x29a47304e3f9126 0x4548d58201181a 0x256c09d497b92f6 0x45bc1a28c6894d3) (w 0x36bc46b88271152 0x17e430580e70eb6 0x110478685970d2a 0x13bc27485710886)) (q (w 0x4a43fe44ef8ade 0x4a6094885091af 0x397a606c0f52019 0x3adc2c781dd1812) (w 0x1a24580880b163e 0x14ec24b8ee91012 0x25ec29e85410a86 0x1cec12f8cf09813))) (q (q (w 0x2bca678ceb7163e 0x125c7748daf8d12 0xe62604cc0912f6 0x397e1f083db002a) (w 0x25ec29d8c0920b9 0x30264bd84971dd2 0x398672f87511e81 0x202c1d88ff119e1)) (q (w 0x2002736c6891602 0x39b440446978d2e 0x14f42a085430a76 0x39b64bd8c090ad2) (w 0x23527f8c46b2115 0x1a5c0bb87e10a5a 0x39b4604816b2356 0x1ba47f886d68d2f)))) (q (q (q (w 0xf6c1f0801500d6 0x3b9a035c3b115c6 0xdca34bc97b0d2e 0x249c3f046e9863e) (w 0x25ee3e38171124f 0x22d2604c3b11b8d 0x1a5c34a877112f6 0x1a5c3e3497b8d62)) (q (w 0x3fc60798d6c9cdb 0x78a4bdc97b1cda 0x10842e090a72322 0x46ac100881111ca) (w 0x3cc252803b0942 0x25ec70f8e0304b6 0x25ec7738e6d01e6 0x2094588882692f7))) (q (q (w 0x2c464bd91ab22ee 0x2042773ce3f1091 0x25ec8d582011c7e 0x38fa588cb111e1a) (w 0x46b44294e3f9e1a 0x24a48ac89caa01b 0x46ac42990cb06ae 0x15c4786897b1086)) (q (w 0x222c736856f09d2 0x1a5c04e8831201a 0x25ec3ff49299622 0x224c46587729623) (w 0x4840d782928ee7 0x8044bd87728527 0x2d2c2b785712356 0x1dce49487fd0d2a)))))))) (q (q (q (q (q (q (q (w 0x2d04465cf251115 0x1a5c04e8e6d0ee6 0x4c3c28bbc8ee7 0x46c090849d1a9e) (w 0x15047a083eb0e3a 0x45dc774449d8a7a 0x25ec24b86950a72 0x14e63b985430a76)) (q (w 0x125c24e84ff1a15 0x25ec8d582010ac6 0x127673687730a86 0x3c404c80131d65) (w 0x48461382570562 0x457416782cb0236 0x15cc68589fb063e 0x8042b18497093a))) (q (q (w 0x1dcc2a1897b2356 0x125c7748e6d0a72 0x27440587fd0ee6 0x647a640998d2e) (w 0x163c74285a119ce 0x180449391a71012 0x46c7368daf1186 0x39b42b784e91e1a)) (q (w 0x13fe8848428893b 0x1274786897b1dcd 0x1aaa24ed1ab0402 0x12744ff81b5162a) (w 0x15bc08d84e901d2 0x127604c8e6d2356 0x27fc0da89f51171 0x26458885398572)))) (q (q (q (w 0x12747748e6d2356 0x1364465449d892e 0x13a4468811b01d2 0x2c4424e8e6d0ade) (w 0x3ba224ed1ab0132 0x125c588849d0a72 0x26604c8e6d2356 0x5f424ecacb1001)) (q (w 0x2665888e6d0132 0x2743ec45398bc2 0x3ba48d8880a8d2f 0x2642ec8497054a) (w 0x1dce29c8a432356 0x84c3c2c5e710a1 0x143a461c0992356 0x46ac2f3885109de))) (q (q (w 0x3c342b78cd70132 0x20e446188590a86 0x14e434b877310a6 0x210c7f9883089df) (w 0x2748d582010a72 0x2022277c4ef022a 0x2646d7850f8bb6 0x9ec738864e8d2f)) (q (w 0x2c0419b853b06ea 0x1764405862b1c8e 0x1dce34484ef0132 0x101e20384030b59) (w 0x204234bc6970ee5 0x2642ec82ad22d2 0x1a5c04c914b16ae 0xf3c489477389de))))) (q (q (q (q (w 0x222c2a1833f0ae2 0x30f424f48c39086 0x39bc2b88f0d079e 0x68447f88490a86) (w 0x1dcc30588c31a8a 0x14e434b84ef0132 0x1dce19f90b2879f 0xf3c41288371062)) (q (w 0x1a5c27780990bb2 0x4a43eb43cf8a72 0x4a62b185e718b2 0x13be1e780992356) (w 0x1a5e04c85d91ffd 0x202c34b91b710b1 0xa942a191b08d2f 0x1a5c41c88491086))) (q (q (w 0x17648d58b6109de 0x2d52277c5390132 0x2d4a34bc0991b5e 0x28b404c85d90ee6) (w 0x2648d586971186 0x13be2778539079e 0x13bc3e680e716ad 0x13be1e780992356)) (q (w 0x2c0419b853b1c3d 0x221234bc6891c8e 0x1a5c7ff85e7145a 0x2642ec91ab1016) (w 0x14e41e784ef0ffe 0x214c2ed8850879f 0x1a5e29c880a89df 0x209a461cb550131)))) (q (q (q (w 0x35140d088fb11fe 0x4a40b588c30c16 0x1a5c8d58099079e 0x4a48d788388253) (w 0x1ffa094c3cf2356 0x4a45b088111ffe 0x4a604c85d90d2e 0x2354445854314f1)) (q (w 0x8043f988310a5a 0x452c0bb85e12356 0x209e0948099079e 0x209c29c80e70fb1) (w 0x2648d5914b1fde 0x14e61e7812902fa 0x68447f8773106d 0x230c109860b1a8a))) (q (q (w 0x1ffc04c85d92356 0x1fc2109c5390252 0x28b474b87738bce 0x4a40bb85390426) (w 0x2661e780992356 0xfca094c5e110a5 0x1784445421388e6 0x14e62f087d8879f)) (q (w 0x854461482782fa 0x2648d584970d2e 0x1a5e86981208133 0x24bc40b90e510a1) (w 0x1f2a41bd1731cce 0x20dc3e487d721ca 0x230e7338800906f 0x20dc46184e50f9d)))))) (q (q (q (q (q (w 0x20ca272c0990792 0x147c86582951692 0x37ec272866f0792 0x205c8ce88509067) (w 0x20ce6fd83c91066 0x15fc3278635195d 0xa5473c866311c2 0x9d46ba864e8aff)) (q (w 0x1a2c73c857f0702 0x15fe28f86ab052a 0x205c41c8a5f10a5 0x147c27290cb0afe) (w 0x20b2272cdfb0792 0x207441f88751d1a 0x205e6f688848aff 0x45cc0ca809912c9))) (q (q (w 0x20c4791882e905b 0x1f5a417c813104a 0x205a41bc7c921ca 0xec40798dc7204e) (w 0x205e6fd8821102a 0x439443f90f51081 0x20bc4168837102e 0x15fe6fd80990afe)) (q (w 0x205e1d8833f1f09 0x20b61e4851f16e5 0x2022272c4e50afe 0x1fec3fe857fa1ca) (w 0x19bc2ff84e4905f 0x20de52f880a89cb 0xf22465c3b11435 0xf26272860b1ab2)))) (q (q (q (w 0x224c457846b0db1 0x1b6604c880689cb 0x20ca489c51f1205 0x20ce36c851f1206) (w 0x345c5c985ab117d 0x147c06b84c31be6 0x34ac64a48bf8572 0x1b641e488330a3e)) (q (w 0x20ce36c851f1206 0xa56865829518ad 0x269430880d50749 0x130c28f8d591b4a) (w 0x34ec41786d8924f 0x20be36c851f1206 0x14ec2a38d71181d 0xdd41898dc49253))) (q (q (w 0x151c35b89291ae2 0x18846f784e50a76 0x3f743c38b1f04a6 0x1e343e290cb0b1e) (w 0x147c16e87d90fae 0x20bc45f8e971066 0x1fec69d86d90792 0x2dbc37290228793)) (q (w 0x2c7c0d2839319de 0x6961fb858f1fba 0x47c1cc80f117a1 0x6943f8816f17de) (w 0x3abc4658c1507ee 0x6965a583b100d2 0x2e540d28f7b0fe5 0x3a5c41987fb0792))))) (q (q (q (q (w 0x240c69d86d9105e 0x1f1a0d2c6d90a3e 0x1c421e4c6d91186 0x2542c387af231a) (w 0x18d42288279087a 0xcdc865863d039e 0xab40798f4f05ce 0xb14152851f0132)) (q (w 0x432c68e87fe887b 0xb1428f8115092e 0x5ac45a443d887a 0x2092272c1a511f6) (w 0x13fc3ff463d9a3a 0x45424b84e50c7a 0x6941e4843d2196 0xf2640086d90a3e))) (q (q (w 0x10f675b86b7115d 0x1b62272cb8f15e9 0x464c885463d924e 0x18f631e87c68f0f) (w 0x163c1d88bbd0879 0xee432b8e1c8f1b 0xcec58b88cf0d72 0x3a0c74c48258682)) (q (w 0x20be2e084a5093e 0x233c1dc903f03c1 0xd0419d86b7162e 0x3a0c07689da9067) (w 0x28c44a986231e7e 0x1ba245fc6bf180e 0x3a7445f46e982de 0x463c36c48bf9462)))) (q (q (q (w 0x11ac79f90c09187 0x1e9a493c4a1117a 0xee449380ed0dc2 0x205c412882f0b8e) (w 0xee61a0833b0b1e 0xee400089ad0525 0xa4e2c788171066 0xee63f08ebb0f5d)) (q (w 0xb1c32f84990235 0xc443558b470cf6 0x163c1ba837317da 0xb1c0bc83b8858f) (w 0x22fc29d85490a8e 0xa4e14986e90a3e 0x10f43c68e831f69 0x17c63b42c79d5e))) (q (q (w 0x8041d882c70773 0x27fc0d08b46858f 0x5bc1ba83730626 0x18842a387ff0fc2) (w 0x3a5c75b8f930c46 0xa4c163858f0ffa 0x1b6446188170402 0x20240d2863d0792)) (q (w 0x11ac76642938a1e 0xec47578fb6858f 0x147c39e8d188793 0x2a5c17085c8887b) (w 0x18f63298ebc8a1f 0xa4c0d2843d0db1 0x2a5c35b84a4834b 0x415a149c0f31f0a))))))) (q (q (q (q (q (q (w 0x17c1ef46e9855e 0x3b3c3be86d7071a 0x129423484250a9a 0x3cc5718a39152e) (w 0x202a2a6ceaf0762 0x1341e2473d834a 0x3d9a3bec5cf0ba2 0xd041b8478d867e)) (q (w 0x4543588786902f 0x27404c81c90db2 0x2e4204cc82d0e7a 0x292437041c99646) (w 0x34ac2fa8e088f0f 0x1b6439e84970a3e 0x7c47c540998132 0x26448986d88e7b))) (q (q (w 0x29dc36cc80d0133 0x20b62ef90f8904b 0x20964128de90bfd 0x105c1bb8469178d) (w 0x204a417c17721ba 0x1f2e41887cb14be 0x201c36c85cb1001 0x44f42b745cb8ffa)) (q (w 0x38641f888d109d2 0x1f522afcccf0abe 0x204e43b881d14be 0x20c62e588250abe) (w 0x20843e48a6b1389 0x2c7c6c44833892e 0x1f6245fc2dd03b2 0x20cc45f888b20be)))) (q (q (q (w 0x20942e588311026 0x172a3e5c8250f96 0x157e40388250abe 0x38fa409cbc90511) (w 0x29ac41185dd02fa 0x125c410881f0f92 0xfcc18f882e9063 0x14b428b85290f8a)) (q (w 0x2fc42d2838b105a 0x1f5c3ef858f0352 0x14a660985e50d2a 0x20c42948c130fb1) (w 0x20942e5855f100e 0x467a294c7fd0f96 0x15fa2afc81f0bba 0x157e294855f0bca))) (q (q (w 0x21fc41085eb233d 0x14a63fe85290abe 0x1b622afc2b915b5 0x28bc411457fa316) (w 0x271c2af88148b97 0x207440f85cb0a86 0x304c403455f8762 0x1b64322857f0abe)) (q (w 0x320c090455f8a52 0x1f640348e9710ee 0x208404c88871bd2 0x1b62294c55f0a52) (w 0x2a9c294855f954a 0x5fc3d645298db2 0xd0c35e457f82ee 0x26fc2e745cb8d0a))))) (q (q (q (q (w 0x1984347869118a6 0xd643158d1f0d96 0x6a42f58d528c8b 0x20567d882f48f97) (w 0x2df240ec4f90d41 0x178c2e148218166 0x11c425a84aa8b87 0x209623c8d209047)) (q (w 0x120a416c62d1661 0x1e84400482f92ea 0x20ce009820a9063 0x33ea45fc1d11fd1) (w 0x106c8be48c38c02 0x5fc2b8491399de 0x24a60ee8b16924f 0x17442e7804d03f5))) (q (q (w 0xe3c2ee8bfa925f 0x25962898dd492a7 0x25ee42580991099 0x269608f8cbb07c1) (w 0xc402f82ad1fb1 0x26b608d81210596 0x200a4dfc0e90239 0x5cc80049c58132)) (q (w 0x286e0bc87ae93f7 0x13417b4a2d9002 0x28e65a589c4945f 0x1eda521c5532095) (w 0x260c5504a4980ca 0x13fc68e90ca94d7 0x23dc1be4a798a3e 0x157e2af8802952f)))) (q (q (q (w 0x4102550d11313fd 0x15d442d8adb9e4e 0x44ac5b990e90a3e 0x15d62af8aa114d6) (w 0x18c0d485e90419 0x2064431885f1052 0x356240cc7d10f6e 0x73c40c8ef319c6)) (q (w 0x15d454f810b05e6 0x43e240cc2c10016 0x2a94414c86f0bd2 0x216c40d886b0a3e) (w 0x15d42af88191056 0x325c555481995ce 0x29ae17982f50cca 0x12d47c380df1659))) (q (q (w 0x20a443540df88e2 0x437c06f882b1036 0x2064401851f154a 0x4822bac5750abe) (w 0x155430b481982d6 0x11c425a8f8718c6 0x15d44018965100a 0x15d653c855f8abe)) (q (w 0x3c9c2aa8ea707e5 0x3bcc27f842701be 0x157c4b28575096a 0x260c524881881bf) (w 0x42c83f44ff95ce 0x15d615c8e8f2082 0x157c06f84ff0fa1 0x2fc1a9815081bf)))))) (q (q (q (q (q (w 0xb0423c810b05e2 0x12b42bd90da86a7 0x260c2bb8fb10aaa 0x198c86c86a889ff) (w 0x13fe6f882f309fe 0x19ac6888aeb0d55 0x13fe4c184ff0cca 0xbae15f82eb152d)) (q (w 0xc3e1be830f11ed 0x93410c80510231 0xc3c555837905da 0x53c4c1816b0d52) (w 0xbac0748965084e 0x6dc00d82508233 0xbb486586a5001e 0x23dc1be83571556))) (q (q (w 0xd4c08681190d1a 0x38c27f8965084e 0x37c23e84270aea 0x38e21b864c8037) (w 0x44ca00dc01b0f8d 0x2b9c3dc898302d6 0x6c06f8b4b0fa6 0x4665a588048037)) (q (w 0x2a7c406414f81be 0x83a175c14f036f 0xc3e0e982ed976a 0x37c23e90e915b5) (w 0x27c21a9c14f0036 0x109e40484871ea2 0xd4c21389dd103d 0x53c00d80df0aaa)))) (q (q (q (w 0x148c1f9852709d2 0x43e43fe414f92ca 0xbac880814f16e6 0x26421a9c8090036) (w 0xe3c35784850c02 0xd4c880881f084f 0x6c0a782eb01be 0xd4e49283f2829f)) (q (w 0x1ff227fc903029d 0x15d60a7855f9542 0xb7408e8b7f041d 0xaa44c0461784f6) (w 0x120c23383810c2e 0x6c230bc6dd034e 0xb2c38986a58652 0xe2432e84650ebe))) (q (q (w 0x1b7424384830722 0x1f8e1f987e3082e 0x2fac30c8b2f1015 0x196416e8b7d1556) (w 0x121c2418c23070e 0x3aa436e81a1034e 0x165c4b287e30c2e 0x13fc293852309d2)) (q (w 0x37c5a5801b029e 0x43ec69d46178aea 0x171487d87d88fc7 0x31a40e9820f04b2) (w 0x2da4165875b00ae 0xe2432e865908ca 0x1b740d384870906 0x1f241f987c5082e))))) (q (q (q (q (w 0x185a3e4c47d0fc6 0x15d43f187c9167e 0x13fc27485230a4e 0x6c23e8965029e) (w 0x6e12e80df05d6 0x3b1a06fc42d07e5 0x53e25e819715aa 0x15447348d231e61)) (q (w 0x12f40cb814f0b0a 0x9762aa83f2829f 0x43a175c4571e61 0xcbc5d5410f8012) (w 0xef42e744ff864e 0x26f436745758c6e 0x3d1424f46179cee 0xc941bb47c99996))) (q (q (w 0x206e0be87e38506 0x3d5240fc55716e1 0x1232414ce77009a 0x20ae1f991470a3a) (w 0x29424c1c32b2245 0xfaa4dec1c71606 0x545b449f189da 0x48424384830062)) (q (w 0x2f9c7ce4a498236 0x36c6aa4a79943e 0x2a865ee8374952f 0x20ea56dc66b0955) (w 0x2132575c83d1696 0xafc6174b11802e 0x2c5e05b8110962b 0x68432b88c30b69)))) (q (q (q (w 0x230e19082cf0596 0x2c8e5a5809910b9 0x3ce2596c3210591 0x35123e5c7cb0cb2) (w 0x12f42c44b2f8c16 0x11a426a849e9663 0xfe61fe83f8967f 0x152a285c4010a15)) (q (w 0x155c4bf48d991b2 0x2d1e17088ae9683 0x42479b8d2f095d 0xf6a5a4c4b908e2) (w 0x23625b0ccef075a 0x107c4824b6f8c42 0x2e3e2338ef896ff 0x12ca5c9c4670905))) (q (q (w 0x10b41e34b95878e 0x2f2650e8482978f 0x30ea598c5571661 0x1a641654bd18686) (w 0x148424a46998cae 0x2fb62ab8aec97bb 0x2fc62a885110b09 0x2a5a607c60113a1)) (q (w 0x24e42d04a978a42 0x13a452c4c2389d2 0x13a44878492987b 0x316615c866c8927) (w 0x318e2348feb093d 0x363a5eec4c317b9 0x281c2e74c778aa2 0x17d4330868f0d22))))))))) (q (q (q (q (q (q (q (q (w 0x2ba2503cb010c56 0x325615c8b250092 0x2772484c1051211 0x252c4644caf8a0e) (w 0x163c8088cde99af 0x360c75c849099bf 0x29647e1449185b6 0x2a0e0bf8a8299df)) (q (w 0x1202685c4f91121 0x14244824d1191c6 0x1541e44d1789ea 0x13f42b943c980be) (w 0xef44164d1d888e 0x9141268e729a43 0xac0134245845a 0x2ac21980a0804f))) (q (q (w 0x10ce2a084a48057 0x12c24ccc99920fd 0x31f221dc4370876 0xef45574d2f80d2) (w 0x35c628e8d96955f 0x2b546b88bf107e5 0x90c11d83769b13 0x290602a8a409b4b)) (q (w 0x57a6e2c5930ba5 0xb3a6e3c0b70176 0x138c0a94dd5865a 0x37b6805856e89c7) (w 0x2cb26f7c319117d 0x17b47d74b2d855a 0x37ce82982e49be3 0xe62560cac1185d)))) (q (q (q (w 0x5cc1bb4dfb87ee 0x3c748564e09864e 0x15446ef4e1d965e 0x38fe28c848e9c3f) (w 0x2f72733c0d1091d 0x8dc1674bdd81a2 0x845264e6d8472 0x2f7469e813f091e)) (q (w 0x15ca737c18b0a42 0x1caa621c4f91886 0x40c2574e719946 0x14043f2848e9ce7) (w 0x36323f2c47d09d2 0x9dc04b4d8d8736 0x3a1621c80a284ef 0x330a747d1991919))) (q (q (w 0x365c1f94cc3831a 0x3bc44ce85849b2f 0x356e1e08d5a933b 0x22fa74bc1930155) (w 0x370c2c44e998566 0x2c5658a837c9b87 0x3ae61a183450661 0x3b36328862b0bfd)) (q (w 0x42b205fc2c3017d 0xfcc8a38ee78c1a 0x1e8c6e583c69e3b 0x9de21f82768f47) (w 0x10fe02f80550db5 0x3c9623884b90955 0x3cc673b88290789 0x197423388bf05cd))))) (q (q (q (q (w 0x22ae45b88aa9e7f 0x22aa75cc33f1d71 0x300a7a0c431085a 0x90453986090c4a) (w 0x33aa2d2c5a10b4a 0x35ec873460997d6 0x22ee45d904e9807 0x1af2675c3ed1be9)) (q (w 0xaa47324a199432 0x18c42ae897e9beb 0x3c2e78581b29e8b 0x3482519c3891465) (w 0x2a4c35e4d218bde 0x1ae421083da9527 0xdda7a6c5450886 0xd41dd4f8b82fa))) (q (q (w 0x15b21ddc3db07c6 0x332a7cec5450886 0x259c17d869d0946 0x12ba251c67d113a) (w 0x5f46874fb58782 0xb0408582f29a1f 0x2cce06a8b329f6f 0x3f66256853b0ae1)) (q (w 0xfca49ec0d11279 0x5c42514fdd8a3a 0x3ffe80886ba9fd3 0x3fa62b7817d1fd1) (w 0xdd26d5c53b1b55 0x5ec6cd50018472 0x2ff66528bfc9b37 0xe8a805c60d0829)))) (q (q (q (w 0x3952206c025081a 0x395632786c90d22 0x23fa489c4191225 0xbda806c1210026) (w 0x7c445985d50952 0x33a46fd44a98bea 0x64120859f0dd6 0x41cc13189f299d3)) (q (w 0x151c77f889d1526 0x19645de50238cfa 0x32c25dec4a5093e 0x1a4a658c3c5086a) (w 0x2e44ac447b88f6 0x256405b88968173 0x164c05c866d0616 0x350c11940b98572))) (q (q (w 0x1a4e05c859303ea 0x40fe34982b921d9 0x4344820c1c305b1 0x164c05c8693207e) (w 0x282c58740b98572 0x282c8204693838e 0x40fe15c85930386 0x164c0fc8ac50ba5)) (q (w 0x1a4c05c800f0572 0xfca349c2b90b26 0x19b423991471366 0xf1402582f70616) (w 0x350c11982b90b9a 0x18b4349859318a6 0x26ce0e3800e8b9b 0x41064d98a51001d)))))) (q (q (q (q (q (w 0x17342e981f983f2 0x173634985930172 0x2e42c981f90ba1 0x41020fcc5cd0d26) (w 0xf7a2e6c5930172 0x41f2349c0690bda 0xe7c64550418782 0x26cc2d84c8b801e)) (q (w 0x40fc11989ef1916 0xae42e985cf03ea 0x7e482085cd0172 0x27bc88b49b38b26) (w 0x71c2d8839f07e6 0x2e415c903f001e 0xef42c990410b9a 0x268205cc1f91366))) (q (q (w 0x17bc05c41f988ee 0x17365048aaa8173 0x2c2a4d0c1051615 0x2d2c3e949b3821a) (w 0x20c41644a098fa2 0x20c63c986ea8593 0x21ba585d1470b59 0x3a22645c8631696)) (q (w 0x25e2744c46509e2 0x1aec12c842509aa 0x33ec20083710d7a 0x40fe19089670cfa) (w 0x3822829c2bf1241 0x95c6265057850e 0x2f9c1bb83730d46 0xbec0f24c4d9abe)))) (q (q (q (w 0xd40198a4e83cb 0x2fbc02986da949f 0x42b47568b2ea0bb 0x10044bb4ead8c16) (w 0x19f44b3869f0dfa 0x109433e86a109aa 0x3aea37ecb35113a 0x2a5c3fe49778aae)) (q (w 0x15c42768c04952f 0xb9a602cf0d0ade 0x27ca3b7c2e50ede 0x312a4f9cf43173a) (w 0xfe437089d1071a 0xe363118ac70e56 0xc941b8823b0d3d 0xacc7ae90be9897))) (q (q (w 0x13942a3838d0932 0x2b8c1d8889d1706 0x224c234838c8933 0x12641a186b71ee6) (w 0xf6a1c6c3b115c6 0x1d6c20e86070726 0x27441fd8e488933 0x3df436d46b787f2)) (q (w 0x11ac4828499083a 0x332c252849f08d2 0x1cb43938f030f26 0x98c665446b8e56) (w 0x692571c89d0933 0x149c75d41a58b6e 0x26f606e89bc9707 0x290a598c1971661))))) (q (q (q (q (w 0x17bc4164a438d1e 0x31de23b8c76905b 0x3d02724c4791ce5 0x130c49e4e738aba) (w 0x27a62f389e8927b 0x3902465c5e51195 0x15744554e41820a 0x38763058e1c9157)) (q (w 0x34ba219c3ab0865 0xe3c6884d2f8bca 0x185e41486169a23 0x45b2550c33d1541) (w 0x36c5d640298052 0xf2603483c8975b 0x5a2786c5e11111 0x298432f48a7914e))) (q (q (w 0x2cd4705833701d2 0x203a530c4630cfa 0x3fec61b4f419696 0x152477f867d14c2) (w 0x2d2c4078463093e 0x298630090ac893f 0x192c2e88267125d 0x3bfe347917a925f)) (q (w 0x362a7aec5e31015 0x16e46654d8b8a2a 0x3bde1928ef68b73 0x19844e082670ba1) (w 0x3bfc74389b684cf 0x88a7bec5d90c56 0x194422b83a30042 0xa6c307871f0372)))) (q (q (q (w 0x17647be8d3b2296 0x12a430b91008e3f 0x178440544a98c56 0x1d2449584a90c2f) (w 0x11f400b871f092e 0x3df6883880a8953 0x15647be8f3116a9 0x27027bec017092e)) (q (w 0x2c043679101227e 0xb2282fc62b140e 0xb261568b4b0a2a 0x115c1f9868f0d91) (w 0x1f82836cf7d08a2 0x40c283ec80f1546 0x422e0d081bd11fe 0x34ec2ec906d1ca9))) (q (q (w 0x5c38f8f7d20be 0x2d2c83e4e5588fa 0xb244a8506d88c6 0x6fc818800f20da) (w 0x452c69d81a1037a 0x41b600b83f31fde 0x203a83ec5e10fe5 0x41f42318b4b1546)) (q (w 0x10340b350bf802e 0x37043338a0b0b62 0x176485f83090a2a 0x417c31883f32296) (w 0x395431982331efa 0x430600b847d0e3e 0x5940b3818b01c9 0x42fc1648ebb011e))))))) (q (q (q (q (q (q (w 0x6fc8369031001a 0xc2486081a1037a 0x3fbc8a58d3b1146 0x18cc4e082330952) (w 0x417c72a863107e6 0x5c23e871f1efa 0x11f438f8f7d1672 0x62c85f408f802e)) (q (w 0x19bc2c38581099a 0x417c0478457092e 0x5c23e871f1efa 0x102484585b481cb) (w 0x3fbc047860d01ca 0x3df482f8d3b2296 0x176423e871f0952 0x30dc32f408f802e))) (q (q (w 0x36e40de8e6a81cb 0x40ac7fc41678b26 0x5c2ec84630f92 0x7cc0178f410562) (w 0x125c10a88488593 0xea430f849e842b 0x165c2db8e151e32 0x1f242a3875a893f)) (q (w 0x3fec32f876b1e76 0x127c42384a98cfa 0x118c5a582150592 0x165c2db80170bb2) (w 0x118c254421583e6 0x3d042db80170bb2 0x85415681f30b2e 0x1ff40478811011e)))) (q (q (q (w 0x5c2ec847d02ce 0x17b400b41678012 0x59e0b387fb042b 0xb263ce905b1525) (w 0x59e00b816716a9 0x382c07280b11e35 0x24ec24183cb09e2 0x5c2f38ffb08c6)) (q (w 0x125c50187fe8797 0x164c0b380170bb2 0x5c2f687fb2292 0xf2a0b3c463218a) (w 0x16dc231902b0cfa 0x23c408416782ce 0x4234164408f82ce 0x2d2c047880e82cf))) (q (q (w 0x23e00b85e11016 0xcac7d9824111e1 0xf2e15291008593 0x127e33f84d50d41) (w 0x1b92254cb4b10bd 0x48402f80551702 0x23430a8414899b 0x1dae11b85a28cff)) (q (w 0x1f26006810b1729 0x2154425808f1099 0x280e5ef820a9277 0x332c2b68ac714f9) (w 0xbec1724a7d913a 0x34c16d42fd85fa 0x182c59e8af285b7 0x2f7e2ab8d8e972b))))) (q (q (q (q (w 0x24ba064c0c91b69 0x164c0e381bd13da 0x24be2f790ad1a8a 0x21824f6c5f71b25) (w 0x160a61bcb4b0132 0x2d622c1c4530aaa 0x369c6ee4d3b8aaa 0xfca6dac66307da)) (q (w 0x107c8144d3b9a76 0x107420d8cca9b73 0x1fac0d287f6883b 0x96c13185c8834b) (w 0xf846fd83de9c2b 0x161420285889cab 0x3c662f58f569cd7 0x22b62f181d91159))) (q (q (w 0x7dc2ea804704f1 0x19ac56840478bde 0xc452742799666 0x11cc2888d6e949f) (w 0x150c69f8f929667 0x30c8224d3f8762 0x3c6a6b7c2b901a6 0x121c241846508ce)) (q (w 0x40c23c8b189e77 0x2e043704b19897a 0x2e060b78bef18be 0x16609080590511) (w 0x1b7c370872f8e5e 0x3ac4b48b9d14de 0x35b4189832301de 0x4462191c17d1a1e)))) (q (q (q (w 0x2e041914f57a01a 0x3d0a191cd6d01de 0x30e40f187210f3a 0xcd41808eb51fbe) (w 0xc5461c89f29703 0x8e419f867d166a 0x3bc7ab82391702 0x2e144b48b9d1ada)) (q (w 0xc8c0be8d0f067e 0x2e062ed8bfa93e7 0x121c79c840116d1 0x140c5e14bfb871e) (w 0x1be477c4d0f89e2 0x119423383eb1c22 0x1740904f578cba 0x104c30e405d8236))) (q (q (w 0x3e3c7d9424f849e 0x55c2514f7d8c0a 0x13b426f856f12ce 0x150c57141578a86) (w 0x137e7f0879c8947 0x1cec21f916107c1 0x1e5e31487950f2e 0x2e9a571c78b0dd5)) (q (w 0x2fa41f14f8f82fa 0x294c172438b8716 0xe761ce849494a7 0x20c214bc2a1052d) (w 0x13341f544958e5a 0xfac3038fa69063 0x36947d94be98f26 0x27440f286a09fbf)))))) (q (q (q (q (q (w 0x17b460a4fe18cfa 0x3fee0448a629ff3 0x1b42814c5551c49 0x344e33184611a26) (w 0x18ac77f87a907e5 0x40c630d8b0a8f53 0xfaa82dc0cd2281 0x31342b9505f9226)) (q (w 0x23447a28b9a989b 0x95412c85c8a0db 0x1a722e4ce1506ea 0x422e27e856d07f6) (w 0x2fa2846c08b014d 0x32ec2e350bf8e5a 0x1974230865905ce 0x430619e86de9977))) (q (q (w 0x192a5c7c65d171d 0x2d1c56450c58c1a 0x3e6c64482e8968f 0x322619f81d90bc6) (w 0x2fa2867c04103fd 0x3bc37f50d19faa 0x3b7a869cf3b0dff 0x12127b1c0f31ec6)) (q (w 0x10e47e350d996d2 0x2b068888ac09f8f 0x436e0cb908711f6 0x2dca560c2a51581) (w 0x7445014b739206 0x2b4e2ac8ad29407 0x359a86ec5591479 0x346a86fc5110aa6)))) (q (q (q (w 0x27e268dc3f30a26 0x32b435d49f987fa 0x203a656c33f03b2 0x3ac67650e58132) (w 0x164c2f78d42a1d3 0x2fc625a8bf0a1db 0xc1a14ec29d0701 0xc1e34282b30686)) (q (w 0x12a287ac4fb10c9 0x403c47844a98132 0xe7628e839ca01f 0x1ff287cc1071f69) (w 0x49c13c4ae195c2 0xad474c42798256 0x43fe109848e9d33 0x271a883cac10709))) (q (q (w 0x1bac24351098b82 0x444e08c880ea217 0x445e4c18fc31a09 0x7fa891c68f07e5) (w 0x22c447f512b84da 0x3a841a180eb01de 0x992458c1d9131a 0x23e431181dd1502)) (q (w 0x40345bb4265868a 0x2ebe18c8bae91f3 0x44f60c885210b09 0xb9417e825b21a9) (w 0x96c85a513f85ce 0x42d615688c105ce 0x3dfa6efc55b1bbd 0x119400a83f701de))))) (q (q (q (q (w 0x46c2b9812108ce 0x13ec4d18a23146a 0x35a45454a2382e2 0xcb42808a589eff) (w 0xac47b74a599b42 0x450682684829edf 0x352a8acc5570e91 0x103c30e4b15962a)) (q (w 0x352e1968fb2881f 0x1f743e28ebf0fa1 0x45a619687e0a2c3 0x20148b6c08f1005) (w 0x2bbe57787fca2df 0x45ce439808f10cd 0x18046e9c3871ba5 0x1fb404787eaa2ef))) (q (q (w 0x45f62838c0ea2f7 0x462e020803f05e9 0x4636436808f10c1 0x193c326860d0bfd) (w 0x362625a8d88a31f 0x121c4fc84651889 0x1b7412181a90906 0x464633e8a170d42)) (q (w 0x464e0af84e302d1 0xd1a63dcc7b0ff9 0x90416747478e8e 0x467e1958fb3233b) (w 0xc6c0ab908b14f9 0x140433e8967065e 0xb6e0e082da82af 0x1faa18dcb791139)))) (q (q (q (w 0x355a53ec4f90a02 0x46ae1be84291a3e 0x21b248bc9171009 0x26440251ad986e) (w 0x46c65918868a35f 0x3ee28dac4a910d5 0x1c8c3a34fb989fa 0x455a8dbc89d0e8f)) (q (w 0xfca8abcf211ffa 0x40c41f9447b88f6 0x33ea818c9c10d1e 0x264487751bd8cae) (w 0x22aa4c8c84113ee 0x1cb2455c637077a 0x46f416550ef864a 0x21443e5884aa37b))) (q (q (w 0x470677883f2a37f 0x2bea8e1c1a91ba9 0x32d43f34afb8c56 0x291c1d5846aa38b) (w 0x471e3ad915688d7 0x17528e4c91d1ac9 0x200a2eac62d077a 0x203a8e5c321103a)) (q (w 0x394c40751cd93aa 0x32c16c4e539696 0x416c89442d9857a 0x14f48b2505b826e) (w 0x4596557894ea253 0x12928e7c3391dad 0x32f207bc0f70766 0x409c4cf80e9039e)))))))) (q (q (q (q (q (q (q (w 0xb9474c82e8997b 0x35de31b8d769d33 0x47465a585291005 0x14363f4850d1339) (w 0x37ba4cecf7f0ff9 0x13e46884def8656 0x38fa7bfc1a90bd6 0xb543fe4e3f88e6)) (q (w 0x474e27c880285ab 0x1ab28eac52910bd 0x47528ebc68b0a2e 0x3cc40251d59696) (w 0x3a2e19f8e8aa3b3 0x476e42683270fd9 0x413c8eec42511b1 0x212c5a5884ca3bf))) (q (q (w 0x30845f789daa3c3 0xcfc60c8f21170a 0x383e0e78e0e93b7 0x11ce239868b1ac5) (w 0x1fb223dc2c308f5 0xe2470851e38a02 0x479e3e58802a3cb 0x4840328ba50fc1)) (q (w 0x166434f51e982d6 0x5ac08d45998656 0x16240c58536a3d7 0xfb61f883ed0b02) (w 0x4302064c5210191 0x2c08745378672 0x43e8a3848c8017 0x26d4326860f0bfd)))) (q (q (q (w 0x274a4dac42d077a 0x274e364864d0cf6 0x6360c682a91b99 0x4e2249c4930ff9) (w 0x1ff26e6c0d10972 0x17c08e4b6596ca 0x162c2ac8cfea183 0x167c24351ed8b12)) (q (w 0x19642ce82cca3df 0x10c5e3459d8cb6 0x3f1c0448a570142 0x207462389d094af) (w 0x14fc33e84f90d6e 0x3f7c7fb4c478a8a 0x47c66e783f29fbf 0x1ff245dc33f1175))) (q (q (w 0x115c4a240db81b6 0x182c8a390ac928b 0x47d62a08c2ca3e7 0x1e8a44bc8970ff9) (w 0x1ff23d1c3f10ab6 0x447c16542bd857a 0xdcc1bb8257184e 0x47de276856ea23f)) (q (w 0x1ff22ccc65d0b31 0x3541ce4a299452 0x5c401439d8986 0xec42f08292a3f3) (w 0x22942e089888527 0x5bc6134e2f9c5e 0x33ec11b8e2ca3f7 0x369618e8da506ee))))) (q (q (q (q (w 0x2cc26b9c5f11ae5 0x7043fe4e2d9ce6 0x6d60da87fc8383 0x1ff2169c2d30ff9) (w 0x22543fe42d785ae 0x35e06b87fc912b 0x1ff244dc89b0ff9 0x31c3fe40d981b2)) (q (w 0x30e06187fc818f 0x1ff2065c0cb0ff9 0x3743fe40d381a6 0x6ee0dd87fc81bb) (w 0x1ff215cc2b90ff9 0xaec3fe42d185a2 0x6f60de87fc8577 0x1ff20e1c1c30ff9))) (q (q (w 0xb140e641c7838e 0x234e46987fc839b 0x1ff24ffc9ff0ff9 0x261c3fe499b9336) (w 0x2c9659287fc930f 0x1ff257ccaf90ff9 0x2c4c3fe4b1b9636 0x2b4656887fc9627)) (q (w 0x1ff2587cb0f0ff9 0x2c0c3fe4aff95fe 0x2d465a887fc9607 0x1ff24acc9590ff9) (w 0x323c3fe4c319862 0x243e48787fc991f 0x1ff2668ccd10ff9 0x327c3fe4b2b9656)))) (q (q (q (w 0x331e66387fc993f 0x1ff26b4cd690ff9 0x39143fe4db19b62 0x231e46387fc9c8b) (w 0x1ff271ece3d0ff9 0x1b9c3fe4e359c6a 0x244648887fc8dcf 0x1ff276ecedd0ff9)) (q (w 0x28143fe4d2d9a5a 0x3d267a487fc940b 0x1ff2832d0650ff9 0x41643fe4ab99572) (w 0x17ce2f987fca0b3 0x1ff2483c9070ff9 0x13643fe4b45968a 0x5660ac87fc89b3))) (q (q (w 0x1ff2473c8e70ff9 0x2b7c3fe4e959d2a 0x242e48587fc95bf 0x1ff2073c0e70ff9) (w 0x16cc3fe5197a32e 0x46168c287fc8b67 0x1ff239ec73d0ff9 0x26f43fe4bad975a)) (q (w 0x276162809c937b 0x1ff28ccc2c52331 0x12443fe4c5998b2 0x2f3e5e787fc8923) (w 0x1ff2484c9090ff9 0xb14747490d921a 0x325664a87fc858b 0x1ff205cc0b90ff9)))))) (q (q (q (q (q (w 0x350c3fe45cd8b9a 0x2cce59987fc9a87 0x1ff2497c92f0ff9 0x35bc3fe4cd599aa) (w 0x3a3e88387fc9adf 0x1ff286dd0db0ff9 0xb6c3fe42d985b2 0x9e613c87fc85b7)) (q (w 0x1ff2560cac10ff9 0x43b43fe4b7396e6 0x2e665cc87fca1db 0x36a23fecd730ff9) (w 0xcfc4b48b9d14de 0x252c74e4d7382de 0x4c5134397872e 0x2a9c430494b802a))) (q (q (w 0x12f43d1510790c6 0x410e0779042a3fb 0x19f435d91dd1139 0x10746dc83e0a3bb) (w 0x48065bb811ca3ff 0x2362816d02d059d 0x33401652039ac2 0x48160d182ce805b)) (q (w 0x3962903c5071791 0x6845ca520980ca 0x194420185b4a417 0xd646e144038c1a) (w 0x2a541f94dc38ab2 0x441c5a5886ca41b 0x1a4415d866ca41f 0x1cf6473873ca423)))) (q (q (q (w 0x43a909c2bb05ad 0x39ba087c4b508e2 0xc548774e6f8986 0x154c28a8ebaa1df) (w 0x299606a8a64a42b 0x1d6c6ec8f111fed 0x454c36d521782ee 0x2fbc19d872700a6)) (q (w 0x5dc6ec8f111e42 0x203c8b488a8a433 0x1b841dc8606a2d3 0x1b7c3958feb0f16) (w 0x77c15986b7158e 0x188c17482e50b82 0x178444e8b85166a 0x227427a8b6ea437))) (q (q (w 0x259a5b7c967166a 0x2dbe1938b6f0a12 0x40123b5c23b0ed5 0x384459a5005865a) (w 0x487e0c98d38a43b 0x4886347855b0d91 0x10243328f6b05ad 0x3dae4818af3172a)) (q (w 0x35647c38d991de5 0x1ffc00d8800a447 0xd041a2880f100e 0x35fc70f9146a44b) (w 0x489e23884b51de6 0x162414b903d0335 0x185422b864d0b02 0x175c25383bd07e6))))) (q (q (q (q (w 0x1b3c578822f0cc2 0x3bfc50391591602 0x2142253c5570c56 0x2a9c42a85e71e3a) (w 0xb9c30488f4940f 0x1fd2173c65d08ce 0x68c8484af1a2f6 0x2cc42028d669e3b)) (q (w 0x30746884b318aae 0xffc7ab4c1d871e 0x3fd26b3c483090e 0x3d5e37482cb063a) (w 0x33ec848c4010c0d 0x30128bdc3210d42 0x305c48252299946 0x48b61b7820aa457))) (q (q (w 0x48be12f82631319 0x3ea918c8f3027d 0x25ac1748039056a 0x1bcc0ec85e317ae) (w 0x1bce19f872714f6 0x3f347f681a92121 0x10a458a5091844e 0x48ce5b48f38962b)) (q (w 0x476688691d91079 0x2652517c04b145d 0x7de119800f03ee 0x1b2a67accf50b69) (w 0x150c47252359256 0x48de276873a91cb 0xdca0abc54302ad 0x3cc1a34fdf9fbe)))) (q (q (q (w 0x59c234874d0942 0x70416b416792f2 0x128622689268383 0x13b411d8c192455) (w 0x5f411f837709fa 0x19f4190896719f6 0x1d3629f91f68477 0x1b7c6518499127d)) (q (w 0x3e743c58791188a 0xbec121869b0c0e 0x207427c89d12116 0x5a224cc67d113a) (w 0x1ea2493c08501b2 0x8dc47847a98bde 0x48e620d8be8a457 0x349a91dc0b9125d))) (q (q (w 0x6845134d27897a 0x16b62d685af070e 0x289e0b787871ae5 0x12ec5588c77078d) (w 0xe2422383da8977 0x31de80083729563 0x12ac2c08db501bd 0x9548014d738cc6)) (q (w 0xfc425d4db5976a 0xbc79d44bb954e 0x400e3118b34a003 0x48f623c810b0965) (w 0x6c4232838916e9 0x1b7424184870032 0x263401b88c096eb 0x490632b8e2aa47f))))))) (q (q (q (q (q (q (w 0x2e3a530c38714c1 0x1cec3788a231c22 0x2e745374b8f88ca 0x121c1fb8a48a487) (w 0x49167a6875e9493 0x19ec3298d250d59 0x491e3298f4c9a4b 0x1214190846514e5)) (q (w 0x27a2539c24116d6 0x121a20cc3e30832 0x27bc762469b8d36 0x18ac5a688d10b2a) (w 0x31045a08c650be6 0x17b48934b4d8aae 0x248e29189229d8b 0x46640281191389))) (q (q (w 0x155416e91d923d5 0x12c2734c51f1cd2 0x39a45ac5127a332 0x13044064b598a3e) (w 0x2d6425a91af16b2 0x123c216912696b3 0x11c425a913d0b02 0x2643e985551f0e)) (q (w 0x46545ac8aa50fb6 0x53c48b4b598a3e 0x245a734c7c716b2 0x2032893c1b716b2) (w 0x13742a5513da312 0x200a26ec6bb0d7e 0x44441c24b5996b2 0x465689987aea313)))) (q (q (q (w 0x46248ccc16b0332 0x1bfc5fd51899cd2 0x23fc2ce81af0b42 0x46244048b55071e) (w 0x449c5ac84171cd2 0xfcc1e58e7896b3 0x11c425a89651056 0x39e470e8b548797)) (q (w 0x17642f687fb054a 0x20ac68d914a9057 0x17645ac82a51cf2 0x46d2415c5ed0ff6) (w 0x1fec41583cb087a 0x17645ac85ed0bce 0xfcc25d880c8797 0xa9473c8b590796))) (q (q (w 0x364c440443d8bb2 0x17ac21e87fa9057 0x10f61e585d91056 0x10f4415cec71205) (w 0x2a9448b443d96b2 0x2726c9c43d1a37 0x17743c088870986 0x322c437888107e6)) (q (w 0x17641528e791b26 0x2d641e5843d1056 0x17ac8ea886a8797 0x10f441583cb0ff6) (w 0x346c40643cb96b2 0x16742d0443d836e 0x240c3008809071e 0x2d6485d83cb0d5e))))) (q (q (q (q (w 0xfca1e5c9231006 0x488c40245a19ae2 0x10f41e580990bbb 0x10f606b88028797) (w 0x20122f5c3cb21b5 0x240c47084c10db2 0x198c6ac92230c22 0x20ae401851f0d56)) (q (w 0x198c2aa8aaf1ae5 0x238635586af134e 0x259412e4b5992ca 0xb5212ecb590a46) (w 0x2dc2564c8b857a 0x9741e584791916 0xefc56d82d49a37 0xf2c68d80e1001e))) (q (q (w 0xfcc293882b08fa 0x25945ac852304ba 0x6ec36040e18bd6 0x2bbc8958ee495b7) (w 0x182c2ff84290376 0xef4560864f0c9a 0x2400584b10876 0x9741f9845101c2)) (q (w 0xf2c54f85eb05ba 0x3865ac852312ca 0x169a12ec38f0fad 0x17648ca87d7071e) (w 0x1ec0d089df0442 0x2d9416988f71722 0x19943468601230a 0x1aac35791971652)))) (q (q (q (w 0x6440cc857b1d2a 0xf2c23e88fb02d6 0x10ee07085eb1056 0x97204ac0950465) (w 0x20ac2f5848721a6 0x444412ec41709d2 0xd9613a83648b4f 0xe043058c910c9a)) (q (w 0x15e42bd82dd0b4e 0xfcc12e8c0301c2 0x1aaa070c5230a26 0x97607086af1352) (w 0x5ac0cc87b10f8d 0x17ac12e8555147a 0x11f448b80e10876 0x2e1451340e19056))) (q (q (w 0x130433c425d9482 0x474408c8917101a 0xec485c4119900a 0x144e06b89588877) (w 0x2632291c0790a51 0x455a294c3451d62 0x397a2bccbef0dc2 0x15ee3af8bc30ea2)) (q (w 0x107431085490845 0x169e21791048847 0x3c1a2f5c1590ff5 0x13a44e945ff862a) (w 0x1d7e27c8a168ea3 0x1b523d8c33f207d 0xcc3b746d581d6 0x1c6436a8a4b023a)))))) (q (q (q (q (q (w 0x426a019d10f0e1e 0x20ea38cc3450592 0x43d43fb482b997e 0x291441d48f794fa) (w 0x219c5a588729353 0x174480a85d293bf 0x20ec047883c944f 0x12f42864a3d907e)) (q (w 0xce1568032948b 0x2ff25acce9f0af1 0x46c6a8805f16ee 0x6c41e4b918242) (w 0x2ed46284bfd81c2 0x1d6c1f58fdf21de 0x19f40bf844b0e9a 0x35c6b48af89807))) (q (q (w 0x4ec0218d4898a3 0x32fe25c80d7020e 0x35664028d1b98a2 0x4fa6b4c2230ff5) (w 0x201c0cb84bd15de 0x3a6b9c80501a6 0x201c25e81971dba 0x42fa6b9c8051ae6)) (q (w 0x14c43554d939daa 0x14c6258814319d6 0x21d270ec5e117ad 0x179c43b87fb0ffa) (w 0xb523fec5e10bda 0x6841694e698cd2 0x3ed4108866b1cf3 0x14403881310ff6)))) (q (q (q (w 0xa943fd4e9f820e 0x12141e6820c9d63 0xaac32e82d30342 0x1fec0ec8e1d05c6) (w 0x340c43c833711f6 0x84413d895c91f7 0x2b7c09a81a100a2 0xe12772c10711e6)) (q (w 0x4d4028821104f6 0x7244074fb5820e 0x11842418aa309d2 0x70c119830b0cda) (w 0xb4455a88750b26 0x3b943f781a11f6a 0x2bfc2f78a0a85a3 0x2da410284188617))) (q (q (w 0x19740d5850505c6 0xe3c79c8ab5090e 0xb44360830b10ea 0xcdc0178ee50fde) (w 0x21e43fe88fb10ee 0x6ae42e837f1a06 0x1fec03881f31cc5 0xdfc47d88770356)) (q (w 0x217468188790ffa 0x39a409884ae8357 0xf042eb804f0cce 0x31f43fd42d1820e) (w 0x1fea185c05100e2 0x387443a84af837a 0xc2c02783a9156a 0xaac169404f8342))))) (q (q (q (q (w 0x32743fd81d905c6 0x9a41688877009e 0x6ac4b6827504e6 0x1ff41bf8337020e) (w 0x13e42e8d0310f2 0x21d44ff81a11569 0x1ff4027883f0b9a 0xdfc42e8d0310f2)) (q (w 0x20146ac8d7311b6 0x3d8474f888a809f 0x1c43fd8051113a 0x9ec2f6889d1092) (w 0x1fec1bf8385066e 0x1c477e853b0aae 0x34f4083813d1c82 0x65c0a784bd101e))) (q (q (w 0x20146b9804f036e 0xc6c04d87c2809f 0x23cc53e856f0ada 0x9ec65f806d1a7a) (w 0x3c03987c28357 0x15bc2b6831b0136 0x6ac62891d304f6 0x2bbc00741ab9dba)) (q (w 0x3b740d5853b1dfa 0x4c4645800e8357 0xb520dbc1ab15de 0xc6c29d84b30cd6) (w 0x2d1429d901884eb 0x3b8c22687f90ada 0x9d443387c309f2 0x4ac0db806d0086)))) (q (q (w 0x9ec0d584b90262 0x23b477187ae8257 0x23da095c12b0326 0x460c7ec857308e2) (w 0x64c09381330d2a 0x4ac69c816b0312 0xb5a093c04f100a 0x6ae061812b857a)) (q (w 0x844577800f0342 0x33520dbc7fb00a2 0x14ec77e84b30262 0xf0c02181070ade) (w 0x6dc65f806d14fa 0x1fec10881a115be 0x13c402812700a2 0x24f)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,100065759912069),(11,66527433515093),(13,139103321989303),(17,2213848004917117108228),(19,990910679572848773),(20,990900230655549573),(21,7637744768020833730696),(22,59243416400322270162124933),(25,30831297996714905113403396),(35,71939609694261269792940167),(39,869278847165186100),(41,391835709717291015),(44,752682354924100121503320973317),(46,1842020079102066713),(53,257522661221307960915172458512),(64,9371648620262064889941),(65,38386900045998382567800838),(71,123703179010133),(72,108313439338637),(74,932347388990988431),(76,139102516093015),(78,1139537709519003701),(81,7674552683927042113669),(87,1270064574820999191),(92,127008962437172),(95,7748474768760792842387),(97,84122639949876),(99,86321663205428),(100,1013428677709635731),(101,117107988783156),(103,123708011634845),(105,84122639835188),(107,117108257234996),(108,86321663090740),(109,117108525670452),(110,117107988668468),(111,119860794851527),(112,139103321989175),(113,1062963875161890992),(114,302088200883787143912926838834),(115,1139536611148767284),(123,51682885427207),(124,69827377356839),(135,69219305198682468769243342),(137,117659959222405),(140,139103523578070),(147,477895635693901348966928924724),(148,1035933475532513344),(149,90169886793780),(161,1130522268155822230),(163,9187491944945446731924),(167,1139534415212847257),(171,38388006895679900590964765),(172,125906363686964),(174,12282232896),(176,67405731997284298554245260),(179,1416248422427171174350860178514279040777830425),(193,136346421878869),(198,7674768878700193783944),(210,47152682302493003382161436),(213,90170222338100),(218,95119098552372),(221,92919806599220),(222,125905424130100),(224,801735851360952372),(225,125905692565556),(227,125905155432500),(228,139102986289317),(230,1026915284114505781),(240,17531416839961858464342022),(242,32945590051500394952376348),(243,237713202851774116047855476780),(251,70126220951326327856840836),(252,1139534965237276850),(259,1819489987813892140),(265,117112150016204),(266,66526292647977),(274,68726724984883),(277,220455974060076),(285,4686035998006323879961),(287,572024227247915055),(290,1144041864137384101),(295,138554371768461),(302,38385793128747474153087001),(306,4685941425712012869679),(307,77078282337941882249027756),(309,1148555356685082799),(315,16040190086),(316,7859002109165579575348),(322,292766964148076561),(329,4686017986907825692697),(330,139102986444983),(331,12483698833),(334,869299193298288785),(347,10773348932546904498180),(348,12282388532),(349,12550823988),(350,12013690932),(354,4624924244112600370573806167687221),(355,51682885181459),(356,572025875844210733),(361,11946721332),(362,11946590260),(363,97867541938228),(364,117108995416116),(365,95118024548404),(371,17282053276055325211179728296827092996),(373,8302025743298578620569),(374,38387896246718663949074440),(382,33539064520726),(383,1270064577035599899),(386,727940178971597763232290635782),(387,571990141984759834),(390,140202632241307),(391,38387896246718663948828679),(397,7121235933955758202974),(401,4685909879623900176409),(408,19345063877848428137775132),(410,37478951172067865758367772),(421,1432213955031851062),(422,4648867771589467684908),(423,106115690905654),(424,563009332753956893),(425,139102852333725),(434,1144045709810942134),(453,563007134804582408),(454,314474553005995162341541863468),(458,68726255427661),(459,55531041890309),(462,1013427027905290373),(476,468429891281559557),(477,98531291680774055686422596),(481,85771571437601),(484,31435871780660138572193801),(485,1139534413735321653),(487,1144040757646008425),(501,224306412503116),(502,623989790068512244248981659801),(508,57180846399558),(513,1044961021390094500),(515,1044961022799651021),(518,14228693133),(519,1135037413527888044),(524,36573843421020161032355848),(526,69827377635407),(529,4686036001306335371334),(531,1139531658983940181),(532,12953567401),(533,106115355615377),(537,53332153065494),(541,77077211823232328862720041),(542,84122639433780),(543,218254735982601),(546,436900846203306001),(549,563003284902903825),(565,11602063208964857975671800951727438177526618636332),(567,15052948535398095282194),(569,9335092958719735668914),(573,1017926779175133331),(584,8597155632980245512244),(585,7859258839083149664308),(586,4021840605968463151148),(588,4686035999657739141205),(590,12281446433),(591,68725852823612),(592,53332622712849),(593,572025878663061551),(595,631419243803629897687973953687),(596,1139536058171293783),(599,125905154768936),(603,977398225181523992),(605,136904298946775),(614,224853819129881),(620,1040432130579152948),(622,105785695184723516353790014),(623,1652882090032988199),(625,121508518387858),(626,463918594536169494),(631,8486529200182671515712),(639,4649142491166938611741),(645,32946770778245046251143196),(646,557140121031331022552951160860),(647,33249297426088228964261943),(649,117110270533684),(657,76472970765273749857050711),(660,572024226576769071),(663,139103053660317),(664,5152358504695218550351258499383446),(665,1135030266232471708),(666,8412688192241069621380),(667,1751935993403334700),(668,1035911485299957784),(678,38085000704551694606196761),(679,4649007398023202455628),(687,1139536612759625780),(698,9408884439714182652111),(699,8302003222551192674454),(700,314456416978594864540265103366),(701,2109618215805171263175116624281616),(703,702640713217089569),(705,68010194893611054184792209),(712,1148544911861424294),(716,563017029201076269),(717,37782953708079925550268453),(718,55531981676597),(720,8302016736649616670880),(722,21104009726730516808828613063193690170),(723,129757339050160),(726,8707908163813706997813),(729,584376917884796161216939851828),(732,38388006931717495716503634),(735,37480242601799905253564444),(737,4464607518428148318249),(740,3837386676580475330592),(741,69825297080375),(742,1031430430359216180),(746,1044962121573064870),(750,139103322153046),(757,125906362728488),(761,9408979010356273111092),(766,2039977),(767,68723839295541),(772,3837386691972967055367),(779,15436030057),(798,554003234286264407),(799,17114833089),(801,140203370487985),(802,1148545463832027319),(824,136904768757973),(827,136904567349401),(828,16711876777),(831,8117504253867792375965),(835,391858251249393671),(841,544974042382540825),(843,270245116848054277),(844,68727731888181),(845,563009882509836349),(850,722987208338893936035987955716),(857,4685972948162437439538),(858,4686035998007800537120),(859,572025879132741702),(864,11007066164),(873,213856219611140),(874,1751930493294796804),(875,216055242866692),(876,139104865656919),(877,218254266122244),(878,50583239565348),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,7748326147773932134452),(884,4362559541),(885,1639370194458026028),(886,7822243731756700311687),(887,3186967),(889,1416262035217067225583749476978046786330763288),(891,16980476083),(892,3350807),(893,3186971),(894,4686036000755103023164),(895,3691192327),(896,3318043),(897,3350811),(901,3318049),(902,3350817),(904,106113677393948),(905,3252517),(907,3350821),(908,14905541237433698803765),(910,3252519),(911,9408852904067873054825),(912,3350823),(913,216057927548972),(914,14646976032994075500562),(915,217707194990636),(916,68725986992210),(917,222105241501740),(918,224854020571180),(919,960656281524044007686373842949),(921,121332028120386471392262094857),(922,3285297),(924,3350833),(925,216060075294796),(926,9408879909722450460724),(928,37479061866046405432672284),(929,3350845),(930,3187007),(931,2361467000100808409132),(932,140202632208556),(933,106113610711092),(934,572025878663094304),(935,1040437629076996246),(936,77077802650532322905292925),(937,3318085),(940,3252551),(941,222657145061452),(942,14647120165776485146642),(943,68726725288021),(944,14757823148216879308818),(945,218259904036963),(946,224307217989731),(947,631406847849362325410199158806),(948,3318097),(949,468429893160804397),(950,140204511649982),(951,88859811125191751070040070),(952,684616420914888728),(953,1026906485068472348),(954,123705863938112),(955,110016861721360227189096492),(956,3318109),(958,8781695141208057888974),(959,3318111),(960,139102919524565),(961,4685909891720541560857),(962,1026926276277772352),(963,1823975442948964358),(964,66498890031626626754723972),(966,70126220505415531740192793),(971,2555858464184223903071264458350610),(972,140204712665257),(975,140202833862860),(976,1134992872366907445),(977,1148544363515281623),(978,2213848004917117394950),(979,14905424110857367175174),(980,1148544913942257870),(984,4686036000755102965813),(996,69521425950599287018021011),(997,55531041890345),(1009,562985690569449504),(1010,534854480019500388186961190964),(1033,2140043014223769698320),(1034,8486430124843791212694),(1035,571992890830880815),(1036,10804731912),(1037,4612122903328390979609),(1038,563017030140862524),(1039,1148557008301646014),(1040,3173213809135472132100),(1041,1013431976379195590),(1042,69521536635570073923379337),(1043,69518842983032871031676961),(1044,140203236565127),(1045,9298113876332685008950),(1046,127008962633926),(1047,50583239622709),(1048,3320765255823787294745),(1049,3837138962656239099909),(1050,1148518514588811287),(1051,1035875746742345753),(1097,56631157776466),(1098,95118292983860),(1099,104465886789684),(1100,110016824845891427021455428),(1101,92919269728308),(1102,69827377741886),(1103,572010484829167671),(1104,463906499438460975),(1105,140200686117036),(1106,69825297276990),(1107,66498188870676753547427984),(1108,4026982453),(1109,1148544913069760719),(1110,4464575975085928947734),(1111,56631157776406),(1112,4685936895723972141081),(1113,1071984270166614182),(1114,47832447057945),(1115,140203706269907),(1116,1148518522240204950),(1117,572017630178107414),(1118,51682885394454),(1119,17531453724441157293981700),(1120,34088551882774),(1121,8560320682276428455989),(1122,6174728277),(1123,84122639843380),(1124,35737685082141),(1125,463918594938707993),(1126,2662693),(1127,495453140528439366),(1128,17114833116),(1129,8117540287063797211188),(1130,140204712960220),(1131,8265100717856723771444),(1132,3542202753600629358668),(1133,106113677860960),(1134,7969862718693315772512),(1135,7969682573058013659200),(1136,9335065932174102036695),(1137,468429892288667684),(1138,572017632325853206),(1139,9408699765737355640884),(1140,17114833132),(1141,572024229194113079),(1142,106113677860892),(1143,88521223381056),(1144,32989040255012),(1145,86321931657268),(1146,3172948079714691497988),(1147,1135023664799686749),(1148,14646962521644095184919),(1150,8301958166211403686042),(1151,3691421732),(1152,9150274193224595308596),(1153,16980418780),(1154,3320765255823988736044),(1155,9408839381174766108724),(1156,824251650810110004),(1157,10537295924),(1158,14295392308),(1159,117107988676660),(1160,990910129816936500),(1161,468430991934496847),(1162,57181383073797),(1163,16980295892),(1164,105015239254048),(1165,1139528917520195737),(1166,121510330744989),(1167,15089679859869974413318),(1168,105015844151461),(1169,16980385997),(1170,16980222109),(1171,8117288054693976645684),(1172,4058752127208975163439),(1173,140200551833772),(1174,9297843613625530097688),(1175,71939794170730649035915316),(1176,7822144650911939199040),(1177,1044941227764777096),(1178,725165861937872960),(1179,88520954478620),(1180,16980344941),(1181,9150598488138068787264),(1182,8301994186211859808392),(1183,69825498669118),(1184,7969961814377993674887),(1185,1139534415481462938),(1186,1139534415682797773),(1187,100616455241779),(1188,1139532215585702045),(1189,46732801024005),(1190,1144045712428294318),(1191,8043753310768959438996),(1192,75566055071188231870718099),(1193,59380540940373),(1194,118207768879236),(1195,84122774044758),(1196,12282134580),(1197,100615582834820),(1198,106114684526745),(1199,563017030140600349),(1200,55529364168745),(1201,117108257235078),(1202,16980386011),(1203,69827377725500),(1204,571992890495336480),(1205,571992890495352870),(1206,106114617499808),(1207,707149264137011332),(1208,86321931657350),(1209,7969714102104837128325),(1210,5570527285),(1211,9408852908468738433169),(1212,4095636601008770613294),(1213,9335016377178527531072),(1214,38387195238940657437827113),(1215,140204713033950),(1216,83572547723273),(1217,562979093835259945),(1218,3837377660034230853670),(1219,100616321007668),(1220,572010484829143110),(1221,1139534964633067667),(1222,34088551882790),(1223,463926291520200745),(1224,8412535012124344885302),(1225,468429892288651341),(1226,1044962122311000230),(1227,6752183906659956334624),(1228,869295345074798742),(1229,100615851122740),(1230,7969961830870332522548),(1231,571992890495377446),(1232,1040432131183157383),(1233,53332018872349),(1234,549710364953614057675222622216),(1235,139104127500494),(1236,7822239228153448603702),(1237,12953510048),(1238,387342556859727897),(1239,1026926273861558336),(1240,105007051874342),(1241,1040449723704950919),(1242,5030626907058704307453291515977896),(1243,130857454665901),(1244,136904768676053),(1245,9408974512256620175567),(1246,1044961021926613044),(1247,10133643272),(1248,140204578291884),(1249,562985691106377760),(1250,139096341798996),(1251,4685909891719534927897),(1252,1071984268556165296),(1253,83015275585544),(1254,454892702174330905),(1255,55531511914578),(1256,69827377856604),(1257,77077802650525173931810908),(1258,68723839262773),(1259,68725651284021),(1260,4686035998007666155573),(1261,314474551308673998739841744921),(1262,6778749013),(1263,1144053407936053374),(1264,106115691372721),(1265,9298230997419579277484),(1266,454902049835130905),(1267,70126147164337935236169813),(1268,544991085953859592),(1269,454910296306556953),(1270,136904567431383),(1271,1017933926738911410),(1272,15053106167432971141196),(1273,38387158345440414719606809),(1274,10133700633),(1275,1026920776303419446),(1276,68727664648261),(1277,292763115588919313),(1278,125358554259621),(1279,12282265652),(1280,468400752277372953),(1281,3837170492802037260324),(1282,90169148489780),(1283,69823509822540955417124928),(1284,1139528367697231896),(1285,8560320698774942154901),(1286,137997098778716),(1287,53332488495121),(1288,553978492522766369),(1289,1126024165750956179),(1290,4058752127206357917734),(1291,68726725247061),(1292,38387379737914290452594750),(1293,79169199546393),(1294,68725651431484),(1295,563000536661000252),(1296,105565935550637),(1297,436895896790343705),(1298,1139538264443338916),(1299,77077581330138584218648710),(1300,12282011700),(1301,8707655931444088512657),(1302,105562780213273),(1303,896320791733747847),(1304,69825297104947),(1305,53332018872397),(1306,436900846605959197),(1307,563003286043729945),(1308,16979533911),(1309,70126220757660545743331415),(1310,7896161326732369723446),(1311,122602056810528),(1312,30238717452295),(1313,1148541614736023735),(1314,557140120994437534405532057628),(1315,38387896237737305700835372),(1316,3394583760066339667993),(1317,30240126844950),(1318,117112149426308),(1319,47832446869511),(1320,8560320698775009263749),(1321,391851654649405462),(1322,22542136057878),(1323,69520577224711166858862737),(1324,68725986730013),(1325,68725651243061),(1326,5132006768635977921441615959269429),(1327,463918594066292761),(1328,127008961830981),(1329,7674624745369370738828),(1330,8449599696438547390597),(1331,2751725593),(1332,7969817682696907849860),(1333,1139516820879098006),(1334,1126024165952250003),(1335,1819489987679600669),(1336,8523260544995784310824),(1337,269896621115914097256099651621),(1338,720660062952030231),(1339,136904768659609),(1340,2535529008627654552108231844962350),(1341,4095636594410358423596),(1342,954848891298914397),(1343,999917878962200726),(1344,468430989786751023),(1345,436884902009708561),(1346,7084252354570109820981),(1347,1013431975908450337),(1348,140202699579488),(1349,972895731307806868),(1350,292766964349378585),(1351,562985690770677785),(1352,959350843269857414),(1353,13503588686185123004494),(1354,130857454641328),(1355,1013428127953821748),(1356,7822122132367738052740),(1357,2040037),(1358,140200685863057),(1359,16711950551),(1360,292764215503224854),(1361,68725181661213),(1362,16711950549),(1363,2040039),(1364,139650863194285),(1365,106115691372716),(1366,117657945956485),(1367,8523409190731657134287),(1368,468427693265363014),(1369,972895730301067411),(1371,118209782145156),(1372,9408852893621170634804),(1373,9408965501208202059959),(1374,12953428128),(1375,29319845718424221232062489),(1376,139101174374452),(1377,123708011577501),(1378,109413689344135),(1379,38387490413869084560539692),(1380,468430992404308006),(1381,12953509921),(1382,9408884439714383716527),(1383,972869339471618183),(1384,7969795168547397214260),(1385,1148541614534811808),(1386,1013428677844263072),(1387,8302021240249377882269),(1388,69823804758733514997424190),(1389,92918665748532),(1390,972865490711134341),(1391,90170490822708),(1392,16845537332),(1393,1747456585514917932),(1394,896273507364388902),(1395,123708011634833),(1396,1148524020133937318),(1397,1139528367697477686),(1398,1013431976379195542),(1399,9195003956),(1400,9150598488138068492316),(1401,16980590821),(1402,56630687973398),(1403,1067410293070004260),(1404,968391031027605556),(1405,140203236548798),(1406,9408911461310067622054),(1407,15235055668),(1408,140204511650014),(1409,124805576818740),(1410,1139534415280054432),(1411,127008962560166),(1412,468427692124217361),(1413,71335183677961896652873934),(1414,495453140528324646),(1415,1031422181135917108),(1416,7896071221203576725568),(1417,100617059221556),(1418,126456790761655),(1419,963853893275656326),(1420,1148541614467260563),(1421,1148518521837371444),(1422,544992186539229222),(1423,56631627538470),(1424,139104060407931),(1425,1139533859148005463),(1426,1148524020133707828),(1427,140203706032305),(1428,954848893111279751),(1429,104465886666804),(1430,562985691240636452),(1431,139103724937380),(1432,77077323008161509956657305),(1433,1013430326977044532),(1434,69827377872958),(1435,9297978754048064987190),(1436,140202632265900),(1437,9298194926832661831741),(1438,1130533264211607716),(1439,51133398310982),(1440,1148557009174143191),(1441,125355601207437),(1442,97867072217140),(1443,3837386689776091390007),(1444,8486470664936548933766),(1445,16979255381),(1446,77078356079878331449212980),(1447,28413077566733106960080900),(1448,824251650474549300),(1449,1144039658134380649),(1450,15301812329),(1451,1026920778719633462),(1452,21103604058719614348968641140684431378),(1453,1148541614803321039),(1454,139104060350621),(1455,1148524019664150688),(1456,468430992672677956),(1457,7047444454062500708488),(1458,11946467380),(1459,123153691631701),(1460,3136320334185749331972),(1461,46733808074805),(1462,16711868629),(1463,314474552710811219017844899869),(1464,140204712902846),(1465,139102986240052),(1466,30226540074124144762257448),(1467,1787959290313760772),(1468,106114684551231),(1469,495452590638030889),(1470,3173083187703512612868),(1471,28715308972093318854197292),(1472,544994935452770372),(1473,1139534415682314385),(1474,34088551653395),(1475,53332421550148),(1476,572010485097168925),(1477,572010485097603104),(1478,76469022657601430123618345),(1479,21103462039768473187642116909790756893),(1480,4685909874124798533657),(1481,6174711827),(1482,139103590449316),(1483,3837386691973973729321),(1484,8117540287063797243956),(1485,139103053717710),(1486,69822679752751),(1487,454910296977645593),(1488,391843407506776071),(1489,85768416796697),(1490,106113677893648),(1491,563003285440167968),(1492,175375997321260),(1493,4648867771589669011500),(1494,68916889244785385506316340),(1495,68725651234869),(1496,68725651234845),(1497,30224768984008543076139012),(1498,69827176046639),(1499,69825296998447),(1500,4058752127205888040982),(1501,17114833069),(1502,727940178971566247381821734952),(1503,8707800048278948495422),(1504,7932919676104843198518),(1505,3542180230654153293840),(1506,1148557008771539137),(1507,126457864577158),(1508,68725651447868),(1509,2361444477154332344336),(1510,314456114820962973672685223952),(1511,8117526774614708133940),(1512,69826370822199),(1513,10847144930335655264275),(1514,140200686051504),(1515,3837386676580274069545),(1516,222852783928976735628062687248),(1517,1013430876934242449),(1518,1013427027301343385),(1519,9408852906269715611783),(1520,22542136057873),(1521,68725651152941),(1522,563007134804648013),(1523,68725651284027),(1524,123315045737117300424278060),(1525,468430992672219143),(1526,1148541614467752086),(1527,22542136057861),(1528,1013430327111753888),(1529,140204712886445),(1530,468430992672809039),(1531,105007051849766),(1532,1148545463832150192),(1533,4021845118365525393412),(1534,1139534415145738326),(1535,499956738612125704),(1536,100061396934681),(1537,4686035998007196393489),(1538,37782510954677715259981856),(1539,69825297129531),(1540,9408307908583805607961),(1541,140203236507838),(1542,1787976884513071108),(1543,130300651741276),(1544,990910129817288852),(1545,53330676359193),(1546,468418346409599001),(1547,572024229395554336),(1548,572025876515348512),(1549,108312969494662),(1550,4612154448319676391460),(1551,468427692124086289),(1552,247720521641435143),(1553,9334520931190194282564),(1554,1148555359436914878),(1555,35737685041184),(1556,752158315597078536),(1557,122604070346814),(1558,53332622827552),(1559,12953534641),(1560,8117535783463230349364),(1561,105559626096665),(1562,105011884277854),(1563,1139537157682937943),(1564,572024229395554366),(1565,69826370846779),(1566,121504423968819),(1567,5963285945831363350983996258435077),(1568,140204712927439),(1569,563003285440143392),(1570,4021840617514677665836),(1571,314474552747722727613100892230),(1572,4021840617514879008812),(1573,563017027993190445),(1574,309514329667076999896604573728),(1575,1819489987478298665),(1577,1044962122311065775),(1578,140202632290487),(1579,106115154444463),(1580,1126024165750923316),(1581,4648863265240792809516),(1582,614085967522769794793001386134),(1583,14905261975772418277405),(1584,1148548762098712766),(1585,563009333156831302),(1586,140204712902839),(1587,999917329072046230),(1588,1819487788119474205),(1589,85768417058849),(1590,314465183056012789434441646124),(1591,50583642480708),(1592,1139540462862188716),(1593,19647184611749197334495236),(1594,140202632290476),(1595,35738289020960),(1596,468430992873914404),(1597,117110270566452),(1599,34088820334614),(1600,116004651442244),(1601,8486204919017993150497),(1602,549710364954037452123342520454),(1603,999917878961684551),(1604,4503229787092090940668270696914985),(1605,9933316148),(1606,8412688192243149996164),(1607,1026939476591665204),(1608,16980418747),(1609,572025878461554743),(1610,1148524020133584948),(1611,16980590765),(1612,139104999653550),(1613,67103352950441142543122578),(1615,76775202125618309193973812),(1616,121502545199136),(1617,1824027674583752780),(1618,1783495277937418316),(1619,70126220825214540153864254),(1620,34088820334630),(1621,53332018831392),(1622,4685968447310448222249),(1623,68726255427613),(1624,9408965495159814340742),(1625,563003286044188704),(1626,563003286044024861),(1627,954842292349993041),(1628,999917328870326343),(1629,67103315556994605969236006),(1630,4706091023448653364388929567383605),(1631,968391028141776948),(1632,106113610530832),(1633,12953297041),(1634,6509895705),(1635,564554461311932927381062451252),(1636,3837386668332997222436),(1637,69827377872990),(1638,8117490718327281189009),(1639,140204712829133),(1640,117109935022132),(1641,139102516387892),(1643,382843356084346909),(1644,139650796011693),(1645,468427692862636064),(1646,369324308247527443),(1647,3837386693622905561120),(1648,563007134804754509),(1649,130307430326404),(1650,109406776229896),(1651,3837386691975785865248),(1652,490938544308133925),(1653,139653010940109),(1654,2089231806845254059076751080964100),(1655,4612140932571314167849),(1656,38084963802053049397657676),(1657,9408902454662783434928),(1658,70126147029229946415054908),(1659,572025878662783005),(1660,5172564151737207253092909745405990),(1661,563017030878896181),(1662,131407076188294),(1663,123709890928846),(1664,119859250946199),(1665,16711868569),(1666,4021840609816753848364),(1667,53332622442513),(1668,53332622385169),(1669,9372080965826292457557),(1670,436900846606229533),(1671,37782474056700813969571856),(1672,468429892758446116),(1673,9408911450314413629510),(1674,16711950489),(1675,37782363308667531545640989),(1676,139105000005852),(1677,118211795427380),(1678,68725986926624),(1679,140203236270257),(1680,127008962699471),(1681,123709689569486),(1682,9335043360841999884356),(1683,8302034750498168823961),(1684,16979959931),(1685,16980345005),(1686,7969714099905276977204),(1687,463901000940683289),(1688,69521204589670402033369222),(1689,1035946675980648595),(1690,16711983320),(1691,140200685961376),(1692,17114341536),(1693,8302025744948584440012),(1694,972865490711117959),(1695,6752080345311889596503),(1696,55313042283380487756718167),(1697,1044961022799355956),(1698,129757876101284),(1699,5903665252851260727429),(1700,972895731307823254),(1701,572025879400980509),(1702,4575283472122610548773),(1703,1842020078028251140),(1704,53331481591837),(1705,468429893161099300),(1706,1013430876867567764),(1707,1035925232349929606),(1709,8523368657785120546951),(1710,563003285842878496),(1711,563000535318634528),(1712,6376087637),(1713,1126026915805282482),(1714,990910679573217413),(1715,2576135918400793430707230954848280),(1716,1044931881580167208),(1717,819734300642713609),(1718,53330676228118),(1719,896316941429547060),(1720,1013428677710028960),(1722,123709689569484),(1723,1148544913673674942),(1724,140202833731774),(1725,1148557008569901247),(1726,66498889792906709446082693),(1727,972895731106570390),(1728,76775054668777454925660310),(1729,972894631594926228),(1730,9408879927867479834831),(1731,436884902143926289),(1732,123709488275616),(1733,8302034752697057943709),(1734,8449622214436684669076),(1735,999917878962176135),(1736,8191327264457945718919),(1737,2535603288052326241976796079046700),(1738,972895731106242695),(1739,8302025744948584366240),(1740,139104127328388),(1741,53327991848977),(1742,4686035998007800373303),(1743,35737819324445),(1744,68723033915421),(1745,292768063793995808),(1746,562985691106353184),(1747,1130525566757953671),(1748,292768064666312729),(1749,8302025743848334164063),(1750,68723168157725),(1751,17114833125),(1752,968358592548855860),(1753,9408852908468806017232),(1754,4685968447862754123823),(1755,8302007728900203028615),(1756,69827377619015),(1757,7969714099905612644361),(1758,7969714099905477402633),(1759,571992890830938160),(1760,9408852908469007302810),(1761,77077323008157111104757920),(1762,1044962122512515238),(1763,720662262176702604),(1764,571992890495352854),(1765,999919528296767623),(1766,7933059306387204677782),(1767,7563957791726800871560),(1768,5903665253400882323589),(1769,1062977070776754213),(1770,68723033800733),(1771,1117020816129425449),(1772,436884902144081949),(1773,1148545462288638128),(1774,69521425955105635693084806),(1775,1148538315999994006),(1776,8302007697010741919892),(1777,563009333223759925),(1778,906210194384796718875747663942),(1779,136904298537113),(1780,16711852185),(1781,1148524020133838998),(1782,123314012683421475182051360),(1783,309503447969474753250602401796),(1784,544961945942655001),(1785,38083524775852071021019158),(1786,106115624050833),(1787,139105000063069),(1788,8781713156154913759408),(1789,11953940565911451246596),(1790,125350500278354),(1791,68725986992196),(1792,4612122903329531928601),(1793,423386197419933718),(1794,8301958157414907936913),(1795,122602459422802),(1796,562985690770677777),(1797,47834460635158),(1798,4058752127206894788649),(1799,1148545463832068135),(1800,38386715538020300621275180),(1801,138544975421525),(1802,468430990793498671),(1803,79171347292193),(1804,83569393803297),(1805,563003285440069692),(1807,1013430327178879126),(1808,563017029805056045),(1809,463918596079673369),(1810,8302034750497363517593),(1811,1764713253186938012756388855562244),(1812,563000534983090213),(1813,563000534513369133),(1814,77077323008161510090875033),(1815,38387195238944507204976679),(1816,56630687997974),(1817,121504558719036),(1818,117109934989364),(1819,968374537145360519),(1820,9408852905718818726041),(1821,562985691710226461),(1822,8560050449807722979380),(1823,986407079945412756),(1824,7969961814378463568007),(1825,17114833101),(1826,9335065929424986906676),(1827,140204712976574),(1828,972895730300821651),(1829,140200484135007),(1830,1130525566690705558),(1831,77077802650529023699435670),(1832,572025879535558743),(1833,6510272597),(1834,97926828761958441661038596),(1835,999917328870719511),(1836,15944596463624),(1837,9408911461860494532791),(1838,122606351818844),(1839,97926828761958442332684358),(1840,2109618216107587199033608698953798),(1842,869299193499590801),(1843,8117540287063797244057),(1845,1013431976446238880),(1846,3557171245),(1847,1013427024684064916),(1848,38386973868998525884678188),(1849,1148536666665394383),(1850,116561924366501),(1851,140203236565190),(1852,11945803813),(1853,1013431976445812881),(1854,1139534415213011092),(1855,1148549310646378630),(1856,544996034964398118),(1857,544992186538844167),(1858,62871780468309880617443461),(1859,15101280465),(1860,563001636575420442),(1861,4685765758937326624785),(1862,55529028624425),(1863,139101174235188),(1864,1837521980522930254),(1865,139103590686877),(1866,139102986076212),(1867,62871263855890825760309384),(1868,2287643987311497232388),(1869,314469716896762211421487816748),(1870,55528894382085),(1872,463901001746030614),(1873,572025878663061566),(1874,55531511930965),(1875,16980222149),(1876,2751668246),(1877,47832447131673),(1878,1139537714687484116),(1879,56630687506451),(1880,12953460776),(1881,121332028120386467543837097988),(1882,33539064520742),(1883,60480052568151),(1884,38385719337267581029810204),(1885,1013431976714281105),(1886,495453140528414807),(1887,68725181423645),(1888,544757998046166471821327204422),(1889,47832447000584),(1890,544961945942671367),(1891,139103322218702),(1892,1148541614467260561),(1893,6644531285),(1894,631424382254966689310895898792),(1895,4649011904371877331020),(1896,1148538315932745878),(1897,47832447107091),(1898,563017029335531597),(1899,562985691710447648),(1900,722988418703555085364703068164),(1901,14315123789751604518916),(1902,7969961801733610037300),(1903,423386197419933721),(1904,8301994206003068993669),(1905,68725986533393),(1907,127008962617540),(1908,139652338819167),(1909,85770296369245),(1910,702630267856863264),(1911,9408852905719624155286),(1912,1013431975707672733),(1913,1139534415213011140),(1914,563017029805154349),(1915,562985690569318417),(1916,84023517582450822507331602),(1917,999917878961823879),(1918,999917878961578119),(1919,140203236532443),(1920,572017629976780822),(1921,38386900045993434027507756),(1922,544991085618315332),(1923,4027015221),(1924,123709689569425),(1925,88255274563533723457126437),(1926,1135033558257049705),(1927,76473044561290229835415580),(1928,292758717542432797),(1929,1144037465621504206),(1930,468430992672366599),(1931,8781695141205171814550),(1932,454892702644117512),(1933,3320796782121629925382),(1934,4021858611570007154696),(1935,140204511649887),(1936,571992889958408224),(1937,463926292795285545),(1938,999917329072046233),(1939,999917878961954963),(1940,9335115473968623616156),(1941,55528894382121),(1942,125358352932996),(1943,139104060407987),(1944,1148544913942167758),(1945,16980402396),(1946,67103352950413652806238343),(1947,999917329071923353),(1948,6778691666),(1949,50583239770118),(1950,77078356061862833830920348),(1951,210474894029341685010047090692),(1952,8322211925),(1953,1648378493358686257),(1954,140204712845519),(1955,436895898468089885),(1956,1031424930250530868),(1957,9408965508355497320620),(1958,4686022491057880162372),(1959,391847256133115929),(1960,454914145603985449),(1961,117661570228361),(1962,140203236565158),(1963,252559415014366390889543426054),(1964,1071984270166999175),(1965,968374537145335961),(1966,126451958226985),(1967,463904850171043881),(1968,4464575966839121977352),(1969,4685972942113311342617),(1970,7969952794534355206277),(1971,70126220505415531538866201),(1972,4827785482278566801817606686490711),(1973,1139536614034538548),(1974,3210048751038498021398),(1975,549493036447866899),(1976,414377900465774601),(1977,51682885427219),(1978,968391028141875336),(1979,7969961814378463568008),(1980,4685909891719199383577),(1981,35736879603737),(1982,4686036001857030864941),(1983,4612140935321770958889),(1984,8302034749398522790045),(1985,572008833883758630),(1986,391851654649405465),(1987,1139534415213011077),(1988,252558206272996199300352745478),(1989,436884902009765913),(1990,38387232159450402621153321),(1991,4612122914325856264217),(1992,1842007985816510510),(1993,572013783833829438),(1994,31131795439656287464644612),(1995,563003285440045109),(1996,436884902143983641),(1997,38387232159441056772317225),(1998,69825498677327),(1999,463926292661051433),(2000,25993934493259411985842180),(2001,69822218338743175975985174),(2002,30225285519868054475153412),(2003,68726725238869),(2004,968378385771577497),(2005,1004372540053184550),(2006,463904850170945558),(2007,468400752277356569),(2008,126457663250599),(2009,69827377856572),(2011,118209782268051),(2012,314474553005990655443782287404),(2013,572010485164728400),(2014,56631157776435),(2015,7969952812676565639318),(2016,7969714099905612619911),(2017,454896551270432809),(2018,14160724053),(2019,15436669071),(2020,68726255525973),(2021,27204004159657834113449988),(2022,68723436593188),(2023,572024229798355023),(2024,55531041947701),(2025,68725584339012),(2026,68726255476821),(2027,69825901322327),(2029,3837377684775725506565),(2030,1013431426824708302),(2032,314474552304838721562902642716),(2033,8389091381),(2034,468418346275381273),(2035,38387232118904810627211272),(2036,38388006895683750760710169),(2037,68726725271643),(2038,68726724976693),(2039,1035927977974374454),(2040,436896996973273113),(2041,3763527634444456624153),(2042,30829748429675369062522886),(2043,1819524072808636460),(2044,544979540074897433),(2045,7674624745370176069774),(2046,1819489987679658030),(2047,38387896273771601955930159),(2048,74223209586766),(2049,572025879065509935),(2050,563000534513254429),(2051,3837386689776091324457),(2052,240189082819664412155060797484),(2053,8449599692039964360844),(2054,247727118711201797),(2055,2398355985748178935849),(2056,468430992672546863),(2057,7969952790685863182469),(2059,6174711813),(2061,436895897461628957),(2062,47831507476487),(2063,468412297619251205),(2064,123616465476733266517180420),(2065,314474552673895213422917165100),(2066,441403896880578610),(2067,571992890495377430),(2068,8302003220901925413017),(2069,572025877991931983),(2070,46733271146501),(2071,12839492374438441771036),(2072,631425288691045456954275774638),(2073,4612140935321771057205),(2074,68725584339004),(2075,563017030409134125),(2076,1139531662205157400),(2077,1013431426824650909),(2078,123709890871453),(2079,4686036000755103023157),(2080,8560329705974398378119),(2081,30239321432071),(2082,896316943107244164),(2083,31435871780664538833403927),(2084,1035927981732978822),(2085,1148555358832697527),(2086,37782363340203724858834988),(2087,572024230267854903),(2088,4648867771589668995111),(2089,860288146155643045),(2090,140204712927453),(2091,562985690300915729),(2092,100616455241780),(2093,534838459797035636284502196369),(2094,14647106630235101274130),(2095,123314270987379752888311884),(2096,100063947268149),(2097,454899300049428509),(2098,100615851286580),(2099,123705863905296),(2100,2231322579063310783879495375011844),(2101,105565331103797),(2102,140204712845525),(2103,68726725025851),(2104,51132995616845),(2105,69825297096763),(2106,29140413915141),(2107,441397847553171506),(2108,869278299422949400),(2109,1148524020133937302),(2110,1035913684323213340),(2111,869295345343234198),(2112,2109623154869799301617614323761156),(2113,1008875041712513077),(2114,9335079443514820132892),(2115,123708011577497),(2116,35737685041193),(2117,563017030140936269),(2118,62871706577752443885592718),(2119,15053115172981817532478),(2120,13429792686745225437225),(2121,123709890199580),(2122,1026908682682105910),(2123,5756068766866458976280),(2124,30240126869509),(2126,29140078370845),(2127,563000536124137532),(2128,68726725247027),(2129,1144053408338002020),(2130,468427692728418312),(2131,13503588675189469765710),(2132,88520953921552),(2133,1148524019194241177),(2134,129757876101316),(2135,139103724937412),(2136,2039908),(2137,70126220505421030774784055),(2138,255033179546553311831286497284),(2139,88255274473445787856863236),(2140,77077211823232327721869353),(2142,37480242588286357860892700),(2144,1677901829),(2145,441397847553171511),(2146,8781695140107338227888),(2147,9408870925062982385760),(2148,9408839382822220644376),(2149,16980345006),(2150,869283249036984348),(2151,1035927981531652233),(2152,123315045696584903777943596),(2154,37479061866046405432614940),(2155,37479061875055253954797596),(2156,3136297815087563980804),(2158,1148541614803247264),(2159,77077323021672859131453593),(2160,16980418787),(2161,7010587004604886327383),(2162,117106310848599),(2163,140204712779966),(2164,2089231806845254059076751081005060),(2165,53329065615377),(2166,127008962355252),(2167,1842040971433844782),(2168,130307094978766),(2169,2213848004916915970054),(2171,56631157809239),(2172,8523368657784918974599),(2173,139103724937428),(2174,4685936901221664596009),(2175,8117540287063529193620),(2176,125355600846953),(2177,8264843959344669401113),(2179,116556286443604),(2180,314470321470447071964445335577),(2181,13429720633001693061164),(2182,100061396803607),(2183,10773348929249242054660),(2184,139103590424753),(2185,14362312789),(2186,423386197420032007),(2187,2535571094356827459098052686889001),(2188,19647295310230786880356356),(2189,38386715538020300755558444),(2190,7969817686545534091396),(2191,27203708975713964955967520),(2192,5792966772361092276360),(2193,140204578554060),(2194,122608030015634),(2196,53332421566486),(2197,1035932929870848134),(2198,139104999547045),(2199,71335183677954199131553924),(2200,140204712960225),(2201,2147688465),(2202,4362280977),(2203,1130507972356915350),(2204,139104060465372),(2205,702645111263600673),(2206,983142),(2207,307028474806638644704122732566),(2208,37782068178787746623897644),(2209,124807321936022),(2210,9371981942711529709673),(2211,1031444175731146949),(2212,125352446451797),(2213,126459139006569),(2214,4685909891720541642777),(2215,1026904286045216792),(2216,3557064723),(2217,47830903496723),(2218,3726535069854014488582),(2219,14905541204447678767136),(2220,1148541614467506348),(2221,1139531664957358240),(2222,436884902144081945),(2223,47830903496711),(2224,9298113862042724507672),(2225,123160269340877),(2226,571996308270952321763145040020),(2227,69825095983126),(2228,138548934533173),(2229,571987392802971689),(2230,123709286195287),(2231,123709421158521),(2232,100066027642933),(2233,9371959417022582866041),(2234,125348016988201),(2235,1044961014946766885),(2236,116011228913830),(2237,110016861820443816769265708),(2238,1067422939064475677),(2239,869299193499558033),(2240,1035907085978312785),(2241,9664471121),(2243,53329065648153),(2245,104465886683271),(2246,8486515701484524347494),(2247,74962182502228371841613992),(2248,38388006873160803882016809),(2249,6862909457681928568972),(2252,123708011454489),(2253,35736074264584),(2254,59927410679853),(2255,69827377405997),(2256,136904567431381),(2257,106115154256017),(2258,88859885128365020432220200),(2259,436899197472735261),(2260,79171347529760),(2261,1148524020603609222),(2262,1139537163924217958),(2264,1139533865389334624),(2265,106115624206369),(2266,1139536064412590180),(2267,314474552378625695109095997484),(2268,418865005472260125),(2269,1837521980321570894),(2270,563009331411779637),(2271,8412670166289969750057),(2272,8302034752147167641757),(2273,563005482315620381),(2274,55011880739619910873260086),(2275,314463973687462303788863660064),(2276,7969952822025702842501),(2277,7821982504282990583861),(2278,138542827626549),(2279,562985691509088288),(2280,139103523110999),(2283,139104060399829),(2285,7896071240446439505981),(2286,38388006891177951707627582),(2287,2576168106051072734124731871535159),(2288,1139528367697559616),(2289,7895909093815544946774),(2290,314463973945725730219746582572),(2291,116555010973737),(2292,106113676836889),(2294,9408852906269581377696),(2295,490947890895298597),(2296,65894058020277164241461384),(2297,9335092958719668560078),(2298,53332153065504),(2299,563003286044237856),(2300,116556353568855),(2301,292763115857354777),(2302,9408875429215923265689),(2303,572025879132758024),(2304,1787959290313637892),(2305,3542202751401538994252),(2306,32988905971753),(2307,68725181480989),(2308,1946361873),(2309,139103590449189),(2310,1071984269294420144),(2311,9335088446873300566118),(2312,1148542163887808564),(2313,102815344263220),(2314,1148541614735728785),(2315,2576106207235092483328596299292701),(2316,314466089639638480371205775385),(2317,2576175541247389840785158816604182),(2318,314474552969038610054706028588),(2319,140200685805713),(2320,140203706245335),(2321,139103322169557),(2322,572025328839942191),(2323,9335083949321189236886),(2324,8214690364031415881901383115702304),(2325,270246217769164845),(2326,31434469661452060592472097),(2327,61026586763311),(2328,7969714102104837128244),(2329,3726625151743709724676),(2330,1148555359906357420),(2331,14499703845221684592716),(2332,1010196854678509964920586076204),(2333,8781713155606768681012),(2334,999917328065290387),(2335,34088551882759),(2336,563017579560869933),(2337,122106193546839783446552605),(2338,980486899010267923875134799940),(2339,4685941423515808424004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e09385ed0ff5 0x4c600780c31915 0x11944ee84431889 0x285c1fd82430906) (w 0x6de5e4853b0ada 0x10f213ac1091649 0x23cc06b8a7d036e 0x118439441b7809e)) (q (w 0xb460838d6f0966 0x119c3698ae30d39 0x120c4ee83910caa 0x1f9c5e4832f090e) (w 0x29f4402802f05a2 0x231c02788f301ae 0x3ec17e8f3e85a3 0xbc1c880070dea))) (q (q (w 0x120c2338487022a 0x1954350800f0486 0x34c1688a170906 0x23cc06b8a7d0186) (w 0x35c0db8803009e 0x32fc4ce40078ff6 0x32dc2b941b78972 0x200a168c16b0326)) (q (w 0x71c36041b7836e 0x41c7e4800f1012 0xbf60db81350206 0x274c0e1824d1d99) (w 0x15ca185c29f0d82 0xbf40b581932306 0x20220dbc1b709f2 0x1c0db42fd9f92)))) (q (q (q (w 0x1e0278805024e 0x35bc084812f0a61 0x13ec3d6412792b2 0x20241c784871612) (w 0x1d2a0dbc04f0ff6 0x6dc1fdc8f30312 0x10141b2918e836f 0x3ca41be81271d5a)) (q (w 0x182c7478c9116e6 0x20140db83fb1582 0x203c337804f0ac6 0x3a3a093c47d000e) (w 0x1c40781270326 0x201468d8802824f 0x6dc2f68126836f 0x1c407863f0ff6))) (q (q (w 0x14ec1e1856e800f 0x487c8558c7514fa 0x1e6440781b5024f 0x3bea0dbc56311ae) (w 0x10a489586c1025e 0x34e40b5856f0a76 0x2b7c10c85f514fa 0xa9413a81b71266)) (q (w 0x235c4028799101e 0x6de0278563000e 0xf1c1aa86910ed9 0x39246ef8d7f02a2) (w 0x36c469c90ab0266 0x1c4007810308f2 0x5464028007036e 0x203c0a882db024d))))) (q (q (q (q (w 0x158c00388d70f32 0x273c4334127809e 0x5464b38a1d110a 0x2b1a0dbc0d315b5) (w 0xe242e28bb1065e 0x1fc4442887f08ca 0x277424184871d96 0x188c738831a84eb)) (q (w 0x2ec41978e810c06 0x217c43082d113a2 0x29f413a88670fd6 0x17d42fc81cf02a2) (w 0x49c15289330432 0x158c00388d714fa 0x27744044151809e 0x6f453e880304eb))) (q (q (w 0x1c2b188d702a2 0x6f45aa4151809e 0xa940a885d90446 0x255409a4151800e) (w 0x6dc0a888f30312 0x1eda0a8c805000e 0x179c2b9844d1a22 0x235c0738809036f)) (q (w 0x3a3c0c9816b0ac6 0x3602073c1a1101e 0x4bc09186630d16 0x3262097ce950d56) (w 0xb4c13686650576 0x4bc27480e70432 0x5444078e8f06fa 0x49c0278563100a)))) (q (q (q (w 0x4c2027c007054a 0x1c027807700e2 0xdfc15d8920800f 0x424589404f870a) (w 0x340c003880c81cf 0x64c7e04007900a 0x32ac2a7856e824f 0x8cc135837c825f)) (q (w 0x10bc22f41319146 0x546364864d22c6 0x1904273841507e5 0x5340a886c70c62) (w 0xdf4299824d0496 0x18fc90f89fd12ba 0x190c26281311536 0xaf440686730cea))) (q (q (w 0x125c16a866b0576 0x1b0455c8ae1000e 0x20fc5bd8876829b 0x15cc220830a837b) (w 0xdf4363866f02d6 0xaec09881b5185e 0x53416a8d3915c2 0x3bac360863f101e)) (q (w 0x18fc4078d390312 0x202430f862b037a 0x4c40e181b50ff6 0xb5415c8ae10576) (w 0x9340a886c11572 0x125c90f8c2f0262 0x1b0455c8ae1000e 0x1242098c2d50576)))))) (q (q (q (q (q (w 0x38d43358a77098a 0x5468b6880c829b 0x3bb2027c04f05a9 0x5ac24b88071dd2) (w 0x1c098874b0312 0x2640db84a8837b 0x13a440684972362 0x6f440786ab15e6)) (q (w 0x5ac36081a115c2 0x6de003874b0326 0x236c77488f70add 0x17f454d814d23a2) (w 0x1d2c0b58189036e 0x4c60988007092e 0x1b040988197009d 0x4c6047880c809f))) (q (q (w 0x5362a4841d1d81 0x13c06b916d000d 0x34540988900836f 0x6de0db804f000e) (w 0x13a0dec5e3002d 0x29f44624223887a 0x35c47988071e82 0x1c0db8223009e)) (q (w 0x223c1e78016800f 0x1c603887fa809f 0x37f20dbc2b91341 0x88e27c84631536) (w 0x1fea125cd15100d 0x88c125426b9bce 0xfcc29282ea8447 0x1fcc25d8ad50497)))) (q (q (q (w 0x470c8668f9f10ee 0x19e43fd8007154e 0x20241118805097e 0x88c40284bf1a6a) (w 0x20247bf87fa854b 0x1c33c8d35054a 0x88e1118805097e 0x12fc55381031a65)) (q (w 0x3d046818804854b 0x88e6f488030446 0x1a8a168c0d11cdd 0x211a16dc32d0a02) (w 0x1f9c3d98ee3199e 0x35fc1f98deb107e 0x3c0838ddf1b2a 0x3b8c3c0884685d7))) (q (q (w 0xc2e41f87e70f66 0x253418dc60f0c99 0xbd4555835706f2 0x65c0938fbf0616) (w 0x117c24683a5027a 0x35fc67585611e26 0xbac6c78d951a92 0x4f40cb8fbf024e)) (q (w 0x43e47ba800f020e 0x23b2175cf75001e 0x1fea185c8a9065a 0x3664353421f843e) (w 0xcbc185880e865f 0x41c09e8da7000e 0x46a2185c48d05d6 0x4f40b581270a76))))) (q (q (q (q (w 0x2372093c30b020e 0x3284093432f820e 0x4f40b5853b065e 0x2e6c8b44127820e) (w 0x1c0938d910616 0x49e0838fbf05d6 0x18ac7988d1f1391 0x2c02185c5ef1cee)) (q (w 0xcbe2ae85750cc2 0x17441d481cf1ed9 0x383a1aac0f30b9e 0x3e1417483578752) (w 0x3cc1aa8c61066e 0x246454a43658c56 0x243c16b43798d96 0x101617d8c3a87f7))) (q (q (w 0x1cb2214c1091635 0xdcc1bb833b0506 0x94221ecf211f22 0x12f47164491853e) (w 0x13162128a7a8977 0x195c51884e7a09e 0x47ec12b80228a63 0x46c1bb803106e6)) (q (w 0x4772299c31f0242 0x259c31fc4f10a06 0x201c408880f011e 0xae45a287e08c87) (w 0x423233cc1771c32 0x371c8c9445988b2 0x2d42355c22f0112 0x30c4ac46cb81a6)))) (q (q (q (w 0x2424365800f0deb 0x54440246cb8f8e 0x38e426184c702a3 0x41640fe804d159e) (w 0x60c401474b9626 0x202426184c70bbe 0x20140078f491a5a 0x1d2c08481050202)) (q (w 0x5cc403880b0f5e 0x1fec3e3867902d6 0x118c40141838d96 0x1e6640384c315ea) (w 0x1ebc0288287041d 0x73c3cc8d2d027e 0x202449585df05de 0x20140078f49112a))) (q (q (w 0x3a408481050202 0x202c3f0874b11e6 0x60c3fd82b9100e 0x5ac33c87c70d96) (w 0x60c0b787e08307 0x156422c83f28bbf 0x9bc13886cf0aa6 0x9be0fe8d5706be)) (q (w 0xbca138c8b71ddd 0x177c50d816b04de 0x298a137c1830572 0x14941f984530126) (w 0x3aea049c0890a2a 0x2240498165224a 0x225c006892b06ba 0x60c0b58a1b04de))))))) (q (q (q (q (q (q (w 0x31c00740938bbe 0x2c6c47381ef112a 0x177c049889705e6 0x60c0be88070572) (w 0x156422985868127 0x2f47028dc107e6 0x2ab40078b170176 0x27fa137cb2b017b)) (q (w 0xd7404480a11242 0x9bc022803f1256 0x23144014045817a 0x201402284e90a42) (w 0x25dc6bc903c808b 0x3c06c86ab1256 0x286c022810b021a 0x4540be8093100e))) (q (q (w 0x5bc3f0816b0306 0x8bc91a40458306 0x2d0c0af8ae11a02 0x24e05c88f315be) (w 0x1b2468088fd0f3d 0x2bf4330892b06ba 0x444024804b0bae 0x5ac3158eff0126)) (q (w 0x38f45a84093808a 0xae42c885f5208a 0x24e022809303e2 0x2dc05d873d198d) (w 0x2e40b582b90126 0x5bc3e34093808a 0x130c69640b78fc2 0x5cc04787af1006)))) (q (q (q (w 0x1f844068805001e 0x268408080b702d6 0x2a9c15c8093016e 0x1a443684093808a) (w 0x57c81e84e30c6e 0x1aac4958085124e 0x1f1c0078a1b01b2 0x155c085810d016e)) (q (w 0x1140b580930212 0x2ee70c88068127 0x24c05d40bd8212 0x31ac4034111a0ca) (w 0x1f52049c1110126 0xfca088d13b2206 0x3bc41508eef136a 0x2a9c2ab9159116e))) (q (q (w 0x2eb20c1ceff0c56 0x201404788030a42 0x2a9c50d880d0306 0x11404984d90172) (w 0x2ec05b87c702d6 0x60e70b88068127 0x24c4d088c712b1 0x542049c2b9008a)) (q (w 0x9be26184c7097a 0x3c0b980730f5d 0x34f409f81010fc2 0xbca150c16b0272) (w 0x35c46386ed159e 0x5ac15c826f0542 0x12f4261815084df 0x23cc0b581470272))))) (q (q (q (q (w 0x9e48b7414784de 0x42468a880d12b6 0x4248b74147828e 0x51c09f84c3026a) (w 0x203413788f302d6 0x23cc0a3813f098e 0x51e403816b04de 0x51c4ac88f318d5)) (q (w 0x43458981c8828f 0x334c4ff800f122e 0x203c849890b1336 0x41347e2415182aa) (w 0x14ec21286230966 0x227459a8c4b05f2 0x225c589833706c6 0x26cc0868ac51016))) (q (q (w 0x204433e83670572 0x2e48808a008393 0x9be0e787fb03fa 0x3c06384790dcd) (w 0x201482c826f1136 0x3646e840c7811e 0xc24063810b001e 0x286c0b5836706c6)) (q (w 0x190c1b7808f100a 0x54419b86950ac6 0x31e04981470f8e 0x3c0428aef0141) (w 0x2c4c13982690216 0x72450d816b018e 0x1f1c0a8808f100a 0x259a050c093028e)))) (q (q (q (w 0x440427481a1245a 0x226c49386c10ff6 0x73c00780d9161e 0x28444b82ef0216) (w 0xae404788050392 0x1f1c0a88a1b02d6 0x2860498811028e 0xae40508cd11005)) (q (w 0x202a050c1470176 0x20142318aa715ea 0x200c485800f021a 0x334407480a1101a) (w 0x327a063ca290572 0x24c1b385fd1536 0x2dc050880d018e 0xf9c2a54093828e))) (q (q (w 0x180c4fc8b808143 0x31e1c38fd2816f 0xd4a0a3c3ab0299 0x5365c185510aaa) (w 0x33144028a9f100d 0x17f454d87fb23a2 0x7260498a6682a3 0x2f843d742698ff6)) (q (w 0x16544c5823284df 0x13644ff8159036a 0x3c08584791626 0x20141348e371452) (w 0x203c0a8880d1472 0x439c87841518572 0x24ac4688c6511d2 0x23a42ad89a682b3)))))) (q (q (q (q (q (w 0x3d144958b7104d3 0x26457542799776 0x48fc79d42a1907a 0x121c89a8d0e85f3) (w 0xeae24f91f686bf 0x114e60b874d18d9 0x121222ccbfb12a5 0x336c3ad87911132)) (q (w 0x13661c78b871956 0x41e2271c5fd0ff5 0x46b49074587800e 0x6967a081a48b23) (w 0x3d022efc1871a8d 0x116c0c645fd8d6a 0xb6039802c831b 0x3d0231bc4bd1661))) (q (q (w 0x1c86446439966 0x11e623c87c88d6b 0x24a2023c62f008d 0x179480346cb8c46) (w 0x1bb612c8db48dcf 0x379239ec3212379 0x13e4687474b8bb6 0x8fe33e823e8e9b)) (q (w 0x10623ccc18720b5 0xedc21144198bce 0x108e0d38e26876f 0xe2a1c6c5e10719) (w 0xfa4811438b8bce 0xa6614c87fa8f6f 0x1fea14dc29b0ff5 0xa343fd41b5836a)))) (q (q (q (w 0xa8e15187fa851b 0x1fea2fdc5fb0ff5 0x17c43fd45f98bf2 0x17d62fa87fa8be3) (w 0x1fea153c2a70ff5 0xa3c3fd42918522 0x1e603c87fa851f 0x1fea03bc0770ff5)) (q (w 0x1bc3fd407580ea 0x6ee0dd87fa80df 0x1fea0f4c1e90ff5 0x7b43fd41eb83d6) (w 0x7ce0f987fa83db 0x1fea0f8c1f10ff5 0x6fc3fd41b98372 0x85e10b87fa837f))) (q (q (w 0x1fea0f7c1ef0ff5 0x8643fd421b8436 0x88611087fa8433 0x7ea10ec21d0ff5) (w 0x8040fe41fb8402 0x72e10081ca83fb 0x1fa03ec20100f9 0x28cc2d2407f8402)) (q (w 0x229460386bf0ca6 0x80619f838f11d6 0x225a2d2c2b30de5 0x3c747d945cd8b9a) (w 0x12bc2d847c98656 0x1fee75882208b63 0x3ffa2e9c1f10ba5 0x7bc00747fd8c46))))) (q (q (q (q (w 0x4b60968d68912b 0x257244cc3591629 0x7742e2489b9d62 0x11341f048c5a45e) (w 0x237613681fa91af 0x3f42473c5f90b61 0x1a6e1c789530d36 0x14c2409cbb51025)) (q (w 0xb9417482b304be 0x106c24f8c4c8a63 0x23a62b7849f8ae6 0x1d2c23490210f39) (w 0x23ae75783b119e2 0x422c2e5842102cd 0x3a8c2518e51138e 0x59e33e85431b3a))) (q (q (w 0xcfc82790370a61 0x5ac08f45318cfa 0x7c42fa821c91f7 0x6e410e48fd854e) (w 0x3edc00749018536 0x242200fc01f1213 0xeb422c490980ee 0x249e045900a9233)) (q (w 0x46c89f815b1725 0x24a637f86d50da6 0x5bc18f86970a65 0x175c0fd85f48a67) (w 0x2c0431586610b9e 0x199406c81c08b9f 0x7065c986e081b3 0x8ca34bc29b1ad1)))) (q (q (q (w 0x6c2499c29b0522 0x1b7c07d870f0006 0x3ff4188831d0dc6 0xb940ef82cb059a) (w 0x378a0efc2ad05c6 0x7c4574494d89f2 0x18341cd85b492ef 0x3ac42fc86508737)) (q (w 0x29a4c5c4570c1a 0x1b0201ec0ab007a 0x7403f40ab81b6 0x316062813880ff) (w 0x3124d0c0771dc1 0x462c00740c58202 0x2643e849a7a23a 0x2642c849b58fba))) (q (q (w 0x2b6204ec497013a 0xbd417983370cd2 0x16460f88fa301d2 0x271e88e8071001d) (w 0x24c24e4cfe30e45 0x1dc56e813b01aa 0x1c40934a178212 0x7bc08682f49453)) (q (w 0x35246bf88149463 0x2094007481588e2 0x42450b8e41223a 0x1f4442e89311076) (w 0x28ce00d87cc9263 0x42023c4cd650f11 0x4741588f95006e 0x1a40d48f2b122a)))))))) (q (q (q (q (q (q (q (w 0xe408e4a63939a 0xc844b04035806a 0x2fe0a480be94ef 0x20520a4cefb03f9) (w 0x2fdc36848158212 0x38345cb861f0cb6 0x1dc8094aad83b2 0x2ae61538d68956b)) (q (w 0x2b0608281ef1bd5 0x294256ccd311a91 0x2b6e2f88593037e 0x213c41f8a1705d5) (w 0x2a2a175c47108fa 0x25040934a178742 0x123a093c4710012 0x11c46c74ae39e26))) (q (q (w 0x2ba42d3856095d3 0x28a22d3c60b2222 0x60a514c00908e2 0xafc4994ae9854e) (w 0x12ba575cf5b0442 0x2be2577c1a111fe 0x97c7fa4afd8742 0x2c567d58c88961f)) (q (w 0x3ec258bcf652239 0x6ec3604b1b886a 0x11c456c4b2581a6 0x2cae0f8890895b3) (w 0x323c15e84af05ad 0x4f403889629663 0x1c44b84b438272 0x87a5a8c139027a)))) (q (q (q (w 0x8825b9cd692092 0x2e0617a82f320a6 0xafc17a81e90465 0x261a45cc8b91256) (w 0xcfc37e4987895e 0x2eb614682329707 0x2fde0f885f50441 0x41ea4c2c5e91309)) (q (w 0x6447f4bfb8582 0x22a418c84229877 0x4045fd442391fe 0x31364e08f4a97f7) (w 0xa0c62782071951 0xc5419288be98a3 0x73c0ec90c698cb 0x322e2008d0498fb))) (q (q (w 0x32760f885f11b89 0x2ae25c0cb81043d 0xd048014c9f80ea 0x32a600280229943) (w 0x233c665901116fd 0x19f42c78ac70d76 0x18140d685a296ff 0x32de2f088768b47)) (q (w 0x17bc69091d71615 0x182c2c989031d5a 0x18e0318e589617 0x912071c42d01c5) (w 0x2d247944217842e 0x104417981ef03e2 0x34ac30984910dee 0x424758837d1556))))) (q (q (q (q (w 0x1b74753920a848b 0x182c42e84119e52 0xbba65fc90309d2 0xd6415c8c952356) (w 0x146e28d88d0992b 0x1b72663cdaf0b29 0x2024667c1a909f6 0x31e45b08d4c99ab)) (q (w 0x1c9a63cc58f12a6 0x2e4c18b86db118a 0x23fc74e81ad105e 0x228a0d6c58f055a) (w 0xe445d948c5836a 0x340691083f29767 0x343e3188e730c9d 0xb4a68dc1b50435))) (q (q (w 0x1b2463a8665036a 0x1b02698c6310aba 0xdf2462c37d118a 0x2c6c7934cd999b2) (w 0x24240078ab39566 0x4ce03880770266 0x7a44cc82170489 0x2aaa10bc1091136)) (q (w 0x3ea410c8665225a 0x424099821705e6 0x2e3210bceb11356 0x1042122c1a911c6) (w 0x333c27d88850c16 0x19942d9441188fa 0x2652471c9030cc2 0x28524cac5f503da)))) (q (q (q (w 0xa1c7b04a1583b2 0x35bc4ac4b1b80ce 0x333e32c8bea971b 0x212c070801b1075) (w 0x240c49c89909a67 0x12bc8708a249273 0x333c79d49918bf2 0x1784034811d0906)) (q (w 0x27741948b74999f 0x182c91d4d47905e 0x36cc5ad8d229a9b 0x19426abc4bd23fa) (w 0x35662fc860f0536 0x16d21f6c45107d9 0x37726b2c5f9095e 0x2dd26b9c55717be))) (q (q (w 0x1fa481e8417199e 0x20bc196832b0d36 0x244c4754d8189d2 0xf2467083b907c2) (w 0xf262c785e10762 0x23ae8a3860d1ac9 0x2c7446784df0e95 0x1d2e25a88aa89bf)) (q (w 0x18ac5fc89b704cd 0x7600e807a9157 0xa7254ec1991539 0xe7c59e429d8332) (w 0x35ca0e2c61b038a 0x12d441186cf086e 0x21021cfc55708e2 0x186e41d88430d36)))))) (q (q (q (q (q (w 0x1fac3f9869b0fe1 0x36460c88ef0963b 0x12ee25d91fd07e5 0x10c46789010fad) (w 0x39fc320861f0752 0x155c6c592211da2 0x233e20684908c83 0x17e40dc860f0b6a)) (q (w 0x18dc25d49018c36 0x35e489186cc8977 0xc6c6eb4d8b8aae 0xc6e22886310c9e) (w 0xea430f80e904e1 0x76485c8a1505d2 0x6441c042718aae 0x1ee0f5807a9b2b))) (q (q (w 0x65c6b890df07e5 0x2a546ba4d998986 0x3bfc2fa8eb117f2 0x1247774d758c56) (w 0x18ac45b85cf0bae 0x173e2ab8b010cc2 0x115c6dac6150c99 0x173c1de83f31b8b)) (q (w 0x4345178eee9b8f 0x375c0e28a2f801e 0x19948ac86150ca2 0x155c55d84790cc6) (w 0xd646bc83f308ae 0x26844e341c59486 0x26862618197018a 0x1fdc9048ae70f81)))) (q (q (q (w 0x41d45a74a43819e 0x2aee449865d08d2 0xdf44ff81b51555 0x100c1f94b4f9d62) (w 0x14461482ee9ba3 0x9ec6178ee1057e 0x65c0628383134e 0x2b5456b824a818b)) (q (w 0x183c6a2424b832e 0x2f843d943838372 0x6e42d749a78f9a 0x3a30cc61915af) (w 0x30a60388be180ee 0x6d44ff4ddd8582 0xae456889c69bbf 0x41640698894938f))) (q (q (w 0x86244ac6f512b2 0x4162568c1ef00de 0x42da086c1ef021a 0x2c444254de38cb6) (w 0x20ec00b883c9623 0xe5c5b084589bcb 0xe5e0ef858f071e 0x1c3a22cc2ad1142)) (q (w 0x12aa494d10f1252 0x1b3c3318da719fa 0x331c3364b618d9a 0xfcc2ad84770be6) (w 0x19b63448f451c86 0x12bc15380791ad1 0x331e42087b30bf2 0x27dc67ecb8718f1))))) (q (q (q (q (w 0x1f9c29788d51082 0x22e26d3c6951086 0x325e3448109192e 0x3d1464b8cab1b4d) (w 0x354c6738a72992f 0x21ac2c78953071e 0x325c4368cab1b5e 0x23a24a9d01b002e)) (q (w 0x23a6407832109f2 0x564150495392a6 0x1fc20accbbb0cda 0x10a42f581b515be) (w 0x13e45078fc9198e 0x1e40c3911c94e7 0x1ee42648de523b6 0xc9c5928a0f14e6))) (q (q (w 0x203c27c856f093e 0x5c337895302b2 0x13267e48cc682b3 0x31ac492894917e5) (w 0x3d143ff81091172 0x1c4c3c74949900a 0x3e5c40749538362 0x203c33c84c894e7)) (q (w 0x5640bf894914e6 0x36bc8a54159802e 0x49409189c68993 0x48e4c388950dea) (w 0x4962648f971e19 0x5648a58fef0246 0x9540ef887e8247 0xcdc4c6837509b2)))) (q (q (q (w 0x14ec2748b7111aa 0x1a5400b84a1141e 0x1e40c391f082b3 0x1fc43dd851b054e) (w 0x5647a2869509b2 0x5666cf8daf022a 0x5c0ac84d910d5 0x33f20accdaf0d2a)) (q (w 0x21ac65584d9871e 0x36bc0ac866d10da 0x2b7a0acc0170d2a 0x1fcc43f866d895e) (w 0x1cb419e83751502 0x127c1938fc917d2 0x15cc2b78be70836 0x203c27c8c431abe))) (q (q (w 0x48e091815911d2 0x14428d82a723e1 0x31e41f187f30f7a 0x1a540b584f70ad6) (w 0x2e1c4ee838f1e8a 0x5dc0bf8809071e 0x48c00b88051b5e 0x1b0228dca7302b3)) (q (w 0x359233cc809095e 0x1fc444ac601070e 0x19e4479875f090e 0x146c4078fc909f2) (w 0x48e091817702b2 0x3e5c3af8895090d 0x452c2648f0d09f2 0x390c1f941238246))))))) (q (q (q (q (q (q (w 0x13267a287a302b3 0x36bc65584d92369 0x13243e9886d02fa 0x5c33784d10d2a) (w 0x2ec47444d98246 0x19e661390e88a37 0x146e26c81230a35 0x3f4c7d388951081)) (q (w 0x310c00b854f1faa 0x13e42b9856f0836 0x23542f5827491ab 0x1f3213ac4f90d62) (w 0x203c13a817d0126 0xe1c2c685b084eb 0x1f5a2c6ccdb19ce 0x3f547e98fa7112a))) (q (q (w 0x4ba2d8c0170a9e 0x5c2d884cd21a2 0x15bc20d8d5f1886 0x203c05d84f90ae6) (w 0x136428d86b104ea 0x17ac8a5412f8246 0x199c50582d684eb 0x2a8407484ad0cd6)) (q (w 0x14ec20d8be90e5a 0x15bc6218d5f0ae6 0x3fbc05d84f917ce 0x17642648f0d04ea) (w 0x134409284af0bce 0x46b2092d14b0cde 0xf4c6ff42758bc2 0x3c3441384f90ae6)))) (q (q (q (w 0x48c097812504ea 0x49626b90248247 0xddc1b9876b040d 0x4be1f5875b21de) (w 0x235a091c1231005 0x19429d80e9190e 0x1cc213acd091b36 0x369412b82891392)) (q (w 0xf4e0be8e011386 0x121a091c1231001 0x135e36e875f22ee 0xd22091c123100d) (w 0x254464243499752 0xfbc3478477078e 0x63c3d743ef87e2 0x1c9c21f8120831f))) (q (q (w 0xfc65c283751502 0x203c26cd05511a1 0x3b1c357451b8246 0x250a2d8cf450c26) (w 0x18cc1f982330612 0x2d047a289230b62 0xfb481d45b1903e 0x155c25e91fd1aae)) (q (w 0x22562d8880e904f 0x186c1c385f91185 0x186e28d832116d6 0xb3c34c895322f5) (w 0xc848168fd113ae 0x48c28d9159046a 0x1a64454861a8d33 0x201228dc51b0642))))) (q (q (q (q (w 0x146c402461b811e 0x2d3228dc123011e 0x230e4238699a262 0x146c0918699101d) (w 0x1f9c59b92068d33 0xc9c4ee87f091ab 0x13a420488e706e6 0x115c7358db302d6)) (q (w 0xcdc6b983f30cce 0x47f44138b6107da 0x48c2ab851b097a 0x942204c6990d2a) (w 0x1a3c1f98615011a 0x35e459c86cd036a 0xc341b042518aae 0x14549108dc10c66))) (q (q (w 0x376a186c55708ee 0x12bc20183f308a2 0x377c8ac44038bf2 0x11de28d81230ffe) (w 0x145630e86310c99 0xfca204c4090f8d 0x3bc422e84030a2a 0xdc40b58a1b04f6)) (q (w 0x2ce419b830d06e6 0x288412844038aae 0x481c3f084030536 0xb7434a81230a36) (w 0x100e204869908ee 0xfcc274863113a5 0x11741538ebb0a2b 0x18760b58a1b1de2)))) (q (q (q (w 0xc3430e83f11015 0xfc616e8557066e 0xfc459c829b04a1 0x4372128c7e10aae) (w 0xfcc22886310ea2 0xc9c18a825087e3 0x48c2048403064a 0x185c34c84770a36)) (q (w 0x48e40181230c36 0x44ca128c25f03c1 0x1fa475d87b5145a 0x2002201cebf1b02) (w 0xa6469b41238246 0x11de61d84868813 0x210228dc8991351 0x211c6bd861793ba))) (q (q (w 0x257428d889906fa 0x20fa28dc1231d62 0x146e091851b1132 0x36bc27d81ad1011) (w 0x48fc2f0880f0fc2 0x3d1a30ec37d066e 0x5ac30e87f32302 0x13a40d6461d870a)) (q (w 0x32fc2f08d2b10ea 0x1874866887710f6 0xcdc4518193247e 0x1c28d837d070a) (w 0x6b60918eb112ba 0x1c28dcebf0fc1 0x6b40918eb112ba 0x187644c87cc835b)))))) (q (q (q (q (q (w 0x26aa264c4c9101d 0x1ffc3f08275174a 0x18ce2f08ebf0c3a 0x18ce31988991085) (w 0x1a663e685eb0fad 0x228c1ac8d591081 0x2e9c29d844116c2 0x5ec66047519966)) (q (w 0x3f2434c875102d6 0x3742319c6330d62 0x20240d084170bf2 0x38ac7e488ff16ea) (w 0x13e43d18eb1055a 0x19bc26884c90c66 0x374234cc123035a 0x1f5c69885f9095e))) (q (q (w 0x33023a8c7a31d62 0x9d451187e1174a 0x3f243a8880b0bc2 0x132435886330d32) (w 0x48c0d6866f09a2 0x28cc3ee41ad900e 0x644204838484eb 0x22a415689288813)) (q (w 0xa645d644c991fe 0xa6636683810d22 0x2c72319ca43108d 0xd646c58d951316) (w 0x18743198ebf1202 0x16c42ab8c751d62 0x187609181ad0976 0x3a40e7864107e1)))) (q (q (q (w 0x365419b88c1131a 0x36b43e281911b22 0x31d475887d90fba 0xfc625d85b10aae) (w 0x442fc860f225d 0x1a6c6c88ced1012 0x263440587e103ba 0x47a414c8337170a)) (q (w 0x6844078dad1fc6 0x187415683f111fe 0x155c63a871f046a 0x4609181ad0b62) (w 0x2ca4895801d0431 0x6d454e837d118a 0x3ac40038c550812 0x155c63a80110246))) (q (q (w 0x1b42008c123035a 0x198c255401d8c3e 0x4600888028247 0x32da0d6c18912e5) (w 0x4440280171ca6 0x46008916f1006 0x1abc2ad86130e91 0x24947a2852f07e6)) (q (w 0xa6647c811a83bb 0xfc67f18d050e79 0x272439882890896 0x36947c5837304ae) (w 0x2012204c32102fa 0x17cc0fc44bb802e 0x18760dd800e8c27 0x1f82320c1b50d2d))))) (q (q (q (q (w 0x38e234bc7c71446 0xe1c2434699971a 0x1a6e30085b58b6a 0x1b4641c88d51185) (w 0x19bc57891db06a1 0x1c7e0c5923086a3 0x1d2650f838719e9 0x2dca3a8c177234d)) (q (w 0x135a026c21f009a 0x399226bc8471056 0x3afc3ee48c38546 0xcac7d248d58f8a) (w 0x23a645488ff1fc6 0x7c40848b2b1701 0x23e62f885932082 0xfcc54a8ae906f1))) (q (q (w 0x203c3448f452442 0x4484185f50c56 0x3d147218d009203 0x24064808800924b) (w 0x11548788f330ef9 0x1ee4153864f0c92 0x21a44bf853b0942 0x17d43158f41101e)) (q (w 0x24cc5fb477d8022 0xbbc080835d1852 0x17d40f888b31e2e 0x3e5c3be47b98c56) (w 0x2fa23bec901100e 0xe2407a8e2b0dca 0x1a1c2408e0b0722 0xea45388417055a)))) (q (q (q (w 0x214473b8f551e62 0x13e442684630bce 0x213c58891e110ae 0x1a1e00889010efa) (w 0x198445585751a45 0x15d677f85571602 0x442fa86870c36 0x25dc33485d28d0f)) (q (w 0x174c0258a268ba7 0x19a40f8835905ea 0xcbc1f9404b92ee 0x3c7a197c62b2442) (w 0x13e434e856d0cf6 0x2f142208601101e 0x17d44038bf90c92 0x1a1c0088eb10c56))) (q (q (w 0x174e00886871aea 0x1a1e2c984af13cd 0x282c3bed2130465 0x164c87684af132a) (w 0x17c434348b38bea 0x2406492880e8d0f 0x1a1c17e49298c56 0x442e9892909f2)) (q (w 0xa440f682209287 0x250c40342918bea 0x252648b880e9287 0x3f2443549519286) (w 0x174c27c86872292 0x2d5c6f246878022 0x25444a1868692a7 0x2e41aa883e8d0f))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c40349438b26 0x17d454a832e8d0f 0x562197ceb10c56 0x5941a841599882) (w 0x19bc49d837902d6 0x115c3238601011e 0x103c3b6824f0612 0x26dc45586471266)) (q (w 0x26ec1f98457152a 0x15d40ac880f1166 0x4431585f51dfe 0x1a1c6ba86870ba6) (w 0x2f4c36d41598022 0x25c453a424f8e3a 0x7ce0e781f31496 0x346a0acc1591005))) (q (q (w 0xbbc1ae892b1266 0xd462fa82b903e2 0x1b322e9c1db1d89 0xcdc07483a91c9a) (w 0x191e7af8ea12172 0x1a1e1668dd3090d 0x12c433183a91559 0x33324a8c0e9095a)) (q (w 0x1a0440e4977830e 0x1c9a4c5c319130f 0x26a65c986db175e 0xba45dc83370039) (w 0x4844119401d83b2 0x271e04987fe936f 0x27ba50fcaff1415 0x254400e49ef8576)))) (q (q (q (w 0xea4091401d8bc6 0x762f190b9003a 0xe3c5cf841906bd 0x4134667412380d2) (w 0x2f5c17184210566 0xa0c533836d142a 0x178c0ec8a0104fa 0xad4233865e86bf)) (q (w 0x280480b8c64856b 0x289e1ac917e92a3 0x3034419c833041d 0x17b40ac4a2d85c2) (w 0x1ffc0ee87e09467 0x29ce402880f14e3 0x5545b88f3d11a1 0xcdc7a08a73101e))) (q (q (w 0x1dc45dd842891a3 0x201466286b1101e 0x21ea214c1591e82 0x20145e0842904f2) (w 0x29c213cc6b11e82 0x203c0ac8daf19aa 0x201413cc279100e 0x201c7cb88d08853)) (q (w 0x83c1ea8b868ee3 0x316c20d825b0a9e 0x15cc6af8c430ade 0x1ac45f387ff0126) (w 0x1dc424b84f902b2 0x29c60ac85ed11a2 0x29d640580b91011 0x29d254acf5d02b1))))) (q (q (q (q (w 0x1ffc25d85e30bd2 0x201c3b8815914e2 0x29c668f83808ee3 0x1f3253ac6590e51) (w 0x26aa54ec839000e 0x225a550cc551cba 0x2a844004ae98212 0x1dc458ec7ff15e3)) (q (w 0x20123b8c8d109f2 0x1dc440348d1842a 0x2dc47a282688ee3 0xcdc5a0c80f04d3) (w 0x386c4c18494969b 0xc841569033129a 0x253629b8eda892b 0x4c4a683251c51))) (q (q (w 0x25367b081d90416 0x1dde27c87771c35 0x310c2b792390ae5 0x1e2c3bb836b16c3) (w 0xcf419c85370e5a 0x3d54404453789f2 0x90410581cf1016 0x253429b83250d46)) (q (w 0xcf45a6849509f2 0x3f240ac87710672 0x12ec0ac85ed169a 0x2012120c1590bda) (w 0x14de19b8f411682 0x4264018806911e9 0x17b410748f59726 0x260c45f8a4b11ea)))) (q (q (q (w 0x4264156898b1726 0x3c2c50148f589f2 0x1e2c3c986df0e2e 0x1ddc50e86570d02) (w 0x1d7a4a6c4f90d42 0x1e4c50ec4f92216 0x414410581b30e2e 0x280c1a641b3929a)) (q (w 0x1a8c32b86810b3e 0x1a0627c86a11c36 0x82c27c91ef0ebd 0x23d40d9868120a2) (w 0x15ca0d9c4f9202e 0x1a061ea80670302 0x1d7a351c4f91791 0x17b40d986a30486))) (q (q (w 0x1dc40ac86b1092e 0x56446885370482 0x1a7c2818d048367 0x6cc40342418d42) (w 0xcdc40f880e8367 0x6cc04788050366 0xddc54386a08a6f 0x96c73c820a8d47)) (q (w 0x1a8c190831518b6 0x199429b81590d62 0x1a3c1f984570cf6 0xcdc6bc85570d9a) (w 0x186c0d945378366 0xa7c0e245378a6e 0x564337884710ae 0x1e2c3a2834a8e2f)))))) (q (q (q (q (q (w 0xd2e1fa869f0c0e 0x210441c88cf1679 0x36448b047718c2a 0x1a435ac7cf0d6a) (w 0x83c0d087711a4e 0xbec1a4825b0416 0x19ec33186b10696 0x35e4366868f07e6)) (q (w 0x2ce4367862b0e2e 0x201419b881f0aae 0x5640d98537011e 0x105406c83a68697) (w 0xa7c12391bf0fd2 0x13a42838dd70ca2 0x214a123c61508ae 0x26147408843192a))) (q (q (w 0x1a8417d834904b6 0x19bc1a58597048e 0x19ec30f81590d62 0x35e4366868f07e6) (w 0x2ce4367862b0e2e 0x201419b881f0aae 0x91e0d98537011e 0x70c4fe867f0fe1)) (q (w 0x341434e84e905a6 0x202a12dc45707ea 0xc84193825b16f6 0xfcc40784570d46) (w 0x18ac332867b0d1e 0x2ce436786cd0c3e 0x5646bc881f0aae 0xcdc19c833d100a)))) (q (q (q (w 0x191c0e182d284b7 0xdf217dc85310a2 0x19940ac82fb053e 0x2ce436686cf0c56) (w 0xbee04788050aae 0xe0414e816b04dd 0x214c31b829f0fb2 0x187c59c815916f6)) (q (w 0x1a3c1f986cf0c56 0x23c40285570d9a 0x96c137c2fb1af2 0xcdc0d9808f048e) (w 0x96e2ab8b38848f 0x28cc1238235100a 0x6ce19b81b3011e 0x201c1ba817714e5))) (q (q (w 0xbee19089c6848f 0x6cc1ba8371048e 0x22644004247802e 0xd264078e470ffe) (w 0x1ffa1a5c2471001 0xd2c40384f91542 0x202a123c2470692 0x32ec39443499ebe)) (q (w 0x24bc17e434b83b2 0x309433d869d0c02 0x13e41a5880b0c56 0xdc45a0832105ba) (w 0xe9e12381b302b2 0x187c1d480e91c9d 0x76450a8bd705d2 0x307463e8874882b))))) (q (q (q (q (w 0x30943328e790416 0xc841d3841510ee 0x6cc0ac83711682 0x31143af43a7848e) (w 0x5047448fc90886 0x15b4479808b02be 0xc840b584f918d6 0xdd405d818306e2)) (q (w 0xfcc403814187ea 0xe9c29d855d0ab6 0x22fa0afc1b31682 0x13e44c6898b1726) (w 0x1c66287d88307 0x302c1d3c15910a6 0x201c27c90170306 0x57c5a08159082a))) (q (q (w 0x201a20ac1b3048e 0x2f5a29bd0990306 0x200233fcf6107a2 0x5ac33f880b14e2) (w 0x6cc27c856f0ada 0x1054403853b02b2 0x57e123815f1682 0x203c3ff81dd18d5)) (q (w 0x7760d98375100e 0x91e423835910ad 0x1056358834f1001 0xdc20eec15f03ba) (w 0x3c6a17dc37505f6 0xbec20a467f80ae 0x7760af81b303ba 0x2c0430f8a151015)))) (q (q (q (w 0xbee344815912fe 0xbec2ad835318d5 0x20a446e42fb9e8a 0x202c17e83539eaa) (w 0xbec40782dd0696 0xd2e0d9815906ea 0x15742ad814107e5 0xbec407834b0a76)) (q (w 0x7740d9837502be 0xd240ac4141900e 0x18ac4bf880e8693 0x187c50a43498692) (w 0x161c407885312fe 0x24a40ac8cc50d62 0x1b1c48043498692 0x32ec7b843498692))) (q (q (w 0x13e47b081d917ae 0x1c45b8c5c8697 0x161c4d784868b0f 0xd2c405862b06a6) (w 0xd2427c82dd0cde 0xd2e07481590366 0x228c59384411b69 0x1b1c400856d07e6)) (q (w 0xd2c29d855d0ab6 0x13e429b90171d32 0x5640af81b30692 0x2014403814103ba) (w 0xbec3ff4141802e 0x201c049880f100a 0xdd41b88325063a 0x57e0a080170366))))))) (q (q (q (q (q (q (w 0x2c720eec0170851 0x201c0ee82fb89f2 0x228c40041dd82be 0x20141a48b408697) (w 0xab44c14349802e 0x1a84121869c8853 0xe9e61283a68487 0x7641a5876d1015)) (q (w 0x90c32b867b05c6 0x8d40d9834909f2 0x7740ac815f0282 0x57e44a8141900e) (w 0x20120eec09306e9 0xdc21a5c01702be 0x248416945378642 0x13a4332869113a6))) (q (q (w 0x114431890dd0d92 0x3bc46c5830d07e6 0xdc40b58093166e 0x155c34a836706ea) (w 0x6cc0a0834b0a6e 0x161c0ee8a3c8b0f 0x158c0d9834b0a6e 0x3bc43f941dd8282)) (q (w 0x155c3678d8b0c56 0x437427489508697 0xc343ec83f3170a 0xd9c3f988271de2) (w 0xd2c2d8855705ba 0x38c1f9430d864e 0x8b46e2824d0b9e 0x2d9416989210396)))) (q (q (q (w 0xd4c58086650d22 0xc342ab862b1dfe 0x57c29b83270696 0xdd40b582dd04e2) (w 0x5640a081dd06e2 0x1c5a0afc4bb0366 0x2dc412d86cf0c56 0x7762d882470aae)) (q (w 0xc362ab86371489 0x1b3c315840310a5 0x7143f3434b8aae 0x1ad41a5829f1b22) (w 0x16c43378ebf061a 0x96c6bc81dd02b2 0x155c367862b1b16 0x45434c8a9c838b))) (q (q (w 0x36423c8a2e861b 0x1b3c315825b1af2 0x155c36686650cc6 0x2e4c32c906881b3) (w 0x141c5518bb1202e 0x20e442980d90fd2 0x187c12d823503ba 0x155c367862b038a)) (q (w 0x57c0ac8017100a 0x5ac4d340d98282 0x315414f829d0702 0x5640e2830d01b2) (w 0x57c402855704b6 0x200206cc141002e 0x1ac41a781c582be 0x32bc28640d981b2))))) (q (q (q (q (w 0x16c442b84bd07da 0xd6c6e341dd8aae 0x3bfc0e288a31a3e 0x9c4137880b0c56) (w 0x57c40280d905ba 0x6cc0ac80170282 0x200206cc1590bda 0x3b5468241418c8a)) (q (w 0x1c3eb415fa142 0x406c00b8a728367 0x8c3298f14838b 0xa0c13e85ff0482) (w 0x211a12dc321205a 0x2eec407429d9b5e 0xa765a0829d1256 0x1e2c3bb836f16c1))) (q (q (w 0x13e45f386df0e5a 0x9f41418807053f 0xa7406c81590b2e 0x1b7c3c58a1c853b) (w 0x13e45d780d917c6 0x95453a85c4861b 0x3994429434b84b2 0x9fc1a587bd0fe6)) (q (w 0x3afc06c827b061a 0x9e2186c41502b2 0xa76403829d05f6 0x24941f986c70c25) (w 0x203c7a282691c86 0x165440381c505f7 0xa7a0e2c367053a 0xa76141827d1f92)))) (q (q (q (w 0x3640ac81c5100e 0x5647a8830c838b 0x13e4578429f89f2 0x56414f8cc5153a) (w 0x20140e28279100e 0x7160ac85ed002e 0x9e637080eb1ad9 0x56214fcdaf101d)) (q (w 0xa7c2ca82fb22ea 0xa7e0e284bb06ce 0x20140e28b4d0691 0xa7e4038017053e) (w 0x60c12b84950699 0x13e45f190991316 0x56414e80d88307 0x1974159815e85f7))) (q (q (w 0x2eac4c3415f8cae 0x2a040af82e3069a 0x57e27c8be303b2 0x33147ed82e7139d) (w 0x202c0ec815f0b1e 0x36435884f905f6 0xa7c403801702b2 0x24a40afca95038a)) (q (w 0xfca0e2c017100a 0x431214fc68f1dce 0x156c2b683f30882 0x183c6fc42e78a76) (w 0x1a3c4e0829f07e6 0xb9c3ff8acd184a 0x18ac27c85ef1a42 0xa7e06c827b02be)))))) (q (q (q (q (q (w 0x201414f814106a5 0x56406c81c5053a 0x5060af85ef002e 0x5060a082fd0389) (w 0xb9c3008a0d074d 0x17bc6908353125e 0x57c31585b704f6 0xa7440282dd09f2)) (q (w 0x7140a086b10306 0x57e00b815901b2 0x2f2a0d9c1b310a1 0x197475a82e304ae) (w 0x273c70d8b090406 0x6cc27c838f1a22 0x2f8c14e815f198a 0x1ac427c81410306))) (q (q (w 0x201c0e280d902b2 0x29e410484188283 0x9f41c78d111faa 0x4804393415f872a) (w 0x5642f681408307 0x71640784d90283 0x8b43158eff1b8d 0x36412d88428407)) (q (w 0x3aea104c159038a 0x96c3de87f3207a 0xa1c13d866f0636 0x5640a0855701b2) (w 0x8248ac81c51d7e 0x149428a42098282 0x11743688ebb242a 0x96e2ab86950f66)))) (q (q (q (w 0x11434c8a670f8d 0xd9c143820904b6 0x50406c827b038a 0x3b243e6404582b2) (w 0x3aec3e242098f66 0x48c27485070f56 0x364143856302be 0x1a640ac8141038a)) (q (w 0x9ec091ca7704b6 0x5641438367038a 0x1140a0855701b2 0x7140918808808b) (w 0x9ec0ac828706ce 0x15d42f7855701b2 0x5642f680450282 0x12f400e87bc808b))) (q (q (w 0x762ab81591d92 0xda41d6904d19f1 0x9c485c83370672 0xa0c13e87d903b2) (w 0xd7c40541238aae 0x11400e81c50246 0x50406c8159050e 0xb4c5b281ca803b)) (q (w 0x115c326860119f6 0x9b42eb83bd07e6 0x1984332867b1382 0x2c0410186cf0bde) (w 0x7431585751dfe 0x3640ac81c504f6 0x11416e81410aae 0x50430d81590bda))))) (q (q (q (q (w 0x1ffc62a8800803b 0x7404788050aae 0xcdc13740458282 0x23c00e880504e2) (w 0x11440581590282 0xd641018c74808b 0x48e2ab862b0d9e 0x129c3e38cb90d25)) (q (w 0x18ac45b81591a4e 0x9ec09189af0aae 0x20142ba85ef01b2 0x57e00e8141011e) (w 0x175c3e783a90d25 0x80c4e0826d03ba 0x48c42889af02be 0x2c0436785ef0cc2))) (q (q (w 0x36413d862b0aea 0x74402855702b2 0x11200ec141011e 0x200c0ac801d0bda) (w 0x1d6c2a08444803b 0x81c3938a2d2252 0x361c2258315067a 0x5fc3f182871506)) (q (w 0x228433c8d6c808b 0x319a06cc17d055a 0x48e1d483d11396 0x397a0a0c0650e65) (w 0x12e440a41598ea6 0x241419c87fe82bf 0xdcc1d582571a3a 0x71619089c31b4a)))) (q (q (q (w 0x71463580a31c2d 0xf1c0078417101e 0x363c7e38bc70206 0x11c425c8f25095a) (w 0x27543ee40a3803a 0x7483680a30f9a 0x35c6c7899c8147 0x127a0eec4710972)) (q (w 0x80e1938cb50a02 0x7405181dd0f8d 0x502051c801100e 0x336c4d280151952) (w 0xc4406c40158886 0x3660be900d1152 0xf4a103c889108e 0x3f347f6859f183e))) (q (q (w 0x36947f78c5b0812 0x5f44e18e0104ae 0x201c358820713aa 0x81e051801d20da) (w 0x96e407906d0039 0x9b67d880490965 0x9be25785f90439 0x134c037854f2351)) (q (w 0xe6c49983f304de 0x12bc2fc858d2426 0x7406d85e10d62 0x357c09184de84e3) (w 0x4bc2768be70ae6 0x1ac466f858f19ce 0x17840be8d1d003a 0xfbc13682708247)))))))) (q (q (q (q (q (q (w 0x11c424b83f30a32 0x12bc00e85f90736 0x12401f826e84e3 0xfea01fc3bf0966) (w 0x7fc895822d120e 0xfc090805104de 0x12bc909893304e2 0x347406d81231012)) (q (w 0x7408a84710fc2 0x1ffc405817d0406 0x81c051825b007f 0x19446b40a3900e) (w 0x7fe79b87c68247 0x6fc6b4422d803a 0x80e0bb820284e3 0x6e42d782490435))) (q (q (w 0x3c6b182c30466 0x17441e086390d86 0x263407481cf0966 0x7456d84711182) (w 0x2002124c3370b26 0x2e9452b40a38146 0x25743e381230f5e 0x23fa091c3a91d62)) (q (w 0x234248829d8342 0x1a3c31883f30c2a 0x230419b86cd0d9e 0x1ffc09184b301d2) (w 0x48e63a801d08e2 0x203c14fca590fc1 0x201c00e906d0246 0x31842e841238146)))) (q (q (q (w 0xb945258337039e 0x11c425c84ad01d2 0x52161c2ad003a 0xddc0e28da5067a) (w 0x20040be83211c02 0x203c3ff82c30f8e 0x17d4315906d08e2 0x48c403801d065e)) (q (w 0x7164ea87ce8247 0x862161cb771495 0x1b24037863104da 0x67406e8665001e) (w 0x243446280ab05a6 0x3ac463a81b5157a 0x48c0ee84710146 0x67c09f406f803a))) (q (q (w 0x306c71f8077193e 0x360c59883f3001e 0x43e457c80d71b0a 0xcbc2fa84710972) (w 0x31844ca89c08147 0x30920cec62b184a 0x6d451082d70cca 0x7405187c68433)) (q (w 0x484c05f861c84db 0x12cc12983c10466 0x31dc5c280e91d66 0x67419b811b06ea) (w 0x86400e80db08e2 0x48406d805f00ca 0x2ec1018a410fc2 0x203c3ff826d1002))))) (q (q (q (q (w 0x1bc051906d065e 0x1be403801d0246 0x28e03782070251 0x117c52c8a2b20f9) (w 0x3564324839b0c62 0x17648a5860f0372 0x7465b906d1e1a 0x28c05fcc751d62)) (q (w 0x2bfc6a140a380de 0x12bc01f812918ea 0x28c0ee914b0a72 0x32dc8368f0d0bb2) (w 0x2d5201fc01d00de 0x12b4081800f15b6 0x7423884b921f2 0x48e0e287cc8147))) (q (q (w 0x48c03785e70811 0xfc12d832f0146 0x40c461240a380de 0x164c690824903da) (w 0x20e42f388511eaa 0xcbc03785d90146 0x28e403801d007e 0x164c87681ed136d)) (q (w 0x11c45aa81239eaa 0xfc051819d803a 0x12841e9403f80de 0x1ac424b80150a9e) (w 0xdcc12b801d08e2 0xc841d58da506ee 0x7479b87c71a3a 0x96c00e8f370176)))) (q (q (q (w 0x31147f64015807e 0x3ac45ea406f844e 0xfc00a88010147 0x183c56b4015900e) (w 0x14e42048128838b 0x3c3465b85e7017e 0xfc00e8f3720da 0x380440340bf802a)) (q (w 0x1e148a78c61066e 0x7c47aa85d1101e 0x176405f862b065e 0xfc79b906d002a) (w 0x243c4ac4015803a 0x7401f8015021a 0x421c00582c4802b 0x38c2fc840f1442))) (q (q (w 0x148434889331a1e 0xe7c3188b5b0d92 0x2fb483684711ae6 0x15d2005c823096a) (w 0x1d4052403f8bea 0x35640cd82c5010e 0x24ac1ac8f371266 0x36245f6800b06ba)) (q (w 0x2f7c5e38fc7073e 0x35cc5ad85211046 0x2e25a8471007e 0x1b24005890f15c1) (w 0x2f7c01f8d730c62 0x742388015096a 0x564008c130017 0x2c3ff86471015)))))) (q (q (q (q (q (w 0x1ffa01fc00b0bda 0xfc605835322ea 0x543e3403f8016 0x5600e803f1e6e) (w 0x14ac046881902c9 0x1a411787e102a6 0x11e400e87c714b2 0x1b3c347863107e6)) (q (w 0x31d41ac904b1816 0x3cdc005825b002a 0x56403803f003a 0x3a1203accc50015) (w 0xf6c3d991c90882 0x283c3f38103001e 0x12b46c783a9070e 0x3c9457c87e50406))) (q (q (w 0x11c43e68a9d0972 0xef448e87e0810f 0x22b4400880b0406 0x244425683a901d2) (w 0x7423884b91e4a 0x1f1c005825b002a 0x96c00a801d010e 0x1f1a043c00b0bda)) (q (w 0x54043808d800e 0x740ff800b198a 0x162200ac80700ea 0x47c7fc816b0882) (w 0x415c104407580d2 0x21e54b87e7153a 0x3c57e8dd71375 0x2abc73e866f1632)))) (q (q (q (w 0x2c2888d8307e6 0x12d45ef890f091e 0x29600e8471002a 0x2943ec8ae11559) (w 0x39f44078aaf010e 0xea454583870d26 0x123c2888d8307e6 0x12d44118bdf121e)) (q (w 0x542f6803f08e2 0x1d4116801d0016 0x2fb407484b50016 0x5400e88230752) (w 0x3dd4548813e8017 0x57c0f882f4802b 0x451c608403f8212 0x21e835825a80eb))) (q (q (w 0x5ac1e180790029 0x2d7c04b40158972 0x1f1a04bc03d014e 0x15ba052ceb112ba) (w 0x12e45148501002a 0x7405287c70fc2 0x21c12d800b0a76 0x2fe544800a814f)) (q (w 0x3ac45d2808b012d 0x34243f087af08b6 0x21c05f80a714b2 0x15742ad83f30a76) (w 0x399a043c25b0016 0x14ac23887c70972 0x2c2ae855b07e6 0x31ac1b94097803a))))) (q (q (q (w 0xc8401f8337012e 0x96c00e88010f8e 0x110c5ec403f810e 0x36942b891f704ae) (w 0xc8405d915d06ee 0xfcc1fa85571002 0x45412d855d0ab6 0xfc005853b1a12)) (q (w 0x28c0058557100e 0x35c6c1403f810e 0x33ca043c4710972 0x6748a540978bea) (w 0x15742ad83f311d6 0x4ba051c01d0016 0x25c4058cdf0b1e 0x110c1538c310816))) (q (w 0x1f8427484ed0882 0x80c2b785712352 0x20043ff88090176 0xfd42ab853b0146) (w 0xfc475808704b6 0x2c2ae855b07e6 0x97803a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,12953264180),(5,140202632470649),(8,1148544363044741160),(10,532378597948681272624333258785),(11,66527433515093),(13,139103321989303),(14,17114497145),(15,7932924201697455186054),(17,2213848004917117108228),(19,990910679572848773),(20,990900230655549573),(21,7637744768020833730696),(22,7231862353554964619397),(25,30831297996714905113403396),(26,4764934151),(30,7674638256168252833927),(31,1148536110600069160),(34,309516445471715248288376889361),(35,8523427190833897922695),(37,77077581330131985739735080),(38,70126183936238790938525736),(39,9372063008604333727829),(41,391835709717291015),(44,752682354924100121503320973317),(46,1842020079102066713),(49,22541934731281),(53,257522661221307960915172458512),(55,37782621617138756137476149),(56,84121834545192),(58,69219120722232883017269396),(59,84121834528808),(60,84122371432488),(61,52896666505286962776145960),(62,648593671881523241),(63,684629066171596841),(64,9371648620262064889941),(65,38386900045998382567800838),(67,968391031631585332),(70,12952436760),(71,123703179010133),(72,108313439338637),(73,100609676443681),(74,932347388990988431),(75,77076953965175497128943656),(76,139102516093015),(78,9334737114967692730421),(80,12913153249393488019533),(82,106113408499736),(85,117108995498036),(87,1270064574820999191),(91,4612235524109293625421),(92,127008962437172),(93,123155503390753),(94,8265109719557211693089),(95,140202161938528),(97,84122639949876),(98,4564077015301018323142888183889961),(99,108310284689493),(100,1013428677709635731),(101,117107988783156),(103,123708011634845),(105,84122639835188),(107,117108257234996),(108,3800466164085841895449),(109,117108525670452),(110,117107988668468),(111,119860794851527),(112,139103321989175),(114,302088200883787143912926838834),(115,968374536943902772),(123,51682885427207),(124,69827377356839),(134,968374534258720808),(135,69219305198682468769243342),(136,1008892088639037473),(137,117659959222405),(140,139103523578070),(145,9408879935013968576552),(146,53882311630898),(147,65289927318514506325500039),(148,1035933475532513344),(149,90169886793780),(150,70124191530241297738801192),(152,136354542051413),(153,69521167552040125416415272),(160,14811038588914364183625737),(161,1130522268155822230),(163,544757998046270071656327864399),(164,69521425955105633276846121),(166,1139534415212552337),(167,1139534415212847257),(168,824226905892225049),(171,38388006895679900590964765),(172,122407576609154683120484422),(174,12282232896),(175,8486470664937018941593),(176,67405731997284298554245260),(179,38388006918203397829484569),(193,17531453733450004876558340),(198,923344037020311688),(199,123705863938064),(210,5755942663878540451868),(213,90170222338100),(214,7969862720892540354693),(217,1026875694917255192),(218,95118829191208),(219,1040432129505288244),(220,125905692565544),(221,90718635196456),(222,544992185599828009),(223,125905155432488),(224,1824008432324231172),(225,125905692565556),(226,1044961022799355944),(227,125905155432500),(228,824194469426700313),(229,1026915284114505769),(230,1026915284114505781),(239,17115838899636491119977047892611629080),(240,17531416839961858464342022),(242,32945590051500394952376348),(243,237713202851774116047855476780),(244,100617059360808),(245,96218475716648),(246,127005338427432),(247,100616522227752),(248,127005875298344),(249,4685650138779482936293456611811368),(251,70126220951326327856840836),(252,1139534965237276850),(253,819750800901324841),(254,1035923583015108649),(256,21104009709398449416876611255142981687),(257,68725986828317),(265,117112150016204),(266,66526292647977),(267,5152358506508902427667935247147048),(269,1044931881714614312),(270,8560081975006121230376),(271,1044926384022028328),(272,1044931881714384936),(273,16711688345),(274,68726724984883),(277,220455974060076),(285,4686035998006323879961),(287,572025876515356719),(288,309521885748574968614087933996),(289,68727664771117),(290,76469022671121025300078633),(291,9408974489709651165238),(293,8302007728899263537305),(295,119989651124386389173518340),(296,33549831559837081724575750),(301,140202161963129),(302,38385793128747474153087001),(306,4685941425712012869679),(307,77078282337941882249027756),(308,140204712845502),(309,136904298405928),(311,8449401510561984184360),(312,8560320671282050932776),(314,8301904111468586385432),(315,16040190086),(316,122407318197095717618630660),(322,292766964148076561),(326,106114751782952),(327,97318524297256),(328,127005338173480),(329,4686017986907825692697),(330,139102986444983),(331,12483698833),(332,1787959292192882713),(333,11879686184),(334,11073413173),(335,85770296369205),(336,1139528365683712054),(337,106114751537192),(338,136903627317395),(339,11879456808),(346,549493036313665555),(347,10773348932546904498180),(348,12282388532),(349,12550823988),(350,12013690932),(353,14646962521644497838084),(355,51682885181459),(356,572025875844210733),(360,123709353599129),(362,11946590260),(363,97867541938228),(364,117108995416116),(365,563009333559205917),(373,37222765414830631040042396389602672680),(374,38387896246718663949074440),(380,3394583758415998672949),(382,125352714969173),(383,1270064577035599899),(386,727940178971597763232290635782),(387,571990141984759834),(389,1148544913942167745),(391,38387896246718663948828679),(401,4685909879623900176409),(408,19345063877848428137775132),(410,37478951172067865758367772),(423,106115690905654),(424,1148544910853832744),(425,9408879935012694573097),(426,71939646596776401702412313),(427,1148545463831027751),(434,77077581330136376671658009),(444,77078245444453733084176416),(449,127008962355240),(453,563016480653418504),(454,314474553374961569013124489260),(458,68726255427661),(459,1159778960949688950461905772901964770034515974),(461,1044961021927202980),(462,1013427027905290373),(475,572025879065714767),(476,468429891281559557),(477,98531291680774055686422596),(484,311998673296354778566795640857),(485,1139534413735321653),(487,1144040757646008425),(501,224306412503116),(504,37782621554081212985098284),(508,57180846399558),(514,69826370838587),(515,1044961022799651021),(518,14228693133),(520,42208120870445093193144868982560727069),(524,4464566976134622248968),(526,69827377635407),(529,37782141844153106822406162),(531,1139531658983940181),(532,562980193548214313),(533,106115355615377),(537,53332153065494),(541,77077211823232328862720041),(542,15090008645184774283296),(543,218254735982601),(549,563003284902903825),(553,21104030036372685446239567487525290016),(556,141574580194053826960681857043696468557830),(565,11602063208964857975671800951727438177526618636332),(567,15052948535398095282194),(569,9335092958719735668914),(571,414377898653687813),(573,1017926779175133331),(585,7859258839083149664308),(588,4686035999657739141205),(590,12281446433),(592,53332622712849),(593,572025878663061551),(596,1139536058171293783),(599,125905154768936),(603,977398225181523992),(610,4095636603756207259692),(612,2515266404552699306403863017496580),(614,224853819129881),(619,5111741693517274775415497819602997),(620,17114833121),(622,105785695184723516353790014),(623,2555883222985489329609869976092716),(625,2039848),(626,463918594536169494),(627,2576168107864461350941290377101356),(631,8486529200182671515712),(639,4649142491166938611741),(645,32946770778245046251143196),(647,33249297426088228964261943),(649,117110270533684),(653,85770296270901),(657,76472970765273749857050711),(660,572024226576769071),(663,139103053660317),(664,38388006918205595376345110),(665,35737684910105),(666,8412688192241069621380),(668,1035911485299957784),(678,38085000704551694606196761),(687,1139536612759625780),(699,8302003222551192674454),(700,314456416978594864540265103366),(701,2109618215805171263175116624281616),(703,702640713217089569),(705,68010194893611054184792209),(712,8523219990610918957096),(716,563017029201076269),(717,37782953708079925550268453),(718,55531981676597),(720,8302016736649616670880),(721,4612154448320548741165),(722,1416262035217067225583749366279567945563971608),(723,42208120882845048719669029824731029639),(726,8707908163813706997813),(729,584376917884796161216939851828),(730,8707908163809546305621),(732,38388006931717495716503634),(735,37480242601799905253564444),(737,4464607518428148318249),(740,3837386676580475330592),(741,69825297080375),(742,1031430429822074932),(745,544992182982221831),(746,1044962121573064870),(750,139103322153046),(751,707149264204210309),(757,125906362728488),(760,128108608659496),(761,9408979010356273111092),(762,15638257704),(764,15638241320),(765,136904835899432),(766,572010484829167648),(772,3837386691972967055367),(779,1026920776773312566),(780,9335097462319832473640),(793,9298172429176966397977),(798,554003234286264407),(799,38388006891179600975142974),(800,1044930230432989224),(801,436900846740611104),(822,1031410636598706216),(824,136904768757973),(827,136904567349401),(831,27203967239140393892331529),(832,5841574154027142235941699756163081),(835,71335183677888220447023154),(841,544974042382540825),(843,702645111263764535),(845,8560320664683168890965),(850,722987208338893936035987955716),(853,6383294111765681569937),(857,4685972948162437439538),(859,572025879132741702),(864,11007066164),(869,4685941425715099918383),(873,213856219611140),(874,1751930493294796804),(875,216055242866692),(876,139104865656919),(877,218254266122244),(878,50583239565348),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,463922444504588329),(884,4362559541),(885,1639370194458026028),(886,572014334193311791),(887,3186967),(889,1416262035217067225583749476978046786330763288),(890,100615582801972),(891,16980476083),(892,3350807),(893,3186971),(894,4686036000755103023164),(895,3691192327),(896,3318043),(897,3350811),(901,3318049),(902,3350817),(904,106113677393948),(905,3252517),(908,14905541237433698803765),(910,3252519),(911,8302007697010741805108),(912,3350823),(913,216057927548972),(914,14646976032994075500562),(915,217707194990636),(917,222105241501740),(918,224854020571180),(919,960656281524044007686373842949),(922,3285297),(924,3350833),(925,216060075294796),(926,68726725025845),(928,37479061866046405432672284),(929,3350845),(930,3187007),(931,2361467000100808409132),(932,70126146885093315647807548),(933,9408879932815282184399),(934,4612104899927413997584),(935,1040437629076996246),(936,436899197473005597),(937,3318085),(940,3252551),(941,222657145061452),(942,14647120165776485146642),(944,14757823148216879308818),(945,218259904036963),(946,224307217989731),(947,631406847849362325410199158806),(948,3318097),(949,468429893160804397),(950,140204511649982),(951,88859811125191751070040070),(953,1026906485068472348),(954,123705863938112),(956,3318109),(958,783720904169521204),(959,3318111),(960,139102919524565),(961,4685909891720541560857),(962,1026926276277772352),(963,1823975442948964358),(964,8117540287063797211270),(966,70126220505415531740192793),(971,2555858464184223903071264458350610),(972,65287787225962336526418065),(975,140202833862860),(976,1134992872366907445),(977,1148544363515281623),(978,2213848004917117394950),(979,14905424110857367175174),(980,1148544913942257870),(984,4686036000755102965813),(987,38388006918200099294650412),(988,1148544910854660136),(996,38388006927186405009727496),(997,55531041890345),(1009,562985690569449504),(1021,1044941227563221032),(1022,4686022491058282971183),(1033,38387896039554180803002384),(1035,571992890830880815),(1037,4612122903328390979609),(1038,563017030140862524),(1040,3173213809135472132100),(1042,69521536635570073923379337),(1044,140203236565127),(1045,9298113876332685008950),(1046,127008962633926),(1047,50583239622709),(1048,3320765255823787294745),(1049,468400752277372933),(1050,1148518514588811287),(1051,1035875746742345753),(1097,56631157776466),(1099,104465886789684),(1101,106113409425448),(1102,69827377741886),(1103,572010484829167671),(1106,69825297276990),(1107,66498188870676753547427984),(1108,4026982453),(1109,1148555909259911376),(1111,56631157776406),(1112,4685936895723972141081),(1113,1040457422231470120),(1114,47832447057945),(1116,1148518521837371432),(1117,572017630178107414),(1118,51682885394454),(1120,34088551882774),(1121,869299192224423976),(1123,84122639843380),(1124,35737685082141),(1125,463918594938707993),(1126,2662693),(1129,8117540287063797211188),(1130,9297861658260072210456),(1132,3542202753600629358668),(1133,106113677860960),(1135,7969682573058013659200),(1136,9335065932174102036695),(1137,76473819419125717931425844),(1138,572017632325853206),(1139,1031448572635545640),(1140,37782621459499023270739972),(1141,69219046912733641701752872),(1142,106113677860892),(1143,88521223381056),(1144,32989040255012),(1145,86321931657268),(1147,1135023664799686749),(1148,8523427204578262851624),(1149,88512363937800),(1150,8523220010955307024424),(1151,3691421732),(1153,16980418780),(1154,3320765255823988736044),(1155,9408839381174766108724),(1156,64986515060298955814387752),(1157,10537295924),(1158,14295392308),(1159,117107988676660),(1160,990910129816936500),(1161,468430991934496847),(1162,57181383073797),(1163,16980295892),(1164,3800484189480541011972),(1165,1139528917520195737),(1166,121510330744989),(1167,15089679859869974413318),(1169,16980385997),(1170,140204713033943),(1171,69219120677191388044173457),(1173,140200551833772),(1174,9297843613625530097688),(1175,71939794170730649035915316),(1176,38219686411669013610102318851149856792),(1177,12483698728),(1178,725165861937872960),(1179,88520954478620),(1180,9335043393277592772662),(1181,9150598488138068787264),(1182,8301994186211859808392),(1183,69825498669118),(1184,7969961814377993674887),(1185,4827787959671241677736691741655065),(1186,1139534415682797773),(1187,100616455241779),(1188,14363033724),(1189,46732801024005),(1191,8043753310768959438996),(1193,8412679184492260171830),(1194,118207768879236),(1195,84122774044758),(1196,12282134580),(1197,100615582834820),(1199,563017030140600349),(1200,55529364168745),(1201,117108257235078),(1202,16980386011),(1203,69827377725500),(1204,571992890495336480),(1205,571992890495352870),(1206,106114617499808),(1207,707149264137011332),(1208,86321931657350),(1209,7969714102104837128325),(1210,5570527285),(1211,8117490716677745311889),(1212,4095636601008770613294),(1213,9335016377178527531072),(1214,38387195238940657437827113),(1216,83572547723273),(1220,572010484829143110),(1221,563003285439995957),(1222,34088551882790),(1223,463926291520200745),(1224,139103589269544),(1225,468429892288651341),(1226,127008761045032),(1227,6752183906659956334624),(1228,869295345074798742),(1229,100615851122740),(1230,7969961830870332522548),(1231,571992890495377446),(1232,8301994206005082398760),(1233,53332018872349),(1234,549710364953614057675222622216),(1236,309512818251381413798393987076),(1237,12953510048),(1238,387342556859727897),(1239,1026926273861558336),(1240,105007051874342),(1241,1040449723704950919),(1242,5608368711287790272536),(1244,136904768676053),(1245,9408974512256620175567),(1246,1044961021926613044),(1247,10133643272),(1248,140204578291884),(1250,139096341798996),(1252,1769983376590487596),(1254,454892702174330905),(1255,55531511914578),(1256,69827377856604),(1258,68723839262773),(1259,68725651284021),(1260,4686035998007666155573),(1261,314474551308673998739841744921),(1262,6778749013),(1263,1144053407936053374),(1264,106115691372721),(1265,9298230997419579277484),(1266,454902049835130905),(1267,70126147164337935236169813),(1268,544991085953859592),(1269,454910296306556953),(1270,136904567431383),(1271,1017933926738911284),(1272,15053106167432971141196),(1273,38387158345440414719606809),(1274,10133700633),(1275,1026920776303419446),(1276,68727664648261),(1277,292763115588919313),(1279,12282265652),(1280,468400752277372953),(1281,3837170492802037260324),(1282,90169148489780),(1283,69823509822540955417124928),(1284,1139528367697231896),(1285,8560320698774942154901),(1287,53332488495121),(1288,553978492522766369),(1289,1126024165750956179),(1291,8449581681490282053765),(1292,38387379737914290452594750),(1293,79169199546393),(1295,8560320691075139412020),(1297,436895896790343705),(1298,1139538264443338916),(1299,9408708772937080184977),(1300,65289927318514504312086568),(1304,968378385771323432),(1306,436900846605959197),(1307,563003286043729945),(1308,16979533911),(1309,70126220757660545743331415),(1310,7896161326732369723446),(1311,122602056810528),(1312,30238717452295),(1313,9298172429180926394393),(1315,38387896237737305700835372),(1316,3394583760066339667993),(1317,30240126844950),(1318,117112149426308),(1319,47832446869511),(1320,8560320698775009263749),(1321,391851654649405462),(1322,22542136057878),(1325,68725651243061),(1326,5132006768635977921441615959269429),(1327,463918594066292761),(1328,127008961830981),(1329,31435797795506767761055769),(1330,8449599696438547390597),(1331,2751725593),(1332,7969817682696907849860),(1333,1139516820879098006),(1334,1126024165952250003),(1335,1819489987679600669),(1339,563005483121025065),(1341,4095636594410358423596),(1342,954848891298914397),(1343,999917878962200726),(1345,436884902009708561),(1346,7084252354570109820981),(1349,972895731307806868),(1350,292766964349378585),(1351,562985690770677785),(1353,13503588686185123004494),(1355,1013428127953821748),(1356,7822122132367738052740),(1357,2040037),(1358,819690320177823768),(1359,16711950551),(1362,16711950549),(1363,2040039),(1364,139650863194285),(1365,106115691372716),(1367,8523409190731657134287),(1368,468427693265363014),(1369,8486475169635688046739),(1370,7969952790685863157800),(1371,118209782145156),(1372,1044925283235332136),(1373,255044061059634071796221026329),(1375,29319845718424221232062489),(1376,9408708772935536533544),(1377,123708011577501),(1378,109413689344135),(1379,38387490413869084560539692),(1380,468430992404308006),(1381,12953509921),(1383,972869339471618183),(1384,6752301054681798467624),(1385,1148541614534811808),(1386,1013428677844263072),(1388,8486475169637701173382),(1389,1040457422299242536),(1390,972865490711134341),(1391,90170490822708),(1392,16845537332),(1393,628941248031092350388593606804),(1394,896273507364388902),(1395,123708011634833),(1396,968378385771470900),(1397,70125630461850188782829608),(1398,1013431976379195542),(1399,125905154793512),(1401,16980590821),(1402,56630687973398),(1403,1067410293070004260),(1405,140203236548798),(1406,8449577176787116400692),(1407,15235055668),(1408,140204511650014),(1409,124805576818740),(1410,1139534415280054432),(1411,127008962560166),(1412,468427692124217361),(1413,139103724937431),(1414,495453140528324646),(1415,33551454891329966674599942),(1416,7896161332229927927872),(1417,100617059221556),(1418,35893516918730857462395918892006711334),(1419,7969952807179208827016),(1421,4464575972337149878289),(1423,56631627538470),(1424,139104060407931),(1425,1139533859148005463),(1426,84121565429800),(1428,954848893111279751),(1429,69823399006939383589814312),(1430,562985691240636452),(1431,139103724937380),(1432,7969952787936882098216),(1433,1013430326977044532),(1434,69827377872958),(1435,9297978754048064987190),(1437,9298194926832661831741),(1439,51133398310982),(1441,7969952794534355320872),(1442,97867072217140),(1443,3837386689776091390007),(1444,8486470664936548933766),(1445,16979255381),(1447,106115153428520),(1448,7969714102104837242920),(1449,1144039658134380649),(1450,15301812329),(1451,1026920778719633462),(1452,21103604058719614348968641140684431378),(1453,1148541614803321039),(1454,139104060350621),(1457,7047444454062500708488),(1458,11946467380),(1459,123153691631701),(1460,3136320334185749331972),(1462,16711868629),(1463,314474552710811219017844899869),(1465,70126183859667699789512744),(1466,30226540074124144762257448),(1467,1787959290313760772),(1468,106114684551231),(1470,3173083187703512612868),(1471,2576175536109455283082613892792364),(1472,8560113500202573299752),(1473,4686036000755103006775),(1474,34088551653395),(1475,53332421550148),(1476,572010485097168925),(1477,572010485097603104),(1479,21103462039768473187642116909790756893),(1480,4685909874124798533657),(1481,6174711827),(1482,139103590449316),(1483,3837386691973973729321),(1484,8117540287063797243956),(1485,139103053717710),(1486,69822679752751),(1487,454910296977645593),(1488,391843407506776071),(1489,85768416796697),(1490,106113677893648),(1495,68725651234869),(1496,68725651234845),(1497,247613700076591728398025506822),(1498,69827176046639),(1499,69825296998447),(1502,727940178971566247381821734952),(1503,8707800048278948495422),(1505,3542180230654153293840),(1509,2361444477154332344336),(1510,314456114820962973672685223952),(1511,8117526774614708133940),(1512,69826370822199),(1515,3837386676580274069545),(1517,1013430876934242449),(1518,1013427027301343385),(1520,689131016531525672),(1522,563007134804648013),(1523,68725651284027),(1524,123315045737117300424278060),(1525,468430992672219143),(1527,22542136057861),(1528,1013430327111753888),(1530,468430992672809039),(1531,1040432131048800296),(1533,1148524020133732499),(1534,1139534415145738326),(1535,499956738612125704),(1536,100061396934681),(1537,4686035998007196393489),(1538,37782510954677715259981856),(1539,69825297129531),(1540,9408307908583805607961),(1541,140203236507838),(1543,130300651741276),(1545,53330676359193),(1546,468418346409599001),(1547,572024229395554336),(1548,572025876515348512),(1549,108312969494662),(1551,468427692124086289),(1552,247720521641435143),(1553,9334520931190194282564),(1554,1148555359436914878),(1555,35737685041184),(1556,84122438541352),(1557,122604070346814),(1558,53332622827552),(1559,12953534641),(1561,105559626096665),(1562,105011884277854),(1563,1139537157682937943),(1564,572024229395554366),(1565,37936842579973),(1566,121504423968819),(1567,5963285945831363350983996258435077),(1569,563003285440143392),(1570,4021840617514677665836),(1571,314474552747722727613100892230),(1572,4021840617514879008812),(1573,563017027993190445),(1574,9408911456361258533036),(1575,1819489987478298665),(1576,14905261975772955222054),(1577,1044962122311065775),(1579,106115154444463),(1580,1126024165750923316),(1581,4648863265240792809516),(1583,14905261975772418277405),(1585,563009333156831302),(1588,1819487788119474205),(1589,85768417058849),(1590,314465183056012789434441646124),(1591,50583642480708),(1592,1139540462862188716),(1593,19647184611749197334495236),(1595,35738289020960),(1597,117110270566452),(1599,34088820334614),(1600,116004651442244),(1601,8486204919017993150497),(1604,4503229787092090940668270696914985),(1605,4021840619162602684460),(1606,8412688192243149996164),(1607,1026939476591665204),(1608,16980418747),(1609,572025878461554743),(1612,139104999653550),(1613,67103352950441142543122578),(1614,1040457421293019176),(1616,572025879065534511),(1617,1824027674583752780),(1618,1783495277937418316),(1619,70126220825214540153864254),(1621,53332018831392),(1622,4685968447310448222249),(1623,68726255427613),(1624,9408965495159814340742),(1625,563003286044188704),(1626,563003286044024861),(1627,1035951067718557792),(1630,4706091023448653364388929567383605),(1633,12953297041),(1634,6509895705),(1636,3837386668332997222436),(1637,69827377872990),(1640,117109935022132),(1641,139102516387892),(1643,382843356084346909),(1644,1144020420439441581),(1646,369324308247527443),(1647,3837386693622905561120),(1648,563007134804754509),(1649,130307430326404),(1650,109406776229896),(1651,3837386691975785865248),(1652,490938544308133925),(1653,139653010940109),(1654,2089231806845254059076751080964100),(1655,4612140932571314167849),(1656,38084963802053049397657676),(1659,572025878662783005),(1661,563017030878896181),(1663,123709890928846),(1665,16711868569),(1666,4021840609816753848364),(1667,53332622442513),(1668,53332622385169),(1669,9372080965826292457557),(1670,436900846606229533),(1672,468429892758446116),(1673,9408911450314413629510),(1674,16711950489),(1675,37782363308667531545640989),(1676,139105000005852),(1678,68725986926624),(1680,127008962699471),(1682,9335043360841999884356),(1684,16979959931),(1685,16980345005),(1686,7969714099905276977204),(1687,463901000940683289),(1689,1139534415010627648),(1690,16711983320),(1692,17114341536),(1693,8302025744948584440012),(1694,972865490711117959),(1695,6752080345311889596503),(1696,55313042283380487756718167),(1698,129757876101284),(1699,3394583758415394570269),(1700,972895731307823254),(1701,572025879400980509),(1702,9335124485017309970484),(1703,1842020078028251140),(1704,53331481591837),(1705,468429893161099300),(1706,1013430876867567764),(1708,125908041441320),(1709,8523368657785120546951),(1710,563003285842878496),(1711,563000535318634528),(1712,6376087637),(1714,1062975419294580776),(1715,2576135918400793430707230954848280),(1716,1044931881580167208),(1717,819734300642713609),(1718,53330676228118),(1719,896316941429547060),(1720,1013428677710028960),(1722,1148544913673560104),(1723,1148544913673674942),(1724,140202833731774),(1726,66498889792906709446082693),(1727,972895731106570390),(1729,972894631594926228),(1731,436884902143926289),(1732,123709488275616),(1734,8449622214436684669076),(1737,2535603288052326241976796079046700),(1739,8302025744948584366240),(1740,9408852904619844051097),(1741,53327991848977),(1742,4686035998007800373303),(1743,35737819324445),(1744,68723033915421),(1745,292768063793995808),(1746,562985691106353184),(1748,292768064666312729),(1749,8302025743848334164063),(1750,68723168157725),(1751,17114833125),(1752,968358592548855860),(1753,9408852908468806017232),(1755,8302007728900203028615),(1756,69827377619015),(1757,7969714099905612644361),(1758,7969714099905477402633),(1759,571992890830938160),(1761,77077323008157111104757920),(1762,1071980420131061933),(1764,571992890495352854),(1765,999919528296767623),(1766,7933059306387204677782),(1767,7563957791726800871560),(1770,68723033800733),(1771,1117020816129425449),(1772,436884902144081949),(1774,824257148368265256),(1775,100616924201000),(1776,8302007697010741919892),(1777,88255274626574772458553348),(1778,7896161326732369788982),(1780,16711852185),(1781,1148524020133838998),(1782,123314012683421475182051360),(1783,309503447969474753250602401796),(1784,544961945942655001),(1785,38083524775852071021019158),(1786,106115624050833),(1787,139105000063069),(1789,11953940565911451246596),(1792,4612122903329531928601),(1793,423386197419933718),(1795,122602459422802),(1796,562985690770677777),(1800,38386715538020300621275180),(1801,138544975421525),(1802,468430990793498671),(1807,1013430327178879126),(1808,563017029805056045),(1809,463918596079673369),(1810,8302034750497363517593),(1815,38387195238944507204976679),(1816,56630687997974),(1817,121504558719036),(1818,117109934989364),(1821,562985691710226461),(1823,986407079945412756),(1824,7969961814378463568007),(1825,17114833101),(1826,9335065929424986906676),(1829,140200484135007),(1832,572025879535558743),(1833,6510272597),(1834,97926828761958441661038596),(1835,999917328870719511),(1836,15944596463624),(1837,9408911461860494532791),(1839,97926828761958442332684358),(1840,2109618216107587199033608698953798),(1846,3557171245),(1850,116561924366501),(1851,140203236565190),(1853,1013431976445812881),(1854,1139534415213011092),(1856,544996034964398118),(1857,544992186538844167),(1859,15101280465),(1861,4685765758937326624785),(1862,55529028624425),(1863,139101174235188),(1864,1837521980522930254),(1865,139103590686877),(1867,62871263855890825760309384),(1869,314469716896762211421487816748),(1870,55528894382085),(1872,463901001746030614),(1873,572025878663061566),(1874,55531511930965),(1876,2751668246),(1877,47832447131673),(1878,1139537714687484116),(1879,56630687506451),(1880,12953460776),(1882,33539064520742),(1883,60480052568151),(1884,38385719337267581029810204),(1886,495453140528414807),(1887,68725181423645),(1889,47832447000584),(1890,544961945942671367),(1891,139103322218702),(1895,4649011904371877331020),(1897,47832447107091),(1899,562985691710447648),(1900,722988418703555085364703068164),(1902,7969961801733610037300),(1903,423386197419933721),(1905,68725986533393),(1907,127008962617540),(1908,139652338819167),(1913,1139534415213011140),(1914,563017029805154349),(1915,562985690569318417),(1916,84023517582450822507331602),(1918,999917878961578119),(1919,140203236532443),(1920,572017629976780822),(1921,38386900045993434027507756),(1922,544991085618315332),(1923,4027015221),(1924,123709689569425),(1926,1135033558257049705),(1927,76473044561290229835415580),(1928,292758717542432797),(1929,1144037465621504206),(1932,454892702644117512),(1933,3320796782121629925382),(1936,571992889958408224),(1937,463926292795285545),(1941,55528894382121),(1942,125358352932996),(1943,139104060407987),(1944,1148544913942167758),(1946,67103352950413652806238343),(1947,999917329071923353),(1948,6778691666),(1949,50583239770118),(1952,8322211925),(1953,1648378493358686257),(1954,140204712845519),(1956,1031424930250530868),(1958,4686022491057880162372),(1959,391847256133115929),(1961,117661570228361),(1962,140203236565158),(1963,252559415014366390889543426054),(1964,1071984270166999175),(1967,463904850171043881),(1968,4464575966839121977352),(1969,4685972942113311342617),(1971,70126220505415531538866201),(1972,4827785482278566801817606686490711),(1973,1139536614034538548),(1975,549493036447866899),(1977,51682885427219),(1979,7969961814378463568008),(1980,4685909891719199383577),(1981,35736879603737),(1982,4686036001857030864941),(1984,8302034749398522790045),(1985,572008833883758630),(1986,391851654649405465),(1987,1139534415213011077),(1988,252558206272996199300352745478),(1989,436884902009765913),(1990,38387232159450402621153321),(1991,4612122914325856264217),(1992,1842007985816510510),(1993,572013783833829438),(1994,31131795439656287464644612),(1995,563003285440045109),(1996,436884902143983641),(1997,38387232159441056772317225),(1998,69825498677327),(2000,25993934493259411985842180),(2003,68726725238869),(2006,463904850170945558),(2007,468400752277356569),(2009,69827377856572),(2011,118209782268051),(2012,314474553005990655443782287404),(2013,572010485164728400),(2014,56631157776435),(2017,454896551270432809),(2018,14160724053),(2020,68726255525973),(2021,27204004159657834113449988),(2022,68723436593188),(2023,572024229798355023),(2026,68726255476821),(2027,69825901322327),(2030,1013431426824708302),(2032,314474552304838721562902642716),(2033,8389091381),(2034,468418346275381273),(2035,38387232118904810627211272),(2036,38388006895683750760710169),(2037,68726725271643),(2038,68726724976693),(2039,1035927977974374454),(2040,436896996973273113),(2041,3763527634444456624153),(2042,30829748429675369062522886),(2043,1819524072808636460),(2044,544979540074897433),(2045,7674624745370176069774),(2046,1819489987679658030),(2048,74223209586766),(2050,563000534513254429),(2052,240189082819664412155060797484),(2054,247727118711201797),(2055,2398355985748178935849),(2056,468430992672546863),(2061,436895897461628957),(2062,47831507476487),(2063,468412297619251205),(2067,571992890495377430),(2068,8302003220901925413017),(2069,572025877991931983),(2070,46733271146501),(2071,12839492374438441771036),(2074,68725584339004),(2075,563017030409134125),(2076,1139531662205157400),(2078,123709890871453),(2079,4686036000755103023157),(2080,8560329705974398378119),(2081,30239321432071),(2082,896316943107244164),(2083,31435871780664538833403927),(2087,572024230267854903),(2091,562985690300915729),(2092,100616455241780),(2094,14647106630235101274130),(2095,123314270987379752888311884),(2096,100063947268149),(2097,454899300049428509),(2098,100615851286580),(2099,123705863905296),(2101,105565331103797),(2102,140204712845525),(2103,68726725025851),(2104,51132995616845),(2105,69825297096763),(2106,29140413915141),(2107,441397847553171506),(2110,1035913684323213340),(2111,869295345343234198),(2114,9335079443514820132892),(2115,123708011577497),(2116,35737685041193),(2117,563017030140936269),(2119,15053115172981817532478),(2120,13429792686745225437225),(2122,1026908682682105910),(2123,5756068766866458976280),(2124,30240126869509),(2126,29140078370845),(2127,563000536124137532),(2129,1144053408338002020),(2130,468427692728418312),(2131,13503588675189469765710),(2132,88520953921552),(2134,129757876101316),(2135,139103724937412),(2136,2039908),(2137,70126220505421030774784055),(2138,255033179546553311831286497284),(2139,88255274473445787856863236),(2142,37480242588286357860892700),(2144,1677901829),(2145,441397847553171511),(2149,16980345006),(2150,869283249036984348),(2151,1035927981531652233),(2154,37479061866046405432614940),(2155,37479061875055253954797596),(2156,3136297815087563980804),(2161,7010587004604886327383),(2162,117106310848599),(2165,53329065615377),(2166,127008962355252),(2167,1842040971433844782),(2169,2213848004916915970054),(2171,56631157809239),(2172,8523368657784918974599),(2173,139103724937428),(2174,4685936901221664596009),(2175,8117540287063529193620),(2179,116556286443604),(2180,314470321470447071964445335577),(2182,100061396803607),(2183,10773348929249242054660),(2184,139103590424753),(2185,14362312789),(2186,423386197420032007),(2187,2535571094356827459098052686889001),(2188,19647295310230786880356356),(2189,38386715538020300755558444),(2191,27203708975713964955967520),(2192,5792966772361092276360),(2194,122608030015634),(2196,53332421566486),(2202,4362280977),(2203,1130507972356915350),(2204,139104060465372),(2205,702645111263600673),(2206,983142),(2207,307028474806638644704122732566),(2208,37782068178787746623897644),(2209,124807321936022),(2210,9371981942711529709673),(2211,1031444175731146949),(2212,125352446451797),(2213,126459139006569),(2214,4685909891720541642777),(2215,1026904286045216792),(2216,3557064723),(2217,47830903496723),(2218,3726535069854014488582),(2219,14905541204447678767136),(2221,1139531664957358240),(2222,436884902144081945),(2223,47830903496711),(2226,571996308270952321763145040020),(2227,69825095983126),(2229,571987392802971689),(2230,123709286195287),(2231,123709421158521),(2232,100066027642933),(2233,9371959417022582866041),(2234,125348016988201),(2236,116011228913830),(2238,1067422939064475677),(2239,869299193499558033),(2243,53329065648153),(2246,8486515701484524347494),(2248,38388006873160803882016809),(2252,123708011454489),(2253,35736074264584),(2254,59927410679853),(2255,69827377405997),(2256,136904567431381),(2257,106115154256017),(2258,88859885128365020432220200),(2262,1139537163924217958),(2264,1139533865389334624),(2265,106115624206369),(2267,314474552378625695109095997484),(2268,418865005472260125),(2269,1837521980321570894),(2272,8302034752147167641757),(2274,55011880739619910873260086),(2275,314463973687462303788863660064),(2277,7821982504282990583861),(2278,138542827626549),(2279,562985691509088288),(2286,38388006891177951707627582),(2287,2576168106051072734124731871535159),(2288,1139528367697559616),(2289,7895909093815544946774),(2290,314463973945725730219746582572),(2291,116555010973737),(2292,106113676836889),(2294,9408852906269581377696),(2297,9335092958719668560078),(2298,53332153065504),(2300,116556353568855),(2303,572025879132758024),(2305,3542202751401538994252),(2306,32988905971753),(2308,1946361873),(2309,139103590449189),(2310,1071984269294420144),(2313,102815344263220),(2314,1148541614735728785),(2315,2576106207235092483328596299292701),(2316,314466089639638480371205775385),(2317,2576175541247389840785158816604182),(2318,314474552969038610054706028588),(2321,139103322169557),(2322,572025328839942191),(2323,9335083949321189236886),(2324,8214690364031415881901383115702304),(2325,270246217769164845),(2327,61026586763311),(2329,3726625151743709724676),(2330,1148555359906357420),(2331,14499703845221684592716),(2334,999917328065290387),(2335,34088551882759),(2336,563017579560869933),(2337,122106193546839783446552605),(2338,980486899010267923875134799940),(2339,4685941423515808424004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c57080dd001d 0x165462c86c5112e 0x23ac04b810d06a2 0x15742ad83f308e2) (w 0x201c00e803f0016 0x1f1204bc00b0aae 0x15bc28091e9014a 0x96c29d8d3902d6)) (q (w 0x15742ad83f3010e 0xfc04b801d0016 0x360a04bc0bf007f 0x11c425c829f01a2) (w 0x15742ad83f3003a 0x28e12d87c70016 0x7405180870f8d 0x2c2ae855b07e6))) (q (q (w 0xf403f81688147 0xaa40c6808b0a56 0x30cc3d787e108b6 0x4541f9816b02e2) (w 0x740518d0914ce 0x2c2ad855d0a76 0x246c3f7403d812e 0x1fe190831f10f6)) (q (w 0x2c2ab803d100d 0xf61908a848017 0x22e4e88e211889 0x2164433901b0ff1) (w 0x2060408866812f 0xdcc1ba86ed1f21 0x4542051cc271fee 0x48cc389843f056e)))) (q (q (q (w 0x1544a58545194a 0x110c1ea90d8814b 0x3edc61440a78ae2 0x2fe2fa81f115d6) (w 0x204a071c00b1021 0xdd414090b70cae 0xc447fe8391071e 0x309c88f83bb1fee)) (q (w 0x32ac5c583eb0146 0x42e44d88008147 0x328c38987590146 0x15146558497194a) (w 0x309c0d886dc8147 0x42409a412f93ba 0x54e19f82f8827f 0x3cec0008713025d))) (q (q (w 0x15942a28cab194a 0x38c3e3810b0146 0x3fdc5db83748147 0x110c613875b18da) (w 0x4be6558b8b0ae2 0x59657585f90399 0x63647f90d51151 0x1f5c19b838f1431)) (q (w 0x1abc4818df50c02 0x42c3e787ab0fba 0x110c274874d025e 0x28c2b8856f089a) (w 0x300c40940a381c6 0x28c401419b9832 0x125c05289ac8147 0x29605381211956))))) (q (q (q (q (w 0x48402f805501c6 0x28e05188031956 0x29e2b984fb0fc1 0x277436e86a5105d) (w 0x33dc3f0419d8fc2 0x3f2404541cd901e 0x22e29f85450cfa 0x159479d80010339)) (q (w 0x32ac3ad8715014e 0x28c071853f0a8a 0xa9c0c98384814f 0x11343e287ad0fd2) (w 0x29c2b88a35025e 0x15ca053c0a301c6 0x2940408f3b0886 0x48402f80551956))) (q (q (w 0x200c051800b014e 0x177c4b7813e8147 0x3e2445440a580f2 0xdc35f8459245e) (w 0x372447f899f067e 0x592053cc07055a 0x28c40f78ad11552 0xa9c08485df014a)) (q (w 0x2c3d787ff00f2 0x5ac24b8567014e 0x29209fc17f06ce 0x1ebc3ff81092002) (w 0x3e740bf816b02a6 0x38c2b180bb027e 0x48bc35f40a58146 0x29408540bb868a)))) (q (q (q (w 0x30ec36b40a58f8e 0x48fc77c86f1090e 0x3c1a09fcb93055a 0x8f45ba4165a0e6) (w 0x24e4423419393ba 0x5ac27484f91356 0x64c417419d8146 0x30cc0ce8f9d0dba)) (q (w 0x294051800b1022 0xe441c784c88327 0x13e489f811707c6 0x22a4156817d0ad6) (w 0x27745d9419d91fe 0x6740eecb93090e 0x23fc0cec6ff047a 0x55405181931152))) (q (q (w 0x2ec0c640a5814a 0x2ee2b384f90b96 0x200a0c9c1b91ad1 0xa8c1bd40a5814a) (w 0x1ae450886be83ff 0x31ac24e87fe840f 0x4fa104c0a50146 0x25c19f80a70ace)) (q (w 0x2c24b836702fa 0x29e10480a50146 0x4fc3e1833703fd 0x1fe4040809702ea) (w 0x25e0b5800b092e 0x29410491b90fc1 0xca48f241758146 0x22a417c848708ca)))))) (q (q (q (q (q (w 0x7fe3f48f9d1346 0xdfa10cc389171d 0x7fc09f833702d6 0x824053809702ea) (w 0x25e24b80a3014a 0x5c4454819d0599 0x28c10482ad012e 0x23e440540979006)) (q (w 0x25c2f087ff16aa 0x265463840a38f8e 0x296756860b0c32 0x2d5c7f788470b26) (w 0x186463840a78bb2 0x12120cec60b02eb 0x252c5be846707ae 0x5f408d81210062))) (q (q (w 0x7fe0518497012e 0x2d5c053869509ad 0x64a053c0970bb2 0x7a48a589991d62) (w 0x1444008b8103e2 0x176408d812101d2 0x28c0ff80a7093a 0x29444840a3812e)) (q (w 0xf3c5a98f970b26 0x29604b85d90016 0x3c3430591391449 0x81a053c5d92296) (w 0x2e7412f83750ace 0xc4405385b71fea 0x13a445481a1047a 0x267c91f813f11fe)))) (q (q (q (w 0x125c052833f13b2 0x443a052c0a3012e 0x3bc13c87150bce 0x2940be8d6d201a) (w 0x672052c0a3012e 0x29440040a78a5e 0x67644d85388327 0x42c8a790fb0fb9)) (q (w 0x7a60c4837a8217 0x13e409f83370f8e 0x64c758819d0216 0x2940518097092e) (w 0x2cbc68581dc8217 0x6841e78b530dfe 0x22a415682cd047a 0x172c29487408327))) (q (q (w 0x12142b384f90caa 0x8f461d900d090e 0x67645482ad059a 0x6742f385e10065) (w 0x554052810b0326 0x29605180970016 0x41f43fb8aef165d 0x42e6cf89d90ee6)) (q (w 0x3afc343860b1e19 0x17648a5907d09f6 0x203c14e8b2e8327 0x676156819316aa) (w 0x23b419b8eb106f5 0x4fc3e287e903ff 0x42c0ce8a7d19ee 0x28c052849701c6))))) (q (q (q (q (w 0x288c3b9410b812e 0xcc47b8476833b 0x6840ce8597165e 0x64c2db810b059a) (w 0x25c05182ad014a 0x10143a040339006 0x3a475487c6812f 0x107c13089048147)) (q (w 0xc4418e83e11ac2 0x11342508cab013e 0xa1c5418d8700ce 0x10f4748409f82fe) (w 0x2b1a052c5450ace 0x81c27b84eb2112 0x42e052812f180e 0x20bc79d836f0ba5))) (q (q (w 0x15a48e341938ae6 0xf820cec53f088e 0x3202104c3db0cfe 0x6740c9422d9e36) (w 0x174c79d41939f3a 0x96e3ad8c4f0493 0x96c49f836d0491 0x4bc603856d088e)) (q (w 0x64e0858f9d0326 0x4104206897102d1 0x18442c985ef215a 0xe3c9238d528493) (w 0x6a4688425b8352 0xcc04f87ae84c3 0x20241c390ae813f 0x1cec3ab87cb0776)))) (q (q (q (w 0x42b2136c4f709d6 0x2cbc30582491cea 0x9b412d88088493 0x96e27484970492) (w 0x3b1478d80fd0169 0xeec482825f0cae 0x42241038a93214e 0x1e6c6278757028a)) (q (w 0x1d6c39d87030df2 0x301c27b84eb1d22 0x9b6052812f0ad6 0x1b6c07e814519b9) (w 0x11fc02b86e30e02 0xf8439587270722 0x81c210862507b6 0x301c2b5826d2112))) (q (q (w 0x9b627580a5025e 0x3c10681a10059 0x3c6c1e6802f0076 0x48f42308481070e) (w 0x67410483a90966 0xb6084853b0a7e 0x31b20cecead0491 0x15c0e982110346)) (q (w 0x1d6c6278f3b1d8a 0x68c10841d3980e 0x2e1c523836d07aa 0x111c0e98683127e) (w 0x3e74016812f0ada 0x64c04f826d1726 0x38c0aa84970066 0x1ed2016c7ff022a))))))) (q (q (q (q (q (q (w 0x68c199409f9356 0xeb432985c28327 0x27a0e9cfcf0c42 0x832108c7b50312) (w 0xb2a0edc05703b6 0x3f415880b505fe 0xe4423f83b50dca 0x13ac0338b0907c2)) (q (w 0x92622686f90e06 0xa2c81685d30045 0xa06113822920e6 0x92410891a31001) (w 0x4540aa84971d22 0x38c0e9802d0ffe 0x8b425942498066 0xa2a116c3a9076a))) (q (q (w 0x174c0ed82370dda 0x328c22687371e76 0x14fc1168ab10412 0x8b65c981d30a76) (w 0xa041da8e15068d 0x1d1439a8f3b127e 0x1c1c38287090e76 0x15bc22684470302)) (q (w 0x74c124822d0ada 0x45407181550066 0x8b601687ff0212 0x23bc405825b101d) (w 0xb32124c4f90aca 0x1a140c9c2cb0326 0x1e6c1248a930cae 0x554748875b0e86)))) (q (q (q (w 0x92627b84eb09f2 0x6760ce91a310a5 0x22400780c102d1 0x17bc3a790410bbe) (w 0x67442b88890b26 0x51405a425b8212 0x1bbc37d86d301fa 0x195c34281930e7e)) (q (w 0x11fc21083af0d72 0x19c58483e10722 0x1f2c84a825b013e 0x1514221857102d6) (w 0x13a427c84eb0492 0x38c0aa84970066 0x8b401681150ffe 0xea47e284b2813f))) (q (q (w 0x14fc29d8f9d0412 0x8440ce880e816b 0x1134223808b212a 0x42407188ef016a) (w 0x2e4c116802d0ffe 0x22e019809f04c2 0x183c7fd82770c95 0x164c2f7874f2082)) (q (w 0x67442b88890552 0x11340b58211212a 0x12642b6856f0882 0x8b404f82610116) (w 0x38c0198109005a 0x40e43ee402d8ffe 0xed41588f1a8117 0xa0460a8fe50326))))) (q (q (q (q (w 0x299c875856b0ace 0x3a443a187390116 0x13a40aa810b03a6 0x9b204fc4eb09f2) (w 0x3f9c84740b59826 0x64c165874321aa 0xe445be82b122a2 0x30547f28165006a)) (q (w 0x3aa4533856b0ace 0x27c05a808b00d2 0x13a427c84f70f96 0x304c3e3408b82aa) (w 0x28c7e284ac813f 0xbb486a40a38a76 0x20bc79d80370caa 0x3aa436e81650906))) (q (q (w 0x28c24c87c700d2 0x22c7ce8261013e 0x19bc071802d09a2 0x55424b80330ac6) (w 0x1f2c48187f0805b 0xcc27488f709f6 0x1044448408b805a 0x27e2b187f91d7e)) (q (w 0x28e016901b0fc1 0x1b7442383872415 0x1f9c4208ebf090e 0x1fa447689aa816b) (w 0x15c187890481fb 0x3cec32a8389062e 0x42744d18487105e 0x1d1a02bc53f01fa)))) (q (q (q (w 0x229418b86b904c6 0x42744d1882f0caa 0x15bc0b589ab0fd2 0x98405a8f9d00ae) (w 0x2d65ca87f080af 0x2d48c38b950fad 0x1fdc8c388d4816b 0x46441c381a1016a)) (q (w 0x28c02b84870dba 0x27c04582611f3a 0xb60058033005a 0x4bc4bc856b17fd) (w 0x23fc08586bf040a 0x45ac19f899f014a 0x13ac016803301c6 0x2da4072405789ee))) (q (q (w 0xd0c60b8f5f247e 0xab40c680bb0d0a 0x13dc27584f92132 0x914851408ba2d6) (w 0x1f2c04540a39122 0x13e402b80a30117 0xb4019800b09d2 0x3e740a9405782aa)) (q (w 0x75c75a40a381c6 0x2d6454818d1e76 0x26a46f780391495 0x259c1648499188e) (w 0x45ac7ce80b48177 0x426405d815501c6 0x38c8b582611726 0xb401980570146)))))) (q (q (q (q (q (w 0x403c91f911880af 0x1fc2051d16b067e 0x8040d087f3165e 0xcfc05288ff1ebe) (w 0x13ec04584fb09d6 0x2c04088f714fa 0x22e02b8033005a 0x42744d18219090d)) (q (w 0x22c04f87e11f3a 0xcc016800b092e 0x15e401802d80ae 0x22e16590d70599) (w 0x31143a983991e99 0x3f347e18791034e 0xabc7f683192122 0x13b427e867d044e))) (q (q (w 0x29608487c6813f 0x203205acbeb01fd 0x164c0ba40bb89c6 0xfca072c5f50c16) (w 0x19243308635080e 0x96453d40fd8ca2 0x4be2f885ae8217 0x16b20a2c5fb0ce5)) (q (w 0x54e2c985ef0c16 0x200a0b2c1bf0439 0x259469d41759bd2 0x3bfc3d14193928a) (w 0x36cc5ad845707e6 0x213c27c8856833b 0x3f2100c84b037f 0x1f4207ecd190c16)))) (q (q (q (w 0xcac9024205925a 0x84668588668413 0x3f210cc28d18ad 0x641cc40fd8d16) (w 0x15442aa810e843b 0x89e84b87d0821f 0x1c9a116c4bd0495 0x3112124c3190656)) (q (w 0x121c34e84650712 0x43c0c9424b8906 0x285a0c9c4b50a3e 0x12f46db40d581aa) (w 0x754376820e84b3 0x15547ee810e84b7 0x98618f882e821f 0x9b600781071afd))) (q (q (w 0x35a2087c10f1e6d 0x218213bc21b219e 0x2032140c87f0f96 0x479c404428b96da) (w 0x2ec2fb828b051b 0x2a6c146428b901a 0x203405d828b1372 0x21d43e5885c8517)) (q (w 0x200c3e58840851b 0x219c3e58884853b 0x3aa40d38d4e853f 0xa8e02e81851baa) (w 0x1742097c593025d 0xade2c981f10be2 0x86629682192195 0x19f44b3850b0d3d))))) (q (q (q (q (w 0xb4e4bc8cca858b 0x289a172c33b18e5 0x179456442a98552 0xbcc6ee8b8085cf) (w 0x592176c5f503e2 0x40461441658bf2 0x162c2a98f088203 0x1e7c73d42f98b0a)) (q (w 0x6560ca84c31ae2 0xa44ad80c90f31 0x3445ee84c30316 0x88c26586748053) (w 0x357402e91ba85f7 0xa2c40242ff8ae2 0x200411187c6861b 0xc3e68a87c68447))) (q (q (w 0x150c47291091c05 0x3f607e8d188637 0xcbe4058a5f0ffd 0x2ec4068aa7061a) (w 0xd268a88b58868f 0x202458f81cf14d5 0x26ac0b5811f01d2 0x2ec03483471536)) (q (w 0x2d721a5c80d061a 0xd2c400434d8c16 0x3f3c17f434ba27a 0x2b2c2a1880f0cfa) (w 0x200418680bb068e 0x201a17fd13d0696 0xbfe40682ff154a 0x2a345f782e506e5)))) (q (q (q (w 0x19c43f742e5863e 0x202440685f7069a 0x295407680f105ca 0xc3405d82ff1826) (w 0xb940d4834885cb 0xbfc89e80bb0bca 0x147c5ed8a1a85cb 0xb940b588070982)) (q (w 0x2ec17f8c13101a 0x3b4078857885cb 0x152416240f194aa 0x8fc3d242c58a8e) (w 0xd2e4ba88928693 0x3c40b782c50642 0x11f4172880f0642 0x2ec89e82ff1826))) (q (q (w 0x2a6c14040f1861a 0xa0605d880d154e 0x118c80e80831125 0x200c4658e3101da) (w 0x3c418680bb0502 0x47c61791b28107 0xbd417780e9057e 0x73c40082dd069e)) (q (w 0x1a404190b1163e 0x2ec89e880d068e 0x2ec60980f1861a 0x201c8d088088503) (w 0xb16401880d0502 0xa1c3d7818f05f1 0x1f8426085211e32 0x2ec03480f1100e)))))))) (q (q (q (q (q (q (q (w 0x466c4018811101a 0x1a40788083058a 0x9820c7c0bb0502 0x20c40842618a0e) (w 0x35e43188e5a8107 0xfcc29289268503 0x1ebc22e92150502 0x1f8440491350bee)) (q (w 0x232c1c38083100e 0x1f2c7cb8261227a 0xc34406818f1e82 0x20e07883470176) (w 0x5d440640bb8f8e 0x159473040bb8176 0x14f42a08cf081e3 0x202454d880c82eb))) (q (q (w 0x118c7a084f9139e 0x2ee14588050176 0x203405d830f100d 0x1d7492240838106) (w 0x13f4276859b0b3e 0xab44b38fb30cfa 0x5c45c840bb91e2 0x8a40f18eb4831f)) (q (w 0x1cfc36b83330e36 0x8f489f86d501d6 0x8a67fa82c283c7 0x19f418c85290492) (w 0x3a7411e818f03c6 0x78e15686ff059a 0x2904114c2290e4d 0xa2e91f8ff484c3)))) (q (q (q (w 0xb0e684853b1349 0xb161da805507c1 0x1e5a172d1ad1111 0x3fc86042f58a82) (w 0x1d9c45742f98006 0x2ff442642ff8762 0x3a41d48d48861b 0x3bcc1c3811d0d26)) (q (w 0x28a187c069096a 0x8a2199d02701d6 0x8a645486ff0656 0xab483a8fe30305) (w 0x15402f80228307 0x34cc43240238242 0xc361868870868f 0x1b6a17cc2f90361))) (q (q (w 0x1ef21a6c71d187e 0xb2a1adc7f32412 0x195479c4225844a 0xd7e8b5818286bb) (w 0x1d1c44e84c51669 0x3b41a6878e86d3 0x47453184010c0e 0x40744eb90890e7a)) (q (w 0x3aac03480830bda 0x241470a8b34869b 0x3f5c35b919f158e 0x3f8c1d885e1076e) (w 0x3843ee43778106 0x126c1ef427584ea 0x30ec009865f0ede 0xab447487630002))))) (q (q (q (q (w 0x22a4124871d11fe 0x3e1c55b922686f7 0x201c0f1880886ff 0x6844078367165e) (w 0xb0a1c4c8a911fe 0x202a161c17b089a 0x27cc40343918712 0x216a1c8c3911002)) (q (w 0xe7e041885d0066 0xe9e032817b0241 0x203a1c8c3910ffd 0x488c40743ab8796) (w 0xeee1c88805075f 0x2144243859d1845 0x1eba1dfc347135e 0x44d40e7821b054e))) (q (q (w 0xab459783bf12d6 0x23fc0d083ab0bea 0x73c153821a8787 0x215c89a896b0f82) (w 0xab447f81a10786 0xeec40583ab0bea 0x3ab430b43bb8722 0x488c41d893909d2)) (q (w 0xeec41e88471086 0x38c04143918722 0x21ca1e1c8050777 0x74433887d005a) (w 0x38c40243c78106 0x20f40058848879b 0xe461c883c287a3 0x7c82086691365)))) (q (q (q (w 0x17d475887fb0436 0xf4e400801f83e2 0x45440d088fd0f5d 0x14402a805f16fa) (w 0xb741d381210236 0x202c1e9880702fa 0x20221eac8050722 0x240c1ebc803084e)) (q (w 0x7c42ea8ec707db 0x202c1d7880f0bea 0xe46402839107aa 0xf56445800b10d9) (w 0x25a491f82551ead 0x956156833f133e 0x33921c4c3890ffd 0x14ec65284b307fa))) (q (q (w 0x34242b980e916ee 0x1940bd844d1b36 0xe261c4880a87df 0x164c3f48995014d) (w 0x213c3c2818f1a42 0x176404183891072 0x14b407240a79016 0x5f4088825310ea)) (q (w 0x267c12a86ff1eae 0x179c05387ff055a 0x203c1c8880b0106 0x410460d90ac814f) (w 0x164c3058b2f0582 0x1764503878508e6 0x2b6c47e87ba8223 0x2b48a8800f0342)))))) (q (q (q (q (q (w 0x14ec25983c116fa 0x17c1ec80e90ae2 0x48408d805100aa 0xb7423885e702fa) (w 0x392056c083226a 0x2b443a859318a6 0x203c2ea81111736 0x176405381f1003e)) (q (w 0xe4440580830bce 0x54c43a40a7900a 0x54c43540ad90f6 0xe7c056803310e2) (w 0x202c04185e7014e 0x1a3449940a78722 0x338c79686a70ca2 0x3bcc28f8f870326))) (q (q (w 0x203c056c5d9100a 0x179c87d880881cb 0x29c072880f0106 0x39da053c3911016) (w 0x21ac5808f31086a 0x396408800b0d12 0x21ec448803f10e1 0xfe04185e701ca)) (q (w 0x396448800b10e1 0x2b400590fb16a5 0xf5401f80e5100a 0xfe1c880a70106) (w 0x203a053c1f11475 0x20c01f809d813a 0x20c0168860807f 0x73c1d48b06815b)))) (q (q (q (w 0x6841c3820d0d26 0x17b43058b2f215a 0x330c3f0411180d2 0x3a3442841538f5e) (w 0x461c60983ef02a6 0x1ffc156907508e2 0xab4795885e82a7 0x17b40a9829d005a)) (q (w 0x3a3441f41538106 0x54e01f815310ea 0x9568ad8d2b1555 0x5ac40087e10a5a) (w 0xb06609918714ce 0xe2604185ed00ae 0x20c2f6909d14c5 0x2f44a38fc28723))) (q (q (w 0x14b412a884f06de 0x3c640e783910fde 0xa3443a816b139a 0x54c16e838914ce) (w 0x20c01f80690222 0xefa05ec8051016 0xab41e590750666 0x17b484283d682a7)) (q (w 0x14cc8f385630106 0x54c14e801b077e 0x20c2f6830f0222 0xfc40580bd100a) (w 0xb0442440bd901e 0x44443e88851d1a 0xf1c07283d50016 0x20c01f85ed017a))))) (q (q (q (q (w 0xc3c14f4153900a 0x2014041800b0222 0x2f41ea80e502a6 0x20c04e803f0106) (w 0x27340e78f68807f 0x27629d86610cca 0x1d743b083e9214d 0x2f40018228817b)) (q (w 0x92411587630cbe 0x27243ca88a90632 0x19f429482c9055a 0x3ac0f180ba817b) (w 0x2a4a05dc0830bce 0x1adc1f08ca3083a 0x2f623e80bc81d7 0x15401d879d01d5))) (q (q (w 0xd0c38c8ff50e5a 0x179c05d88c11496 0x1ec4164847d017a 0xee33e80830a52) (w 0x23fc27c86ff03b9 0xee164803b073e 0x201a05dd00d04c1 0x3eca01dc03f0076)) (q (w 0x1ffa05ec32b0c0a 0xf4c402403b8076 0xec403823b1016 0x1f241af403b807e) (w 0x1ffc04185ed00d2 0x83a075c03b007e 0x3e633e8bb501f2 0xda45d7898b013d)))) (q (q (q (w 0x1a407c87c90476 0xb7440380830bda 0xee01d80eb007e 0x1bfc1c08ff51361) (w 0x3ac438880eb9fc6 0xb246d685630fd2 0x54e01f867d0a52 0x14a41648eb101d5)) (q (w 0x54c3ba88010cfa 0x1ffc01f803b0f62 0x7c573835a81d7 0xec4028801019e) (w 0x10fc4df401f81d6 0x1c9c15582b105ee 0xcdc19d919f0596 0x8fc40581f1207e))) (q (q (w 0xd41ef403b8642 0x167c21f85e722aa 0xb3c3938d050562 0x100411f919f0596) (w 0xc844b3867d19f6 0xec00f40358106 0xda200fc03f01d6 0x1f240c1803b9fc6)) (q (w 0x20c2f6803f01f2 0xea075c01f00d2 0x17b403480f90f92 0x3c641b68a668077) (w 0x259c200833b1a0a 0x3ac1908cfb207e 0x17b403487c901f2 0x20c01f867d003e))))))) (q (q (q (q (q (q (w 0x3ae7f987fe803f 0x150c2c840f9803e 0x3e400f88071016 0x6846ea87e082a7) (w 0xd6c2fa81f10436 0x200475880cf15ce 0x33e01f80f902a6 0x33c0418eab0075)) (q (w 0xd200fc01f007e 0xcec01a403b9fc6 0x7e01f801f207e 0xd642c800b1099) (w 0xf0a067c0650585 0xcf405d40f9803e 0x3e2c11b8e010672 0x2ee0be8321165a))) (q (q (w 0x54e434800b10f9 0x20442fa804b01d5 0x125c00f880b1002 0x3f8c62d404b81f2) (w 0x38047c58da504ae 0x201c190817d0176 0x12e025801f007e 0x2bea05dc01f1021)) (q (w 0x18ac7a78355066e 0x483414d923481d7 0xadc2e889bb0cc2 0x3bfc07587ff03e2) (w 0x202c2fa80bb0c56 0xfc07c86950096 0x202404e876c8097 0x2004185834f1816)))) (q (q (q (w 0x202c408862b0ffe 0x12c24b801f1d56 0x3e4025834d01f2 0x3f431d401f807e) (w 0x192432884311736 0x430a01fc5f90c16 0x24545c2893f1f96 0xab40c6808b0596)) (q (w 0x9942c78609031e 0x202404182ad0bc2 0x3ac4019847d007e 0x203c4008805100e) (w 0x1ac400f85b70106 0x2aac69486ba807f 0xc5c1be8ac7066e 0x35445c489ad0652))) (q (q (w 0x203c3ff87e102e2 0xcc402404b9d62 0x12e025801e8117 0x22c40782190ffd) (w 0xfc40080830096 0x105c6a3403f900e 0x13a42938ec70fce 0x6c91183471272)) (q (w 0x18cc041801f0bc2 0x200401f88050756 0xc64454403f8786 0x197c2368b7e8097) (w 0x42d4474858f19c2 0x994164867d2182 0x22e04182ad0bc2 0x111c2b58d0513a1))))) (q (q (q (q (w 0x45c61d8e9d07c6 0x1c9c14c808b16ee 0xb2415685e104ca 0x492025c0830096) (w 0x3fac4e88ccb0b76 0xeb4224875b1a0a 0x30ec74e83df07c6 0xa645bb8117030a)) (q (w 0x1cac393808b0e16 0xab42f082651fc6 0x22e0418dad0592 0x2e940e6404b8096) (w 0x180c16282f8813b 0x3ee465189d1088e 0x1b8c3898b35113a 0x178439587270e8e))) (q (q (w 0x2ee041919f1fc6 0x1b8c21f80b50239 0x196c3fe872b0e4e 0x20c2f09151059a) (w 0x188c5bc8b34816b 0x1a5404e80b50176 0xe9c0258eb10cfa 0xfc00f919f1fc6)) (q (w 0x158c045404b900e 0x18047438bbe8117 0x18842a584d31fd6 0x1cac59a889d0efe) (w 0x2762b1867d0e8e 0x196c6d087110701 0x188c59a83372022 0x467c7f18563013a)))) (q (q (q (w 0x22c75880830bc2 0x200401f801f0096 0x284103403f8786 0xf7c1d685c1089e) (w 0xa6421f8c3b07c6 0x1c9c67687690efe 0x8f41888ffd01b2 0x23fc454899f170a)) (q (w 0x17841568265067e 0x3e62025c083226a 0xa242c78e810d66 0x7843898731216e) (w 0x22e04187270e46 0x27637683411f31 0xc4415880b30115 0x12c89a802316fa))) (q (q (w 0x17c02a8c270236 0x178404e817d0242 0x378c5f540238106 0x47407f80011d06) (w 0x1c4c04185e1087e 0x201c91188028117 0xc1448c809d901e 0xc00282b1216e)) (q (w 0x1b8c389871d0116 0x7c2f0872b0e4e 0x272001c083007e 0x19543418bf5217a) (w 0x489435f86bb0ca6 0x14cc01185e10c46 0xc041803f003e 0xfc37480230096)))))) (q (q (q (q (q (w 0x203a001c805003e 0x200c24184e907da 0xb2c32e8807075e 0x2014041801f0bc2) (w 0xfc0118003063a 0xf0c01f803b003e 0x16591887a8007 0x203a011c2a1108d)) (q (w 0x5c1bb803b938a 0x215a01fc0830bc2 0x15472a404b92f6 0x1c3c38a86d30ea6) (w 0x2bd401b825080ab 0x196c32e8ebd0b8e 0xec42f081b1059a 0x8f485a40378106))) (q (q (w 0x3cc47f88a92182 0x171a045cfe31d5e 0xcac32d8ebd04a2 0xf7c00c82cf059a) (w 0xec42f0800100be 0x892000c0831fc6 0xdc02fc32b233a 0x22c1e4800100aa)) (q (w 0x178400b83b11fc6 0x5c01d80831d5e 0xc01f80830bc2 0x39b43a04001803e) (w 0x3ebc16782af0dda 0x461c2f081a720ea 0xe0418a6702fa 0x25c3a085bb20ed)))) (q (q (q (w 0x2cc16581a3006f 0xc5be82b122a2 0x1a412d88b1023a 0x299c0be91870bc2) (w 0x2cd2001c3b50106 0x2f2c3a3820f0b82 0x22c40018fe30412 0xe9c2f0806904b6)) (q (w 0xe0418a6702fa 0x2f2c32d90730595 0x20c2f085d317d6 0x1e9483987408077) (w 0x39b47d7403b8076 0x3f8c8db403f8346 0xc7fc85690076 0x299c8c383a702fa))) (q (q (w 0x96c458803f023a 0xe04185e100d2 0x137201dc6830a95 0x1d1c3bf820f0b82) (w 0x482418b8c691796 0xed43d283ad0006 0x22c4034825b007e 0xda02ac0830bc2)) (q (w 0x1d0415790751042 0xed43d2811d00aa 0x22c4034825b007e 0x1aea01bc0830bc2) (w 0x28042e082070076 0x3ff41b5836f0efe 0xed41d687a5006e 0x1a412d803f14ce))))) (q (q (q (q (w 0xde00180830bc2 0x1e94165865b17d5 0x407c0e0821c8077 0x2f2c3a98df10ba6) (w 0x482418b8c6902b6 0x47401f803b14ce 0x3fe41fb85e100d2 0x83a02ac0830d26)) (q (w 0x1c342de81850136 0x37ec26d87550cbe 0x41cc83a920311b2 0x1d0431082af0602) (w 0x298c5338055012e 0x22c412d803b0006 0x1784034811d007e 0xdc3498ff907ee))) (q (q (w 0x40bc5c940558106 0x407c36d8e55089e 0x1d4c3b487790ba6 0x1ba47fe836f0e4e) (w 0xfdc02a8533226a 0x299c01b8ff90d26 0x96c01d800314c6 0x1a408e803f1162)) (q (w 0x3faa01bc0830bc2 0x18842a583e71a0a 0x1d1c35e86bb0efe 0xc8418c867d0e56) (w 0x298c001803b006e 0x1a408e88b104b6 0xf3404185e1007e 0xe000801f0106)))) (q (q (q (w 0x5e41a38f810349 0x1740028e5902d6 0x150c1f583771786 0x110400b80691fae) (w 0x232c1fb8abb0a76 0xec42f08ff91226 0x43941a340378106 0x9fc1514005800a)) (q (w 0x3ebc7f18d050e1a 0x318c3758ce90f26 0xfdc0418017000a 0x3e044324005807e) (w 0x275c40381a5138a 0x3b3c59f80050a66 0xfc0b5856914c6 0x110400b8a5f14ce))) (q (q (w 0x232c1fb8abb0a76 0xec42f08ff91226 0x40018083006e 0x30b43ad4001803e) (w 0xe6a88b891946 0x23fa000c0010f8d 0xa002c8a9047a 0x10bc72b401f82ee)) (q (w 0xef40e7864f1496 0x36fa01bc5d50c5a 0x79a01dc31d2456 0x48fc1c585490a86) (w 0x1edc1278a4f01ee 0x22a41bd81af0e4e 0x19f429488ff1fc6 0x179c235403f8106))))))))) (q (q (q (q (q (q (q (q (w 0x15633e8d051e06 0x487202ec58f0b45 0xec435b83b7071a 0x22e04185e11fae) (w 0x296c16580f11f79 0x20c2f080170762 0x13f484f83da812f 0x16644c4409d888e)) (q (w 0x34848f940a18cfa 0x17b404f8bae8167 0x10741ed409f8106 0x42b462283871b72) (w 0x259c300840109ea 0x15205ac32d1a96 0x259c11f833b0802 0xd4a05dc6fd1f66))) (q (q (w 0x17bc2288d770502 0x27c39540d99e62 0x20c2f680170946 0x19c12d890481d7) (w 0x17b435b857b00de 0x3f345bf406f8106 0x1d6c075806f0352 0x5c7eb83b70d6e)) (q (w 0x1be1d880830bda 0x341472f8c6320bd 0x1d541d88083002e 0xcb434040eb8e5a) (w 0x13f404e83db07c2 0x1cac38580eb088e 0x3c61d880830bda 0x3de5868e4b05cd)))) (q (q (q (w 0x31143c8891302b1 0x3fb41fc8b3f2122 0x20c2f68017175e 0x381c36740f98762) (w 0x2c342e3861f0cb2 0x19c2bd40fd8762 0x1bc02e87c90142 0x5c7eb83b70d6e)) (q (w 0x1761d880830bda 0x1be13e8e1506e1 0x1e7435086290c79 0x3ac39683e507f2) (w 0xec404185ed01f2 0xe4c7ca40a180ba 0x2844c78b1f1f86 0x3ae18688688143))) (q (q (w 0x267a07cc34710b9 0x329a07fc33f0516 0x267c65e81cf0a76 0x2641a34117867e) (w 0x3ae8d880eb011e 0x5663fc800b0fd9 0x27c20bcc01d10cd 0x6166f6818389fa)) (q (w 0x20420c6d2411c41 0xc841a441a3803a 0x17e02f83f0834b 0x23820d4d16d0105) (w 0x16e20d7c9650a4e 0x73600b81b188c6 0xf120eecf411369 0x23e421b82ed020a))))) (q (q (q (q (w 0x78e00082b7193a 0x421a0f3cb550105 0x82600082079d62 0x11ea10cc8ab1601) (w 0x43e44b1800f1b1a 0x2b6c1c184710466 0x164c4ca8d21097a 0x81c3d88800843b)) (q (w 0x36ac35f42258002 0x62c81e861f07e6 0x3a43fb85d11c3e 0x267c81388c9039e) (w 0x394423833f055a 0x87410390fb10ae 0x12f404185931a42 0x65c6c4421d8002))) (q (q (w 0x30a40d6800e8453 0x6b65a88103020e 0x405f87b10ffd 0x258c73e880e8457) (w 0x425e847121f2 0x335c0d787e68477 0x2104423883b071e 0x2fe00080bf097a)) (q (w 0x27a40c589711b75 0x248c44188650fee 0xf0470f83f31b3e 0x45c07483a9077a) (w 0x8ac11d80bf204e 0x20c00085f5097a 0x82440040bf8776 0x202c40280bf022f)))) (q (q (q (w 0x36e420e8f04817f 0x2fe05f8806835f 0x2d444ad807712e5 0x156410c423b8002) (w 0x89441c421988a2 0x78c10e822b0412 0x204440280bf0be2 0x20c402800b1016)) (q (w 0x6b60d68000817f 0xbb205fc0bf100d 0x1e220f1c00112b6 0x7c41769179020a) (w 0x2f405d41058002 0x13a408288410177 0xc8481f8967066e 0x2fc00088070986))) (q (q (w 0x2fc04c880f0106 0x201c04788030106 0x38ca05ec083017e 0x87c49a8027007a) (w 0x256c42b8077162e 0x2640f882ed1342 0x440384c30106 0x81c41c40278bea)) (q (w 0x9e0008807004e 0x7c417681010ff5 0x28f449d81058bea 0x125c33780bd004e) (w 0x20c05f8001100e 0x2f63d8880e804f 0x87605f80830132 0x9c05f82c9007d)))))) (q (q (q (q (q (w 0x874104885703ce 0x2fc04c8027100e 0x201c04788030106 0x2042013c083017e) (w 0xde201fc0010f72 0x115c6b888ab02d6 0x3bfc31589bb07e6 0x130c2fa803f1092)) (q (w 0x4734041800102f2 0x23c01381790132 0x79e04180bf100e 0x2002104c20910b1) (w 0x9c0f382091aea 0x2b6c0f14027900e 0x78c05e87fe83c7 0x20c01380bf0132))) (q (q (w 0x2f408b8806817b 0x45e10c87a8817b 0x201c01385f11022 0x2d0c0004027817a) (w 0x201c01381a8817b 0x4ea013c80b017e 0x1ffc09dc1091656 0x11c487c81a992c6)) (q (w 0x78e00088050972 0x12e46ad89630275 0x270423a8a128277 0x26541c1800f0466) (w 0x2b6c01f88491052 0x29c3ff41e78b26 0x16dc01385f103ce 0xfc3ff40a783c6)))) (q (q (q (w 0x8c19080ba807f 0xfc2a185911082 0x16dc0138497014e 0x4732053c08303c6) (w 0xf3405380830132 0x12e453f40bb8106 0x1afc29d8ee903c7 0xb2c18880ff04be)) (q (w 0x2304074803b12d6 0xab42db80270002 0x2ec053833f0d62 0x2ee2fa90b2814f) (w 0x79e04190e50785 0xe12104c0a71001 0x36b410cc8ed1d62 0xfc000820903ce))) (q (q (w 0xf746dc8182807f 0x604226805b1f76 0x1cb40008115180a 0xb24251872b0e16) (w 0x93c61d85430b96 0x36b425188a90492 0xab488a809910ae 0x16e04180270a86)) (q (w 0x150c6d681ff1139 0x16c40781e78002 0x16dc013803f014e 0x20e202dc0830132) (w 0x9c01f85430b22 0x7fe053805b0b6e 0x2fda02dc05b0ffd 0x3ac402d82ed0202))))) (q (q (q (q (w 0x201202dc1ff0002 0x16c03b89571b9a 0x7cc11041ff8002 0x3ac42fa800103fe) (w 0x82447687e10412 0x6240d641f38002 0x9c4af81f2835b 0xfe01f867d0b6e)) (q (w 0x17d43c08037129d 0x28a44b184711d62 0x82402d88050972 0xde01f880f0002) (w 0xfe426813b1071 0x6a209dc05b1009 0xfc09d84b91452 0x4053805b006e))) (q (q (w 0x367444f884a806f 0x219c7cb8858807f 0x2014041801d007e 0xfe01b85b7004e) (w 0x2cbc294835d10d5 0x23fc37481a101fe 0xcfc01d90b3073e 0xfc40791e113be)) (q (w 0x9c2b1801d0bea 0xcc04180370b6e 0x20c2db8027006e 0xdc0d180828077) (w 0x20140f38026807f 0x252401f85b70076 0x16dc0138033006e 0x20ea01dc083006e)))) (q (q (q (w 0x164441c805b93b2 0x9c2a180370076 0x201401f880f0b6e 0x3d4a01fc037122e) (w 0x327415b87fb0c5a 0x5c2ec81f116a6 0x7443388731092 0xfc01d8083006e)) (q (w 0x254c2cb8498814f 0x20c01d85911076 0x16dc01380a70a86 0x20ea053c037101e) (w 0xfc01d8037020a 0x2d2c053403b8002 0x62411d403b8076 0xec402403f8002))) (q (q (w 0x16dc01380370066 0x275440040378106 0x20c04c880f0077 0x36b410c8000814f) (w 0x29c0418099101e 0x40405e40a7900a 0x202a07fc001162e 0x5d44574101806e)) (q (w 0xb2c15781e0820b 0x338412f810517d6 0x163c2d18eb7163e 0x27404b41058642) (w 0x178419081050762 0x29c40081010106 0x316c18182ca812f 0x5ac6d283730b92))))))) (q (q (q (q (q (q (w 0xc841d887ff01fe 0x712082c0010986 0x29944ad88b92286 0x4ee2618d7919fe) (w 0x4b42be845121fd 0x6e414d8d590736 0xf3c07f813b1256 0x4142ec914b1fde)) (q (w 0x40404b88070986 0x20c01b80011002 0x20c04c880f014e 0x3fe05387fe812f) (w 0x4163f98ee30f79 0xd646f581cf01f9 0x3f407482fe81fb 0x226c8bf810501fb))) (q (q (w 0x3ac4000803706b2 0x3fc4d088071022 0x3a082c001012e 0x2b045fd8c2904e2) (w 0x17648a583cf1d62 0xdc04180ff020a 0x3f207fc001012e 0xb940118891048e)) (q (w 0x29c01b80ff1e1a 0x25c1b380830132 0xb241c64097900a 0x20c72888531072) (w 0x16002808a814f 0x3f5c39d40fd9072 0x188435b8bbd0e36 0x210c7f78ccb0762)))) (q (q (q (w 0xdc041854303ce 0x25c1bb810081ff 0x20140418099101e 0x13e0278866812f) (w 0x16e0538d9d00b5 0x9c51e89d501f9 0x19bc008804f00b6 0x16e0418037012e)) (q (w 0x20c053ca39101d 0x9c0028a3c81fb 0x13c07e805b01fe 0xdc04b80110cde) (w 0x45b440340058106 0x3f67178f8280b7 0x25c008866f009d 0x2182008c083006e))) (q (q (w 0x6c4588404f9ca6 0x472c2a180831096 0x19f404b8037009e 0x25c041805b0022) (w 0x4062f08d3e81ff 0x3fe04b80ff1291 0x25c01b804f004d 0x33dc0f487ea804f)) (q (w 0x3ac404b8ea3066e 0x73407f80110002 0x9c00880830a86 0x9e04b808300b6) (w 0xb947a0810101f1 0x4407f8367004e 0x20c01b8097000a 0x246c3f04005900a))))) (q (q (q (q (w 0x20046cf880f0002 0x463ff906b000a 0x4404180330009 0xb2c4b28a5c804f) (w 0x1fac42e84bd0316 0x2192027c2ad0002 0x125c0008115072e 0x42f202dc005247e)) (q (w 0xad4341813f205e 0x1e9c370877908ce 0x13c0ef858f1d3a 0x367c132923f00b6) (w 0x408a82ad067e 0x125c01380bf0022 0x365a008c7ff000a 0x44400404f95aa))) (q (q (w 0x62c4b2804e8023 0x12f40ac804f8a4e 0xd407281531b3e 0x20c000801107a2) (w 0x41ac0028497004e 0x202c2f080828023 0x3a5a008c011006e 0x113404887af00f2)) (q (w 0x3ac42b98cd90882 0x123c545801509d2 0x28a44b1880f1236 0x2c01984b908e2) (w 0x20c0008011000a 0x140d68000802b 0xcc25c80278fc2 0x4002808319ee)))) (q (q (q (w 0x140718011002a 0x81c43d40158106 0x203c0a7880680b7 0x201a048c0050002) (w 0x36b40134097897a 0x140008091012e 0x463ff8011002a 0x67c14785a915a1)) (q (w 0x12340688363074a 0x29a45c082bf19d6 0x4cc0f78ac51e26 0x3cdc6a48ab51afe) (w 0x11c405e8b4902be 0xdc2b180330972 0x4408480830016 0x30a200ac0050002))) (q (q (w 0x440848037104a 0x265a013c0050002 0x440848f7702d6 0x201a048c0050002) (w 0xc7c04840bd802a 0x9c7bb88df126e 0x40088109017a 0x5404b8015000a)) (q (w 0x2d2200ac0050002 0x404180331452 0x540088005006e 0x85c75f805a8123) (w 0xb7408a82eb1262 0x2c01f87ef06ce 0x1400080370106 0x242201fc0150022)))))) (q (q (q (q (q (w 0xfc4a08c291566 0x400880370122 0x9c7bb403f800a 0x440028001032e) (w 0x2013c03f002a 0x140058037042e 0x4600a80110106 0x21ec75f90cd0709)) (q (w 0xcc00a8eb10022 0x425c84bd073e 0x20c0028027092e 0x4681387fe800b) (w 0x14790831f21e5 0x20ec87e884a802b 0x20c00280ad005a 0x367c7878888804f))) (q (q (w 0x1400090fd13aa 0x9e40080270ffe 0x455c25080032151 0x78c09c853b02d6) (w 0x423890f912c6 0x3a40084003800a 0x15c01388010006 0x20c24b83cd0106)) (q (w 0x40bc09285be8007 0x119c5c98765090a 0x1dec84c80a31d1a 0x403c03f8f9110ba) (w 0x43f419f89d51b3e 0x54c42782ad22d6 0x1424b8001107e 0x12e402b40278106)))) (q (q (q (w 0x40138003005b 0x34471f40038106 0x31ac00a87e0804f 0x2c0008561004e) (w 0x35fc56c802f0106 0x479b810908e2 0x9e54187ae802b 0x356c019c96315c5)) (q (w 0x3cdc041800b002a 0x408484711afe 0x20c02b88010006 0x9f440b4003900e) (w 0xc1dd4015800a 0xe0418001005a 0x10048ee833b0481 0x29dc81a8fb312ce))) (q (q (w 0x5600a80050cfa 0xf32001c003100d 0x125c09c80e90022 0xc0c584bd0106) (w 0x14846aa40118002 0x160c4bb83f2805b 0xde000818b097a 0x8bc118841318e1)) (q (w 0x96479a912507e6 0x58c01b807d001a 0x362938d7d02d2 0x140068321101d) (w 0x12f408481371c3e 0x52006c0010316 0x158c401880f0f92 0x140068051092e))))) (q (q (q (q (w 0x12f40848137005a 0xc00880010316 0x73c89b8d18802b 0x3c6410783371012) (w 0xb6002828706e2 0x149c0168bdb0f5d 0x4dc028800d002a 0x62c25e80110212)) (q (w 0x361dd80010006 0x15441f98b05101d 0x62c25e813d1dfa 0xbc0d2810704b2) (w 0x3340029089001e 0xc00680010182 0x360418497079a 0x43a008d061101d))) (q (q (w 0x258440481091c3e 0x1f844078ebf1006 0xc25e87a10022 0x46002800d0002) (w 0x2f6a00ac9fb0009 0xdfc401882f09d2 0x419c3d790631012 0x45c43f0831f002a)) (q (w 0xc25e80050022 0x17b4400800d0002 0x12001c083000a 0x169c56c400da2ea) (w 0x14750800d01d2 0x40a780830016 0x3640580030f02 0x32008c0570105)))) (q (q (q (w 0x53c40380110972 0x360018001101e 0x1441c390a51a09 0x60c09b8a8b13a2) (w 0x3a84746872d01d2 0x202c06881d3013e 0x467b88ed0fc2 0x148b584290006)) (q (w 0x201a016c47d0106 0xc000802d0452 0x146c401402d801a 0x44403802f845a) (w 0x3600680030002 0x400684b90059 0x1ffc0418497079a 0x35fc57181e2801b))) (q (q (w 0x3c06a9174805b 0x425c80050206 0x20c005802c806f 0x3423890f912c6) (w 0x43e401b80010972 0x425c800d08e2 0x387c2d0402d8ac6 0xc6bf88db100e)) (q (w 0xb423880010972 0xe745f883f2806f 0x201c0078197155e 0x43e400180370206) (w 0x425c800d08e2 0x46008802d805a 0x9140a790fb10e9 0x20c00280030002)))))))) (q (q (q (q (q (w 0x203c008802d001a 0xd9c016801101f2 0xbc001400d8006 0xb4008800d100e) (w 0xca006c7ff0002 0x11c479b81271afe 0x158c02b81090972 0xc041800b0002)) (q (w 0x1f2008c807001a 0x2b7409e8e4115ce 0x140088197097a 0x400681090006) (w 0xe04180050bda 0x20c006d0e51009 0x367440040118006 0xbe01d8010805b))) (q (q (w 0x40ac01c891f0305 0x197415888bd1312 0x3ecc845833b222e 0x19f4751854312ce) (w 0x1400081150946 0x258400240338642 0xbe01787fe806f 0x108a01cc0031009)) (q (w 0x148b585431ee6 0x37cc07a84228077 0x22a40028429055a 0x47d40c2403b8076) (w 0x83c03381811a3a 0x1b9436982570e0a 0x280c769898d034e 0x408a803b03a2)))) (q (q (q (w 0x36b400282ad1742 0x108a01dc3670072 0x3f8c39387631ede 0x10a4045867d22d6) (w 0xe40028e8d000a 0x20445698d98807f 0x201c00084c3032e 0x44017803f0076)) (q (w 0x47e401c402f8ffe 0xa2017c083005e 0xc8401340298a42 0x9e00288070022) (w 0xec4037809d00bd 0xee00280390642 0x10d421c8ffb1899 0x3d5473b845503ea))) (q (q (w 0x2044405862b1e62 0xec00081870006 0x201c00880330b2e 0x9c01c802f05ba) (w 0x9c01b8808804f 0x9e3f080110642 0x9f4050882d0f79 0xbdc19b8371050e)) (q (w 0x229c0218041046a 0x3c014866b127a 0xe848a3848f12b6 0x2f7429080c91c7e) (w 0x1401780d10316 0x130c00883210072 0x20243f08001004e 0x9e008800514ee))))) (q (q (q (q (w 0xbc00088ef02b9 0x370c6cc4027804e 0x9e01387e08053 0x5dc6a891f5223d) (w 0x201c0138751063e 0x7542e340338072 0x214c01bc3b101e2 0x2ebc0c681151a8a)) (q (w 0x257c32982db0c02 0x33bc42890050342 0xf400088070a02 0x215c002802702aa) (w 0xcc04180390132 0x3dc0ea80f08077 0x1f0c6a283590f7a 0xcc01781150f76))) (q (q (w 0x33bc7718cf70076 0x18045d7818d065a 0x140480281a105b6 0x140088001100e) (w 0xda01ec039004e 0x1401c8001022a 0x22146a2888a806f 0xec017803d0552)) (q (w 0x68416d860119ee 0x257c3298037200a 0x1404677818d175e 0x440028027065a) (w 0xce00088070066 0x259c11f850900bd 0xcb44b08811065a 0xde0138011000a)))) (q (w 0x65401380150f5d 0x560008033006e 0x31405a82351555 0x258401788011016) (w 0xcb400080330986 0x4402e8005004e 0xde00a8039000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,1761333),(2,434216),(3,12953264180),(5,17114521721),(6,117662039375993),(8,14295203893),(10,117104968212533),(11,66527433515093),(13,139103321989303),(14,17114497145),(15,1824027674583506973),(17,963870384137904182),(19,117104968114204),(20,631417430082850075767941103769),(21,7637744768020833730696),(22,7084121750183130882103),(23,12214665269),(25,123159597350965),(26,864760405808562240),(27,1031441421179879477),(28,704565),(34,309516445471715248288376889361),(35,8523427190833897922695),(37,7896071222853985009728),(38,70126183936238790938525736),(39,9335065929974876971161),(41,391835709717291015),(42,172884214037712342551143232709379664232492),(44,752682354924100121503320973317),(49,22541934731281),(53,257522661221307960915172458512),(56,84121834545192),(58,69219120722232883017269396),(59,84121834528808),(60,84122371432488),(61,52896666505286962776145960),(64,9371900838335818244189),(65,983093),(67,968391031631585332),(70,12952436760),(71,123703179010133),(73,100609676443681),(74,932347388990988431),(76,139102516093015),(78,4612154446120116338748),(82,118209782145048),(83,8322490455),(85,117108995498036),(87,1270064574820999191),(89,9335092958719668576469),(91,4612235524109293625421),(92,127008962437172),(93,69820151992636553837338664),(97,84122639949876),(99,108310284689493),(101,117107988783156),(103,7933045764797969408017),(105,84122639835188),(107,117108257234996),(108,9408879935014976536617),(109,117108525670452),(110,117107988668468),(111,119860794851527),(112,139103321989175),(113,14429438073),(114,1134976383652405334),(115,968374536943902772),(117,9335016339795132284992),(126,38387195238944507204976695),(128,6752080354657738432599),(133,4095636594410358448172),(134,968374534258720808),(136,9335092958713157591065),(137,117659959222405),(139,1148545463832322273),(140,139103523578070),(145,9408879935013968576552),(148,1035933475532513344),(149,90169886793780),(151,1062976521021718568),(152,136354542051413),(160,14811038588914364183625737),(161,1130522268155822230),(162,16711983144),(163,544757998046270071656327864399),(164,69521425955105633276846121),(166,1139534415212552337),(168,824226905892225049),(169,1008875593884500054),(171,38388006895679900590964765),(172,702630819223224348),(176,67405731997284298554245260),(178,8449401510561984847912),(179,38388006918203397829484569),(186,38084963802056898225299532),(188,116556689252436),(193,1837537373954220110),(199,572010482681225241),(201,1139536614907371733),(202,1148541614333042833),(205,21104030036372684855894208736691290144),(206,1148541614803321047),(209,14228111481),(213,90170222338100),(215,4686036011202879545412),(217,1026875694917255192),(218,95118829191208),(219,1040432129505288244),(221,90718635196456),(222,544992185599828009),(223,9298167925025503092800),(224,1824008432324231172),(225,125905692565556),(227,125905155432500),(228,824194469426700313),(229,1026915284114505769),(233,4686017986908496977961),(237,468430988847120391),(238,684615321202122776),(241,999917329071677590),(242,32945590051500394952376348),(245,96218475716648),(246,127005338427432),(247,100616522227752),(248,127005875298344),(251,70126220951326327856840836),(252,1139534965237276850),(253,819750800901324841),(254,1035923583015108649),(256,9298167936027263213632),(257,68725986828317),(258,9298113859840010592280),(264,9372081013107238641757),(265,117112150016204),(266,66526292647977),(269,1044931881714614312),(271,1044926384022028328),(273,16710631448),(275,7822122132365992763416),(287,572025876515356719),(288,309521885748574968614087933996),(289,68727664771117),(293,37783433318921692816982060),(301,4685941425711475925000),(302,38385793128747474153087001),(307,77078282337941882249027756),(308,140204712845502),(309,136904298405928),(310,65289927305011402011459716),(311,8449401510561984184360),(314,1013416029232005144),(315,70126183859674299409661992),(316,122407318197095717618630660),(322,292766964148076561),(328,127005338173480),(329,4686017986907825692697),(330,139102986444983),(331,12483698833),(338,136903627317395),(339,11879456808),(348,12282388532),(349,12550823988),(350,12013690932),(355,51682885181459),(360,123709353599129),(361,314474552673908725871066841134),(362,11946590260),(363,97867541938228),(364,117108995416116),(370,1035945570361876582),(378,171520758076205289155981451964781326180370),(381,1121519466880598209),(382,125352714969173),(387,571990141984759834),(391,76472860093849490591916057),(397,38387195238940656766492694),(401,4685909879623900176409),(407,1035927975692148761),(408,19345063877848428137775132),(410,37478951172067865758367772),(421,463922444504629301),(424,1148544910853832744),(425,9408879935012694573097),(427,1148545463831027751),(434,77077581330136376671658009),(449,127008962355240),(453,563016480653418504),(454,314474553374961569013124489260),(458,68726255427661),(461,1044961021927202980),(475,572025879065714767),(476,468429891281559557),(484,311998673296354778566795640857),(486,8456708182),(488,819724409534857270),(490,1035897191648772182),(501,224306412503116),(524,4464566976134622248968),(533,106115355615377),(537,53332153065494),(541,77077211823232328862720041),(549,563003284902903825),(553,21104030036372685446239567487525290016),(567,15052948535398095282194),(585,7859258839083149664308),(593,572025878663061551),(596,1139536058171293783),(599,125905154768936),(603,977398225181523992),(610,4095636603756207259692),(614,224853819129881),(620,17114833121),(623,2555883222985489329609869976092716),(625,2039848),(626,463918594536169494),(627,2576168107864461350941290377101356),(631,8486529200182671515712),(639,4649142491166938611741),(647,33249297426088228964261943),(649,117110270533684),(657,76472970765273749857050711),(664,38388006918205595376345110),(666,8412688192241069621380),(678,38085000704551694606196761),(687,1139536612759625780),(699,8302003222551192674454),(703,702640713217089569),(712,8523219990610918957096),(722,1416262035217067225583749366279567945563971608),(729,584376917884796161216939851828),(730,8707908163809546305621),(741,69825297080375),(742,1031430429822074932),(750,139103322153046),(757,125906362728488),(761,9408979010356273111092),(762,15638257704),(764,15638241320),(766,572010484829167648),(799,38388006891179600975142974),(800,1044930230432989224),(801,436900846740611104),(822,1031410636598706216),(827,136904567349401),(843,702645111263764535),(845,8560320664683168890965),(853,6383294111765681569937),(864,11007066164),(869,4685941425715099918383),(875,216055242866692),(876,139104865656919),(877,218254266122244),(879,213858904293420),(882,224851335888900),(883,463922444504588329),(889,1416262035217067225583749476978046786330763288),(890,100615582801972),(891,16980476083),(894,4686036000755103023164),(897,3350811),(904,106113677393948),(911,8302007697010741805108),(912,3350823),(914,14646976032994075500562),(915,217707194990636),(919,960656281524044007686373842949),(925,216060075294796),(932,70126146885093315647807548),(933,9408879932815282184399),(941,222657145061452),(949,468429893160804397),(950,140204511649982),(958,783720904169521204),(961,4685909891720541560857),(963,1823975442948964358),(966,70126220505415531740192793),(971,2555858464184223903071264458350610),(1009,562985690569449504),(1033,38387896039554180803002384),(1037,4612122903328390979609),(1038,563017030140862524),(1044,140203236565127),(1045,9298113876332685008950),(1048,3320765255823787294745),(1049,468400752277372933),(1050,1148518514588811287),(1051,1035875746742345753),(1097,56631157776466),(1099,104465886789684),(1102,69827377741886),(1103,572010484829167671),(1106,69825297276990),(1111,56631157776406),(1113,1040457422231470120),(1114,47832447057945),(1117,572017630178107414),(1121,869299192224423976),(1123,84122639843380),(1125,463918594938707993),(1126,2662693),(1129,8117540287063797211188),(1132,3542202753600629358668),(1137,76473819419125717931425844),(1139,1031448572635545640),(1145,86321931657268),(1147,1135023664799686749),(1149,88512363937800),(1153,16980418780),(1154,3320765255823988736044),(1155,9408839381174766108724),(1157,10537295924),(1158,14295392308),(1159,117107988676660),(1160,990910129816936500),(1163,16980295892),(1165,1139528917520195737),(1166,121510330744989),(1170,140204713033943),(1173,140200551833772),(1175,71939794170730649035915316),(1177,12483698728),(1181,9150598488138068787264),(1183,69825498669118),(1185,4827787959671241677736691741655065),(1188,14363033724),(1193,8412679184492260171830),(1194,118207768879236),(1196,12282134580),(1197,100615582834820),(1200,55529364168745),(1203,69827377725500),(1204,571992890495336480),(1205,571992890495352870),(1206,106114617499808),(1212,4095636601008770613294),(1214,38387195238940657437827113),(1216,83572547723273),(1224,139103589269544),(1225,468429892288651341),(1226,127008761045032),(1229,100615851122740),(1230,7969961830870332522548),(1237,12953510048),(1245,9408974512256620175567),(1246,1044961021926613044),(1247,10133643272),(1256,69827377856604),(1261,314474551308673998739841744921),(1262,6778749013),(1264,106115691372721),(1265,9298230997419579277484),(1266,454902049835130905),(1267,70126147164337935236169813),(1269,454910296306556953),(1270,136904567431383),(1271,1017933926738911284),(1273,38387158345440414719606809),(1274,10133700633),(1275,1026920776303419446),(1276,68727664648261),(1279,12282265652),(1280,468400752277372953),(1282,90169148489780),(1284,1139528367697231896),(1285,8560320698774942154901),(1287,53332488495121),(1293,79169199546393),(1295,8560320691075139412020),(1297,436895896790343705),(1298,1139538264443338916),(1307,563003286043729945),(1308,16979533911),(1311,122602056810528),(1313,9298172429180926394393),(1316,3394583760066339667993),(1318,117112149426308),(1320,8560320698775009263749),(1321,391851654649405462),(1322,22542136057878),(1327,463918594066292761),(1328,127008961830981),(1331,2751725593),(1334,1126024165952250003),(1335,1819489987679600669),(1341,4095636594410358423596),(1342,954848891298914397),(1351,562985690770677785),(1353,13503588686185123004494),(1355,1013428127953821748),(1356,7822122132367738052740),(1357,2040037),(1358,819690320177823768),(1359,16711950551),(1362,16711950549),(1363,2040039),(1364,139650863194285),(1365,106115691372716),(1371,118209782145156),(1372,1044925283235332136),(1375,29319845718424221232062489),(1377,123708011577501),(1379,38387490413869084560539692),(1383,972869339471618183),(1388,8486475169637701173382),(1389,1040457422299242536),(1391,90170490822708),(1392,16845537332),(1394,896273507364388902),(1396,968378385771470900),(1398,1013431976379195542),(1401,16980590821),(1403,1067410293070004260),(1406,8449577176787116400692),(1407,15235055668),(1409,124805576818740),(1413,139103724937431),(1414,495453140528324646),(1415,33551454891329966674599942),(1416,7896161332229927927872),(1417,100617059221556),(1418,35893516918730857462395918892006711334),(1421,4464575972337149878289),(1423,56631627538470),(1424,139104060407931),(1426,84121565429800),(1428,954848893111279751),(1432,7969952787936882098216),(1433,1013430326977044532),(1434,69827377872958),(1435,9297978754048064987190),(1437,9298194926832661831741),(1442,97867072217140),(1443,3837386689776091390007),(1445,16979255381),(1447,106115153428520),(1450,15301812329),(1457,7047444454062500708488),(1458,11946467380),(1459,123153691631701),(1462,16711868629),(1463,314474552710811219017844899869),(1465,70126183859667699789512744),(1467,1787959290313760772),(1471,2576175536109455283082613892792364),(1473,4686036000755103006775),(1474,34088551653395),(1476,572010485097168925),(1477,572010485097603104),(1483,3837386691973973729321),(1484,8117540287063797243956),(1485,139103053717710),(1486,69822679752751),(1487,454910296977645593),(1489,85768416796697),(1496,68725651234845),(1499,69825296998447),(1503,8707800048278948495422),(1505,3542180230654153293840),(1510,314456114820962973672685223952),(1511,8117526774614708133940),(1512,69826370822199),(1515,3837386676580274069545),(1520,689131016531525672),(1522,563007134804648013),(1523,68725651284027),(1524,123315045737117300424278060),(1527,22542136057861),(1531,1040432131048800296),(1536,100061396934681),(1537,4686035998007196393489),(1539,69825297129531),(1540,9408307908583805607961),(1543,130300651741276),(1547,572024229395554336),(1548,572025876515348512),(1551,468427692124086289),(1552,247720521641435143),(1554,1148555359436914878),(1557,122604070346814),(1562,105011884277854),(1563,1139537157682937943),(1564,572024229395554366),(1566,121504423968819),(1569,563003285440143392),(1570,4021840617514677665836),(1572,4021840617514879008812),(1573,563017027993190445),(1575,1819489987478298665),(1576,14905261975772955222054),(1579,106115154444463),(1583,14905261975772418277405),(1591,50583642480708),(1592,1139540462862188716),(1595,35738289020960),(1597,117110270566452),(1599,34088820334614),(1601,8486204919017993150497),(1604,4503229787092090940668270696914985),(1605,4021840619162602684460),(1606,8412688192243149996164),(1607,1026939476591665204),(1608,16980418747),(1609,572025878461554743),(1612,139104999653550),(1613,67103352950441142543122578),(1616,572025879065534511),(1617,1824027674583752780),(1618,1783495277937418316),(1622,4685968447310448222249),(1623,68726255427613),(1624,9408965495159814340742),(1625,563003286044188704),(1626,563003286044024861),(1627,1035951067718557792),(1634,6509895705),(1636,3837386668332997222436),(1637,69827377872990),(1640,117109935022132),(1641,139102516387892),(1644,1144020420439441581),(1647,3837386693622905561120),(1648,563007134804754509),(1651,3837386691975785865248),(1656,38084963802053049397657676),(1665,16711868569),(1667,53332622442513),(1670,436900846606229533),(1673,9408911450314413629510),(1674,16711950489),(1675,37782363308667531545640989),(1678,68725986926624),(1680,127008962699471),(1682,9335043360841999884356),(1685,16980345005),(1686,7969714099905276977204),(1687,463901000940683289),(1690,16711983320),(1694,972865490711117959),(1696,55313042283380487756718167),(1698,129757876101284),(1702,9335124485017309970484),(1704,53331481591837),(1710,563003285842878496),(1711,563000535318634528),(1714,1062975419294580776),(1715,2576135918400793430707230954848280),(1716,1044931881580167208),(1717,819734300642713609),(1719,896316941429547060),(1724,140202833731774),(1731,436884902143926289),(1732,123709488275616),(1734,8449622214436684669076),(1737,2535603288052326241976796079046700),(1742,4686035998007800373303),(1745,292768063793995808),(1748,292768064666312729),(1751,17114833125),(1752,968358592548855860),(1756,69827377619015),(1758,7969714099905477402633),(1762,1071980420131061933),(1764,571992890495352854),(1765,999919528296767623),(1767,7563957791726800871560),(1771,1117020816129425449),(1772,436884902144081949),(1775,100616924201000),(1776,8302007697010741919892),(1778,7896161326732369788982),(1780,16711852185),(1786,106115624050833),(1787,139105000063069),(1796,562985690770677777),(1800,38386715538020300621275180),(1801,138544975421525),(1802,468430990793498671),(1809,463918596079673369),(1810,8302034750497363517593),(1816,56630687997974),(1817,121504558719036),(1818,117109934989364),(1821,562985691710226461),(1825,17114833101),(1826,9335065929424986906676),(1832,572025879535558743),(1836,15944596463624),(1851,140203236565190),(1859,15101280465),(1861,4685765758937326624785),(1863,139101174235188),(1865,139103590686877),(1869,314469716896762211421487816748),(1873,572025878663061566),(1874,55531511930965),(1877,47832447131673),(1878,1139537714687484116),(1879,56630687506451),(1880,12953460776),(1882,33539064520742),(1883,60480052568151),(1884,38385719337267581029810204),(1886,495453140528414807),(1889,47832447000584),(1891,139103322218702),(1899,562985691710447648),(1900,722988418703555085364703068164),(1902,7969961801733610037300),(1903,423386197419933721),(1905,68725986533393),(1907,127008962617540),(1914,563017029805154349),(1915,562985690569318417),(1919,140203236532443),(1920,572017629976780822),(1921,38386900045993434027507756),(1928,292758717542432797),(1936,571992889958408224),(1937,463926292795285545),(1943,139104060407987),(1944,1148544913942167758),(1946,67103352950413652806238343),(1948,6778691666),(1949,50583239770118),(1952,8322211925),(1953,1648378493358686257),(1954,140204712845519),(1956,1031424930250530868),(1962,140203236565158),(1964,1071984270166999175),(1968,4464575966839121977352),(1969,4685972942113311342617),(1971,70126220505415531538866201),(1972,4827785482278566801817606686490711),(1973,1139536614034538548),(1980,4685909891719199383577),(1981,35736879603737),(1982,4686036001857030864941),(1985,572008833883758630),(1986,391851654649405465),(1987,1139534415213011077),(1990,38387232159450402621153321),(1991,4612122914325856264217),(1993,572013783833829438),(1996,436884902143983641),(1997,38387232159441056772317225),(1998,69825498677327),(2000,25993934493259411985842180),(2003,68726725238869),(2006,463904850170945558),(2009,69827377856572),(2012,314474553005990655443782287404),(2020,68726255525973),(2023,572024229798355023),(2026,68726255476821),(2027,69825901322327),(2032,314474552304838721562902642716),(2034,468418346275381273),(2036,38388006895683750760710169),(2040,436896996973273113),(2043,1819524072808636460),(2052,240189082819664412155060797484),(2068,8302003220901925413017),(2075,563017030409134125),(2081,30239321432071),(2082,896316943107244164),(2083,31435871780664538833403927),(2087,572024230267854903),(2091,562985690300915729),(2092,100616455241780),(2094,14647106630235101274130),(2098,100615851286580),(2099,123705863905296),(2102,140204712845525),(2103,68726725025851),(2104,51132995616845),(2111,869295345343234198),(2117,563017030140936269),(2132,88520953921552),(2134,129757876101316),(2137,70126220505421030774784055),(2145,441397847553171511),(2149,16980345006),(2161,7010587004604886327383),(2166,127008962355252),(2167,1842040971433844782),(2171,56631157809239),(2172,8523368657784918974599),(2179,116556286443604),(2182,100061396803607),(2184,139103590424753),(2185,14362312789),(2189,38386715538020300755558444),(2192,5792966772361092276360),(2196,53332421566486),(2205,702645111263600673),(2206,983142),(2208,37782068178787746623897644),(2210,9371981942711529709673),(2211,1031444175731146949),(2212,125352446451797),(2213,126459139006569),(2214,4685909891720541642777),(2215,1026904286045216792),(2217,47830903496723),(2222,436884902144081945),(2223,47830903496711),(2226,571996308270952321763145040020),(2227,69825095983126),(2230,123709286195287),(2231,123709421158521),(2233,9371959417022582866041),(2238,1067422939064475677),(2243,53329065648153),(2246,8486515701484524347494),(2252,123708011454489),(2258,88859885128365020432220200),(2272,8302034752147167641757),(2274,55011880739619910873260086),(2279,562985691509088288),(2286,38388006891177951707627582),(2287,2576168106051072734124731871535159),(2288,1139528367697559616),(2289,7895909093815544946774),(2294,9408852906269581377696),(2298,53332153065504),(2303,572025879132758024),(2305,3542202751401538994252),(2313,102815344263220),(2315,2576106207235092483328596299292701),(2316,314466089639638480371205775385),(2317,2576175541247389840785158816604182),(2324,8214690364031415881901383115702304),(2331,14499703845221684592716),(2337,122106193546839783446552605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c196834b0071 0x202401b88108077 0x9c008832d12c2 0x30f42c04037800a) (w 0xec220853b0596 0x1ed41d8806707c2 0xcc261800510a6 0x9c19680390002)) (q (w 0x130c0cb80288077 0x36401d40298002 0xdc0ca802910a2 0x25840178003002a) (w 0x4419680010066 0x2b1a000c005004e 0x200a001ceb71fae 0x20c01c80170002))) (q (q (w 0x142f680828003 0x2c0c51240018002 0x1600084af0bf2 0x2c52008c53b1911) (w 0x1fcc00ac33f03b2 0x29bc90b40278fce 0x3c845c4801f0053 0x9c0bb8573088e)) (q (w 0x105c274891b0972 0x440789111736 0x14400800b1022 0x145c00380d70166) (w 0x16000880f1222 0x12e406b8b3104d9 0x9e0008afd08e2 0x20fc43e801510ed)))) (q (q (q (w 0x12e40598005109e 0x9c00585171c8a 0x1c40789111736 0x406b89590002) (w 0xbe681880c800b 0x20cc36b4005800a 0x3ec37986f10506 0xba41da82b30162)) (q (w 0x7647cd862312d6 0xcfc2f68cad0c42 0x16002800c8067 0x1401bcde91019) (w 0xe600089ee800b 0x265447391470466 0x42c990ed1a42 0x3abc89487968077))) (q (q (w 0xec47c2833d0a1e 0xf607984330bc2 0x20a456d8a4d0245 0x5bc12e403f8002) (w 0x4ac0074043867e 0x122c16b4057921e 0x198433480010d5a 0x182c6b285f9144a)) (q (w 0x16e4078001095e 0x1760008ab71625 0x1fca002c0050f8d 0x16cc0d08d2f230e) (w 0x240c57986f70cc2 0x17e000860b19a6 0x19e00081510009 0x3c445378ff722b9))))) (q (q (q (q (w 0x1be0be8f21003e 0x5440008cd30fcd 0x14088805f00de 0x1be000880f00b6) (w 0x315c32684550f65 0x16cc0e182330c6a 0x1abc3308b9b019e 0x44446488af30dee)) (q (w 0x1f6000860b08e2 0x17c03e806f1001 0x16c2f680050222 0x19c01a406f901e) (w 0x17c03e806f1092 0x2c40780990222 0x17e02d85ed000a 0x34bc0d088e315e5))) (q (q (w 0x722033c0010c16 0x157c427406f8002 0x21dc033883f00de 0x1402f81930222) (w 0x34000880f00b6 0x372a002ca9b101a 0x6ac1f9800f09c2 0x9c25c891115fa)) (q (w 0x17e41cd87c7001b 0x32013c001095e 0x40438001095e 0x9e0138804801b) (w 0x9dc6b4819900f5 0x3ac46c489bd0436 0x34257803b0bf2 0x35c360400d8002)))) (q (q (q (w 0x1df202dc001095e 0x29ec3e2825301b6 0x18047d9906f064e 0x15243ec812f0706) (w 0x2cd4625889d071a 0xcfc00284af0cfa 0x16c3ed87cf0002 0x40464027804e)) (q (w 0x78a013c02700bf 0x2bf444e853b12aa 0x201419f8001000a 0x367400240679002) (w 0x13b40a3897880f7 0x422c7f0807d89d2 0x3a8c66586e7068a 0x1ec42a85ed02ae))) (q (q (w 0x35c002867d0a86 0x68416b407b8002 0x7444b5820b0556 0x312c18a810b14f6) (w 0x19f459a8f8d0dfa 0x105c2f68001067e 0x35c6c68b3307e6 0x201c00080050986)) (q (w 0x19c400880d00f6 0x1f2013c7c7004e 0x422c3e28fe101b6 0x3a8c0ab84a31ca2) (w 0x19e000867d0a86 0x272013c05f004d 0x1e543ce873b21de 0x14f45eb833d0c52)))))) (q (q (q (q (q (w 0x1b9c1d88b0d0a82 0x60a03dc5ed03b2 0x180434f869d21de 0x19ec13382530c96) (w 0x105c2168cb103f6 0x3d5441483530c56 0x17bc8768f311cee 0x1ec40588110002)) (q (w 0x141e6849705ba 0x1a7427f81e480fb 0x1e5439d84fd013a 0x2e5c70a86530c52) (w 0x2c342a0853d17ae 0x17b40ec86e70762 0x16ac16b407f8002 0x192c300869d0926))) (q (q (w 0x344c483867b04ce 0xea421a842d1962 0x39dc41483530c56 0x214c87685ef1e62) (w 0xb7403e885900fe 0xf3424b800701ae 0x9c02d8001000a 0x419c8f6881080fb)) (q (w 0x1fe22884c31636 0x1fc40880d91015 0x130c6c683f3092e 0x1fe0008b3301ae) (w 0x156406c843b10a5 0x125c003807f10b2 0x35c2618d8d07e6 0x201c00085ed1666)))) (q (q (q (w 0x16c01383cd00fa 0x16e06c8886804f 0x1f600081c714a1 0x9e3e380271019) (w 0x312c6018ed71025 0x19f419f8f9902fa 0x1fe01380051002 0x86c13b81eb00ad)) (q (w 0x17e403f8eb1137a 0x15e00084af05ba 0x16dc002867d1f9e 0x2ac641407f900e) (w 0x45401d8057182e 0x1433e8027095e 0x21da02bc00100fe 0xee03f80570076))) (q (q (w 0x180405591e313a1 0xec434886d025e 0x400284af00fe 0x30e40cd8f988077) (w 0x19f419f817d1896 0xee01d83cc80af 0x59a03fc0010155 0x201c041c0f30636)) (q (w 0x385417a4087800a 0x3abc27288af0a1e 0xfc09488530762 0x3fc4079912910b2) (w 0x144761408b810e 0x12bc2fc8eb11ad2 0xec045808d8002 0x153443b408b804e))))) (q (q (q (q (w 0x22c43e803f196e 0xee01d8027010e 0xfe0008a971009 0x3a401f8aed0fd9) (w 0x324c625853b2436 0xfe002867d067e 0xaac16b80db0fc1 0xc5453d825f05c6)) (q (w 0x312c257803f0dfa 0x19f48278425067e 0x400283cd1926 0x36a419f83cc807f) (w 0x2004002803f064e 0x201201fc0270076 0xec16e803f001a 0xacc1d98b0e801b))) (q (q (w 0x37245298c4b05d2 0x19f4149833f209e 0x17842a6403f81e6 0x204408b880a810f) (w 0xfc04385f90117 0x8ca01fc563000a 0x1fa2023c933008e 0xb5c06d88b502b6)) (q (w 0xb6400780470576 0x180419b89d11f66 0x4bc56d83831ece 0x12bc002829310a6) (w 0x214a023c0010bf2 0x216408b81291812 0x17e4046803f008e 0x203401d8027001a)))) (q (q (q (w 0xee00082d8801b 0x3c8460c84e71925 0x322c34f403f8cfa 0xb8c32b82b30d42) (w 0x8dc13e836d06de 0x1a40ec8d2f1ec2 0x23654b87f2808f 0x5f4023886d10ee)) (q (w 0x2802023c00102de 0xc541b78a7b03a2 0x2e0c82791ff1896 0x1a41e6867d067e) (w 0x165c02385b70bda 0x9c0068a67000a 0x2460798a54808f 0x17bc43e862b1285))) (q (q (w 0x17bc3c6808b0002 0x297c048817d106e 0x11e0068027008e 0x3d8412d82371799) (w 0x1a42f681d91a5e 0x299c0bd880b0117 0x3b644668398812f 0x26c7f2801913f2)) (q (w 0x7646978f610116 0x433e80690bda 0x64046886c8033 0x145338097100e) (w 0xf34000859708fa 0x21b46c48876800b 0x20146c48152811b 0x5c40b6808d0116))))))) (q (q (q (q (q (q (w 0x16533816b000a 0x58c01c814b03ed 0x43b406d891d00ea 0x34842c985ef00fa) (w 0x20140b587e10002 0x20146c4880680eb 0x299c0b5807502e2 0x645334005800a)) (q (w 0x3400280268033 0x3aac0064005808e 0x164068027000a 0x1c844bc85e12349) (w 0x47d4251818309da 0x150c728908b0ade 0x2cdc719400d8cfa 0x1f3454e83d111a6))) (q (q (w 0x144a013c0010d2a 0x1d63e380478002 0x1ffa03ec0050ffe 0x42f54005800a) (w 0x259c6458fb2811b 0x26ac0b58a66812f 0x234037809b9002 0x28da002c07d000a)) (q (w 0x3cc7d6407d8a86 0xdcc40d8ff6811b 0x188c3ad83eb21de 0x39447e78d5d1a3a) (w 0x1204ec67d02fa 0x37dc2da40059536 0x28634d89d0813f 0x2642051caff1449)))) (q (q (q (w 0x28fc25940ab8002 0xaec16b8a0b0cce 0x13415389330afe 0x29f403881071ad2) (w 0x19b42fc84af1166 0x2dca056c001000a 0x1d2203bc00f00ee 0x2c643387f9064e)) (q (w 0x6ac45980ad00ed 0x42fc84af000a 0x1f7c10280a0815b 0x12bc00280ad0fa2) (w 0x2014055880f0bf2 0x283c3df40ad8002 0x1dc0388d69054e 0x1f6c27c81ab1166))) (q (q (w 0x203c056801d10c6 0x12bc00285f90156 0x4444e40ad8002 0x178c6644011867e) (w 0x219c01988608167 0x3bd47e786f2816b 0x2f9c33e8cad1942 0x203c05a84f9079a)) (q (w 0xc946b340bd800a 0xf545c189d11f3a 0x203c05a84f9017a 0x159c60740bd800a) (w 0x312c30f803f125e 0x19f419f8c93209e 0xfe00085b7000a 0x5dc05fc01f18bd))))) (q (q (q (q (w 0x2e2479080288183 0xa60bb801f1aa2 0xf32062c01d1019 0x7440780bd007e) (w 0xcc1e6403f800a 0xf5406087f2817b 0x182c6a28adf017a 0x44843e140bd8002)) (q (w 0xaac007896b020e 0x44798b451216 0x76c03081c08183 0x14406080330102) (w 0x2cc106828718a2 0x17b400e80b503b2 0x18bc63840619016 0x71c0308ead1a9a))) (q (q (w 0x182c05e81a10386 0xfe0008005007e 0x1ffa030c1d30051 0x2014056880d007e) (w 0x804050403f8f8e 0x2062b180051096 0x3b8c0388ab90f69 0x19b40d587e900ee)) (q (w 0x17e425788b3000e 0x2812056c001000a 0x3ac46b4821b0082 0x12bc40780ad0f9e) (w 0x12bc05180010bf2 0x1f7a020c0010bf2 0xd60008035000e 0x28e00080071001)))) (q (q (q (w 0x2b67ce82430495 0x158c2cb884b0402 0x2ce002880f0cfa 0x1c3e882050159) (w 0x165c407867d0166 0x3cea056c001000a 0x13a47ce85ed03b6 0x2c2c0d089030fb2)) (q (w 0x2b405187d11ed6 0x104002801d006a 0x1c42640358002 0xfc01a80010fa6) (w 0x1f6c0038854806b 0x401f80350083 0x150c6ce91c4806b 0x2ac40788f70162))) (q (q (w 0x7425785f90cda 0xfe0008035000a 0xcfc7c690b3186d 0x25f42f68c370bde) (w 0x3792056cd9d101e 0x125c00280ad0bda 0x2b410a8866815b 0xd4002801d007e)) (q (w 0x1f7c6ce81dc807f 0x1400e803f0f9a 0x20201fc80d006a 0x2c442ec91e1095e) (w 0x3d0400e8859092e 0x400280071096 0x274453088528103 0x2c4404085e30902)))))) (q (q (q (q (q (w 0x3d04231801d10b2 0x47842b1884b037e 0x40028497000e 0x7444f87de8103) (w 0xd404080050fa2 0x104000803f153a 0x200a01ac001007e 0x144090403f800a)) (q (w 0xcd475a81cf04de 0x2e7411c8a2300ae 0xcfc4b4837304f6 0x106000803f02fa) (w 0x182c5128661013d 0x20600085f9095e 0x357c20d84cd17d1 0x8447c78cb31886))) (q (q (w 0xfc02080811122 0x5f4002801d0b2e 0x20ec040882a8083 0x15145244081800a) (w 0x20404fc56f0ae6 0x14020883b07a2 0x219a020c03502fa 0x842040c01d1ef2)) (q (w 0x2045a58abf0f06 0x45344244081803a 0x20600e80811076 0x2f440ec8c171e85) (w 0xdcc6278c510602 0x1e6c0be833f12d2 0x30845f78279079a 0x14040804102fa)))) (q (q (q (w 0x162020c7ff006a 0x329465186db0e6e 0x13e427b83350b96 0x3bc04f80010472) (w 0xdcc5c28a23173a 0x5f419f89690236 0x2068ff897880b3 0x15bc2b9853f1891)) (q (w 0x240c709409f982e 0x121a056c03f09d2 0x24fc61c8c4507fe 0x207412189d11d72) (w 0x165c511880f0cfa 0x40568035007e 0x10602088008163 0x2ce2b98c171491))) (q (q (w 0x14ec22d80df0955 0x1af45df89170f5e 0x5ac0bd8381066e 0x1aa4345867b0cc6) (w 0x1aa4268867b0166 0x2c430580412222 0xfc08a8563015a 0x68a01ac005006a)) (q (w 0x1ffc01a8041800a 0x2b65c58830806b 0x12bc0028a1f0d81 0x2032058c0010bf2) (w 0x36bc4464035806a 0xd654d80348167 0x61c69e8d2d001d 0x3cea05ac00111e6))))) (q (q (q (q (w 0x18bc6a640bda086 0x144078c910466 0xb5a060c00121da 0x416a40c98002) (w 0x34600086c0819b 0x30a06ac00101b5 0x406540c38002 0x34e00080d28197)) (q (w 0xaf206cc00101b9 0x415c40db8002 0x37e00082ba81bb 0x27fa078c001038d) (w 0x444b40f58002 0x3e6000899a81ef 0x2b8207dc0011625 0x439240ff8002))) (q (q (w 0x41600089588207 0xcd2085c001191d 0x4668410f8002 0x48e0008b648223) (w 0x3b72092c0011b61 0x466941278002 0x4ae0008f488253 0x17ca096c00120c9)) (q (w 0x441a412f8002 0x4de00083308267 0x242a09cc00115bd 0x454b413b8002) (w 0x4fe0008e34827b 0x2f3a0a5c0011d71 0x4486414f8002 0x5560008fe882a7)))) (q (q (q (w 0x2e20adc001121d 0x449740b98002 0x57e000905882bb 0x35ba0b1c0011fc1) (w 0x44ce41678002 0x5b60008e8e82d3 0x43b20b8c001118d 0x40ab417b8002)) (q (w 0x6060008c7a82af 0x39120c2c0011731 0x459941878002 0x63600088f28313) (w 0x484a06bc00101ad 0x45a241938002 0x66e00084ae832f 0x1732003c001000d))) (q (q (w 0x40a8419f8002 0x69600081b682a3 0x24a0d3c0010375 0x40da40938002) (w 0x39e00080e68353 0x35320d5c0010355 0x459241ad8002 0x6d6000871e8363)) (q (w 0x377a0dbc0010de9 0x432041b98002 0x6fe00088e68377 0x4320e0c001169d) (w 0x40d9410d8002 0x70e0008a9c8367 0xd420e2c0011165 0x457441c78002)))))))) (q (q (q (q (q (q (q (w 0x726055880e8003 0x20320e6c03310f1 0x340c0e684bd002a 0xd401f8f41100a) (w 0x73600388010392 0x27b43e780330fb5 0x7343ea8a0904ea 0x3d044078035000a)) (q (w 0x223a019c1c9007e 0x20146818daf079a 0x13643ef41c99e82 0x203c01a81c90faa) (w 0x15da019c033007e 0x12f45678a0b0cce 0x87c024804d000a 0x66c0d5807700e2))) (q (q (w 0x12409888048093 0x37c064880704d6 0x1dc0388d691266 0x66c2db80350356) (w 0x12601f87c70bf2 0x38a026c035100d 0x203405184bd002a 0x312c2d240159a06)) (q (w 0x32b4311862112d6 0x45cc49d867d067e 0x764337801d011e 0x6ae69a880c80ef) (w 0x6ae0d584c71019 0x54002800700ee 0xfc0198049009a 0x19741598d92802b)))) (q (q (q (w 0x25ac6508db91896 0x19f40ec8f9b067e 0x9ec10740338bc6 0x6446fa83811302) (w 0x5600a87c68093 0x1aea03bc5e51f19 0x6b4756861f1642 0x8ca0d6c0050c16)) (q (w 0x202a0e4c03904a6 0xc9426240c18182 0x1bf444e8b35062a 0x83c6de82e8839b) (w 0x9f40e8818b031a 0x17b437e81cd1676 0x7ea0e9c33f0d2a 0x17447ac81cd04a6))) (q (q (w 0x164c2f78b350c3e 0x2c425e833f03a6 0xf3400a804d0182 0x2004026803f011e) (w 0xfc0478805000e 0x27b440641d3809a 0x74c0d5804c83ab 0x140c0e489048357)) (q (w 0x27447d3906f07e6 0x324c300860d084a 0x2cd430f815d1896 0x5ec2c98005067e) (w 0x7120e4cd210cfa 0x25b40fd41c5800a 0x47020e9c5d11eb2 0x332c119853b0072))))) (q (q (q (q (w 0x6440e9861f0c5e 0xfd474d8b348323 0x42b40ae83a30c3e 0x279c121860101e2) (w 0x1f141138bb113a2 0x7243e781c50322 0x1f7c3e9867d1a42 0x17bc3ed8117011e)) (q (w 0x1f64553859302f6 0x142cb80c10356 0x560268015007e 0x30690190710905) (w 0x25e1a1814b012d 0xb8c32e82b32281 0x3ad411e813681e3 0x7ec7d9820d04a6))) (q (q (w 0x3d642e88601039e 0x17bc2c9800502ba 0x13c419f91dc822f 0x2ac43241378a06) (w 0x3a4c407414b800a 0x1a0c26a86bc8323 0x7160c8804c8357 0x7140e9c0430fed)) (q (w 0x223400a849701ca 0x2ae02689ed0156 0x14401863f0141 0x2ac050c33f006a) (w 0x2ae24b819b0bf2 0x27b405580e31019 0x30440140ab809a 0x18847c1896b0cba)))) (q (q (q (w 0x125c01a8005195a 0x1fda060c1d9067e 0x202c0d680430322 0x562021c0c1067e) (w 0x3060728e931ef6 0x304059c0b3111d 0x10e4f684970086 0x200c0e480331015)) (q (w 0x2ac02180050b2e 0x276a019c015009a 0x10e19f83750506 0x19f4350836f1401) (w 0x13401981d48157 0x282c15580c88067 0x8341b681a105c6 0x30603480051402))) (q (q (w 0x27b4406803301c5 0x1448b4033809a 0x76465080f081c7 0x324c212867d1896) (w 0x282072c33f166a 0x302050c19b0bf2 0x7342c985ef03a2 0x299c07285ed231a)) (q (w 0x203c401808f0142 0x748b9833f01c6 0xcc00a804d000a 0x52c52f91068143) (w 0x1440788051696 0x840f681648183 0x64c1d189330466 0x35140df8a0b0c1a)))))) (q (q (q (q (q (w 0x388c443859302f6 0x17e40a2886310de 0x284010c0050336 0x216a071c0150066) (w 0x2ac02140e594be 0x76401a85e5026e 0x234002801501ca 0x2a9c405833f002a)) (q (w 0x28406080e3101a 0x16a021c0150066 0x16e437888f14be 0x16c55388371009) (w 0xcc05080430042 0x2002010c04d002a 0x134019c80f01c2 0x165c00c40438042))) (q (q (w 0x8dc04b80f08033 0x39648ff8f6104b6 0x178c04580691a5e 0x842cb801903b2) (w 0x6602180150162 0x140ae917d022d 0x3b9c06388d880b7 0x8cc01c83f307ea)) (q (w 0x16c30f862f1996 0x1a42f691ff0073 0x214c2c9817b1a42 0x480a02dc497006a) (w 0x22e0eb8f3b0a06 0x8345ce823701e1 0x47fc44e808b041e 0xb8408e408b80d2)))) (q (q (q (w 0x17b408a87f30092 0x2f2046c33700d2 0x47fc045808d0a0e 0xe2045c5ed00d2) (w 0x5ec2c98497006a 0x22c03491ff1a42 0x10c00c803f00b6 0x13401084970162)) (q (w 0x2c42f68035002a 0x27b44068497079a 0x148b74019809a 0xd60a2880c8043) (w 0x8401a8a5f1009 0x44f400a804d0032 0x5602680190042 0x140c27888d905a5))) (q (q (w 0x5600a87fe8033 0x19477b91ff1209 0x1c0c0578dc88043 0xfac1598315060e) (w 0x37c1194035920a 0x10e06d800e8073 0x21ca026c17910c5 0x326202dc86f003a)) (q (w 0x12f407390450286 0x374095895b036e 0x1f82032cc91002a 0x54096880700c2) (w 0x2e440587c70162 0x203400a8151002a 0x184059804100c3 0x54403287c680c3))))) (q (q (q (q (w 0x1860308015101e 0x19f427c809f13a1 0x1f5409687ee80cb 0x165c120832700ca) (w 0x3c8460c87e30cfa 0x2c400a8093007e 0x22e53380b080cb 0x19600a809300ca)) (q (w 0x37409590451c49 0x6dc19b8c2b002a 0x1943e380150002 0x10400a80930116) (w 0x1f1a020c80d00c2 0x24c53380410cee 0x223a020c0b1002a 0x5405c888b037a))) (q (q (w 0x186002804d0162 0x201a020c0411009 0x5404985fd0262 0x194062806080cb) (w 0x2a6c0208005007e 0xfe3e380a3000b 0x540cf8069137d 0xfc00288010162)) (q (w 0x32340048ad8800b 0x2600280d708e2 0x35c004810702d1 0x2487c81688013) (w 0x1f1c23880d70972 0x1ffa004c803100a 0xee4372401580ae 0x430c5e8846f0b82)))) (q (q (q (w 0x163c191810f1d6a 0x2e745c2880b2296 0x3e641b98239127e 0x202419f811b01de) (w 0x27ca01fc00502fa 0x20343ff803f0b6e 0x244008cc5002a 0x490c1ba4009900e)) (q (w 0xcfc0bb801f1bb2 0x1b7c3978b76802b 0x8e4189811b0e4e 0xcfc4b48373173a) (w 0xd049148ff6803f 0x305c601881306ea 0x19f468e8c19206e 0x1d4662880902a2))) (q (q (w 0xfe40180050126 0x10606c81a70191 0x10400780cb0209 0xfc0044057821a) (w 0x15e06e8056807f 0x1f3a01fc03f100d 0x11c02b8061998a 0xfc425884f109a)) (q (w 0x2bdc79740098012 0x4e40cb84e90342 0x541c787e1090e 0x203a00ac0051012) (w 0x20243e380151f92 0x5600487ff000a 0x5600a800516a9 0x3ce432a91df1149))))))) (q (q (q (q (q (q (w 0xfe19f85050356 0x1967ea839523b9 0x1ffa00ac015100d 0x48202cccc500b2) (w 0x25a463b8b9d0282 0x201a045c33f170a 0x56004801500b2 0x203202cc239021d)) (q (w 0x2b200ac801002a 0x2362a284f70ace 0x16204bc12d0f8d 0x301c686889d176e) (w 0xbc419b837506e6 0x16604980dd014a 0x34418481a90465 0x6c400780c3024a))) (q (q (w 0x1f1c04fc00101ce 0x1440440a1821a 0x3d455481ca8157 0x14000810501a6) (w 0x2b401487c4815b 0x28404b80590a8a 0xbf40a840298d62 0x540048029000a)) (q (w 0x4ec07c800e8013 0x20040048806802b 0x69c0684009900a 0xa60a9815b001e) (w 0x48c83f80151531 0x37408681050372 0x10ac3d74015800e 0x33406f8b55019e)))) (q (q (q (w 0x1423887e101aa 0x1640c787fe80b3 0x2402f880300ae 0x331402f4059900e) (w 0x1f1a050c009012f 0x28402c40ad998a 0x17c0044059900e 0x230c6928c348143)) (q (w 0x203c3d784e9011a 0xe3c7e48c1f090e 0x1c34b880916aa 0x2402c80a1000a) (w 0x11f400a87fe811b 0x201c0048059011a 0x2404b8806802b 0x264068805002a))) (q (q (w 0x2db4004401589c6 0x236056801480b3 0xa9405a8d870f5d 0x4143ff833f097e) (w 0x2400a8801031a 0x2ca40fe408d811a 0x2940af810501f6 0x44ec3e280bf0f9a)) (q (w 0x2346818061198a 0x1640048015154e 0x201c00a8cc500be 0x36744074009900a) (w 0x1444088510952 0x16636c8008802b 0x125c8f0833f01f9 0x203c02c80090a86))))) (q (q (q (q (w 0x1866ce800880b3 0xd0c7be8fb902c5 0x22740ab8ccb0d96 0x242a1885509de) (w 0x184002858f0b6e 0x56004801500b2 0x6ec11980df027d 0x1efa02cc5f50522)) (q (w 0x5dc02c85231a0e 0x2643fa8855110e 0x2400a85430252 0xcfc05d4059800a) (w 0x2424b91e110c2 0x26402c87da80c3 0x3d04407801500c2 0xe408840158012))) (q (q (w 0xe62fa82910376 0x54016c02d0011 0x125c7bc804a802b 0x3de442a404b9e82) (w 0x164041804a80b3 0x8a00ac009002a 0x256a025c4970202 0x5c417980c9034e)) (q (w 0x12c17281a503e2 0x125c0ee802301ba 0x12e00a8009101a 0x1660028d411081) (w 0xcec7be908b0005 0x150c2ed858f113a 0x16602c80038cfa 0x1e43d9817f0019)))) (q (q (q (w 0x32030c8430072 0x1f9a030c0610126 0x32d406b8061020a 0x190c43040618a86) (w 0x150c04985910a86 0x1643e380610ffe 0x35042c8885280b3 0x1662a180591072)) (q (w 0x1f6c02385fd10c5 0x16442a88450126 0x12e00a80090096 0x200c04c815110ad) (w 0x203424b80231e82 0x166004804b002a 0x2004004817d0019 0x18602c804b002a))) (q (q (w 0x1fd40c08cb310c5 0x2154422817d196a 0x54025805900c2 0x211a00ac0090a86) (w 0x138c00a404b82a2 0x1ffc049856e802b 0x16640184f90a86 0x18600486d9101d)) (q (w 0x1c9a03cc17d1e21 0x5f490c83131b46 0x184401408d80f2 0x114a04bc0091e82) (w 0x19f484584a30fc6 0x40dc02a40a18a86 0xdac4208fb30006 0x301c84580a10126)))))) (q (q (q (q (q (w 0x150c6ce84a3113a 0x2034002867d0012 0xb601680968007 0x1f3c01680471071) (w 0xe04b80150006 0x5f4016c0a10011 0x25c00a80031002 0x21042f48de48007)) (q (w 0x125c6ce802d0126 0xb640680050012 0x214442a85e91621 0x25c001802d000a) (w 0xe00a8009092e 0x37487183371f25 0x1f5c3ec897d0f9a 0x5400485431bd2))) (q (q (w 0xb60028003154e 0x1560be80910011 0x1e1c82e8ff70119 0x1f9c8af915300f2) (w 0x72c07a407982fa 0x19d406c84891a56 0x140948079020a 0x2401680550096)) (q (w 0x12e4008003002a 0x1566ce809d1085 0x150c65a809d0fe5 0x2401680550302) (w 0x12c0018aa7002a 0x3c8c0828838805b 0x2144553885301ae 0x6043f44055800a)))) (q (q (q (w 0x1f3c52f807d1072 0x12c016885300aa 0xc55380150012 0x5624b89488007) (w 0xc00a8d9d00b1 0x2272001c8010012 0x1f6c8a78067168e 0x1400383670a86)) (q (w 0xc03080090106 0x35042f38066802b 0xd9c3ed81b30386 0x1fd2016c005000e) (w 0x69c29a404b80fa 0x1403f80d50222 0x2e8c006800880ab 0xb42678055101a))) (q (q (w 0xc0038497002a 0x25e2006c0610012 0x61423081471126 0x1a4040405581aa) (w 0x17b402a87e71a82 0x58c27484ed099e 0x128c44e8a372116 0xd9c2a184971ca2)) (q (w 0xb4006867d000e 0x240018061002a 0x21140c0804a800f 0x18400a802d000e) (w 0x218a003c0090006 0x1c0048f41014e 0x148a4885e801b 0x3f242c88860802b))))) (q (q (q (q (w 0x566a08543002a 0x5543ca838b246d 0x47fc42f82630c4e 0x1a444e80171996) (w 0x254c6a080150bda 0x20340028543092e 0x1c006805f0106 0x138a003c0030012)) (q (w 0x17c006caa7106e 0x5600180070012 0x203c14a84890209 0x138c553832f0cea) (w 0x125c889880300be 0xb60048003000e 0x21040c0807d0fe1 0x934326404b800a))) (q (q (w 0x2784555844101ea 0x394487185710c3e 0x26ac0b580dd0a86 0x15451b87f280ab) (w 0x12c2a187ff0302 0xbea025caa700be 0x54016804b092e 0x201c0048003000e)) (q (w 0x1e0768a548007 0xcdc0e790471139 0x37407480f705e6 0x59c8148ec68013) (w 0xc07381052196 0x35c0c49164802b 0x7a016c4bd08e2 0x4f43f0401f82de)))) (q (q (q (w 0xc2b18b6f100a 0xb443e9404b867e 0xb43f64055827a 0x1bf2016c7c50fe6) (w 0x12c02a802d064e 0xc19f85dd101e 0x3e1c02e87cc805b 0x147c8658805030e)) (q (w 0x12d4013404b901e 0x20f409e883d08e2 0xc016804b00ea 0xb625e804e804f) (w 0x200c3f0803f13b9 0x9c001802d0ac6 0x201440787c70156 0x1f1c00a87fe805b))) (q (q (w 0x564078805005a 0x6d479a812717c1 0xb625e818d0316 0xb44018caf0fc1) (w 0xc055889d0a76 0xcdc032402d867e 0x29440180dd05e2 0xb400185630ffe)) (q (w 0x201400a80270156 0x4c0188fa0804f 0x744107820b12d6 0x440e6853104fa) (w 0x2ac2f48015067e 0x14ec2db81488023 0xbcc19b889d039a 0x424790800101ce))))))))) (q (q (q (q (q (q (q (w 0xc25e80dd0126 0xc25e80110ffe 0x1f1c4028027002a 0x460c68de08003) (w 0x4402802f0f8d 0x42c64d40018146 0x1f1a009c00508e2 0x53450d40018002)) (q (w 0x7c40787e10116 0x74a00ac0030002 0x7e001813d061e 0x264c5e181ab18dd) (w 0x1a45cf838f0832 0x17a400f88031d16 0x40018563002a 0x480a00ac33f0156))) (q (q (w 0x10940018563072a 0xcfc0558b35113a 0x12c416f8ae4803f 0x486c26d80e90cbe) (w 0x2dbc65080b7006a 0x109429d85630b1e 0x19f46258b35113a 0x200c25a80ab067e)) (q (w 0x9e0018001003e 0x9c29880e915d9 0x227429d801f1006 0x179c19f80ab0006) (w 0x1ffa00ac0ab002a 0x7e000801502a2 0x204c28484f50041 0x2a3c4b3823f1832)))) (q (q (q (w 0x4f43f08b3702de 0x40dc34a80031076 0x200a010c0ab0cfa 0x446a010c02100ae) (w 0x27dc0328fd5035e 0x19f481b80030ac6 0x2412013c005072a 0xe3c7ea8341035e)) (q (w 0x40dc001856300ca 0x24c60c83950cfa 0x2ac0108027804e 0x860008015003e) (w 0x259c11f8c191a2d 0x47fc3f08b3702de 0xc41d8069027a 0x19f481b806f0d2a))) (q (q (w 0x8401380010156 0x2d5400f80150156 0xc0198015800a 0x200c8cc8d88803f) (w 0x2dfa010c0031002 0xc2b191dd0686 0x163c7be867d016e 0x400a8020804f)) (q (w 0x6465781628043 0x3f541a281af004e 0xc2b18065071e 0x5400f80210156) (w 0x48200cc0ab0bce 0x5b40b581991ad6 0x6c521401f908e 0x2f0a00dc801003e))))) (q (q (q (q (w 0x7e03189dd09e6 0x6400a801b0005 0x54400401b8002 0x1f847588ac2802b) (w 0x2ac00d8003195e 0x122013c021002a 0x332c54987e70b82 0x19446c89ab066e)) (q (w 0x7c39d87950e22 0x3f545cf81af13ca 0x2f9400a8027071e 0x158c010801b0cfa) (w 0x2ac00081150006 0x201405585e70032 0x14413d8bf68003 0x3a4049811f06ea))) (q (q (w 0x7c4177833705e6 0x4406401581ba 0x454f80028003 0x43404f4001900a) (w 0x23c16888028033 0x1bf200dc0010006 0x19f46258b35071a 0x28e43f0880f064e)) (q (w 0x200a00fc001067e 0x23c00f87ff008e 0x1f1c00d80010006 0x7e05187c68037) (w 0x3e12010c80d0036 0xcfc7b185310b82 0x2ac3ff80279176 0x20040538001221a)))) (q (q (q (w 0x17d43c6402d8002 0xba47c285c105ca 0x8c079833f1e02 0x3cc0134023892e) (w 0x8a013c0ab0002 0x197a011c00102a2 0x1c9c23482c70206 0x32841db89051e06)) (q (w 0x3064405858f016e 0xd9c0168093002a 0x433e9037004e 0x203a011c0230156) (w 0x9e24b856301d6 0x1b2c4828e1118fd 0xedc7be87ff0156 0x459c33e858f016e))) (q (q (w 0xdf2017c0010156 0x17d47b38031866e 0xbc3ff8eb11016 0xbe0168001221a) (w 0x278c30f80311669 0x3ac466c802f0bb2 0x1434a86b1005a 0xbc0e08800805f)) (q (w 0xc01180270046 0x8640680210002 0xc407809922d9 0x2fbc36d40238002) (w 0x1e0298727000e 0x24c7908c190002 0xb4055867d206e 0x84011801b06ce)))))) (q (q (q (q (q (w 0x2011c01f0037 0x8c04d80279802 0x6e40680210036 0x2a9400d402189c6) (w 0x1408c40238006 0x403b880a805b 0xbe010801b154e 0x3a428380110fcd)) (q (w 0x210c2638e311d4a 0x203c01787cd1006 0x2ac0018023005a 0x6c5538001092e) (w 0x44111801a8023 0x4401380208023 0x163c0048e308023 0x3d0455380ab0fb2))) (q (q (w 0x232c00040098002 0x2440580ab071e 0x176468a8021154e 0xc55288030ce6) (w 0x1f7a000c0110036 0x223a001c7d30016 0xf34000880520da 0x2640786d90002)) (q (w 0x14d2001c0010005 0x46002813f0362 0x6e00080090345 0x1b1c1f9812f03f1) (w 0x24941348f451c86 0x223c2db859506ce 0x444c00d8001000a 0x44078009009a)))) (q (q (q (w 0x6e00083cc8013 0x44084021901a 0x241487782848047 0x4022013c4ed0306) (w 0x112c013856f1abe 0x163c8e78cdf19ce 0x43da013c17f0bb6 0x1ac2218cf102ea)) (q (w 0x176c2c78ce1004e 0xb443e340278002 0x1340048027100e 0x2ac2ed8021002e) (w 0x1094457402d8002 0x38ec3b582e109be 0x1ebc0b98e09239e 0x2c7c3f08811032a))) (q (q (w 0x176c1d8858f1d7a 0x9c40387c70002 0x5c0268009005a 0x405585db0042) (w 0x401e40098ffe 0x243ff8001010e 0x16a004c80d0042 0x400180470032)) (q (w 0x3c07f8a6c8007 0x451400b401982b6 0xc03a804d003a 0x400280090b6e) (w 0x7bc4fa82f28007 0x16dc2ca80410032 0xc004809301ba 0x5c1e64003800a))))) (q (q (q (q (w 0x13400e91450013 0x1400085b70006 0xbbc0dc892a8007 0x374020801903de) (w 0xe001880c802f 0x7401c80710051 0x1f8401180031016 0x130c00840198f8e)) (q (w 0x201c3e3801d01ae 0x26440780190406 0x46011801d0036 0x129200cc00b1009) (w 0xd9429d8edf06ae 0x202c010c0f30bea 0x4400d80230006 0x72008c80d0ffe))) (q (q (w 0x9e000888b00ea 0xbcc3e381b112b5 0x9e06e802703e2 0x165444580170039) (w 0x9c00a80050002 0x221a00ac0110006 0x4400a888f038e 0xe27180010006)) (q (w 0x1ffc0108c091015 0x201405585e7003e 0x203401180030016 0x71c2ca80168007) (w 0x14011804d0006 0x11f406240038002 0xe27180030046 0xe9401281611849)))) (q (q (q (w 0xfcc109814f0d1e 0x4600280d7123a 0xac05480890129 0xa5c6e7801108aa) (w 0x1b401d800e8023 0x84c0a7400f80e6 0x2a41d28455123a 0xd845b18273010a)) (q (w 0xa5c0078dcf0022 0x3e00280d70326 0x1cc03680430199 0x5606b81348023) (w 0x5408986ab0395 0x42a43d7800f0022 0x1f8440580d7008a 0x2c1b3807b0f8e))) (q (q (w 0x26440782030bda 0x1400188070032 0x2e01187ff0002 0x1d400580370f8d) (w 0x201c66280028017 0x2e00f800b001f 0x1ffa008cc010005 0x2a006c80d001a)) (q (w 0x375a005c803001e 0xfcc3a589bb0cea 0x13640ce851d0a22 0xc00d8805096e) (w 0x34543e8400f800a 0x419a00ac001009a 0xc0c587e120ae 0x6242618e8723da))))))) (q (q (q (q (w 0x3c04c880f0f8e 0x1f1c68a880c801f 0x2c0118015001e 0xa5c4c0820e801f) (w 0x7d41198dc504f6 0x1a4429d8f69039e 0x1db436783f30cc2 0x35e406e862b1dfe)) (q (w 0x3c00f40158006 0x46008801a801f 0x201425a85570025 0x200c008800d022a) (w 0x360058023001e 0x54440583c91011 0x46002800105ba 0x3b5c1ba827d000d))) (q (q (w 0x540a883370fc6 0x4542f6801b0022 0x340118093001e 0x2032003c0030016) (w 0x200c0058007154a 0x26ac09988fa800f 0x8c00180691002 0x1e0078007001a)) (q (w 0x17a4004400b88fa 0xc0038001110a 0x314000888f000a 0x331440340018016) (w 0x40018d030f8e 0x2012002c001153e 0x1c002911316ce 0x1600288048013)))) (q (w 0x1f1c0048d150001 0x2ac1d889ea8013 0x1c00180050012 0x8aa71016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h79 h92 h94 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3966 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u37 Z1913 37),Z2753⟩,⟨⟨(R Z270 u5 5),Z4145,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1190,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z541,(R u21 Z1456 21),Z2345,Z3447⟩,⟨(R Z798 u15 15),(R (R Z1656 u94 94) u128 128),(R Z2482 u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),(R u37 Z1970 37),Z2823⟩,⟨Z400,(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1513,Z2368,Z3506⟩,⟨Z883,Z1758,(R (R Z2562 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2011,(R u120 Z2891 120)⟩,⟨Z486,(R u121 Z1277 121),Z2261,(R (R Z3237 u59 59) u191 191)⟩,⟨Z618,Z1562,Z2387,Z3602⟩,⟨Z926,Z1811,Z2613,Z3916⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4117,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1143 21),Z2064,(R u121 Z2939 121)⟩,⟨Z507,Z1358,(R u101 Z2304 101),Z3325⟩,⟨Z719,(R Z1600 u79 79),(R Z2432 u79 79),Z3666⟩,⟨(R Z957 u17 17),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2655 36),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3973 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u101 Z1936 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z287,Z4152,Z287,Z287⟩,(R Z1205 u56 56),Z2156,(R u121 Z3132 121)⟩,⟨Z548,(R u85 Z1487 85),Z2349,Z3472⟩,⟨Z815,(R u36 Z1723 36),(R Z2486 u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u37 Z1974 37),(R (R Z2830 u53 53) u56 56)⟩,⟨Z404,(R u120 Z1228 120),Z2214,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z598,Z1517,Z2372,Z3522⟩,⟨Z898,Z1765,Z2583,Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u36 Z2024 36),(R (R u120 Z2907 120) u128 128)⟩,⟨Z492,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2270 u100 100),(R (R Z3258 u123 123) u128 128)⟩,⟨Z650,Z1575,Z2399,Z3610⟩,⟨(R Z930 u81 81),(R u36 Z1819 36),(R (R Z2619 u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4124,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2329,Z3352⟩,⟨(R Z723 u94 94),Z1608,Z2444,Z3694⟩,⟨Z967,(R u37 Z1879 37),Z2662,Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3980 u15 15) u79 79),Z35,Z35⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1940 101),(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z4167,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨(R Z560 u79 79),Z1501,Z2356,Z3489⟩,⟨Z819,(R u36 Z1727 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u120 Z2840 120)⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),(R Z2221 u123 123),Z3211⟩,⟨Z606,Z1521,Z2377,Z3546⟩,⟨(R Z906 u17 17),(R u36 Z1773 36),(R Z2591 u122 122),Z3900⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R Z1128 u94 94),(R u120 Z2045 120),(R (R u120 Z2911 120) u128 128)⟩,⟨Z498,Z1322,(R Z2275 u100 100),(R Z3263 u123 123)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1579 u15 15),Z2409,Z3635⟩,⟨Z941,(R u36 Z1825 36),(R Z2642 u123 123),Z3929⟩⟩,⟨⟨⟨Z175,Z4131,Z175,Z175⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z521,(R (R Z1390 u92 92) u123 123),Z2335,Z3424⟩,⟨Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z971,(R u101 Z1895 101),Z2677,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),(R u37 Z1959 37),Z2797⟩,⟨Z372,Z1219,Z2183,Z3168⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1507,Z2362,Z3498⟩,⟨Z823,(R Z1737 u33 33),Z2547,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z2850⟩,⟨(R u65 Z441 65),(R u121 Z1265 121),Z2253,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z614 u92 92),Z1554,Z2381,Z3551⟩,⟨Z922,Z1785,Z2600,Z3908⟩⟩,⟨⟨⟨Z152,Z4078,Z152,Z152⟩,(R u21 Z1133 21),Z2052,(R u57 Z2926 57)⟩,⟨Z502,(R (R Z1339 u94 94) u122 122),(R u37 Z2284 37),Z3320⟩,⟨Z681,Z1586,Z2416,Z3645⟩,⟨Z945,(R u36 Z1837 36),Z2647,Z3933⟩⟩,⟨⟨⟨Z184,Z4138,Z184,Z184⟩,Z1180,(R u121 Z2106 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R Z533 u15 15),Z1447,Z2341,Z3430⟩,⟨Z794,Z1640,Z2472,Z3747⟩,⟨Z982,(R u37 Z1907 37),(R u120 Z2686 120),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3970 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u101 Z1932 101),Z2770⟩,⟨⟨(R Z272 u5 5),Z4146,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1193,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z542,(R u21 Z1458 21),Z2346,Z3449⟩,⟨(R Z799 u15 15),(R (R Z1657 u92 92) u128 128),Z2483,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u92 92),(R u37 Z1971 37),Z2824⟩,⟨Z401,Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z592,Z1514,Z2369,Z3517⟩,⟨Z894,(R (R Z1760 u97 97) u100 100),(R (R Z2563 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u36 Z2016 36),(R u120 Z2892 120)⟩,⟨Z488,(R u121 Z1280 121),Z2262,Z3252⟩,⟨(R (R Z640 u5 5) u15 15),Z1566,Z2388,Z3604⟩,⟨Z927,(R (R Z1812 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨Z158,Z4121,Z158,Z158⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z508,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3326⟩,⟨(R Z720 u94 94),(R Z1603 u79 79),Z2435,Z3668⟩,⟨(R Z959 u17 17),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2656,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3974 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2790 120)⟩,⟨⟨Z288,Z4153,Z288,Z288⟩,(R Z1206 u56 56),Z2161,(R u121 Z3137 121)⟩,⟨Z554,(R u85 Z1488 85),Z2351,Z3473⟩,⟨Z816,(R u36 Z1724 36),(R Z2487 u128 128),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1983 u167 167),(R u120 Z2837 120)⟩,⟨Z405,Z1235,(R Z2217 u123 123),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z600,Z1518,Z2373,Z3524⟩,⟨Z899,(R u36 Z1770 36),Z2586,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2026,(R u120 Z2908 120)⟩,⟨Z495,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2271 u100 100),(R (R Z3259 u123 123) u128 128)⟩,⟨Z651,(R Z1576 u15 15),(R Z2404 u15 15),Z3611⟩,⟨(R Z932 u81 81),(R u36 Z1821 36),Z2630,Z3923⟩⟩,⟨⟨⟨Z162,Z4125,Z162,Z162⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z515,Z1379,Z2330,Z3372⟩,⟨Z777,Z1609,Z2450,Z3701⟩,⟨Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u36 Z2663 36),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u101 Z1941 101),(R u120 Z2794 120)⟩,⟨Z333,Z1216,(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨(R Z564 u79 79),Z1503,Z2358,Z3491⟩,⟨Z820,(R u36 Z1728 36),(R u121 Z2516 121),Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1988 101),(R u120 Z2841 120)⟩,⟨(R u1 Z421 1),(R u57 Z1248 57),(R Z2222 u123 123),Z3226⟩,⟨Z609,Z1524,Z2378,Z3547⟩,⟨(R Z908 u17 17),(R u36 Z1774 36),(R Z2592 u122 122),Z3902⟩⟩,⟨⟨⟨Z149,Z4072,Z149,Z149⟩,Z1129,Z2046,(R u57 Z2923 57)⟩,⟨Z499,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2276,Z3317⟩,⟨(R (R Z670 u69 69) u79 79),Z1580,Z2411,Z3639⟩,⟨Z942,(R u36 Z1830 36),(R Z2644 u123 123),Z3930⟩⟩,⟨⟨⟨Z178,Z4132,Z178,Z178⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z522,(R (R Z1391 u92 92) u123 123),Z2336,Z3425⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3743⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2678 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),Z2798⟩,⟨Z373,(R u120 Z1221 120),Z2185,Z3178⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1510,Z2365,Z3500⟩,⟨(R Z824 u79 79),Z1755,Z2548,Z3824⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R Z2858 u117 117)⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),Z2255,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z615 u92 92),Z1557,Z2382,Z3557⟩,⟨Z923,(R Z1791 u33 33),Z2606,Z3910⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4114,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨Z504,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2287 37),Z3321⟩,⟨Z687,Z1588,Z2420,Z3661⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2649,Z3937⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4139,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1182,(R u121 Z2109 121),Z3105⟩,⟨(R Z534 u15 15),(R u21 Z1449 21),Z2342,Z3441⟩,⟨Z795,(R (R Z1653 u92 92) u94 94),Z2474,Z3749⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),Z2688,(R (R Z3963 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3971 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R u101 Z1933 101),Z2771⟩,⟨⟨Z284,Z4147,Z284,Z284⟩,Z1196,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z546,(R u21 Z1461 21),Z2347,Z3469⟩,⟨(R Z801 u15 15),(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2484 u128 128),Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1972 37),Z2826⟩,⟨Z402,(R u120 Z1226 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3192⟩,⟨Z595,Z1515,Z2370,Z3519⟩,⟨Z896,(R (R Z1761 u97 97) u100 100),(R (R Z2565 u58 58) u178 178),Z3870⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),Z2020,(R u120 Z2897 120)⟩,⟨Z489,Z1288,Z2265,Z3253⟩,⟨(R (R Z642 u5 5) u15 15),Z1571,Z2390,Z3606⟩,⟨Z928,(R (R Z1813 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3918⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4122,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1154 u151 151),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨Z509,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3327⟩,⟨(R Z721 u94 94),(R Z1605 u79 79),Z2437,Z3670⟩,⟨(R Z960 u17 17),(R u37 Z1873 37),(R u36 Z2657 36),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2791 120)⟩,⟨⟨Z293,Z4165,Z293,Z293⟩,Z1213,(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨Z558,(R u85 Z1493 85),Z2353,Z3475⟩,⟨Z817,(R u36 Z1725 36),Z2488,Z3811⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u120 Z2838 120)⟩,⟨Z406,(R u57 Z1239 57),(R Z2219 u123 123),(R (R Z3209 u94 94) u122 122)⟩,⟨Z602,Z1519,Z2374,Z3525⟩,⟨Z901,(R u36 Z1771 36),(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R (R u120 Z2909 120) u128 128)⟩,⟨Z496,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2273 u100 100),(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1577 u15 15),(R Z2406 u15 15),Z3612⟩,⟨(R Z934 u81 81),(R u36 Z1822 36),Z2639,Z3924⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,(R u85 Z1166 85),(R u57 Z2083 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z516,Z1384,Z2332,Z3375⟩,⟨Z788,Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3703⟩,⟨Z969,(R u101 Z1889 101),(R u36 Z2667 36),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,Z1957,(R u120 Z2795 120)⟩,⟨Z336,(R u120 Z1217 120),(R Z2169 u122 122),Z3158⟩,⟨Z565,Z1504,Z2359,Z3495⟩,⟨Z821,Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1995 101),(R u120 Z2842 120)⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1251 57),Z2250,Z3227⟩,⟨(R Z612 u92 92),Z1525,Z2379,Z3548⟩,⟨Z920,(R u36 Z1775 36),(R Z2593 u122 122),Z3903⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4076,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1130 21),(R u120 Z2047 120),(R u57 Z2924 57)⟩,⟨Z500,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2278 37),Z3318⟩,⟨Z671,Z1583,Z2413,Z3641⟩,⟨Z943,(R u36 Z1831 36),(R Z2645 u123 123),Z3931⟩⟩,⟨⟨⟨Z179,Z4133,Z179,Z179⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z528,(R (R Z1392 u92 92) u123 123),Z2339,Z3427⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2465,Z3745⟩,⟨Z980,Z1905,(R u120 Z2680 120),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u37 Z1961 37),(R Z2804 u117 117)⟩,⟨(R Z376 u136 136),Z1222,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1511,Z2366,Z3501⟩,⟨(R Z825 u79 79),Z1756,Z2551,Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R u120 Z2886 120)⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z616 u92 92),Z1558,Z2383,Z3560⟩,⟨Z924,Z1808,Z2607,Z3911⟩⟩,⟨⟨⟨Z155,Z4115,Z155,Z155⟩,(R u21 Z1141 21),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨Z505,Z1341,(R u37 Z2290 37),Z3322⟩,⟨(R (R Z692 u10 10) u142 142),Z1592,Z2425,Z3663⟩,⟨Z954,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u36 Z2650 36),Z3938⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4140,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1187,Z2117,(R u57 Z3106 57)⟩,⟨(R Z537 u15 15),(R u21 Z1452 21),Z2343,Z3445⟩,⟨Z796,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2476,Z3752⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R u120 Z2691 120),(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3972 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z995,(R u101 Z1934 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z285,Z4151,Z285,Z285⟩,Z1199,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3129 u53 53)⟩,⟨Z547,(R Z1470 u157 157),Z2348,Z3470⟩,⟨Z814,Z1712,(R Z2485 u128 128),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u37 Z1973 37),(R (R Z2829 u53 53) u56 56)⟩,⟨Z403,(R u120 Z1227 120),Z2205,(R (R Z3205 u122 122) u128 128)⟩,⟨Z596,Z1516,Z2371,Z3521⟩,⟨Z897,(R (R Z1762 u97 97) u100 100),(R (R Z2567 u58 58) u178 178),Z3871⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R u36 Z2022 36),(R (R u120 Z2906 120) u128 128)⟩,⟨Z491,Z1293,Z2268,Z3257⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1574 u15 15),Z2394,Z3608⟩,⟨Z929,(R (R Z1814 u97 97) u100 100),(R (R Z2618 u59 59) u179 179),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4123,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z511,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2325,Z3328⟩,⟨(R Z722 u94 94),Z1606,Z2439,Z3690⟩,⟨(R Z962 u17 17),(R u37 Z1875 37),(R u36 Z2661 36),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3979 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z4166,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨(R Z559 u79 79),(R Z1496 u94 94),Z2354,Z3488⟩,⟨Z818,(R u36 Z1726 36),(R u57 Z2490 57),Z3813⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R u120 Z2839 120)⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),(R Z2220 u123 123),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z604,Z1520,Z2375,Z3545⟩,⟨Z903,(R u36 Z1772 36),(R Z2589 u122 122),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,(R u85 Z1112 85),(R Z2035 u56 56),(R (R u120 Z2910 120) u128 128)⟩,⟨Z497,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2274 u100 100),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1578 u15 15),(R Z2408 u15 15),Z3613⟩,⟨Z936,(R u36 Z1824 36),(R Z2641 u123 123),Z3925⟩⟩,⟨⟨⟨Z173,Z4130,Z173,Z173⟩,(R u85 Z1167 85),(R Z2086 u33 33),Z3052⟩,⟨Z520,(R (R Z1389 u92 92) u123 123),Z2333,Z3422⟩,⟨Z789,Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3706⟩,⟨Z970,(R u101 Z1891 101),(R u120 Z2674 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4019,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1019,Z1958,Z2796⟩,⟨(R (R Z352 u69 69) u79 79),(R u120 Z1218 120),Z2170,Z3166⟩,⟨Z570,Z1506,Z2361,Z3496⟩,⟨Z822,Z1732,Z2541,Z3821⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z2849⟩,⟨(R u65 Z434 65),(R Z1256 u17 17),Z2252,Z3231⟩,⟨Z613,Z1553,Z2380,Z3550⟩,⟨Z921,Z1782,Z2594,Z3907⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4077,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u57 Z2925 57)⟩,⟨Z501,(R (R Z1338 u92 92) u122 122),(R u37 Z2281 37),Z3319⟩,⟨Z674,Z1584,Z2414,Z3644⟩,⟨Z944,(R u36 Z1834 36),(R Z2646 u123 123),Z3932⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z532,(R Z1393 u123 123),Z2340,Z3428⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2468,Z3746⟩,⟨Z981,(R u37 Z1906 37),(R u120 Z2684 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),(R u37 Z1969 37),Z2806⟩,⟨(R Z378 u136 136),(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1512,Z2367,Z3505⟩,⟨(R Z827 u79 79),Z1757,Z2560,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1082 21),(R u101 Z2000 101),(R u120 Z2889 120)⟩,⟨Z455,(R u121 Z1274 121),Z2259,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z617 u92 92),Z1560,Z2385,Z3598⟩,⟨Z925,Z1809,Z2610,Z3915⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4116,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1142 21),(R Z2059 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z506,Z1355,(R Z2299 u173 173),Z3323⟩,⟨(R Z718 u94 94),Z1597,(R Z2430 u79 79),Z3665⟩,⟨Z956,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2651,Z3939⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4141,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1188,Z2122,(R u57 Z3111 57)⟩,⟨(R Z538 u15 15),(R u21 Z1455 21),Z2344,Z3446⟩,⟨Z797,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2479,Z3755⟩,⟨(R Z988 u81 81),(R u37 Z1911 37),(R Z2697 u100 100),(R (R Z3965 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
