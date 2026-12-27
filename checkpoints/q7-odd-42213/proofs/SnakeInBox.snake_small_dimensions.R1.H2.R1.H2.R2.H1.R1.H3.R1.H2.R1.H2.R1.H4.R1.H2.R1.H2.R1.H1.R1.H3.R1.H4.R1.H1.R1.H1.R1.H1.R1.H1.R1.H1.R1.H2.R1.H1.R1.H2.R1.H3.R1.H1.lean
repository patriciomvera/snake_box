import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2756142 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 712775) (lf 3195179) (lf 141838207991812)) (node (lf 14698127515) (lf 120960776315090) (lf 3178861) (lf 14698127515)) (node (lf 7449485359) (lf 123710025162959) (lf 7449485359) (lf 7449485359)) (node (lf 68723570810925) (lf 1728691) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 4764917767) (lf 14631420108) (lf 3408193) (lf 4764917767)) (node (lf 10805813393) (lf 14564384981) (lf 3408255) (lf 10805813393)) (node (lf 106114751766673) (lf 1585320401457348640) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100905906333) (lf 16980599003) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 112710479126669) (lf 14966989007) (lf 3490125) (lf 112710479126669)) (node (lf 11544076420) (lf 53332555767837) (lf 139650862661696) (lf 11544076420)) (node (lf 1387141674136125476) (lf 196819963920422) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 140200686117039) (lf 1720444884832075870) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 5704687645) (lf 15101206673) (lf 3473761) (lf 5704687645)) (node (lf 1433773) (lf 139103322218653) (lf 1433773) (lf 1433773)) (node (lf 12953526453) (lf 1958125) (lf 12953526453) (lf 12953526453)) (node (lf 106115557171361) (lf 3326211) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 1089541) (lf 5839052807) (lf 3178801) (lf 1089541)) (node (lf 990895282853224588) (lf 1761367) (lf 3252619) (lf 990895282853224588)) (node (lf 12819243183) (lf 15101321423) (lf 12819243183) (lf 12819243183)) (node (lf 103916399665309) (lf 17114783959) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 13355835527) (lf 100344827939109294114897932) (lf 3547567) (lf 13355835527)) (node (lf 15100813457) (lf 14967087323) (lf 1277980) (lf 15100813457)) (node (lf 1466419) (lf 1013431976714764496) (lf 1466419) (lf 1466419)) (node (lf 69823350956091) (lf 2072701) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 6493974569610265067656) (lf 16040845519) (lf 3473749) (lf 6493974569610265067656)) (node (lf 3691307015) (lf 68725718556749) (lf 3691307015) (lf 3691307015)) (node (lf 103366442524836) (lf 1639378441399271468) (lf 103366442524836) (lf 103366442524836)) (node (lf 17114325179) (lf 1148555360443678942) (lf 17114325179) (lf 17114325179))) (node (node (lf 1237015) (lf 5704933395) (lf 3375461) (lf 1237015)) (node (lf 4094042157) (lf 139103053652125) (lf 4094042157) (lf 4094042157)) (node (lf 9224227824150620029082) (lf 1941713) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 869299194036617376) (lf 3514795) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 4630814725) (lf 180325276237892) (lf 3473717) (lf 4630814725)) (node (lf 855771900466610318) (lf 1540282755446259734) (lf 3375485) (lf 855771900466610318)) (node (lf 8781505959783715618958) (lf 17114587355) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557138589) (lf 1777849) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1122313) (lf 14832738501) (lf 3457353) (lf 1122313)) (node (lf 123708011454621) (lf 53332555817045) (lf 1736788) (lf 123708011454621)) (node (lf 3959873587) (lf 1013430876934635680) (lf 3959873587) (lf 3959873587)) (node (lf 69823216705591) (lf 14020088513050138345532) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 7674638256168252850312) (lf 6510223437) (lf 3424599) (lf 7674638256168252850312)) (node (lf 3691307015) (lf 139103322218715) (lf 3691307015) (lf 3691307015)) (node (lf 1396149973036613654) (lf 1957999) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 17114325167) (lf 1148553160883421374) (lf 17114325167) (lf 17114325167))) (node (node (lf 12282159251) (lf 14698586323) (lf 3506533) (lf 12282159251)) (node (lf 15906250925) (lf 69825498701915) (lf 15906250925) (lf 15906250925)) (node (lf 68723839311931) (lf 1007667) (lf 68723839311931) (lf 68723839311931)) (node (lf 630853) (lf 3211543) (lf 630853) (lf 630853)))) (node (node (node (lf 11074117765) (lf 181425459019852) (lf 3473719) (lf 11074117765)) (node (lf 1318945) (lf 9076770979996205891734) (lf 3473789) (lf 1318945)) (node (lf 11215908654132681342992) (lf 17114587343) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 139101174472861) (lf 8389615675) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 139273) (lf 1695823) (lf 3195211) (lf 139273)) (node (lf 434213) (lf 51133398294557) (lf 2080894) (lf 434213)) (node (lf 12148170899) (lf 195720318058532) (lf 12148170899) (lf 12148170899)) (node (lf 140200686117051) (lf 139104999932092) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 5704491027) (lf 14027448465) (lf 3318163) (lf 5704491027)) (node (lf 162730271342600) (lf 123709890928845) (lf 162730271342600) (lf 162730271342600)) (node (lf 9076626847213796245654) (lf 17114718415) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1441187619047702560) (lf 3195139) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 14429905047) (lf 1744981) (lf 3424615) (lf 14429905047)) (node (lf 15906349229) (lf 69825364451415) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311925) (lf 2023635) (lf 68723839311925) (lf 68723839311925)) (node (lf 5704884293) (lf 3457321) (lf 5704884293) (lf 5704884293))))) (node (node (node (node (lf 1106053) (lf 5839052807) (lf 3244331) (lf 1106053)) (node (lf 4093878285) (lf 118761551708356) (lf 3211631) (lf 4093878285)) (node (lf 7449468967) (lf 140202833862871) (lf 7449468967) (lf 7449468967)) (node (lf 106115557187765) (lf 2089207) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 4765048839) (lf 1679437) (lf 3440961) (lf 4765048839)) (node (lf 12953329821) (lf 15101272279) (lf 3441023) (lf 12953329821)) (node (lf 12953460909) (lf 1585320401457250336) (lf 12953460909) (lf 12953460909)) (node (lf 9298023808194401632412) (lf 16980598971) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 9731956871) (lf 14966972615) (lf 3375445) (lf 9731956871)) (node (lf 1368103) (lf 68725987057741) (lf 1368103) (lf 1368103)) (node (lf 103366442524850) (lf 1941613) (lf 103366442524850) (lf 103366442524850)) (node (lf 17114341567) (lf 1720444884832075838) (lf 17114341567) (lf 17114341567))) (node (node (lf 5704687621) (lf 1728595) (lf 3490145) (lf 5704687621)) (node (lf 1532079) (lf 139103053717709) (lf 1532079) (lf 1532079)) (node (lf 105565532897460) (lf 16040960177) (lf 105565532897460) (lf 105565532897460)) (node (lf 869299194305118384) (lf 3350935) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 73733) (lf 118211393151111) (lf 3375413) (lf 73733)) (node (lf 12819112087) (lf 1540282755446358086) (lf 3449251) (lf 12819112087)) (node (lf 12819226791) (lf 17114603743) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021045) (lf 17114783927) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11208417415) (lf 14027432133) (lf 3375433) (lf 11208417415)) (node (lf 15101075617) (lf 14967070875) (lf 1474612) (lf 15101075617)) (node (lf 3691421747) (lf 1013431976714764448) (lf 3691421747) (lf 3691421747)) (node (lf 35738356211759) (lf 1711436586065690716) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 7674566190327676371080) (lf 14966972559) (lf 3490133) (lf 7674566190327676371080)) (node (lf 450599) (lf 51132995575837) (lf 450599) (lf 450599)) (node (lf 1499191) (lf 16980484301) (lf 1499191) (lf 1499191)) (node (lf 12819292335) (lf 1148555360443678910) (lf 12819292335) (lf 12819292335))) (node (node (lf 47832446984211) (lf 6107619411) (lf 3391845) (lf 47832446984211)) (node (lf 7315267629) (lf 9298167940976811278492) (lf 7315267629) (lf 7315267629)) (node (lf 1548349) (lf 1941681) (lf 1548349) (lf 1548349)) (node (lf 869298094524989600) (lf 3547567) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 9463472261) (lf 180324605132808) (lf 3522869) (lf 9463472261)) (node (lf 999903581619568790) (lf 9076798002144061571270) (lf 3391869) (lf 999903581619568790)) (node (lf 4362477615) (lf 140202699579599) (lf 4362477615) (lf 4362477615)) (node (lf 139101174472885) (lf 16510550200) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 73735) (lf 15906480325) (lf 3490121) (lf 73735)) (node (lf 123708011454609) (lf 68725987057755) (lf 1753174) (lf 123708011454609)) (node (lf 3691405331) (lf 23891640388) (lf 3691405331) (lf 3691405331)) (node (lf 69823216672815) (lf 1711436585126035516) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 7674638256168252833928) (lf 6510223377) (lf 3473751) (lf 7674638256168252833928)) (node (lf 11678310534) (lf 139103053766869) (lf 11678310534) (lf 11678310534)) (node (lf 105015777091735) (lf 8523735119) (lf 105015777091735) (lf 105015777091735)) (node (lf 1581121) (lf 9408965512754617893054) (lf 1581121) (lf 1581121))) (node (node (lf 14429642899) (lf 14295916691) (lf 3539301) (lf 14429642899)) (node (lf 12684992677) (lf 53332690001999) (lf 12684992677) (lf 12684992677)) (node (lf 68723570860085) (lf 679987) (lf 68723570860085) (lf 68723570860085)) (node (lf 696389) (lf 3375401) (lf 696389) (lf 696389)))) (node (node (node (lf 13221601413) (lf 1695949) (lf 3506487) (lf 13221601413)) (node (lf 53328528777233) (lf 9076798002144061472918) (lf 3539325) (lf 53328528777233)) (node (lf 106114751783057) (lf 9371954918371161194702) (lf 106114751783057) (lf 106114751783057)) (node (lf 103915996946589) (lf 8523833435) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 9195012228) (lf 5436465223) (lf 3244363) (lf 9195012228)) (node (lf 303109) (lf 68725718605853) (lf 105563585773596) (lf 303109)) (node (lf 12550856883) (lf 24025874502) (lf 12550856883) (lf 12550856883)) (node (lf 106115691372719) (lf 139104060407996) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 5704687635) (lf 15101206733) (lf 3375457) (lf 5704687635)) (node (lf 162730942447624) (lf 139103322218709) (lf 162730942447624) (lf 162730942447624)) (node (lf 9076653868811560468630) (lf 17114718383) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1441187619047604256) (lf 3227907) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 118209782145159) (lf 6241820741) (lf 3457383) (lf 118209782145159)) (node (lf 8707709976289488437388) (lf 69825364418639) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 35738221912093) (lf 2023603) (lf 35738221912093) (lf 35738221912093)) (node (lf 13691822212) (lf 3506473) (lf 13691822212) (lf 13691822212))))) (node (node (node (node (lf 1204357) (lf 581639) (lf 3309867) (lf 1204357)) (node (lf 846764701413228684) (lf 120960574963908) (lf 3482023) (lf 846764701413228684)) (node (lf 7449600047) (lf 15101321431) (lf 7449600047) (lf 7449600047)) (node (lf 106115557187741) (lf 2023639) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 11208302727) (lf 7315529805) (lf 3506497) (lf 11208302727)) (node (lf 15100813469) (lf 15101272277) (lf 3473791) (lf 15100813469)) (node (lf 11879686289) (lf 1585320401323032608) (lf 11879686289) (lf 11879686289)) (node (lf 1564735) (lf 17114816731) (lf 1564735) (lf 1564735))) (node (node (lf 11745239183) (lf 16040714439) (lf 3391829) (lf 11745239183)) (node (lf 3691372583) (lf 53332555702301) (lf 3691372583) (lf 3691372583)) (node (lf 101167217918116) (lf 8389501005) (lf 101167217918116) (lf 101167217918116)) (node (lf 12819325111) (lf 1720444884831944766) (lf 12819325111) (lf 12819325111))) (node (node (lf 1243022086335774724) (lf 5839167571) (lf 3514795) (lf 1243022086335774724)) (node (lf 12483674284) (lf 121510330736797) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 1958097) (lf 4228358203) (lf 4228358203)) (node (lf 869299194305118368) (lf 3416479) (lf 869299194305118368) (lf 869299194305118368)))) (node (node (node (lf 2483101701) (lf 13826056326) (lf 3391797) (lf 2483101701)) (node (lf 14966595735) (lf 1540282755446358038) (lf 3187075) (lf 14966595735)) (node (lf 16040452263) (lf 140202699612375) (lf 16040452263) (lf 16040452263)) (node (lf 139100906021021) (lf 16577650871) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13355901063) (lf 14832771277) (lf 3408201) (lf 13355901063)) (node (lf 106113677893777) (lf 9224371956933029675162) (lf 1490998) (lf 106113677893777)) (node (lf 3959857203) (lf 1013431976714698912) (lf 3959857203) (lf 3959857203)) (node (lf 69823350956087) (lf 1711436586065690684) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 7674638247921714299016) (lf 8781650092566125265038) (lf 3359063) (lf 7674638247921714299016)) (node (lf 319495) (lf 68725718556701) (lf 319495) (lf 319495)) (node (lf 1396149973036711974) (lf 16980484269) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 140200551833775) (lf 1148555360443547838) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 47832446984199) (lf 5839151123) (lf 3424613) (lf 47832446984199)) (node (lf 7315365933) (lf 1826911) (lf 7315365933) (lf 7315365933)) (node (lf 35738222026805) (lf 130857723101360) (lf 35738222026805) (lf 35738222026805)) (node (lf 1613893) (lf 3383707) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11074084997) (lf 180325276237832) (lf 3359031) (lf 11074084997)) (node (lf 999903581619568782) (lf 8191327264458147414166) (lf 3416479) (lf 999903581619568782)) (node (lf 4362477613) (lf 14967038159) (lf 4362477613) (lf 4362477613)) (node (lf 106115557073053) (lf 2056315) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1140924421) (lf 15906611405) (lf 3539273) (lf 1140924421)) (node (lf 1351717) (lf 53332555816989) (lf 1835104) (lf 1351717)) (node (lf 12282405043) (lf 23891640356) (lf 12282405043) (lf 12282405043)) (node (lf 106115691405495) (lf 139105000063196) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 188435) (lf 15101206735) (lf 3490135) (lf 188435)) (node (lf 2617548809) (lf 121510733455517) (lf 2617548809) (lf 2617548809)) (node (lf 9076653869361651925158) (lf 8523735087) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 35738356260913) (lf 3162371) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 12282159239) (lf 14698602707) (lf 3359079) (lf 12282159239)) (node (lf 11611185293) (lf 69825498701911) (lf 11611185293) (lf 11611185293)) (node (lf 35738221977645) (lf 203417839091762) (lf 35738221977645) (lf 35738221977645)) (node (lf 5704818693) (lf 3408169) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 13221798021) (lf 1794253) (lf 3522871) (lf 13221798021)) (node (lf 53330676293661) (lf 9076798001593970114710) (lf 3359103) (lf 53330676293661)) (node (lf 12953460911) (lf 1843297) (lf 12953460911) (lf 12953460911)) (node (lf 139100905971885) (lf 8523833403) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 86321394720901) (lf 7449747535) (lf 3293515) (lf 86321394720901)) (node (lf 3557138469) (lf 53332555767885) (lf 105565196386356) (lf 3557138469)) (node (lf 1482805) (lf 24025874470) (lf 1482805) (lf 1482805)) (node (lf 12953575607) (lf 2089087) (lf 12953575607) (lf 12953575607))) (node (node (lf 3557007365) (lf 123709085556881) (lf 3408225) (lf 3557007365)) (node (lf 162730942431240) (lf 139103322218701) (lf 162730942431240) (lf 162730942431240)) (node (lf 12416639157) (lf 16040714415) (lf 12416639157) (lf 12416639157)) (node (lf 1441187618913386528) (lf 3252619) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 10537361555) (lf 1531274456545771588) (lf 3506535) (lf 10537361555)) (node (lf 3288719399) (lf 123710025195735) (lf 3288719399) (lf 3288719399)) (node (lf 68723839311917) (lf 2056403) (lf 68723839311917) (lf 68723839311917)) (node (lf 1630279) (lf 3522857) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 9798992004) (lf 5839118407) (lf 3326251) (lf 9798992004)) (node (lf 990879889489084556) (lf 120960776315076) (lf 3391859) (lf 990879889489084556)) (node (lf 11879702695) (lf 140202833862863) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472891) (lf 2023607) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13355786375) (lf 7315628109) (lf 3522881) (lf 13355786375)) (node (lf 12953329809) (lf 123159866687700) (lf 1179664) (lf 12953329809)) (node (lf 12953460881) (lf 123709890961569) (lf 12953460881) (lf 12953460881)) (node (lf 35738356244535) (lf 17114816699) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 13892722831) (lf 13893165199) (lf 3424597) (lf 13892722831)) (node (lf 385063) (lf 68725987057693) (lf 385063) (lf 385063)) (node (lf 103366241173668) (lf 8389500973) (lf 103366241173668) (lf 103366241173668)) (node (lf 140200551866551) (lf 1720444884026638398) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1243039678521819140) (lf 6107603027) (lf 3539297) (lf 1243039678521819140)) (node (lf 1417261) (lf 139103053717661) (lf 1417261) (lf 1417261)) (node (lf 12819341499) (lf 1958065) (lf 12819341499) (lf 12819341499)) (node (lf 869299194305052832) (lf 3449251) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 565253) (lf 4765294601) (lf 3424565) (lf 565253)) (node (lf 14966546583) (lf 1540278906820018198) (lf 3219847) (lf 14966546583)) (node (lf 16040583343) (lf 14967070935) (lf 16040583343) (lf 16040583343)) (node (lf 106115557138605) (lf 2023609) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 13356032135) (lf 15906513101) (lf 3424585) (lf 13356032135)) (node (lf 123705863938193) (lf 1810525) (lf 1572928) (lf 123705863938193)) (node (lf 3557187603) (lf 1013431976446263456) (lf 3557187603) (lf 3557187603)) (node (lf 69823350956079) (lf 1711436586065559612) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 7674638256168252850316) (lf 6510223439) (lf 3408215) (lf 7674638256168252850316)) (node (lf 3691372583) (lf 123709890978005) (lf 3691372583) (lf 3691372583)) (node (lf 1396146124410372118) (lf 15906480301) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 17114325175) (lf 1148555359906676926) (lf 17114325175) (lf 17114325175))) (node (node (lf 1252030384766599174) (lf 14430150867) (lf 3457381) (lf 1252030384766599174)) (node (lf 11879686309) (lf 53332690034775) (lf 11879686309) (lf 11879686309)) (node (lf 35738222026781) (lf 1007699) (lf 35738222026781) (lf 35738222026781)) (node (lf 5704884293) (lf 3178773) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 13221568645) (lf 180325276221448) (lf 3424567) (lf 13221568645)) (node (lf 999903581619536014) (lf 9076798002144061571222) (lf 3441021) (lf 999903581619536014)) (node (lf 4362477585) (lf 17114587351) (lf 4362477585) (lf 4362477585)) (node (lf 139101174472877) (lf 8523849851) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 73733) (lf 8707854109071898083468) (lf 3162443) (lf 73733)) (node (lf 368677) (lf 68725718605909) (lf 2064508) (lf 368677)) (node (lf 12550840499) (lf 23891312676) (lf 12550840499) (lf 12550840499)) (node (lf 12953575611) (lf 139105000063164) (lf 12953575611) (lf 12953575611))) (node (node (lf 945853788618670227) (lf 123709085573265) (lf 3539287) (lf 945853788618670227)) (node (lf 162730942447652) (lf 139103053766813) (lf 162730942447652) (lf 162730942447652)) (node (lf 9076653869361651925142) (lf 1648386740299874350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1441187619047702576) (lf 3187075) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 14429642887) (lf 14430134419) (lf 3408231) (lf 14429642887)) (node (lf 15906218149) (lf 69825498701903) (lf 15906218149) (lf 15906218149)) (node (lf 35738221977629) (lf 2056439) (lf 35738221977629) (lf 35738221977629)) (node (lf 565253) (lf 3424553) (lf 565253) (lf 565253)))) (node (node (node (lf 2617434119) (lf 1794255) (lf 3375425) (lf 2617434119)) (node (lf 53330676293649) (lf 123709622509781) (lf 3383707) (lf 53330676293649)) (node (lf 11879702673) (lf 12986944728738600452128) (lf 11879702673) (lf 11879702673)) (node (lf 139100905971869) (lf 17114833147) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 95118293082253) (lf 14027448519) (lf 3342667) (lf 95118293082253)) (node (lf 99517413499013) (lf 68725987057749) (lf 139650191573046) (lf 99517413499013)) (node (lf 3557187621) (lf 24025546790) (lf 3557187621) (lf 3557187621)) (node (lf 12953575599) (lf 69826438225983) (lf 12953575599) (lf 12953575599))) (node (node (lf 5704491013) (lf 14027432081) (lf 3440993) (lf 5704491013)) (node (lf 163831125229612) (lf 123709890863261) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953526455) (lf 140203773255855) (lf 12953526455) (lf 12953526455)) (node (lf 106115691389089) (lf 3293443) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 12550643867) (lf 990910679573217476) (lf 3539303) (lf 12550643867)) (node (lf 4228259887) (lf 15101321435) (lf 4228259887) (lf 4228259887)) (node (lf 68723839311901) (lf 2056371) (lf 68723839311901) (lf 68723839311901)) (node (lf 647239) (lf 3162411) (lf 647239) (lf 647239))))))
set_option maxRecDepth 65536 in
private def p2756142 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a261c2010515 0x66c0a444c58916 0x4d40ab44c7817e 0x132e1cb83c48993) (w 0x6e60dc81c101c9 0x11aa0e0c36f0789 0x127c22644cd892a 0x134624f8414899f)) (q (w 0x1174269c4950925 0xde41be83c889ab 0x1366138828089af 0x136e1da837d0501) (w 0x127226ec39f0769 0xde414d44df893e 0x6fc0724295852a 0xe7c1dc41b7836e))) (q (q (w 0x113424f8442837f 0x138624a84208537 0x116a271c193037d 0x139e24e84e5893e) (w 0x122c20744e98646 0x11ec2428452881f 0xe2c0e7815689d7 0x13be24a844489db)) (q (w 0xa2c272c4e50899 0x118e232846289e3 0x122c2234425884a 0x13ce1828296888f) (w 0xf1227ac39f076d 0x127c20f44f7835a 0x1be1f8806e89f3 0x50a1f8c4d1083d)))) (q (q (q (w 0x10540a6437b86f6 0x101422c843c882b 0xe4a27dc0df0432 0xe1c1c944fd870a) (w 0x37c1f1840689ff 0x14060e0828a880f 0x392281c19f0771 0xb9c14045058746)) (q (w 0x3be07780e48a0f 0xeea206c4950819 0x1122284c2e90696 0x392285c46f090a) (w 0x13e424e41c7838e 0x112e232844a893b 0xeea27cc2bf096d 0x127c23a450d8686))) (q (q (w 0xf12288c4690a1f 0xe040ac439b8736 0x101406f451386f2 0x14561c18392880b) (w 0x125a1f8c3f103b1 0x122c24b440f881e 0x103e20783ae8a2f 0x1466255815d0959)) (q (w 0x53228dc1ad0299 0x124a1f8c1ad07e2 0x108a270c1d909c2 0xc6a211c3f70916) (w 0x103c0a042ab8556 0x128c22a8500881f 0x105c20d83e707d2 0xf9e0d682f5029a))))) (q (q (q (q (w 0x128c1f4c48b08a1 0xdc41b984f70516 0x10ba1f3c2f507ce 0x114622f842f8916) (w 0xf2222fc323042a 0x122c20b4501873e 0x105e1e2814d0946 0xf6a28ec039094d)) (q (w 0x420184898912 0x14860ce80e48a3f 0x1482291c2af0509 0x122421d45218316) (w 0xeba244c2190002 0x4d40a244d589aa 0x149e17a828a8a4b 0x392294c12b0299))) (q (q (w 0xcda0c6c18d0342 0x139c1e2452b8172 0xf861f183e08a5b 0xf8e1f2846b0665) (w 0x50c0e280f301c9 0x11ae09a84c9028a 0x35a297c46508a9 0x6d40f245318172)) (q (w 0x13c627883208a67 0xa2a29ac37304f9 0x13841d7453784ca 0x135626a832089c3) (w 0x392272c4e50641 0x119421943a7874e 0x36c10a83fb0867 0x7a40ca81b687f7)))) (q (q (q (w 0x9f229cc0a303d6 0xf6c000453b83e6 0xfb420a43db87ba 0xfb60de815687bb) (w 0x542049c07f0125 0x13141fb441580d2 0xff61f583fc87ef 0x104a20ec3eb0839)) (q (w 0x147c06f43eb87d6 0x13160ae85248827 0x862201c40301bd 0x60c072443b8876) (w 0x66c0c480e48a3f 0x9f41b783ae8313 0xf961f284450926 0x114619284510421))) (q (q (w 0xe9418880810559 0x124e26683f4855b 0x10c2292c0f30285 0x5742644431890a) (w 0x14fe1b883c48a7b 0xf561eb83d50001 0x149a1ebc48507f1 0xf2a1fcc2f509ca)) (q (w 0x2e406c44e5873e 0x150e01f804e8a83 0x13a2a2c371075d 0x127c1f94547824a) (w 0x152e13782968a93 0x68a28fc18f0a3d 0x7b414340f381e6 0x153e13782828a9b)))))) (q (q (q (q (q (w 0x147a24fc49f08d1 0x15460f481e50236 0x7a22a9c2a309f9 0x1140284555823a) (w 0x156624584a28aaf 0x11b22adc2a50725 0x145e1d6846d8a2e 0xa4a2aec1350285)) (q (w 0x3922afc27505fa 0x3920c2c185032a 0x48c0f541958246 0x158e24a84768ac3) (w 0x1596016802f02b1 0x159e1a9835509f5 0x144c0ab810b01a5 0x11f419f43818702))) (q (q (w 0x61222ac45508ca 0x144e0f481eb0376 0x47407281850a65 0xa3a299c5130246) (w 0x63c2b0445588aa 0x142e28583328ac3 0x6da2acc55908f1 0x15a60f281eb0246)) (q (w 0x111223dc48508f5 0x95419744458ac6 0x15ae182832e8ac7 0x15b612a8301065d) (w 0xec223ac54908e9 0x56219cc33908da 0x11ba236c0c300d2 0x59c079446f890a)))) (q (q (q (w 0x7a2079c1450286 0x63c28f81b7020e 0x7ac09081b6890b 0x114088454983ca) (w 0x12140db811b0adf 0x63e2a4818f0a3e 0x12161dc837f0285 0x7ac0da81bb0329)) (q (w 0x6d4072419583ca 0x5a603f8168836b 0x11322a5c29f0a95 0x7cc1478337093e) (w 0x424077444d8402 0x7ac0a18149026e 0x127e0dc855481df 0x85a1f0c3e10001))) (q (q (w 0x11404b42178072 0x71e0e681c68ae3 0x552071c0e30345 0xe7c0e683cb021a) (w 0x42c0ac410d8716 0x512085c1350992 0x10a421341598a4a 0x109e100833e8347)) (q (w 0x1482085c10b08d5 0xf2a086c135021a 0x6dc0f44429874e 0xac0aa446b8156) (w 0x11e624584788993 0x1552245c2db0501 0x65c0c380e50376 0x65c0c380e48377))))) (q (q (q (q (w 0x15561bf83ca8a4b 0xe9a2b9c3970785 0x15d61e883cd06b6 0xe9c07281c90799) (w 0x64c07781e48aef 0xf3c1bb83d081df 0x6407a80c0879f 0xf461c3853c81eb)) (q (w 0x152229ec15d0ab9 0xde41c0455d814e 0x63e053818e8703 0x21efc3df0001) (w 0xffc06f400187b2 0x37e20080de87b3 0x8621ffc4370431 0x10f410c44018872))) (q (q (w 0x86621f8218886f 0xdd2114c4410451 0x8a21bac495090e 0x12341ec422988ca) (w 0xffe24683fe87b3 0x37a000c48f0001 0x123c20040df891e 0xf7e22c83de8803)) (q (w 0x14aa21bc459086d 0x9541944439899a 0x46c09081b4887b 0xa120dac1eb03ca) (w 0x99c24441eb83da 0x2d419b443f84d2 0x14120a4c4cd0292 0x3c61dd83b901e2)))) (q (q (q (w 0x11061c282a10725 0x31e06380cd0825 0x50a22cc39f0799 0x46c0724465826e) (w 0xbc41cd41218242 0x121e065833c8737 0x15a09bc13702d1 0x1f409c827700e6)) (q (w 0xe6c273832080af 0x9f2039c2b105e2 0xbc4190407d8562 0x5a61c484588273) (w 0xcfa09cc2b50271 0xdc40a642778196 0x123e064814e891b 0xeba24ac1c303cd))) (q (q (w 0x12041a443998732 0x10221a4c0eb07fe 0x15ba08cc11907b2 0x3a41d943d98396) (w 0xd140fc83e287ff 0xe660b883988813 0xcfa240c0a70929 0x3f419e40218042)) (q (w 0x7c01040fd8202 0x40600783368043 0x12560a3837f0771 0xe760d4839d0789) (w 0xed2113c2270665 0x3ac1ff43c58686 0xa0c11882ea87ff 0x6741a684f489cf))))))) (q (q (q (q (q (q (w 0x11c12c804e8a0b 0x44c08a84048adf 0x76c21180da8af3 0xe761ce84fa8847) (w 0x15d22bdc26704f9 0x11d406d457d8372 0x4740dc84288aff 0x124c06c44298246)) (q (w 0x7ea249c0cb066e 0x160614082830462 0x2840254005800a 0x87c023825905d6) (w 0x140408785768b07 0xce20b4c50502d2 0xce605b817d068e 0xa0c11082310501))) (q (q (w 0x161e20e847e8b0b 0x7442ba4589829a 0x16360cd81890b17 0x1386163817f09c1) (w 0x163e17b82f1086d 0xfca03ec26700f9 0xa84141426787ba 0xa022c8c26f07bb)) (q (w 0xc822c9c26f0542 0x67c2844425884a 0x32c2bf833e8b2b 0x1544087851e8aff) (w 0x43e053855d031e 0x48e091811d01c9 0x5120c7c5050371 0x7f414e455186fe)))) (q (q (q (w 0x1114243459780d2 0xfde1fb80da888b 0x13761a582e309b9 0x166608f8045009d) (w 0x166e1ad81d10795 0x50a086c10d0a79 0xd14199453d8312 0x8cc0fd459d83e2)) (q (w 0x8f411d833a8467 0x8f624183568477 0x4e0288013009d 0x832027c30d0525) (w 0x94c1914245848a 0x16861c584e48b3f 0x652143c2db050d 0xda41da41958376))) (q (q (w 0xda612283c88377 0x13d222fc20108bd 0xd6c29281e306c6 0x90c106436389ca) (w 0x6e40f245a3852e 0xfc02945a58ac2 0x130c14d853a8b4f 0x11408380488537)) (q (w 0x16ae13782988b53 0x4d41c384c907a1 0x132601580d287a3 0x78a296c52d0641) (w 0x13ac19d45ad86d6 0x11622d8c2910b5f 0x10ac10a44598706 0xf0e2ac83c28b67))))) (q (q (q (q (w 0x21a03dc07b0b55 0x772043c08d011e 0xcfa046c17d07fe 0xf3a047c41908f6) (w 0xc1c1e743ff86b6 0xc641e7430786b2 0xe7c2cd455986b2 0x16d60b081428b37)) (q (w 0xa6212bc257065d 0xa5a121c2970486 0x13ca14cc3850542 0x68c0ee44f38546) (w 0x16e6152848a8b6f 0x8c614082310505 0xa62273c4e70501 0xd641e742998626))) (q (q (w 0x13de1cb84f68b77 0xb6149802d052d 0x1de03b820b0529 0xe1413782a10059) (w 0x16fe12d83308b7b 0xb21f3c0cb07cd 0xed22e0c37706fa 0x8ac117827f06fa)) (q (w 0x8be13a802c8457 0x14a13fc4e9078d 0xa4a029c25f0082 0xabc1e243c7841a) (w 0x4fc1ba43c58666 0xe2c0e7815a89d3 0x6240e481368b87 0x47c09bc0e5074e)))) (q (q (q (w 0x35410941c9824a 0xf8206ac4270402 0xf921d3c05b00c6 0x71c2d043e5857e) (w 0x3e40b380e48b43 0x13a07cc3b9076a 0x1132027c38904ea 0x13ac148416784ca)) (q (w 0x1352226c201084e 0xcda26ac2c702fe 0xd0c19a45c583e6 0xd4417683ce8b8f) (w 0x172e15185148b93 0xf061cb82f50781 0x147a2e6c2530649 0x127e2d28561093e))) (q (q (w 0xa12286c16b0a19 0x11d421345a586fa 0x14961ad85248b9f 0xf422e8c2410661) (w 0x49c24043d182ba 0xa6613782988903 0x13ca115c22d0455 0xe0c1e644f3870a)) (q (w 0x1ee1c6807a8ba7 0x138226cc2d309b1 0x86c2c144e1813a 0x1613980048b07) (w 0x8620b4c38902d1 0x302139c2b1057a 0xdf407b8285003a 0x67c28184950776)))))) (q (q (q (q (q (w 0x8420940f785ce 0x50407f816500aa 0xfac294814f01ae 0x32c095841d07fa) (w 0x35c074814082cb 0x4ac1fe83eb02ca 0x99c06b40e98196 0x121c06580fd020a)) (q (w 0x8402a83de81fb 0x134419b814f001e 0x4ac1fa83f3099a 0x3a2007c0cb0172) (w 0x83c19b400b8016 0x15606c800b08e6 0x32c19f8405001e 0x3e05c812b01fa))) (q (q (w 0x1560658055067d 0x222074c2650535 0x140a044c0f5014a 0xcda07ac3a105ae) (w 0x10c423780d581aa 0x14ec22184490a1e 0x57427f40fd84ca 0x5961d38272820b)) (q (w 0xcea0fdc01d03f5 0x6741dd420f8402 0x804147419d869a 0x1ac099814e84cf) (w 0xf541f7806484e7 0xa16034844c80cb 0xcaa088c3510221 0x1b4032428f8ba2)))) (q (q (q (w 0xbec27d406580d6 0xa84259429b85f2 0x88219dc4b10563 0x15e216bc2e905ae) (w 0xba60ec81dd034e 0x139415482490441 0x13d427182350afa 0xe0c282818f0326)) (q (w 0x8d6287833c831f 0x1ba124c52509c9 0x7bc24440018002 0x3a617a80e880df) (w 0xf1a0f7c0cb0a51 0xaa61c285bd04de 0x5040d880ed001d 0x1344206812b03de))) (q (q (w 0x133419a83f30a1e 0x55a007c0b907ea 0x3f21d3c1550992 0x3c06b40fd83e6) (w 0xa36035828c878f 0x5b60b68175080d 0x133c26f81c10985 0x32c05c83c682eb)) (q (w 0xf1e0f9852a8383 0x109a209c05b0001 0xbc10644438a1e 0x11261598566805f) (w 0xf042518479041d 0x109621281dc8783 0x832264c0b90281 0x4c40a640298052))))) (q (q (q (q (w 0x7cc15b857a829b 0x9ac17c828a89c7 0x45406e42f98402 0x3241ed40b7816e) (w 0x9b41ed40c98806 0x13fe0f8821089cb 0x110a15ec2bd0649 0x2c06c44438196)) (q (w 0x18c1ed400b8172 0xf8603683e08a0b 0x7e60fc822704f9 0x12e2113c1930909) (w 0x121625584b7031e 0x17c15c82cb0911 0xb2e03184128573 0xade16482b70875))) (q (q (w 0x32c0f783bf0681 0x80c01982128683 0x16602c82b88407 0x101215cc0ab0969) (w 0x7441ff43bf8356 0xdc40a044138a42 0x18425543af875e 0x104c0df44898952)) (q (w 0x104e03484ec837f 0x7160e581c501c9 0x6fa276c485095d 0x7d403741bf8616) (w 0x133427781f880df 0x7e612a832c83eb 0x24e0e2809301c9 0x79a052c0a50a65)))) (q (q (q (w 0x13ac21341e78246 0x1484079430b84ce 0x4c414d432d8286 0xa6e04f85cc8263) (w 0x3a20fcc30903f1 0x13ac10740e9857e 0x8240688454857f 0x826285827c81a3)) (q (w 0x9f2275c1c30ba5 0xd7c1e943c5878a 0xf4e2c5857686bf 0xa2a285c59b0319) (w 0x81c17d83530b5e 0x8260f9820885f7 0x113a290c34d036d 0x994133816709d2))) (q (q (w 0xdd409f833682cf 0xf0c19e413f899a 0xafe15f84c286eb 0x84a274c565000d) (w 0xd34072400d801a 0xefe0d383be8a4b 0xe5427784cd0789 0x9941338167089e)) (q (w 0xe541e2416783e6 0x4fe27784cd027e 0x83c17683510a01 0x4fc22784770a6e) (w 0x8041c1826503e6 0x4fe0f9813e872b 0xa2a1e2c50f00a9 0x1344267850f0682)))))))) (q (q (q (q (q (q (q (w 0x79408480f08517 0xa2c23483c681e3 0xa9a084c2650402 0x7961448279063a) (w 0x2c417080f10a25 0x12240cc81e5096a 0xe1c0af8393027a 0x94c10b40b1895a)) (q (w 0x12bc08480b081e3 0x11a41fe83c48163 0x42605c833508e6 0xd841cf81c30795) (w 0x4f4244819909ea 0x79605884b90706 0x140210bc3670851 0xa2e1c183590632))) (q (q (w 0xee403084bb05ae 0x18425d850b073e 0x2c40f284c10706 0xe4c19382a68163) (w 0x64c077822706f6 0x352077c4ab02c2 0x114c266843108f6 0x9e407740d5889e)) (q (w 0x2c625780b10512 0x6d40f481870241 0x6e2077c1bd014e 0x14840f141e5869a) (w 0x79427a4227876e 0xf5c23d805483cb 0x79a193c0b90832 0x47c2ab41e7836e)))) (q (q (q (w 0x6b419381ee8683 0x16821b3c4ad06c3 0x6860c681a106b6 0xfc40ec849d0a7d) (w 0x8041f3437b835a 0x10b410182ca878b 0x9940f98167027e 0xe5425c413f8296)) (q (w 0x12ac09f80b106ce 0x59e0e28096827f 0x5a2101c3090651 0xa841544169862e) (w 0x34603680d08553 0xa0202ac0b900a9 0x156c16d82a506f2 0xb0428184a88597))) (q (q (w 0xf1425a4367855e 0xeec1d1852486f3 0x1520c6c18d0772 0x56a1cac50f07ae) (w 0x24a0adc37706fe 0x6fa049c1c50ae2 0x27425441bf855e 0x12e41bc84ac86ef)) (q (w 0x9e415381050162 0x162058c13f0512 0x16607e80d105f6 0x4fc1cf836701f9) (w 0x62c23240b18162 0xc640e8835e81a3 0x2c605884b48317 0x7140aa80c30615))))) (q (q (q (q (w 0x4d4085815900d2 0x4fc132838702ba 0x67c044849485f7 0xbec256408985c2) (w 0x12e402c84a885c3 0x2c4132808905c2 0x6fc07e4059827e 0x166058813f00b2)) (q (w 0x22616882ff0655 0x142058c15f0725 0x4fe02380970482 0x6fe16982e30441) (w 0x5be0b7817b0809 0xa3c198822b0441 0xc7415c80898112 0x45c06e417b85b6))) (q (q (w 0x9060d085088457 0x19e1ea83ef00cd 0x14a2146c26d0519 0x12a147c1b3018a) (w 0x1b424740438086 0x7ae0f584388097 0x79a15cc54d0871 0xee41dd83a3069a)) (q (w 0xb860b584c883cf 0x25a17dc25109fd 0x11409f80910556 0x65c0dc8248812f) (w 0x88209fc38303ca 0x3e422c85590622 0xe0c2cd84dd073e 0x6e6145822081f3)))) (q (q (q (w 0x3e626e80f905a6 0x149a0f2c5ad076d 0xfac26784c906e6 0xa12124c47308d2) (w 0x55e0aa81570186 0x100c08c803507b5 0x12c14780eb0362 0x42429480d904e6)) (q (w 0x32c00781c1064e 0x74c25c80b90256 0x28c0cc81e6806b 0xfac170404b85ce) (w 0x4a41bf843503ca 0x94c1008157042a 0x6f407784a70a3a 0x12b417a838702be))) (q (q (w 0x150201ac0350972 0x53a077c42708ea 0x3e425c408f811e 0x7960ce81c48333) (w 0x48c2da837f044d 0x12bc0c9816101a2 0xdf42e383b481a3 0x2e426682db03d6)) (q (w 0x7ae12d822083cf 0x22616d81e10111 0x402113c0cb084d 0x11b421341018176) (w 0x804267850f0522 0x136c1a5822084e7 0xe1c058428589b2 0x5ee152817a8163)))))) (q (q (q (q (q (w 0x12f40f38477044d 0x2c4256417b82f6 0xa3e15284af0517 0xb2c0bd8161095d) (w 0xdf4245417b851e 0x22616d80890772 0x74c165814b02c5 0x4b409780c68297)) (q (w 0x14740a080b701b2 0x92c239804d07d6 0x2400b801b02d6 0x8cc1dc8329066a) (w 0xdf412a834306d6 0x16e414284db050e 0xfd405c82a505b6 0x954101400983ce))) (q (q (w 0x2a026c2db050a 0xba2005c3fd0196 0xb1419240b782de 0x44c0ed40c784a2) (w 0x2dc097c1ab0227 0x6ae01c822a816f 0x44a0edc5a50769 0x47c0724113835e)) (q (w 0x12a404d84a681cb 0x80e14683e083cf 0x25a115c3730991 0x40c11e4097823e) (w 0x40e10784270802 0xab2119c26d0001 0xdc119423d84e2 0x37426182910042)))) (q (q (q (w 0x133c287817503aa 0x11cc234824907fa 0x37617a82010172 0x115c1a983490b6d) (w 0xfe429382bf056a 0x8ce04e82f50402 0x8e4212826b0691 0x12ba119c09d0466)) (q (w 0x4fc1b14035806a 0x12d407c8034827f 0xf1425c40358956 0x8e601a80f9096a) (w 0x12a411081770465 0xabc17382d305c6 0xd0c0f681f103b6 0xbd406e8335066e))) (q (q (w 0x12d41d484b90172 0x12ac11c803501f2 0xd4004817a806b 0x12f40a5851881bb) (w 0x37415282cb0112 0xabc0f24035806a 0x55c139845b0642 0x14642568135070e)) (q (w 0x2740cc82f507ce 0x4f406884b50952 0xd601a80f70402 0xd4026c2a50099) (w 0x2260af83ec806b 0x19a062c0c50191 0xf6c21d82b70576 0x6cc067837480cf))))) (q (q (q (q (w 0x11ac0c181228193 0x6ea067c5610ad2 0xb4419483a105a2 0x2ac0af819481a3) (w 0x3de0f083ba81bb 0x12ca0a5c1f30665 0x2e4249417780b2 0x60e180825682f7)) (q (w 0x8f2068c2fd01a1 0x914149419585aa 0x6ee0de81568333 0x76e0f78587044d) (w 0x8ec0f0c1ff0421 0x7be02d850483cb 0xa7204dc09b0b3d 0xf3c1be8359041a))) (q (q (w 0x8320f8c389079a 0xe542084211847e 0xc0c2a542338816 0x8ee116832a8473) (w 0x24a11ec2cf0655 0x5842a9423f80f2 0x9261528514848b 0x822016c2fd0059)) (q (w 0x92e1d5820986de 0x7ee11881fb0505 0x1322118c4d3075d 0x95620684d30a8a) (w 0xcda118c40d0461 0xb0c1924257899a 0x46c0c2427184a2 0x32c100808e8237)))) (q (q (q (w 0x9bc00e83dc811f 0xb9416a8220803b 0xa0e16c85be84e7 0x53a091c4650245) (w 0xa1609580cb064e 0x4ae09582330991 0x8ce10d821f05d5 0x1052143c3c3090d)) (q (w 0x7f41f9829509a2 0x11c2146c57f01b6 0x1234143428f88c6 0x121c23f841d0196) (w 0xa560568548850f 0x7a2102c2050425 0x1e404442ab814e 0x4740c24089870e))) (q (q (w 0x28e29c80a30ad2 0x46e289811b0369 0x83203fc07f0109 0xa72027c04f045e) (w 0xa4a08ec079071a 0x6161c282a104de 0xd6418983890a01 0x8be050823e836b)) (q (w 0x10ea037c06f04f9 0xbd41a984c309ca 0xab608b857e847f 0x135215ac2b10501) (w 0x8411f42b7813a 0x130c14881f704d6 0xfa423c859d066e 0xbd425084a3099a))))))) (q (q (q (q (q (q (w 0x3215dc3c10402 0x7c135823f03ee 0x130c10782910b3a 0xbd410082bb084e) (w 0x10bc1f484a1099a 0x12c2006c4a308f2 0x89427d401f82ee 0x7740ec83b301fe)) (q (w 0x60a046c08d0732 0x87418d40b38166 0xe2411c40ff8436 0x75c07583ac82ef) (w 0x9d401640eb82fa 0x24e0508092805b 0x15d20bec1f304ad 0x38a0c1c38b038e))) (q (q (w 0x94415e40e381c2 0xc1411d856a838f 0x7de180843c83af 0xcba10dc2ff0479) (w 0x108a10ec32b045a 0xc441e64225822e 0x494072422d874a 0x8e6182832881cb)) (q (w 0x71a11dc26f0b01 0x11420e3c40908ba 0x151a0ffc24f03fe 0x93c191423d807e) (w 0x5fc0468324847f 0x165c19f408d858e 0x53e1b98263029e 0xa2046c09d0119)))) (q (q (q (w 0x64c0914029848e 0x91e28f84aa8247 0x3ea0c9c1930955 0x3426540fb816a) (w 0x95e0f6852a801b 0x1122131c31709d5 0xa8c068426b8586 0x97612e833081a3)) (q (w 0x2c215dc15f095d 0xabc12a40b1854a 0x9cc14042b98572 0x3c40be842c857b) (w 0xb0e0348242857f 0xb160a4816b07c9 0x25602281d10129 0x254042803f026d))) (q (q (w 0x746057825c810b 0x138212ec3730a35 0xcd2167c1ad072e 0x5e40a0841108de) (w 0xb461c2855e8283 0x4a0e8c2df03a1 0x5a425540e581ca 0x6460c884aa82d3)) (q (w 0x12aa169c161093d 0x50c255416182c2 0x144009803a8287 0x12401382108027) (w 0x9e014803f0a86 0x8fa014c31707a5 0xc34027403b85e6 0xa8411d4049843e))))) (q (q (q (q (w 0x1460e7822c809f 0x12aa0cdc19b0955 0x51425540bf817e 0x84626384aa828b) (w 0x12aa0aec15d0955 0x4d42554147828e 0x58e09e8162826b 0x12aa0cfc19f0955)) (q (w 0x624255410b8216 0x8b626284aa8313 0x12aa0acc1590955 0x15c25540f381e6) (w 0x5260a484aa80af 0x12aa11dc5950955 0x14f425542d58b1a 0x43e08784aa85c3))) (q (q (w 0x12aa172c3d10955 0x67425541c98392 0x3d607a84aa833b 0x12220c7c18f0955) (w 0x4dc255413d827a 0xba619684aa826f 0x12aa067c0cf0955 0x414255410d821a)) (q (w 0x91612284aa820b 0x12aa175c5510955 0xb1425541238246 0x21604284aa858b) (w 0x622169c2d30955 0xada042c085012a 0xc341e4409586de 0x12da15bc389074a)))) (q (q (q (w 0x984009405980b2 0x33e05580ce8027 0x51a086c15d0219 0x83205fc19b017e) (w 0xe1415182d1005a 0xb6c0fc402d843e 0x7cc0bd41478156 0x12c415180b30a3a)) (q (w 0x7a059c147003e 0x88201ac4b3006a 0x3dc19841478166 0x7ac0a382dd0696) (w 0xd4151855301a2 0x4f425840358166 0x136026801e8167 0x162014c3890051))) (q (q (w 0xe411240d181d2 0x3de09082aa81d3 0x9da011c0230425 0x7cc15f41218b0e) (w 0x7242d38136828f 0x32c1fd417b8682 0x7e605c81468337 0x3c234850f00a9)) (q (w 0x4542034055878e 0x5b40ec81dd0352 0x9cc04341138226 0x57412440878632) (w 0x50c07183a682db 0xddc25a41a9826a 0x8361c3810a83bb 0x12d2012c0250085)))))) (q (q (q (q (q (w 0x16a40aa4043813e 0xf40e28189002a 0xe1c0ac8143028a 0x1d40388135000e) (w 0x26402184a7041a 0x1d40838012802b 0xe1c0aa4013808a 0x4e09a81cb0026)) (q (w 0x54009813505c1 0x173c06b40138132 0x2d40aa81170186 0x12cc0ac822d038a) (w 0x4d4253838700f2 0x832009c20d0026 0xe04279401580ea 0x3cc0d4407180f2))) (q (q (w 0x1d61c381350596 0x7c0d480e305d1 0x4d4038814300ea 0xe1c00a81dd03a6) (w 0x1da009c15d0026 0xe2c0284015862a 0x10e02184a6803f 0x4fa024c3890091)) (q (w 0x2b408d40518706 0x1d61aa80c880e3 0xda203bc15f0959 0x28404240c9871e) (w 0x99406a8266810b 0x14442e240d583e6 0x15540aa40d7884e 0x148c11840f38716)))) (q (q (q (w 0x2fe1bf80be820f 0x844175818b026d 0xcc01180d88237 0x882011c42d07ea) (w 0xa8c10e856d005a 0x4fe15181f6826f 0x16aa06ec0dd0959 0x58428a415f8b46)) (q (w 0x3b401c81188313 0x704084800f01b2 0x3e06580b90256 0x1ee274807b000d) (w 0x13f200ec01d0459 0xc2c0418b82c6 0x9bc0af41a984de 0x5e00b854e82bf))) (q (q (w 0x75423f83fd0a61 0x32c0ed82270256 0x10cc0f2806683ab 0xefc0a640678a1e) (w 0x15ca08ac1150af2 0xcd20a6c1af06aa 0xd1c28b8347017a 0x15b411040bd8302)) (q (w 0x6be0eb821b0303 0x6ba0ebc29f0156 0xc2411041af853e 0x17040cc41dd8436) (w 0xe241e683cf06fa 0x4e00984ac8333 0x7de0e183170331 0x60a06ec0dd096d))))) (q (q (q (q (w 0x8841dd830d069a 0x9040d081b505ae 0x8820c1c4ad096e 0x20404241a1856e) (w 0xe9411040858622 0xc0c1c48307079a 0x8360bc840e836b 0xae017802b0539)) (q (w 0x882013c0270239 0xc540b3402f84b2 0x1e412c8047047a 0x2e40be411d8142) (w 0xcc06680d882cf 0x93c1a9827e8423 0x88c110421d85ee 0xdf4015815a843f))) (q (q (w 0x1e42ac83cd03e2 0x12c2015c385039e 0x9bc15a415b8b26 0x56e157815a83e3) (w 0x592015c3170055 0x143c219802303ca 0x14ac2348471099a 0x8e0ad80b904f6)) (q (w 0x8ba0adc02d03d5 0x28413a830f004e 0x8e01184b4804f 0xc0c194843d02b5) (w 0x8e20b2c2a302b7 0x4fc016822104b6 0x79602a8076827f 0x7ae084850d0255)))) (q (q (q (w 0x4fa112c4f90961 0x8e15780230546 0x78209fc3130b75 0x5400341e1849e) (w 0xa141618220802b 0x12dc0f584d905c6 0x7ae150826f070a 0xe5c0b98075001d)) (q (w 0x3e0f584b90256 0x3c25c80550961 0x3c150828a801f 0x129c038813c80eb) (w 0x12c425681f903ca 0x3e00780750972 0x12a2038c1d70969 0x79403084ad014a))) (q (q (w 0x12e425a84b100aa 0x3e257800f00e2 0x15600782a103ed 0x2b425680770a25) (w 0x129c09e800b024e 0x59c0fc847308ee 0x15602a84b1078e 0x4dc0cc81df0aa5)) (q (w 0x15425a82a30606 0x54c14c400f801e 0x58c2c28441027e 0x9bc15084410092) (w 0x3e00784ae80ab 0xc3c01381250125 0x18617884fa804f 0x62c0d4807902bd))))))))) (q (q (q (q (q (q (q (w 0x3c15081d3070a 0x9c10f843a80e3 0x4f40f78079023a 0x12c40f981e100fa) (w 0x7440578180804f 0x12d4151802d0166 0x6ac10884a7004e 0x11c41fe84330896)) (q (w 0xd841e384ad08e6 0x12e405c80710962 0x74c02a4027801e 0x14ec0bc822a80ab) (w 0xfac005844b0306 0x4f4239847108ee 0x15425883c702ce 0x2e011800f004e))) (q (q (w 0xe410084430b65 0x94c22f400f84a6 0x862013c0390047 0x44c06381390076) (w 0xee04e841f08b6 0x9a02ac1cb012d 0x2542784027813e 0x66a038c09d058e)) (q (w 0xd406e40758402 0x2c42564035896e 0x7742b1822080ef 0x1f615282830436) (w 0x6cc08c40958152 0x76c0e080ed0362 0x12cc095800f0212 0x8c25340978016)))) (q (q (q (w 0x4ec07b81e70a3a 0xaec0de80a302ae 0xbd404b84ad070e 0x12e4257800b0966) (w 0x9b402e80008047 0x143c29382910042 0x80417a803b099e 0x600584b3078a)) (q (w 0x11342d880c30221 0x30c1ec403b8402 0x20411080ef06ba 0x15404880ff0062) (w 0x11401d80690126 0x63407081cb023e 0x425482e70142 0x129c1e284ad063a))) (q (q (w 0x2c25982f5004e 0xacc26f839c8003 0x132410683450816 0x2c25982f50282) (w 0xee05c839702f2 0x149c1358255089d 0x2f401d8373025a 0xe5c0bc800b0966)) (q (w 0x8041e0835306aa 0x425b800b0966 0x625c80230962 0x129c240816b0255) (w 0x12bc00584b3001e 0x83c2e4831e801f 0x10ac218850f08c2 0x129c1638253042a))))) (q (q (q (q (w 0x28c05384a90a3a 0x7a4011c0990402 0x6f40288217096e 0x12bc00784ad0576) (w 0x41c1800b0966 0x2c0ea84b2801f 0x137400f81b88077 0x41a022c03b095a)) (q (w 0xdf423b843903da 0xbbc17983cd0206 0xef400584b305da 0x3ca028c0b90706) (w 0x30c1a882b90722 0xa4422685b1089e 0x73c00584b30402 0x11bc12b823680ab))) (q (q (w 0x13240a084110686 0x34a02ec1790172 0x17409485c3004a 0x1042cc805500d2) (w 0x12a412f80a104e6 0x1440138071094e 0x7c2ac82210446 0x2c2598201039e)) (q (w 0x12dc0bc803b095a 0x12c40078001008a 0xd400484ae8003 0x12ba004c4b5096e) (w 0x754007c07d0156 0x129a00fc00b0966 0xae41fa81ab012a 0x12bc0bc82a50172)))) (q (q (q (w 0x12d4004801f00ee 0x19a000c4b10002 0x35c2348471019a 0xf1c164805b00c6) (w 0x16407e81f30172 0x600584b30002 0x61c0cb81b701ed 0x8fc21b40098aba)) (q (w 0x27406381390b1e 0x7e01982048017 0x1d2012c001019d 0x9e1298039022e) (w 0xa0402b801504e5 0x115200ac00104de 0x804065808f06e6 0x36400882128067))) (q (q (w 0x4621583f3006e 0xdcc099802100dd 0x111c28d81510736 0x125c20e850f09be) (w 0x860d6849b0922 0xd604e800b016d 0xa6a01bc09f01d1 0xe601c811707ee)) (q (w 0xee00080a102f5 0x10841f884ef0a69 0x11602c84b28083 0x50a028c0010289) (w 0x40b040558002 0x176000813480b7 0x67a031c0010325 0x408540678002)))))) (q (q (q (q (q (w 0x1d6000851880df 0x91a03bc0010459 0x40ac40818002 0x15e0008056811f) (w 0x5a2048c0010291 0x411d40938002 0x25e00082d4812b 0xb9204fc00105c1)) (q (w 0x40e440a38002 0x29e000819c814b 0x192055c00101e9 0x40c740658002) (w 0x2be0008484815b 0x432058c00109d9 0x408240b38002 0x2f600082448173))) (q (q (w 0x48a061c00105d5 0x416240c78002 0x33e000815c819b 0x43a06cc00105a5) (w 0x40c840dd8002 0x3b6000816c81c3 0x46a077c0010311 0x400e40f38002)) (q (w 0x2fe00080be803b 0x212009c0010025 0x16c01240018002 0x21604581b4804b) (w 0xdd41b885890679 0x3d605e84ae8117 0x10da069c0e301a5 0x5bc1b7845d03ea)))) (q (q (q (w 0x1cc1bd852d0642 0x972039c2c1035a 0x119c22e81f5083a 0x102005c00b0b1e) (w 0x1cc00580b702de 0xa1c065821d06aa 0x2e16081f3035a 0xdcc13480c5082d)) (q (w 0x5f413e83990176 0x13dc25084ef09a6 0x1061cb81f3035a 0x9c2039c06900dd) (w 0xaa205bc59d051e 0x12b2062c5930466 0x12bc25b84a9059e 0x10c07484a681c7))) (q (q (w 0x12b42c181ad0196 0x7400b801b095e 0xa040278591057a 0x5e150826f0a0e) (w 0x1ea00dc0cf01c5 0xa841c2805d003a 0xa84002801b01c6 0x118c20f8034800b)) (q (w 0x1a40a8841b09a2 0x32c0f881bf0486 0x1d425784a9035a 0xe4c150826f070a) (w 0xa841c28017000a 0x1402d8440800b 0x7f40908150800b 0x32c14b829300d2))))) (q (q (q (q (w 0x1041a28060802f 0xe5c19c824b0732 0x7cc11284b70042 0x32c045835306aa) (w 0x1fc072401b835a 0x82c0508007007a 0x15c18a8047049a 0x254055822104b2)) (q (w 0x129c045835100ce 0x1e0d680cb006e 0x1c25483770015 0x12b425884af0036) (w 0x6a00ec005019e 0x1ba003c4b1000e 0x12b41c2801b80f2 0x12bc002801d000e))) (q (q (w 0x2c00d84ac800f 0x12bc1bb84b10952 0x141c2801d000e 0x3c4048842c800f) (w 0x12c414a81f3094e 0x129a005c0e100b6 0x6e21680f101ba 0x6a00ec1f3019a)) (q (w 0x7425b80630122 0x1c02d84b103e6 0x1625984b5000a 0x302003c1a50019) (w 0x29c0e2400d811e 0x5d422d8321055e 0x1741c38157034a 0xf1403a84ad0026)))) (q (q (q (w 0x12bc00282f5096e 0x6e1e280048027 0x1741c3800702ad 0xbd400d8075095a) (w 0x862003c013000a 0xbec08082f90406 0x10ac234844d0a5e 0x89c22180cb08fa)) (q (w 0x12ba009c20105ea 0x242534007800e 0x6940ba845b0136 0x12c06384a903c6) (w 0x12c402d82f500c6 0xd4c009400981a2 0x2600484b70782 0x12b402e83870375))) (q (q (w 0x1402d82f50012 0xa32002c4b5000e 0x2a4253851d022e 0x12b40658305026e) (w 0x12b40d682a30172 0x1425982a30172 0x1c07a84b2800f 0x340284007800a)) (q (w 0x13dc0a681308013 0xe5c2ce80eb0a36 0x107426684d3094a 0x11dc23d84b70346) (w 0x32c0d6804d08fe 0x1c14484ad044e 0x3c002400d800a 0xb3405d80648027))))))) (q (q (q (q (q (w 0x6e06a80fd01ae 0x32c00984b100b2 0x36003800d095a 0x33c1c3807301a9) (w 0x33c2ad84b1000e 0x160068387000a 0x28c0aa80d300a9 0x1e1c380cf00ba)) (q (w 0x360b881a703b1 0x4e179820700e1 0x68c26984630119 0x40c23f847708fa) (w 0x27400982ef016e 0x4e002820100e2 0x160427380f30b09 0xcec137804903f6))) (q (q (w 0x7625883830966 0xba010c0b50185 0x284052803b00a6 0x21a01ac195005f) (w 0x1bc0e683ff0032 0xe0c03b809f0012 0x1a004c0cf00ba 0x1e0598009039e)) (q (w 0x612004c0050971 0xc5c05f80030192 0xac400e8029002a 0x36a001c0f90966) (w 0x441ef8031022a 0x1ac01a841d07fa 0x129c23f850f00da 0x9c11382010066)))) (q (q (q (w 0x12d425680cb0006 0x4618b80c48007 0x12a400880130965 0x3e425b8003096a) (w 0x74c00480070012 0xcec0e180228007 0x12bc06c80ef00b6 0xc00484b50162)) (q (w 0x212001c4b1000a 0x5dc0ad81af05b2 0xab2003c4b30562 0x1f405484a70a3a) (w 0x12c400384ad0402 0x12c2003c0030012 0xc003800901da 0x1c00784b0800f))) (q (q (w 0x1e13c80038006 0x143c277814f0a75 0x32c20f842109a2 0xd5c222400f8006) (w 0x37c27d848309c6 0x71c0ff800d025e 0x36001800503e6 0xc41a780fb0925)) (q (w 0xfc2b7802f0442 0x25c00080a1014a 0x39c00683770052 0xe4253800f0052) (w 0x12b411281f30196 0x1c00184b5096e 0x24c0158317070a 0x69400b40018012))))) (q (q (q (q (w 0x12ba006c3cf09ae 0x5fc25440018002 0x88420f82df03b2 0x341a88359046a) (w 0xe1403a83030196 0x4dc04c802d0b96 0xc0c0cc81a502ca 0x404984b70546)) (q (w 0x12cc000c4af0012 0xc065801a801b 0x4022800d001f 0x17420940018006) (w 0x1d425684b901aa 0x14001800d0002 0x9641b281a08003 0x24423b400d84be))) (q (q (w 0xd441ad84870102 0x94411440118002 0xec402f8083087e 0x12640f0801f0a76) (w 0x11c4237842d0896 0x7cc0a5820907c6 0x8413140138006 0xdb400684a7028e)) (q (w 0x12a400880130686 0x3c259800b042e 0x8941c1805b03e6 0x2405780ad096a) (w 0x1400380030002 0x2f400784b28007 0x140008003015e 0x12fc02e80888007)))) (q (w 0xc00280010966 0x1401584ac800b 0x22001c0030966 0xc14482a701de) (w 0x2001c0070002 0x3004a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2756142 : (runProg 5 (evenMask 217) (s2756142,get4 s2756142 0) p2756142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  intro h10 h12 h15 h28 h36 h44 h58 h59 h64 h76 h79 h116 h120 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u20 := (R (R (R Z3922 u12 12) u76 76) u84 84)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u51 := (R (R (R Z3933 u12 12) u76 76) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2756142 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u51 (R u36 Z1773 36) 51),Z3519,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z648 79),(R (R Z2166 u74 74) u122 122),Z3810,(R u79 Z648 79)⟩,⟨(R u21 Z1133 21),Z2413,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1518,(R u121 Z2944 121),Z1518,Z1518⟩⟩,⟨⟨(R u1 Z103 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3615,(R u1 Z103 1)⟩,⟨(R u79 Z805 79),(R u124 Z2252 124),Z3882,(R u79 Z805 79)⟩,⟨Z1222,(R (R Z2458 u44 44) u64 64),Z1222,Z1222⟩,⟨Z1546,(R u121 Z3137 121),Z1546,Z1546⟩⟩,⟨⟨Z288,(R u101 Z1986 101),Z3677,Z288⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2342,Z4078,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R u51 Z2619 51) u52 52) u59 59),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1588,(R (R Z3232 u59 59) u64 64),Z1588,Z1588⟩⟩,⟨⟨(R u10 Z478 10),(R u120 Z2057 120),Z3761,(R u10 Z478 10)⟩,⟨(R u85 Z1060 85),Z2371,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u124 Z1433 124),(R u120 (R u116 Z2886 116) 120),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z1644,Z3327,Z1644,Z1644⟩⟩⟩,⟨⟨⟨Z35,(R u51 Z1785 51),Z3545,Z35⟩,⟨(R Z723 u74 74),Z2170,Z3854,(R Z723 u74 74)⟩,⟨(R u85 Z1157 85),(R u79 Z2417 79),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1532,(R u121 Z3037 121),Z1532,Z1532⟩⟩,⟨⟨(R u65 Z127 65),Z1931,Z3620,(R u65 Z127 65)⟩,⟨(R u79 Z812 79),(R u101 Z2304 101),(R (R Z3918 u12 12) u76 76),(R u79 Z812 79)⟩,⟨Z1235,(R Z2482 u128 128),Z1235,Z1235⟩,⟨Z1557,Z3158,Z1557,Z1557⟩⟩,⟨⟨Z400,(R u101 Z1998 101),Z3712,Z400⟩,⟨(R u20 Z944 20),Z2346,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z2777 u53 53) u56 56),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u79 Z1595 79),(R Z3258 u128 128),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨Z512,(R u57 Z2074 57),Z3775,Z512⟩,⟨(R u21 Z1078 21),Z2375,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1496,(R u120 (R u116 Z2897 116) 120),Z1496,Z1496⟩,⟨(R Z1657 u128 128),Z3337,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3568,(R u1 Z45 1)⟩,⟨(R u79 Z771 79),(R (R Z2195 u44 44) u59 59),Z3873,(R u79 Z771 79)⟩,⟨Z1180,(R u79 Z2424 79),Z1180,Z1180⟩,⟨Z1538,(R u124 (R u116 Z3098 116) 124),Z1538,Z1538⟩⟩,⟨⟨Z141,(R u101 Z1936 101),Z3656,Z141⟩,⟨Z819,Z2330,(R (R Z3929 u12 12) u76 76),Z819⟩,⟨(R u57 Z1248 57),(R Z2487 u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1566,(R Z3183 u58 58),Z1566,Z1566⟩⟩,⟨⟨Z404,(R u36 Z2022 36),Z3719,Z404⟩,⟨(R u51 Z956 51),Z2358,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2806,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u79 Z1599 79),(R Z3262 u128 128),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u79 Z550 79),(R u121 Z2096 121),Z3782,(R u79 Z550 79)⟩,⟨(R u85 Z1106 85),Z2385,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1504,(R u57 Z2925 57),Z1504,Z1504⟩,⟨(R u50 (R u36 Z1724 36) 50),Z3424,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3577,(R u65 Z67 65)⟩,⟨Z777,Z2220,Z3877,Z777⟩,⟨(R Z1206 u56 56),(R u79 Z2428 79),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1542,(R u57 Z3112 57),Z1542,Z1542⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1958,Z3663,(R u36 (R u20 Z160 20) 36)⟩,⟨(R u50 (R u20 Z898 20) 50),Z2336,(R (R Z3939 u12 12) u76 76),(R u50 (R u20 Z898 20) 50)⟩,⟨(R u121 Z1271 121),(R (R (R u50 Z2567 50) u52 52) u58 58),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1583,(R (R Z3207 u122 122) u128 128),Z1583,Z1583⟩⟩,⟨⟨(R u10 Z466 10),(R u120 Z2047 120),Z3756,(R u10 Z466 10)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2366,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨Z1391,(R u120 Z2840 120),Z1391,Z1391⟩,⟨(R (R Z1629 u28 28) u64 64),Z3319,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z2117,Z3787,(R u79 Z557 79)⟩,⟨(R u85 Z1111 85),Z2394,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1513,(R u121 Z2937 121),Z1513,Z1513⟩,⟨(R u50 Z1729 50),Z3512,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1774 36),Z3521,(R u65 Z19 65)⟩,⟨(R u10 Z688 10),(R (R Z2167 u74 74) u122 122),Z3820,(R u10 Z688 10)⟩,⟨(R u21 Z1142 21),Z2414,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1527,(R u124 (R u121 Z3026 121) 124),Z1527,Z1527⟩⟩,⟨⟨(R u1 Z104 1),Z1905,Z3616,(R u1 Z104 1)⟩,⟨(R u79 Z806 79),(R u124 Z2255 124),Z3883,(R u79 Z806 79)⟩,⟨(R u120 Z1223 120),(R (R Z2460 u44 44) u64 64),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1550,(R u121 Z3138 121),Z1550,Z1550⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1995 101),Z3707,(R u79 Z331 79)⟩,⟨Z936,Z2343,Z936,Z936⟩,⟨(R (R Z1337 u74 74) u122 122),Z2753,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u79 Z1589 79),(R (R Z3233 u59 59) u64 64),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u10 Z479 10),Z2064,Z3762,(R u10 Z479 10)⟩,⟨(R u85 Z1066 85),Z2372,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1441 u76 76) u84 84),(R u120 Z2889 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z1654 u128 128),Z3328,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1809,Z3563,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u79 Z756 79),(R (R Z2191 u44 44) u59 59),Z3861,(R u79 Z756 79)⟩,⟨(R u85 Z1166 85),(R u79 Z2418 79),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1533,(R u121 Z3038 121),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1932 101),Z3652,(R u65 Z128 65)⟩,⟨(R u79 Z813 79),(R u101 Z2317 101),(R (R Z3923 u12 12) u76 76),(R u79 Z813 79)⟩,⟨(R u57 Z1239 57),(R Z2484 u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1558,(R (R Z3179 u58 58) u64 64),Z1558,Z1558⟩⟩,⟨⟨Z401,(R u101 Z1999 101),Z3713,Z401⟩,⟨(R u51 (R u20 Z945 20) 51),Z2347,(R u51 (R u20 Z945 20) 51),(R u51 (R u20 Z945 20) 51)⟩,⟨Z1341,(R u120 Z2793 120),Z1341,Z1341⟩,⟨(R u79 Z1596 79),(R Z3259 u128 128),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨Z528,(R u57 Z2076 57),Z3776,Z528⟩,⟨(R u21 Z1080 21),Z2379,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1500,(R u120 (R u116 Z2898 116) 120),Z1500,Z1500⟩,⟨(R Z1658 u128 128),Z3339,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3570,(R u65 Z62 65)⟩,⟨(R u79 Z773 79),Z2217,Z3874,(R u79 Z773 79)⟩,⟨(R u20 Z1187 20),Z2425,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1539,(R (R u124 (R Z3101 u122 122) 124) u128 128),Z1539,Z1539⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u101 Z1937 101),Z3658,(R u36 (R u20 Z151 20) 36)⟩,⟨Z823,Z2332,(R (R Z3930 u12 12) u76 76),Z823⟩,⟨(R u57 Z1251 57),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1571,(R (R Z3184 u58 58) u64 64),Z1571,Z1571⟩⟩,⟨⟨Z405,(R u36 Z2029 36),Z3721,Z405⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2361,(R (R (R Z985 u81 81) u84 84) u115 115),(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨Z1373,(R u51 Z2823 51),Z1373,Z1373⟩,⟨Z1606,Z3263,Z1606,Z1606⟩⟩,⟨⟨(R u79 Z551 79),(R u121 Z2100 121),Z3783,(R u79 Z551 79)⟩,⟨(R u85 Z1107 85),Z2387,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1507,(R u57 Z2928 57),Z1507,Z1507⟩,⟨(R u50 (R u36 Z1726 36) 50),Z3508,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1889 101),Z3578,(R u65 Z68 65)⟩,⟨Z792,Z2221,Z3879,Z792⟩,⟨Z1216,Z2429,Z1216,Z1216⟩,⟨Z1543,(R u57 Z3117 57),Z1543,Z1543⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u37 Z1959 37),Z3665,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u50 (R u20 Z899 20) 50),Z2339,Z3946,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u121 Z1274 121),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1584,(R (R Z3210 u122 122) u128 128),Z1584,Z1584⟩⟩,⟨⟨(R u10 Z469 10),(R u120 Z2051 120),Z3758,(R u10 Z469 10)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2367,(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨Z1393,(R u120 Z2841 120),Z1393,Z1393⟩,⟨(R (R Z1631 u28 28) u64 64),Z3321,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z558,(R u10 Z2135 10),Z3789,Z558⟩,⟨Z1128,Z2399,Z1128,Z1128⟩,⟨Z1514,(R u121 Z2938 121),Z1514,Z1514⟩,⟨(R (R (R Z1761 u97 97) u100 100) u114 114),Z3514,(R (R (R Z1761 u97 97) u100 100) u114 114),(R (R (R Z1761 u97 97) u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 (R u36 Z1775 36) 51),Z3524,(R u65 Z21 65)⟩,⟨(R Z718 u74 74),(R (R Z2168 u74 74) u122 122),Z3830,(R Z718 u74 74)⟩,⟨(R u21 Z1144 21),(R u79 Z2415 79),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1529,(R u124 (R u121 Z3028 121) 124),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1908 37),Z3618,(R u65 Z117 65)⟩,⟨(R u79 Z807 79),(R u124 Z2261 124),Z3884,(R u79 Z807 79)⟩,⟨(R u120 Z1224 120),(R (R Z2461 u44 44) u64 64),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1553,(R u121 Z3143 121),Z1553,Z1553⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1996 101),Z3708,(R u79 Z334 79)⟩,⟨(R u20 Z941 20),Z2344,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u50 Z2770 50),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u79 Z1591 79),(R (R Z3234 u59 59) u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R u57 Z2067 57),Z3763,(R (R u10 Z480 10) u12 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2373,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),(R u120 (R u116 Z2891 116) 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z1655 u128 128),Z3331,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1814 u97 97) u100 100) u115 115),Z3564,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R (R Z2193 u44 44) u59 59),Z3866,(R u79 Z757 79)⟩,⟨(R u85 Z1168 85),Z2420,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1536,(R u121 Z3041 121),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1933 101),Z3653,(R u65 Z129 65)⟩,⟨Z817,Z2325,(R (R Z3924 u12 12) u76 76),Z817⟩,⟨(R u57 Z1242 57),(R Z2485 u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1560,(R (R Z3180 u58 58) u64 64),Z1560,Z1560⟩⟩,⟨⟨Z402,Z2009,Z3716,Z402⟩,⟨(R u51 (R u20 Z946 20) 51),Z2348,(R u51 (R u20 Z946 20) 51),(R u51 (R u20 Z946 20) 51)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2794 120),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1597,(R Z3260 u128 128),Z1597,Z1597⟩⟩,⟨⟨Z532,(R u57 Z2080 57),Z3778,Z532⟩,⟨(R u21 Z1085 21),Z2382,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1501,(R (R u120 Z2909 120) u128 128),Z1501,Z1501⟩,⟨Z1712,Z3341,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3572,(R u65 Z64 65)⟩,⟨(R u79 Z774 79),Z2218,Z3875,(R u79 Z774 79)⟩,⟨(R u20 Z1193 20),(R u79 Z2426 79),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1540,Z3105,Z1540,Z1540⟩⟩,⟨⟨(R u20 Z153 20),(R u101 Z1939 101),Z3660,(R u20 Z153 20)⟩,⟨Z883,Z2333,(R (R Z3931 u12 12) u76 76),Z883⟩,⟨(R u121 Z1265 121),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1580,(R (R Z3205 u122 122) u128 128),Z1580,Z1580⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u120 Z2045 120),Z3722,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u20 Z992 20),Z2362,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1389,(R u51 Z2824 51),Z1389,Z1389⟩,⟨Z1608,Z3317,Z1608,Z1608⟩⟩,⟨⟨(R u79 Z555 79),(R u121 Z2102 121),Z3784,(R u79 Z555 79)⟩,⟨(R u85 Z1108 85),Z2388,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1511,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z1511,Z1511⟩,⟨(R u36 Z1727 36),Z3509,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1891 101),Z3579,(R u65 Z71 65)⟩,⟨Z793,Z2222,Z3880,Z793⟩,⟨(R u120 Z1217 120),Z2435,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1544,(R u57 Z3118 57),Z1544,Z1544⟩⟩,⟨⟨Z284,(R u37 Z1961 37),Z3668,Z284⟩,⟨(R u50 Z901 50),Z2340,Z4035,(R u50 Z901 50)⟩,⟨Z1288,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z1288,Z1288⟩,⟨(R u79 Z1585 79),Z3211,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u10 Z476 10),Z2052,Z3759,(R u10 Z476 10)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2369,(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R u124 Z1424 124),(R u120 Z2842 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3322,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z2138 u44 44) u58 58),Z3791,(R u79 Z645 79)⟩,⟨(R u21 Z1130 21),Z2409,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1515,(R u121 Z2940 121),Z1515,Z1515⟩,⟨Z1765,Z3515,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u51 Z1782 51),Z3525,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z719 u74 74),(R (R Z2169 u74 74) u122 122),Z3835,(R Z719 u74 74)⟩,⟨(R u85 Z1156 85),Z2416,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1530,(R u124 (R u121 Z3029 121) 124),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1913 37),Z3619,(R u65 Z118 65)⟩,⟨(R u79 Z811 79),(R (R Z2271 u76 76) u100 100),(R (R Z3895 u12 12) u76 76),(R u79 Z811 79)⟩,⟨(R u120 Z1228 120),Z2474,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1554,(R u121 Z3144 121),Z1554,Z1554⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1997 101),Z3710,(R u79 Z335 79)⟩,⟨(R u51 (R u20 Z943 20) 51),Z2345,(R u51 (R u20 Z943 20) 51),(R u51 (R u20 Z943 20) 51)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u50 Z2771 50),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z1592,(R (R Z3236 u59 59) u64 64),Z1592,Z1592⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R u57 Z2070 57),Z3764,(R (R u10 Z481 10) u12 12)⟩,⟨Z1076,Z2374,Z1076,Z1076⟩,⟨(R u85 Z1475 85),(R u120 (R u116 Z2892 116) 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1656 u128 128),Z3333,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u36 Z1822 36),Z3566,(R u10 (R u1 Z44 1) 10)⟩,⟨(R u79 Z763 79),(R (R Z2194 u44 44) u59 59),Z3868,(R u79 Z763 79)⟩,⟨(R u85 Z1170 85),(R u79 Z2421 79),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1537,(R u124 (R u116 Z3087 116) 124),Z1537,Z1537⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1934 101),Z3654,(R u65 Z130 65)⟩,⟨Z818,Z2329,(R (R Z3925 u12 12) u76 76),Z818⟩,⟨(R u57 Z1245 57),(R Z2486 u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1562,(R (R Z3181 u58 58) u64 64),Z1562,Z1562⟩⟩,⟨⟨Z403,(R u36 Z2016 36),Z3718,Z403⟩,⟨(R u51 Z954 51),Z2356,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 Z2795 120),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u79 Z1598 79),(R Z3261 u128 128),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u121 Z2093 121),Z3780,(R (R Z533 u12 12) u15 15)⟩,⟨(R u85 Z1103 85),Z2383,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1503,(R u57 Z2924 57),Z1503,Z1503⟩,⟨(R u36 Z1723 36),Z3412,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3575,(R u65 Z65 65)⟩,⟨(R u79 Z775 79),Z2219,Z3876,(R u79 Z775 79)⟩,⟨(R u20 Z1199 20),(R u79 Z2427 79),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1541,(R u57 Z3106 57),Z1541,Z1541⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1957,Z3661,(R u36 (R u20 Z157 20) 36)⟩,⟨(R u50 (R u20 Z896 20) 50),Z2335,(R (R Z3938 u12 12) u76 76),(R u50 (R u20 Z896 20) 50)⟩,⟨(R u121 Z1268 121),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u79 Z1582 79),(R (R Z3206 u122 122) u128 128),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R Z455 u74 74),Z2046,Z3724,(R Z455 u74 74)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2365,(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨Z1390,(R (R Z2830 u53 53) u56 56),Z1390,Z1390⟩,⟨(R (R Z1628 u28 28) u64 64),Z3318,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R u121 Z2106 121),Z3786,(R u79 Z556 79)⟩,⟨(R u85 Z1109 85),Z2390,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1512,(R u121 Z2935 121),Z1512,Z1512⟩,⟨(R u50 (R u36 Z1728 36) 50),Z3510,(R u50 (R u36 Z1728 36) 50),(R u50 (R u36 Z1728 36) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1895 101),Z3614,(R u1 Z102 1)⟩,⟨Z797,Z2250,Z3881,Z797⟩,⟨(R u120 Z1218 120),(R Z2457 u44 44),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1545,(R u121 Z3132 121),Z1545,Z1545⟩⟩,⟨⟨Z287,(R u101 Z1985 101),Z3670,Z287⟩,⟨Z926,Z2341,Z4064,Z926⟩,⟨(R u10 Z1296 10),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u79 Z1587 79),Z3231,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u10 Z477 10),(R u120 Z2053 120),Z3760,(R u10 Z477 10)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2370,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u124 Z1427 124),Z2852,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z1638,Z3325,Z1638,Z1638⟩⟩,⟨⟨(R u79 Z647 79),(R Z2164 u122 122),Z3792,(R u79 Z647 79)⟩,⟨(R u21 Z1131 21),(R u79 Z2412 79),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1516,(R u121 Z2941 121),Z1516,Z1516⟩,⟨(R u51 (R u36 Z1771 36) 51),Z3517,(R u51 (R u36 Z1771 36) 51),(R u51 (R u36 Z1771 36) 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2756142 ok2756142)
