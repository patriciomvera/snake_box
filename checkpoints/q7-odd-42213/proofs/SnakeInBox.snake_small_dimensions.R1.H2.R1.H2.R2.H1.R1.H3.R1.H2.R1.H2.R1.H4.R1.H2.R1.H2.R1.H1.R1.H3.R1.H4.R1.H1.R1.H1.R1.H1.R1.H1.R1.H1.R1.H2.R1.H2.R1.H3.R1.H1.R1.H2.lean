import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 130857454854310)) (node (node (lf 84122371432581) (lf 9664225296) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 1794243) (lf 17248936145)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (lf 12953460909) (lf 6107619411) (lf 3219847)) (node (node (lf 12819112091) (lf 1597547) (lf 12819112091) (lf 12819112091)) (lf 103915996946589) (lf 123710025162959) (lf 3309875))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (lf 56628003282983) (lf 56630151012359) (lf 15638257865)) (node (node (lf 112710479093893) (lf 10201096216) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 15906480269) (lf 811091)) (node (node (lf 14429659287) (lf 100067638165556) (lf 14429659287) (lf 14429659287)) (lf 1387141674136125476) (lf 122060287959190) (lf 3293455)) (node (node (lf 999903581216882830) (lf 14362173526) (lf 999903581216882830) (lf 999903581216882830)) (lf 140200686117051) (lf 193520556818512) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 8486466157489704943750) (lf 893035)) (node (node (lf 82208726765350394861289480) (lf 10469531676) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228243471) (lf 14966972559) (lf 8255283261)) (node (node (lf 1261025489527685128) (lf 109963377180726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1531963) (lf 1117015867454570648) (lf 3244315)) (node (node (lf 15100813469) (lf 15772467302) (lf 15100813469) (lf 15100813469)) (lf 35738356260913) (lf 106993846205060452603936802) (lf 3408201))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 10403111059) (lf 12886237248) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 123709085573265) (lf 1153061708313116862)) (node (node (lf 120409073885339) (lf 12885778496) (lf 120409073885339) (lf 120409073885339)) (lf 4094124061) (lf 121510666272924) (lf 3408169)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 61029942616135) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 125907840311429) (lf 130857387475110)) (node (node (lf 110511187370117) (lf 123154966773776) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 5436448837) (lf 17248886993)) (node (node (lf 47830433718279) (lf 105564391079976) (lf 47830433718279) (lf 47830433718279)) (lf 11879653521) (lf 52232641372183) (lf 3293443)) (node (node (lf 14966841505) (lf 17047249022) (lf 14966841505) (lf 14966841505)) (lf 1564735) (lf 15101321423) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (lf 30239724199943) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 6376005711) (lf 2040037)) (node (node (lf 12282159251) (lf 109963242962996) (lf 12282159251) (lf 12282159251)) (lf 34638307680295) (lf 123709622509769) (lf 3162391)) (node (node (lf 35736342732817) (lf 125359358771296) (lf 35736342732817) (lf 35736342732817)) (lf 12953575599) (lf 193520556703776) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3424627) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 57729796874311) (lf 1941739)) (node (node (lf 114908697059465) (lf 125354795368476) (lf 114908697059465) (lf 114908697059465)) (lf 16040468655) (lf 53331750412361) (lf 208915397443644)) (node (node (lf 972865490711134344) (lf 126456051843126) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341787) (lf 6376087635) (lf 3211553)) (node (node (lf 12953329809) (lf 2031851) (lf 12953329809) (lf 12953329809)) (lf 1441187619047702560) (lf 55531981545509) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289447) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 237587) (lf 13423108168) (lf 237587) (lf 237587)) (lf 11215841098488869093392) (lf 114912724066449) (lf 141304358969537)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 4362575917) (lf 69825498701915) (lf 3522857)) (node (lf 811043) (lf 680003) (lf 56631493189671) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 1026932878448541828) (lf 57731273269289)) (node (node (lf 110512261177481) (lf 139647641436176) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 5167947789) (lf 1153052362330144944)) (node (node (lf 10256632912558071889926) (lf 117659019165736) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3959857203) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 14966546575) (lf 126457259802696) (lf 14966546575) (lf 14966546575)) (lf 69823350956087) (lf 17114587355) (lf 3408183))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 118210990497927) (lf 136904835899561)) (node (node (lf 13892722831) (lf 15771828248) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 5302181903) (lf 17249018073)) (node (node (lf 14429642887) (lf 126455917625396) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711958) (lf 119311441666201) (lf 3293463)) (node (node (lf 53328528744465) (lf 16644833376) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866551) (lf 141302345474265) (lf 3522881))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 12101424440460528091144) (lf 7315693613)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 53331750395921) (lf 1720444884832075870)) (node (node (lf 118757994471560) (lf 139650191573046) (lf 118757994471560) (lf 118757994471560)) (lf 12685107355) (lf 14967087323) (lf 3227941)) (node (lf 106113677893785) (lf 106115691323553) (lf 13134568226422340206660) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 17114718383)) (node (node (lf 237593) (lf 15033720928) (lf 237593) (lf 237593)) (lf 11879702697) (lf 15101206729) (lf 17249018081)) (node (node (lf 121506840682651) (lf 15033172035) (lf 121506840682651) (lf 121506840682651)) (lf 4094009373) (lf 69825364451415) (lf 3260715)) (node (lf 29140078370853) (lf 1613893) (lf 13208337187768711561254) (lf 3490135)))) (node (node (node (node (lf 73733) (lf 3424613) (lf 73733) (lf 73733)) (lf 8412526040113556504708) (lf 56630687899719) (lf 15638257893)) (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 3020201997) (lf 14832738501) (lf 1153051262549885104)) (node (node (lf 100615582834835) (lf 11275165736) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 119311441649815) (lf 3383707)) (node (node (lf 999887088542466190) (lf 139651399532616) (lf 999887088542466190) (lf 999887088542466190)) (lf 11732696719620923932718) (lf 17114587343) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 127008023044231) (lf 15638012073)) (node (node (lf 927837190414786694) (lf 92369446043676) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 14027448463) (lf 1007707)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 12752183462) (lf 136904298930329) (lf 3473689)) (node (node (lf 10625756950164750401552) (lf 15772450916) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 17114325175) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 40133852209159) (lf 3391869) (lf 40133852209159) (lf 40133852209159)) (lf 10920688686960707141640) (lf 110514274869385) (lf 15906480301)) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 123709085573321) (lf 141304358756543)) (node (node (lf 12550643867) (lf 117660629778496) (lf 12550643867) (lf 12550643867)) (lf 35738222026805) (lf 123709890863261) (lf 3227943)) (node (lf 123708011454621) (lf 1153027620231151792) (lf 13134568226422339960868) (lf 3244369))) (node (node (node (lf 110510650499207) (lf 92368640737296) (lf 110510650499207) (lf 110510650499207)) (lf 385069) (lf 1925325) (lf 17248936173)) (node (node (lf 237573) (lf 15436374118) (lf 237573) (lf 237573)) (lf 106114751766697) (lf 8265082710607389065360) (lf 1157564758855778496)) (node (node (lf 990895282853224602) (lf 15435874371) (lf 990895282853224602) (lf 990895282853224602)) (lf 103916399665309) (lf 12913288357382577635406) (lf 3244337)) (node (lf 55528088969221) (lf 4899512325) (lf 131407277777063) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 88255274414894044026257412) (lf 125907840344261) (lf 1071984270166769830)) (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 1925339) (lf 16040730801)) (node (node (lf 30238247673875) (lf 17046986878) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 5839151123) (lf 3227907)) (node (node (lf 10805764239) (lf 2031683) (lf 10805764239) (lf 10805764239)) (lf 864795044787683500) (lf 140202833862871) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 56630687883271) (lf 15638257833)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 100615582834823) (lf 105565196386356) (lf 100615582834823) (lf 100615582834823)) (lf 12685058213) (lf 118761685827734) (lf 3522833)) (node (node (lf 1318945) (lf 15772336214) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 193520556818464) (lf 3277119))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 1646665) (lf 909419)) (node (node (lf 82209907429036952849072140) (lf 109961632350236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7449600047) (lf 16040714383) (lf 25502367852)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 4228358203) (lf 1117012018962432152) (lf 3293467)) (node (node (lf 10805780625) (lf 16644882534) (lf 10805780625) (lf 10805780625)) (lf 35738356260897) (lf 1876069) (lf 3424585))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 10335994003) (lf 548899) (lf 10335994003) (lf 10335994003)) (lf 26941055115281) (lf 14027448465) (lf 140203706269886)) (node (node (lf 12550627475) (lf 15772155968) (lf 12550627475) (lf 12550627475)) (lf 35738221977645) (lf 123160135041180) (lf 3424553)) (node (lf 303139) (lf 1597507) (lf 61029942616103) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 1026932878649893058) (lf 1908841)) (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 7315529805) (lf 17248886961)) (node (node (lf 47832447000599) (lf 11274838056) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 1540282755446358086) (lf 3318163)) (node (node (lf 10403111055) (lf 117661166649416) (lf 10403111055) (lf 10403111055)) (lf 35738356244535) (lf 17114603743) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 118211393167559) (lf 16712016101)) (node (node (lf 1216014783430647814) (lf 125354526933016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 15906218149) (lf 7449747535) (lf 2039989)) (node (node (lf 14429642899) (lf 117659824472116) (lf 14429642899) (lf 14429642899)) (lf 34638307680279) (lf 136904298930391) (lf 3211543)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117039) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3506547) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 44535120453641) (lf 1958123)) (node (node (lf 114909770817679) (lf 126454307012636) (lf 114909770817679) (lf 114909770817679)) (lf 12819226791) (lf 53331750412305) (lf 25502253116)) (node (node (lf 118757994471574) (lf 12214689846) (lf 118757994471574) (lf 118757994471574)) (lf 8254906427) (lf 8255168603) (lf 3244321)) (node (node (lf 15100813457) (lf 17046683755) (lf 15100813457) (lf 15100813457)) (lf 11806208975238779502624) (lf 59930430971973) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289417) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 434195) (lf 14362001443) (lf 434195) (lf 434195)) (lf 11215908654132681342992) (lf 15101206733) (lf 17249067233)) (node (node (lf 4093878299) (lf 13423370312) (lf 4093878299) (lf 4093878299)) (lf 4362575901) (lf 53332690001999) (lf 3162411)) (node (lf 1351843) (lf 811075) (lf 61029808136231) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 1630279) (lf 57731139051561)) (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 10256777027746147745798) (lf 123156577386536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3959873587) (lf 12617996332616565440534) (lf 3449251)) (node (node (lf 14966841499) (lf 13422649416) (lf 14966841499) (lf 14966841499)) (lf 69823350956079) (lf 140202699579599) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 127007083520135) (lf 128108474212521)) (node (node (lf 11745222791) (lf 16644243480) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 7449862223) (lf 16712016089)) (node (node (lf 14429905047) (lf 12080472116) (lf 14429905047) (lf 14429905047)) (lf 1396146124410372118) (lf 136903762043033) (lf 3375385)) (node (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (lf 17114325179) (lf 9445746397716005191888) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (lf 57727649128487) (lf 12101532526851584983048) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850316) (lf 11274616867) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 53331750363153) (lf 1720444884832075838)) (node (node (lf 1270046982634954770) (lf 12885450816) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 12819325083) (lf 14832853147) (lf 3309861)) (node (lf 123705863938201) (lf 141300197744817) (lf 13134568226422340206628) (lf 3342667))) (node (node (node (lf 79791760605869319544422404) (lf 83572547584016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1044928033423917192) (lf 1695949) (lf 140203773452495)) (node (node (lf 204805) (lf 15301640227) (lf 204805) (lf 204805)) (lf 106114751783057) (lf 123709085524113) (lf 17249018049)) (node (node (lf 103914386186381) (lf 15033983072) (lf 103914386186381) (lf 103914386186381)) (lf 95507501207548606221221916) (lf 69825364418639) (lf 3309867)) (node (lf 55528357437477) (lf 5167980613) (lf 13208364209916567142438) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 47833655336967) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 15906480325) (lf 1007715)) (node (node (lf 118207768879251) (lf 15771959336) (lf 118207768879251) (lf 118207768879251)) (lf 4094074931) (lf 122609976533143) (lf 3178761)) (node (node (lf 999903581619568790) (lf 123159664394326) (lf 999903581619568790) (lf 999903581619568790)) (lf 11732696719070832541742) (lf 9371954918371161194702) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14966972615) (lf 1007675)) (node (node (lf 2214797335) (lf 105565330604086) (lf 2214797335) (lf 2214797335)) (lf 12752183446) (lf 136903761928345) (lf 3490073)) (node (node (lf 10805813401) (lf 16644866148) (lf 10805813401) (lf 10805813401)) (lf 17114325167) (lf 9445746397715736690848) (lf 3227975))) (node (node (node (lf 40134925950983) (lf 3416479) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929636) (lf 119311039013063) (lf 130307497500845)) (node (node (lf 188435) (lf 12214255651) (lf 188435) (lf 188435)) (lf 35737416622121) (lf 14027448521) (lf 140754603065566)) (node (node (lf 14698127515) (lf 123158187999296) (lf 14698127515) (lf 14698127515)) (lf 35738222026781) (lf 123160135155916) (lf 3309863)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 1062977070777794724) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 98965710602256) (lf 92919001325703) (lf 92919001325703)) (lf 876591) (lf 1695939) (lf 16040960209)) (node (node (lf 434205) (lf 1335403) (lf 434205) (lf 434205)) (lf 97318390276241) (lf 712787) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 15436636262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 123710025195735) (lf 3309873)) (node (lf 55528894341157) (lf 55530236715013) (lf 128108608413863) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 112713432342661) (lf 127558852591782)) (node (node (lf 110510650499205) (lf 109960827043856) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 1053962173398220994) (lf 17248919785)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 22817685572) (lf 3252619)) (node (node (lf 12819112087) (lf 2031811) (lf 12819112087) (lf 12819112087)) (lf 864795044787617948) (lf 15101321431) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 136904835915977)) (node (node (lf 918828891648401540) (lf 109961363914776) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 1695823) (lf 679987)) (node (node (lf 118207768879239) (lf 12080144436) (lf 118207768879239) (lf 118207768879239)) (lf 12617949348) (lf 999917878962077846) (lf 3178773)) (node (node (lf 35736342732825) (lf 16644751446) (lf 35736342732825) (lf 35736342732825)) (lf 12953575607) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 44535120453701) (lf 876643)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 8781650092566125265038) (lf 208915397443644)) (node (node (lf 119307817394313) (lf 123157516910646) (lf 119307817394313) (lf 119307817394313)) (lf 4094124083) (lf 1117015867454455960) (lf 3326235)) (node (node (lf 12953329817) (lf 139653412798566) (lf 12953329817) (lf 12953329817)) (lf 35738356162593) (lf 59930162520133) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 1946361875) (lf 1335363) (lf 1946361875) (lf 1946361875)) (lf 35737416605713) (lf 123709085556937) (lf 17249067257)) (node (node (lf 14698111123) (lf 16644571200) (lf 14698111123) (lf 14698111123)) (lf 4362575925) (lf 1826911) (lf 3457321)) (node (lf 319523) (lf 565315) (lf 57731273252903) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 918844288368394372) (lf 57731273498697)) (node (node (lf 92919001391241) (lf 15771762704) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 5436448781) (lf 17248690353)) (node (node (lf 47832446984211) (lf 13087604776) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 1540282755446358038) (lf 3326211)) (node (node (lf 12819062935) (lf 123158724870216) (lf 12819062935) (lf 12819062935)) (lf 69823350956091) (lf 140202699612375) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 127007486189767) (lf 15638241481)) (node (node (lf 9731956871) (lf 126454038577176) (lf 9731956871) (lf 9731956871)) (lf 12684992653) (lf 6375989319) (lf 1876149)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 123709622509721) (lf 3227927)) (node (node (lf 53330676293661) (lf 15033262176) (lf 53330676293661) (lf 53330676293661)) (lf 17114341567) (lf 141302345490649) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 44535120437257) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 15771861020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 53331750395977) (lf 2089087)) (node (node (lf 118757524684936) (lf 15772074038) (lf 118757524684936) (lf 118757524684936)) (lf 94905178124558541550665754) (lf 6376087579) (lf 3293473)) (node (node (lf 15101075617) (lf 17047576702) (lf 15101075617) (lf 15101075617)) (lf 1441187619047604256) (lf 59930430971941) (lf 3195211))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 792726454291169416) (lf 647245) (lf 16040911023)) (node (node (lf 1946361861) (lf 14362632278) (lf 1946361861) (lf 1946361861)) (lf 106114751783081) (lf 123709085556881) (lf 17249067201)) (node (node (lf 4093911069) (lf 14362001475) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 69825498701911) (lf 3195179)) (node (lf 1368227) (lf 1614019) (lf 13208364209916567371846) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 47834058006599) (lf 1621353597059760168)) (node (node (lf 7379454317793297612932) (lf 10200834072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 14832771277) (lf 1153052362329948336)) (node (node (lf 10256777044238822162438) (lf 125355600674856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3691405331) (lf 122610110881991) (lf 3514795)) (node (node (lf 14966841487) (lf 15772221512) (lf 14966841487) (lf 14966841487)) (lf 69823216705591) (lf 14967038159) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 127008023109831) (lf 16712016073)) (node (node (lf 13892706439) (lf 139648178307096) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 14027448519) (lf 140754200363224)) (node (node (lf 118209782145159) (lf 15772057652) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036613654) (lf 136904298930377) (lf 3408153)) (node (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 12819292335) (lf 8302034753247350751392) (lf 3178821))) (node (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (lf 57727112224777) (lf 12101532530700077023240) (lf 15906676941)) (node (node (lf 7674638256168252850312) (lf 11275624488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 12396576851988690042896) (lf 1720444884831944766)) (node (node (lf 1270064574820999186) (lf 13087801408) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 104466222637210) (lf 122060556427418) (lf 3326245)) (node (lf 106113677893777) (lf 141300197728433) (lf 13134550210374361710628) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915957384) (lf 1679555) (lf 140203773452463)) (node (node (lf 434201) (lf 15302156388) (lf 434201) (lf 434201)) (lf 12953460911) (lf 14027399313) (lf 141303956119745)) (node (node (lf 846764701413228684) (lf 15301640259) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557187765) (lf 12913153249393756520526) (lf 3326251)) (node (lf 29139809902597) (lf 55530505183301) (lf 13208364209366475784230) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 56629748359175) (lf 128108608659625)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 13758931085) (lf 1007699)) (node (node (lf 10268893319) (lf 16644374568) (lf 10268893319) (lf 10268893319)) (lf 3557187621) (lf 122060287959238) (lf 3211529)) (node (node (lf 999903581619568782) (lf 125358687682646) (lf 999903581619568782) (lf 999903581619568782)) (lf 106115691405495) (lf 1843297) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 8486430125394151096454) (lf 9150634525732254580904)) (node (node (lf 26940249612297) (lf 100066027552796) (lf 26940249612297) (lf 26940249612297)) (lf 4228243495) (lf 16040714439) (lf 8523833435)) (node (node (lf 1677910025) (lf 12214362166) (lf 1677910025) (lf 1677910025)) (lf 12282282134) (lf 1117015867454570696) (lf 3522841)) (node (node (lf 10805813393) (lf 139653278580836) (lf 10805813393) (lf 10805813393)) (lf 9371810785588751548590) (lf 9445746396616225063072) (lf 3342663))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 22541129293829) (lf 22541129293829)) (lf 10920940888539839889416) (lf 119310502125705) (lf 1067481769849749676)) (node (node (lf 221203) (lf 12215148598) (lf 221203) (lf 221203)) (lf 26941189333009) (lf 114912858284177) (lf 140754603065534)) (node (node (lf 102814874558611) (lf 125357211287616) (lf 102814874558611) (lf 102814874558611)) (lf 4362575931) (lf 123160135155868) (lf 3326247)) (node (lf 123705863905425) (lf 9445602264933595480224) (lf 1892455) (lf 3375445))) (node (node (node (lf 110511187370119) (lf 100065222246416) (lf 110511187370119) (lf 110511187370119)) (lf 876603) (lf 1794255) (lf 16040960177)) (node (node (lf 434181) (lf 2031651) (lf 434181) (lf 434181)) (lf 11879686313) (lf 745555) (lf 3187075)) (node (node (lf 990895282853224588) (lf 876611) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115557138589) (lf 140202833862875) (lf 3326257)) (node (lf 55528894275589) (lf 6778626117) (lf 131407143297191) (lf 3293535))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 125907571875973) (lf 1071984270166769830)) (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 1679437) (lf 17248919729)) (node (node (lf 30238247673863) (lf 100066832859176) (lf 30238247673863) (lf 30238247673863)) (lf 12953460905) (lf 1761367) (lf 3260675)) (node (node (lf 14966595735) (lf 17046683715) (lf 14966595735) (lf 14966595735)) (lf 851282596235411612) (lf 140202833862863) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 136904835915945)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 118209782161559) (lf 13087703092) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 122060220711062) (lf 3227925)) (node (node (lf 53328528777241) (lf 139652339056726) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 57729259987013) (lf 1007723)) (node (node (lf 82209907429036952849055752) (lf 123155772080156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 1712209) (lf 25502367804)) (node (node (lf 87971199107208) (lf 125356540198966) (lf 87971199107208) (lf 87971199107208)) (lf 4228341811) (lf 1794139) (lf 3522845)) (node (node (lf 15100813465) (lf 2031723) (lf 15100813465) (lf 15100813465)) (lf 1441187619047702576) (lf 59930162520101) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (node (lf 204819) (lf 13422362659) (lf 204819) (lf 204819)) (lf 35737416572945) (lf 14027432137) (lf 141304358969569)) (node (node (lf 981886983818403986) (lf 139650862661696) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 53332690034775) (lf 3506473)) (node (lf 417827) (lf 581699) (lf 61029808365639) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 1026930679425286276) (lf 57731273498665)) (node (node (lf 110511187435657) (lf 16644177936) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 7315497029) (lf 1153052362330144976)) (node (node (lf 47832446984199) (lf 109962437656616) (lf 47832446984199) (lf 47832446984199)) (lf 3691421747) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 14966546583) (lf 125357748158536) (lf 14966546583) (lf 14966546583)) (lf 35738356211759) (lf 14967070935) (lf 3359031))) (node (node (node (lf 882795696314450053) (lf 3309929) (lf 882795696314450053) (lf 882795696314450053)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 15638241449)) (node (node (lf 11745239183) (lf 10201423896) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 7449731143) (lf 16644866228)) (node (node (lf 12282159239) (lf 125356405981236) (lf 12282159239) (lf 12282159239)) (lf 1396149973036711974) (lf 136903762043081) (lf 3277079)) (node (node (lf 35736342700049) (lf 15772418144) (lf 35736342700049) (lf 35736342700049)) (lf 12819325111) (lf 123709890961617) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 12101532530700077023300) (lf 7315693645)) (node (node (lf 7674566190327676371080) (lf 16644276252) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 44535388905489) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 16644489270) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819341499) (lf 12765696389844703002650) (lf 3178789)) (node (node (lf 88521223381137) (lf 17047683198) (lf 88521223381137) (lf 88521223381137)) (lf 1441187618913386528) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957412) (lf 745549) (lf 17114718415)) (node (node (lf 3557007385) (lf 15033172003) (lf 3557007385) (lf 3557007385)) (lf 97318524493969) (lf 14027432081) (lf 141304358772929)) (node (node (lf 10478020867438799962124) (lf 14362894422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 4094074909) (lf 69825498701903) (lf 3244331)) (node (lf 1351717) (lf 1630403) (lf 13208364209916567371814) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 56630151028807) (lf 1621353597059530792)) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 15906513101) (lf 1153052362061512880)) (node (node (lf 10268893331) (lf 126455112319016) (lf 10268893331) (lf 10268893331)) (lf 92484965266054652776169490) (lf 122610110881943) (lf 3547567)) (node (node (lf 855771900466610318) (lf 16644636744) (lf 855771900466610318) (lf 855771900466610318)) (lf 69823216672815) (lf 17114587351) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 118211393151111) (lf 16712016041)) (node (node (lf 13892968591) (lf 10469269532) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 14966989007) (lf 1040507)) (node (node (lf 7896026202252887867526) (lf 16644472884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104465886920854) (lf 123709622395033) (lf 3424537)) (node (node (lf 10625612834976674545680) (lf 15301697636) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 140200551833775) (lf 9445746397716005191840) (lf 3293509))) (node (node (node (lf 22541666164743) (lf 3375485) (lf 22541666164743) (lf 22541666164743)) (lf 57727649128457) (lf 12101532530700077006856) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 12080021539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 1720444884026638398)) (node (node (lf 10537361555) (lf 109964048269376) (lf 10537361555) (lf 10537361555)) (lf 1548349) (lf 123709890977949) (lf 3211559)) (node (lf 123705863938193) (lf 869299194305052832) (lf 13134568224772871192612) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915941000) (lf 1794253) (lf 9372022478413690945710)) (node (node (lf 3557007365) (lf 15435874339) (lf 3557007365) (lf 3557007365)) (lf 11879702673) (lf 15101206673) (lf 17248821441)) (node (node (lf 990879889489084556) (lf 15302418532) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557187741) (lf 12913288357932669026382) (lf 3178801)) (node (lf 55528894308389) (lf 6778593349) (lf 131407277777095) (lf 3391835)))) (node (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (lf 25841275035655) (lf 56630687948871) (lf 16712016103)) (node (node (lf 95118293049477) (lf 105563317338136) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 14832738445) (lf 1007667)) (node (node (lf 12282175639) (lf 139649252048936) (lf 12282175639) (lf 12282175639)) (lf 4094074917) (lf 999917878962077846) (lf 3244303)) (node (node (lf 999903581619536014) (lf 126458199326806) (lf 999903581619536014) (lf 999903581619536014)) (lf 12953575611) (lf 53332689952801) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 8486466154191170060422) (lf 1925227)) (node (node (lf 44533509398537) (lf 105563585773596) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 13893165199) (lf 8523833403)) (node (node (lf 2214797321) (lf 13087719478) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 1008925627905540248) (lf 3195163)) (node (node (lf 12953329821) (lf 15435915366) (lf 12953329821) (lf 12953329821)) (lf 1581121) (lf 6913040483) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 119311039013001) (lf 1957999)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 15101206735) (lf 140754602934462)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 4094124085) (lf 1008927827197264028) (lf 3375401)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 57731273482279) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 105562780467216) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1925327) (lf 16040927409)) (node (node (lf 10182836931263069306884) (lf 2031779) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 106114751766673) (lf 679955) (lf 3195139)) (node (node (lf 10805797015) (lf 1925187) (lf 10805797015) (lf 10805797015)) (lf 106115557073053) (lf 15101321435) (lf 3227955)) (node (lf 88253503491431971867082756) (lf 6778560517) (lf 130857454854342) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142a4e8c4190a15 0xc924e9c41f0ad6 0xc924eac2110702 0x1adc36a49d78416) (w 0x276e27d850c93b3 0x277615382a902e9 0x277e361869d0a09 0xe861d083ab0519)) (q (w 0x11924f0c69d0da9 0x1bbc2de49e38c52 0x279e42d881693cb 0x1ccc38c87e90a21) (w 0x164c28e49e98282 0x27b643387e893d7 0x219c3c749ef8f7e 0x21624f9c73313e3))) (q (q (w 0x27de40289f590b6 0x27ee2d189f98d86 0x17c00049fd8c9e 0xb5405c49ff80ae) (w 0x280e4f687329403 0x1b54502c69f0661 0x1c544358797140f 0x28263f687f10e26)) (q (w 0x282e2c4857f0909 0x1482506c6a50a19 0x219c4324a0f8242 0x5d2509c8571423) (w 0x47400a4a1582ae 0x10ac28f4a17822e 0x71c0a74a198b02 0xe7c1d4828c9437)))) (q (q (q (w 0x287e0e2814e943b 0x2632510c5bf0bd9 0x265a511c53b0a72 0x289651189b10a6e) (w 0x22cc45285351151 0x219c3ee4a27944a 0x7344b24a298fd2 0x216c3d44a2b9362)) (q (w 0x28be33882d6945b 0x65a518c8550f99 0x219c4014a33875a 0x1a9a51bc865146b) (w 0xa32422c719108a 0x21443c34a398776 0x28f61d686de9477 0x28fe41388430fdd))) (q (q (w 0xcda520c9f10f05 0x18ec35a4a438772 0x291e35085d4948b 0x1f7a524c3b90675) (w 0x29364028a4b90b6 0x142c51aca350fd1 0x294611e8604949f 0x202c4044a53885e)) (q (w 0x1e1252ac7af1013 0x20242d24a57945a 0x296e217852294b3 0x148252ec8510fc1) (w 0x1a743684a5f8b0a 0x28ce0e28a3294c3 0x1b52292c4310a49 0x219c3d34a638722))))) (q (q (q (q (w 0x299e433885694cb 0x65a088c72b0221 0x18d435a472b8376 0x29ae17c828c94d3) (w 0x29b6494853b126d 0xcba537c1bb0331 0x1c2c3984a718f1e 0x1cc618386908e17)) (q (w 0x11c43b987ff0fa1 0x8ec19e4a7384fe 0x29de355892894eb 0x10c400a4a79932e) (w 0x29f6102832494f7 0xf7a53fc3890675 0x1dd2540c1c5075a 0x148a3bac27f0e1e))) (q (q (w 0x27842854a838862 0x2a1e35185d4950b 0x522544c597141d 0x213c3964a8b8376) (w 0x119c24984688e5b 0x2a3e14f828c951b 0x52548c85b0f09 0x26924c2c8ff130a)) (q (w 0x262a549c5310a76 0x2a4e54989970a66 0x2a5640d88430fc5 0x219254bc3b10519) (w 0x2a661e68a6594ca 0x248a54dc80b0fc9 0x29ea54ec92d03be 0x77c4ac4a7b87de)))) (q (q (q (w 0xc1c13b4a9f9336 0x7ac0f682729543 0x2a962c2851e9547 0x2054553c8671041) (w 0x2aae35e86d49553 0x2a8a556caa90be1 0x1dcc13f4aaf8c72 0x71c2c585ba8ee7)) (q (w 0x18a411f82749563 0x2ad60ad81989567 0xcf255bc4bd0ced 0x12642424ab9847a) (w 0x16ec2de84bb0aa2 0x57e0af85549577 0x1a6255ec30707bd 0x25bc50b4abf85fa))) (q (q (w 0x237250bc12111da 0x1a42560c1ed067a 0x2b0e31c82770556 0x9d20c0c18101c5) (w 0x2172562c639060e 0x214442e4a3b9476 0x2b2651d86c6958f 0x1a4a565c08f0291)) (q (w 0x27c442b4acd8c9a 0x1adc1c886c7065e 0x2b4637288b4959f 0xf22569c391065d) (w 0x28b442c4ad58f4e 0x2b3a56bc3c9145b 0x216c3b04ad986ca 0x21443d547858f0a)))))) (q (q (q (q (q (w 0x139c2354adb8ec6 0x2b26564832095bb 0x1adc5684adf86de 0x28c441d4ae18d8e) (w 0x2b963328ae388e2 0x1c5443587f11509 0xcbc3c987970e26 0x1fb2542c3910ada)) (q (w 0x2ba64358ae790a2 0x1a945318aeb8a16 0x2a162b68a850d3e 0x201c576c8510f85) (w 0x1e4a578c45515df 0x2bce435879390a2 0x1c0a57ac6d5065e 0x43b78af7909e))) (q (q (w 0x1d8e428876295f3 0x11c40008af70f9d 0x1b441c9866495ef 0x168257dc6b713b2) (w 0x216436349f993f2 0x27dc3634afd8e22 0xc82580c5a915ff 0x1a6c2e94b03861e)) (q (w 0x2c1e2b6850a960b 0xd9444f86e9116a 0x1c4c3f4885d15c2 0x14143ee87e10e32) (w 0x1aa444d88ab07ee 0x1f02570c4fb0d56 0x2b82584c7df10b6 0xe441e64ae18826)))) (q (q (q (w 0x2c36187832e9617 0x1b52587c1f70ba9 0xd4c1de4b11946e 0x1c321dec19f0332) (w 0x2b6445a470d8e1e 0xc3c37986e5113e 0x141435085d08e1f 0x1c443ef88171627)) (q (w 0x2c56355889a902f 0x2c5e43788090b41 0x226c38781331139 0x229c35886ab0a42) (w 0x215a387c21b15c2 0x202c3f84ae193da 0x96a58dc7971633 0xf0c4ec4b1d83ee))) (q (q (w 0x215c43585a30d8e 0x1c6438983c39006 0x2c7e28587e90fda 0x227c45a856d0d6e) (w 0x229c27d86f30dca 0x104c38788a5085e 0x1adc27d8b1e8e1f 0x1b1c1b28b14963f)) (q (w 0x54a591c8571643 0x13f42a78b2581ba 0x1c0439f87cd08e2 0x13240d68afb1076) (w 0xe3435b85a10b46 0x2164590470193b2 0x121c38088050e22 0x22bc458858f090a))))) (q (q (q (q (w 0x219435b85651142 0x229459187190fea 0x1adc58f88a7085e 0x1bcc372889f116a) (w 0x15942ee841307de 0x2c32380c70f0976 0xe4457a470f8722 0x1fd6326868e8e7f)) (q (w 0x141418d85c50d4d 0x22ac35b86c70d86 0x1c6442b87dd0d52 0x1fac38888470fd2) (w 0x13ec209856d0a16 0x19343484afb962a 0x2c862638696962b 0x16a2591c6b70d8d))) (q (q (w 0x8f444c49f793ee 0xc8456781f7113a 0x217438987870436 0x1a9435b83650d8e) (w 0x217438987e10a0a 0x1e1e35b83650d8e 0x2c9e0fb86130ba9 0x2e2398c64d0e61)) (q (w 0xe241ef819f060a 0x227428c8515065e 0x226411e82390d6a 0x206428286a1164e) (w 0x1c64389878f0fc2 0x13c10d885710ba 0x227c21a87010bf6 0x10bc45283f70f0e)))) (q (q (q (w 0x1aa44558afb114e 0x2ca645a86ab1136 0xa34595c39d07b5 0xb141838301048a) (w 0x1b0c1ab864d0d22 0x2cb645881ed0d8e 0x1c4c35287e10a09 0x13c596885d1652)) (q (w 0x1adc38085fd0bf6 0x22941fb8787113e 0x22ac57d88a7085e 0x22d4355889b0d52) (w 0x1fd626387f49653 0x2ca407d81bf1125 0x22ac1fb8787113e 0x229435586a91136))) (q (q (w 0x22d457d88a7085e 0x2bee2cb86da8f0f 0x229a594c8570d8d 0x2cb627d8afb95f6) (w 0x1fc438a87971619 0x227457d83890a16 0x2cb410d8413047a 0x1b742b286ab1136)) (q (w 0x17f438087870db6 0x168c52a83c895f7 0x2bec1dc8244965b 0x13c0f686dd0596) (w 0x1c063c387010bfa 0xcd23c3ca4f0b45 0x142c3f887150f2e 0x104c49584fb0216))))))) (q (q (q (q (q (q (w 0x1412527c3890aca 0x165c5274afb8d4a 0x293e10d86ab1242 0x2cbe4ae83f712ad) (w 0x293a598c1b30b45 0x13ec2854a4f81ea 0x17f452786dc9667 0x2b5c3634a4f8e02)) (q (w 0x2cde52b83c8966b 0x293e2fe8a4f0db5 0x1a3a59ccaff0b45 0x168a152c697054a) (w 0xa941464b3b946a 0x293c1dc86dc967b 0x145436d4a4f8bfa 0xa9432e45158d6a))) (q (q (w 0x2c6c1994b3f8d1e 0x42c18785111683 0x2d1640587c69687 0x97c22a8b478ece) (w 0x1cf638b873c9693 0x28725a5c58f0a41 0x6fc1f083df06fe 0x28741bb83da969b)) (q (w 0x2d3e0df82f9051a 0x248c5a8c1b31615 0x216438887a9169e 0x11425a7c2d9126a) (w 0x21ec53c806707ee 0x1a3c18484c708b6 0x104c5a786c30c9a 0x2c842d44b4f8d6e)))) (q (q (q (w 0x20145a689230366 0x2c5436188590e22 0x17ec0f686b5169e 0x8f449082390bfa) (w 0x2c8635b86ab126a 0x2c825a7c3f70a09 0xb645a84b218f86 0x1b0c3988b151246)) (q (w 0x1cc635b87ab10ba 0x2c845a8c0f11175 0x248449c87310e26 0x8f42fe85fb0d56) (w 0x2c8626385a88e63 0x1cc45a9c6a9125d 0x2d5652e885c8e63 0x25abc1bf07b5))) (q (q (w 0x29c25acc7050e06 0x3d43984a718e32 0x1aa44de47318d56 0x2d76354899c96b7) (w 0x1a3a5afc53f0d69 0xe9419d4b6189f2 0x2d96263868e96c7 0x1c025b3c6a91229)) (q (w 0x125c32e4b6981ea 0x114a5b5c6910d2e 0x5640cd4b6d8c26 0x2c5416c825e96df) (w 0x1c5442c87670d86 0x114c3e087c70e22 0x1ac30986b707ee 0x1aa44828939125e))))) (q (q (q (q (w 0x17ec10d84130d56 0x1c0452787310bfa 0x173c12e471596d2 0x168c361813f0b96) (w 0x1f7440188570a0a 0x2c1c3f487190ebe 0x1adc49584fb0ada 0x241449c892f085e)) (q (w 0x104c35586a914f2 0x1940a047c78436 0x1f8457d832e962b 0x2da438a87c695f7) (w 0x1c563808a4f0e62 0x1c64389878f15f5 0x1482398c85710ba 0x168c08087c78aca))) (q (q (w 0x1c4439a88050282 0x1ac5b64a4f90b2 0x24a41fb892e95f7 0x1a4c4038b2096db) (w 0x1b0c3e1864d0e26 0x1ac3098a4f08a6 0x1dd442047c38826 0x1b0c2638acc949f)) (q (w 0x201442e8acd8b52 0x1f7c3f087110e26 0x200c42b8acc8e27 0x2b3624786c28fc3) (w 0xf325b8c6ab16d9 0x1f863d387e105b2 0x10bc07a86a916e1 0x2dce016840e96e3)))) (q (q (q (w 0x1da25bac4d310f5 0x1f2412f87698e2e 0x1ac3e1845305b2 0x24a449789050c26) (w 0x1e623e1c1b30826 0x1ac43e147998e2e 0x2dc42fe85fb0436 0x1adc07a86a9085e)) (q (w 0xb643d483cc8f87 0x14143ef87130e22 0x1c643c7832f0d4a 0x8f449083910fc2) (w 0x17f42fd821b0f86 0x1adc07a8b710366 0x1c4e38a87010d56 0x3d43e1c6f31245))) (q (q (w 0x2dc6379893a8fc3 0x1e325bbc1590519 0x2be413f47178e2e 0x1c0438987e08f1b) (w 0x2bbc2d447138e2a 0x2be637989668fc3 0x24e25bcc0f51209 0x1dbc13f4b7b8dca)) (q (w 0x2df634d85d08edf 0x11c25bfc06b08a5 0xdd414647cf8f9e 0x1c4e35587129703) (w 0xde61c083790519 0x2164282869d0d8d 0x113a388c7110fbe 0x2dea3efc5a915de)))))) (q (q (q (q (q (w 0x1c545b487130d56 0x21664f387c08e27 0x2525b4c9e70ec1 0x210c3e24b83804a) (w 0x2d425c2c7390f8b 0x1a7c5314b8781ea 0x1e3c4328ad31713 0x1eac1e648658e32)) (q (w 0x2e3634f86d49717 0x24f9c9f30281 0x66a37dc6fd0df6 0x210c3b246fd82ae) (w 0x143a5c7c7390ecb 0x42c1878b919682 0x2e561d386dc9727 0x2e5e35583bf0f85))) (q (q (w 0x144258fc56d163d 0x29243f48b998202 0x1c662d188030e32 0x1c642b283b90dc5) (w 0x248c0d98b1f1272 0x17f420980f5172e 0x3d449547198d56 0x1c663558719172f)) (q (w 0x2dea5cbc6ab172d 0x3d449087c3150a 0x104c3558719172e 0x164437147198436) (w 0x2e5e1f88504950b 0x45cdc1070281 0x1c0e382870313fe 0x1c5438987190e01)))) (q (q (q (w 0x1c160ad84848e03 0x2c1a389c8510e6d 0x2c1a38ac56d1676 0xe34527471989f6) (w 0x1b4436a82c30cca 0x27fe18783328e6f 0x5025cec6a50a1d 0xe4459a4b9f80d6)) (q (w 0x1944f44ba18d6e 0x7dc309825c9747 0x2e9e04c80d2974b 0x169a5d4c69f0d8d) (w 0x5025d5c511146a 0xc0c0694b85970a 0x6840b8819e975b 0x24442b6891e82e3))) (q (q (w 0x2bec5a38ba4975f 0x55c0714b4780d6 0x2ece1d986e29763 0xf345daca550b51) (w 0x2ee643387be976f 0x2eee405881d0bb1 0x1cfa5dec081019d 0x219c3af4bbf861e)) (q (w 0x52a5e1c78f1783 0x2f1e4688bc58376 0x2f1c38a81a30295 0x86c5c8810101f6) (w 0x1ac427d830f0826 0x219c3af8ba49793 0x2243c789111316 0x285c0288333010e))))) (q (q (q (q (w 0x6ec5e281510202 0x2f244ce80fb118a 0x1ac435487010436 0x3ec45f478f861e) (w 0x2f2e07d88d09793 0x86c3798bc9177e 0x2f2a5dfc6b1178a 0x2f142b28bbf0d6e)) (q (w 0x1e3c35881210a42 0x3ec45e478f8e02 0x250c0908bc5177f 0x1e3c4a88b71163e) (w 0x1e3e35887010826 0x23125b8c1890295 0x2dc42908bcd81f6 0x3ec5e34b71963e))) (q (q (w 0x104c5e48bc516e2 0xcec1d286b1178a 0x2cdc1904b71823e 0x1c045b8878e978f) (w 0x19940f48a4e8f1f 0xc6c25582c30d4e 0x2764320829d06be 0x1b0c36385a10da2)) (q (w 0x215c401886b1096 0x1fc443388511016 0x13ec38c87e90fda 0x1fea3f6c56d0d6e) (w 0x15e43f8c4711462 0x293e04b8bbc9463 0x2e25b8c3510705 0x24c0a84bbd859a)))) (q (q (q (w 0x143a5e7c53b1793 0xb9c1e74bd18202 0x2c6e58d850e97a7 0x2ce23c7c6e50f1d) (w 0x22ec5eac36b035a 0x4842908bc50aca 0x14cc35589390d6e 0x1c0435586e50f86)) (q (w 0x70c06a4bc58f1e 0x104c58f8b7a97af 0x1f0c3c78bc51256 0xdec5c0478f8f1e) (w 0x1e3e355878e8f87 0x2cfa5c0c1ab1671 0x10ec23f8473096a 0x1ad435485330a76))) (q (q (w 0x17f42fd804f07de 0x248a380c78f0e02 0x1b0a3c7c7ed163e 0x14e435a47318e62) (w 0x10ea5ecc9b3178b 0x145429d86db0976 0x13c5ec83ef0d6a 0x2e4e27d8b9297b3)) (q (w 0x2cf25edc58b0db5 0x26bc16581ed0762 0x2cf45a18944967b 0x14d4513899b125a) (w 0x12ec21d844308b6 0x1aac36e86db0aca 0x104c10d86b50a2a 0x17f42fd804f07de)))))))) (q (q (q (q (q (q (q (w 0x2e4c4d3445b8e02 0x145620986b50a56 0x254428a86ab1271 0x116c10d88b51366) (w 0x17ec2fe870117b2 0x26641fb8b468a2b 0x1ad43548535137a 0x8f448f86ab1272)) (q (w 0x116c45a89b30a2a 0x17ec209821b17b2 0x1c1222dc7010bfa 0x282c0cf819b097e) (w 0x16142da451587de 0x1c0437889b28bfb 0x2d54282470588b6 0x205259ec3f70d96))) (q (q (w 0x6ec5e74b4390ce 0x116c3728704968f 0x1c1608f833a88b7 0x125e34b84970d21) (w 0x24aa5c9c06b04bd 0xbcc3e14bd98a3a 0xf7a5eec3df07b6 0x2bc06a4bdf85ea)) (q (w 0x2f8e428886a97c3 0x115a5f2c61b0c09 0x2b1c40c4b099612 0x14725f3c6c5158f) (w 0x15ec28e4be98b02 0x2fb6096852297d7 0xdde1bb837f0519 0xa325f7c58b0dbd)))) (q (q (q (w 0xc041f04bf18602 0x299e533882097e7 0xf825faca3f0a1d 0x299c2f64bf783b2) (w 0x134027833c94cf 0x2fee42c845297f3 0x2ff6330866314e5 0x11aa5ffc6a10be1)) (q (w 0x14d45344c0189e2 0x301630f86b49807 0x91a603c9ef08a5 0x10c0a74c098596) (w 0xcec5fc8c089817 0x30260938523067a 0xdda606c6f10d69 0x303e1ef83e10746))) (q (q (w 0xbd414683771655 0x2fca595cc0f0602 0x214440c4bf386f6 0x1b2456385d29033) (w 0x2652608c65103e6 0x2a542e84c138c6a 0x2f8e5f18824952b 0x305626385650b75)) (q (w 0x282e49389351415 0xf6c1f083011439 0x209e4218826982f 0x16ea60cc4df0b75) (w 0xdc46084c1b8b0a 0x307e0938ac0983b 0x16042dd4c099812 0x15642de4c2189be))))) (q (q (q (q (w 0x15ec2ab85b69847 0x2f065e08820984b 0x1b6a613c08902a1 0x17e419c4c298cbe) (w 0x1f922fcc3a70dba 0x2f9c2ec47e59776 0x148c2fd833c9777 0x40419e45fb824e)) (q (w 0x206a616c21b1857 0x1bc4602481b9086 0xf7a617c5391087 0xdec3e18a1d058a) (w 0xf8417f8a1c9863 0x2bc16b4c3387b6 0x1f0c6188a1d05e6 0x2fc2618cc3306f6))) (q (q (w 0xf6c1f0839d0746 0x30d6209860497e3 0x17c261bcbff0a1d 0xe741464c398826) (w 0x30f60ac83549877 0xce261fc3f108c5 0x941924c41874e 0x17545a187e89887)) (q (w 0x16fc20c83f70a1e 0x2a3e1638a8e8fd3 0x1b4a5a1c0450c09 0xf545f04c4590d2) (w 0x2f7e1d08bde87ab 0x2623c6690db5 0x1a422b470d8e1a 0x312e121833c9893)))) (q (q (q (w 0x67a626c8230bdd 0x2b406a4c4f815e 0x19c4334824698a3 0x2a5a629c6dd0672) (w 0xb3c19c4a97876e 0xcec165833c98ab 0x31662df85ee98af 0x1ec262dc6eb139d)) (q (w 0xb340cf47b18f66 0xcea62ec3b5066e 0x13dc06b4c5f952e 0x10642df85f098c3) (w 0x31961d3833a98c7 0x11a2633c0b10989 0x332634c4f10c42 0xf7a635c043008e))) (q (q (w 0x114a636c1cd143a 0x318c1fb88211772 0x209642888249043 0xe1e1408287070d) (w 0x14125dcc11f0295 0x1adc36947e58fca 0x31a62198c6898df 0x1a7c19883890dbd)) (q (w 0x31ce08f8a4898e3 0x2ecc51cca390dbd 0xecc36f4c758cd2 0xaa410b4c77851a) (w 0x130c50040298052 0x11e0238bbc842f 0x922014c1eb0051 0x192c33b424983da)))))) (q (q (q (q (q (w 0x11061f784408553 0x10ea21ec3ef0879 0xfb4205443b87de 0x10461f684108817) (w 0x103a206c3ed0819 0x14a450c440f87da 0x9160f682448987 0x91a125c1ed0495)) (q (w 0xfbc21f424783da 0x1976324865c887f 0x86210ac1eb0429 0x192c55b421983d6) (w 0x28061f68b728cef 0x300a50cc1eb151d 0x19043294a8f8de2 0x8be0f2822e8ca7))) (q (q (w 0x8c2119c1e50465 0x79c18b423183ca 0x10061f28400862f 0x10a2212c3e70849) (w 0xf9c213442987ce 0x7fe0f181fe884f 0x1992333c6430ccd 0x19142e046658c86)) (q (w 0x8060f182008b83 0x2aca101c1e30405 0x73c5274ab380fe 0x2ade3068c62949f) (w 0x2b0a541c52f1505 0xfb455d4ac385fa 0x14560e085149577 0x2ff25b9c1c91865)))) (q (q (q (w 0x7246184bbd8c86 0x300e1938c0897fb 0x2384c7090001 0x1c1c00046ff8dfe) (w 0x1c1e3b5827e8003 0x9fa3b5c76d04fd 0x1dfc18b427f8ee2 0xc5e3c083168edb)) (q (w 0xd323b8c79b0699 0x1e7c1a6477f8f3a 0x1e063e58470869b 0x11c23cdc7cd08e1) (w 0x1f4c238479d8fa2 0x1e7e3fb854e88e3 0x17022a7c7f90a9d 0x204c2e047cb901e))) (q (q (w 0x170640885c08f9b 0x1a9a3e8c8470d4d 0x213435347d39092 0x1a9e42586a68fef) (w 0x1dfa3b8c8670ee1 0x216c3cf477f90b6 0x1f4642d87d08f3f 0x1cea3e9c8510fa5)) (q (w 0x202c2a7473b9016 0x1d1e3d987468a9f 0xd32391c7b30e45 0x214c394434d8f66) (w 0x1c1e42987068e53 0x1bfa3c0c8530f01 0x21543b546ff90aa 0x1e6e42a879a8ed7))))) (q (q (q (q (w 0x1d42393c84f0e4d 0x213c3ac4751909e 0x1ece42787ba8eb3 0x1db23ddc84f1059) (w 0x213c3e5476d909e 0x641f80008f97 0x1c8213fc83f04fd 0x1ffc3a147218ffe)) (q (w 0x1d363ff874c8e87 0x1ff23dbc7ff0f6d 0x1ffc38447f98ffe 0x1e763ff879c8e13) (w 0x1d123aac7a50ea9 0x1e943ae47458f4a 0x1df63d2877c8ebb 0x5223dc47b0029))) (q (q (w 0x260400a43ed87da 0xf8e1f180148f4b 0x521f7c3ef0029 0x120400a447588ea) (w 0x1ff648680148903 0x523ffc9770029 0x255400a480b92d6 0x20464c48014901f)) (q (w 0x52409c96f0029 0x25ec00a482d927e 0x211e4518014907f 0x52424c9730029) (w 0x220c00a484b924e 0x4e0098484802b 0x1212004c0090909 0x23ec3d2400f801e)))) (q (q (q (w 0xf8e47283e2890b 0x17023d2c1e90f99 0x7a43e545c183d2 0x1f3646a87fc8f97) (w 0x202a3fec8f50ffd 0x238440747ff91d2 0x203e48188109017 0x20b2408c8ed1025)) (q (w 0x23e441f481391ba 0x20fe44b8846905b 0x212a423c8f11091 0x21dc00a484991b2) (w 0x1fa630687e8802b 0x212e09181191015 0x21360fb8a870641 0x2132427c07d18d1))) (q (q (w 0x2612426ca9113ce 0x2724004800f0026 0x48c08c898490a3 0x21c43cc833090a7) (w 0x1954275868e90ab 0x9cc14f821890b7 0x8fc3148ab310cf 0x13c431c846890ef)) (q (w 0xa542478a729107 0x228e2e985d50c82 0x238649484191261 0x1444281841b16b1) (w 0xfdc4cc490d8a1a 0xdac45d4927937a 0xec450c493f86ca 0x188c13a82730672))))))) (q (q (q (q (q (q (w 0x28244ed43b1847a 0x48c08c884892ab 0x25be11e860092d7 0x30ea4b9c3ab07bd) (w 0xf841ed82f305fe 0x13fc27e8af692ef 0x1f863f0845692f7 0x1a8419281ef0ba9)) (q (w 0x292c4f389818a0a 0x884113878c9313 0x2a1e099833a9433 0xbfe17f82f30519) (w 0xf5a559c10316b1 0x15a45554af78712 0x37e06f81549557 0x97a0aac22518b1))) (q (q (w 0x1b6a604c141065a 0x30ce32f8c318aca 0x96a61dc3130f19 0x38a631c1e503c6) (w 0x31e60ab8c698256 0x30263b4873d1811 0x31ee08a80010e5d 0x97c07980e70072)) (q (w 0x1da4631873d0282 0x39c083870c98fb 0x1c3263fc14101e6 0x31fc640c05f00ae) (w 0x28dc2d14c7f81ce 0x32162b48aab1907 0x1c3418981030661 0x7cc111821d0eea)))) (q (q (q (w 0x321e130825f03f2 0x40c644c3150661 0x322c6408c869917 0x321e0998b629903) (w 0x15a42d14c8d929e 0x32462cb86de991f 0x2142649c2250be1 0x202a64ac5950b1e)) (q (w 0x325e004800f0026 0xcba64cc09701ad 0xfdc22b4c9b8d3e 0x88c1994c9d80d6) (w 0x25c04280d6993f 0x314603c8c509943 0xf5a651c3ad07b9 0x41c5594ca5874a))) (q (q (w 0x149609885249567 0x281a653ca110e65 0x203440187991422 0x32a63d08372940f) (w 0x1e8a655c2110565 0xe661a1839904fe 0x28c2656c6470d85 0x147a657c6c70d72)) (q (w 0x1aec3634cb18b2a 0x26121b0c3611967 0x261265acca118a2 0x1b4a65bc12b0262) (w 0x141265cc2b90576 0x1b7a65dc3e907ca 0x6fc6514cbd8772 0x4cc2914cbf8dda))))) (q (q (q (q (w 0xadc64d8cb89983 0x1bb46514cc38572 0x1dde38387769947 0x842ec4cc585d6) (w 0x1f563c087d4998f 0x19142e94cc989aa 0xd1c3b6876e9997 0x33361d386de868f)) (q (w 0xcd2667c6a30be1 0x972668c2b9056e 0xae41974cd383f2 0x32b63208cac99ab) (w 0x9723b6c76d0fa1 0x1b2a66bc1e503c6 0xff440b4cd98526 0xd746594cdb8c9e))) (q (q (w 0x19a4310869299bb 0x33860e48ca299bf 0x193c2448b7d0d85 0x339601d85f099c7) (w 0x339e15d82b718b1 0x12b4674c4b30bd9 0x339601c8ce499d7 0xcba3bccb590ef1)) (q (w 0x10bc3024ced8712 0x33c62df85d099df 0xcfa663c1f9198d 0x190c3684cf38266) (w 0x1afc36a4cf58c8e 0x19a43704cf7871a 0x33ee21785fe99f3 0x119267ec6690c42)))) (q (q (q (w 0x1ac22a4cff89ea 0x332e3208cca9a03 0x340e32882930d89 0x1b12682c38d0791) (w 0xb41f64b7d96fa 0x342626984569a0f 0x2e6a582cb051a05 0x7c12e4b9b80ae)) (q (w 0x4c00787fc9a07 0x194c3614d0b8012 0x336614a8cd89a1b 0x982687c6690dc5) (w 0xcca688c1f900be 0x2e3c1304d1384a2 0x181e33486069a2b 0x325a683c1eb1a0d))) (q (q (w 0x2d643ec4c9792c6 0x15c03284d501ce 0x1f6426a4d179976 0x152c2e786c29a33) (w 0x2d644bd87cf0a0a 0x98412f80e70072 0x3cc6568d170282 0x30268dc4a91976)) (q (w 0xc2c43e40c18156 0x347e41e86649a3b 0x452690c30b1121 0x302415e876f0e5a) (w 0x318c3d883cd19ba 0x1da412f8039195a 0x45639e814101b6 0x1b6a396c6bf0da5)))))) (q (q (q (q (q (w 0x138c0694d238cde 0x10d42624d258162 0x165405884e30cd6 0x34a600983ee9a4f) (w 0x194a51ec6ed1479 0x1992695c79d106e 0xda43c64d2d9082 0x34161ae8d049a5f)) (q (w 0x34c616d82e10ee5 0x34ce33682410c01 0x4c004800f1021 0x2bbc22b4d359346) (w 0x1e9c50886d495df 0x34e60de8cb49a6f 0xb6427a8d3b98f2 0x265a69ec2e7111e))) (q (q (w 0x2bb469e8d3f993a 0xf226a0c5a9100e 0x233c1b58d438736 0x337413f87a31a82) (w 0x203440287b113ea 0xb6c4e388fd0b52 0x31ac5c14d4585c2 0xaca014c02901ae)) (q (w 0xa3442880990cb2 0x56405780b10052 0x6f40cd833f033e 0x28c42a381330772) (w 0x4e469e8997099a 0x27244e388ff049a 0x15944e789a51306 0x131c173888f05b2)))) (q (q (q (w 0x1fe469840298952 0xf240b783490af2 0x1b2c43187b10e8e 0x12a4237864f091a) (w 0x3c4467416f86d6 0x26946a28029091b 0x2dda014c94f1376 0x32d40cd830305ee)) (q (w 0x19444784f5037a 0x23fc08a8c790266 0x20144fa89a51392 0x233c1e6838906d2) (w 0x20343d883cf06d6 0x2bb469f85650e8f 0x1daa3fcc5a9100e 0x29743eb885d19ba))) (q (q (w 0x17c0328d1709aa 0xe6e3d1839a98d7 0x33743d6827f079a 0x31f412f88630eca) (w 0xc0c5bb47ad98d6 0x23fc0de8cb50336 0x10bc2934b779392 0x1cec63d81409a2f)) (q (w 0x97c3b380f301ce 0x91c447803100ca 0x260c47e824d16ee 0x86c4a789a50266) (w 0x1eb41b48c109a7f 0x270c2df8d3f056a 0xee419f821b1a2e 0x28c435c8c790266))))) (q (q (q (q (w 0x15944c189c711fa 0x253c3fc84a9098e 0x1eb64d28997139e 0x1fec5bb82b50ed5) (w 0x23f42bc8c790266 0x131c2b289a5138e 0xd741b483890952 0x223c3d483cf079a)) (q (w 0x1eb423784d119b6 0x1eb64cb894f0ff2 0x1c4c3b18ce31a35 0x1eac52589e713ea) (w 0x233c1b583cf0f52 0x253c3fc88fd0f5a 0x19641818caa8f5b 0x2614428828d012e))) (q (q (w 0x2b405780b102b2 0x6f42a3819f0336 0x28c463c81330772 0x260c4e489c711fe) (w 0x12a42b289cf134a 0x223c246894f0ff2 0x1fe43d684cd09a6 0xa64a789bb0052)) (q (w 0x253c4d28d450ff1 0x269469e848c8ff3 0x114c2e487d29957 0xd1c0fc8c7b0076) (w 0x50410d80db04ba 0x1da4576833f0792 0x4cc1dc87b10e7a 0x1ae4363886310ba)))) (q (q (q (w 0x1ac2668a310a92 0xb6c1708cab132e 0x260c4e388fd0632 0xd5c4e7894f134a) (w 0x32ba2e4c7f90952 0xf3c26687a913ea 0x1fe425485c90f5a 0x260c4e3802906ae)) (q (w 0x1ec46a140299376 0xb6c13f87a3101a 0x168c40289f519ba 0x172617088fd138e) (w 0x36c0a984fd0f3d 0x13240a0879d0d72 0x35044cb8ce300d6 0x17241b588cf1a7a))) (q (q (w 0x271c47e8d310e86 0x203439e89a51306 0x20144fa8cdd13ce 0x17264dd80290b46) (w 0x168c4d285970e8d 0x265c03581148f47 0x17241e783690f46 0x203440287b113ea)) (q (w 0x253c4e780290b46 0x17266828a728053 0x203440287b119b6 0x297440c8b128f47) (w 0x193c24486c310ba 0x23f43d185a91992 0x1e8e35b8983138e 0x20341fa87b10b91))))))))) (q (q (q (q (q (q (q (q (w 0x15a42b785a90fc2 0x33745168d048b93 0x1ac26685c88f5b 0xb6c17087a314e6) (w 0x260c4e388fd05ce 0x17262b4856f0f5a 0xf343fccadb04bd 0x29cc1c9821f15b7)) (q (w 0x3cc5918b5906d2 0x19463e886301ce 0x87e3d687cf1992 0xf341b483930f45) (w 0x134466d87a9079e 0x265c3a385a9043e 0x15944c189c711fa 0x253c2e485690ade))) (q (q (w 0x17262a28520843f 0x1594099821f0886 0x253c4d2859d0272 0x1e8e1e089d8843f) (w 0x33c589c19102e9 0x13d40de8c950136 0x1944cb888f0e8e 0x1e8c08a805100d6)) (q (w 0xda44fa8a11119e 0x2014401835706d6 0x87c2d18b39101a 0x26944a780290d6e) (w 0x1c22014c9651376 0x39466e8d3101da 0x201439e89f51736 0xc4c1a640ed901a)))) (q (q (q (w 0x1b1c3b588630716 0x135435c854d0fae 0x16a4254816f1462 0x34f4467836b01da) (w 0x260c4e388fd132e 0xb8416d82e7134a 0x350407688ce822b 0x260c4e388fd0b52)) (q (w 0x1dbc6698b5882df 0xe2c081821f865a 0x1da41e48b9b0282 0x1b1c43187b10e7a) (w 0x39c39a8702869b 0x1dbc1fb898901e6 0xd341ab835d0e8f 0x12a42668a310d72))) (q (q (w 0xb8408a806b02de 0x260c4e388fd05b6 0x26ec4d289650052 0x1dcc0738708822b) (w 0x344466e838f06d2 0x27d41e683cf1736 0x20143d8873d0ed2 0x260c4e388fd101a)) (q (w 0x27d46718cae869b 0x12a41e787a913ce 0x31fc40085788f47 0x12a45188cdb0e6a) (w 0x34545cd45798b52 0x3cc1928b5903de 0x1f5e3b78c6b01ce 0x27d438987631a35))))) (q (q (q (q (w 0xf343d487ab1496 0x15e423787d7071e 0x1e8c1ab835d06d2 0x23f41a685a90952) (w 0x1f822bcc983138e 0x2b6a3ebc06b07ee 0xda43a3821d071e 0x1f5c3d1835706ba)) (q (w 0x23f408a857900d6 0x25944dd8983138e 0x291c3cf41158052 0x2d640a981f90042) (w 0x5043ce81030d72 0x34f44cb806b0992 0x1dbc6718743119e 0xb840b78d3101da))) (q (q (w 0x260c4e388fd05b6 0x203439e8b9b13ce 0x168c40289f519ba 0x26ec08a85a3069a) (w 0x3b60148965134a 0x322c5cd8cc716b1 0x21743cc873d1032 0x29cc32786c310c6)) (q (w 0x45616d82e10ede 0x32040b7c64f08e1 0x27c44fa87630d86 0xf343d387a90f56) (w 0x1adc2b78569022a 0x298a08ac7ad0722 0x1adc08a834d9906 0x271c47e802901da)))) (q (q (q (w 0xa64b289bb1306 0x10bc076c6690bfd 0x15e60998526822b 0x273a3a3c42f0aca) (w 0x13d444747a3822a 0x1f5e16c82e70d32 0x119464a849902f9 0x13d404b8b77037a)) (q (w 0x26140288065111e 0x86c120824304b2 0xe240998c79067e 0x173446787d7079a) (w 0x1b0c1ab836b0c9a 0x1b3435b8b230df2 0x1ec43b489f50f46 0x1d1c2d1880d100a))) (q (q (w 0x182c4b2859d129e 0x265c30789c3085e 0x1cc23a3c9bb0c26 0x1f5c539864d07fa) (w 0x23f412982db05c2 0xe4435b8983138e 0x273c2b4856f0f5a 0x270c3098997022a)) (q (w 0x1fd2129c60b0c1e 0x1b4c36185a90cbe 0x1ebc50889f51012 0x1cc635b87a70f52) (w 0x1cc41e682530699 0x273c37c86b70722 0x270c4cb8747022a 0xa4305860f0c26)))))) (q (q (q (q (q (w 0x25944dd89a50b3a 0x10c409a85228053 0x94e57885a8822b 0x9721a6cd370791) (w 0x33dc53947318436 0x1e8e27e85048e8f 0x1eb638987ab0791 0x1cf43e78c8b0e05)) (q (w 0x20341fd83f50f32 0x1ac30985a90fc2 0x1f5e50886d68e07 0x27c45088b890661) (w 0x319409a8c528feb 0x2bc637688ff074e 0x273c5bbc5651479 0x1bb41d086de9713))) (q (q (w 0x2f065e0825e98a7 0x19a44e1822502aa 0xeb43704c6b8cbe 0x32ae5c4802898fb) (w 0x279c14a82911609 0x29644144b0593ea 0x724447815509a6 0x197c33483dd1386)) (q (w 0xeb462986e106f6 0x272447f82d90b2e 0x1bb44cb89bb0c26 0xf761268af1129e) (w 0x1bb418083a10db9 0x31ac2cb8c7c995f 0x1ac4dd861307ba 0x2bc44a786ed132e)))) (q (q (q (w 0x26944e78cab049a 0x2c143ba43dd8052 0x20141ca839708e2 0x1f842d4870307ea) (w 0xbaa578c06b0c26 0x1e645828a111986 0x31ae3e487c10f7e 0xbaa63ec3fb08a5)) (q (w 0x1ccc58289f119a2 0x972175c1410e6a 0x16fc11285d516d2 0xfec22984291957) (w 0x40c0838b5903f2 0x1ecc3be8c6b05d6 0x134c26687cf08e2 0xbae035861315e2))) (q (q (w 0x16a43818c091019 0x1dd2381c06b0c26 0x32043288395072e 0x27d44f887650d86) (w 0x1adc39a87330e72 0x13342388c7f0efb 0x15a464682eb0e06 0x260c4e388fd0ade)) (q (w 0x184c01483bf134a 0xbae1ee89971376 0xc9419e81ef0e61 0x1cf43b481410202) (w 0x168c59c880d06ae 0xb0c1ca821e8e07 0x1b444ec81030ca2 0x28445cd81410d86))))) (q (q (q (q (w 0x200c39e876913ea 0x253c2d1880d100a 0x23f435b82eb0e06 0x26ec3098983138e) (w 0x87e1ee899700d6 0x5ba175c9f30669 0x27d407286c30e1a 0x1a8c68940e5900a)) (q (w 0x1e6440c85d10bb2 0x1224361886310ba 0x3942d48cc90916 0x271c47e86b7027a) (w 0x15c02f84431306 0x33bc4e1405f80ca 0x91402f860b0c1e 0x35446780ad015e))) (q (q (w 0xc2c27a81c91a76 0x9340288065111e 0x123202fc3271376 0x11c2072c4f51a76) (w 0x27d4361864f18fe 0x23f440688050e7a 0x2d620b7c983138e 0x23f4081810701e6)) (q (w 0xc4c19843dd9306 0x2c146688773072a 0x1cd4399877d13e2 0x11c43ce83dd0282) (w 0x260c4e388fd0f9e 0x223c18580e48bb3 0x5bc2d485d909a2 0x15a42b789a50d6e)))) (q (q (q (w 0x3965c489a5191a 0xdcc35283950661 0x19442e580f10a0a 0x27d44f886c70d86) (w 0x31fc39a87331496 0x1e0423883dd0f42 0x260c4e388fd0f9e 0xc2c69d43738d6e)) (q (w 0x1344078888f119e 0x5bc2d484c706e6 0x3941df83190d6e 0x2e242b7856900be) (w 0xa44d289bb191a 0x12bc2f8405f843e 0x8942df860f02aa 0x1884334849681cb))) (q (q (w 0x5be3768669195e 0x273c10fc5971479 0xf7601489a506e7 0xe542ecc3970ee5) (w 0x1b0c36a87090ca2 0x35c0c180d08e07 0x39c079870281a3 0x1cf44fa8a111736)) (q (w 0x168c40688051006 0x260c4e388fd0d6e 0xa44d289bb191a 0xf62014c3dd00be) (w 0x11a202fc3570712 0x1c0e31083dd885e 0x1cc626d84e710a1 0x62c2ad849501a5))))))) (q (q (q (q (q (q (w 0x25c0ba817d0aa6 0xdf42ce85c9196e 0x2c4c06945c98616 0x172464a809b09de) (w 0x1726185837d0272 0xc2c2e484f51969 0x233c4b2888f18f2 0x68c0d381b30362)) (q (w 0x2c8a014c9a50052 0x320c4ec45c995ae 0x1e063d681408efb 0x7cc1b486511775) (w 0x1eb635b8b388f43 0x20aa4f9c6e5188d 0xeec36f4a3d8f32 0x2bc61b58b3495af))) (q (q (w 0x2c162b785690f39 0x2c4e2b785690f9d 0x175259aca710ebd 0x78c0f48cd716d2) (w 0x1f5e3eb88029713 0x168a604c8450fb9 0x165c4c34a5594aa 0x163c2ca8c9698d7)) (q (w 0x32060998a4898ff 0x2e3e12f8b8f0281 0x2ff45ee82d30f85 0xf625b9c1c916e6) (w 0x13442d44bdd875a 0xc0417a828c97fb 0x32d620985269907 0x1c42577caef0b41)))) (q (q (q (w 0xc92663c98906ae 0x10c46944cd386fa 0xbdc0694cd78856 0x1e9c4f8833099c7) (w 0x33de202846a99df 0x56c0ba4d1189d2 0x28b651683ce9a27 0x345621585950a39)) (q (w 0x345e546841108cd 0x9123fac3910fe9 0x346e30285ff059e 0x34425c5c7131715) (w 0x9c2304d11810a 0x10442304d2988d2 0x34ee4f883349a6f 0x168a69eca110da5))) (q (q (w 0x13a42314d3f9012 0x147a6a0c085080a 0x1b426a1c431026a 0x351e2d18d45946e) (w 0xa26a4c6b70da1 0xecc36e40298d56 0x352e18182f7051a 0x1b726a6c66f167d)) (q (w 0x2bc0694d4f8ce2 0xeec36e4d5185ee 0x2b40664d538ce2 0x352e6a586969aab) (w 0x169a684c0671a11 0x355e264844f095a 0x17526acc5cb0a09 0x112c0a04d5b83fe))))) (q (q (q (q (w 0x357e67383cc9abb 0x1742674c41719d1 0xa326b0c3f50c9e 0x1a4c5d982fd05e2) (w 0x359620984509ac7 0x358a675cceb0b4d 0xf42124d638cd2 0x10043db8836884b)) (q (w 0x2a6c28247b78ca6 0x277a6b4c81d1acf 0x27d4525864f07fa 0x1dde3bb82e893bf) (w 0xcba6b5c24b04e1 0xcca6b6c38f0456 0x129c2f64d6f845a 0x33ae67584ab8956))) (q (q (w 0x31626b1c6231ac5 0x20ec3334d718cce 0xf9422789689ae7 0x8c0694d7587ce) (w 0xb941e74d7781aa 0x35ee11a83389af3 0x1086210822d0be1 0x7fa6bec58d0a39)) (q (w 0x18842ff4d7f8536 0x116c3004d818cd2 0x1b1222dc6cd0bfe 0x12f421e4d8386ca) (w 0x146c21d45f78bee 0x15726c2c04d0976 0x194a2aec56308ee 0x1ad22b1c7071066)))) (q (q (q (w 0x362631a8d878de6 0x34c06a8023014d 0x29e0d685a28047 0x2e226cc4d90b75) (w 0x15fc0cd819905a2 0x1f444344d8b88fa 0x363e25d84409b1b 0x364608b811d0f99)) (q (w 0x1b4a6c9c1270295 0x32ba6cacb1910de 0x11421e4d978cd2 0x14b40908a5e9b33) (w 0x2d0e0218b4294bf 0x366e19e80430299 0x28d62d18a350a19 0x21a26cec1270a41))) (q (q (w 0x367e35b8afd95fa 0x2ce26d0c36f13b2 0x2040a84da38d3a 0x369e37286b49b4b) (w 0x10f26d4c1270a45 0x36ae29185210976 0xf6a6d6c62b0d69 0x5426d7cbf30742)) (q (w 0x28d26d8c14b0082 0x17b26d9cb390d3a 0x30ce20c89d11866 0x2a026dac1210295) (w 0x1ed42004db78dda 0x27dc36544018df6 0x27de04c80d68f6b 0x1f925ffcbff13a1)))))) (q (q (q (q (q (w 0x1c0430047e587ee 0xed43824db98bfe 0x27445148b4e9b77 0x36fe20c8b1e9b7b) (w 0x51a6e0c6e50dbd 0xb4c62a4dc38102 0x1934263869498ab 0x371e02582469b8b)) (q (w 0x2e54620833b18aa 0x2c442d14dc9874e 0x372e30d8db89623 0x37360ff87510f9d) (w 0x1b7a6e7ca3f0be1 0xbfc1eb4dd1952e 0xbd41ec42ff8392 0x375637486de9ba7))) (q (q (w 0x91a69ecd3d10ad 0x1efc22a4dd7858a 0x376e27886989bb3 0x5da5f1cbe30da5) (w 0x28d26eec187031e 0xf3a6efc5670a02 0x30ea66cc36919b2 0xcd41988c8b0456)) (q (w 0x378627885ba9877 0x79c1974de38a52 0x42c2874de583ca 0x37a635589249bcf) (w 0x283a6f5c08702a1 0x189c21e4ded8a66 0x27cc21e4def8c76 0x1fac5258cba9be3)))) (q (q (q (w 0xfa46facde71be7 0x3d44924df787ce 0x28226fdc6ab1bf3 0x242a6fec56d0722) (w 0x187c31b89791926 0x209c1f583e70c16 0x37fc3f18cba9bff 0x380e07d88c09c03)) (q (w 0x3816355892502b6 0x379a703c6e5130d 0x29a704c3e907ce 0x19c43704e0b8ada) (w 0x1b8416a819e9c1b 0x13c429485b285ab 0x384627b85b89c1f 0x17fa702ce051305))) (q (q (w 0x67a339c673085a 0x83419240b7816e 0xd944228b289c27 0x2ca61f583e9061e) (w 0x38561f483e70a1d 0x385e33785870dc1 0x3866009800907c5 0x1bac5584e1b89be)) (q (w 0x387e26987e09c3b 0x532710c1c50295 0xf9c6494e238126 0x13ac70d4e2587d6) (w 0x2de2c480b69c37 0x389e21784f11a51 0x1b82714c58b0dc1 0x34da715c66f0b32))))) (q (q (q (q (w 0x27b438c4d379a52 0x14cc282896d0fba 0x38b61f283e907ce 0x38be1f583e5161d) (w 0x207a68ac52f1a29 0x12ec2914e318e2e 0x77c0a54e338a42 0x70c5654e358a72)) (q (w 0x38e627786989c6f 0x51a71dc7d10f21 0x9d271ec1c3011a 0x18447124e3f8612) (w 0x390e37286da9c83 0x39162c98527097a 0x391e422830f1bd1 0xfa4724ccbb0fba))) (q (q (w 0x39144c386b707d6 0x345668a89829c8b 0x391a0c7c18f0a39 0x391e1f583e90d6e) (w 0x261c372866f0dc1 0x1f7428b818d1c8e 0x24f44c18e451976 0x1b940c686e08a2f)) (q (w 0x391c4c34e4b9306 0x63c6c284bd1c96 0x345465d87dd0a2e 0x63e4c1893d1c8a) (w 0x25b228bccef0791 0x391c3ee418f831e 0x149c2978df09a2b 0x1b9463b4d858a42)))) (q (q (q (w 0x23940b38283050e 0x239451c4df192fe 0x139c55f4a3992fe 0x183430789691216) (w 0x197c17e8496957f 0xf9c71285ed1216 0x2afe32c8abf07d6 0x197c55f860b0bd9)) (q (w 0x1aa4370897912ea 0xfac1f386e513e6 0x2afc3728a38957f 0x2afc0ac8df0957f) (w 0x3840c683e30012 0x25fc68a89871b0a 0x32ec3ee8aa712da 0x2afc68a8c6a957f))) (q (q (w 0xf3255fc96d1976 0x63c55f4d1585ce 0x63e4c18e05127a 0x2afe30686a912e9) (w 0x1b944f989791866 0x2a9c1f583e912d2 0x1b945344d8593da 0x2ccc2b28d851be3)) (q (w 0x1f744f68719130e 0x25e26c2c3e71976 0x2ccc2b28abf13e6 0x25a41f38719130e) (w 0x22844c18d850a76 0x32ec3ee89ed1c12 0x389649e818f12e2 0x352c4bc865f0bd9)))))))) (q (q (q (q (q (q (q (w 0x134c44086e513e6 0x37fc7128d75098e 0x261c6c2853b12d2 0x2ccc38c88a10aca) (w 0x27b455387c51c12 0x63c65d87dd0fc6 0x25fc47283e712e2 0x63e4c1893d07d6)) (q (w 0x2ac46bac97f1c35 0x386e1a986de9b0b 0x361637385391b09 0x2ca2712c6b714c5) (w 0x1f142294b298d6e 0x261c35b8e489c8b 0x36161f583e91b0a 0x391e29c86f50d69))) (q (q (w 0x392635b8d8d1c49 0x260c7028d851279 0x2d1457d418f831e 0xdac5d04d859052) (w 0xf9c08585129c0b 0x16144b6451387d2 0xc3c3538b190a26 0x159435b83eb07d2)) (q (w 0x39360ec85b89c97 0xfac1f4830f0d4d 0x3d44504e4f8d6e 0x30a42f6418f831e) (w 0x30a61f583e7154e 0x2492728c6371215 0x63e4c186ab031e 0x1482729c1cb0b75)))) (q (q (q (w 0x24f272ac51d009a 0xa44504e019c02 0x141c295853312e2 0x395c6fc88a09caf) (w 0x10dc28f4df98a66 0x30a44c344378262 0x24944ba8e4f0c1a 0x2a6c35586a90d62)) (q (w 0x14bc4b48cbb0fba 0x395e37889709853 0x31aa614cc291ca9 0xfac1f4830f1c92) (w 0x30a66148de90aca 0x7140a780450a45 0x2282635c1250a66 0x254c6358dfb9bf6))) (q (q (w 0x30a60c7893d1852 0x31ae025852f0a45 0x37e2724c1310a4d 0x8fc48585230d52) (w 0x25e421c86050096 0x30a60c78e011852 0x16da6fcc04b0a45 0x37cc5994e5983a6)) (q (w 0x27cc2b28e5b87ce 0x396a72ecc2912da 0x7042db4e5f8ada 0x24946b38e4e9cc3) (w 0xfa472e89870d56 0x254a6b3c93d07ca 0x19a422d4e4f9c4a 0xfa46b48b2688b7))))) (q (q (q (q (w 0x116a72ec3eb07ca 0x19a436e4e638c3e 0x21bc3798e4e9ccb 0xf9c2b68b071632) (w 0x37ea703ce0707d2 0x399e4b88e4f8a72 0x404485807b1435 0x382470a8e411142)) (q (w 0x32ec3ee89ed154e 0x50250dce6712e2 0x286c4bc4e1580ce 0x2a3c4b44a1b92da) (w 0x30a46b389711436 0x228250dc93d031e 0xf9c534853b1bea 0x24f4614896d07d2))) (q (q (w 0x386c1518a389beb 0x2b40e180cf01aa 0x159445089871102 0x2c1c26384d300a2) (w 0x113c22989d11c12 0x39044148b451632 0xf941f483e70c22 0xc240568bd69473)) (q (w 0x1ec26384d31102 0x1efc5538c3297af 0x261c5eb8abf089e 0xf9c7048b071142) (w 0x2f5e1f583e507d2 0x197c44083090d2d 0x113c2f684c709a6 0x2afc1f583e507ce)))) (q (q (q (w 0x1f144138dff1103 0x28e44858bd70fde 0x25b40c78df512d2 0x359c4bc893d1852) (w 0x15b4712418f9436 0x286c703818e9473 0x63e49e8c2912da 0x286e1c480a9033d)) (q (w 0x11aa5ebca1d07ad 0x1682614c41109b6 0x16142924c33898e 0x359e08e81468a4b) (w 0x260a6fac4e50b69 0x3c6ba418f831e 0x37fe0e385bc9aeb 0x92a70dc11b01c5))) (q (q (w 0x399e13b827305e2 0x35d270cc00f1c31 0x38626bac4df12fe 0x39a62bf8e1992fe) (w 0x11a2735c5591c05 0x18dc35a4e6d8126 0x230407d8de89cdf 0x1bc46ff4e718ab2)) (q (w 0x37cc2894dff9ce2 0x392c4c3858312da 0x39ac2d9893d0aca 0x260c6ff88a10de2) (w 0x15640e085b48a27 0x260c2898de89bff 0x392e1c883308a27 0x394a701c5571c05)))))) (q (q (q (q (q (w 0x15fc2d94e538b16 0x2cfc3358e191c06 0x187c35586a9124a 0x2ca44c34e1992fe) (w 0x279c5938de89653 0x25d44858e411046 0x2a3c315863712d2 0xf9470c89790d6a)) (q (w 0x144c4c1893d07d6 0x2492289c9830de2 0x35d435585551c06 0x63e2898983031e) (w 0x144c0c784b71cd1 0x35d657687aa831f 0x393c28984eb031d 0xd94190418f9306))) (q (q (w 0x37a66fb88a08a27 0x37de0f78a910641 0x10bc68d8c6b0c09 0x2ca44a94c6b8c4a) (w 0x1ad4594c6f30dca 0x1aac492852f0c6a 0x14ec6f44e03927a 0x37c4701896d127a)) (q (w 0x37a472f89869bd3 0x380c4b6818f12e2 0x1aac59489249bd3 0x39744ba4b29927a) (w 0x380459486b49c07 0x1aa470189249653 0x38066f489690d56 0x2a9c3e2888112f1)))) (q (q (q (w 0x261c3ee87e308b6 0x18dc72d856d1976 0x37a44b48e011216 0x25c4299896d1c0e) (w 0x63e49e8b29031e 0x2206277809b01ad 0x1a5a0c7c18f1bf5 0x238c3bb493d89b6)) (q (w 0x63c4c1477792fa 0x238e0f785da831f 0xf2231ec24d0c79 0x8f4139497d835a) (w 0x37a603e814e9653 0x1aa44c14dfb8246 0x366e0918d9a9c03 0x254a701c6570bb5))) (q (q (w 0x290a4a9c987163e 0x381e4c381010436 0x1f4270cc7dd1975 0x381c2f84e41863a) (w 0x27b45538b070a1e 0xfac1f483e71c32 0x1b944a94e07831e 0x242c29d8a450de6)) (q (w 0x381c306860f12d2 0x1e3c4c3495387ce 0x1ad435586f30dca 0x1e3e4bc861f07ce) (w 0x1e3c716845b130d 0x260c4a989790c3e 0xcea703ce0112ea 0x38b60c78e19824e))))) (q (q (q (q (w 0x37ee6fd81891a85 0x24c4028c3308d5 0x10f41238a4b0c76 0x12ec5fc87011976) (w 0x49c29085230aca 0x38b4165818f0a66 0x30ce703896d1306 0xcf20c4c189029d)) (q (w 0x25b40c781271866 0x38bc7284c339c0e 0x2302703c60b12ea 0x14e407d814b03a6) (w 0x14422989689c9f 0xf9c0e98151184e 0xf8c07d88c107ca 0x2d1472781230232))) (q (q (w 0x14e43058e07103a 0x38040c78c3312e2 0x14e460686ab124a 0x11aa460cc3312e2) (w 0x23044c14c338126 0x38060e3814a9183 0x622703c0270299 0x2fb419d852108b2)) (q (w 0xb641e34189824e 0x1aa420744598712 0x39464608e4f9c0e 0x242a65dca9b1975) (w 0x254c71789790762 0x103c01386ab124a 0x23040c7897f12ea 0xf9c58389870d52)))) (q (q (q (w 0xec665d881d07d2 0x25c429c8bd11ca1 0xec61f483e70762 0xec24c3c95312e9) (w 0x14cc72743b19be6 0x23041d8896d024e 0x37ec1f143b1831e 0x49c70381891c5a)) (q (w 0x626460853b031e 0x2a3c1d84bd18762 0x2f444c3896c9977 0x395a4c3ccbb12e2) (w 0x2f444b6878f8f1e 0x261c4bc86250d6a 0xec61d8853b0d52 0xec4305878f0d69))) (q (q (w 0x296c703840e8f1f 0x25e43c7896d024e 0x1e3e0c786a91182 0x25c40c4895312d9) (w 0x1e3c30689690de2 0x182c35a86a912ea 0x2ca448541898762 0x103c5008613004e)) (q (w 0x182c460818f12ea 0x14ec4b48abf12f2 0x62635483b10312 0x51a1d8c1a3029d) (w 0x6244c1440f83a6 0x18a404582728313 0x23061b283c88f1f 0x1184694849b0821))))))) (q (q (q (q (q (q (w 0x11cc26f8d4c92a7 0xecc61e49698dd6 0xbdc146837912eb 0x26c0bb49798606) (w 0x36c3c649878ab2 0xcbc6b683330716 0x29ae1768a6a9403 0x11ac25e80450881)) (q (w 0x9442294abf88c2 0x29ca5e8cab70832 0x27ea65dc395072e 0xb141394d4d8d6e) (w 0xafc1174df384ee 0x319a117c5ed0be2 0x1adc6a34dfb89ba 0x3ac07e870c9c5b))) (q (q (w 0x3c009883e9c5f 0xcc2727c8b10012 0x27b44f8810b141a 0x395e1a7828c9ca3) (w 0x2a2a72dc11f066d 0x1dd46964e5d823a 0x39a61b686c69cbf 0x2e421a84c10a4d)) (q (w 0x52c047853c9cd7 0x327c1004e71828e 0x1dbc3848751021e 0xa6c3654e738ee6) (w 0x27d4548836d0642 0xa0414383829ceb 0x39de2538426850f 0x144a73cc6e51201)))) (q (q (q (w 0x1682289c1e303ce 0x2cdc2894e7b9006 0x22da59bc8d706ca 0x1aac0dd88d715be) (w 0x1adc0f181e70296 0x21143e983c2916f 0x14cc475856d09f6 0x7a40f386b7116e)) (q (w 0xf0e73c86f311be 0xf0e1e186f111dd 0x236a45bc7a7078d 0x23ac2b6811f0e7e) (w 0x23bc48086b70242 0x79c0f286f10dca 0x1e2a39fc6f311be 0xf0a56fc5131a7e))) (q (q (w 0x13ec3f443c38e7e 0x2adc51f85108e7f 0x8f419c47e98832 0x1a1e34385da9a7f) (w 0x1faa5facbf50be1 0x17ec6014e79998e 0x29d609a8a748bf7 0x175273ec6ab11f9)) (q (w 0x7a40f18e7f87ee 0x17e62fc82469d03 0x3a0e11d81230679 0x1432530ca610a19) (w 0x2bcc3694b419682 0x17ba743c3911d0b 0x15b43684e89954e 0x16a2746c6b71d17))))) (q (q (q (q (w 0x7145eb4e8f89a6 0x2fcc5ef87c297af 0x2b8c3334bdf9b5e 0x180425e843a95c7) (w 0x48c03d81469b5f 0x39f428988d69d23 0x24f6337893c9d27 0x1adc47b845b1201)) (q (w 0x1f745538845156e 0x14ec47988e7169e 0x79c0f286b50d52 0x2fba0f4c4fb03d2) (w 0x2aa4740445b8712 0x239c47988f7156e 0x79431a862b0c3e 0x79647e81e90c16))) (q (q (w 0x7960f283c311f9 0x7a673e80f511ad 0x2f220f2c1e5112a 0x24c29e43c38a6e) (w 0xf6247bc14b028e 0xc841c482d906ae 0x1da438b8de518c6 0x235c0f181e70f32)) (q (w 0x12dc2de41e39cfa 0x2aa673e8b3683cf 0x15942c18adf11dd 0x23ac55483890dbe) (w 0x2aa673e88d703ca 0x23ac56fc52b0d69 0x14cc5444b3783ca 0x2aa40d988951793)))) (q (q (q (w 0x7944758b3711de 0x3a047188e9291df 0x23cc305863511ce 0x1b944774aa98d52) (w 0x184c74048ef9552 0x2cde4318b229553 0xd942898c638e2e 0x23bc4808e7d11ae)) (q (w 0x14cc07a88948a27 0x39f446b86370d6a 0x237c37981e511d6 0x1ac5c448d78a26) (w 0x225447383f70c26 0x1aa4299852f11e6 0x1bcc0f288eb0d6a 0x235c469851311be))) (q (q (w 0x22542998c0291df 0x207c0f188db03d2 0x187c47988e71552 0x23bc305862b0c6a) (w 0x237c37981e511d6 0x78e46b88d30a26 0x16ea0f2c11b14b5 0xf820f4c1dd09ee)) (q (w 0x13cc650451386ae 0x78c47e489583ae 0x6260c488a083c7 0x1f2a2e0c3eb0b81) (w 0xfac3d247cb87d6 0x228670481888f4b 0x792292c5290a49 0x14dc42741e58a62)))))) (q (q (q (q (q (w 0x234e1858ce0909f 0x36aa46bc1d7130d 0x11fc4b448db8016 0x21de001887691bf) (w 0x2bc2473c6131939 0x1bb45ef48eb835a 0x23ce3078caa91df 0x21da0aac60f02a9)) (q (w 0x11e40b7487780fe 0x2474048888e82df 0x247403f898491fb 0x25a62df8b0e9203) (w 0xd0c06d8ce50f19 0xccc12d83210572 0x1e643b48717161a 0x1e360f18225061e))) (q (q (w 0x1e3412d82930641 0x89418787690e2e 0xb0c59a825a8f1b 0x554112860f19ce) (w 0x339406d8708930f 0x27c42ea83330042 0xc3c3b0875f13ce 0x7dc2df8327031e)) (q (w 0x2aa60f182250c1e 0xc9c0c780190f19 0x1ae427f87f695e3 0x1754451801d0e12) (w 0x96c01b8af1103e 0x63c3b98aa904ba 0x183c2f880e5064e 0xc3c4c385bf044a)))) (q (q (q (w 0x78c0aa864303ee 0x1aec4bd87f6930f 0xa544c381e3091e 0x2bc440f85d50ba6) (w 0x190c0728327031e 0x97401b825b02aa 0x16fc112860f0be2 0x1dbc5de87ca81cb)) (q (w 0x1b4414e82c30686 0x21bc65686c313b2 0x2c644fa87d10f3e 0x43406e89db0fd6) (w 0x13ec193818f062a 0xd0c3b740dd83c6 0x2764368829d0586 0x27d44378cad0d86))) (q (q (w 0x43c28787eb1632 0x1c9439386fb0836 0x1c9e0f18327031e 0x276414e83430bb1) (w 0x27d44378cad0d86 0x17660f187eb1632 0x33d4361829d0edd 0x1f44422886910ae)) (q (w 0x78c1958343072e 0x3fc0b5854e9553 0x1f44656831b08e2 0x1b54434886f13ea) (w 0x105420c87a51552 0x1c2438685d90a16 0x63c087810b16b2 0x5ae0f18727064e))))) (q (q (q (q (w 0xa741a183970ac5 0x21bc65686c313b2 0x276c3f58b1913ea 0xfdc27d80dd02d6) (w 0x3760f183f307f2 0xcac38687a51089 0x276420d8419021a 0x27b4508850b0a1a)) (q (w 0x5ae0f18327031e 0x5ac42b80dd0d8d 0x37627d83f707f2 0xd0c1cb829d1cbd) (w 0x1b0c36384150832 0x142c4ec86d119ea 0x2a6c4f68a1110c2 0x13ec06e85050fba))) (q (q (w 0x2c2428240dd83c6 0xcae27d83f702d7 0x3842200c1e30801 0x71c0a845638dd6) (w 0x206c5e885d48bb3 0x1f743f18aa70f8a 0x1c9e2df84fb169e 0x2aa628181050a1d)) (q (w 0x13c42a14af18832 0x276a584c5b70b72 0x18c41374a039406 0xba43bb8778961f) (w 0xd14197477783c6 0x10642f643458686 0x342a59ac5bf0ef3 0x14b40f44b899372)))) (q (q (q (w 0x41428641e98b06 0x1ec11d827297a3 0x1e6c3fd857697bf 0x327620c850e8ff7) (w 0x67c0d081bb02cd 0x1006200850482cf 0x328608683150665 0x27d45258acd0a09)) (q (w 0x1b1c0108d2e959b 0x78c4fa8a4b0a0a 0x1bec39280fe9957 0x46c0a540ff83c6) (w 0x338608087e88e4b 0x211a33ac6750dc5 0x2b62685c11d022e 0x4c00a4ad9861e))) (q (q (w 0x2236446800f0012 0x3fa0f3c1e70b6d 0x34be085810d021e 0x36ae27585590b71) (w 0x1b1a6f2c3ad17dd 0x6bc6bc4e0986d2 0xc3c67783c69af3 0xab472b4cef8722)) (q (w 0x29bc0bb817905a2 0xe408942d18336 0x1482089c331065e 0x1ef42134e118256) (w 0x15c42b98a729caf 0x13840044e5f83c6 0x78c39b44e189da 0x2ef60f18bbc8e6f)))))))))) (q (q (q (w 0x228a50cc1e31431 0x78c37d48a383c6 0x60f180008df7 0x25ea37fc1e30dfd) (w 0x78c386497b83c6 0x2d660f18b588e1b 0x1dca384c1e30e11 0x78c3ba477383c6)) (q (w 0x1dbe0f1876e8eeb 0x1daa383c1e30e0d 0x78c13f476b83c6 0x24360f1890c84ff) (w 0x1d1a63dc1e318f5 0x78c539474783c6 0xd1e0f1834694e7 0x3312698c1e31a61))) (q (q (w 0x78c1cc4cc583c6 0x2ace0f18ab28733 0x280261dc1e31875 0x78c65d4a0183c6) (w 0x38be0f18e2e9977 0x8c20f1c1e31ce5 0x178c739c7090eb6 0x3a0638487729cfb)) (q (w 0xb9666482e514e5 0x3a4e4ce81f71221 0x1a4a74ace2f08e1 0xa7c3494e978552) (w 0x1bec38d4e998556 0x38c0710df7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(17,515044718053547161499015979150),(20,8412530502476195242009),(35,113260906021007),(47,1153027619290603581),(56,178283314408939000453610389508),(83,1585320401457127453),(91,8301967182757513920662),(96,45199228300413280565343183557747605510),(104,7674638251220450508936),(110,4686022485559650885687),(111,1270064574820999191),(114,59488956659663841706005026728650768388),(118,140203303690438),(127,19949194611139032089935876),(136,14462490561363849658374),(137,767606847874518221259964350482),(138,972895730502393991),(170,13208364209366676987945),(175,999920078253432979),(179,549711270910478341008260219022),(181,3837292106486395731976),(183,9408879921819226218658),(184,8191349768708831756430),(192,105014166208659),(196,548888),(199,1491011),(241,28317776298909169624835092882556359134184931999748),(242,1040449724912705683),(243,9445746396616225054880),(244,9445881507353757687953),(255,10773132750418941878276),(256,10773348923201055662084),(257,10773348927599370608644),(266,810742502202318980),(267,131401304367238),(268,1026919682631049348),(271,17114521793),(279,7261830578286269596025549368918022),(280,10847144907794660253702),(281,10847144912193109417990),(290,819750800968704134),(291,1035923583082487942),(292,1035927981128999046),(293,1035927981531652230),(297,31435650338658765257310216),(319,1806001728584532012),(323,105565801316527),(338,1153052362061512877),(340,1144045712428351662),(360,4746633559128831132592460893724822),(362,77380661294717441678770326),(370,144294679032498808326202026140991415001134),(373,18740379517029239962648584),(383,70729281746455554384216209),(395,14905230450026009223186),(405,3837377678728076271624),(418,1396149423549374502),(419,262462330902642123870004674578),(422,38387896201692564689485856),(432,25501851677),(441,136353871831166),(443,8633945525139679756445),(444,8633927506343123763357),(451,103915929854108),(460,38085074315869460290191404),(461,14757962747159199006766),(464,9408893426020367302818),(472,972861642218995745),(478,628940642424331266672850813070),(481,1013420428419661977),(490,636364051456599911014700556424),(494,70126220906306276918108296),(497,80273342496835),(502,887298196832829572),(503,896305396087570564),(512,6896266878035208551691605457813508),(517,125358017413317),(518,112163609419908),(519,1013396238090027144),(520,125358017388676),(528,108202698242201285713911815),(530,12027664488512367419431),(531,12027736546106405347334),(532,12027736550504854511622),(539,999917878962151559),(541,963883583378350214),(542,1035941177416278150),(543,1035945575462789254),(544,1035945575865442438),(556,1441256895997812796),(557,140754602958911),(568,15053020595190753755202),(570,923326993851793540),(573,932334193106534532),(576,986377388634980484),(578,80273342496875),(582,16644276249),(587,1153052362061488304),(597,13208337187768711651407),(609,1013428127551529110),(620,77379554490087314904653984),(624,8634089656273022886021),(649,1153027619291398205),(650,70730462401132714161053846),(651,19647332235249081641074710),(658,123709488177287),(679,15827855906080488570906),(686,15034196124),(689,9408852909568585629841),(700,122060220711095),(736,222108194734179),(740,571992890965196832),(748,123709554892936),(763,1076488417469587590),(764,5192928278381913432489696792207494),(765,8597155634077945364633),(766,8302025743849005645984),(771,1148545463832068262),(798,9150634525732254580777),(809,1639370194458083372),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(825,1148545463832142025),(826,1148544913472209071),(827,1144045712428294318),(835,9482671414907495653540),(851,1927607717301207090),(893,1193490186344906756),(894,8191210140627708854419),(895,1769950938648330244),(896,1121523314164293729),(897,8523368657784785150088),(898,12752183449),(899,1751958533056086060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,11437553318590417379366),(904,27984953404),(905,3449113),(906,4685909891720340357152),(907,3547445),(908,1540300898059345990),(912,3318031),(913,3547409),(914,972895727750684819),(915,31435871794170938729725993),(916,3186967),(917,7010469897823791005838),(918,1720444884026376251),(920,136354073288905),(923,7748194942241065255946334895611948),(925,3514649),(926,3547417),(927,3800484190580187103254),(929,3318043),(930,3350811),(931,519972560299795235629690440237428496515116),(934,3318049),(936,3252517),(938,3350821),(940,3252519),(942,3350823),(945,3449129),(946,3481897),(948,3547433),(949,1769972931565568044),(950,8458747765989792588135969497448466),(951,1783483730447679532),(952,124826092160020613624643610),(953,1819512527466643500),(954,1842030525603495980),(955,1176501089039917271056484411686916),(956,108202919607636519910301769),(958,572010485298741280),(959,126035017979635242799349786),(960,19647332235236435579551752),(962,2531625),(963,3579091736498885148704),(966,4828598637445691263816346858752586513947852804),(967,8523301078498788278405),(969,3449143),(972,3547447),(973,14499618272979467206722),(974,14942340130748496445506),(975,15385134048311459332122),(976,36876074875914471537483817),(977,22817759300),(978,224307217989731),(982,572010485298724896),(984,3547457),(985,3252551),(986,486442091439161376),(987,32946918275626545650696196),(989,3252585),(993,8633945525140149616802),(994,3481929),(995,118761685434463),(997,218259904036963),(998,756685010740740136),(999,14610298737421724516418),(1000,1878068121400131634),(1001,1896082519909613618),(1002,12433582936723997425730),(1003,1589840494832894014),(1007,31435650338658765257605152),(1008,31435650338658765123092488),(1010,3984965149813350408228),(1012,31133566520765789206003734),(1014,4685932415216370892853),(1016,12950091770787864870978),(1018,15237582613718174720022),(1019,1945622115810689074),(1020,11843278096073809510408),(1021,311992929976338370547801489474),(1022,1026900988382969956),(1023,900800198816596040),(1028,3514721),(1029,864771401797632064),(1031,1143994578694602878),(1032,963850593599782998),(1033,819735405523927094),(1035,1878060425221546052),(1036,3449189),(1037,3481957),(1040,257522661737848330074049527816),(1042,3449191),(1043,3481959),(1046,1035908187637710950),(1055,684627416702812184),(1057,136904701649112),(1058,1860053722890649650),(1059,1008886589873487968),(1060,810728206269186100),(1061,7084373967159050666048),(1062,126034354072493372836585513),(1063,1040455222470844551),(1064,136354073264332),(1065,1116993323170717828),(1066,1724912745834758166),(1068,2924873),(1069,9445804950009323200717),(1074,15237582613718174720038),(1075,574473093641759578005508784260),(1083,8523422693281852891271),(1088,7563957791726800871560),(1089,8302007721203017785480),(1094,981897982155816976),(1098,8301940153461960220805),(1104,188022327369783),(1105,484579372508127609298420768501293839138852),(1115,1855518784765788208),(1120,1441187619047645216),(1129,140200686092433),(1131,1013422626637562001),(1133,8486475169636828758163),(1135,1148545463630962895),(1136,8486403092793753395252),(1137,1062977070777794597),(1139,12101519019901194674201),(1141,549492485215731741),(1143,9408893426019696132256),(1145,31133566403654604560826376),(1147,74961665921315270439411862),(1150,1117003217700716560),(1152,9150490364358582894632),(1158,983027757818548728225922727940),(1171,1144039663100477509),(1182,9445881511201511907504),(1183,98966516015165),(1193,71637415128356456089854150),(1194,4685896380920115945494),(1204,107598235332395619655786537),(1205,6752319063033396625460),(1207,1071984270166646953),(1209,9445881489758954578080),(1210,140200350539933),(1211,633896029395852146353091379345),(1212,77077654891907956163715217),(1213,32039596730626465721270276),(1214,11806353092076257116189),(1216,107606942578448361772064836),(1218,136349240836228),(1219,886396201694690895436865437737),(1220,15385431333716494164036),(1256,12618036868861838114889),(1257,12618036870511105556559),(1258,99517413433477),(1259,103366241099909),(1260,210015244501054),(1261,188022797295638),(1262,779213455983091866),(1263,27985223757),(1264,1720444882952806462),(1265,69823140833611887920095368),(1266,77077323026176458423279776),(1267,3416421),(1268,28412966809682178847457288),(1269,1148536666665377990),(1270,3383639),(1271,2810185),(1272,3383607),(1273,140204444541150),(1274,3416445),(1275,62870636653085369849487496),(1276,549498534677430352),(1277,549498534677430304),(1278,4501460470880117825568),(1279,1396146124611698710),(1280,421967749342159461738282148311800177803268),(1281,154487692648470),(1282,1396183508611162134),(1283,13023973324872827199510),(1284,12655038443398636167190),(1285,1013432525396541492),(1286,1540282755446104086),(1287,122060287959193),(1288,3383679),(1289,3137917),(1290,846764701413171340),(1291,84122774044758),(1292,2150190453584585897409895756611588),(1293,999887088273317903),(1294,1053948428495978658),(1295,972883632652992648),(1296,13208364209916567396422),(1297,1121515614495309896),(1298,119307280056392),(1299,119303454654488),(1300,2810197),(1301,136350247157824),(1302,1715907196182986784),(1303,9408695258289840373902),(1304,311992929939422362203222278210),(1305,9408708756992618053774),(1306,3579091736498884837398),(1307,3137889),(1308,14093884482798926438455),(1309,3121461),(1310,2941239),(1311,2941271),(1312,2548021),(1313,140200014823574),(1314,1153058408301666473),(1315,13134550210373355077668),(1316,17114259606),(1317,3416405),(1318,2892117),(1319,7674552683927042113669),(1320,1044962120432017577),(1321,8560329699926144901289),(1322,176478126587936),(1323,2629941),(1324,1932097572764778528),(1325,1040450275608436886),(1326,3449173),(1327,15101255833),(1328,115465033918161135642271766),(1329,14093884496543291547703),(1330,3137857),(1331,14056914437307206746182),(1332,140754200232137),(1333,8633945523490613698722),(1334,977380085454143540),(1335,8191061518541202309262),(1336,1860020734655873062),(1337,262470492037476332793191841836),(1338,118209782292615),(1339,136902620020788),(1340,13422362676),(1341,7933005284632488460420),(1342,103366241132713),(1343,12282150975),(1344,1153061705292841113),(1345,1121514518205350023),(1346,140203706245310),(1347,14429962423),(1348,140202229817497),(1349,972863841443692680),(1350,8560262140434176327816),(1351,16711950537),(1352,3416373),(1353,119307279974472),(1354,12581165904211053658180),(1355,9408893424920318804130),(1356,1724914395571945504),(1357,3514709),(1358,6641553030194527731764),(1359,7895931627206777421888),(1360,1044941227764777096),(1361,127554691555464),(1362,1013428677844189334),(1363,3383655),(1364,1540278906014343187),(1365,1720444883154198590),(1366,13171443699621292458022),(1367,110512261324936),(1368,9445881507353825247385),(1369,14647012062339038109700),(1370,8191340745016902598798),(1371,13208332683068834390054),(1372,127005875314838),(1373,633896030576569881606447734944),(1374,1153027620230996128),(1375,591805464962424588981524570308),(1376,10939973686),(1377,9445804932963134414984),(1378,905329639316308104),(1379,3121509),(1380,549472143445213220),(1381,7969898751338826875025),(1382,229256362344525),(1383,4685765761687045423142),(1384,1157562003633455128),(1385,11437553318590417354790),(1386,1855518784765788192),(1387,140754602934447),(1388,571992890495377446),(1389,257511175503540295367743766536),(1390,8560262140434176311432),(1391,1153058409375604951),(1392,3121495),(1393,311994441502525245713119985710),(1394,274854729019115366590001463342),(1395,3449175),(1396,3137879),(1397,1724930340168548422),(1398,3449161),(1399,31435650401713008532815880),(1400,12618036865012607426579),(1401,3137847),(1402,38387896201690914952200230),(1403,869298093987987519),(1404,1157564758922084416),(1405,99135643779503741924089881),(1406,25703694396),(1407,23690428476),(1408,549492486222348320),(1409,1387141674270367780),(1410,122408425186410819356295234),(1411,12618144956902162448454),(1412,633900261816965561004399526040),(1413,11806488200064608370720),(1414,1396149973036736550),(1415,9187509969790390550692),(1416,4686022487209387999264),(1417,119688342092277903713206338),(1418,10330361346455935041553),(1419,210562987049040),(1420,3514711),(1421,1400667318371532822),(1422,89464348029142593159110694),(1423,572010484829044801),(1424,193528073035808),(1425,25502408764),(1426,155035032059931),(1427,107598124629397786098835497),(1428,8560329682331811217544),(1429,77379886400858107520745629),(1430,3579091724402914983968),(1431,1026930679088717888),(1432,1585320401457127449),(1433,188022797295686),(1434,108202919607636520111628361),(1435,28992069692),(1436,549492487161872416),(1437,188572754493472),(1438,486444290596741180),(1439,77380034159485224383807692),(1440,28412966863738020437475350),(1441,127558852092039),(1442,3514697),(1443,1121506819476529305),(1444,257515709381291302889053274120),(1445,120411020517526),(1446,9445786914166779691165),(1447,186923755389001),(1448,98966515908633),(1449,136901278072884),(1450,3121493),(1451,1153027620231151773),(1452,1787965337157812228),(1453,139654687866980),(1454,136903559774294),(1455,77380439978843247753101464),(1456,5192886189328711124974250772463760),(1457,12953510038),(1458,1153052362330144849),(1459,136900472766504),(1460,2924841),(1461,77380034159485224383545516),(1462,1026930678283411508),(1463,8191210155471317213334),(1464,864795044384964763),(1465,9445786914167115235473),(1466,6641476438213530296372),(1467,17114341471),(1468,98967321116697),(1469,1157562005512503348),(1470,114861087431616193937047612),(1471,99135754459968184181399577),(1472,4501442454830058807313),(1473,7379454324941129851014),(1474,1481701871268839432),(1475,12080873497),(1476,1026940575633997924),(1477,1265547233580154912),(1478,1720444882952634419),(1479,257506036793998641153001570312),(1480,26297162157928486757777430),(1481,89464347903039054343880729),(1482,1153061708312879287),(1483,22818627666),(1484,1540314091997552710),(1485,10330424401798990340103),(1486,1540278906014556182),(1487,10330505466592283009046),(1488,571992890830938144),(1489,232759024104956945363508576273),(1490,89464237222577360865640456),(1491,62870636653085369849487502),(1492,25501859891),(1493,29319919505397767626555414),(1494,7674624745369370738828),(1495,9371909852130196578344),(1496,10537320595),(1497,140203706269883),(1498,176478126473248),(1499,3579028674008131698720),(1500,118759538032793),(1501,36876222463396002239316004),(1502,314470321470415540720478142508),(1503,100066027552821),(1504,13245230645675735433224),(1505,2548009),(1506,1153058409375604889),(1507,19647332235247982129479712),(1508,140204444410009),(1509,139648446742581),(1510,117658213859381),(1511,1121506819476553881),(1512,12617996332616565071891),(1513,11806208974137992675345),(1514,549492487161913373),(1515,70729281737441757120184473),(1516,8191327255110284394548),(1517,140754603065569),(1518,1153061705292939440),(1519,8560113501852780404871),(1520,7674638264415596716168),(1521,1616862093402554430),(1522,1121523316177813670),(1523,196271013724220),(1524,1013428677844263110),(1525,1013430327178879174),(1526,972895730301067411),(1527,140754602959038),(1528,77379886400860857709117600),(1529,1153027619627049120),(1530,257522661627167870579594543126),(1531,9445746381770938777757),(1532,13356163207),(1533,13171443683126738976776),(1534,1585320400316006417),(1535,7261949420530040974526888299511846),(1536,8560302678878136598664),(1537,8486475169635688054937),(1538,140754200355032),(1539,12654934849062871531528),(1540,1535794549719973938),(1541,7969745628951496278151),(1542,136904768757976),(1543,633896029395829624506663829661),(1544,36876074875930963876356137),(1545,136904970149960),(1546,9445746394413442785361),(1547,9445786914167584997536),(1548,9445746397715736682656),(1549,9445746394417134698656),(1550,36876074875930962869690397),(1551,968374536138596406),(1552,9445746394417134690464),(1553,77379554463061318959366301),(1554,77379554476576516559077533),(1555,972888031169290373),(1556,574473094970060278545219911812),(1557,12282282007),(1558,12281241623),(1559,136904701649049),(1560,140754603065439),(1561,70125667467947571225632921),(1562,127558852329543),(1563,886468435123296013548869959702),(1564,13208765030283403345958),(1565,421967749342159460831587756568784098344964),(1566,104466222637213),(1567,7969930299079226622021),(1568,140200686051494),(1569,103366240837765),(1570,1873567272162672702),(1571,140754603008222),(1572,99135754491495030840434705),(1573,127005875159175),(1574,15348186522466875359270),(1575,8191210148874247389329),(1576,7674750854956036792455),(1577,9408893441963420123298),(1578,16040517807),(1579,12282355862),(1580,13208364209916567396390),(1581,141303889010814),(1582,999899734335553686),(1583,9408893420521534013590),(1584,8301827554674377588872),(1585,20737679420),(1586,140200686051478),(1587,8781650092566125265041),(1588,14429667475),(1589,9187518998432269648040),(1590,77379886544978794094362786),(1591,210015244632126),(1592,93701196901639459355156502),(1593,17114259609),(1594,77380661348783180349800610),(1595,77380661348778229326250146),(1596,14429692051),(1597,25994340335139282386731012),(1598,99135754586070623149162501),(1599,1004420928095387712),(1600,17114521783),(1601,1053948428160475298),(1602,572010485097414688),(1603,14429986999),(1604,1396149973036482579),(1605,1396149973036507155),(1606,136353871831094),(1607,1585336894333083680),(1608,140754602877118),(1609,108202698242201285109932073),(1610,136354408882380),(1611,981897982156210240),(1612,62870636594536924620849285),(1613,1396183508611162150),(1614,12618036865013211799574),(1615,11437229051169969717255),(1616,1396163716931960851),(1617,1148524020469465248),(1618,869298094457880736),(1619,3137817),(1620,117268165960611931365933084),(1621,69288483996728459121968366352829923334),(1622,3113067),(1623,9408911462958999412898),(1624,972895730905170070),(1625,25501859899),(1626,122060220317767),(1627,136353871487108),(1628,1720444884831576111),(1629,2576128490155799620174094440783916),(1630,140754602934455),(1631,1148524020469465245),(1632,118761685827767),(1633,14094708658021262041135),(1634,32038895664264827462058000),(1635,1878100557395959876),(1636,262470492148165809933201719312),(1637,1603340298196131876),(1638,1153061707239137463),(1639,13208337187766832357414),(1640,1396146124343336982),(1641,106115020128413),(1642,11437229051170506792998),(1643,579421832775745762476176982148),(1644,1711543784623677472),(1645,229255154540621),(1646,25501900859),(1647,9408902454111484059824),(1648,45640750174646680762785830),(1649,7674633752568625479820),(1650,13208337187768711176199),(1651,13208337187768912715823),(1652,108202698242201286787850313),(1653,886471457437845056170932953120),(1654,1396220891536703526),(1655,38385793119740276307787798),(1656,13134568226422474448964),(1657,118210252169382),(1658,210015244607582),(1659,70125667467949770584162437),(1660,1153061707843354814),(1661,1071984270166909129),(1662,140203236450505),(1663,8560194582591139094664),(1664,99135754491495030974652441),(1665,10920940888539839660037),(1666,1441221704109482016),(1667,108312969494662),(1668,99135754568056224505602065),(1669,1008890439305035872),(1670,14021164873360542892076),(1671,140203236507838),(1672,8560262140434175893637),(1673,986391683225854092),(1674,11806208975237504303121),(1675,70126110225834137407783044),(1676,14610186140833836236816),(1677,8560329690579020873862),(1678,869294795519344656),(1679,1783486482179801134),(1680,1144020420103487504),(1681,140754602934479),(1682,932341890627543180),(1683,127008023109777),(1684,8560262142083443769477),(1685,269902968788186869195566759980),(1686,1837529677708247086),(1687,26296571794562482897608708),(1688,14905446628855839596585),(1689,127558852468911),(1690,981902380337037398),(1691,70126110225837986101665990),(1692,74961075566961964667256977),(1693,1860020734655774742),(1694,1715941285204705342),(1695,127006345191593),(1696,7969916788280344584325),(1697,8191327264457543311495),(1698,1589840495638331486),(1699,4686022494356415168544),(1700,210015244632158),(1701,633902377916819282314099179665),(1702,572016532814282784),(1703,140754602672303),(1704,936844940499099788),(1705,17181958319),(1706,6493974569610130817159),(1707,871608923411475773052359835680),(1708,1531283803736940626),(1709,59156568533555079796155685157518770180),(1710,84627796074365790785314838),(1711,7261894951168312449307894763348000),(1712,13134550210374361784393),(1713,631420755293017883389604470946),(1714,12101960372664677203976),(1715,87971198992519),(1716,23958536260),(1717,4706088535477877643381044008779910),(1718,11437445232199360462895),(1719,11437445226701466550279),(1720,7424248318089640411995964524838950),(1721,1765480330611507246),(1722,2695489),(1723,7674638256168252850309),(1724,11806208974138261053457),(1725,104465886994601),(1726,1148538315999994054),(1727,10773389459995748507652),(1728,140203236335814),(1729,1711434935858372661),(1730,108504818881517118028062745),(1731,136904768684225),(1732,136903694819521),(1733,68010157747887788702957702),(1734,1724945734069534770),(1735,1035950524204638342),(1736,756688860172288040),(1737,972895729294246041),(1738,1544804499364626494),(1739,9408893446911222489250),(1740,1035941177416278153),(1741,118759537975431),(1742,999917878961954969),(1743,25703735356),(1744,572008833883742237),(1745,436900846471970848),(1746,972865490711093381),(1747,140204444549336),(1748,972895730301067417),(1749,9445746397714998100125),(1750,140754200338648),(1751,70126220897290830721892486),(1752,118757994471559),(1753,3579091736497408442390),(1754,118761685516441),(1755,140200685994137),(1756,1121527164670107745),(1757,12282355865),(1758,3800484194429417701449),(1759,4685936918815998287937),(1760,140204444467390),(1761,720660063086321797),(1762,1153052358302605393),(1763,1035923583082487959),(1764,9445881510101060608168),(1765,1121527164602982497),(1766,17614096554156082120610028742137651204),(1767,12654934865557425012774),(1768,77380661348778229930229922),(1769,1153027620231151791),(1770,1148554809076883646),(1771,1035925232349929606),(1772,15200585535083281694728),(1773,9445795942809799827632),(1774,1004423673720004748),(1775,436899197472735254),(1776,9445746397715736633504),(1777,9445746397715669524640),(1778,140754602959041),(1779,12617964804669589348377),(1780,7969898751338826875015),(1781,972870438983245957),(1782,136904097587353),(1783,9187528000683587739782),(1784,140204444418249),(1785,1044931332160127112),(1786,68010268698602297154412704),(1787,1878091758349754418),(1788,972895730300936327),(1789,8781650092015966797969),(1790,103670074941846170930438166),(1791,8302034751047790600349),(1792,123709554892950),(1793,1044961020786090148),(1794,571992890495205405),(1795,972885831676248197),(1796,208915397091373),(1797,12987079838376353341469),(1798,1153061707239112879),(1799,9445746397716005183689),(1800,122060287959187),(1801,125906699329705),(1802,10330505461644010897425),(1803,1153061707440578750),(1804,118210252169369),(1805,118207836004499),(1806,1148541614534819993),(1807,31435650307130816536387592),(1808,118760209064086),(1809,972888031773270166),(1810,1720444882952658999),(1811,70126220946839223790018693),(1812,1153061708313141438),(1813,140754602811582),(1814,572017632325910560),(1815,224854557499398),(1816,2924853),(1817,118761685901462),(1818,1121520015226642582),(1819,972888030699503761),(1820,9445795942808457445521),(1821,1400686560898859058),(1822,92919001432209),(1823,1044928033423761544),(1824,15385134050509878370341),(1825,140204444598494),(1826,15680200877151237996552),(1827,1121523865665151129),(1828,122060220711047),(1829,11437553318590417354774),(1830,77379554490089513994952861),(1831,981897982155882520),(1832,15237433991081979469849),(1833,9445881507353825247377),(1834,122060287959175),(1835,15053002574194771812358),(1836,77379554490089514531528857),(1837,104465886920857),(1838,972863841443577991),(1839,2576128491667288936085707345477676),(1840,9445746397716005191837),(1841,17114800359),(1842,140754603008190),(1843,70126183859670450447646854),(1844,208915396993069),(1845,69823398966405338145874054),(1846,70125667467947571359850649),(1847,140754200232105),(1848,74961665921310322167300241),(1849,252559716987521837668862312452),(1850,229251731570733),(1851,12027736547755672788998),(1852,1544834184970543172),(1853,226505905651792),(1854,2251607453362558651177463149805572),(1855,13134550210374361751588),(1856,262463237744553761983627837444),(1857,100616656593031),(1858,1400689311288770622),(1859,11474446838077608960055),(1860,15237506058024618049574),(1861,14093884496544365551703),(1862,1720444884026662999),(1863,1585320400047570961),(1864,824251651280019591),(1865,8412679160296561352741),(1866,32039854985043497655377926),(1867,628944875140655635248625090734),(1868,1071984268623061157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6e10087090ea5 0x73c74dc08d029d 0x3a7646788b3111e 0x4c004800f108d) (w 0xc6c07f4e9f935e 0x171406d803b0fa2 0x142c4ed802102da 0x2b9c28286c70d86)) (q (w 0x21a44358a4b13ea 0x62435b8e2d1d1a 0x11c218dc56d09f6 0xe2c6984ea18e1a) (w 0x113a751c3c9079e 0x2fda752c4c9082a 0x3a145864bf786ee 0x3a161158663072e))) (q (q (w 0x9ba753c12d0a41 0x16f2012c275004a 0x5f2754c1df0a5a 0x1742755c2b1055e) (w 0x7c38d4bfb97f6 0x1bfc088471b8642 0x9fe13f839a8223 0xe6e11f84390c09)) (q (w 0x3fa565c5311595 0x159c3e74ead81b6 0x2a5c3714eaf8ad6 0x3ace1f98ea09d63) (w 0x11e429c80f51c9d 0x36e275ac48308fe 0x3ae63258eb78c3e 0x24d475c8eb5135d)))) (q (q (q (w 0x3ad61e98c050d56 0x2ae2593c6a3164d 0x176c4dc4eb9824e 0x3af630c86009d77) (w 0x17fa75fc1f704c1 0x3b063258601009e 0x3b0e3e787b3084d 0x2722724c4391c91)) (q (w 0x49c19e4eb59d6a 0x1adc2b680dc9d8b 0x3b2635589c89d8f 0x8945868bc304bd) (w 0x144135891b1787 0x9ae0a8860b05b2 0x253413586b51391 0xf4c1e88389074a))) (q (q (w 0x3b2449a8eb51382 0xf461128b0c84d7 0x2d8275acbbd0da5 0x11fc23c864b0616) (w 0xf4c29d85390c92 0xcaa1e9c9c904d6 0x268c0348b8909a6 0x14cc609862b1d3e)) (q (w 0x223448d89c90a72 0x11fc23c830b060e 0xf4c305826b0906 0x1aac07a893484d7) (w 0x120c1358e4f07a7 0x9ae4e4847908fe 0x2d864dc86a91391 0x9ac4e486e90db9))))) (q (q (q (q (w 0xa744c34e9f8c96 0xc3c1e88321072a 0x1d7c55389f11522 0x7dc3b089e70ba6) (w 0xcea3afc60f0b7e 0xa246e3c3391b8e 0x96a135c5dd04d6 0x25341128ecb8ebe)) (q (w 0x3b2449a81f704d6 0x246c5b0860f05b2 0x9ae1838e9f139a 0x27045b0c6250d69) (w 0x7842de4e9f84d6 0x9843c2832083c3 0x27023c2c1f7061e 0x2b7a766c26b0c3e))) (q (q (w 0x36e421d89af0dea 0x192c76685ff1d82 0x3b3613589c108fe 0x26bc37a85351d3d) (w 0x192c76686251b72 0x395a135c26b1382 0x1dd46964e578e1a 0xcfc2098b989a5b)) (q (w 0x9ae13589c89733 0x302a74fc10d0a19 0x13dc3474c0b8096 0x192c6dc89af0de2) (w 0x846974ecd8c92 0x1241de4ecf8a0a 0xfdc75d4ed1809a 0x52275dc64907e2)))) (q (q (q (w 0x3b344e44ed3839e 0xa241358285061a 0x3b3430f89c89d9b 0x272276ac6231d9b) (w 0x192c4d78ed51b72 0x14ac29a843a9dab 0x3b042ff88431daf 0x11fc32589c90c4e)) (q (w 0x7fa23fced51d9a 0xa742e94ec1803e 0x4840a34297852e 0x64e0c981789d9b) (w 0x11e42ad85a30346 0x29c466859d0906 0xf1c3d788090aca 0x24d41c1838906ca))) (q (q (w 0xa1435586dd0db6 0x258c16c828b0c96 0xb0c539428b84d6 0x2724372828a8707) (w 0x26bc3738bda8517 0xa2e4e4864b0516 0x11e61ac83630ee9 0x27b450889e113a1)) (q (w 0x295e52b83c68907 0x27225edc6f1135d 0x27d45914ed587a6 0xf1c76dc7a91db3) (w 0x3b7e1b283911dbb 0x24d2770c11f0679 0x258c16c86ab1dbe 0x22c4770894d04d6)))))) (q (q (q (q (q (w 0xa2c4e689c91daa 0x8940fb8eca8517 0x23c2344ecb8c1e 0x3b9635589349dc7) (w 0x3b8a773c36914e5 0xfdc4b44ee38a62 0x2ffe20c8bfe9dd3 0x30da37dc6fb00dd)) (q (w 0xf3261bc423021e 0xee45f74eeb8366 0x333e667832e97df 0x147a776c799154e) (w 0x36640a44eef8242 0x3ac0884d998a46 0x10c13382469de3 0x37e60278df89de7))) (q (q (w 0x2ffe4f68aa717fd 0x23340dd86b11815 0xc9c144824b01f6 0x3b2449a828b08fe) (w 0x3bcc0a648cd9392 0x47c145847f0512 0xf3a466c8cd129a 0x1ac44664c0b863e)) (q (w 0x30c44e648cd9392 0x1f744f6871913a2 0x13ec20c8ebb0a0a 0x14ec4d789a3132a) (w 0x233435a85390a66 0x272423f89c10c96 0x9a6145826304d2 0x9a61348ed51161)))) (q (q (q (w 0x26e47748b691639 0xb64305862b1826 0xa2c10d847f1382 0x26be134891b1392) (w 0x3aec5b4c6110e4d 0x1aa44ca89a31372 0x1a3c35a84f50a66 0x26bc07a88b1119a)) (q (w 0x19243258319042a 0xa14186891b1382 0x9a4123800304d6 0x272423f828b0512) (w 0x1a42134c9c91dca 0x9ae13486490c96 0x1b9413542858de6 0x68c6da89a28513))) (q (q (w 0x20242d085a90ada 0x131c3588b2310c2 0x192c134826b0d26 0xa144b183650c92) (w 0x1aac49a8289139a 0x1c3a134c26b17b6 0x1c243ad426b8436 0xf4c4584285845e)) (q (w 0xa2630f826984d2 0x22c43c68c031299 0x268c07a80fd154e 0x7dc393881f102a) (w 0x18dc1fb891b12d2 0x182c4bf863f1826 0xa244e085bf04d2 0x9a435586b3126a))))) (q (q (q (q (w 0xa2431589b88513 0x15b42d0426984d2 0xa2e27d85048513 0xc362e88859089d) (w 0x21521e9ca55079d 0x42c7128a09141a 0x2d545a7447f8722 0xc82324c6c30c7f)) (q (w 0x192e18783d11482 0x10f2387c1f70641 0xe941ef47278092 0x17546bf85d08eb7) (w 0x1e3618883208ba3 0x1b4242ac313065d 0x373242cc56f0cc2 0xfdc3d148b18ca2))) (q (q (w 0x14042b8850a919b 0x1c1c419491b8832 0x25363848d30926b 0x7ce0f982e104c1) (w 0x175226bc7d509ad 0x1cb23eac1f907fe 0xafc3ba4963871a 0x17f629485fc92ff)) (q (w 0x16d24cac06b08ad 0x88c5ac49a389e6 0x1ae436149af8ede 0x414084870c9373) (w 0x2736026843a9383 0x1dca504cab90879 0x2b32506c393071a 0x1d472e4a4189f6)))) (q (q (q (w 0x220e049888294ab 0x2ffa5aac69b0bdd 0x21c0a34bdb844a 0x30c60878b589827) (w 0x35fe1e3824f1619 0x17ba61bc22d186d 0x1cba6e6c2bd0586 0x388a000c1130002)) (q (w 0xfdc523472f8a62 0x345272ecb4f148f 0x1240cc4d15836a 0x3b2607e8b589d77) (w 0x1c2134c2691391 0x43c3864071806e 0x1c34211850e9393 0xff42824ed59382))) (q (q (w 0x142c2578d489dcb 0x162c2b14ef58ae6 0xee437586e09def 0x1b1277cc6690b16) (w 0xadc1194efb8ca2 0x35c277ec25d04c2 0xf412e4d718436 0x3c0635d86c49dff)) (q (w 0x24e2781c3910da5 0xaf41e34f059492 0xc5e38483169e0f 0x15cc35b8a4108e1) (w 0xda477d4f098ae2 0x3c2e3758b089df7 0x3a82786c3130ee5 0x1812787c3f9082a))))))) (q (q (q (q (q (q (w 0x7b41464f118486 0xcec19e839d0746 0x646814f1384d2 0x6400f82609a07) (w 0x191c32288449e2b 0x3bf63ab8efc8c8b 0x3bc216ec2dd0edd 0x11c2778c18901fa)) (q (w 0x62408846bd8d7a 0x3c5e30c80ec8223 0x97216ec2e305b9 0x1dbc16e82b70df6) (w 0x1e32171c18916b2 0xb8c12d46fb86be 0x442171c1891432 0x3c6601d878d81b6))) (q (q (w 0x1064238875d0465 0xb04055475d882a 0xcbc1a588448157 0xd2e34f86c28583) (w 0x23444a881d11655 0x3c6e13488b51206 0x3c3a78ece770b41 0x3782787c3f30836)) (q (w 0xdc77f4f1f8a6e 0xe4019825c9dff 0x2c2277fceff0a1e 0x7b419c4b098382) (w 0x3c8e028825e9e43 0x1b2c792c48f0ca5 0x3af63348ebc9e4f 0x3ca620d805b08a5)))) (q (q (q (w 0x32222f9c2250be5 0x8942134c89821a 0xe8613483a09e57 0x2aea146c2690519) (w 0x9a450e4abb84d2 0x2d361348b4c943b 0xde25b5c26916d5 0x9a43e1437984d2)) (q (w 0xdde13483768f87 0x2cfa28ac2690a29 0x9a46074b3f84d2 0x305e1348c16981f) (w 0x2a5a63ac26918e9 0x9a45f84a9784d2 0x31b61348c6c97e3 0x317a63bc26918ed))) (q (q (w 0x9a40044c5f84d2 0x25de13489768013 0x4a007c269001d 0x9a4657401384d2) (w 0x314e1348c52995f 0x2dca6b1c2691ac5 0x9a46414b7384d2 0x352e1348d4a9907)) (q (w 0x365a477c26911dd 0x9a45954d9784d2 0x335e1348cd69657 0xbfa6e8c2691ba1) (w 0x9a453542ff84d2 0x25e6134897894d7 0xb42270c26909c1 0x9a45eb42d184d2))))) (q (q (q (q (w 0x2fde1348bf697af 0x2112134c2691d61 0xc4c1604eb18626 0x11c424485a88583) (w 0x62407f870d035a 0x1f0c1924f2d8042 0x3ac635d8eb09e5f 0x3cc60e881df118d)) (q (w 0xcda799c0091091 0xe3c3b94f35825e 0x32a63838ca89e6f 0x3ce600480131025) (w 0x24009800f1059 0x3cbe1058f2e9e77 0xce279ec6710f85 0xdd45354f3f8772))) (q (q (w 0xeb437783df07b6 0x181e31186069e83 0x23ba7a1c4130a1d 0x292c5a74f45838a) (w 0xc1c5f98c6c9e8f 0x3cf41ec4f498dee 0x3d2e5148c9c9e7b 0x3d3604986391801)) (q (w 0xdda7a7c2350f85 0xc1c3708cbf0ce2 0x3cca7a8c3ad0dda 0x3d4e0098f33801e) (w 0xf6c1f082f90741 0x3d5e73a871a9eab 0x2a7654e80fb1e61 0x380e31782091c05)))) (q (q (q (w 0x1a6c2a58ce90ff5 0x11b423785768a97 0x287453583d688db 0x2400987cc88df) (w 0xf6c1ce8a6a8aef 0x354c63b4a6b87c2 0x354e2df85d299d3 0x22727acc3bb0519)) (q (w 0x8ba7adc92101ea 0xd94365422f99ca 0x3d7e34f83209ebb 0x3d8644d83650d8d) (w 0xc8438d8291078d 0xe3c2f482308523 0x17a628483310666 0xf0a7b1c36b1171))) (q (q (w 0x3d7c3634f6583a6 0x220e29b88829ebf 0xf0a7b3c41b0a1d 0x14dc7a643c3838e) (w 0xb561dd82d49e9b 0x2e1c44980fb1135 0x3dae07a88aa9ed3 0xeec33a4f6d925e)) (q (w 0x3d9e0878f668ceb 0x3dbe0dd81c7118d 0x3dc60dd81c310e9 0x22e27b9c1bb11ed) (w 0x18e413a4f758376 0xde453e4f778612 0x5327bcc3b7152e 0x3da27bdc0930a6e)))))) (q (q (q (q (q (w 0x14c0a04f7d8382 0xbc417e828c9eff 0x8063a782009f03 0xa324d1c5371345) (w 0x23ba7c1c3b5075e 0x12f436d4f858346 0x16442cc8c969f0f 0x3e2e0ab82d09f13)) (q (w 0x2c22673cce70795 0x1ae43cf4b098b16 0xd8c0fd83208f3f 0x19a417e869086c7) (w 0xb7c0624f8d8c46 0x15de00785769f1f 0xa3279cc00f1e71 0xaf4118439d873a))) (q (q (w 0x15b409d85a29f23 0x11be0ac846e9f27 0xc140524f9582f2 0x3e540ba83d7093e) (w 0x3cd2237c46f143a 0x47c7894f958476 0x359a7cbc325040a 0x45c7c54d6780f6)) (q (w 0x8d411e8ef29f17 0x47c72d83d7028e 0xe8c1ce4ef3874a 0xe8e1fc8eb2873b) (w 0x27541bc8f831af5 0x4bc42343f993ae 0x3cc3864d7b8252 0x4a441f4eb381ce)))) (q (q (q (w 0x3e6e0088f8a9f33 0x3b927cec2c30cc9 0x3dbc0a34f9f9496 0x137c2dc4fa181f6) (w 0x3e9637b8b2a9f47 0x3e9e7c18b6f0519 0x2d327d4ccb9078d 0x3e927d5c6f7060e)) (q (w 0x3f47404fa58382 0x301c2854fad81d6 0x1d643e74faf8832 0x3ec60e68f488eb3) (w 0x303c7d9c2ed06ed 0x2ec44c24a6b94d6 0x14e47dbc0871f6b 0x3a4408f814b028e))) (q (q (w 0x18fc4dd4e9183a6 0x24dc1b586ad1646 0x14e451388cf1f73 0x47c7004fbb8272) (w 0x23fa7decfbb1c03 0x3ef27dfc8d90d56 0x1aac4964e919d22 0x3a467488fc19362)) (q (w 0x3f0e09781291309 0x8147e2cf830675 0x3f0c62e8379064a 0x24a27e3c3f90d56) (w 0x22c4978a5d169e 0x2c8c1368b0f10ba 0x27c0ba83570542 0xce47c1818d13ba))))) (q (q (q (q (w 0x2c3e09781291092 0x3f2664e8a3f156d 0x24a27e5ca8f1252 0x3f2c4974fcd951e) (w 0x86c11e89310d52 0x3efc27d8101161e 0x24ba587c9370382 0x3f2e49886a91f92)) (q (w 0xe8c2298f090f81 0x3f2c084813d1382 0x15cc2b884fb0832 0x3cc0738925126e) (w 0xcf410d8fcd1262 0x3a4444d8b0f1572 0x3f1c49b84fb0ada 0x4f67df85650382))) (q (q (w 0x36be3138daf0c09 0x3f2e46780f11165 0x3a4409e8f690d56 0x15b47e084fb0ada) (w 0x24e43738cbc827b 0x3efc0e08fc7126e 0xa3407083549d23 0xc944eb8205130a)) (q (w 0xce411a823b06f2 0xd564e78f790676 0x29127bcca3f1939 0x14e40a54fcf8a6a) (w 0x1aac1aa4fd183a6 0xee46e089369fa7 0x15947df8fd31272 0x273c6398fca9fab)))) (q (q (q (w 0x31cc7b44fd78d56 0x3f547eb8fd99272 0x7047e3413d827a 0xcec1bc81929f8f) (w 0x15fc428855918ae 0xfe47e38fc30b12 0x32aa0c9cfbf0382 0x198c40280db06ba)) (q (w 0x38b42d18a351672 0x2c7c21186b709f6 0x6cc47b88b29957 0x2ae44e18cab0346) (w 0x64c4d883f91f86 0x260c09e8fbf0a0e 0x1447dd814c8327 0x3dec4cb83f71f5e))) (q (q (w 0x47c55c89c30b3a 0xfe635689bb09f6 0x68c51a8f190f0d 0x47c1fc88f71362) (w 0x233c7e580f101f2 0xc9c27d85070326 0x142a0c9c6ab027a 0x21ac5478ae711c2)) (q (w 0x2ae419d838913b2 0x24dc09e84fb161e 0x2f3c44d43f98326 0x238465581a30366) (w 0x2c3e58f89251262 0x104c587862714a1 0x3e4c4ed4b0f963e 0x24b278ccb191012)))))))) (q (q (q (q (q (q (q (w 0x4f41fc8b0f961e 0x3ef21fcc193126e 0x2c3c7b484fb0b3a 0x4f40c9893707f2) (w 0x139420284628327 0x2c3e7e98fd687f3 0x3a4649c858b1d21 0x3c127c9ce631261)) (q (w 0x4047824fbb823e 0x200c4f689db1e0b 0x3eec44d81b30b46 0x64c5878e91125a) (w 0x2c3c7ec8fbf027a 0x3e5a09ecfbf0326 0xe947e58e5b1e9e 0x8147e18f128327))) (q (q (w 0x64c1be832513ae 0x64e7df86ab12ca 0x2c3e0df86f514d5 0x303a72dc56d125a) (w 0x47c78982f90de6 0xa746544e9183a2 0x1b0c1a182c31953 0x1adc4ec8d490d8e)) (q (w 0x3c64430886f1e9f 0x3a4444d8b0f125a 0x2c3e49181691cb6 0x15b4496811f1c69) (w 0x77c6f5896a9cb7 0x2e024b5ce350a72 0x714779887b06ae 0x24b408f86b71c7a)))) (q (q (q (w 0x22ec7b48e5b12d6 0x64c49b8923161e 0x8d479741939f7e 0x3f2c6328c4110a6) (w 0x1aac4e7835512ca 0x1ba40df8a6a86ab 0x31924b5c9231272 0x248c4b58f69023e)) (q (w 0x64c1aa89371272 0x3d2209ecfbf027a 0x16fc5fd41939456 0x27e04f817486ab) (w 0x86c11c8fc91385 0x21c1bc82f104da 0x4744c2820b13ae 0x9b608088ff022e))) (q (q (w 0x188c4e18e791939 0x4044b5c3f709f6 0x18fc5914a6b932e 0x9ba5c0c36b161f) (w 0x23fc191837905e2 0x180433589cc8647 0x7bc39f89c30c0a 0x4042838323064a)) (q (w 0x3d9c75949cd932e 0x1e443cb8f091632 0x86c4e64e5b89f6 0x22cc23f8e5b066a) (w 0x2e04467826d14d6 0x4040c784fb132e 0x9d24e6c94f0722 0x384535cf811202))))) (q (q (q (q (w 0x39e647f824d02b2 0x127c05280911eed 0x29673c817502f2 0xc8c4eb8325040a) (w 0xb2c0ce43238382 0x197c2ff824b059a 0x21c428786d30826 0x1e5c3cc80e11632)) (q (w 0x86c0258335026e 0x11fc2b286390646 0x13ec7b281c11166 0xe4408086b70a0e) (w 0x3f2a070c9cd129e 0x3864e680e10786 0xc8e08b811d1309 0x1674070819312c9))) (q (q (w 0x5b47a740e191fe 0x27d443786c71c4a 0x276c51a87eb1632 0x64e35b84fb0ada) (w 0x14447e81af0f01 0xd5c1bc82f104ea 0x11ba1e1c8ff049a 0x11be1be89d714fa)) (q (w 0x4040c980e11361 0x1802070c13d129e 0x3edc0a347818cda 0x155c42849cd9ace) (w 0x16dc6d584df1cf3 0x3d0c3014e918b76 0x270c40a866d13da 0x9bc0f7873f0baa)))) (q (q (q (w 0xbc41fb84fb12d6 0x3d0a779c8ff06f2 0x270c40a860513da 0xc940f7873f0baa) (w 0x3bcc4b583f709f6 0xcc419a86a30436 0x22cc085847f1cb6 0x7041c88997139a)) (q (w 0xb34165819e92d7 0x3bce47f83790786 0x9340ac815714d5 0x2d44284a6b91fe) (w 0x5e44c2849f0aae 0x3cbe0e080e302ea 0x275c0e08a6b0332 0x42c23f85651de6))) (q (q (w 0xe440e08f651166 0x108c7594a6b929e 0x26140ab8f2e9e87 0x270c11c823f077a) (w 0x3c2458c850f1e86 0x86c19a87910f2e 0x18e477989d714d6 0x22cc085847f0aca)) (q (w 0x13ec0e0896b1eca 0xe441df86cd031e 0x3dcc459496b929e 0x25ac4d881930216) (w 0x38409e894f0a0e 0x202470589b092d7 0x3f2c4cb88611ef6 0x233c1b58b810d8e)))))) (q (q (q (q (q (w 0x38435b84fb12d6 0x29ae47f8fb092d7 0x42c45981c511ed 0x259453589b10326) (w 0x141c4a780e112d6 0x9b44cb40e1827a 0x25ae3758e9084db 0x7042c5826d0a86)) (q (w 0x29ae4e7850709f6 0x3c2c6d588df1cf1 0x382e31c86eb1703 0x382a4bac9750519) (w 0x382e7b281c10b16 0x273c2e1850714d6 0x74c4e64a6b81c2 0x7042c5896a939b))) (q (q (w 0x273c4e685070a86 0x170c70589ce939b 0x38453589cd0a0e 0x29ae6ae85a8939b) (w 0x265c13688b30366 0x3d444b2426d8202 0x143c4ed856504da 0x1cd447f84fb0202)) (q (w 0xfdc66388050fd6 0x29ac6f3426d932e 0x3a3a535c10b0366 0x29ac74e8d5d836a) (w 0x3424182888e9c17 0xeb40df88b307ae 0x25941be89b11ee6 0x1fac402826d1c16)))) (q (q (q (w 0xfdc66387350f82 0x253c27d89970a7a 0x9b64d881690a0e 0xde4182c6391be5) (w 0x24c191820b13ae 0x33645394d0991fe 0xe2c4fa8cdb0f5e 0xbac6f9c7350e76)) (q (w 0x9bc028821b0282 0xbc431c82b5060a 0x382e6e78de6860b 0x9d468b821b0826) (w 0x5046f983c29d1f 0x82c747805104ca 0x13ec31c82f1060a 0x23fc1bc82b50b86))) (q (q (w 0xde433a89c30b7e 0x15ac2b28ddf11fe 0xf0e27d81b3146a 0x99416b81830149) (w 0xc144e185bf1d1e 0xeec33a867105e2 0x13ec31c8a7d12ea 0x275c08085c311fe)) (q (w 0x377c2b2856b0786 0x22cc2a081b3146a 0x26c427d85071a12 0xbb44ba40a58202) (w 0xeb40df83d705f2 0x2940c1c96506fa 0x9b447f894f031e 0x23fc53e8974814b))))) (q (q (q (q (w 0xbc411b827485af 0x2614480863905ae 0x42c1e189d71762 0x9347b988b30a82) (w 0x26c4283894f031e 0x27340c180a504da 0x3844e7813d11fe 0x12b435c87fa814b)) (q (w 0x218428789db0d8e 0x331c54d864f0fd6 0x13ec1fb8b4f167a 0x71c61383228307) (w 0x265c2ce88b3144e 0x1674080818301e2 0x152c599418386d6 0x1bac62389c30832))) (q (q (w 0x1fac41188610d8e 0x2cf46638a9b0c9e 0x167427d83f7169e 0x265a136c9cf0b16) (w 0xdac0c1826d1ef6 0x3d020c1c8cf1f96 0x16740c189651456 0x273c09e88ff031e)) (q (w 0x270a0c1c0a501c2 0x29cc6b1838f19ce 0xd842b28567098e 0x218475280a70b52) (w 0x1ea43e088051046 0x2a6c32686510c9e 0xfdc5a78b3d198e 0xdac0d688ff09f6)))) (q (q (q (w 0x278c21189c284db 0x104c07483f11e5a 0x2974404850f0a0a 0x217443084c713da) (w 0xdac36587b510ae 0x13ec51a856b1bbe 0x1a6c6ad42d7835a 0x206c43086c701f2)) (q (w 0xdac28287e31536 0xe3c16f83ca860b 0x200c3d88eb114e6 0x13d42d4888f101a) (w 0x8ac53943c3898e 0x209c1b085f10ceb 0x143c3f587ef13ea 0x358c23289c30826))) (q (q (w 0xc141f885c50786 0x193c75786390ea2 0x15ac16b864d0ca2 0x13ec51a8ddf0aca) (w 0xdac0d688ff049a 0x9b44cb80930272 0x273c46781831362 0x2947e5818f01c2)) (q (w 0xc1216bc13d129e 0x3abc3a88b5907fe 0xc1627d86510c9e 0x29744048f2d0a09) (w 0xc14365885d10c2 0xdac27d85670ad6 0x12c40398f8e860b 0x131c1e1871d0ee6))))))) (q (q (q (q (q (q (w 0x119437f8709111e 0xfc41ff8e3d0ca2 0x27d466d8cc70d96 0x1ae435d84130e46) (w 0x1e1c40688050d36 0x18e418285a31672 0xdac0d6824d09f6 0x9b44cb80930272)) (q (w 0x273c46781831362 0x2947e5818f01c2 0xb5c087810d0202 0x3e12039c13d129e) (w 0x3cf437040a591fe 0x28d42b286ed060e 0x26c447f84fb014a 0x3d1445940a5875a))) (q (q (w 0x259447f80a50216 0x3844e7818300e6 0x2142039c13d129e 0x164442840a58b12) (w 0x15b46fe89da81c3 0x13ec7a58b4e8307 0xb5e3f58c9c84db 0x359c0a380871309)) (q (w 0xf0e1f88710860b 0x26ea258c2c7033d 0x204a039c0730d5a 0x18fc36345c5822e) (w 0x1fee31b8c0c8c7f 0x284c71249018a72 0x11c461b870c939b 0xde419249e393a6)))) (q (q (q (w 0x29f65ac8eae9457 0x1104614c4731851 0x1ce355807299cf 0x2074684ca9b169d) (w 0x13ec2df85d51ab7 0x35a42ea4d6387ee 0x37ce32f86009ad3 0x21726feca4d169d)) (q (w 0x86c13947d38fa6 0x113c32f8b649d1f 0x395a5b2c419166a 0x36343964e91807a) (w 0x3ad2396c6bf0626 0x8b46e74d8d9976 0x2eaa6e7ced50846 0x42c0c14e9d883e))) (q (q (w 0x24dc480892c9d6b 0x3c2e31b89369de7 0x9dc1628e630495 0x358c7c94f2d84e6) (w 0x2adc4984d63926e 0x9cc796821b047e 0x2345ba832a9e5b 0x7bc7964b7580a2)) (q (w 0x3b1c49c89371ac6 0x2d3c3ee8f0b154e 0x2dd409e892109f6 0x226c77980731136) (w 0x2dd6039892f1252 0xe4423f8e5b0669 0xc1c4914d638216 0x9cc13b821b1ac6))))) (q (q (q (q (w 0x9d41648ed09cb7 0x7046d786050c02 0x11fc45d821b0aca 0x141c1df80f11ac6) (w 0x248449c8929031e 0x31b415383e09da3 0xc10c4ef3839a 0x98c785c29f1b5e)) (q (w 0x3b4449186f51de6 0x396c0f7873f1262 0x24a446c818f0a0e 0x248449c810b125e) (w 0x24a4136893084c7 0x396c5a18dae9cb7 0x63c2838d630436 0x4f4490810b0c6e))) (q (q (w 0x32726b1c9371252 0x24a449888e1180e 0x36bc1338b4c9cb7 0x1bd472d8b871686) (w 0x98c0288d631246 0x18dc46c85071272 0x4f44908b750216 0x1cc49b892f16da)) (q (w 0x7bc747426389f6 0x99e27d873f1f92 0x358e1398f0b04e9 0x42c31b82671f25) (w 0x24bc09e892116ea 0x24dc49682631252 0x1564009426780e6 0x398c72d4e8f8aae)))) (q (q (q (w 0x42c131826700a2 0x2db409e892116ea 0x1cc49684fb126e 0x2014535892284c7) (w 0x292c374873d13da 0x24e435a87e70fba 0x1674763853f169e 0x2dd409c863704c6)) (q (w 0x24dc27d8507125e 0x1cc494813d1242 0x98e03989370d52 0x2ce2133c1c7179d) (w 0x68c0dd8923127e 0x1adc080814f143e 0x141250fc56d0326 0x219c13a4a6b952a))) (q (q (w 0x2a565bd86b490cf 0x24b450f89370c76 0x24dc536809304ce 0x110c039813d1242) (w 0x2a3c49b426784c6 0x30ea131c07304c6 0x1b7c66c8c370712 0x27b455388611262)) (q (w 0x398c37287b10f32 0x14143f387dd1536 0x24dc0c98939031e 0x6cc0798a350aca) (w 0x24b409e89210216 0x99c44d84fb04c6 0x16fc6e74a1f80e6 0x3abc2388b591f26)))))) (q (q (q (q (q (w 0x39c0798a1f07fa 0x6cc6ef8a350ad6 0x24e449b818f09f6 0x42c131892d0326) (w 0x4f449082671136 0x3ecc1ed4a1f80e6 0x3da41d68b4d037e 0x2d4a5bac8d90dd2)) (q (w 0x24e45ba8923143e 0x42c131892d0326 0x248449b82671136 0x265a039c13d00e6) (w 0x13475d413d84da 0x8a61148d3a8327 0x3d9a131c15b10a1 0x99e27d8b4f1452))) (q (q (w 0x1a6c50fc8610d85 0xff42828a6b1536 0x2e2c0a04a298c9e 0x2e2e6038de696eb) (w 0x29aa603c9f31261 0xfdc2df8b650c9a 0x1f8c3e287dd154e 0x270a61dc4fb169e)) (q (w 0x156473c4d3b988e 0x195420185da9b9f 0x3862cc80e09cb7 0x2912535c3f714d5) (w 0xb2c3c04e798a76 0x3aee0ec837707be 0x3a3e2ab8e8f1e65 0x327439f8e410fd5)))) (q (q (q (w 0x175239fc5bf09f6 0x39064f387d1063a 0x1412768c63f132d 0xe4419887911496) (w 0x2ba45994f0b861e 0x3cb62b984151c4a 0x273c35b84fb1da1 0x3b4603983650dd6)) (q (w 0x1cc797c0f51165 0x289404985d89e67 0x3b44221859d1e66 0x13ec7854ed19376) (w 0x3cce1c98fa89e17 0x37ac79ec323029d 0x1674512809303a6 0x21847ae4deb932e))) (q (q (w 0x12d42204f419536 0x180a7a1c46708d6 0x1bc47684f458cbe 0x23fc7c583049da3) (w 0x74c2d885ad023e 0x16b607d88cf1c02 0x83c203868704ed 0x3cba2d8c62f0116)) (q (w 0x176a2d6c0730b5a 0x18ce319820f080e 0x1f2a272c4e510a1 0x1f4458c87cf193a) (w 0x1e5c1f985730ae2 0xcc478589550f22 0xe4435b830f09f6 0x1f2e5488f568d0f))))) (q (q (q (q (w 0xc8466e838f03c5 0x1c5c4fa8e750662 0xd943f987eb0f32 0x1c5c1484f0b861e) (w 0x43459b82918f62 0xd941c88687021e 0x1c5c7ab4687861e 0x316a7a4c7f30fd6)) (q (w 0x170c12689970d0e 0x3d2e039894f1306 0x1e742e08c371c5d 0x1f4452088271632) (w 0x1e5c2b985711e12 0xcc44aa87910f2a 0xc3c27d86b70722 0x42c6f588b28b83))) (q (q (w 0x233c4c185c30b82 0x110c039894f01f6 0x316c76885ad1e96 0x1e5e11e8dae8b5b) (w 0x17122d6c6f10b59 0x3a9423845c5823a 0x1c4435c8e2f0f82 0x28a41fb863f04ce)) (q (w 0x173c7ae4c5b89f6 0x2a444fa87110642 0x29f2768c30f06ca 0xccc28789db007a) (w 0x3f476887910fd6 0x47c4a7830f01d6 0x22cc4c184fb0202 0x6d426a4f0981ea)))) (q (q (q (w 0x168c2d087db09ab 0x30dc4e985671c5e 0x3f407584fb13c6 0xccc2568e908fb7) (w 0x278e27d850f13b6 0x30de7578f1d1665 0x1abe03983190d5d 0x270c20c85b1132d)) (q (w 0x3c2c287841301da 0x253c07580fd0646 0x260c27d8101023e 0x18bc2e180f51166) (w 0x3a462838f728b63 0x12242458f410a09 0x3ec7b988ce9e3b 0x3d445986af0b62))) (q (q (w 0xefc03985070df2 0x2b844ed45b18b5a 0x37dc13b46af9646 0x33bc19882d90f22) (w 0x211c1878391010e 0x25426fbc9451366 0x26f27a5c947161e 0x13ec7a58ec718b6)) (q (w 0x15b43574f4b86ca 0x1f6c07589e28d5f 0x1e443f588051046 0x28a47688017061e) (w 0x1abc4de880f12a2 0x37dc1b284fb1e96 0x1b9408f811d022e 0x62403983650c6e))))))))) (q (q (q (q (q (q (q (q (w 0x26426fbc1010272 0x278a7a7c6270c76 0x16b46fb4f51861e 0x24c7d04df78b62) (w 0x26ac39f8f57931a 0x26a44d98ab90d6e 0x266429d8e228e7f 0x2ae44e2826d1c47)) (q (w 0xd9439f86af137a 0x1adc31f8f568e7f 0xd9427d89a91366 0xafc55b4f5780e6) (w 0x3a944e28a730ef2 0x19443e088231572 0x1adc35c86bb0e22 0x18fc1fb8b3d0d36))) (q (q (w 0x3bc23bcc4fb1452 0x388a7b2cb1f0076 0x26f409c81890ef2 0xc9c39f8f571eca) (w 0x1cfe09c807306ca 0x1f4419085c70d89 0x26323bcca9113ea 0x86c13a80930c7e)) (q (w 0x1e441e38ad305b2 0x1adc1c887790f52 0x25144d489b3061e 0x3d927abc36509f6) (w 0x15b43578b23139a 0x1cc1b28f4b1c46 0x1cfc7ab81390312 0x16c42d680730c6e)))) (q (q (q (w 0x1cfe2d886e51bee 0x22a24e6cbe318b1 0x1cc2d68df781ea 0x3d9435745ad8e7e) (w 0xc9c5688e2386ca 0x2b427b2c07301ea 0x227476888691472 0x22ac03980f51eca)) (q (w 0x1cc39f85ad01ea 0x13ec6de45ad8b62 0x16c435485ac8e7f 0x16c60dd8c128b5b) (w 0x21c2568c2c50495 0xe4451c80390522 0x3ac1878ad90306 0x24c545429186ca))) (q (q (w 0x1bdc4b24a8b8a76 0x1bcc4ad4dbd9362 0x36f62d68dbd0de2 0x1b1c4ec835715ed) (w 0x1fac58c89f510de 0x28d44ed83070346 0x259427d86b70ada 0x2bdc37689ce95ef)) (q (w 0x36f42d689650202 0x23de28388f695ef 0x7447b2c0fb119d 0x2bdc459859d11ee) (w 0x16b44b280731b7a 0x194a47bc07301ea 0xd7c1618935926a 0x3a344ec895707ee))))) (q (q (q (q (w 0x141436386c31cd2 0x27d4520886f179e 0x1fac58c81a31496 0x1adc27d89db146a) (w 0x134c73d4af78ada 0x2d1c38c895713da 0x38f445f803b10fe 0x227c2b680fb1de2)) (q (w 0x259c03983270202 0x255c54588be968f 0x2d1c49d8ec701f6 0x1cc44f8af70202) (w 0x23dc03980f512ce 0x23dc3728dbd0b5a 0x284432f8e8c8b5b 0x23dc37985ac95ef))) (q (q (w 0x23de20789b08b5b 0x16bc10b8e03167d 0x36ac7c58a6f081a 0x3ed25a3c15703a6) (w 0x74c60988f700f6 0x47c07d88cf1362 0x1de43c848f780e6 0xd9427d85c10662)) (q (w 0x17061c8830f0d6e 0xd9427d863f0d0d 0x233c6f586878d6e 0x93447b894f01f6) (w 0x1de64d880731306 0x25943bc8c73139d 0x9b469d48f79166 0x9dc17e8c749b7b)))) (q (q (q (w 0x26ec317820f1cce 0xc8c08e80871b7a 0x16b408088ff0b16 0x25943bc89cf1362) (w 0x220c55d8f4c9b7b 0x220e513899709e2 0x233c0e985ad1b7a 0x26c403988f701f6)) (q (w 0xecc5b748f79166 0x1f8c20c8e449577 0x2d1c3118b4f1386 0xc1471e8d6700a2) (w 0x380c4dd83f71f42 0x23fc27d8c13081a 0x26c40e98dab0886 0xb5455d828d12d6))) (q (q (w 0x23fc4d881d30b16 0x233c3bc89cf0b5a 0x22cc039896501f6 0x233c0e9888311ee) (w 0x1cc2d689b101f6 0x187407643059166 0x327428789c30826 0x3ac62d89bb1e16)) (q (w 0x253c00b8ec7139e 0x13ec080811f0646 0x187603983651306 0x1cc07d8e91119d) (w 0x22cc30e87798b3a 0x13ec5148f088c3b 0x31d4733488380e6 0x83c4ed86570aca)))))) (q (q (q (q (q (w 0x220c4dd8f0b0c66 0x47404988ff0c72 0x17044e78323002e 0x47c4a780eb1306) (w 0x265c2d680730202 0x2c8c5098a388b83 0x2d643dc8c368c67 0x1f6c7a8810f0dfe)) (q (w 0x1e443f588051046 0x3ac27d8ed11452 0x17043bc488381fa 0x259445983050c3a) (w 0x15fc2758850860b 0x17062de85b703ce 0xc1430ec0f500e5 0x1d6e0e2875a860b))) (q (q (w 0x23fc07d8b4d119d 0xc142d68073060e 0x168432f8dc4860b 0x1adc2b68e8d0d86) (w 0x8f40978dae8ef3 0x2c3a4b5cab911ef 0x289c45588b506ca 0x187403984fb113e)) (q (w 0x167435487fb0a72 0x1aa44a3461d860a 0x284e07a88b48ff7 0x33a40bc82ad02ed) (w 0x237c727855702b6 0x28a62c58dab112e 0x143c456841301d9 0xa6c0f140ed993a)))) (q (q (q (w 0xc84364838b071e 0x1c5c4fa833118e2 0x3b43f987eb0f32 0x170c1b2830f09f6) (w 0x35aa076c0fd01d6 0x10347c68003004e 0x3e0470182090cae 0x1b2616a8abb18ee)) (q (w 0x28a4364810101d9 0x225c0c786370886 0x227407d88931b56 0xc14480807317de) (w 0x3782076c58b0b5a 0x227c07688a5144e 0xc14480859d0b5a 0x3782076c61d0b16))) (q (q (w 0x3d4076461d8a6a 0xc647b440ed80e6 0x1cc514c1c10d93 0x3b607683051202) (w 0x8f43cb8b431ac5 0x162c73047978c4e 0x1e5e35487969687 0x1cc1b284fb161d)) (q (w 0x2c3c61d89c4961f 0x110c5af879718e6 0x18dc03983190a0e 0x2662587c3050b5a) (w 0x141c5af8e2318e6 0x31625a3c637064e 0x197c10d89db147e 0x1b7419c81010aca))))) (q (q (q (q (w 0x22b41dc8a490dbe 0x39e471188b51cc6 0xc9c5878a27168e 0xc1431b86b500e6) (w 0x31cc4de4a3f8b5a 0x28fc4d488ab1c46 0xc14354832700e6 0x8bc6b08758947f)) (q (w 0x206c117c56b0ace 0x16fc20c873f154e 0x257c3ee87e304da 0x39e44ab8797169e) (w 0x28fc44f895b12ba 0x93427d85070312 0xc9c07680730632 0x3d42d683050d52))) (q (q (w 0x2a9c2a5475980e6 0x1f043df846d1c82 0x200402884531f5e 0x1a1c0878e2f1f42) (w 0x9b420c85bf0202 0x26344a289ab07ee 0x63c12684fb1152 0xd9462d446d80e6)) (q (w 0x252431b8b648a97 0x19343e088230a96 0x13ec1fb8b3d0e22 0xd940c783050b5a) (w 0x220c4a0454b80e6 0x1cc236854b0d0f 0x220c44e446d831e 0x152e2218e791152)))) (q (q (q (w 0x63c18285ad08da 0x398c7ab446d80e6 0x189c2e180731152 0x220e7318f4a9003) (w 0x1a1c2e18073031e 0x152c0c780731002 0x63c18285ad08da 0x1aa44d4446d80e6)) (q (w 0x1a1e7858c9c8a97 0x4046098bb10ff9 0x23240dd8d670d0e 0x3ec18286a9136a) (w 0x3f407584fb031e 0x1aa4455468780e6 0x28fe354898e9003 0x11b43fd88010d0e))) (q (q (w 0x1f4c7b04687860a 0x1d5c3c885e918e2 0x108c2b286ff0f96 0x13ec785850f13b6) (w 0x3f4075830f0632 0x195c34c45e986ca 0x21cc63b84f50612 0x68c0da856505aa)) (q (w 0x1f6c78e85a90b42 0x3d243e588051046 0x22d42f48101021e 0x39e444b88ab115a) (w 0x3ac34384430c76 0x152c3fd830f0522 0xc142d6824d09f6 0x11b40398365031e))))))) (q (q (q (q (q (q (w 0xb54354888285ab 0xc14236854b031e 0x39e451f45e980e6 0x1f2e73188b48d0f) (w 0x1fec14885e90d0e 0x93423682d50a96 0x1cc0c783050b5a 0x1d64076807301ea)) (q (w 0x3abc0fe8b588523 0x1cfc6b08d69021a 0x99c1fb85bf04da 0x13ec5a787e31036) (w 0x3a34731896684cf 0x257c3138db90cbe 0x2d3c3ee8a1104ce 0x24ec0c7807309f6))) (q (q (w 0x255c076895b0eb2 0x16b4182889f1cf2 0x1aa44ae40ed8522 0xa4418280ed05ab) (w 0x22b2076c07301ea 0x30ea148c9ab1202 0x3aec1f0446d8c6e 0x225c364830703b2)) (q (w 0x2daa2f4c6271c8e 0xdfc1bb868785a6 0x2a7446383df07c2 0x23c41df831901f6) (w 0x3d523acc5c3060e 0x1d6445447d386ee 0x11b414886270bd2 0xc142d68e6e8523)))) (q (q (q (w 0x16b40398291144e 0x2542148c30501da 0x2712236c9491cc6 0xddc1f045e99502) (w 0x240c5e5875983a2 0x17a46dc8e630cda 0x2a6c43083070ef2 0x1f745088a4b100a)) (q (w 0x17a627d8637169e 0x1ca3e9c1d10fa5 0xc1407685ad0bd2 0x8bc39f45e98522) (w 0x16fc133841904da 0x1f745538073049a 0x13ec5a787e31036 0x18dc2f48b5e845f))) (q (q (w 0x16b42838443045e 0xa442ce8189060a 0xc6c7318998845f 0x39e44c88db90cbe) (w 0xc6c3e542679e9e 0x99c4568db90cbe 0xc1c3ad42679e9e 0x200c43487788637)) (q (w 0x1adc42287d110ae 0x17a454089988bd3 0xc1c18d8941061e 0x39e413385bf09f6) (w 0xeac17683de84cf 0x225c5a6431b8fa6 0xc642f4c3071ed2 0x8bc039829104ce))))) (q (q (q (q (w 0x8be18285ad01da 0x9ba133c2810d0d 0x9d2148c1eb03da 0x1a1e11e8a5108ba) (w 0x8be03980f5045d 0x1aa44d489011155 0x1aa43ad88aa8ef3 0x1f2e73c898e8eb7)) (q (w 0x1aa44a388ab1d8e 0x26f23adc3070eb6 0x8bc35483071502 0x1ad428384430a7e) (w 0x16b418280ed0c6e 0x1f2c45547d38b3a 0x1de43ad87d30d52 0x8bc18280ed0b5a))) (q (q (w 0xc6a076c07301ea 0x107c750422f83a2 0x104c7a243058846 0x16b605880d48637) (w 0x2e42131c2630335 0x392a3adc22d0846 0xe2c79b4779861e 0x1f4e7c1833e8f97)) (q (w 0x10323edc5390b75 0x14ec53447fb8006 0x29a655380e49107 0x2e423adc10f0eb5) (w 0x10ea54ec2230836 0x37f42d04b0f8092 0x2d962698c48968f 0x2dbe30f862b1369)))) (q (q (q (w 0x207c40a876914d1 0xc3c2df81f70ba6 0x10643f9850a94d3 0x19fe33f8cae9827) (w 0x52a160c9f10581 0x2c52425cc271096 0xf941d14b158362 0xf9632f8db88747)) (q (w 0x180a61bc57108e1 0x14ec4874c3b8cd6 0x3f344964c5b9132 0x2ce059828c98eb) (w 0x88e08782231681 0x26125a0c07d028d 0x12c3024caf80fa 0x359e1ce83389ac7))) (q (q (w 0x2a8e47480931545 0x3926b4c8050b41 0x279c3b288270faa 0x7dc2df87910f2a) (w 0x234c4474d6b861e 0x30ee2168c3a9b7b 0x265a6e2c3b30519 0x2f826f0c61f0c42)) (q (w 0x28c4284be185ee 0x37ae0bc817d02b6 0x1552657c089195d 0x35ac1e8416182c2) (w 0xe44701c60f1bfb 0x354e3078d529c47 0x2ef218dc21b0635 0x390636a86d1071a)))))) (q (q (q (q (q (w 0x1c123f2c1f70fc9 0xecc7ac4e458712 0x393e7c1819e8767 0x53a730c4cb0b4d) (w 0x1fac77f414f823e 0x1ea41e34e7b8ec2 0x3aee5dc89449d23 0x22403e8bb1101d)) (q (w 0x15da768c1bb0292 0x15c0a04eff8b22 0x14e40e985bc9e13 0x3c765088cf49e17) (w 0x3c5279bcf830e09 0x7c41904f458ed2 0x2e365088b8c9e93 0x2a727a5c0751309))) (q (q (w 0x16342934a9d821e 0x171608f85c49e9b 0x30ea72dc62d1cb5 0x183c4b44c3b8c42) (w 0x7a637581e892d3 0x3bda377c6ef1bc9 0x7744d14de58396 0x1876378861c9347)) (q (w 0x3fa4bdc3e912f5 0x184c77440ff8312 0x3ab60c48eac9dd3 0x25d272bc3e71cad) (w 0x3d4778497586f2 0x3bce0f58ef29de3 0x3c3a761c3e71d85 0x18a43434ef787ce)))) (q (q (q (w 0xc161f383048d0f 0xb4206ec6b701b9 0x183c53442d18376 0x1cb61ca872c94d3) (w 0x1d72072c1f701c9 0x33d439b475d8836 0x10064bd84008e6f 0x2cd2450c8a113c5)) (q (w 0xfdc5b449e38c1a 0x11be0df846e966b 0x1d725b4c60f1ad5 0x73c0a8475d87ce) (w 0x35ae0dd8bb899eb 0x3c3e553876501c9 0x3e9a052c57f0149 0x3802627cf83189e))) (q (q (w 0x3bb43ee4f4f8a6e 0x28f42f84eed8fce 0x3d560ad819a9ea3 0x2e427abc02b0821) (w 0x382e0858e0b0d46 0x2dd603281af16e9 0x5227acc84d0ec1 0x7042dc4f618102)) (q (w 0x3dde5df89209ee7 0x3dee46180fb1251 0x232a7c0cbcb1271 0x3ec4644f8581f6) (w 0x12c625883bc9f17 0x1fbc3cc8827199d 0xa3c3b74ccf8fe6 0x44621181109f1b))))) (q (q (q (q (w 0x2c1e4f68c35160d 0xce2590cb210d31 0x30d611e8a97952e 0x3e3e4828613125d) (w 0x29ca7cbca0d0791 0x7b419e4fa985b6 0x3ec62578e569f5f 0x3f121c1c4af0705)) (q (w 0x13840674fb39f5e 0x67a0c5c15b0316 0xaac10c44e18162 0xa327dbc26f004a) (w 0x2e6430142c7858e 0x278436883890cbe 0x27b42b68b070d3a 0xfbc5284b079422))) (q (q (w 0x3e0c1038b289733 0x3eee09781291732 0x62a7dec2a70519 0x1dca0c5c0970382) (w 0x3baa1adc35b06ce 0x197c304436785be 0x28442888a610826 0xb9c130460993da)) (q (w 0xf9c1f4850a9f8f 0x24342578d1e87d3 0x395a486c51114c2 0x1bfc77e4d1f806e) (w 0x3bf609f84569caf 0x2782784c1091e11 0x2434530850d0586 0x7dc0f881e2921b)))) (q (q (q (w 0x2786605826083c7 0x2432530c1f104b1 0x3852486c9ed1422 0xc3c0f14c0b835e) (w 0x4a0f1c327031e 0x15ac68f415f82be 0x278268fc50d0a1e 0x5024f0c7b10ed2)) (q (w 0x347e39e89ed1a3e 0x38560158027019d 0xc8274fc5031d3d 0x8745864fc98d4a) (w 0x46455c4fd3872e 0x3f5e05680ce9fab 0x1c3a64fc10f193d 0xc3c3874a5794ae))) (q (q (w 0x209c07b80e49fb3 0x3de18787950eca 0x2b12517c0af145d 0xc1c1ec4fdb8126) (w 0x3f7e0858b149fbb 0x19e4478067132d 0x340a7f0c50108e1 0x29a46a9881f0ed2)) (q (w 0x29a6112860f03ee 0xce419d821b19c1 0x2e165c2845499c3 0x2e4419986a11ea1) (w 0x354e73188f89723 0x382e70586a51721 0x2ada7a8c57d188d 0x166456b4fe3844a)))))))) (q (q (q (q (q (q (q (w 0x7e41fd85d49fcb 0x14446168ab69fcf 0x30b620c89ed154e 0x3a027f4c3ad1c55) (w 0x18a47364feb8626 0x382e0858e0a9cdb 0x10647054fed844a 0xb647914e0b844a)) (q (w 0x382e3088e0a9e47 0x3712024c049033d 0x3a8a6e2ce2b1fca 0xb6c1e64fe586b6) (w 0x3f947f8c38f1fdf 0x3f1e0348fc69fcb 0x8a7f7c3931fdd 0xa32011c0d3055a))) (q (q (w 0x17447942ad85ee 0x1d40a34ff383f2 0xfa474f89c89feb 0x27267ce86d087d3) (w 0x142c286803b1d85 0x3e761dc89069d3f 0x23a27fbc0810ffd 0x30c27edc1ed1fb6)) (q (w 0xd45ac4c31821a 0x190c4f189be9ff3 0x1e6c15f8d729ff7 0x1e6e7fd89e3156e) (w 0x2dfa2d6c4dd0b59 0xe3450c49e38832 0x1dcc211870896ff 0x136c27380089ae7)))) (q (q (q (w 0x31f60308c7c9ff7 0xa125e8c50317a1 0x17c2142c41915e2 0x13c21d4f799ef2) (w 0x3cd27fec5ff0c02 0x29a44de4f358486 0x2a9c1424fff938a 0xe44483500193da)) (q (w 0xe5436a5003923e 0xd6419050058d7e 0x39cc3ab81fd0ed6 0xcc408783630462) (w 0x1e6438b8b0d1912 0x154c2ad41fd861e 0x5d424a85af0463 0x39921acc0d702fa))) (q (q (w 0x148a732c3a70dda 0x217c6c150078a66 0x19040fb8ccb1036 0x1aa44db4ccb8c8e) (w 0x395454785f6a013 0x1b9c35a86db0a3a 0x252a2fbc52b0b06 0x402e4e589a11902)) (q (w 0x24cc6c186f312c1 0x1b5c43489f50d56 0xe2432186470c82 0x14cc09387c71c32) (w 0x37e425d8dee8daf 0x1ad42fd85210a46 0xcf429981270dae 0x17ee4a589c7024e))))) (q (q (q (q (w 0x393236bc66b0bfd 0x3c7442b47c78dee 0x2a1e1c48a869bdf 0x24ca6fcc6ab138d) (w 0x182c6c34e4d81ea 0x22bc6fc8e4c9e3b 0x17ee4d0900b0bf6 0x11cc27382a91d31)) (q (w 0x8744d749a18502 0x37e63268d82935f 0x369a726c127067d 0x2fe421d4e998c6e) (w 0x181419e866b0a32 0x8ac4e6500b8c02 0xfc05c49cd872e 0x50c0cd872b0982))) (q (q (w 0x403e1ba8c82a01b 0x2fce5f98c1718da 0xcfa808ce550879 0xfdc6785013808e) (w 0x405e50c825ea02b 0x136263dc03918f5 0x10f226cc5290b02 0x3d4a80cc4b5001e)) (q (w 0x13ac754501b89d6 0x16140e68de29d53 0x10fe28c843ea03b 0x146609a812d07d9) (w 0x397a80fc0190281 0x169a810c36906ba 0x1ccc4018141017e 0x502811c10b1ca2)))) (q (q (q (w 0x322c19a901f1ff2 0x2ff440687990e7a 0x1dd4811856b08e2 0xda41ae82df0ede) (w 0x42c6ef83c9079a 0x2ff401a8ea09ff3 0xcd42b5901f0282 0x394438988091916)) (q (w 0x1e9c3d587af13e2 0x39460858ddf1ff2 0x23c04481170029 0x221408b8ff6802b) (w 0x5440a58db1002a 0x3c5c0278ebc9b63 0x3d261b68f489fef 0x3b9a664c2df1991))) (q (q (w 0x3b9e4fa871119ba 0x147201ac0351d01 0x1b4c4074ff987de 0xec2811c65f0cd2) (w 0xf946a443b180a2 0x4096380833c87cb 0x744813c6f31655 0xb2c6cd8246a053)) (q (w 0x14e4480833b067a 0x1b9e3738bee9b37 0x358464e85490f35 0x12a44f389ed154e) (w 0x5045c287350e66 0x18342df85dd13d2 0x189c59445498832 0x11cc2498e9693d3)))))) (q (q (q (q (q (w 0x2f7c0438b989653 0x2e667ea823d04e6 0x26525efc6371541 0x2db449489051f1e) (w 0x164c2c68f52932b 0xd94631870e8b27 0x18dc1484c63861e 0xa4618382909d2f)) (q (w 0x39fa815c6e51105 0x7c7394e319c62 0x93c15b803901b6 0x1c5c1e387791606) (w 0x408c43887b10f32 0x1c008839115b2 0xd9435b88e5001a 0x7b447c860111f2))) (q (q (w 0xb6476f424f9206 0x2b6411288d51d2e 0x21240908ac1049e 0x1c008880b0d56) (w 0x93e5e48903001a 0x204a325c3910c95 0x340038011183e 0x1f340fb864a91cb)) (q (w 0x4431586370ffa 0x192e1b2800d000e 0x192e325861f11f1 0x93c32586ab11b1) (w 0x3400380111016 0x93e4728bc91206 0x192e1e88a3d1fc5 0x15b42418365116d)))) (q (q (q (w 0x240474b88f105b2 0x22de1c8864b11aa 0x4440985c51f5d 0x1f322e2c00d000e) (w 0x1c0088aa318c6 0x23964748635001a 0x202c48185c5116e 0x1aac424824f11da)) (q (w 0x22de0088007001a 0x18340768b350f99 0x3447d902b0ffe 0x23b445b8011000e) (w 0x110c47248b7849e 0x1814300866b0876 0x354c30f89030b8a 0x202c0f688b711f2))) (q (q (w 0x23fc3558849049e 0x93e0088007001a 0x93c2e2c6a911e9 0x15d2127c89711fe) (w 0x105c22745758fe2 0x37d2255c4ab0fe3 0x3f400048b78ab2 0x29ca000c30f01d6)) (q (w 0x3ac76448e5895a 0x23fc299814a91eb 0x44408824f038a 0x225c0038a17001a) (w 0x18dc148824e91f7 0x2a8e6c3824e942f 0x17163ff8b350b89 0x1c0088aa30a76))))) (q (q (q (q (w 0x1f32551c897001a 0x4400680070b8a 0x1f34551863511f6 0x23ec00680070022) (w 0x39ba2e2c8ff142e 0x12d421e48fb8de6 0x285e3798882896b 0x2a8e3548b350ff9)) (q (w 0x10962f784250bd9 0xc3c3c18f0f0f11 0x17be37a8fce8bdb 0x290a560c4950b6d) (w 0x334c1274c1f8266 0x4cc6274c6383d6 0x354e295851c99a7 0x2a9629681211549))) (q (q (w 0x3faa6c3c3690f95 0x407c645833100b2 0x1e4e38987930282 0x37d607380f30e11) (w 0x91a737c09902e9 0x15ec72a4c5d98ba 0x3b263758c469d2f 0xd3c14083ab0709)) (q (w 0x1bdc27b81e0870b 0x1a7434d8a6a83c3 0x31940258c4094d7 0x46409188109e1f) (w 0x16fc6e68d5e9fd7 0x407e03c8fd69abf 0x1b2a5d1c1af1745 0x34da811c7a913ea)))) (q (q (q (w 0x3d7a816c625085a 0x2ea4387502f93ea 0x2f4a5d4ca9113ea 0x2a448174bd3836a) (w 0x279c5238504a05f 0x31f41424a479496 0x27b45538b451bce 0x10642df8815103a)) (q (w 0x274c6af8a72850b 0x18402c9000a063 0x40ce26685a8a003 0x27fa81ac4350dad) (w 0xbcc1bb49ff844a 0xb5e81782d6a06f 0x2f4a5e3c365178d 0x2e425dac4d3176a))) (q (q (w 0x2eaa5c8c2250832 0x346a5d5c56b0992 0x10d45f44d1b9ac6 0x358e1af89ae97d3) (w 0x5f27cdc1bb1f35 0xf3a5b8c17716e2 0x36b20d4c36b0352 0x15ec2904dad8de2)) (q (w 0x25a41128aaca073 0x17b2556c60f0b7e 0xc3c3878aad07f6 0x24c47318938955b) (w 0x1dbc4e983cd0726 0xda423887b113da 0xf4c3cf880d1006 0x3acc0d98eaf0b46))))))) (q (q (q (q (q (w 0x33744998df51a62 0x13ec0738b5913ea 0x277c5a9503b924a 0x2d643a081532076) (w 0x150478480f101ce 0x167409c89251256 0x27d466e81b301e6 0x24dc406873d0a5e)) (q (w 0x132401d897aa077 0x184c5a788e708a6 0x1ac5cf8b5307ee 0x2bb449b903b1252) (w 0x203440380f30e7a 0x239e52581b31266 0x40ee7f78b050ee5 0x157e239847d0abd))) (q (q (w 0x223d6c56d0f59 0x3d4a66bccd70856 0x15462a884b7092a 0x298c36a8e451241) (w 0xcac4954e458d6e 0x36b452f892f1f1e 0x21ec03484c70a72 0x2414278892909ee)) (q (w 0x367c712503d9202 0x2cd44984d9f927e 0x31d4617903f925e 0x40f460d892b1b5a) (w 0x14e42ce8901120a 0x197c7144dad838e 0x36b63788dac9c53 0x6a25f1cbe302a9)))) (q (q (q (w 0x2cd4494503da046 0x187c31a89312083 0x1cc822c9052087 0x38ea823c60b1266) (w 0x38ee18a8ca10a06 0x164a169c2d30519 0x1a945a75049892e 0x41360ea887aa097)) (q (w 0x1e641128c9b17c5 0x3fe25f1c1551056 0x326e29081310256 0x17c27fcc1211135) (w 0x413e2df86111b0a 0x97a80dc4df2035 0x16142db505185ce 0x41562ac8f52a0a7))) (q (q (w 0x30846d58e8f0b6d 0x414c2bd90549d1f 0x3da40ec8c211d1e 0x3a3e2958dad0dea) (w 0x24bc4828a8f2081 0x1cc3068928a083 0x1aa449789330bde 0x24ac49886a92082)) (q (w 0x410c49750419d1e 0xabc1695043920a 0xb4e1a786990d2e 0x311282ac41d08a5) (w 0xf7c1ab83890e22 0x2c82622c6b707c2 0x1924525864d100a 0x2c861fb86b70a0a))))) (q (q (q (q (w 0x415e29980f11135 0x68c59084fb1256 0x36e41fb865f188a 0x1ad418386a9125e) (w 0x3132590c6f30c6e 0x19347db88170436 0x183434b86990cbe 0xc2c5404c458b7e)) (q (w 0x21ec5a28c48989b 0x197c0aa8c4d1052 0x41666188eae9893 0x2d5a82dc52f1b11) (w 0xeac6a7505d875a 0x1ba482e4d4f8dd2 0x24dc46c8d4f06ee 0x2bfe57f85a09a9f))) (q (q (w 0x412282ec313135d 0x19a44f98d970c3e 0x1d62824c6e911b2 0x29124b9c1d112e6) (w 0x415c74c505f8a5e 0x415e49b8d4f1176 0x1b74352879919d9 0x2d94624816b0f92)) (q (w 0x313443d84d300d2 0x14cc6018921044a 0x3e3c5b680f11136 0x41243548931125e) (w 0x24146a788bb0dd2 0x1bbc496844320ae 0x416c4944c49926e 0x3e4a624c9371892)))) (q (q (q (w 0x1aa4039892f0c1a 0x398c81f4c4d9266 0x40fe4828ced8d52 0x24dc4949049989a) (w 0x3da282bcc491256 0x353c49b90570a76 0x1ad474c90429a9f 0x24dc6a786e90d52)) (q (w 0x2bea624cc491256 0x104c217892916da 0x194465d4d4f925e 0x277c19a86c31977) (w 0x20ac411879913ea 0x40430785bf0be2 0x1474290892f0826 0x1adc49989250d52))) (q (q (w 0xd146c65043844a 0x1b0c36386510c9e 0x209c3cc89f510da 0xd1635b882b1046) (w 0x292c43688cd10b2 0x24bc62c8823104e 0x362435a89290c56 0x1adc49989250de6)) (w 0x8946248939126e 0xd1452588cc98b3 0x3459046 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,767548818697306956111397715974),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,7416280251396550344720),(17,515044718533180521813973803150),(18,1044931881915957381),(20,8412530502476195242009),(26,2150098843603384418181424921780228),(35,113260906021007),(36,8191250689517230932103),(47,1153027619290603581),(51,1117002668414541833),(56,178284826525543290864759021572),(57,761166618121920564),(79,6936754982421794078853),(82,136354543165644),(83,1585320401457127453),(85,1216014784571498502),(89,837764099563708551),(91,8301967182757513920662),(96,45199228300413280565343183557747605510),(104,7674638251220450508936),(110,572008835561627703),(111,1270064574820999191),(112,140204377366732),(114,7261835529744121302002566739337220),(118,92915846938711),(123,93997782959210404992327709),(127,1918587497650707283972),(136,255041944849045820856086970372),(137,767606847874518221259964350482),(138,972895730502393991),(158,9150485837117039239190),(167,972878135564640392),(170,13208364209366676987945),(175,8191345273908451582099),(176,999920078253678749),(179,549711270910478341008260219022),(181,3837292106486395731976),(183,9408879921819226218658),(184,8191349768708831756430),(192,105014166208659),(193,4685909891719199383574),(196,548888),(197,68007870329103000978653317),(199,1491011),(201,999908529421893767),(212,1441187618107924497),(240,1013430876934512785),(241,421967749017621098016838501415330152333316),(242,1040449724912705683),(243,9445746396616225054880),(244,1148541614467260561),(249,89464348029149190027550728),(254,4828255632155160073100154185134072239816556584),(255,10773132750418941878276),(256,14315123785353289572356),(257,10773348927599370608644),(266,810742502202318980),(267,131401304367238),(268,1026919682631049348),(271,17114521793),(273,28412966863738020437499911),(276,15237289858300710666247),(279,77380661164101506740494489),(280,123160135041179),(281,10847144912193109417990),(290,819750800968704134),(291,1035923583082487942),(292,1035927981128999046),(293,1035927981531652230),(295,12886237208),(297,31435650338658765257310216),(305,614085362469514625425823998102),(307,9445777926209985183919),(308,9408911456361258516642),(309,11437733496661043765301),(310,463926292795432982),(319,38085074311363111413989420),(322,485940502016383609093266560831777438638086),(323,105565801316527),(324,1585336894333050960),(325,22817726532),(326,102266259734690),(328,127556302217379),(331,13134550210374361653293),(338,1153052362061512877),(340,1144045712428351662),(342,837766849014022289),(352,15237452002731508555814),(355,860289795288826018),(360,67103500285673813031723158),(361,77379812681440206951678114),(362,136902083379264),(363,255041945254959778663839858710),(366,14610298719827592028177),(369,27038962371691806019827908198121344988148683292676),(370,144294679032498808326202026140991415001134),(373,18740379517029239962648584),(383,7121298999747663904913),(386,262474421489161483201370275844),(390,267426484283635819374929559620),(395,163425616602537183589726994436),(397,1044962114592628775),(401,136349710737540),(405,3837377678728076271624),(418,59651682439342185453651501907725180966),(419,262462330902642123870004674578),(421,25502253107),(422,38387896201692564689485856),(426,267426484357436302620157837320),(428,537322803057351503084967264392),(429,14905446628856040898589),(432,25501851677),(433,11363649248705133297709),(435,96717644530288697423372305),(441,136353871831166),(443,869298643609600157),(444,851279847053607069),(449,2251609936497299083896645445173292),(450,1148522921024938140),(451,103915929854108),(460,38085074315869460290191404),(461,1044962121572753543),(462,869299743725289634),(464,1148524020670759074),(465,32039854985041848588976134),(472,972861642218151945),(473,140200551743650),(478,628940642424331266672850813070),(481,27986010172),(488,11437445230550093045801),(489,3579091724402780667936),(490,636364051456599911014700556424),(494,70126220906306276918108296),(497,80273342496835),(498,115461603296707909207728222),(500,123625283051928447866822660),(502,887298196832829572),(503,896305396087570564),(508,68010047270111171421732997),(512,56494340003888496390264673381396824068),(517,125358017413317),(518,112163609419908),(519,1013396238090027144),(520,125358017388676),(528,108202698242201285713911815),(530,7261909808262209505806627541467208),(531,12027736546106405347334),(532,12027736550504854511622),(539,999917878962151559),(541,963883583378350214),(542,1035941177416278150),(543,8486479664990051819654),(544,1035945575865442438),(556,1441256895997812796),(557,140754602958911),(566,1121496371229933622),(567,869294245227544733),(568,15053020595190753755202),(570,923326993851793540),(572,15089914069593136472110),(573,932334193106534532),(575,4685896380920317272089),(576,986377388634980484),(577,124826276812127629019258942),(578,80273342496875),(582,16644276249),(587,1153052362061488304),(597,886464203882927368394676707396),(600,628940642424331268322118254734),(602,1035942826683719814),(609,1013428127551529110),(618,831925025839625061987854589985),(619,262472305868950137102397882384),(620,9445746393866841956512),(624,8191286718314249896081),(626,9150598490336890831049),(649,1153027619291398205),(650,8301953676907440742550),(651,19647332235249081641074710),(652,7932987261437885997188),(658,123709488177287),(676,20937430271891785886033951411335774216),(677,136904230862944),(679,15827855906080488570906),(680,1004424226965717044),(686,15034196124),(687,123160135065756),(689,9408852909568585629841),(698,262472306053458114634320543810),(699,981897982156013608),(700,122060220711095),(713,9408843898519966613556),(726,7637857366808617689224),(728,761194658957279365),(736,9445849982156702154912),(738,10939588632),(740,571992890965196832),(744,7221260807318735326679160785797124),(748,123709554892936),(756,9445602259434762076184),(758,93393320049403090404974596),(759,1121520015763841193),(761,108202919607636518030991401),(763,140204444491991),(764,5192928278381913432489696792207494),(765,7181353014),(766,8302025743298780012704),(771,1148544911861424294),(772,124830114018639879542071318),(782,1121520017173192864),(793,4685909891719199424567),(798,9150634525732254580777),(799,549494685379928124),(802,227056332455986),(804,549498534945767497),(805,255046176679795871702692831273),(809,1639370194458083372),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(825,1148545463832142025),(826,17614360255192095367082413535133007911),(827,1144045712428294318),(831,1148546011037573282),(835,8523373153686153199785),(851,1927607717301207090),(855,572010484828962838),(862,123315119627687931564097602),(868,10470228021),(875,127558852665542),(883,140204444491959),(887,17114603713),(893,169328750534692),(894,8191210140627708854419),(895,1769950938648330244),(896,1121523314164293729),(897,8523368657784785150088),(898,12752183449),(899,1751958533056086060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,11363649245956354228265),(904,27984953404),(905,3449113),(906,4685909891720340357152),(907,3547445),(908,1540300898059345990),(909,51177306242105847302383458256748167174),(912,3318031),(913,3547409),(914,972895727750684819),(915,1035941177416278159),(916,3186967),(917,7010469897823791005838),(918,4685968444562810036279),(919,968384432145899670),(920,136354073288905),(923,945824577910268267328631742508),(925,3514649),(926,3547417),(927,463926293265309769),(929,3318043),(930,3350811),(931,519972560299795235629690440237428496515116),(934,3318049),(936,3252517),(938,3350821),(940,77378373691277921869865113),(941,3800421137435417001991),(942,2150158273491089243907087965470759),(943,89767428043307229095829545),(945,3449129),(946,3481897),(948,3547433),(949,1769972931565568044),(950,8458747765989792588135969497448466),(951,1783483730447679532),(952,124826092160020613624643610),(953,1819512527466643500),(954,1842030525603495980),(955,1176501089039917271056484411686916),(956,11437553318590417379350),(958,572010485298741280),(959,126035017979635242799349786),(960,127558852403366),(962,257522055762161382530610438152),(963,3579091736498885148704),(966,243207575561093124),(967,8523301078498788278405),(969,573053119646583850499775978567716932100118),(971,75264155630653003640766633),(972,3547447),(973,487322567291501352247799435107966036549698),(974,14942340130748496445506),(975,1878052727767580698),(976,36876074875914471537483817),(977,22817759300),(978,224307217989731),(982,572010484828962848),(984,3547457),(985,3252551),(986,486442091439161376),(987,32946918275626545650696196),(989,3252585),(993,869298644079460514),(994,3481929),(995,8302034753246813757597),(997,14905446628856175190060),(998,756685010740740136),(999,14610298737421724516418),(1000,1878068121400131634),(1001,824253300950188182),(1002,13134550210374361489413),(1003,1589840494832894014),(1005,77380439947316950446899353),(1007,31435650338658765257605152),(1008,31435650338658765123092488),(1010,32644834507270966544343081),(1012,31133566520765789206003734),(1014,4685932415216370892853),(1016,99135754595081671299113028),(1018,15237582613718174720022),(1019,1945622115810689074),(1020,11843278096073809510408),(1021,112163609419911),(1022,1026900988382969956),(1023,900800198816596040),(1024,136899399024664),(1028,3514721),(1029,864771401797632064),(1031,1143994578694602878),(1032,963850593599782998),(1033,819735405523927094),(1035,1878060425221546052),(1036,3449189),(1037,3481957),(1040,257522661737848330074049527816),(1042,3449191),(1043,3481959),(1046,1035908187637710950),(1055,684627416702812184),(1057,136904701649112),(1058,1860053722890649650),(1059,1008886589873487968),(1060,810728206269186100),(1061,65289410715099351181631552),(1062,126034354072493372836585513),(1063,1040455222470844551),(1064,136354073264332),(1065,1116993323170717828),(1066,1396149973305188390),(1068,14093884496543895789647),(1069,9445804950009323200717),(1074,15237582613718174720038),(1075,70126110063686956488917124),(1083,8523422693281852891271),(1088,7563957791726800871560),(1089,140754200109209),(1094,981897982155816976),(1098,8301940153461960220805),(1104,56830784619348350391842241821802643460),(1105,484579372508127609298420768501293839138852),(1112,148380726297219542958095070402592029057028),(1115,68010268680581851062206621),(1120,1441187619047645216),(1126,186923755462729),(1129,140200686092433),(1131,1013422626637562001),(1133,8486475169636828758163),(1135,1148545463630962895),(1136,8486403092793753395252),(1137,1062977070777794597),(1138,2150170653798176453410861072367660),(1139,69293169508199211205518953624849686553),(1141,549492485215731741),(1143,1148524019999588512),(1145,31133566403654604560826376),(1146,218257487732742),(1147,75264155630653003640676503),(1149,136903694753961),(1150,1117003217700716560),(1152,136904298537113),(1158,8376949633909195151592244694401028),(1165,12618144960200965808201),(1171,1144039663100477509),(1178,32947139744644019507281964),(1182,9445881511201511907504),(1183,98966516015165),(1190,2150098845719447346883892655210500),(1193,71637415128356456089854150),(1194,4685896380920115945494),(1201,1720444884026400827),(1204,13134545706772720951337),(1205,9187518997882446733481),(1207,1071984270166646953),(1209,77380661164105355031191705),(1210,9408654724793481052317),(1211,77378373745326065200660625),(1212,9408654726442077364369),(1213,3911083585281550499844),(1214,11806353092076257116189),(1215,15089936610131060293671),(1216,107606942578448361772064836),(1218,136349240836228),(1219,886396201694690895436865437737),(1220,15385431333716494164036),(1226,812157581922435863977876946969),(1232,76775349870719781553152165),(1233,8302034753246343667857),(1239,2150098843603716459575852614696964),(1244,25502253147),(1248,15089828501747556081668),(1252,945896811412547758550583722047),(1254,314473646274736963223181254703),(1256,12618036868861838114889),(1257,12618036870511105556559),(1258,99517413433477),(1259,103366241099909),(1260,210015244501054),(1261,188022797295638),(1262,779213455983091866),(1263,27985223757),(1264,1072087508490764745174707077128),(1265,812120101642940573180854870041),(1266,77077323026176458423279776),(1267,3416421),(1268,9187518980837935972488),(1269,1148536666665377990),(1270,3383639),(1271,2810185),(1272,3383607),(1273,140204444541150),(1274,3416445),(1275,62870636653085369849487496),(1276,549498534677430352),(1277,549498534677430304),(1278,4501460470880117825568),(1279,11437445226701668032534),(1280,421967749342159461738282148311800177803268),(1281,154487692648470),(1282,1396183508611162134),(1283,13023973324872827199510),(1284,62267059304099828821311622),(1285,1013432525396541492),(1286,14905541226988472623148),(1287,122060287959193),(1288,3383679),(1289,139648178307125),(1290,846764701413171340),(1291,136902688120985),(1292,2150190453584585897409895756611588),(1293,999887088273317903),(1294,106115691282594),(1295,28723593324),(1296,13208364209916567396422),(1297,1121515614495309896),(1298,119307280056392),(1299,119303454654488),(1300,123705863897141),(1301,815247201072857245),(1302,1715907196182986784),(1303,9408695258289840373905),(1304,311992929939422362203222278210),(1305,9408708756992618053774),(1306,3579091736498884837398),(1307,3137889),(1308,14093884482798926438455),(1309,3121461),(1310,2941239),(1311,136902620250184),(1312,229256362385485),(1313,140200014823574),(1314,1153058408301666473),(1315,15385052987365249286180),(1316,17114259606),(1317,3416405),(1318,2892117),(1319,7674552683927042113669),(1320,1044962120432017577),(1321,8560329699926144901289),(1322,972863841443651719),(1323,250083535267882063511752671273),(1324,1932097572764778528),(1325,1040450275608436886),(1326,3449173),(1327,15101255833),(1328,89462466222551896017911816),(1329,14093884496543291547703),(1330,3137857),(1331,14056914437307206746182),(1332,3984960646211910934569),(1333,554002134774620233),(1334,977380085454143540),(1335,8191061518541202309262),(1336,1860020734655873062),(1337,262470492037476332793191841836),(1338,118209782292615),(1339,136902620020788),(1340,13422362676),(1341,7933005284632488460420),(1342,2150175607069896720337864199553028),(1343,12282150975),(1344,1153061705292841113),(1345,1121514518205350023),(1346,140203706245310),(1347,14429904959),(1348,140202229817497),(1349,9187383865151728066710),(1350,8560262140434176327816),(1351,16711950537),(1352,3416373),(1353,119307279974472),(1354,9187523502580243087412),(1355,1148518521837502626),(1356,1724914395571945504),(1357,3514709),(1358,26297162171439285639913479),(1359,7895931627206777421888),(1360,1044941227764777096),(1361,616538270300857254400301277225),(1362,123709488152729),(1363,3383655),(1364,1540278906014343187),(1365,1720444883154198590),(1366,255046176163273525740431646761),(1367,110512261324936),(1368,9445881507353825247385),(1369,14647012062339038109700),(1370,8191340745016902598798),(1371,13208332683068834390054),(1372,127005875314838),(1373,9408839379524223475862),(1374,1153027620230996128),(1375,591805464962424588981524570308),(1376,77379554490087315038904480),(1377,9445804932963134414984),(1378,905329639316308104),(1379,3121509),(1380,549472143445213220),(1381,7933005263191407771793),(1382,229256362344525),(1383,4685765761687045423142),(1384,1035927981732978822),(1385,11437553318590417354790),(1386,1855518784765788192),(1387,140754602934447),(1388,571992890495377446),(1389,257511175503540295367743766536),(1390,8560262140434176311432),(1391,1153058409375604951),(1392,3121495),(1393,311994441502525245713119985710),(1394,274854729019115366590001463342),(1395,3449175),(1396,3137879),(1397,1724930340168548422),(1398,3449161),(1399,31435650401713008532815880),(1400,12618036865012607426579),(1401,3137847),(1402,38387896201690914952200230),(1403,1860118046267154519),(1404,1157564758922084416),(1405,99135643779503741924089881),(1406,25703694396),(1407,549492487162036284),(1408,549492486222348320),(1409,1387141674270367780),(1410,122408425186410819356295234),(1411,1022608598670481767612419940439),(1412,633902378285713624794976723096),(1413,11806488200064608370720),(1414,1396149973036736550),(1415,963883583378350223),(1416,4686022487209387999264),(1417,119688342092277903713206338),(1418,10330613552982870114321),(1419,210562987049040),(1420,3514711),(1421,1400667318371532822),(1422,89464348029142593159110694),(1423,572010484829044801),(1424,41376907083323213141609878387914342429),(1425,25502408764),(1426,155035032059931),(1427,107598124516805045628854313),(1428,628944875140655633598753669294),(1429,9445602261083559821469),(1430,3579091724402914983968),(1431,1026930679088717888),(1432,1585320401457127449),(1433,188022797295686),(1434,463926292795433001),(1435,28992069692),(1436,549492487161872416),(1437,188572754493472),(1438,486444290596741180),(1439,9445804950009255952588),(1440,905311496300576903),(1441,9445881507354093748381),(1442,3514697),(1443,3726679203735734452297),(1444,257515709381291302889053274120),(1445,120411020517526),(1446,1153027619291414685),(1447,186923755389001),(1448,98966515908633),(1449,136901278072884),(1450,13208422760010325221414),(1451,1153027620231151773),(1452,1787965337157812228),(1453,139654687866980),(1454,136903559774294),(1455,77380439978843247753101464),(1456,1153058409308422345),(1457,12953510038),(1458,99135754568056224505733137),(1459,136900472766504),(1460,11474338740137988890665),(1461,9445804950009255690412),(1462,1026930678283411508),(1463,136904834859108),(1464,66498004439271410742042764),(1465,1153027619626958993),(1466,19647332181198187853430801),(1467,17114341471),(1468,98967321116697),(1469,1157562005512503348),(1470,114861087431616193937047612),(1471,172881056756032506483387056553678235385860),(1472,348491517900018685580860841230456612692120),(1473,7379454324941129851014),(1474,257515709381291294091886379016),(1475,12080873497),(1476,1026940575633997924),(1477,2109586025132282222282367259844616),(1478,1860056471401119795),(1479,257506036793998641153001570312),(1480,257522661221276435718452092950),(1481,89464347903039054343880729),(1482,1153061708312879287),(1483,22818627666),(1484,70126220757662197494333593),(1485,10330424401798990340103),(1486,1540278906014556182),(1487,10330505466592283009046),(1488,571992890830938144),(1489,232759024105065036702367793169),(1490,89464237222577360865640456),(1491,62870636653085369849487502),(1492,1878056573977665577),(1493,29319661214948090383171606),(1494,7674624745369370738828),(1495,9371909852130196578344),(1496,10537320595),(1497,140203706269883),(1498,29319144643056482960801809),(1499,3579028674008131698720),(1500,118759538032793),(1501,36876222463396002239316004),(1502,314470321470415540720478142508),(1503,100066027552821),(1504,13245230645675735433224),(1505,257522660298858166140035997704),(1506,1153058409375604889),(1507,2398355981899552555040),(1508,140204444410009),(1509,139648446742581),(1510,117658213859381),(1511,1121506819476553881),(1512,1540282755445891091),(1513,11806353092076122742801),(1514,549492487161913373),(1515,7121289985950399873177),(1516,8191327255110284394548),(1517,1022569908321486752808014635049),(1518,1153061705292939440),(1519,1121502421430075528),(1520,936844940499099784),(1521,38387453520386983515840553),(1522,1121523316177813670),(1523,196271013724220),(1524,1040455223477985487),(1525,1013430327178879174),(1526,972895730301067411),(1527,140754602959031),(1528,9445602263833748193440),(1529,9445746381770468901024),(1530,257522661627167870579594543126),(1531,77379554359460933263442077),(1532,13356163207),(1533,267426484283635815526437519368),(1534,1585320400316006417),(1535,124825428261900238379884582),(1536,8560302678878136598664),(1537,8486475169635688054937),(1538,140754200355032),(1539,9408960995956957691956),(1540,1535794549719973938),(1541,10330505479785952755729),(1542,136904768757976),(1543,77378373722804218773110941),(1544,36876074875930963876356137),(1545,15938450802129557405769),(1546,9445746394413442785361),(1547,1153027620096721056),(1548,9445746397715736682656),(1549,9445746394417134698656),(1550,36876074875930962869690397),(1551,140202162446502),(1552,9445746394417134690464),(1553,77379554463061318959366301),(1554,77379554476576516559077533),(1555,972888031169290373),(1556,70126110225837436143992964),(1557,12282282007),(1558,124828342847467733249613897),(1559,136904701649049),(1560,14647106643980540108804),(1561,70125667467947571225632921),(1562,9408879909722651959458),(1563,1010197459362780702218998349890),(1564,13208765030283403345958),(1565,127007486189734),(1566,104466222637213),(1567,7969930299079226622021),(1568,140200686051494),(1569,103366240837765),(1570,348487695963823176243889281006437384396868),(1571,140754603008222),(1572,140200686026804),(1573,127005875159175),(1574,77078208289722164742529076),(1575,549700692145365843807141281937),(1576,7674750854956036792455),(1577,1148539963723579554),(1578,16040517807),(1579,12282355862),(1580,35893070836937896780957605136267903017),(1581,9187455922190305001496),(1582,569519520206528565907847037062),(1583,1148518521837469846),(1584,8301827554674377588872),(1585,99516742344728),(1586,140200686051478),(1587,8781650092566125265041),(1588,14429667475),(1589,9187518998432269648040),(1590,9445746381770133438626),(1591,210015244632126),(1592,93701196901639459355156502),(1593,17114259609),(1594,1121495269704794164),(1595,9445881505701738938530),(1596,14429692051),(1597,25994340335148078815395844),(1598,99135754586070623149301765),(1599,1004420928095387712),(1600,17114521783),(1601,106115355779234),(1602,572010485097414688),(1603,14429986999),(1604,1396163717401862163),(1605,1396149973036507155),(1606,136353871831094),(1607,1585336894333083680),(1608,140754602877118),(1609,108202698242201285109932073),(1610,136354408882380),(1611,981897982156210240),(1612,62870636594536924620849285),(1613,999917878961782916),(1614,12618036865013211799574),(1615,11437373169107428777991),(1616,1396163716931960851),(1617,1148524020469465248),(1618,869298094457880736),(1619,3137817),(1620,269902967459890680502558244892),(1621,2576128494085509591272778587709472),(1622,3113067),(1623,1117003218775326857),(1624,972895730905170070),(1625,25501859899),(1626,122060220317767),(1627,136353871487108),(1628,1720444884831576111),(1629,21103705478206154540635290822142058551),(1630,140754602934455),(1631,1148524020469465245),(1632,118761685827767),(1633,14094708658021262041135),(1634,32038895664264827462058000),(1635,1878100557395959876),(1636,17614096561584327188257083269163917359),(1637,3948071661664790290473),(1638,1153061707239137463),(1639,103669226418631032005124134),(1640,1396146124343336982),(1641,549710363957796167558135783569),(1642,11437229051170506792998),(1643,8043748802220925706402),(1644,1711543784623677472),(1645,229255154540621),(1646,25501900859),(1647,9408902454111484059824),(1648,57430728403952156759744585),(1649,7674633752568625479820),(1650,13208337187768711176199),(1651,38552277396537348002912304428684984452),(1652,1153061707238965410),(1653,886471457437845056170932953120),(1654,77078208289677083826094121),(1655,38385793119740276307787798),(1656,13134568226422474448964),(1657,118210252169382),(1658,972863841443651720),(1659,70125667467949770584162437),(1660,1153061707843354814),(1661,1071984270166909129),(1662,140203236450505),(1663,8560194582591139094664),(1664,99135754491495030974652441),(1665,1333122667058085893),(1666,1441221704109482016),(1667,108312969494662),(1668,235852022825033),(1669,1008890439305035872),(1670,14021164873360542892076),(1671,140203236507838),(1672,8560262140434175893637),(1673,986391683225854092),(1674,11806353092076256960529),(1675,70126110225834137407783044),(1676,14610186140833836236816),(1677,8560329690579020873879),(1678,869294795519344656),(1679,4828673498901657855899708563868053727231492100),(1680,1144020420103487504),(1681,140754602934479),(1682,932341890627543180),(1683,127008023109777),(1684,8560262142083443769477),(1685,269902968788186869195566759980),(1686,33551602663459632861003820),(1687,26296571794562482897608708),(1688,14905446628855839596585),(1689,127558852468911),(1690,981902380337037398),(1691,70126110225837986101665990),(1692,74961075566961964667256977),(1693,1153061708984205414),(1694,1715941285204705342),(1695,127006345191593),(1696,7969916788280344584325),(1697,8191327264457543311495),(1698,1589840495638331486),(1699,4686022494356415168544),(1700,210015244632158),(1701,77380661366798127675490449),(1702,572016532814282784),(1703,6653202347212602459042545265877017),(1704,936844940499099788),(1705,1121520017173307590),(1706,6493974569610130817159),(1707,871608923411475773052359835680),(1708,1531283803736940626),(1709,196269604225097),(1710,1585320400047841297),(1711,886461786031288140784654999584),(1712,13134550210374361784393),(1713,17613609734229285804612571495567343620),(1714,12101960372664677203976),(1715,869295344940531874),(1716,228704928907344),(1717,118759538008217),(1718,11437445232199360462895),(1719,11437445226701466550279),(1720,7424248330481941724289857468612654),(1721,17614360247762339142214889415664353284),(1722,2695489),(1723,7674638256168252850309),(1724,11806208974138261053457),(1725,1008906931979452512),(1726,1148538315999994054),(1727,6491138615640223706682639711019045),(1728,140203236335814),(1729,1711434935858372661),(1730,108504818881517118028062745),(1731,14905446628856175239223),(1732,136903694819521),(1733,68010157747887788702957702),(1735,1035950524204638342),(1736,756688860172288040),(1737,972895729294246041),(1738,1544804499364626494),(1739,1148544911525945506),(1740,569517707998561919609278242966),(1741,9187514500328992219286),(1742,999917878961954969),(1743,6641530497902605508663),(1744,572008833883742237),(1745,436900846471970848),(1746,972865490711093381),(1747,140204444549336),(1748,972895730301067417),(1749,9445746397714998100125),(1750,1121520014354227252),(1751,75264155630653002701127814),(1752,972865490710495248),(1753,3579091736497408442390),(1754,118761685516441),(1755,140200685994137),(1756,1121527164670107745),(1757,12282355865),(1758,1148554257374871568),(1759,4685936918815998287937),(1760,140204444467390),(1761,720660063086321797),(1762,1153061706232332450),(1763,1035932380182200488),(1764,9445881510101060608168),(1765,1121527164602982497),(1766,13208337187768711503919),(1767,1117016417478754461),(1768,9445881505702342918306),(1769,1153027620231151791),(1770,1148554809076883646),(1771,1035925232349929606),(1772,15200585535083281694728),(1773,9445795942809799827632),(1774,1004423673720004748),(1775,436899197472735254),(1776,15638257736),(1777,9445746397715669524640),(1778,140202833838225),(1779,12617964804669589348377),(1780,7969898751338826875015),(1781,74961518311344329976971421),(1782,136904097587353),(1783,209465488793694),(1784,140204444418249),(1785,127558852329583),(1786,222655534014470),(1787,123155503644725),(1788,1711498158716493877),(1789,8781650092015966797969),(1790,31435871794157193626296361),(1791,8302034751047790600349),(1792,123709555138713),(1793,3800484176835083935785),(1794,571992890495205405),(1795,972885831676248197),(1796,208915397091373),(1797,3800421132487614603289),(1798,1153061707239112879),(1799,9445746397716005183689),(1800,122060287959187),(1801,125906699329705),(1802,7674732831760427630725),(1803,1153061707440578750),(1804,118210252169369),(1805,118207836004499),(1806,1148541614534819993),(1807,31435650307130816536387592),(1808,118760209064086),(1809,38387195256942960648298537),(1810,1720444882952658999),(1811,70126220946839223790018693),(1812,1153061707440439407),(1813,140754602811582),(1814,572017632325910560),(1815,224854557499398),(1816,11400556267445663899684),(1817,118761685901462),(1818,1121520015226642582),(1819,972888030699503761),(1820,9445795942808457445521),(1821,4501446954581060010003),(1822,92919001432209),(1823,1044928033423761544),(1824,63473212966837899587181743815665393708),(1825,140204444598494),(1826,115459057290184189907836980),(1827,1121523865665151129),(1828,127008492937351),(1829,11437553318590417354774),(1830,968378385771577497),(1831,67102135271651103980306574),(1832,17614238553303206038042358643775709201),(1833,9445881507353825247377),(1834,122060287959175),(1835,402911604467305548626650698080924291088388),(1836,77379554490089514531528857),(1837,125907840344228),(1838,13135613061535889956900),(1839,2576128491667288936085707345477676),(1840,12986944728737727643665),(1841,17114800359),(1842,140203236270263),(1843,70126183859670450447646854),(1844,208915396993069),(1845,69823398966405338145874054),(1846,69823436013043914066174105),(1847,6936754982421794078865),(1848,74961665921310322167300241),(1849,252559716987521837668862312452),(1850,229251731570733),(1851,12027736547755672788998),(1852,1153058407294771353),(1853,125732122554547016065908743),(1854,2251607453362558651177463149805572),(1855,13134550210374361751588),(1856,262463237744553761983627837444),(1857,100616656593031),(1858,4686022490505305563183),(1859,11474446838077608960055),(1860,15237506058024618049574),(1861,14093884496544365551703),(1862,1720444884026662999),(1863,9187491976833968537652),(1864,1873533183275270192),(1865,8412679160296561352741),(1866,32039854985043497655377926),(1867,1013430327178879111),(1868,140204444418217),(1869,7969754636150751019153),(1870,255044968012293734397450125334),(1871,56826647007791321735487001621160362056),(1872,262470492037476332790507159556),(1873,1000352269719158943043713048608),(1874,99135754568063921825587268),(1875,999917878961954963),(1876,77379554481079565759815833),(1877,1067474069577007261),(1878,1918587497651042828292),(1879,119687567288493311217205314),(1880,1860040527677186103),(1881,224854557270022),(1882,4685909891719199383577),(1883,136905171460193),(1884,1040449723704877209),(1885,8265114210512589815862),(1886,140203236565158),(1887,89464348029142593159110664),(1888,1315079681447624741),(1889,262474119257666047147497807878),(1890,118209782268057),(1891,572010484829069367),(1892,140203236532446),(1893,38387195256937462955900969),(1894,118208238657672),(1895,841825523876198501019786903575),(1896,76774759444278642153275518),(1897,7969700589106730508424),(1898,8296352310013454361379438493581316),(1899,9187491977934352736390),(1900,27985436732),(1901,21542985788),(1902,571992890965196848),(1903,571992890495377456),(1904,12282282137),(1905,70125630574459423940616337),(1906,186923755389005),(1907,8458027275214784043119897026764846),(1908,13134545706773056495657),(1909,11806353092076257017881),(1910,103064763508823717417771046),(1911,999917878962077849),(1912,29690370908166),(1913,1153045212618424485),(1914,14094852773211485651023),(1915,32039855025574245369946130),(1916,140203236532407),(1917,1711434935388610605),(1918,99135754491495030840369177),(1919,9408843893572164190248),(1920,208914457526331),(1921,14093884496544365289527),(1922,824257696311443479),(1923,11806208974138462560295),(1924,10330568516987066195975),(1925,77380439947315850935247001),(1926,14905446623357811671084),(1927,140200686051463),(1928,1044962120432017543),(1929,106115154411670),(1930,1333122667527872517),(1931,140203236565190),(1932,15827878425728094232601),(1933,77380624270589712572579864),(1934,136903694753897),(1935,9445746397714729664665),(1936,12752183459),(1937,10921269704093625294886),(1938,1639370194458026028),(1939,14021164861263834480684),(1940,99135754523020228232028167),(1941,807160482324201356930176049158),(1942,4685864851325416120375),(1943,16644243509),(1944,869283249036984348),(1945,115464222261428487545389103),(1946,127006345191559),(1947,100616857993369),(1948,981897982156128310),(1949,1035947774888738918),(1950,9150557926050648621188),(1951,17114259622),(1952,187473980825653),(1953,574473699433001609407595872390),(1954,1950115816477630469),(1955,229254953058377),(1956,1387137825644060713),(1957,9150274191577006022788),(1958,1148538315932745878),(1959,123708548505753),(1960,1153061707843379419),(1961,981897982156111924),(1962,8191340761509778399382),(1963,125358017388685),(1964,89766579484054497595400233),(1965,100067638968374),(1966,208914457567285),(1967,1711537187218432036),(1968,7969714099905612619909),(1969,756690503667785768),(1970,16644276277),(1971,12617964804669790674951),(1972,12080873624),(1973,125354526933045),(1974,125356406407268),(1975,88520954478620),(1976,88520953921552),(1977,9445746397716005126301),(1978,756693258352263196),(1979,100067639001142),(1980,2109625644049759195789689912344598),(1981,109963243651144),(1982,123707139039384),(1983,10330320810210796642311),(1984,139650057601150),(1985,105015642783906),(1986,126454307012661),(1987,1153061707239252167),(1988,1148540514217754688),(1989,125354795368501),(1990,1783520567308533806),(1991,8412526037910505988148),(1992,10847144917140509089798),(1993,1148554806257565748),(1994,104465886945415),(1995,1000352270494106844473351045152),(1996,6752192961143177773080),(1997,999920074092650643),(1998,1148522919614660648),(1999,229254953058381),(2000,689133215487361077),(2001,9445746397716005118112),(2002,1013416031312691357),(2003,549700692219197857197966205078),(2004,17614096554156082120668583234478899241),(2005,1013416030373167261),(2006,32038969451243321323520006),(2007,12282257558),(2008,33551454954395203388096516),(2009,12282331286),(2010,1116979029318090884),(2011,71637415128336662732808358),(2012,74958086658437037039190045),(2013,574474000741979680196495859848),(2014,851282595832701090),(2015,1335348),(2016,15033172020),(2017,136351724003460),(2018,100616857993366),(2019,89464347903048400192700433),(2020,1387154318989631524),(2021,16644276376),(2022,1121520014353563700),(2023,1153058408905646249),(2024,1121520012810723478),(2025,11437553313092724973609),(2026,1040432130579177619),(2027,7674566190327542120583),(2028,11363649245956488470569),(2029,869287647755051080),(2030,1153027620231151785),(2031,84628386433217748785111057),(2032,123314344702294604793872450),(2033,108202661339699891323461673),(2034,1000352269719158940293994381341),(2035,107598235323386771469049861),(2036,140754602811585),(2037,7896030706402270937174),(2038,31435871731111196889522201),(2039,11806488200064071442464),(2040,11806208971389616332832),(2041,31133566403654604560670725),(2042,720660063086321799),(2043,140203236565127),(2044,968372886065020952),(2045,119860794826885),(2046,8781695141207252517064),(2047,628943061603883831368224251945),(2048,562163752206666397268494687689722889969673),(2049,9371765736939972976680),(2050,1720444882952609847),(2051,1121514518004048022),(2052,16710983780),(2053,8560329701025589420198),(2054,4401753353801517744990785513848969),(2055,869298644079485090),(2056,69521425955105635424600263),(2057,7600914342912917110927),(2058,13134568226422474448969),(2059,3300654586388159899674493626128887333768986628),(2060,8486484173537817460935),(2061,1013429776953016372),(2062,1153045214095024321),(2063,7674750846158937096327),(2064,2576128491667288936085707815362606),(2065,21542830140),(2066,9187518989634968404065),(2067,9187347844051626098845),(2068,9187347844051626074265),(2069,140204444295321),(2070,616563963442890311228773204169),(2071,229252201357348),(2072,147289833992269579157547826539393958062968776741410171455910805536),(2073,1585320400316342304),(2074,127558852731087),(2075,7121294490099111927953),(2076,1013430327178879126),(2077,3568292112821534112498423335988793390680842272),(2078,3984789486885612527633),(2079,77078208289721614986715188),(2080,9187514500329663529012),(2081,2776744983852405424431067417084369179519647785),(2082,75264229264489313458642996),(2083,9187527986383359238196),(2084,9408960972860972146740),(2085,186923755315251),(2086,7121253948906036166672),(2087,255046176163273530137538510873),(2088,89464347867006408832720904),(2089,9445746396616225120416),(2090,99135754595077822269685767),(2092,2150175607069896720337866682720260),(2094,2150098842696874520912291057254404),(2095,1153058408234557609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194418a8fe71d01 0x192442282c11036 0x233427e87dd0fc6 0x358465d90149b1b) (w 0x1f8c3cc881b066a 0x25ea65dc5bf0fce 0x1e444f389df1fce 0x32ec5a786a50666)) (q (w 0x107429181011b1a 0x24941a285f10826 0x24a411286b71266 0xfa47f043458b7e) (w 0x2c647f38d6113a2 0x2ffc3f48829102a 0xd14495856d1fc6 0x24a4315892f0b7e))) (q (q (w 0x198c3798d890d6a 0x24941128c590cc2 0x312449c89371266 0x15942b68bd8868b) (w 0x1fa63798c0487d3 0xd1649b83451262 0x24aa5ecc1330a41 0x24bc59a8c59990e)) (q (w 0x1fa435489291262 0x24dc1a289211b12 0x24121a2c9371e3a 0xd1649b834511f6) (w 0x2d4265dc6a9126d 0x24ac299889b169a 0xd1446c893300e6 0x2d4649b83070de6)))) (q (q (q (w 0x23645368b4d1ed1 0x2d3445d4d8d868a 0x24bc30689311642 0x312449c88d90d52) (w 0x1bcc1838d8d16a2 0xd5c3d64b21926e 0xdfc3368b6a96a3 0xbd41bb4f1d86ee)) (q (w 0x2d340df8fe1982e 0x226c07888bb1fcf 0x2364763892b0a66 0x1bcc1a28c491272) (w 0x15b462c5057926e 0x415c4908c491272 0x134c826902698b3 0x1ac0788aef1176))) (q (q (w 0x2c847c7890511b2 0x415c49086a916da 0x316662c8443126e 0x24c43ee8af71d6d) (w 0x24ac27d8b35169e 0x24bc62c889b0a66 0x312449c89370d52 0x2bde5908905068a)) (q (w 0x1bcc46c8fe11b19 0x2bdc5368f69037e 0x25521a2c937068a 0x2d824aac56d0216) (w 0x24b482086f50a6a 0x352257bc937068a 0x131c508868f0cbe 0x411c19587dd0c9a))))) (q (q (q (q (w 0x24bc7c78b4f0c92 0x1e5c482806b0d52 0x2bdc49480dd1242 0x141c82086f50d6e) (w 0x36b444d8c491272 0x13ec49b8345125a 0x303c81b897681bb 0x25de3358f528f2f)) (q (w 0x24dc1a28e8f1259 0x155c4bb8b3e95ef 0x131c2dc8f691b56 0x24bc30985650656) (w 0x36b44bbc89b00d6 0x15940e6861d1252 0x187c57b892b01ba 0x24b449b90410dea))) (q (q (w 0x3eac5c340dd868a 0x226c46c80dd120a 0xd1449689371b5a 0x35f206ec9370d52) (w 0x4ac4244345a022 0x18402c8b5895ef 0x2c8601d8eac80c3 0x141428589db0042)) (q (w 0x20144018a4b13da 0x2d8627d856d0b42 0x10ee78b8ff70875 0x12d402680ad0331) (w 0x36b42ab8f68981f 0x31661dc89209893 0x312649b8c491259 0x406a62cc10b18b1)))) (q (q (q (w 0x3562624c92d1892 0xcc43618a210d4a 0x292c4fa8aa718e2 0x203440288030f32) (w 0x21ec49781b50b52 0x4cc27a86a91242 0x3124263842f1262 0x1b7c1c480dd1246)) (q (w 0x148408086db0cbe 0x35f420989370aa2 0x35644f984b49ab3 0x24dc2a88e551afa) (w 0x363673189369ab3 0x337466c82df0ee9 0x27d44ef8471079a 0x20142b58e8f8f62))) (q (q (w 0x6d42d48787101a 0x3b44824f1789f6 0x13d4494860d166a 0x24944988f1710f6) (w 0x37449184c71266 0x1b7c1c485471892 0x24ac49b8e630aa2 0x3a3c4024f179ab2)) (q (w 0x21ec0da85a9101a 0x24c4470841f09ea 0x24cc4928f171b1a 0x3744918c49098e) (w 0x154436f83890a8e 0x1aa44978d591256 0x6cc7284d59926e 0x39c66887769b1b)))))) (q (q (q (q (q (w 0x4040998b9f1242 0x1076209841d1e9a 0x29b429990491255 0x42c6384a6d926e) (w 0x172c36183b91242 0x24cc27d80730a0a 0x113c20e83cc9ca3 0x1c4449883690c1a)) (q (w 0x13e45b689f30176 0x3944495852f1252 0x3cc66e88e7120a 0x292c4fa89df15da) (w 0x201c3d887990e7a 0x6cc2d4880d100a 0x1aa44978a6d1136 0x131c36f83891ab2))) (q (q (w 0x31242ce84950aa2 0x11f406e8923126e 0xaa411e900a883b 0x197c781892118aa) (w 0x1adc31b83090d22 0x1aa44ca46919272 0x2bb4361864d0d22 0x200c40389f51422)) (q (w 0x14bc2d484f9100a 0x11f42ce8495098e 0x6cc20e89390d6e 0x24dc06e89231892) (w 0x1b4c15d80348d23 0xf3464583350282 0x1ec43cc873d1422 0xd742d4880d1006)))) (q (q (q (w 0xe445d0801706d2 0x4cc09589210902 0x1a4472a85210202 0x131c46c8933124a) (w 0x107449c86b70aa2 0x3744918c490366 0x1a462b689da806b 0x66c0d080cb2025)) (q (w 0x27641c486910202 0x200c49089ed1422 0x24ac2b685a508fe 0x154426381b3006a) (w 0x11f406e89231892 0xd620e89390aa6 0x284444d856d1c89 0x37b449545a59006))) (q (q (w 0x169644d85a90b4a 0x6b46f68b611255 0x24e401a889b0b4a 0x31242a884c7083a) (w 0x156c06e8923126e 0xd6624859d092a 0x107601a86b1126d 0x172c36186b716f5)) (q (w 0x13ec076892f0a0a 0x40c22d2c9330d52 0x13ec2a389df0c1e 0x156c66e8cd9125e) (w 0x167449989250d52 0x1a2401a469193ea 0x20343d8869091cf 0x24144018aa713da))))) (q (q (q (q (w 0x201452589f50b4a 0x131c2d48495006a 0x248c49b8c490366 0x11c0d0469181ba) (w 0x154c58381010712 0x3d4c49c8b151a2a 0x13d426d89f310f6 0x1cf43d884950aa2)) (q (w 0x16a44738803101a 0x24dc62481b3098e 0x1a4449880dd1246 0x248401a85a5120a) (w 0x16a440289f51496 0x24dc62481b3098e 0x157a2d2c0dd1246 0x66a0b8c4b902e2))) (q (q (w 0x13e42a981a10196 0x27641c481711ea6 0x40437289390ada 0x167424a8551173e) (w 0x2844406873d006a 0x6cc26385a91006 0x37449189371892 0x30b449740cb9252)) (q (w 0x24e435489310ada 0x18dc74c86811b72 0x241449b80351892 0x10742d289290196) (w 0x131c0d985a91006 0x248406e89231892 0x15740b48b608197 0x131c06586e51272)))) (q (q (q (w 0xd449b8c490b3a 0x15b458b8a388197 0x24dc62484c716f6 0x32c01a80dd1246) (w 0x5c623e855a8197 0xaec1e641a1892a 0x24841c88f030f26 0x4046f681331136)) (q (w 0x201c35b8933124a 0x200c508880d0f62 0x9d44ca441d8b52 0x303c0648dcb0e02) (w 0x1a0434681bd0332 0x13e42ae880715da 0x14cc44d85270aa6 0x27d4704841d0a42))) (q (q (w 0x1a2435b85a9100a 0x24a401a86e51272 0x3d4c26380dd1246 0x1544624859d0342) (w 0x32c4958937092a 0x6cc6f6889a8193 0x2ef43528acc8973 0x1adc1c88f030662)) (q (w 0x336466e8b7b09f3 0x1ec43cc89f51422 0x16a440688051006 0x151c01a84c7124a) (w 0x147421789310202 0x14bc29081331242 0x37449184b90192 0x32c49581a11ea6))))))) (q (q (q (q (q (q (w 0x154449b8c490b3a 0x18e46194035892a 0x32e6728d6e8193 0x6862c785951ea5) (w 0xbcc0e480af0045 0xbce0908e368047 0x394a2a8ca051e05 0x341c233455b89e6)) (q (w 0x169605084a28abf 0x40d2344c3f30a09 0x272436a46918c32 0x1b44257844e8f27) (w 0x3f5a473c56f0992 0xdc214499580ea 0x334a214c44f08ae 0x13242d049c9837a))) (q (q (w 0x20c64c4a058ade 0x16ec01a85b694db 0x2c1e4bd8504959b 0x4b419e4b1581e6) (w 0x164e2c98e5496c3 0x33742f886510ce9 0x27d45538cf11ac2 0x1834402880313ce)) (q (w 0xc2c06b46758b7e 0x2bec0ff4b7b83b6 0x279c57687510baa 0x2014403835d0ede) (w 0x168c59c829d0cc6 0x6cc35b89fb1a8e 0x4c457b47518b7e 0x6f449f892293f7)))) (q (q (q (w 0x72c2da493f8392 0x303e0228fd695ef 0x15ee2bd85811ea5 0x33e22c0c0991a49) (w 0x355c4584c2d8dda 0x33c42ea8afb18fa 0x1cf44f387c5101a 0x16fc30687350e72)) (q (w 0x22c60eb85b48bab 0x29b618481bd14d9 0x2df2619c3911a29 0x10325bec9e713ea) (w 0x345a206c02b093a 0x1276049842f0c52 0x14c40f2842f0abd 0xd3c15082c683cb))) (q (q (w 0x157e274901e858f 0x1e6a624c21b1be5 0x23471f479b8bba 0xc03d88669933) (w 0x14ec29986ab1b5e 0x4cc55c48678c4e 0x10ce2198f1099a7 0x298a21cc4391e21)) (q (w 0x1e7a574cb3315d2 0xb9c0d44ce589fa 0xae42458a7299f3 0x33741e783c90d96) (w 0xd0c65442b999b2 0x11cc23b859a9953 0x356608e8ff49a4b 0x158a6b7c6a51ecd))))) (q (q (q (q (w 0x3e44199456383ae 0x28245f64daf8662 0x1b12504ca75025a 0xa561b483c7052a) (w 0x1b164ec82c31a91 0x37ce1c8836b1db9 0x13ec0858b1b0669 0x38fe0ac819c9637)) (q (w 0x10fa728c6ed1fd1 0x49c7f5443f809a 0x37b62c78dec9cab 0x401a00ac0410029) (w 0x186436b4e8f824e 0x3b763748ccc8daf 0x3262788c52f14b5 0x18444f14c998c6e))) (q (q (w 0xb4e16382d293c7 0x34b2654c6411951 0xc3c0724d2d8c86 0x313e0de8c4e81cb) (w 0x2ca25f9c6f717e5 0x11cc8164b298936 0x2eae20a8baa9e2f 0x2dd2523c3f7148d)) (q (w 0x9ec6644b7585ce 0x2e463088b9084f7 0x3662664c36b2079 0x14c40a54d999c66) (w 0x3eae03590009f23 0xb925dac1b51769 0x624000427b84f6 0xae665682b88003)))) (q (q (q (w 0x3d74817864d11c5 0xb961b289f507e2 0x238e37b81df1e3d 0x167429b8f6f0b69) (w 0x32b63758f508b6b 0x3c7e2ab857f1ee5 0x11c26bcc3691af1 0x42c4e083170c8a)) (q (w 0x9f46c18109020a 0x270423886410c8e 0xc5e2c58ec884fb 0x1e4a262c4df0989) (w 0x1af442084710ae2 0xfbc6d488128c8b 0x1e4e35c86c68d7b 0x2e2627584df1711))) (q (q (w 0x1ec435b82951a19 0x343643489f510e2 0x36a60a081071d65 0x15bc589847100c2) (w 0x36a402c8eb29d93 0x6cc0858a349b53 0x39d43e58b2c9ea3 0x34bc3848365061e)) (q (w 0x43452585050042 0x168c51a8805021e 0xa9c0174f7389f6 0x12542498b7102fa) (w 0x335666a825a8927 0x39622afc09b0abd 0x30bc6cd4e598aae 0x97400c85ec9b37)))))) (q (q (q (q (q (w 0x7dc112875f1606 0x178c6ca8de69fd3 0x361c1e64d958bca 0x3c246fa8d311d46) (w 0x26ba6c3c73d0f62 0xc4c34f8329052a 0x1bac5f74feb862a 0x16145608c1a97df)) (q (w 0x338e27b8ce29feb 0xe441988feb0669 0x34b27f5c327031e 0x6ec7aa50018686) (w 0x16ea803c5911eab 0x415224ac5b7092a 0x12ac3e7897b00c2 0x1472809c4fd09fe))) (q (q (w 0x407e2c29011a022 0x1409b8fbb1a7d 0x1e644368550800b 0x4de1c8882b104e) (w 0x2d8a2a8c6131d7d 0x6bc5c7486d823e 0x155c2aa4d3f80ca 0x1ec46bf4ebf82b6)) (q (w 0x14c41794d7f8f32 0x8f4343900a85e7 0x3eee3348db88d0f 0xc3c27d82231c5d) (w 0x40b675789d0a04f 0x2fd2818c6f3182d 0x2b6a5fac423021e 0x164436f503585ce)))) (q (q (q (w 0x40f629d814ea06f 0x89c0848057171d 0x411e3108440a083 0x163c29385791a35) (w 0x3b8e2178ee29a37 0x33ea824c1c31ab1 0x34a413b86838d06 0x399a67dc6391cce)) (q (w 0x33ee31c8cfb085e 0x37a609285311bd1 0x198420b8d851441 0x1aac4d24d858c26) (w 0x26bc5c94e679256 0x3d4733504d9a62 0x35843508b4ea0ab 0x1b9465e8920a0af))) (q (q (w 0x15b449b8d871272 0x21842d18cdd0aca 0x1f9c5258a9b100a 0x32f60d989251266) (w 0x14141fe8cbb1ed9 0x24ac27d8139197a 0x24dc4e98f929977 0x54c4f6879f0f9e)) (q (w 0x168c49c88051006 0x1dcc3a08eaf1fde 0x33647848df516b2 0x249449987b10e7a) (w 0x39c0788cbb0366 0x24ac66e84fb01e6 0x11c476a8c0682a7 0x15ac2b389371272))))) (q (q (q (q (w 0x20342d185650ada 0x249449981530fe6 0x3cc0738cbb0366 0x168a0a9c92b09f6) (w 0x1cf44048f0914fa 0x3cc0a9886310c2 0x6cc492893301ce 0x11c20a9ccbb1256)) (q (w 0x168c2b585671d66 0x341454a47419e12 0x24dc66e88630f62 0xf3a3cfc0dd1246) (w 0xb841b486512046 0x2a562788e1c94fb 0xac615884a10cb9 0x1b12250c6f72039))) (q (q (w 0x10f45f54c078ada 0x4246fa4cbb9ea6 0x38760d985a8997b 0x413c07380f31431) (w 0x382c4954ed58ca2 0x398c35a89310a56 0x24dc37886e71242 0x1474209904e9edb)) (q (w 0x24ac2c1852b16da 0x170c49082251c16 0x2fea80ec9370886 0x24944998b6d1daa) (w 0x1ac30984430b86 0x1b9c80e4ed58b7e 0x24dc7b6861f1262 0x110c4708ed48dcf)))) (q (q (q (w 0x292c58a4f6d8bba 0x193c3e08227203b 0x184c5fd8afb209e 0x354a5fdc5bf00d6) (w 0x36145fd84130b0a 0x24cc7b6892b16da 0x24e449b84430b86 0x14ac4214bfb8dce)) (q (w 0x36164668fa89aa7 0x1da45258b9303e6 0x1ac309887110d2 0x2e4c75986449727) (w 0x106c20986050436 0x2e4e49889251266 0x9f27b6c64f0c91 0x27b4466850f01e6))) (q (q (w 0x1f043df8a4b13ea 0x2db44928b9315f6 0x13ec7b684430b86 0x27bc285427d8d6e) (w 0x9f420a857315f6 0x2db46a9892b09f6 0x24e45fd89310c3e 0x24dc06e89230dce)) (q (w 0x1b8213ec4430b86 0x1adc78146e198b2 0x181c30189390cbe 0x1fac434850f0826) (w 0x1412303c0dd1246 0x181c525844316da 0x1b9e490810b0436 0x187c37886a912ed)))))))) (q (q (q (q (q (q (q (w 0x2dd4496887b0396 0x24e41c8847f0ada 0x248c70589311cc6 0x37409c89210216) (w 0x25dc0a98c7492ef 0x25de06e89230a0e 0x42c17580711635 0xd74189851680e3)) (q (w 0x27b45ce833093df 0x31546e34afb93e2 0x17844388f029727 0x365419a8b1b0f32) (w 0x2e761c8810b09f6 0x20bc30b841b1d65 0x290443886450f3a 0x20be35b87910f32))) (q (q (w 0x181c3738a411d85 0xcd410d803d17ca 0x9344928413105e 0xe4408584fb0c6e) (w 0x24c423f85710ae6 0x1cc49086b7173a 0x181e06e89231266 0x1914781831312fd)) (q (w 0x290443782950662 0x2c643d388570f32 0x2bec58d87f30fd6 0x15cc5ce86070a1e) (w 0x249435b847f0722 0x248c499807309f6 0x36b444d810b01ba 0xc5c49c46079242)))) (q (q (q (w 0x37d43b946e78c0e 0xc4c1948295105f 0x8b411585df0fa2 0x38a42fa432993ea) (w 0xcd419983890d46 0x1a7c22d83308bbf 0x1b9c49885df0652 0x1fbc3d88799104e)) (q (w 0x24946f387f30fd6 0x24cc03984fb0de2 0x226c08580dd1246 0x181c49c89211b5a) (w 0x167420c8c7488b7 0x181c49c845b1f26 0x25ac306893088b7 0x1aa47e78c75125e))) (q (q (w 0x1674499807308b6 0x172222dc6f10a0e 0x177e1c6835d035e 0x3c02156c3030559) (w 0x1a5c326865f1a7a 0x21ec27b82ad0d32 0xd041ae838d0bbe 0x1bc46d6889b11b2)) (q (w 0xd0606e89230d6e 0x24e41a0827d16a5 0x36b444d861f1cc6 0x2ad213ec45b120a) (w 0x2e1c7be8a0b0152 0x1c8c5c280c50202 0x21ec3e481af05ce 0x13dc275901b1a02))))) (q (q (q (q (w 0x238444d806b098e 0x2a649886110886 0x80c11082990181 0x1da4391826104be) (w 0x19bc3708c9c8183 0x27441d185711272 0x3043e487f313c6 0x37d45ac87530e3e)) (q (w 0x249449980f301ce 0x184482084fb00d6 0x3c7c7a98b35094a 0x3cc80b40c19416) (w 0xd043d887691af2 0x2e8c49c87f3020a 0x36ac2b2858b13a2 0x249449981c10182))) (q (q (w 0x184422188e10de2 0xb9c05484fb1262 0x37449181af1ed2 0x116c482889b00d6) (w 0xc0c2c040c19b5a 0x3c7c6278dab1ea6 0x24ba101c1cb11b2 0x354476a82a910b6)) (q (w 0x162449c809b0682 0x2a4378858b1416 0x24c4060887b0396 0x374491844311c2) (w 0x116c482889b1ed2 0x2e0c2ed42219b5a 0x385426280cf0cfa 0x2c449780971aee)))) (q (q (q (w 0x4a47a98b351092 0x80c6d5843f025e 0x3da478f8221159a 0x2a4060887b0396) (w 0x36b437880dd1246 0x24c4221845b120a 0x116c82240a984fa 0x25dc054862b125e)) (q (w 0x116c4828dad1136 0x70461140a99f9a 0x15ec0e08acc8183 0x2a4495852b0de2) (w 0x16cc23e85608397 0x24ac29586f10af6 0x32ea0e5c1cb0152 0x14ac7a98e971aa6))) (q (q (w 0x72c54780a91256 0x14ac6a9901e8397 0x72c23980a91256 0x5fc2aa41cb951e) (w 0x406c2bd90532072 0x1bc40e584eb006a 0xd6054892b0a56 0x11aa054c62712dd)) (q (w 0x33da0bfc4070116 0x2cc444d41cb8116 0x367c43788091516 0x27ec29085650daa) (w 0x24b449c86b70722 0x80e06e8923006a 0x165c110c9fb0a41 0x27ec29142038406)))))) (q (q (q (q (q (w 0x2a340d0851c84c3 0xa662b28b1084fb 0x37449183910d6e 0x283c154c035125a) (w 0x1e6450884f88683 0x101e40688051006 0x29cc09b822b0be9 0x24fc43d84d1177a)) (q (w 0xac2df815b02ea 0x72c235892f19ae 0x101c70e84c702fe 0x22ec1ab83690ade) (w 0x17243cf8b11190a 0x4041a0889b11d6 0x249449988d90a42 0x37449183910d6e))) (q (q (w 0x24c42098035125a 0x22c13e82a9085e 0x72a015c2030c76 0x12e209bc0091ff6) (w 0x4dc015817f8b1e 0x374491827d0856 0x22c31d8035125a 0x3a6449c402b8406)) (q (w 0x35f2015c02b026f 0x72e23e8e63087a 0x131c2698a6d10f5 0x172445d8369083a) (w 0x2c442b2852111d6 0x72c49c86b70722 0x5fc01589290006 0xd449680dd1246)))) (q (q (q (w 0x27ec14c85208407 0x248c0bf86b70722 0x9f601a892d01ba 0x9f449c85930395) (w 0x72e23b802b0406 0x148c58881b31ff1 0x1adc239843d07d2 0x24b406e89230722)) (q (w 0x3b22101c02b006a 0x19d407390330baa 0x104c0d98751190a 0x38cc090851d1136) (w 0x24b41c889251266 0x183406e8923006a 0x80c7a981a1094a 0x24c4354892f16da))) (q (q (w 0x24a400b80030396 0x10d41f442038056 0x36a213ec035125a 0x3b9a154c7e70e7a) (w 0x1cd43998eb30452 0x404090889b1b52 0x3744918b6d0a42 0x24cc238802b1252)) (q (w 0x2424386a9124a 0x2c442b2856f04fa 0x1adc1c881cb190a 0x3744918035125a) (w 0x4842d841cb8406 0x6cc0d6889b1176 0xd449681cb0407 0x248a0e5c0dd1246))))) (q (q (q (q (w 0xd449680dd0406 0x11cc3378b3e8407 0x147421e84b50d52 0x18dc73186e50006) (w 0x72c49c802b0b2e 0x14841c482988397 0x1adc01a892d0676 0x248410181370266)) (q (w 0x13f43b641378396 0x193c3318bbd0ede 0x33743618e090bea 0x21a443589f5104a) (w 0x1b6449c86b70daa 0xcec10d85650712 0x4b45b08ea70826 0x21242df80d917da))) (q (q (w 0x24bc52981151262 0xac49086a9148a 0x248c49289330c76 0x2822015c13701ba) (w 0x21245f68ea70976 0xae015813714ea 0x165c0e5c1370441 0x226c74d887a8407)) (q (w 0x2c440d181b3036a 0x80c49c86b70722 0x24b406e89230a36 0x15940158921006a) (w 0xae09b82610396 0x6cc44d81210a45 0x389443788090b46 0xd449685971272)))) (q (q (q (w 0x4de2b280dd1246 0x4de09b8cc11241 0x17c40e5c0e71431 0x353c49885bf0c1e) (w 0x68424386530b86 0xd747f787071066 0xa743d88aa715da 0x200c40380f31672)) (q (w 0x6cc2d18d4d101a 0x24b449289331136 0x241406e8923006a 0x4dc20985650056) (w 0x80e2cb89390d6e 0x2ef43a18b2519c9 0x20141ae8369141a 0x2ce45ea8b111c5a))) (q (q (w 0x24cc110c6b70b46 0x374491892d124a 0xd424389390aca 0x16c07f42298b2e) (w 0x2d3c0fc845309fe 0x201c5258a4715da 0x184c2d18bd5100a 0xd4496892916da)) (q (w 0x9862e180dd1246 0x10bc49882290341 0x1594015890504c2 0x24e435b81370826) (w 0x68610181390b2e 0x5d2114c08f1da5 0x1f040ab871106ae 0x14404084531092))))))) (q (q (q (q (q (q (w 0x184c60784131da6 0x26c114892916da 0x3d4c43d88bb09de 0x68c0bf81b5035a) (w 0x37449185c30342 0xac4828035125a 0x80c09b851b0976 0x5fe507813796a6)) (q (w 0x2f8c64286612085 0x24bc37289390722 0x4dc48286a90d6a 0xac06e89230366) (w 0x5fc44d8035125a 0x6845ec89208343 0x14742178931026e 0x40429041a1826e))) (q (q (w 0x68631a81a08407 0xbac38883c1171d 0x248439a82250453 0x148408081330282) (w 0x248c0d9806b16da 0x4dc015890501ba 0xd449681a11252 0x187c498862b0c16)) (q (w 0x984507889a84c3 0x11cc0b84261826e 0x5fe0bf889a82e3 0x24844d782290e69) (w 0x3cc073879f0282 0x29f429081010266 0x9844978f8f16da 0x24cc09b806b0366)))) (q (q (q (w 0x24b449280dd1246 0x684494817f006a 0xae354802b120a 0xac06e81531245) (w 0x353209bc035125a 0x24bc49c85cb0ada 0x248c0d986a91d32 0x1cc01a892d01ba)) (q (w 0x4dc482802b1256 0x29342d141379266 0x24e427d856d0a0a 0x37449181b31d32) (w 0xac4958035125a 0x28b477d4137826e 0x3fba0bfc36905c2 0x54c48241a194ca))) (q (q (w 0xac06e8923026e 0x40fa09bc035125a 0x24e4015892b1d32 0x4dc815889a8453) (w 0x276c1ff8b2084c3 0x2c7c5258ae70a0a 0x3914434886b09f6 0x4dc44d80dd1246)) (q (w 0x24ac01a892d0ada 0x98449c81378056 0x8a213ecb531252 0x1aa413e892f026e) (w 0x6b43d68228826f 0x4dc06e892306d6 0xd4496802b1256 0x1eb413089388453))))) (q (q (q (q (w 0xdac0d6802b1256 0x24b409b80dd1246 0xae1148929006a 0x14cc4958ced1251) (w 0x8475641378056 0x292c57385050a1a 0xa3c39b886910d6 0x105420c811f1f66)) (q (w 0x2c7c5ea89210836 0x248c35b856d1d8e 0x24b409c892901ba 0x14cc49584fb006a) (w 0x313448242298056 0x24ac1148939026e 0x4de494802b0a66 0x187c6dc865f1a8d))) (q (q (w 0x398c49c86b70ada 0x24b444d81b31256 0x8a606e8923006a 0x200c30f8a1107c9) (w 0xd449681b30b46 0x40ca130c0dd1246 0x94424427d900a 0x8f47e28b6105fa)) (q (w 0x9630f88d90266 0x277c14ccda908e1 0x3c0c43888690e7a 0x6cc49289331242) (w 0x3744918035125a 0x1ec481d42eb8d6e 0x1b4c2e4887106ba 0x1f842668b05141a)))) (q (q (q (w 0x24147c7806b14fa 0x197c1758439004a 0x170c1fb861f1b72 0x248c0d989251266) (w 0x15a42b786b701ba 0xd4496889b04c2 0x27d47048a0c8683 0x20dc35b88691a1a)) (q (w 0x27245da887a87cb 0x28347b4828f06d2 0x236458283e50da6 0x159435b89251266) (w 0x248c4828035125a 0x2bb46b243e981ba 0x40cc7a988071a36 0x24b424384cd07e6))) (q (q (w 0x3c0c4904407806a 0x101c58283e907ca 0x2494499890500d6 0x1adc06e89230366) (w 0x197c30d889b04c2 0x1a4401a892d1b96 0x3b221f2c341125e 0x1cf44048c8b2066)) (q (w 0x3c0c438886f0f32 0x249449989210722 0x1adc06e89230366 0xfa601a892d0ad2) (w 0xfa421c802507c9 0xd44968dcb0cbe 0x24bc30d889b04c2 0x8a449489390682)))))) (q (q (q (q (q (w 0x1ebc58540259cc6 0xbac6d482bb0e76 0x24b40d989251242 0x8a606e8923006a) (w 0xa92012c1370049 0x1ac45fc8677096a 0x3e0c1da85790d66 0x98636681330676)) (q (w 0x36a213ec9df04f9 0x8a44908ee70e6a 0x15bc2b4847104c2 0x14fc13e82210aca) (w 0x249449988d916da 0x226c0d989290056 0x248c01a892d026e 0x94498892f01ba))) (q (q (w 0x132420b87de8443 0x1efc553879a8453 0x1744281828484c3 0x114c63e805900c2) (w 0x24cc3e7826113c6 0x183411485bf124a 0x24b406e89230366 0x193c1864261806a)) (q (w 0x14043c34285899a 0x1d5413042eb8ace 0x24cc114828508e2 0xbac30685bf124a) (w 0x24b406e89230366 0x3eac4014261806a 0x13242d1810b04a6 0x18342df856b1756)))) (q (q (q (w 0x1fbc413879a84a7 0x2bc40308548850b 0x11c43e789c1050a 0x9841fa83fb04a6) (w 0x6cc492893305d6 0x3744918035125a 0x24a409b889b11c2 0x4072129c0251262)) (q (w 0x38743f0880500b2 0xc2462240598366 0x404c5a742618c6e 0x3cc5258aa70f8a) (w 0x2e7c39a87330e72 0x4132142c60d0b7e 0x1f9c3ee82c10ed2 0x3cc58a897b1bea))) (q (q (w 0xa141128103020e 0x241453e8c811242 0x131c269887b04c2 0x9f4372822900b2) (w 0x24e4129892b16da 0x6cc49289330442 0xd449681371136 0x18342df80dd1246)) (q (w 0x944988929125e 0x1665638cf0804b 0x38b2012c6a90049 0x40e2b68b1f0bc2) (w 0x3d4451a8f051241 0x1cc0d9810309f6 0x14ec44d8153120a 0xd449680dd1246))))) (q (q (q (q (w 0xac012852f1256 0x39c03841379266 0xee44908d8d01e6 0x4dc2b28dc10712) (w 0x40c49c89250bca 0x24cc0a9890500e6 0x24ac29d889b0366 0xac01284430a5e)) (q (w 0x3744918035125a 0x1e64638832880e3 0x1fcc3f58b1b0f62 0x31641dc850f1242) (w 0x24943728dc10712 0x241403981031272 0x1e1c2b2893302a6 0x226c0d984fb00e2))) (q (q (w 0x24ac06e89230a76 0x24b401580250a5e 0x81c3c74071806a 0x30d47ca81291092) (w 0x23641dc823d1572 0x1c44988153120a 0x6cc27d87151272 0x14bc495853b1136)) (q (w 0xd4496802b004a 0x27ca039c0dd1246 0x24847a881038aca 0x13ec38a893900e6) (w 0x226c0d9852f1256 0x24b401580250a76 0x24c406e8923006a 0x40c49c407380e2)))) (q (q (q (w 0x248c4908eb51ea2 0x24b429d889b01ba 0x14bc49584fb006a 0x1c4498802b004a) (w 0x24c4039841314a2 0x54c482863b00e2 0x94297853b1136 0x248c01a892d0056)) (q (w 0x2645d6402581ba 0xd677d87368057 0x1c61b582b90b51 0x1ce18584f518a1) (w 0x1c1a012c025126d 0x394421d40dd871e 0x29c2b380708207 0x10c1254071835a))) (q (q (w 0x4de25f8726814f 0x26720a9c3d50f85 0x403c1ef42078bb6 0x3352110c6f307b6) (w 0x8a610e87990ed2 0x92129c5871831 0x161c7d1426191de 0xb063e18024850b)) (q (w 0x1afc18983950efd 0xc366b78c9e85d7 0x6f40ce81731aa1 0xafc6964173815e) (w 0x1c5c6bf8b028653 0xea61d483768683 0x3a7a18ac31520b9 0x285c4cc43d59dea))))))))) (q (q (q (q (q (q (q (q (w 0x2e5416785f887cb 0x319419c86b50246 0x2d32091c3a70dd2 0xfd60e883e99fc2) (w 0x1bcc47480fb1186 0xfee35580250a76 0x3b2c16c85131fd1 0x2c3407b88c2880f)) (q (w 0xf641f0838903a2 0x3b2c16c8fe906ae 0x264453c890f044a 0x263c31b860b0fd2) (w 0x3de37986b50c56 0x19fc35589731ef5 0x21b44a080f707ca 0xfec47486f30d6a))) (q (q (w 0x1aac01240f7942e 0x2f7c1658fbc87cb 0xd3c169845f158a 0xa4452283df07c2) (w 0xb4e31a86f3060e 0xfee1d686f31921 0x230a20ec0f507c9 0x28ec734443981f6)) (q (w 0x88c47a443b9e92 0x116e187843f89f6 0x194c520848b1ad1 0x134452e840088d7) (w 0x27e40db885d0996 0x3f42358d4d0d86 0x116c3a5883501d6 0x1adc2b6843b0446)))) (q (q (q (w 0xc3c27d80fb0312 0x3dc20e88008803 0x3f41ca82e288b7 0x183c3af8af51c76) (w 0xc3c0fb82250b7e 0x11ae6c488a485c7 0xe6436082290fed 0x194407e85ed0e1e)) (q (w 0x16fc3078a691bfa 0xe6618784fb03ee 0xefc1cc8e631159 0x22d41698899115e) (w 0xe9c1c38dc68917 0x1bcc5958bf11cca 0xe1c245889c870f 0xb4c44b8319116a))) (q (q (w 0x12bc6a28288870f 0xb8c3f684271cee 0x409c21d82230f7a 0x1adc27d8189061e) (w 0x2cac7b442e38ada 0x229c1c382e3113a 0x226422d846b0a5e 0x225c45788a505a6)) (q (w 0xf9418c80f7083a 0x289c6c442d38de6 0xf9416980f5114a 0x2b0c32e42d381ee) (w 0xe1e273845f0cf6 0xc03f821917bd 0x33340c3833a88b7 0x61e03f824b074e))))) (q (q (q (q (w 0x116c6c7849b08c9 0x2f7c1558c530cba 0x3edc34b82cf030e 0x18d41488307070e) (w 0x1aa43798a4520be 0x40dc7fd41879cc6 0x2f72155c3a10432 0x117c5ef82ab054e)) (q (w 0xc6435481870d32 0x29141838635112e 0x17c58841878de6 0x22d42b686b70f5a) (w 0x417c45488a7030e 0x1bcc0d185ef060e 0xb0c01d8e8080bf 0x3f4588836d06be))) (q (q (w 0x1eb47168a3501d6 0x13ec2b687150d6e 0xe646e4889c830f 0x1aa473188ab115a) (w 0x289c4538187116a 0x1bcc1df8d890a5e 0x226445288af0312 0x3dc07a88a500be)) (q (w 0x17e1f282d30346 0x1eda155c57f1d7d 0x30c428742cf891e 0xe1e08d872e85a7) (w 0xe660cd84c1032d 0x34a21d0c5831ba1 0xfe222dc621085e 0x14dc0448c01208e)))) (q (q (q (w 0xfe620284730006 0x117e0218041066d 0x4b428c83ef08c1 0xc041eb412d826a) (w 0x11ae1d2811f1f66 0x375a108c2110649 0x122e1ec8fdd1b2e 0x3b5a204c4090011)) (q (w 0x2cec288448f897a 0x12e627685bc8937 0x1e2a25dc3690ee9 0x206c72e44bd9a12) (w 0x12fe3c58a9b0f12 0x149a260ca4710d1 0x9227cc4350b2a 0xec412e40298052))) (q (q (w 0x21343d487610792 0xd9430983f70436 0xcec4c68389067a 0x22a429981271e22) (w 0x1aa44d481f701ea 0x3ec46343b1928a 0x3d44548d6b0a23 0x70c0a84513944e)) (q (w 0x23c0e1903c8a33 0x3d428989448a37 0x3bd47b686448a27 0x3ca44d98e2f0d6e) (w 0x1f043f588691cc6 0x13ec1fb8365109a 0x184c4d689710bba 0x26a41d8899b0a26)))))) (q (q (q (q (q (w 0x40a428843b18d52 0xec44ad80f51152 0x37da1d8c94511e2 0x1a0406445139d72) (w 0x39e45118d070152 0x21dc6fb8b991faa 0x1aa418c861f131a 0xec448988f1128a)) (q (w 0x2a422188f68153 0xec448985131572 0x2cfa054c3e5128a 0x32676b847309be) (w 0x1bc430f86a90bfe 0x3d444f43b19086 0x15640508ddc8a27 0xaac0e080091b56))) (q (q (w 0x30bc1d8866b1ed2 0x152637886ab0006 0x326378848f0191 0x123e2ac85570011) (w 0x22622aac6ab1eed 0x134064457b81ea 0x160620e889c8193 0x1602095c12b1025)) (q (w 0x3e622c0c0a9185e 0x324302824301ea 0x1aac0128c2f1086 0x187c35485490b02) (w 0x213443440c98152 0x3e9444f83650da6 0x3ec30983f71126 0xe2420e88ab144e)))) (q (q (q (w 0x3ebc50986b70676 0x946cd88431cc6 0xec432f86a90d56 0x15ec05480c91896) (w 0x940648d9b1572 0x1912121c0a90d56 0x3d6a1d8cef51c5e 0x152635582430272)) (q (w 0x1fac4348e7b0761 0xfdc309884d1eda 0xec627d86b703ee 0x3c2c2ab85591e71) (w 0x1aa42788f170aaa 0x152444e85390de2 0x3c2a2aac0a90486 0x40e479c84eb0ab2))) (q (q (w 0xec445e894317d2 0xd942aa894101f6 0x398c012893b12a2 0x14e43558e47120e) (w 0x251c2a4889d1202 0x324121818f1296 0x1aa42ee80a90de2 0x197c74540a98c3e)) (q (w 0x1f743268a110d1e 0xfdc27d85050c92 0x3d401440c98d6e 0x250c299889d0053) (w 0x3242638b468487 0x301412184fb0ada 0x2a435489470c3e 0x13ec2b68b468193))))) (q (q (q (q (w 0xec625f83208487 0x1aac01281f706ca 0x15264a386130d4a 0x1b1c2aac36507c9) (w 0x15242828a9b10c2 0x1adc06486f31276 0x11b4354894707ee 0x14cc4a140c98bba)) (q (w 0x2340e184fb02a2 0x357452e887d169e 0x1c44363880510ba 0xf941fb86b706ca) (w 0x19b43ac8bbe8a93 0xc1c3558eb7004a 0x11b42a4893b0de6 0x237405485dd113a))) (q (q (w 0x32448386a9128e 0x139c79c40c9883a 0x104095446d89b6 0x11b4381845b0a46) (w 0x250c297842f0b1e 0x10bc28e80c91282 0x3244a089430a5e 0x218477a80348083)) (q (w 0x1f7454d89ed1422 0x15b435b84fb0a0a 0x177423083f1006b 0x254423686a9128e) (w 0x17c49d804113e6 0x187c05480c91282 0x4ac2098b1e8257 0x27cc4a8805f1276)))) (q (q (q (w 0x4ae06480a90082 0x38b408281091f61 0xd40d98a3507fe 0x14ec44e84fb163e) (w 0x15b402f893b1282 0x27b450883d489b7 0x34dc26382891006 0x2c7c01a841307fa)) (q (w 0x25044a3894b09f6 0x151c23b80358ada 0x27cc4a884db0256 0x1aa44a3861f0bba) (w 0x2a4064805f1276 0x3c5c2cd412b8082 0x2a42ce86a91cc6 0x136c7dd895087ab))) (q (q (w 0x187c2ee846d07aa 0x3244a086a9128e 0x4ac02085070152 0x136c2c8895087ab) (w 0x32435489470bba 0xf5409580410152 0x398c01a89508257 0xf542a384770256)) (q (w 0x32402f893b0082 0x2a430f86a90bba 0x27a40028218806b 0x10bc22e82fd155e) (w 0x1a1c8058ab9009a 0x8f435a88670c0a 0x187c01a86ab0d52 0xd948178868800b))))))) (q (q (q (q (q (q (w 0x227c020c1f71d1a 0x226445588b5114e 0x2d7c221805f01ea 0x1aac012859d0d52) (w 0x36e432f8e63000a 0x2a4a026c61f0152 0x263c4ab89990082 0x412c3874041921e)) (q (w 0x29747468911133a 0x215c42e87171422 0x3261b28b2310c6 0x3ca458e86fb1299) (w 0x7dc3b087c1097e 0x269c48f87110c26 0x3244de89cb124e 0x4ae1b280eb01fa))) (q (q (w 0x184c0fb84c11d19 0x259c484895d12b2 0x4e40c480410256 0x14ec805821b10da) (w 0x9435486b5009a 0x398c00280350d56 0x187c0548db90cbe 0x1bec3278d848083)) (q (w 0x2eec52e8b1d140a 0x1d8440284bf0f42 0x184c0fb83f710ba 0x22ac4528b231752) (w 0x3d41b281891132 0x284c35b8c870a26 0x14bc299900b0436 0x9405486a90d6a)))) (q (q (q (w 0x1430f80350d56 0x10428385fb1cc6 0x19ac21a8602800b 0x34a43408db88083) (w 0x10bc5f681151016 0xd4054861f0a5e 0x1182026c0050de6 0x21a42098a4b172e)) (q (w 0x9427d8e8d0fda 0x1aac4ac865f0d02 0x177429d804d1b72 0x2a420e889f0c3e) (w 0x1b1a026c0050de6 0x276474686c52002 0x1f7454d8a1110c2 0x13243248b4f0ca2))) (q (q (w 0x1adc2b6824309f6 0x49c8128e8e822b 0x255c08a89590257 0x257420e889f009a) (w 0xd405486a90bba 0x2a2026c0050de6 0x32208ac0350256 0x1aac6dc80250cbe)) (q (w 0x187c3548ee1047a 0x4540548035009a 0x229a064c1151316 0x29748254115a0aa) (w 0x1b1c25f885d0642 0x184c012836503ee 0x2a1c2e4412b8d56 0x22643558b788487))))) (q (q (q (q (w 0x1adc026812b07ab 0x10be66980348257 0x4ac48a80291155 0x2a40648115085e) (w 0xa4487412b8d52 0x454217812b114a 0x32605486a90192 0x215c07e878d1219)) (q (w 0x62458f86c70836 0x3242b685dd01ea 0x1341b280a90d6e 0x129c4348736822b) (w 0x2bfc487828f1752 0x47c55c8fb3163e 0x15b401a85dd114a 0x263c1b286b70192))) (q (q (w 0x2a402681150d52 0x3bc2064c3e501ea 0x604382403b8076 0x229c4088e550296) (w 0x4ae0968a5a822b 0x215c5088e8d0229 0x13435b83650d8e 0x197c35580250866)) (q (w 0x1a04379824f0256 0x1435880a91b72 0x13630f80350192 0x1fb419e811f114d) (w 0x116c69484130e02 0x32401a85dd009a 0x1a0435580250d62 0x1430f80a91b72)))) (q (q (q (w 0x136355802501ea 0x107445a8d6b1f01 0x1b9402680350d56 0x1600286b1000a) (w 0x14ec01aca1307c9 0x2a629c8a12809b 0x240c18387591f01 0x3d742e683208193)) (q (w 0x3244b380ed06ca 0x1f9c54d871710c2 0x219c4de8239169e 0xc3c27d89cb0d52) (w 0x140268999004a 0x1c4417289268193 0x4046d740ed86ca 0x1bfc44887571c7a))) (q (q (w 0x1fac4028f671aba 0x3ac07e80ed0f22 0x93427d8327031e 0x3b657c830f1332) (w 0x2a44d9853f0192 0x177402686ab004a 0x13631389a7000a 0x177450980ed0d69)) (q (w 0x284a054c627000a 0x2a44d98627178a 0x2a605489b30de2 0x284c5e781bb1795) (w 0x1344d380250152 0x8c40ba404d8d56 0x3d24114876e8153 0x2d3c25f86fb0fce)))))) (q (q (q (q (q (w 0x326187861303ee 0xc3c54e88f516b6 0x941938999031e 0x13ec026891f0d56) (w 0x3b600289cb134e 0x1fac45081011da1 0xc3c1b2902f0f22 0x1fa44b341158886)) (q (w 0x142ee8115025b 0x7dc29d80fd01d6 0x3e0407686a9137a 0x13448f89a7006a) (w 0x4b201ac6ab004a 0x14cc25f870f06ca 0xd430981f71426 0x2d6c002830f1332))) (q (q (w 0x1fa42998a12809b 0x23467a40ed806a 0x23444028d5d1122 0x249c1b280fb0e22) (w 0x3d445a85330d52 0x266401a80ed12ce 0x284a076c04d123e 0x247c07689b31202)) (q (w 0x33ea026c3e5009a 0x24c24e887703ca 0x14193841d116a 0x13429786ab0c4a) (w 0x141938c6b006a 0xd63548035009a 0x2daa026c4870f39 0x187c140866d1b96)))) (q (q (q (w 0x45634d86c681db 0xd2096cd311dd5 0xe2c4f741819cc6 0x145c00f8c3083cb) (w 0xc3c193818f178e 0xadc0fe423186ca 0x165c64d41fd878e 0x180432f8f02856f)) (q (w 0x2b3c42b821b1422 0x2b62217c6b71646 0x7c38444338436 0xc841b187cb021e) (w 0x1c5c58683331942 0xc3c193818f0f32 0x10d629987e8803f 0x398c01a8ec700bd))) (q (q (w 0x2f3222dc005114e 0xc1c01280ed0eb2 0xd476386ab0de6 0x1422d805f1cc6) (w 0x266a076c6270522 0x144222dc8a71c8e 0x1aa401283e11e3a 0x71435586f3060e)) (q (w 0x117631382911c8e 0x3da40ec8f1d07c1 0x1bd435583070d52 0x189c148845d1152) (w 0x10bc01a40ed81da 0x30bc44f8365062e 0x1aac012830f0c4e 0x10ba148c0ed000a))))) (q (q (q (q (w 0x14313830f06ca 0x11761f28e63006a 0xa46076829112b6 0x25641b2842f0301) (w 0x1aac012830f0c4e 0x9ac4ab442f800a 0x21c473686050f32 0x3b1c3f68e8d0826)) (q (w 0x10bc7318681006a 0x36e435a80250cbe 0x189c00285dd0d56 0x3aba135c29101da) (w 0x18cc0c0442f91ea 0x11b6002836508c3 0xf9224ecec70301 0x255a236c29108da))) (q (q (w 0x3b4002846d093a 0x9ae148826b0a76 0x140da8ba10301 0x10cc01a446d86ca) (w 0x221c0028e631932 0x1aac4ac802508da 0x9ae14880ed04d6 0x60a000c0390001)) (q (w 0x21a41b28a4b1d9e 0xc9c0c78a390c66 0x5a40c0803989f6 0x229c076889f000a) (w 0x11820c1c29104d6 0x229c0c1889306d6 0x3b4148826b113e 0x43bc40ed800a)))) (q (q (q (w 0x2b6459188630f32 0xcba0c1c3650722 0x618783310002 0x1bcc2f4426b8f32) (w 0xa4622e889f0d56 0x159471681a31b69 0xd432f81210a42 0xa442998db91cc6)) (q (w 0x256a219c62701da 0x10cc22e8461985e 0xa4429987e90522 0xfa446340ed81da) (w 0x1bcc01280fb038a 0xa4645488f10d56 0x7641f444339086 0x225c37a86ab1ed2))) (q (q (w 0xa4614884330a72 0x10ce1488555113d 0x289c45384fb0c7d 0x60435b88a90a56) (w 0x22ac45484331086 0xc5419a44338d52 0x1176193818f0662 0x1401a839108c1)) (q (w 0x14e456087da88c3 0x10cc731846088db 0xd0459b44618522 0x118435580250683) (w 0x256c00280ed1226 0x155473180350522 0xd02148c29112b6 0x15343b8434186ca)))))))) (q (q (q (q (q (w 0x11862598d2d15ca 0xa462198c2f0521 0xc9c0c7836d1ac5 0x3312260c3210867) (w 0x1e443b08b1d1fa6 0x291c21d86fb135e 0x1adc25f80eb01fa 0x398c4ab80350c26)) (q (w 0x2584193818f1dc6 0x1418780bb0c3e 0x23d406444db83ee 0xc3c193818f153a) (w 0xb8c0c040c989f6 0xa4426d89590192 0x1407689611212 0xf94354895d09de))) (q (q (w 0x2d9452387c089b7 0x255c59786130a2f 0xb8c4ac45498b86 0xd42a4844318d6) (w 0x1419381f71cc6 0x242426d887f12c2 0xf9416a829101da 0xd47c489f285ab)) (q (w 0xa444ab80051d8e 0x100226dc95905aa 0x1aac01a802505c6 0x256426d84431cc6) (w 0x3b44848291000a 0x37b464b42e392c2 0xb541718db90cd6 0x32c216ac2910c3e)))) (q (q (q (w 0x260401242e38242 0x231437983f48803 0x23b4355802501f6 0x127400243f5886a) (w 0x17c16a83f50522 0x3eec01a42d585aa 0x2d946628b1c87eb 0x1d843e084331fa6)) (q (w 0x291c7ec86fb0f22 0xc3c35b84bf0876 0x3ac1fb81f70c26 0x22ac0c0843581fa) (w 0x9444c88af0d52 0xb5400280ed0d56 0x3f4219449d8522 0x127402f443381d6))) (q (q (w 0xf9216ac2d5113e 0x398c01a83910682 0x136e0e18994893b 0x24522a4c3910681) (w 0xb540768005093a 0x16444f9449d8d52 0x1a5c25b8d348a9b 0x27cc2a68669092e)) (q (w 0x295c01a82d90dca 0x3b4488849d0682 0xd94002830f0c3e 0xe441fa44b785aa) (w 0x187c16a8291000a 0xfd425b83e487eb 0x24643d881fc896f 0x28e456c834110e2))))) (q (q (q (w 0x6041b28327031e 0xa4407680050bba 0xfd425b849d05aa 0x64463441fd87ca) (w 0x148426d80d308ea 0x15dc7b084ef0136 0x1042998ded0242 0x86c44c88791172)) (q (w 0xefc1278ad90682 0x68c4be861f03fa 0xf1c16c83c9036a 0x1aac01283650522) (w 0x1407682d507ea 0x121c15f846081a7 0x15dc4ec86d306c6 0x1046f68a111522))) (q (w 0x246444c87a70f52 0x2b641a080d30436 0xd9473180350d6e 0x17743558025061e) (w 0x140768327031e 0xfd430f81fd05aa 0x6b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11437368669356427747352),(2,16711999542),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,905307647875555344),(15,8782545832198088765692615363829798),(17,62871669760841434258440337),(18,1474612),(20,1026874047126118425),(21,7674624745370176069774),(26,136904700633112),(28,4685909891719199383580),(29,39036287098903),(35,113260906021007),(36,8191250689517230932103),(38,14942785995908504469570),(44,14056905430107952029764),(47,16711688264),(48,14647043593583743614985),(51,1117002668414541833),(56,7708187255892936298190171066081309),(57,905329638712156295),(79,6936754982421794078853),(82,136354543165644),(83,1035927981531652233),(84,67708000278137502220656780),(85,1216014784571498502),(89,837764099563708551),(91,8301967182757513920662),(96,9445746394416664912029),(100,32040260853943865906208809),(101,886458763716739102561779728391),(104,7674638251220450508936),(110,117571946960034927953240108),(111,1270064574820999191),(112,140204377366732),(114,886454532439467932373360123908),(118,136904701190168),(123,136902150922312),(127,1918587497650707283972),(129,9408879935014238224577),(136,255041944849045820856086970372),(137,767606847874518221259964350482),(138,25502179388),(145,77078208451864951910629529),(149,4706091021635264680043671928979588),(150,8194885793540530675556662273974297),(155,126457260597391),(158,9150485837117039239190),(167,972878135564640392),(169,5213094309532466498055125240782984),(170,13208364209366676987945),(175,8191345273908451582099),(176,999920078253678749),(179,549711270910478341008260219022),(181,3837292106486395731976),(183,9408879921819226218658),(184,15034196175),(185,67103057689934427164221585),(191,4501460453284643151904),(192,16711999614),(193,4685860340027999297560),(195,38387305919405099762229280),(196,548888),(197,68007870329103000978653317),(199,1491011),(201,999908529421893767),(208,14130777953351474946080),(212,1441187618107924497),(229,2150190453584585897409895756668932),(240,1013430876934512785),(241,421967749017621098016838501415330152333316),(242,292766415063351318),(243,9445746396616225054880),(244,1148541614467260561),(249,89464348029149190027550728),(255,10773132750418941878276),(256,14315123785353289572356),(257,122060287959063),(259,71335183610391405943095382),(264,103366241132677),(266,810742502202318980),(267,131401304367238),(268,1026919682631049348),(271,17114521793),(272,9187347847901191880864),(273,28412966863738020437499911),(276,130870057143776410199203876),(279,77380661164101506740494489),(280,119989097622988835382534176),(281,10847144912193109417990),(289,7932924180250266927136),(290,819750800968704134),(291,1035923583082487942),(292,1035927981128999046),(293,1035927981531652230),(295,12886237208),(297,9445881507353825239200),(304,1148524018724503604),(305,614085362469514625425823998102),(307,9445777926209985183919),(308,9408911456361258516642),(309,15975267711488977444888),(310,463926292795432982),(317,17614096561584327188257083269163991089),(318,454916893846347808),(319,38085074311363111413989420),(322,9445881507354093674656),(323,105565801316527),(324,1585336894333050960),(325,22817726532),(326,102266259734690),(330,14020966714974589665325),(331,13134550210374361653293),(332,46525130010742826557783018533422366745),(338,1153052362061512877),(340,123625246063853163400921113),(341,15101288605),(342,102266460979345),(344,15906668685),(347,1148536666665009284),(348,7708107958216597069662047487623200),(352,869298643609600052),(355,105016045478050),(359,4021840607618468773892),(360,67103500285673813031723158),(361,983027757560271791546584981508),(362,136904700330008),(363,255041945254959778663839858710),(366,14610298719827592028177),(369,972895730905170073),(370,15385629518486028427317),(373,15385156547615750807578),(377,118210990121105),(383,7121298999747663904913),(386,262474421489161483201370275844),(390,103374594950229797806350343),(394,262463237633895815541051154436),(395,17114652897),(397,1044962114592628775),(401,136349710737540),(404,4095636594410358407207),(405,3837377678728076271624),(416,4685765762786557075497),(418,631418941461512557183219908808),(419,262462330902642123870004674578),(421,25502253107),(422,38387896201692564689485856),(426,267426484357436302620157837320),(428,537322803057351503084967264392),(429,14905446628856040898589),(432,25501851677),(435,96717644530288697423372305),(441,136353871831166),(443,869298643609600157),(444,851279847053607069),(449,2251609936497299083896645445173292),(450,1148522921024938140),(451,968384432145899667),(460,932349587209011350),(461,1044962121572753543),(462,869299743725289634),(464,77380661308241984993198242),(465,32039854985041848588976134),(468,869299744127860893),(472,31435797881079009575845924),(473,140200551743650),(478,628940642424331266672850813070),(481,27986010172),(488,11437445230550093045801),(489,3579091724402780667936),(490,136900473192488),(494,70126220906306276918108296),(497,80273342496835),(498,2039860),(500,1153027618351874205),(502,887298196832829572),(503,896305396087570564),(506,136904700321816),(508,8301998716202987495557),(509,140204444410049),(512,107606942578406030372798516),(515,42539210766350012508794793814720421929),(516,1031444175261311109),(517,125358017413317),(518,13423386765),(519,1013396238090027144),(520,125358017388676),(526,2039833),(528,108202698242201285713911815),(530,7261909808262209505806627541467208),(531,12027736546106405347334),(532,6653437518339196800118881595760708),(535,262472608284899501994368475142),(537,3910984493443821412391),(538,2576128493481046586877226703560745),(539,999917878962151559),(540,109961632350261),(541,549468294953148457),(542,1035941177416278150),(543,982952804159383618696505606185),(544,1035945575865442438),(556,1441256895997812796),(557,75264192524137296929931288),(558,767554863178799545422083964932),(559,104465886683271),(565,869298094457749657),(566,77380439947316950245572761),(567,869294245227544733),(568,15053020595190753755202),(570,923326993851793540),(572,15089914069593136472110),(573,932334193106534532),(575,4685896380920317272089),(576,986377388634980484),(577,124826276812127629019258942),(578,80273342496875),(581,633902376256414133104627957894),(582,16644276249),(583,1013431426018943109),(585,4239531220614387014548681422602373),(586,9445746397715736666272),(587,1153052362061488304),(589,3579091736498079531030),(592,123709488177345),(597,886464203882927368394676707396),(600,628940642424331268322118254734),(602,1035942826683719814),(604,77379554481080115515359377),(605,15089914069593136513070),(606,169881325158473),(607,1391669466240720932),(608,51177427909326672617222310703468265476),(609,1013428127551529110),(610,8781663611061588770958),(618,831925025839625061987854589985),(619,262472305868950137102397882384),(620,9445746393866841956512),(621,936832844864520327),(624,8191286718314249896081),(626,9150598490336890831049),(636,127008023109782),(648,123155772080181),(649,105563317338165),(650,8301953676907440742550),(651,257522057127301517024277331985),(652,118757524643976),(653,1121506820416020625),(658,123709488177287),(676,571992890495377449),(677,136904230862944),(679,15827855906080488570906),(680,89464237222577361335427080),(685,9445881507353825190033),(686,15034196124),(687,7564070381717485133959),(689,9408852909568585605265),(698,262472306053458114634320543810),(699,981897982156013608),(700,122060220711095),(722,71334740861516989099909253),(726,7637857366808617689224),(730,68010268698597898839072796),(736,9445849982156702154912),(738,10939588632),(740,571992890965196832),(744,7221260807318735326679160785797124),(748,123709554892936),(758,93393320049403090404974596),(761,108202919607636518030991401),(763,140204444491991),(765,7181353014),(766,8302025743298780012704),(772,124830114018639879542071318),(782,1121520017173192864),(793,4685909891719199424567),(798,9150634525732254580777),(799,549494685379928124),(805,255046176679795871702692831273),(809,1639370194458083372),(814,130307430383788),(818,1648378493358686254),(819,1648386740299874350),(825,1148545463832142025),(827,1144045712428294318),(831,1148546011037573282),(833,8560329699926681919665),(836,186922480279625),(840,127008962699471),(851,1927607717301207090),(855,572010484828962838),(862,534855082711522775972787028022),(866,210015244501039),(868,10470228021),(875,127008962633926),(887,17114603713),(893,169328750534692),(894,8191210140627708854419),(895,1769950938648330244),(897,8523368657784785150088),(898,12752183449),(899,1751958533056086060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(904,27984953404),(905,3449113),(907,3547445),(908,1540300898059345990),(909,51177306242105847302383458256748167174),(912,3318031),(913,3547409),(914,972895727750684819),(916,3186967),(917,7010469897823791005838),(918,4685968444562810036279),(920,136354073288905),(923,945824577910268267328631742508),(925,3514649),(926,3547417),(927,463926293265309769),(928,58491711151697928865188267602573787161),(930,3350811),(931,519972560299795235629690440237428496515116),(934,3318049),(940,77378373691277921869865113),(941,3800421137435417001991),(942,2150158273491089243907087965470759),(943,89767428043307229095829545),(945,3449129),(946,3481897),(948,3547433),(949,1769972931565568044),(951,1783483730447679532),(953,1819512527466643500),(954,1842030525603495980),(955,1176501089039917271056484411686916),(956,11437553318590417379350),(958,572010485298741280),(960,127558852403366),(962,257522055762161382530610438152),(963,3579091736498885148704),(969,25502113852),(971,77378373722796522057474193),(972,3547447),(973,59485508650031222213458178638443257922),(974,14942340130748496445506),(976,36876074875914471537483817),(977,22817759300),(978,224307217989731),(982,572010484828962848),(984,3547457),(985,3252551),(986,486442091439161376),(989,3252585),(994,3481929),(995,8302034753246813757597),(997,14905446628856175190060),(998,756685010740740136),(999,14610298737421724516418),(1000,1878068121400131634),(1001,824253300950188182),(1002,13134550210374361489413),(1003,1589840494832894014),(1005,77380439947316950446899353),(1008,31435650338658765123092488),(1010,32644834507270966544343081),(1016,99135754595081671299113028),(1018,15237582613718174720022),(1020,11843278096073809510408),(1021,112163609419911),(1022,1026900988382969956),(1023,900800198816596040),(1024,136899399024664),(1028,3514721),(1029,864771401797632064),(1031,1143994578694602878),(1032,963850593599782998),(1035,1878060425221546052),(1036,3449189),(1037,3481957),(1040,257522661737848330074049527816),(1046,1035908187637710950),(1047,32038969451239472898449414),(1055,684627416702812184),(1058,1860053722890649650),(1059,1008886589873487968),(1061,65289410715099351181631552),(1062,126034354072493372836585513),(1063,1040455222470844551),(1064,136354073264332),(1065,1116993323170717828),(1066,1396149973305188390),(1068,14093884496543895789647),(1074,15237582613718174720038),(1078,12953510041),(1088,7563957791726800871560),(1089,140754200109209),(1094,981897982155816976),(1098,8301940153461960220805),(1105,484579372508127609298420768501293839138852),(1112,68010268698602297355378833),(1115,68010268680581851062206621),(1120,1441187619047645216),(1126,186923755462729),(1129,140200686092433),(1131,1013422626637562001),(1133,8486475169636828758163),(1135,1148545463630962895),(1137,1013431975439507609),(1138,2150170653798176453410861072367660),(1139,7748692595648605558154338106941508),(1141,549492485215731741),(1145,31133566403654604560826376),(1146,218257487732742),(1149,136903694753961),(1150,1117003217700716560),(1152,136904298537113),(1165,12618144960200965808201),(1171,1144039663100477509),(1178,32947139744644019507281964),(1182,9445881511201511907504),(1190,2150098845719447346883892655210500),(1193,71637415128356456089854150),(1194,4685909891718998056985),(1201,1720444884026400827),(1204,13134545706772720951337),(1209,77380661164105355031191705),(1210,9408654724793481052317),(1212,9408654726442077364369),(1213,3911083585281550499844),(1214,11806353092076257116189),(1218,136349240836228),(1219,886396201694690895436865437737),(1220,15385431333716494164036),(1232,76775349870719781553152165),(1233,8302034753246343667857),(1239,2150098843603716459575852614696964),(1244,25502253147),(1252,67103315912816914985099409),(1254,314473646274736963223181254703),(1256,12618036868861838114889),(1257,12618036870511105556559),(1258,99517413433477),(1259,103366241099909),(1260,210015244501054),(1261,188022797295638),(1262,779213455983091866),(1263,27985223757),(1264,1072087508490764745174707077128),(1266,77077323026176458423279776),(1267,3416421),(1269,1148536666665377990),(1270,3383639),(1272,3383607),(1274,3416445),(1275,62870636653085369849487496),(1276,549498534677430352),(1278,4501460470880117825568),(1279,11437445226701668032534),(1280,421967749342159461738282148311800177803268),(1281,154487692648470),(1282,1585336894332985417),(1283,13023973324872827199510),(1286,14905541226988472623148),(1288,3383679),(1290,846764701413171340),(1292,2150190453584585897409895756611588),(1293,999887088273317903),(1294,106115691282594),(1295,28723593324),(1296,13208364209916567396422),(1298,119307280056392),(1299,119303454654488),(1300,123705863897141),(1301,815247201072857245),(1303,9408695258289840373905),(1304,311992929939422362203222278210),(1305,9408708756992618053774),(1306,3579091736498884837398),(1307,3137889),(1310,2941239),(1311,136902620250184),(1312,229256362385485),(1313,140200014823574),(1315,1878058225996734500),(1316,17114259606),(1317,3416405),(1319,7674552683927042113669),(1322,972863841443651719),(1324,1932097572764778528),(1325,1040450275608436886),(1326,3449173),(1327,15101255833),(1328,89462466222551896017911816),(1329,14093884496543291547703),(1330,3137857),(1331,14056914437307206746182),(1333,554002134774620233),(1335,8191061518541202309262),(1336,1860020734655873062),(1337,262470492037476332793191841836),(1339,136902620020788),(1341,7933005284632488460420),(1342,454899299512557600),(1343,12282150975),(1344,1153061705292841113),(1345,1121514518205350023),(1346,140203706245310),(1348,140202229817497),(1351,16711950537),(1352,3416373),(1353,119307279974472),(1354,1148541614534762649),(1355,1148518521837502626),(1356,1724914395571945504),(1357,3514709),(1358,26297162171439285639913479),(1359,7895931627206777421888),(1360,1044941227764777096),(1361,616538270300857254400301277225),(1362,123709488152729),(1363,3383655),(1364,1540278906014343187),(1365,1720444883154198590),(1366,255046176163273525740431646761),(1368,9445881507353825247385),(1369,14647012062339038109700),(1371,13208332683068834390054),(1373,9408839379524223475862),(1374,1153027620230996128),(1375,591805464962424588981524570308),(1380,549472143445213220),(1381,7933005263191407771793),(1384,1035927981732978822),(1385,11437553318590417354790),(1386,1855518784765788192),(1387,140754602934447),(1388,571992890495377446),(1389,257511175503540295367743766536),(1390,8560262140434176311432),(1391,1153058409375604951),(1392,3121495),(1393,311994441502525245713119985710),(1394,274854729019115366590001463342),(1395,3449175),(1396,38387896201704659854303287),(1397,1724930340168548422),(1398,3449161),(1399,31435650401713008532815880),(1401,3137847),(1402,38387896201690914952200230),(1403,8302034753247350751377),(1405,15237402456538739040278),(1406,25703694396),(1407,549492487162036284),(1408,549492486222348320),(1409,1387141674270367780),(1410,122408425186410819356295234),(1411,102762605728309663215173636),(1412,633902378285713624794976723096),(1413,11806488200064608370720),(1414,1396149973036736550),(1415,963883583378350223),(1416,4686022487209387999264),(1417,119688342092277903713206338),(1418,102762605728309663215329286),(1419,210562987049040),(1420,3514711),(1421,3210048754887929675801),(1422,89464348029142593159110694),(1423,572010484829044801),(1425,25502408764),(1427,107598124516805045628854313),(1428,76775349870719781284741294),(1429,9445602261083559821469),(1430,3579091724402914983968),(1433,188022797295686),(1434,463926292795433001),(1436,549492487161872416),(1438,486444290596741180),(1439,9445804950009255952588),(1440,905311496300576903),(1441,9445881507354093748381),(1442,3514697),(1444,257515709381291302889053274120),(1445,120411020517526),(1446,1153027619291414685),(1447,186923755389001),(1448,851250155071660064),(1450,13208422760010325221414),(1451,1153027620231151773),(1452,1787965337157812228),(1453,139654687866980),(1454,136903559774294),(1457,12953510038),(1458,99135754568056224505733137),(1459,136900472766504),(1460,11474338740137988890665),(1463,136904834859108),(1464,66498004439271410742042764),(1465,1153027619626958993),(1466,2398355975300804952081),(1467,17114341471),(1468,98967321116697),(1469,7674714813513627435144),(1470,15385071003414905258044),(1471,172881056756032506483387056553678235385860),(1472,348491517900018685580860841230456612692120),(1476,1026944424730042468),(1477,2109586025132282222282367259844616),(1478,1860056471401119795),(1479,257506036793998641153001570312),(1480,31133049917338539434254358),(1481,1076486767530926248),(1483,22818627666),(1485,10330424401798990340103),(1488,571992890830938144),(1490,89464237222577360865640456),(1491,62870636653085369849487502),(1492,1878056573977665577),(1495,9371909852130196578344),(1496,10537320595),(1497,140203706269883),(1498,3578997148810605830161),(1499,3579028674008131698720),(1500,118759538032793),(1502,314470321470415540720478142508),(1503,100066027552821),(1504,13245230645675735433224),(1505,257522660298858166140035997704),(1508,140204444410009),(1509,139648446742581),(1510,117658213859381),(1512,1540282755445891091),(1513,11806353092076122742801),(1514,549492487161913373),(1515,7121289985950399873177),(1517,1022569908321486752808014635049),(1518,1153061705292939440),(1520,936844940499099784),(1523,196271013724220),(1525,1013430327178879174),(1527,17114603703),(1529,1013416031178473632),(1530,257522661627167870578587910151),(1531,77379554359460933263442077),(1532,13356163207),(1534,1585320400316006417),(1535,124825428261900238379884582),(1537,8486475169635688054937),(1539,1720444883154165807),(1540,1535794549719973938),(1541,10330505479785952755729),(1542,136904768757976),(1544,36876074875930963876356137),(1545,15938450802129557405769),(1546,9445746394413442785361),(1547,1153027620096721056),(1549,9445746394417134698656),(1550,36876074875930962869690397),(1551,140202162446502),(1552,9445746394417134690464),(1554,77379554476576516559077533),(1555,972888031169290373),(1556,70126110225837436143992964),(1557,12282282007),(1558,1148544913472233662),(1560,14647106643980540108804),(1561,96718751479049957876768785),(1563,1010197459362780702218998349890),(1564,13208765030283403345958),(1565,127007486189734),(1566,104466222637213),(1567,7969930299079226622021),(1568,140200686051494),(1569,103366240837765),(1571,140754603008222),(1572,127558851878951),(1575,67102135271651103778979985),(1579,12282355862),(1581,9187455922190305001496),(1582,569519520206528565907847037062),(1583,1148518521837469846),(1584,8301827554674377588872),(1585,99516742344728),(1586,140200686051478),(1587,8781650092566125265041),(1590,9445746381770133438626),(1591,210015244632126),(1592,93701196901639459355156502),(1593,17114259609),(1595,9445881505701738938530),(1596,14429692051),(1597,25994340335148078815395844),(1599,1004420928095387712),(1600,17114521783),(1601,106115355779234),(1602,572010485097414688),(1604,1396163717401862163),(1605,1396149973036507155),(1606,136353871831094),(1607,1585336894333083680),(1609,108202698242201285109932073),(1610,136354408882380),(1612,1121489227089125521),(1614,12618036865013211799574),(1615,11437373169107428777991),(1616,1396163716931960851),(1617,1148524020469465248),(1618,869298094457880736),(1619,3137817),(1620,32945590051500394952376348),(1621,2576128494085509591272778587709472),(1622,140203236532443),(1623,1117003218775326857),(1625,25501859899),(1626,122060220317767),(1627,136353871487108),(1628,1720444884831576111),(1630,1824005682270248983),(1631,1148524020469465245),(1633,14094708658021262041135),(1634,32038895664264827462058000),(1635,1878100557395959876),(1636,486424497105379345),(1637,3948071661664790290473),(1639,103669226418631032005124134),(1640,1396146124343336982),(1643,8043748802220925706402),(1644,1711543784623677472),(1645,229255154540621),(1646,25501900859),(1647,9408902454111484059824),(1648,57430728403952156759744585),(1649,8301823051074750234764),(1651,38552277396537348002912304428684984452),(1652,1153061707238965410),(1653,886471457437845056170932953120),(1655,38385793119740276307787798),(1657,118210252169382),(1660,1441187617638162449),(1662,140203236450505),(1663,8560194582591139094664),(1665,1333122667058085893),(1666,1441221704109482016),(1669,1008890439305035872),(1671,140203236507838),(1672,8560262140434175893637),(1673,986391683225854092),(1674,11806353092076256960529),(1675,70126110225834137407783044),(1676,14610186140833836236816),(1678,869294795519344656),(1679,4828673498901657855899708563868053727231492100),(1680,1144020420103487504),(1681,140754602934479),(1682,1144037465621446861),(1683,127008023109777),(1685,269902968788186869195566759980),(1686,4095636594410358423596),(1687,26296571794562482897608708),(1688,14905446628855839596585),(1689,127558852468911),(1691,70126110225837986101665990),(1692,74961075566961964667256977),(1693,1153061708984205414),(1695,257511174986999934456344789009),(1696,7969916788280344584325),(1697,8191327264457543311495),(1699,4686022494356415168544),(1700,210015244632158),(1701,77380661366798127675490449),(1702,572016532814282784),(1704,936844940499099788),(1706,6493974569610130817159),(1707,871608923411475773052359835680),(1708,87971199066247),(1709,196269604225097),(1710,1585320400047841297),(1711,886461786031288140784654999584),(1712,13134550210374361784393),(1715,869295344940531874),(1717,118759538008217),(1718,11437445232199360462895),(1720,7424248330481941724289857468612654),(1721,17614360247762339142214889415664353284),(1722,2695489),(1723,7674638256168252850309),(1724,1441187617906565137),(1725,1008906931979452512),(1728,140203236335814),(1729,1711434935858372661),(1731,71946615422698075208001273360090923033),(1733,68010157747887788702957702),(1734,2150175604651270268315717607825425),(1736,756688860172288040),(1737,972895729294246041),(1739,1148544911525945506),(1740,69521204589664901858009238),(1741,1121520014555553942),(1742,999917878961954969),(1744,572008833883742237),(1745,436900846471970848),(1746,972865490711093381),(1747,140204444549336),(1748,123622995561076170835623961),(1749,9445746397714998100125),(1752,972865490710495248),(1753,3579091736497408442390),(1754,118761685516441),(1755,140200685994137),(1757,12282355865),(1758,1148554257374871568),(1759,4685936918815998287937),(1761,720660063086321797),(1762,1153061706232332450),(1766,13208337187768711503919),(1767,1117016417478754461),(1769,1153027620231151791),(1770,1148554809076883646),(1771,1035925232349929606),(1772,15200585535083281694728),(1773,9445795942809799827632),(1775,436899197472735254),(1776,15638257736),(1777,9445746397715669524640),(1778,140202833838225),(1779,12617964804669589348377),(1780,968384431541919879),(1781,74961518311344329976971421),(1782,136903896260761),(1783,209465488793694),(1784,140204444418249),(1785,571992890495336477),(1786,222655534014470),(1788,1711498158716493877),(1789,8781650092015966797969),(1791,8302034751047790600349),(1792,123709555138713),(1793,3800484176835083935785),(1794,571992890495205405),(1795,972885831676248197),(1796,208915397091373),(1797,3800421132487614603289),(1798,1153061707239112879),(1799,9445746397716005183689),(1800,122060287959187),(1801,125906699329705),(1803,1153061707440578750),(1804,118210252169369),(1805,118207836004499),(1806,1585320400517603353),(1807,31435650307130816536387592),(1808,118760209064086),(1809,38387195256942960648298537),(1810,1720444882952658999),(1811,70126220946839223790018693),(1813,140754602811582),(1814,572017632325910560),(1815,224854557499398),(1816,11400556267445663899684),(1817,118761685901462),(1818,1121520015226642582),(1819,972888030699503761),(1820,9445795942808457445521),(1821,4501446954581060010003),(1822,92919001432209),(1823,8191210155471317213326),(1824,63473212966837899587181743815665393708),(1825,140204444598494),(1828,127008492937351),(1829,11437553318590417354774),(1830,968378385771577497),(1831,67102135271651103980306574),(1832,17114456257),(1833,9445881507353825247377),(1834,824242854582845526),(1835,402911604467305548626650698080924291088388),(1836,77379554490088964775714969),(1837,125907840344228),(1839,2576128491667288936085707345477676),(1840,12986944728737727643665),(1843,14362001460),(1845,69823398966405338145874054),(1847,6936754982421794078865),(1848,74961665921310322167300241),(1849,252559716987521837668862312452),(1850,229251731570733),(1853,125732122554547016065908743),(1854,2251607453362558651177463149805572),(1855,13134550210374361751588),(1856,262463237744553761983627837444),(1857,100616656593031),(1858,4686022490505305563183),(1859,11474446838077608960055),(1860,15237506058024618049574),(1864,1873533183275270192),(1865,8412679160296561352741),(1866,32039854985043497655377926),(1867,1013430327178879111),(1868,140204444418217),(1870,255044968012293734397450125334),(1872,262470492037476332790507159556),(1873,1000352269719158943043713048608),(1874,99135754568063921825587268),(1875,999917878961954963),(1876,77379554481079565759815833),(1877,1067474069577007261),(1879,119687567288493311217205314),(1880,1860040527677186103),(1881,224854557270022),(1885,8265114210512589815862),(1886,140203236565158),(1888,1315079681447624741),(1890,118209782268057),(1891,572010484829069367),(1893,38387195256937462955900969),(1894,118208238657672),(1900,27985436732),(1901,21542985788),(1902,1148554809076883639),(1903,571992890495377456),(1906,186923755389005),(1908,13134545706773056495657),(1910,103064763508823717417771046),(1911,999917878962077849),(1912,29690370908166),(1913,1153045212618424485),(1914,14094852773211485651023),(1915,32039855025574245369946130),(1916,140203236532407),(1917,1711434935388610605),(1918,99135754491495030840369177),(1919,9408843893572164190248),(1921,14093884496544365289527),(1923,11806208974138462560295),(1924,10330568516987066195975),(1925,77380439947315850935247001),(1926,14905446623357811671084),(1927,140200686051463),(1929,106115154411670),(1930,1333122667527872517),(1932,15827878425728094232601),(1933,77380624270589712572579864),(1936,12752183459),(1937,10921269704093625294886),(1938,1639370194458026028),(1939,14021164861263834480684),(1940,99135754523020228232028167),(1941,807160482324201356930176049158),(1942,4685864851325416120375),(1943,16644243509),(1944,869283249036984348),(1945,115464222261428487545389103),(1946,127006345191559),(1947,100616857993369),(1948,981897982156128310),(1949,1035947774888738918),(1950,9150557926050648621188),(1951,17114259622),(1952,187473980825653),(1953,574473699433001609407595872390),(1954,1950115816477630469),(1955,229254953058377),(1956,1387137825644060713),(1957,9150274191577006022788),(1958,1148538315932745878),(1959,123708548505753),(1960,29319919505398866802827289),(1962,8191340761509577040022),(1963,125358017388685),(1964,89766579484054497595400233),(1966,208914457567285),(1967,1711537187218432036),(1968,7969714099905612619909),(1969,756690503667785768),(1970,16644276277),(1971,12617964804669790674951),(1973,125354526933045),(1974,549494685379960905),(1975,88520954478620),(1976,88520953921552),(1977,2150175606767665220397663359598620),(1978,756693258352263196),(1980,2109625644049759195789689912344598),(1983,10330320810210796642311),(1985,105015642783906),(1986,126454307012661),(1987,1153061707239252167),(1989,125354795368501),(1990,1783520567308533806),(1992,968384431541919894),(1995,1000352270494106844473351045152),(1997,999920074092650643),(1998,1148522919614660648),(1999,229254953058381),(2000,689133215487361077),(2002,1013416031312691357),(2003,549700692219197857197966205078),(2006,32038969451243321323520006),(2010,1116979029318090884),(2012,74958086658437037039190045),(2015,1335348),(2016,15033172020),(2017,136351724003460),(2018,100616857993366),(2019,89464347903048400192700433),(2020,1387154318989631524),(2021,16644276376),(2024,1121520012810723478),(2025,11437553313092724973609),(2027,7674566190327542120583),(2028,11363649245956488470569),(2029,869287647755051080),(2031,84628386433217748785111057),(2033,108202661339699891323461673),(2034,1000352269719158940293994381341),(2035,140750441693341),(2036,314468205850280745918492221481),(2037,63144820938417884160177541239007264772),(2038,31435871731111196889522201),(2039,11806488200064071442464),(2040,11806208971389616332832),(2041,31133566403654604560670725),(2042,9445746394417134674080),(2043,140203236565127),(2045,119860794826885),(2046,8781695141207252517064),(2047,628943061603883831368224251945),(2049,9371765736939972976680),(2050,1720444882952609847),(2051,9408825870374407446678),(2052,16710983780),(2054,4401753353801517744990785513848969),(2056,8486502191785355886792),(2058,13134568226422474448969),(2060,8486484173537817460935),(2064,2576128491667288936085707815362606),(2068,9187347844051626074265),(2069,140204444295321),(2070,65803722637912206327439342975991750722),(2071,229252201357348),(2072,1121502422705127584),(2073,1585320400316342304),(2074,257511175503508768520681955336),(2075,140754602909886),(2076,1013430327178879126),(2084,10268844167),(2085,186923755315251),(2088,89464347867006408832720904),(2091,13135613061535889989705),(2092,2150175607069896720337866682720260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac012834116cd 0xfd416a800501da 0x672002c181006a 0x39ba01ac0af0776) (w 0x55c01a897506f2 0x5d404c89748083 0x3cc7f540d3806a 0x1fcc3d388570f32)) (q (w 0xe440858de715f6 0x3cc22e40ed89f6 0x7f62cc86da8303 0x2312148cf631211) (w 0x12e216ac95906d6 0x13b4458434183ae 0xeee1f98e5e86c7 0x3a021fac4b30ae9))) (q (q (w 0x3fbc6458b9b01e6 0x1ec43cc873d1a0a 0x11861c88327031e 0x168a24ec6b711d5) (w 0xb7c3b744b78fae 0xf9407a80048973 0x1adc7438778800b 0x1c5c260833289db)) (q (w 0xfa2260c30f0f32 0x344a1f4c1bf0de6 0x3e1c808454d837e 0x376a28ec5830a3a) (w 0x19dc16482810cba 0xb262788d37167e 0x16cc2dd81d30ac1 0x3722aac47d08e6)))) (q (q (q (w 0x15fc72c40dd8716 0x15ee26f85768aeb 0x74c2c58ab108da 0x24222bfc5390aea) (w 0x1f6a2c0c8d507d2 0x2ba42b2846d0af6 0x15fc48f86b70b02 0x245c20c85390aea)) (q (w 0x9b2236c1d3000a 0x1aa448a8d9b0202 0x1448b846d120e 0x15641a0446d8de2) (w 0x6f408f8dc28683 0x15ee2098c3e8aeb 0x922bfc2ad1aed 0x23541f4458186fa))) (q (q (w 0x164e07d83e48b0f 0x15da2c3c5871172 0x3084808459b9842 0x11022d8c0050b0a) (w 0xe7c61e41938326 0x484710437d86fa 0x16ee2cc8efe873f 0x13822eacc83197d)) (q (w 0x8ac19a45998b32 0x8ac116882e8bbf 0x10ac29882e28bcb 0x3546bb809485c7) (w 0x33402284b48bd3 0x11609b8099174e 0xae22f7c4ef01ad 0x14d448e42b98f26))))) (q (q (q (q (w 0x17d66b6876e8a6b 0x1aac5bc8bc91131 0x17fe2cb8ce88bf3 0x136c3e68acb11b5) (w 0x21e47b084ef0136 0x68c0d681b51172 0x14cc2c38909000a 0x1c1480144db8242)) (q (w 0x226426d85c90712 0x161c484836501ea 0x136e1f285f9123e 0x20424980d11ec1) (w 0x2dc40ab82a10f9a 0x295404d817702fa 0x7bc08082d681a3 0x35040178f61121e))) (q (q (w 0x52a16bc09b0102 0x34424c82d71b22 0x1448b8a550882 0x22e40d184fb08e6) (w 0xc640da8879035a 0x24442c3890906ca 0x290c48340d189b6 0xc7414d871b0eb6)) (q (w 0x27d48178b4f0d96 0x13ec4858a911496 0x2c7c48f836501d6 0x242400289170832) (w 0x30c47ce42d78b0e 0x32742b28eaf0336 0x91c16b87eb13a2 0x1f340ab8175050e)))) (q (q (q (w 0x13ec24389191216 0x6d443c809b0346 0x3f418c81ad1172 0x245c20c8b1f123e) (w 0x242426d8911000a 0x68c6c88d590b0e 0x161c48481b510f2 0xa1e068813918b6)) (q (w 0x6d443c81a31b85 0x2d9a16bc5871212 0xa1c16b810104da 0x1448b80d118b6) (w 0xf9409c84db1222 0xc3c3ad88f481a3 0x28d44838eaf050f 0x24644858101023e))) (q (q (w 0x1d6c21742d789f6 0xc7627d830f1ee6 0x3ec7ba82d70295 0x1448b848707ca) (w 0x10be06884db1222 0x241c0188c5d1485 0x3dd418e82d711ea 0x245c48c890b01f6)) (q (w 0xb5e2c38909000a 0x24644858eaf07ca 0x2c7c48f84870aca 0x10643c385871212) (w 0x245c09c842f18b6 0x244427d80d1000a 0x15da068c3d509b6 0x1b9481b442f9c66)))))) (q (q (q (q (q (w 0x37b4090842e8927 0x15da217c53301a2 0xf5226dce2b206e 0x16341a2442f885e) (w 0x1eb448f434588fa 0x17e66d187868b1b 0x2ce2300cd9101c5 0x10646d846038d72)) (q (w 0x247c0c38b1f036a 0x246448581bb0b76 0x3d444c8005122e 0x3ec45c85871212) (w 0x247c6df8c5a8c0f 0x242407a85bb0c0e 0xf9400289170b0e 0x16ee217891101a2))) (q (q (w 0x6cc44c90490f99 0x161c48481b510f2 0x181c2718a4e8c0f 0x167405881711f36) (w 0x21e40d688b90b76 0x24240d98899036a 0xb1c06641718b0e 0x124c48f419d833a)) (q (w 0xa34483834f0072 0x161c48488d51e6e 0x1b8c34090368927 0x1d6c6b687768c0f) (w 0xe241dc83c7120e 0x1b1c5d7869f0c0e 0x201443085a119ba 0x1c4454d87a90f22)))) (q (q (q (w 0x35c1f884c70516 0xa3c15382a1005e 0xde401280eb0926 0x5d41ab819d015e) (w 0x235400b8081012e 0x161c4848005122e 0x13ec45c815b10f2 0x38c3e6419d9222)) (q (w 0x6746c88199015a 0x22640da88790346 0x22e42bb815b0366 0x5c42c38909035a) (w 0x5c62dd842f01a2 0x29540ce86010f99 0x5a47ba815b0176 0x32740109058833b))) (q (q (w 0x292c4f6828b0d12 0x8627d88051006 0x94674838101a5 0x21e475782d70dca) (w 0x24644858d5d2066 0x1e1c0b48f7511aa 0x106458f891f09f6 0x161c4848005122e)) (q (w 0xee408f8f548543 0x247c1508021120e 0x242c20c8b1f0f0e 0x245c2c389091232) (w 0x8627d815b000a 0xa8632784d10f69 0x9448a8365063a 0x21e448386ab0d52))))) (q (q (q (q (w 0x8462d819d1772 0x246448581391eea 0x161c4848005122e 0x15dc1ea81691222) (w 0x6763378e428043 0x67448f8baf1955 0x1448b89191216 0x8448885871212)) (q (w 0x34421785bb02e2 0x6763728e2a8043 0x1aec11889f10be9 0x241c14787a70d3e) (w 0xee41d9897d11d6 0x246437284db0712 0x2424002891711aa 0x24441f2858d0b0e))) (q (q (w 0x5c401082911172 0x862c380d1085e 0x92068c3b9206d 0x81401241718702) (w 0x8c64ea8024840b 0x92148c3750049 0xc9401242d786f6 0xc964eb8024863b)) (q (w 0x921bac6ad0049 0x834012420b8416 0x84e1098024841b 0x86210ac3190429) (w 0xde401242198632 0xdee621802486f3 0x921c0c9890049 0x384c012442f96e6)))) (q (q (q (w 0x136e4bc80248927 0x922c3c9750049 0x28ac012446f88de 0x16ee5f980248b1b) (w 0x9218cc31916e1 0x88401245f598c6 0x54e0a980248443 0x92108c2110049)) (q (w 0x1040124601998e 0x34e06980248083 0x51a012c37d0049 0x14b41a2437d9caa) (w 0x186e4ef8a728c0f 0x1adc36983f513b1 0x187e47685ba87eb 0x18961ef8f23028d))) (q (q (w 0x1bd41f28b2b1799 0xefc4768a9f134a 0x14a41ee46279336 0x309427285bc87bb) (w 0x136626c85291b9e 0x12ea011c0230581 0x165c77744bb86ba 0x34c01a837889cb)) (q (w 0x31450d83cc806b 0x15f42ab8562818b 0x158e34e8bd481a7 0x324a2dec1c11b55) (w 0xcbe553832f0d46 0x17a2322c613148d 0x89456c45e989ee 0x2aac37d88a28c93))))))) (q (q (q (q (q (q (w 0xe2438b8819078e 0x218c42e8f3310b2 0x1b1c3d488690e0a 0x16fc3078ba9114e) (w 0x1aa44ce8e9301ea 0x250c35b836512da 0x19764d289110c92 0x19744cf80051349)) (q (w 0x19b63768dd28cbb 0x38022ecc5390bb1 0xfdc47946758a72 0x19d44a183e51d26) (w 0x24440288005133e 0x2674044898b010e 0x25a22ecc5d90d52 0x1d9440d825d003a))) (q (q (w 0xd947ec87890bda 0x366a00ec60f044a 0x3a4c00e89431caa 0x1764002899f1222) (w 0xf944d28901133a 0x101c488401d934a 0x144cf861f1202 0x250c37a8a9f133a)) (q (w 0x256422d860b0c4e 0x269409c859d003a 0x101c37789a6880f 0x2694354801d12b2) (w 0x101e35489a4803b 0x269409c818307c9 0xf2e76d83ca88b7 0x80222dc45b12b1)))) (q (q (q (w 0x21046b8420181ba 0x12ac4438e2f1932 0x208c6b68d5d0196 0x1c443c887c1100a) (w 0x267430683f70b7e 0xd9474c86a91526 0x116c4d38e67061e 0x256400e899b12da)) (q (w 0x116e4d28005133e 0x381c17e8b290821 0x3a6408f8dbb1f8a 0x18ec0498e831e86) (w 0x23b44c58a930d52 0x269422d8943000a 0x73c2ba837c8823 0x250c04680fb118a))) (q (q (w 0xfc4103437d88b6 0x20145258711169e 0x1ed46ae869d0c9a 0x134c0da83651602) (w 0x26743188209040f 0x269c5258c5f169e 0x357434e86b7100a 0x23b472a83651602)) (q (w 0x6d44d2845b1286 0xdf444384d312b2 0x116e00e899b0822 0x2674318820f040d) (w 0x1a744028a4b169e 0x6d41b28b011aba 0x25644d2845b09a6 0x266c208837d110e))))) (q (q (q (q (w 0x81e4d283e5003a 0x7443ac82671579 0x1bcc31b8bcd060e 0x269410388ed1cce) (w 0xe241e54207880e 0x221c17381a30676 0xb5410389110386 0x47c0dd81c512b2)) (q (w 0x99c63989a684cf 0x40ac6ae898a84cf 0xb540d18ba1134e 0x6a43d78809134a) (w 0x6ec46282671286 0x24440e1888705ce 0x266c0e28959040e 0x2a6c82541a9803a))) (q (q (w 0x3ba425f881d0642 0x144cf902b1316 0x3a4c4d282071222 0x19744d38365133a) (w 0x76103801d1336 0x99e1b282e50e21 0x764d286a90039 0x267c00e860f16b9)) (q (w 0x81c48889a5000a 0x81e4d283e5003b 0x26940d488ed2061 0x287216ac20712b2) (w 0x26940d4822111da 0x256416a82d711da 0xfa20d4c0fb040e 0x2694103895911da)))) (q (q (q (w 0x16ea0d4c1a9118a 0xac406b41cd839a 0x40dc33c8a84840f 0x86010891c85ab) (w 0x1bac70b42e59226 0xde01b870c86fb 0x5f21e5c6a91239 0x14b46ce4407812e)) (q (w 0x1d409281468823 0x607a800088b7 0x14ac5f58e970879 0xfcc266844e8957) (w 0x24d425989628aeb 0x11f425544b39a56 0x126405444ab800a 0xae2054c55d081a))) (q (q (w 0x40ba15cc4a906ca 0xd947ae87110b9e 0x199c212449993ea 0x2472212c7b91076) (w 0x244c2c281c10c3a 0x335c4f544a98042 0x7042de859a8abb 0x12a425586f10b0a)) (q (w 0x247401089130a56 0x18d446f82c88043 0x12a62bb80050de2 0x155c164857d0b65) (w 0x12a2164c4f108ee 0x18d416480c10796 0x141e5853509e2 0xf52164c91d0de2)))))) (q (q (q (q (q (w 0x244448e890f08da 0x8617282c90042 0x8445c85931239 0x21440028f3a8043) (w 0x184c1cd80208593 0x1dc4c242e58c16 0x40d21cdc0210106 0x183480a43cb80d2)) (q (w 0x113c00c803687ab 0x4a419f401988ae 0xcfe7178830806f 0x16a2054c0a902f9) (w 0xd9476c446d8356 0x133c05e845088ef 0x1d2c3e783a30372 0x298c61885710a12))) (q (q (w 0xf241e387791ece 0x1e443e087eb10d2 0x3f407584770f52 0x1adc07d84fb06ca) (w 0x1caa0dccf2d1d8e 0xe660dd8399008e 0x2a5201ec03d08a5 0x70c27044778a6e)) (q (w 0x9de13b80208953 0x6a41cf85331361 0x133c296839e899f 0xf944c244cf8352) (w 0x14d6183802089c3 0xf82106c20d0041 0x23e22bbc6f705ea 0xb5c10845938b8a)))) (q (q (q (w 0x166e0e28ecc8423 0xc721cec39d0675 0x29ec68b42138426 0x3f6c55083750416) (w 0xe1c29880930c72 0x17d423743878886 0x81418e446f8272 0x11b22d9c8ff17ae)) (q (w 0x201471e888f09a6 0xfdc2d983570e22 0x233c1ba89bb0242 0xe1c1f2899708de) (w 0xc1e26781a9060e 0x26121c3ca3d1925 0x11b62988de90e4a 0x2c02237c3751375))) (q (q (w 0x20444781ab09a6 0x14c41cf45b38b36 0x16ee0938c56873f 0x233c1cf85b3132d) (w 0xe7e35b83570b02 0x6a41cf837b0b35 0x4944c2439f899e 0xfdc28b45b38236)) (q (w 0x71423645178c26 0xc740f78517132e 0x6a44e7839f0042 0x223c267830708de) (w 0x184c1fb8b648b8b 0x2bb40e2846d132e 0xd5c35b86c710ba 0xe7c010888f0b8a))))) (q (q (q (q (w 0xc1c23781a9139e 0x159480245c5899e 0x30746b0819f14e6 0x206450e80af11ce) (w 0x1f0443486a109fa 0x1c4431f894f10ba 0xe7415a86b70d8e 0x160416b82c1119e)) (q (w 0x271c09c818906ae 0xfdc30981db11fe 0xe761858bd6856b 0x32d422980510b35) (w 0x76c23689970b66 0x1f044ec85650352 0xe7414182ff0712 0xad41c0886911fe))) (q (q (w 0xfdc01086130b66 0x17140ed846d132e 0x273c237839f099e 0xad61f281a9060e) (w 0x291c30682e51385 0x23fc0e2826085ff 0x2ed215ac2b507ca 0x6ec44788cf06d6)) (q (w 0x2a240d443078386 0x26ec0f782fe8703 0x214217fc493063a 0x1a4062439f89c6) (w 0xbfc010830705ce 0x203440287b10e46 0x223c0da84d31aba 0x165c09289652092)))) (q (q (q (w 0xe04549852d1362 0x161a062c2b50352 0xbfe5f084db13ee 0x12bc1618d731a59) (w 0x1e1c3d6829d0686 0x13ec6a68b111a8e 0x54a14ec56d0d6e 0x265c1ce8e71002a)) (q (w 0x2bfc31f842f098e 0xa740d5816d111e 0x260c47f89c7038a 0x1adc27d85070b3a) (w 0x273c07480f90ada 0x3494191819e802b 0xad428380230afe 0xb0405782910b02))) (q (q (w 0x2d42011c1c511fe 0x160415a88cf0356 0x131c57f4153939e 0x1adc0a9888f0046) (w 0x23fc1ab82d7143a 0x273c15a856d0b3a 0x8441918e708047 0x7142ce830b17ae)) (q (w 0x8c47f82b50a0e 0x52c03e853c82a7 0x7141918985028e 0x2d0203ec2b50a0e) (w 0x94641416d823a 0x2f5c4dd8015119e 0xc740f582110426 0xa7200ac9b1056a)))))))) (q (q (q (q (q (q (q (w 0x2ec446781ab01f2 0x5403e832301b2 0x273c4d88153111e 0xad409c8189138e) (w 0xc740f58260802b 0x40c400a4025838a 0x714012831d03d6 0x5618e81eb039a)) (q (w 0x961f288ff0399 0x1f616082f51501 0x1f206cc01511fe 0x4e406c80050b26) (w 0x8c4d8407d802a 0x164c50e82208047 0xb5c09c8023000a 0x71403e8025002a))) (q (q (w 0x94376802280fb 0x1f4379801500fa 0x8e03d8020802b 0x8203dc0fb0029) (w 0x3244a4407d8c6e 0x843548b2b136a 0x1ec46581d1045e 0x1ba409c8593002a)) (q (w 0x32607b8005137e 0x2e4206cc6e91579 0x184411286250202 0x1fcc3b480d90042) (w 0x7146ea856513a2 0x32437484fb075a 0x36600a830f01ee 0x54e1878b910041)))) (q (q (q (w 0x164c4a390291191 0x22f20e6c139000a 0x842b2822f1dba 0x164c0e68b350e7e) (w 0x1aa43748139000a 0x32400a80d901f6 0x240401040c981ee 0x7361f488c681b3)) (q (w 0xfa20f5c86d1179 0x7ac09c80050b26 0x142c98fe683d7 0x1ec0f542118272) (w 0x3b1c1f48bca80f7 0x4e4002859301ee 0x32600a807b0192 0x14420f5c2251691))) (q (q (w 0x142c9890107d2 0x84e06480150272 0x4e400285930399 0x32600a80fb0192) (w 0x540a981011c69 0x32437a821082a7 0x140a988ca839b 0x1ec10980c901f6)) (q (w 0x1ee07b81cd002a 0x26f4064c1f70a2d 0x5447d86a90042 0x3dc03d81a90a66) (w 0x1ec1fd81a882a7 0x3ec43a415382a6 0x1bcc35a867f12e6 0x164c00a81531122))))) (q (q (q (q (w 0x6a42998139000a 0xe24701415380f6 0x22f446588c9039b 0x84091897307be) (w 0x164c00a88fb0616 0x1ba40ed8139000a 0x1ec0d485330d52 0x840e689bc8247)) (q (w 0x23ec35483df1e36 0x48c4e28d210de6 0x14cc00280150272 0x76c05d807b0352) (w 0x5407d81530177 0x5407d80ba8247 0x1bd437489b28177 0x19fc4b9851082a7))) (q (q (w 0x5409c85930a3a 0x1435a80f70886 0x6a4299812302a6 0x1a4479412380f6) (w 0x249c448895103ee 0x300c09189c5137a 0x1aa447d80bb0042 0x6a42998015000a)) (q (w 0x2ee07b844300f6 0x205407e8aa701c9 0x3aa2072cee90ebe 0x308416481238ab2) (w 0x3944d588cb0956 0x5400280fb1e62 0x8437980bb0886 0x1ec0d4853311f6)))) (q (q (q (w 0x48c45e415381ee 0x12ac61080fb1e72 0x540a9894503be 0x23ec60180f70886) (w 0x6a429986f3000a 0x77c2d8412380f6 0x3dc22181231352 0x6a429986f30d52)) (q (w 0xfa4464412380f6 0x26fc21a415381f6 0x1b1a0e6c02101ca 0xf8440d835710be) (w 0x21f468e8ee903b6 0x7dc28b81cd1292 0x84601812302a6 0xefc37988fb0d52))) (q (q (w 0x5409c80050b26 0x3dc03d81a90a66 0x236a03dc0bb0d6e 0x2ee29980050236) (w 0x3de45e8aad1191 0x82091c6570d29 0x116c4c2415384e6 0x7360908dc318f2)) (q (w 0xf3c1c682e10ee9 0x76e7f784790792 0xde20efc3010565 0x8467908339046a) (w 0x31cc109c3e51165 0x9a42b28ce08443 0x26a40668085131a 0xdd41188b93015e)))))) (q (q (q (q (q (w 0x26ac4788dd7048e 0x35ec04b812f0772 0xee419c81331336 0x3341088324819b) (w 0x231c4448d7b0772 0x6cc0d28a4917de 0x3360d18221035e 0x6cc4d842119df2)) (q (w 0x22cc0668211000a 0x33663980cd000a 0x3ee2108c0430679 0x273c4d28a2509f6) (w 0x14e429688cf0b3a 0x3f12066c0cd1c02 0x2ec410889850462 0x93c08f8fd1081e))) (q (q (w 0x33606683bf0272 0x6b446742119f82 0x39c2110c21107ca 0xf94110888f039a) (w 0x3340d18211036a 0x62c0ba40cd823e 0x22220c5c09706f6 0x22a20e6c8730366)) (q (w 0x84a108c1af036a 0x8860668fc10366 0x8be057809719c5 0x8bc7e18a8f0bd1) (w 0x2bc0978235058a 0x3f0a117c3b50672 0x3efc1bc818b07ca 0x68c0668221045e)))) (q (q (q (w 0x84e06682128317 0x84c0d783e5111d 0x3f5a0c5c18b0427 0x313c22f80a50136) (w 0x23fc056802b1f06 0x8c47da422f89ee 0x23fc117833b1f06 0x8840c5821307ca)) (q (w 0x694459418b8346 0x62c1f281a5919e 0x2f445ac40cd819a 0x5e60ab81788317) (w 0xfb4002841d0b25 0x18e40104213930a 0x8be2ca84368443 0x3d820e6c2110399))) (q (q (w 0x73c6e14211839e 0x1ce0e48072849f 0xa120e4c1bd0abd 0x4a45d842618dd6) (w 0x9ce2ac836284d3 0x1e5a142c3ab0cd9 0x71423541d583aa 0xa7637583a08523)) (q (w 0x24d2159c0070afd 0x198c4e642b58c82 0xb263088bda8587 0x2b92116c22d17e9) (w 0x190469543078c86 0x1060088040864b 0x40321b1c56d1e31 0x183c7f44145828a))))) (q (q (q (q (w 0xe0635b8f3286f7 0x78a01ac1bd0069 0x7b424541e383ea 0x7d617c802083db) (w 0x8217cc2fb0041 0x81401042fb85fa 0xbb61768020840b 0x8217ec6310041)) (q (w 0x18bc010439d8c76 0xeae31180208743 0x821efc6290041 0xbc401043098612) (w 0xbbe177802085e3 0x82046c08d0041 0x24c01040918122 0x21e04380208127))) (q (q (w 0x82041c0830041 0x1fc010407780ee 0x82e105802080ff 0x8211ac2350041) (w 0x8e40104237846e 0x8fe11f80208473 0x8211ec23d0041 0x83c01042098412)) (q (w 0x22e0458020841f 0x82132c2650041 0x9bc010423b8476 0x9d613a802084df) (w 0x922010c2710041 0x9341224249849a 0x91e1268246848b 0x25210ac24d0429)))) (q (q (q (w 0x24467f4095849a 0x88423340918442 0x14ec68b424d8126 0xf86165824484e3) (w 0x1c421f6c05b1299 0x10761fb8a47063e 0x3574446808d0a31 0xd9459188611012)) (q (w 0x1ffc372880f07ca 0x1ec405824d0d6a 0x11d403e847b07de 0x142c984810426) (w 0x261406c88470272 0x9362ba879a8427 0x1f04411856b0ace 0xf94306841d0e7e))) (q (q (w 0x106458f86a90ffa 0x14cc29d88110ffe 0xf8c06c88470426 0x1403d880b105a) (w 0x2a8c3ff4213930a 0x20b4299853b1022 0xfbe1098985000a 0x13ec73d86fb1f59)) (q (w 0x204460887170702 0x16fc43187a910d2 0x2ea435e81f70c1e 0xd9432487fd1646) (w 0x202c24283e30d52 0x203c35b821300f6 0x142c9882d0dca 0x26141f786b50272))))))) (q (q (q (q (q (q (w 0xe41b5863287c7 0x26141f183e4885f 0x213473d8ef087c7 0x7dc1fb84fb04da) (w 0x20b221ac36506f6 0x18d43ff8005166a 0xf8c31587fd0426 0x3f42f64437930a)) (q (w 0x7435e845b9fb2 0x1ff42708365086e 0x84c1f783e30c56 0x1ec2c9882d1016) (w 0x7609c8985000a 0x7600e80f5107d 0x84e0d78d791f2d 0x31821f1c01d09c1))) (q (q (w 0x25c18483ef83ae 0xbec1048020886f 0xf7627883dc88bf 0x27a233c3090bdd) (w 0x6141d9818d02e2 0x484549851e813f 0x22b403d895e830b 0xbec13b418d800a)) (q (w 0xbec178828c88d7 0x2e941f68b1c88db 0xf412e43ed8c26 0xf63e0876100b6) (w 0xc444bd84bd0641 0x114c69884cd094e 0x7dc1fb855108ae 0x3ac07e87090c26)))) (q (q (q (w 0x7dc18883b088af 0x7dc25f43118c26 0x3c1c11943b18c26 0x1ea420b83b11fb2) (w 0x1c2469886ff0eae 0x184c01e831107da 0x1d841b283f703ee 0x6244e380eb01fa)) (q (w 0x3f245a742338272 0x25a440d87e30f12 0x1ef422582330852 0x184c01e84571c5e) (w 0x1f041b283f703ee 0x4e40c489c70ec2 0x206c59383208467 0x14143f387e30e2e))) (q (q (w 0x113c2ba84c912f6 0x1f041b2803d0466 0x184c0fb83f7138e 0x21847af423381fa) (w 0xc463f38a9b0e2e 0xec6049822108d1 0xf8a1f6c23d1881 0x26009800f0012)) (q (w 0x3e11e8c2b0c11 0xf8a009c02307c5 0x38a20bc11d022e 0x8f476240e382ba) (w 0x10a6236869282bb 0x49c2918bf90879 0xf8a21ece33000a 0x324a03fc08b00fe))))) (q (q (q (q (w 0x1c5c5538863022a 0x1f46d341158f06 0x147c09b819e8897 0xe1e1c383d088af) (w 0x2b7210ac9a10429 0xc72201c4030c5a 0x2a64369446f8416 0xb2e165824688eb)) (q (w 0x6567c181950055 0x46419e821b1041 0x1440118087108e 0x144d5860d0832) (w 0x342c043815088f3 0xf9407d8f6f0296 0x9dc568815288f7 0x474685820f0903))) (q (q (w 0x9b44d482fd023e 0x144d581010286 0x11aa17ec47b131a 0x92c011848580fa) (w 0x9ba245c281000a 0x122e245807d05f6 0x122c24284790a95 0xe440dc4479931a)) (q (w 0xd9400f882a8917 0x1aa44d483e5156e 0x251400289ab135a 0x256c478821b1e6e) (w 0x7e23c898d00f6 0x3b7c0a283b31365 0x1f413782d905e2 0x8c046884702ae)))) (q (q (q (w 0x23c407d88c71f42 0xbf423d807b12b6 0x5161f2801f08f2 0x7c0a287d31289) (w 0x7e17e88f108f2 0x38c20a2c33d1289 0x26a419085bf0c1a 0x8141048365061e)) (q (w 0x2cc1f1447983de 0x66c0cf815702b2 0xecc0dc89b28167 0x2ccc2b280b30712) (w 0x231c7b7878313da 0xd9418780fb0642 0x4e44d688f112e2 0x26ac20c807b12b6))) (q (q (w 0x356c73f41b9800a 0x8344d485bf0c1a 0x1ec4ad84790372 0x13ec00289ab131a) (w 0x6e600f81ef05fa 0x99479b8fa10409 0x7c0dc8945028a 0x82a00fc2fd11e2)) (q (w 0x7c04382fd1f42 0x23c42428f36828b 0x6e60a2801f010e 0x5140dc807d0901) (w 0x1400f8003010e 0xb408f8480803f 0x141c0018f431c0e 0x14ec1ce8093000a)))))) (q (q (q (q (q (w 0x339c138402d803e 0x24c00286a90476 0x11a20a2c53b073a 0x514240804f0d1a) (w 0x24c002815304ee 0x51629d839d0d6a 0x9d414f821907c9 0x345c6148441009e)) (q (w 0x14ec1ce8093000a 0x7c01686a9028a 0x35ac4a2401f8a0e 0x231c81589b31c46) (w 0x1aa41f289a901f6 0x1ec4ad80051356 0x2c72016c53b003e 0x2ab41e0882b0ed2))) (q (q (w 0x1844112864b1fc6 0x2cd44c641458832 0x144d5801f005a 0x83c0a9401f8a96) (w 0x7e00f89b0805b 0x14320dcc08d028d 0x1b2a106c50f095a 0x1f2c42a420f8b96)) (q (w 0x355210cc2e11a62 0x198c637426580ee 0x373447242718726 0x2ef43698a211a92) (w 0x174a14fc6b70b7e 0x19445f3865103f6 0x12c12341fb86da 0x14d41808a971e26)))) (q (q (q (w 0x12e1d383d9050a 0xb5c16082351acd 0xa341028276850b 0x1e02021c2370086) (w 0x11b211bc3ab0472 0xb8634786950c7a 0xe8432b82fb0d31 0xbf626f855485f7)) (q (w 0x18f2180c1d91b55 0x137c33786970246 0x10e021826e8247 0x22234c4df0011) (w 0x21c00e44799842 0x4d419e447b8046 0x7c4cd41358476 0x1216102858c8477))) (q (q (w 0x103438883570151 0x156400440a987e2 0x74c24a8008881b 0x1bac296860705fa) (w 0x40dc00444938b06 0x2224ac6eb06fa 0x341f144a78162 0x161a003c011000e)) (q (w 0x13c42fe400d890a 0x401c2cc80088023 0x81423544858386 0x155c2ae800888d7) (w 0x383c29480070ab2 0x542256c5830dd6 0x12f629b809303a6 0x13e0a9804f0901))))) (q (q (q (q (w 0x383424b85910011 0x24f416083850ce2 0x22a21c2c5810dda 0x13ac004423b8476) (w 0x1bac2c18c46892f 0x54408b847a897f 0x26417c80d6899f 0x8e413a42f9837a)) (q (w 0x3cfa11cc3ab05e2 0x15945d942f1847a 0x10462c1841089c3 0x27fa28cc0af048d) (w 0x14640cb42038406 0x16440ad8034832f 0x96c10d8e4c8a33 0xb3c7ae425b83e2))) (q (q (w 0x3c9c38842cf9cea 0x16c1d1451f93ea 0x3af47fb83e08a97 0x99c1b28e9087c3) (w 0x15761af8cb28aab 0x157e193818f1be9 0x10322bfc3651591 0x20400e440d8aae)) (q (w 0xab4056815701ae 0x313c0cd80a309de 0x47c2428abb033e 0x15ac730401d837a) (w 0x164e04d84668b23 0x2202022c0450af1 0x49c0a34599839e 0x220425380d48b63)))) (q (q (q (w 0x129e18480d5837a 0x3542e2c4e30011 0xe6206ac3091102 0x7441eb439982b2) (w 0x174e07a88728b9f 0x2c401585951c9d 0x1c0de813309c6 0x167c0ed847089c7)) (q (w 0x11520edc569099a 0x291a22ac44f0a96 0x32d422a454b83ee 0x49c2b2856903b6) (w 0x16c113825c8ad3 0x2641d980b28b2b 0x3522ecc007012e 0x49c53f45e9837a))) (q (q (w 0x17be1d089ba8bdb 0x1cc447e84a7111d 0xaee15d8d2c894f 0x17d609081bb1b31) (w 0x10a22fec4870011 0x3e0c27386590cee 0xcec00483b5075e 0x4cc2918e331696)) (q (w 0x1c297807d000a 0x412412783e2875f 0x14c40908a5a8853 0x6ec2998d9289cf) (w 0x33ca291cf6b128e 0x91c1f18ea7032a 0x26c68881c91aa2 0x13d427181bd0012))))))))) (q (q (q (q (q (q (q (q (w 0x140998b4b000e 0x1144e441958c6a 0x11600381bd0b1e 0x72629981bb1b69) (w 0x22303c09b0011 0x70413086eb0b7a 0x164e046859284c3 0x1826379807d0d69)) (q (w 0x33e09b84b5019d 0x1860308ab30281 0x3f9a024c0490af1 0xdb43b744b5800e) (w 0x1ec40ed461d86be 0x2c0459c88630992 0x76e1b286b71646 0x15e230fc6a11d11))) (q (q (w 0x1247354579826e 0x40e44284049833e 0x22311c5290986 0x130e29484c32072) (w 0x2872146c0070519 0x1c5a64625800e 0xde600383788c4f 0xdda160c0070581)) (q (w 0x1c60b4377800e 0x18be0038c6c8c53 0x5ba318c00718ed 0x1c641416f800e) (w 0x18e60038d4a8c6f 0x335a31dc0071b2d 0x1c26d4641800e 0xb4600382d089b7)))) (q (q (q (w 0x3e0a321c00717ed 0x1c2c3464b800e 0x19760038fa48b0f 0x3e9a2c6c0070b19) (w 0x1c627466d800e 0x19d600389c88ce3 0xeca0eac00703a9 0x1c16343b3800e)) (q (w 0xab600382ac858f 0x4aa15bc007056d 0x1c14e412b800e 0xea600383a8853b) (w 0xfa22ffc0070bfd 0x1c01a43e9800e 0x175600385d4806b 0xbfa33bc00714f5))) (q (q (w 0x1c6e242ff800e 0x2ce00380b28cf3 0x32025c0070095 0x1c1c2400d800e) (w 0x19ee0038972870b 0x11b233ec0071655 0x1c021446d800e 0xb8600382e08087)) (q (w 0x27a142c0070509 0x1c28c409f800e 0x1e003801c8a33 0x259200ec6f70969) (w 0x76426c467f8942 0x15e62bc819e89b3 0x61628385650309 0x3cba264c4c90fe1))))) (q (q (q (q (w 0x22410a468794be 0x22631684031cb6 0x55c293813714dd 0x18941ed41378242) (w 0x216451b8a04842b 0x134c58b89d887b7 0x23409b888f0aca 0x3cbc7b2859b08f6)) (q (w 0x134c57f4403932e 0x23409b888f0aca 0xf5c1ab859b08f6 0x14d40e884030712) (w 0x265c7978f650d6e 0x166e376867a8807 0x3cbc29a8403139e 0x23d2201c9651eca))) (q (q (w 0x1b1c18f861d0b2a 0x1e443ca89f50eca 0x187c3df462d8c22 0x2c141f98b6502d6) (w 0x134c03486110d9e 0x2bbc79289f88c3f 0x184403484d30c3e 0x3d54428461f8d6e)) (q (w 0x1594059467b992a 0xf5c1ab837f1672 0x223c0db830b049e 0x1c1c3a488330c3e) (w 0xe241ca876b0ee6 0x10ec742862d07a2 0x260c112830f01ca 0x1adc0b48139138e)))) (q (q (q (w 0x484646896503a2 0x3d944b289971386 0x25941b98f2f0806 0x16c409b847a86e7) (w 0x17b450889d90aca 0x60c591894f10ae 0x4e428381bb06ca 0x3cbc4e783731eca)) (q (w 0x35744f0880c86ff 0x184403482e7036a 0x97c02d88f48807 0xf1412d8a190ede) (w 0x15a436a8389071a 0x1da45088aed04e2 0x218c42b885d0f62 0xf6c4a780eb01fa))) (q (q (w 0x1adc0c181db1646 0x141c1bf861106ca 0x3cbc09c89c71306 0x270c4e78373132e) (w 0xdfe0908d9884b7 0x39d481784990401 0xd94406880504d6 0x33a100c0fd061e)) (q (w 0x3542ec8f4d04ca 0x33e2cb8abb08da 0x357410085b1129d 0x4dc23d80cf111e) (w 0x141c0dd81210b2e 0x265c7b28139138e 0x33e797825b06e6 0x93e824824f1309)))))) (q (q (q (q (q (w 0x165c09b8403111e 0x265c4e18f650242 0xdcc0678f2f04b6 0x40bc0f8851e819f) (w 0x384423d8148826f 0x3cbc0dd81210b2e 0x33c4d8425b9eca 0x6ec0908f90819f)) (q (w 0x33c79782659eca 0x14b40e98db4819f 0x33e7b280cf1e5e 0x7440a38c7908f5) (w 0x4847978f6512ca 0x60c4e7426b9e5e 0x253c13581390a0e 0xdce79780cf02ba))) (q (q (w 0xcfa100c2011ab9 0x113c22886150066 0x170c3c887c1066a 0xce1f8840b0152) (w 0xcfe24c87910001 0x176c209821b0065 0xabc15384c71d7a 0xd6417c89bb1e9a)) (q (w 0xe2419f808d01aa 0x223c2c985d9090a 0x8dc236828d0402 0x6ec1b985971576) (w 0x4e44e389830a0e 0x9ac1d585dd1eca 0x5744a789971362 0x26ea019cf2f019e)))) (q (q (q (w 0xdca06ac49904ce 0x3cbc090803304b6 0x96415d8c6e8067 0x1e642b7876510e2) (w 0x10cc0008af50f2a 0x1b0c32685db03de 0x27d405486c70aba 0x635b830f0876)) (q (w 0x21a45868c4918dd 0x177430c80010f22 0x2a6090867a8003 0x121c15a8b0513f1) (w 0xe5c1ca87730152 0x26ec34880010712 0x141c03484d30192 0x265c06789c71306))) (q (q (w 0x3cbc7b281bb1362 0x1adc019830f0876 0x189404c854c8003 0x80642880a90752) (w 0x354412783771429 0x349c10084ef0136 0xdda100c1210376 0x96e30c82911a66)) (q (w 0x26ec12d8001129d 0x3cbc100888f0192 0xcc4d88997019e 0x67b2821f139e) (w 0x141c309854b0465 0x26c44cb80331e5e 0x165c1f086fc8403 0xc9c2a489cf049e))))) (q (q (q (q (w 0x4847b281bb019e 0x1142119c9651e5e 0xfc4263845504ae 0x149c2ed86990826) (w 0x151c0ad865713ba 0x271c64a88510ce2 0x195471c424f85b2 0x1b42127c2d9049e)) (q (w 0xc0c32f86750aca 0x195427786990d1e 0x93c2aa83890152 0x1b3435b8a050df2) (w 0x1a4407581210376 0x99c43488050f82 0x2ed44478233129e 0x3d944d8896506ca))) (q (q (w 0x2a606786191e5e 0x273c2cb83b9000d 0x223c119894f0152 0xd941008bb51376) (w 0x3d94797800112ca 0x1a1c01989b1132e 0x852000cf2f04ca 0x1e31381bf03ea)) (q (w 0x4062019c1330af1 0x71c5528c1b1fea 0x33e2fb89a88153 0x7d641186bb130d) (w 0x257c07783e91195 0x1b22077c005031a 0x144c29a86f30c4e 0x29c13b42018002)))) (q (q (q (w 0x39445a40a784de 0x1b2210acf6b01ea 0x227406485d303aa 0x3ba0eacf6b01ea) (w 0x85602f86a9042a 0x80410a86a903a9 0x75600086f300be 0x3ec44e865d1125)) (q (w 0x22d445488ab01ca 0x17c31580ef01ea 0x3d456f88a881df 0x437981d501de) (w 0x41fd85130402 0x1b3c53340ef8a26 0x2c8c1f383eb1672 0x18440ed86b70b92))) (q (q (w 0xc0c33841d586ca 0x1162c7804503b7 0x11c4682859f0031 0x9c482b829f0e8e) (w 0x208c4348a5d1032 0x13f427f87a90f82 0x7ec20e83db10ba 0xd9435b8b230c7e)) (q (w 0x16fc457818907ee 0x1445688a50c1a 0x22a42958c0c8033 0x3d445a88ab0032) (w 0x1f3a00cc6a900fa 0x4cc27180450bfa 0x13243d186c911ea 0xfdc45688af0312))))))) (q (q (q (q (q (q (w 0x75c23c4045914a 0x12ac37886c90682 0x21cc02288a90a56 0x2d1454d8fc70b2a) (w 0x227440f881d0ed2 0x18440fb8e231dd2 0x22b445288b51156 0x14354801901ea)) (q (w 0x3e3200cc0ef0002 0xcfc47a85ff0716 0x141c1878d6d0196 0x18342df88af0312) (w 0xfdc38888230f22 0x320444e404586ca 0x1b9435488ab008a 0x3d44528005115a))) (q (q (w 0x6600080ef0032 0x2f4c43981950d91 0x141c0c1889d075e 0x1b1c43187b10a5e) (w 0x227c45a86b706ca 0x22a2022c44300be 0x6407a8045151e 0x14bc6f840458002)) (q (w 0x660008019008a 0x11ec022c1210299 0x353205dc0bb0a66 0x121c30f8653036e) (w 0x159463f874d1072 0xe5422b87730eea 0x18b40dd83d10712 0x10ec07d8e85117e)))) (q (q (q (w 0xc3c11280e50d6e 0x258409c81890a66 0x484002895f0176 0x2ee2065c07b12ae) (w 0x2574064887f0386 0x14cc065893b0d52 0x259c05d807b12ae 0x3dc46cc40cb80f6)) (q (w 0x7540d18d9881cb 0x15242fd89411292 0x3ec07240ef8a0e 0x3bc4e289990806) (w 0x32c05d8533000a 0x1a942bf40e58242 0xd9435b81f70c7e 0x3e2a077c991136a))) (q (q (w 0x52a0c1cee90a46 0x2f4c0c188850386 0x218c42e87b11032 0x1407783651646) (w 0x3be19381210a66 0x3ec5da8f711771 0x1aa4077899906ca 0x32c05d853301ca)) (q (w 0x3962a489488197 0x14cc00286f10151 0x3dbc75d40a99bda 0x256c05d80fb0a92) (w 0x1ec29980a91366 0x73c1bf40a98196 0x3244458f850177 0x1aa40028991136a))))) (q (q (q (q (w 0x32e29980a90896 0x3be07d85f51191 0x1b7c2098389070d 0x16fc307859709ca) (w 0x1aa4372800501de 0x32c29980a90896 0x2efc05d887c8197 0x144a089470192)) (q (w 0x14cc054844b0d52 0x49c21e40bb8196 0x2da410140c98a66 0x256c4ae893b0b06) (w 0x124c7c240cb92be 0x33a077c0051356 0x124c45e40cf8d52 0x33c22d894501f6))) (q (q (w 0x2ec06580ef06ca 0x2a4354844b0192 0x2a603d8533000a 0x2a429980930089) (w 0x20a45828a58808b 0x261c3b980bd017e 0x1d7c1af8cc504ba 0x7dc307837b1d96)) (q (w 0x24243808912ba 0x3a1421d82e31bda 0x624299830f044a 0x144af80450272) (w 0x1ec4b386b712c2 0xb2c19e40bb8152 0x140938a830676 0x1ec05d893a817b)))) (q (q (q (w 0x2ee0548045017a 0x7dc5d481f50afd 0x2247ff89bd0ca2 0x27141718ded0012) (w 0x1418783650a92 0x11405d80a90a66 0x2f4c179887c8113 0xd9436388630f62)) (q (w 0x2ec04489510d6e 0x1160548045017a 0x22603d8a5f12b5 0x11406c81c90a21) (w 0x152452f89b28177 0x22605d80450112 0x2f40448a5f1289 0x2a2405480450176))) (q (q (w 0x600080190a66 0x128a00cc0a515ed 0x98a022c0a30cb6 0x3dfa044c6f70602) (w 0x12d446740a98362 0x17a403340bb81f6 0xe6c2f4406780a2 0x2de1da80b6817b)) (q (w 0x1bac1dc85bd0929 0x1bac2a18e528193 0x169442840cb89ee 0x3aac0bb802702b6) (w 0x2c41f78dcf012a 0x7041818ba70132 0xc2469c402789ee 0xbb41bb409589ea)))))) (q (q (q (q (q (w 0x166a003c627000e 0x1abc4e740cf8a6a 0x5de00089a501df 0x233c44781ab1b65) (w 0x1bb46db84b50616 0x1bb405d417782ee 0x44d2856d139e 0x5bc0708c2c8177)) (q (w 0x5dc4d2416f875a 0x259405d8f2f0002 0x134c0dc888e8177 0x1b1c43088090b42) (w 0x36dc4e7856d0d6e 0x44d289970a6a 0x2ec0808f2f038a 0x7140a3417792ca))) (q (q (w 0x3cbc0bb80931e5e 0x5de05d810112ca 0x106430882c91bb1 0x273a0c1c4d300d2) (w 0x44d289971d8e 0x6ae57586d0832b 0x270c0cd85650305 0x18dc31d888f06a2)) (q (w 0x36dc1d686290616 0x3cbc0e281950dda 0x44d289970202 0x7263088bfe836f) (w 0x20ec14783490ed5 0x199478985010a9e 0xcdc10d81c9060e 0xa245028389099a)))) (q (q (q (w 0x20244ec8d490d8a 0x1b1c42b88611422 0x260c4e7856d0d6e 0x26944cb8101138e) (w 0x5dc0db894f0002 0x253c63289650176 0x2ec0808965036e 0x78c19041b782ee)) (q (w 0x726187810d200a 0x1b140e4803b0e31 0x1e6438b89ed1422 0x1adc363886310ae) (w 0x26944e389cf0ada 0x5de0bb80bb0002 0xd44519816d0171 0x18a4185863705ea))) (q (q (w 0x1bb40e28db71ca2 0x2ec08081b702ee 0x3f4a05cc9651e5e 0x18da05dcc0715e6) (w 0xcdc1eb830b0732 0x5de0e883a5023e 0x6544a7836f119e 0x2e41ab89651e5e)) (q (w 0x223c0c189c2832b 0x2ddc65188d30c76 0x1bb4067867d129e 0x6541b788cf03a2) (w 0x3cbc00089a5132e 0x33e05c835712ca 0x9d41c4821b15e9 0x14d404982210b9e))))) (q (q (q (q (w 0xdbc46780cf06ae 0x15b479789650172 0xc3c35b8001134a 0x15b44c1843e819f) (w 0x33c05d876f061e 0xdb400089a5139e 0x33e05c835f138e 0xd5c0678177129d)) (q (w 0x259405c836f119e 0xeb461e40cf9e5e 0x233c06789650baa 0x2e605c835706de) (w 0x2e41c88da10071 0x44d289cf0ada 0x5de0408f4a819f 0x2c7c1b2803b01dd))) (q (q (w 0x33c4e78001134a 0x274233403b8172 0x58c0b2828d10a2 0x12a40cf819b015e) (w 0x2a1204ec08d0386 0x1e1a067c0d10d02 0xc8a0b1c1ad0ac6 0x39c40a880818102)) (q (w 0x35424c85ee82cb 0x3abc2d140d58172 0x3d9c81988f5032b 0x13ec06a87eb100a) (w 0x26944cb89c71306 0x2040a540d58002 0x14f45da888f02a2 0x3cbc1b281bb01aa)))) (q (q (q (w 0x3ec467859d132e 0x20605c894f0002 0x6d4447853d02c9 0x2e479780810346) (w 0x3cba040c59d0002 0x206040803b18e6 0x3565a781f70621 0x29cc3e586bb11d5)) (q (w 0x297414541658f3a 0xae413d885d0912 0x23041e785a90716 0x159c1b287a9100a) (w 0x1264167419b8ad6 0x3f41b289f50e22 0x20140cd85a2836f 0x110c4e38983036e))) (q (q (w 0x2e44a7830f0102 0x2720cdc001134a 0x25417c81170766 0x109a04ec4f5011e) (w 0x4043de850f13fe 0x27464f8e711c5e 0x16744c185650ad6 0x3d940dd84fb0076)) (q (w 0x66c0da888f1e5e 0xc3c0db87eb0f22 0x26940408443129e 0x51a04ec0b90002) (w 0x1fac04e89db0202 0x6d4447808f036e 0xc3c7b281bb0336 0x269405c8f2f129e)))))))) (q (q (q (q (q (q (w 0x20604084430002 0x3cbc0408c730075 0x1bdc0038f648077 0x20601d89b112ca) (w 0x1162d280450165 0x195c12587fb0bb5 0x2761d0845f0412 0x162c130815b05a1)) (q (w 0x193453588448167 0x2d3c33782e10fba 0x18340598dcf0b5e 0xa3404e89bb0b7e) (w 0x270c7b784fb1576 0x162c2de8ad7062e 0x4e424589cf0dd6 0x26c44e389831e5e))) (q (q (w 0x265c07d88cf0076 0x26944a7830f0102 0xe84016409d8002 0x474136824b1376) (w 0x270c04e81010646 0x1bac2c58ad7062e 0x3cbc09c848b139e 0x271c01d89b11306)) (q (w 0x2044cb8001134a 0xfdc1aa402d929e 0x1a5c4dd864d0c16 0xa3410b82fb05c2) (w 0x2aec0cc85af08da 0x2340a181571f36 0xb4028847b0046 0x2b5c07d88cf1ede)))) (q (q (q (w 0x270c20c86eb0b16 0x4e424589cf062e 0x2044e389831e5e 0x269401d89b1129e) (w 0x373a011c9970002 0x162c0118b4305fa 0x3ec4e788cf0dd6 0x271c4c189970916)) (q (w 0x26c47978139134a 0x253c04080010076 0x27d46fc86928047 0x13b43c882d90cbe) (w 0x52c0808e4b19de 0x11dc4e783650d6e 0x253c040830f038e 0x8c29b822109e2))) (q (q (w 0x8e01d89b11e5e 0x47c797803b1f41 0x233a016cf2f0046 0x11ec08c80fb1762) (w 0x8e7978023005a 0x26ea016c41903d5 0x193430586190fca 0x8c33586950d2e)) (q (w 0x20600089a509f6 0x333c282891b0745 0x27620c84fb1dda 0x15646e780a505f9) (w 0x2592059c1d30b82 0x260c4e7848b003a 0x233c7978139138e 0xec4d8899701f6))))) (q (q (q (q (w 0x7600089a5129e 0x162c1d68e510111 0x83482b87ce8113 0x1f9c3f9881f119a) (w 0x184c07588f50982 0x270c08189bb03ee 0x3f44e389831722 0x253c1878997153a)) (q (w 0x8c00089a509f6 0x40404440b9803a 0x3ec46781d30172 0x74797803b1362) (w 0x270c308802c8113 0x32b4263806905ce 0x379413085b9111e 0x26ea016c58b0dd6))) (q (q (w 0x270c3c883e10a96 0xc3c0118b910662 0xe2400089a5129e 0xf845e189c28173) (w 0x253c01187851376 0x20409141038712 0x51c028810305b2 0x2aec14682a50c16)) (q (w 0x2cc2d7858b15ae 0x373c337837d0dd6 0x2244b28365005a 0x3ec4678f2f03a6) (w 0x26944a78023132e 0x7401d89b10002 0x40430580b88103 0x19bc0408679054a)))) (q (q (q (w 0xb46e785af06fa 0x1bac04489650166 0x3ec46781d3003a 0x3cbc00089a5129e) (w 0x265c01d89b10046 0x2d41238336803b 0xa0c7cd847d02ce 0x47c05b85890cda)) (q (w 0xec4d88f6503a6 0x2060118f2f003a 0x290448d83251b05 0x1e9c3d489ed13ea) (w 0xa3c0408389078e 0x12942c480b70cda 0x260c21a82e703a6 0x44d283650d6e))) (q (q (w 0x26c47b2865d12ca 0x270c308811f0076 0x3cbc4e789970046 0x3bc464e4081803a) (w 0x26143df803113da 0x1141f8840908a6 0x3d5442884eb0caa 0x184420c81d3064e)) (q (w 0x26944cb84fb0046 0x47c01d89b10002 0x3d947978f9b003a 0x9c42598d82808b) (w 0x120c4fa8a411236 0x1e9c3d489ed1422 0xe2432583c7051e 0x3902044c3650d6e)))))) (q (q (q (q (w 0x21bc7e3879303e2 0x1fac58c876913ea 0x2944e884870fe6 0x1adc27d89830aca) (w 0x265c011861106ca 0x19744b28001134a 0x7401d89b11eca 0x1a404080448167)) (q (w 0xb9c21a80891376 0x747b2865d12ca 0x44d2803b1362 0x18440598983138e) (w 0x273c4e189970046 0xf1c5bf825e808b 0x19b43d88769051e 0x2dc43180eb01fa))) (q (q (w 0x2cc0228dcf1646 0x1a41738365023e 0x25940e989c71306 0xec4d88f650cba) (w 0x18444e78f2f003a 0x1164cb80231386 0x5dc04c830307dd 0x20608f8f9b0ce2)) (q (w 0x1fac2518a4b172d 0x2944e8809b0caa 0x10d44dd80810aca 0x19744b289cf09f6) (w 0x2694797801d1eca 0x8c4e186110002 0x11444784f7132e 0x19c2044c03b1362)))) (q (q (q (w 0x47c05280b10056 0x22404cc5591b9e 0x74c022888f09ee 0x7401d89b11eca) (w 0xb1c0be40459e5e 0x195c34985150546 0x3d940e986190dae 0x11cc00e8f2f023e)) (q (w 0x19ac01d89b109be 0xfdc7ac4089808a 0x19b2059c6130aa2 0x11430c8d330112) (w 0xec4d88f6503a6 0x22600e8f2f023e 0x2d61e38a6518dd 0x67c58780470c09))) (q (q (w 0x3ff432f80b50712 0x2cc4dd86190112 0x265c034804506ca 0x74c447811f05ce) (w 0x3d9432e89650002 0x273c01d89b10046 0x3522044c01d1e5e 0x18647fe865f15fa)) (q (w 0x15942c480b31376 0x1a402286b706ca 0x444782e7132e 0x8c7b2865d12ca) (w 0x744e7803b1362 0x167 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(2,2040039),(3,140750441652264),(4,14631420108),(6,1148513573027610664),(7,124830114095201073207369768),(8,1013430876867469472),(9,689131016531509288),(10,12953264180),(12,74961702841850857367634065),(14,136352865108021),(15,123155570753623),(16,8560081975006121230376),(17,16643432488),(18,15101075508),(19,5030594715175966947592299277762601),(20,1026874047126118425),(21,7674624745370176069774),(22,347129224891313467926438984385975326007337),(25,69521425950593788386140320),(26,9408839363031146307636),(27,104465886920851),(28,4685909891719199383580),(29,16643792949),(30,125732122491488924701327367),(32,77077212075463598836686900),(33,70124560519167615516966952),(34,1144050660230627381),(35,113260906021007),(36,4685786328807751968062598087360656),(37,9445881510101060649143),(38,14942785995908504469570),(39,70126183936238790938525736),(44,14056905430107952029764),(47,16711688264),(48,8052809881137044397161287738605572),(51,74961444497329386017726473),(56,7708187255892936298190171066081309),(57,110513871790215),(59,79723788034088),(61,16711688345),(62,16712015912),(63,110510717607976),(64,614086269754247200501956550801),(65,79723788017704),(67,84121834528808),(68,76775940130509589509701685),(69,110510113595432),(70,84122371432488),(72,905332389907144744),(73,110511187370024),(74,9150490370406500933672),(76,5030594721524118889752251277189265),(78,1416241617112322296214252633592421654844293126),(79,9408699751442496397364),(82,136354543165644),(83,70126183859674299409661992),(84,10330613544186575724551),(85,1216014784571498502),(89,9372063004761009553461),(91,8301967178909223223446),(93,38386973832958183658086441),(94,9150566931600166232104),(96,9445746394416664912029),(98,77078171432254021470699572),(100,1148541614937268381),(101,77078171598920747150672017),(102,100609676443681),(103,1148538315530027191),(104,140754602909879),(105,1148541614735728785),(106,3726611638194975186985),(108,136904298405928),(110,14352044306644888641580),(111,1270064574820999191),(112,140204377366732),(113,102814874517651),(114,69519949814697239953973289),(118,314468809722755134034704408601),(119,9372062935484193013782),(123,37886689664686391772209301811915726876),(127,1918587497650707283972),(136,255041944849045820856086970372),(137,767606847874518221259964350482),(138,93393356951906683885903913),(149,574474001664461020513143545988),(150,8194885793540530675556662273974297),(154,118209782013992),(155,15386223922717737263145),(158,9150485837117039239190),(162,255046176679795873351960272937),(167,972878135564640392),(169,1044926384022028328),(170,13208364209366676987945),(174,1040449723704746024),(175,8191345273908451582099),(176,999920078253678749),(177,3579091736498079801373),(178,144295842289536806560234485349711916400669),(181,3837292106486395731976),(182,110511657263239),(183,1148554259925115073),(184,103915459944500),(185,67103057689934427164221585),(187,1116976830026489993),(188,990895282853224595),(191,4501460453284643151904),(192,767554863178799545422083989526),(193,255044968012293730547548889105),(194,968382781804240968),(195,38387305919405099762229280),(196,548888),(197,983027757818548724374880436228),(198,136896043286552),(199,1491011),(201,69521425946093487897444506),(202,980554900497293905711617032224),(203,4665424676533369262663500282511401),(206,140204444344510),(208,14130777953351474946080),(210,1116978479695929377),(212,14362550358),(213,38387896273766103323918406),(219,1878040631394607154),(220,720660063086321704),(229,2150190453584585897409895756668932),(230,1008889889078911009),(237,8191178624776166097041),(239,8707732500884695056524),(240,1013430876934512785),(242,292766415063351318),(243,9445746396616225054880),(244,1148541614467260561),(246,77380661164113053357498502),(249,89464348029149190027550728),(254,140754603065551),(255,10773132750418941878276),(258,95118829191208),(259,71637267464309880411791496),(261,90718635196456),(262,1540278906820091926),(263,1711425589539807292),(264,7969700589106730508421),(265,1000352270494106844473350889489),(268,1000349247404609903721594560550),(271,17114521793),(272,15638011944),(273,28412966863738020437499911),(276,130870057143776410199203876),(278,31435871780660140451487751),(279,118761685901447),(280,95118292983860),(282,100617059360808),(283,15503581224),(284,127005338173480),(285,123159664394264),(286,127005875298344),(287,127004801294376),(289,7932924180250266927136),(290,819750800901324841),(291,1035923583015108649),(292,1035927981061619753),(294,32704756629011106798439131865541730459658440196162),(297,9445881507353825239200),(307,1878128603330781237),(308,12282208403),(310,463926292795432982),(313,8302034751047588880529),(314,1044931881714384936),(315,1044931881580167208),(317,17614096561584327188257083269163991089),(318,454916893846347808),(319,38085074311363111413989420),(322,869298644212678696),(323,119989688017889381744828469),(325,22817726532),(326,12483674284),(330,14020966714974589665325),(331,13134550210374361653293),(332,46525130010742826557783018533422366745),(334,1148541614467506348),(336,3726679194388408827921),(340,123625246063853163400921113),(341,15101288605),(342,12483698833),(344,15906668685),(345,7674683292164526555269),(347,140202229817476),(352,106115557081140),(353,38387896246749454301323311),(361,983027757560271791546584981508),(362,140203639136446),(363,106115557072948),(366,14610298719827592028177),(370,8523364110197779636297),(373,15385156547615750807578),(375,97318524297256),(376,140203236188200),(380,7674624743720103247912),(383,77076695566629534834950196),(384,9445746397714998370461),(386,262474421489161483201370275844),(387,33551455035463848864268334),(388,11879456808),(390,103374594950229797806350343),(392,187470759501860),(394,262463237633895815541051154436),(395,17114652897),(396,66498004403236016451846197),(397,1044962114592628775),(398,12617809972),(401,136349710737540),(404,4095636594410358407207),(405,3837377678728076271624),(407,8377402720568368475406257415856166),(418,9408875425917187055816),(419,262462330902642123870004674578),(421,25502253107),(422,38387896201692564689485856),(428,537322803057351503084967264392),(429,14905446628856040898589),(432,25501851677),(433,1932114065640579097),(435,96717644530288697423372305),(442,1876020),(444,103915527053364),(445,38387195256940211869229097),(446,140202833731774),(448,14094753694018206924847),(449,2251609936497299083896645445173292),(450,77077581195012451778035764),(462,136904835670056),(463,1117012568382734481),(465,32039854985041848588976134),(469,15638257704),(472,7969930299079226761256),(473,17114325164),(477,21103644603738430853747165329629757484),(478,628940642424331266672850813070),(481,27986010172),(485,257513593465923039463133675537),(489,3579091724402780667936),(490,1603340847884836937),(494,8560329705424642711688),(495,128108608430120),(497,9798992004),(498,2039860),(502,1148544911525994536),(506,7748194937404992988558750296588350),(508,8301998716202987495557),(512,107606942578406030372798516),(515,8117414157133615865989),(518,123709890871453),(519,1013396238090027144),(520,1148541614467506329),(523,10268893316),(528,108202698242201285713911815),(530,65139433208091310841994807934703960110),(532,707149264204218513),(535,572010484829003831),(539,8301741978034516303912),(540,109961632350261),(544,1035945575865442438),(549,140204444418088),(554,54500498020118269820251826916914700306),(556,1441256895997812796),(558,767554863178799545422083964932),(560,8782597827190084324398411068735513),(564,123709689569484),(565,1044930230432989224),(566,12483698728),(567,103363018915880),(568,15053020595190753755202),(570,38387896273750158727315488),(571,140202833682585),(575,4685896380920317272089),(576,70126183859667699789512744),(578,77076548127784934516637841),(581,2576128489248920742985838897831960),(582,16644276249),(583,1013431426018943109),(587,123709689569486),(588,229254952919093),(589,3579091736498079531030),(590,572010483352584221),(592,123709488177345),(595,9150566955790159380496),(598,1148541614467653789),(600,628940642424331268322118254734),(603,4685968444013859553312),(604,119687567144357779625836561),(605,1842030526073380910),(606,1013420427614298152),(607,140203236532439),(609,1013428127350202518),(610,8781663611061588770958),(615,7969714099905678975016),(618,831925025839625061987854589985),(619,262472305868950137102397882384),(620,77380403053824954267607197),(621,1148515222295814196),(624,140203705983071),(625,968387731620339857),(627,127008023060633),(636,127008023109782),(651,3726679192188110536721),(652,1148538312039997492),(653,1121506820416020625),(654,77380661330765482903134408),(655,1878201162441130028),(658,123709488177287),(666,12953460776),(676,571992890495377449),(685,9445881507353825190033),(687,222654795816966),(698,12101532540046194319430),(699,1013416031648342176),(701,7969930299075065339973),(704,106115556941876),(707,1148513574035103796),(710,95668518756404),(712,12986944724889436946449),(716,7563957790077264994440),(726,7637857366808617689224),(729,1117010915356762244),(730,68010268698597898839072796),(733,118209782341785),(734,1153045214564819101),(738,119860794851473),(740,571992890965196832),(744,7221260807318735326679160785797124),(751,11437445230550092996630),(754,262474420603587151727434194969),(756,981871040161447976),(761,108202919607636518030991401),(764,3579091736498079760416),(767,140754602877100),(768,1878058225996693556),(769,436900847008841760),(771,981897979001708685),(772,136903694753832),(781,8458027278539772777923995492532268),(782,1783483730649063470),(785,9150598488687287804054),(786,12953575596),(791,1153045212618424492),(792,1153061707238981804),(793,4685909891719199424567),(795,12953534641),(796,9445881514501724569745),(798,9150634525732254580777),(799,549494685379928124),(800,981902929958609095),(801,9445746381770133455005),(802,1878056574849982500),(804,4685936901221664596009),(805,12819292332),(814,123708011634845),(819,1648386740299874350),(822,67102135280663800793243798),(824,8191178622027387027601),(825,1148545463832142025),(826,8191322743263783526545),(827,968384434159108228),(831,1117016417076060224),(833,8560329699926681919665),(836,186922480279625),(851,1927607717301207090),(866,210015244501039),(868,10470228021),(894,8191210140627708854419),(895,1769950938648330244),(897,8523368657784785150088),(899,1751958533056086060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(904,27984953404),(905,3449113),(912,3318031),(913,3547409),(916,3186967),(918,4685968444562810036279),(920,136354073288905),(923,945824577910268267328631742508),(925,3514649),(926,3547417),(927,463926293265309769),(928,58491711151697928865188267602573787161),(930,3350811),(941,3800421137435417001991),(942,2150158273491089243907087965470759),(945,3449129),(948,3547433),(949,1769972931565568044),(951,1783483730447679532),(953,1819512527466643500),(958,572010485298741280),(963,3579091736498885148704),(969,25502113852),(972,3547447),(973,59485508650031222213458178638443257922),(974,14942340130748496445506),(976,36876074875914471537483817),(977,22817759300),(978,224307217989731),(982,572010484828962848),(984,3547457),(985,3252551),(986,486442091439161376),(989,3252585),(994,3481929),(995,8302034753246813757597),(997,14905446628856175190060),(999,14610298737421724516418),(1000,1878068121400131634),(1002,13134550210374361489413),(1008,31435650338658765123092488),(1018,15237582613718174720022),(1020,11843278096073809510408),(1024,136899399024664),(1028,3514721),(1035,1878060425221546052),(1037,3481957),(1058,1860053722890649650),(1061,65289410715099351181631552),(1062,126034354072493372836585513),(1063,1040455222470844551),(1065,1116993323170717828),(1074,15237582613718174720038),(1088,7563957791726800871560),(1089,140754200109209),(1098,8301940153461960220805),(1115,68010268680581851062206621),(1126,186923755462729),(1129,140200686092433),(1131,1013422626637562001),(1135,1148545463630962895),(1137,1013431975439507609),(1141,549492485215731741),(1146,218257487732742),(1150,1117003217700716560),(1165,12618144960200965808201),(1193,71637415128356456089854150),(1194,4685909891718998056985),(1233,8302034753246343667857),(1239,2150098843603716459575852614696964),(1244,25502253147),(1256,12618036868861838114889),(1257,12618036870511105556559),(1260,210015244501054),(1261,188022797295638),(1262,779213455983091866),(1263,27985223757),(1266,77077323026176458423279776),(1267,3416421),(1270,3383639),(1272,3383607),(1274,3416445),(1278,4501460470880117825568),(1280,421967749342159461738282148311800177803268),(1281,154487692648470),(1283,13023973324872827199510),(1286,14905541226988472623148),(1288,3383679),(1290,846764701413171340),(1295,28723593324),(1299,119303454654488),(1300,123705863897141),(1303,9408695258289840373905),(1304,311992929939422362203222278210),(1306,3579091736498884837398),(1311,136902620250184),(1312,229256362385485),(1315,1878058225996734500),(1316,17114259606),(1317,3416405),(1326,3449173),(1327,15101255833),(1328,89462466222551896017911816),(1330,3137857),(1335,8191061518541202309262),(1336,1860020734655873062),(1337,262470492037476332793191841836),(1339,136902620020788),(1342,454899299512557600),(1346,140203706245310),(1348,140202229817497),(1351,16711950537),(1352,3416373),(1353,119307279974472),(1357,3514709),(1358,26297162171439285639913479),(1363,3383655),(1364,1540278906014343187),(1368,9445881507353825247385),(1369,14647012062339038109700),(1371,13208332683068834390054),(1373,9408839379524223475862),(1375,591805464962424588981524570308),(1385,11437553318590417354790),(1386,1855518784765788192),(1387,140754602934447),(1389,257511175503540295367743766536),(1392,3121495),(1393,311994441502525245713119985710),(1395,3449175),(1398,3449161),(1401,3137847),(1402,38387896201690914952200230),(1405,15237402456538739040278),(1407,549492487162036284),(1409,1387141674270367780),(1411,102762605728309663215173636),(1412,633902378285713624794976723096),(1413,11806488200064608370720),(1416,4686022487209387999264),(1417,119688342092277903713206338),(1418,102762605728309663215329286),(1421,3210048754887929675801),(1423,572010484829044801),(1425,25502408764),(1430,3579091724402914983968),(1433,188022797295686),(1434,463926292795433001),(1438,486444290596741180),(1439,9445804950009255952588),(1445,120411020517526),(1447,186923755389001),(1450,13208422760010325221414),(1451,1153027620231151773),(1452,1787965337157812228),(1453,139654687866980),(1457,12953510038),(1458,99135754568056224505733137),(1463,136904834859108),(1466,2398355975300804952081),(1467,17114341471),(1469,7674714813513627435144),(1470,15385071003414905258044),(1472,348491517900018685580860841230456612692120),(1476,1026944424730042468),(1477,2109586025132282222282367259844616),(1478,1860056471401119795),(1479,257506036793998641153001570312),(1480,31133049917338539434254358),(1485,10330424401798990340103),(1488,571992890830938144),(1496,10537320595),(1497,140203706269883),(1499,3579028674008131698720),(1502,314470321470415540720478142508),(1504,13245230645675735433224),(1509,139648446742581),(1513,11806353092076122742801),(1514,549492487161913373),(1518,1153061705292939440),(1520,936844940499099784),(1527,17114603703),(1534,1585320400316006417),(1540,1535794549719973938),(1541,10330505479785952755729),(1545,15938450802129557405769),(1546,9445746394413442785361),(1551,140202162446502),(1555,972888031169290373),(1560,14647106643980540108804),(1561,96718751479049957876768785),(1563,1010197459362780702218998349890),(1564,13208765030283403345958),(1565,127007486189734),(1566,104466222637213),(1568,140200686051494),(1587,8781650092566125265041),(1591,210015244632126),(1592,93701196901639459355156502),(1593,17114259609),(1596,14429692051),(1597,25994340335148078815395844),(1602,572010485097414688),(1604,1396163717401862163),(1605,1396149973036507155),(1606,136353871831094),(1607,1585336894333083680),(1614,12618036865013211799574),(1616,1396163716931960851),(1618,869298094457880736),(1619,3137817),(1620,32945590051500394952376348),(1622,140203236532443),(1623,1117003218775326857),(1627,136353871487108),(1628,1720444884831576111),(1630,1824005682270248983),(1633,14094708658021262041135),(1636,486424497105379345),(1637,3948071661664790290473),(1640,1396146124343336982),(1644,1711543784623677472),(1645,229255154540621),(1646,25501900859),(1647,9408902454111484059824),(1653,886471457437845056170932953120),(1657,118210252169382),(1660,1441187617638162449),(1662,140203236450505),(1665,1333122667058085893),(1666,1441221704109482016),(1671,140203236507838),(1674,11806353092076256960529),(1676,14610186140833836236816),(1679,4828673498901657855899708563868053727231492100),(1681,140754602934479),(1687,26296571794562482897608708),(1688,14905446628855839596585),(1691,70126110225837986101665990),(1692,74961075566961964667256977),(1693,1153061708984205414),(1695,257511174986999934456344789009),(1697,8191327264457543311495),(1699,4686022494356415168544),(1702,572016532814282784),(1704,936844940499099788),(1707,871608923411475773052359835680),(1710,1585320400047841297),(1711,886461786031288140784654999584),(1717,118759538008217),(1718,11437445232199360462895),(1722,2695489),(1724,1441187617906565137),(1728,140203236335814),(1731,71946615422698075208001273360090923033),(1733,68010157747887788702957702),(1734,2150175604651270268315717607825425),(1746,972865490711093381),(1748,123622995561076170835623961),(1749,9445746397714998100125),(1753,3579091736497408442390),(1758,1148554257374871568),(1767,1117016417478754461),(1775,436899197472735254),(1776,15638257736),(1777,9445746397715669524640),(1779,12617964804669589348377),(1781,74961518311344329976971421),(1783,209465488793694),(1785,571992890495336477),(1786,222655534014470),(1789,8781650092015966797969),(1791,8302034751047790600349),(1792,123709555138713),(1794,571992890495205405),(1796,208915397091373),(1797,3800421132487614603289),(1804,118210252169369),(1805,118207836004499),(1806,1585320400517603353),(1807,31435650307130816536387592),(1810,1720444882952658999),(1811,70126220946839223790018693),(1814,572017632325910560),(1815,224854557499398),(1819,972888030699503761),(1821,4501446954581060010003),(1823,8191210155471317213326),(1828,127008492937351),(1829,11437553318590417354774),(1835,402911604467305548626650698080924291088388),(1836,77379554490088964775714969),(1839,2576128491667288936085707345477676),(1848,74961665921310322167300241),(1849,252559716987521837668862312452),(1850,229251731570733),(1853,125732122554547016065908743),(1854,2251607453362558651177463149805572),(1855,13134550210374361751588),(1866,32039854985043497655377926),(1870,255044968012293734397450125334),(1872,262470492037476332790507159556),(1873,1000352269719158943043713048608),(1874,99135754568063921825587268),(1879,119687567288493311217205314),(1880,1860040527677186103),(1881,224854557270022),(1888,1315079681447624741),(1891,572010484829069367),(1906,186923755389005),(1912,29690370908166),(1913,1153045212618424485),(1914,14094852773211485651023),(1915,32039855025574245369946130),(1917,1711434935388610605),(1918,99135754491495030840369177),(1921,14093884496544365289527),(1924,10330568516987066195975),(1925,77380439947315850935247001),(1926,14905446623357811671084),(1927,140200686051463),(1930,1333122667527872517),(1940,99135754523020228232028167),(1941,807160482324201356930176049158),(1942,4685864851325416120375),(1943,16644243509),(1946,127006345191559),(1950,9150557926050648621188),(1952,187473980825653),(1954,1950115816477630469),(1955,229254953058377),(1956,1387137825644060713),(1959,123708548505753),(1960,29319919505398866802827289),(1963,125358017388685),(1970,16644276277),(1971,12617964804669790674951),(1974,549494685379960905),(1975,88520954478620),(1980,2109625644049759195789689912344598),(1986,126454307012661),(1999,229254953058381),(2017,136351724003460),(2021,16644276376),(2031,84628386433217748785111057),(2034,1000352269719158940293994381341),(2038,31435871731111196889522201),(2040,11806208971389616332832),(2041,31133566403654604560670725),(2045,119860794826885),(2052,16710983780),(2064,2576128491667288936085707815362606),(2069,140204444295321),(2070,65803722637912206327439342975991750722),(2073,1585320400316342304),(2088,89464347867006408832720904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cdc282838d0775 0x29741478381078e 0x13ec33687b11422 0x2dc431885710ba) (w 0x2246e78b23094a 0x223c173811f0166 0x265c01189c71306 0x74c35b89a506ca)) (q (w 0x19744b289cf0002 0x7401d89b11eca 0x11602285dd1e5e 0x235c18c81910055) (w 0x197404080a50136 0x3cbc7b281d3003a 0xec4d8804509ee 0x74c02284f70132))) (q (q (w 0x7401d89b11eca 0x162c06440459e5e 0x3d94022801d0103 0x1bf200ec03b1362) (w 0x5241e38caf0712 0x253c431811f0f62 0xb9c1b285491646 0x14dc01188e312ca)) (q (w 0x7401d89b103a6 0x9a465740459e5e 0x25942a4894f0292 0xfe406083230dee) (w 0x8c0008045014a 0x13c444789cf0a6e 0xec4d88f6503a6 0x292022cf2f003a)))) (q (q (q (w 0x238c0f08b7b093e 0x22604784f30a6e 0x8c044854912c9 0x26c4022801d139e) (w 0x53c4a78f2f0076 0x77400e8537011e 0x3cbc01d89b1008a 0x26c4797801d08ee)) (q (w 0x1ec4b0401d8076 0x1ec45a4023915e 0x1ec4ae403b92ce 0xe7435a40459156) (w 0x6a445340898a76 0x2963fc8cf88133 0x52a059c4dd0011 0x255a05ac1bb099e))) (q (q (w 0xa1a05bc8a500f6 0x4a41f140b989f6 0x306524812f1492 0x32628681110a15) (w 0xe8c03684cd08a1 0x274c6ae85671d5e 0x1f043f5880513a2 0x1b637f871d09f6)) (q (w 0x1b424c8e750a3d 0x1d6c71788f51072 0x3d41b284fb061e 0x1e42036c0fd01d6) (w 0x3d245008835026e 0x1d6c11281150172 0x3f41b284fb061e 0x1bc53040b9966a))))) (q (q (q (q (w 0x1c745e98a010432 0x1bfc3d487910ec2 0x1d6c11281b70e12 0x3d41b284fb061e) (w 0x29a037c0fd01d6 0xc9c779862f0502 0x11042028464814f 0x674001808b0012)) (q (w 0x3441dc80c11ff6 0x6aa001c07d000a 0x22e2b98661083e 0x7400286a91369) (w 0x40e354801c81a3 0x112088c5670c05 0x51440041158d52 0x407a8099003a))) (q (q (w 0x142a489c48233 0x2a3c4524123803a 0x227a097c01d01ea 0x22ac59a860900da) (w 0x22bc29f84190d52 0x62400e8005115a 0x3d404c859d0886 0x1f1412641438002)) (q (w 0x1f8c2b3856b154e 0x18345a7873f0fba 0x6240c680450832 0x1064036414f89f6) (w 0x7400289b5136e 0x407a80990312 0x3a947b38e9480db 0x191c35c864f0b9a)))) (q (q (q (w 0x2cf418887c10fd6 0xfdc5a784990c7e 0x1aa40a7836500da 0x3b1c27d8189003a) (w 0x1b600080f50132 0x272c20c86110171 0x74002803b138a 0x3d404c8ec70312)) (q (w 0xecc24240b98002 0x60c32b865510fe 0x7bc1f88eaf0bb6 0x292c581828b0d12) (w 0x22fc01180b91522 0x18ac0a1807b01f6 0x30c40808ec7029e 0x3f400e818d1722))) (q (q (w 0x264036830f09f6 0x1ee07a81890002 0x1f043f585752059 0x304a0a1c41909f6) (w 0x187418f8eaf0452 0x50c525807b0d12 0x6343088b911862 0x3f40c4801d0046)) (q (w 0x407a809909f6 0xc4203dc06d061e 0x1a240b5833304a2 0x3abc2cf85091dee) (w 0x3a8c3c888f50ace 0x3ac38483650f52 0x1b454e818901fa 0x26403d84fb061e)))))) (q (q (q (q (q (w 0x30220a1c00101ea 0x11143e7828b0d72 0x10540a185a1099a 0x1b454e818911ea) (w 0x3d404c84fb061e 0x3aba0a1c8050002 0x23d40a18b330aea 0xc3c0368a9d0312)) (q (w 0x407a809909f6 0x21120a1c7eb0f82 0x159428487dd18e2 0x112422385a10516) (w 0x954188416789f6 0x167c1d1868908a2 0x2ccc2b3856b1d5e 0x2014751814302ce))) (q (q (w 0x1ea43c887c10fd6 0x2e437281370f4a 0x3ac3848e2f06ca 0x1ec47a883501fa) (w 0xc3c0368a9d0312 0x407a809909f6 0x2e600e8005137e 0x35b44e986670be5)) (q (w 0x1fac41184190c22 0x35409b80b90f22 0xd9447a8835107a 0x3b1c0368a9d00f6) (w 0x26427d8189061e 0x72036c00101ea 0x53a03dc0f5022a 0x1ec2e1873f0ada)))) (q (q (q (w 0x3d404c801d031a 0x31cc4e240b98002 0x40c4da863f0d6e 0x13ec00288ad1292) (w 0x2e41b2801d00da 0x35600080f50132 0x106458f81031379 0x3d405c809901aa)) (q (w 0x31cc4a341158002 0x200408a81378d52 0x1b607a801d00da 0x15ac32788230f35) (w 0x1cfc59e87110ace 0x106458f806d07ee 0x62405c836501aa 0x407a809909f6))) (q (q (w 0x29c5b1889c80db 0x40c455826d0202 0x1bc404c889f0a6a 0x8ec06c88ad00fa) (w 0x74002800100da 0xfc01040a781ea 0x6646c589dd008e 0x18c4236815b01a6)) (q (w 0x36ac56b8abb0012 0x28a4364858b11be 0x1bc40c4848b116a 0x40405388af00fa) (w 0x26408188ab04da 0x1b411d80d9115a 0x3d400e80050002 0x2adc7a388228043))))) (q (q (q (q (w 0x8444e833d0436 0x40c455826d0202 0x13ec00280d9115a 0x3d4036823b0132) (w 0x125a010c01d0002 0x14e43788f0b03ce 0x40c59a8044807f 0x8404c801d031a)) (q (w 0x22b2022c00101ea 0x3d400e80050232 0x2ac472c8b88808f 0x40c4de80f70b16) (w 0x1bc406884190c92 0x26407d832706ca 0x8402280470a72 0x3d4036823b003a))) (q (q (w 0x396400440a78002 0x71c2c582530b7a 0x29c0a28f850246 0x1bc400280470a72) (w 0x1b411d8021003a 0x407a8099008a 0x135c1139050808f 0x115477883f3089a)) (q (w 0x2bb448d8c9d0a0a 0x3ac3b489ed14ba 0x2c8c431885710ba 0x13ec0c486b70116) (w 0x11c022836500da 0x404c8419115e 0x7400288ad0c22 0x1b22053c02101ea)))) (q (q (q (w 0x8ec05388b50102 0x4023889d00da 0x14472b40a781ea 0xf40e9876102a2) (w 0x3ac07e8f85109a 0x182c5b783f703ee 0x1bc40c480050d6a 0x11c02283650042)) (q (w 0x8ec00e80a70a72 0xf600080f500da 0x246c4e88c1508a9 0x217407589ed15da) (w 0x2c8c07d8f6f10ae 0x1bc427d86b70116 0x29c29c804506ca 0x1064036823b003a))) (q (q (w 0x184400080f50132 0x40245ad8021007a 0x15f401f4045803a 0x74c29c86f10b6e) (w 0xfe0e98253081a 0x29c02381370089 0x8401e8b35003a 0x8600080f50132)) (q (w 0x24452e83f10515 0x2c8c20981cd10ba 0x62411d8b1f030e 0x227c1b288a5115e) (w 0x26400e802100be 0x200201ec00101ea 0xf2022c01d01ea 0x3d445288b5151e))))))) (q (q (q (q (q (q (w 0x168201ec01d0042 0x1f6475785a309aa 0x193c7a0828a808f 0xb4c44e406d87fa) (w 0x11c47a80030846 0x1fac40280fd13a6 0x22bc27d81890932 0x1b9400288ad114a)) (q (w 0x227c022806d007a 0x26400e802100be 0x3d411d800101ea 0x844528a8f0002) (w 0x11a001c0f5003a 0x201473d89d311ea 0x13ec03684990fd6 0xc457860f03ee))) (q (q (w 0x264010805f113e 0x1445680450002 0xe07a8189003a 0x3d4001812f0475) (w 0x322001c0210002 0x99c01c856d0fd6 0x8427d898f1332 0x3ec00e80d100fa)) (q (w 0x3d404c80fd01d6 0x61c5ad40398002 0x14ec04981510346 0xc00e81890072) (w 0x402400080f50132 0x40ac51f4039803a 0x8400e8039007b 0x2b8406440398006)))) (q (q (q (w 0x745ad856d1646 0x3f4075836509f6 0x34400080f50132 0x15244e5806e808b) (w 0x840c480d1008a 0x407a80990072 0x8400e807b007a 0x3d404c8003003e)) (q (w 0x68c0a840398002 0x24c225803b030e 0x8c00080990312 0x3d401080b70a76) (w 0x187201ec003003a 0x2ec111837b11ea 0xe427d8189061e 0x7401e818d0046))) (q (q (w 0x264001801f0ada 0x212a01ec00101ea 0xf449d40458a76 0x6240c381a3008a) (w 0x404c801f00be 0x8c01080b70006 0xea011c01d01ea 0x8405b80232056)) (q (w 0x8e00180f5003a 0x18cc4658d6b1291 0x26444e2853b01f6 0xc00f8021000a) (w 0x3d404c802306ca 0x346201dc01d0002 0x108c57f81b511ea 0x2c7c2b6808b030e))))) (q (q (q (q (w 0x8427d81890d6e 0x7c011806d06ca 0x3d404c80390006 0x2d45e5403d8002) (w 0x7401089990a76 0x37bc01e40458006 0xec022856d1646 0xc00f802306ca)) (q (w 0xee00080f50132 0x2714445851b01c9 0x8400e80051322 0x332c023403d8006) (w 0x183c4e98e7b11ea 0x20145e9803d008b 0x7dc24c87a90fd6 0x8427d81890076))) (q (q (w 0x7c011806d06ca 0x3d404c80390006 0xb4c4a0403b8002 0x11c47a8c730846) (w 0x1fac40280fd13a6 0x1b427d81890932 0x264c01c801f0046 0xec37280891322)) (q (w 0x7400280210006 0xf600080f50132 0x14ec27a8abf0c71 0x144c8888b0c6a) (w 0x2f4c1f880450dca 0x1ea43f588050516 0xf40fb84990622 0x8c1b2806d0076)))) (q (q (q (w 0x62400e801f0072 0x407a809909f6 0x2da000c0030042 0x1bc401080f51106) (w 0x7e000801d0006 0x74001854901b1 0x250200fc01f0002 0x844cc801f1c02)) (q (w 0x400e80030a72 0xc00086f11106 0x1bc401f401f803a 0x8421c40238a72) (w 0xc000801f0046 0x400f8477003a 0x8d419c40018006 0x7627584688007))) (q (q (w 0x130a00fc4e90165 0xf72010c133116e 0xf8a011c3ab0126 0x41f2403980ea) (w 0xf600083748077 0xe7a012c0010049 0x12c40ad8be10b32 0xfe0e18a6f077a)) (q (w 0x3c32022c9f1065d 0x11e19a8331043a 0x3caa036cafb15a9 0x140c6508aa9041a) (w 0xc9c0c787b316b2 0x1a947bc406f8216 0x10641128b910d46 0xf8c043848080eb)))))) (q (q (q (q (q (w 0x1e9c34f8a7080f7 0x6b41b588eb0792 0x226647829880fb 0x24600081bd05fd) (w 0x337466c87cb0259 0x1cf44fa8b9b0abe 0x6cc40688050f62 0x32a41b18a1e814f)) (q (w 0x42c4aa80ef072e 0x2ce00086b70d9a 0x1a9a05ac66f03f9 0xda42f38393068e) (w 0x1df471680e706c6 0x1adc2b687ad163e 0x2de00084fb0366 0x1c4c40490330111))) (q (q (w 0x2260d987ab0f5e 0x1e603c808507c5 0xb1426285ab0d2d 0x10b461d8245059a) (w 0x21633584df109e 0x8c205cc00102e1 0x416b40bb8002 0x346000831c8193)) (q (w 0xde2069c00103fd 0x416040d58002 0x396000840081b3 0x136a075c001068d) (w 0x407f40ef8002 0x3de0008d2e81eb 0x163207dc0010b0d 0x42e840fd8002)))) (q (q (q (w 0x40e0008a7681ff 0xd208ac0010c01 0x42c040358002 0x10600080408233) (w 0x82a00ac0010029 0x406241238002 0x33600080cc818b 0x11ba096c0010409)) (q (w 0x4006412f8002 0x4de0008384801b 0x10a0a1c00108d5 0x476040438002) (w 0x53e0008284828b 0x146204fc001013d 0x84401c40018002 0x94c6e740398292))) (q (q (w 0x11611280448293 0x1adc04583910139 0x43408784fb044a 0x52a03ac61100ea) (w 0x3812045cc27082e 0x436467809d834a 0x2d542f884af15c5 0x19ac63341518d36)) (q (w 0x13dc13980191b9e 0x104c4e1888f0aca 0x42c7058b7508fe 0x150c4cb810d01da) (w 0xe4409c89c7134a 0xdf46e78b088033 0x10da0b3c6eb0712 0x37c72540838106))))) (q (q (q (q (w 0xc4c1ae82eb0e8a 0x265a06fca7308e2 0xec45941038206 0xee4067873082e3) (w 0x22cc00a8964819f 0x6640ad85e882fb 0x6f409880ad00ee 0x4c617283e280ef)) (q (w 0x56e29880930299 0x51408987290e9d 0x291c35284ff0536 0xfdc5258505102e) (w 0x23344ef83f48307 0x1d4c07f41879496 0x30c02980aa81ff 0x1a0c3814053818e))) (q (q (w 0x16cc091807b04ee 0x56c11081250236 0x223a055c5310126 0x14c44a78c331c6e) (w 0x6145c640c38242 0x27c40228ad30826 0x270c11280c30f4e 0x26c44a7839109ce)) (q (w 0x30e45980ab0886 0x30c30784e71385 0xf445989bb0156 0x20143cc81828187) (w 0x70c0dc40c7901a 0x35740c1c88f024b 0x22cc09089bb018e 0x31e421440c7807a)))) (q (q (q (w 0x253c1c880c6830b 0x201434e8f46818f 0x30cc6ba8b648313 0x292c02d8b06831b) (w 0xf8c3d48adb002e 0x12ec05683cd043a 0x11c41ae803f1a62 0x2e842b2856f0f3a)) (q (w 0x31e40bb877d04fa 0xe4464289c7031e 0xfdc0c6888f0242 0x1b34459894f1376) (w 0x6242d14017807a 0x1274467405b9622 0x253c1c880170313 0x26bc57a4017818e))) (q (q (w 0x33740fc86a509fe 0x292c4fa86450a0a 0xfdc1c88e2510d2 0x56415641918d6e) (w 0xf8c04b817506b2 0xfc05780ad01aa 0x1adc3d081910aca 0x31e409081770072)) (q (w 0x5c0d181ad119e 0x63c063818d111e 0x22cc36689c7129e 0x5e01e89bb07ee) (w 0xd5c0978c790261 0x18344e186131742 0x61201cc03d1376 0xe40da888f0242)))))))) (q (q (q (q (q (q (q (w 0x1c2c08940399166 0x141416f835b0d4a 0x1e6452583cd0792 0x203440280e90f62) (w 0x60c0d683f71aba 0x184c01c88cf0242 0x253c1c889c7002e 0x265c01e88b31376)) (q (w 0x3fa00bc9b10186 0x291c40b87090b8e 0x3e4074805513ce 0x134c6ae87e1100a) (w 0x50201cc3f7035a 0x1ccc2d383cd017e 0xe443fa8a070f4e 0x1794739403f8366))) (q (q (w 0x21941e68cc3052e 0x1ec43cc89e71422 0x200c07980e7020e 0x1a6c35f880d100a) (w 0x2cb458885a3007e 0x1dca02ac1b30722 0x39244e182c30abe 0xd741b486b7138e)) (q (w 0xc44dd81b31742 0xc64a783e3007a 0x2edc40282df0c35 0xc204bc1b31c3a) (w 0x6cc5d08357025e 0x25444780550aca 0x271c4dd899718f2 0xf44d8818f129e)))) (q (q (q (w 0xf346618e7c8063 0x1ec43cc8a1110ca 0x200c07980e7020e 0x168c25b803f101a) (w 0x185a01fc1b30722 0x9ec3dd8475177a 0xd7404b84d11626 0x321435b8ba106d2)) (q (w 0xfc2b783910366 0xc463c8095111e 0x26c44dd89c7031e 0xc601e8997129e) (w 0x32e201fc0bd111d 0x11c45398da9194e 0xa4c35b827d1a0a 0xe4404483c9079a))) (q (q (w 0x63c02d856f0366 0xe440d98c85138e 0xc401e89bb129e 0x4e40148fcb1362) (w 0x259401e89b1002e 0xc6093815a802f 0x3441a9812d0519 0x15609783e31c36)) (q (w 0xcec1f180bb0c95 0x16e09a813318f2 0x60a044c1270309 0x35430688cf0072) (w 0xc402a89c3132e 0x260c4b2813502ba 0x16ec70c81271376 0x532018c03d1166))))) (q (q (q (q (w 0x145c4cb8a93195e 0x2240f7888f1762 0x16ec09389bb01fa 0x62401e80311166) (w 0x25944598e190712 0xa402d8fca8063 0x5c4d880310272 0xf5a00bc9a5007a)) (q (w 0xc608c81bf0c4a 0xc201cc12307c5 0x1fc29a82210286 0x28c0ef408998f2) (w 0x8bc5a586850012 0x2ec1f18043196e 0x31e42a28283025a 0x4640448031000e))) (q (q (w 0x547e58535002a 0x22cc4d289b10052 0x1e01e8017002a 0x1a00bc36b0c7d) (w 0x28440c340078076 0x10e01e89ba8063 0x226003842f12c9 0x198c32880eb0fa1)) (q (w 0x1df451a80db100a 0x13ec2d18e2d1a9a 0x271c35b856d0b7e 0x25944a780cd1376) (w 0x21c0a94097807a 0xeac19e88530246 0x253c04b89c3047a 0x21e04480071166)))) (q (q (q (w 0x2dc401800f1385 0x25944a781b30b46 0x15b40448087138e 0x1b12007c03b000e) (w 0x32bc29e40878342 0x47c0a5814704d2 0x2f544a788cf0376 0x15b428388b3085e)) (q (w 0x2832044c6b7000e 0x29f451a877d197a 0x271c4dd81b309f6 0x15b44b280891306) (w 0xec01e800f000e 0x22600a88b2801f 0x126c1a183710705 0x36cc4fe877d1a8e))) (q (q (w 0x1adc2b681a71bbe 0x63c4e389bb0166 0x25e01e83270216 0x6fc6528c3d0c6d) (w 0x253c1d28fcb0232 0xefc0038089012e 0x26c401d800f002a 0x46c01c40078076)) (q (w 0x24c0ad8431009e 0x14b427883b10442 0xf401d89ba801f 0x34dc215848e8073) (w 0x31e46ff801107c6 0x149427885290382 0x13e3108011807a 0x3a044ca5f000d)))))) (q (q (q (q (q (w 0x884008400f8046 0x26404481708047 0x25e01280068113 0x1de041807707c5) (w 0x20e0d782e71615 0x4aa011c5850045 0x13c429486211c4e 0x4642bb86428133)) (q (w 0x28e29a86f703b2 0x4e400380230219 0x27c43d380828047 0x22540808335111e) (w 0x378c3458623044a 0x446ff89c307c6 0x14940278c790382 0xe4408680230b0a))) (q (q (w 0x1c27885290272 0x2c2a011c0070cfe 0x1ea41ae87731986 0x34c523879110d2) (w 0x37d43a98ba106d2 0x271c193818f01e6 0x1da027c107132e 0x1cca03bcc790b0a)) (q (w 0x13c60587350062 0x167403b888f035e 0x271c193818f000e 0x4341c88023132e) (w 0xc601c80890272 0x1f9c40f835701c9 0x1adc0bf84611742 0x602027c3f70276)))) (q (q (q (w 0x1ec43cc89f5052a 0xc52041c87110d2 0xcd472580f303e6 0x20c0c387910ec2) (w 0x1adc003859d009e 0x1ac1c889c7031e 0x8c4cb8031064e 0x2c52011c0390112)) (q (w 0x61a018ca4b19b6 0x16743c8879910e2 0x13e193818f000e 0xec011809712c9) (w 0x161429480208047 0x31ec5ba40218382 0x373c6f540978796 0x25c44784e30cea))) (q (q (w 0x260c2c285c906ae 0x7046468965019a 0x253c010899700b6 0x9c0244097800e) (w 0xcc79a82410cda 0x39c04b838919e6 0x70402d802101e6 0x1c09985850272)) (q (w 0xdac1214021929e 0x25940668021119e 0x8c01d894f191a 0x184c4cb40218112) (w 0x8e37b80a309b2 0x2c2c6bc80610971 0x6bc3d8873d1a0a 0xce32786c2804f))))) (q (q (q (q (w 0x218c43887a307ea 0x322c07980270fce 0x253c4478391009e 0x184c1fb805b00ee) (w 0x25942c28011132e 0x224003859d0046 0x8430580390d6e 0x272008c983138e)) (q (w 0x90c4a788cf0272 0x944b281a506d6 0x4e40038011119e 0x2692008c03b0112) (w 0x4a008c0110076 0x4bc191840f1762 0x4c1ab863e8027 0xe400384bd0206))) (q (q (w 0x4445986b709f6 0x265c513808a8027 0x217452e8b4f1166 0x4c467836b1646) (w 0x2594003859d038e 0x4427d88b3002a 0x5c46740138072 0x31bc1898328802f)) (q (w 0x27c45088e4b066a 0xc6c63740218722 0x27c45088afb066a 0xcd42f58c6e8047) (w 0x9e4f88a1115f6 0xf1c3bd821305d1 0x3bec77290210f3a 0x9c3d388570fba)))) (q (q (q (w 0xe4408580390586 0x15c42b984fb0d6e 0x2c6a024c01108fe 0x177a027c5e30bc2) (w 0x1cb44388e5f0f32 0x3bec019804f1e06 0x42c2df802710ae 0x13ec01c86b70722)) (q (w 0x1142027c01108fe 0x4fc75984d70836 0x13c024405b9816 0x32e45798cd08093) (w 0x34e42ab8178809f 0xc240e084f1094e 0xfdc77e4061911e 0x6bc03084d7132e))) (q (q (w 0xd5c810804f1616 0x4e47e580070b3a 0x1e9c23f85710ae6 0x8c42b80330f7e) (w 0x260c02489c30756 0x1adc0858391138e 0x18601c80110026 0xf1c109804f05d1)) (q (w 0xe44008810b0d6e 0xfdc02d40778ef6 0x18402786171616 0x11c43dd80772042) (w 0xcc77d87cf0f3a 0x1e9c42b87330f7e 0x1244e183ab0046 0xe4423f85730ae2))))))) (q (q (q (q (q (q (w 0xe4003859d0216 0x4435b8983138e 0x48c7e140238026 0x352024c0d10676) (w 0x342024c0490006 0x124325812d0172 0x4e47e58023129e 0x944b240138026)) (q (w 0x212009c0070026 0x33745de40239bc2 0xce35b80331df6 0x215c0228509004d) (w 0x8c4e1860f0066 0x15942b885b51b9e 0x260c01c86d51e06 0x544b283910d6e))) (q (q (w 0x44009894f1166 0x1c4cb84f1119e 0xffc07b845c8047 0x292c4fa82950a0a) (w 0x21c443487b10f32 0x1adc4c189c70046 0x544b283910072 0x4c4a784fb1166)) (q (w 0x18c61840238022 0x1f743b4802104be 0xb6c10e8b4f0fce 0x15c43e7830704f2) (w 0x184c1c886d51e06 0x13ec35b8f6d1e5a 0x259401180750072 0x22cc4e3894f002a)))) (q (q (q (w 0x864c180110026 0x37c07a821d1a05 0xa5464488cd061a 0x1da452589f515ce) (w 0x21a443587b10f32 0x3cb47b6802110e2 0x260c4e380230c26 0x25941c880390d6e)) (q (w 0x253c27d88b3002a 0x118a010c0110026 0x154c31081931eae 0x127c15885610d26) (w 0x23c4d180d70b5a 0x71c2ce8997144e 0x18fc01e84f71166 0x1b5478185650cbe))) (q (q (w 0xb9c42b888f1422 0xdac6f98b2305b2 0xe4427d802102d2 0x1adc2838007129e) (w 0x259400880130072 0x114a010c8b3002a 0x1eac2b88aed0eba 0xf3423a86d5057e)) (q (w 0xe241e68a6515b6 0xc9c44782e70676 0x5a011c051019a 0x3db4011817704d2) (w 0x40c0a3861307ee 0x13ec7a781c7023e 0x544b286b70042 0x4401c80071166))))) (q (q (q (q (w 0x57a00bc9c70026 0x373c69c815711ae 0x5ec0b086068043 0xbdc15680d502b2) (w 0x197c6fd8dcf0042 0x104c781888f0aca 0x13c40418b7508fe 0x4340e0801901da)) (q (w 0x141c00383910d6e 0x42c09c89c70026 0x660088017129e 0x1174147862516ad) (w 0x276c3f980f30f32 0x1c37b810b138e 0x3cc18240218232 0x38ec19a87911f3e))) (q (q (w 0x16fc3078fed044a 0x2cfa011c4fb0216 0x8c4e186210cd6 0x15c43e383011b9e) (w 0x4c00880210aca 0x1bdc4a78017138e 0xe400c89650d6e 0x8601e800709e2)) (q (w 0x8e08c86f716ad 0x105420d80310f21 0xfdc0798b8b08ba 0xa3c4cb861300d6) (w 0x8c1c486250042 0x42c4e380130072 0x1c00c8965129e 0x3f2c00b801109f6)))) (q (q (q (w 0x30da00cc0170272 0x284452089d91dea 0x1e9c3d4870d13da 0xf3407980e70212) (w 0x1adc27d82e716ea 0x3cc784818a8043 0xd7439e8ae70ede 0x27641a6887110d6)) (q (w 0x34e2013c6b7010e 0x101c0bc8fc303b6 0x3541da81728063 0x38fc1598fc28067) (w 0x2c4015864b0ce2 0x159401980311b9e 0x271c010888f004e 0x3f2c0e080cd1306))) (q (q (w 0x13c401289650272 0x280c0a0402b800e 0xc402b8df48063 0x1cd47848df48063) (w 0x32f40188e5f1482 0x5fc1c9838d141a 0xc601c80110d6e 0x1ac7b684d70655)) (q (w 0x15cc2b889970c26 0xc401080270056 0x33427d86b702fe 0x5c00c802512ca) (w 0x167400989c71306 0xec0088039000e 0x1c1c3a780d2800f 0x4e00384248023)))))) (q (q (q (q (q (w 0x5e17c82ef01f5 0x664d280ab1165 0x357444781210249 0x18341fb8115100a) (w 0x22cc0218019132e 0x1bac28e4019934a 0x644d8852d001e 0x17744e788b3134a)) (q (w 0x1084009400f800e 0x33743b9876b1bea 0xf2200cc5bf13ea 0x4a010c35d0716) (w 0x643b5880519d6 0x6cc01085bf1abe 0x48c050802e8027 0xfc423286770c82))) (q (q (w 0x132c51885470f46 0x20242d18e1d098e 0x208c4148a4b13be 0x66003807f0366) (w 0x1192009cd790025 0x38241f885e51872 0x131c51886b90f46 0x33742d18e1d19d6)) (q (w 0x292c4fa89df1012 0x16fc00987a90f5e 0x4e00384430366 0x28c43d185cb1371) (w 0x1c4ef89f51496 0x9e1c78366804b 0x168c70e84cb0049 0x2a439e880d004b)))) (q (q (q (w 0x1dcc0798df51566 0x6cc01080270ede 0x2acc054402b9af2 0xac39a80f30abe) (w 0x8401387730ede 0x92015c1b31af2 0xac3d487af1012 0x1fc44780190026)) (q (w 0x63c1108c79012a 0x253c0d989a5138e 0x34e2009c043001e 0x12b44d84017802e) (w 0x1c4d289cf0026 0xfa009c00f091a 0x31e403387e109a6 0x15141fb8345132e))) (q (q (w 0x26944e781390bba 0x167402189970c1a 0x1c00780130366 0x22009c00f091a) (w 0x160c15585bd016a 0x26c44e789a50dd6 0x3c24680070026 0x48c110807a801f)) (q (w 0x5b40a38323022e 0x4e45980930376 0x47419181230901 0x107c0b140199166) (w 0x27d470440258ad6 0x1d6c3f587cb0d3e 0xc145ac850f00da 0x1e743e78c3101d2))))) (q (q (q (q (w 0x44427d80f90542 0xae012836b035a 0x70c73882210031 0x4c467802b111e) (w 0x141c021818f1362 0x24c4a789c70bba 0x273c23b800f1166 0x42009c0071166)) (q (w 0xf54115801b0ca2 0x206c55b84531cfe 0x1f8c5538eb10f8a 0x13ec1fb85050fba) (w 0x4c4cb860d0832 0x271c00780430b7e 0x83c3884011929e 0x8b428787eb13ea))) (q (q (w 0x13ec2df810f0846 0x15ac2658e9c8027 0x14c24885d68033 0x201439189e7028a) (w 0x193c5fe84d1101a 0x37453987210e9e 0x6cc1b483c10f96 0x122402c401b871e)) (q (w 0xae32787b50d96 0x6c00982a11d41 0x7946ef85bf1b1a 0x6cc08580e701e6) (w 0x4e27d8f510ad6 0x4020801f002d 0x4c44788fd037a 0x271c0c78f510aca)))) (q (q (q (w 0x3c446784fb139e 0x44021894f001e 0x8845c04013800e 0x1c01e89cf0dd6) (w 0x4c4d8858b0382 0x273c28380f1119e 0x1c00780110272 0x440858043027a)) (q (w 0xa007c00f129e 0x31cc4594003876e 0x1c00789cf0023 0x3c06089ce8027) (w 0x3f42464017800e 0x273c00180170246 0xe0038013001e 0x4b411b80e30519))) (q (q (w 0x4bc06885b307c6 0x22cc4d289cf018a 0x3574447400f800e 0x1c4411c8805011a) (w 0xfdc007835701aa 0x22cc67e89971376 0x273c4d284bf1362 0xf400380031386)) (q (w 0x8fc1a78054801f 0x50c13a828d1a1e 0x159404683090472 0x20146ae85a3111e) (w 0xdac0d683f70e22 0x26c44cb800f119e 0x26ec1d584bf19fa 0x26944e780031386))))))))) (q (q (q (q (q (q (q (w 0x3e01e80071166 0xadc687809f0a41 0x4e467e85450b2e 0xc4e184bf001e) (w 0x123400389cf134a 0xf0c232400f801e 0x17e42d18413100a 0x6b41b585650e62)) (q (w 0xecc4678d0f150a 0x24c11c8143001a 0x19a41d5800f1166 0x1c4e780031386) (w 0x70c6d28f3c801b 0x20146ae888f011a 0x265c29e8b4f1496 0x167428388b31376))) (q (q (w 0x3401e800f09f6 0x203468f8802801b 0x223c1c48d8c8027 0x10b4004800105aa) (w 0x131c349865912a6 0x271c22180130b52 0x233c2ce81390a82 0x141c07380f301e2)) (q (w 0x19a40d984fb0216 0x1c01e89cf1386 0x2d3c15484708027 0x4a00bc1b304fa) (w 0x8dc5d980fb08da 0x3c446789cf0cd2 0x5c4cb83df0aca 0x6cc6ef8f510ad6)))) (q (q (q (w 0x3c00684fb0216 0x63c4e389bb129e 0x1c01e80031386 0xc18b89c2801b) (w 0x1c00689b1139e 0x273c17889c2801b 0xec0038003001a 0x3600389ce8007)) (q (w 0x1bb4110813717b9 0x3241ec400f8a6a 0x14d437683ad0bfe 0x4e0018965001a) (w 0x34001800f12c9 0x27b45bb89da801f 0x3c4cb8b4f0fba 0x13ec00189651376))) (q (q (w 0x2694085803d001a 0x253c001817d0026 0x53c376804a801f 0x344b2800f07da) (w 0x542001c03b0006 0x1c34f82251ada 0x87403e400f8006 0x29ca009c003071e)) (q (w 0x1b1c35c80178b22 0x27d4404864f06c2 0xb9c3d487af1992 0x6b453e836b19f2) (w 0x1e4048401b8006 0xb9c69f401f89ea 0x35e400b402f8006 0x377c0f28bfd004e))))) (q (q (q (q (w 0x1cec3d7810b0366 0x171200bc73d101a 0x6f407780911102 0xc67f88002804f) (w 0xa2002c005139d 0xce01e80031c16 0xc01480171fbd 0xcc4e24017807a)) (q (w 0xce00389b312a2 0xc01e80291361 0x3454488b28053 0xa44d288b31526) (w 0x5544ef88228073 0x377c00c866714e6 0x3fca00cc0070006 0x210400c8c3107fe))) (q (q (w 0xc401084bb0ede 0xc0da8bd314fa 0x23c27a80908033 0x32843ea80f4807f) (w 0x1e9c3d489f113ce 0x16fc112822d0032 0x5e200cc00309f6 0x3da022ca15093e)) (q (w 0x168c51a880d1e8a 0x22024c00309f6 0x1f2c5428673009a 0x3c54618404b8712) (w 0x3abc4f88763008e 0x13443d387ab0f3a 0x15ac0258bb7079a 0x19a431080490ace)))) (q (q (q (w 0x6d453e80191386 0x5a401f888f05ce 0x22cc4c189bb138e 0x59200cc03d0006) (w 0x29f400980250056 0xc0d6836b0222 0x13d41038cde804b 0x13841e9402b807a)) (q (w 0xae01582d9055a 0x70c01289c30cd2 0x4c00d888f011e 0x6446781ad06d6) (w 0x22cc4dd8983138e 0xe44b28997007a 0x66006894f1362 0x1da40fc805d04b1))) (q (q (w 0x28d44068c31065a 0x1dbc37185650b46 0x345401880210712 0xb9c3348983138e) (w 0xfc44781b514fa 0xf400189bb09f6 0x30c402583308043 0x159c2b58eaf0696)) (q (w 0xa2c2d185cb07fe 0x292c4fa89df1012 0x1e9c3d487af13e2 0x223c0da8a7d0042) (w 0x182c4c189c7007e 0x26ec30789c30cd2 0xaa010c03d0006 0x6c447808f0386)))))) (q (q (q (q (q (w 0x233c0d6836b0026 0x183c4e186690042 0x260c4e388b30032 0xe44b289971376) (w 0xc006894f1362 0x1e42bd4013807a 0x1fcc0ab828b1bce 0x361c01a84c70fce)) (q (w 0x7942b2888f0b52 0x3d4400b80a70a82 0x4e40d9810b091a 0xe428384fb0026) (w 0x260c4e38965132e 0xc006894f1362 0xc0348e1e8027 0x40bb8026802f))) (q (q (w 0x223c0da80168003 0xfdc4b28c790002 0x3445989bb0c26 0x18fa00bc003007a) (w 0x355c3ce86b909fa 0x1ea43e088051fca 0x6b41b5827d0e22 0x271c4b28017119e)) (q (w 0x184c1fb894f1306 0x269401e80031376 0x5e00989b10052 0x26c0228d5101a9) (w 0x10407084ef0033 0x361a000c1c30002 0x233c00088b30366 0x2d9466e888f00e2)))) (q (q (q (w 0x1f1440288611d4a 0x1f8c5258a9b0f62 0x184c00b828b0fce 0x25944a7801307ee) (w 0x26c44dd8983138e 0x601e8003001a 0x3400080290021 0xaf45e08d5e8023)) (q (w 0x2f4c68a835d04fe 0xc53e806505ce 0x4a40cb4013800e 0x6f4005803702ae) (w 0x2e00183b9003e 0x3cc66e81cb04bd 0x1ea43d589f50ec6 0x223c03282e70026))) (q (q (w 0x260c4e389c30016 0x31cc4598a7d064e 0xf400189bb019a 0x2d6440481948017) (w 0x41408480f30ece 0x9fc15e802f04be 0xb9c5e98d1506ba 0x4e003800300ca)) (q (w 0x5e00f81bd0031 0x1ebc38988090e81 0x5c44780130f56 0x2a143398009090e) (w 0x271c00586690c42 0x22cc53e83271306 0x33c4dd80cd18e6 0x2e01e80030772))))) (q (q (q (q (w 0x36042b284130f0d 0x183c4e184fb1a1e 0x123406683b90016 0x26c40008c731166) (w 0x25944cb80111376 0x2e01e8003001a 0x31cc2388eb31165 0x3a9479485a30ace)) (q (w 0x1f8c52587c5100a 0x271c008828b04fa 0x259400080cd1306 0x2c4dd861307ee) (w 0xf4001800d1362 0x19417380a48003 0x11dc459855b111e 0x233c4e1860f044a))) (q (q (w 0x26ec25686eb19fa 0x253c01e80030a52 0x344cb800112ca 0xa041238c1e8017) (w 0x160c6a18099053a 0xc0008529001a 0x7a005c9970016 0x223c0eb858b0082)) (q (w 0x3c4467816716ea 0x265c23b88b30216 0x2fbc001894f134a 0x344b280010016) (w 0x32dc27c863c8017 0x16f400480bb11be 0x2c22182ab0bfe 0x3400086eb0b06)))) (q (q (q (w 0x34ea004c03d0006 0x1e4c363864f001e 0x27c455389f516fa 0x260c4e387a70f52) (w 0x3f2a007c03d1376 0x3c67c888f03d2 0x253c00488cf06d6 0x2c30983f712ca)) (q (w 0x437585831376 0x2601e8003001a 0x104445980810919 0x2600680010012) (w 0x162c0168d231b9d 0x244d2896503a6 0x34375894f0016 0x223a007c0030002))) (q (q (w 0x59c0858b750196 0x44b2800f1166 0x2c00489a50886 0x204001800d129e) (w 0x1b72007c00d0002 0x1bac00e869508b2 0x270c3d48cad0cd2 0x2cf459a87110c9a)) (q (w 0x13ec00788cf06d6 0x2c1fb8009134a 0x400689bb12ca 0x1ba000c03d0006) (w 0x27b475882dd01e6 0x6c43998b8f13e2 0x42c27d8fdf00ca 0xec00040098006))))))) (q (q (q (q (w 0xa2005c0150003 0x17c45989a50942 0x3e00580010886 0xc2c1248a2f01b1) (w 0x223c03983ad11a6 0x8942ee83270012 0x183c11689c7139e 0x3c02185bf09f6)) (q (w 0x4221805f1166 0x2600580070006 0x273c376814913c9 0x3e003800103b2) (w 0x26c44e783ad0045 0x4221805f0012 0x17c459848d000e 0x2600580010886))) (q (q (w 0x1c221805f139d 0x5bc4e140118002 0x110c02f80090022 0x2c0b840098002) (w 0x266400280328023 0x1c0088009064e 0x4642698dbc800b 0x3c427d88cf02d6)) (q (w 0xa41fb861300d6 0x2402189971362 0xc00080050022 0x87c00640058076) (w 0x131c00740078002 0x26942a18fcb0656 0x265c309806b000e 0x4400280090086)))) (q (q (w 0xe01d80030016 0xe9c78786ed03d9 0x4006894f1882 0x123400081190006) (w 0x3b0022 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h42 h44 h46 h58 h59 h62 h64 h79 h92 h120 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1735,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z178,Z3904,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1898 101),(R u120 Z2893 120)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u120 Z1223 120),(R u57 Z2076 57),Z3320⟩,⟨⟨(R u79 Z753 79),Z4093,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1543,Z2413,Z3560⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3784,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z943,Z1784,(R u120 Z2679 120)⟩,⟨⟨Z291,Z3926,Z291,Z291⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z545 79),Z4034,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u105 105) u123 123),Z3388⟩,⟨⟨(R u79 Z776 79),Z4127,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1583,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1817,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z374,Z3947,Z374,Z374⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u62 Z3167 62)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4053,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1447,(R Z2272 u106 106),Z3445⟩,⟨⟨(R u79 Z807 79),Z4149,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1608,Z2511,Z3653⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,(R Z1015 u28 28),Z1865,Z2823⟩,⟨⟨(R u65 Z443 65),Z3988,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,Z2046,(R Z3261 u125 125)⟩,⟨⟨Z654,Z4073,Z654,Z654⟩,(R u62 Z1510 62),(R (R Z2380 u106 106) u126 126),Z3509⟩,⟨Z823,(R Z1658 u92 92),Z2600,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1757,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z182,Z3909,Z182,Z182⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R u120 Z2902 120)⟩,⟨⟨Z521,Z4019,Z521,Z521⟩,(R u120 Z1227 120),Z2188,Z3325⟩,⟨⟨(R u79 Z760 79),Z4102,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1553,(R u79 Z2417 79),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,Z953,Z1791,Z2683⟩,⟨⟨Z300,Z3931,Z300,Z300⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u79 Z550 79),Z4038,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1352,Z2254,Z3422⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,(R u79 Z1587 79),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R u65 Z127 65),(R u65 Z127 65)⟩,Z986,Z1824,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,(R u85 Z1159 85),Z2016,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨(R Z613 u74 74),Z4058,(R Z613 u74 74),(R Z613 u74 74)⟩,(R u21 Z1461 21),(R u37 Z2287 37),Z3470⟩,⟨⟨(R u79 Z811 79),(R Z4157 u60 60),(R u79 Z811 79),(R u79 Z811 79)⟩,(R (R Z1629 u28 28) u64 64),Z2551,Z3660⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,Z1022,Z1869,(R u120 Z2837 120)⟩,⟨⟨(R u42 (R u10 Z466 10) 42),Z3994,(R u42 (R u10 Z466 10) 42),(R u42 (R u10 Z466 10) 42)⟩,(R Z1205 u56 56),Z2050,Z3297⟩,⟨⟨Z671,Z4079,Z671,Z671⟩,(R u62 Z1515 62),Z2385,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),Z2610,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R Z1763 u106 106),Z2657⟩,⟨⟨Z186,Z3917,Z186,Z186⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u120 Z2907 120)⟩,⟨⟨(R Z533 u15 15),Z4024,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨⟨(R u79 Z765 79),Z4107,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1560,(R u79 Z2424 79),Z3574⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,Z959,Z1800,Z2688⟩,⟨⟨(R u79 Z335 79),Z3935,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u122 Z3090 122)⟩,⟨⟨(R u79 Z556 79),Z4043,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1364 u28 28) u59 59),Z2258,Z3428⟩,⟨⟨Z795,(R Z4138 u60 60),Z795,Z795⟩,Z1592,Z2473,Z3619⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z992,(R Z1840 u44 44),(R u62 Z2771 62)⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u85 Z1169 85),Z2026,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4064,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R u85 Z1481 85),(R u101 Z2304 101),Z3491⟩,⟨Z815,Z1640,(R Z2562 u58 58),Z3668⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120)⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z4000,(R u42 (R u10 Z472 10) 42),(R u42 (R u10 Z472 10) 42)⟩,(R u120 Z1215 120),(R u120 Z2054 120),(R u120 Z3307 120)⟩,⟨⟨Z701,Z4085,Z701,Z701⟩,(R u62 Z1520 62),Z2394,Z3522⟩,⟨Z894,Z1712,(R Z2618 u59 59),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3778,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z934,Z1773,(R u120 Z2674 120)⟩,⟨⟨Z287,Z3922,Z287,Z287⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R u120 Z2911 120)⟩,⟨⟨Z541,Z4028,Z541,Z541⟩,Z1288,Z2205,Z3341⟩,⟨⟨(R u79 Z772 79),Z4113,(R u79 Z772 79),(R u79 Z772 79)⟩,(R Z1577 u15 15),(R u79 Z2428 79),Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1811,(R u120 Z2692 120)⟩,⟨⟨(R Z349 u69 69),Z3943,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2268,Z3436⟩,⟨⟨(R Z799 u15 15),Z4143,(R Z799 u15 15),(R Z799 u15 15)⟩,(R u79 Z1598 79),Z2485,Z3644⟩⟩,⟨⟨⟨Z150,Z3874,Z150,Z150⟩,(R Z1010 u28 28),Z1848,(R u120 Z2795 120)⟩,⟨⟨Z406,Z3984,Z406,Z406⟩,Z1182,Z2042,Z3247⟩,⟨⟨(R u79 Z647 79),Z4069,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1501,Z2370,Z3501⟩,⟨Z819,(R Z1654 u92 92),(R Z2567 u58 58),Z3691⟩⟩,⟨⟨⟨Z174,Z3900,Z174,Z174⟩,(R u21 Z1044 21),(R u101 Z1892 101),(R u120 Z2887 120)⟩,⟨⟨(R u42 (R u10 Z477 10) 42),Z4004,(R u42 (R u10 Z477 10) 42),(R u42 (R u10 Z477 10) 42)⟩,Z1219,Z2059,(R Z3313 u126 126)⟩,⟨⟨(R Z720 u74 74),Z4089,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1532,(R Z2408 u15 15),Z3547⟩,⟨Z899,(R u42 Z1727 42),Z2627,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z1750,(R Z2643 u113 113)⟩,⟨⟨Z179,Z3905,Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z1901 101),(R u120 Z2895 120)⟩,⟨⟨Z515,Z4016,Z515,Z515⟩,(R u120 Z1224 120),(R u57 Z2080 57),Z3321⟩,⟨⟨(R u79 Z755 79),(R Z4097 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z1548 u126 126),Z2414,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,Z1785,(R u120 Z2680 120)⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,(R u85 Z1105 85),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z546,Z4035,Z546,Z546⟩,(R u122 Z1332 122),(R (R Z2220 u105 105) u123 123),Z3399⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,Z1584,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,Z1818,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z377,Z3949,Z377,Z377⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z600,Z4055,Z600,Z600⟩,(R u21 Z1449 21),(R Z2273 u106 106),Z3447⟩,⟨⟨(R u79 Z808 79),(R Z4151 u60 60),(R u79 Z808 79),(R u79 Z808 79)⟩,Z1609,Z2541,Z3654⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,Z1016,Z1866,Z2824⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3989,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,Z1194,(R u120 Z2047 120),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u79 Z656 79),Z4074,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1511,(R (R Z2381 u106 106) u126 126),Z3510⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2601,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R Z1759 u106 106),Z2647⟩,⟨⟨Z183,Z3911,Z183,Z183⟩,(R u85 Z1073 85),(R u37 Z1908 37),(R u120 Z2903 120)⟩,⟨⟨Z522,Z4020,Z522,Z522⟩,(R u120 Z1228 120),(R (R Z2191 u44 44) u59 59),Z3326⟩,⟨⟨(R u79 Z761 79),Z4104,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1554,(R u79 Z2418 79),Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1796,(R u120 Z2684 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3932,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u79 Z551 79),Z4040,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1353,Z2255,Z3424⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,Z1588,Z2464,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3840,(R u65 Z128 65),(R u65 Z128 65)⟩,Z988,Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z388,Z3954,Z388,Z388⟩,(R u85 Z1166 85),Z2020,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4059,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,(R u21 Z1462 21),(R u37 Z2290 37),Z3471⟩,⟨⟨(R u79 Z812 79),Z4160,(R u79 Z812 79),(R u79 Z812 79)⟩,(R Z1630 u64 64),Z2553,Z3661⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,Z1034,Z1870,(R u120 Z2838 120)⟩,⟨⟨(R u42 (R u10 Z469 10) 42),Z3997,(R u42 (R u10 Z469 10) 42),(R u42 (R u10 Z469 10) 42)⟩,(R Z1206 u56 56),(R u120 Z2051 120),(R u120 Z3298 120)⟩,⟨⟨(R u10 Z677 10),Z4080,(R u10 Z677 10),(R u10 Z677 10)⟩,(R u62 Z1516 62),Z2387,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),Z2613,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,Z1765,Z2663⟩,⟨⟨Z187,Z3918,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨(R Z534 u15 15),Z4025,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u57 Z1248 57),(R Z2196 u59 59),Z3333⟩,⟨⟨(R u79 Z766 79),Z4108,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1562,Z2425,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1801,Z2689⟩,⟨⟨(R u79 Z343 79),(R Z3937 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,(R u37 Z1972 37),(R u122 Z3092 122)⟩,⟨⟨(R u79 Z557 79),Z4044,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1365 u28 28) u59 59),Z2259,Z3432⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,(R u79 Z1595 79),Z2482,Z3620⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,Z996,(R Z1842 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z403,Z3981,Z403,Z403⟩,(R u85 Z1170 85),Z2029,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4065,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u85 Z1487 85),(R u101 Z2311 101),Z3495⟩,⟨Z816,Z1641,(R Z2563 u58 58),Z3670⟩⟩,⟨⟨⟨Z165,Z3895,Z165,Z165⟩,(R Z1039 u92 92),(R u101 Z1889 101),Z2849⟩,⟨⟨(R u42 (R u10 Z474 10) 42),Z4001,(R u42 (R u10 Z474 10) 42),(R u42 (R u10 Z474 10) 42)⟩,Z1216,Z2055,(R u120 Z3308 120)⟩,⟨⟨Z705,Z4086,Z705,Z705⟩,Z1521,Z2399,Z3524⟩,⟨Z896,(R u42 Z1723 42),(R Z2619 u59 59),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,Z1774,Z2675⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z542,Z4029,Z542,Z542⟩,(R u10 Z1294 10),Z2214,Z3351⟩,⟨⟨(R u79 Z773 79),Z4124,(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1579 u15 15),Z2429,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1813,Z2693⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u10 Z566 10),Z4050,(R u10 Z566 10),(R u10 Z566 10)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2269,Z3437⟩,⟨⟨(R u79 Z804 79),(R Z4145 u60 60),(R u79 Z804 79),(R u79 Z804 79)⟩,(R u79 Z1599 79),Z2486,Z3645⟩⟩,⟨⟨⟨Z151,Z3875,Z151,Z151⟩,(R Z1011 u28 28),Z1849,Z2798⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3985,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1187,(R u120 Z2043 120),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u79 Z648 79),Z4070,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1503,(R (R Z2376 u106 106) u126 126),Z3505⟩,⟨Z820,(R Z1655 u92 92),(R Z2590 u113 113),Z3696⟩⟩,⟨⟨⟨Z175,Z3901,Z175,Z175⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u120 Z2888 120)⟩,⟨⟨(R u42 (R u10 Z478 10) 42),Z4007,(R u42 (R u10 Z478 10) 42),(R u42 (R u10 Z478 10) 42)⟩,Z1220,(R u57 (R u42 Z2067 42) 57),Z3317⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,Z1537,Z2409,Z3550⟩,⟨Z901,Z1728,Z2630,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1751,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z180,Z3906,Z180,Z180⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1225,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3322⟩,⟨⟨(R u79 Z756 79),(R Z4098 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,(R Z1550 u126 126),(R u79 Z2415 79),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,Z1787,Z2681⟩,⟨⟨(R Z296 u69 69),Z3928,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),Z1958,(R u57 Z2928 57)⟩,⟨⟨Z547,Z4036,Z547,Z547⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),(R Z2221 u123 123),Z3412⟩,⟨⟨Z789,(R Z4130 u60 60),Z789,Z789⟩,(R u79 Z1585 79),(R (R Z2459 u46 46) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,Z983,Z1819,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z378,Z3951,Z378,Z378⟩,(R u85 Z1156 85),Z2009,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,(R u21 Z1452 21),(R Z2275 u106 106),Z3449⟩,⟨⟨(R u79 Z809 79),Z4153,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1614,Z2547,Z3656⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z1018,Z1867,(R Z2829 u56 56)⟩,⟨⟨(R u10 Z460 10),Z3991,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1196,Z2048,(R u120 Z3295 120)⟩,⟨⟨(R u79 Z657 79),(R Z4076 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u62 Z1513 62),Z2382,Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2604,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R Z1760 u106 106),Z2650⟩,⟨⟨Z184,Z3913,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1909 37),(R u120 Z2905 120)⟩,⟨⟨Z528,Z4021,Z528,Z528⟩,Z1229,(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨⟨(R u79 Z762 79),Z4105,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1557,Z2420,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,Z1797,(R u120 Z2685 120)⟩,⟨⟨(R u79 Z331 79),Z3933,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1110 85),(R u37 Z1969 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z554,Z4041,Z554,Z554⟩,Z1358,Z2256,Z3425⟩,⟨⟨Z793,Z4135,Z793,Z793⟩,(R u79 Z1589 79),Z2467,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,Z1831,Z2753⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R u85 Z1167 85),Z2022,Z3211⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4060,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1470,(R u37 Z2291 37),Z3473⟩,⟨⟨(R u79 Z813 79),Z4161,(R u79 Z813 79),(R u79 Z813 79)⟩,(R (R Z1631 u28 28) u64 64),Z2554,Z3663⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,(R Z1036 u92 92),(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨(R u10 Z470 10),Z3998,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1213,Z2052,(R u120 Z3299 120)⟩,⟨⟨(R u10 Z683 10),Z4083,(R u10 Z683 10),(R u10 Z683 10)⟩,(R u62 Z1518 62),Z2388,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,Z1770,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z191,Z3920,Z191,Z191⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨⟨(R Z538 u15 15),Z4026,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u57 Z1251 57),Z2201,Z3337⟩,⟨⟨(R u79 Z770 79),Z4109,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1566,(R u79 Z2426 79),Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1808,(R u120 Z2690 120)⟩,⟨⟨(R u79 Z344 79),Z3939,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,(R u101 Z1985 101),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,(R (R Z1366 u28 28) u59 59),Z2266,Z3433⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,(R u79 Z1596 79),Z2483,Z3632⟩⟩,⟨⟨⟨Z148,Z3868,Z148,Z148⟩,Z1005,(R Z1843 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z404,Z3982,Z404,Z404⟩,(R u85 Z1171 85),(R Z2034 u56 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4066,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3496⟩,⟨Z817,Z1647,(R Z2565 u58 58),Z3689⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,(R Z1040 u92 92),(R u101 Z1890 101),Z2850⟩,⟨⟨(R u42 (R u10 Z475 10) 42),Z4002,(R u42 (R u10 Z475 10) 42),(R u42 (R u10 Z475 10) 42)⟩,(R u120 Z1217 120),(R u120 Z2056 120),Z3309⟩,⟨⟨(R Z718 u74 74),Z4087,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1527,(R Z2404 u15 15),Z3525⟩,⟨Z897,Z1724,(R Z2620 u59 59),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,Z941,Z1775,Z2677⟩,⟨⟨Z289,Z3924,Z289,Z289⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z543 79),(R Z4031 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u10 Z1296 10),(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨⟨(R u79 Z774 79),Z4125,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1580,Z2435,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,Z1814,Z2697⟩,⟨⟨Z370,Z3945,Z370,Z370⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨⟨(R u10 Z567 10),Z4051,(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2270 u106 106),Z3439⟩,⟨⟨(R u79 Z805 79),Z4147,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1601,Z2487,Z3651⟩⟩,⟨⟨⟨Z153,Z3876,Z153,Z153⟩,(R Z1013 u28 28),Z1853,(R Z2804 u126 126)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3986,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1188,Z2044,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z650,Z4071,Z650,Z650⟩,(R u62 Z1504 62),(R (R Z2378 u106 106) u126 126),Z3506⟩,⟨Z821,Z1656,Z2594,Z3707⟩⟩,⟨⟨⟨Z176,Z3902,Z176,Z176⟩,(R u21 Z1057 21),(R u101 Z1895 101),(R u120 Z2889 120)⟩,⟨⟨(R u42 (R u10 Z479 10) 42),(R Z4011 u60 60),(R u42 (R u10 Z479 10) 42),(R u42 (R u10 Z479 10) 42)⟩,(R u120 Z1221 120),(R u57 (R u42 Z2070 42) 57),Z3318⟩,⟨⟨(R Z723 u74 74),Z4091,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1538,Z2411,Z3551⟩,⟨Z903,(R u42 Z1729 42),Z2639,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1754,(R Z2645 u123 123)⟩,⟨⟨Z181,Z3908,Z181,Z181⟩,(R u85 Z1066 85),Z1905,(R u120 Z2900 120)⟩,⟨⟨Z520,Z4018,Z520,Z520⟩,(R u120 Z1226 120),Z2170,Z3323⟩,⟨⟨(R u79 Z757 79),Z4101,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z1551 u126 126),Z2416,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1788,Z2682⟩,⟨⟨(R Z298 u69 69),Z3930,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z548,Z4037,Z548,Z548⟩,Z1341,(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨⟨Z790,Z4132,Z790,Z790⟩,Z1586,(R (R Z2460 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,Z985,Z1821,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z379,Z3952,Z379,Z379⟩,(R u85 Z1157 85),Z2011,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4057,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R u21 Z1458 21),Z2276,Z3458⟩,⟨⟨(R u79 Z810 79),(R Z4156 u60 60),(R u79 Z810 79),(R u79 Z810 79)⟩,(R (R Z1628 u28 28) u64 64),Z2548,Z3658⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,Z1021,Z1868,(R Z2830 u56 56)⟩,⟨⟨(R u42 (R u10 Z463 10) 42),Z3993,(R u42 (R u10 Z463 10) 42),(R u42 (R u10 Z463 10) 42)⟩,Z1199,(R u120 Z2049 120),Z3296⟩,⟨⟨(R Z669 u69 69),Z4078,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2383,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),Z2606,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R Z1762 u106 106),Z2651⟩,⟨⟨Z185,(R Z3915 u60 60),Z185,Z185⟩,Z1076,(R u37 Z1911 37),(R u120 Z2906 120)⟩,⟨⟨Z532,Z4022,Z532,Z532⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨⟨(R u79 Z763 79),Z4106,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1558,(R u79 Z2421 79),Z3572⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3799,(R Z87 u74 74),(R Z87 u74 74)⟩,Z957,Z1799,(R u120 Z2686 120)⟩,⟨⟨(R u79 Z334 79),Z3934,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R (R u122 (R Z2998 u106 106) 122) u126 126)⟩,⟨⟨(R u79 Z555 79),Z4042,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1363 u28 28) u59 59),Z2257,Z3427⟩,⟨⟨Z794,Z4136,Z794,Z794⟩,(R u79 Z1591 79),Z2472,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R Z1839 u44 44),(R u62 Z2770 62)⟩,⟨⟨Z401,(R Z3958 u60 60),Z401,Z401⟩,(R u85 Z1168 85),Z2024,Z3231⟩,⟨⟨(R Z616 u92 92),(R Z4062 u60 60),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1475 85),(R Z2299 u46 46),Z3488⟩,⟨⟨Z814,(R Z4166 u60 60),Z814,Z814⟩,(R (R Z1632 u28 28) u64 64),Z2560,Z3665⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,(R Z1037 u92 92),(R u37 Z1875 37),(R u120 Z2840 120)⟩,⟨⟨(R u10 Z471 10),Z3999,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1214,(R u120 Z2053 120),Z3300⟩,⟨⟨(R Z695 u46 46),Z4084,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u62 Z1519 62),Z2390,Z3521⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,Z932,Z1771,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z284,Z3921,Z284,Z284⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u120 Z2910 120)⟩,⟨⟨(R u79 Z539 79),Z4027,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1256,Z2203,Z3339⟩,⟨⟨(R u79 Z771 79),(R Z4111 u60 60),(R u79 Z771 79),(R u79 Z771 79)⟩,Z1571,(R u79 Z2427 79),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1809,(R u120 Z2691 120)⟩,⟨⟨(R u79 Z346 79),Z3941,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z562,(R Z4047 u60 60),Z562,Z562⟩,(R (R Z1388 u89 89) u92 92),Z2267,Z3434⟩,⟨⟨(R Z798 u15 15),Z4142,(R Z798 u15 15),(R Z798 u15 15)⟩,Z1597,Z2484,Z3639⟩⟩,⟨⟨⟨Z149,Z3873,Z149,Z149⟩,Z1008,(R Z1844 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,Z1180,(R Z2035 u56 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4067,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1500,Z2359,Z3500⟩,⟨Z818,(R Z1653 u92 92),(R Z2566 u58 58),Z3690⟩⟩,⟨⟨⟨Z173,Z3899,Z173,Z173⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z2858⟩,⟨⟨(R u10 Z476 10),Z4003,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u120 Z3310 120)⟩,⟨⟨(R Z719 u74 74),Z4088,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1529,(R Z2406 u15 15),Z3545⟩,⟨Z898,(R u42 Z1726 42),Z2626,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3783,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z942,Z1782,(R u120 Z2678 120)⟩,⟨⟨Z290,Z3925,Z290,Z290⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z544 79),Z4033,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u10 Z1305 10),(R Z2218 u105 105),Z3385⟩,⟨⟨(R u79 Z775 79),Z4126,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u79 Z1582 79),Z2444,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,Z1815,Z2700⟩,⟨⟨Z372,Z3946,Z372,Z372⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨⟨(R u10 Z576 10),Z4052,(R u10 Z576 10),(R u10 Z576 10)⟩,(R (R Z1393 u89 89) u123 123),(R Z2271 u106 106),Z3443⟩,⟨⟨(R u79 Z806 79),Z4148,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1606,(R u57 Z2490 57),Z3652⟩⟩,⟨⟨⟨Z155,Z3877,Z155,Z155⟩,(R Z1014 u28 28),Z1862,Z2806⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,(R u120 Z2045 120),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,(R u62 Z1507 62),(R Z2379 u126 126),Z3508⟩,⟨Z822,(R Z1657 u92 92),Z2598,Z3708⟩⟩,⟨⟨⟨Z177,Z3903,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),(R u120 Z2892 120)⟩,⟨⟨(R u10 Z480 10),(R Z4012 u60 60),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1222,(R u57 (R u42 Z2074 42) 57),Z3319⟩,⟨⟨(R u79 Z751 79),Z4092,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1540,(R u79 Z2412 79),Z3557⟩,⟨Z904,(R u42 Z1732 42),(R (R Z2641 u113 113) u123 123),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
