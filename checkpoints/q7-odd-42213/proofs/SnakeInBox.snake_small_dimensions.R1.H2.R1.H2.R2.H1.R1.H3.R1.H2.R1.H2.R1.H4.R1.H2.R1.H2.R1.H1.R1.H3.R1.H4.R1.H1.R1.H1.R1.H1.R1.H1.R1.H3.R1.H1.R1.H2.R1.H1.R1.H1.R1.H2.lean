import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2712390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (lf 35736342700049) (lf 105015911309471) (lf 66527500738601)) (node (node (lf 6198790635083801870468) (lf 100065222246416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 127556637982856) (lf 2023635)) (node (node (lf 99516071190675) (lf 14362001443) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622097) (lf 121510599237843) (lf 3187075)) (node (node (lf 118757524668552) (lf 15436636262) (lf 118757524668552) (lf 118757524668552)) (lf 4228341811) (lf 14832738461) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (lf 88255274414894044026257412) (lf 106115624304816) (lf 16712016041)) (node (node (lf 96216999387271) (lf 105563317338136) (lf 96216999387271) (lf 96216999387271)) (lf 1532077) (lf 1794255) (lf 25233924200)) (node (node (lf 7822122132367603810436) (lf 11275165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460905) (lf 8191327264458147414166) (lf 3178765)) (node (node (lf 837756402579759250) (lf 14228111444) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 14967038111) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 55531042021381) (lf 13429788191944845393964)) (node (node (lf 96766755192972) (lf 100066027552796) (lf 96766755192972) (lf 96766755192972)) (lf 90673421238059478307602444) (lf 14832738445) (lf 16846119099)) (node (node (lf 84022336846697872777953286) (lf 138550545711156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 2040025) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100906021021) (lf 59930162520133) (lf 3506497))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (lf 127005875298439) (lf 14430101703) (lf 16040911023)) (node (node (lf 29138736029715) (lf 10603749406) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 16040714383) (lf 1139548160517701820)) (node (node (lf 7895918115861830975622) (lf 116561118134336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3178789)) (node (lf 122606218076311) (lf 35738356211759) (lf 13208364209916567371846) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (lf 319523) (lf 1581121) (lf 128108608659625)) (node (node (lf 9887797121270329483268) (lf 117657408552976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 792726454291169416) (lf 647245) (lf 2056371)) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681342992) (lf 972894631594852500) (lf 3260675)) (node (node (lf 50029859676187) (lf 16644595832) (lf 50029859676187) (lf 50029859676187)) (lf 8254873627) (lf 139103053652125) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 12953551024) (lf 893035)) (node (node (lf 113810124955783) (lf 117657945423896) (lf 113810124955783) (lf 113810124955783)) (lf 1925307) (lf 1053962173398220994) (lf 136905708339416)) (node (node (lf 30238247673875) (lf 11275321384) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 14564384981) (lf 3326223)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 14899970264) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 15369609413) (lf 16980484301)) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 5436465223) (lf 8389615677)) (node (node (lf 87421443301511) (lf 13087719478) (lf 87421443301511) (lf 87421443301511)) (lf 1387137825643986964) (lf 1794139) (lf 3326235)) (node (node (lf 846763051944411276) (lf 16912449643) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557073053) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1384489) (lf 14430036103) (lf 15973843176)) (node (node (lf 46732801122323) (lf 126454441230366) (lf 46732801122323) (lf 46732801122323)) (lf 11879702671) (lf 14698586323) (lf 8523735135)) (node (node (lf 13745439023113) (lf 12885778496) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579116744491030) (lf 68725718556749) (lf 3309861)) (node (lf 999903581552459918) (lf 69823350956063) (lf 131407277777063) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (lf 29140078370853) (lf 4362592305) (lf 15638257833)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915941000) (lf 876623) (lf 1126035161941164210)) (node (node (lf 99516071190661) (lf 100066832859176) (lf 99516071190661) (lf 99516071190661)) (lf 12953460911) (lf 52232641372183) (lf 3350935)) (node (node (lf 87421711769747) (lf 1597566) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 52232909938719) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 811075) (lf 1941739)) (node (node (lf 927837191354310790) (lf 15771828248) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094042157) (lf 6241755205) (lf 8389615707)) (node (node (lf 30238247673863) (lf 13087703092) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 14564384921) (lf 3227925)) (node (node (lf 33537319477269) (lf 15301697636) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 1818840) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (lf 88859811120685952352403462) (lf 15369543813) (lf 139104127590573)) (node (node (lf 14161191059) (lf 15771861020) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 5302181903) (lf 68726792364093)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 103366241173652) (lf 8255135771) (lf 3522845)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 1062977070778040516) (lf 3162439))) (node (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (lf 26940786663433) (lf 8486466157489704943750) (lf 15973810352)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 14698569875) (lf 69826438225983)) (node (node (lf 1261021641035644936) (lf 12885934144) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1107989974220161174) (lf 14832853205) (lf 3227943)) (node (lf 18144022470673) (lf 69823216672799) (lf 9076870068535266394278) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 4362477601) (lf 16712016101)) (node (node (lf 43432789811215) (lf 10200834072) (lf 43432789811215) (lf 43432789811215)) (lf 483375) (lf 1679555) (lf 16577781975)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766673) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 102815008776339) (lf 14227955796) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150620029082) (lf 12913288357382577569822) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 1859779) (lf 1941613)) (node (node (lf 82209907356971112272592904) (lf 86871887822876) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7315234853) (lf 14832738501) (lf 8255135803)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 16711885013) (lf 3293463)) (node (node (lf 85835946946058649289785356) (lf 15301853284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3326271))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 100616656707719) (lf 1630279) (lf 69826438291503)) (node (node (lf 12013756563) (lf 92369580261406) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 14966972615) (lf 139104127525053)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 14832853147) (lf 3178785)) (node (lf 52231030431759) (lf 9298010295745849426076) (lf 1062977070777794724) (lf 3293511))) (node (node (node (lf 11342520453) (lf 3342721) (lf 11342520453) (lf 11342520453)) (lf 10920940888539839889416) (lf 15638143173) (lf 811059)) (node (node (lf 46731190509573) (lf 12214255651) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715618958) (lf 186923151433748) (lf 8523817025)) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 14832804045) (lf 3457321)) (node (lf 35736342749201) (lf 106115691405471) (lf 1908841) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (lf 10625612834976808796184) (lf 105015642808479) (lf 1621353597059760168)) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 1044953874094915720) (lf 2023603)) (node (node (lf 117108257235091) (lf 15301640227) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 121510330671253) (lf 3195139)) (node (node (lf 1269787) (lf 1925187) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 16980353181) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 12953567420) (lf 1908905)) (node (node (lf 96217938927759) (lf 10201096216) (lf 96217938927759) (lf 96217938927759)) (lf 1925293) (lf 1925327) (lf 136905708339416)) (node (node (lf 7822230220957885309060) (lf 15771959336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879653521) (lf 9076798002144061571222) (lf 3244301)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 14966972575) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 11953868503918561476612) (lf 16980484325)) (node (node (lf 96766755192968) (lf 105563585773596) (lf 96766755192968) (lf 96766755192968)) (lf 11879686309) (lf 15906480269) (lf 2072701)) (node (node (lf 87421443301523) (lf 12080627764) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 1777817) (lf 3522841)) (node (node (lf 103914386186389) (lf 15436071014) (lf 103914386186389) (lf 103914386186389)) (lf 106115557138605) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 819750800968704134) (lf 15503843527) (lf 16040714415)) (node (node (lf 46730922074131) (lf 13087522846) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122137102) (lf 1071978770998018190) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 117660629778496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036711958) (lf 1810525) (lf 3195173)) (node (lf 855771350710796430) (lf 35738356211743) (lf 13208364209916567371814) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 417827) (lf 35738356260897) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 125353990062096) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881915957412) (lf 745549) (lf 1859795)) (node (node (lf 86321931657349) (lf 16912449571) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 990909030104334484) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 16912449603) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 1597507) (lf 909419)) (node (node (lf 113811198828687) (lf 125354526933016) (lf 113811198828687) (lf 113811198828687)) (lf 128655344124076) (lf 1679437) (lf 16712007896)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 14564384981) (lf 3522833)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 14899970264) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 13758931077) (lf 16980484269)) (node (node (lf 10109040946669330530323) (lf 125354795368476) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11611185293) (lf 6376005711) (lf 68727732019293)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136010772) (lf 6376104027) (lf 3375389)) (node (node (lf 990895282651873428) (lf 16913358972) (lf 990895282651873428) (lf 990895282651873428)) (lf 139101174472877) (lf 13134568226422340206628) (lf 3260741))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (lf 26940786663461) (lf 15503777927) (lf 130857723297968)) (node (node (lf 15944596496389) (lf 10604077086) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 14295916691) (lf 8523604031)) (node (node (lf 10330320810210796666888) (lf 15772155968) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 135802505322647) (lf 51132995575837) (lf 3326245)) (node (lf 999903581552427150) (lf 69823216705591) (lf 135805726941383) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 35738221944865) (lf 16712016101)) (node (node (lf 1171471) (lf 9664708624) (lf 1171471) (lf 1171471)) (lf 385069) (lf 876635) (lf 16712130791)) (node (node (lf 117108257235077) (lf 105564391079976) (lf 117108257235077) (lf 117108257235077)) (lf 11879702673) (lf 188022797295686) (lf 3416479)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 12819325083) (lf 69825364418639) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1614019) (lf 1958123)) (node (node (lf 26939175837705) (lf 136349643374616) (lf 26939175837705) (lf 26939175837705)) (lf 7315267629) (lf 7315497029) (lf 8389615675)) (node (node (lf 47830433718279) (lf 116560312827956) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 14564384921) (lf 3277077)) (node (node (lf 51129505521685) (lf 15772450916) (lf 51129505521685) (lf 51129505521685)) (lf 95509714830349899919622172) (lf 1802456) (lf 3309885))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 125908377247941) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 7449862223) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 12214689846) (lf 118209782161559) (lf 118209782161559)) (lf 99517749035156) (lf 12765696389844770185242) (lf 3440927)) (node (node (lf 52229017165847) (lf 16644030584) (lf 52229017165847) (lf 52229017165847)) (lf 139100905971869) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 57727112241161) (lf 13356277897) (lf 15839592624)) (node (node (lf 46730922074117) (lf 10604232734) (lf 46730922074117) (lf 46730922074117)) (lf 12819226767) (lf 1744981) (lf 14093884496544365527102)) (node (node (lf 1261025489527685128) (lf 14227767363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1107986125593821334) (lf 16980353243) (lf 3309863)) (node (lf 35736342749213) (lf 69823216607263) (lf 8781695141208057757862) (lf 3473749)))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 11806208975238779502624) (lf 136904835899561)) (node (node (lf 25840603750407) (lf 92369177608216) (lf 25840603750407) (lf 25840603750407)) (lf 876603) (lf 1794253) (lf 16577781943)) (node (node (lf 117110136348821) (lf 117659019165736) (lf 117110136348821) (lf 117110136348821)) (lf 12953460909) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 120407194820755) (lf 15772319828) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 14967070935) (lf 3473717))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 1613893) (lf 68726792429645)) (node (node (lf 82209907429028706310520840) (lf 10469269532) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4094009357) (lf 15906480325) (lf 114248139091603012690067514)) (node (node (lf 47830836371463) (lf 12080472116) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 14564368537) (lf 3375385)) (node (node (lf 85837127537679366701088780) (lf 15435915366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472891) (lf 15504023779) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 3473785) (lf 22541129293831) (lf 22541129293831)) (lf 127005875314855) (lf 56630687948871) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 16040714439) (lf 139105000063196)) (node (node (lf 118208171532423) (lf 12214845494) (lf 118208171532423) (lf 118208171532423)) (lf 34638307680279) (lf 14967070875) (lf 3211553)) (node (lf 86440483642843358226989070) (lf 1564735) (lf 1892455) (lf 3342663))) (node (node (node (lf 10268844169) (lf 85771570872336) (lf 10268844169) (lf 10268844169)) (lf 10920940892388331929608) (lf 14564237449) (lf 203417839222834)) (node (node (lf 46732801187861) (lf 12885426211) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 186922681532436) (lf 8389599297)) (node (node (lf 118757524684948) (lf 15301640259) (lf 118757524684948) (lf 118757524684948)) (lf 4228358203) (lf 16980353237) (lf 3522857)) (node (lf 18143888220177) (lf 106115691372719) (lf 66527500755045) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (lf 10625612834976808763408) (lf 864796144299262110) (lf 15638257893)) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (lf 128104984289445) (lf 127557845958792) (lf 2056419)) (node (node (lf 99516339626131) (lf 15435874339) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 990910679573217476) (lf 3227907)) (node (node (lf 17044376608787) (lf 1925315) (lf 17044376608787) (lf 17044376608787)) (lf 8254906427) (lf 139103053717709) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 106115624304816) (lf 16712016041)) (node (node (lf 113810124972175) (lf 13087473688) (lf 113810124972175) (lf 113810124972175)) (lf 1532079) (lf 1794243) (lf 16712122600)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 9076770979996205891734) (lf 3211535)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 1004422578034032798) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 11953940561512599404548) (lf 15906676941)) (node (node (lf 96766755176584) (lf 10469531676) (lf 96766755176584) (lf 96766755176584)) (lf 12685025453) (lf 1062970472097415308) (lf 8389615725)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125476) (lf 16711884953) (lf 3244315)) (node (node (lf 121506572230805) (lf 16643981419) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 57731139018789) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3309947) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 13893165191) (lf 1076488969238724782)) (node (node (lf 29139004465171) (lf 116558836432926) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 184723389923404) (lf 8523833439)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 68725718605909) (lf 3227941)) (node (lf 999886538786652302) (lf 69823350956087) (lf 13208337187768711561254) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (lf 811043) (lf 4362592317) (lf 1908967)) (node (node (lf 86321394720901) (lf 15771762704) (lf 86321394720901) (lf 86321394720901)) (lf 1044928033423917192) (lf 876621) (lf 1859763)) (node (node (lf 99516339658901) (lf 1032227) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 990910679573102740) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819341499) (lf 1826911) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 565315) (lf 876643)) (node (node (lf 927828394321764486) (lf 126454038577176) (lf 927828394321764486) (lf 927828394321764486)) (lf 1417261) (lf 5436448837) (lf 2056315)) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 1777879) (lf 3490067)) (node (node (lf 33537051025429) (lf 14362329174) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810925) (lf 14899970264) (lf 3178813))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 15369674949) (lf 15906480301)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 6375989319) (lf 68727731888189)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 8255152219) (lf 3440925)) (node (node (lf 990895282651873420) (lf 1032299) (lf 990895282651873420) (lf 990895282651873420)) (lf 139101174472861) (lf 13134550210374361710628) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 92919001325703) (lf 92919001325703)) (lf 22542605918217) (lf 127008023109831) (lf 130857723297968)) (node (node (lf 29139004497941) (lf 15771877406) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 14698602707) (lf 69827243663455)) (node (node (lf 10330320810210796666888) (lf 136352327729216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855784546461073558) (lf 68725718556701) (lf 3162407)) (node (lf 8191210140077751713934) (lf 34638307647519) (lf 131407143297191) (lf 3375445)))) (node (node (node (node (lf 106662426886276) (lf 3342687) (lf 106662426886276) (lf 106662426886276)) (lf 29139809902597) (lf 4362575921) (lf 1908965)) (node (node (lf 17043571204103) (lf 85772107743256) (lf 17043571204103) (lf 17043571204103)) (lf 483373) (lf 12175328519692063703106) (lf 16712130775)) (node (node (lf 117110136316053) (lf 11274838056) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 188022797295638) (lf 3514795)) (node (node (lf 120407194837147) (lf 125358553464916) (lf 120407194837147) (lf 120407194837147)) (lf 16845889723) (lf 52232641437727) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 810742502202318980) (lf 1630403) (lf 1925347)) (node (node (lf 26940249612297) (lf 138548666662936) (lf 26940249612297) (lf 26940249612297)) (lf 4094009381) (lf 5167947789) (lf 8523833435)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 136903762043033) (lf 3293461)) (node (node (lf 51131384602653) (lf 136354743648356) (lf 51131384602653) (lf 51131384602653)) (lf 95509714816837451367415836) (lf 1859683) (lf 3211583))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 125908377182341) (lf 1957999)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 6375989263) (lf 139105067180253)) (node (node (lf 100615985488019) (lf 15772074038) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 14967087323) (lf 3490079)) (node (node (lf 52231030448159) (lf 16912466044) (lf 52231030448159) (lf 52231030448159)) (lf 139100905906333) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 57727112224777) (lf 15638143175) (lf 1007715)) (node (node (lf 46732801155093) (lf 11274616867) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 51132995510293) (lf 8523849849)) (node (node (lf 1261025489527668744) (lf 14228676692) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1107989974220062870) (lf 14832853149) (lf 3375401)) (node (lf 18144022437905) (lf 96114251527134608856825886) (lf 9076843046387410583718) (lf 3490133)))) (node (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 106115691421873) (lf 15638241449)) (node (node (lf 9961593105864873598982) (lf 98966247473176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10994736881380318609442) (lf 1925325) (lf 16577650871)) (node (node (lf 117110136283269) (lf 125355600674856) (lf 117110136283269) (lf 117110136283269)) (lf 11879686289) (lf 135804653068439) (lf 3227913)) (node (node (lf 120409073901723) (lf 136353669906516) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 14967070879) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 55531042086981) (lf 68726792429613)) (node (node (lf 82209907429036952849072140) (lf 92369446043676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315365933) (lf 13758931085) (lf 16980599003)) (node (node (lf 47832447049751) (lf 15772057652) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 16711885013) (lf 3408153)) (node (node (lf 85837127663781805736280084) (lf 15772467302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665309) (lf 1876069) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 3506553) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 56630687883271) (lf 13503584176538449985582)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 16040845519) (lf 139105000063164)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 30239992635415) (lf 14698569883) (lf 3244321)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 57731273252903) (lf 3162443))) (node (node (node (lf 11342585993) (lf 92368640737296) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331913224) (lf 127557845958852) (lf 2056439)) (node (node (lf 46732801122309) (lf 1597475) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 1531274456545656852) (lf 211114689265728)) (node (node (lf 972861642219094152) (lf 15302418532) (lf 972861642219094152) (lf 972861642219094152)) (lf 4094124083) (lf 14832803997) (lf 3162411)) (node (lf 35736342732825) (lf 106115691372703) (lf 57731273498665) (lf 3473751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 860289795624386718) (lf 15638257893)) (node (node (lf 42333143965709) (lf 116557896908816) (lf 42333143965709) (lf 42333143965709)) (lf 128104984289417) (lf 127557845942408) (lf 2056403)) (node (node (lf 117108525670547) (lf 1925155) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 990910679573217428) (lf 3252619)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 3959840795) (lf 139103053717661) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 12953567408) (lf 1925227)) (node (node (lf 96217938911367) (lf 116558433779736) (lf 96217938911367) (lf 96217938911367)) (lf 1925295) (lf 1925339) (lf 16712122584)) (node (node (lf 17044108140563) (lf 138549740404776) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 3244303)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 14967087321) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 14295867589) (lf 15906676909)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1695823) (lf 8389615709)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125460) (lf 16711884953) (lf 3277083)) (node (node (lf 121508719730843) (lf 16644923512) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472885) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 3342715) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1035927981531652230) (lf 15503909063) (lf 16040927409)) (node (node (lf 46731190509587) (lf 125354929586206) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 14430150867) (lf 8523833407)) (node (node (lf 18143619768341) (lf 126456722931776) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 51133398294557) (lf 3260709)) (node (lf 999903581552459926) (lf 69823350956079) (lf 13208364209916567142438) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 35738356162593) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 136349106503696) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 745551) (lf 1728691)) (node (node (lf 117108525703317) (lf 98967321215016) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 1761367) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 1032259) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 69825364451415) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 581699) (lf 1007723)) (node (node (lf 927837190414786694) (lf 10201423896) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703013) (lf 6241787981) (lf 8523849851)) (node (node (lf 47830836387863) (lf 12080144436) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 16711885015) (lf 3178773)) (node (node (lf 51131384569883) (lf 126459138850916) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810909) (lf 1818844) (lf 3244349))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (lf 88859811084653856798556166) (lf 14295801989) (lf 139104127590605)) (node (node (lf 10403094675) (lf 10469859356) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 7449731143) (lf 8389369917)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 103366241173668) (lf 8255168603) (lf 3490077)) (node (node (lf 990895282651824268) (lf 1925246) (lf 990895282651824268) (lf 990895282651824268)) (lf 103915996946589) (lf 13134568226422339960868) (lf 3342661))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (lf 57727112241189) (lf 118211393151111) (lf 15973843120)) (node (node (lf 46731190542357) (lf 136350046027806) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 14430134419) (lf 69827243532351)) (node (node (lf 1261025489527685140) (lf 138551351017536) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1107989974220161190) (lf 12839492372788972978204) (lf 3211559)) (node (lf 18144022470681) (lf 69823216672815) (lf 9076870068535266394310) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 4362575905) (lf 15638241449)) (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (lf 876589) (lf 1695949) (lf 16712130743)) (node (node (lf 99516339626117) (lf 13087604776) (lf 99516339626117) (lf 99516339626117)) (lf 11879686313) (lf 188022327394326) (lf 3547567)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 69825364418591) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (lf 1026919682631073957) (lf 1728707) (lf 2056427)) (node (node (lf 82208726765350394861289480) (lf 10201579544) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3020201997) (lf 7315628109) (lf 8523833403)) (node (node (lf 47830836371475) (lf 125356405981236) (lf 47830836371475) (lf 47830836371475)) (lf 12282405043) (lf 1777877) (lf 3211543)) (node (node (lf 51131384569877) (lf 138553766936676) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187765) (lf 6913040483) (lf 3277119))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 8412670172895966150788) (lf 69826438291535)) (node (node (lf 14161207443) (lf 10470015004) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 7449731087) (lf 139105067049149)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 14832853203) (lf 3522847)) (node (lf 52228882882575) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 3260743))) (node (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (lf 10920940892388331929636) (lf 14564253833) (lf 1007667)) (node (node (lf 29139004465157) (lf 12080021539) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 186923151433796) (lf 8523849793)) (node (node (lf 84122707067016) (lf 14362001475) (lf 84122707067016) (lf 84122707067016)) (lf 9076653868811560468630) (lf 139103053766813) (lf 3408169)) (node (lf 35736342749209) (lf 106115691405495) (lf 9076870068535266164902) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 88255274378863047984037892) (lf 106115624304816) (lf 2040041)) (node (node (lf 87420906365063) (lf 100065759117336) (lf 87420906365063) (lf 87420906365063)) (lf 1433773) (lf 1695939) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 126455112319016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 9076798002144061571270) (lf 3326217)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 14967038159) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 46734412128261) (lf 13429720636300764741676)) (node (node (lf 792713258540826760) (lf 98966515908636) (lf 792713258540826760) (lf 792713258540826760)) (lf 7315234829) (lf 15906611405) (lf 16980598971)) (node (node (lf 47832446984199) (lf 136351522422836) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 14564368537) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 136354877866086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021045) (lf 57731139264549) (lf 3440961))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 12027736546106338197510) (lf 16040911055)) (node (node (lf 15944596496403) (lf 105563719991326) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 14966972559) (lf 139104999932092)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 16846119067) (lf 3326241)) (node (lf 86441664369572614550765582) (lf 69823350956091) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 11342651529) (lf 98965710602256) (lf 11342651529) (lf 11342651529)) (lf 97318121824421) (lf 118760544960648) (lf 2023651)) (node (node (lf 83417800140907063963435012) (lf 14227767331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189333009) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 118757524684936) (lf 15435874371) (lf 118757524684936) (lf 118757524684936)) (lf 8254890043) (lf 16980353229) (lf 3195179)) (node (lf 35736342732817) (lf 106115691307167) (lf 66527500754985) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdd235dc62f0d75 0xdc21b6c36d0d06 0x1542714375866e 0xbac0d485a303d6) (w 0x12024ebc2a505ce 0x21ac41249d98c22 0x276e07a8346904b 0xf141a849dd8656)) (q (w 0x278643987f893bf 0x1cec4f1c8730f41 0xcac0b7836313cb 0x21ac43449e781ea) (w 0xfbc11f836090d3 0x1d843c0821f053a 0x1bfc38287010e0e 0x4d40b749e9800e))) (q (q (w 0x27b64f0873a93d7 0xcac1b149ef8a2a 0x21c24f9c13d13e3 0x4140e4487190e6) (w 0x4f428b49f58322 0x1484340852693ef 0x149e2cf84610a43 0x4744fcc44f0a11)) (q (w 0x27f6076834693f7 0x27fe4a08643126d 0x28061fc83ff0555 0x22ca501c5b70bc1) (w 0x141a502c5430a82 0x21cc3f64a07822a 0x187c35547f98ff2 0x282e3fc84fa9413)))) (q (q (q (w 0x213433d4a0d8a26 0x21643cc484d8e32 0x20c442587fc8f33 0x28464f18794941f) (w 0x1fba312c6250d55 0x18744b24a1390d6 0x190c2e84a159226 0x15441c4818e942f)) (q (w 0x154614c818e8713 0x149250cc69d06e1 0x21643f84a1b88ce 0x70427e874d0fe3) (w 0x287e2238504943b 0x88c11589b30555 0x288e23485209443 0xd2a39bc7370281))) (q (q (w 0x1efe20d87bf0f32 0xaaa512c68306a1 0xc842144a27862a 0x28ae3d083609453) (w 0x1b8a516c32b0691 0x1c3439c4a2f8c86 0x1c5638a874e8e1b 0x1ce64a181151341)) (q (w 0x12543c288130fc9 0x1a54353474f853a 0x28ce34b86a69463 0x42451ac33b06a1) (w 0x28e61908420946f 0x1b7a51dc3c70dbd 0x1c443c34a3d8736 0x21ac42b4787853a))))) (q (q (q (q (w 0x139c2834a3f8f2e 0x290e33c85cc9483 0xaaa522c3d30dbd 0xb0c1554a478d7e) (w 0x292e43587969493 0x1b8a4c4c9890029 0x1e72526c5890c92 0xd24527c7f5102e)) (q (w 0x209c42587f294a3 0x29562e684fb14a7 0xd4252bc33f0029 0x94c1b64a5987a6) (w 0x1fd640b87f494b7 0x215a52ec6390dc5 0x298627d8a5f9426 0xaaa531c59b1445))) (q (q (w 0x21cc4164a65858e 0x299e3218668905b 0xa72534c0cf03c5 0x97414747858f0a) (w 0x160c5224a6b8c22 0x29be26d866494db 0xdca538c4bb0cd1 0x96c34d846b14ae)) (q (w 0x155425c84a894af 0x29ce2d885b309b2 0x19ca53ac321084d 0x29e63258a77862e) (w 0x1e5c1b187130f45 0x5253dca2d0656 0xcdc52c48e391c6 0x53c0a2801494b3)))) (q (q (q (w 0x188c190828e94fb 0x264453e895a94ff 0x2a061e6842894fb 0x5e23ccc79910d9) (w 0x1ec0bf4a8380f6 0xbb4172841e950b 0x1e5c4358776950f 0x11342ea4a8984ee)) (q (w 0x2a3636086909517 0x1a8a547c447090d 0x214c3824a918d26 0x2a5600387811527) (w 0x2a5e1df83d10555 0x12540038a930fc1 0x2a6601382789527 0x1f8254dc32b0689))) (q (q (w 0xcdc1a94a9d90a6 0x2a8634986a4953f 0xd82551c39b06a1 0xf541554aa58656) (w 0x85c2e64aa78782 0x1c3e388870e9553 0x13da06dc33b01b5 0xaaa388c7130fde)) (q (w 0xd4c1a884010592 0x1a42389c33706ea 0x10ec2e847ef867a 0x205c3ff4aab89ee) (w 0x28d2557c7a7155b 0x85c13b4a35820a 0x2ace19e82aa9563 0x109255ac3f70845)))))) (q (q (q (q (q (w 0xb1c3344ab78736 0x19a43298ab98ce2 0x2af655783649577 0x28023a1c7170e85) (w 0x2afe21484270792 0x21b2560c0ef117d 0x1c1400347f18fe2 0x1c6451547058e0e)) (q (w 0x1c662768a8c8e0f 0x21b612f8ab306e1 0x1dea515c337069d 0x1c5c3d4477b8e2e) (w 0x2a3612b82aa8f53 0x1e7a559c0f51459 0x2a5414e47178e2e 0x2a561188a2a8f3f))) (q (q (w 0x12523c0c7810539 0xedc15547e18fc2 0xf3c1de82aa9587 0x174a1dec96b1186) (w 0x21ac39e4ac58c86 0xb241a847978f2e 0x2b2607a8348958f 0xd52560c0f51581)) (q (w 0x19442e94acb8652 0x2b3e0968366959b 0x1a568ca130e79 0x2b3a37fc7010dfe) (w 0x212c3bc470187e2 0x27b64f685168ef3 0x145a569c13513d6 0xff42114ad5957a)))) (q (q (q (w 0x13e4568816e95af 0x2b6e56884f895b3 0x2b76103820b1591 0x13da278c4f10d21) (w 0x4c40b94adf8876 0x1cfe42c873e95c3 0xd9a571c33d0731 0xcac1b24ae587c6)) (q (w 0x2ba622a85d495cf 0x1432575c0f102e9 0x96c4894aed88aa 0x21cc3ba4aef928a) (w 0x139c2914af18f42 0x2bd617780ae95e7 0x145a57bc07f0301 0x2b0a1b4c369155e))) (q (q (w 0x15143554aaf8786 0x2be650883469587 0x142257dc77b04ed 0x21cc4114afd89ce) (w 0x6640f647a18f42 0x172a57fc40102aa 0x2aba580c3490cf2 0x2c0e2138423061e)) (q (w 0x13e2582c0ef1181 0x2c260778b078ada 0x28c2585c6130d49 0x158c2d74a318a5e) (w 0x1a24161834e961b 0x2802587c2c70dba 0xc442134b118462 0x61c0c4874e9627))))) (q (q (q (q (w 0x1a4c30586a4962b 0x2c00481608c17 0x1a4e2cf851e82c3 0x147a57ec52915f9) (w 0x149258bc4ed0b36 0x2c6634e815709de 0x19ca58dc1571311 0x274a2f4c66f0bd2)) (q (w 0x1fe427c4b1d8b2e 0x272c5574b1f8a2a 0xf241554b21878e 0xc6c15543b98772) (w 0x2c8e18d84288793 0x1aa256dcadb02d9 0x8e41a746a98c32 0x2c9e1508339164b))) (q (q (w 0x2ca602a805706e5 0x28ac06680351311 0x1d3a595c33706a2 0x2822596c6570cb2) (w 0x16ec2f84b2f8a82 0x2cce025817e9663 0xd4a59ac7f90a2d 0x2cde0888181005a)) (q (w 0x19e440b88330bc9 0xfec1dc47ff8ffe 0x2ad2419c4270852 0xc6c18882ab0772) (w 0xc445574ab59066 0x145c3ff83689673 0x1ffe1e18b2286d3 0x154a591c57f0b65)))) (q (q (q (w 0x1fc43694b3b8312 0x2cf652985c88fe3 0x1b7259fc1890379 0x21cc3a54b418c72) (w 0x62459d81bd1006 0x10a418d8a008e97 0x212c4184b3b8846 0x2d0e2d085b09063)) (q (w 0x16b25a2c59f0b61 0x9925a3c59b0aea 0xdbc1b882e5029e 0x25404b879e9693) (w 0x7740ef8187030a 0x19dc379409583e2 0x27542cb88f09697 0x212c4134b4d9356))) (q (q (w 0x5fc015817a904f 0x2d461728426969f 0x2d4e1e18aaf1402 0x108c21483191401) (w 0xc3c05182f896ab 0xf0c5578b531402 0x1a241a842f996aa 0x158c06e86df16a7)) (q (w 0x173a5abc4f709f6 0xd4410786891682 0xfec1e44b4186ae 0xf26211842907ee) (w 0xaaa5acc25f06dd 0x64c1cc4b5b87ee 0x2d7e18c80c296bb 0xd5a579c52915e5))))))) (q (q (q (q (q (q (w 0x1b725b0c02b005a 0x1b744e54b638c86 0x267a5b2c6370c62 0xb9c5244b678dea) (w 0x2da602685f49493 0xd441ab83391491 0x4542844b6b8852 0x2dbe203841e96db)) (q (w 0xd4a5b8c68d069d 0xbac2134b738d1a 0x2dde30a867096eb 0x1a5bcc4c30121) (w 0x21458a470f8e1e 0x2160f881bd0382 0x2125bdc59b0a41 0x26404b8b150762))) (q (q (w 0x1d343a981df03ba 0xf6c211408583e2 0x26637a895a812f 0x10a421383fb155d) (w 0x10161c684048e9b 0xdba3a9c23306a5 0xbb41b94b7d85e2 0xaac5bfc33706ea)) (q (w 0x178a5c0c67d0d7e 0x1a6c5ac4b838b6e 0x2e1e34d8374970b 0x10161ba8b7f0809) (w 0x58a563cac706a5 0x1f0a005c00b0012 0xbbc0f547c38f8a 0xdb25c4c40306da)))) (q (q (q (w 0x16dc2f24b8b85ca 0x2dfc3898404971b 0x138a202c33706a2 0x113411c4b8f814a) (w 0x2e4e1a985091723 0x109a5cac60d0909 0x14c1b74b979402 0x20be42c882e9733)) (q (w 0xeec15583fb1625 0x16342d648598796 0xf2c1dd82aa9627 0x2e7607d8b069737) (w 0xf6614f82a507b1 0x109a5cfc5bb0bdd 0x14225c5c3fb1716 0xff41b64ba1805e))) (q (q (w 0x1d5e3e287569747 0x2e52589c5631625 0x2a743e44b9588d6 0x256254ec445092a) (w 0xf225d2c8f1027a 0x175a3a6c74d1672 0x1b722ebc6db0d0a 0xd445b586890c62)) (q (w 0x8e259cc3c70846 0x2bd25b5c0310596 0x18cc3324af580a2 0x11c621a84708ccb) (w 0x149a22bc43308ad 0x18c432945278a5a 0x29be3198a6e8ca7 0x1a925d3c69706e9))))) (q (q (q (q (w 0x4344ef4ba98d2e 0x1906314864093bf 0x93231fc6290c7d 0x824128424d8412) (w 0x93e104824e84a3 0x111219ac20b0669 0x10bc22f4445885a 0x1976315865c88bf)) (q (w 0x196a221c42d0885 0x18b42dc465b8c56 0x87e103821e8b73 0x29aa110c2070441) (w 0x4f45724a6b80e2 0x2c3e1e88b0e95cb 0x21b2539c43314e5 0x10d452b486d8d36))) (q (q (w 0x1d2e2c8874a94af 0x275a596c62b1659 0x2dfc38942e985d2 0x275e10389e88e27) (w 0x1a385c70b000d 0x1c2400347038e06 0x32e39680ca800f 0xa72384c77d0539)) (q (w 0x1e0c14e472d8efe 0xb063c482c0853b 0xcd2171c78b05c5 0x1e4c19a477d8f22) (w 0xe2e3d5838a866b 0x12523bfc7dd0929 0x1f8c24a47838fbe 0x1e2e3f284948f13)))) (q (q (q (w 0x154a24ac7e70929 0x20742dc45539006 0x1e4e41085b88f23 0x16e23d5c81b0b71) (w 0x20642dc47dd903e 0x1f7e427867a8b73 0x1aea33dc8510cf5 0x219435d47e390ce)) (q (w 0xe2e439838a8d77 0x1f7a2a9c8730aa5 0x212c17147df90d6 0x1d0640b874085c7) (w 0x32a3aac8170ea9 0x1f143a840cb902e 0x1cae3e2872a8ea3 0x1db2160c7c50581))) (q (q (w 0x21843e8476d90c2 0x1f46430880c8f8b 0x1dfa384c8610e11 0x21842dc477f90c2) (w 0x1d8e43187628b73 0x1cb2381c8630e05 0x218c3c1472d90c6 0x1eae43187aa8f07)) (q (w 0x1cc238ec8530e39 0x214c3b2473190a6 0x1dc642987708ecb 0x1f523e4c8530f91) (w 0x214c3c847d590a6 0x1d9e42387668f23 0x1f5a3e5c8470f95 0x211c00347d7908e)))))) (q (q (q (q (q (w 0xa76423829c800f 0x1cd23c4c8470f11 0x204c3e647359026 0x1f6640987d88f9b) (w 0x1c2a3f2c8131011 0x204c3c5470b9026 0x1ee63dd87b88f17 0x1daa394c7bb0e51)) (q (w 0x1eec3a4476b8f76 0x1c7e3dd871e8e93 0x523afc7bb0ebd 0x127c00a47bb930a) (w 0x10de21b8014893f 0x52219c4330029 0x10ac00a47e791fa 0x10d621a80148857))) (q (q (w 0x5221cc4390029 0x129400a44998932 0x200e48b8014894b 0x52404c97d0029) (w 0x257c00a480d92ea 0x205e4c680149027 0x5240cc9910029 0x252400a481b92f2)) (q (w 0x207e4c08014903b 0x52410c8a50029 0x221400a48479262 0x4e00984a8802b) (w 0x12a2006c00d0951 0x8343c940118022 0x1e4e10687dc8953 0x1eaa2dcc20d0b71)))) (q (q (q (w 0x8343c847ab841a 0x1f76436836c8f23 0x2c02174c00f05d1 0x85c2e7484b842e) (w 0x85c5218344909f 0x214e0378b9490a3 0x1434275844f086d 0x1e7a430c57b0a0e)) (q (w 0x854431c32f065a 0x121a432c34b068e 0x8e2433c615089a 0x21ae1a98ac7005a) (w 0x2146525882510a1 0x3400880131311 0x20942e5486d938e 0x1854228848690e7))) (q (q (w 0x53c0a28432910b 0x53c0a28988914b 0xf8c09e836291fb 0x24c634d85f4922f) (w 0x1ea41b1494984b6 0x1afc18b83d692bf 0x190c37186db0ce6 0xfc44f949758c2e)) (q (w 0x25f651f834692f3 0x2606115833b06a5 0x12124c2ca610d41 0x12cc3a7498d8c46) (w 0x172c2e686290566 0x27a611483529323 0x1be44ea4a3f866e 0x27ca530c6fb1487))))) (q (q (q (q (w 0xf8c57cc32b15f2 0xc3c18c8b5a9603 0x109a5adc4290846 0x2e6c1878b7f87f6) (w 0xd41a74b9596b6 0x2c9e59383391757 0x108c58782e70556 0x73a5d6cb390852)) (q (w 0x2ec61ab8baf96d6 0x291a5d9ca1309f5 0x291e37186df058e 0x2ed612082470f3d) (w 0x8e25d6c3c71759 0xd3c1a88035059a 0x2ede37186df0d12 0x2c9e19c8b2706a1))) (q (q (w 0xc6618c830f0555 0x1c125dcc0590189 0x9142f14bbb8252 0x2efe3438524977b) (w 0x2d725e0c2451705 0x109418c86bf0672 0x82410382769787 0x271c18c888e978b)) (q (w 0x22044aa8318978f 0x2f2619983629103 0x158c52e41298252 0x256c1fe88f29797) (w 0x38c093816e979b 0x2f3e2e0884c824f 0x2425e8c6bf0dbd 0x9142f244bd897a)))) (q (q (q (w 0x16162c28a1e97a7 0x3400880131025 0x2f5e121836497ab 0x273c00680111031) (w 0x2f6e1fe841e97b3 0x81c10685cb1205 0x4c60988bba97bb 0x288a5ddc12d06c5)) (q (w 0x21c439d4a2382b6 0xfd414e87b697bf 0xf6c21247b786f6 0x2c6e0ae8b1a97c3) (w 0x19025f1c42d09ed 0x2f96314877f1076 0x1e325f3ca010849 0xd825f4c3090e12))) (q (q (w 0x119c28f4beb87d6 0xacc3204bed8d32 0x2fae1988bea97df 0x94221870f0f9d) (w 0xcdc1a84443885a 0x2b2e1078aca97e3 0x2a5a5f9c62d0b95 0x205a5fac63305e2)) (q (w 0x107a5fbc15d02ae 0xd9a5fccbcd078a 0xd825fdc2d905ae 0x10f43884bfd85b2) (w 0x2ffe02185e48e23 0xb6e16d82d71705 0x5d2600c3c706a9 0x216a601c06301e6)))))))) (q (q (q (q (q (q (q (w 0x1a842e58c05904e 0x134c2f04c078b6e 0xf1c1e288d49813 0x30361e38bf09817) (w 0x217a5ffc04117fd 0x1a840b98c0f8e86 0xe161c283f49823 0x173a609c3c71455)) (q (w 0x280260ac4b1096e 0x1a2436f4c178c96 0xf1c60dc3551833 0x307e27a8442983b) (w 0x1722610cc0b06ad 0x16dc5ff44b7896e 0x2fce3148bf29847 0x8e2612c0390865))) (q (q (w 0xd43718c278c96 0x2b82614cc13181a 0x8c13c4ae180ba 0x4c00888089857) (w 0x18342404c2d801a 0x30c634e8374985f 0xaaa619c11d102d 0x25ac5ea4c358622)) (q (w 0x30de10785ce97ab 0x224a61cc85b0d41 0x20c442d4c3b864a 0x4c21a485b8d42) (w 0x30fe35f8b5c987b 0x305e2128c170ce5 0x310617e83030f09 0x310e330825f0be1)))) (q (q (q (w 0x4c00680111035 0xfec21049a7934e 0x4245638b92988b 0x14925c9c9fb0676) (w 0x311e34e846902ba 0x1b82624c1ad0aa5 0x19d43694c4b8d7e 0xacc15782b10b96)) (q (w 0x2fc2626c869104a 0x107a627c3c50236 0xc9460b4c51864a 0x2f0426785e4982f) (w 0x314e12285b70bfa 0x2fb629584e717d9 0x27960b989e50e01 0x17d42f782f10555))) (q (q (w 0x1b7c32586850d7e 0x197c4364c558dc6 0x279609689e498af 0x316630684670909) (w 0x316e33b86550de5 0x1b7262eca4d10d9 0x19842fb4c5f8d7e 0x2a5c32586dc98c3)) (q (w 0x446124c638556 0x20d63d4883498cb 0x306a383c7070ee9 0x4c5ec4c6787a6) (w 0x1d040b54bd9939e 0x1cfe39f816a98d3 0xbe458182f5155d 0xc6c61a42f996aa))))) (q (q (q (q (w 0x30d61e288d696ab 0x30f2635c3251119 0x10d261ec46108d2 0x112c2434c6d8212) (w 0x17bc178826298df 0xbc23e4c718bea 0x115c23e4c73890a 0x31de084850898eb)) (q (w 0x14825d5cbab06a1 0x30263cc46902ba 0x2d6263dc3130146 0x309c1a74b598806) (w 0x19f434186dd1756 0x31f6052886c984f 0x13da63fcbe312e5 0xd82414c8290fea))) (q (q (w 0xd92640c3e10492 0x1e0438581310496 0x23440941318f0a 0x23606180c5013e) (w 0x92e22080f309fd 0x13fe34a85350d4d 0x24229ac53d1411 0x320e06080c30052)) (q (w 0x11c2642c5a30b61 0x1bc4014c8789b2 0x32260bd817f0202 0x322e03b81110301) (w 0x1b6a646c5451465 0x324635e8c8f8c86 0x60242cc8590791 0x158c2d64c9390d6)))) (q (q (q (w 0x325e1e288bc992b 0x2da264cc63b0da5 0x19143394b698096 0x327600688029937) (w 0x15c17885ed04c9 0x17b6037843685e3 0x327264fc6130d55 0x145264ec0130022)) (q (w 0x1240c04ca1827a 0x113c5c84ca382f6 0x1bfc3e384449723 0xd4c5638238994b) (w 0x32a6274850a994f 0x32ae32382310ba5 0x174a656c9e10a29 0xbd45be4caf8b76))) (q (q (w 0x5540ac880296fb 0x32ce08288029963 0x2e9a65acb910a19 0x2e6619b86971732) (w 0xdb25d3c05304c9 0x283c2f24cb7847a 0x32e61cd81c0941f 0x141265dc1830379)) (q (w 0x32d265ec537089a 0x14a45204cb58a6e 0x32d665a83529483 0x28ca65fc6130471) (w 0x15ec37145398a72 0xdb402881ea9983 0x33160d781dc9987 0x2a52663c58d0a29)))))) (q (q (q (q (q (w 0x45c65943cf879e 0x33262cf85a89967 0x13e2665c52d0b61 0x82c1b04ccd8a96) (w 0x4d428b4ccf8412 0x108c1c98a4899a3 0x278c42a4cd38852 0x335e2dd869099ab)) (q (w 0x1f7a66cc32b068d 0x1b7c4c54cdb8d5e 0x141401b850699bb 0xd4419d8c2499bf) (w 0x3b40b74c2586ae 0x338e357898e99c3 0x156c2ac85410b51 0x339e067842a99cb))) (q (q (w 0xd1a674c42f19a1 0x44c6734ceb949e 0x33b62a185ac99cf 0x263a677c55b0ab2) (w 0x33ce4c58cf18dea 0x157c6788a3b1315 0x21543504cf58ab2 0x261a67cc9e119ef)) (q (w 0x16a267dcce519e2 0x28f44ee4cfd8a5a 0x3d427d87f70e2e 0xdc08f4a3d885a) (w 0x15742838505019e 0x33444bb455d8ab2 0x27842ae852919ff 0x231407683470f2a)))) (q (q (q (w 0x25cc36f839b079a 0x10bc67d898b147a 0x24bc19585590abe 0x251c67788a319ea) (w 0x14322aecce5130e 0x263a51ec119089e 0x33d64ae8cef8df2 0x339467dccef130d)) (q (w 0x22122aec55d12ba 0x10bc4fb488580ee 0x339623185ee93ef 0x1732055c0ab03d5) (w 0xcac66d4d018c02 0x27dc3fc8be299b7 0x4c006842a8ff3 0x34161c984229a07))) (q (q (w 0x714683c1a7071e 0x334c1ab4d09819e 0x21320e3c1c719a7 0xcac5f187ed19c6) (w 0x160c4c581c7125e 0x158c21889831a0e 0x3ec1a341c79a12 0x342e2a1817a99c7)) (q (w 0x25cc68481c701a6 0xe3c1e281a6838f 0x1a8460285cc9a13 0x5ea602c9150c02) (w 0x71a686c0d30a76 0x251c2ae8cf50a76 0x10ac03b81809a1f 0x339c6868d0f1a23))))) (q (q (q (q (w 0x157467a8947038e 0x10b410b8d00838f 0x215c3504ce78862 0x8d2686c8251a03) (w 0xf343714d0f859a 0x5ec0698d109a27 0x286e34c8a1a9a23 0x2f4e218842f17a5)) (q (w 0x68a68ac3cd0dbd 0x10ac0858b4f029a 0x15742988d11019e 0x345e29d85b2829b) (w 0x34442c680dd1419 0x10b421785430b5a 0x5344bb8d1712e6 0x33e4668414d838e))) (q (q (w 0x34461e38356838f 0x10b421582291809 0xd42602c20f0862 0xf1c4bd8c0501b2) (w 0x3016226850881b3 0xaac50085a30155 0x15fc35f81a50026 0x260c37186dd0b06)) (q (w 0x8c4215864301a6 0xf1c68880d90466 0x31ca055ccf30aba 0xe5c5d540d988ce) (w 0x10ac6848117034e 0x2ae2ae80ab019e 0xd1c35686c919b9 0x1fdc3f68717109a)))) (q (q (q (w 0x71408c897309f6 0x374218842d0386 0x33c497832b1a0e 0x1574067842b128e) (w 0x7840af41c38156 0x14ac5f68a1b01a6 0x139c0a685fb12fe 0x7161e68cf281a7)) (q (w 0x1b7c34385370a0d 0x714678898b0b0e 0x78629b8860838b 0x1b142e480d319fd) (w 0x1e6c4f0884d104e 0x262c1d783470f2a 0x71446280ed03c2 0x228c218842d085e))) (q (q (w 0x24bc4a3832b029a 0x34e0e1897b0156 0x19240e1cc7318e9 0xc8423386730a5a) (w 0x17e42fd898b12fe 0x1a843648977122a 0x215c4ee8ce919ce 0x1c5c4f0884d104e)) (q (w 0x1fdc3f687f31426 0x34c4b980f509f6 0x228c218842d12f6 0x24bc4a3832b029a) (w 0x1fb45f140d38156 0x158c3568973109a 0x10c451786dd1982 0x2e5c0d2414d8c86))))))) (q (q (q (q (q (q (w 0xe3c1e683cb16aa 0x263c37a898b029a 0x24bc4a3832b1306 0x2ae2ae80d30156) (w 0x33d2069c95f1001 0x1c5c1a340ab8156 0x71657d882a829b 0x78621886ad1099)) (q (w 0x42c0e7802902f1 0xe5e3448a6c8053 0x2992215c7171055 0x260c211842905ce) (w 0x1b1621785168abb 0x2b4a2aecd050ab9 0x1e541a3486181de 0xcac5dd495f909a))) (q (q (w 0x2b4e3d489f294cb 0x1422505ca0b19d1 0x109a5f6c5070972 0xcac3ef4c7587b6) (w 0x337659789869983 0xfc453240ab8156 0x33c62bc850c94cb 0x15628f80550a45)) (q (w 0x1a92237c46f0a41 0x14c2924cff8d2a 0x10b407a84fa9a0b 0x34260a481ea9a0f) (w 0x1616273852b0b09 0x344635f855f034d 0x33ea68bc3af068d 0x3b40a64cfb965e)))) (q (q (q (w 0x52436288a31002 0x29c2ad81eb024a 0xcac0d381a107fe 0x24bc1cd838f1736) (w 0x33ec4ae8a3b0dbe 0x23144a389830af6 0x536055800f1a22 0x68621680ef1415)) (q (w 0x441c980a91a11 0x33b42ac857f034e 0x16344f089f711c2 0x10bc27d8a0d0fda) (w 0x228c007842d1306 0x334a1ffc8c50342 0x37407d892f078e 0x33d4462898307fe))) (q (q (w 0x261c055814d12e6 0x1b8a0a6c947165e 0x33ec4ae83cd0aba 0x16ba0a6c14d0b06) (w 0x1afc2af81a90b42 0x160c1e686df001e 0x156c2d081a28353 0x157600785af07ff)) (q (w 0x56c1c980a903d5 0x15fc0d181a70022 0x6a41ff855d0ab2 0x25dc67a800f1306) (w 0x2ac5978987029a 0x2ae2d08a228153 0x33ca0a6c32b1a2d 0x2a659789870152))))) (q (q (q (q (w 0x31fa0adc44908fd 0x72a0d1c5630afa 0x24bc67a81a7878a 0x68c27d8d0701ba) (w 0x6843fd88c51426 0x14dc4bb897319a2 0x2a4216842f0a5a 0xf1c51741a1928e)) (q (w 0x6a61e38a288347 0x6860d085431145 0x421ffc44d0a19 0x2f4a2acc52714c6) (w 0x1804350455d90b6 0x1b1627585068abf 0x262a42dc1a10b65 0x282e35f89f78dea))) (q (q (w 0x2abc5058b6313ed 0x263c4c18b550622 0x282e0088d0293ef 0x19cc33884bf09ba) (w 0x2452511c5551306 0x181430b897f0aba 0x27dc511455d8bf2 0x15764a3885b0aba)) (q (w 0xa2c4fbc2ed084d 0x15742d84a23861a 0x190c62f455d8342 0x15762ae8cf494c7) (w 0x2f4e51483c719e5 0x144c4bb8b451415 0x15c42bc85b10b1a 0x215450989e118fe)))) (q (q (q (w 0x2f4c48a855f10ae 0x15744bd8cef12ba 0x158c0d08983085e 0x544237455d90b6) (w 0x11a40ad855888df 0x5e20adc06f02a2 0x13ac602455981ba 0x2f4e2d185aa9417)) (q (w 0x121a52fca5f0d41 0x245403f898d14e6 0x260c5b1897b19ce 0x293422b4c5f8bf2) (w 0x119c015847d0246 0x33444bf897718b2 0x317c4bd88a30bf6 0x17e4364898b16c6))) (q (q (w 0xd1c35686a10736 0x2784426882710ae 0x1fb43f98a130e2e 0x10bc06e84fb0fee) (w 0x24bc1958431085a 0x2c8c22b412392e6 0x3164233807908fa 0x317c4518cd112ee)) (q (w 0x10bc27d87f3104e 0x25fc2fc8973085a 0x25ec30089150bf6 0x160c0e5497796c6) (w 0x25da4bdc0fb118a 0x278442b86a103c2 0x25ec27d87ed1426 0x24bc19580a9085a)))))) (q (q (q (q (q (w 0x6842ae812312e6 0x33ac27d40a9928e 0xf3467a4123885a 0xe6c09180fb118a) (w 0x24bc4a3832b0152 0x2a667989730aba 0x2a442d857b19e5 0x48e231847c8153)) (q (w 0x33720d0c6af1099 0xb0c56640a98152 0x15762778a1a83c3 0x21aa42dc10d02f5) (w 0x187c352486b80fe 0x188631086a4928f 0x28ba4bbcad102e1 0xcac4fe497b87a6))) (q (q (w 0x1854226847c92ff 0x19aa63fc46118bf 0x4340e54cdd8cc6 0x10b42fd85c899cf) (w 0x8f413d4cef8862 0x340e276852299f7 0x1a2c2ea8d0f0ba1 0x260c42c8cf29a13)) (q (w 0x282a679ccf50152 0x1bc0bf4d118206 0x145a68dc14f1a33 0x2c2a68ec42f19f2) (w 0x1a741bb4d1f8d2e 0x348e2a386249a43 0x261a646cc8d0151 0x1412646cc8d19e6)))) (q (q (q (w 0x96c1b94cf38af6 0x349e08a83529a4b 0xbe017803702f9 0x34a6115810106a5) (w 0x34ae2a1807f02fd 0x5f253bc64714ed 0xb2c11a486b90d6 0x34be1158a9e9a5b)) (q (w 0xd44698c3c51189 0x323445180dd01de 0x29aa699c0a9066e 0x1cc23f4d358642) (w 0x31cc25d84569a6f 0x3d44f54d3988fa 0x34009880c9a77 0x1e7a406c99b0022))) (q (q (w 0x32041b283dd018e 0xce41a74c8186c2 0xc2c5134d3d8456 0x1984186866a944f) (w 0xa3a69fc6e3154e 0xdba6a0c257061a 0x1342384d438d36 0x351623e848709b6)) (q (w 0x351e01b850308ad 0x8d23f7c69b0fdd 0x17441648d498072 0xf4c4614d4b8ba6) (w 0x179416f824c9a9b 0x16ec4a442df8bc2 0xaac5538c4a9a9f 0x3a407e870e9897))))) (q (q (q (q (w 0x4400988209aa3 0x14526a9c8b1001a 0x33826aac9e1026a 0x52c0564ce183de) (w 0x2b657a836d009e 0x2bd601a802b0511 0x602431c863068d 0x356603f8d578a7e)) (q (w 0x287a6a7c6091a9d 0x2f5c10f4a1f8af2 0x1e043858765027e 0x11428b4d5b8f0a) (w 0x21543d489e106ca 0x117a6aec13f10be 0x2ab428a44c98992 0x303c3504d5f8f4e))) (q (q (w 0x1d4a6b0c16f181f 0x1a5c4a34d638222 0x188634b8620928f 0x27a26b2c1530a49) (w 0x1bd448449e9823a 0x35a648689471acf 0x30e26b5c90710b1 0x35ac4854c398ef2)) (q (w 0x1be44864d699ad2 0x23ec4a389091adb 0x44451f4d699ad2 0x35c637a890c9adf) (w 0xac1464d739216 0xfec52d4d758452 0x2cc612f8b309aef 0x13e26bcc6390b95)))) (q (q (q (w 0x35ac47d4d7b94be 0x24226b5c90d0df2 0x1a646384d7d9ae2 0x33de4f18cf69aff) (w 0x36063508cd506c9 0x3400880130fcd 0x1ea404b8cce8fcf 0x35a447c86a110be)) (q (w 0x25e6b688fb078e 0x8c415583110ce5 0x1b7434286bf0ba6 0x23ec1e389070c86) (w 0x333e04b85f91ada 0x240c3008a2911e9 0x23ec1e38097199e 0x150435540979ada))) (q (q (w 0x35a604b8909199f 0x35a404b861f1211 0x35a609a8364812f 0x2b3255ecabd0a29) (w 0x33c1cc4d6d8462 0x3616111828a9b07 0x82610582091ad1 0x2cbc48480971ae5)) (q (w 0x318612b8c60812f 0x34f25c9c4eb1725 0x7ec0ba4d69876e 0x14dc2be85b29ae7) (w 0x89611282909b0f 0x23fc6b885351211 0x2b0e30f8ac29ae3 0xcf41b74d7d9afa))))))))) (q (q (q (q (q (q (q (q (w 0x2acc50882089b13 0x362e04b88f7040e 0x21343fa86c709f1 0x3d456e87950f3a) (w 0x82c6b88d7d1132 0x35c604b88f7041a 0x23e46b88d6b1215 0x2b7a104c9e30412)) (q (w 0x16ec36d85d10ac6 0x17fc48189050c86 0x22ea482c5f90c02 0x105407d88fb1502) (w 0x2f141a2834905f6 0x1a8442f877b0e2e 0x35c44858207120a 0x834105884d0d5a))) (q (q (w 0x2f7247dc09711ee 0x22ec5b1858314ba 0xd141a4839b01f6 0x217c42b8717104a) (w 0x242c103820b0d42 0x241604b88f71ae2 0x121a52ec5430b65 0x13ec21d807f0a86)) (q (w 0x160c52e4a818bf2 0x2a0407d88bb15bf 0x242c47d88f5120a 0x82c42686ad1ae2) (w 0x226404b88f7041a 0x3ec45d42098412 0x23dc2b1858309f2 0x150c57b48bb812e)))) (q (q (q (w 0x24163e9845e91f7 0x2972104c2091211 0x1e5456e88991176 0x23dc6b8890b0412) (w 0x2d8c4814209812e 0x23ec47a48bb8c02 0x226406e839b1176 0x2b741a483450d42)) (q (w 0x25c47b82070416 0x1c5c42688570d5a 0x8243fb87ed1426 0x242c106820b1212) (w 0x226456180979ae2 0x251c47c42079b16 0x142a04bc097040e 0x292c68042078d0e))) (q (q (w 0x14ec2bd85b28413 0x5e603f81788417 0x286050840303d5 0x15ec106c5370b65) (w 0x242c04b88ff0a17 0x1a6c59840979ae2 0x226652784f88d0f 0x1f9a45dc0750301)) (q (w 0xe6c5e547e7920e 0x15760a3855c91eb 0x19ca47bc05904f1 0x14b42d948f98c92) (w 0x240e04b890111ff 0x14b404b8b451201 0x240c2bf85730fce 0x293204bc0971202))))) (q (q (q (q (w 0x25c48547e7879a 0x25c5978d66812f 0x32344514097921a 0x1e4e21887929147) (w 0x12a23c8c4310f21 0x10c42dc44a98862 0x1eae21887aa8b73 0x228a480c4b91a8d)) (q (w 0x14b4055490399d2 0x241e68388a28157 0x1572484c53f1a21 0x14dc433455d8a66) (w 0x214e2a188529217 0x2e0a486c5fb1719 0x17ec6114a818bf6 0x2b7634d8b589587))) (q (q (w 0x3502442c5431109 0xf146734af78c1e 0x14ae2958c7e9663 0x301a5acc60f18c1) (w 0x14cc0ad4b8d8bf6 0x2f162968cc882b7 0x32d2174c4a105d1 0x183c69f4bdd958e)) (q (w 0x17cc33f85f6980f 0x17de19d8d288be7 0x1c425e0c5fd1781 0xf345e147118ad2) (w 0x17fc30089ae9787 0x24940388988935f 0x31861118c129847 0x25ea554c5b71551)))) (q (q (q (w 0x4c632497b8b06 0x17ec6868aa898cb 0x25f64be86a098ff 0xdec0638bff0f3d) (w 0x9dc1a4834505b2 0x1dec38b8aa506ca 0x25c122832b0f52 0x9dc15883448f3f)) (q (w 0xcac3bd87170f3e 0x1c1c13b479f848a 0x9142fe82db05c2 0x31c38547079782) (w 0x17341b2802517fe 0x292c41289e30692 0x2a419587770eea 0x17f410b85b706b2))) (q (q (w 0xd225ffc097048a 0xcac38b879f0036 0x19ea3cfc3590152 0x26442598bef0d62) (w 0x1e7c41585cd0b96 0x20ec5ff827904ee 0xd6405487850e12 0x16dc12285fd18a6)) (q (w 0x18ac10b832b0e0e 0x19ea383c0971782 0x1acc33d4bff8d72 0x1c1c5ff84b317ca) (w 0x20ac2e685cb0566 0x314c1ac80a90f3e 0x9e413b8bc10c56 0x19ee2db82450bfa)))))) (q (q (q (q (q (w 0x21323cfc8450cb9 0x8741a44bff8952 0x91c02e8278843b 0x329604b8ca4991b) (w 0xc76325831d0ce5 0x13e4527ca4f0695 0x1b6c36e85630736 0x339e09a8b1e996b)) (q (w 0x2912649c6831925 0x2f52522c6bd0aee 0x12ec3714ce98afe 0x341e4f7816e9a03) (w 0x34361bd837d06c1 0x30b2688c13502e1 0xf443714c2d9366 0x14dc2d44d298c96))) (q (q (w 0x350630089289a7f 0x144c095845b1525 0x1662549c0970a2a 0x27346a3c783101e) (w 0x4746364d67931e 0x12542b284f698db 0x25c3878ca51ad7 0x4e419983649ae3)) (q (w 0x1bfc39780fe9afb 0xabc1104d8b812e 0x51c080817a9b1b 0x157c65688549b1f) (w 0x14526c9c1351b23 0x1bd45ec4cf999f2 0x365e37a88f29b2b 0x19026ccc6610be5)))) (q (q (q (w 0x4c00a42b98572 0x564468011001a 0x4d409c813f1b15 0x33ce2948cf2911b) (w 0x215c38b88251095 0x366e07a86a110be 0x3676024804d0a41 0x2c5e34c8467162d)) (q (w 0x367e1f8813d06cd 0x145269bc44f1a6d 0x117a6d0c12f0b22 0x3cc3878da38fb6) (w 0x49c0b9816f007e 0x10fc27d4da5812e 0x1f4c3c1870301e6 0xd9c094804508be))) (q (q (w 0x27846688da503aa 0x16443d487431426 0x33e442f885710aa 0x10fe04b812f0d42) (w 0x25c2c785930e9d 0x276e19689da9b4b 0x369e09781f702e5 0x2c5204ac0970129)) (q (w 0x25c0424b15812e 0x2cb604b8b2c810b 0x2ed2432c09710c9 0x25c4c84bb5812e) (w 0x1bfe04b86fe9323 0x1c0a003c097000d 0x25c3874703812e 0x1c1604b87048e1f))))) (q (q (q (q (w 0x1e12385c0970e15 0x25c3c34785812e 0x1e0604b87808f0f 0x1cb2384c0970e11) (w 0x25c14e472d812e 0x1d3e04b874e853b 0x2fa2620c0971881 0x25c60f4be9812e)) (q (w 0x110e04b8442983f 0x4c23dbc0970f6d 0x25c6404131812e 0x218e04b88629903) (w 0x356a6a8c0971aa1 0x188444f4097812e 0x1c2c3b9824e8c43 0x1a2c30a8a8a9ab7))) (q (q (w 0x211638288449b53 0x36ae4d182171235 0x19026d6c6650cd9 0x16dc55485cb0966) (w 0x94c1b94daf842e 0x1b84625867d0d12 0xdcc12982aa8dc3 0x312e33e86890d7e)) (q (w 0x19b616682c30cd9 0x1da238dc6ff0e35 0x341a6d8c21f0e16 0x36d60778db3826a) (w 0x12526dbc6490cd1 0xee42144db98e1e 0x36f633c85e29b77 0x21543d4882d06ca)))) (q (q (q (w 0x55c2914dbf90be 0x19ca277c4ef0d3a 0x1bd445a85238c86 0x340625c8d009b83) (w 0xa2a6e1c2170691 0x1b6a6e2c28f005a 0x7ec45c46898d12 0x14c42d94dc783ea)) (q (w 0xb4c16881ce9b93 0xb4416384249b97 0x1cde38187369b9b 0x7dc6e7c12f1a0d) (w 0xa7c15283d69ba3 0x374e0638d8a854b 0x3492671c3a719c5 0x14fc2864d258d36))) (q (q (w 0x11fa6eac44f0226 0x375e227850d0056 0x3766195813506c5 0x376e2cb812f0a29) (w 0x272a6eec3211245 0x18dc36e89cf0dea 0x37864e38ddf8c62 0x19a26f1c41d0c16)) (q (w 0x1b726f2c6310c66 0x378231bc6310c6e 0x1a3c5b64de1883a 0x4546518351184a) (w 0x3096107834e96db 0x379e3f087d508bd 0x2bee2af8afb10bd 0x6026f4c6831755))))))) (q (q (q (q (q (q (w 0x2d840888deb8a86 0x17ec51089229bdb 0x288615482a70bfe 0x266c4688a5f160d) (w 0x266e06e8115021a 0x37826efc41d1bbd 0xa0c11c4de18a8a 0x17ec4cd83570302)) (q (w 0x128c24e82a3185a 0x18dc4e58ded094e 0x10746f08de3137a 0xd4406a87ba9bdf) (w 0x174a6f8cca302f6 0x37c44cd85f91442 0x37b431a86311bde 0x10746f086371396))) (q (q (w 0x32fa31acde3137a 0x1a9c341834f050a 0x10746f682a30d56 0x18d44e342859bc2) (w 0x1bd45b24285850a 0x5fc06681808c6b 0x2bc6578827a9443 0xa1c4918245154a)) (q (w 0xa1e2fc82fb00b2 0xcac1228af106c5 0x1eec0a4840695e3 0xd64143817f1442) (w 0x26f41ed82a9054e 0x1aac142893d1bc6 0x2552154cddf138e 0x377c4e382a91466)))) (q (q (q (w 0x1a9c31a89c68553 0x2d3c20e836b139e 0x345c4e5436b8552 0x37408588d10c6e) (w 0x1e8c52582870302 0x2d3c092832b06c6 0x26cc01b85d88217 0x16410782170302)) (q (w 0x271c2ff8af104ee 0x1e943bc810b0d56 0xc84491824506c6 0x4941b589550656) (w 0x18c417d82a9169e 0x378c4de841d07b6 0xd22085c285127a 0xa1619582451512))) (q (q (w 0x42a143c2451549 0x914567410b9bc2 0xdae0328c6a8553 0xca449e8bab1649) (w 0x1dd44f18361050e 0x248c151824504f6 0x18d44a389548c6b 0x248c03285bd07b6)) (q (w 0xbec1928321002a 0x128c253810b1aa6 0x271c6f189bd093a 0x3772085c41d1bbe) (w 0x378c4de810b0bfa 0x26cc30986688217 0x18cc6ef89c70216 0x7d40b9410b8c62))))) (q (q (q (q (w 0x18de30a8de48c6b 0x8f4122836f12a9 0x5fc0a887ba91a3 0x1d0c0b847bb9442) (w 0x18de31b89b29467 0xdba30cc619199d 0x91413d49b384ca 0x2b3e1b5827c9513)) (q (w 0x234634e833711a1 0x24f44688a8912a9 0x17f413e827b042e 0xdae1b5892291a3) (w 0x255449e82170509 0x1eec0a980dd0222 0x22c4298817f0302 0x17f417d805906d6))) (q (q (w 0x2342142c6371246 0x42c17d82851872 0x129c4d389230bfa 0xa1631b849d0946) (w 0xd141f582bd0e0d 0x278c525832b050e 0x20942e58775105a 0x17f42db82170eee)) (q (w 0xdbc5d383708e0f 0x7160e285ca8f77 0x128c2538a31134d 0xa1614289c7093a) (w 0x1a5c5cc83371365 0xd9c3788b828d2f 0x1dd44f1882d195a 0x17f409a806504f6)))) (q (q (q (w 0x151445848d1848a 0xc9400a8a0911a2 0xa9c17d869712aa 0x42c25384a3093a) (w 0x273c31b89230bb6 0xcc43ef4015850a 0x117438287810d6e 0x35f45c185e50cb2)) (q (w 0x86410987a9105a 0x2bec42f885710aa 0x260c31382450abe 0x272a313c5fd0b6e) (w 0xcdc60983531336 0x37a437a8b208d2f 0xcdc5a486970472 0xa8c17d862712aa))) (q (q (w 0x16f42ed810b054e 0x273c49186370bfa 0xa8e00a89c7050a 0x217c3bd82fb159d) (w 0x248c31b85fd0d42 0x1bd460989ca854f 0xa8c6a982a7041e 0x273c24e84a3094e)) (q (w 0xd9a153c015138e 0x4d45e086278de2 0xa9c4aa82451b26 0x217c42a87a9105a) (w 0x12741518d530d42 0x248c2fe84a70946 0x544e38285139e 0x165c28a40158c6e)))))) (q (q (q (q (q (w 0xdac458814b11da 0x9f411e836d024a 0x21543bd89e104ee 0x42c17d86a110be) (w 0x85c14289cf0bfa 0x5449e89230c6e 0xa163a08ce08217 0x251c4e342a38f3a)) (q (w 0x1c1c13b410b8216 0x42c4aa8245054f 0xbec00a893d042e 0x273c49186370bfa) (w 0x42e0898180802b 0x368a00ac3210029 0x18346f2436b8e1e 0x174200ac015137a))) (q (q (w 0x5ea24ec5d31a92 0x14c59944a38206 0xdc067843480a7 0x25ac37c89ce894f) (w 0x27846684637802a 0x139c679469790aa 0x234637c89c69163 0x1fc2a1814b02fd)) (q (w 0x248e19b836e91db 0x24f6486851106cd 0x255615a82bd0b95 0x1aac31b8541138d) (w 0xa9a31bc637138e 0xa9e2fe8245042e 0x1aae196832f1769 0x145a38dc71b00cd)))) (q (q (q (w 0x364a4c1c45d027e 0x217c3d48245127a 0x156249ec855105a 0x156628a84f9024a) (w 0x25ac468861f0c6d 0x341200ac9cf002a 0x1e1c424405780ae 0x83c14546378cba)) (q (w 0x83c1a548d18b96 0x266e10b834492d7 0x5431886330cdd 0x18c602c828e802b) (w 0x18ce109830304f9 0x2b0c288813505bd 0x38c0b849b38b6e 0x11042e649bd8256))) (q (q (w 0x117448642198432 0x90c3824247848e 0x4cc38749c78f02 0xfc66849cb8256) (w 0x2826022870e939f 0x1e120c6c3830319 0x109a1efc3e707be 0xe6c1ab43e787fa)) (q (w 0x2bc604781ce959f 0x21961a5821110c9 0x1b72592c5831a25 0x4645764b338736) (w 0x2bb603f898c8233 0x8ea5a4c6750bc5 0x4cc0b84b658c2e 0x11413d4b9980ba))))) (q (q (q (q (w 0x30e622f803f174f 0x5a438785170fb6 0x10c6e94c6b80ba 0x21544f08cf90a26) (w 0x358265fc8a30d42 0x145a667c1f7025e 0x90c3814cf3899a 0x30e463587d304f6)) (q (w 0x3cc0718515099a 0x31ae481813519a2 0x145a682cca509ed 0x344e4e5870f08ba) (w 0x1254222854b09ed 0xe1c2a94d178f9e 0x17244268c1f070f 0x16dc54986410d72))) (q (q (w 0x38c0798d131082 0x12dc27b45c993c2 0x17245da44b7887a 0x14540b4863304f6) (w 0x172607180f313c2 0x16bc530858311ad 0x1dec2e4858d0df2 0x20942db84b710be)) (q (w 0x20b412388571426 0x1be44e186a110aa 0x21322e4c0ef0df6 0x1ae6317829b0efa) (w 0x3cc1a080070b92 0x20b412385b701c6 0x1be44e186a110aa 0x2434267865c8b93)))) (q (q (q (w 0x2fbc5c6826b1706 0x1df616d88411092 0x158c31c83d30dc5 0x2f8c67788c51316) (w 0x344c37c877c921b 0x215441689e1121a 0x12dc07180f301de 0x215c50988250b6e)) (q (w 0x160c633477d8d42 0x1f3c2228d6a9317 0x19e432e85e2983f 0x23cc2d18bd898cf) (w 0x16bc53083d3149a 0x15bc2a488d70df2 0x158c4f08d131016 0x1f444024cef8df2))) (q (q (w 0x3334266856f0b32 0x33bc09585150a2e 0x333c42a89e10df2 0x110427c84b1085a) (w 0x1a8442b8a1309f6 0x2a4c22d8c088fa3 0x1c35c84951813 0x159c6b0812b1396)) (q (w 0x91c37d87d103fa 0x215441689e10b6e 0x13e4258842d0682 0x215c50984fb0882) (w 0x1be44e147d18d42 0x168c64e47d18fa2 0xf4c52285af149a 0x8040344c9d802a)))))))) (q (q (q (q (q (q (q (w 0x35ae37c892899df 0x30243f047d18fa2 0x278400387050d72 0x201c2b74c09905a) (w 0x202c2b747898f12 0x145c28989cb199a 0x12c4216885513c2 0x215c50984f909f6)) (q (w 0x377e2c685ae9bbb 0x120422c8de18a26 0x158c42a89e11bc7 0x284c27d843b09f2) (w 0x379630686a110ae 0x30e46f4c48f0add 0x7f43ed880b1bba 0x1640b881751396))) (q (q (w 0x217c3bd87431bca 0x13e427d84b1085a 0x176c35088571426 0x284c27d84410df6) (w 0x378a6f2c6a110ae 0x183420c817500b2 0x15bc247845e9bc7 0x272c0fe87db1016)) (q (w 0x1640b881750266 0x378a6f6c4590902 0x21544f0885f0e86 0x13ec27c843b0ac6) (w 0x379435088571426 0x4cc60447d18fa2 0x7f42b38d610256 0x13ec258842d10aa)))) (q (q (q (w 0x1a8442b8a1309f2 0x327437d89269bc7 0x333c46c84f90ac6 0x11042db8de3117a) (w 0x1a8442b8a1309f6 0x24a26f1c7d10682 0x272c66684950b26 0x10ec6f685170a26)) (q (w 0x13e427d84b1085a 0x1bec48f860d1242 0x21544f0885f0e86 0x378c35088571426) (w 0x215c50984fb0882 0x17243e8c7d10d42 0x378e4c58a608b93 0x1bec48685db0b91))) (q (q (w 0x284c41287d101de 0x1df22e4c6a110ae 0x17263e885c90df6 0x1c3c28b805d174d) (w 0xed420d477d9396 0x9ec128829905ba 0xed60b381690c66 0x18ce28b84cd08bd)) (q (w 0x1ebc3b783b50a2a 0x1f6c07787050e06 0xed607980e30efa 0x145428b84cd1871) (w 0x4cc37d83b4921b 0x1f0c3be87db121a 0x21544f0885f0ef6 0xed607180f30d42))))) (q (q (q (q (w 0x23142e6820f1bc5 0x215c412842d0862 0xed407780dd0d42 0x262c46b43b58682) (w 0x83c37c88c593aa 0x1dec67c816904f2 0x3bc06e86a110be 0x1ae631686b8921b)) (q (w 0x5a413c820f1189 0x243437c863301ba 0x1c0c3ed876f04a2 0x278442f877b0e1e) (w 0x3cc07786a110aa 0x5ca319c2fd01c6 0x18cc099805d0832 0xed4350885f0e86))) (q (q (w 0x158c6ef43b58df6 0x10bc5f185130c67 0x278442b8a13076a 0x1f442e486a110aa) (w 0x18ac6dc43b59ad6 0x17261228bc11afa 0x1f4c1368bf30f05 0x17241b5845f1afa)) (q (w 0x33342588441139e 0x1ea427c84fb1a22 0x2094509885f0e86 0x1334481882d10ae) (w 0x278409a851519a2 0x1e7a3e8c6a110aa 0x2f0438283e107ca 0x21544168247127a)))) (q (q (q (w 0x3cc266836a8f3f 0x103c13d48c581c6 0x2b84121805d06ce 0x3cc071879f118a) (w 0x1dec3a187a90fa2 0x3344266890310be 0x21544f081350a2a 0xed61da8d6b0d42)) (q (w 0xff41b682fb19f5 0x25bc4788c0b17b6 0x309413e440f92b2 0x29342d18bd48f3f) (w 0x30945c649038b5e 0x21041e9879f17de 0x302c614479f8652 0x1e7c486c8c11186))) (q (q (w 0x2eda3cfc40f0b7a 0x16f448685bd07a6 0x302c1928bda921b 0x25644b7889111e2) (w 0x21343cf8065121a 0x158c2a685670aca 0x217c3bd83b509f2 0x215467c812f024a)) (q (w 0x284c41285b7096e 0x35323cfc6a110ae 0x2b2c426490d878e 0x215427a854d0b9a) (w 0x262e06e8857104a 0xe1e33b83870669 0x25c4570cc0d12b5 0x262c1c3884d0d6a)))))) (q (q (q (q (q (w 0x1a8442a8341121a 0xe1c426498b81ba 0x262c20785650d62 0x30243cf80ef02d2) (w 0x86425b89cb0e16 0x21541da83410b6e 0x2094509885f0ef6 0x4ac09286a110ae)) (q (w 0xe1e67c812f0266 0x1e7e4e18b8712b5 0x2e9e4b8898b979a 0x31521c0c3810669) (w 0x18341bb85ef17ea 0x25144b383370d36 0xf1c5db4c25802a 0x21342da8c251853))) (q (q (w 0xd0437983db0702 0x2784289845910e2 0x183412f8d988703 0x259c00a86df152e) (w 0x27842898459128a 0xff41ba45b590aa 0x28ec2da4c258d36 0x16f45d383810d5a)) (q (w 0x158c0978125076a 0xdac267870b09f2 0x215c50984fb0882 0xe1c67c812b0266) (w 0x1a8442a89e10a26 0x16d637a89708703 0x30944784cfb92de 0x30964e0895912de)))) (q (q (q (w 0x309437a898b19f5 0x4941da83811317 0xe061c38cf9025e 0x9e413e82d704a1) (w 0x366648683569a9b 0x83c07780dd076a 0x3cc381876f1a9a 0xe1c1c081690256)) (q (w 0x217c3bd8cf90266 0x4bc1c3898b0d42 0xe061da8cf9024a 0x303460980350241) (w 0x262e58684f8870f 0x284c1c08de38b1a 0x256a6f2c6a110ae 0x37c64868def97e2))) (q (q (w 0xdbc46b83c51449 0x8f432e8b82944b 0x289642a882d144a 0xbec440806504f9) (w 0xf1436984250b8e 0x2f3451288c112b2 0xde414c8df112e2 0x2134194833506fa)) (q (w 0x153c2c7884309ee 0x1c2c2478da10a96 0x3bc0718c090e06 0x86425b8de501ba) (w 0xed41a085b7048e 0x2094509885f0ef6 0x20b44f0885710d2 0xdf61c086a110aa))))) (q (q (q (q (w 0x377440284cd0efd 0x13ec2588ccd0ade 0x289642b8a1309f2 0x272c387805d02e1) (w 0x37962c989709bbb 0x1f4c28b800508bd 0x12543c189cb1bba 0x1d0c4b48de51be3)) (q (w 0x333442a89e110be 0x284c27c84fb0962 0x304a6f2c6a110ae 0x37ce5f98953041e) (w 0x165428b8125174d 0x37cc6f884cd0b26 0x209442f87431bca 0x12c4666885513c2))) (q (q (w 0x284c27d844109f2 0x1e7a5d3c6a110ae 0x165428b8bcd024a 0x21544f084cd0b26) (w 0x272437a89cc8f3f 0x37cc3cf8df09be7 0x12c42208ba71bca 0x1d0c27c84fb199a)) (q (w 0x278442b8a1310be 0x9e25d3c6a110aa 0x17428b8de5808a 0x5a46a64df18266) (w 0x231438185170ede 0x278442f877b1be2 0x37ce07180f310aa 0x3bc06e8d9919f5)))) (q (q (q (w 0xed45d38df3041e 0x37d6350838106fa 0x2434460839706a9 0x30d41ab4397981a) (w 0x83c61086f5041e 0x2e9c0778df301ba 0xe041be8df50d42 0x34c41ab437d876a)) (q (w 0x173406e80ef041e 0x10b4218895d09f6 0xfd21c0c8251426 0x125419887b51b42) (w 0xd9438182e10de2 0x24f45e08d13096e 0x1ea42db8245048e 0x215c4128a1310be))) (q (q (w 0x145466884cd105a 0x1a8442a89e1026a 0x10c63e880e301e6 0x1cb46d287b507e9) (w 0x84c21f82d9096e 0xd9c33c833104f6 0x90c6ae805d1be2 0x1dec3d48431118a)) (q (w 0x215c4128a1310be 0x145466884cd0fa2 0x1a8442a89e1026a 0xbec5f083668863) (w 0xf144628c6b0486 0x18ac4b488cf1782 0x1f4428a80ef0862 0xe041be813519a2))))))) (q (q (q (q (q (q (w 0x1ea43bd89e1105a 0x1a8442f885710aa 0x28ec493437d876a 0x110460485650703) (w 0xd0427c84fb0ac6 0x19f4099812b122a 0xdd434d891f0b6e 0x49409788d907fa)) (q (w 0x325c5f844319222 0x12dc21880dd01de 0xdd434d891f0b6e 0x49409788d907fa) (w 0x284c1da891319f2 0x1a8442a8857104a 0x330a396c37d1222 0x7d446c83fd1962))) (q (q (w 0x133424a871f00d2 0x4ac4de85171ac2 0x45c659803b1812 0x16f41a083c51762) (w 0x21544f0885f0e86 0x16341da89131222 0x13e42588563199a 0x215c50984fb0882)) (q (w 0x245439689210d42 0x145a08bc5b706fa 0x10c43c1803b120a 0x45c5d8879f1966) (w 0x249c58388bd078a 0x33342b184b11852 0x24542de84f909f6 0x278442b8a131242)))) (q (q (q (w 0xdf448986a110aa 0x72208bc72d076a 0xf141ab8b6b19a6 0x3bc45e80150b7a) (w 0xed4489811701ba 0x634065411786fa 0x4a419981fb03ea 0x1d2438f870f00d2)) (q (w 0x12c422089cf092a 0x13ec4f58d11199a 0x145466884cd09f2 0x163c494418d826a) (w 0x10c62c185ae876b 0x1bd4494472d8b1a 0x1cb43cfc9270e93 0x284c0c680ef117a))) (q (q (w 0x217c3d4874310ae 0x145448a892110ba 0x1a8442a89e1026a 0x23208bc37d022e) (w 0xcd2046c81300d6 0x32921bec221052a 0x1cb621781330256 0x1ed625889e10a26)) (q (w 0x25943e8c6150a45 0x7c013827d05f6 0x4ac42f877b194a 0x10bc27c84b10266) (w 0x13ec42a89e10a26 0x33e435088571426 0x241637a896e918b 0x26e2462c971118a))))) (q (q (q (q (w 0x106413e493d92f6 0x1ed400f80271806 0x1d0c27c84fb118a 0x215c509885f0ef6) (w 0x231667c86a110aa 0x2324dec563145d 0x220c2c181cb0322 0x329425684b50172)) (q (w 0xbec04e89bd09ee 0x353413e824108b6 0x2434107823304f2 0x217c395877b1b32) (w 0x1dbc39288571426 0x2784289842f0e06 0x230c46f86a110aa 0xa4c12849bd92ca))) (q (q (w 0x35346c6822104f6 0x26f64de8cfa84a3 0x27525d3c93d11ad 0x1be45f0cba70df6) (w 0x3cc0b38169137a 0x45c46280dd01de 0x4bc099812b026a 0xf1c21448c599f2)) (q (w 0x308613e82fb137b 0x1dec652801f004e 0x33e4099812b10be 0x21544f08513085e) (w 0x284c27c84fb0962 0x235a61ac6a110ae 0x102420786f517f2 0x25645d188f097f3)))) (q (q (q (w 0x31ac5838bf898d7 0x9e413e823d05f6 0x30d43da801f004e 0x217c3bd84f909f6) (w 0x4d409288571426 0x1a8442a8cf9025e 0x2dc440842497f3 0xa4c19c809d1402)) (q (w 0x88415b8355055a 0x1cac1a0820f1b1a 0x303446e83c710be 0x116c3928c21002a) (w 0x1dbc385876904a2 0x217c3bd842f0e06 0x21544f085130682 0x83c1ab40b78d42))) (q (q (w 0x308617d84249103 0x2f341e2888104fa 0x103c37a888191ae 0x3cc0b38169016e) (w 0x10245fc80dd01de 0x4ac099812f118a 0x45c67c8125026a 0x2de350885f0ef6)) (q (w 0x59e095842d1949 0x1a8442b8a131bc5 0x25c25fcc0b7118b 0x15bc2c98c358df6) (w 0x3bc42b8a131a2e 0x1ae437f88050e1e 0x3cc0718855000e 0x152c1a081350266)))))) (q (q (q (q (q (w 0x28404748058d42 0x6440c988130556 0x36640e580310596 0x230c4b783d3039e) (w 0x28600a894511be 0x12ac2b485990df2 0x158c2a588050912 0x3bc06e80b70b1a)) (q (w 0x1c0c407812f024a 0x4cc5fc80f301c6 0x59a402c117026a 0x160c4b74c978266) (w 0x1bd437c88c30142 0x49406e858d0b32 0x4cc381880f025e 0x122424584ab026a))) (q (q (w 0x45c40284f7192e 0x2dc35088571426 0x2fe407180f301de 0x12542c988808143) (w 0x59c27b48058a96 0x4bc0998135100a 0x9f45008c2082cf 0x253c46e820f0462)) (q (w 0x302c2078c0d072e 0x166437a80150812 0x1224350885f0ef6 0x1ae405081670916) (w 0x1c0c003870f101e 0x1dec42a81170682 0x1a8442b8a1310be 0x3cc07780dd016e)))) (q (q (q (w 0x4cc09a812501c6 0x2865fc8169025e 0x2fe40508d3319e9 0x1c3c6c68df08143) (w 0x37c20b3c76b0efa 0x1ae43b380070442 0x2320b4c9e1052e 0x204c1558bd505d2)) (q (w 0xce419d8195011e 0x72c0e782330462 0x25bc1e98d9906a2 0x544b288df1186) (w 0x1dbc3b48250811b 0x345a128c7030e16 0x160c04642978916 0x125425586f512de))) (q (q (w 0x25c446189690b1e 0x145c26680ef01ba 0x28468e8167016e 0x27845fc80f301c6) (w 0x45c42f877b10aa 0xa5a046c6a10682 0x23437c85990926 0x205405b8517099a)) (q (w 0x38c0508d1d02ce 0x21544f08bf901e6 0xd0408b885f0ef6 0x23635088571426) (w 0x9145448d8d04f1 0xba6385836b0ed2 0x2f821cbcba713a9 0x2342cb897101de))))) (q (q (q (q (w 0x23605b8bf9022e 0x1dec6ae8acb1be1 0x103e42a89e110be 0xd9c1b286f11b79) (w 0x1ae6207836b048a 0x16344ac84311181 0x302c35c8c0b17e2 0x111424585990dea)) (q (w 0x145c266882d0f52 0x34740b388150f9e 0x217c3bd885513c2 0x215c50984f70682) (w 0x3bc06e86330d42 0xdaa35cc0f301c6 0x5a41e2840f177a 0xd04315862d119e))) (q (q (w 0x2154416885f0ef6 0xd941f68c6682d3 0xfb621f82450552 0x103e13c8d8d04f5) (w 0xfb446b83c51bdd 0x145c41687a902d2 0x278468e81671092 0xd0442f877b10aa)) (q (w 0x37435c85970d42 0x38c28b84cd01de 0x1a8442a89e101e6 0x2dc5fc80a1011a) (w 0x2866b5808d822e 0x2a7205bc01f1949 0x145c0b884cd003e 0xaac0c981e282cf)))) (q (q (q (w 0xf3c65982e500a2 0x2fc41fe8bdb06da 0x4d4097891111b2 0x5a600a83c5024a) (w 0x12c428a8ccd02cd 0xe020b3c4f909f6 0x22f41ba8b070cfa 0x244446c816907fa)) (q (w 0x59c0928135025e 0x13e42b180a11226 0x45c48e8921122a 0x215c509885f0e86) (w 0x234350885513c2 0x249c2c18c9c8143 0x22f449481698dea 0x284077812f11b2))) (q (q (w 0xed454e41e3811a 0xe062668921122a 0x2341dacd6b1225 0x145c079838087db) (w 0x21544f081e30a2a 0x23405081170d42 0x64411988028703 0x10fc19488d906aa)) (q (w 0x1c3c689803b1aba 0x158c2a581a7092a 0x248448a838109ee 0x38c07988571426) (w 0x78c28a8517099a 0x2444350885513c2 0x3bc45e83c517e2 0x45c48e80a101ba)))))))))) (w 0x1c0c08d07da 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,963870386419851397),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,235),(20,66498889919007499012456581),(23,972885831676248197),(41,118758464233607),(42,9076798002144061571207),(43,9076770979996205637767),(66,38365811920806453636391324482660539411576364630033),(70,448185073570311961972239048729),(74,389300641935207681905832873525591345864708),(75,28317776298909169624835092882556359134184931999748),(76,100063947726902),(80,448185073570311961972238917652),(84,1491011),(85,14429708423),(86,7600914342913118437519),(91,30225949706249592599814150),(101,15827531609519291531283),(105,1544768760739938326),(108,1044962121640239237),(109,7748447747163028619411),(133,972894627769155717),(139,448185073570311969668955021337),(140,8449599696438547423365),(145,1044962121640173764),(147,10330559504839942021139),(148,1396149973036507155),(152,3456759802610970293228846808983953707041439748),(166,11363757329598631878676),(173,1053968221315735687),(176,963857191877664901),(179,465562775817001839479646700767038520082452),(180,54710092159729397503303720),(188,972870438513459348),(198,321047155025504792637797505635759971279747843262455828),(208,1860056473481789490),(209,1139536614571647157),(211,8117436686676624883860),(212,139101174407337),(225,8560316189677756973254),(226,267426484283635801780595769380),(227,4464580488032411901977),(240,9335097462319832506541),(241,448185073570311961972238917655),(259,1130524467044843668),(260,20737630312),(261,16980287641),(262,1802453),(268,107598235323386772274356229),(270,11363649242107861958661),(271,10773348923201055662084),(272,10773348927599370608644),(274,8560081978854747472005),(291,108203325431501441642864647),(293,12544240884268098854917),(294,10846928735012546469894),(295,10847144907794660253702),(296,3300651863796856685990537217635618789364121604),(322,15827545123067422515222),(323,11437445230550093045801),(331,67797524066769466065320534453101543428),(334,1806001728584532012),(337,11400326545377130127382),(338,864795044384989340),(339,38387195256937462955900969),(340,93695551328666361425813529),(348,1639378441399271461),(352,130870204740245898366582796),(365,13208337187768912715823),(367,7261830578286269596025549368918022),(369,128452426897000134244352014),(372,27038940065497935760720324146815004708817416011780),(376,131404995559591),(380,1053948427824783505),(396,1053948428160475281),(398,139103791587473),(410,14905230450026009223186),(436,257522661221262928768196198422),(437,30830486412040401280090116),(438,104465886920854),(442,1107989974220185750),(446,8194816467083355486296141260275716),(448,448185073570311961972239335449),(450,96114251792847536963043358),(451,626461740068109465145184551058),(452,1270082716897075218),(453,124826092160020613624643610),(459,815220810108928028),(474,105564391546920),(476,1053948428361777309),(478,7084401004151520624668),(484,128655814000823),(487,1031424932129906845),(492,1135011022027219100),(495,14905541226988472623148),(499,106115154444447),(502,475423685177574589033184141337),(511,1031445275444158612),(514,74357571847317936231596180),(519,6004316231099598000573751083728900),(533,2924853),(536,16980361373),(537,108311694327940),(538,109411205955716),(539,116008275722372),(540,124804368744580),(543,164714279970301531296650101534891767488537),(545,3099395315889445421062),(546,1459221259950268420),(555,1026937276964839556),(559,1468229558850871302),(567,8191327264457945718919),(568,1035945575865442438),(586,15053020595190753755202),(588,112709740839044),(590,71335183677961894102401192),(591,113809252466820),(593,972894627769270419),(594,120406322233476),(595,896324638145159302),(596,224307217989731),(603,107606942200102012205047885),(606,887303695062114436),(612,1468229559052197894),(631,999917878961954963),(632,9224480046622621188243),(639,16711868569),(645,2072789),(656,999917878962077846),(657,139103792046256),(659,14430101654),(661,125908511531215),(666,2040021),(668,16711852215),(680,10404369007379187195922),(681,15237560095721850101786),(684,6937425948963224918994654444838997),(686,127008022667411),(687,206716307021865),(706,139102651064525),(730,105561505865792),(732,213861857525859),(740,32704555890997843541900107150508521062232009785348),(747,9335115476717939490980),(756,129757875667111),(758,950343643813716100),(761,1071984270166769830),(763,1031423831812808851),(773,2040039),(780,2040037),(784,1121489226148790296),(786,16711876777),(787,93696436993080272397582358),(792,1044931881915957257),(793,778333),(794,10330316306611169271816),(795,38085258972469627871150124),(799,1639370194458083372),(800,1639378441399271468),(809,1135037413527748780),(813,1648378493358686254),(814,1648386740299874350),(818,131407076245678),(822,130857454379173),(829,7261835529744121302002566739337252),(835,8781695141208258961583),(836,139104060407987),(841,9076770979996205965510),(843,1697904892972556313),(852,136905708314840),(853,2150190453584401461496005454520324),(861,14905536733288342437946),(866,990910679572709523),(880,42041622594786862517239748106011254934),(895,1751936540138848260),(896,11437553313091718209561),(897,1769950938648330244),(898,1787965337157812228),(899,89767428043307229095829545),(900,1751958533056086060),(901,1823994134176776196),(902,3318039),(903,1842008532686258180),(904,1878069770868924493),(905,74357571806784438597238932),(906,3514653),(907,3547445),(908,9076816018191838306482),(909,19948161548430509430849540),(910,3252489),(911,3350793),(916,3350799),(917,3547409),(918,247614304797877565876598923268),(920,3252501),(922,3318037),(923,163424406791147737239764647940),(924,689132665060360244),(927,15532302638996890222600),(928,3514649),(929,3547417),(932,92367366332456),(933,2474681780119004701627357191184404),(934,128655813959861),(935,262470492037476332793191841836),(936,3547421),(937,1031423832416747653),(938,3514655),(939,3547423),(943,3350817),(945,3219749),(946,3252517),(947,3285285),(949,3350821),(950,3186983),(952,3252519),(956,3481897),(957,3547433),(959,14352044320389790793794),(960,1783483730447679532),(961,14499618272979467206722),(962,1819512527466643500),(963,1842030525603495980),(964,307041169708493860410606764060),(965,14942340130748496445506),(968,218259904036963),(969,222108194734179),(971,2531609),(972,3121461),(975,138549740380200),(976,2924855),(980,3547447),(981,216060880781411),(986,8376882782729185208337792598466564),(987,311992928795602618697247981598),(988,3350847),(989,74357424264358147099312296),(991,160950945671151468505186172948),(993,3547457),(994,3187015),(996,3252549),(997,3285317),(998,3318085),(1000,16980418736),(1002,3252551),(1003,3285319),(1004,3318087),(1006,8634116662475879710870),(1007,229256362475570),(1008,14610298737421724516418),(1009,15053110685878018850874),(1010,3318109),(1011,139101979811997),(1015,9224412492627606724791),(1016,12581242475300793319484),(1018,3514709),(1020,3394592769463879655455),(1023,12953493677),(1025,756685010740740136),(1028,1026900988382969956),(1030,981901280825409620),(1033,864771401797632064),(1035,1134987379439861884),(1036,80273342496894),(1037,963850593599782998),(1038,819735405523927094),(1039,1035908187637710950),(1040,684627416702812184),(1042,3416421),(1043,3481957),(1044,196269000269892),(1046,3383655),(1047,3449191),(1048,3481959),(1049,1053948427959140509),(1050,2941239),(1058,1652857348336697348),(1059,810728206269186100),(1061,881506399244266231986032812052),(1062,227057339220018),(1063,107598382910851808959569961),(1064,126034354072493372836585513),(1065,15503401095),(1068,139103925969079),(1069,972877035851686038),(1072,26297272838392927807053849),(1073,51177427936563469212387987540404125700),(1074,6247244621162532862840330308976646),(1075,125908578640008),(1076,3416445),(1077,68916741526723104842367124),(1078,1117012568181407864),(1080,3383679),(1081,15385071003414905503780),(1090,15369183365),(1094,215421516141055859897210675204),(1100,169880721203220),(1105,548888),(1106,887309742174822532),(1112,139102651064516),(1117,972870438513442949),(1122,544992735892512788),(1128,7221112276277194897570290918531170),(1137,711649014467035166),(1142,100616656642201),(1146,139095536541757),(1147,10921089541962360733732),(1148,139103791849648),(1149,11342651540),(1150,9150409303414520447096),(1151,1802455),(1152,125359158239381),(1153,626464158842126434334149943360),(1154,1135012667737448512),(1155,186922681524277),(1156,125908376821907),(1157,15369674888),(1158,1139514621720789020),(1163,11437373174605322534943),(1169,1107989974220185766),(1176,8560329705973257527462),(1182,1139510222064173156),(1187,2039991),(1188,8560329705973257527465),(1194,13134550210374361653293),(1199,4501446939737518915604),(1205,1387199398966370324),(1210,76473007690308537493561500),(1211,1535741218305245192),(1212,11437553330685045284895),(1213,139103590326429),(1214,4464580473187864035348),(1215,11363464595622852796441),(1216,1031423831812767891),(1217,1540287703248461831),(1218,544992735221284884),(1220,1116972980930379896),(1221,186931875586068),(1222,118760544739464),(1224,484579372508127609298420768501293839138852),(1229,11363649245956354228265),(1235,981902380337037398),(1239,1035953266741813289),(1241,487333201014058060041471658415940423589911),(1246,139101174407344),(1251,17613609726801645310645872814238875652),(1253,15089828501747556081668),(1255,12617964789823162097671),(1259,28318010464902690997973752619012672195767316824068),(1260,1040440378728456328),(1261,11363577188362718978073),(1262,11363577188362450542617),(1263,869294245831483545),(1264,3383639),(1265,3383607),(1266,38385424085766964454301704),(1267,25691961310803128658108438),(1268,959366238378991749),(1269,10330568524683647590420),(1270,154487222747158),(1271,154487692648470),(1272,1396149973036736534),(1273,11437373172956055117855),(1274,6936791010669057171596),(1275,106114684674215),(1276,972894631594459269),(1277,972894631594729605),(1278,11363464594523139842073),(1279,1067452076055625780),(1280,1053948428495978655),(1281,13208364209916567396422),(1282,14563606552),(1283,8117540287063797440665),(1284,15089756444154457636868),(1285,1031443076219043987),(1286,3468379745758919294996),(1287,12654934865557425012774),(1288,2548021),(1289,3416405),(1290,1049444273005002792),(1291,1139538264443338948),(1292,968378385771675798),(1293,1040450275608510614),(1294,227806659411204209047674978316),(1295,118761551708365),(1296,118757524660360),(1297,1044941228167471268),(1298,513166414500880521990613024570865698897924),(1299,1053948428160475305),(1300,12953551017),(1301,103366375415972),(1302,1387138925356941332),(1303,139103590645948),(1304,2040023),(1305,1950072384023330824),(1306,103366241001619),(1307,117110606307475),(1308,106115624304809),(1309,1139548159443738805),(1310,990910679572783237),(1311,824258248953725061),(1312,120960709206164),(1313,138546787590209),(1314,139102919237789),(1315,9335106464568734785710),(1316,1053947328648847525),(1317,3416373),(1318,139101979771037),(1319,1535760461839237140),(1320,1535756613347213332),(1321,2924885),(1322,31435797993682745161973780),(1323,8523292078996316143748),(1324,1139511323186667668),(1325,855784546259771542),(1326,1802393),(1327,22885113960),(1328,16912425025),(1329,139103590383803),(1330,11437553313092724842521),(1331,139104194724069),(1332,7010478902823754031246),(1333,127005405552775),(1334,139104999612573),(1335,131407076188334),(1336,130857454641349),(1337,128657357594821),(1338,12953567401),(1339,127558718169257),(1340,139103791587497),(1341,2287643992258964013076),(1342,689133764974985270),(1343,106114214838408),(1344,13208413752811003355174),(1345,972861642219094161),(1346,118757524684945),(1347,106115489980583),(1348,89464348038150891925479432),(1349,1044961022799683748),(1350,8634116660276118233255),(1351,1044953875101622408),(1352,136904768807128),(1353,465523892308108917260761160676294680166404),(1354,1031427681043259565),(1355,1139539361270243502),(1356,89464347885020807342129157),(1357,1387141674270367780),(1358,262473514794756239832709087236),(1359,100617461989524),(1360,16712007911),(1361,99517748903997),(1362,1396149973036736550),(1363,1139539361270186141),(1364,107598235332395619655786537),(1365,102767402575407293557080149),(1366,3514711),(1367,1053948428361834670),(1368,89464348029142593159110694),(1369,11363577185613537116185),(1370,128655813959837),(1371,106115624206397),(1372,15973810349),(1373,9298230998519359766732),(1374,3468379729264902455318),(1375,1053948427489239197),(1376,810733700538114069),(1377,13208413748962577801223),(1378,1139538264443338916),(1379,99517749108884),(1380,11363577184513824161817),(1382,9335097462319832473764),(1383,99516809379901),(1384,2793753),(1385,15975272215088604815391),(1386,3210048751039303434262),(1387,106115490046111),(1388,3394583733124747935764),(1389,27808429941757935089778696),(1390,1040432131183337631),(1391,16979828889),(1392,9334921795540851081270),(1393,9224227824150620070042),(1394,11437373174605322436639),(1395,1396146124611698710),(1396,8560320698775009263749),(1397,10330415389651463372805),(1398,118760544739481),(1399,8523260544995784310824),(1400,544755279439118144215819878532),(1401,1108007568553975958),(1402,792726454291046533),(1403,127005338443912),(1404,26296424243129542303277076),(1405,36573843420999817516859428),(1406,118211795779732),(1407,8191196642473344655502),(1408,26296534923593984560586772),(1409,1053948428428943505),(1410,6715317451105014849557),(1411,1531292598487195668),(1412,1531292598487195673),(1413,16712122597),(1414,1818717),(1415,139100369068205),(1416,70730609925541309285965983),(1417,14496292957),(1418,2150128559605231334346751075393563),(1419,127008291619031),(1420,972895730301067411),(1421,9150553435095270719608),(1422,1116958684661604383),(1423,3468402264857574031380),(1424,869298644079460476),(1425,16980312269),(1426,139104060186781),(1427,1026924081684324520),(1428,1107994922022486151),(1429,74960337616136971368841336),(1430,314470321470415540720478142508),(1431,249),(1432,8117436686676624883865),(1433,139105000063037),(1434,187472571580438),(1435,972877037260972165),(1436,139101174407316),(1437,128655814000799),(1438,12581165904211053658180),(1439,703177750965524787600768081940),(1440,881489779466072385641662685252),(1441,14497276063),(1442,14497276111),(1443,120411020517533),(1444,13208422760010325221414),(1445,14093884489946221756467),(1446,1135024764445753439),(1447,118757524684933),(1448,106115624198311),(1449,138001327235220),(1450,128655813984433),(1451,12544925484194460246084),(1452,1108012515215138985),(1453,1053948428294742161),(1454,75564874335441879278280861),(1455,869289845570257032),(1456,103366240837765),(1457,139105000005820),(1458,8596993480850920480900),(1459,1135023662853726292),(1460,9076843046387410083975),(1461,125355601207437),(1462,972894630118334617),(1463,58337607609947170532606110),(1464,124807187701924),(1465,124806717800596),(1466,131404593086639),(1467,15973785776),(1468,1067447680156934276),(1469,986407080079966358),(1470,1108016912255041711),(1471,106115154444463),(1472,76473819410093227761827990),(1473,13208364209916567396390),(1474,1040435979809603759),(1475,1040435979809628310),(1476,999899734335545494),(1477,106115154436246),(1478,544994935452770340),(1479,8781650092015765151889),(1480,959375034069352613),(1481,972894629648466067),(1482,1139539361538695313),(1483,1053948427489345695),(1484,10330568516986596392967),(1485,1139539361538744494),(1486,1531292598487392285),(1487,9076870068535266418886),(1488,7969952822021810364549),(1489,869295344537821334),(1490,9297978755151536250903),(1492,16712007863),(1493,103366241173637),(1494,9335106468967116873896),(1495,68916889132195395157598356),(1496,68916889132202542184505492),(1497,229253879201812),(1498,2150190453584585897409895756611588),(1499,9335079442970970595496),(1500,96766755176457),(1501,11437260579116744433689),(1503,9261373529272213880982),(1504,13208364209366676987945),(1505,626468389160148870803238396049),(1506,14765711567),(1507,9150454357554480742416),(1508,1396149973036482579),(1509,139100838273117),(1510,869299739899117598),(1511,15237560103968791109682),(1512,139102986404027),(1513,120960776265887),(1514,981897982156210240),(1515,11437229051169969717255),(1516,119860593524862),(1517,869298094457880735),(1518,8117526758670581694612),(1519,3137817),(1521,186923151433795),(1522,37480722203628425615786028),(1523,8633945524590058242207),(1524,32038895664264827462058000),(1525,1396185707433091110),(1526,972894631594926228),(1527,1639378441399271473),(1528,103366375415956),(1529,1603340298196131876),(1530,1139542110049312935),(1531,9298127387684947132540),(1533,1396146124343336982),(1534,11437229051170506792998),(1535,15238848140609112014898),(1536,9334921795542864658580),(1537,10330559509787811454981),(1538,1031443076219551892),(1539,76473266007797407371567261),(1540,309052791132707841708386514007690637310213397489434628),(1541,869298644079050780),(1542,1139516820879220884),(1543,18858582120),(1544,4464580457792821968904),(1545,1139516820879220900),(1546,13134550210374026240036),(1547,76473192211793020410126481),(1548,139102986404019),(1549,9335043396581295685780),(1550,9335043399330074755220),(1551,67797524113813001131334822133936701444),(1553,9150242661430939549736),(1554,623976489227750945065361915934),(1555,9335165015761937146024),(1556,9335079442971306139816),(1557,89464347758918367367462917),(1558,1026940575633997924),(1559,127006882168968),(1560,968378385771700374),(1561,76170185763930494244798588),(1562,105561573007481),(1563,13134824933800324931652),(1564,807226369962101599172454383657),(1565,106114751381520),(1566,8634058129426028748932),(1567,76471568700152851159310493),(1568,14905446628855839596585),(1569,9076843046387410460847),(1570,869298094457880751),(1571,972895731106373767),(1572,1022575348155624620311491878933),(1573,76473819410093227157823638),(1574,126035128849273411609174061),(1575,959372835784401053),(1576,106115624304785),(1577,13208332683068297371689),(1578,626472017450429907411179978940),(1579,9150661547879103561848),(1580,127008090284168),(1581,14094388902450336088115),(1582,76473708657583836319948920),(1583,125908578640070),(1584,9334921796642577686697),(1585,9335178529859219923118),(1586,8634058124478226407589),(1588,15827450544176243048456),(1589,76169447826614099730939934),(1590,959376134184804486),(1591,1044953874564186245),(1592,609136625549358428175966994566),(1593,127557845958789),(1594,12953452607),(1595,7969952822025031950483),(1596,999917878961954951),(1597,96217938927756),(1598,74961444515344891086233720),(1599,4464575992129231691817),(1600,3456759802610970310560007358970267057571020804),(1601,7527064310176384426126),(1602,14497210527),(1603,1035950524204638342),(1604,65288672737233518396997672),(1605,118759403757701),(1606,89464348038143194538647559),(1607,139105000005852),(1608,139103590645979),(1609,74659582049377999683526804),(1610,14899937373),(1612,114852565098902885036040252),(1613,127558718431408),(1615,16711983320),(1616,1540282755446136863),(1617,118757524668551),(1618,30225949706249592599789572),(1619,8412530547011919970436),(1620,990912328840544404),(1621,1044961022799421613),(1622,227055460081686),(1623,1062977070912282788),(1626,76473782525558394936655892),(1627,104465886789671),(1628,85840706476247293465100300),(1629,85839452097665674579779604),(1630,125908847075538),(1631,2454429081982990209009982887862276),(1632,1878068121399910453),(1634,5801001907481576369783034735730710),(1635,188031454339094),(1636,120960776331471),(1637,1818839),(1638,1531276106215890964),(1639,36573843357958767911313428),(1640,1540278906014588953),(1641,8633945524590393647252),(1642,3088695),(1643,9224480049372071608498),(1644,1387141674270367764),(1645,15385156583352495956021),(1646,1062977069301235887),(1647,990910679573217413),(1648,10330415389101976133654),(1649,11363577191111095369757),(1650,9076870068535266394319),(1651,28413151353713248679698452),(1652,9335047916675275423808),(1653,1535760461839351828),(1654,14899970201),(1655,653651987263137681299793297412),(1656,972894631259308180),(1657,1540283305202147350),(1659,20871848040),(1660,544992735825420310),(1661,138551350992960),(1662,14899970263),(1663,16712007895),(1664,139101979844796),(1665,9076798003793396162710),(1666,6896266881057855160135903675990020),(1667,3468379716618840883220),(1668,70126147096801536703266948),(1669,10268885140),(1670,1396149423549374502),(1671,1067452079008948356),(1672,10330568524683177787400),(1673,1012738319093439244299231444996),(1674,1139548159443738781),(1675,67797524066769466065293509006912405508),(1676,118757524684935),(1677,118759537975431),(1679,16711983287),(1680,7932955736241568268438),(1681,16711491737),(1682,1040432131183288470),(1683,959366238378950809),(1684,139102986346669),(1685,11342651542),(1686,810740302977540228),(1687,1031424932129874068),(1690,127006546403463),(1691,972894630789128325),(1692,8744801651410700239046),(1693,84628017489329076144701465),(1694,1031427681311695017),(1695,14899970261),(1696,756674014751826021),(1697,1040435979809603750),(1698,8818588628805050089668),(1699,311992929939422357805041467422),(1700,887308094182588581),(1701,71335183677961894706446504),(1702,6004321182859828938078344638955526),(1703,1040457421293019305),(1704,15089819494550180372486),(1705,981897982155882520),(1706,1860038328989442073),(1707,117108257226888),(1708,117109331009684),(1709,252559716987521837668862312452),(1710,1697904891965882375),(1711,170980367065110),(1712,4464580457792821968916),(1713,1031423832416788613),(1714,74356907868128918665355417),(1715,4649007398022665568286),(1716,1031430430090764457),(1718,9335097462319832539309),(1719,824258248953766021),(1720,462804790350093481308189430282135533568004),(1721,10330307299411780313096),(1722,8560104494653659848837),(1723,869295345141883030),(1724,13135149190774271000612),(1725,544992735691186196),(1726,1396163716931960851),(1727,574474002033395896488501248134),(1728,4464580470438883541014),(1729,75564874335441879278198931),(1730,8560104498502420471974),(1731,1745053),(1732,1107989974488637606),(1733,163423802254450952530827460612),(1734,10773348927599706152964),(1735,972895729159970963),(1736,4464566981082961223702),(1737,36573732709031619284246553),(1738,981897982155661433),(1739,86869808193566),(1741,299614134341569299140057571353),(1742,999917878961578119),(1743,11437553330685045162015),(1745,1837524728295251974),(1746,2576128491667288936085707345477676),(1747,10330568530181138620424),(1748,125908377297060),(1749,8412679160296561352741),(1750,8707908164362121380014),(1751,7383678546517717019819654160678953),(1752,247607956756593339174915981316),(1753,3468379729263694389268),(1754,28412966877248818111553561),(1755,139104194724045),(1756,262470492037476332790507159556),(1757,1053948427489362077),(1759,113945317250806005604073494),(1760,70126146939151356932333592),(1761,11363649242107862130708),(1762,1044931881915957381),(1763,711654505246302225),(1764,14765711513),(1765,1067474069576982676),(1766,130305081458861),(1767,3468379716619243560980),(1768,3468379734761185419284),(1769,163423802254450953630540414980),(1770,120960574496901),(1771,990910679573119109),(1772,11437373172956055117849),(1773,1540300897387798553),(1774,8296198800612104747845613456080900),(1775,1802335),(1776,188031253012550),(1778,89464347894028006462652423),(1779,262474119257666047147430658054),(1780,12839492372788234780700),(1781,10268868744),(1782,209542068687141366905531490172014975163229762681470980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712390,get4 s2712390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c40781690b31 0x5a646c84cd122a 0x31c433e8a6d0f3d 0x117448f85bb0c0e) (w 0x24a235cc4590076 0x3cc35c81690b2e 0x78c28a851701c6 0x2fc4350885513c2)) (q (w 0x45c48e80dd078a 0x28407788bd07da 0x2361c0848b011a 0xd2c19689550765) (w 0x36ba050c92d042e 0x250c10b834b074a 0x16dc42680a10df2 0x15bc247854d06d6))) (q (q (w 0x286217870b0f66 0x366c10b86d10695 0x5a637a8942822f 0x1c5c05081e3822e) (w 0x13ec2588133104a 0x202c42b8a1309f2 0x144c2178ddd1082 0x33e4095885513c2)) (q (w 0x6ac350885f0e86 0x33e4099812b194a 0x21544f08513085e 0x284c27c84fb0962) (w 0x1bca1c0c6a110ae 0xca433b837107b6 0x133c4b38ac90d36 0x1254549821712e2)))) (q (q (q (w 0x10bc4b4892d128a 0xe9c1a543ed8a26 0xfb437c8943042e 0x209438b80a10ace) (w 0x12c409a812510e2 0x2104405813309f2 0x2784289842f1bba 0x1d0c67c812b10aa)) (q (w 0x215c50984fb10be 0x45c45f40a18d42 0x217c38b80a1160e 0x1a8442b8a1309f2) (w 0x4cc0958ca50702 0x2784289842f19f2 0x13e427d84b110aa 0x28635088571426))) (q (q (w 0x45e1d9829d0f61 0x2b241a5832d0562 0xd2a14ec969125a 0x24b414e8381836a) (w 0x13e442f87170832 0xb5c35088571426 0xfb6367834a853b 0xd2c4a14419925a)) (q (w 0xa7420c84130dea 0x9c601827904fa 0x13e427d80a1003e 0x217c38b877b0e86) (w 0x28635088571426 0x24b414ec6f91285 0x28604680a101ea 0x213419a837916a9))))) (q (q (q (q (w 0xf341b584250b6e 0x15bc45f848f0a9a 0x24ac1fe842f0e16 0x211a209c0151282) (w 0x1cc03584198026 0xc94306848111f2 0x7ec43f85af0b3a 0x5449c843b02ea)) (q (w 0x1ae602c8c2e80e7 0x125449c84c700e6 0x250420985671526 0x217c3a1893b11b6) (w 0x202c22c812f026a 0x33e409581331396 0x21544f08513085e 0x13e4258843b0ac6))) (q (q (w 0x1a8442b8a1309f6 0xd2c15e864080e7 0x1cc6cd8217057b 0x272c420885f0e2e) (w 0x21544f08513085e 0x13e427d84b119f2 0x1ed435088571426 0x13e427d8cf910aa)) (q (w 0x1ce35088571426 0x12c403981e31949 0x217c38b84f909f6 0x4cc09588571426) (w 0x2784289842f19f2 0x2d52039c6a110aa 0xf3421281cb0326 0x24ac1fe89410b06)))) (q (q (q (w 0x2b040b4801511b6 0x4d403980dd01ea 0x1062039ccf9025e 0x16bc26f809f0b3a) (w 0x175c43f864f1906 0xf2c45f823503f6 0x25041fe8425079a 0x5449588db126e)) (q (w 0x1f94249856e83c7 0xecc3d687b30e12 0xd2c19681b50562 0x158c20481e31592) (w 0xfb40b441e385f6 0x9e413e82d703c6 0x10ec2588441004e 0x18c60184f909f6))) (q (q (w 0x284039801701e6 0x1d0c67c8135025e 0x284c42f87170ef6 0x1ce04686a110ae) (w 0x1c2c19a40a1918a 0x10c40b4894083c7 0x1cc07a8ac10b1a 0xd2a039c08d0142)) (q (w 0xed2050c3a50436 0x30fc5aa416980e6 0xf3442684250652 0xdac45e89270b6e) (w 0x123c2a685670aca 0x278428984f9122a 0xff4099812b10aa 0x236409a891102d2)))))) (q (q (q (q (q (w 0x13ec2208cf9025e 0x284c039890f01ea 0x5404686a110ae 0x2e6c3068c16866b) (w 0x276c10d878505aa 0x7ec0da887d0696 0x86e00a80f51242 0x15bc10d86b902e9)) (q (w 0x2a4c48f86f5124e 0x217c38b8743066a 0x13e4258843b1242 0x21544f0851308b2) (w 0x1c2c0b4812f11b2 0x272c40581330256 0x243c07a84fb0882 0x33e435088571426))) (q (q (w 0x24a40398915011a 0x12c4396421b80e6 0x291c5438376866b 0x5436f84250cfa) (w 0xed43678926876b 0x2b241a583290736 0xff410d8335004e 0x4bc48888d902d2)) (q (w 0x33e42898125026a 0x21544f0885f0e2e 0x3d427c84fb0ac6 0x1a8442b8a13121e) (w 0x33ba0b4c073011a 0x684512421b807e 0x117c0fd832f0b6e 0x358401f80690e1e)))) (q (q (q (w 0x272c3ea851702e2 0x164c24a87e10e3e 0x21544f0885f0e86 0x110466684f90962) (w 0x215c50980f509f6 0x377c0b440698d42 0x243c07a84f90ac6 0x1a8442b8a1300e6)) (q (w 0x1be4450408d811a 0x6862b18a5c82d3 0x5a219ac6f91259 0x13e41f6c08d0342) (w 0x104e35088571426 0x104e209808d116d 0x215c50981a109f1 0x183423e44198d42))) (q (q (w 0x150c42d88d68da3 0x104e20c84128e5b 0x10ec2a186d11385 0x196419887848efb) (w 0x2e345e0884d0426 0x22d232cc82d0b6e 0x1e7e2de889d1852 0x4043d8c06f102d)) (q (w 0x150c645817b02fe 0x29743cf47b39852 0xf145d8479f811a 0x250c46b87b5821a) (w 0x1e7c58386f5116e 0x13e42b1808d0826 0x1a8442b8a130b7a 0x1e7e37c88b68827))))) (q (q (q (q (w 0x68c402c6f51169 0x22dc455889d0ac6 0x284c27c879f1142 0x29620d1c6a110ae) (w 0x19f4647479f821a 0x216e11e833706e6 0x2dc1228a991949 0x22062a18a82816f)) (q (w 0x23420984190345 0x1da43e684448347 0x250c4de89d48827 0x2cc41e28cd28833) (w 0x250c00a88d7021a 0x1cb6396894292ab 0x2922541c6f91399 0x26f41a784230d7e))) (q (q (w 0x251254cc3c71476 0x1e7e4b788c30f3e 0x2b2e22d82410e9d 0x22825d3c37f1099) (w 0x545c0479f8f3e 0x2ec613085f49703 0xdc41fb83fb0555 0x18e461b4bbd802a)) (q (w 0x36e25f0c6e31836 0x2fe607c85670ad6 0x9f2610c01b1855 0x19a615c01b0046) (w 0xf4c5f04067817a 0x213249ec8d7127a 0x12a2316c62f0c5a 0x2fe43c0821308b6)))) (q (q (q (w 0x1aec3168277109a 0xf741f0835b06be 0x159c0db81b30836 0x1c2c382870f0ada) (w 0x6ce02180c701f2 0xfb40dbc1a1116d 0xf1c5ab435f811a 0x302c5f8895887bb)) (q (w 0xd040d180dd0dea 0x1ed4588841e87c3 0x302c46a8ba506ae 0x20141f083590dea) (w 0x32fc61582fb07ba 0x13d42b180dd011a 0xd041af8cf90346 0x215c509885f0ef6))) (q (q (w 0xf721f0c0150d42 0x342c45a43dd89ea 0xf842b683dd07db 0xd7c42b81251426) (w 0x37404686a119f2 0x23da1eec3410346 0x150c435817d10b6 0x251419b8353041e)) (q (w 0x358c037881287c3 0x36c2a1886b02fa 0xd4434083bf034a 0xf8419b84050ae6) (w 0x1cdc0e886f9128a 0x27842898043024a 0x36e00a81ab1146 0x284c02c85430ab1))))))) (q (q (q (q (q (q (w 0x5f642a89e110ae 0x6960468a5d02d1 0xdac24a86b50cb1 0x103c13c843d0b8e) (w 0x1c2c3b4870f09ee 0x1566122836a87c3 0x5f45ea84c707c2 0x25a40d2857f0ae6)) (q (w 0x1dec06e80db0df2 0x946e980c702d2 0xf7442b8a1309ee 0x278428980431146) (w 0x33e4350885f10aa 0x36e04683410346 0x36c0bec6f91209 0x69617f878081b7))) (q (q (w 0x68c06e8b3901b5 0x49468540db8682 0xf764028cf905ff 0xf721f0c6f51391) (w 0x68c06e808d01b6 0xe941a540db8682 0x28bc45543dd8422 0x2340b446598736)) (q (w 0xcd606d833482d3 0x1aee10882b10695 0x36bc02c82b304f9 0x11fc4b382171096) (w 0x1be42a186d1088a 0x209442f87170ef6 0x12c421d86c308b2 0x215c50984f909f6)))) (q (q (q (w 0x10c38788410f9e 0x1a8442a89e10a26 0x25923dac8a319f2 0x85c1cd86f9145e) (w 0x1ed41978349068e 0x13e42b1885f0e2e 0x1ed635088571426 0x28b442dc2171949)) (q (w 0x10c42f87170272 0x33e442a89e10a26 0x284c27c84fb0962 0x28ba47bc6a110ae) (w 0x1be41a589650736 0x158c3da82150882 0x217c38b84f909f6 0x1ed635088571426))) (q (q (w 0x1be407d8adf1185 0x37468547b58f6a 0xcd2482ccf9024a 0x5a604681690f6a) (w 0x33e406e82ff1139 0x914267865a85ff 0xcc435b83610de6 0x68a14cc29907d6)) (q (w 0x185423e42ff85fe 0x36c17f43358a86 0xaf442540db811a 0x210422282bd842e) (w 0x1c5c451870f0f9e 0x144c021882510be 0x1b0c67c885513c2 0x284c27c84fb0962))))) (q (q (q (q (w 0xed217fc6a110ae 0x225c1cd83fd1832 0x4941978137068e 0x110432c834a876b) (w 0x227c1da82ff042a 0x13ec67c885f0e2e 0x215c50984f90ac6 0x85447b42ff8d42)) (q (w 0x228c17f83b5945a 0xbfe350885f0e2e 0x2e3445686b91a99 0x85c2e7843b042e) (w 0x160c1e68a2f1156 0x3a407e87030ede 0x225459286391146 0x2804211465981f6))) (q (q (w 0x372c32c8ca1112e 0x225459283cd0b06 0x23417f80dd01f6 0x215c412885f0ef6) (w 0x2784289804308b2 0x5467c86a110aa 0x196615e8ca485ff 0x12c4412885f0e2e)) (q (w 0x215c50984f909f6 0x144c021870f1082 0x33e4350885513c2 0xf244a7465b9146) (w 0xe6c35cca2f002a 0xd241a382170f6b 0x217c38b865b065e 0x284c27c85630d86)))) (q (q (q (w 0xd2a47bc6a110ae 0x23dc10a84410f6a 0x158c27d885f0e2e 0x1a8442b8a1309f2) (w 0x217c38b88a3076a 0x2fbc5c647b58d42 0x5dc02c8d4d04fa 0x1a8442f877b087a)) (q (w 0x23d442848f79082 0x85c47b84f7109e 0x1a8442b88251426 0x21644a748518d86) (w 0x10ec19a88f5802a 0x19f45de48f788b2 0x23043218c8f0d12 0x23d435c83cd0796))) (q (q (w 0x284c47b84f70ac6 0x1dbc42880fb10ae 0x354407480fd0e06 0x2784289804301ba) (w 0x33e409286a110aa 0x1c6a35cc8a30f6a 0x230613e8851817a 0x23de45182b10576)) (q (w 0xecc1f586b70de5 0xdac26784d111ee 0x228c38287af0992 0x1b0c10b867b068a) (w 0x23dc1a244cf8656 0xfac3c0809d0422 0x12b41b5828707de 0x35443e784450912)))))) (q (q (q (q (q (w 0x3a407e87050e4e 0x1c9e195862d1146 0x2c46195821113ad 0x12a442686ad0dbd) (w 0xecc1588277048a 0xa6458883450736 0x133c39384f70ac6 0x328419582030c5a)) (q (w 0x21243ae87af0d72 0x3a46a887050fb6 0xbfc3da80fb01fa 0x1dec3d4808d1146) (w 0x284c42f872b0e2e 0x10c438882d10ae 0x1a8442a89e10a26 0x5a420486c319f2))) (q (q (w 0x85c588416981b6 0xbfe37a89408533 0x23c2267c6f50cb5 0xe6c37a895915ae) (w 0x196e1978137068e 0x1bd435cc5670765 0x1dc43d68d4d1596 0xb5c35d87810e12)) (q (w 0xd2c13c827d065a 0x1dec10a801f0692 0x144c021885f0e2e 0x12c467c885513c2) (w 0x215c50984f909f6 0x196c26747af8d42 0x228c0be84090f5e 0xf8442f871719f2)))) (q (q (q (w 0x3741f644cf8d42 0x33e426781250dea 0x217c38b83b487db 0x241445a43b58d42) (w 0x36c0b483ed076a 0x36e37a808d1146 0x35320b4c79f1259 0x9e43c08acb0ee2)) (q (w 0xfb6258885a876b 0xfb41a586cf0cb1 0x1c5c451870f1082 0x13ec258882510be) (w 0x10c42b8a1309f2 0x1a8442a89e10a26 0x28bc4dc43ed99f2 0x85c1cd86cf13aa))) (q (q (w 0x158c1978349068e 0xed43d686b8899f 0x1aec16b84150e12 0x9e413e832d0d9e) (w 0x85400f83490696 0x10c25888a307da 0x21544f08513099e 0x215c50984f909f6)) (q (w 0x1a8442f877b0e2e 0x11121dac9cd19f2 0x12c42b788070f96 0x1f1c22d85b887db) (w 0x1b344268445153a 0x68a267c4b107da 0xed606d808d076a 0x22d232cca5d1155))))) (q (q (q (q (w 0x116c3c9465b94ba 0x15a43638c1f109a 0x1aee68588b68d73 0x1f8235cc6b90df9) (w 0x692363c5690aca 0x37435d41a5860a 0x160c465479f824a 0x190c30a85d88f5f)) (q (w 0x2343cf8cf88f6b 0x9e21dac0db076a 0x1e040d282d70e36 0xd7a16bc8a30e0a) (w 0x1d344a7435f8812 0x22da3cfc015126e 0x1bf23e5c56312aa 0x1b4a403c70f10f2))) (q (q (w 0x1b421d1c6b30746 0x216e45089670a86 0xc22438c4891bd1 0x241627280b98172) (w 0x9da428c85104f5 0x25564518bb505ae 0x1e02428c8a310a1 0xe74588c277047e)) (q (w 0xcac1a28415074a 0x13ec2588ca4882b 0x9146404ba589f2 0x12244388d0497c3) (w 0x2e945f0836b1833 0x338c20a82170422 0x1c5c3bd87a90df6 0x18b442b8a1310be)))) (q (q (q (w 0x1c1435088550656 0x1f8a20ac70f1016 0x2e922a6c54d06fe 0x1ae260fca2d042e) (w 0x1c2c42a832b0c5a 0x284c20a870f10f2 0x23445186a110ae 0x228c40346b9842e)) (q (w 0x178c17080969857 0x30ac36986750d66 0x12cc1b58245050e 0x1ae427b8ca50912) (w 0x1ea410b82110686 0xcac316882d10d2 0x284c60f841510aa 0x1a8442f871710ae))) (q (q (w 0x2344518139027e 0x21344aa87928d73 0x201c36483a1075a 0x228c385832b0c5a) (w 0xe8416b8b108d93 0x132426888f70dfa 0xd14364867b06d6 0x307c07d82030d72)) (q (w 0x1f6c43c875d082a 0x234451870f0e0a 0x1dec09f813d0272 0x284c42f872b0e2e) (w 0xcac316882d10ae 0x28b220ac6a110aa 0x2c4207ec0fd042a 0xd141d2839d1882)))))))) (q (q (q (q (q (q (q (w 0x202c60c43a58656 0x22c48244c98e1e 0xac468682d689a3 0x1b2645188c08d73) (w 0x2e636482710171 0x10523edc2d90f01 0x1a8442f871701fa 0x13dc0d986fc882b)) (q (w 0x9141b58489194a 0x1c3c43c822104ee 0x4fc09c870b0ed2 0x1c6c0ff81be900f) (w 0x122424582e9031e 0x21540d984f7194a 0x1d443bd87c3027a 0x1a8442b8a1310be))) (q (q (w 0x4fc09c87050e8a 0xad415b86fd1146 0x4e409f870f10f2 0x144c65f8807052a) (w 0x1dec42b8a1313c2 0x1a8442a885f0f86 0x2132460c8a319f2 0xdac3c9848f0fc6)) (q (w 0x230413b824506ba 0x1dec3e18807052a 0x144c42b8a1310be 0x32fc350885513c2) (w 0x228c09c870b0e1e 0x1bf23f1ccf9027e 0x10644b84807860e 0x122465284f706be)))) (q (q (q (w 0xbec403871b05d2 0x284c42f877b0fc6 0x144c20a81a310ae 0x36c350885513c2) (w 0x228c09c870f10f2 0xed467c813f011a 0x1b4c32e8b4886bf 0x9dc11082b50526)) (q (w 0xe8c122871b034a 0x1234259836b05d2 0x15b427b8ca50912 0x284c42f877b06be) (w 0x32fc416885710d2 0x278428984150346 0x1c1406d86a110aa 0x1c2c3b4870f1092))) (q (q (w 0x4fc04688a30272 0x106a110c3b519f2 0xd6c2a9835f835a 0x1bf45f081ff0cee) (w 0x1c6c1098bf9092a 0x2a2457d862b096e 0xdac1228bc10b6e 0x228c3878879105a)) (q (w 0x11643be88b683ff 0x7fc1adc51308b6 0x4fc3d488250442 0x1dec0d984f70272) (w 0x68c65f885f0f86 0x21544f08513082a 0x23445180db19f2 0xed435088571426))))) (q (q (q (q (w 0x1c3c43c80db0dfa 0x4e404688a3027e 0x2f020d9c3b519f2 0x1c3c424836b0cba) (w 0x9ac1ad85ce83ff 0x2fbc620833106c2 0xbf40ff84890922 0x209442f87a90822)) (q (w 0x2784289882d10ae 0x210438586a110aa 0x4fc38781b30442 0x33e409c808d1146) (w 0x36c37e80db076a 0x228c09f870f10f2 0xed467c8139011a 0x171c62486d28367))) (q (q (w 0x9142e48afb0d62 0x2784289882d06d6 0x8fc1d1878084d7 0x9f413d82130b8e) (w 0x5dc61788ac85fb 0x124422d82fd00b2 0x1dec3d4812504d6 0x144c22c886910be)) (q (w 0x1c1406e885513c2 0x228c67c813f0272 0x15b427b843b0e22 0x1a8442b8a13197e) (w 0xdac16d81fe84d7 0xc242a881be83ff 0x2f3a16dc2050112 0x69419883a30d66)))) (q (q (q (w 0x216c214839b05b6 0x7fc247849108b6 0x10ec13582fb189a 0x1bec2b6871109ee) (w 0x1d4409e82210366 0x215c4348a1310be 0x68c65f8459105a 0x21544f08513082a)) (q (w 0x1d1439180db0d42 0x4e4382878f0eba 0x228c1da8cf9027e 0x8140df41b3811a) (w 0xd841c181be83ff 0x2d40d283311a1a 0xdac17482450e36 0x13d46528489096a))) (q (q (w 0x22da05ac8a30e0a 0x49404682218e5a 0x10540d181b301f2 0x33e442a89e10a26) (w 0x36e1da86a101b6 0x250a0d1c8f512c9 0x210415e41b395c2 0x235c55a895a84d7)) (q (w 0xb6e4b882bd802a 0x175a0d9c1b313a9 0x190c517839b12d6 0x10ec4ea82e99372) (w 0x1c5c27c84fb0ac6 0x1a8442b8a1310be 0xd6e2a185b08613 0x3ec4ea843111ad)))))) (q (q (q (q (q (w 0xc2606d858d0612 0xe9c41f87e510e1 0xd2c60a864117ca 0x13e44258ccd07ba) (w 0xfc6f24383842e 0x10401e8278876b 0x235a1dac3b50a2e 0x3ec45b89d515be)) (q (w 0x23445183090706 0x284c42f871701b6 0xc263508857104a 0xe0e1ad84311129) (w 0xe0a184c6f90611 0x2ad446a438381f6 0x3ec1c1896f12b2 0xc2400a858d1316))) (q (q (w 0x1a8442b8a1301b6 0xc46964309811a 0x10465da85e28707 0x6bc5d281390195) (w 0xd1c6ae80fd10ba 0x215c50984f90656 0xfb4350885f0e2e 0x284c27c84fb199a)) (q (w 0x217c38b80fd10ae 0x13242cc41af8d42 0x1be42a783ed902a 0x8445f084a9109a) (w 0x1dec3d48917074a 0x215431688571426 0x1c143858d5101f6 0xcac6ae81af01d2)))) (q (q (q (w 0x217c38b80fd1146 0x15641b244158d42 0x1654246c5170833 0x1326074832b027a) (w 0xcac316848f052d 0x354407d83ed052f 0x123e4f084c901d2 0x275c1f586b70715)) (q (w 0xd0e19582110686 0x91414386f10bcd 0xa4c04e88f68717 0x12a4426837f0766) (w 0xd0c1a282938716 0x164c0c58495095a 0x80c24787270b1e 0x18b441689e10992))) (q (q (w 0x1d646a880fb0656 0x1c3a386ff0f5a 0x228c07487030e4a 0xfb409e848c86ff) (w 0x354407d832b13c2 0x1bbc5ff438b81d2 0xece1b28363048a 0xd141d985110525)) (q (w 0x165c101818b0686 0x15bc43884af0716 0x10541bf84f70a96 0x284c395877b0f52) (w 0x2154316882d10ae 0x1d646a8880b01f6 0x1c3a386ff0f5a 0x6bc07487030e4a))))) (q (q (q (q (w 0x217c38b80fd01b6 0xc24350832b1aba 0x10620c5c08d1146 0x1ed44b241af8a22) (w 0x1b2413884d08527 0x1c8427288f70116 0x27445186ff0f1a 0x1c0c3928217047e)) (q (w 0x1bfc3ac8203087a 0x1ae455843439146 0x1fac1a1437f842e 0xd0e195862d06fe) (w 0x135447b808b0171 0xdfc11f83430996 0x278421e84c90406 0x3ec10b832b0c5a))) (q (q (w 0x1e343ac87211aa2 0x2e645180e90dfe 0xd0e60a854b0add 0x85c1a180b909ed) (w 0x228c6a8880b01f6 0x3a43858705074a 0x62c10b8a2d068a 0xcac07e862d1aba)) (q (w 0x36c04688a30612 0x1c5c3bd87a910aa 0x2094509885f0e56 0x228205cc6a110ae) (w 0x1bec16d418b86b6 0x215c5098b9d0dea 0x145a184c0b90d42 0x4e465241418282)))) (q (q (q (w 0xd1c2b484cf0a2e 0x278427c84fb199a 0x3f442b8a13173a 0x2154316885f0e2e) (w 0xd0e350832b1aba 0x21421bfc2450bcd 0x25c11f8aa505b2 0x1c8419582110116)) (q (w 0xd12045c8a30dfe 0x2134359808b0d9a 0x1bec101837f0952 0x132c26a84d30b2a) (w 0x1ea42b486c7099a 0x2e74416872b0ef6 0x215431688571426 0x1bfc3ac87051aa2))) (q (q (w 0xcac6ae834301d2 0x217c38b80fd1146 0x284c14b408b8d42 0x354442f871701fa) (w 0x21541958d5d0686 0x166204bc6a110ae 0x12242224297902a 0x13dc2648097052e)) (q (w 0x35443e786f50116 0x36c04688a30686 0x284c05c89e10f52 0x217c38b80fd10ae) (w 0x1a841958d5d10aa 0xb64552408b8612 0x1c2c3c2823f1562 0xd1407483a1075a))))))) (q (q (q (q (q (q (w 0x35740458217145a 0xc2419580fd0c5a 0x1ea43bd87170172 0x228c350885f10aa) (w 0x1da41be408b811a 0x2e646280da812f 0x32e0c281370195 0xf40208413081d)) (q (w 0x3a600084cd0a2e 0x205a07ec001153a 0x3f46dc4297829e 0x2a72184c5910b2a) (w 0xd0e2c88595004a 0xdf62c6835b116d 0xe2e01288a31539 0x78c54f820f0769))) (q (q (w 0x228c14d862d0192 0x17420f1c9e101ba 0x39c5fc429b8d0a 0xece37c837c874b) (w 0x236c1f6c14b1a15 0x374209c89d1256 0x22841f688de882b 0x37420a8b39128a)) (q (w 0xece1be85970766 0x22d44ac83ed11e1 0x3741be85970766 0x2e404580db011a) (w 0xc2419980ca8173 0xdf6377884c8197 0x16341d9cced1139 0x215c50984f90ac6)))) (q (q (q (w 0x2dc22f43ed8d42 0x1e0c06587d30006 0x145c4e680fd0f12 0x1dec09e85970b2a) (w 0x217442a89e110be 0x13e427d84b1199a 0x2de35088571426 0x190c065c6050ba1)) (q (w 0xdfc4dc89c30b76 0x359c20ac4cd09a6 0x123609c8bc88833 0x215441686f90831) (w 0x10546a344198876 0x1232247c8a3139a 0x25921bec33306fa 0x12be51d86db0c86))) (q (q (w 0x9e422f835d0a2d 0x21343878027003e 0x164c4f0879306fa 0x9c00f82788993) (w 0x12ba265cd7d0e1e 0x132c12284c90d5a 0x1e2c3c184950fa6 0x164c4f088a301fa)) (q (w 0x25a41948a98895f 0x106424784af0c5a 0x217c3bd87a907da 0x158c6668855105a) (w 0x13e427d84b10876 0x2dc35088571426 0x158c32d80151146 0x1a8442b8a1309f2))))) (q (q (q (q (w 0xfb6012836a816f 0xfb427b83a5072d 0x90c1228943139a 0x228c1f18ae5091a) (w 0x215c509885f0f52 0x21544f0813d0a2e 0x2ce44b843978d42 0x3741cb84199286)) (q (w 0x2d342ca8597016e 0x103a1cbc50f03a2 0x12be121848f807e 0x4fc121848f0a2d) (w 0x117a247c7630e06 0x132c3e284c9848a 0x11143b587c7095e 0x134624584931a2e))) (q (q (w 0x217c3bd87a91146 0x9435088571426 0x31c09f8ca489ab 0x228c24584d50a2e) (w 0x278404580db011a 0x135601286a110aa 0x4e46be84c90a2d 0x204424787d7000a)) (q (w 0x228c26a8599101e 0x1ea404580db011a 0x21544f0885f0ef6 0x2f62264c0250d42) (w 0x105426444d58ae6 0x1a8442a882d0876 0x22c05c8397016e 0x13da20ac08d01b6)))) (q (q (q (w 0x215c5098415036e 0x1be44ea808d0d42 0x105606e8418836f 0x27fc065c5bb0195) (w 0xaaa264c9371272 0x5453942ab802a 0x154e00a8a008aa3 0x1c4a2acc0150fb9)) (q (w 0x5455f456f802a 0x175e00a8aa68b93 0xee2315c015155d 0x5455d43b9802a) (w 0x1ab600a88328c83 0x1d32358c0151675 0x5452446b9802a 0xf2600a83c88dfb))) (q (q (w 0x2e6a389c015172d 0x5454b4721802a 0x101600a84048e4f 0x32396c0151605) (w 0x545d6400d802a 0x1d6600a8b5a8e9b 0x291a3aec0151785 0x5418c477d802a)) (q (w 0x4600a80108633 0x305a009c0150025 0x5462a478d802a 0x1eb600a8c628f1f) (w 0x2d5217cc01505f1 0x5442c47b5802a 0x1f3e00a8ab48f8b 0x56a3eec0151879)))))) (q (q (q (q (q (w 0x54669415b802a 0x1f9600a8b948fc7 0x301a3f5c015144d 0x545f34807802a) (w 0x20ce00a8c649017 0x1b8241fc0151b75 0x5454646e1802a 0x5600a8c4a9093)) (q (w 0x2fa242ccb3912d1 0x1d945fd81a5055e 0xed42578c390662 0x123c3e983ed1aba) (w 0x278442f877b0f52 0x117a438c02510aa 0x141be87930fb2 0x132442c88710f27))) (q (q (w 0x217c3d488551146 0x14442c9843b01ba 0x105635080b7082a 0x2dc06e81b70831) (w 0x36c04586c30172 0xeca43cc26900e6 0x28bc32c48c18ac6 0x21645fc8659921a)) (q (w 0x145c063813f1182 0x21544f0858d1146 0x22c05b80dd036e 0x36c43c859300e6) (w 0x215c50984f70ac6 0x9a436180b90d42 0x2316198884c9183 0x1e0232cc0f90cb1)))) (q (q (q (w 0xcc43b28bfb055e 0x35741da84af1872 0x1964247836b0fa6 0x217c3bd87a91146) (w 0x21e42c9885513c2 0x215c50984f70ac6 0x216446085110d42 0x2e405b80dd036e)) (q (w 0x1cc06d808b0d86 0x1ea442a879304d2 0x1a8443c859310be 0x36c46086c30172) (w 0x13dc2b183b304d2 0x1a8442b8a130b1a 0x9a406d80730116 0x9c45f581a4895f))) (q (q (w 0x9c645187050e36 0xb5c0d282b103fd 0xd7442686b70712 0x1c146c68271081e) (w 0x1bfc3b080070e8e 0x6c416041ff9146 0x9b404e87850d92 0x1adc3778361047e)) (q (w 0x1cac3bd87a9109a 0xa4a158c8a30e16 0xd7413b820f1802 0x2ec10242c18652) (w 0x8fc15a809d037e 0xe2413e827b13ae 0xb0442682b10d6e 0x12b425984b503fe))))) (q (q (q (q (w 0x1dec3d48859092a 0x10ec06e872b0ea2 0x1c3a3870f09ea 0x13244518025018e) (w 0x1c3c392875b0952 0x31c09f888d091e 0x10ec01284150a2e 0x217c3bd88a3095e)) (q (w 0x2dc350885513c2 0x1cc04580b9072e 0x164c2c786c3036e 0x1e13480db10f2) (w 0x6bc1b086f106fd 0xa4c1e383550652 0x21641388277041e 0x21e42c980dd036e))) (q (q (w 0x1bfc3b0840f0876 0x21544f0882d1306 0x9143d48d7d1146 0x22c05b8025000e) (w 0x217c3bd807301b6 0x9a436180b90d42 0x6be1ad889c8177 0x1cc045858d0176)) (q (w 0x24ea05dc26901b6 0x30846c583a510b2 0x35f44c180bb09ee 0x21e42c98007048a) (w 0x36c05b81b701ba 0x1ea403988a30116 0x215c509885f0ef6 0x2e4350885513c2)))) (q (q (q (w 0x2132003c2690d86 0xb841b040bb870a 0xdfc2f2865d0cf2 0x308407f41bf848a) (w 0xcc45d341ff9afa 0x32405d848c840b 0x94265870f047e 0x25c42640bb8f72)) (q (w 0x11143e387cd0b72 0x27841da8005004a 0x18bc2a7838a812f 0x36c03980e9012e) (w 0x217c3bd82690116 0x25e350885513c2 0x3243e385b91099 0xe2c2a78d71088a))) (q (q (w 0x2e403988a301b6 0x215442b8a1304d2 0x9c604b80250d42 0xa4e45180c70e6d) (w 0x78e49d81e312a5 0x25c138829319e5 0x940f189e101b6 0x1a8442a885f0ef6)) (q (w 0x25e13480730116 0x145c020803d081d 0xed46c68c39007b 0xa4c22f85168083) (w 0x20443b187d70082 0x122c37a8599101e 0x36c03980970912 0x1dec13480b90116))))))))) (q (q (q (q (q (q (q (q (w 0x1a8442a89e110be 0x6c40ed4097804a 0x18ac1ab41ad835a 0x1c2416a885b035e) (w 0xabc39a80ff0746 0x103c13d87610ed2 0x145c22c803f008a 0x141da813b041e)) (q (w 0x69405e41b181ba 0x94438283a30e36 0x31c0e981d71ba6 0x39c16d40bd9146) (w 0x6c405e851707da 0xd0c25684b3096a 0x78c04b85970b2a 0x228c21d84f5004a))) (q (q (w 0x1dec05c80db0b1a 0x215c434885f0e56 0x22c350885513c2 0xf204bc26900e6) (w 0x1ccc3bf8767099a 0x407f81e30e5e 0xf64f088a3000a 0xa4c28b84cd1bcd)) (q (w 0x50205ec9e11146 0x1dcc3c1870d099a 0x6c0118d4d0ede 0x278445180bd0006) (w 0x1a6c2b74003807a 0x23ac4dd80bd8296 0xc457893b12a6 0x379c28b400381ba)))) (q (q (q (w 0x228c4e689e11ba6 0x6c0118d4c8283 0x273436387710282 0xf400185970b2a) (w 0x13dc2b6854b0ad2 0x21543bd8a13012e 0x2e4350885f10ae 0x36c03988a30116)) (q (w 0x134428b400384d2 0x22c06d813f01fa 0x1ea413480731146 0x215c509885f0ef6) (w 0x6e350885513c2 0x9a403988a3194a 0x8c0748ca48047 0x1cc451808b01ce))) (q (q (w 0x217c3bd826901b6 0xc350885513c2 0x18fc3694023804a 0x20f41fa829506f6) (w 0x213425487910f72 0x8fc37a8d470a9e 0x362c0648d7d091a 0x223428b84cd0036)) (q (w 0x228c04580db0046 0x217c3d4826900e6 0x21544f0885710d2 0x9427a80030d42) (w 0x124c1f08d668037 0x9a406d801b0922 0x1e441be401b800e 0x3f424a87e10e1e))))) (q (q (q (q (w 0x27244ea858f0b26 0x1cc451808b0036 0x1ea4003826901b6 0x21544f0885f0ef6) (w 0x6e01280030d42 0x1eac3eb80410175 0x203c40888150ec6 0x8e01289e10b32)) (q (w 0x328c0bd8143102d 0x250445a85431916 0x122c01186f5169a 0x36c287801b0912) (w 0x9a403988a30116 0x1ea442a80dd000e 0xc350885f0ef6 0x235c1e284228037))) (q (q (w 0x1b4c1948aa28047 0x18a4317893b0c5a 0x9642b886910aa 0x39c24683db0045) (w 0x217c3d488a310e2 0x9442d85950b2e 0x37427a80db072e 0x6c09e851708b2)) (q (w 0xc350885513c2 0x9a4039808b0876 0x36c00d85971286 0x275200dc2690116) (w 0x152c4518d470ad2 0x3e402083a48047 0x1f843c4876b0faa 0x1cc451808b092a)))) (q (q (q (w 0x21544f0885f0ef6 0x215c50984f70a96 0xf613480db0d42 0xb2c04783191015) (w 0x73c1ab81930062 0x23544a08c0b1662 0x23c401e84ab0ad6 0x8c37a88b512de)) (q (w 0x9a404580db00e6 0x13dc2b180dd000e 0x1a8442b8a130036 0x22c2b682208047) (w 0x215c50984f700e6 0x145c092801b0b26 0x9a406d8023099a 0x196c350885513c2))) (q (q (w 0x13dc2b1800700e6 0x1a8442b8a130036 0x1acc462402384d2 0x7fc1218de68063) (w 0x15b42b486c70e62 0x4f42ca83970a2e 0x1cc451808b0046 0x278442f877b0f52)) (q (w 0x6c27b854b10aa 0xc35088571426 0x233a001c26901b6 0x8e194856d13be) (w 0x24ec31689c912d2 0x6c27b8003115e 0x1a8442b88551426 0x1c134808b00e6)))))) (q (q (q (q (q (w 0x150c6458a7c8007 0x22c0d788b70d76 0x9a406d858d00e6 0x1ac200dc6f501ba) (w 0x134c0df403d878a 0x13442cc404186fe 0x210c4078041099a 0x13dc06d86f5091e)) (q (w 0x1dec6108d8b0ada 0x9a404580731146 0x21544f0882d1306 0x1ea400182451afa) (w 0x215c509801b10be 0x2d442840418d42 0x12b425a81d503b2 0x4f418483670a2e))) (q (q (w 0x362c395875101b6 0x1cc451877b1842 0x27844c182690116 0x1ea41228d7d10aa) (w 0x13dc02086a110be 0x260c6108d8b0ada 0x22c00d82451afa 0xc13480731146)) (q (w 0x284c42f877b0f52 0x1a8442a89e110ae 0x25a401180248083 0x104457893b0c5a) (w 0x22c03986a110aa 0x37aa011c0dd04d2 0x1bfc3b0840f00b2 0x27846be8c211306)))) (q (q (q (w 0x217c42a87a90ef6 0x2e445a82450d42 0x22c06e80030046 0x1c13480731146) (w 0x8e0038cfa8007 0x284c27c8b070f95 0x22c03986a110ae 0x8e001802304d2)) (q (w 0x108a012c00d108d 0x8c4ea40419816 0x5641b64007800e 0x1e37a80068047) (w 0xc00380b70171 0x9a404580db00e6 0x9a40db86fb0007 0xb6461c40038006))) (q (q (w 0x91c09d81ad0a2e 0x1d3c3ea87050136 0xb6a003c7e11a8e 0x6c6bd40978dea) (w 0x26e1de83568037 0x6e00d856d012d 0xd5c5b587e30391 0x25e2de810d078a)) (q (w 0x1b4a00dc6fb0035 0x2ec1fa85c106f6 0x16442a7858f0f72 0x8fc1228de71b46) (w 0x228c0028d7d091a 0x1dec3d4885500e6 0x13e4388886910be 0x157c42b8a1309ee))))) (q (q (q (q (w 0x36c26680030036 0x1f6c13d40b584d2 0xfc19883670426 0x1cc46ae8243076a) (w 0x145c05a80ff1b16 0x13e427b8441111a 0x9a403988a30116 0x284c42f877b0f52)) (q (w 0x157c42a89e110ae 0x36a05ac0030036 0x2d413485631bbe 0x1e0411f8afa816b) (w 0x18f401880b785ae 0x217c3bd88550b82 0x2e645187050abe 0x157c42f877b016d))) (q (q (w 0x1b4a05bc8a30e0a 0x172c05b86750762 0x1dec1da80b90746 0x215c434882510be) (w 0x2de2af885513c2 0x6ba05cc177116d 0x1b4c05dc39b06ae 0x163404587e10a9e)) (q (w 0x21a42e3820f01ba 0x228c38280db0e22 0x2c1c07380f9016e 0x157c42b8a1309ee) (w 0x9a403980b50ada 0x2e2074c01b0006 0xd8416c82fd00b2 0x15b437a86d30cee)))) (q (q (q (w 0x145c09280bb047e 0x1c143c080e9099a 0x36c2c688a30116 0x278442f877b0f52) (w 0xc4109820f01ba 0x2dc2e388550b86 0x1cc58380e701f2 0x15b450984f704d2)) (q (w 0x157c42b8869016a 0x1eda05cc0030036 0x9ec5fd80070b22 0x19dc266803f0da6) (w 0x3574121851706ce 0xc437a80b9027e 0x2dc10985c30b8e 0x2c1c27b80e701f2))) (q (q (w 0x228c06d80b50ada 0x1dec3d4826900e6 0x21a4509885f0eae 0x20b44f088570e22) (w 0xc00d855f10aa 0x1b4c06e8ace800f 0x25c467856d160e 0x24ec4b48bf3041e)) (q (w 0x1c314862f115e 0x284c134808b00e6 0x157c42b8869104a 0x250a003c6fb0006) (w 0x6e0b489d51672 0xafc272806704f9 0x2741098b8d1322 0x1adc5c182411596))))))) (q (q (q (q (q (q (w 0x16dc10187df0dda 0x1c74394875f0fd2 0x1f8424a877f1bce 0x133400d85970b1e) (w 0x39c06480c70a2e 0x278441684f901ba 0x1dec3958a13104a 0x1a8442f885710aa)) (q (w 0x1cc451808b000a 0x1104003826901b6 0x275200dc003087a 0x52c61240318832) (w 0x2ce445a8959169a 0x2f44b340678826 0x24b4450894511be 0x1f84382824700ce))) (q (q (w 0xc42cb858f0b26 0x143c220843d0036 0x1cc451808b01b6 0x20b4003800304d2) (w 0x284c27c80dd10aa 0x284c27b86a110ae 0x250a00dc6a110ae 0x379c2c789710082)) (q (w 0x145c12283db099a 0x4e46be848d01ce 0x2752002c8a3000a 0x9a44b889430e9a) (w 0x22c00380030b7a 0xfbc6d2403184d2 0xed419883670426 0x1c1409f8d5d0486)))) (q (q (q (w 0xc42c785930fc2 0x13dc220843d000a 0x1dec50989e109f2 0x217c42b88550f52) (w 0x22c06d801b0abe 0xc13480731146 0x150c6454005800e 0x1c84211401b902e)) (q (w 0x50c0a4801a8063 0x143c45a8b4d0f66 0x142b180070b7a 0x9a403980db0006) (w 0x158c00185bd1852 0x22c1d98269000a 0x142b1858d00e6 0x12001c26901b6))) (q (q (w 0x9a403988a10342 0x4c40e40038006 0x4c40b4005801a 0x9a403988b68037) (w 0x4c008881e8083 0x16341ad4067801a 0x9a402080db012f 0xe00186f90083)) (q (w 0x13e406e86f910b1 0x1a8442b8a130342 0x22bc49d89c90082 0x1cc04580070006) (w 0x23444d400384d2 0x344c24a40078006 0x13dc5f180e3087a 0xf9a020c24b09f2))))) (q (q (q (q (w 0xf446b40738642 0x13e407788f312e2 0x22dc35088571426 0x22e1e28a28807b) (w 0x284c4f08041087d 0x1fe4350885710aa 0x374077809a8083 0x10435c895a811b)) (q (w 0x16542c888b712e2 0x3d46bd403d807a 0x26e49688a10083 0x2764a18041116d) (w 0x27205ac30b0771 0xcac6ae403d807a 0x1c4a05ccd51016f 0x23ea05dc3210ffe))) (q (q (w 0xc49480bd81ba 0xf601e8d7b018f 0x32603f8623090d 0x9600980110049) (w 0x18aa06dc0031251 0x217a074c22b1446 0x172435088f315a6 0x250c07d88d705b6)) (q (w 0x109c21483db01d2 0xf44dc83210c2e 0xf64b88d7b01b6 0x107a06dc4311581) (w 0x108a074c5530fd6 0xeec3f540fd979a 0x34009880281ff 0x108c1fb87ea8283)))) (q (q (q (w 0x1fac5bf41698852 0x5de0b483bb0e42 0x227a0d2c5b70b95 0x145a0d6c92b01ea) (w 0x369c38781af807e 0x145a0d8c0e3025e 0x4f4572848d1412 0x6de6a3849507c6)) (q (w 0x6a0dfc07d0901 0xf200dc00d0022 0x150c0bc403d94c2 0x74e2a18aec82f3) (w 0x29b20ebc2d50e4d 0x76e1e981d996a6 0x13e406e80ef11ae 0x22dc35088571426))) (q (q (w 0x296446b403d807a 0xf20f1c0dd01de 0x150c064403d818e 0xf601e8d7a818f) (w 0x13da0ffc5b70b99 0x954146420394be 0x225407d889c8443 0xf404e42419582)) (q (w 0x188c339403d812e 0x3cc4e7870e812f 0x4f44f58173024e 0x3cc0c68166813b) (w 0x12341b380450e0a 0x284c4f0809d03aa 0x215442e87a90e86 0x71c350885f10ae)))))) (q (q (q (q (q (w 0x1f8a04ec13d0006 0x49e0868b31078a 0x92e1918623051d 0x1b1c24a809d1a8d) (w 0x133401e854b0ad2 0x11640e9409d838e 0x333c07981b084a3 0xf42a584951a8e)) (q (w 0xc3418b82aa8363 0x63409a816684e3 0x9ee0978ce0831b 0x4bc13ec1ef1ac1) (w 0x1b3c05c83468527 0xcac2a58595092a 0x217c38b83590152 0x28aa05cc5690d42))) (q (q (w 0x100415542958456 0xdb41e782af8806 0x179c501823d1372 0x23cc0928d251386) (w 0x133426985950a2e 0x16dc16f42b1866e 0xf42b682bc8583 0x49469542bd986a)) (q (w 0x2784266851705af 0x1a8405c88551a8e 0x158c4b881271286 0x15a400189290a96) (w 0x22dc01e856d11ae 0x1bec4c782bd013a 0x27540d48942813b 0xf340b440b992e2)))) (q (q (q (w 0x3fe07f83e6824f 0x235c14988f301fa 0x25c405c80f5024e 0x2744ea80031252) (w 0x13ea05cc8b712b6 0xac406e87890962 0xf42a581ab14b2 0x27544c780031252)) (q (w 0x75c14a41ab813a 0x26cc2f389b9049a 0x349438189c30ede 0x494099812b003e) (w 0x35840ba84cd09a6 0x3bc0fe81b109f6 0xcdc0d588d70ad6 0x2744ea80031252))) (q (q (w 0x284c42f874312b6 0x215441689e110ae 0x263c45b80b90d42 0x110417441ab807a) (w 0x2744ea8563144a 0xf44c7885f0e2e 0x284c07a84fb0876 0x2220ebc6a110ae)) (q (w 0x6e420d82b70166 0x1d141bb818f07b6 0x1c1434d825b0e46 0xd2c2f0801f1386) (w 0xca433c832d02ea 0x75c67181fd074e 0x145c09281330256 0x12c40d884cd09a6))))) (q (q (q (q (w 0x250c07a8ccf09f6 0x284c4f0882d0356 0x1f0c3a187170ea2 0x1a8442f885710aa) (w 0xf42a588b70172 0x256c4c780031252 0x158c2c68cec8113 0x250a044c03d0112)) (q (w 0x13d407780f5127a 0x20944f0818d01ba 0x21743d487431426 0x1a8442f885710aa) (w 0xf42b18003116e 0x22404e89d5131e 0x2240d0803c8113 0x2260138a92807b))) (q (q (w 0x18442208a9312cd 0x188c241409d942a 0x2e609a8cf88167 0x21320d5c57717a9) (w 0x6c638785c30a9a 0x1b7433982eb0e4d 0x6c20dcc6491b6e 0x13ec1a48347043a)) (q (w 0x75e582889e8363 0x19c2126c43b018d 0xa5c4ac42b18c46 0x6c40138ba4852f) (w 0x6c627d84f90692 0xd2436685c31099 0x9c26742bd92fa 0x10bc4be8349057a)))) (q (q (q (w 0x5060088140857b 0xaaa16cc0110009 0x108462282db87ee 0x22c58488d685bf) (w 0x158c00a8a3a85d3 0x3741c384f9019a 0x27540d98c61024e 0x14543fd8a1305d2)) (q (w 0x22dc05c895b09e6 0x6ce4a180031252 0x18ac1a7827f17b5 0x4bc4798ba304a6) (w 0x250c19b81b3024a 0x24a445b80b912b6 0x9fc2ea41b38006 0x107c4dc867f0502))) (q (q (w 0xca41dc844106e2 0x159415e88d71526 0x217c38b898f173a 0x21544f085130266) (w 0x13ec258843b179a 0x3d435088571426 0x96c4e182530082 0x49409788f31746)) (q (w 0x2e44ad81b319f2 0xc494803d116e 0x275439080fc8367 0x23cc5d182530366) (w 0x256c67c8125025e 0x24a401e88b70172 0x36e207ec9710006 0x183c4a441b38882)))))))) (q (q (q (q (w 0x1c82140cd250d1a 0x33e215ec1691716 0x24a401e80fd05ae 0xb5e37d80fd8006) (w 0x1b82174c01f1525 0x83c1118b8d0c72 0xf4c14a834f1372 0xbf619b8d251386)) (q (w 0x7f42b382e902e9 0x158c25882fd11ae 0x27540f184fb09f2 0xcdc69289c305ae) (w 0x263c00189291286 0x4cc09280b912b6 0x217c3a1803d19f2 0x21544f088571426))) (q (q (w 0x224a16bc0fd0d42 0x26e4100861d037e 0x10ec00f844102ea 0x168c5268bd8837f) (w 0x1e1416a85af0bae 0x6fc5d2870b0142 0x116446b87890a92 0xcb44ea84b10ac6)) (q (w 0xc49484fb0362 0x144c22d812b01ea 0xb5c020898f0df6 0x278409788f30e2e) (w 0x1d0c42b8a1310aa 0x33e409986a110be 0x6c601e88b701fa 0xe9c2b380890695)))) (q (q (w 0x33e4099898f0362 0x278442f8717007a 0x13ec02084b110aa 0x215c50982d701ea) (w 0x22607e88b70d42 0x18444dc84411bd9 0x10ec04489c31a9e 0x10437d84fb0962)) (q (w 0x144c22c82d701ea 0x21543a18a1313c2 0x256c350885f10ae 0x24a401e88b70172) (w 0x22607e898f0006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,8043708269823003770934),(3,6198790622437203173461),(5,963870386419851397),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9335183005420361162902),(13,1135026966690889852),(17,855784545655709831),(18,981897982156111924),(20,66498889919007499012456581),(23,972885831676248197),(24,139101174481070),(30,38085627907365398196707413),(32,4464580490782197587993),(41,118758464233607),(42,9076798002144061571207),(43,9076770979996205637767),(51,1035947774888738918),(52,1416262034386664868545352607301676048044064793),(57,106115154387103),(66,38365811920806453636391324482660539411576364630033),(68,45943830269856319453978709),(69,106115020169373),(70,475423685399129162254771232789),(74,389300641935207681905832873525591345864708),(75,15839133865),(76,100063947726902),(77,475423382355823875017520357440),(78,17175578777548940827559554622159071671257606697317347268698118),(80,11363649248705133256724),(84,1491011),(85,14429708423),(86,7600914342913118437519),(89,972886384317898888),(90,869298643810984093),(91,1697904891965906951),(92,4464580491881843449881),(93,106115020169375),(94,11342651413),(99,13154721945),(100,118760410521753),(101,129757876101316),(105,1544768760739938326),(108,1044962121640239237),(109,9335052399376060325909),(116,7121289991447958069407),(127,9334921799941246754975),(133,972894627769155717),(139,307041168638452088749129302044),(140,8449599696438547423365),(145,1044962121640173764),(147,1139516820879122589),(148,1396149973036507155),(152,3456759802610970293228846808983953707041439748),(160,981897982156013608),(166,11363757329598631878676),(173,125908511039623),(176,963857191877664901),(179,465562775817001839479646700767038520082452),(180,106115490046121),(187,139101174423721),(188,92919001432212),(190,138551351042169),(197,122058676109336),(198,39190326541199315507543636593363489667171653722132),(208,1253469),(209,1139536056761712694),(210,13134568226422474448932),(211,8117436686676624883860),(212,139101174407337),(213,76472712479359561232523328),(214,6715425574331791884309),(215,1540278902792986631),(217,17614319690375003757757909580850020358),(219,31243054284973749249339604907494257358352759054340),(220,1139548160249143477),(225,8560316189677756973254),(226,267426484283635801780595769380),(227,4464580488032411901977),(233,13288939673),(235,6715317487940734992405),(236,1139514071965737108),(237,139100368904340),(240,9335097462319832506541),(241,76471310414177080487125013),(255,13134550211474074664996),(257,544992735691186244),(258,1860040526267899959),(259,1130524467044843668),(260,20737630312),(261,16980287641),(262,1802453),(268,107598235323386772274356229),(269,653653801574235836525544808452),(270,11363649242107861958661),(271,10773348923201055662084),(272,8560077473055761301639),(274,8560081978854747472005),(288,810733705034899477),(291,108203325431501441642864647),(293,92919873806472),(294,11342651461),(295,10847144907794660253702),(296,11342651463),(309,67797849085458154250345060816981925908),(312,12483698857),(317,10330568523584068886553),(318,36573843105737397166587924),(320,1040440377856041110),(322,15827545123067422515222),(323,11437445230550093045801),(329,36573843357940076079423508),(330,1031427681043259561),(331,76167972019532010070442038),(332,3456788386828252150479121295447848218536230916),(333,1130533264413204676),(334,98964167204916),(337,11400326545377130127382),(338,864795044384989340),(339,38387195256937462955900969),(340,93695551328666361425813529),(341,12483674284),(343,105015642783903),(344,15973351593),(348,1639378441399271461),(350,1139516820879122582),(352,7261830578286269609536348251029510),(364,981897982156128310),(365,869299743725306028),(367,869298094457880748),(369,128452426897000134244352014),(376,131404995559591),(380,106115020087441),(383,1135006070667681844),(396,106115355779217),(398,139103791587473),(410,125907370541209),(429,1818777),(431,792301272474824569175759085589),(436,257522661221262928768196198422),(437,30830486412040401280090116),(438,104465886920854),(442,1107989974220185750),(448,93090719443434730103742484),(449,98967322140813),(474,103374078517964623246032903),(476,106115557081245),(484,12953551031),(492,1135011022027219100),(494,11363487112520941248532),(495,14905541226988472623148),(499,106115154444447),(511,1031445275444158612),(514,9076662876011016405140),(520,3991983132392807325053001755931206494487461892),(533,2924853),(536,16980361373),(537,108311694327940),(538,109411205955716),(539,116008275722372),(540,124804368744580),(545,3099395315889445421062),(546,1459221259950268420),(555,1026937276964839556),(559,1468229558850871302),(567,8191327264457945718919),(568,1035945575865442438),(586,15053020595190753755202),(588,112709740839044),(590,71335183677961894102401192),(591,113809252466820),(593,972894627769270419),(594,120406322233476),(595,896324638145159302),(596,224307217989731),(603,107606942200102012205047885),(606,887303695062114436),(618,1139532215585702014),(631,999917878961954963),(632,9224480046622621188243),(639,16711868569),(645,2072789),(656,999917878962077846),(657,139103792046256),(659,14430101654),(661,125908511531215),(666,2040021),(668,16711852215),(680,14497145029),(681,106115691282591),(684,1040435979809554582),(686,127008022667411),(687,206716307021865),(706,139102651064525),(730,105561505865792),(740,106114684543133),(747,139100905914525),(756,129757875667111),(758,950343643813716100),(761,1071984270166769830),(763,1031423831812808851),(773,2040039),(780,2040037),(784,1121489226148790296),(786,16711876777),(787,93696436993080272397582358),(789,106115557138606),(790,27716837426),(792,1044931881915957257),(793,778333),(794,10330316306611169271816),(795,38085258972469627871150124),(800,1135037963552194764),(809,1135037413527748780),(814,1648386740299874350),(818,131407076245678),(822,130857454379173),(829,7261835529744121302002566739337252),(835,8781695141208258961583),(836,139104060407987),(841,9076770979996205965510),(843,1697904892972556313),(852,136905708314840),(853,2150190453584401461496005454520324),(854,106115154444445),(856,12953551007),(860,12953510069),(861,82473305227288),(866,990910679572709523),(872,127008090144964),(894,105015844151461),(895,1751936540138848260),(896,11437553313091718209561),(897,1769950938648330244),(898,1787965337157812228),(899,89767428043307229095829545),(901,1823994134176776196),(903,1842008532686258180),(905,106114684649631),(906,3514653),(907,3547445),(908,9076816018191838306482),(911,3350793),(912,139101174472878),(915,139100905971886),(918,106115624247441),(924,689132665060360244),(927,15532302638996890222600),(928,3514649),(929,3547417),(932,92367366332456),(933,2474681780119004701627357191184404),(934,1139536063003795624),(936,3547421),(937,1031423832416747653),(938,3514655),(939,3547423),(940,106115490046097),(942,76471679389621192861393041),(945,3219749),(950,3186983),(956,3481897),(957,3547433),(958,1139531664621707438),(960,1783483730447679532),(962,1819512527466643500),(963,1842030525603495980),(964,307041169708493860410606764060),(965,14942340130748496445506),(966,9335097442526072922257),(967,76473634933671682308096188),(971,2531609),(972,3121461),(975,1026926824623882292),(976,2924855),(980,3547447),(982,1139548157161939118),(983,1139536064882180124),(984,9297848144166145523836),(986,12953534641),(987,311992928795602618697247981598),(989,74357424264358147099312296),(991,160950945671151468505186172948),(993,3547457),(994,16980123831),(996,3252549),(999,12953510045),(1000,16980418736),(1004,3318087),(1006,981902929958592644),(1007,229256362475570),(1008,14610298737421724516418),(1010,139101174423697),(1011,139101979811997),(1013,106115355779241),(1015,9224412492627606724791),(1016,12581242475300793319484),(1018,3514709),(1023,12953493677),(1025,756685010740740136),(1026,1134990677504892952),(1027,9335115477817450897565),(1028,1026900988382969956),(1030,981901280825409620),(1033,864771401797632064),(1035,1134987379439861884),(1036,80273342496894),(1037,963850593599782998),(1038,819735405523927094),(1039,1035908187637710950),(1040,684627416702812184),(1042,3416421),(1043,3481957),(1044,196269000269892),(1046,3383655),(1047,3449191),(1048,3481959),(1049,981897982156251301),(1050,2941239),(1055,106114684666013),(1058,1652857348336697348),(1059,810728206269186100),(1060,1040433780048076967),(1061,881506399244266231986032812052),(1062,227057339220018),(1063,107598382910851808959569961),(1065,15503401095),(1069,7305793464275908952088),(1072,26297272838392927807053849),(1073,51177427936563469212387987540404125700),(1074,6247244621162532862840330308976646),(1075,125908578640008),(1076,3416445),(1077,68916741526723104842367124),(1078,1117012568181407864),(1081,15385071003414905503780),(1088,84122707067025),(1090,15369183365),(1100,169880721203220),(1106,887309742174822532),(1112,139102651064516),(1117,972870438513442949),(1128,7221112276277194897570290918531170),(1137,711649014467035166),(1142,100616656642201),(1148,139103791849648),(1149,11342651540),(1150,9150409303414520447096),(1151,1802455),(1152,125359158239381),(1153,626464158842126434334149943360),(1155,186922681524277),(1156,125908376821907),(1157,15369674888),(1158,1139514621720789020),(1163,11437373174605322534943),(1169,1107989974220185766),(1176,8560329705973257527462),(1187,2039991),(1188,8560329705973257527465),(1199,4501446939737518915604),(1210,76473007690308537493561500),(1211,1535741218305245192),(1212,11437553330685045284895),(1213,139103590326429),(1215,11363464595622852796441),(1216,1031423831812767891),(1218,544992735221284884),(1220,1116972980930379896),(1221,186931875586068),(1222,118760544739464),(1229,11363649245956354228265),(1235,981902380337037398),(1239,1035953266741813289),(1246,139101174407344),(1251,17613609726801645310645872814238875652),(1253,15089828501747556081668),(1255,12617964789823162097671),(1260,1040440378728456328),(1261,11363577188362718978073),(1262,11363577188362450542617),(1264,3383639),(1265,3383607),(1266,38385424085766964454301704),(1267,25691961310803128658108438),(1268,959366238378991749),(1269,10330568524683647590420),(1270,154487222747158),(1271,154487692648470),(1272,1396149973036736534),(1273,11437373172956055117855),(1274,6936791010669057171596),(1275,106114684674215),(1276,972894631594459269),(1277,972894631594729605),(1278,11363464594523139842073),(1281,13208364209916567396422),(1282,14563606552),(1283,8117540287063797440665),(1285,1031443076219043987),(1286,3468379745758919294996),(1287,12654934865557425012774),(1288,2548021),(1289,3416405),(1291,1139538264443338948),(1292,968378385771675798),(1293,1040450275608510614),(1294,227806659411204209047674978316),(1295,118761551708365),(1296,118757524660360),(1300,12953551017),(1301,103366375415972),(1302,1387138925356941332),(1303,139103590645948),(1304,2040023),(1305,1950072384023330824),(1306,103366241001619),(1307,117110606307475),(1308,106115624304809),(1309,1139548159443738805),(1310,990910679572783237),(1311,824258248953725061),(1312,120960709206164),(1313,138546787590209),(1314,139102919237789),(1317,3416373),(1318,139101979771037),(1319,1535760461839237140),(1320,1535756613347213332),(1321,2924885),(1322,31435797993682745161973780),(1323,8523292078996316143748),(1324,1139511323186667668),(1325,855784546259771542),(1326,1802393),(1327,22885113960),(1328,16912425025),(1329,139103590383803),(1330,11437553313092724842521),(1331,139104194724069),(1332,7010478902823754031246),(1333,127005405552775),(1334,139104999612573),(1335,131407076188334),(1336,130857454641349),(1338,12953567401),(1339,127558718169257),(1340,139103791587497),(1341,2287643992258964013076),(1342,689133764974985270),(1343,106114214838408),(1344,13208413752811003355174),(1345,8121049153),(1346,118757524684945),(1347,106115489980583),(1349,1044961022799683748),(1351,1044953875101622408),(1352,136904768807128),(1353,465523892308108917260761160676294680166404),(1354,1031427681043259565),(1357,1387141674270367780),(1360,16712007911),(1362,1396149973036736550),(1364,107598235332395619655786537),(1365,102767402575407293557080149),(1366,3514711),(1368,89464348029142593159110694),(1369,11363577185613537116185),(1371,106115624206397),(1372,15973810349),(1374,3468379729264902455318),(1376,810733700538114069),(1377,13208413748962577801223),(1378,1139538264443338916),(1379,99517749108884),(1380,11363577184513824161817),(1382,9335097462319832473764),(1384,2793753),(1386,3210048751039303434262),(1387,106115490046111),(1388,3394583733124747935764),(1389,27808429941757935089778696),(1390,1040432131183337631),(1391,16979828889),(1393,9224227824150620070042),(1394,11437373174605322436639),(1395,1396146124611698710),(1396,8560320698775009263749),(1397,10330415389651463372805),(1399,8523260544995784310824),(1400,544755279439118144215819878532),(1401,1108007568553975958),(1402,792726454291046533),(1403,127005338443912),(1404,26296424243129542303277076),(1406,118211795779732),(1407,8191196642473344655502),(1408,26296534923593984560586772),(1412,1531292598487195673),(1413,16712122597),(1414,1818717),(1415,139100369068205),(1417,14496292957),(1418,2150128559605231334346751075393563),(1419,127008291619031),(1420,972895730301067411),(1421,9150553435095270719608),(1422,1116958684661604383),(1423,3468402264857574031380),(1424,869298644079460476),(1425,16980312269),(1426,139104060186781),(1427,1026924081684324520),(1428,1107994922022486151),(1429,74960337616136971368841336),(1430,314470321470415540720478142508),(1431,249),(1433,139105000063037),(1434,187472571580438),(1435,972877037260972165),(1436,139101174407316),(1438,12581165904211053658180),(1439,703177750965524787600768081940),(1440,881489779466072385641662685252),(1441,14497276063),(1442,14497276111),(1443,120411020517533),(1445,14093884489946221756467),(1446,1135024764445753439),(1447,118757524684933),(1448,106115624198311),(1451,12544925484194460246084),(1452,1108012515215138985),(1454,75564874335441879278280861),(1455,869289845570257032),(1456,103366240837765),(1457,139105000005820),(1458,8596993480850920480900),(1459,1135023662853726292),(1460,9076843046387410083975),(1462,972894630118334617),(1463,58337607609947170532606110),(1464,124807187701924),(1465,124806717800596),(1466,131404593086639),(1467,15973785776),(1468,1067447680156934276),(1469,986407080079966358),(1470,1108016912255041711),(1472,9335183005420965167254),(1474,1040435979809603759),(1475,1040435979809628310),(1476,999899734335545494),(1477,106115154436246),(1478,544994935452770340),(1479,8781650092015765151889),(1480,959375034069352613),(1481,972894629648466067),(1484,10330568516986596392967),(1486,1531292598487392285),(1487,9076870068535266418886),(1488,7969952822021810364549),(1490,841829452995792693763126640644),(1492,16712007863),(1493,103366241173637),(1495,68916889132195395157598356),(1496,74357498236005667501957255),(1497,229253879201812),(1498,2150190453584585897409895756611588),(1499,9335079442970970595496),(1500,96766755176457),(1501,11437260579116744433689),(1502,9076667379610442629270),(1503,9261373529272213880982),(1504,13208364209366676987945),(1506,14765711567),(1507,9150454357554480742416),(1509,139100838273117),(1510,869299739899117598),(1512,139102986404027),(1513,120960776265887),(1514,981897982156210240),(1515,11437229051169969717255),(1516,119860593524862),(1517,869298094457880735),(1518,8117526758670581694612),(1519,3137817),(1524,32038895664264827462058000),(1526,972894631594926228),(1527,1639378441399271473),(1528,103366375415956),(1530,1139542110049312935),(1531,9298127387684947132540),(1533,1396146124343336982),(1534,11437229051170506792998),(1537,10330559509787811454981),(1538,1031443076219551892),(1540,309052791132707841708386514007690637310213397489434628),(1541,869298644079050780),(1542,1139516820879220884),(1543,18858582120),(1544,4464580457792821968904),(1545,1139516820879220900),(1546,13134550210374026240036),(1549,9335043396581295685780),(1550,9335043399330074755220),(1553,9150242661430939549736),(1555,9335165015761937146024),(1558,1026940575633997924),(1559,127006882168968),(1560,968378385771700374),(1561,76170185763930494244798588),(1562,105561573007481),(1565,106114751381520),(1568,14905446628855839596585),(1569,9076843046387410460847),(1571,972895731106373767),(1575,959372835784401053),(1576,106115624304785),(1577,13208332683068297371689),(1579,9150661547879103561848),(1580,127008090284168),(1581,14094388902450336088115),(1582,76473708657583836319948920),(1583,125908578640070),(1584,9334921796642577686697),(1588,15827450544176243048456),(1589,76169447826614099730939934),(1590,959376134184804486),(1591,1044953874564186245),(1592,609136625549358428175966994566),(1593,127557845958789),(1594,12953452607),(1595,7969952822025031950483),(1596,999917878961954951),(1597,96217938927756),(1598,74961444515344891086233720),(1599,4464575992129231691817),(1601,7527064310176384426126),(1602,14497210527),(1603,1035950524204638342),(1604,65288672737233518396997672),(1605,118759403757701),(1606,89464348038143194538647559),(1607,139105000005852),(1608,139103590645979),(1609,74659582049377999683526804),(1610,14899937373),(1612,114852565098902885036040252),(1613,127558718431408),(1615,16711983320),(1616,1540282755446136863),(1617,118757524668551),(1618,30225949706249592599789572),(1619,8412530547011919970436),(1620,990912328840544404),(1621,1044961022799421613),(1622,227055460081686),(1623,1062977070912282788),(1626,76473782525558394936655892),(1627,104465886789671),(1628,85840706476247293465100300),(1629,85839452097665674579779604),(1630,125908847075538),(1632,1878068121399910453),(1634,5801001907481576369783034735730710),(1635,188031454339094),(1636,120960776331471),(1637,1818839),(1640,1540278906014588953),(1642,3088695),(1643,9224480049372071608498),(1644,1387141674270367764),(1645,15385156583352495956021),(1646,1062977069301235887),(1647,990910679573217413),(1648,10330415389101976133654),(1649,11363577191111095369757),(1650,9076870068535266394319),(1651,28413151353713248679698452),(1652,9335047916675275423808),(1653,1535760461839351828),(1656,972894631259308180),(1659,20871848040),(1660,544992735825420310),(1662,14899970263),(1663,16712007895),(1664,139101979844796),(1665,9076798003793396162710),(1667,3468379716618840883220),(1668,70126147096801536703266948),(1671,1067452079008948356),(1672,10330568524683177787400),(1673,1012738319093439244299231444996),(1674,1139548159443738781),(1676,118757524684935),(1677,118759537975431),(1679,16711983287),(1680,7932955736241568268438),(1681,16711491737),(1682,1040432131183288470),(1683,959366238378950809),(1684,139102986346669),(1685,11342651542),(1687,1031424932129874068),(1690,127006546403463),(1691,972894630789128325),(1692,8744801651410700239046),(1693,84628017489329076144701465),(1694,1031427681311695017),(1695,14899970261),(1696,756674014751826021),(1697,1040435979809603750),(1698,8818588628805050089668),(1700,887308094182588581),(1701,71335183677961894706446504),(1705,981897982155882520),(1706,1860038328989442073),(1707,117108257226888),(1708,117109331009684),(1709,252559716987521837668862312452),(1711,170980367065110),(1712,4464580457792821968916),(1714,74356907868128918665355417),(1716,1031430430090764457),(1718,9335097462319832539309),(1719,824258248953766021),(1721,10330307299411780313096),(1722,8560104494653659848837),(1723,869295345141883030),(1724,13135149190774271000612),(1726,1396163716931960851),(1727,574474002033395896488501248134),(1728,4464580470438883541014),(1729,75564874335441879278198931),(1730,8560104498502420471974),(1731,1745053),(1732,1107989974488637606),(1735,972895729159970963),(1736,4464566981082961223702),(1737,36573732709031619284246553),(1738,981897982155661433),(1739,86869808193566),(1742,999917878961578119),(1743,11437553330685045162015),(1746,2576128491667288936085707345477676),(1748,125908377297060),(1749,8412679160296561352741),(1750,8707908164362121380014),(1751,7383678546517717019819654160678953),(1752,247607956756593339174915981316),(1753,3468379729263694389268),(1754,28412966877248818111553561),(1755,139104194724045),(1756,262470492037476332790507159556),(1759,113945317250806005604073494),(1760,70126146939151356932333592),(1761,11363649242107862130708),(1762,1044931881915957381),(1763,711654505246302225),(1764,14765711513),(1765,1067474069576982676),(1766,130305081458861),(1767,3468379716619243560980),(1768,3468379734761185419284),(1770,120960574496901),(1771,990910679573119109),(1772,11437373172956055117849),(1773,1540300897387798553),(1775,1802335),(1776,188031253012550),(1779,262474119257666047147430658054),(1782,209542068687141366905531490172014975163229762681470980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a207ec3371a49 0x49404480031a56 0x29f201ec03d19f2 0x83c2ea40899ade) (w 0x50c2cb88d88363 0x328c092880319f2 0x3742a1817b1916 0x6fe001890f000e)) (q (w 0x215c5098c9509f1 0xb5e00385430d42 0x163467c81251911 0x6fc2a18c8b05ae) (w 0x6fe001890f000e 0xf2127c2dd049d 0x296446141bf837e 0x350a16bc94512de))) (q (q (w 0x64c07442e984b6 0xf217ec1cb01d3 0xc7c04743098dea 0xbf40e4841f0982) (w 0x2d32074c0e90aa6 0x3a62c680e90862 0x8a40748b3911a9 0x3a660583570446)) (q (w 0x3a40778b391169 0x76446140e981ba 0x22844b780ef121a 0x22d2074c0dd01d2) (w 0x27840c641c98352 0x21743d487431426 0x1a8442f885710aa 0xbf61ac80a903b3)))) (q (q (q (w 0xc843118d450561 0x1ae40d48958862f 0xbf41a1c1bf0612 0xc2407480030392) (w 0x204a17ec50f037e 0xdb40ac835d82aa 0x2fc439382530806 0xc0ec4361947e)) (q (w 0x4841868af483b3 0x94c201836d019a 0x964011437d8e4e 0x33406781e68047) (w 0x88c15780231026 0xdfe19b8a2b1756 0xd841bf83d306f9 0x25bc46f81d9128a))) (q (q (w 0x3a417e895d1142 0x16340df850f09e6 0x3a6184803d0b2e 0x5a217ec0db1139) (w 0x76449580ff81fe 0x22744a088db05fa 0x6fc074892f125a 0xc2401e85970b1a)) (q (w 0x72605c81c881d3 0x766129825b14dd 0xd0a0d9c1b31155 0x3a40df83090392) (w 0x3bc37a82d68393 0x5217ec0b901ba 0x2eac36f8813019a 0x2bd41ae4343866e))))) (q (q (q (q (w 0x1c9c129830d06da 0x34a415780230686 0xd761b08b1f0ac6 0x94c06783990555) (w 0x54011836d1026 0x28ac5d58223055e 0x296a00ac361066e 0xd861e88727055e)) (q (w 0x561ae8125002a 0x5b4129830d0c61 0x7bc393862306bb 0x25bc4a282d717e2) (w 0x188c138828e85af 0xd0c35f825900e2 0xa221a1cd290dbe 0x94c186816d00b2))) (q (q (w 0x2434393834d03de 0x158c3a182d70686 0x4bc28a8b1f1002 0xc244b7801511be) (w 0x228405c894505fa 0x3a40df803d0392 0x1bd40938940802b 0x2e4495892d0482)) (q (w 0x76424041c9913a 0x10ec31182b114fe 0xc840b684fb00b2 0x20043fd87431426) (w 0x3fc46d812f0a2a 0x49c43f88bf03f6 0x72418489410fca 0x24b444e80b91256)))) (q (q (q (w 0x6fc01e80e9002a 0x6a405d8b4c802b 0x6fc18480e98a1e 0x1b7435f82aa8393) (w 0x204c0a48d2a83b3 0x237c47d81010222 0x165c00a81bf0392 0xc542a941c9807a)) (q (w 0x1c4a16bc4230852 0xbf61e583bb0fd6 0x236c17f82d785ae 0xf42cb81c9125a) (w 0xfec16d41c9837e 0x6fc47d801485b7 0x9341288a0c862b 0x6fc18a80dd04a3))) (q (q (w 0xa3a00ac1c9002a 0x346a0dfc28916ca 0x2b0c16041c98a86 0x12da160c8ab115a) (w 0xc564128a130b6e 0x5601e86f90029 0xd0e47887c511bd 0x22821a6c2d71289)) (q (w 0x80a1bec8b501fe 0x6b44c242038c66 0xdfe37c803c835b 0x23b418486f90685) (w 0xd321a1c03d0b2e 0x237418489590df2 0xd0e01e85970686 0x7c013838115d5)))))) (q (q (q (q (q (w 0xc03481671396 0x12c424a84f5002a 0x10b401e85930b1e 0x284c42f87170e86) (w 0x1a8442a89e110ae 0x7c1be8896803f 0x165c258878906fe 0x10b401e85930b1e)) (q (w 0x7e18483430406 0x165c44b86f906f9 0x5400f8041007a 0x10200fc3090686) (w 0xd0c00f889f161a 0xc200fc58d002a 0x52c4898b8907fa 0xc24493837f1222))) (q (q (w 0x165c00f800711b2 0x7e01e80030b1a 0x2282018c7cf11a9 0x3d412088b5024e) (w 0x1be44c280698682 0x6841848015007a 0x541a081a1035a 0x185c321829a835b)) (q (w 0x9340d64203991e 0x23e41758db6849b 0x240c5ea829b8bae 0x237c2d7859d0b46) (w 0x2284461812f0c46 0x7ec441434392de 0x120402c807d02ea 0x10b421d88a1013a)))) (q (q (q (w 0x6ca04ec51308b2 0x22b409b864308b6 0xa0431188970ce6 0x10b445a837d0642) (w 0x6ce0218459024a 0xaf41a6c07311e1 0x49404e81b3025e 0x159c021c5130086)) (q (w 0x22d40938894813b 0x22d410188aa857b 0x96c54088ac8407 0x8ec145437f847a) (w 0x278402143819b8a 0x159c42f88550e86 0x158c00183430d42 0xa02021c4b109ea))) (q (q (w 0xdfc1608dc514ae 0x144c3b987fd1062 0x4ec0d9870b0caa 0x16f422082b1026e) (w 0xc8431188970ace 0xc1be82bd0406 0x10c09284b1085a 0x1be42b1843b19f2)) (q (w 0xc240d6824d007a 0x27445c41b3803e 0x1d0c4f0812701fe 0x4bc42f8855069a) (w 0x33e402181b30d42 0xf4001824d0df2 0x12c427a8309003e 0x1c40024043835a))))) (q (q (q (q (w 0x23e4240859d0b46 0x251419086230b5e 0x10ec2b1803d0df2 0x23741848959035a) (w 0x144c22c8cf9025e 0x227c350885513c2 0x1600f8043049a 0x1452f80bd09f1)) (q (w 0xdfc2db88d08087 0x19cc32a88ab0c72 0x22b431182b11b82 0x209c28984590502) (w 0x1fcc09289e1105a 0x1a427c8b1f0fda 0x10c37c809b0642 0xc2400f8341007a))) (q (q (w 0x1600a80050082 0x109c39082f50561 0x1be44a283210852 0xf4184800512b2) (w 0x244c3e28926800b 0x1448886f90dea 0x902002c03d0006 0x130c6a9401f8862)) (q (w 0xf342d1859d039e 0x22d400f8583164a 0x5e444b88a10482 0x372c578401f81ba) (w 0x2c942c18b230052 0xa61e685431102 0x12c401385c31949 0x249a020c4fb0692)))) (q (q (q (w 0x22f40c580070052 0x13e406e80fb003e 0xd8c6ec81250c66 0xd04001858d0dd6) (w 0x25e442b8a130656 0x54350885f0f52 0xf437a86f9000a 0x10e3da84248053)) (q (w 0x216a00fc341003d 0x1e0455282491452 0x1f7c10287050dce 0x10ec013839b056a) (w 0x13ec1a483470082 0xd64054832b003e 0x1a020c4591426 0x2dc2b1804114ba))) (q (q (w 0x1ea44bc871710ae 0xf437a86f910be 0x21544f085130172 0x33e409c81250d42) (w 0x10600280150052 0x22f40038adf124d 0x10427c80fb003e 0xa405c8cf9024a)) (q (w 0x284c4bc86f90dea 0x1a8442f88570f52 0xc01e8015000a 0x25a40d489c8800b) (w 0x1449086f90dea 0xe002893b0006 0x2732003c10d11f5 0x1ab2001c0050006))))))) (q (q (q (q (q (q (w 0x215200ac169016a 0x7e19586a10c5a 0x2722014ca830009 0x1fc201ec6f50f8a) (w 0x1065ce856d075e 0xa44b4803d1399 0x14001801f12a6 0x5640aa89888007)) (q (w 0x234c07788b2800b 0xa659485f4803f 0x22da01ec5410c49 0x11fa034c8d701de) (w 0x3bc44b409b8896 0x2ef4202409d9172 0x1e2205ac337158e 0x21c50e40b78962))) (q (q (w 0x48205cc56b087a 0x2f60668009029e 0xb9c61180cd06d9 0x18746ba828b051a) (w 0x94c1158d2f04d2 0x27444da82950e4e 0x4e603e824a81ff 0x5e617782ed03d1)) (q (w 0x62e0a181491311 0x21b20d6c6610be1 0x25dc27d41b38aea 0x13ec56889ea8407) (w 0x9365078cd08497 0x22cc5028c8b0315 0x1af42d18c5c8317 0x62e0c58d2a8503)))) (q (q (q (w 0x16ba15ec5a310d9 0x27441e98a6d0502 0xb062d185ae8503 0x19ba0c5c1650315) (w 0x1c9c36c830d0cc6 0x7c0fe8ad88613 0xa021a1c8b311a6 0x2fd414742818b06)) (q (w 0xc3403f86230562 0x2ab40b3437d8e4e 0x1e8c3d38a130e82 0x190c30b85d286ff) (w 0xe1e32882aa870b 0x16921c4cacd0555 0x115c26c838b8936 0xe5e06381d30b52))) (q (q (w 0x31c1cb857f08ad 0x34f45b88388872f 0xa3414882e50e4e 0xaac61182208713) (w 0x2b3419d80370866 0xd5c5b8834f0baa 0x187411582691a7a 0x8860368818806f)) (q (w 0xe8e03a806d102d 0xe965a08a5316ad 0xe221d8c8290b99 0x8f414643898456) (w 0x5c410d8cd0851b 0x4d43a08aad02de 0xece51988008437 0x92e07781fd0495))))) (q (q (q (q (w 0xd5c19c82230555 0x1e9c09443bd86a2 0x10a21e7c70f0436 0xa321f0c7130592) (w 0x1604009428d841e 0x2cf427b43e38aea 0x21b433182b087db 0x1af432482710556)) (q (w 0x29e436f86e30d7e 0x1e9c1b343f58c46 0x218410d83cf008a 0x12543c4871f03fa) (w 0x4d421e844109ea 0xf3e37b896c8437 0xc200c6f713a5 0x101435c896c880b))) (q (q (w 0x16f41cb440f8006 0x35bc07f818b140a 0x255c459840f13a2 0x104e001850f09e6) (w 0x104e2098d230c41 0xfd220ac40112d9 0x3345c0441987a6 0x2fc45d586df0242)) (q (w 0xd84477443f866e 0x1cf2241c125025e 0x26fc0b685b710e6 0x198410780590c72) (w 0xac4145828f0ce6 0x94c24180ff0c46 0x10fc1df872704e2 0x1064469801f03fa)))) (q (q (q (w 0x27440b284f31a52 0x49c21f40ff8006 0x25b2093c3c718c2 0x594279812701fe) (w 0x35e207fc00313a2 0x26fc36e88270b6e 0x13e407e8b810fe6 0x83c1118121019a)) (q (w 0x2fc45158bab136a 0x7c19b84f3052a 0x15cc2bf886d0612 0x274407f85630b06) (w 0x5940018957081e 0x13da07fc413007a 0x23bc2b6813d166a 0x62c469843b08b2))) (q (q (w 0x1e00380c703a6 0x49e4b680bb11dd 0x7c09a8b1d163d 0x234c2b680071166) (w 0x15440e940078116 0x1c093440f818e 0xc07f840512da 0x1d40368438800f)) (q (w 0x17dc30b8389070a 0x24041d240758456 0x10ec4da837d07ea 0x49e00180c700ea) (w 0x27441e9858307e9 0x86c37581b686fb 0x92c2b3856b0882 0x4d41ac80a90686)))))) (q (q (q (q (q (w 0x278c6da8861099a 0x7c4f5873b13c2 0x6de45988d303fa 0x86e1df82710ce5) (w 0x6dc4da80370c86 0x9a4311812706fa 0xba01bc00313a2 0x6a44b6400b8016)) (q (w 0x3fc00389d1006e 0x16040d940078006 0x191422485d8805f 0x1e01e8006806f) (w 0x24fa07fc1fb15b1 0x1e0038003007a 0x49e2b9857f0049 0x187411684510bb1))) (q (q (w 0x1d043fa81668367 0x59e3ca879d13c2 0x7410141b793ba 0x4d40db4027804e) (w 0x80e33f85d4836f 0x5260a481431031 0xe260aa8159102d 0x18241b2828d1565)) (q (w 0x261c4da837f02ce 0x3762146c32b01ea 0x186c35143a58f52 0x2acc2e184fa880b) (w 0x106637b89d08827 0xc4b689d30006 0x100e2018376887f 0x12264598a05081d)))) (q (q (q (w 0xbc2d9448b8006 0x2b62247c5a3091b 0x124e2b6849183de 0x284c3ef84131369) (w 0x20043fd86450e2e 0x16742d1851510da 0x4d419580f50b1a 0x1fdc37583a48827)) (q (w 0x16bc2b184f9163e 0xf9c4ab81350826 0x274c357832101ea 0x21d463a86f2874b) (w 0x4bc2cb8515155a 0x274c35783a511de 0xac433986550642 0xc4e886230642))) (q (q (w 0xe96003848b087e 0x6da1f3c1f702dd 0x191c33941b781ea 0xe9601e83a48827) (w 0x10fe22e845b1b71 0x5c2069c0d30a29 0x4cc39e87fb035e 0x15cc2bf886c835f)) (q (w 0x32142b9886c895b 0x12be5028b230b5a 0x21b2258ca051645 0xaaa25acc850b3a) (w 0xe1225bc6e30c96 0x12d2264cc8f0d0a 0x12be50284af0962 0x234c07d889919c5))))) (q (q (q (q (w 0x3312258c5630b06 0xa6c52644b5836a 0x16bc2ce862310da 0xe9414dc5830582) (w 0x165c6e844cb8006 0x134647789d3099f 0x1c24580f50996 0xc0420d44cb8006)) (q (w 0x2844ed83df0f0e 0x1cf43a08a4b0f82 0x2860fe83a701ea 0x5bc0ba805f1395) (w 0x2e424a878b0142 0x164c0fe83a701ea 0x32ec0f2405f8b1e 0x4943fb80a50ea2))) (q (q (w 0x15fc1a184f910da 0x223c2d785630ae6 0x5944c3858d00be 0x234c0fe83a701ea) (w 0x1a6c12d837680bf 0x36dc53c8665055e 0x1b8c34482a50c46 0xb042ce886d0c92)) (q (w 0x29e415740a18b5e 0x6f40c1862303ce 0x21b43fb85a30ea2 0x158c2b9857f09f2) (w 0x341c09288d30142 0xd044e9805f80be 0xe9c20480f5074a 0x132c46981fd000e)))) (q (q (q (w 0xc268848b0006 0x286003848b01ea 0xcf4052c1ad0555 0x1a6c15783770d1a) (w 0xc05089568173 0x9c3e484448143 0x1cf41a587e11766 0xd0c0b781670ad6)) (q (w 0xe9c07a8165130e 0x25d2013c8d303fa 0x7964da84090682 0x1c05084cb074a) (w 0x1c143a243018006 0x7040de8019031e 0x1fdc3a1875102ea 0x158c25884f9065a))) (q (q (w 0x9c09581330602 0x3d44c385930b1e 0x7f400383a70142 0x74424584cb11a6) (w 0x6600183a513a6 0x70400e82b71b61 0x1c5c3a881750696 0x158c27c87f70e86)) (q (w 0x341c095813303ca 0x261c1d282690032 0x1c1d380a101ea 0xc26588d303fa) (w 0x122c07a84d10916 0x277200cc003000e 0x34c20588010e2e 0xcac07a8db30a2a)))))))) (q (q (q (q (q (q (q (w 0x1e5c69d401d826a 0x9e19581fd19c6 0x7419584b11bbd 0xc1d28019003b) (w 0xe9200cc0070916 0xc00c896d02ee 0xc7c1ed8ab68143 0x1c5c4478dd913ba)) (q (w 0x234c3fb81fb0f52 0x158c2c18ad909f2 0x63e09a80f51bbe 0x6d41bd82b5022d) (w 0xd944ee8ab305ba 0x34c40087a90e2e 0x63c6d98515163e 0x2844ab832b026a))) (q (q (w 0x122c07a83a50d86 0xc00c896d000e 0xc8432582de800f 0x1cf405b8bb28143) (w 0x178205bc16f15b2 0x1c3c25441179062 0x74609783e6836b 0x6aa0f2c0fb11ad)) (q (w 0x154c21141ab8b12 0xb7e416867a856f 0x1df214cc2150531 0x13e2180c42305ce) (w 0x27843fa85151626 0xa621bdc7950f3a 0x1fdc3f687a9040a 0xa6652884f8840b)))) (q (q (q (w 0xd2410a81b50409 0xcac3fb8717068e 0x208c3bd82de836b 0x16dc10b85cb1056) (w 0x151c64f42058656 0xb7e2b1877c842b 0x2aca1d2c0cd06e5 0x1e8c1bf8a4b042e)) (q (w 0x3d409a8dd907bf 0xece1d9851487cf 0xff421183cb0ab1 0x4bc2cb83b28817) (w 0x165c0f78d06888b 0xf1c613448b825e 0x165c1f880d28953 0xdbc54387ba8997))) (q (q (w 0xcac1ef836489a3 0x18e442543df826a 0x1fec3718717104a 0x2c7c28a85631002) (w 0x59c02e886489a7 0xd2a0b3c0f50766 0x14541cd88010e2e 0x2f52269c21709a6)) (q (w 0x3d41ef44e58d7a 0x13d632f85f287bf 0x6ac5ea86bd0dbd 0x15065ae82aa8357) (w 0x284c55985c509f5 0x145440087fb0e2e 0x19ca2a3c0f5026a 0x197c338454b8642))))) (q (q (q (q (w 0x153e32f86688a9b 0xaaa1a4c37b0691 0x4f426540a7814e 0x132e56f88d286f7) (w 0xcac09e834901f6 0xd243e289568693 0x22cc50284af11de 0x1d3449f82170006)) (q (w 0xc00389250b7a 0x78416d4349965e 0x15be195837a83c3 0x78621181e10851) (w 0x1c8416d8b750d0d 0x164e2dd81e10796 0x37417382df163d 0xf1c4de8b390846))) (q (q (w 0x255c09e856f127e 0x181c47785970b26 0x26d416fc9d3095e 0x2cbc00189bf0692) (w 0x1f142b789568693 0x2cbc2c9c4af11de 0x16e6597859993a6 0xb7e24482df0e99)) (q (w 0x17522e1c06f1311 0x26fa2e3c4510466 0x2cbc2dc893f05be 0x16e60d4892485bf) (w 0x19ac35e865f1065 0x35241e5831b16c6 0x190c2e985d10892 0x226c30088ab0b76)))) (q (q (q (w 0x15bc44b45cb8bf2 0x109c1e5889f0aa6 0x175619084290f8a 0x178616d833f1a85) (w 0xd0445685d50b95 0x172e45b834905be 0x1ebc30085831179 0x154c32586728bab)) (q (w 0x1ed433945e791ce 0x17de2fc86708be3 0xadc0d1856f11cd 0x23642b789108347) (w 0x68c30082b70f8a 0x10a418d87b514c6 0x17da0d1c34905be 0x1c8430dc7b50cc2))) (q (q (w 0x68e1a481a30776 0x371433586430475 0x1c8442486610516 0xc8451483cb0776) (w 0x1fac147461d8682 0x17e430e81a28c43 0x298c2f841a38692 0xeec2f8461d8c86)) (q (w 0x247c4d786430c3a 0x5dc4a845f18bf2 0x17c416b88e90ade 0x68e16f83490346) (w 0x187416bcd411371 0x190c4dc46258bf2 0x24a433086010cd6 0xeec2fc87b50e42)))))) (q (q (q (q (q (w 0x1fc14746298c4a 0xeec317c7eb1092 0x17e43148a290796 0xd242e581a31386) (w 0x180448741a385be 0x18743a685cb926e 0x68c16f83490bf2 0x1ed4330866a8c63)) (q (w 0x172c390863f8c86 0x17e431883bb078e 0x18c60d182df0692 0x1fc31046519452) (w 0xeec1e38849113a 0x17e431886510796 0x26ba318c1a30692 0x247a328c5f90c3a))) (q (q (w 0x24e41e386510352 0x68c16f83490c62 0xb6c0a285588347 0x180430e89b085bf) (w 0x28a449043498bf2 0x2cbc4e280030692 0x18fc4d843498346 0x1c8431789210c02)) (q (w 0x22bc1a483cb0776 0x271400185f91376 0x24fa0d1cb2f0346 0x1c2c983498e9a) (w 0x19ea2c9c61d138a 0x85c3d287791062 0x164c4e9462f8656 0x18542cc83488b27)))) (q (q (q (w 0xd264e280070b26 0x17e42fe861d1369 0x164c24489248b27 0xd2659781a30692) (w 0x239a244c61d1239 0x28a424446318c3a 0x17fc2fd80030bf2 0xd260d183490006)) (q (w 0xd241e38599127d 0x27dc3104599965e 0x1fac6e0463f80fe 0xc2fc889b1156) (w 0x148e291891c8cb3 0xc2fc87b50c7e 0xeec32c83bb0e42 0xc2fd85ff0692))) (q (q (w 0x24a232cc1a30b32 0x17fc2fc87b50c7e 0x22dc1dd87210006 0x68c2cc83490cb2) (w 0x158c3428aaa8347 0xd263218a2f16c6 0x209427c8bcb1095 0x11122ccca4b1426)) (q (w 0xff444788ef00ca 0xf6c1f389570eb2 0x3d44c389c50846 0x2cbc0d189d307cf) (w 0xecc02c828c888b 0x3d409a818f0a8e 0x255a0c7c9c5000e 0x68c597818f02ee))))) (q (q (q (q (w 0x2cbc4df8445124a 0x15fc63e80c282ef 0x19444785af0ae6 0x118c2f9428d80b2) (w 0x1df44368a8705d6 0x291459285830c9e 0x37459c44458c0e 0x10a422288d28c7f)) (q (w 0x108c2a988ef0916 0x1d3430385bb1ada 0x23ba222cb2f0346 0x2c3c58f8bdb025e) (w 0x304c5db82390ac6 0x26fc31f84448c9f 0x9a45978177127e 0x24fc2dc8b2f13a6))) (q (q (w 0x2b720bbcb2f02ee 0x27741a389570652 0x7ec0ba873d1496 0x154c2138bc700ca) (w 0xe6c4df848b11de 0x2b0439083bb0796 0xf1c49f83cd11a6 0x11160d18b2f02ee)) (q (w 0x37144ab85e11845 0x21243f5818f0c42 0x274c22289250c22 0xf2c1dd83c7127e) (w 0x2cbc4df81a302ee 0xddc12f854082ef 0xf9c49f418f8d36 0xf7a1bbcb2f0346)))) (q (q (q (w 0xddc4e943df848a 0xc1413b4377965e 0x1d741078785111e 0x3cc00f83550e16) (w 0x261c4e2816501ba 0x10942b18300860b 0xf6c1f7830519ce 0x367c1b3845d11de)) (q (w 0xccc3d488310bca 0x1dd419486790662 0x32b455e88010ffa 0x68c09a8b2f0a2a) (w 0x10c400f4301848a 0xd9c37885e2860b 0x1fdc3f687a9105a 0x91409a85b71316))) (q (q (w 0x185430e43338b1a 0xc1419989b507cf 0x68c0b283010b1a 0xc061bb8b2f0b26) (w 0x18fc13483e70c9d 0xcdc5d58b2f0346 0x165c56b88ee860b 0x2cbc1808957060a)) (q (w 0xc0659789d306ee 0x2492182cc6105b5 0x5dc59783011452 0x59e26981668603) (w 0x255c0b381251715 0x24fc39082d507be 0x2b044e289870736 0x1f420b3c3c7079a))))))) (q (q (q (q (q (q (w 0xb562fe89b50f6a 0x1b5c36c82171969 0x1ed43e885af136a 0x16341e3893f0776) (w 0xf3456082d502ce 0xc041dd81a3078e 0x23ba0b3cb2f02ee 0x68c560848b05fa)) (q (w 0x2cbc1e383cd11a6 0x59c4928b2f13a6 0x2e920b3cb2f0602 0x284c5648907065e) (w 0x18c02e82750e2e 0x14541d988010ff6 0x5de07a80030c02 0x2e9216ac3e7129d))) (q (q (w 0x7ec00b817515a2 0x63c13088cb1012 0xcf41cc81990172 0x1ed418d80650d7e) (w 0xff43c684251116 0x17e432883e70c62 0x10b4506418f8c02 0xb540c782fd885e)) (q (w 0x4d4099812b025e 0x180407a8177024a 0xf9c2e541778006 0x2ebc60e430184d2) (w 0x9a42ea88cb0667 0x17e41a483778c02 0x14543fd8a130006 0x3bc60682d5026a)))) (q (q (q (w 0x5dc180860101ba 0x7843cf43498006 0x2e943428d7d05aa 0x9cc3d48a131476) (w 0x1fec2b1806300ba 0x145458f83b31002 0x5dc18086010bf2 0xb520bbc2fd0006)) (q (w 0x4bc3008135031e 0x5dc09281330256 0x5de1a4800305fa 0x3d418083e706ed) (w 0x78600180dd01de 0xc062b180ff0ba9 0x18c43c685af1116 0x163413485f907ce))) (q (q (w 0x18040bb859703c2 0x102c47043498006 0x4cc09582d5031e 0x19441a48125026a) (w 0x5dc0f086010b2e 0xc13486250006 0x9a430d85f082ef 0x270a0c7c0030bfe)) (q (w 0x63c39041e18c52 0xe620bbc1770776 0x1ed40a086bf0ab6 0x2b2421284630652) (w 0x10ec2e282db0902 0x16bc27d864b0c92 0x16438b8a130dc6 0xecc40087fb0ac6))))) (q (q (q (q (w 0x3d42fc8515163e 0x151c48885fb123e 0xdac289418f8006 0x5043f684c713c2) (w 0xd262b1857f09f2 0xb041b5c6490281 0x200c00b83490dc6 0x6640ce80b904c2)) (q (w 0xc6c35f833d0732 0x23641fe84250f6a 0x494099812b025e 0x151c48f8911031e) (w 0xc2fc84890bf6 0x63e07a82fd02ee 0x17145648c5b0561 0x21d421284fb07b6))) (q (q (w 0x1fec55687171426 0xc8407a85151002 0x29e42a941998006 0xc8446e82fd884a) (w 0xd2405086728693 0xc842fc8199025e 0x10920ccc0030a8e 0x28416a856f0bce)) (q (w 0xc2fc83e70ce6 0x63e0c781990642 0x10941ed8b4b01a5 0x4d428a8aad10ea) (w 0xac405086551256 0x63c48783210ce6 0x34e0bb80030bf2 0x3bc45e85d50665)))) (q (q (q (w 0x1af41b5418f81ba 0x30bc51d86e308c6 0x13ec02c85630876 0x1d0c5098d11163e) (w 0x4d428a88010ff6 0x66435c89108333 0xf9c2fd891f031e 0x34c00185f90912)) (q (w 0x270a069ca2902ee 0x28a431241998bf6 0x34e06982d58006 0x1f7a199c6b111b1) (w 0x376453d87a30b7e 0xcac09a86eb0dca 0x197c093436b8006 0xdac49c82b10b5e))) (q (q (w 0x165c0bb83330642 0x17ec069858d01b6 0xb8c6d243338006 0xaec04386eb0dd2) (w 0x6ec11e8093037a 0x1d442f984e30306 0x1fcc231865f0732 0xde435f833d0fee)) (q (w 0x1ed427c81fb0282 0x15fc2ea857305f6 0x16bc43e84250ac6 0x244446c878d07fa) (w 0x17e44908915123e 0x21e2cb858d0006 0xccc04383c90691 0xc2fc85bd0bf6)))))) (q (q (q (q (q (w 0x163406d859702ee 0xc8417e409381a6 0x21f206dc4890c62 0x63c3c685af0602) (w 0x4d451485f911b2 0xc2de85970b1a 0xc0c780868307 0xd241828420810f)) (q (w 0x24c0c180870642 0x17e406d85bd0bf6 0x34c2cb81770006 0x21e0d1816705aa) (w 0x24e2fd861b123d 0x24e4069c6610561 0xc2fd854701b7 0x63e06989508307))) (q (q (w 0x63a0ddc2530701 0x16f40dd85fb0306 0x36a0c1c0030bf2 0xc2fd818f06d6) (w 0x24c3f581bb0306 0x2b0400185f90b7a 0x17e43da85228127 0x6ec4a740db8006)) (q (w 0x6dc49b41838fa2 0x1f441ac80a91362 0x1fac00185f90306 0xe6c390809301b6) (w 0xf1c1e683bb0796 0x1fd40c6409382ee 0x278c4f0862d0e82 0xcac4ee87950f3a)))) (q (q (q (w 0x2a44a1895b01b7 0x17ec0f087eb0376 0x63600185f90b7a 0xd6405480db1285) (w 0xe6c1e383cd1582 0x24a43f58182831f 0x17e4390818d031e 0xf2c1cd81770006)) (q (w 0xf1c1e68ac10776 0x68c0b380870126 0x24e53187b4810f 0x3d41ac80a901b5) (w 0x1af432f8bd481b7 0xb0c6808b630cd6 0x174c24e85d10592 0x25944b386430b76))) (q (q (w 0x17e413486010bfe 0x5de2a1840e82cf 0x228400181671226 0x60e0438b2f12da) (w 0x259453182710fa1 0xc1b58546831b 0x1924272418f81ea 0x118c27a41a38dbe)) (q (w 0x6ee2b98ce8836f 0x6dc0dd81a30dc5 0x17ec4b3818f15de 0xc0b3892d0bf2) (w 0x60c0438b2f12da 0xc0b38913031a 0x6360438b2f12da 0x2ecc0c7c5c50695))))) (q (q (q (q (w 0x68e40087fb0e2e 0x49409780b911bd 0x19242b08bd483c3 0x1a2c15586db071e) (w 0x16344a48b590d0a 0x78428b851508b2 0x6dc0dd8a790346 0x36c4a28aef0d36)) (q (w 0x17ec4b3818301ea 0x59c489892d0bf2 0xe6c597896d0006 0x7b20f0c087031a) (w 0x138446f8ad9024a 0x6ec24581fb09ba 0xe3c64788c30ac6 0x220c35f83c1071a))) (q (q (w 0x1f4419182710cd2 0x25b400185f90c86 0x60c07a8b2f010e 0x244c49681e112ca) (w 0x2cbc4b6800302ce 0x21c4b8818d010e 0x1df448089d882cf 0x404409846b14d6)) (q (w 0x1fc57b83bd0222 0x2320c1c9131142 0x6dc338825704fe 0x29145268bd50cbe) (w 0x2f52046c0ef1186 0x1afc138854d11f2 0x5c381418d8d7a 0x30bc3e9812908ae)))) (q (q (q (w 0x1164266845f0dd6 0x33440d78b1f00b2 0x1ea427981351a22 0x1fb44f087f70e86) (w 0x129200bc4f91426 0x2f540d580cd017a 0x1a6c0db83731756 0x2514577833717e2)) (q (w 0x23436f8563002e 0x16f44ae84f30306 0x17ec4b3818d0372 0x59c2fc86011226) (w 0x21c597896d0006 0x198418682b0802f 0x59c00b8727011b 0x17ec4b386011226))) (q (q (w 0x21c597896d0006 0x19a200bc08712e2 0x298c15580bd8cc2 0x2f439341298c86) (w 0x259c2dd8d6d0252 0x2f632185f90bfe 0x174c342821b16c5 0x190c05e89130456)) (q (w 0xc2fc801712ca 0x59c597808712da 0x144c22c8d38802f 0x166417d87fb0ce6) (w 0xfa407d83a70f7e 0x23bc469859703e6 0x22cc257821715be 0x13cc5028a91127e))))))))) (q (q (q (q (q (q (q (q (w 0x118c3c74087802e 0x2f635e86d510da 0x21c094caa113a5 0x2f633e80bc810f) (w 0xbec22c8d390ce5 0xe9c0d187bf0a26 0x165c0f983e901f6 0x12bc56f88ef11a6)) (q (w 0x24fc4598217140a 0x21c00b84f30c16 0x4941a140878252 0x1b7c2ac85630b06) (w 0x192c32480bd055e 0x15fc2b98c56817b 0x255c05e86e30cd2 0x3d426788ef003a))) (q (q (w 0x5c0b28aa1127e 0x59e32f8bd8817b 0x21e04380bd0251 0x1a1435f8c43096d) (w 0x2a844da40bd8dbe 0x21e30680870253 0x10f42b18ded1bc1 0x13ec27c843b0882)) (q (w 0x1e744f087410fea 0x1b0c07a834b0f2a 0x5c4c3860d0bb6 0x1ec0614183842e) (w 0xc1c2a6888f0162 0x3ec0f987bf05f6 0x23bc46982a507d2 0x10242578adf10a6)))) (q (q (q (w 0x22cc49f839b0c1a 0x24fc10b818313a6 0x4a41cd80170c16 0x170a043c60d010e) (w 0x197c672412980ee 0x209c689826a8307 0x1fdc3f9832f0e2e 0x10f422084f90532)) (q (w 0x3d410b85b714aa 0x17f40d2418d8bfa 0x6ae3318668834b 0x7120d7cb2f13a5) (w 0xcbc3858bb51882 0xd2c1ee8ac9073a 0x18e40d2882b0e2e 0x1b0c0c685630dc6))) (q (q (w 0xed42db8a550882 0x16643bb82170ff6 0x1d2a0c6c5fd002e 0x4dc21f85670d6a) (w 0xe9c0f984d30a26 0x2b7c47788d30b2e 0x10f40c688b3095e 0x166452a87fb0882)) (q (w 0x85c00b8987138a 0x22ca0c6c5b70bfa 0x6ee07a80fb0996 0xabc65b418d831a) (w 0x36bc5f782ad04ee 0x85c09289cb1082 0x377c28a41c58bfa 0x1b0c26788ef038a))))) (q (q (q (q (w 0x10f42208017130e 0x6942fe85b714aa 0x22ca0e2c93f042e 0x13e42b181c514ba) (w 0x27843bc88270fea 0xd2c3ca879b0f3a 0x6bc0c6839b042e 0x24fc4da8087137e)) (q (w 0x2cbc49f81bb165e 0x245c25788ee831b 0x255c1ef832b0c5e 0x24fc4da89bf031a) (w 0x21c59789c5130e 0xb0c3394087802e 0x19fc6a58b62831b 0x2c2c30986430cfa))) (q (q (w 0x6342e941bb810e 0x190c36e8685093a 0xb0c2e9418d8c2a 0xe343dd41c5893a) (w 0x2d8c2c182c507ae 0x1a1434685bb191e 0x19a417581c50cfe 0x102430a86430fa2)) (q (w 0x21b20e2c087002e 0x323c2c485770356 0xf542eb849d0d0a 0x63630a8643031a) (w 0xe9c2578b0111dd 0x634469802701f6 0x21c00b81c512ae 0x2492043c1bb127e)))) (q (q (q (w 0xaaa043c087165e 0x63634286bf1886 0xe1a0ddc605195d 0x1741d941c58d7e) (w 0x714371405d8266 0x100a0e2c5d70dbe 0x160c0e241e184be 0x86e1088344838b)) (q (w 0x12f20f0c69b03c1 0x14b458b40338066 0x9fe19b89e884d7 0x6da01bc615006d) (w 0x17f455441b78c1a 0xa9634d8c428533 0x379a0c1c60d0305 0x10bc21f42ad885e))) (q (q (w 0x8162fe82048577 0xe5a16ac2170cf5 0x3bc24542e38a86 0xc0617582aa85fb) (w 0x1674182c5730b51 0xd0e33186708667 0xb56416877905a9 0x17a1a4c2bb0bc9)) (q (w 0x271400e89570812 0xa6c46983a703fa 0x5c04384cf11de 0x17e597893f1166) (w 0x1374531838f03d9 0x9c4436800509c2 0x15cc2bf81b30cd2 0x26d44ba86430fa2)))))) (q (q (q (q (q (w 0x23bc14d82af00be 0x17e453c8409099e 0x5c00e89570032 0x24fc4598087138a) (w 0x6659789d3165e 0x6200ec59d0579 0x6202fc08711da 0x24fc19584b114ba)) (q (w 0x2cbc02f8957002e 0x21c128801880bf 0x17c47789d30b2e 0x185450b4019965e) (w 0xa06361828080bf 0x153455c8b8f064d 0x169c436865f08c6 0x1c9c05e857f0ae6))) (q (q (w 0x2f619b869b03c2 0x1fb43a18c031811 0x199c5c741e18fee 0x15cc2d3886d051a) (w 0x19444784750afe 0x2c8c00e85b0851b 0x18e439381d88537 0x10ec01983ed18f6)) (q (w 0x11644478481063a 0x5d4289805900ca 0x1fdc3f6874313c2 0x6414088b309f2) (w 0x195c08b4033965e 0x2a4c15d84950ffa 0x78427d84410e1e 0xcc08bc56b0ace)))) (q (q (q (w 0x2f44df85b70bfa 0xd042048987138a 0x494492805d12ae 0xa044698d070256) (w 0x274c00b84cf11de 0xce59780191166 0x131437180831971 0xa342d7801d0c92)) (q (w 0x1fdc3a1875102ea 0x45c23c88b309f2 0x17e430689bf0b6e 0xd044c389c50066) (w 0x341c095892500ba 0x133c477828111a6 0x6445989d3002e 0x133c477829b165e))) (q (q (w 0x2cbc45989d3002e 0x1eb46c181208067 0x2e0452d8bf11756 0x22cc19b81250906) (w 0x1d0c1ae872680bb 0x14542b1880107ea 0x188c00c8b2f163e 0x17415788ee8107)) (q (w 0xdf453c8083025e 0x13cc36180330c46 0x2cbc45989570032 0x23bc14088d28067) (w 0x17645981f703fa 0x179421e826d0761 0x5d42db85fd1812 0x1d0c41689bf1806))))) (q (q (q (q (w 0x14443fb87ed017a 0x13e4092812b0266 0x5c204898715b2 0x24944ab80190682) (w 0x16bc2d8828d165e 0x13e43fb874302ea 0x16344598925161a 0xcc2cb88ef0b1e)) (q (w 0x644e9801700ba 0x37140024083965e 0x1c9c1b08253061a 0x33c1cc87ac800b) (w 0x2cac0908b8114b6 0x8c0028bf11756 0x20c3118a79055e 0xcc2cb88ef0502))) (q (q (w 0x274c00b84f300ba 0x645978957066e 0x11640378484800b 0x40408885131312) (w 0x4943f6886b13c2 0x640d08b1f09f2 0xae2011cb2f0a86 0x115c1f683b10956)) (q (w 0x1bc41d847f0876 0x8644c484590dfe 0x209c08081110a26 0x1fb43f9886b13c2) (w 0x13e409281370276 0x16f44c384f3163e 0x18344df85b70342 0x94449280230bf2)))) (q (q (q (w 0x150c25788ef0b2e 0x1b0c2de800502ca 0x2cbc4ab833713a6 0x1a146b640058032) (w 0x1c9c5318b630556 0x190c30a866905d6 0x2cbc00289b50fa2 0x8c45c040058032)) (q (w 0x8e19b8b63069e 0x22cc00c805d1b65 0xce5978005002e 0x6402e8b0d15b1) (w 0x1400b88b3026a 0xce59780330b1a 0x106c26b83031629 0x77c25a86f3047e))) (q (q (w 0x1d5c43a8d9f03ba 0x2ab42b587c30f52 0x145458f86771002 0x165c0f9813d06f6) (w 0x2b7c46984af11de 0xf944c389c5124a 0x5944e98017000a 0x23ba002cb2f0066)) (q (w 0x274c128818b0b2e 0xcc5978019000a 0x6630a8a66800b 0x98a019c337166d) (w 0x18340db854d05ca 0x30c26f84ac80bb 0x223c03d85b10b66 0x172041c2fb060e))))))) (q (q (q (q (q (q (w 0x240423f40bd90a6 0x2c17140cf8302 0x163c28a400b818e 0x1e9c18a8aad0576) (w 0x17f41b483670f46 0x19e456a4117848a 0x306a090c135049a 0x4ae2c183d3175e)) (q (w 0x21c095894703ad 0x1a9a09bc00501ba 0x22f209dc5451926 0x23320bac89b01de) (w 0x4d446788cb022e 0x38e07980ef01c6 0x6e41998c851aa5 0x45e30f86a30cfa))) (q (q (w 0x165c09e8d5f1b3d 0x6e408b809c8373 0x38c4568245140a 0x1a41f281750c16) (w 0x374095813b026e 0x18640438017000a 0x38e0f28942813b 0x21c00280dd0255)) (q (w 0x45c2a1801e822f 0x8e2095c09d000a 0xcdc1a98ac70066 0x1e041d4841a8067) (w 0x8fc40087050f86 0x6e419885150486 0xcc4ab837b027a 0x23bc2cb81f307d2)))) (q (q (q (w 0x271406e84af0106 0x7c0438925130e 0x234c07380f901de 0x274c00b8005022e) (w 0x772019c12b013a 0x278c3aa87bd06be 0x2972073c1f30f4e 0x9144df80bd095a)) (q (w 0x249404180e71b3e 0xfc409e83590b2e 0x3d44bd893e8107 0x27400288b3003e) (w 0x27425740bd8066 0x8a073c0bd02ca 0x19a447e82eb0e4e 0x18543e8888512ae))) (q (q (w 0x234c32185430106 0xcc00289d312f6 0x27407388ef017a 0xf4011c017010e) (w 0x22dc0f1895a8067 0x9c4129828e8107 0x21e5f883bf0e4e 0x276477856f13a5)) (q (w 0x22cc06e88fb0045 0x24fc019800501ea 0x3740ed40bd8066 0x2a073c0bd000a) (w 0x62c502807f010e 0x17e446980ef00ea 0x1c28784f301ba 0x39c00f8023138a))))) (q (q (q (q (w 0x1601980bd000a 0x1e49485ff1385 0x2f62005c6f905ad 0x8e33e86bd0306) (w 0x1400b800b0005 0x1b6c2b981668017 0x174422480230cd2 0xc2fc80070b76)) (q (w 0x1be40058643000a 0x22da005c005002e 0x250c07180f515be 0x1d0c20b816e8067) (w 0x158203ac8010346 0x112c5ec8573033a 0x17d424082ab0d16 0x145c2c6845916b2))) (q (q (w 0x206403c80750a2a 0x4940aa8159116e 0x2e4476818d036e 0x29e400b869b04b6) (w 0x1400185f90016 0x9442a388b680eb 0x103420b89e6810f 0xd6c45b813501b6)) (q (w 0x1d44ad80870b1a 0xc0058269002e 0x374445b4075800a 0x63c27d408784a2) (w 0x2dc5258a13074e 0x4bc0e881f70e7a 0x118c22584d4816f 0x74c06382e30b52)))) (q (q (q (w 0x164405b88b70a86 0x23cc043858d0b2a 0x263c4a1803300ea 0x1b0c28789b9139a) (w 0x5c005800309e6 0x6644dc4075800a 0x140018075010f 0x1d600280170df2)) (q (w 0x2de3218583100d 0x15cc2bf854f1065 0x6ec2e880b712ea 0x102400185f90b76) (w 0x190c0058005002e 0x56440c40b780ea 0xe3c26e8aff03da 0xabc33284e114c6))) (q (q (w 0x29e4334830d04e2 0x2f632181b30fa2 0x22dc2b1812f15b1 0x7140e981f912ea) (w 0xc8c1868a6f1126 0x102447987d10cd2 0x2dc05e8643002e 0xc2fc800b00ea)) (q (w 0x22da019c033000a 0x7140e988d7004e 0x1f44334830d14de 0x5c019864312b6) (w 0x17e40058075016e 0x5c37c80050006 0x1400b829d000a 0xce1ac8088804f)))))) (q (q (q (q (q (w 0x1d645585fb1159 0x804683863315b1 0x22dc09281391126 0x2c00b80fd04b6) (w 0xd640438083004e 0xcc0028003004e 0x14001808701fa 0xaaa019c0270016)) (q (w 0xca041c72717a2 0xce00280170df2 0x160c56c81fd11ad 0x23404140898ac6) (w 0x256c09a8a790112 0x1400185f9002e 0x22dc01980270016 0xce00280170df2))) (q (q (w 0xf4c3428a4d0045 0xcc37c806914da 0x21c0028017004e 0x5c37c80050006) (w 0x160058177000a 0x44009800d0871 0x15fc3428b630612 0x8ac26483850ae6)) (q (w 0x160058027000a 0x19c2005c60b1339 0xd428640178cc2 0x9e22a8ae90047) (w 0xce2b9857f1019 0x2262dd86071515 0xa2c6e282cd0475 0x2de17382aa811b)))) (q (q (q (w 0x2f62bd8583118d 0x2034073c59d0b5d 0xe7c1d5878481f3 0x45e196834681fb) (w 0x19c2095c3bb0f69 0x14dc1ff4137864a 0x4ee24b838a8273 0x5561f7823f1549)) (q (w 0x1c2a09fc13f17ad 0x20320acc0e501ee 0x56407e4175832a 0x1f9c0ba81ca81fb) (w 0x3f405e88c70582 0x2f61cd899901ba 0xb6a0acc32b1335 0x5d621086730c96))) (q (q (w 0x36020c5c0f70439 0x63619585ff048a 0x63e09789ef19c1 0x1e9a046c23d0119) (w 0x65609e8dd9050a 0xd3a0cccdbf0d41 0xa8420341a38446 0x4d444b41b3853e)) (q (w 0xfc40ca41c5827a 0x2fa40308704832b 0x55415983eb0f02 0x2a9413c8d7d027e) (w 0xa9c2fe862f040a 0x2a419582450e0e 0x3452030c21706b2 0x20d45e041d18b0e))))) (q (q (q (q (w 0x75e215834a83a7 0x7662cb813d19f1 0x76e1908cdd0e41 0x4820eec177116d) (w 0x33408f4121848a 0x786332866e83bf 0x28b41a2813f0179 0x25cc10b81550656)) (q (w 0x1d3449940bd800a 0x78e3e2894a82ab 0x24640ec80bd11c9 0x217c38b87a9000a) (w 0x1be44d040bd8d42 0x265a0f9c96103db 0x34a404141f78c16 0x20e32f86610066))) (q (q (w 0x7e632186170a95 0x102448c899900c1 0x1a92030c50b000a 0x2f44d042018952) (w 0x1448c89950c02 0x142c00281550a16 0x265c0308932817b 0x2674005861f0402)) (q (w 0x144d08995017a 0x142c00281e30a16 0xf9c09587d08017 0x142c0f9800b00c3) (w 0x2cbc4ce400b800a 0x2e002850b0016 0x2f60f686191339 0x2154416808d1501)))) (q (q (q (w 0x188c19083410d42 0x252a046c9950bf6 0x2ec0ba88e503b2 0x17ec0468933078e) (w 0x19543118673132a 0x1be44b083210562 0x14285800b1342 0x65441f88c6811b)) (q (w 0x2844a580f911ca 0x198449980330e42 0x2344cb80830a9a 0xac447c8177114e) (w 0x258419086230ce6 0x1428589a10df2 0xf44ce40338016 0x2c28580050066))) (q (q (w 0x7e405e89608067 0x14285800b0066 0xa7c1898c828017 0xf6306854c8067) (w 0x20e06082cf1905 0x1dca019c0a30065 0x13423e408d8fb2 0x1ce445b40a1890e)) (q (w 0x3e60818220817b 0x5ca095cb4f02fe 0x2b8a0aac12f03de 0x1a6c491417587ee) (w 0x4c21a419584b6 0x78e08e875283b3 0x7b627385290a3d 0x19b20f9c65f173d)))))))) (q (q (q (q (q (q (w 0x7e614f84970cca 0x26da100c23f138d 0x1b4a10cc99f1216 0x3ec2b683470f32) (w 0xedc3da421d875e 0x8863ff86b10e26 0x90e07d8ceb1739 0x147a126c2ed16a1)) (q (w 0x9462cf852d08c2 0x31e42778c73086d 0x1a74296846104a2 0x14b45a2426d8b3e) (w 0xa06032863484e3 0x19c21987dd0da1 0x14b40088013001a 0xa362968b22850b))) (q (q (w 0x246c4d486011345 0xa6e34e8d64851f 0xa764d380051019 0xc12153c4331161) (w 0xfc455242af8b36 0x91447180250c5e 0x5042d0874d185a 0x5dc1ad8335050a)) (q (w 0xb643ee843317b2 0x9c400680130022 0x1f1429882af1646 0xae62d08cca804b) (w 0x944108a6511c6 0x57a15dc7c5103a 0x286c28f82bd8b42 0x502160c52d0d32)))) (q (q (q (w 0x238c1f882a90352 0x9441082af0b42 0x211c66587c5103a 0xb0440f852d0576) (w 0x11f215dc0250f8a 0x278c42a86a10bf2 0x149215dc52d0576 0x21b434a851f057a)) (q (w 0x10cc40c849f0576 0xabc3ee80250f8a 0x185422b42bb8a5a 0xaf66ce847f090a) (w 0x44664859f0af6 0x14b415787dd0576 0x442cf82bc8577 0x1f7415d84e7086e))) (q (q (w 0x2efa15dc52d055e 0xa3415d42bd8cfa 0x25fa146c013001a 0xeb410d42bb875e) (w 0x8cc5b98ae88437 0xb6608d8a408583 0x258a171c6f91031 0xcf43da42e78006)) (q (w 0xbee3dd842705db 0xef2181c4971b59 0x2c49a43058c56 0x6941598276860f) (w 0x209442f877b0426 0x1be4409421390ae 0xc262ff86a08567 0xcac3ca82d50f35))))) (q (q (q (q (w 0xc4e2b885ac85ab 0x15f416c43158b36 0x108c37e842885b3 0xc8e29e8504863b) (w 0x152193c59f00a9 0x2c4e8432d8b36 0xa2612c82888667 0x90a1a2c1130a11)) (q (w 0x11b40f94243875e 0xd1e0b3866c83e7 0x274a1a7c059090d 0x2b9a1aec9a10a6a) (w 0xe4011435f848a 0x30142268d088047 0x5fc07c817a86c3 0xb40c040f98292))) (q (q (w 0x2dba07cc0f90226 0xda614f82a10592 0xdae5de833d0555 0x3b4516812d0545) (w 0x1a6423686928547 0x15e42b8800c86ef 0x194c04b40238046 0xdf62bc85b286f3)) (q (w 0x2d141be831517b1 0x25c21c2c9a10703 0x14a41c2438794c2 0x4ac0bd43859342) (w 0xe2e2dd89308257 0xd2a06ac0d51031 0x235a1cbc0ed075e 0xb4485439d9b0e)))) (q (q (q (w 0xb6c53a8237046a 0x2da404042378592 0x242c34d85bb005a 0x17e40038c5105ae) (w 0x215c13d86a1179a 0xe5c3ce8a4b0e82 0x59400589d5041e 0x5a44a1839d06b2)) (q (w 0x268435c89ad046e 0x235a0b4c38506ba 0xd4406e811b0526 0x217c3d483630652) (w 0x21a11bc1350d42 0x154c47982371a6a 0x28dc40c8a3907b6 0x256c1c289ad06ba))) (q (q (w 0x88c11589a102d2 0x305464c42378452 0x1c3c1b184950cee 0x1ea44128869007e) (w 0x16542c880eb01be 0x304442f88570d2e 0x17dc3508cf90526 0x154c17a88f303de)) (q (w 0x27544c789cd07b6 0x109c1cd89b9026a 0x18ac18583c511ae 0x256c1158223046e) (w 0xe144d6800b02d2 0x31da01fc20f06ba 0x14dc01140eb89d6 0x25a011c3210a9a)))))) (q (q (w 0xc84011823b059a 0x23ca011c5f9010e 0x361c46b87130546 0x8c113820f0642) (w 0x75428c40239286 0x356c4e780451822 0xeb41d087b70262 0x2a6c16e80e101e2)) (q (w 0x27846ec8365145a 0x217c42a87a90e2e 0x250c19580230d42 0x263c4e68269007e) (w 0x268400589d5041e 0xe144d681350812 0x8e1ae816912b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,16979255381),(3,1035920281728655465),(5,2072663),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,106115154387101),(11,127558852411567),(12,16980492517),(13,1135026966690889852),(14,1117015316825890936),(15,9150287705672744869909),(17,7121204411507078234137),(18,139102650900633),(19,70126147164368727669645445),(20,609136625549358419929361334407),(23,1117014217448464504),(24,1135013221251383324),(25,918830541922599057),(27,15369609380),(30,15503843504),(32,4612235516961259692061),(33,106115624304826),(41,118758464233607),(42,9076798002144061571207),(43,9076770979996205637767),(46,1040445325591249030),(47,139103590695108),(48,16980418753),(51,1035947774888738918),(52,702645113209921557),(57,106115154387103),(58,8486529178192438960152),(65,7527122859170563498126),(66,38365811920806453636391324482660539411576364630033),(67,1035953267077488745),(68,127008962683044),(69,106115020169373),(70,2679079),(73,1139536612759666865),(74,389300641935207681905832873525591345864708),(76,100063947726902),(77,972890232742543493),(78,9150296695277598728245),(80,127557845942407),(82,74357498236005666696560806),(83,837764099362381959),(84,1491011),(85,14429708423),(86,7600914342913118437519),(89,972886384317898888),(90,1107986125795016852),(91,105015844151468),(92,70126220757663846895968406),(93,106115020169375),(94,671105619348324376),(99,13154721945),(100,118760410521753),(101,129757876101316),(103,8412710711889749024904),(105,127005405601961),(106,806227355420885118),(108,1044962121640239237),(109,26297272793356932942725145),(113,810733703290069013),(115,14765744287),(116,7121258456901495808087),(117,972894630655205523),(124,65289853333364433109590142),(126,262463237855265752723526688774),(127,27808429928247136207667217),(133,972894627769155717),(139,1387141674538803220),(140,8449599696438547423365),(144,31435871731111196889522201),(145,1044962121640173764),(147,1139532215585505332),(148,1116976830026424440),(149,7969952799482157645950),(155,130857454542993),(156,125908847075476),(157,122609909473438),(159,11437373169107428777991),(160,981897982156013608),(164,716156463525953662),(166,11363757329598631878676),(170,10330568511489306730504),(172,11363649245956488470569),(173,125908511039623),(176,963857191877664901),(179,1076487319165960318),(180,7121267461901861421081),(186,9224241334949502181530),(187,1384601),(188,999895335752163482),(190,138551351042169),(193,135255434215631),(197,11363649242107862032389),(198,4464575966839457521686),(199,3468379728164115685401),(202,1040435979809628329),(204,36574064795469738422878230),(208,1253469),(209,846776247694762153),(210,13134568225872583925796),(211,8117436686676624883860),(212,139101174407337),(213,129757943029935),(214,9076843046387410395302),(215,1032312),(216,1044961022799544357),(217,105015575683230),(218,3802449937406207079908944308626064934206324742),(219,15503843494),(220,572004985123160095),(221,129757876101284),(223,54408155911284314405404804),(225,8560316189677756973254),(226,711652309847171095),(227,4464580488032411901977),(228,12282175623),(232,1139548158973976733),(233,11474370266437979136041),(235,1607818055877165076),(236,8043708269824144621700),(237,76473265998777012165517481),(238,11342430232),(239,6641530511650326749316),(240,1062975969722499246),(241,1031441424804364421),(242,702630816807034901),(246,1108007568553976006),(249,9076843046387612049615),(251,136903425572948),(252,1044961571145883813),(255,13134550211474074664996),(256,2150098843603716459575852614696964),(257,1112516666678870180),(258,3984960646211910934569),(259,1130524467044843668),(260,20737630312),(261,16980287641),(262,1802453),(265,113945095885372421279391782),(266,16711983257),(268,1134981881210372180),(269,11363757328498919055401),(270,37783433354946639397535773),(271,10773348923201055662084),(272,12953493663),(274,8560081978854747472005),(288,810733705034899477),(289,562996686222671901),(291,108203325431501441642864647),(293,26297272829391227653955609),(294,12953444519),(295,10847144917140509089798),(296,135254360342735),(309,15503941847),(310,127557778923703),(312,1761487),(317,10330568523584068886553),(318,36573843105737397166587924),(319,959367338091946117),(320,10330361345906179227665),(322,981902930092851302),(323,11437445230550093045801),(324,6752301057431852613767),(326,9335034404227125969089),(327,9150611998933997396054),(329,36573843357940076079423508),(330,1031427681043259561),(331,76167972019532010070442038),(332,13134545706772720951337),(333,7969961829224420925593),(334,9335034403677772824780),(338,1044962122311065775),(339,9335020892324705124484),(340,93695551328666361425813529),(341,12483674284),(342,32040297760945562395926534),(343,139102919524567),(344,15973351593),(345,7084207323526202384505),(347,106115489955999),(348,1761439),(349,11363757329598631878681),(350,1130522268155822230),(352,8560320691626036068485),(362,11400551763843150684201),(363,1026913082473914473),(364,118211795656861),(365,106115691372716),(367,8523265057398753271955),(369,657599221734514753),(371,7896071221203576725568),(372,1040435979809603753),(374,106115154469041),(376,131404995559591),(380,106115020087441),(381,74357424277872794607665320),(382,4685864854621132136473),(383,1135006070667681844),(384,131404123218092),(385,8707908164362054271150),(386,869294245563146388),(387,139102583685172),(388,206716307038249),(393,122060489294037),(394,120411020517589),(395,8486475169086804861097),(396,106115355779217),(398,106115490070693),(401,1121517267790217412),(403,9076770979996205965447),(406,9076784491345179459719),(409,136347764326487),(410,125907370541209),(417,127557241798831),(418,7969952822025031721093),(419,70126220915307426509791358),(420,487301963811353673864738312059618219671556),(422,9298028308494352875550),(423,127557845942281),(429,1818777),(430,8456699988),(431,11437445226701668032534),(432,574473397201542190603923783812),(436,7121262964352702783646),(437,9076667379610174193814),(438,104465886920854),(442,1107989974220185750),(443,1040450275608510671),(444,9298185946026653089961),(445,572004985123258399),(446,14497259725),(447,6308091860250353609142682482032660),(448,118761685950590),(449,98967322140813),(450,14429438036),(451,138551351033977),(452,9297983259302731743356),(453,8560329707622524969126),(459,11363757328497979400217),(465,9297920205609078169724),(466,9076622340864584360083),(476,106115557081245),(484,12953551031),(487,1116998269227999352),(492,1135011022027219100),(496,106114684592287),(497,121509860581523),(512,136347831435329),(514,1121531562515169449),(520,3991983132392807325053001755931206494487461892),(521,127558718193837),(522,136352327770232),(524,1135043454063018049),(537,108311694327940),(538,109411205955716),(539,116008275722372),(540,124804368744580),(545,3099395315889445421062),(555,1026937276964839556),(559,1468229558850871302),(567,8191327264457945718919),(568,1035945575865442438),(581,4685864824934183936020),(582,1117011468669395064),(583,9150589482034768617592),(584,27808429937256534687006740),(585,37782067949077225378332692),(588,112709740839044),(591,113809252466820),(593,972894627769270419),(594,120406322233476),(595,896324638145159302),(598,1139547059999326328),(616,609136019684333936175377432744),(632,9224480046622621188243),(639,16711868569),(645,2072789),(656,999917878962077846),(659,14430101654),(661,125908511531215),(668,16711852215),(680,14497145029),(681,106115691282591),(684,1040435979809554582),(686,127008022667411),(687,206716307021865),(695,572004985123282975),(706,139102651064525),(730,105561505865792),(739,1044961022799421573),(740,106114684543133),(756,129757875667111),(758,950343643813716100),(761,1071984270166769830),(773,2040039),(787,93696436993080272397582358),(789,106115557138606),(791,11474338740137988890665),(795,38085258972469627871150124),(800,1135037963552194764),(809,1135037413527748780),(814,1648386740299874350),(818,131407076245678),(852,136905708314840),(853,2150190453584401461496005454520324),(856,12953551007),(860,12953510069),(861,82473305227288),(866,990910679572709523),(872,127008090144964),(896,11437553313091718209561),(905,106114684649631),(906,3514653),(907,3547445),(908,9076816018191838306482),(912,139101174472878),(915,139100905971886),(918,106115624247441),(927,15532302638996890222600),(928,3514649),(929,3547417),(932,92367366332456),(938,3514655),(940,106115490046097),(945,3219749),(950,3186983),(957,3547433),(976,2924855),(980,3547447),(984,9297848144166145523836),(986,12953534641),(987,311992928795602618697247981598),(994,16980123831),(999,12953510045),(1000,16980418736),(1006,981902929958592644),(1013,106115355779241),(1015,9224412492627606724791),(1018,3514709),(1026,1134990677504892952),(1028,1026900988382969956),(1033,864771401797632064),(1035,1134987379439861884),(1036,80273342496894),(1037,963850593599782998),(1038,819735405523927094),(1039,1035908187637710950),(1042,3416421),(1043,3481957),(1046,3383655),(1047,3449191),(1048,3481959),(1055,106114684666013),(1058,1652857348336697348),(1060,1040433780048076967),(1062,227057339220018),(1063,107598382910851808959569961),(1065,15503401095),(1073,51177427936563469212387987540404125700),(1075,125908578640008),(1078,1117012568181407864),(1090,15369183365),(1106,887309742174822532),(1117,972870438513442949),(1149,11342651540),(1151,1802455),(1156,125908376821907),(1157,15369674888),(1199,4501446939737518915604),(1216,1031423831812767891),(1220,1116972980930379896),(1222,118760544739464),(1229,11363649245956354228265),(1235,981902380337037398),(1246,139101174407344),(1262,11363577188362450542617),(1264,3383639),(1265,3383607),(1266,38385424085766964454301704),(1269,10330568524683647590420),(1270,154487222747158),(1272,1396149973036736534),(1273,11437373172956055117855),(1274,6936791010669057171596),(1276,972894631594459269),(1277,972894631594729605),(1278,11363464594523139842073),(1281,13208364209916567396422),(1282,14563606552),(1283,8117540287063797440665),(1285,1031443076219043987),(1288,2548021),(1289,3416405),(1292,968378385771675798),(1293,1040450275608510614),(1295,118761551708365),(1296,118757524660360),(1300,12953551017),(1301,103366375415972),(1302,1387138925356941332),(1304,2040023),(1306,103366241001619),(1307,117110606307475),(1308,106115624304809),(1310,990910679572783237),(1313,138546787590209),(1317,3416373),(1319,1535760461839237140),(1322,31435797993682745161973780),(1326,1802393),(1328,16912425025),(1329,139103590383803),(1332,7010478902823754031246),(1333,127005405552775),(1335,131407076188334),(1336,130857454641349),(1338,12953567401),(1339,127558718169257),(1341,2287643992258964013076),(1342,689133764974985270),(1343,106114214838408),(1346,118757524684945),(1347,106115489980583),(1351,1044953875101622408),(1354,1031427681043259565),(1357,1387141674270367780),(1366,3514711),(1368,89464348029142593159110694),(1369,11363577185613537116185),(1378,1139538264443338916),(1379,99517749108884),(1380,11363577184513824161817),(1384,2793753),(1388,3394583733124747935764),(1389,27808429941757935089778696),(1391,16979828889),(1394,11437373174605322436639),(1395,1396146124611698710),(1401,1108007568553975958),(1403,127005338443912),(1404,26296424243129542303277076),(1406,118211795779732),(1412,1531292598487195673),(1415,139100369068205),(1420,972895730301067411),(1421,9150553435095270719608),(1423,3468402264857574031380),(1424,869298644079460476),(1425,16980312269),(1426,139104060186781),(1427,1026924081684324520),(1430,314470321470415540720478142508),(1431,249),(1433,139105000063037),(1435,972877037260972165),(1439,703177750965524787600768081940),(1441,14497276063),(1442,14497276111),(1443,120411020517533),(1446,1135024764445753439),(1447,118757524684933),(1454,75564874335441879278280861),(1455,869289845570257032),(1456,103366240837765),(1459,1135023662853726292),(1462,972894630118334617),(1464,124807187701924),(1467,15973785776),(1468,1067447680156934276),(1469,986407080079966358),(1470,1108016912255041711),(1474,1040435979809603759),(1475,1040435979809628310),(1478,544994935452770340),(1480,959375034069352613),(1481,972894629648466067),(1484,10330568516986596392967),(1486,1531292598487392285),(1488,7969952822021810364549),(1492,16712007863),(1493,103366241173637),(1496,74357498236005667501957255),(1500,96766755176457),(1501,11437260579116744433689),(1504,13208364209366676987945),(1506,14765711567),(1513,120960776265887),(1516,119860593524862),(1517,869298094457880735),(1518,8117526758670581694612),(1519,3137817),(1524,32038895664264827462058000),(1526,972894631594926228),(1528,103366375415956),(1531,9298127387684947132540),(1533,1396146124343336982),(1534,11437229051170506792998),(1538,1031443076219551892),(1541,869298644079050780),(1543,18858582120),(1544,4464580457792821968904),(1560,968378385771700374),(1561,76170185763930494244798588),(1562,105561573007481),(1565,106114751381520),(1571,972895731106373767),(1575,959372835784401053),(1576,106115624304785),(1577,13208332683068297371689),(1580,127008090284168),(1583,125908578640070),(1588,15827450544176243048456),(1589,76169447826614099730939934),(1590,959376134184804486),(1591,1044953874564186245),(1592,609136625549358428175966994566),(1593,127557845958789),(1595,7969952822025031950483),(1599,4464575992129231691817),(1601,7527064310176384426126),(1602,14497210527),(1603,1035950524204638342),(1605,118759403757701),(1606,89464348038143194538647559),(1607,139105000005852),(1608,139103590645979),(1613,127558718431408),(1615,16711983320),(1616,1540282755446136863),(1617,118757524668551),(1619,8412530547011919970436),(1620,990912328840544404),(1621,1044961022799421613),(1622,227055460081686),(1630,125908847075538),(1632,1878068121399910453),(1635,188031454339094),(1640,1540278906014588953),(1642,3088695),(1643,9224480049372071608498),(1644,1387141674270367764),(1645,15385156583352495956021),(1647,990910679573217413),(1656,972894631259308180),(1659,20871848040),(1660,544992735825420310),(1662,14899970263),(1663,16712007895),(1665,9076798003793396162710),(1668,70126147096801536703266948),(1671,1067452079008948356),(1672,10330568524683177787400),(1676,118757524684935),(1679,16711983287),(1680,7932955736241568268438),(1683,959366238378950809),(1685,11342651542),(1687,1031424932129874068),(1691,972894630789128325),(1692,8744801651410700239046),(1695,14899970261),(1698,8818588628805050089668),(1706,1860038328989442073),(1707,117108257226888),(1708,117109331009684),(1712,4464580457792821968916),(1716,1031430430090764457),(1721,10330307299411780313096),(1723,869295345141883030),(1726,1396163716931960851),(1727,574474002033395896488501248134),(1730,8560104498502420471974),(1731,1745053),(1732,1107989974488637606),(1735,972895729159970963),(1736,4464566981082961223702),(1737,36573732709031619284246553),(1738,981897982155661433),(1739,86869808193566),(1742,999917878961578119),(1748,125908377297060),(1749,8412679160296561352741),(1761,11363649242107862130708),(1763,711654505246302225),(1764,14765711513),(1766,130305081458861),(1767,3468379716619243560980),(1770,120960574496901),(1771,990910679573119109),(1772,11437373172956055117849),(1773,1540300897387798553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38407883a10401 0xd945168a9b0436 0xfe19587a90e2e 0x242c065802d1a1d) (w 0x217c35082d7089a 0x250c0c689c3007e 0x2754107898f139a 0xfe49481350016)) (q (w 0x2f6463685711951 0x1b44322846308d6 0x16ec29b844d0ba2 0x1a842fc800705ae) (w 0x2f642ce85b0812f 0x1b440aa846311e6 0x361c29b88d7069e 0x11ac035848081c3))) (q (q (w 0x38632280e081e3 0xb5c2dd844d0ba2 0x217c3a185f9000e 0x31da098c03f012e) (w 0x11340c6c4eb0a6e 0x18c422865c8447 0x9dc13c819917f6 0x484122845b1afa)) (q (w 0x3840654121826a 0x206401d81211386 0x8cc30a844d0446 0x3864d6820f131e) (w 0x88e23585370da1 0x145428b84cd0559 0xd1c31d8549046f 0x88c21d84470b9e)))) (q (q (q (w 0x2734004803b0472 0x18342ed89b9041e 0x152409f82368077 0x173c1a386790c76) (w 0x10ec5c884470b9a 0x88e30685db041e 0x636117818d1031 0x8e40168537090d)) (q (w 0x183401d8223031a 0x4d400589d5139a 0x4c407089b9104a 0x1dec42b885513c2) (w 0x25c42f87a90e86 0xee49489ad007e 0xec4e182470241 0x83c4c780e11372))) (q (q (w 0x1dec3a187a91252 0x25c42a882d10be 0x8c4d68131007e 0xe144d0816912b6) (w 0x13ac284402386ba 0x1c22680ca8077 0xfe49482d704d2 0x26b40058023070d)) (q (w 0x2f2011c35d070a 0x8c10780dd0696 0x242c0378818812f 0x2982070c909110a) (w 0xd741c289ad0016 0x4c601a88ba8243 0x6fa095ca7d0255 0x14ec09882270642))))) (q (q (q (q (w 0x636161836882d3 0x14c08a81690475 0x3564081881900da 0x4c40958359031a) (w 0x25c44d0853b01f2 0x14e01188b70242 0x8e2036cb270f69 0xb2401688191212)) (q (w 0x2f45b68d571946 0x268429d80531286 0x101a07cc023116e 0x107c0a48a7d06b2) (w 0xa8416182c902f6 0xd0429d8235053e 0x4ac0168d568257 0xfc10480968257))) (q (q (w 0x8d446b82cd075e 0xd040958035021e 0x4844b8805301f2 0x2c4ea8023116e) (w 0x26841ae8385135a 0x33640e4895a8047 0x1a8201ac85f0e2e 0xd401fc0e105ae)) (q (w 0x43c40c88d7075e 0x59406e80bd0206 0xd64d0800b13aa 0x14e0b28a7d0d75) (w 0xcac4cd80e11371 0x1c5c49489a100a6 0x235c1d7803f10be 0x268400589d51b0e)))) (q (q (q (w 0x328c06a403f806a 0xfc4a18d2702f6 0x268429d8023006a 0x8c1c089ac8047) (w 0x340a011c9a10a76 0x1bec4e940358b36 0x14e190828a807f 0xd1204bc4670da1)) (q (w 0x42428340bd889e 0x19dc02040d589d6 0x193433940e18486 0x191430b867281f3) (w 0x1f74230800c821f 0x4ae2298cf08243 0x1492058c2f70161 0x2408f41318242))) (q (q (w 0x2d1409385b28293 0x5a60e982a8824f 0x63629786950d51 0x24fc287830705fd) (w 0xc4433241bf965e 0xee421241d38cd2 0x88e17684208413 0xee20e9c1d30ce5)) (q (w 0xc441dc422f802e 0x24a11bc5c90d62 0x7ca049c3110e42 0x191406541f38d32) (w 0x2c627080b08477 0x20a065c6470195 0x17b2041c30f0146 0x14b4093424780ee)))))) (q (q (q (q (q (w 0x18140f94127860e 0xa8e192866e83e7 0x2e82093c12705fd 0xc9406242ad8226) (w 0x52600781488593 0xb7628284a70ac1 0x2de1c682c5016d 0x2322162c3190185)) (q (w 0xbb649a88a901da 0x2f4c17ac59d0035 0x1a6c2358bb085ef 0xcdc1c68350860f) (w 0xc2c06b8b868617 0x3345c340d181a2 0x1a441c8839517e2 0xcdc2dd869b01a2))) (q (q (w 0x97c65582aa81a3 0xe9206bc0d10b76 0x97e34d80d7066e 0x8c42e982d106a9) (w 0x34406b825f014a 0x29619b85bb0d36 0x3464e8817d13a9 0x174206bc5bb060d)) (q (w 0x171c06b86430866 0x268206bc0a50b76 0x1bd440c425f8dea 0x1a6c13080288617) (w 0x2622014c3370b76 0x206440b8ba90dea 0x171c06b80a50052 0xd52014c6050b76)))) (q (q (q (w 0x2a52052c23107a2 0x22a206bc2db0c56 0x26a2118c8a7000a 0x1312130c99d000a) (w 0x44c24f43198706 0x113406541138206 0x117c046824e8197 0xd160768d72811b)) (q (w 0x93e1b1824f06c9 0xd1e2b8857910d9 0x1a6c02882ef04c5 0x1462f785f309c6) (w 0x3212177c19303d1 0xf0c0d1434f8a86 0x47608e82c08347 0xcb2160c537143d))) (q (q (w 0x185464d432d89da 0x25e296809686bb 0xd3206bc3fb01ad 0x114046434d8f8a) (w 0x23625d8302808b 0x26da109c5fd0425 0x3612181c9c10bf6 0x6541fb82db0fd6)) (q (w 0x1334022419584b6 0x22d407a8940808b 0x1454139804486d3 0x1cf43fd8d1119a2) (w 0x13e2022c1350006 0x292c50989dd0d9e 0xdfc1b28363008a 0x11609a80f50656))))) (q (q (q (q (w 0x8ac6b4884900a5 0xe1a139c5bb1956 0x9cc002838182fa 0x2012139c0030bf2) (w 0xe0e0ee800502ee 0x22d41c2c6f5116d 0x2754022895a871b 0x2a40028943139a)) (q (w 0xbfe00282fe808b 0x29ec3ca86eb1aa9 0xe4607a81351566 0xe441cac6f512b1) (w 0xba21cec00505fe 0xcf40be82e985b6 0x141ce82a50556 0xe9600185bb0bf2))) (q (q (w 0x25c4155833d05d1 0x2754022803f054a 0x1a7c1078227074a 0x16f400185f9000a) (w 0xe0c13985bb0bb6 0xfc0298970844f 0x114002825b13aa 0x16f400185f90d3e)) (q (w 0x89c1c182730bb6 0xe9e0028394874b 0x2724000837f049d 0xcac15a86f5043e) (w 0x3d4002813501b6 0x2a417f839d072a 0x1db441c8763000a 0x16f41348603106e)))) (q (q (q (w 0xe0c13985db0006 0x14c0be4001874a 0x89c1d2800104b6 0x600185f9000a) (w 0xc64a080fb0061 0x87e3228319006d 0x191c15582db1b11 0x284c27d843b0ba2)) (q (w 0x89e00280310bf2 0x2d3405c831b0825 0x1fec28b8513024a 0x11640be86f5044e) (w 0xa4002850f0716 0x1a6c00185f9054a 0xe3c0f440b98b76 0x14542c68b4d056e))) (q (q (w 0x143c3fd8559024a 0x202113c2db000a 0xcd424085d9005a 0x89c50984fb0876) (w 0xc6c19287b5015e 0x19a42f4803105e2 0x17e418382a502fa 0x16ec34d81830006)) (q (w 0x1401480010172 0x2e6002817c8103 0x5d2113c0e711e1 0x5d636083b9032e) (w 0xe641cd81b10695 0x10ec52586c10bf2 0x22d20cbca1309f6 0x23c440b82fd110a))))))) (q (q (q (q (q (q (w 0x23540cb819d033e 0x2e401882db02ea 0x6c0148941060e 0x1a6c0c180050c8a) (w 0x20432382ab067a 0xc2fc85bb054a 0x221416f84a48063 0x89c2ab87ee8173)) (q (w 0x235405c88b504f6 0xc439e817d02ea 0x191c00d82ab0d82 0x144a080810c8a) (w 0x17e418382a50052 0x16ec34d81830006 0xbdc2d540318dea 0x13dc0d083688103))) (q (q (w 0x9bc6be419789f6 0x4fc38b8a2d036a 0x4fe19587f70f52 0xda41a782f506b5) (w 0x10ec2248197027e 0x23c44e485bd0006 0x65e00289410ade 0x32142d983e3102d)) (q (w 0x150c442885311aa 0xc09f836901f6 0x249c05485db0b7a 0x15bc47889c90002) (w 0x144a0803112b2 0x87c040413f8dea 0x235440b846307c6 0x150c4428853066a)))) (q (q (q (w 0x23c44a0836901f6 0xdfc1378364833b 0xcac00181350722 0x22d42a18080833f) (w 0x13e42b1821f033e 0x23c40cb813f033a 0x27244ac89410ade 0x16f400286f5124e)) (q (w 0xc405480010bb6 0x150c0a1817a8103 0x15542d2413f8202 0x8f40db835b14ba) (w 0x205c09f88f10372 0x4fe002850f10a6 0x50e32a832516ed 0x21d414086f31122))) (q (q (w 0x19dc6aa8aad0e76 0xdec1f8896f0a2a 0x4d400286f90b2e 0x18ac1e28032832f) (w 0xce1928c5106ba 0x197c2d1846300a1 0x67e224823a833b 0x205c131819b02f1)) (q (w 0x16742f984810096 0xcc18880ae82f3 0x66c2a981e916ee 0x5e4235843501a2) (w 0x67c00d859d0d3e 0x22d40cb88f1033a 0x16ec65585c7027e 0x256404080030bf2))))) (q (q (q (q (w 0x1400089270062 0x10d42f584f08067 0x2b4468840af88d6 0x15d446a80ef09f2) (w 0x89c068c0050ac6 0x1b04057848100b2 0xcc33082ab0672 0x23c40ce819f0036)) (q (w 0x171c09f88b5032e 0xc2fc85bb1956 0x249c01889590102 0x16a2019c0050002) (w 0x2be02c847b01a2 0x25ba0bcc005044d 0x19412588910592 0x15d406888d50122))) (q (q (w 0x167445a80af02f2 0xcc21d800511e2 0x65c478819d0036 0x249c4ac813f116a) (w 0x32ac0188001000a 0xc2fc85bb0b8e 0xc637a8081033e 0x30ec4298281116d)) (q (w 0x2b944b88b7700ba 0x4f440087a90e86 0x8f42c688f31942 0x1440ce892912b6) (w 0x59c5ec8463036e 0x42dd80030bf2 0x293a019c19f0062 0x38c46b84f9075e)))) (q (q (q (w 0x160402ec9d51286 0xdc10f820f0ac6 0x1a6c0c18bd90892 0x16ec00280330052) (w 0x104a019c0310002 0x25c40ba82ab0f6a 0x144ea869f007e 0xc2fc85bb054a)) (q (w 0x22da01fc0310066 0xc6c61d80b9068a 0x18e43a182750ce6 0x3844b887f700ba) (w 0x235c37d8b9d0ada 0xa41838943007e 0x24a42dd80030bf2 0xc401989d50002))) (q (q (w 0x30ec5dc403f800a 0x24468889711126 0x171c3a181fd03f6 0x1143fb8ad91956) (w 0x22dc0348b09026a 0x176c2de80030bf2 0x235c2b6895b0b76 0x297202ec00513aa)) (q (w 0x174040c35b0aaa 0xc401f80330936 0x2462ba8a5c80bb 0x3c2057c57501cd) (w 0x224c27d88190876 0x69c14080dd020a 0x1fec4b887431426 0x156c28a8a611002)))))) (q (q (q (q (q (w 0xc2fc80050b1a 0x24445b81350aea 0x171c05788f30b5e 0x15d404888b7008a) (w 0x24a401f895b00ba 0x16ec00080310066 0x16f400185f90bb6 0x3d43678b1e8003)) (q (w 0x16bc4a1858d01b6 0x144ea85750116 0x1a4249403184d2 0x29844b8803111ae) (w 0x4f400289d502ca 0x250a018c1dd12b6 0x1c5c4b882bb0176 0x2c2456c87f703fa))) (q (q (w 0x235c03481350ada 0x27540bb80af116e 0x256c01888f3000a 0x2012018c003000e) (w 0x17fc4e04033800a 0xcc0bb86f5124e 0xce00080050006 0xfe00083a70061)) (q (w 0x249c022c22b00a5 0x65c11e894102fa 0x1437a81b90ade 0x2c7a029c0030bf2) (w 0x158c1bf83630dd6 0x6fc11382410656 0x16f40be80af0176 0x23c44e4813502ca)))) (q (q (q (w 0x27042ff892700a6 0x1bd400280030002 0x40188033007e 0x229469540318152) (w 0x221449380c90067 0x270445a85ff0a86 0x11440198384807f 0x140008031007e)) (q (w 0x31c1c240338006 0x4018803f0066 0x1a019c003000a 0xfc019805d8dea) (w 0xc00280010062 0xfe37a89c28067 0x23cc2b6812f0921 0x5403988d700d2))) (q (q (w 0x1bd40038a6112e2 0xc400080050006 0x2352034c03302ca 0x25bc00a834d05fa) (w 0x2465308073800a 0x27544e085ff124e 0x4001800500d2 0x22d2018c0330062)) (q (w 0x249c4ea81770122 0xc00089c10bfe 0x168c00d4033800a 0x5f419085af06ba) (w 0x31c45a805311e2 0x13e427d85630876 0x27042ff89270062 0xcc4ac80030002))))) (q (q (q (q (w 0x22c0be4053800a 0xc2ff892706d2 0x17fc4938177000a 0xd92034c0050006) (w 0x4d4668832b0bba 0x5dc04588b51282 0x1fb43d489e102fa 0x249c03480530fee)) (q (w 0xc00089c10bfe 0xce002803312b2 0x6c2c584dd0b5d 0x5f4190835d0562) (w 0x17fc493803109e6 0x1400180011382 0xce00289d50066 0xd940ea82490f6d))) (q (q (w 0xdfc56c8b1f1bb2 0x36c07a86cf075a 0xaac6b489430656 0x2f644b881350686) (w 0x1bec4ad89c3139a 0x19cc1ae8647116e 0x42de80030bf2 0x14e05480330062)) (q (w 0x14c01983211869 0x1bd40008003000e 0x9a402e40538066 0xcc000800300a6) (w 0x17600089c280a7 0x141588321070d 0x22e0028a6080d3 0x250c46b863901c1)))) (q (q (q (w 0xc846b480150ce6 0x17e4155808b12e2 0x2f62045c0330006 0x1a4186866306ba) (w 0x17e44948a770116 0x1742ff80530062 0xc601986f50006 0xc37a8177000d)) (q (w 0x601880330002 0x1418186f5010d 0x249a003c0030002 0x1902018c9b70c02) (w 0x5dc16b403394e2 0x1bd40bb803080a7 0xc002838d00a6 0x101c6e640538002))) (q (q (w 0x5615080af002a 0x2ec51c8195080d 0x5446b80e11286 0x59c32982a105a2) (w 0xc84339863913aa 0xedc514405d8cc2 0x144ea80e11286 0x7341c9842480d3)) (q (w 0xaac03488d7045e 0x17432684c3097e 0x19cc15886390cc2 0xc2fc80050642) (w 0xb5c1c380070002 0x1760008003000a 0x16bc21285530b49 0x12fc326849b045e)))))))) (q (q (q (q (q (q (q (w 0xe6c06d40698ce6 0x2ec2a98941084a 0x2354077848b11e2 0x1804287864d00d2) (w 0xf42fc8673136e 0x2564003817d0642 0xc402986f900e6 0x17437a80030002)) (q (w 0x16fc4264069800a 0xe4419587ed0dca 0x158c4a084f9163e 0x122c47882270176) (w 0x194c00a88d501de 0x198409a80690036 0x19cc158803d12b2 0x26dc018832100e6))) (q (q (w 0x17437a817d0df2 0x400185f9000a 0xa12000c053000e 0x25c0f9826b0892) (w 0xa6c40e40038bb6 0x26e2003c435086e 0x564e189290532 0x258a029c2db06dd)) (q (w 0x1764b689610002 0x27f2034cbfd04ed 0xb5454d4073875e 0x22e08386c4810f) (w 0x18e03180f302e1 0xc4a011c023116d 0x31a43ce40918b3a 0x11f425c81c2815f)))) (q (q (q (w 0x2ee31783648173 0x28f2064c551090d 0x18542e340d18afa 0x119407688171282) (w 0x15f4345801b11aa 0x4ac5058c050ae2 0x267c29b80dd0272 0x26ac59789d10002)) (q (w 0x27ec1198da881b7 0x38e22680eb102e 0x39e27485711979 0x2744000890b133d) (w 0x1bac4ea40f1965e 0x14644a089f101e7 0x1cec4f189e101c6 0x3c402c804d1a22))) (q (q (w 0x267c29b813501b6 0x26ac59789d10002 0xc0c0e3404d88b2 0x27442ed8459009a) (w 0x23c2026c9ab165e 0x16346aa40db87e2 0x267c29b85710b56 0xc0c35088550002)) (q (w 0x38e59789d10bb6 0x267c078c5370b61 0x41659789d10002 0x111c01984dd0035) (w 0x364c493862308fa 0x26dc07181050b1a 0x2744000899f0a6e 0x14dc0268c5f165e))))) (q (q (q (q (w 0x2cbc4e88001133e 0x185c022404d9356 0x41603c822481c7 0x41e597800113a1) (w 0x4ae0888101102d 0x2a1a09cc22d0521 0xbe4448413f87b2 0x5d603b87b082cf)) (q (w 0xa5a0bcc0f51b9d 0x35644cf4195828a 0x13040604197820e 0x67630684708337) (w 0x686156868f166d 0x205a0cac19512b1 0x14fc5c98c8b1946 0x65e0cb8107133e))) (q (q (w 0x3f654d80fd1459 0x121a0d3c0031355 0x113429f890902ea 0x1b042748cd68363) (w 0x60c155801b067a 0x32c2dd869b054a 0x48c00d40cb833e 0x11340cf80e70a6e)) (q (w 0xc42fc8107133e 0x69c49385ff1382 0x249c01885ff1382 0x267c08381a68063) (w 0x1dd413c40cb8196 0x12042c68059195a 0x6dc32f8051047a 0x48e073801a80a3)))) (q (q (q (w 0x83c45a813500a2 0x22422681b1033e 0xc4d58107133e 0xc449380cb12b2) (w 0x67c09140518b76 0x118c4d58107133e 0x28aa028c05108ce 0x51c40b40cb9642)) (q (w 0x65c4d5412382a2 0x5ec0c081a10246 0xe8a0a3c53b022a 0x41c4d581811b1e) (w 0x26ac2988147133e 0x65e0a3899f020e 0x48c1d1853102fd 0x26ac0cb81110202))) (q (q (w 0x4460a3899f020e 0x48e0a885331a31 0x51c4cf81071356 0x6046c78174832f) (w 0x267c08389ab0a62 0x4ae0cb812b028e 0x35dc40b80490511 0x33e30a80ce828f)) (q (w 0x5d616984c30ca5 0x1cfa0c0c07918dd 0x31c11a419780b2 0xdc224888503f2) (w 0x1e409c40c78c2a 0x6861698b788273 0x24fa0d3c04b04cd 0x49e4a18b2f024e)))))) (q (q (q (q (q (w 0x1ea442a86271aa9 0x30a0d8c13510be 0x2de31580b705e6 0x26f40d4809300d9) (w 0x1dec034406d878e 0x532034c23f0f52 0x18ac093409381f6 0xaa466a8308829b)) (q (w 0x269c2b98c908353 0x190c30b810f03b6 0x264a087c3bb0f6a 0xd0417680fb0416) (w 0x34c4d241b59192 0x1c8408789a30bf6 0xa3a069c3bb0f6a 0x215c35080d300c2))) (q (q (w 0xf340da8cd91496 0x1f144a6869f0736 0x43e10381d081a7 0x264c5648a5d1151) (w 0x18e4427843b021e 0x3740da8583164a 0x215c38b88251b86 0xa3c6d5855f10be)) (q (w 0x1a7c48d80611346 0x28a43e2894d0656 0x1b4093406181a6 0x1bd44b189ab00c2) (w 0x49a030c9ad0df2 0x4240a3406d878e 0x1fac697827f0196 0x3cc1b340d39ad2)))) (q (q (q (w 0x215409a823d1aaa 0x22d4071885f0f52 0x38e00586a10222 0x12c40b81091301) (w 0x17e408e80450522 0x8ac6b487eb01c6 0x28dc61940e38016 0xea079c62b060a)) (q (w 0x205c636847708e6 0x95c33080790be6 0xc8453580f315ee 0x13201dc5f90606) (w 0x2c08888b50a1e 0x114160837880f3 0x14c34086230642 0x1e44ac83370346))) (q (q (w 0x256203cc00b1382 0x2c11580e301a6 0x116304804481a7 0x1e2071c03b0d41) (w 0x95c0794045808a 0x68c174410f84ba 0x3a467c4111866e 0x4d408780450076)) (q (w 0x4ac45a811112b2 0x6c44ea40458016 0x270401d80e30332 0x4ac45a8135047a) (w 0x34c02280790016 0x94c12c80f28077 0x11403c803b12b2 0x35c211403b8016))))) (q (q (q (q (w 0x2f6c47840458c56 0x11411c82930586 0x22d40188c4f11aa 0x2fc406e80cb0256) (w 0x11631583371756 0x2564478838918d5 0x116022895880f3 0x23c46b081fb02cd)) (q (w 0x22d462788d50526 0x110a065c9590256 0x209464681ff0966 0x1a8442f88570ef6) (w 0x862069c9b7171a 0x13cc60880e380b2 0x78c03c81ef0b7a 0x37c1a9820f01a6))) (q (q (w 0xdb409280cb01ba 0x313c46a833709e6 0x1e609588b512b2 0x30ca065c5371725) (w 0x93403c40d38212 0x1141fd8b851382 0x256419b89270062 0x1e659789d0808b)) (q (w 0xe457e4045808a 0x5745fb80d306a6 0x15a06fc9ab066e 0xdcc05a80d30a52) (w 0x26ac273869d01be 0x1164ac8337008a 0x23c404f8b5f0aa5 0x7ec0f780591122)))) (q (q (q (w 0x15e60789eb1a22 0x5bc0f780ab11e1 0x37e05589aa816b 0x37c478812d04f9) (w 0x235409588b500ae 0x15e06e811b01a6 0x5cc4488059016d 0x7bc0968c0f0502)) (q (w 0x23c409588b51816 0x249c1a88ac70aa6 0x2d205bc031008a 0x15c05b40b5981e) (w 0x2bca02bc031008a 0x4d447889ab0b42 0x22d41b18bbb024a 0xca467b83db0256))) (q (q (w 0x11401880570d06 0x205c29b89fa80af 0x11fa05bc68f0676 0x21544f08cd108b2) (w 0x139c28089ab0abe 0x14dc28440df916a 0xb401c89b701be 0x2dc1a9812b03c6)) (q (w 0x181c028403981a6 0x37e396889080a3 0x11401c80cb102d 0x2dc5ee4039924e) (w 0x4201cc03901a6 0x329a05bc32d064e 0x2d402c80dd1216 0x23c409681ef13ca))))))) (q (q (q (q (q (q (w 0xc409588b50156 0x275416c88d50012 0x1a644e082450d06 0x32e01c8045124e) (w 0x23c406e812d0169 0x15405b85a117da 0x14a416c88d50196 0xc4022812b116a)) (q (w 0x37a02ac4e70072 0x2d609588b500ca 0x27c03583390589 0x3744788891194e) (w 0x5cc688815503f6 0x157c42f8743016a 0x1344e08051136e 0x22d409a8057124e))) (q (q (w 0x2402a89ab0256 0x10a01cc0450072 0x235408d83510672 0xe602b80391816) (w 0x10e2dd86051955 0xd5416585531699 0x1ea46aa83630652 0x26ac09a885f10aa)) (q (w 0x1a841ed812b116a 0xb6408d857d039e 0x1460c987b4809b 0x23c414083251121) (w 0x15f40e5842500a2 0x26ac09a804d181e 0x302c46a811b05b2 0xc409588b5124e)))) (q (q (q (w 0x9140cc404d808a 0x30446c880e280a3 0x1564ea812d0b2e 0x6a02bc5290629) (w 0x14a402b837d168a 0x15c02a89aa80af 0x249c27988f103de 0x114018812b116a)) (q (w 0xe403c4031809a 0x376409a837e808b 0x26ac083899e809b 0xcac16a8dc280ab) (w 0x1ae12280ba80af 0x5aa04fc0f5163d 0x85c1cb40b583ea 0x1ae195806a8177))) (q (q (w 0x4e40c081050ca5 0x1f1419086230ce6 0xdb409f836a8197 0x34e16d869d1862) (w 0x194a06ec22309a1 0x183406c40df897e 0x2f140f6858a81b3 0x29bc24b84a10b3e)) (q (w 0x1074168866f0cca 0x1a743e282db07f6 0x109c18882fa81c7 0x3743e7869d01c6) (w 0x14b406580d90d3a 0x32c07183c88197 0x32e29680d90f9e 0x3e206ec0650689))))) (q (q (q (q (w 0x67404d40e38636 0x242a18077090e 0x97a04dc44b092e 0x3a602a80610002) (w 0x3e606580f38f8a 0x3e4082c5790419 0xac306848681f3 0x15c46eb850d08e2)) (q (w 0x113c29b8009001a 0x43e23186d08213 0x16c2088c6f511e1 0x43c004811b990e) (w 0x43e29b844f0212 0x47645a86f50d75 0x5540b98dc710f5 0x4444794139825e))) (q (q (w 0x1a8442f87430272 0xac0b0811d00b2 0x1dc64287c500c2 0x31cc69b847f0bf2) (w 0x3442278109021e 0x15542d940778a6e 0x44d040d18b62 0x1dc0794109935a)) (q (w 0x231a03bc0cb01f2 0x19ca065c8c90002 0x9ec09340f98c2a 0x6e6ca801a821f) (w 0x5546cb41118f8a 0x4e637a88d6823b 0x4e209fc6b9024d 0x1a8442f8743023a)))) (q (q (q (w 0x23c408788d4823b 0x217c3a1811d0062 0xc5c2fc80590d42 0x1f14368847d08fe) (w 0x49a087cd870a6e 0x249c4e089b718fe 0x1bd400a40318062 0x215c4128031027e)) (q (w 0x17e4311860d0d42 0x43c21d844d0066 0x16c464284dd09b2 0xdb200ac5370f8a) (w 0x442018c04b0092 0x5ea00ac0f3002a 0x22d40ca81c90226 0x1f141ac80230dea))) (q (q (w 0xe32011c53709e6 0x44400a802302ee 0x14dc06880f30f8a 0x5603b806101e6) (w 0x482011c30b102d 0x14b40ab8b19006a 0x149c00840338d3a 0x1a74296815d065a)) (q (w 0x1f140198022821f 0x5603b8015021e 0x311c347815d1431 0x19340f040238a5a) (w 0xfdc16d83fb0f6a 0x8e24b8023021f 0x55c1b88497021d 0x176c0118499067e)))))) (q (q (q (q (q (w 0xfc4e040238d3a 0x4463e2860d021f 0x3482087c7c5021d 0x2c6434784330096) (w 0x119c50d809718b2 0x44407182db021e 0x55c24c404b8a5a 0x8e011804b02ba)) (q (w 0x54011810501e5 0xec01c401580ee 0x22d2011c9ab00aa 0x2c03040398256) (w 0xae015849e8077 0x49a025c2d10ca5 0x3421b407786a2 0xf1409340f38022))) (q (q (w 0x3be07780fe821f 0xf1419c83f916b9 0x2d14591814081ff 0x24a437a8927055e) (w 0x246c2968b2f124a 0x24943a489270016 0x4340934111965e 0x44e19d8126821b)) (q (w 0x49a08ec375024d 0x45409341218786 0x5061ab8126822b 0x47a0a3c9f5024d) (w 0x404093411f8682 0x55611481268203 0x49a0abc337024d 0xefc09341618672)))) (q (q (q (w 0x5be115812682cf 0x49a0b9c3410469 0x2d840934177940e 0x65658781268303) (w 0x49a0cec727024d 0x2e4c09341a396e2 0x6d64fd81268363 0x49a0dfc3411a11)) (q (w 0x322c09341c79b1e 0x72e51a81268393 0x49a0e6c295024d 0x88409341cf8b8e) (w 0x7561a081de83a3 0x49a06ac0d5024d 0x3ac09341db994e 0xa6014812681d7))) (q (q (w 0x49a06bc0d7024d 0xd040a440a5814a 0x31e1a080c68293 0x49a095c12b024d) (w 0x8c09340398072 0x7761a083608047 0x49a022c045024d 0x3fc09340438086)) (q (w 0x49e0fb899c81ff 0x33e52e80cf0909 0x2be20efc2110695 0x12320f0c0fb075e) (w 0x5320f1c2710a5a 0x1e841b140838106 0x7a610b832b0b9a 0x111c19185b512d9))))) (q (q (q (q (w 0x7b6273858512de 0x26220fbc4e70581 0x139c623801519be 0xca0fcc5390a5a) (w 0x274a0fcc1f903ee 0xc8c53081fb8832 0xcc2c2844703da 0x290a019c1f909ce)) (q (w 0x1bec0fc81ed0b0a 0xc8c0fd81f903da 0x139c2c2844703da 0x166c2d441ed83f2) (w 0x1a74128852d001a 0x205a0f6c1ed09ce 0x262437a81f9854e 0x311c0f688191462))) (q (q (w 0xce019852d09ce 0x4a04cc09912b1 0x47c293852105ba 0x14b433e8cdf03aa) (w 0x4c20eac1f709ce 0x14b405b815f006a 0x149c5bd8010806b 0x34fa05bc4690a5a)) (q (w 0x141421980b70a3a 0x139c296803519be 0x340a019c1f70066 0x149c009859b03aa) (w 0x14b400780d5019a 0x168469f400f83ee 0x2da007c00f0066 0x40c282843302a2)))) (q (q (q (w 0x7dc273852d1baa 0x7a44c6889a8067 0x225c45b85b707e2 0x22cc03a88ab113e) (w 0x361c00740358bb6 0x139c29685070066 0x15c41388012801f 0x26fa019c00f0af2)) (q (w 0xaa01fc9c1007e 0xae281847f1b3a 0xfa03ac6f5136d 0xddc518800f0af6) (w 0x5f201fc4e70a5a 0x1bd4493806b008a 0x76a022c39500ea 0x256c4dc892900d6))) (q (q (w 0x24941f8816880d7 0x1144ab89b511de 0x1bd401c404580d6 0x11445988b7006a) (w 0xac23f898d0876 0x15ec0af80090092 0x14ac5188033001e 0x11842cf8527024a)) (q (w 0x94434e86830a5a 0x127a01ac03f09ce 0x1184273802b13f2 0x14b401a80ab0057) (w 0xd62cf8033001e 0x1954271804f0055 0x149c019800f006a 0xd6230852d0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x167c01a846f0055 0xae019800f0a5a 0x28c4015801b068d 0x3c2bd85710af2) (w 0x160028106801f 0x25c43808b4311bd 0x217c3d4852d048a 0x6e45085ff0d42)) (q (w 0x16ca015c0cb11a5 0xce24b84a10b16 0xd65a284ad0b65 0x112432286150ba1) (w 0x11659789a8807f 0xc72024c08d08ad 0x184022406b82c2 0x91c29f886680eb))) (q (q (w 0x1bc21a408d9212 0x2f430a848708fa 0x1134484853f011a 0xa0c26d867080df) (w 0xb3408f81730026 0x80c2e88c05005a 0x1bc226867f0d02 0x242c2bc80e70c2a)) (q (w 0x60c01681d8811b 0x23408d85bb0112 0x317c48580e70af2 0x1c4485402d801e) (w 0xb4004814903ba 0x47a016c61500de 0x143434584eb004e 0x1bc226802d0a0a)))) (q (q (q (w 0x1c424340278c2a 0x46404581bf086e 0x9c30a844d0a0a 0x11f2013c0270afa) (w 0x3ac30a802d886a 0x6d2037c44d004e 0x1ba044c1cf0d16 0x9c044844d0142)) (q (w 0x3ca013c5370c2a 0x2fa037c4eb09d2 0x6ac0ce40898342 0x23600589a88117) (w 0x20c18780a30335 0x1bdc0024083829a 0x28e4178a028143 0x2c8c29682af0519))) (q (q (w 0xec055c52d04e2 0x2de59782608077 0xee28580ab0076 0x19a055ca311165) (w 0x98205ec86d0c16 0x73408840bf8416 0x252c000894c8197 0x39e1488110819b)) (q (w 0x3ae03a85310391 0x2622079c6f50255 0x14c40e3812b0616 0x1d40758a31004a) (w 0x40e190811081d7 0x10a2083c16f0221 0x48c07541198622 0x101408840eb80ea))))) (q (q (q (q (w 0x50403580768237 0x1de01985a480d7 0x3ac28781630362 0xd6c2a1810f00da) (w 0x1ac0bd81d10102 0x4fc2a188fb1946 0xd6c040807680d7 0x42401d80f280db)) (q (w 0x3ac03581150a1e 0x7442a1806c80ef 0x3ac2878b2f04c2 0x1dc0358115021a) (w 0x1b62c08dc880d7 0x44203bc6470cdd 0x10d405940eb94fe 0x29d408840b38866))) (q (q (w 0x223c000888681e7 0x14cc05941099112 0x18346bf40b380fe 0x2c299881a821b) (w 0x21c15e8b32822b 0x8145738639024a 0x43403382450c5e 0x10e408a800706b2)) (q (w 0x127c21a800b1036 0x202410b8499094a 0xb8c40940078222 0x28c44c4800700d6) (w 0xec171801a800f 0x207c0888a311312 0x1a642338c708037 0x10e41ac801b0c1a)))) (q (q (q (w 0x19e00588168037 0x19e03381f91035 0x19c14e80b3000d 0x17c24f8499094a) (w 0x1e21c8433102e 0x6c31184330059 0x12642528067053a 0x14b40038817093e)) (q (w 0x12642528067053a 0x442003c817093e 0x54159401b8c46 0x2624003881d1032) (w 0x205c033829d1462 0x1e2528499093e 0x14a016cb090009 0x784002405382ae))) (q (q (w 0x19e087808280bf 0x132041c6d90115 0xc7c088404d81ea 0x22e30b8110810f) (w 0x442059c60f0221 0x1fc088407d80fa 0x1c6038811080ff 0x442086c1550221)) (q (w 0x954088411584a6 0x48e12b8110823f 0x442092c25d0221 0x9a413141118516) (w 0x4c613482648257 0x1a0a0c26902e5 0x2cbc4c440078616 0x2742003c0070293)))))) (q (q (q (q (q (w 0x2cfa011cb2f0046 0x12120a8c8d3003e 0x3020aac07f0036 0x1a023c0c5008e) (w 0x53e510817f029e 0x1a0a2c1450945 0x4aa018c14f0062 0x42c0a7412b85ca)) (q (w 0x64c05381488217 0x29e0f381eb0322 0xd2208bc3a1022d 0x1b2c4af832f0d56) (w 0x69427c863d0aca 0x1e7441688270fea 0x10f422087950f36 0x17f410b8a550696))) (q (q (w 0x2e620a4c0050b6e 0x4ce099845d13da 0x2ac413c805b17d1 0xe7c07e80e50402) (w 0x85c6e180690756 0x1c5c0c5877b02b2 0x454029405b8656 0x217a029c121029a)) (q (w 0x16e300855f00b6 0x1a605981230359 0x340088013000d 0x462bf8573001b) (w 0x41c04181a31589 0x23fc03040138116 0x9c400840838016 0x20e00580610106)))) (q (q (q (w 0x2ce442815b000d 0x23c2072c0830701 0x270445a89590352 0x48e29d85b081fb) (w 0x2682074c08301d1 0xa1a0a7c08316ce 0x27044ac88f107e2 0x20c1c6415b93aa)) (q (w 0x266041809882bf 0x3f20b1c3310c6d 0x3206dc9d501b6 0x32048c0910b46) (w 0x1b65a28b4700da 0x3442d984bf0019 0x3207ec52d04e2 0x41407880d109ba))) (q (q (w 0x19cc07e80e90a6e 0x39400d81030ce2 0x270431789b682d3 0x15c4e1415b82b6) (w 0x56c37a81e51372 0x12e404b81d30c2a 0x3442d9800d0b02 0x14b415c827101fa)) (q (w 0x5404c80e9029e 0x25e0b480e50106 0x4e44e6805b1371 0x1904306815b0dea) (w 0x344048800d09ba 0x4140788d87004e 0x2640b480970a6e 0x102404180150152))))) (q (q (q (q (w 0xa04449400d81ca 0x195407e87430546 0x17fc184819910be 0x23cc4e1812d048a) (w 0x3a415c80db0dea 0x57c04180150132 0x5a4072800d00d6 0x119c05c85b280b7)) (q (w 0x16c3068003012f 0x58a02dc0e90a5a 0x84c1b3836505c2 0x2734122805118a6) (w 0x217c3d48601026a 0x26e42af8855105a 0x26401380230dea 0x1ac0af8083002a))) (q (q (w 0x3c03080e5001a 0x169200ac16900b6 0x344320809109ba 0x1834028c37d0b62) (w 0x8c37a80151386 0x16c0078537004e 0x3604180e5001a 0x5616382cd01cd)) (q (w 0x39a011c2e712c1 0x33a02dc08700fa 0x6c03f85430192 0x20e0b0871880c3) (w 0x86a018cb4f0061 0x1fc54740878656 0x75c14c407f8036 0x14c401a4091842e)))) (q (q (q (w 0x2e61d681de8133 0x23fa061c4df0185 0x14c403640cf8ac6 0x3b40578cd880db) (w 0x19405a40af875e 0x2be09680ae80cb 0x11c06080b10545 0xff416d82cf05a2)) (q (w 0x34a023c759084e 0x3f433940b581c6 0x3064b681030036 0xd7a068c23711a5) (w 0x34e09680931422 0x255c13680fd03a5 0x23bc00189bf01a6 0x304007899d0572))) (q (q (w 0x22cc4b6803b13a2 0x31644df40db8c2a 0x7bc05780d300b2 0x2cb40108410815f) (w 0x8614c85fd0b6e 0x3640e18b1b0169 0x844df84670c1a 0x1abc369863d0c76)) (q (w 0x3c4c389c5019e 0x274446983af0a5a 0x255c4e989b50076 0x5440c38185015e) (w 0x1c5443781bd0382 0x1e7438b882d104e 0x85c1cb87950f36 0xebc0f780db136a))))))) (q (q (q (q (q (q (w 0xec4e880cf11a6 0xae4477852d0182 0x3c4ce80f512da 0x274c37b81e31166) (w 0x14b401a40af93a2 0x82057c0af006b 0xafc0c48187030a 0x1c540d281bd0382)) (q (w 0x1e7421e882d104e 0xd2c04887950f36 0x223a010c21701f6 0x255c0f88153150a) (w 0xebc4da80570042 0x21b403089d1018e 0x2040128b4511de 0x27144c380cf0572))) (q (q (w 0x267407d80af0a66 0x274c4df88d3001e 0x106404c80ae8043 0x864e9802112da) (w 0x157442980d91311 0x1b405785330042 0x69c0734021815e 0x28c401040258222)) (q (w 0x8419989a88043 0x11e192804680af 0x142036c7cf11a5 0x331a028c0270a6e) (w 0xbc3ca85af13c2 0x8241cd834313ba 0x234c0818135084a 0x1444ce832b0486)))) (q (q (q (w 0x22cc01089a90036 0x1e8a048c03b13a2 0x37644e985b719b6 0x267404883db009a) (w 0x27144c3801b00a2 0x844ab88b31352 0x234a026c03b13a2 0x1e8c11b8a4b00e6)) (q (w 0xec4e8804d06be 0x4d4195896d137e 0x844d488b312ae 0x267412180d0809b) (w 0x2c30689d100a2 0x26a44ab832b009a 0xd1a026c96d0042 0x1461068537190a))) (q (q (w 0x1ce19280dd111d 0x5243a189b501f2 0x3841d787f70c72 0x27444e28987005a) (w 0x844d480f50076 0x3cc03680919166 0x2be028899d07fa 0x18e43a180730ce5)) (q (w 0x274401680e10fee 0x22cc01089a90076 0x5e00b8208805b 0x26fc306802d00d9) (w 0x3cc028899d015e 0xb64b6804d07fa 0x5c339864705b5 0xb404e40178c0a))))) (q (q (q (q (w 0x1bca026c0211352 0x1641ed816d17be 0x194c02580150842 0x9c29b8d45088e) (w 0x1abc2cb8041133a 0x26a401d89d1025e 0x195433986390042 0x3b4081801b0ce2)) (q (w 0x255c3e788d303de 0xb4477896d009a 0x26d200ac9d31166 0x1cf40138a4b0176) (w 0x26a4048827b133a 0xb447788b30042 0x26fc4b6803b13a2 0xfcc4314041802a))) (q (q (w 0x45c59686f30d9e 0x1c5c43a80630172 0x15944008aad0e86 0x165c04f8ddb0ad2) (w 0x3d4099812f0d5e 0x234c6c3899d13a6 0x261c4df80150082 0x22cc01089a9138a)) (q (w 0xec4e8802d11de 0x5d4062401592da 0x5c4339801700b2 0x20044478743064a) (w 0x5e428a895703ea 0x361c4ce80f50ade 0x274c2cb818f11a6 0x23bc09780150c1a)))) (q (q (q (w 0x22cc01089a9005a 0xd1a00ac96d0076 0x84046401789be 0x542008056805b) (w 0x1062a980a6802b 0x14fc0a281290215 0x13603080148097 0x16cc03b80171905)) (q (w 0x26d44478655064a 0x56404380950de6 0x3dc525875510ee 0x2be43d187a70f52) (w 0x23bc09e83f113e6 0x1abc1d7858d003a 0xec1be89d10246 0x844d489c5130e))) (q (q (w 0x234c00a853b009a 0x25b41058418802f 0xcca028c015002e 0x1864b680578dee) (w 0x982023c047079d 0x2844ce40638af6 0x2b4534803080db 0xc60a583fd02f6)) (q (w 0x185401b80e30281 0x1fd427e85c1136a 0x24c10e895f0f3a 0x267404d856301f6) (w 0xd6c00b801d14ba 0x13419586f712da 0x274435788d3075e 0x274c0108015017e)))))) (q (q (q (q (q (w 0x168c01883ce806f 0x274401b895706b6 0x542a18021017e 0x5c4ab403193a6) (w 0x2042d280330096 0xb44e886f712da 0x542a1803106b6 0x5200bc02113a6)) (q (w 0x5c2a1848f06b6 0x4ac01e402d802a 0x177c4df8853036e 0x2ab443b851b0de6) (w 0x1e8c3d387a91982 0x255c09e83f113e6 0x25b404087cf0b4a 0x23bc2cb835b0dee))) (q (q (w 0x2b7c4e886af005a 0x274c0268015002e 0x7200bc0211352 0xd6c2d982c90982) (w 0x274c1e7807b0a86 0x5400b80bf13a2 0x17c4ce402d8042 0xb447783f100a2)) (q (w 0x844d489d312ae 0x2fc4e8804711a6 0x274c0108015002e 0xc94061802e805b) (w 0x1bdc4b6835b14ba 0x5c05f89d100f6 0x844e9802d002a 0x1c4c14f8024802b)))) (q (q (q (w 0x2cbc00a401787c2 0x860648484802b 0xb664786851589 0x5e1ac80170389) (w 0x19c200ac00d0029 0x54041402f8206 0x41c045802c8063 0x59c531402d802a)) (q (w 0x344594033802a 0xf6006896c806f 0x4fa023c00d13a5 0x1364b6804b802a) (w 0x54454806b12c5 0x72c0c0800680a3 0x39c0388015021e 0x5404581070206))) (q (q (w 0x9c10a88a680bf 0x1cc006899c80e7 0x4c0084073804e 0x472008c015005a) (w 0x540904013802a 0x1de00a8146805b 0x44a03dc0150201 0x540ab4081802a)) (q (w 0x21e00a81768107 0x652046c0150299 0x540e74091802a 0x25600a80d48127) (w 0x29204dc01501ad 0x54014409d802a 0xe600a80388053 0x3fa021c0150085))))) (q (q (q (q (w 0x54087409f802a 0x29600a81d08143 0x41a033c01500cd 0x5403540a7802a) (w 0x2b600a810c80d7 0x14a057c0150195 0x2741554015802a 0xcc175808100f6)) (q (w 0x1d43e880190166 0x1601c8073000a 0x8c4029c18d006d 0x1601c8027000a) (w 0x13fc035800d0829 0x20664f89d280f7 0x1bdc040854513a5 0x172040c005001a))) (q (q (w 0x1ac03d8081042a 0x14c002c005004e 0x464f88b280a7 0x14c4548001140a) (w 0x2742000c073000a 0x160c68011001a 0xaac32280310179 0x7cc34c80690376)) (q (w 0x29c4df85bb0086 0x1f4404883008023 0x344e880330032 0x63402386f7031a) (w 0xc605b80548033 0x6400686f7004e 0x9200cc00d035e 0x40c2ed8111049a)))) (q (q (q (w 0x22c006896d0022 0x460c68019014e 0x9662880670b5d 0x7bc0b580590041) (w 0x1d040f188d3003e 0x91409687010f4e 0x14b415c89bf11de 0x26740b280030c2a)) (q (w 0x34000818d004e 0x29447740038022 0x3400189d28023 0x2cbc02e4003831a) (w 0x7bc56d4021804e 0x7c47780590ada 0x5c019c0e70056 0x17c4d4899d014a))) (q (q (w 0x29c0458b2f0206 0x9c01d805502ca 0xbbc0278006802f 0x23c00e80770082) (w 0x27c3428093007e 0x109462887b50636 0x4201fc6150142 0x3459789a90372)) (q (w 0x176c0108017048a 0x400c8003001a 0x259c305805c8023 0x17c0528032802f) (w 0x59401380a70206 0x1bcc0a1888e8043 0x2ab439d88750502 0xfc42cb8ddb1aaa)))))))) (q (q (q (q (q (w 0x3bc0844033826a 0x16bc012802b0ac6 0x23bc2a9801d007e 0x10c0cf80210066) (w 0x2cbc4d489bf026a 0xec02a86af0c2a 0x340138127002e 0x223c32a8136802f)) (q (w 0x1cec43a82810de6 0x165c6ed8d55155a 0x5a00ec13507e2 0x400c80030022) (w 0x400681ae8003 0x1a54297811a8003 0x63400689568007 0x2cbc4ab40118002))) (q (q (w 0x40138011019a 0x4651889be8003 0x594015801f0925 0x3401840178062) (w 0x342008027000a 0x4540884005965e 0xf2010c103011a 0x2bc34e80150006)) (q (w 0x172001c0050002 0x9c0458b2f0042 0x1400080af014e 0x17fc01140038006) (w 0xda002c96712da 0x5600c803d00d6 0x4c45be82e516ed 0x1a74009836f02ba)))) (q (q (q (w 0x344b689a90136 0xc00080290106 0x1f3c00b40138032 0x344ce88ef025e) (w 0x9c009850f00ba 0x5600a80190002 0x401480270009 0x4c28780190006)) (q (w 0xc05280148007 0x3aa000c0011a3e 0x3aa001c071023e 0x1202002c071024a) (w 0x11a400280030092 0x6c081800900e2 0x2c404440038002 0x19c40018673015a))) (q (q (w 0x40c00d807d00b6 0x1637b80388007 0x2540378465000d 0x1fc6ea8155010e) (w 0x2cbc4da40078a7e 0x262004c001001a 0x2ac37b803909fe 0xba009c00d008a)) (q (w 0x6cc21040158036 0x13fc4b64017805a 0x14400680ab00d6 0x46441f40138026) (w 0xd200cc1030142 0x11400680791462 0x28c0424021801a 0x1164233858d137e))))) (q (q (q (q (w 0x194c69c8cfd0956 0x19cc32a888f01be 0x6c00a8003002e 0xd6405486c30206) (w 0x234c2b6852d138a 0xfc4007899d03c6 0x5600082b911de 0x195444780fd0545)) (q (w 0x20c43a08bc100ca 0x7c15487a50f4e 0x594007899d03c6 0x8e15c88ef025a) (w 0x8c008860d012d 0x23bc09683f1002a 0x25b40f182b9003e 0x3c296899d0dee))) (q (q (w 0x4c010800102ca 0x56518800d0012 0x255c011c6f70099 0x28c400a8021001a) (w 0x9600681e2802b 0x163424381970109 0x223c2d484ab0976 0x37c329801f0ada)) (q (w 0x14b4339899d0006 0x27143618165001e 0x234c47781ef130e 0x40c00b80010206) (w 0x25b41f8812d0bf2 0xe47789570dee 0x44007852d012d 0x42fc80030bfa)))) (q (q (q (w 0x2941e740038046 0x3400980250006 0x33fc00a80090042 0xe03a80150bf2) (w 0x1a004c00b0009 0x25b4287800500c6 0x25b403688b300d6 0xc00688b300d6)) (q (w 0x1e0058078800b 0x2e001800d0dee 0x37c329813b1a7d 0x5c000801b0ce6) (w 0x1c361850f06b2 0x23bc17e899d0206 0x600c88d3014a 0x25b4000804b12ad))) (q (q (w 0xc002800d0016 0x1ac004896c8003 0x1600680031166 0x1e001800d00ad) (w 0x6e4122860d137d 0x400188ef003a 0x27443578957000a 0x34003896d0076)) (w 0x34003896d014a 0xc02580608003 0x11c5978001001a 0x165e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,Z794,Z1591,Z2662⟩,⟨⟨Z188,Z3902,Z188,Z188⟩,Z1022,(R (R u100 Z1867 100) u104 104),(R u121 Z2937 121)⟩,⟨⟨Z488,Z3997,Z488,Z488⟩,Z1190,Z2144,Z3318⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4090,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u21 Z1458 21),(R u112 Z2370 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,Z908,(R (R Z1654 u92 92) u128 128),(R u120 Z2691 120)⟩,⟨⟨Z332,Z3925,Z332,Z332⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z507,Z4028,Z507,Z507⟩,(R u120 Z1226 120),Z2218,Z3372⟩,⟨⟨(R Z665 u69 69),(R Z4123 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1507,(R u112 Z2415 112),Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,Z1732,(R Z2777 u56 56)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3945,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1102,(R u101 Z1940 101),(R u121 Z3150 121)⟩,⟨⟨Z533,Z4048,Z533,Z533⟩,Z1288,(R u112 (R u100 Z2266 100) 112),Z3437⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,Z1536,Z2547,Z3618⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,Z982,(R u100 Z1796 100),(R u120 Z2839 120)⟩,⟨⟨Z462,Z3967,Z462,Z462⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R Z3209 u122 122)⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3488⟩,⟨Z763,Z1558,(R Z2615 u59 59),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),Z1606,Z2677⟩,⟨⟨(R Z270 u5 5),Z3908,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1036 u92 92),(R u37 Z1873 37),(R u121 Z2941 121)⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,(R Z1206 u56 56),(R Z2167 u122 122),Z3323⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,(R u21 Z1467 21),Z2375,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z344,Z3930,Z344,Z344⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z515,(R Z4033 u127 127),Z515,Z515⟩,Z1235,(R u112 Z2250 112),Z3390⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1514,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,(R u100 Z1750 100),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z414 1),Z3951,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u64 Z3162 64)⟩,⟨⟨Z543,Z4052,Z543,Z543⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3449⟩,⟨⟨(R Z718 u80 80),Z4158,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1540,(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,Z989,(R u100 Z1800 100),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,(R u85 Z1158 85),(R u121 Z2096 121),(R u64 Z3219 64)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,(R Z1367 u59 59),Z2346,Z3495⟩,⟨(R Z774 u80 80),Z1563,Z2627,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,Z894,(R u64 Z1615 64),(R u100 Z2683 100)⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1041 u92 92),(R u37 Z1880 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z499,Z4018,Z499,Z499⟩,(R u120 Z1217 120),Z2188,Z3328⟩,⟨⟨Z645,(R Z4102 u127 127),Z645,Z645⟩,(R u85 Z1482 85),Z2395,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3935,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u57 Z3111 57)⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,(R u57 Z1248 57),(R u112 Z2256 112),Z3415⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,Z1520,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,(R u100 Z1754 100),Z2797⟩,⟨⟨(R u65 Z441 65),Z3956,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1111 85),(R u37 Z1971 37),Z3178⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2296 37),Z3458⟩,⟨⟨Z724,Z4165,Z724,Z724⟩,Z1544,(R Z2588 u122 122),Z3642⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3880,(R u100 Z177 100),(R u100 Z177 100)⟩,Z995,Z1817,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R u85 Z1168 85),(R u121 Z2109 121),Z3231⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4078 u127 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1390 u92 92),(R u112 Z2356 112),Z3501⟩,⟨Z779,Z1572,Z2642,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,Z899,(R u64 Z1626 64),(R u100 Z2687 100)⟩,⟨⟨Z309,Z3920,Z309,Z309⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R u121 Z3039 121)⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1496,(R Z2406 u48 48),Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z932 u81 81),(R u101 (R u65 Z1704 65) 101),Z2753⟩,⟨⟨Z375,Z3940,Z375,Z375⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u57 Z3124 57)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,(R u121 Z1268 121),(R u112 Z2261 112),Z3428⟩,⟨⟨Z692,(R Z4147 u127 127),Z692,Z692⟩,Z1529,Z2511,Z3612⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z970,Z1765,Z2824⟩,⟨⟨(R u65 Z449 65),Z3963,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z3204⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1341,(R u101 Z2311 101),Z3469⟩,⟨Z744,Z1551,(R Z2593 u122 122),Z3649⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3892,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1013 u28 28),(R u100 Z1858 100),(R u57 Z2927 57)⟩,⟨⟨Z477,Z3985,Z477,Z477⟩,Z1180,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u64 Z3271 64)⟩,⟨⟨(R Z613 u80 80),Z4084,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1447,(R u112 Z2366 112),Z3512⟩,⟨Z785,Z1582,Z2647,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z800 u48 48),Z1596,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z247,Z3903,Z247,Z247⟩,Z1027,(R u100 Z1868 100),(R u121 Z2938 121)⟩,⟨⟨Z489,Z4001,Z489,Z489⟩,Z1193,Z2161,Z3319⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,(R u21 Z1461 21),(R u112 Z2371 112),Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z511,Z4029,Z511,Z511⟩,(R u120 Z1227 120),Z2219,Z3375⟩,⟨⟨(R Z666 u69 69),Z4125,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1510,(R u112 Z2417 112),Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,(R Z1734 u36 36),(R u120 Z2790 120)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3946,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u85 Z1103 85),(R u101 Z1941 101),Z3158⟩,⟨⟨Z539,(R Z4049 u127 127),Z539,Z539⟩,Z1305,(R u112 (R u100 Z2267 100) 112),Z3439⟩,⟨⟨Z703,(R Z4153 u127 127),Z703,Z703⟩,Z1537,Z2551,Z3619⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,(R Z983 u81 81),(R u100 Z1797 100),(R u120 Z2842 120)⟩,⟨⟨Z463,Z3968,Z463,Z463⟩,Z1154,(R Z2009 u104 104),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z564,Z4069,Z564,Z564⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3489⟩,⟨(R Z771 u80 80),Z1559,(R Z2616 u59 59),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),Z1609,(R u120 Z2678 120)⟩,⟨⟨(R Z272 u5 5),Z3910,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1037 u92 92),(R u37 Z1875 37),(R u121 Z2942 121)⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,Z1213,(R Z2168 u122 122),Z3325⟩,⟨⟨(R Z640 u5 5),Z4099,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1470,Z2380,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1659,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z3932,Z346,Z346⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R u57 Z1239 57),(R u100 Z2251 100),Z3399⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1517,(R u112 (R (R Z2483 u80 80) u104 104) 112),Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,(R u100 Z1751 100),(R u120 Z2794 120)⟩,⟨⟨(R Z429 u41 41),Z3953,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z3166⟩,⟨⟨Z544,Z4054,Z544,Z544⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3451⟩,⟨⟨(R Z720 u80 80),Z4159,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1541,(R Z2563 u58 58),Z3637⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,Z990,(R u100 Z1801 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R u64 Z3221 64)⟩,⟨⟨(R Z586 u28 28),Z4074,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1386,Z2347,Z3496⟩,⟨(R Z775 u80 80),Z1566,Z2637,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,Z1620,(R u120 Z2684 120)⟩,⟨⟨Z300,(R Z3917 u127 127),Z300,Z300⟩,(R u21 Z1044 21),(R u37 Z1885 37),(R u121 Z3027 121)⟩,⟨⟨Z500,Z4019,Z500,Z500⟩,(R u120 Z1218 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3331⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,(R u85 Z1487 85),Z2399,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z365,Z3937,Z365,Z365⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R u57 Z1251 57),(R u100 Z2258 100),Z3417⟩,⟨⟨Z684,Z4143,Z684,Z684⟩,Z1524,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1755,Z2804⟩,⟨⟨(R u65 Z443 65),Z3958,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R Z3183 u58 58)⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,(R (R Z1338 u92 92) u122 122),(R Z2299 u41 41),Z3463⟩,⟨⟨Z731,(R Z4166 u127 127),Z731,Z731⟩,Z1545,(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3881,(R u100 Z180 100),(R u100 Z180 100)⟩,Z999,(R u100 Z1848 100),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z474,(R Z3980 u127 127),Z474,Z474⟩,(R u85 Z1169 85),Z2117,(R Z3237 u59 59)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4081,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1391 u92 92),(R u112 Z2358 112),Z3505⟩,⟨Z780,Z1573,Z2643,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,(R Z1627 u28 28),Z2688⟩,⟨⟨Z317,Z3922,Z317,Z317⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u121 Z3040 121)⟩,⟨⟨Z504,Z4024,Z504,Z504⟩,(R u120 Z1223 120),(R (R Z2196 u41 41) u59 59),Z3351⟩,⟨⟨Z657,Z4119,Z657,Z657⟩,Z1500,(R u112 Z2409 112),Z3568⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,(R Z934 u81 81),Z1712,Z2770⟩,⟨⟨Z376,Z3941,Z376,Z376⟩,(R u21 Z1084 21),(R u101 Z1937 101),Z3129⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,(R u121 Z1271 121),(R u112 Z2262 112),Z3432⟩,⟨⟨Z693,Z4148,Z693,Z693⟩,Z1530,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z147,Z3862,Z147,Z147⟩,Z971,Z1782,(R Z2829 u56 56)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z556,(R Z4064 u127 127),Z556,Z556⟩,Z1353,(R u101 Z2317 101),Z3470⟩,⟨Z745,Z1553,Z2594,Z3651⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3896,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1014 u28 28),(R u100 Z1859 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,Z1182,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u64 Z3277 64)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4087,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u21 Z1449 21),(R u112 Z2367 112),Z3515⟩,⟨Z788,Z1584,Z2649,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z802 u48 48),(R Z1603 u127 127),(R u120 Z2674 120)⟩,⟨⟨Z261,Z3905,Z261,Z261⟩,Z1028,(R (R u100 Z1869 100) u104 104),(R u121 Z2939 121)⟩,⟨⟨Z491,Z4003,Z491,Z491⟩,Z1194,(R Z2164 u122 122),Z3321⟩,⟨⟨Z619,Z4094,Z619,Z619⟩,(R u21 Z1462 21),Z2372,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R (R Z1656 u80 80) u128 128),(R u100 Z2693 100)⟩,⟨⟨Z335,Z3927,Z335,Z335⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,(R u120 Z1228 120),Z2220,Z3384⟩,⟨⟨(R Z668 u69 69),Z4126,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,(R Z2434 u127 127),Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,(R Z1735 u36 36),(R u120 Z2791 120)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3947,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u85 Z1104 85),(R Z1957 u104 104),(R u64 Z3160 64)⟩,⟨⟨Z541,Z4050,Z541,Z541⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2268 112),Z3445⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,Z1538,Z2557,Z3620⟩⟩,⟨⟨⟨Z158,Z3871,Z158,Z158⟩,(R Z985 u81 81),(R u100 Z1798 100),(R Z2858 u127 127)⟩,⟨⟨Z465,Z3970,Z465,Z465⟩,(R u85 Z1156 85),(R (R (R Z2032 u36 36) u48 48) u56 56),(R u64 Z3214 64)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,(R (R Z1365 u28 28) u59 59),Z2335,Z3491⟩,⟨(R Z772 u80 80),Z1560,(R Z2618 u59 59),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u64 Z1610 64),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z284,Z3913,Z284,Z284⟩,(R Z1039 u92 92),(R u37 Z1876 37),(R u121 Z2943 121)⟩,⟨⟨Z497,(R Z4015 u127 127),Z497,Z497⟩,(R u120 Z1215 120),(R Z2169 u122 122),Z3326⟩,⟨⟨(R Z642 u5 5),Z4100,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1475 85),Z2382,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3933,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1076,(R u37 Z1906 37),Z3105⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,(R u57 Z1242 57),(R u112 (R u100 Z2254 100) 112),Z3408⟩,⟨⟨Z677,(R Z4132 u127 127),Z677,Z677⟩,Z1518,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,Z957,(R u100 Z1752 100),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z434 65),Z3954,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),(R u37 Z1969 37),Z3168⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1331,(R u37 Z2284 37),Z3454⟩,⟨⟨(R Z721 u80 80),(R Z4160 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1542,(R Z2565 u58 58),Z3639⟩⟩,⟨⟨⟨Z175,Z3876,Z175,Z175⟩,Z992,Z1808,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨Z471,Z3976,Z471,Z471⟩,(R u85 Z1166 85),(R u121 Z2102 121),Z3225⟩,⟨⟨(R Z587 u44 44),Z4076,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1388 u92 92),Z2348,Z3498⟩,⟨Z776,Z1570,Z2639,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3757,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z897,(R u64 Z1621 64),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z305,Z3918,Z305,Z305⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121)⟩,⟨⟨Z501,Z4020,Z501,Z501⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨Z648,Z4116,Z648,Z648⟩,(R u85 Z1488 85),Z2400,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z930 u81 81),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z370,Z3938,Z370,Z370⟩,(R u21 Z1081 21),(R u37 Z1912 37),(R u57 Z3117 57)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,Z1256,Z2259,Z3418⟩,⟨⟨Z687,Z4145,Z687,Z687⟩,Z1525,Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,Z1758,Z2806⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,(R u37 Z1973 37),Z3192⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3465⟩,⟨⟨Z734,(R Z4167 u127 127),Z734,Z734⟩,Z1546,(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,Z1005,(R u100 Z1852 100),(R u57 Z2923 57)⟩,⟨⟨Z475,Z3981,Z475,Z475⟩,(R u85 Z1170 85),Z2135,(R u64 Z3265 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4082,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1392 u92 92),(R u112 Z2359 112),Z3508⟩,⟨Z782,Z1577,Z2644,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1634,(R u100 Z2689 100)⟩,⟨⟨(R Z326 u5 5),Z3923,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u121 Z3041 121)⟩,⟨⟨Z505,Z4026,Z505,Z505⟩,(R u120 Z1224 120),Z2215,Z3353⟩,⟨⟨Z660,Z4121,Z660,Z660⟩,Z1501,(R u112 Z2412 112),Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1729,Z2771⟩,⟨⟨Z377,Z3943,Z377,Z377⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u121 Z1274 121),(R u100 Z2263 100),Z3433⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,Z1532,Z2541,Z3614⟩⟩,⟨⟨⟨Z149,Z3863,Z149,Z149⟩,Z972,Z1785,(R Z2830 u56 56)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,Z1355,(R u101 Z2320 101),Z3471⟩,⟨Z747,Z1554,Z2604,Z3661⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3900,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1015 u28 28),(R (R u100 Z1865 100) u104 104),(R u121 Z2935 121)⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,Z1187,(R (R Z2142 u41 41) u58 58),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R Z615 u92 92),Z4088,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1452 21),(R u112 Z2368 112),Z3517⟩,⟨Z789,Z1585,Z2651,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R Z1605 u127 127),(R u100 Z2676 100)⟩,⟨⟨Z262,Z3907,Z262,Z262⟩,Z1034,(R (R u100 Z1870 100) u104 104),(R u121 Z2940 121)⟩,⟨⟨Z492,Z4006,Z492,Z492⟩,Z1199,(R Z2166 u122 122),Z3322⟩,⟨⟨Z621,Z4097,Z621,Z621⟩,(R u21 Z1464 21),Z2374,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2700⟩,⟨⟨Z343,Z3929,Z343,Z343⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,Z1229,Z2221,Z3385⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,(R u112 Z2462 112),Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,(R u100 Z1749 100),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z408 1),Z3950,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),Z1958,(R u64 Z3161 64)⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2269 100),Z3446⟩,⟨⟨Z707,Z4157,Z707,Z707⟩,Z1539,Z2560,Z3632⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3872,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z988 u81 81),(R u100 Z1799 100),(R u120 Z2892 120)⟩,⟨⟨Z466,Z3973,Z466,Z466⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R u64 Z3215 64)⟩,⟨⟨Z566,Z4072,Z566,Z566⟩,(R (R Z1366 u28 28) u59 59),Z2336,Z3493⟩,⟨(R Z773 u80 80),Z1562,(R Z2619 u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1614,(R u120 Z2680 120)⟩,⟨⟨(R Z296 u69 69),Z3915,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1040 u92 92),(R u37 Z1879 37),(R u121 Z2944 121)⟩,⟨⟨Z498,Z4017,Z498,Z498⟩,Z1216,Z2170,Z3327⟩,⟨⟨(R Z644 u5 5),(R Z4101 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),Z2394,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3934,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u57 Z3106 57)⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,(R u57 Z1245 57),(R u112 Z2255 112),Z3412⟩,⟨⟨Z681,Z4141,Z681,Z681⟩,Z1519,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,Z959,(R u100 Z1753 100),Z2796⟩,⟨⟨(R u65 Z437 65),Z3955,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u64 Z3174 64)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2290 37),Z3456⟩,⟨⟨(R Z723 u80 80),(R Z4161 u127 127),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1543,(R Z2567 u58 58),Z3641⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3879,(R u100 Z176 100),(R u100 Z176 100)⟩,Z993,Z1809,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,(R u85 Z1167 85),(R u121 Z2106 121),Z3227⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4077,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1389 u92 92),(R Z2353 u48 48),Z3500⟩,⟨Z778,Z1571,Z2641,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,Z898,(R u64 Z1622 64),(R u120 Z2686 120)⟩,⟨⟨Z308,Z3919,Z308,Z308⟩,(R u21 Z1048 21),(R u101 Z1889 101),(R u121 Z3029 121)⟩,⟨⟨Z502,Z4021,Z502,Z502⟩,(R u120 Z1221 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,(R u85 Z1490 85),Z2401,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z931 u81 81),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z374,(R Z3939 u127 127),Z374,Z374⟩,(R u21 Z1082 21),(R u37 Z1913 37),(R u57 Z3118 57)⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R u121 Z1265 121),(R u112 (R u100 Z2260 100) 112),Z3424⟩,⟨⟨Z690,Z4146,Z690,Z690⟩,Z1527,(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1763,Z2823⟩,⟨⟨(R u65 Z447 65),(R Z3960 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z3194⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2307 101),Z3467⟩,⟨Z742,Z1547,(R Z2592 u122 122),Z3647⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3886,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1011 u28 28),(R u100 Z1853 100),(R u57 Z2925 57)⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,(R u85 Z1171 85),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u64 Z3268 64)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4083,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1393,Z2365,Z3509⟩,⟨Z783,Z1580,Z2645,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,(R (R Z1653 u80 80) u92 92),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,(R u85 Z1060 85),(R u101 Z1894 101),Z3052⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,Z1225,Z2217,Z3359⟩,⟨⟨Z663,Z4122,Z663,Z663⟩,Z1506,(R u112 Z2413 112),Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1730,(R Z2776 u56 56)⟩,⟨⟨(R Z402 u104 104),Z3944,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,(R u121 Z1277 121),(R u100 Z2264 100),Z3434⟩,⟨⟨Z695,Z4151,Z695,Z695⟩,Z1533,Z2545,Z3616⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,Z980,(R Z1788 u36 36),(R u120 Z2838 120)⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,Z1358,(R u101 Z2322 101),Z3475⟩,⟨Z749,Z1557,Z2606,Z3663⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3901,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1016,(R (R u100 Z1866 100) u104 104),(R u121 Z2936 121)⟩,⟨⟨Z480,Z3995,Z480,Z480⟩,Z1188,(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4089,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u21 Z1456 21),(R u112 Z2369 112),Z3519⟩,⟨Z791,Z1587,Z2656,Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
