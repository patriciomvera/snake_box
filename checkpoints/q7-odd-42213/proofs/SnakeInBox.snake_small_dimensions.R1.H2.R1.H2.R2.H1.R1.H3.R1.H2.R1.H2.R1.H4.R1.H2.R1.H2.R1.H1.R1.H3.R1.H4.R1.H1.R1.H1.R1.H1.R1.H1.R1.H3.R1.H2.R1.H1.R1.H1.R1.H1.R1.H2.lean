import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309887) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 1925315) (lf 2214830097) (lf 2214830097)) (lf 12953567392) (lf 6376054815)) (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 12101424440460528091144) (lf 15638012073)) (node (node (lf 46730922074117) (lf 85772107743256) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 5302181903) (lf 16712007896)) (node (node (lf 972865490711134344) (lf 16912449571) (lf 972865490711134344) (lf 972865490711134344)) (lf 170428463505446) (lf 122609976533143) (lf 3522835))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 864779649745649816) (lf 14227955796) (lf 864779649745649816) (lf 864779649745649816)) (lf 46734143692805) (lf 761937)) (node (node (lf 112711552835717) (lf 3342703) (lf 112711552835717) (lf 112711552835717)) (lf 1044928033423917192) (lf 647245) (lf 16980484325)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 5436416017) (lf 14020088513050138345532)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 1117012018962530504) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 1925222) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907840311429) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 1925327) (lf 16040960209)) (node (node (lf 118208171548823) (lf 15771861020) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 14430150867) (lf 1024065)) (node (node (lf 990879889489084564) (lf 116560447045686) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738356211743) (lf 14967070875) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3318163) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 98530627489893313900199942) (lf 57731273498665)) (node (node (lf 12013707411) (lf 9663963152) (lf 12013707411) (lf 12013707411)) (lf 1062946280693858444) (lf 14832771277) (lf 811059)) (node (node (lf 1261025489527668744) (lf 15771877406) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 119311307530389) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 15772155968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325087) (lf 105181121517887267174711324) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 4362346521) (lf 16913031292) (lf 4362346521) (lf 4362346521)) (lf 565315) (lf 14967070935)) (node (node (lf 110512261243017) (lf 3506535) (lf 110512261243017) (lf 110512261243017)) (lf 10920688686960707141640) (lf 114912455614661) (lf 909419)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715618958) (lf 14966989007) (lf 8255135803)) (node (node (lf 50029859676187) (lf 11274838056) (lf 50029859676187) (lf 50029859676187)) (lf 104465887019158) (lf 999917878962077846) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 55531042021381) (lf 1859683)) (node (node (lf 17043571204103) (lf 3506547) (lf 17043571204103) (lf 17043571204103)) (lf 876589) (lf 647235) (lf 16980484269)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 14027432137) (lf 139105000063196)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1117012018828214424) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 16644923512) (lf 99517145063557) (lf 99517145063557)) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 1679437) (lf 16040730801)) (node (node (lf 100615985488019) (lf 92369580261406) (lf 100615985488019) (lf 100615985488019)) (lf 92484965266054652776169490) (lf 14430134419) (lf 3187075)) (node (node (lf 52231030448159) (lf 12214689846) (lf 52231030448159) (lf 52231030448159)) (lf 11732417495893935505438) (lf 6241869909) (lf 3260715))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613383) (lf 113812943986823) (lf 66527500738633)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 13758931085) (lf 2056403)) (node (node (lf 153933775577096) (lf 12080021539) (lf 153933775577096) (lf 153933775577096)) (lf 1387141674136010772) (lf 972894631594852500) (lf 3178761)) (node (node (lf 18144022470681) (lf 13423370312) (lf 18144022470681) (lf 18144022470681)) (lf 12819226783) (lf 139103053717709) (lf 3522869)))) (node (node (node (node (lf 106662426886276) (lf 3227973) (lf 106662426886276) (lf 106662426886276)) (node (lf 88521357598865) (lf 13422608456) (lf 88521357598865) (lf 88521357598865)) (lf 1614019) (lf 14967038111)) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (lf 10920940892388331913224) (lf 119311039013061) (lf 1958123)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 16040714439) (lf 16980598971)) (node (node (lf 10404369013426501156891) (lf 117659019165736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 119311441764505) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 1876069)) (node (node (lf 9961593105863934074886) (lf 3408249) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 876603) (lf 876635) (lf 130307497500845)) (node (node (lf 6641530511650192507012) (lf 10469531676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686289) (lf 941365585509941392) (lf 16040845503)) (node (node (lf 85837127663781805736280084) (lf 12080472116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 6376087635) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 125906229502117) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 7674638256168252850316) (lf 3178881) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 5436448781) (lf 130857723297968)) (node (node (lf 118208171532423) (lf 10603749406) (lf 118208171532423) (lf 118208171532423)) (lf 12550856883) (lf 51132995624981) (lf 3260675)) (node (node (lf 10551960966121102983182) (lf 12885450816) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 106115691372719) (lf 6241820749) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 3195235) (lf 84122371432583) (lf 84122371432583)) (lf 88859811120685952352403462) (lf 963880284776317062) (lf 16712016101)) (node (node (lf 46730922074131) (lf 116557896908816) (lf 46730922074131) (lf 46730922074131)) (lf 4228243471) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 88520954929289) (lf 1597475) (lf 88520954929289) (lf 88520954929289)) (lf 99517749035156) (lf 52232641470535) (lf 3326221)) (node (node (lf 18144022437905) (lf 14362894422) (lf 18144022437905) (lf 18144022437905)) (lf 4362592317) (lf 995415378645057692) (lf 3473719)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 1613893) (lf 778333)) (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289445) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 11215841098488869093392) (lf 1712209) (lf 8389501021)) (node (node (lf 120407194837147) (lf 15771959336) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 136903762026697) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 15772450916) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 13134568226422340206628)) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (lf 1925293) (lf 1794253) (lf 1958095)) (node (node (lf 100615582834835) (lf 117658213859356) (lf 100615582834835) (lf 100615582834835)) (lf 12953460881) (lf 5704933395) (lf 15973728446)) (node (node (lf 121506840682651) (lf 105565330604086) (lf 121506840682651) (lf 121506840682651)) (lf 95509714830349899919622172) (lf 16846135515) (lf 3375401))) (node (node (node (lf 40133315338247) (lf 3490139) (lf 40133315338247) (lf 40133315338247)) (lf 1026915284316102788) (lf 56629748359175) (lf 13208364209366475784230)) (node (node (lf 3422724115) (lf 3342721) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 7315628109) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 88521357615255) (lf 117660629778496) (lf 88521357615255) (lf 88521357615255)) (lf 12953575599) (lf 6241755165) (lf 3260721))) (node (node (node (lf 110511187370119) (lf 3424613) (lf 110511187370119) (lf 110511187370119)) (lf 100067236446375) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 15944596496389) (lf 9664552976) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 7449747535) (lf 16712007896)) (node (node (lf 720660063086346376) (lf 15301640227) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307680295) (lf 188022797295686) (lf 3457297)) (node (node (lf 4362346527) (lf 1597542) (lf 4362346527) (lf 4362346527)) (lf 11806208975238779502624) (lf 1826911) (lf 3162431))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4362346525) (lf 16643981379) (lf 4362346525) (lf 4362346525)) (lf 106115624206496) (lf 6375989279)) (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 12101532526851584983048) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 7449862223) (lf 2056315)) (node (node (lf 972865490711117960) (lf 98967321215016) (lf 972865490711117960) (lf 972865490711117960)) (lf 1396149973036711974) (lf 999917878962176198) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745649808) (lf 15772319828) (lf 864779649745649808) (lf 864779649745649808)) (lf 55530236715013) (lf 761889)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957384) (lf 630851) (lf 15906676941)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 12953460911) (lf 12396576851988690042896) (lf 139105000063196)) (node (node (lf 981871590655615122) (lf 12080144436) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998078618) (lf 977398781112287384) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 16643981414) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182341) (lf 1062977070778040484)) (node (node (lf 44531361882121) (lf 3309947) (lf 44531361882121) (lf 44531361882121)) (lf 3288703013) (lf 1794243) (lf 16040960177)) (node (node (lf 100615582834823) (lf 136349911810076) (lf 100615582834823) (lf 100615582834823)) (lf 3959873587) (lf 14698586323) (lf 991297)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (lf 34638576148511) (lf 16846119067) (lf 3162411))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 98531217785703672605851654) (lf 66527500755017)) (node (node (lf 14161191059) (lf 92368640737296) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 15906513101) (lf 679987)) (node (node (lf 1261025489527668744) (lf 136350046027806) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125460) (lf 121510330671253) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 136352327729216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 105015642808479) (lf 139103053766869) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 116561655005256) (lf 88521357631641) (lf 88521357631641)) (lf 581699) (lf 14967070879)) (node (node (lf 6198790635083801870468) (lf 3539303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929636) (lf 128106595147973) (lf 876643)) (node (node (lf 46732801122309) (lf 100065759117336) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 16040730831) (lf 13946297033705294348346)) (node (node (lf 50029725442067) (lf 13087604776) (lf 50029725442067) (lf 50029725442067)) (lf 100617260679318) (lf 999917328870719638) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 811043) (lf 14362132566) (lf 811043) (lf 811043)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 25840603766799) (lf 3539315) (lf 25840603766799) (lf 25840603766799)) (lf 385059) (lf 745551) (lf 15906480301)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 11879686313) (lf 114912724066449) (lf 16980476124)) (node (node (lf 33537051025429) (lf 117659824472116) (lf 33537051025429) (lf 33537051025429)) (lf 35738221977645) (lf 1794139) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 16912449643) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172895966150788) (lf 57731273252903)) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009381) (lf 5436448837) (lf 15906709681)) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 14698569875) (lf 3195139)) (node (node (lf 52231030431771) (lf 15772074038) (lf 52231030431771) (lf 52231030431771)) (lf 106115691405495) (lf 8389369947) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 118210990497927) (lf 66527500738601)) (node (node (lf 1220629) (lf 9664225296) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 15906611405) (lf 2056371)) (node (node (lf 1261025489527668744) (lf 12214255651) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 99517816152213) (lf 990909030104334484) (lf 3326217)) (node (node (lf 18144022470673) (lf 14227767363) (lf 18144022470673) (lf 18144022470673)) (lf 7084410014100092207262) (lf 121510330736797) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 13422649416) (lf 106113677910169) (lf 106113677910169)) (lf 1630403) (lf 14966972575)) (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 119311039013001) (lf 1925347)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 26941055115281) (lf 13893165199) (lf 2056411)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 136903762043081) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 125907840344261) (lf 55531981545509)) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 1728595) (lf 16779165918)) (node (node (lf 85837127663781805736280076) (lf 15772057652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33538661785629) (lf 6376087579) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 125905692565637) (lf 43435608825863) (lf 108202919607636519910162470)) (node (node (lf 7674638256168252850312) (lf 3211649) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 90673421238059478307602444) (lf 6241755205) (lf 130857723101360)) (node (node (lf 118209782210711) (lf 13087522846) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 51132995510293) (lf 3293443)) (node (node (lf 10551960982613844549658) (lf 13087801408) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 106115691372703) (lf 8389369941) (lf 3178801))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 963883583311200390) (lf 15638241481)) (node (node (lf 29139004465171) (lf 117657408552976) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 1695823) (lf 137454121795762)) (node (node (lf 119307817394327) (lf 13422362659) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 1540282755446358086) (lf 3162383)) (node (node (lf 35736342749209) (lf 15301640259) (lf 35736342749209) (lf 35736342749209)) (lf 4362592305) (lf 1135028616763703452) (lf 3506487)))) (node (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 46734412161093) (lf 6376103969)) (node (node (lf 112710479126669) (lf 3244399) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 8560262138234951729288) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 10201382936) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681342992) (lf 5436465225) (lf 8389500989)) (node (node (lf 102814874558611) (lf 136350717116456) (lf 102814874558611) (lf 102814874558611)) (lf 8254906427) (lf 119311307448473) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (lf 125907571875973) (lf 13134550210374361710628)) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (lf 1925295) (lf 1925325) (lf 1958063)) (node (node (lf 118207768879251) (lf 125354795368476) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 6107619411) (lf 137454927200446)) (node (node (lf 121506840682645) (lf 12214362166) (lf 121506840682645) (lf 121506840682645)) (lf 1564735) (lf 14832853147) (lf 3408169))) (node (node (node (lf 22541666164743) (lf 3277149) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682362613892) (lf 56630687948871) (lf 1908841)) (node (node (lf 5570207763) (lf 83572547584016) (lf 5570207763) (lf 5570207763)) (lf 11611185293) (lf 7315496973) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 125354929586206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 29140480991253) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 122606352326807) (lf 125357211287616) (lf 122606352326807) (lf 122606352326807)) (lf 12953575583) (lf 8389369885) (lf 3326257))) (node (node (node (lf 110512261111943) (lf 3457381) (lf 110512261111943) (lf 110512261111943)) (lf 95668787273862) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 15771762704) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 5436465167) (lf 2040040)) (node (node (lf 7969714099905612644488) (lf 835619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973036711974) (lf 122610110882003) (lf 3522833)) (node (node (lf 18143888220177) (lf 876611) (lf 18143888220177) (lf 18143888220177)) (lf 106115691323553) (lf 6376087639) (lf 3211583))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 16644595832) (lf 35736342700049) (lf 35736342700049)) (lf 106115624206496) (lf 52232909938719)) (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 12101532530700077023240) (lf 1117020815994978472)) (node (node (lf 29139004465157) (lf 10200834072) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 7449731087) (lf 8389615707)) (node (node (lf 17044376608787) (lf 100066832859176) (lf 17044376608787) (lf 17044376608787)) (lf 105015642742935) (lf 999917878962176150) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (lf 55531042086981) (lf 663585)) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915941000) (lf 745549) (lf 15906676909)) (node (node (lf 117108257235077) (lf 86871887822876) (lf 117108257235077) (lf 117108257235077)) (lf 11879702673) (lf 14027448521) (lf 16980590828)) (node (node (lf 981886983818403986) (lf 13087703092) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 1117012018962530456) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 16912449638) (lf 95119098552453) (lf 95119098552453)) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 26940249612297) (lf 3342715) (lf 26940249612297) (lf 26940249612297)) (lf 4094042157) (lf 1925339) (lf 16040927441)) (node (node (lf 118207768879239) (lf 138548935098396) (lf 118207768879239) (lf 118207768879239)) (lf 3691405331) (lf 14295916691) (lf 211114555015232)) (node (node (lf 990879889489035404) (lf 125356540198966) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638307647519) (lf 9224371956933029675162) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546759) (lf 98531217821735768159698950) (lf 66527500754985)) (node (node (lf 10403111059) (lf 98965710602256) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 153933775577108) (lf 138549069316126) (lf 153933775577108) (lf 153933775577108)) (lf 1387137825643986964) (lf 990910679573217476) (lf 3490055)) (node (node (lf 8191210140077751713934) (lf 138551351017536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819292335) (lf 121510733455517) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 88521357631633) (lf 117661166649416) (lf 88521357631633) (lf 88521357631633)) (lf 680003) (lf 14967038159)) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940888539839889416) (lf 119311039013063) (lf 1007723)) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 14027448463) (lf 2072827)) (node (node (lf 50029859659795) (lf 109962437656616) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 119311441764553) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (lf 483375) (lf 876623) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 14027432081) (lf 16846282975)) (node (node (lf 33537050976269) (lf 125356405981236) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 6376104027) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 16913358972) (lf 125905424130181) (lf 125905424130181)) (lf 1630279) (lf 56631493189671)) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234853) (lf 6241787981) (lf 15906513073)) (node (node (lf 118209782145171) (lf 100066161770526) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 52231030431759) (lf 136351656640566) (lf 52231030431759) (lf 52231030431759)) (lf 106115691405471) (lf 68725718605909) (lf 3326251))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540137479) (lf 118211393151111) (lf 57731139051561)) (node (node (lf 15944596496403) (lf 13087408144) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 14832738445) (lf 1859795)) (node (node (lf 88520954929301) (lf 12885426211) (lf 88520954929301) (lf 88520954929301)) (lf 12148162724) (lf 990910679573102740) (lf 3178765)) (node (node (lf 35736342749213) (lf 14228676692) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 139103053717661) (lf 3408183)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 15772221512) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 1004422578034032798)) (node (node (lf 9887797121270329483268) (lf 3342701) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402149) (lf 8560262142083443769540) (lf 2056427)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 16040845519) (lf 2056379)) (node (node (lf 87421711769747) (lf 11275124776) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 119311441666201) (lf 3277083))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 15301656676) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (lf 1433773) (lf 1695949) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 109961632350236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460905) (lf 5839167571) (lf 16779165886)) (node (node (lf 85837127663781805736230924) (lf 136351522422836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810925) (lf 104576584825608357357961242) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229436549) (lf 56630687899719) (lf 13208337187768711561254)) (node (node (lf 7674638256168252833928) (lf 3244417) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 7315497029) (lf 130857454665904)) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (lf 12550824083) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 86441664369572614550798350) (lf 109964048269376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12953575607) (lf 6241820701) (lf 3211569))) (node (node (node (lf 110510650499207) (lf 3375461) (lf 110510650499207) (lf 110510650499207)) (lf 96218610196615) (lf 1646665) (lf 15638241449)) (node (node (lf 46731190509587) (lf 125353990062096) (lf 46731190509587) (lf 46731190509587)) (lf 7449468943) (lf 5436465223) (lf 2039929)) (node (node (lf 88520954912905) (lf 14227767331) (lf 88520954912905) (lf 88520954912905)) (lf 12148048020) (lf 188022797295698) (lf 3211535)) (node (node (lf 2214846489) (lf 15302418532) (lf 2214846489) (lf 2214846489)) (lf 4362592289) (lf 1135028616763637916) (lf 3522871)))) (node (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 125358553464916) (lf 106113677861009) (lf 106113677861009)) (lf 55530505183301) (lf 778321)) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957412) (lf 8560262142083443769480) (lf 13429720636300764741676)) (node (node (lf 86321931657349) (lf 10201423896) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 5436448841) (lf 8389369917)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 12819325107) (lf 136903762026649) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 927837191354318991) (lf 3195259) (lf 927837191354318991) (lf 927837191354318991)) (lf 1925307) (lf 1695939) (lf 16040714415)) (node (node (lf 87421443301511) (lf 10469818396) (lf 87421443301511) (lf 87421443301511)) (lf 3691421747) (lf 5839151123) (lf 1024121)) (node (node (lf 121506840682637) (lf 13087719478) (lf 121506840682637) (lf 121506840682637)) (lf 35738356244535) (lf 14967070931) (lf 3457321))) (node (node (node (lf 40133852209159) (lf 3162463) (lf 40133852209159) (lf 40133852209159)) (lf 1026919682631049348) (lf 56630151012359) (lf 66527500755045)) (node (node (lf 10109185075051814354963) (lf 85771570872336) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 15906218149) (lf 100344827939109294114897932) (lf 1007667)) (node (node (lf 1253401) (lf 10604036126) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 105014031999119) (lf 12885737536) (lf 105014031999119) (lf 105014031999119)) (lf 105015911309471) (lf 68725718556749) (lf 3277107))) (node (node (node (lf 110510650499205) (lf 3506533) (lf 110510650499205) (lf 110510650499205)) (lf 100067236438150) (lf 44535120437257) (lf 16712016073)) (node (node (lf 46731190542357) (lf 136349106503696) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 6375989319) (lf 2040024)) (node (node (lf 972865490711134356) (lf 1925155) (lf 972865490711134356) (lf 972865490711134356)) (lf 170428463505458) (lf 122610110881943) (lf 3358995)) (node (node (lf 35736342732825) (lf 1925187) (lf 35736342732825) (lf 35736342732825)) (lf 106115624206496) (lf 6376087583) (lf 3244351))))) (node (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 16912449603) (lf 2214797329) (lf 2214797329)) (lf 12953452704) (lf 12913148743045081579550)) (node (node (lf 110512261177481) (lf 3457383) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 12101532530700077006856) (lf 893035)) (node (node (lf 46731190509573) (lf 92369177608216) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 14027448519) (lf 8389615675)) (node (node (lf 32437673631771) (lf 105564391079976) (lf 32437673631771) (lf 32437673631771)) (lf 104465887019174) (lf 972895731106496662) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 138552693194836) (lf 319523) (lf 319523)) (lf 46734412128261) (lf 1585318752055590944)) (node (node (lf 918828892453707908) (lf 3391859) (lf 918828892453707908) (lf 918828892453707908)) (lf 483373) (lf 876621) (lf 16980484301)) (node (node (lf 117110136316053) (lf 10469269532) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 14027448465) (lf 16980590812)) (node (node (lf 981886983952621714) (lf 109963242962996) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 1117012018962432152) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 16643981419) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702989) (lf 1053962173398220994) (lf 16040927409)) (node (node (lf 118209782161559) (lf 10603487262) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 14698602707) (lf 3162371)) (node (node (lf 1302559) (lf 12214648886) (lf 1302559) (lf 1302559)) (lf 11732417495893935570990) (lf 1810525) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 118211393167559) (lf 57731273269289)) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (lf 3288719375) (lf 15906480325) (lf 2056419)) (node (node (lf 153933305774088) (lf 11274616867) (lf 153933305774088) (lf 153933305774088)) (lf 11363464594523139899412) (lf 990910679573217428) (lf 3522823)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 12819292319) (lf 139103053766813) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 125357748158536) (lf 106113677910173) (lf 106113677910173)) (lf 811075) (lf 122609976598687)) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331929608) (lf 128106595147913) (lf 1941739)) (node (node (lf 83418980840616371454885892) (lf 10201096216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 26941189333009) (lf 14966972615) (lf 16980599003)) (node (node (lf 50031738740763) (lf 116559507521576) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 136903762043093) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 97926681115943859833552900) (lf 128658163130562)) (node (node (lf 43432789794823) (lf 3375481) (lf 43432789794823) (lf 43432789794823)) (lf 876591) (lf 745539) (lf 139104127590573)) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (lf 12953460909) (lf 14027399313) (lf 16846151871)) (node (node (lf 85837127537679366701088780) (lf 12080431156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311925) (lf 8255152219) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 138555109113976) (lf 99517413499013) (lf 99517413499013)) (lf 47834058006599) (lf 13208364209916567371846)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 7315529805) (lf 130857723298000)) (node (node (lf 100615985488007) (lf 105563719991326) (lf 100615985488007) (lf 100615985488007)) (lf 12148170899) (lf 1744981) (lf 3252619)) (node (node (lf 10551816850933027127310) (lf 138550679928886) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12953575611) (lf 68725718605853) (lf 3391789))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811084653856798556166) (lf 927851487757353094) (lf 66527500509225)) (node (node (lf 29138736029715) (lf 109960827043856) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 15906480269) (lf 1859763)) (node (node (lf 119307280507029) (lf 548899) (lf 119307280507029) (lf 119307280507029)) (lf 12148162708) (lf 1761367) (lf 3244301)) (node (node (lf 2214846493) (lf 14362001475) (lf 2214846493) (lf 2214846493)) (lf 35738356260897) (lf 139103053652125) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 1859779) (lf 6376104017)) (node (node (lf 86321394720901) (lf 3162479) (lf 86321394720901) (lf 86321394720901)) (lf 97318121808009) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 99516339626131) (lf 117657945423896) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681343016) (lf 14966972559) (lf 2072701)) (node (node (lf 102815008792731) (lf 11275165736) (lf 102815008792731) (lf 102815008792731)) (lf 8254890043) (lf 136903762043033) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969221) (lf 15301697636) (lf 55528088969221) (lf 55528088969221)) (lf 125908377215173) (lf 13134568226422340206660)) (node (node (lf 96216999387271) (lf 3506553) (lf 96216999387271) (lf 96216999387271)) (lf 1532077) (lf 1679555) (lf 1648378493627121710)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (lf 11879653521) (lf 6107603027) (lf 16779034814)) (node (node (lf 88521223397525) (lf 138550545711156) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810909) (lf 14967087323) (lf 3211559))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 47833655336967) (lf 13208364209916567142438)) (node (node (lf 1812111379) (lf 3309953) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 5167947789) (lf 129757943038128)) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598330101906) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 10551960982613844549646) (lf 116561118134336) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 106115691307167) (lf 8389369933) (lf 3244337))) (node (node (node (lf 92919001325703) (lf 3391845) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 46732801122323) (lf 9664512016) (lf 46732801122323) (lf 46732801122323)) (lf 91277957943850287122137102) (lf 6376005711) (lf 25233924200)) (node (node (lf 119307817394325) (lf 14362001443) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 188022327492678) (lf 3293455)) (node (node (lf 2214846481) (lf 835651) (lf 2214846481) (lf 2214846481)) (lf 4362575921) (lf 1135028616360984732) (lf 3277117)))) (node (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 725166411895472272) (lf 14227914836) (lf 725166411895472272) (lf 725166411895472272)) (lf 55531042054213) (lf 778273)) (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 13429788191944845393964)) (node (node (lf 99516339658901) (lf 15771828248) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 5436448785) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 100067638165556) (lf 120409073901723) (lf 120409073901723)) (lf 16845889723) (lf 136903761928345) (lf 3490077))) (node (node (node (lf 9666409167489381498887) (lf 3375445) (lf 9666409167489381498887) (lf 9666409167489381498887)) (node (lf 88255274378863047984037892) (lf 876646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111747289221) (lf 130307497681061)) (node (node (lf 927837191354310790) (lf 3219847) (lf 927837191354310790) (lf 927837191354310790)) (lf 128655344124076) (lf 1794255) (lf 16040960233)) (node (node (lf 100615985504407) (lf 10469859356) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 6107586579) (lf 8389599297)) (node (node (lf 720662262378037388) (lf 109963377180726) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356211759) (lf 16846151899) (lf 3506473))) (node (node (node (lf 40134925950983) (lf 3277151) (lf 40134925950983) (lf 40134925950983)) (lf 1368103) (lf 56630687883271) (lf 57731273498697)) (node (node (lf 10134659219) (lf 86871082516496) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 14027432133) (lf 811091)) (node (node (lf 18143619751945) (lf 10604077086) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 121510599237843) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 12885778496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819325111) (lf 68725718556701) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 12101532530700077023300) (lf 16712016041)) (node (node (lf 29138736029701) (lf 138548129792016) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 7449731143) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 16643981347) (lf 972861642219094152) (lf 972861642219094152)) (lf 170427993702438) (lf 119311441649815) (lf 3490067)) (node (node (lf 2214830105) (lf 1597547) (lf 2214830105) (lf 2214830105)) (lf 12953567408) (lf 6376054863) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca385c68d0e15 0x17fc2b94a5188aa 0x17b44a14a5388b6 0x295e1a5838894ab) (w 0x4a452cc24906e9 0x297629a857494b7 0x297e1e783d9057d 0x15e2530c8c910ed)) (q (w 0x298e3c387631096 0x299e3008a6582d2 0x15e2534c4e90149 0x40c1b14a6b8c02) (w 0x160a537c33d14db 0x233c4254a718c1a 0x15e453ac81d14e7 0x1154333848314ef))) (q (q (w 0x1954370837e94f3 0x1d7c44387f314f7 0x15e442788510eba 0x1d7622a866704ce) (w 0x1e1c53ec8cf0fd5 0xcf40b2837d14ff 0x231a541c1031503 0x2e406748c79192)) (q (w 0x1cca05cc4c7014e 0xc42234a858dd2 0x1c8c2b285670d42 0x1e1a543c5430e1e) (w 0x2a2e2ba8a8994e6 0xdf2546c6e30ae9 0x1c343914a8f867a 0x2a4e29a85569523)))) (q (q (q (w 0x15a254ac1410b09 0xd8a54bc12f0872 0x1b8c1d68a9981f6 0xf341eb82be9537) (w 0xf5e1098180879b 0x26a254ec62b0c9d 0x2a7e4da89a70b32 0x278c4ea859913ad)) (q (w 0x16742cf8a0a9543 0x285c2cd8a249547 0x166448a4aa59546 0x2a9e55289211226) (w 0x1c9a3cdc8c90f35 0x49c2b34aa98e1a 0x212c467883e9557 0x1f8c459879c955b))) (q (q (w 0x2a421afc35f036a 0x27944ed87e38d42 0x2ac64678862955f 0x22963b188a50dc9) (w 0x1cda559c46b00a9 0x2ade3088ab587b6 0x2ae644388a3109d 0xe3255dca7d0fbd)) (q (w 0x1a0c3804abd87ce 0x2b0636f863a957f 0x2102561c3e70711 0x2b1e4328ac59192) (w 0x244c48c86771241 0x2b2e35086409593 0x2b364ea859b13ad 0x212a567c67b0c81))))) (q (q (q (q (w 0x21b44354ab19562 0x1d643f0836490d7 0x2b4e459884295a3 0x2b560da855b0f3a) (w 0x1574563cac70c4d 0x2b66218856495af 0x162256dc70d0e49 0x2b7e3088add88d6)) (q (w 0x90c1258a39057d 0x26fc2cd89c095c3 0x2b9653e880695c7 0xafa573c67d0e01) (w 0x1a9c5484ae9864e 0xbc4176837a95d7 0x2bb6218856c85db 0xdea577c335080d))) (q (q (w 0xcf41b24af18fd6 0x26d40938a2495e7 0x2bde375872495eb 0x20c23afc75f0f3d) (w 0xacc25987cb10c2 0x1a4435d82be8f3f 0x2bee37e8a1695f3 0xdba57ec2770715)) (q (w 0x2c0608d8aff869e 0x42581c33507fd 0x90c1ba4b0588d6 0x1d6c421855c960f) (w 0x6be2ea81af0f3a 0x84c3adc3db0809 0xacc3ab87cc8f3b 0x210e2a085668f9b)))) (q (q (q (w 0xe32584caa91289 0x297c1ff4b0b84ee 0x18ea587c243161b 0x1c4415f4b118dc2) (w 0x2a563088a949627 0x127258ac5ed0acd 0xafa58bc49b09be 0x23243f04b1985aa)) (q (w 0x281650280109637 0x1f9a575c5ef15d5 0xd9458ec84710da 0x2c8619e8b1f8ab2) (w 0x2c8e2ca859f1461 0x2c8c50b85971419 0x21ec45188449647 0x2c9e31d8559164b))) (q (q (w 0xe32594c5ed1551 0xf7c15f4b2b84e6 0xd9c371855a87bf 0x2cbe4368846965b) (w 0x2c12598c5d31245 0xcd41524b058826 0x2cd634b872a9667 0x220259bcac51161)) (q (w 0x2cee43a8b39919e 0x195259ec6f10715 0x171c3934b3f9676 0x2d0e37185589683) (w 0x17123e5c7cb0565 0xa920cec54b033a 0x90c152454b8656 0xcd42024b45864e)))))) (q (q (q (q (q (w 0x1aa419586d6968f 0x86408f81829693 0x254e4a980109697 0xdba5a6c5db0369) (w 0xcd41514b4f8696 0x8642034b518d02 0x2d5645988ca96a7 0xff2576c5eb15d9)) (q (w 0x4740c14b5785f2 0x2d6e21b864496b3 0x10c45aec529093d 0x2d862cc86fe96bf) (w 0x240a5b1c6e306c5 0x22cc4104b6583f2 0x1cca5b3c8671043 0x22cc3f74b698e1a))) (q (q (w 0x2dae17c86d48fdf 0x1d325b6c06911b5 0xc3e38b6f915a 0xc5b7882c96e3) (w 0x841464b6f8966 0x2dd619e836096e7 0xdc25bbc8ad1059 0x232440f4b798696)) (q (w 0xcf41bd4b7b9082 0x2dfe11a863a96fb 0x20a23aac7570ea9 0x1d5e259876d1176) (w 0x21dc2aa86df0c6d 0x21423acc7591082 0x21063f9876d90da 0xa2a43bc11715fd)))) (q (q (q (w 0xd4415f4aff846a 0x2e0e38786f29703 0x2e162ea81090aad 0x2e1e11a866d0c75) (w 0x27525c4c3cb0801 0x19025c5c9db083e 0xb643674b8d8d46 0x163c37c4b8f8daa)) (q (w 0x2e4e42085789723 0x1ace3678b8f0d65 0xafa5cac74113ad 0x21041bf4b978e2a) (w 0x209643688249733 0x101a3c8c7610f21 0x107c2aa4b9b841e 0x2e7e07e892a973b))) (q (q (w 0x1002465cad31195 0x1d340014ad3841e 0x1d8c578474d8e9e 0x15745bd84808e9f) (w 0x2e863c4816a95e3 0x2e8e17f82f907fd 0x155a367c5310d9d 0x2e9e1b28ba58dc6)) (q (w 0x5a25d4c66d0905 0x1ac5d44bab80ca 0x269c20f89ac9753 0x2ebe3e688a0975b) (w 0x2ec64e2841f137d 0x2ece494806b1269 0xdb2224c0330891 0xe7c3794bb58696))))) (q (q (q (q (w 0x1f063b087c0976f 0x1fa23fac7610fe9 0x2dc415947618ec2 0x2dc61288bb48fd3) (w 0x120a3e3c7c70565 0x20b42594bb980d6 0x1f844648788905b 0x2eee53087ba8fc3)) (q (w 0xd925dec02f06dd 0x228c4114bbf8206 0x2e7a5e0c78d1047 0xcec1b94b9f8206) (w 0x1ac03388e29787 0x2f1e3578642978b 0x2f2610481ff125d 0x1e225e5ca7f02d1))) (q (q (w 0x1d1c0014bcd958a 0x17542ab47478e92 0x1ef25e7c9450e93 0x2f463c687bd9146) (w 0x15da5e9c5f90e71 0x2f5629a81651512 0x25925ebcb990aed 0x1d845df4bd987ce)) (q (w 0x2e5e34a8b9697b7 0x2f762ab8bcd02c9 0x2efa5efcbcd0aad 0xff25f0c2250452) (w 0x7d45334be3842a 0x1e2e459878a94cf 0xe025f2c3510745 0x8b41444be78782)))) (q (q (q (w 0x2fa638687348513 0x24b25f5c3bb0701 0x1f841b24bed8baa 0xdfa5f8c16b17df) (w 0x1b8c1bf4bf3867a 0x2fde221864497eb 0x5a25fcc6e30aed 0x3fc0b54bfb80d6)) (q (w 0x8d4336828c97fb 0x1d8c3f5837e97ff 0x1fae04c80d08ec7 0x5a2600c06b14c9) (w 0xcc40684c039782 0x301e221856c980b 0x30264aa806b1291 0x1bca605c06b17fd))) (q (q (w 0x18f2606c54506a6 0x1ee2607c86d10fa 0x165c37c4c11919e 0x30561e08b7c9827) (w 0x15da60bc5410b09 0xd8a420c3831082 0x1f041454c199576 0x30762a085689837)) (q (w 0x18e260fc8cf10e9 0x308e1b28c218dc2 0x309636a84e30da1 0x5aa180c301017d) (w 0xb5412c4c2797a2 0x15dc36f864e9853 0x30b607e892c9857 0x1bea617c5df1525))))))) (q (q (q (q (q (q (w 0x1abc52f4c318ce2 0x30ce38687250802 0x1004203832d14bd 0x30de5448162986b) (w 0x1e7a61cc5df0aad 0x58a61dc1870312 0x2dec2434c3d979a 0x21e65aa887896f7)) (q (w 0x2d561a58bbd1769 0x28125decac10ab1 0x31060278c3f829a 0x310e52e8aad0aad) (w 0x3116035806511dd 0x58a623c32f080d 0x22fc4074bdf97be 0x312633b86fe901f))) (q (q (w 0xdb2625cab90aed 0x313615b834d04b2 0x313e2428bc102c5 0x314602880530715) (w 0x2ed406f802f1409 0x1952629c34b06de 0x29d42414c558dbe 0x2a4c556857698af)) (q (w 0xdc262cc53508aa 0x316e0918183004e 0x1b8443688890ca9 0x177c596485190a2) (w 0xafa596c109076e 0x101c19783231712 0x15dc428884098bb 0x156c46587209083)))) (q (q (q (w 0x232e33e8a1490a3 0x18da62fc86d10f9 0x1a5c3924c61964a 0x319633889c498c7) (w 0x1004203832f0799 0x221e451888698cf 0x282a440cc111101 0x2ac61d4c118cfa)) (q (w 0x2a405587e898d3 0x74c0eb8187030a 0x303c4234c6b83d6 0x21143f28b2c981f) (w 0x31b6451887a965b 0x31be0c0802502f9 0xdba638c5c70ad9 0x3ac3938c738dd6))) (q (q (w 0x31d62aa85590b8e 0x8b43758c630c79 0xd9a63bc37506de 0x2e1c43686e10fce) (w 0x228c2aa887b108e 0x107c59685df0212 0x31542bb4847846a 0x15e453988ae90f7)) (q (w 0x2e1e1e582be965b 0xe1a63cc1970745 0x9c1ba4c7b87aa 0x19945084c7d804a) (w 0x1a843924c7f8cde 0x320e3928a4c9903 0x15dc31d8c1f1095 0x212e3158455083e))))) (q (q (q (q (w 0x2c6260fc0eb06e9 0x30e44a14b1985f6 0x2c62642c0eb023e 0x101c1b78375069a) (w 0x32260938568990f 0xdb2645c6e70e69 0x1bbc1b84c8d8dde 0x32462a08c88991f)) (q (w 0x29a17ec2fd0e69 0x1d5400144ef89de 0x324e1338a428eab 0xe1a64ac069090d) (w 0x34a5abc3d116ae 0x1aec13d4c97816a 0xf7e1f283de9933 0x1cd264dc25506e1))) (q (q (w 0xc0c1c34c9d8d6a 0x1c341f28735193f 0x295c17f838a9943 0x1c4415f8ca38696) (w 0x329e3158650994b 0x32a6003800502b5 0x295a655c2f90719 0x18ac32a4cad87be)) (q (w 0x295a658c455195f 0x2e5c39a4cb387aa 0x317e62f878e996b 0x32a65bcc3d0ab9) (w 0x1bca65cc0450096 0x13c1c34cbb81c6 0x22164598884997b 0x1cd2459c1091871)))) (q (q (q (w 0x32ac2024cbf8dd6 0x14d46214cab87a2 0x330653a84849887 0x1ea2661c0290ad1) (w 0x303c2aa47a99016 0x1cdc35d8b96981f 0xeec39b4cc58e72 0x12cc5bb8810998f)) (q (w 0x4fc5614b77885a 0x1b9c3234cc98696 0xafc1f087369997 0x1a3c3924ccd972e) (w 0x10041b78c870dd6 0x286420f8a3c990f 0xd2c1a7815a999f 0xac16d825882b7))) (q (q (w 0x29a60168a6899a3 0x11ca180c04b0601 0x104c23744738826 0x18be20b862e88df) (w 0x112a2a6c4150a99 0x1044222444b8822 0x111e2088446888b 0x1122238c41308e1)) (q (w 0x164464844498822 0x334e08f836e9923 0x1a7234fc6870d3d 0x89c138469d8d0e) (w 0x9be113826e84e3 0x10ba1a4c2290691 0x1024216442f8812 0x11862058460885b)))))) (q (q (q (q (q (w 0x118a232c40b08c9 0x89411e44638816 0x1ade34486b6847b 0x18b2215c4090855) (w 0x89411f462d8d16 0x9061128240847f 0x32c256fc15115bd 0x130c5434cb18cbe)) (q (w 0x2e600680b8950f 0xa3a9c7530005 0x1d44001474b8e96 0x1d463b2803e8007) (w 0x37201fc767007d 0x1dfc06e47658efa 0x3763c080dc8ecf 0xaca3bec7c30565))) (q (q (w 0x1f24159477f8f8a 0xb4e3e782d28567 0xd2217bc7d105ed 0x20a425943498fba) (w 0x1f0e41584b28f03 0x12ca3e2c82f0965 0x20cc25947c99062 0x137641a84dc8967)) (q (w 0x16d23e7c8550b69 0x21642da47d190ae 0x1f76438862c8b6b 0x1b92316c8730c59) (w 0x22ac3724829914e 0x1b9645486e49057 0x1c2a417c8c10e15 0x22f43854831918a)))) (q (q (q (w 0x1c2e461870a9067 0x1d923d1c8cf0f45 0x233c3e74765919e 0xb4e46482d28f9f) (w 0x20a23e8c8c90fa1 0x228c3bc48299192 0x1e3e436878e8ef3 0x1d423d3c86d0f4d)) (q (w 0x21b43b3475190da 0x137643684dc8ecf 0x1e822dac86d0b69 0x202c3bd47a19016) (w 0xfe405803e8ef7 0x1fe206ec80b01b9 0x22ec3b947f99176 0x202e45d885c8ee7))) (q (q (w 0x1df241ac8bb112d 0x22ec3c0477d9176 0x1eb645f87ac8f03 0x1d2a42ac8bf111d) (w 0x22fc3bf474b917e 0x1f0e45f87c28eff 0x20ca3eec8bf0fb9 0x22b43d74833917e)) (q (w 0x204645688108f5f 0x1ec240cc8ad1031 0x22743ec47b1913a 0xe44e80028fb3) (w 0x1f12159c89d0565 0x21843bb47c5913a 0x1e5e43087968eef 0x1d4a409c8611025))))) (q (q (q (q (w 0x21843e4475390c2 0x200e40288028f93 0x1e623dac8050f69 0x20143b54799900a) (w 0x1dc640287708ed7 0x423edc8050fb5 0x12f400848059402 0x105620a8010897b)) (q (w 0x42208c4110021 0x27fc008485792e2 0x104e209801090b3 0x4220bc4170021) (w 0x130c00844b7896e 0x21764c580108987 0x42430c9f50021 0x27b4008486d93d2))) (q (q (w 0x21ce4e9801090e3 0x42447ca090021 0x26f4008489793e2 0x228e4fc8010913b) (w 0x42453c9110021 0x23b400848a9934a 0x4649980109157 0x131a007c00f098d)) (q (w 0x3426340098012 0x131e115862c801b 0x2a1a316c22b0fb9 0xedc42347dd8972) (w 0x2e600280b8908f 0x308a425c65f1095 0x2b941fc48ad846a 0x18f245dc3c1151e)))) (q (q (q (w 0x2c441b048bd846a 0x10dc24f48bf846a 0x298445f48c18ce6 0x3c50248bf9636) (w 0x230e5248009001a 0x23160a181390821 0x23260a181391409 0xdf2467c3c106f9)) (q (w 0xd3c1b848ed8fea 0xf7c1c449118496 0x25c620c85689267 0x1a1c16484d50f3d) (w 0xfaa4c5c6390c76 0x1c345b48737060e 0x14f422b874c934b 0xdc24dec5750af2))) (q (q (w 0x26fa4e9c34b0492 0x75a4f4c9550782 0x75c05681d318d2 0x22ee1d688ba815b) (w 0x27b619e8c19151d 0xf6c20049f18782 0x1f94636863893eb 0x27fe2f6872a93f3)) (q (w 0xd34500c02f06d9 0x20342154a09989a 0xdd466881c4950f 0x14e429b8b6e95cb) (w 0x3066610837c9623 0x1572611c0fd0ab9 0x3f465b4bcd979a 0x8b431d4c4d8baa)))))))) (q (q (q (q (q (q (q (w 0x155407586df06ea 0x31a65628a610aba 0x2c6c5628b4306c5 0x1c9c16c8b129687) (w 0x163c37e4b138e56 0x98c13487e899ab 0x3366386873699af 0xdbc01782dd04b1)) (q (w 0x1cac39386eb06da 0xd34504836e99b7 0xcb419082be9413 0xa4402b80d48643) (w 0xcb613f822d19a2 0x329a668c0f902d5 0xd3463c4cdd84ce 0x1ad42fc873298f3))) (q (q (w 0x89c112828a99bf 0x15240a580e899c3 0x65608b8195069e 0x338e524832111f9) (w 0x24b2672c79102d1 0x592673c8e70436 0x16c3aa4ce981e2 0x33ae674816900c2)) (q (w 0xe22676c34506f9 0xd2c677c15307a6 0x33ce2e4855499e3 0x2b6a67ac5c71669) (w 0x18cc4144cf78d2e 0xf541ed894c8c67 0x33ee1ed896299f3 0x145467ec6091185)))) (q (q (q (w 0xdf267fcbe919b2 0x29f42ab8d018dc6 0x5943c48787158a 0x3ac11683729a07) (w 0x341e38887269a0b 0x3362684c0b50821 0x1e12685c61107b6 0x8dc21547858006)) (q (w 0x592686c6370c72 0xd2c1b78d0f81d6 0x23a4106892e9a23 0xdcc01984469a27) (w 0x15ac375858d09ce 0x4b4393872b0ace 0x59268ac5410bda 0x99c32a4d1781da))) (q (q (w 0x17b409685669a33 0x347627587269a37 0x347e3868adb19fe 0x230a690c46714e1) (w 0x2b6c39384eb0bc6 0x17a456c4d238e1a 0x3496076875295b3 0x24006800f10e5)) (q (w 0x89c114837e9a4f 0x121a695c7f51a53 0xdfa696c06b083e 0x1f406a4d2f84ca) (w 0x1d464b4d31812e 0x34ce04c80ca992f 0x25e269ac05b02d1 0x34de112822b0c72))))) (q (q (q (q (w 0x1d3269cc0fd02c9 0x1ffa69dc10101e2 0x1ffe1c983c90566 0x34f62268a9d1489) (w 0x111a69fc3bb0805 0x7142b584e9005a 0x16342b344e9825a 0x27546a1c12d1a83)) (q (w 0x16226a2c541125e 0x55461f460f8c1e 0x10342048554987f 0x34c464b888e9a8f) (w 0x259447f81950a5e 0x1aa456d4c97928a 0x1b4a6a5ca5f1a93 0x297c66c4d4d8d6a))) (q (q (w 0x5aa6a7cadb0d52 0x1e4469a4d5181d6 0x35563548a5e9aa7 0x325a6abc3e719b1) (w 0x79c0ff81f5040e 0x1a7c42a87d4992f 0x356616484cf0636 0x356e3c0888d0d3d)) (q (w 0x10ac17180610519 0x224c3ed88130636 0x18d426a869f112a 0x1a1c6ad46358592) (w 0x345668a89568fb7 0x1aa46adc3cd0805 0x357e3be87d29abb 0x7c31e4d618636)))) (q (q (q (w 0x148c3c088369ac7 0x1f0c2078d0c9acb 0x203e2918839101e 0x205241cc2c90d3d) (w 0x102400f842b0eaa 0x15042c685849a1b 0x5a4142837e9acf 0x353a6b4c7910fea)) (q (w 0x10245d44d6b9396 0x8b45e14d6d8816 0x298431c88291787 0x35c634586389adf) (w 0x1c341a5862f0de5 0x275c4f089b90a82 0x1ad466e89dc9ae7 0xf541ff4d7596d2))) (q (q (w 0x35e667c83fc9aef 0x35ee17282e30701 0xa326bec2e506f5 0x148a6bfc227044a) (w 0x1d626c0c537173a 0x1d6a6c1c699084a 0x2fec291475b842a 0x43a41bc781106e)) (q (w 0x18444a7410f8f0a 0x3616678895c8f0b 0x361e31c828702d1 0x36144f28d57129d) (w 0xb8c6534d85938e 0xd0c6b44d8985d2 0x35d44f24d8b9ac2 0x184080816a9aeb)))))) (q (q (q (q (q (w 0x363e6bd8d8a9b1b 0x18e46c8cc6d1169 0x2c426c9c62b0dee 0x351c2ab855d084a) (w 0x109463488b09b2b 0x365407887550966 0x22c45628d471b1a 0x365645c87911a6a)) (q (w 0x365e4ef8d771391 0xc2c6cb8d950ded 0x10940788b6e9b2b 0x34d46a385550aae) (w 0x22c43c88ac51b1a 0xabc4c54d979172 0xd0c6a382871b2e 0x29840b486e10dc6))) (q (q (w 0x22c43c88d69158a 0x36566ca86f71172 0x25f44c08d4f12d9 0x20e41408d929b2f) (w 0x181c35b84a5194e 0x1bdc4578b391b12 0x3666281864e8503 0x202c41a828109fa)) (q (w 0xc6c3ea87d310aa 0x1bdc4578b391b12 0x35ec18d42818c56 0x1fd4303885f0fb2) (w 0x1fd46bd46079172 0x362a3ecc6f71172 0x22e430387d90962 0x12b46c744b18dee)))) (q (q (q (w 0x1bdc45c87f50962 0x17e46cb82811b0a 0x18e43708d688503 0x1bdc45c88b114c2) (w 0xb241618d931b0a 0x2792140c5f90502 0xeec1ff44ad9ae6 0x1dcc06b80b1039e)) (q (w 0xc6c3ea87d30e96 0x271a0e7cd970616 0x73c6c484b19aee 0xc2c0b2816900c2) (w 0x1e443d48b391a6a 0x73e37b88b9115e 0x12c2303cd771375 0x73c16482c31b26))) (q (q (w 0x73e18584ad0c0e 0xa1c31d86350c71 0x29840b486e100d6 0x22c43c887c11ad2) (w 0x36540e786f71172 0x187c14085fd0c06 0x1d0c39e85f91b2e 0x1bdc67288b8839f)) (q (w 0x1bda256c0650503 0x22dc37b44b19162 0x12b40e746078f1e 0x184439b41cf8c3e) (w 0x26e431ac70d07ce 0x35e23b9c9e5129e 0x35646c347d983ce 0x2ce44358d890c4e))))) (q (q (q (q (w 0x22bc45b879114c2 0x18ac37b88b91162 0x1dcc3ec8d851017 0x18444ae48558616) (w 0x1dcc3ec88551016 0x1dcc3ec84ad0616 0x1d343eb47d98616 0x259468a89249017)) (q (w 0x2fd242ac40307b6 0xa160b38557050a 0xb2416183c91831 0x1ff43eb831b054e) (w 0x34ec142485f9af6 0x2f2459489d69833 0x7fc0f3885513ca 0xf243fc87d290ab))) (q (q (w 0xdfc16183430636 0x57c1328381051a 0x35ec42f82851832 0x81c69588551a8e) (w 0x1f043c887f50616 0x1b846ac863882bf 0x5a46b48d7b050e 0x2592142c7910fea)) (q (w 0x132c21548558c22 0x18f4267883890bf 0x1d54448881510be 0x1b746b74c198e9a) (w 0xa1268ac6e30dc2 0x22c45308ac502be 0x1d0c39e86f71172 0xaac6ac8d369a57)))) (q (q (q (w 0x2b6c3478d548557 0xf226aaccd91a77 0x18ac31b4d6f8736 0x189c5d58d2a9ae7) (w 0x2b14530886b02be 0x22e445888b70f22 0x1cf43a187d90dee 0xf1c0c981d482bf)) (q (w 0x148c15384ab09f6 0x1d64265841f0636 0x12946c043c79ab2 0xb9c0ea81930956) (w 0x20ec1e382ad05ca 0x1d343fe87930fae 0x34d40b280f101fa 0x64e5628d471b1a))) (q (q (w 0x9c40eac06b0519 0xc6c1618d931832 0x1d343a587d70f6e 0x8dc6b142ad9ab2) (w 0x132c3e78836878f 0x18e431e86d90d16 0x5a40e8828709f6 0x34d415680db01ae)) (q (w 0x35e6ac8165078e 0x128c2578d6d101d 0x356406b84a913f6 0xb9417381d681af) (w 0xaac0c980d703a3 0x2984412886b0c4e 0x22dc3c887c10f52 0x1bdc45c88b1115e))))))) (q (q (q (q (q (q (w 0x129429140d783ea 0x3c44e41938956 0x1834155c009001a 0x2b6c6b585b709d6) (w 0x273c4dc89cb1552 0x1ef445a86f6855b 0x1940fa828085cf 0x19414240d781ae)) (q (w 0x298443581690c4e 0x22e445888b70f22 0x57c0fa80d70dee 0x35e3a1873d039e) (w 0x57e26984d90c79 0x216c07880ed0bc1 0x73e41687c50e9a 0x3502142c34b070d))) (q (q (w 0x357439543c78a82 0x129659a86368947 0x1a1c41c87cd1129 0x12ae5548a4a8953) (w 0xdfa257c5531a19 0x18f66b085e18686 0x275a3c9c62301ad 0x136431b47cf9a8a)) (q (w 0x1ce435a8cdc89b3 0x259442a83db148a 0x1f6614382808faf 0x1ff650c83c7144d) (w 0x203e15686071a21 0xd2c3b98cf90711 0x1ac257863a906f 0x5a40b286e1068a)))) (q (q (q (w 0x57c6a987911ad2 0x1bdc45c88b114c2 0x35c3c987d9101e 0x12bc5548980895f) (w 0x15aa06bc0d70b8e 0x1a5c39144af8a82 0x35e3a180d68f27 0x35c23ecc06b0909)) (q (w 0x15046a1485b8d0e 0x27ac49889e71833 0x146c24249319ada 0x34ae01984109a23) (w 0x25544ab8c191249 0x3506035816a9833 0x35a6a1c521090d 0x34140b540d78e7a))) (q (q (w 0x354e00e828c9a8b 0x24007800d10c1 0x336428a86091ab3 0x1a9c3548a5f17d2) (w 0x28e439e8a3d15b6 0x35c3a189db1abb 0x8dc030829081af 0x35a63c781649ac7)) (q (w 0xa3a6b5c12f111d 0x5a412f878d0f7a 0x35e65e882909ae3 0x209445b4d8182d6) (w 0x1efc3c781689b0b 0x1d0c39e880e8f7f 0x23bc10d84e8901f 0x361e2a085670b1a))))) (q (q (q (q (w 0xd141bf8267143e 0xd640b280eb021e 0x2d4438410f9a6a 0x4b46c34d8b832a) (w 0x46c05c84109b0f 0x159c2b286a90e1e 0x1cac3938a9715b2 0x163429783390a82)) (q (w 0x24d446e8937128a 0x1943e7810f1282 0x24c40b4805700d6 0x1ff2087cd6319c2) (w 0x2aa450c47fd9552 0x1e4468787fc9263 0x281a6c7c6f71172 0x3656204840f094a))) (q (q (w 0x363a6cbcaa9144d 0x146c2324d9b80d6 0x1ff420c84870906 0xa3c0758267095e) (w 0x205c6cb8d9b02d6 0x43c68b8d950e96 0x34d46708d630e7a 0x1e443e08a61104a)) (q (w 0x22e445888b70fea 0x171c06b880f0dee 0x2aa44f2410f8e86 0xa42407c5c70ffb) (w 0x2dc4474d9585ce 0x29341a6834f057e 0x2dc6878372816f 0xcb406980d50132)))) (q (q (q (w 0x86c29783391a62 0x19402b894511fe 0xcb610781a6816f 0x2da687c323057d) (w 0x1e44498c9311552 0x1ac37b88b90f82 0x22e43c8880f02d2 0x43c2e985d50dee)) (q (w 0x43e2e380d70e86 0xce46988d8b01a5 0x361c4788a0b0a5e 0x34c08d8d08901f) (w 0x150454b85670aca 0x24dc2c6852f0672 0x203e407893511ba 0x282c03a807d10e1))) (q (q (w 0x34266c3819511e2 0x15042b3811b0021 0x24dc2c6807d00ea 0x203c684893511ba) (w 0x4b42b5480f9832 0xbe45894c198a82 0x1d42978ab301a6 0x4a443980b502a2)) (q (w 0x27944ea819515ca 0x2f244f0894f11d2 0x81c0fa820903ce 0x255419c84a2832b) (w 0x128e50c8a1511de 0x81c47f8339192d 0x43e311810e9627 0x349a64bc73d0ff9)))))) (q (q (q (q (q (w 0x1d0c64b4d0993c2 0x22e43c88164992f 0x1cf46c74d278dee 0x361e1a58c7a9a63) (w 0xa026c5c60702d5 0x34c66988d8f80d6 0x366e26584cf0eb1 0x36763a1873d13c9)) (q (w 0x22e43e08d391261 0x181e30381690dee 0x354201809914bd 0x24c652689450436) (w 0x34e64b288551569 0x23fc29783391261 0x59402b806501fa 0x1cf4303493182d2))) (q (q (w 0x181e64b8d3101ae 0x3ac64bc22d06e9 0x107c65b8d951b3f 0x35c698860700d6) (w 0xb9c1474607821e 0x1f3e40787ce9a63 0x289c4a2854109d1 0x1f3c23a873d1552)) (q (w 0x7d410481ff03ce 0x6523e7c607040e 0x2dba0cac27f0e7a 0x14e46cd851b007a) (w 0x155469684830a6e 0x1f045628825051e 0x1ac45c88b1116e 0x8dc37b880f883e)))) (q (q (q (w 0x277c0ca806b1b2a 0x65610489d112da 0x1cf42518aa91625 0x65410381f503ce) (w 0x351c343880e832b 0x107c4588ac50eb2 0x89411b86f70947 0x1f3c0ca806b1b2a)) (q (w 0x65608780d70c0e 0x25429187711079 0x1a2c31b460789a2 0x1ae468447cf8d0e) (w 0x3422407c5e316d2 0x17a42f1858d1a42 0x36744eb89d50a82 0xb546bb483d8e86))) (q (q (w 0x2ed45a7802f04b2 0x1ad43594b13855a 0x15a469e848b09ca 0x15042c6852f0b06) (w 0x289c50c8a4d11fe 0xeec68a837c8917 0x1ace56d8cd90d2e 0x2dbe1458bc306fd)) (q (w 0x122e03286b30915 0x34562b484e50be9 0x2dc2a0858d0352 0x228a05bca271432) (w 0x13ac004800d001e 0x16dc56d860d0d1e 0x2dc5b782671a7b 0x594075848b0b6e))))) (q (q (q (q (w 0x1e443e08b3902d2 0x22e445888af0fea 0x9fc41e8b130dee 0x2da205bc73d0e86) (w 0x20f6306848b8d72 0x25940aa8ca104f5 0xd2c6788837050a 0x31ea142c2ad19f2)) (q (w 0x2da41bc34b1ae2 0x2de0ca80d71b1e 0x1bdc45ac8871169 0x1dcc3c28d751627) (w 0x34242758ada99e3 0x352466285b70c1a 0x35d619d836e9ae3 0x3ac45c87f506fa))) (q (q (w 0xf7c4dc8d030dee 0x27846a48d710776 0x65408787431b3a 0xce46bb4d71816e) (w 0x2b6a6d0c8ff1b2b 0x2d3c017825905ba 0x1946d08da3976a 0xfb413f82ad106e)) (q (w 0x340078952906f 0x184434784eb0012 0x355456d85b70c1a 0x1bdc4578b390fae) (w 0x24c64988a188faf 0x2dbc1338d3d0d65 0x128c0b280eb1262 0x1e443e08d8d19c2)))) (q (q (q (w 0x1bdc45c88b10fea 0x2dc6b8873d106e 0x2de0ca810f01ae 0x33c206bca09057d) (w 0x2dc0fa82090e7a 0x1cf43eb8284821f 0x7d4104819504fe 0x104a05bc10f016e)) (q (w 0x1d0c4ed410f801e 0x1a72142c0b7032b 0x20b2251c7c91126 0xa12232c4651032) (w 0x127205bc0b71aba 0x19ac0ca42858a32 0x2dc3358d5d016e 0xc3418887ca816f))) (q (q (w 0x2dc3a189d8832b 0x35dc1978cc48d67 0x3444b47d787aa 0x20de517800f0012) (w 0x353a498ca5f1989 0x1ae439a4b6f945e 0x13ac5b785b7106e 0x1c346a48adb14be)) (q (w 0x28bc39e8a331552 0x33c61e883fe96df 0x2de05b8b6f0d65 0x1cea359c3391735) (w 0x1d044f14b6f8dce 0xdba6a7c0b71a7b 0x5542c34d5d8236 0x10c424b4d7188d6))))))))) (q (q (q (q (q (q (q (q (w 0x182402188c30a52 0x150469085830b0e 0xf7c39b4da188d6 0x162a6d2c70d1a92) (w 0x35442574da78a82 0x14dc2aa4d518f22 0x1b4c27087229b53 0x183417d88c30d4e)) (q (w 0x1aec5b487350c12 0x29243868d4901ae 0x179c4614dab949e 0x353c6d54dad8bde) (w 0x353e05b827f1462 0x36ae659815518a5 0x36be1dd8c930701 0x226435b8cdd1485))) (q (q (w 0x35ec243841d0f86 0x1e3453e8b391046 0x17f430181690f0e 0x1ac3368a03148e) (w 0x137c2708d509b63 0x1aac66e86d71116 0x1c4c52186851186 0x1cdc66286b50d72)) (q (w 0x36c44b183db0e72 0x1ac51d866d0c3a 0x9fc6d589cd142e 0x34b2342c30b0bf2) (w 0x289430e81691782 0x1ac51d866d0d0a 0x10742324685942e 0x121c242826704ca)))) (q (q (q (w 0x1e343de8823051e 0x19b42fe860302d2 0x2204147446580d6 0x1ad4521826719ba) (w 0x258c30e84649783 0x1a145e0873907b6 0x28ec3368a03148e 0x36ac4e68a1700d6)) (q (w 0x2dc6a78a310bf2 0x1e34411848688cb 0x23f4342c1690a42 0x306427484190436) (w 0x176c51289430a82 0x13a650b85c70ba6 0xb1431c86d90e41 0x231c53082c90586))) (q (q (w 0x74c0c787c29783 0x358418d83c30faa 0x148428d851d1782 0x1e8c43381d10c4e) (w 0x5a43c487870f16 0x22244358626831f 0x85447e8cdd0a42 0x1ce435a84031486)) (q (w 0x63c4b1861107b6 0x291c4bf830b09d2 0x28ec33683ed1406 0x36ac4e68a1700d6) (w 0xc8c52f8cb4831f 0x324c147431b865e 0x5a4336878d0f7a 0x285c0358a3b031e))))) (q (q (q (q (w 0x347a0c7cdab139a 0x63c5278d4914be 0x2dc5188a4908ca 0x108c241418f9a9e) (w 0x18ec5dd828c88cb 0x2d3a274c62b04ce 0x99c14647a3825a 0x17e43eb89cc9833)) (q (w 0xf0c1e28d60996b 0x337434b8d4c9a3f 0x1fc453088870c72 0xa1c68f83810fda) (w 0x230a143c2670c56 0x1e7c35c87130992 0xf0c1e287390e6e 0x280c523897f0776))) (q (q (w 0x1ccc375836c9a3f 0xa2c66e822d0d6a 0x35363f887bd110e 0x180c1438d1f0702) (w 0x14bc3ad89630bfa 0x291c4bf806511fa 0x24c419782c107da 0x35461338a490bf2)) (q (w 0x1e443e08d450519 0x1bac6a2ccdd1116 0xf6c39c87370d6a 0x32d42fc8a4304ce) (w 0x36c654285829b57 0x347c5e5cbcb0701 0x36ac4b185fd0c06 0x292449882c11aa2)))) (q (q (q (w 0x32d42fc8a4304ce 0x2f8a301ca430cc2 0x180c51d4cb58672 0x180e0c78d4f016e) (w 0x14a424b802506dd 0x160462088c3086a 0x31ec304860d0afa 0x31061a587d71966)) (q (w 0x198466e84ff0ca9 0x1fa268fc2670c56 0xe041a18345078a 0xa1c6a687e986fe) (w 0x16c03288fd0a5e 0x280c523897f00c2 0x198419782c107da 0xa1e524893104ce))) (q (q (w 0x584146833b1a09 0x1fd43c887c106fe 0x34161dd8bca82c3 0x222c66e86b50e72) (w 0x99c330828702c2 0x1946a241619486 0x1cdc47e86b50dd6 0x258c1ed875b0e72)) (q (w 0xcbc330826702c2 0x58652489311486 0x8c414582c90c71 0x1fd43e08a610fd2) (w 0x1b92143c88b1106 0x1c142e5818d0b6a 0x1f0c52783450a7e 0x1b4c40b86a70e96)))))) (q (q (q (q (q (w 0x195468f86b508c2 0x291c4bf828719ba 0x99c31584c91406 0xce4521818d8cc2) (w 0x18402d806511fa 0x1d422dac52908ea 0x8dc0c680af08ba 0x1f04147828d0616)) (q (w 0x99c68f888b1112 0x1adc1188bae815f 0x33741468343078a 0x2ce43de837f0702) (w 0x99c3c3878d14fa 0x5a433080af031b 0x230c29485b51486 0x1824308860d12c6))) (q (q (w 0x25fc62089cd02c2 0x2dc5188a3b148e 0x180c0c784751a9e 0x58628c8626815f) (w 0x63e29285291185 0x278c4b186b311f9 0x8240fa82071286 0x2be05b80af03fe)) (q (w 0x27543a08da51431 0x117603580b7942a 0x15f46518d4901ad 0x27543a08a190dfa) (w 0x1ac13f8a1508ba 0x16d60a98ac288bb 0x159c2b484e5088d 0x1b96003811b0c07)))) (q (q (q (w 0x33723a8c7110e49 0x19843158267050e 0x25cc5b486b51422 0x21b23f4c9e71426) (w 0x1fa450c4baf801e 0x18413f8c090e82 0x1fa603589bf00b6 0x33645b483071999)) (q (w 0x1d0450c8c419a92 0x1ac50a8a0f0fd2 0x205c68b874a8fd3 0x347c3f984610f1e) (w 0x99c14383810caa 0x2ecc32d8a110c56 0x1d0450c8d1b1722 0x18413f85410b1e))) (q (q (w 0x279c509897300b6 0x345d74d1780d6 0x2ecc39385ef0012 0x18345a08d0301fa) (w 0x286450a870d0c12 0x27a468b8a0b0e82 0x1ac4df827f1812 0x2bc22e87e90c22)) (q (w 0x117603589d5141e 0x16d23f4c7411431 0x1c343794baf8696 0x1bf42bd862f1813) (w 0xd2c05b87411432 0x2de4ea8a15137e 0x369468bc741144d 0x35160758cb69a37))))) (q (q (q (q (w 0x18ec62fcc5f02d5 0x2ed41b7822d01d6 0x35361a58a450c56 0x353e5b486911b49) (w 0x288c68d4d4d9a9a 0x2d5412c4d1b99aa 0x1d046a64d51976a 0x36ae34b87589a9b)) (q (w 0x19b468d841f1a99 0x36943a08a3c9a37 0x1c9268dcd1b1472 0x55a6a6c2bf0d52) (w 0x1b942c2858300a2 0x273a6d9c5410b1e 0x3c20a4db58e82 0x17bc3798009001a))) (q (q (w 0x18bc1a686b90bce 0x26943868b691552 0x24b44e58741139e 0x36de0578d1b189a) (w 0x34d46748d8d0e99 0x27045d88db69b73 0x2dc68d815d1b66 0x120a6dbc0af08ba)) (q (w 0x4bc41185690832 0x11340b484130f1a 0x1b942c2858302a2 0x36d26ddc5410b1e) (w 0x346c6db89cb1882 0x2de057845d016e 0x174c65b80eb06dd 0x36944f24d1b8696)))) (q (q (q (w 0x275c5c589e11a36 0x117405b89b919aa 0x1cbc37940b7815e 0x15f43178a570e5f) (w 0x346e1a586fd0af6 0x1a54349857b0de5 0x346e1a58d1b0dfa 0xaaa6dbc00d1a55)) (q (w 0x18243068aa90bde 0x24b43a089cf1396 0x33544e08bb1189a 0x2bc05b8d1b1372) (w 0x36ec50840b788ba 0x1ce41dd838104ce 0x2e4432d846f0d72 0xddc6d981510b06))) (q (q (w 0x5a43c38a7d02ba 0xaae2a0858f0b0a 0x29f41c08267143d 0x36f61e081690f0e) (w 0xdec6dfc7f51115 0x370e1f48cc49b83 0x255c5118c411a2d 0xaae05782ab1b7a)) (q (w 0x275c3368dbb1b65 0x57415589db13aa 0x2dc1bb845d015e 0xeec66c87e88557) (w 0x36ce50882671796 0x14743e4853719e5 0xa3c69681950a36 0x1e3456287bd1046))))))) (q (q (q (q (q (q (w 0x5a420f866d0f12 0x339443f4cf3877a 0x13a44bd4ce58f9e 0x1ad43294dbb844a) (w 0x207439c8b3913ee 0x33cc205840f1ada 0x19b41dd8ce51b76 0x1d3c3dc4653883e)) (q (w 0x194e3298bca8e9f 0x8ac6bf8bbb0c75 0x36ac3c44bbb844a 0x2aa40b485c715b6) (w 0x99c3a08ce5948a 0x36cc336841f0ca6 0x28f46828cd88ca7 0x99c51a4dab8e82))) (q (q (w 0x194e3298dab1b67 0x1bac2e98d4506e5 0x341466c873713ca 0x276c4ee84e9045a) (w 0x27726a2c9db0cda 0x27545c58d4504ce 0x2dc22e82ab0ca6 0x194e30889568557)) (q (w 0x159a4f4c61113d1 0xa3a6a2c5410b1e 0x27a43368dab8f7e 0x25521f9c37707e6) (w 0xfcc5e549e98c22 0xf04308895a87e7 0xfce1f98bcb1b77 0xfcc1338cd5143d)))) (q (q (q (w 0x347c0c643f3815e 0x33544eb4dbd9672 0x2dc22e80af07e6 0x18444af43f38556) (w 0x371e1e08bca9b8b 0x33ca4a8c61112a1 0x2f2c20f866d1776 0x174428e862699e7)) (q (w 0x15540808b109b93 0x372e310851b196e 0x208c43384871b92 0x1e243c6878b158a) (w 0x2eec679826502d2 0x37144a8841f0cda 0x121a4a8c5f913d2 0x35b46e487cf1b96))) (q (q (w 0x219c508841f0cda 0x9945628a611046 0x1e343c5822704ce 0xf040b48bcb0f12) (w 0x2f2a4a8c5f912a2 0x25464a88dbb1b66 0x121c27a818d13b9 0x5a43c688230906)) (q (w 0x19b44ef896d0f0a 0x25444ed89d51716 0x117405b82ab07e6 0x1a5c2e38758816f) (w 0x6363868adb0e4e 0x340a155c7d7137d 0x174c1dd8bb301fa 0x311c50c83ff0436))))) (q (q (q (q (w 0xce450a89311a92 0x304413f8c450556 0xffa1f9c6fb19aa 0x24c422ec32f1a0a) (w 0xfcc1558267142a 0xaae05780b71422 0xffa1f9c7d71381 0x34b24a8c7390d8e)) (q (w 0x2ece40f8ce70a42 0xafc2e98c69188e 0xf641e789cb055a 0x107c626895107aa) (w 0xf3e035865b07da 0xfcc1e787d71389 0x2b145308bbc879f 0x8b4075816b0f12))) (q (q (w 0x343a1f9cbb5169e 0x33541e74951865e 0x99c22e43cf8df6 0x288c50f845d9262) (w 0x2ef634a87329777 0x99c63485d319c9 0x196c0b48bcb0f12 0x99c5e54ce58df6)) (q (w 0xffc1dd8ce499cf 0x339666a8bbb12a2 0x33925dec6911779 0x107c5de827f1412) (w 0x2eee66a806b1776 0x2ef45dd845d1469 0x2dc15583cf00d6 0x1d8c3c342ab815e)))) (q (q (q (w 0x1d2c6758345079f 0x195423088171036 0x18402d82871a3e 0x1e1a143c2670c56) (w 0xa1c22ec1691b7a 0x28444f48d1b137e 0x25cc50989e71822 0x2702143c65b141e)) (q (w 0x31a45d949e99a36 0xab44a885d3080e 0x9fc50483f31396 0x1ac20f8c4d07da) (w 0xab468d89c4855b 0x1bec32d8cd513d2 0x287c22e8652855b 0xfce50e89751442))) (q (q (w 0x99c63485d31489 0x11760b48bcb0f12 0x25441ff83bb1a96 0x1c941dd845c8ca7) (w 0x1a54348868f0e6a 0x117613f8a090ca6 0x1172329c6eb06e1 0x1ada22ec06b083e)) (q (w 0x1f3422889e99142 0x1b8416186550ca2 0x1ef41bf828d051e 0xf141e18a7d1672) (w 0x5a45e587870f1a 0x28d4133861112b6 0xfcc22e8a3712f2 0x3354143806b055a)))))) (q (q (q (q (q (w 0x2bc05b86fb0cb6 0x25441ff40b78556 0xaae2e989ce850f 0x18f2156c8650c4d) (w 0x2ce41478cdd05d2 0x209c40e87f50f82 0x99c11886251a5a 0x19b4103820909d2)) (q (w 0x26e2174c06b083e 0x25b44ee82e9175e 0x7d4104894f13be 0xfce530863685d3) (w 0x276c4ea82e913ad 0x237a174ccd50412 0x11764fa8961186a 0x23ea274c339080d))) (q (q (w 0x18f62038c670672 0x81c0fa81e708b9 0x2de05780b705d2 0x43e233846b021d) (w 0x127a174c4cb0c6d 0x112c24d445d886a 0x1a4c3174b17962e 0x127401484948c5f)) (q (w 0x2ece08d8568975f 0x2b6a500ca0106dd 0x164c5734bbb9a3a 0x2de05780b7186b) (w 0x2e5c15f83e10e69 0x712192c331064a 0x1aec39a4c678136 0x33ae3a08a3299cb)))) (q (q (q (w 0x33ce35385e91521 0x1cd2687c6fb015d 0x276268ec6bb07d2 0x1cd26b6c0b719d6) (w 0x35341f08adb0d7e 0x99c6e389591a3a 0x1c346a48d511386 0x28bc13f8a2b1ada)) (q (w 0x2834687806b0412 0xdba6a8c0b713b2 0x1d044ec4d6d825a 0x2d8633e8b609b67) (w 0x1bec057867d1aa1 0xc9436a4d51815e 0x2d3c08d8158864b 0x32cc63d81db009e))) (q (q (w 0x317437e85a30fae 0x19f4517815d0696 0x2dc0578d511a1e 0x81c31e89589b77) (w 0xa1a31ec1e703ea 0x99c68282879412 0x28ac0358dbb1386 0x9fc687867d141a)) (q (w 0x2dc6a8863d145e 0x19f42d140af815e 0x18f60338d42816f 0x18da687c4511b31) (w 0x107620e8d438d32 0x111a6a8cd4713d5 0x1adc3274dbb89ce 0x357e6af83189b7b))))) (q (q (q (q (w 0x37161df826b06f5 0x1d4c6e3c26d06fd 0x13d43274dc98f96 0x226435b44f989f2) (w 0x373630485829b97 0x157211ec2cd0479 0x11ba6e7c4290202 0x165c37e4dd18a22)) (q (w 0x17dc25c85f29ba7 0x17de43588b68be7 0x3440698023014d 0x29e28784728047) (w 0x375604081230305 0x1002391c6a10e45 0x1b7c4284dd787aa 0x2cbc2ad48518db2))) (q (q (w 0x1c8431b86db10fa 0x51c0be455b90a2 0x3766023846e90a3 0xd9a6edc6a30dad) (w 0x51c2c24ddd8ec2 0xffc3618ada9bbf 0x1aa43954de197d2 0x37960298c989bc7)) (q (w 0x2cf60a38b3d0b0d 0x11ba6f3c0790829 0x37ae2c28de98a1e 0x10026f6c6a115b5) (w 0x2652623cc4714be 0x60a6f7c98d0cc6 0x193a6f8c17d0086 0x337e22a8a5119be)))) (q (q (q (w 0x10b26f9cc8f0c89 0x2942216c747101a 0x9443214c5598aa 0x4246214df58d4a) (w 0x303e20f8c0e9bef 0x2e726fcc6bf0e65 0x18ea6fdca51155a 0x327a6fec84518da)) (q (w 0x15042c34c9f860e 0xd2c65e8a569bff 0x38061ea8de0997b 0x308a701cd4b1bc1) (w 0x11542bc4c23883e 0x381e027827a9c0b 0x20b2704c2cd0fb5 0x2ae43274e0b937a))) (q (q (w 0x19f437d4e0d8af2 0x27d610789f49c1f 0x1ce439b8c9f172d 0xc8c1ff4e1187be) (w 0x29cc59c8c2a9c27 0x38561e58b189857 0x2ed270bc2f904f5 0x20742424e159c2a)) (q (w 0x386e0aa8dfe9c33 0x155a70ec41f0ab9 0xdea70fc5ad0b62 0x2e1a710c2270452) (w 0x22ba5c3c3ff19e2 0xcf41b14e2394fa 0x35a66b487e69c4b 0x3ec0fe8e2786c6)))))))) (q (q (q (q (q (q (q (w 0x159401885669c53 0x31360ff8c4c9c57 0x17545e6cbcd02c9 0x2d62716c0fd03fe) (w 0x174c6a34e2f80fe 0x38ce2d186fc9c63 0xdd41b7834f1a55 0x38d607d81649a57)) (q (w 0x2b9a71bc20902c9 0x34644c44e398b3e 0x102c32d867f13ee 0x15da71dc887081e) (w 0xd8a71ec40d0816 0x1aec39c4e3f963a 0x390e45786f69c83 0x10e42b64e4594e6))) (q (q (w 0x1d0c5014e478256 0x392e12583749c93 0x39362a085911529 0x1bda727c10906c5) (w 0x29842584d859b0a 0x394e16e82569ca3 0x1e7272ac33516a5 0x2240bf4e57866a)) (q (w 0x103c2058d189cb3 0x210e2c888429cb7 0x15a272ece450aed 0x184c39c4e5f886e) (w 0x30c3034e618d72 0x181e2f687288187 0x214a394c6af15b5 0x17b439348ed91da)))) (q (q (q (w 0x306e60d887e9cc7 0x2aa2732c70d1a39 0x1d8443f4e678b8e 0x161428785869cd3) (w 0x39b62c785849cd7 0x38f2737c0fd17a9 0x13942b44e718eda 0x34542b34e738ace)) (q (w 0x39d62ce86fc9a2b 0x1ce273bc6671cb5 0x196c37d4e798d72 0x197c61889f29cf7) (w 0x160c02885849cfb 0x243c5dc89e69cff 0x209437e85970b26 0x102c4c48e5b1112))) (q (q (w 0x27dc33f865b0812 0x163c73f4e819376 0x1e9c3f94e838a82 0x3a0674086fa9d0b) (w 0x3542743c04f0b0d 0x19fc37d4d518b8e 0x3a2e03381689d13 0x1f8a746c6830df5)) (q (w 0x396c33089f31aa2 0x38c45038e8d1312 0x21344278ac5110e 0x2b9c2cc89eb0aee) (w 0x3a044f7840d0816 0x22226a8c9f71376 0x1b5272dce771ce2 0x148435a88eb066e))))) (q (q (q (q (w 0x102c23f864f0a32 0x38ec73e840f0812 0x38f44278823110e 0x35444f38e5b1312) (w 0x27dc4dd8e8113de 0x26ee03b82a291d7 0x2b662a0858d15b1 0xd8a6a8c1211629)) (q (w 0x149424f4e3b876e 0x2b6c36184029cb7 0x26ea738c3db0e72 0x19bc37b4e77866a) (w 0x3a063748e7e9cfb 0x3a160e98e8506f9 0x1b5a71dc33d1c75 0x10dc2b64e8d866a))) (q (q (w 0xc7c13e4e8f824e 0x1bda748c2a50542 0x15142b34e938cd6 0x1d4635087509d2b) (w 0x1bda74bc5451cbd 0x142c39c4b37966e 0x151c73f4e998a12 0x3a7604d80d49d37)) (q (w 0x1cf450389fd1c05 0x39224fec8eb1406 0x27f44e848eb91d6 0x1ae45f448eb91d6) (w 0x392629286d493fb 0x3a7e36b850b0da1 0x25be4fd896f1abd 0x149433984370929)))) (q (q (q (w 0x1ae436a49fb88ce 0x3a8623785829abf 0x3392747c59b1d1d 0x49c4214ce587b2) (w 0x3a8e2a385849087 0x281a752c6ed0c81 0x1d0c39e89d11c02 0x394c3204ea791d6)) (q (w 0x3aa63768e538c8a 0x60274bc1151d2d 0x102c72e4eab80f2 0x1a943244e5d881a) (w 0x3abe17786b69d5b 0xf9c56186eb0e6d 0x3a9c6188a029d63 0x18dc2e387929d67))) (q (q (w 0x281c3868d470f27 0x102473a89eb1c62 0x38c643a883f081e 0x15da1adc35b1051) (w 0x10342058e3114e6 0x26242cf8abe9c63 0x38c432f866113ce 0x27cc7538a0313ee)) (q (w 0xf541c649f39d66 0x3a9c6e98a0293ef 0x2cf24f7c9f313de 0xdc24f9c045008e) (w 0x190a59ec24b0226 0x139c2254e318d4a 0x5925d7c495175e 0x2a341bf4ea78206)))))) (q (q (q (q (q (w 0x2400788709d67 0x31e275aca23001a 0x304a63ccb9707c2 0xd341b64eb78ce2) (w 0x2ba275dc24b1d73 0x11c2394ae9863a 0x3af624a849f0a22 0x32c422a82830905)) (q (w 0x2d961048b649d7f 0x3b0607b810b0ea9 0x24006800f114d 0xf7c5f44ec3923e) (w 0x3b1e546837c9d8b 0x101a764ca7314fa 0x38d2765c3750376 0x151c6e64e3583d2))) (q (q (w 0x2242cd81829b9b 0x3b3e35886469d9b 0x1d4c3d78d2f047d 0x15da768c7cb0f8e) (w 0x1fd4539837f007a 0x118a769c8b9115e 0x1db452e4ed589ea 0x3b665478ed78fe6)) (q (w 0x15e2425c5351095 0x3b6e22a8cb11572 0x2d541b780df10ad 0xd2c52b8cbd1dbb) (w 0xf7c1218da29dbf 0x3b861a5897d06da 0x215c317839f1975 0x25f41218277057e)))) (q (q (q (w 0x30c4770439f8696 0x3b866188da29977 0xf7a65dccbb1dbd 0x1d044c04edf8486) (w 0x312c32a4ee39976 0x2f465e88d7e9897 0x35fe035845514cd 0x31ec1a5804f1db9)) (q (w 0x3b76771896d0696 0x2f460358bd102d5 0x2f42771c67d12e6 0x19f44b94bd181d6) (w 0x32e25e8c65b17a2 0xafc58c885705b6 0x249c47083dd022e 0x7cc0fe8205128e))) (q (q (w 0x259a08bc97d03ce 0xe7a14ac29517a2 0xa5437d439f8496 0x2d541b6838b022e) (w 0x295c651834b06de 0x79c77141179dba 0x385437d84070cb6 0xe7c4b3811712da)) (q (w 0x2d541b7836d01d6 0x3b7452b8ca30716 0x317208bc34b12fa 0x1d044b68cb302e6) (w 0x32ec4c0897d0dfa 0x195208bc117120a 0xa56115822708aa 0x7521cfc1470b0d))))) (q (q (q (q (w 0x25fa0eac225044e 0x251e08b88e18e7a 0x8945e8c41f0c75 0xa645c34cb98456) (w 0xa664be8bb50486 0xa645c3c74312d9 0x35a14cc11712fe 0x25f46508d491902)) (q (w 0x260406bc70d0696 0x274a14cc299128e 0x4e442b49478246 0x32b24a3c9470286) (w 0x251c4be8b790486 0x44c091885693a7 0x251c1c5827713a6 0x18bc5db49478696))) (q (q (w 0x25f4121824b057e 0x295c65180e306da 0x280442b40e38696 0xd2c1c5827701c6) (w 0x92401282a081c7 0x10c76f82a093a7 0x25f41c289d310ae 0x26021c2c0df0532)) (q (w 0x25e432486a10e7e 0x1cfe0fe8d270cba 0xa9439f833512d9 0xc40948025124e) (w 0x13c42b897b0492 0x38c06f8385070e 0xa6408b897f0696 0x38e0758947120a)))) (q (q (q (w 0x4a613b80e502b1 0x2602071c0e3169d 0x1a5c31c42998e7a 0x1cfe59b8556870b) (w 0x5aa06bc0e301ad 0x35c14c40e380ca 0x60206bc11712fe 0x1a9c56d411793e6)) (q (w 0x274e53e8e42928f 0xdfa5dbc6f106e1 0x215a651c6f71c46 0x215e004800d001e) (w 0x25ca5cccb990ae9 0x19f414ac97b052a 0x1bec32d87f1110e 0x32ee1098400995b))) (q (q (w 0x8a41138cad06fd 0x2ba06bc0d712d6 0x259c6e989050ce2 0x35c4bb86fb1d12) (w 0x15042c68e5e81af 0x320419a8286995b 0x25f46a5897d07fe 0x35c4bf8b870e1a)) (q (w 0x2f4e35a8bd2850f 0xdfa70ac4e70889 0x3b764458e438fea 0xa62549c5d31525) (w 0x35e06b897f050e 0x5aa143c2131ab5 0xf545a3429983f6 0x50c03b81789ab7))))))) (q (q (q (q (q (q (w 0x1c6c3388d369dbf 0x8941b086fb0cb6 0x35c4b48a611636 0x15aa771c8e10452) (w 0x1ae47244ee5886e 0x1fc12282a49c93 0x220c5b082949dcf 0x25d439e897f1dc6)) (q (w 0x1cf437d897e852b 0x32e214ac2950cb6 0x25e44bd8cb11676 0x89c33e867112e6) (w 0xa54771c6fb0cb6 0x19744bd429591c2 0x2c6c45886f71dd3 0x3bae06b896917c2))) (q (q (w 0x1c0c4c0872312f1 0x40c2ab85c71dd6 0x8ac11488a5052a 0x3bae29a80d712d2) (w 0x249a776c66512f5 0xfdc084896d16a6 0x33841b083650616 0x1bdc45c87c10ec2)) (q (w 0x25a411482251dda 0x3386775890501ae 0xfc44b682190801 0x2e2457443f18776) (w 0x2e1c4be8b530432 0xfc61f88e2112d6 0x25a45c28e55124d 0x259c5c38b8981ae)))) (q (q (q (w 0x3bac482853519c2 0x5e404485a0970f 0x2e1c4bf4ce182fa 0x2e247768966970f) (w 0x1bdc482874312da 0x2e1c3ef88af17c2 0x25fc06b89690a6a 0x19ac6408978970f)) (q (w 0x2e241f889669713 0x1bdc4828109124e 0x8a45f0836506c2 0x1c0c06b8969044a) (w 0x1fd43b088a51162 0x2e1c424883f158a 0x2604115822912fe 0x2e721f8c535052a))) (q (q (w 0x3b8c1f84b87964a 0x2e26374856a87e3 0x181e49385ed0c0e 0x249e1f88e7512e9) (w 0x25ec0ea88811961 0x30c44bc867d12e6 0x241437d865b044e 0x106430341d5924e)) (q (w 0x18ec07580fb0d2e 0x1d8453083651a6e 0x25ec658888b1106 0x1a0c33c897312f2) (w 0x8ac1128229044e 0xfc44ba80d712d2 0x1bec32d82951302 0x8940ea8966844b))))) (q (q (q (q (w 0x12c20eac927120a 0x3ba44bc42259636 0x29f445786f71bda 0x25fc14a89811a52) (w 0x38044b6422783aa 0x25ac14a89810e86 0x7560ea897f044e 0x32e2113cb1d0aad)) (q (w 0x374c48242298cda 0xa5666a89748457 0x8ac06b8be112d1 0x25cc114887f0ec2) (w 0x1bec338867d12f2 0x3a244b381d512ee 0x35e0ea8977052a 0x215a114c0eb12e1))) (q (q (w 0x1ae4304894712fa 0x7544bb8be919b2 0x25f43a1896d1a96 0x7564c080d712fe) (w 0x2382115c1251a29 0x1f7a06bc1d501ae 0x27bc48741d58ec6 0xfc620784c6852b)) (q (w 0x39b2258c40f0c59 0x166c74b44c78a82 0x18b632e8cae8c0f 0x1d6a33cc65d194d) (w 0x16344fd46838672 0x1f762f187dc8eb7 0x364a42bc1ed1175 0x19b469648bb8cba)))) (q (q (q (w 0x24162c68da091c3 0x2cf2487c21918b9 0x198466e4927869e 0x1b962a286e492cf) (w 0x366a2eec5dd1b05 0xc458b44cd899a 0x19ac51a49698936 0x1ec502496b8cca)) (q (w 0x1744259496d9336 0x18ac5bf49718b92 0x35c07c8d2492e7 0x25d60078db681f3) (w 0x244a4bbcc7f1bdd 0x25ca4bccc4516da 0x15624bdc65d1ca2 0x33d445e435b86b6))) (q (q (w 0x2b145308b9d12fb 0x25fe33486f71162 0x2606133833d1c85 0x3624179874f0515) (w 0x1d3e4b382670cc2 0xcf43b1c7630f71 0x14e441549ef84ce 0x20e43a9842b0e0a)) (q (w 0x262c00c847909aa 0x260443f863b0c72 0x27bc146828b0072 0x1f2c3be8813111a) (w 0x195468f837711d6 0x1d3c31582670cc2 0x259c3448235067a 0x14fc415481381ae)))))) (q (q (q (q (q (w 0x2c44415453f8e12 0x1f6c40887070856 0x204606b84d5105a 0x20ac3a38537150d) (w 0x204c40887090a7e 0x18e423c84d50592 0x23ac4c0887f0c76 0x259c3448d1f06ee)) (q (w 0x195414680390516 0x35c31582670cc2 0x1c2644d86b68a7f 0x1552408c23b06c9) (w 0x27be29a841f16f6 0x27ee134805b0519 0x253a216c0d70859 0x27842fc86011882))) (q (q (w 0x1c3c2f38726950f 0x1f8c7448cda967b 0x374c057890c96db 0x26e41338cb113b2) (w 0x15725bfc9db130e 0x2ed4075822d1bfa 0x31a44418b7f169e 0x276c4ea8b8b0c56)) (q (w 0x19fc338867d13ba 0x190a5bfc6fb0cb6 0x1bca5f0cc810dce 0x2dfc4eb4c458c5e) (w 0x2db65b685c70bda 0x208c6368ebf0c75 0x2e7441f88451672 0x6ba5bfc62b0a6a)))) (q (q (q (w 0x62c5e4863d012a 0x223444a87470ee2 0x8dc11887db0d3e 0x18dc26784f508b2) (w 0x31b44708ba90c76 0x308c07e88451046 0x2dfc4ec8dd3121a 0x24bc38b89d10b8e)) (q (w 0x19fc4c3865b16da 0x2e2c4ee862b13aa 0x19c44ed89d70cfa 0x31b4252418b81ae) (w 0x374c4868c23108a 0x17543158b7f13b2 0x24bc4eb8b8b0316 0x19fc4c3865b16da))) (q (q (w 0x275433889db13ba 0x139c395418b8cfa 0x133e66a89d8835f 0x2db45e48a8714c9) (w 0x27740c584cf08aa 0x261c33e89d500d6 0x62c73a890d0cfe 0x29f45398eb28317)) (q (w 0x62e0c586fa899f 0x2e742ac8ec112e1 0x14f42bb477181ae 0x18ea5d4c45516db) (w 0x297262ec3651cd2 0x31fe0b28a899512 0x35c18c896f1015 0xe4c1ca837a9017))))) (q (q (q (q (w 0x193e22a864e872b 0x28e46ac496f8c56 0x273c6648964995f 0xa8265cc9b71246) (w 0xdf2664c07704ee 0x15da66dc6f71c46 0x3b746584cdd88aa 0x34962a3858a99eb)) (q (w 0x78c0f2820b0349 0x34b61a2837e9a53 0x35c3a387830219 0x1e0e1618240821b) (w 0x34de09d811302f9 0x3a4c6acc4cf115d 0x364e7228a5c9b07 0x29626cdc12706dd))) (q (q (w 0xf6c5a34a59824e 0x36de19a829a9b43 0x311a6f7c73d1491 0x1cf46414dfd949a) (w 0xdbc3758a490d1e 0x15e2641c59d024e 0x2c32558c6271562 0xdd412183351906)) (q (w 0x49c1ba4b0d824e 0x34ac648815a9907 0x5fc109804f06de 0x2c3409382930306) (w 0x1dc5a8415b9906 0x39cc2b48411088e 0x49c1b786f1069e 0x320c1258b0d14b2)))) (q (q (q (w 0x804492415b82b6 0x7dc46e48df91be 0x22aa46fc8df03de 0x23ec0068009001e) (w 0x46c48886e49157 0x13c02985888dcb 0x10c023858891f7 0x2c36302857494b3)) (q (w 0x1d54641c81b08c5 0x5a40b280390202 0x1562674c0d719d2 0x1f0c3a58101084e) (w 0x33b401e8463102e 0x15dc67481c90702 0x1fd43c88ac514e6 0x22e445888af0c0a))) (q (q (w 0x35c29a86f71b26 0x29b619f8a6c884f 0x5a2674c6ed0ad5 0x35c6354e2183e6) (w 0x30ee06b8c3a98d7 0x262a66bc0d719ad 0x35c3a3498b81ae 0xe06b80028e8f)) (q (w 0x2c423a5c0d70e95 0x35c3aa4b1181ae 0x1d3606b874c8eab 0x1f2a3a9c0d70ea5) (w 0x35c05647cb81ae 0x1f3606b87cc815b 0x1df23e3c0d70f8d 0x35c3bf477d81ae)))))))))) (q (q (q (q (q (w 0xace06b82b28eff 0x1e7a4dec0d71379 0x35c0ca479f81ae 0x358606b8d60832b) (w 0x73a6dcc0d71b71 0x35c68641cf81ae 0x12a606b84a89a1b 0x37223ffc0d70ffd)) (q (w 0x35c7054dc981ae 0x388e06b8ec09c17 0x185206bc0d71da1 0x146436b4e438b6e) (w 0x24842c88a309c8b 0x163c2ce89169ca3 0x9dc1514e519ca2 0x165c48a4e6d80ee))) (q (q (w 0x4745024e979436 0x1d4c3e54eb38222 0x3b063a6889a9d7f 0x3a5e37a8e511d2d) (w 0x3b4651482351321 0x3b7650c852111fd 0x1a7a771ce230965 0x1d1c3b44ee989aa)) (q (w 0x1eca775c06f0ed3 0x60211fc23f0ea6 0x38bc4648a0500ee 0x3bb63aa84b29c5f) (w 0x3bbe2f785e71d85 0x3bc628d844f08fd 0x3b0a779cb03120d 0x24c45f485b70a2a)))) (q (q (q (w 0x352c56d8aa909d6 0x100a6a5cd49123e 0x1b843284ef58436 0x3bde3fa8b3906fe) (w 0x1b5a77cc8b9115e 0x13940d74efb8d42 0x3bfe11a83649dfb 0x3c0615180270539)) (q (w 0x3c0e08180fb126d 0x51447d8a591565 0x1bc40a383889e0b 0x305e0a38c169e0f) (w 0x31fa784c2530c91 0x17ec4164f0b83e6 0x9cc5c04f0d8bfe 0x1cea5c0c38d0712))) (q (q (w 0xeb47274f0f87be 0x3c4620d8eec9c9f 0x10e4092859b0ad9 0x3c561ea89ca9e27) (w 0x2e9a78bc3351331 0x22e44588761158a 0x1c9278cc6f7174f 0x293278dc68f0d2a)) (q (w 0x1a3c2e385d30e56 0x3c7e4e98a8e9e3b 0x3222790c2350521 0x274c1bd4f238de2) (w 0x20b440c84629e4b 0x288c4258a149e4f 0x8b46f7859d0b3e 0x12ec2628255195e))))) (w 0x3ca609183750982 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(17,515044718053547161499015979150),(31,15975195640698048151559),(83,122609909424262),(86,389300641935232441916208542080817074249745),(87,1026920226614485017),(91,9187528006731908677784),(92,38884340957047103400135936313234882695),(97,24483625863555102776827908),(107,3456759802112509794809503356645026060241616900),(110,15975249690491451768851),(113,10330361346455935025169),(124,14942159953224739758086),(134,163423802254450952530827460612),(135,70730204196258027646017668),(139,65289927183388373549236359),(148,529893651406141811864989008023),(173,959372835650085017),(175,13134550210374026240036),(176,1585381974108504096),(197,1139547607808778304),(198,15385724025360874119236),(199,1117012568382709880),(201,1513259508011958288),(202,14905446628855839596585),(206,9224371956933029240979),(215,139102986543301),(231,168797668150216573936684183442075429158916),(232,10551960975468025610271),(234,169878237888550),(274,20737630312),(275,1391662868097286164),(276,972894631593811989),(277,623987674226953477861527462021),(286,10773389459995748507652),(287,247607956756593339174915981316),(288,10773348927599370608644),(311,10847144907794660253702),(312,10847144912193109417990),(320,544992731664162824),(322,8560262138234951237713),(323,8633945517992719933593),(324,10921215611965601529864),(330,548888),(332,10330307299411780313096),(341,1135007167897313334),(342,1873549128207302688),(345,1806001728584532012),(361,126034501461787381667758092),(371,19932323944),(372,107598382910851810973065293),(374,1396146124410445839),(379,126941269622481847775969294),(382,137451705606319),(384,113260906135695),(397,130857588760753),(400,1053948428160475281),(402,8781704148955860033681),(406,65893578449967793822720146),(420,14757656497436332810258),(429,8458606640825314068308624958464037),(431,1866130252360779871084523250941964),(450,13135149190774271000612),(458,1396149423549374502),(463,7969961829224420925593),(483,990910129817329812),(486,1053948428495978655),(487,154485075099686),(491,7969862721992052097160),(495,128655679742124),(504,222108194734179),(505,15385071003414905503812),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(526,107599010100150317097787465),(531,1349339381516710144382157631800861005954932761),(533,11953868503918762827780),(534,247610980104290664207699984388),(535,11953940565911115702276),(546,954875284611965060),(547,1026932878649892996),(548,1026937276696404133),(549,1026937276964839556),(558,70125667467949770584162437),(560,12027664488512367419398),(561,12027736546106405347334),(562,99135754586070623149162501),(567,113263121064070),(568,117661167575174),(569,117661570228358),(581,16980361423),(593,269902968788186869195566759980),(594,107603732989052392986918980),(596,37480722140567033904218156),(597,14764965995),(598,4464580462741094080529),(599,990910129817288852),(600,216060880781411),(601,15053020595190753755202),(603,112709740839044),(606,113809252466820),(609,120406322233476),(611,1121518367436087446),(614,15385052987366054699085),(615,1860038328989442086),(620,107598235323386772811522116),(622,129661279064764051601522700),(628,12953321617),(631,1067447680156934276),(636,13208337187768711651407),(671,59488956659663841706005026728650768388),(677,1044930232648499336),(678,981902380739747986),(685,63140865368410444705342629295335899156),(730,118209782366367),(750,15385147564608570695757),(752,170428262178854),(761,138553297895580),(763,3088737),(769,68916741670855888258367620),(771,1031441426146336915),(775,7969961827575153287318),(790,13208413748962578186278),(791,1868003),(793,126035018155287723565793317),(794,139102650818719),(798,12101532526851450413073),(807,108202919607636519910301769),(809,138000857333908),(828,13208413752811003355174),(833,12953313425),(834,31434764840877488661995528),(846,1639370194458083372),(847,1639378441399271468),(857,106113543676049),(859,201218077605934),(871,71939794175221603742843024),(882,7969952816526467080339),(900,217710752022574),(901,1819522427433730106),(913,139105000005852),(916,16980418733),(919,1017936125426655410),(927,4464580490782197825556),(931,1751936540138848260),(932,1531270608053313556),(933,1769950938648330244),(934,1787965337157812228),(935,886396201694677381888801579044),(936,16980418747),(937,1823994134176776196),(938,1842008532686258180),(939,9924825742699498405954),(940,126034501659974905484714052),(941,1031442526463713481),(942,3800452665382795665449),(943,3514653),(944,3547445),(945,163281168121894),(946,15237379927543069704211),(947,15827675737901775355923),(948,1193490186344906756),(949,3350793),(950,3514711),(952,462801633332154305006859991991716107689990),(953,7932964710997578661918),(955,3318031),(956,3481873),(957,3547409),(958,1751958533056086060),(959,1769972931565568044),(960,14352044320389790793794),(961,10773348927599706152964),(962,1004420927289032734),(965,3449113),(967,3514649),(968,3547417),(969,881489781753121847771413585988),(971,3318043),(972,3350811),(973,3416349),(974,106114684543129),(975,262470492037476332793191841836),(976,3547421),(977,117110270763165),(979,3514655),(980,3547423),(982,3219749),(983,3252517),(984,3285285),(986,3350821),(990,3481897),(991,163279624413192),(992,3547433),(993,14499618272979467206722),(994,14794766178158820032578),(995,1783483730447679532),(996,14942340130748496445506),(997,1819512527466643500),(998,1842030525603495980),(999,1603340298196131908),(1000,126035018123768025208995866),(1003,14899749047),(1004,99135754491495030974652441),(1005,37480722203628425615786028),(1006,1139531116745236680),(1008,2531609),(1009,16980418780),(1012,138551887462465),(1013,62870636653085369849487502),(1015,3449143),(1018,3547447),(1020,3187007),(1022,120959164973120),(1023,32038895686789422668677150),(1025,3350847),(1026,129202415255684),(1029,1176501089039917271056484411686916),(1031,76472749440406651670102080),(1032,11363649242107861958661),(1033,886396201694690895436865437737),(1036,3252551),(1040,3449161),(1041,3481929),(1042,3514697),(1044,1878068121400131634),(1045,1945622115810689074),(1046,14610298737421724516418),(1047,1801508028924248122),(1048,1837536825943212090),(1049,1769982831532654650),(1050,3187055),(1051,981902380337037398),(1052,1639378441399271473),(1054,16980304079),(1056,257522661221316976362241056806),(1057,990910129817165977),(1059,309515538334606165947242061853),(1061,3800484190580992712740),(1064,7969961814378463568020),(1066,1135029716073283614),(1067,2398324456702026702877),(1068,80273342496875),(1069,1603340298196131876),(1070,756685010740740136),(1071,11953868506667541897220),(1072,1026900988382969956),(1077,3514721),(1078,900800198816596040),(1080,954843394345042004),(1081,864771401797632064),(1083,12147990675),(1084,3121509),(1085,108211478896886720403914790),(1088,2941225),(1090,3449191),(1091,3481959),(1095,1134987379439861884),(1099,963850593599782998),(1102,819735405523927094),(1105,80273342496870),(1106,1860053722890649650),(1107,684627416702812184),(1108,810728206269186100),(1109,981897982155816976),(1110,881506399244266231986032812052),(1113,12544348966810663952413),(1114,3088743),(1117,544994935452770340),(1118,107598382910851808959569961),(1119,126034354072493372836585513),(1120,8449581680390435315848),(1121,1117012568181407864),(1122,887309742174822532),(1123,3416445),(1124,9150409303414520447096),(1125,136904970149960),(1127,1396151622304153631),(1135,86871888756769),(1136,99135643833552435346219033),(1141,1491011),(1142,188570405363762),(1149,999917878961823879),(1154,9150553451591300604024),(1159,1053948427958984857),(1160,1031423831812767891),(1171,1031423831812808851),(1176,128657760198828),(1177,1053942930065424534),(1187,2072781),(1192,128655813984433),(1193,711649014467035166),(1203,13208364209366676987945),(1204,574473094970082794893888102536),(1205,125352446599209),(1206,74960817064825511073480744),(1207,108202919607636520111628361),(1208,15053020596840490975298),(1209,107598235332395619655786537),(1210,8634058124478226407589),(1211,109962438058089),(1212,900803498021822473),(1213,4464575992129231691817),(1214,881489776366659063049282297897),(1215,5131749241741892940382403631161385),(1216,1950115267191676969),(1221,484579372508127609298420768501293839138852),(1234,9335052405979909374110),(1245,8560081976655523029127),(1246,119998505593084561551015940),(1257,20871848040),(1268,224307821789230),(1270,279256165937225748),(1271,257522056942897136030431387656),(1272,2398346975800010727444),(1273,7969961814377993674887),(1274,12953313437),(1275,106115154362518),(1276,11400574283493642354724),(1277,89464348038143194538647559),(1278,16980238526),(1279,139104060350621),(1280,12148162693),(1282,1116972980930379896),(1284,125356876406952),(1320,12618036868861838114889),(1321,1540287703248683087),(1322,9335169515514951041052),(1323,104465887043734),(1324,999917878961578119),(1325,99517144998021),(1326,188022797295701),(1327,128655814025388),(1328,3416421),(1329,154487692648518),(1330,3468379737510031597576),(1331,391851652568784904),(1332,108313439240333),(1333,188022327394335),(1334,11363577188362718978073),(1335,11363577188362450542617),(1336,972895731106570438),(1337,3383639),(1338,2810185),(1339,180875971715142),(1340,31133308234815862963773448),(1341,108210298305266001851637798),(1342,3383607),(1343,2547993),(1344,2287643992258695602196),(1345,3136225745947647541273),(1346,15973728467),(1347,1139516265217056832),(1348,154487692648533),(1349,154487692648530),(1350,188022797295667),(1351,170428463505461),(1352,16980476124),(1353,1531292598621872148),(1354,972895731106177177),(1355,7969952822025367494789),(1356,11363464594523139842073),(1357,11363568183911840456729),(1358,13208364209916567396422),(1359,8006697641899207491636),(1360,8006751685094735937600),(1361,1121515614495211592),(1362,977365239832674376),(1363,977347095474798616),(1364,2072796),(1365,8117540287063797440665),(1366,2810197),(1367,990897479460094016),(1368,3468402264857238880288),(1369,64987179143083960426365063),(1370,137453853221023),(1371,137453383458975),(1372,2941271),(1373,2548021),(1374,100616455315606),(1375,136903694819497),(1376,13134550210373355077668),(1377,100617260621974),(1378,3416405),(1379,1535779156154515488),(1380,8596867351469420511256),(1381,1139538264443338948),(1382,8006751703236677795904),(1383,8707894651363880632489),(1384,1878030185027371028),(1385,106115624067229),(1386,1866192158128120523177374324523020),(1387,28413151344703301518360596),(1388,1139528917520589001),(1389,2072812),(1390,8191327264457543041159),(1391,972895730502197383),(1392,6863004042621361627236),(1393,8006706667240404090934),(1394,68916889100670197430460564),(1395,16711876809),(1396,1053948428160475305),(1397,16980222109),(1398,7969952819276588228756),(1399,12953395360),(1400,227806659853984634505198206984),(1401,1387138925356941332),(1402,9150274193224595308596),(1403,16980476083),(1404,16040542380),(1405,118760678555720),(1406,824256599686299783),(1407,89464348029142593159110694),(1408,14295670931),(1409,12953567401),(1410,968384434159108228),(1411,99517413531796),(1412,120956749053980),(1413,855784545856962695),(1414,1540281106178916383),(1415,8633945520741767520421),(1416,262468981064678267941168398340),(1417,24093073512),(1418,9335025395928627650708),(1419,574473094970082794893887996036),(1420,1053947328648847525),(1421,3416373),(1422,2793781),(1423,25692699239112873404039188),(1424,25692699239113973116993556),(1425,977365239832690760),(1426,2924885),(1427,257522057164249056065618214932),(1428,16980287645),(1429,855784546259771542),(1430,207264250781766),(1431,3514709),(1432,1134990675222896664),(1433,1044941227764777096),(1434,16980344941),(1435,22885113960),(1436,3383655),(1437,2941285),(1438,16980336797),(1439,13171443699621292458022),(1440,16980590685),(1441,15384967400829514850324),(1442,8560158544446727987336),(1443,106115624149152),(1444,1139538263033618601),(1445,7969862734086948462728),(1446,85838345148890670566637580),(1447,12282405012),(1448,905329639316308104),(1449,106114684526745),(1450,12282404997),(1451,869295345343258784),(1452,7969714102104837128325),(1453,8560320698775009566884),(1454,8560262140434176311432),(1455,8560262144832491298952),(1456,16711852233),(1457,1387154318989631508),(1458,86871619674145),(1459,2892105),(1460,16980492510),(1461,1071984268623077543),(1462,188022327394323),(1463,130857119236286),(1464,125906363785389),(1465,89464347885020807342129157),(1466,1387141674270367780),(1467,2150183033198643116711202311913476),(1468,100617461989524),(1469,12581147876616525348872),(1470,1396149973036736550),(1471,2109625644956638050465994297081897),(1472,8633932011042128601238),(1473,1139534965237235890),(1474,1531270608053510173),(1475,13171430182774224076873),(1476,1130524467044843668),(1477,8412616123095850721344),(1478,1044961022799618244),(1479,130857454665901),(1480,136904768676053),(1481,170980367065158),(1482,116561118470228),(1483,16845750444),(1484,3468379744108645072934),(1485,106114684543133),(1486,12544240884268099321929),(1487,810733700538114069),(1488,1873515038850056200),(1489,12953444519),(1490,1531274456545517588),(1491,13909259409475521249300),(1492,1540287703248609299),(1493,1261030437799796753),(1494,8412616116498780954676),(1495,586853704731496090487578239174),(1496,8412616117598292582454),(1497,7969952822025031950483),(1498,12282405028),(1499,116010624778388),(1500,99135754459968184181399577),(1501,16980590797),(1502,1925342),(1503,11363577184513824161817),(1504,126035128849273411609174061),(1505,99515734843429),(1506,756683907134595081),(1507,9335097462319832473764),(1508,105563585519641),(1509,2287643984012358393864),(1510,3394583752916427022356),(1511,102767992528886346759684116),(1512,107598235323386772274618404),(1513,12751593567),(1514,3210116313278843133972),(1515,3210102802481504731174),(1516,1135012121739755550),(1517,15975263202941212065817),(1518,3394583760613008416788),(1519,27808430166941764950327304),(1520,1139540463667945636),(1521,869299193499607185),(1522,1126004372998119578),(1523,1396151622304055327),(1524,16980492478),(1525,170437120548902),(1526,819740900330217526),(1527,1265540635704983572),(1528,16020111946448387969286152),(1529,170427993727014),(1530,170429872791590),(1531,8560320698775009263749),(1532,188022327394355),(1533,1261048030589878297),(1534,10330415389651463372805),(1535,89464237222577360865640456),(1536,28412966823213869524320281),(1537,180871810457608),(1538,7674624745369370738828),(1539,8449599696438547349637),(1540,139103389237426),(1541,89464237222577360865640473),(1542,1126024165952250003),(1543,267426484283608800526548410404),(1544,1121524414547656776),(1545,136904768675993),(1546,11437274089915827929119),(1547,8191327264458348617881),(1548,89464348038150891455676424),(1549,13171443669380897226788),(1550,972895731307806868),(1551,12148047893),(1552,13134568226422339821604),(1553,102762421323924269040902169),(1554,130857454641328),(1555,1337586683192967176),(1556,1026918033095172228),(1557,15237506058024617959494),(1558,6715317451105014849557),(1559,12544348967910376710164),(1560,2040037),(1561,1139539363954696352),(1562,16711868617),(1563,1544752266052009992),(1564,12544348966810663755796),(1565,2150128559605231334346751075393563),(1566,1535745066797269000),(1567,9150553435095270719608),(1568,139103926206623),(1569,423388948346871828),(1570,137454256013490),(1571,15705055392),(1572,136904567357641),(1573,31435871780660140451610662),(1574,382843353668198408),(1575,257515709381291294091886362632),(1576,109413689344135),(1577,9150409318807683252344),(1578,7261949420530040974526888299511846),(1579,12654934849062871531528),(1580,3800443658184346378260),(1581,7969808689242353901701),(1582,257522057164172478927826354196),(1583,1607802660835196936),(1584,12581165904211053658180),(1585,16980590701),(1586,1121524412534521910),(1587,8117490718327281189009),(1588,126037194884609667079249988),(1589,47522051017481406482645614444041871364),(1590,3481957),(1591,972865490711134341),(1592,972894630654935133),(1593,16845807764),(1594,12544925480339727073348),(1595,107603732813436196976631876),(1596,6899897530768982007965),(1597,106115154460838),(1598,12147826821),(1599,3468379745756368805908),(1600,16980590821),(1601,15053002574194771812358),(1602,6896633338210592205112012689809490),(1603,1139516820744831124),(1604,7969952822025031950489),(1605,15973769406),(1606,15235195044),(1607,124806717800596),(1608,968391031027835033),(1609,1116958681976872999),(1610,99135754491495030840434705),(1611,12147916837),(1612,131402915176582),(1613,1031423832416747653),(1614,16778772591),(1615,131403921899695),(1616,139100503294127),(1617,544992733207871526),(1618,76473819410093227761827990),(1619,13208364209916567396390),(1620,963870386419851397),(1621,869295345141809302),(1622,1031442526463664276),(1623,1026940575633997924),(1624,13208332683068834390054),(1625,106115154485398),(1626,106115624067217),(1627,27808430103891370167140360),(1628,9297717489193711812632),(1629,106115624067225),(1630,104465887043719),(1631,15973466291),(1632,12654934852911363571720),(1633,7969952822021810364549),(1634,14899724460),(1635,16779034687),(1636,8560113501852780404871),(1637,1130533264211607716),(1638,1053964370273730719),(1639,9298185943824139460677),(1640,10330320812410021150725),(1641,99517748977817),(1642,16711868629),(1643,2150190453584585897409895756611588),(1644,16980361406),(1645,544992733677674546),(1646,1540287703248683081),(1647,7261949464655870324487445495300169),(1648,614082944839078682571887001748),(1649,9150454357554480742416),(1650,16778797231),(1651,31132127499062362874519560),(1652,1022438075987951764),(1653,138552827101249),(1654,170428463505427),(1655,968380035039117471),(1656,106115154444463),(1657,16980287693),(1658,31133566489232894025154598),(1659,2072685),(1660,106115690315806),(1661,1116998823278739486),(1662,9150589481488167305336),(1663,9335169512215812751480),(1664,170429872848951),(1665,27808430076882417256439828),(1666,7046903955029422710792),(1667,16980345019),(1668,981897982156210240),(1669,139102650900639),(1670,25390246441303524251942918),(1671,108202698242201286787850313),(1672,12101532530150321209352),(1673,7084274891259944075280),(1674,76170370389032406965518484),(1675,138552692867137),(1676,108202698242201285109932073),(1677,9187505492032373579957),(1678,16778649759),(1679,13208332683068297371689),(1680,972895731106570441),(1681,1139547059462455416),(1682,999919528229519510),(1683,544992731664162836),(1684,4503234731298638596562915014361230),(1685,108314043252870),(1686,170427993604115),(1687,1396146124410396679),(1688,4464580466589988864008),(1689,53199119357155448965939336),(1690,1261030437799796743),(1691,7969961813278951940243),(1692,9298285031266909650974),(1693,16980123839),(1694,136352327770232),(1695,106114684551231),(1696,10330505466592283009044),(1697,107599010100150317097787460),(1698,1121517267924459668),(1699,186923151433795),(1700,2072749),(1701,139101174169624),(1702,1139548160383205550),(1703,16980361399),(1704,9335025395928627650713),(1705,89464347758918367367462917),(1706,16980361409),(1707,139103120580767),(1708,1697908742404104230),(1709,106115154387104),(1710,117110136520851),(1711,127557309161648),(1712,32038895664264827462058000),(1713,89464348029139843910148101),(1714,262470492148165809933201719312),(1715,999917329072070806),(1716,169876694179860),(1717,76170185763930494244798588),(1718,117110136520861),(1719,11732683208822041722910),(1720,7969961829224622252167),(1721,13134568226422474448964),(1722,12147916851),(1723,12953510064),(1724,10367538570177045364744),(1725,170427993694255),(1726,11437229051170506792998),(1727,3800421132486674997273),(1728,257506036793989633953746812936),(1729,36573732709031619284246566),(1730,22079807592),(1731,106115154485414),(1732,13208337187768912715823),(1733,4464580457792821952520),(1734,10330559509787811454981),(1735,4464580480333884162073),(1736,3088741),(1737,544992735825420373),(1738,12953510033),(1739,120960507150420),(1740,108202698242201286787850310),(1741,117110136520857),(1742,16913006713),(1743,12147007509),(1744,106114214789279),(1745,1139536062332706984),(1746,139103926206647),(1747,999917329072046230),(1748,1531274456948449348),(1749,31433842382079912250122248),(1750,9335169515514481582200),(1751,11438098323418923851817),(1752,1071978771602137286),(1753,117660630098006),(1754,138550679445558),(1755,869287647956467848),(1756,119996218156275477900427289),(1757,1067478469435760772),(1758,906280311455140562511805857838),(1759,2941239),(1760,1616826354777866278),(1761,122057536143519),(1762,11437445232199360462895),(1763,1396172513025081351),(1764,421967749342159459622661963987299036446724),(1765,215511728767022),(1766,120411020517574),(1767,12544240884268098854917),(1768,131405062922374),(1769,16711868569),(1770,7969898762884168753285),(1771,12953510048),(1772,113263121064073),(1773,1044961021591658672),(1774,15975150612950527803412),(1775,8191327264458147291289),(1776,16980123838),(1777,16980345005),(1778,131404995559591),(1779,7785431306752970793092),(1780,122608969900166),(1781,65289927305007556807803014),(1782,2072805),(1783,16644923517),(1784,972865490711117959),(1785,8560320682280187363476),(1786,1044961022799421613),(1787,3468402264857574285341),(1788,137454860181726),(1789,255046176938135870873455444041),(1790,138551418421372),(1791,972895731307823254),(1792,16980123831),(1793,16980459713),(1794,1540287703718486089),(1795,95668787273879),(1796,37480722203628425615786021),(1797,56826646987983072070380302455825514500),(1798,33249297426094277889024070),(1799,2040009),(1800,1053964370877759660),(1801,12953567407),(1802,1067469673342738564),(1803,97318054715526),(1804,15200585535083281694728),(1805,7969961830873688367239),(1806,12544240884268099248148),(1807,1531276106215890964),(1808,1261043631872221192),(1809,15089819494550180372486),(1810,1387141674270367764),(1811,2213848007115335213076),(1812,2398346974700297756697),(1813,990910679573217413),(1814,46733807820825),(1815,5030572427117177516946135622762616),(1816,1044961022799356068),(1817,1121513969188143256),(1818,1261037034802487321),(1819,153935990169620),(1820,16711753881),(1821,11363757329598631878676),(1822,22951944259),(1823,1535760461839351828),(1824,14899724463),(1825,1004424227301474462),(1826,129757942775889),(1827,8117540287063193264261),(1828,127557242003632),(1829,125906229469332),(1830,118211795476633),(1831,11363577191111095369757),(1832,977398225181523992),(1833,70126147164355531113824388),(1834,106114214764697),(1835,106114214781081),(1836,7969898756286629200020),(1837,8560262141533687939208),(1838,66527433515075),(1839,8449581680390569533588),(1840,13893091487),(1841,139104999874717),(1842,16979976351),(1843,2072669),(1844,2924853),(1845,972895731106570390),(1846,8560113505701406646407),(1847,3210116313278843166745),(1848,1139532764468740255),(1849,972894631594926228),(1850,16711852185),(1851,8560158537849188327559),(1852,14899863742),(1853,2039913),(1854,206716306792489),(1855,999917878962176135),(1856,1130525566757953671),(1857,1121518367436087431),(1858,28412044404934395033804826),(1859,7969961829224420794503),(1860,2039977),(1861,1261048029985841169),(1862,1062977069368484009),(1863,8449599694788474871961),(1864,8560108998253152895110),(1865,206716307021865),(1866,990910679572709523),(1867,1121515609998917656),(1868,14027448510),(1869,999919528296767623),(1870,62871706577752443885592712),(1871,129757943029936),(1872,67103352950441144154128518),(1873,999919528296767638),(1874,1062977070777917636),(1875,1261054628464951321),(1876,70126147096801536703266948),(1877,7969898751338826875015),(1878,1044961020786090148),(1879,201218077605927),(1880,122058072907926),(1881,9150292209824074612856),(1882,981901280825409620),(1883,136904567349401),(1884,12550840484),(1885,125906632220841),(1886,72241877984119475637133508),(1887,262463237744553761983627837444),(1888,1652857348336697348),(1889,981897982155882520),(1890,1139541563313414316),(1891,12618969113984703643703),(1892,1860038328989499447),(1893,8154330174825319137437),(1894,7859218291844841676948),(1895,8449626711987856973988),(1896,8412679160296561352741),(1897,13909236889828251287559),(1898,12027736547755672788998),(1899,170980367065173),(1900,3468379745758382317621),(1901,3800484194429417627686),(1902,1135017066924834897),(1903,6752269527285920596103),(1904,1139547607204798632),(1905,2150158272886700134584118252052486),(1906,8449599694789079015572),(1907,8560081978854747611269),(1908,1639378441399214124),(1909,178283314408939000453610389508),(1910,262470492037476332790507159556),(1911,9335047910074916995096),(1912,12101532534548770398276),(1913,869299191888019480),(1914,869299193499590801),(1915,130881457479341632779640870),(1916,13909340484717529980966),(1917,1139538264443191472),(1918,16980222149),(1919,11363649242107862130708),(1920,1044931881915957381),(1921,954848886466486293),(1922,67103352950436192794558599),(1923,968389931113570457),(1924,8707908163811694452869),(1925,28412966877254315602550804),(1926,14610298740171107565634),(1927,9224444022223850102956),(1928,17614096571487847391846150224063021060),(1929,990909029500002437),(1930,129205569839158),(1931,129205569724456),(1932,36573843380487762640928788),(1933,2072811),(1934,15771344981),(1935,544992733677674549),(1936,89464348029142593159110664),(1937,7969952814327443906713),(1938,4464580474287509880870),(1939,2150187984958800258232302042628102),(1940,581897409368253301387074265175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ca441b857d0e65 0x321c0bc8183149a 0x1a4434a8c7d0246 0x3ca626284c10976) (w 0x37ba795c1470715 0x3cb678d8a4d0b2e 0x199432e8ae11331 0x30ba15dc2bd0576)) (q (w 0x47c5118941166e 0x185215ec0eb024e 0x13142608bbd07b6 0x962570cf2d1283) (w 0xaf41ba8183052e 0x12ec15c8caf0cba 0x293479484c50982 0xfec5708a411e36))) (q (q (w 0xdbc0738804852f 0x190a073cdf102fa 0x39c15e865b0576 0x3ca4349868f052e) (w 0xfec5708f1b149a 0x2b8437e40e79482 0x25dc1338d30852f 0x1e403b89cb1332)) (q (w 0x5140c0805713e6 0x39c41b8d37100a 0x3ca457082971492 0x131426084bb0616) (w 0x3c92073ca4107f6 0x3c54332833d04ce 0x3c6c52642978776 0x290414b8f168573)))) (q (q (q (w 0x60a14bc0e71366 0x316215dc18101be 0x2aec1b242bd8b8e 0xa5c37e8a4887f7) (w 0x1a4e1338b7c852f 0x1b3a402c56f1281 0x130425d86910672 0x201441b85950d1e)) (q (w 0xa5c26284c10976 0x1fd43498f148d9f 0x29041dd86f71172 0x27ba402c9990cb6) (w 0x1a46578f1d0a42 0x232c3388a23145e 0x2014524859d0b2e 0xce419a88ab1332))) (q (q (w 0x26cc26284c10976 0x1b3c32d829701ce 0xa5e133838081cf 0x25844e581f119cd) (w 0x1941dd83db07aa 0xce419a88ab1332 0x130426280e71d86 0x5a2073ca410976)) (q (w 0x40c0b344bb83e2 0x1a4434a87348d9f 0x150475040e781ce 0x1b8432748059d06) (w 0x27be1338d8292c3 0xe22524c267051d 0x18e255dc3871c0e 0x2ae45284ae19836))))) (q (q (q (q (w 0x295c70383869573 0x11546004b378696 0x30063c78e34977b 0x111260dc7551905) (w 0x2fe41bf4c2f8062 0x5e608e817897f3 0x2c027804b1a51 0x339e08a817c9907)) (q (w 0x34a609d811502fd 0x15da69bc1470301 0x22e43fa8d019a02 0x15726c1c8af14e6) (w 0xefc3cf4e0786ba 0xb2c16786389d43 0xcfc1a08cd69e2b 0x3c6e20f89729e2f))) (q (q (w 0x1b262ac45518a9 0x117c43d406d8ed2 0x1d0456d8a4c8ed3 0x39e07389e10d1e) (w 0x21ee45c87f5052d 0x1ac4d98103196d 0x28e420f8209015e 0x3c960a3838c949b)) (q (w 0x5ea794c06b0521 0x3a1a796c5871bb2 0x2ce462a4e8780a6 0x1f344504f2f94e6) (w 0x3cce029846e9e63 0x329a5bfc66716fd 0x1b4279acaff1102 0x3cde073868f0d22)))) (q (q (q (w 0x20fc5398b3919bd 0x285478e8535173a 0x39d42cf8a2f1446 0x3cdc32d86951ba6) (w 0x1cd266fc6fd0c56 0x15bc34886951282 0x26cc5308f1a9283 0x146447080af103e)) (q (w 0x288c33f86d31332 0x28bc61a858f142a 0x1bf466f891f1282 0x196c073868f0d22) (w 0x39e52086311e6e 0x3cdc07386711471 0x1a3e29a855481cf 0x250679b867f1331))) (q (q (w 0x1db41bd86e314a1 0x32c444588890fea 0x18541f389cb04ce 0x1cd439983bb0bf2) (w 0x131426086910d2a 0x19c451c88cb1282 0x130679b8a41145e 0x3c745268dd3123d)) (q (w 0x27844a0856f1196 0x130466a8a2301ce 0x5f2073cf370ce2 0x1c40c044c18242) (w 0x131620c8c7080e3 0x8d41b0469181d6 0x232e026846e8d2b 0x37ba48fc41f0ab1)))))) (q (q (q (q (q (w 0x18da073c2b901ce 0x3bb211ec63b047a 0xcfc1b042b981de 0x266640a842e9283) (w 0x26ce081841f1685 0x173620f85cd1b51 0xc4611883110521 0x272e11b84290c75)) (q (w 0x2786134845f0c59 0x1d3250ac06b090d 0x2fe2511c7c704ca 0x642517c039006e) (w 0x1dfc3db4a398732 0x4ac603426f84de 0x293603484849483 0x233a0bcc07f02f1))) (q (q (w 0x1da25a1c601151a 0xbcc3284bf984da 0x165472c4c0785d6 0x337e33a825c98e3) (w 0x2b02260c2190981 0x36a65ce8ac1883e 0x1d326f7c04d03bd 0xf41474e598216)) (q (w 0x3cde23180391e3b 0x16c3aa85771036 0xa3c132874a9e73 0x13f479b8f39102e) (w 0x15dc08080f114ba 0x15da79cce3d0a6a 0x155279dc75508be 0x297226cc42509b2)))) (q (q (q (w 0xd244524f3d94e6 0x1942158c68d0562 0x22841bf86e10d6e 0x36621a4cf3b04ce) (w 0xac44168a5d08b6 0x29cc29a80030e9a 0x16c78e4d999672 0xac278ec7550aee)) (q (w 0x16b40e742b18d16 0x2e7422b84cd0f9e 0x2b1429a88e1083e 0x22dc41288b114c2) (w 0x118a0e7c4fd0202 0x1d5440d84b30b9a 0x173621285548b5b 0x1a247764f3f8966))) (q (q (w 0x3d0613389671a5a 0x205c141885b0f85 0x3d0460d84631a5a 0x134c20f8429145e) (w 0x155c2ac81671c3e 0x2b1445c87910fea 0x38f459c88b114c2 0x297429a857709fa)) (q (w 0xa0e37b88af14e6 0x73c26687cf0b59 0x2b1460d88e1083e 0x22dc41288b114c2) (w 0x73e078810109fa 0x9c2266c5d313c9 0x9c6146829105c6 0x349a2d6c04f18f5))))) (q (q (q (q (w 0x364c470c5570c36 0x14d437b88b1158a 0x3c42fd8d989c7b 0x27844e584d91c7a) (w 0x2b141ac85350c56 0x22bc59c88b114c2 0x23826cccd930dee 0x1bdc4588ac50a6a)) (q (w 0x3d0e01e828c91c3 0x15da7a2c05b0aee 0x1f0429a8f45039e 0x367c4578a731172) (w 0x1bdc6c98d9911c2 0x15646cf863a9b33 0x29845628409081e 0x1fec58683c8881f))) (q (q (w 0x1d2c17984b30686 0x259c79d84d906fe 0x18ac13389e110f6 0x298456288b90fea) (w 0x15dc27e8b391162 0x22bc5398a5d0a6a 0xa0c07881010dee 0x1dfc3fd83c890f7)) (q (w 0x8c421382e51b3f 0x115c1c08343051e 0x994769805b1e8a 0x1f043fa887b039e) (w 0x15dc27e82831172 0x22bc5398a5d0a6a 0x34fc1c044278dee 0x34d4132830b03ce)))) (q (q (q (w 0x259c20f81cf1e72 0x109c34487cf13be 0x36642bb828314ba 0x29845398b39081e) (w 0x22bc3fa87910f82 0x14d437b88b91162 0x17e43eb41cf8e86 0x1d0c4c389851b26)) (q (w 0x28e43b34283839e 0x33b41a281fb03e2 0x1e643b5875500de 0x107c2148a2f0966) (w 0x5940b38e1f09a6 0x15dc27e85570ab2 0x12ca037ca5d0a6a 0x18ac79d84d90bf6))) (q (q (w 0x15dc27e89971312 0x26545398a5d0a6a 0xa0c037810101e2 0x1e445628a6114e6) (w 0x22c445788b70fea 0x26244cb86f71172 0x37b44e2406f839e 0x1d543c18f44839f)) (q (w 0x3d12141c7b51e3a 0xac43d880030482 0x13f44b88a730552 0x39741418d930aee) (w 0x29cc71e810101e2 0x1bdc45c87c1115e 0xe29a835900de 0xabc50a83491835))))))) (q (q (q (q (q (q (w 0x186c4b886171a6a 0x2ce43c887f50006 0xa0c2a988b7104a 0x1f0471e810101e2) (w 0x39741ac806f1172 0x22bc539857709fa 0xe6c985350dee 0x5a2120c70b1149)) (q (w 0x19cc24d42a98c3e 0x1e0c14642af80ae 0x306c3d982671492 0xabc15442b18ea6) (w 0x277c259841b13aa 0x13f4226879113b6 0x3c472e82830aee 0x22bc5398e3d0202))) (q (q (w 0xd6403788b90f82 0x2b1400185550832 0x17ec29a86f71162 0x1bd42b785a51b26) (w 0xe3a1815d0a9e 0x1f047698bc31e89 0xabe4578a731172 0xd261468783051d)) (q (w 0x171c4b885d30955 0x2d3c0e789ce881f 0x28f41078e70884f 0xf22255c93b12b6) (w 0xd0c328861785e6 0x99c1c0837f0dc2 0xabc3a58c1b0ff6 0x2ce445c87f5084e)))) (q (q (q (w 0xfb44578a730aee 0xabe72e80eb0e7a 0x24fc4af86b311f1 0x106c0b484b3040e) (w 0x103c2aa82af00d6 0xa0c00185fb0c02 0x3c472e857709fa 0x364c71e80fd0202)) (q (w 0x1e443e08ac514e6 0x1bdc45c88b1115e 0xe03783590a6a 0xa0e00c84790859) (w 0x264c6f6873d1339 0xda2001c06f0006 0xeb41b4406f8e3e 0xacc3fb42af846a))) (q (q (w 0xb3c34f42b38772 0x1840b342cf86d2 0x1cf44db43b98202 0x1d0c4fa89a0881f) (w 0x18044a588e1173e 0x2382001c0031b26 0xe6c980030206 0x109e1d5823906d1)) (q (w 0x2b92359c079111d 0x47c5a74767823e 0x26dc3f189ac8ed7 0x1dae3b589b88f07) (w 0x11541338b730859 0x113c77642838506 0x1dac49747998842 0x1ec6377838e8ed7))))) (q (q (q (q (w 0x248a3dac3971149 0x8643b347cf9a96 0x1fde1ea83888ecf 0x24323b3c7671611) (w 0x1d9c3e7476b8ed6 0x329243dc76b0ecf 0xf4415f48f981ce 0x285607383890796)) (q (w 0x2292517c0151aa5 0x9c2346c68d0d16 0xc3c3e342718f6e 0x8bc1d583688f6f) (w 0x8d416788ac9473 0x25f64be8554859f 0x25fa063c0c700d9 0x1abc323497f883e))) (q (q (w 0x1dae3b589a095cb 0x113c22a87c907e1 0xfc43e4824087e3 0x39c7624241889e) (w 0xf7e07383de9613 0x19223dbc3130f6d 0x25025b9c6a10ce6 0x31c14749418752)) (q (w 0xe5c41840c7852a 0x8cc57943978b5e 0xbc405945af8216 0x6ae0d583f88167) (w 0x2292178c6b712cd 0x2f0e1bd88318736 0xe541bd83990365 0x1b406287b70686)))) (q (q (q (w 0x135c60d82b104ce 0x1d342a9842d0942 0x1ed41b140c5852a 0xfc43cc83410482) (w 0x32044d641b38a6a 0x1d5444a82ce8563 0x6ca167c4290682 0x355c4ad41b388ae)) (q (w 0xe663f18395938a 0x1aec1c7804b04f5 0x154e39b87390dd6 0x1e6620d84570f31) (w 0x78a1cacded0729 0x78e09f83e70aa6 0x154e2bb80391e85 0x1ed65308ac512f9))) (q (q (w 0x27844ae8d57138d 0x1ed42128f0d0e9a 0x22bc59c85f90a6a 0x22c4530823510b6) (w 0x42c14a86010dee 0x84c0f147b581ee 0x279449189cf12ca 0x155c2e386010732)) (q (w 0xe524bec5f90a6a 0x8640f143958bf2 0x248c4e7894512ca 0x424300839513ca) (w 0x22421cac5f912fa 0x57c16748918e9a 0x8d42ab855906ca 0x25f63008964859f)))))) (q (q (q (q (q (w 0x273c4a2821903c6 0x17e43da89e51246 0x8d42a982cf0212 0x1f043a1839514e6) (w 0x2b145308d93115e 0x1bdc45c87611162 0x78e29a8003052a 0x1942167c3d519b1)) (q (w 0xe561a0833f19ae 0x1ed611783b306d1 0x17fc5bb81b30aed 0x155c2ac8e1f09a6) (w 0x16bc53988b1158a 0x22bc34688b90ec2 0x6ce29a86f7067a 0x15dc1bf82671835))) (q (q (w 0x3c344b885550836 0x3dc711874d0bfe 0x364c00182950366 0x29cc4588ac50fea) (w 0x1a3445c87610b5e 0x1bdc19e8ed3115e 0x17320d9c1e30a6a 0x1d342ff8f0d12e2)) (q (w 0x8d457980f71c46 0x16bc3468ed30366 0xa5429a81e3067a 0x1d844578d930006) (w 0x1bdc4588ac51172 0x78e2e985568367 0x15da269c3d50e6d 0x1cf40d945af88c6)))) (q (q (q (w 0x115c02f84828367 0x195e13386568b9b 0x26825bbc4570aed 0xe62167c99f059e) (w 0x22c456285570b8e 0x32e42fc85350dee 0x6cc6c980030c02 0x32960a1888e8733)) (q (w 0x354e4db8b4f139d 0x36660738da51391 0x354c2fc8d4f039d 0xe640d98d9301d6) (w 0x8400c828c839f 0x306a1cccd2d0eaa 0x29126d2c01f0f32 0xe41a44e1f84ce))) (q (q (w 0x15da72ec2651c7b 0x1eb43a582651c7a 0x38f635782568f5b 0x3362738c26708c5) (w 0x39c52f4ec58776 0xafe07382be94bf 0xf3205cc0e70171 0x39c58743cd81ce)) (q (w 0x30ce0738c32961f 0x333258cc0e71631 0x39c4994ccd81ce 0x2607380089267) (w 0x32190c0e70641 0x39c007400d81ce 0x31060738c40801f 0x353218dc0e70635))))) (q (q (q (q (w 0x39c4984d4d81ce 0x380e0738e029263 0xc924a8c0e712a1 0x39c623432581ce) (w 0x43e073810e988f 0x243a708c0e71c21 0x39c574490f81ce 0xa1e073828695d3)) (q (w 0x2e024bac0e712e9 0x39c7874b8181ce 0x1edc1618d6081cf 0x3cdc1a187af1af6) (w 0x1e6476985531cba 0x14d43d688171b4a 0x29cc45c87c10fea 0x22923ccc01f115e))) (q (q (w 0xd0c5e147af8686 0x14d43cc85769787 0x29cc00182950366 0x1c5c0e786f7115e) (w 0x9fc6c985fb0bfe 0x277c1098c328f33 0x1e6448e8a3712be 0x9fc6c986010006)) (q (w 0x200c6b788a48f33 0x12c640b881b0962 0x106c1f888310481 0x1a3413084b108c6) (w 0x3646968ced0aee 0xa5429a87990002 0x29cc45c87f50006 0x1c5c0e786f7115e)))) (q (q (q (w 0x364c2fd85ff0c02 0xbcc1bd40d984fe 0x195c32a86b70dc2 0x2cc063424184ce) (w 0x80412080c50702 0x132c20d84d700da 0x18043bd87a10966 0x4346c985fb0bfe)) (q (w 0x1eb43ba83991142 0x1d1c3d583490a6a 0x22bc5398b390ed2 0xc14a87f51a5a) (w 0x1f0400f82670366 0x1c5c0e786f71172 0xa0c32b401f84fe 0x1da400f84a70d12))) (q (q (w 0xa5406c82671a5a 0x22e43e087f50006 0x1bdc4578b3914e6 0x7e13f8717039e) (w 0x1c5c3fe87e30955 0x1554036c5c70baa 0x2b142fc8535003e 0x364c30086f71162)) (q (w 0x7c0368556803f 0x22c456285f90a6a 0x1d0c6c986010dee 0x1b61098c46803f) (w 0x1cf449189e512ca 0x364c300801f0006 0x1cf452540b384fe 0x31e09b888e818b)))))))) (q (q (q (q (q (q (q (w 0x22a206cc7070f5d 0xfb46ce410d8012 0x32e200fc01f0166 0x18043b58cf919b2) (w 0x2b142ab80f50bf2 0x6cc29a86f71162 0x1cf413f8d930006 0xb3c64b85528167)) (q (w 0x18047868cb90e9a 0x26da0e7c5f9052a 0x2cc0e74241859e 0x6cc6c98429084a) (w 0x1cf400f827f0006 0x22bc53988b90f82 0x22c4562855701d6 0x2b142aa85350dee))) (q (q (w 0x2ce29a86f71162 0x60008f410b5d 0x8c479b82e50f95 0x27842bb83430702) (w 0x1d3476982650aa6 0x3c343e488190002 0x1f043fa85ff0bf6 0x22bc59c8a731172)) (q (w 0x185c1c040019d26 0x18ac4b382671786 0x10a400041cf9672 0x2e742aa8425052a) (w 0x3a4c29a88b1158a 0xc6c980b3003e 0x21ec167400184fe 0x17e430085d51972)))) (q (q (q (w 0x18c439e80010b8e 0xc6c981b3003e 0x1d9c3fe40b384fe 0x25c440181cf135e) (w 0x14d430085ff0baa 0x18c400182950366 0x364c00085c70e7a 0x22e43fa88af04fe)) (q (w 0x1d0c00f80b31d26 0x24007889c8003 0x6ce007888e8167 0x24007800d1145) (w 0x33641f48ccc839f 0x28fc4b38d988507 0x17e437b88af1672 0x292c344801f1b26))) (q (q (w 0x241a000c73d0002 0x248a001c0010006 0x3cec259401f8e7a 0x15546a380f1084a) (w 0xb9629a8dcf0aae 0xd264e387d713b9 0x344c10a820f11b9 0x29cc172834887e3)) (q (w 0x1bdc45888af158a 0xd262fd85ff0bf2 0x7a231c73d12c9 0xf6c77943498692) (w 0xaa2253c90d1206 0x15dc2128f270072 0x29cc5ce855505ca 0x22c44578791158a))))) (q (q (q (q (w 0x23ac25386f71172 0x17fc2fd834906ee 0xaa630080010a6a 0x41a4c06d1291) (w 0x1cf472b8964894f 0x3b4a154c2a9094e 0xaa46ce44a7867a 0x12ae52f83fe8553)) (q (w 0xcd40448681168a 0x135e5568cdc8963 0x37ca154c6010551 0x28f22a9c24b0cea) (w 0xc075873d1c96 0x1cf447089228b5f 0x2e6a154c2a90b5e 0x42448085af866a))) (q (q (w 0x185e00189091206 0x2e7c08185af1295 0x185e00186010c2e 0x436007800d0219) (w 0x38c2154c2a90c2d 0x1cfa30bc675048e 0xd22154c5350552 0x25221a4c0010c02)) (q (w 0x42449489f50c02 0xd2415447079306 0x1e7430084628693 0xaa61548349066a) (w 0xd2633a82471d59 0x118e09f83e71701 0x36723b3c13f1d61 0xf7c66242a98552)))) (q (q (q (w 0x33e4569894c8ed3 0x35d4769476b925a 0x15dc1728da5135e 0x22bc5628a730aaa) (w 0x14d43b586f71162 0x3ac38684d311d6 0x1c5c3e780f101fa 0x388c5628f3e85cb)) (q (w 0x242c37b84a71162 0x23ac29a82e50206 0x17ec39f870d09a6 0xaa429a86010bfe) (w 0x2ba41fe42e58bf2 0x27d449d44a7879a 0xac4725876b92b6 0x3ac6a580fd0206))) (q (q (w 0x1cfc300870d0006 0xe15482e50a6a 0xdbc587834d15d1 0x34ec58142b186ea) (w 0x24007885c85cb 0x3ac64387068e7f 0x84c4588ac50aae 0x429a89490dee)) (q (w 0xaa400182e50c02 0x1c1e68e8ccc8007 0x18e23bac3e91c81 0x2a1c154477b8c56) (w 0xd344d240038006 0xaa412182828553 0xa0e5a7836f06ea 0xe8c1c381d90251)))))) (q (q (q (q (q (w 0x4a65c082bf06a2 0x766125867b1be5 0x6ca001c7430005 0x1f2a0d9c009001a) (w 0xafa3ccc3a50756 0x1ebe1f487ad87c2 0x3abc31647fd8e72 0x18ac31d4803953a)) (q (w 0x21761f487389063 0x2e7c48081091211 0x229635a873890f7 0x2c2a001c6190005) (w 0xcac15f48a98286 0x7a469348dd863e 0x257e1938b9691c3 0x2ed2543c9f51291))) (q (q (w 0xf7415f4aad8496 0x1f3c48643e387c6 0xc74193812895a7 0x375c094c3d507fe) (w 0x364a585c70d063b 0x1a0424d40038006 0x2f0e1ea8b02961f 0x11cc28785110e65)) (q (w 0x2fa428a86149867 0xf7c5c04c8799b2 0x32e62f38d08992f 0x3422689c6c10e55) (w 0x1526a3c60b0c26 0x4202ac2750176 0x46004800f001a 0x242a05dcde3192d)))) (q (q (q (w 0x257c1ff4c2d985a 0x31ec1398aef0252 0x1f42094c34b07aa 0x32944e747058e0a) (w 0xeac11c83608fa3 0x1cfe006873e92bf 0xafa059c00d0165 0xffc67883cb8796)) (q (w 0x65e0cb84a6994b 0xccc05244a78382 0x129c0df83fd09da 0xa92052c197079a) (w 0x92c75d867b15d2 0xf2e1e883ca832f 0xf4614d8cdf0545 0x1d521fec4211e21))) (q (q (w 0x1362253c0f10202 0x13b65308ac50c56 0x332473683dd1631 0x254420143dd9152) (w 0x35be5398a8c99bf 0x292c3a182e513bd 0xc00089970e7a 0x53c0a48a048003)) (q (w 0x250c07e89208007 0x35ee20c84989aeb 0x28126c9c435092d 0x48c08988c915fa) (w 0x36662ea8c4295fb 0x281257ec34b15f9 0x29209bc137027a 0xafa052ca5b160e))))) (q (q (q (q (w 0xccc47e4a5b98f2 0x31e63008a5c960f 0x250c6ba81fd17b9 0x1dc5024da59242) (w 0x38c630588c29be7 0x2e72282c5051875 0x281226bc53509ae 0x19d43214e5d808a)) (q (w 0x17546d24ead8d42 0x2f1c15f4da59286 0xa9417c8ebb191a 0x2fe43aa42a18542) (w 0x223a17cca530966 0x334a5e3c07f00ee 0x3372669c2bf069a 0x2c9463a4eaf8a6a))) (q (q (w 0x92c1504b2598ee 0x31d601e8c1a8543 0x385263bc7ed06f9 0x385632286430062) (w 0x3ac622f826d1081 0xdd41a68243057d 0x174c5ee4ed386de 0x318663085549de7)) (q (w 0x37ba3c9c7930aa9 0x1ae44614def80a2 0x2ddc22b8c569e1f 0x315e6e18ccc96ef) (w 0xe1257ecafd169d 0x290c3928c6d0c56 0x37c2ab88f9108a 0x28ec11682430266)))) (q (q (q (w 0x2ab45a78bb51402 0x4ce6ba834b0a9e 0x2bf43a0812913c5 0xf7c52d8c868253) (w 0x2d0439381330b6e 0x32843868d4f1a92 0x293c57e834b0a6a 0x2734000856f0252)) (q (w 0xfca094ce890002 0x1dc20b41338e32 0x19d41508ead00fe 0x278a1c2c24b124e) (w 0x10cc32443f385ca 0x12c450b47198d46 0x29cc43186270a42 0x258c47e860114ba))) (q (q (w 0x2bbc0f38213043a 0x23e626b8a428963 0x392a556c0011476 0xa9402b8bdf01d6) (w 0x248419a824b0cea 0x310c1218c1e95fb 0x258c1ff860114be 0x297a60fcaef041e)) (q (w 0x15c5a2cb03168a 0x1a0460f8d7517be 0x248457e8aad142e 0x2bbc19a81e70962) (w 0x14d43a085d313c6 0x47c59244b18002 0x2bf63098e30955b 0x1b5260fc00111f1))))))) (q (q (q (q (q (q (w 0x63c35d8d4f863e 0x1a046a48b3d19a6 0x12cc054875499a7 0x62427d84251aca) (w 0x74c0eb85550c4e 0xf043d48ac510c6 0x258c429884d14e6 0xa0c2fc8afd14ba)) (q (w 0x14d407580f5020e 0x251c1f6837711d6 0x2a6101870d1682 0x5dc6a683e103c1) (w 0x11342dd896900aa 0x15dc09b8a050be2 0x29cc09181131552 0x180441f828312c6))) (q (q (w 0x2a462185570bf2 0x251c1f685350a9e 0x22451d870d1682 0x1564a18a170d02) (w 0x152054c3e111b9 0x307c50b813799a6 0x1c345a083851476 0x409484b1149e)) (q (w 0x1ae42878b688253 0x2b6c0c788c3175e 0x285c0f0cb3d0d02 0x37b451d88f91b4a) (w 0x1c345a081290b4a 0x14d42b7854f128e 0x4a600084b1149e 0xfca27dc5b70be1)))) (q (q (q (w 0x42588a4f0252 0x4ce099884c8253 0x3182094ce890251 0x3a244da43f3883e) (w 0x4a600081290963 0x18ac26b813319b9 0x25841be41338a6a 0x214c42787f5110e)) (q (w 0x1c1c4a5496199ba 0x25825d7c5f90c02 0x33645b483bb0d6a 0x2134562835a92c3) (w 0x107c29a8cdd1096 0x4f4063435b8c56 0x127c2838472818f 0x13f463a413d8936))) (q (q (w 0x14d42bb8a5d06fe 0x31442094c1f867a 0x31d629a8dfa98a3 0x115c5bb803717ad) (w 0x3bc453a8a5c806f 0x388c3a689711e1a 0x29d62e880f70216 0xdf477883bd1d41)) (q (w 0x211411c87f51046 0x29d42ac8b211092 0x107c01b85d10b92 0x393a01bc535067a) (w 0x2c8619e8b85163a 0x5260a4814f111d 0x18045bbc3c11db1 0x20fc5398eae99a7))))) (q (q (q (q (w 0x1ffe17587fe9b87 0x1d045274dfb86fe 0x44f180011c63 0x2e142908ac69c97) (w 0x86410e894311fa 0x37dc4a14ac783ce 0x180456384069d43 0x14d42e9879d12c6)) (q (w 0x2b1e19a80011242 0x24846ad82191d41 0xe0c10c8d3e9ab7 0x214c08487f51286) (w 0x273419e8a5d1886 0x1e744b186011ab6 0x2245a8825f0ba6 0x248419a8ac7142e))) (q (q (w 0x452781290002 0x19c0b143839c96 0x36840f3821511fa 0x40c2ab88490f22) (w 0x409485d30a6a 0x2f7c23d8626958f 0x258c30081f514d6 0x2b145398865158e)) (q (w 0x14d42e98557107e 0x2b1e09481030002 0x3a9a6adc5290dad 0x21243c88da103ce) (w 0x174c29a81030aae 0x15c1424da1949e 0x29ac5ef8627089a 0x36844b1860103ea)))) (q (q (q (w 0x20fc5628a7310ca 0x1a042d285d30aae 0x15bc2a78ac7142e 0x392c0008a4f0a6a) (w 0x4a41c1810302ba 0xe0e0f98164850b 0x7ce0f983c11505 0x3c2a142ce890509)) (q (w 0x1a5c7224ac78c02 0x117c22d8eec9b43 0x392e1368ebe9c8b 0x5e408883dd1409) (w 0x5e609f820b19c2 0x179c2aa818f1af5 0x388c1b143dd8b8e 0x20bc1de83a51d62))) (q (q (w 0x13b441484b30f8a 0xa1438b85351636 0x20be3158129067a 0x35ee3008ed7119d) (w 0x4a419e882f18ed 0x23b64768a5c905f 0x40c63bc20918fd 0x3ab6762837c9d43)) (q (w 0x3abe2ac88490fea 0x2734501803711f1 0x18044b182851aae 0xde09480010bf2) (w 0x3ac6136845f17ad 0x25c47118ec59486 0x273419e8a030a6a 0xefc75f4e239aae)))))) (q (q (q (q (q (w 0x257c60f8bf9077a 0x1d845398b3906fa 0x1554424883f0fea 0x273419e8a031c46) (w 0x429a82851aae 0x307e094810b01ee 0x10947868ec50e99 0x3dc0858037183e)) (q (w 0x273419e85ff1406 0x18044b182851aae 0x429a81290bf2 0xcf429a8eae806f) (w 0x18044b18d57139a 0x409482850bf2 0x64406e882a983f 0x3ac41de874d0e16))) (q (q (w 0x1c5c29a862b105e 0x290c094833d050a 0x3c343e487c50f2a 0xdc60f84250852) (w 0x17fc50185351642 0xa146ab89cd0bf6 0x42fc860112c6 0x395c4f140378252)) (q (w 0x371435b40dd9242 0x372385ca43153a 0x43008963006e 0x156479e883e806f) (w 0xafa3cac535083e 0x391454e47c58d52 0x378c5848a430d6a 0x16ac643482b9406)))) (q (q (q (w 0xf746f1882b07be 0x213c562888709da 0x14d42b78a5d109a 0x250c08580f7050a) (w 0x290c34081290212 0x20ae61983dd8002 0x2324717807f0b42 0x338476f8139027e)) (q (w 0xa14386856f0a9e 0x4a4084894301d6 0xe423f45a18002 0x2e742908a75090e) (w 0x285a417c535083e 0x2b14411882f1056 0x15bc52e884d109e 0x82c142870d1406))) (q (q (w 0x4244a1821711fa 0x16840b880010252 0x12345a4482b8286 0x5fc142868107ba) (w 0x208c4178a170112 0x2974426884f158a 0x85c47e80eb1406 0x4244a185a10416)) (q (w 0x44158c970252 0x2c246898498842f 0x50c3408de31866 0x2ec044870d0ade) (w 0x1e542ac8a170832 0x310c42685c7158a 0xa14000853514ba 0x3b143a940bb842e))))) (q (q (q (q (w 0x280c29a80f70216 0xe5c3194217867a 0x310c1b183650ab2 0x257c3e587cd042e) (w 0xef41df8761158a 0x29744768853109a 0x14d405d89cd067a 0xa1438b81290002)) (q (w 0x250c0848d988177 0x4a405d89e31caa 0xde01b80011242 0xa1205dcaeb15f9) (w 0x401b8a3b1bda 0x85e1ef8c86806f 0x1a843a888dd1d3d 0x17bc2f388c30cea))) (q (q (w 0xcd477d43979552 0xa1405d8d5687bb 0x30a05dc001139a 0x15cc31384f508f6) (w 0x109c0da85f90026 0x29cc4328d5702d6 0x2b143c887610f42 0x2e142ea8849107e)) (q (w 0x14d405d8943075a 0x8240948103050a 0x2ee01b8001139a 0x40c05d8ac712c5) (w 0x2ee0008129006e 0x3a82061c3971475 0x139432444278c02 0x19d435087e3045a)))) (q (q (q (w 0x1d846ab836915fa 0x250c1d68b851092 0x28ec21389630186 0x429a89cd0176) (w 0x4a401b8103050a 0x214c3b08a6e8177 0x31fc52e88ed07de 0x29ba1f7c33d0206)) (q (w 0xefc58d87cd0756 0x2f743c48971077a 0x82471b85ff1506 0x14d405d83ef0757) (w 0xdc08180011406 0xb2c15940bb8252 0x5742b78b0a8567 0x17540ff8bdc8597))) (q (q (w 0x18042d78962877b 0xeec5838402877f 0x31fc47681e7040e 0xcf41de8943077e) (w 0x2ec4f182cb139a 0x429a80370206 0x2efa01bc2850252 0x14842424129845a)) (q (w 0xb2e2e387e2850b 0x1e4a1dec78702c9 0x21343818ac514c2 0x107c29a8cdd06b6) (w 0x184c059435b8c56 0x14d41d543bf8c16 0xfbc081837711d6 0xfbe2f78cb88757))))))))) (q (q (q (q (q (q (q (q (w 0x2f5a213cb390a7d 0x3252132c26508ae 0x19c451a447b8a42 0x21d43e084268b43) (w 0x18ac11a863910fe 0x297c6434427867a 0x18ce70789128b5f 0x38ca381c72914bd)) (q (w 0x153c319879588ea 0x1b1c18d482b8ade 0x20be5c388bc8d8f 0x37e245ec6cb16a5) (w 0x251c55485f10b6e 0x2b6c45e870d15b6 0x20ac45ec54f0df6 0x276c5c5882e9057))) (q (q (w 0x1a5c2e38c3113aa 0x38e43868adb0e4e 0x243429a8e89130e 0x107c592482b9056) (w 0x1c5c45e8ad2905f 0x17e455c8656917b 0x1c3439a8cd90d6a 0x62c4d0497188aa)) (q (w 0x2eaa415c82b117a 0x81c07148bd840e 0x1bf405b86fa81c7 0x29be2b7854f016f) (w 0x2c9a415c82b02ba 0x35e40b34a758dc2 0xff620483fc9573 0x21143b08c6d1159)))) (q (q (q (w 0x2e8c55d4b079092 0xc0c1c64b0b870e 0x2e1e59a88ac964b 0x33641f487291999) (w 0x112e22584989757 0x59a415ce7b1055 0x167c4c64c1f8fc2 0x89c4084c33920e)) (q (w 0x16dc4614cb98216 0xcc77e84449aaf 0x250a6bcc6410c86 0x29d465c4d998baa) (w 0x191265cc10b0852 0x19126fcc6411c7a 0x189a711c43b04aa 0x1b5a717c8fd0a42))) (q (q (w 0x254421989750a4a 0x1b9c32186410e1e 0x190e3508c810ea2 0x25d63868c8112d5) (w 0x272c29f4e3d932a 0x1fc453087bd110e 0xcf411a862b0fda 0xcf4133837f1cf7)) (q (w 0x2554321895a9d43 0x3ac669d83fe9d5f 0x32ae109813f1955 0x310a762cded1475) (w 0x1a0c47e4ed79cce 0x190e33986429db3 0xd2c1ea8ca1166d 0x212477b883e966f))))) (q (q (q (q (w 0x344364edf8aae 0x34fa77bc00f0012 0x1f841b44d3f83ce 0x3bf63a889509df7) (w 0x276a785c66513b9 0x2774788c65d1902 0x20ac4f180010e1a 0x28c461482b9c06)) (q (w 0x36b40e081c50332 0x32e421389be8333 0x1aa435f85c71612 0x1c3456d87270d2e) (w 0x19f45078a11046a 0x70629a86fb0cb6 0x70465cce0f134d 0xe3c1818b6a8383))) (q (q (w 0x1dea1f1c2bf07c6 0x2dae636877b8cc2 0xf7c35c8d570e6d 0x1c9c35486a71612) (w 0x2c226abc70d15b6 0x7046ab4f1d8d7e 0x3c9c75089cc9e4f 0x26d451d8a430cc2)) (q (w 0xb5436b41c18382 0x7066f681c09d43 0x7044cd8e0f1319 0x3c763548f1c8383) (w 0x303a793c6fb15b6 0x14d4733866d046a 0x25c43d7895a981f 0x271451a8cd30cce)))) (q (q (q (w 0x14d434b86a9181e 0x26ba3d7cadb1056 0x1aa44268baf14a2 0x14d43868adb031a) (w 0x19b423a8bad135a 0x70479387af135a 0x32043738d788f5f 0x1eba5d7c6710d42)) (q (w 0xd6c4ca47af9862 0xd6e4c186fb0cb6 0xd6c607cc311325 0x1dc21adc1c10f5e) (w 0x20945978ef10b9a 0x173620f866d0a6a 0x21f43368f1b1485 0x3b145238a030b9a))) (q (q (w 0x7041ad89b51336 0x1941028d808383 0x182c3098ef6840b 0x173630581ce86b7) (w 0x6423b8c33d1c9d 0x26c27841918b66 0x1ebe11783608b67 0x3492669c263051d)) (q (w 0x164460b4d258c12 0x1c663398718982f 0x3c124b9c66112e5 0x16446944d798b2a) (w 0x2c462068b109a53 0x12a2620c6111881 0x14ec58644a98592 0x10b6204842c961b)))))) (q (q (q (q (q (w 0x2012524c6651491 0x19b478d48058b1e 0x306e2058c1a9c9f 0x3912154c34b0551) (w 0x198479a4e458816 0x3c1607d88e09de3 0x14fa213c661084d 0x7ac056453f846a)) (q (w 0x7ae32f896e815b 0x2924b7c41f16fd 0x198473d40a5841e 0xa0e158828296ff) (w 0xac639385c717b9 0xf7a73dc06b02cd 0x328455d8da30e52 0x3c6e0e08ca18696))) (q (q (w 0x2eec1dfc3bf0e0d 0x2b1c4a6870d1a92 0x8241584bbb9056 0xac6386882b0a6a) (w 0x1e1c66c8a7d17d5 0x20ac63b8e370bf2 0x182c4a38ec29e6b 0x240c35a8b690c26)) (q (w 0x29cc59c8b4312ce 0x155c424883f0fea 0x1c345a0882b0a6a 0x184c3058ec29e6f) (w 0x2eee5dd890a9e73 0xac448d8f371591 0xbe2158c6fb1776 0x1e4c26c8ced0852)))) (q (q (q (w 0x29cc59c83bb1326 0x2eac5628a6114fa 0x192c3c4878719b2 0x17ec5ea89490c9a) (w 0x2b1c79a8e370bf2 0x20ac29a8c770412 0x261448389970e1a 0x3c6c47582b1132a)) (q (w 0x2fa41f08d4c8563 0x259c4aa86b51a3a 0x20fc3fa8b3917ce 0x155c133870d1092) (w 0x28444158535141e 0x30cc4df8b411862 0xac40ae86fd0b3e 0x3192158cf1b0e1a))) (q (q (w 0x271c37d8b4112de 0x28246a642f98e1a 0x29cc5a1895d1a3a 0x247c424883f0fea) (w 0x1c344158535146a 0xeec42047939862 0x199c22a853512e2 0x21023c9c79304ce)) (q (w 0x1e4c17c48418782 0x14d46e1891e85f3 0xac417c8995181e 0xac674481c11e36) (w 0x1c9c39587110f89 0x1c465b587e485f3 0x1e4e59c87bd0a7d 0xeac3e2cd571399))))) (q (q (q (q (w 0x2484158882b148e 0xeae15889b50562 0x152a4b8c6eb071d 0xd9c502822d00fe) (w 0x1d84454833b06a6 0x21241f384631586 0x5e44a18b85075a 0x26d429a856f0a9e)) (q (w 0x291c41580bb0cb6 0xeac09f81c10562 0x3924054873882f3 0x344c5a443ab8d72) (w 0xeac3838b691b5a 0x285c3868aeb15fa 0x2ec32d8a430cbe 0x2c844a18a470382))) (q (q (w 0x26d44158179139a 0x250c06182b10a6a 0x7044da85351642 0xac40bc89cd1056) (w 0x2ddc15887c48187 0x26d406189630c02 0x2b2a061c2b11056 0x353c76941798ce6)) (q (w 0x2b0e6df865488c7 0xac452186611d89 0x258c35a87fc958f 0x14d45a086011dbe) (w 0x290c6ab89cd1a92 0x99c158870d0bf2 0x27345638ed71486 0x36923fec2b11aae)))) (q (q (q (w 0xeac5548dad00aa 0x355c4e685351bda 0x266c05d865b142e 0x20ac06187fd148e) (w 0x15676b85f90562 0x3b5c02a860112c5 0xaf43f140558562 0x154521865f1476)) (q (w 0x291c3fe899b0176 0xd9202ac82b0562 0xeec05640bb8466 0x30e0228498815b) (w 0xac662586e117ad 0x199c4b78aad17d9 0x26fc4e389c51762 0x15bc71942bd8a6a))) (q (q (w 0x3466689528ffb 0x1ae435d8009001e 0x399452d4aad96d2 0x18045564ac79a92) (w 0x1c2a64ac98bf2 0xdcc37982590a9b 0xeec56488ed0676 0x2cf45758ac7190e)) (q (w 0x3524386854f0ade 0x2c8635a8966958f 0x2554383894706b5 0x15321adcd490e1a) (w 0xdc437982590b7a 0x17e41dd88ed0676 0x399435d89a50e6a 0x352415e862f1a9a))))))) (q (q (q (q (q (q (w 0xfb4386854f0ade 0x368c37e859f1056 0x29bc6188a0901d6 0xdba12cc1c100aa) (w 0x30c44c28ac70dde 0x328448380fd1252 0x9640e0805501d6 0x14d44178992857b)) (q (w 0x1bf46198c310cb6 0x96415e815d0df6 0x9660e0805501d6 0x217215ecda30381) (w 0x290a2a6ca5b15fa 0x21341168a610ef6 0x180419d8a8d06e6 0x1ae42a689631af6))) (q (q (w 0x2aa456d8dad0d2e 0x1540758d4915d6 0x20ac4cd89cd1476 0x70612c82bd0382) (w 0x3914420870712c5 0x19843158c61084a 0x16ac2db8a4304ce 0x2b6c34b84eb0be2)) (q (w 0x1c3429a854f1552 0x3d40838a471056 0x35244a185d500aa 0x28ec15e89cd0382) (w 0x3d66f682591336 0x70649a8109134d 0x1e9c40381ab03a5 0x6ae0f687f314fa)))) (q (q (q (w 0x10420f6ce8901e9 0x2444150843b00f6 0x2bf41d541d983b2 0xeac0cc870684b3) (w 0x82c3868aeb15fa 0x273419e8d7b12c6 0x196c41580eb1aae 0x250c52380f5006e)) (q (w 0x15408189210212 0x7b44da8a1703da 0x35d42d281e08333 0x273409b89470a9e) (w 0x764415856f169e 0x285c52380370cb6 0x3ac07a819903da 0x197c521413780aa))) (q (q (w 0x250c1cb8a3b0333 0x3d401b80550212 0xde09b81ed148e 0x28ec1c283971ae9) (w 0x26d43868b4111f2 0x7b407a8055006e 0x19744ca4037826e 0x20aa02ac96b1326)) (q (w 0xe2201bc0370e86 0x2242a540f58dde 0x246432e891a826f 0x78668382be83b3) (w 0x7b6334865d1421 0x7b450786631469 0x3c004841683db 0x2a2c1c1420b801a))))) (q (q (q (q (w 0xaf603288fc8543 0x2fc21b9c6fb1449 0x2e1a1c2c06b046a 0xd921cbcb1b14c2) (w 0x5921d5c3411ad2 0x17a439f442594c6 0xe5c5d044eb8bc6 0x2fdc017856c872f)) (q (w 0x4ac0e2454b8886 0x17a4461454d812e 0x17a400845a58bc6 0x16f62f685ab8bc6) (w 0x20ae1d383b30f95 0x3ad2417c1191409 0xf42bc48418b6e 0x3c208485d86fe))) (q (q (w 0x23b6221843d001a 0x23e602e845714c9 0x9c201cc0391835 0x14cc2ba42718e96) (w 0x29be265848294c7 0x8d406bc22f01ad 0x2a2e1bb88eb067a 0xe2563c19d001d)) (q (w 0xe62ba85770bfe 0x18525a0c61316d1 0x4325a4c4b50972 0x15d25b5c5e30bd2) (w 0x14f42ba4b778a76 0x33605a80cc970f 0x1d4a5d5c07f1be5 0x20ae41580f3020a)))) (q (q (q (w 0x1c9a5ddc33d0d29 0x281252ac3ad14aa 0x392402785a51d2a 0x32a4116830b053e) (w 0x201c0bd836107f2 0x1fb453e80eb1636 0x71c1e08a8f13e2 0xcf404486810ade)) (q (w 0x9642d24bd5939a 0x1a0455482598bd2 0x2fb45ea896297db 0x378c12e82a497ab) (w 0x39242d287e31e26 0x1ce25f6c0890d02 0x2fc635386c315fa 0xf845f882591521))) (q (q (w 0xcdc46e8e630446 0x2f54340870d17da 0x1c3452a83ed06b2 0x8d4388869484b3) (w 0x1f8c5488a3b0d2e 0x266c19a8bec8e23 0x1ada5eac9e31242 0x150c006474f8e9e)) (q (w 0x2a442b28a050d5a 0x181c4fe85a51e26 0x397a381c703086e 0x1a8421b86731d4a) (w 0x2fc6082881097db 0x303e1b483411a19 0x306e11a8cf71175 0x31862f185430ac9)))))) (q (q (q (q (q (w 0x321a356c6ad1521 0x208c23f841918c2 0x16943564ca9909e 0x133a356c61315fa) (w 0xecc3ff4ccd84ce 0x29f47128a8f06fe 0x5943c487871636 0x32a267bc0fb067a)) (q (w 0x378c51d8a5f0cbe 0x218c31385c70fc6 0x23f42bc852114e6 0x2bbc50b821d08aa) (w 0xfb42b7827f17aa 0x258c0f7860102ba 0x259a577cb291286 0x28ec22d82350e9e))) (q (q (w 0x221c3b687030af2 0x1d743f887f3142e 0x2bbc4cd826706fe 0x18045218359067a) (w 0x41429f470392c6 0x2c6c3de88871dfe 0x1d3e19e87ed0fe2 0x31743f287bd0731)) (q (w 0x34b43a581051022 0x1984315874f1a5e 0x2bbe133833d046a 0x1f8c3568e790b49) (w 0xf6c4cd8aef1476 0x38044e6870301ba 0xfb45218a0302ba 0xd8a06ecb291286)))) (q (q (q (w 0xf141e187cd0766 0x1e243c38b1b1d92 0x180407d833d1c6a 0xf241c983628d5b) (w 0x2a3c1bf82eb0d5a 0x1e243c38b1b14fa 0x355c4e6833d02ca 0x37449080fb03fe)) (q (w 0x234446c87f9106a 0x2ca43a2894311a6 0x376523871707da 0x250a356c33d1c51) (w 0x295435687039652 0x2c6c54d46ad8e1a 0x3ec71a82a10f12 0x278c35687c48543))) (q (q (w 0x2fb429f8a3a8d5b 0x964075801d1336 0x115450b836306c2 0x1ef4443876d0af2) (w 0x1fb43f887f31636 0x295430081f9119e 0x1f3619e83770e1a 0x20841b1822908fd)) (q (w 0x189c43788670ec2 0x1b44369865b0a32 0x237415f85c70d52 0x2a141f483e10e4e) (w 0x230c22a86b90e72 0x295412c87dd142e 0x2bf419e83770e1a 0x8a667987cd12c6))))) (q (q (q (q (w 0x1ae439c80a90da1 0x1f8c35086750b4a 0x3ab2054ccf315fa 0x29541b187df14fa) (w 0x1c2a12cc33d0e1a 0x29cc59c8bf91d82 0x11fc413881d0fea 0x196c50b841908aa)) (q (w 0x2a14368818f0ad2 0x169435486b90da6 0x1c9c46e82bf0bc6 0x41466c83e907c2) (w 0x28ec12c80eb01e6 0x8a430e85ff0152 0x2bf419e8a030e1a 0x1ab449087cd12c6))) (q (q (w 0x278c1018cf31486 0x352415f40a981ba 0x1ce41f4822987c2 0x266c38885a50d72) (w 0xcf43868a550152 0x24843e6896315fa 0x3744f18a430d5a 0x2a63e2870319e6)) (q (w 0xdfc3258a6b1d5d 0x19743318a7d14e6 0x59469387870cb6 0x37619e80fb03fe) (w 0x197445d835d1a4d 0x320456d893b0d2e 0x1f8471242598e1a 0x3a7c2d543e982ca)))) (q (q (q (w 0x18763f186a10cea 0x301c1e182391b91 0x1d8459c8ec906c2 0x1bdc45c88af0fea) (w 0x187449d865d0c56 0x9641f480ff01de 0x24fc492860103ea 0x2ca4475833d01ba)) (q (w 0x9ba356c33506ee 0xecc1d3885d078a 0x29f45398ec9099e 0x38d407d878707d2) (w 0x257449e860103de 0x24a2137c33d147e 0x2ca413780dd0d5a 0x19941338ca281bb))) (q (q (w 0x3c1449e46ad867a 0x374356897512ba 0x11dc48940dd9652 0x1a0431b85790c4e) (w 0x1b545308a7310d6 0x3a6445888af116e 0x1bdc3158a5f0d72 0x246434b86a91d86)) (q (w 0x2b6c2e385e303b2 0x33cc3868aa91902 0x1bda0ecc3351236 0x133c45885790c96) (w 0x11de3ef8b1b14e6 0x19941338d590ded 0x7bc0ec89070e07 0x246c48089030c02)))))))) (q (q (q (q (q (q (w 0x28da06ecb2901ba 0x33dc51f8c810cba 0x76607d81ff1a4e 0x440f584f30d6d) (w 0x227c34087dd126a 0x15c1168753053e 0x5a41b080ff01de 0x23ac67982591a4e)) (q (w 0x2fe43b0879106ee 0x22bc59c8c0714e6 0xdfc12f862b151e 0x197437b88b90fea) (w 0x2ca419a861d1276 0x79c2014011867a 0xf6c19a801104b3 0x76449e86ad1252))) (q (q (w 0x460e38b290e1a 0x3b0c30ec5e31551 0x3ce439c470b8d72 0x3741ed80110e16) (w 0xba43cf401199e6 0x193429d89971326 0x99c135862708b6 0x133c43585790aea)) (q (w 0x22bc45b8a6114e6 0x15434b86f71162 0x2aa46408adb0b8e 0x23ac38683b3074e) (w 0x2fb44c940dd86ee 0x265c3e5898d0472 0x9ac1e1875308aa 0x2a3c5fc857904ce)))) (q (q (q (w 0x1fd45398b39099e 0x23ac37b88b9115e 0x2fb402a42e986ee 0x3cc08282e912ee) (w 0x374712836101d6 0x18040f7847705ca 0x204c4ad40dd867a 0x3ce1d983a71902)) (q (w 0x3cc34a8c8112b5 0x22e445787611672 0xb944a486650dee 0x37619e870d01ba) (w 0x20ac6408eff1469 0x41406b40f3947e 0x3cc34a8e2506c2 0x34bc5c382610786))) (q (q (w 0x1d8453984cf151e 0x1bdc45c88af0fea 0x180417289951c7a 0x1c3406e8a3f12ba) (w 0x35e1bb88eb067a 0x180417287031251 0x2ca406b893d124a 0x39842758aa881af)) (q (w 0x178c65740dd87b6 0x33cc3868aa91902 0x1ab430e81ce81e7 0x39846798e5701ba) (w 0x4600880d707b6 0x3ac5398a631629 0x3c1469388af125e 0x7d478880d78dee))))) (q (q (q (q (w 0x176470442e98c02 0x276c31386370c76 0x7bc20c84370a32 0x1a04497849b093a) (w 0x14ec4ea8d510112 0x116c22a864d0a66 0x21ac2bc8575089a 0x22dc5308a73099e)) (q (w 0x1c5c37b88b1115e 0xd86300837711d6 0xd844578ccd130d 0xba44868f110dee) (w 0x351c39b42e98c02 0x8a41b0c70d19e6 0xba44a78d470eea 0x33cc386801113ba))) (q (q (w 0x178c35485ae8023 0x8a62b78aa915b6 0x2aa42f18e010165 0x8a41ed8e6119e6) (w 0xd2410b42e98022 0x2abc4ea84370bc6 0x1974331898713b6 0x35a10bc7171e16)) (q (w 0x325a06bc60103ea 0x31846f18e2b118a 0x261a23bc5e30a86 0x11dc557841912f6) (w 0x11de38b85e318c2 0x321c275cd4907bd 0x85c06b890d08ee 0x26e44ee856f129e)))) (q (q (q (w 0xd8206bc01105d2 0xba44dc80d707ce 0x4605487430022 0x28ea054c08916a1) (w 0xdfc3a78a170c86 0x266c133833d0eba 0x29cc546836281af 0x5943c487871636)) (q (w 0x1bc41c3421781f6 0xf6c7308d2285d3 0x180417280d688ef 0x2734521847712c6) (w 0x35e59489431aae 0x11de5478c010fe5 0x3ac42008339043d 0x2ca456d86a914be))) (q (q (w 0x176610e84048b5f 0x15e466684551319 0x1484508470394e6 0x1484571470b91ee) (w 0x189c385870311ce 0x1b0c46f87390bf2 0x1aa452f8eb10672 0x38045548adb0b8e)) (q (w 0x21ac4578b29006e 0x166c4bb86f7116e 0x3cba2d7c2e50b5e 0x306c0e7470384ce) (w 0x37455480f30bc6 0x1c2e1ed8e6119e6 0x16ac05981d91d85 0x395c554831d0bc6)))))) (q (q (q (q (q (w 0x2ca438683ed0ade 0xf6c7308cf3038e 0x4406b85af0e16 0x35e59686f68167) (w 0x19a406b845513b9 0x3c2c32e826e83b3 0x764566890d1e0a 0x342435c8b091372)) (q (w 0x17b42f189db125e 0x2b6c3938c810d52 0x1c3401b894f0c02 0x203c39341d999e6) (w 0x33cc0ec826f9a8e 0x2cc38680110e86 0xcf45c988ce83b3 0x31ac22b880a863b))) (q (q (w 0x744082895f0d2a 0x27c458d87a7154e 0xa8442b8185030e 0x3a144a187ed0fe6) (w 0xcf41e0831d151e 0x32044e685ed1476 0x18040fc8d570e4e 0x291c501803712c6)) (q (w 0x41638689e314aa 0x2bf4554848b0b49 0x76408281d199e6 0x3b1a008c0110166) (w 0x22e445787f514e6 0x4161dd80b38dee 0x2fa20ecc66b0165 0x32044ed865d020a)))) (q (q (q (w 0x178c68486b90e1a 0x18044ee8cf31552 0x178c0f04105929e 0xf7c5848c870d76) (w 0x8a46a481051372 0x189a082c7430ade 0x205439c885f0bf2 0x259c65883990d6a)) (q (w 0x2ce4435863717f2 0x1fd43e08a6114e6 0x22c445788b7046e 0x99c74988bb1172) (w 0x18ac32e837711d6 0x78459b889c83c3 0x2410082e501ba 0x340e7810d001e))) (q (q (w 0x178c2d586971156 0x2b6c34180f30b8e 0xdc6798e611552 0x1bda06ec3db1652) (w 0x90c1b640f39df2 0x41400880dc83c3 0x1c34679826e81bb 0x3763a1810501ba)) (q (w 0x41669d89fd1a45 0xec05887770329 0x75c2bc81870a02 0x1e9c3b6831503a6) (w 0x2f9c40387f307f2 0xee1e08267199a 0x2c653e8a731685 0xec35b83b11e61))))) (q (q (q (w 0x74c0eb818705ea 0x1fcc44387a712ce 0xf041338be70fe2 0x32042798a3b1486) (w 0x1804523899b1a46 0x2ca44a1896303de 0x278c6ab89cd0e1a 0x23f40338a168077)) (q (w 0x11542908ab08403 0x1a0405c8a1711fa 0xd3c50286d500ee 0xdbc18f82490a12) (w 0x49c76983750506 0x2ca44a181ef0c02 0x1ae425f8d4919e6 0x26d455485c71a46))) (q (q (w 0x3e444f86b68173 0x3b6c47c8e0d04d6 0x196c3408a1708aa 0x1464231862b1406) (w 0x218c1c1862701d6 0x2e44908ec90f0e 0x2ca44a181ef0c02 0x13cc6ab89cd0782)) (w 0x2aa42e38d230d72 0x1c346408a3b136a 0x4144f1803b1486 0x4606e801112c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9150409306713055330424),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1139547059462062167),(15,138548666638360),(17,515044718053547161499015979150),(27,16979255381),(28,846781817689703084653488971780),(31,15975195640698048151559),(42,125355600846953),(54,12953313433),(55,93091900287288364071419924),(56,7969714099905612619911),(82,7121258456903845126292),(83,122609909424262),(84,905329639316308121),(86,47523775052016740814825999364832600081),(87,1026920226614485017),(88,1860034479222349855),(89,4464580491881843507255),(91,136903560691864),(93,11363433067675876753413),(97,70125372288515545213755527),(98,16912425067),(99,9297875169613139968124),(102,62870046294216368882516103),(107,544992735825420358),(108,15237573608719084118071),(110,1139547059461759063),(113,1261030437329993745),(115,1126030763625996460),(121,4464607518978239553574),(122,124807321936022),(124,14942159953224739758086),(134,981897982156111924),(135,8043748802220925706372),(139,65289927183388373549236359),(148,11363937490076401287193),(153,309516445693139239664316129348),(155,8560194568845431963801),(158,70125667494969168989585542),(164,9297983259302731743356),(173,959372835650085017),(175,13134550210374026240036),(176,1585381974108504096),(188,1139536614974365892),(197,1139547607808778304),(198,15385724025360874119236),(199,1117012568382709880),(200,10404391531424638009371),(201,1513259508011958288),(202,14905446628855839596585),(203,8449514115399096279176),(204,1116958685332807753),(206,9224371956933029240979),(213,770027116590623453922359222293),(215,139102986543301),(217,1135026966690889852),(224,7379508363184359145493),(231,119860593524838),(232,1139547059462070392),(234,169878237888550),(236,36573732709031619754123305),(240,99517749108905),(241,1531292598487629844),(245,13208364209366677250121),(246,125357748330601),(249,3136239256746529644569),(256,9150485859658302169097),(258,257511174986999933356833144849),(261,124809201172684),(267,28412966764657727915663385),(274,20737630312),(275,1391662868097286164),(276,1139527816666398807),(277,623987674226953477861527462021),(286,7221260807318735326679160785797124),(287,247607956756593339174915981316),(288,8191165084833983938612),(300,106115624206369),(306,26297162171439285639913479),(312,402911604467305548626650698080924291088388),(320,544992731664162824),(322,12101532526851584565256),(323,869291496649777305),(324,10921215611965601529864),(330,548888),(331,1396172513494884393),(332,10330307299411780313096),(340,9335052405979573805214),(341,1135007167897313334),(342,1873549128207302688),(343,93091014645392451370721300),(344,31435871731117794966036518),(345,307041168638452088749129244700),(348,17614096554156082120614521895129235460),(349,972865490711109768),(350,9150233644879728287753),(351,12483674284),(357,16980418653),(359,9335052399374651277364),(361,126034501461787381667758092),(371,19932323944),(372,116011228913830),(374,1396146124410445839),(376,906280311418238056168472035369),(379,126941269622481847775969294),(380,16980345006),(382,137451705606319),(384,113260906135695),(392,89464348029149190027550728),(397,15973490865),(398,28412966809700322802835487),(400,106115355779217),(402,1071984268622946449),(406,65893578449967793822720146),(420,125907236135081),(429,139101643276318),(431,1866130252360779871084523250941964),(432,9335011873583531286592),(441,127557576884308),(450,250085952787434856848778534932),(458,3991983132392807325053001755908692344842821636),(459,42041297754332823351920070234126581768),(463,7969961829224420925593),(469,1955517018993661739027),(476,1261054627659587589),(478,226501543010324),(479,9224290871245861543990),(483,990910129817329812),(485,106115691372716),(486,106115691282591),(487,154485075099686),(488,54408155911284314405404804),(491,7969862721992052097160),(494,9335097462318624678057),(495,12819292332),(497,574467049234049460290119262358),(500,2213857015963857395732),(503,9335047910077265846336),(504,725166955476254736),(505,267426484283635825972804730953),(509,1400648624526098452),(510,262470492295739760873408970758),(519,138550545686580),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(526,107599010100150317097787465),(530,3468379737510031597588),(531,32644797613767974375989252),(533,11953868503918762827780),(534,30225949719762040749342724),(535,11953940565911115702276),(546,954875284611965060),(547,1026932878649892996),(548,1026937276696404133),(549,4706083592785844875715963922743428),(558,70125667467949770584162437),(560,12027664488512367419398),(562,99135754586070623149162501),(567,113263121064070),(568,117661167575174),(569,117661570228358),(571,2287643992258628526105),(573,12101532526851450544145),(581,16980361423),(593,269902968788186869195566759980),(594,107603732989052392986918980),(595,15089819494548301324294),(596,4575283464424686755886),(597,12953452716),(598,4464580462741094080529),(599,990910129817288852),(600,98967388880948),(601,15053020595190753755202),(603,112709740839044),(605,1261024939771830280),(606,113809252466820),(608,7969952812676565639318),(609,120406322233476),(610,972894627433259077),(611,1121518367436087446),(614,1135012665455452224),(615,1860038328989442086),(617,137453853221047),(619,3800484193329906098249),(620,881516070503235683983752314957),(622,129661279064764051601522700),(628,12953321617),(629,16980107447),(630,126034354081518715711144013),(631,1067447680156934276),(636,13208337187768711651407),(637,1004424227167240348),(642,18445188565120529758305334745335291919),(671,7261835529744121302002566739337220),(677,70126147164368727669645445),(678,8117526747124300128389),(681,1031432078955454612),(685,63140865368410444705342629295335899156),(720,136904834859108),(722,9335169515514951745656),(725,9335047913926496059420),(726,869295345343062151),(729,71334740861516989099909265),(730,118209782366367),(734,1139532216055480348),(742,1004415980292792422),(748,869299193499558033),(750,15385147564608570695757),(752,170428262178854),(761,138553297895580),(763,3088737),(769,68916741670855888258367620),(771,1031441426146336915),(775,7969961827575153287318),(779,125909249401001),(782,16980336853),(790,13208413748962578186278),(791,1868003),(793,136899398795288),(794,139102650818719),(798,12101532526851450413073),(801,139103590490305),(807,108202919607636519910301769),(809,138000857333908),(811,108202919607636518030991401),(828,13208413752811003355174),(833,12953313425),(834,31434764840877488661995528),(838,227056332455986),(839,1531274456680013892),(840,972894623742074901),(841,11437445230550093045801),(842,11363649245956354228265),(846,1639370194458083372),(847,1639378441399271468),(854,544992183452082217),(857,76169742915970285777748092),(859,201218077605934),(867,15637946545),(871,1261054628464893960),(882,7969952816526467080339),(897,1022569908321486752808014635049),(898,126035128804232467466305562),(899,137453853048991),(900,217710752022574),(908,125907840344228),(913,139105000005852),(916,16980418733),(919,1017936125426655410),(927,981897982156013608),(931,1751936540138848260),(932,1531270608053313556),(933,1769950938648330244),(934,1787965337157812228),(935,93997782959210404992327709),(936,16980418747),(937,1823994134176776196),(938,1842008532686258180),(939,9924825742699498405954),(940,126034501659974905484714052),(941,1031442526463713481),(942,3800452665382795665449),(943,3514653),(944,3547445),(945,163281168121894),(946,15237379927543069704211),(947,122058072907929),(948,14899667116),(949,1026926824623685660),(950,3514711),(952,11363577191111229612061),(953,7932964710997578661918),(954,14899601567),(956,3481873),(957,13134568225872583925796),(958,1751958533056086060),(959,1769972931565568044),(960,14352044320389790793794),(961,990890882390327348),(962,1004420927289032734),(965,3449113),(967,3514649),(968,3547417),(969,8621046651157975999391358970568708),(970,1121513969187749961),(971,3318043),(972,14905446628856040955950),(973,3416349),(974,106114684543129),(975,262470492037476332793191841836),(976,3547421),(977,117110270763165),(979,3514655),(980,3547423),(982,105015038804127),(983,11363464594523139973161),(984,1022421581300023446),(986,11363433064927097757716),(987,14610298719827592028177),(990,3481897),(991,163279624413192),(992,3547433),(993,14499618272979467206722),(995,1783483730447679532),(996,14942340130748496445506),(997,1819512527466643500),(999,106113073643544),(1000,76167972019532010070442038),(1003,14899749047),(1004,99135754491495030974652441),(1005,37480722203628425615786028),(1006,1139531116745236680),(1008,2531609),(1009,16980418780),(1012,138551887462465),(1013,62870636653085369849487502),(1015,3449143),(1018,3547447),(1019,106115154460822),(1022,1121512868870815831),(1023,32038895686789422534418462),(1025,906280312082334367367880622150),(1026,9187478466036428816584),(1032,11363649242107861958661),(1033,886396201694690895436865437737),(1036,3252551),(1041,3481929),(1042,3514697),(1044,1878068121400131634),(1046,14610298737421724516418),(1047,74961259836229473207877752),(1048,13134550211474074664996),(1049,1769982831532654650),(1051,981902380337037398),(1052,1639378441399271473),(1054,16980304079),(1056,8228243268954167541844),(1057,990910129817165977),(1059,309515538334606165947242061853),(1061,3800484190580992712740),(1064,7969961814378463568020),(1066,1135029716073283614),(1068,80273342496875),(1069,1603340298196131876),(1071,11953868506667541897220),(1072,1026900988382969956),(1077,3514721),(1078,900800198816596040),(1080,954843394345042004),(1081,864771401797632064),(1083,12147990675),(1084,3121509),(1085,810733705034899477),(1088,2941225),(1090,3449191),(1091,3481959),(1095,1134987379439861884),(1096,1643850149081956356),(1099,963850593599782998),(1102,819735405523927094),(1105,80273342496870),(1106,14899724399),(1107,684627416702812184),(1108,855784545856987271),(1109,981897982155816976),(1110,881506399244266231986032812052),(1113,12544348966810663952413),(1114,3088743),(1117,544994935452770340),(1118,153934379556881),(1119,126034354072493372836585513),(1120,8449581680390435315848),(1121,1117012568181407864),(1122,887309742174822532),(1123,3416445),(1124,9150409303414520447096),(1125,113263121064079),(1135,86871888756769),(1136,4464580457243334615060),(1141,1491011),(1142,1031444175731146949),(1148,3468379739159299039239),(1149,999917878961823879),(1154,9150553451591300604024),(1159,106115154288793),(1160,1031423831812767891),(1167,12544240880419607224340),(1171,1031423831812808851),(1176,14899749036),(1177,100617260728470),(1184,1387177408666705956),(1187,2072781),(1192,12953534641),(1193,711649014467035166),(1200,626464759098777716945618280503),(1203,13208364209366676987945),(1204,574473094970082794893888102536),(1205,125352446599209),(1206,74960817064825511073480744),(1207,31133566511758590756855849),(1208,1130507972356915350),(1209,13134545706772720951337),(1211,109962438058089),(1212,900803498021822473),(1213,4464575992129231691817),(1214,1134993975838236759),(1215,626434233611070915574023757865),(1216,1950115267191676969),(1221,484579372508127609298420768501293839138852),(1228,15052993570294320373764),(1234,9335052405979909374110),(1241,126034243319974085320417305),(1245,8560081976655523029127),(1246,119998505593084561551015940),(1253,107598235323386772274356229),(1257,20871848040),(1264,108203325431501441642864647),(1268,224307821789230),(1270,279256165937225748),(1271,36573806527536961952342057),(1273,7969961814377993674887),(1274,12953313437),(1275,106115154362518),(1276,11400574283493642354724),(1277,89464348038143194538647559),(1278,16980238526),(1279,139104060350621),(1280,12148162693),(1282,1116972980930379896),(1284,125356876406952),(1290,869295345343234198),(1297,17613609726801645310645872814238875652),(1303,10920940888539839766533),(1308,11363487112520941248532),(1312,8449599696438547423365),(1316,89464975227449398050234376),(1318,99135754491495030974652433),(1320,12618036868861838114889),(1321,1540287703248683087),(1323,104465887043734),(1324,999917878961578119),(1325,815247201609703581),(1326,188022797295701),(1327,12953575596),(1328,3416421),(1330,3468379737510031597576),(1331,391851652568784904),(1332,108313439240333),(1333,188022327394335),(1334,11363577188362718978073),(1335,99135754496000829826842632),(1336,972895731106570438),(1337,3383639),(1338,257522056684620191652565516308),(1339,180875971715142),(1340,31133308234815862963773448),(1341,108210298305266001851637798),(1342,3383607),(1343,2547993),(1344,2287643992258695602196),(1345,3136225745947647541273),(1346,15973728467),(1347,869287097595658270),(1348,154487692648533),(1349,51509734915701146394773334972493348868),(1350,188022797295667),(1351,170428463505461),(1352,16980476124),(1353,1531292598621872148),(1354,972895731106177177),(1355,7969952822025367494789),(1356,11363464594523139842073),(1358,13208364209916567396422),(1359,8006697641899207491636),(1360,8006751685094735937600),(1361,1121515614495211592),(1362,977365239832674376),(1363,977347095474798616),(1364,2072796),(1365,8117540287063797440665),(1366,9335052420274768412702),(1369,64987179143083960426365063),(1370,137453853221023),(1371,137453383458975),(1372,31433842382078812268691464),(1373,855784546461139112),(1374,100616455315606),(1375,136903694819497),(1376,107598235323379625314820132),(1377,11474343244840013709350),(1378,3416405),(1379,75566055071188231870718099),(1380,9335034398177529421911),(1381,1139538264443338948),(1383,8707894651363880632489),(1384,1878030185027371028),(1385,83571205734424),(1386,1866192158128120523177374324523020),(1387,28413151344703301518360596),(1388,1139528917520589001),(1389,2072812),(1390,8191327264457543041159),(1391,972895730502197383),(1392,267426484283635801780595769380),(1394,9335083949869669654692),(1395,16711876809),(1396,106115355779241),(1397,16980222109),(1398,7969952819276588228756),(1400,227806659853984634505198206984),(1401,1387138925356941332),(1402,9150274193224595308596),(1403,16980476083),(1404,16040542380),(1405,118760678555720),(1406,1117015316825890936),(1407,89464348029142593159110694),(1408,14295670931),(1409,12953567401),(1410,968384434159108228),(1411,103064911087296948547690516),(1413,869299193969524904),(1414,188022595969055),(1415,7969898772232433639560),(1416,32039670540121858879045636),(1417,24093073512),(1419,574473094970082794893887996036),(1420,105015844151461),(1421,3416373),(1422,2793781),(1423,25692699239112873404039188),(1424,13208945173718607781929),(1425,977365239832690760),(1426,1076464776828543126),(1427,257522057164249056065618214932),(1428,16980287645),(1429,855784546259771542),(1431,3514709),(1432,1134990675222896664),(1433,1044941227764777096),(1434,16980344941),(1436,3383655),(1437,2941285),(1438,16980336797),(1439,13171443699621292458022),(1440,139104194519199),(1442,1044941228570124424),(1443,106115624149152),(1444,122609909473438),(1445,7969862734086948462728),(1446,85838345148890670566637580),(1447,12282405012),(1448,905329639316308104),(1449,106114684526745),(1450,12282404997),(1451,869295345343258784),(1452,7969714102104837128325),(1453,8560320698775009566884),(1454,8560262140434176311432),(1455,8560262144832491298952),(1456,16711852233),(1457,1387154318989631508),(1458,86871619674145),(1459,2892105),(1460,16980492510),(1461,9335047913926496256052),(1462,188022327394323),(1463,130857119236286),(1464,125906363785389),(1465,1139536613296603300),(1466,1387141674270367780),(1467,188022797328471),(1468,100617461989524),(1469,12581147876616525348872),(1470,1396149973036736550),(1471,93997782959226897801060393),(1472,855784546058444950),(1473,1139534965237235890),(1474,1531270608053510173),(1475,188022797295635),(1476,1130524467044843668),(1477,8412616123095850721344),(1478,1044961022799618244),(1479,130857454665901),(1480,136904768676053),(1482,116561118470228),(1483,16845750444),(1484,3468379744108645072934),(1485,106114684543133),(1486,12544240884268099321929),(1487,810733700538114069),(1488,1873515038850056200),(1489,12953444519),(1490,1531274456545517588),(1491,13909259409475521249300),(1492,1540287703248609299),(1493,9150346253019401756792),(1494,8412616116498780954676),(1495,1139547610292060360),(1496,8412616117598292582454),(1497,7969952822025031950483),(1498,12282405028),(1499,116010624778388),(1500,99135754459968184181399577),(1501,11363649245956488470569),(1502,31133308234815861151760409),(1503,11363577184513824161817),(1504,126035128849273411609174061),(1505,12953510057),(1506,756683907134595081),(1507,9297920205609078169724),(1508,105563585519641),(1509,2287643984012358393864),(1510,3394583752916427022356),(1511,102767992528886346759684116),(1512,107598235323386772274618404),(1513,12751593567),(1515,3210102802481504731174),(1516,1135012121739755550),(1517,15975263202941212065817),(1518,3394583760613008416788),(1519,27808430166941764950327304),(1520,1139540463667945636),(1521,869299193499607185),(1522,1126004372998119578),(1523,1396151622304055327),(1524,16980492478),(1525,170437120548902),(1526,9335083944373252595860),(1527,1265540635704983572),(1528,11363649242107862032389),(1529,170427993727014),(1530,170429872791590),(1531,8560320698775009263749),(1532,108211478896886720403791879),(1533,1261048030589878297),(1534,10330415389651463372805),(1535,89464237222577360865640456),(1537,180871810457608),(1538,7674624745369370738828),(1539,13208337187768711503919),(1540,139103389237426),(1541,89464237222577360865640473),(1542,1126024165952250003),(1543,51176981748314617029163975789754220550),(1544,1121524414547656776),(1545,136904768675993),(1546,11437274089915827929119),(1547,999917329071923353),(1548,89464348038150891455676424),(1550,972895731307806868),(1551,169876224376840),(1552,13134568226422339821604),(1553,102762421323924269040902169),(1554,130857454641328),(1555,1337586683192967176),(1556,1026918033095172228),(1557,15237506058024617959494),(1558,6715317487940734992405),(1559,954875284611965077),(1560,2040037),(1561,9187455922190305001496),(1562,16711868617),(1563,1544752266052009992),(1564,12544348966810663755796),(1565,2150128559605231334346751075393563),(1566,1535745066797269000),(1567,9150553435095270719608),(1568,16980304031),(1569,423388948346871828),(1570,137454256013490),(1571,1581216),(1572,136904567357641),(1573,31435871780660140451610662),(1574,382843353668198408),(1575,257515709381291294091886362632),(1576,896316943107244164),(1577,9150409318807683252344),(1578,886468435123296017398301794342),(1579,14899576991),(1580,3800443658184346378260),(1581,7969808689242353901701),(1582,257522057164172478927826354196),(1583,1607802660835196936),(1584,1139531116745236676),(1585,16980590701),(1586,1121524412534521910),(1587,8117490718327281189009),(1588,126037194884609667079249988),(1589,47522051017481406482645614444041871364),(1590,3481957),(1591,972865490711134341),(1592,7933005268139210096788),(1593,16845807764),(1594,31133566520768538924982345),(1595,3468379745758583398420),(1596,188022327517215),(1597,106115154460838),(1598,12147826821),(1599,3468379745756368805908),(1600,16980590821),(1601,549711270910478348705445650567),(1602,6896633338210592205112012689809490),(1603,1139530566855016606),(1604,7969952822025031950489),(1605,15973769406),(1606,15235195044),(1607,124806717800596),(1608,968391031027835033),(1609,1116958681976872999),(1610,99135754491495030840434705),(1611,100616858050710),(1612,131402915176582),(1613,1031423832416747653),(1614,16778772591),(1615,131403921899695),(1616,139100503318696),(1618,106115154444460),(1619,13208364209916567396390),(1621,869295345141801113),(1622,1031442526463664276),(1623,1026940575633997924),(1624,13208332683068834390054),(1625,106115154485398),(1626,106115624067217),(1627,27808430103891370167140360),(1628,136901277843508),(1629,106115624067225),(1630,104465887043719),(1631,15973466291),(1632,12654934852911363571720),(1633,7969952822021810364549),(1634,14899724460),(1635,16779034687),(1636,8560113501852780404871),(1637,1130533264211607716),(1638,15237474527328594223145),(1639,9298185943824139460677),(1640,10330320812410021150725),(1641,89464348038147043567673352),(1642,16711868629),(1643,2150190453584585897409895756611588),(1644,16980361406),(1645,544992733677674546),(1646,1540287703248683081),(1647,106115624288416),(1648,614082944839078682571887001748),(1649,9150454357554480742416),(1650,16778797231),(1651,7969952794534355320979),(1652,1022438075987951764),(1653,138552827101249),(1654,170428463505427),(1655,968380035039117471),(1656,106115154444463),(1657,16980287693),(1658,31133566489232894025154598),(1660,106115690315806),(1661,1116998823278739486),(1662,9150589481488167305336),(1663,9335169512215812751480),(1664,12618969110135272095799),(1665,27808430076882417256439828),(1666,7046903955029422710792),(1668,981897982156210240),(1669,139102650900639),(1670,25390246441303524251942918),(1671,108202698242201286787850313),(1672,12101532530150321209352),(1674,76170370389032406965518484),(1675,138552692867137),(1676,108202698242201285109932073),(1677,9187505492032373579957),(1679,13208332683068297371689),(1680,972895731106570441),(1681,1139547059462455416),(1682,120410953269398),(1683,544992731664162836),(1684,968391028141875336),(1685,108314043252870),(1686,170427993604115),(1687,1396146124410396679),(1688,4464580466589988864008),(1689,53199119357155448965939336),(1690,1261030437799796743),(1691,7969961814378463568008),(1692,9298285031266909650974),(1693,16980123839),(1694,136352327770232),(1695,106114683756577),(1696,10330505466592283009044),(1697,107599010100150317097787460),(1698,1121517267924459668),(1700,2072749),(1701,139101174169624),(1702,139104999653550),(1705,1134988478279761972),(1706,16980361409),(1707,139104865411192),(1709,1062977069167222960),(1710,117110136520851),(1711,127557309161648),(1712,32038895664264827462058000),(1713,89464348029139843910148101),(1714,262470492148165809933201719312),(1715,999917329072070806),(1716,169876694179860),(1717,76170185763930494244798588),(1718,117110136520861),(1719,227055460081715),(1720,7969961829224622252167),(1721,13134568226422474448964),(1722,9150287705672744869909),(1723,12953510064),(1724,8191322753158112985223),(1726,11437229051170506792998),(1727,3800421132486674997273),(1728,257506036793989633953746812936),(1729,1697904892972613687),(1730,22079807592),(1731,106115154485414),(1732,13208337187768912715823),(1733,4464580457792821952520),(1734,10330559509787811454981),(1735,4464580480333884162073),(1736,3088741),(1737,65289669028073076425818245),(1738,12953510033),(1739,120960507150420),(1740,1116978477548675157),(1741,117110136520857),(1742,16913006713),(1743,32038895686787773401235486),(1744,127555160875089),(1745,1139536062332706984),(1747,999917329072046230),(1748,881516070503235680685217357860),(1749,31433842382079912250122248),(1750,9335169515514481582200),(1751,11438098323418923851817),(1752,1071978771602137286),(1753,117660630098006),(1754,138550679445558),(1755,869287647956467848),(1756,119996218156275477900427289),(1757,1067478469435760772),(1758,906280311455140562511805857838),(1759,2941239),(1760,1616826354777866278),(1762,11437445232199360462895),(1763,1396172513025081351),(1764,421967749342159459622661963987299036446724),(1765,215511728767022),(1766,120411020517574),(1767,12544240884268098854917),(1768,131405062922374),(1769,16711868569),(1770,7969898762884168753285),(1771,12953510048),(1772,113263121064073),(1773,1044961021591658672),(1774,15975150612950527803412),(1775,8191327264458147291289),(1776,16980123838),(1777,16980345005),(1778,131404995559591),(1779,7785431306752970793092),(1780,122608969900166),(1781,65289927305007556807803014),(1782,2072805),(1783,8191250673024489439367),(1784,972865490711117959),(1786,1044961022799421613),(1787,3468402264857574285341),(1788,626467786025566774630070681732),(1789,6287809439765484010379097906970654),(1790,138551418421372),(1791,972895731307823254),(1792,16980123831),(1793,2072769),(1794,1540287703718486089),(1795,102762089250996398223433765),(1796,37480722203628425615786021),(1797,56826646987983072070380302455825514500),(1798,33249297426094277889024070),(1799,2040009),(1800,122058073063596),(1801,12953567407),(1802,70126147164364328548991125),(1803,97318054715526),(1804,15200585535083281694728),(1805,7969961830873688367239),(1806,12544240884268099248148),(1807,1134975279509610535),(1808,1261043631872221192),(1809,8560320698774204096645),(1810,1387141674270367764),(1811,2213848007115335213076),(1812,2398346974700297756697),(1813,990910679573217413),(1814,46733807820825),(1815,871584746370926597404671680544),(1816,138555109081153),(1817,1121513969188143256),(1818,1261037034802487321),(1819,153935990169620),(1820,16711753881),(1821,11363757329598631878676),(1823,1535760461839351828),(1824,14899724463),(1825,1004424227301474462),(1826,262474421489161483201370275844),(1827,8117540287063193264261),(1828,127557242003632),(1829,17614360195764928077432756408097587204),(1830,118211795476633),(1831,107598198429891477224464425),(1832,977398225181523992),(1833,70126147164355531113824388),(1834,106114214764697),(1836,119989023840511190087385094),(1837,8560262141533687939208),(1838,9150337241971252297848),(1839,8449581680390569533588),(1840,13893091487),(1841,139104999874717),(1843,2072669),(1844,2924853),(1845,972895731106570390),(1846,8560113505701406646407),(1847,3210116313278843166745),(1848,807160482324201356930176049158),(1849,972894631594926228),(1850,16711852185),(1851,8560158537849188327559),(1853,1261048030589820948),(1854,206716306792489),(1855,999917878962176135),(1856,1130525566757953671),(1857,1121518367436087431),(1859,972895731106242695),(1860,2039977),(1861,1261048029985841169),(1862,1062977069368484009),(1863,8449599694788474871961),(1864,8560108998253152895110),(1865,206716307021865),(1866,990910679572709523),(1867,1121515609998917656),(1869,999919528296767623),(1870,62871706577752443885592712),(1871,129757943029936),(1872,1062977069368320165),(1873,999919528296767638),(1875,1261054628464951321),(1876,70126147096801536703266948),(1877,7969898751338826875015),(1880,16980123824),(1881,9150292209824074612856),(1882,981901280825409620),(1883,136904567349401),(1884,12550840484),(1885,125906632220841),(1886,72241877984119475637133508),(1887,262463237744553761983627837444),(1889,981897982155882520),(1890,139104864895076),(1892,1860038328989499447),(1893,8154330174825319137437),(1894,7859218291844841676948),(1895,8449626711987856973988),(1896,8412679160296561352741),(1897,99517480640660),(1898,12027736547755672788998),(1900,1116998821131255824),(1901,3800484194429417627686),(1902,1135017066924834897),(1904,1139547607204798632),(1905,2150158272886700134584118252052486),(1906,8449599694789079015572),(1907,8560081978854747611269),(1908,1639378441399214124),(1909,178283314408939000453610389508),(1910,262470492037476332790507159556),(1911,9335047910074916995096),(1912,33249260523574189116170278),(1913,4612068869477838823444),(1914,869299193499590801),(1915,981897982156275784),(1917,1265544484197007380),(1918,139103590424753),(1919,11363649242107862130708),(1920,1044931881915957381),(1921,954848886466486293),(1923,968389931113570457),(1924,8707908163811694452869),(1926,14610298740171107565634),(1927,1117024113858805880),(1929,990909029500002437),(1930,13134550210374361653293),(1931,2150190453584401461496005454520324),(1932,36573843380487762640928788),(1934,139104127623351),(1935,544992733677674549),(1936,89464348029142593159110664),(1937,7969952814327443906713),(1938,968378385771577497),(1939,16980582583),(1940,89464347903039054343864345),(1941,968374537145335961),(1942,4381532852081860014225109581742228),(1943,124825428261900238379884582),(1945,113263121064103),(1949,1012738319093439253098075930628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4600880dd03a1 0xc7201dc5430de5 0x2e64a4898d08aa 0x36ea06ec7df0d29) (w 0x11dc44e4105800e 0x3b0c1dd83df155a 0x18540078009001a 0x17b42f185ab190e)) (q (w 0x15bc56d87270d52 0x74673a8cf30e1a 0x283a05cc0b9130d 0x221c3b6869518aa) (w 0x1fb43f887f31636 0xcf405c82670d26 0x168405880dc846f 0x8dc4ee895d132a))) (q (q (w 0x19f433f865b067a 0x26fc5b28bbc81bb 0x271c4dc890b130a 0x1b5433f867d01ba) (w 0x3761dd83eb05f6 0xa3c62a83f713a9 0x1fcc3de88870eda 0x99c34989790fe2)) (q (w 0xeb449640b98172 0xeb449e42379372 0x37411b80b913ba 0x1b2c3798023073a) (w 0x1bec317855f0cb6 0xeec6798e0f0dfa 0x142428b85f913fa 0x32040e886b916d2)))) (q (q (q (w 0x17b41108adb0d52 0x4473a870d0e4e 0x7444fe83df0452 0x3a240088adb0d52) (w 0x178c39340238022 0x26ba05cc70d190e 0x260c65c899f0eba 0x43428c8d5e81bb)) (q (w 0x1c9c2e385e30c4e 0x2a7c03388e5066e 0x1e1c43186f91c42 0x267c06e80b10cfe) (w 0x18040fc80b909d6 0x8c4a589091342 0x15bc67982291cea 0x4438686f5006e))) (q (q (w 0x2e61ed8de08047 0x14642cc867d1d79 0x21ac327862710da 0x1a543ef87e71672) (w 0x1ad42b7862b0cc2 0x32bc3388df881bb 0xeb4379833b01ba 0x105420884170406)) (q (w 0x342d581cf0e7e 0xd842fc800f0012 0x1c3466c8e6117d2 0x178c2f685c719e6) (w 0x1ae45a040dd9552 0xf841f3835683a3 0x88474480dc8443 0x3420b84150de6))))) (q (q (q (q (w 0x744007870d0012 0x4346798aa90bc6 0x2e455485e303a2 0x8e011801119e6) (w 0x1f043b08a2f1dfd 0x8d4213877b10fe 0x2e6133833d0cc2 0x3761c3825f1db5)) (q (w 0x26fa110cd6f0f0d 0x3bfa114c94d1afe 0x8de07d81ff1ad2 0x2ffa137cc630171) (w 0x5aa141ccb11102 0xeb407d82a19df6 0xbd626783bc85cb 0x38a217dcc030909))) (q (q (w 0x2b0a18ec33d075a 0xcde5eb837f0dbe 0xcdc2fc86e312c1 0x1154133875d0cce) (w 0xe0e73a890686c3 0x2aa40e885e31d85 0x246a1ccccf31206 0x2d8448983830eba)) (q (w 0xe0e73a83990c02 0x39d41c18ee11215 0xcec01d873e8707 0xeec35b837d09e6) (w 0x3e43fa8be9113e 0x3b6c42986b505de 0x23e42bc8e0d084a 0x11541bb88eb0e1a)))) (q (q (q (w 0x264c315865f0c5e 0x180438389488077 0x320401d43998bf2 0x1c341b089290732) (w 0x2ca45e48d4919e6 0x65201dc3831c06 0x3e40d581d3030e 0x1fcc02d8e370f4e)) (q (w 0x2c45f38bcb0f0e 0x99c1ad86010782 0xec4c68a13126a 0x62c5948bc916c2) (w 0xddc1c18e0311d6 0x27f42e6895c8077 0x150c62241ab99b2 0x3b241be8ac90676))) (q (q (w 0x29f405881ab0776 0x265403581690f0e 0x2f246a48cf30e1a 0x2844701818b1652) (w 0x30c41c1803b16c2 0x26141df82288077 0x2c66a4870d1942 0xec0588da3138d)) (q (w 0xe0c6798b611862 0xac437183368077 0x4401d80228163 0xda2008c0111d12) (w 0x145436940239cd2 0x62e4e98b7c8077 0x39820d5c6130ee9 0xd0c75f422987b6)))))) (q (q (q (q (q (w 0xe0e13380b086b7 0xe6613384550161 0x360c61583bb1149 0x37c09843b1915e) (w 0xcb619681c2877b 0xb921dfcbef1cf5 0x15e21f0c1fd046a 0x17e406b43eb8bf2)) (q (w 0x2ce40f586b516d2 0x115433486f7115e 0xfde01b8011143e 0x27f455489471081) (w 0xdc0088d3b19b2 0x441b0898e884f 0x3c743924361806e 0x287c1b089c106e6))) (q (q (w 0x1c345058a1d07ee 0x28921b0c011006e 0x28741fb83739d12 0xd8401b80111416) (w 0xfde3718cdc86c3 0xe621b0cded06c1 0x29cc1f544578cce 0x1bea1d8c8af0762)) (q (w 0x1d0c51283eb9822 0xd8423a842713ae 0x1eb2008c011006e 0x2f4a0d5ce610356) (w 0x184c2e643618776 0x118e0ff8164884f 0x102e205840d0ae5 0x10366cd859b1e45)))) (q (q (q (w 0x11de21b859b0ac9 0x22fa275c59b1cbd 0x140611a8695181e 0x2ff228ac06119a1) (w 0x343477f451780c2 0x15ce37186948abf 0x16ae2b688c502fd 0x16be34481eb147d)) (q (w 0x32c43e182ef1b95 0x1d522d7c5af03d6 0x2922e6c0ff01de 0x10dc24c40a5825a) (w 0x19ec5ad46138cf6 0x138c26f86408c6f 0x133c32585788c9f 0x19744ed464b94e6))) (q (q (w 0x53c20b466993ba 0x1c2e22a8bb88e0f 0x1252388c1251d51 0x349a392c49f008e) (w 0x14a4004475d81f6 0x18c23247778a4a 0x1e9e22f857888cb 0x2f8a0f4c1e902d1)) (q (w 0x1b8c59347ad8666 0x8d4336841f18ba 0x1f360978c9a8f8b 0x1fe63a18e0113bd) (w 0x28da403c9c9018a 0x265c3e2880b9862 0x1bf42c98a131d12 0x1a2c66a8a210206))))) (q (q (q (q (w 0x5345aa88588d17 0x277c1ea8a57197a 0x26c47938a4b0e82 0x27244038a470d16) (w 0x2722345c91d145a 0x1fe66e98a470ff2 0x31606286fd148d 0x3142cb873d148d)) (q (w 0x28b434587f91496 0x7260e48164818b 0x216a345cb630aad 0x198411a8a9d1676) (w 0xe8c4a846898d12 0x98451147f987fe 0x15b43888564900f 0x25626d80948e23))) (q (q (w 0x3bc07f880706fd 0x38fc459480f867a 0x14c1c748218212 0x26a401b89aa9057) (w 0x2ffc1718290906b 0x35ca171c23500d6 0x19c6c54841883e 0x216628886d290af)) (q (w 0x2e7a42dc9f91dfd 0x12ea42ec0eb169e 0xdc75a44bb80ca 0x274c1c04837906e) (w 0x104c20a858290cf 0x10dc33d86489103 0x11c62bf84709167 0x15fe0b4801502c9)))) (q (q (q (w 0x2316136845f0161 0x2fda3d7c3b50f5d 0x3a2467c255191e 0x23462a48353029a) (w 0x21ca469c6f10b05 0xdc4e048d98e86 0x374c50d48dd9386 0x24fe1ea89d691f3)) (q (w 0x25424afcf271a2d 0x5cc37e496186a2 0x257e4af89d71bae 0x289c37e80111d2d) (w 0x27263a0897582ba 0x275c10983d30801 0x148470c49d39392 0x97c4788f2f00d2))) (q (q (w 0xf546eb838d043a 0x287c333845512be 0x2e544e989570c02 0x3b9c43848f192ea) (w 0xe245c083530656 0x22a633f895f1152 0x263c45489c9127d 0x304438048a991e2)) (q (w 0x57437a88a9154e 0x16c42d748a991f2 0x29cc59c841d19ba 0x1e243c384f714c2) (w 0x18ac532816905f6 0x56227bc4550cbe 0x22a471945b181be 0x23e6057899091e3))))))) (q (q (q (q (q (q (w 0x247e3e286df123d 0x24fe30686090219 0x394a4afc0111355 0xb2414549758ce2) (w 0x22e43e082310ef6 0x1dfa4e4c8b114c2 0x1adc44c837f0686 0xe024e9c8b90fea)) (q (w 0x274c3fa8267180e 0x305c6f4858693a7 0x27c62c88541028e 0x13e44fcc45108fd) (w 0x288e07b8e589443 0x1bda516c5390aad 0x11bc2c54a2f8cca 0x1cdc39c86e90d72))) (q (q (w 0x298e283846e94ab 0x162a48fc103123d 0x20542154a9b82ae 0x29846108810953b) (w 0x1f92408c23b1636 0x1e4e19e87df0f26 0xd6a556c34b1811 0x15fc676837d00ba)) (q (w 0x1e2e3c587ef02d2 0x3c607881010ea5 0x2afa3f7c58f0ad1 0x1ac3674aaf8b26) (w 0x2ac60fa8ea68d9f 0x1bca3d6c3db0f59 0x1b6c2bb4abf8696 0x2b260088a4e9587)))) (q (q (q (w 0xfce36d86d907e5 0x32ca36cc1250ad1 0x1d2a2d6c34b0b5a 0x221417b4acd81de) (w 0x1d406642f78ca2 0x20861db8820819b 0x221607782350755 0x2b145308ac10aa9)) (q (w 0xa463df82909583 0x2bc571c6711721 0x99c3158ae095df 0xb960fe82e495c3) (w 0xefa584c26717e5 0x143406543bf867a 0x1f840b4450d81aa 0x19c45c647e196ea))) (q (q (w 0x2c9e3bb849e962b 0x2cb61338455066d 0x17413683cf02d1 0xcc01787ee966f) (w 0xd4415f47ef8a82 0x8945794b3b942a 0x2d060358c18844b 0x1efe03587bf17fd)) (q (w 0x2d0e2f585e50011 0x362a3aec1ff0eb9 0x18ac62e4b5580d6 0x37c07281be96c7) (w 0x3ec1db836881cb 0x69e2dd81a696cb 0x201a5bec5451765 0xd1c3a34b818752))))) (q (q (q (q (w 0xd1e215880d0efa 0xdf25c6c66f1e51 0x132c2174b939bf6 0x2d8e11a8b62885f) (w 0x29842ac86df0949 0xcd414e44a5958a 0x1b6621c86d88ab3 0x2cfa5cac5e50acd)) (q (w 0x1984315897304ce 0x2cfc2118792967f 0x356a59fc33d0d2a 0x19d436b4b9f8d56) (w 0x12fc2fa4bb38d46 0x119c0044bb9896a 0x1384086410f821e 0x26ba5dec5b70a12))) (q (q (w 0x5ea5eac9ad12de 0x444db411d823a 0x31325ebccd51356 0x122c0864be380d6) (w 0x122e2f785e7127e 0x2fbe5f18dd31211 0x122c4d38bad1256 0x26a43868727186a)) (q (w 0x30c44db8bd7106a 0x4c2245ce891306 0x86c2744727800a 0x20d61dd829689d3) (w 0x29225ebc4590905 0x8742034bf780d2 0x2d9c64a4bfd8672 0x1b1c2034b678c4e)))) (q (q (q (w 0x35fc4a54bff8432 0x269c4c189af1736 0x26d433e867f0d8e 0x26d437d8bff1212) (w 0xd0c4034c019356 0x302661a89a69807 0x18f422c80210ea5 0xb0c6b086550f96)) (q (w 0x2d0414786e1068a 0x2ce43de882306fe 0x1e341e183c514fa 0x2fec3338bcb0f0e) (w 0x99c61a89a700d6 0x26bc1f689b11346 0x30044fa894b03ea 0x1bac585428f936a))) (q (q (w 0x25841ff49a387aa 0x1cd44b0c6bb1576 0x2c2e1ea89a39346 0xa3e13f828f133e) (w 0x26d41478e891305 0x165c5ff8700851f 0x30044da828f1212 0x30c45d68bee851f)) (q (w 0x12c44c1828f1256 0x26d466a89a908ea 0x2f52258c9b51812 0x269c74489831862) (w 0x24ac4da848b0bbe 0x12c44d589a9051e 0x267a147c9b51c1e 0x26bc4c184571aee)))))) (q (q (q (q (q (w 0x2a7c37d8e890d8e 0x26ac4da828f0a9e 0xa3e4da86fd0962 0xa3c0008665135d) (w 0x1b5c353840e8963 0x274a2efc529051e 0x272459c89671a3e 0x18ac37b88b9115e)) (q (w 0x26c42ef8673135a 0x26bc332899f04ce 0x11346d845df851e 0x99c4b3862d0d6a) (w 0x26b4394840e8c5b 0x1bdc4578b390c5a 0xa3c4d78665133e 0x12c44d5893f1262))) (q (q (w 0x19e438c89ac8c5b 0xc6c14586b5045a 0x2ce431685df0616 0x1bdc45c88af0f82) (w 0x16544d782670cca 0xa3c4cf84b11356 0x26bc5fb88e48bbf 0x18b6147830b0672)) (q (w 0x11ec20f873d0f05 0x19bc270852d11ca 0x99c0794701851e 0x1b4c35a89af0e53) (w 0x1e0e33789ad0d46 0x107c23d8bfd11c9 0x22dc41287010f06 0x1bdc45c87c10c5a)))) (q (q (q (w 0x177c4d3828f0cde 0x2da4207462d933e 0x1e0e5f587388e03 0x99c3c186b501e5) (w 0x24fc4d3866f135e 0x1bdc45c87f50c5a 0x267c2ef89a70cde 0x177e25889ab051e)) (q (w 0x177c1ea8de1081d 0x13e431345df851e 0x171c02d86df1622 0x1cac4958d8b0e92) (w 0x26dc3538aeb10ba 0x13240fa8d8d0e7a 0x17e4308893f1296 0x199425889ab1362))) (q (q (w 0x22c456288b90f22 0x22dc43588af1672 0xa3c2ef8909145e 0x90439e828e8963) (w 0x26bc1f683770962 0x267c41a83fe8483 0x28bc45c87f50482 0x267a120c28f135e)) (q (w 0x239425880651492 0xc2c19783391262 0x28bc45c87c10482 0xa3c2ef8909135e) (w 0x12c62948dda8483 0x11ba074c35501d1 0x162a1aacdcd1d36 0x1743a644f982a6))))) (q (q (q (q (w 0x93431b45df80c6 0x2ef428587008c5b 0x35e413e80a88c6f 0x101c10e8531017a) (w 0x134c68582411306 0x1c044d086c90d76 0x16e44af8bbd0e86 0x2dac4d484e1021a)) (q (w 0xeec68146c98c6e 0x7fc3a182cf19b2 0x24ac364890910f6 0x4345b585e71352) (w 0x13845de85c70c6e 0xb3e2ca8dde821b 0x29c2086c10d081d 0x18de2858507150a))) (q (q (w 0x1b262c785410b05 0x1622380c7410915 0x2046f3410f821e 0x20d619c8ef48f07) (w 0x2f4442084ed1c11 0x1cc4369485d94c2 0x260c581833511cb 0x1a9c3a189a10482)) (q (w 0x26d4086895f127e 0x2682086c7170916 0x26a408687431aaa 0x122c4da8aa916d6) (w 0x257c207410d8e2e 0x20f408642418ade 0xd4c0a6838a821b 0x1ec2348612881f)))) (q (q (q (w 0x24260928cc28c27 0x3a0c26380df0825 0x2c39346c98d92 0x24ae1038e8a8e4f) (w 0x351249fc443095d 0x15042c78e2b0d92 0x257e57c80e69297 0x159a182c305017d)) (q (w 0x84c67049839ca2 0x269e07f8acc933f 0x39ac2c3848f1bb1 0x33629580cc891f) (w 0x2e0a215c0190855 0x944767452b8a8e 0x26b65b883ca9353 0x26be48a8037122d))) (q (q (w 0x26c64c780371321 0x19024e4c25115c9 0x14d441049d391da 0x15942f287269043) (w 0x2c62524c5430ad2 0x34d43a64a7186a2 0xb4404a45158a2a 0x11c60288470812b)) (q (w 0x12c2467c12f119d 0x183431b44b18ce6 0x1c2e333870a8c6f 0x14fa08bc143022d) (w 0x199c5a0453f867a 0x2b0620f8ac0953f 0x26f2566c66116c5 0xc54102440b8816)))))))) (q (q (q (q (q (q (q (w 0xc5607783aa840b 0x2cb21d5c66115c1 0x39ac79649bd8cce 0xd1e204834695c3) (w 0x1292280cb1b0a01 0x198c52244a58206 0x197451e4ae59432 0x40c4db4b19948a)) (q (w 0x92c2ac4b2d9246 0x89e1138af28ab3 0x2d0650c866f1339 0x104c20a839f1139) (w 0x28c35584f0873f 0x2dae161863896c7 0xa2a5b8c3cb070d 0xedc54c4b839afa))) (q (q (w 0x2eb609183749533 0x1a845decccb1901 0x33604d80cc97a3 0x20b25eac1191d29) (w 0x1e3c3b68db9161a 0x2fae3f687f30bba 0xafa5f7c0111455 0xd4407a8b2b0c2e)) (q (w 0x10bc24146178712 0x320c64c442f890a 0x1cdc389871512e2 0x2cae09f83e70e72) (w 0x3c825fbc6651489 0x20408e4bff8cda 0x3bfc07f853e823b 0x221c3de87ed1636)))) (q (q (q (w 0x2f6a29fc37f0fe2 0x247c3e288490dc2 0x2c7a48fc103046a 0x2ce453d4a7594ea) (w 0x28bc45c88af0fea 0x20a253dc66504ce 0xd0c06d8ced0736 0x8f43d5877d0e8e)) (q (w 0x20c46b9801d059a 0x23fa00eca610c56 0x21c0b480db840e 0x269c579408780ae) (w 0x7fc4a280a5136e 0x1fec503874b0afe 0xb361f689650792 0x15dc419864d1051))) (q (q (w 0xb341e4853d0ff6 0xde61f6826b06f2 0xde21cdc3db1605 0x28f21bcc5fb0c02) (w 0x189c2e3815f1dca 0x3ac7758e450a3e 0x286469382810afe 0x14cc29d845503ea)) (q (w 0x2e1c2ba8579059a 0x289c5038a4b06f2 0x9ac4ce88c50002 0x22c453088b90ec2) (w 0x22dc43588af14e6 0x19d42ac415f8dee 0x18e4774883086f3 0xa6c1258a3d0c56))))) (q (q (q (q (w 0xa0407c80571126 0x2944a281ff08c6 0x2ba44b28b75136e 0xf0c1c9876114c2) (w 0x22e44588391054e 0x281c12f86f702be 0x26744628001144e 0x18041a182cc82bf)) (q (w 0x1d84267837f1a5a 0x1bdc45c88af0fea 0x289c0af80f305e6 0x57e4ce88c50002) (w 0x57c1cd897d0165 0x99c77840b3933a 0x2e6c1978a5a82bf 0x17e430089650eea))) (q (q (w 0xb365fb899c854f 0x1e440b48057168a 0x25141538a5d10a6 0x57432d80fd165a) (w 0x18645ee42a78002 0x3674153853518fe 0x1a0c47f42a7949e 0x259410489e5040e)) (q (w 0x3672153c2a703ea 0x2fcc4e7439196a6 0xa941258b188727 0xe4c4db8113178e) (w 0x26da1c9c65b04be 0x223c1168113044e 0xe4c4dd8f01053a 0x17543a488490fea)))) (q (q (q (w 0x196c29a8391128a 0xa9c4918a4f0002 0x3672113c9cf01d6 0xcd44f24391866a) (w 0x89e52782270e86 0xe4e0918113111d 0x332473682d5192d 0xe6e1bb888f0fa2)) (q (w 0x4f4195816f192d 0xbc01882a515ca 0x196c5e3839b000a 0xd4c3fb8d9c8063) (w 0x15bc11380310272 0xa9c4918a4f0002 0x196c09b8ae48063 0x4dc1238b18826f))) (q (q (w 0x5be6ce8a4e826f 0xe6c19a824d0549 0x325c09c8b19178e 0x9f209bc65b026e) (w 0x2b94054804f1746 0x248c5278001026e 0x2c6209bc16f054e 0x26dc2aa84190aa6)) (q (w 0x310c4268109158a 0x251430085d514ba 0x33844cf821912ca 0x15bc018816f026e) (w 0x293c00085350a9e 0x416682a71246 0x4de37d8031949e 0x29143308c311479)))))) (q (q (q (q (q (w 0x248a113c99d0062 0x10a43c942a79c72 0xc433b81368737 0x29144ce84571432) (w 0x12cc69687548aa7 0x29842768a7d1396 0x99c29a87890f0e 0x8c41d545558c56)) (q (w 0x1d5460389e88757 0x2ce469683810ca2 0x1866315826714fa 0x129c2ab861b02c9) (w 0x20fc43a84d90966 0x17ec2aa83b90c32 0x14d4158845b118a 0xa2a158c62b04ce))) (q (q (w 0x1f2c11886391072 0x1d4c60388950517 0x221c1dc83810eaa 0x1ee443a87f509da) (w 0x213c1a283430f0e 0x2e642678853109a 0x28f431582b114ba 0x281c52588c50aa6)) (q (w 0x291413382270a6a 0x301c14542b1933a 0x1fd444387530702 0x214c42783450686) (w 0x281c5258a5d1732 0x20fc26c87b904ce 0x267443a89cb0a6a 0xa2e522862b044e)))) (q (q (q (w 0xee6075811f179d 0xd3c253c0810d65 0x224226cc36f02fe 0x281c5cc828b068a) (w 0x21d44e582670a6a 0x28f43158227133a 0x117c625428b948a 0x117c267828a88bf)) (q (w 0x26741338a3d0c56 0xa2e29a8227148a 0xa2e1458c310061 0xa9e01882b1054d) (w 0x18ac658885d1105 0xa9c50c8c31147a 0x99c1138535140e 0x17fc018899d148a))) (q (q (w 0x2912145c28b0bf6 0x28644a285d512de 0x28f44ce8e39121e 0xc414589cf1862) (w 0x383c50c42a793ca 0x15bc15380b68563 0x212a05bc0310a9e 0x251408f8b79045a)) (q (w 0x28642d1896f0baa 0x1bf451e867d148a 0x153c2b78c310df6 0xa2c4e7848b133a) (w 0x2e3c1f142a78062 0x1bac38a81b30a52 0x398439c87350c16 0x182c39b43e387ce))))) (q (q (q (q (w 0x30c13d448b8e26 0xcc45cf40c39bca 0x30c1c78351057e 0x29d4102841911fe) (w 0x816294899d046a 0x10cc32080c30f61 0x14a41028a3d0d46 0xf8c35d848b0366)) (q (w 0x30e33e83e71cc2 0xd644918b2d18ed 0xc471c80b7054e 0x10d42e384f0840b) (w 0x1aac0a482d717ba 0x8240618529173e 0x248c5968e610366 0x2cac1f387690916))) (q (q (w 0x8142fc860112ca 0x273c11385350cfa 0xa9c1ac80310516 0x294c2d740b7816e) (w 0x17242e88a731672 0x28f4727896f10ea 0x286409b8671148a 0x14d450382a7016e)) (q (w 0x31fa05bc99d0062 0x3a2401840c38206 0x3a240b74031816e 0x2de0188a2702b6) (w 0x28645a08edd16cd 0x223c20c85c700f2 0xd3c4848c891556 0x2594300836f0de2)))) (q (q (q (w 0x79c10e821311fe 0xc4513817d02fe 0x99c6a94137933a 0x1154242881d1e5e) (w 0x25940348601148a 0x87410988ff1dba 0x2d0450c899d06b2 0xc451381370b36)) (q (w 0x293a09bcdfd016e 0x289c09b81499cea 0x331c0ec41378062 0x2aac68a8a3d0b6e) (w 0x1bac37889cf086e 0x26746cd8b4f081a 0x84c4b286010292 0x289c05b813702e6))) (q (q (w 0x1314313415b8062 0x29cc4118863192a 0x171c5b3416f909e 0x14cc6448aab0832) (w 0x2d0476e816f0aea 0x18040a4815b1432 0x87410988ff12ca 0xc451381e702e6)) (q (w 0x37f409b80b7133a 0x24243788c5a816f 0x37546f8888e82b7 0x223a0b7c59b1602) (w 0x2f1a0ecc1450276 0x49c76681830dca 0x106453c8a44840b 0x28cc5be89650c02))))))) (q (q (q (q (q (q (w 0x28640ec888f018e 0x60c0b7805702b6 0x2674093817d1be2 0x1ddc24b40c7840a) (w 0x5fc58084a682b7 0x16dc52c416f824e 0x15040148d15011a 0x4dc51988431922)) (q (w 0x5fc063821d0432 0x36740a44029824e 0xa60b78029011b 0x49c3728bc702fd) (w 0x34aa014c16f0052 0x2dc5198c91028a 0x5c4093808d1696 0x293a014c0c70052))) (q (q (w 0x236014859d0e86 0x279405b82191bf9 0x16445198127011a 0x1a044b440298052) (w 0x223c23580890496 0xc451985950226 0x2360918029144e 0x76412486811d21)) (q (w 0x28cc6388147028a 0x2240148a270062 0x1a041c882a4816f 0x28cc5578a4f0112) (w 0x2340148a270062 0x37f46ce408d816e 0x31e52f8b02816f 0xdd412181379b3a)))) (q (q (q (w 0x17e456082ac8293 0x90c1258931147a 0x19fc609416f845a 0x28cc0a48a4f0307) (w 0x5260148a270062 0x289c01881831465 0x17e456b41838052 0xa6c33a88fb199e)) (q (w 0xcd476e816f054a 0x28cc2ea8d9d043a 0x47c4a280eb0062 0x48c089888f178e) (w 0x293c572814902ee 0x23450c81e70306 0xff2046c029144e 0x293a08fc5370a72))) (q (q (w 0x2340c08597016e 0x48c08981d9178e 0x289c0188a330292 0x47c2ab408d8052) (w 0x1654755411f8aba 0x9c4474149828a 0x60e6e98a4e82df 0x289c0188a33016e)) (q (w 0x5bc5db40b78052 0x5be2c28a590a92 0x289c01881831465 0x8166ce81838052) (w 0x17e431384d91db9 0x8740f3817f02de 0x28cc10c89450baa 0x1bdc45b886b0062))))) (q (q (q (q (w 0x2dc102808d059a 0x5be0c18029144e 0x17e42358edd0c4d 0xee429985850b0e) (w 0x175410e81e70726 0xc45198219128a 0x22dc43588b1158a 0x81404682cd0dee)) (q (w 0x60c0148a27016e 0x364c76e416f82de 0x183431381b30a32 0x89e2fc85810c12) (w 0x2912145c8d306dd 0x89c145844d14f6 0x273c37b88b710d6 0x51c0ec816d02e2))) (q (q (w 0x26740188a3302de 0x87404682cd03ce 0x8644a285d50306 0x2dc1028029144e) (w 0x162c378836e82df 0x1214313844d0bf2 0x1bdc45b882510d6 0x5cc50c8edd00d2)) (q (w 0x28cc0b7859502ee 0xb340f3899d0062 0x60c10e88ff011a 0x289c10c89450baa) (w 0xa605b82050052 0x121205bc7410061 0x226c3e185df14de 0x5920b7c6b71132)))) (q (q (q (w 0x34420b8cd351a1a 0x29cc6804183889e 0x327c55d41d994fa 0x89e0038156840b) (w 0x1bd414787011341 0x150436486028517 0xa9e3c884ba851f 0x1bb4754802716b5)) (q (w 0xe462e9868e85af 0x29321c9c0991809 0x18446b343b98a42 0x15fc72243e382a6) (w 0x18040fa8a6b170e 0xa2c12089b487fb 0x1cf408689b68483 0x9044d5828b136a))) (q (q (w 0x90616f84ee821b 0xa02145c04504f9 0x232a0f8c06703e2 0x3a24518440d8a26) (w 0x1fd43e08b82886b 0x42471244a784c2 0x13660848e3a898b 0x22e2276c6a30c8d)) (q (w 0x380c51944ef9302 0x144e3a1873d13b2 0xb4a29bcb891cc5 0x3c5411883130126) (w 0x2102169ca610d36 0x289a189c6f71b22 0xdb22a9c0110e7a 0x1fd412f837f0676)))))) (q (q (q (q (q (w 0x1bdc12583791172 0x223c08d891086f3 0x233c2ac82a5008a 0x3aec57483790cb6) (w 0x35aa1bcc0110496 0x3ae457445559602 0x2cc043822d0536 0x2c6437b88b90f22)) (q (w 0x234491827f06f2 0x7845b840878022 0x291404389cf0696 0x2ed44e740878022) (w 0x2ce008824b06f2 0x2ea4281853b02dd 0x30ac41285790aee 0x9ac45788b714e6))) (q (q (w 0x361c4e780b10dee 0x21c50c8ae508aa 0x248c5038a4b148a 0x1bda043c011011a) (w 0x1e3c45b80b31632 0x3ac47f81fb02ca 0xa44918ed30f5a 0x259400880a5128a)) (q (w 0x2c64014892311c2 0x3b4c096894501d6 0xbfc581408d8022 0x2cc0464087810e) (w 0x16b44474087810e 0x273c580834b1402 0x2960ff8b54811b 0x248c059c1ff1a4d)))) (q (q (q (w 0x4b44a280eb0052 0x786166836f02df 0x78419d83bb19b5 0xffa0f0c08d059a) (w 0x22f447f834d0642 0x248c37b88b90f22 0x13842fa41fb8052 0x18e426a81708643)) (q (w 0x17841e441718c76 0xe4300826710ce 0x20042b880610aea 0x3e43fa8a73099e) (w 0xb9e1738a9e8073 0xb340f081fb06dd 0x29120fdc555133a 0x248c1ba822d05ce))) (q (q (w 0x5bc6568a190052 0x248c4ce856f015e 0x5be04682cd0052 0x22e445780ed0071) (w 0x1bdc1408d2705e6 0x99c1c1886701e6 0x29140ff8d8f140e 0xa449182cd133a)) (q (w 0x28cc0fd803507da 0x23fa01cc08d02de 0x337c0f3821b095a 0x2514096836f069a) (w 0x248c4ce81e10072 0x291201cc2cd0052 0x2344ce8a1908ae 0x23601c8a4f16c2))))) (q (q (q (q (w 0x293c0468aef1465 0xa44ce89230072 0x5be2ea8a26811b 0x159c2b58599088d) (w 0x7ee3068cfc83c3 0x300a173cc730219 0xf544b04379868a 0x140e71c89548793)) (q (w 0xcd418d8b211865 0x221c6188a0f07fe 0x18040ae8575109e 0x2a8c29a806d0a06) (w 0x156637a8b230b3e 0x704200817314ad 0x155c2ac89bf121e 0x174c29a859f158a))) (q (q (w 0x1bd459180370062 0xb4c05641739546 0x21343d481730bba 0x24d4300857510a6) (w 0x84c10c88ef0a06 0x14d45098295043a 0x2c8c55180370062 0x5747448c330dea)) (q (w 0x1bec508862b0cb6 0x311c2cf8c31141e 0x2bc4c640ad8dfa 0x168c2b78e891862) (w 0xc451341739226 0xe6c56641c19466 0x30a169c33d1dfe 0x7243ff439b83ea)))) (q (q (q (w 0xed41bf85750d1a 0x14d419e8e25151e 0x21243b087910fea 0x40c549883f14e6) (w 0x1006133853e8393 0x78a281c51f0c4d 0x2dfc1bf41e38dc6 0x2d9229fc33d04ce)) (q (w 0x9f22acc98d046a 0x2c344c542ff85fe 0x2c6c5308a731282 0x1e243c3845b061e) (w 0x25e445e8a670522 0x83c10d895511de 0x8d431589e703ce 0x31b43c78170841f))) (q (q (w 0x24d42ac87e50fce 0x18ac11a8885041e 0x30c437d8a0f0cb6 0x153c66a8a0d1422) (w 0x5c6744898d03ce 0xb4c5d88d9511dd 0x1e3c508897301c6 0x15643f287e718da)) (q (w 0x3a244c68c31141e 0x83e0b88a0b0206 0x2c6c56281e31dfd 0x38c6188789141e) (w 0x83c49a821b11de 0x26340b88a0b0206 0x5c60568c471d12 0x5c60b88e031431))))))))) (q (q (q (q (q (q (q (q (w 0x5c20f1c6e317b9 0x1b8c56841719c1e 0x40c7538ef30f12 0xa460088922841f) (w 0x5c605681710c65 0x56217ac26705e9 0xd2c65985ad1aba 0x1a642658d72861f)) (q (w 0x189c41d81931aca 0x176c06080ed0a2a 0x279c0f38935043e 0x64e4aa86011426) (w 0x64c45e821b11dd 0x116c3c3886310ea 0x99c1c184cf05ea 0x2554300830f137e))) (q (q (w 0x1bec32d8a191422 0x168c6188a0f131a 0x79c3198e031d12 0x311c70786fd0ade) (w 0x64e0b8810d015a 0x64c17ac3db07fd 0x5ca0c9c6fb0d8e 0x1bd45068afb19aa)) (q (w 0x5c408681931c1e 0xcf42004171815a 0x18240ce8b0482e7 0xbac72541938e26) (w 0x67619e8a8f06fe 0x1252175c6091d45 0x2e5c1d1430f88d2 0xe8a200c2bf14be)))) (q (q (q (w 0xcbc5cf41b7836e 0x11a60818ba68747 0x132e02280430719 0xcb22acc7a30219) (w 0x170c1d0856b020a 0xe2082c1c30dd2 0xe651981c1010e 0x2eb2043c0291245)) (q (w 0x176c49b41c3849e 0x2c0c70b424f8ba6 0xf542d68c7b07fe 0x10aa1d0c10d0696) (w 0x10ae45d883109aa 0x29b215cc0ff0571 0x40c54943a5874a 0x180455a894c8acf))) (q (q (w 0x247c50645718bf2 0x26c451489af1436 0x275c48f89d48b2f 0x174c6d4459f93b6) (w 0x1f9c59787e518da 0x24d448f893a8b87 0x178648f8a3c8bbb 0x2fea057c0af0219)) (q (w 0x186650c896503ea 0x186e3e286df14e9 0x24320d3c1a7037d 0x1d0455041bf8b3e) (w 0x19b411a861a8b3f 0x17bc75a461b883e 0x2d8450745ef8bce 0xc43a081c88c67))))) (q (q (q (q (w 0x2a4c01841c9806e 0x129c3e3463b806e 0x170c4a088490f5e 0xcf43368235173a) (w 0x2de01b80b6894f 0x31722e1c47502e1 0x2dda326c33d046a 0x163c2b246778bf6)) (q (w 0xe7466c468d8a82 0xe02347c6090a56 0xddc475837d06f2 0x23ac1da8b8086f3) (w 0x288c25346b386ee 0xddc475861b04ca 0x9962e98535067a 0x129e23d8ac1103d))) (q (q (w 0x712307c1410c1d 0x42c359432d865a 0x150c5ca40f781ee 0xdbe1b7810c8d93) (w 0x1b964c6841f131d 0x60a380c0090829 0x113e2ff844f14ee 0x1c023a4c7411339)) (q (w 0x164c50c4701801a 0x166450c45938382 0x1e3c0b345938b26 0x307c77f47778fe6) (w 0xdfc53f86ce8f27 0xcf41bb88eb100e 0x3fc03087928d9f 0x1eae0b889d48f47)))) (q (q (q (w 0x1aca3c9c06b0f25 0x7d43c987bf01de 0x2c6c5dd46b3867a 0x1b3a359c7890d66) (w 0x83c1e18539045e 0x40c0fa8d0317ba 0x1acc5fd46cf8ba6 0x1ace19e81f50f46)) (q (w 0x14f43b281cb0321 0xefc1198a8b0816 0x1f1c3e5880f0f2e 0x2a3c539837711d6) (w 0xcf453e837f04c2 0x3ec1db89ec8323 0x2a643d781908397 0xfd41f44191867a))) (q (q (w 0xc408183af13da 0x52c2c24261806e 0x10e409e414b8a92 0x238c5e28284827b) (w 0x1b947168928850b 0x8a440289f5131e 0x19c44c9867d0c22 0x238c5e28684877f)) (q (w 0x38b40fa892909d2 0x196c20f83f582e2 0x2524338899302e2 0x3a0c113440b877e) (w 0x263c2c784c7051e 0x19c40ae83770816 0x1c22113c3bf0cfa 0x185407685df09e6)))))) (q (q (q (q (q (w 0x8542128a651252 0x101438981e70436 0x11542fc89890e6a 0x1ad44ca81711322) (w 0xdf4160835a851f 0xa3c1dd8a5f19da 0x1fd44118465050a 0x9ac2bc8853109e)) (q (w 0x3b6c22a8e0d118a 0x265c4c48cd51322 0x264c31581710cb6 0x17e436389950ce2) (w 0x3741e48cbe850b 0x1bf41ea858f1322 0x26542fc8285130a 0xa16338899302e2))) (q (q (w 0xa144c786e507e9 0x1bec32d86711326 0x5c423a8dd3120e 0x2a1a147c6111292) (w 0xeec41a435b94d6 0x24ac27488e286fb 0x11541ad88530f22 0xd6e4c88171132a)) (q (w 0x10740eb85051c19 0x21d43d2860103a6 0xf6c0ec878b1292 0x18ac16083ff0776) (w 0x264c498899d04d6 0x1b1c1428e030162 0x262437d865b0ce2 0x7fc737898f132e)))) (q (q (q (w 0x24a44ca817108aa 0x2612058c99106b6 0x16ba058c0b11616 0x31b42ff85fb083a) (w 0x20fc4228c751672 0x197c37283910ba6 0x26744c789930c56 0x241c7018e751862)) (q (w 0x26544c489910162 0x2612058c17108ea 0x1bec4838b0b044e 0x2c60588dd3051e) (w 0xdb20e9cdef08e5 0x8ec62e41d784a2 0x380c4ce42278852 0xa16058899b0e7a))) (q (q (w 0x3a7208fcee3023d 0x432147c21b0672 0x40c6c5435b9402 0xefe233860e8723) (w 0x1fac065804714c5 0x1c42065c40d0132 0x4321e4c59b086e 0xa144c3412d825a)) (q (w 0x1a3c15f42858e86 0xc1c5d78d490c5e 0x182466c8b69100a 0x266c61a883d0e7e) (w 0x251c0088991050a 0x266c05889870e92 0x184462b40b1850a 0xc1e52b810c850b))))) (q (q (q (q (w 0xd5625f860906a9 0x122a1a7c34f0219 0x90c08643f587ce 0xd5e1ac83568487) (w 0x4321b6c36d0219 0x49c086437186e2 0xdd61ba810c824f 0x4d2098c3590261)) (q (w 0x44c086413586b2 0x46e08d810c8227 0x432091c1230219 0x924086412f825e) (w 0xd2e1a5810c8493 0x4321b5c36b0219 0x92c086434d869a 0x946128810c8497))) (q (q (w 0x95a12ac2550219 0xd6412d425786b2 0x9761ac825c84b7 0x432205caab0219) (w 0x2de40864425976a 0x1196659810c8873 0x432233cc7d0219 0x324408644c79912)) (q (w 0x177e642810c8a0b 0x432307cc530219 0x31a40864615991a 0x1a3e5a7810c8d0b) (w 0x432372cb010219 0x2a5c08647099a36 0x1cfe6b6810c8e23 0x4323a4ccbd0219)))) (q (q (q (w 0x3a3c08647659b46 0x1e4e695810c8f17 0x4323cbc3591d51 0x3b2c08647a3924e) (w 0xaa6154810c8f4b 0x21ea0cbc1970219 0xd641e847ad86b2 0x1ec643b810c87a3)) (q (w 0x4323dcc3591bf1 0x388c08647c39412 0x1fae6cd810c8f8b 0x25d23fdc8cf0219) (w 0xd641de47ff86b2 0x200655f810c877b 0x432402cb7d0219 0x2ab408645ad8b5a))) (q (q (w 0x20a64d6810c901f 0x432419c3591659 0x37d408648439352 0x21761ac8a489097) (w 0x432393c3590e4d 0x272408647cd8f9a 0xa6014810c90cf 0xb5a329c6530219)) (q (w 0x2eb408642d786b2 0x21e043810c90ef 0x43201cc0390219 0x155408641c38386) (w 0x236046810c8aab 0x43243dc8f90219 0xd641e4410d83ae 0x7760ee830483af))))))) (q (q (q (q (q (q (w 0x1922182c22f06d1 0xd6635186d709be 0x2ea1e4c77706fd 0x30c476840bb81fe) (w 0x1d8c54f44df84fe 0x28ac133833d02e2 0x37044b344df89be 0xd34379476384ce)) (q (w 0x350450b47778e2a 0x16dc27088c2910b 0x20be723882e9123 0x156e6b988790ab5) (w 0x21e62a0858d1a41 0x3462449c0111c61 0x1fd459c837b0dc2 0x2daa44dc8b9115e))) (q (q (w 0x11ac58b42c98592 0x1c4c304873288d7 0x232e3008eda918b 0x11d447884571381) (w 0x5c450d898f143e 0x287c0b980ae919f 0x2452469c6310ade 0xdca469c8d31ba6)) (q (w 0x30c450e48e18dea 0x23844c788d311c7 0x1bac617837091a7 0x32043218bd109ca) (w 0xdc01844e58fc6 0x226e133889a8063 0x2ce41dd88a50cad 0xc244dc8af1136)))) (q (q (q (w 0x243c4a148a58e7a 0x24842b3868e91c3 0x2382477c0eb0062 0x3ac477868f0212) (w 0x29444268ac51526 0xc429a86011486 0x1fda347c8a5139a 0x338c69948e186a6)) (q (w 0x712477c2b711fa 0xffa0d3c2b7034e 0x32fa47cc3d5065e 0x2cec50a838d0606) (w 0x51c47cc8f90796 0x2c6c562868a91f7 0x273447d8a308d17 0x19cc320468f8d1e))) (q (q (w 0x5ea47dc4330d46 0x241e03c8595028a 0x242633d824b0c91 0x244652f8e13057d) (w 0x20c2493c673164d 0x30c4518483198da 0x28345918ae69253 0x1bf451849499462)) (q (w 0xdec19d836e92c3 0x1a5c420887f0fea 0x99c1e0826f15b6 0x2644333870d1386) (w 0x30c451489d91456 0x258474b81771e4e 0x10d4519894902ba 0xdee5198e031462))))) (q (q (q (q (w 0x207c5308e4f0d09 0x199c290841f192a 0x28ac61881711452 0x39d44798a1b049e) (w 0x10d44c88219043a 0xdec4b0cdb31462 0x11ec0c6881e86f7 0x196c5148e97083e)) (q (w 0x1bec61889490dfa 0x10d44c88a3102ba 0xdec4ac821111e6 0x270a0c6c9611466) (w 0x24a4514826f1e4e 0x26445188a2b0e1a 0xe02108cceb086a 0x1a5c420887f0fea))) (q (q (w 0x99c5f483bb15b6 0x1d946a689c30d76 0x199c51487c30e1a 0x38e450d8a0d1862) (w 0x26445158a331cea 0x1d045188211086a 0x27640c68c468423 0x846289818d8422)) (q (w 0x62e17782f30315 0x268a137c34f06dd 0x297c39c42ef9606 0x1bec3638d7686f7) (w 0x270c26f887a886b 0x30c47448991086a 0x84448b85131462 0x48427544df93b2)))) (q (q (q (w 0x1e0c2cd88c089d7 0x19cc0eb47658c0e 0x1384292870083af 0x181c2a187650f87) (w 0x141c38041d783ae 0x19ec567849b09c6 0x150c376859b086e 0x75c3b286070f06)) (q (w 0x75c3e1878a83af 0x75e30385430eca 0x127c24a80790825 0x126c04487fe8cf7) (w 0x181c2098a05082e 0x75c36c8437098e 0x1be23b2c6730b36 0x38923c5c6730b36))) (q (q (w 0x75619e826703aa 0xedc11189f7139a 0xf5c69e47c39286 0x3ac4cd81810f86) (w 0x34f21ebca4f1486 0x1e2c52783d70152 0x126c2f1805100a6 0x131c3b28079001a)) (q (w 0x11dc2708e5f09d6 0x19cc33d85250a5e 0x181c2cd81d70db2 0x2a46ce43d7886e) (w 0x1494270800d0bc6 0x11dc30386d90cf6 0x19cc24d805303ae 0xf5c21b859b00f2)))))) (q (q (q (q (q (w 0x79c0e988de8153 0x226c4fb89ce83a7 0x367452282cd145e 0x2a422680b10e7a) (w 0x16dc2f1805100a6 0x138403c800d0936 0x19cc33d852508ee 0x75c1eb86070db2)) (q (w 0x1ee2054c4370b36 0x105c24d85f50112 0x138405484130986 0x11dc36c86730cf6) (w 0x166c0eb84c709d6 0x274a054c4370c0e 0x75e2fa820b0d42 0x1f821ebc6c10e65))) (q (q (w 0x250c4e681ff076e 0x31241c58921149e 0xf5c459822d0526 0x28c2149c0570152) (w 0x24c46ce44778df2 0xa4c21b8349098f 0x4c404583bd01c2 0x178c2dc8e5f004a)) (q (w 0x14940eb85430b6e 0x126c24a84e10a5e 0x22e33980a9086e 0x15bc0088bb908e5) (w 0x31840eb408b8116 0x1d6c339843715b2 0xbc19a825681c3 0x19cc38c84b10746)))) (q (q (q (w 0xef43528f088527 0x17d42db82eb1262 0x32b40708d9d0526 0x144c33980a9086e) (w 0xb5c72f44eb8116 0xb5e21b8083004a 0x127c32486c11189 0x10dc012802f124e)) (q (w 0x161224fccad0ce6 0x32b4054849f077a 0xa4c69e449f8a82 0x16dc2fa8cad15ce) (w 0x127c6248a4f01c2 0x11ca070c4eb01c2 0x22c5184293896a 0x22e5b080e109d6))) (q (q (w 0x2fb437688fb0be9 0x22c393885d1cbe 0x4c2045c0a9086e 0x15b437685450a96) (w 0x2a421b808b0aca 0x396c006408b8ce6 0x1e5c20a88fb00f6 0x29045ea86ed0a86)) (q (w 0x22c33984370aca 0x1054292861281c3 0x10dc2a287010f2e 0x1494187449f8ce6) (w 0x3674502430f801a 0x19043668b61080e 0x6ec2098417092a 0x17b424f8e5f0232))))) (q (q (q (q (w 0x3842f585e5061e 0x125621b86730116 0x179424a82d7124d 0x19cc21b808b01c2) (w 0xc3c3e284bc8117 0x397c36486ed0e02 0x2014339812d15da 0x1592070c4370116)) (q (w 0x12dc25e841503ae 0x10dc04588050ce6 0x14a439241d781c2 0x1bb438842d7861e) (w 0xb5c0eb430f8f8a 0x19cc045830f086e 0x16dc2dc873283af 0x75c2a184370aca))) (q (q (w 0x1e1c59c865885af 0x266c4e6846304ce 0x2a44a189211486 0x7641dd8cc4892b) (w 0x273a0ecc1650f0e 0x74c0ec84eb8e7a 0x1254289801f089a 0x94462882d70d6a)) (q (w 0x12fc07080a90c92 0x16ec72f80eb18c2 0x18a437787250a5e 0x19cc18784c31cfe) (w 0x22c2b285b7100a 0x11340eb8543086e 0x130c39285b907ae 0x16dc4028673061e)))) (q (q (q (w 0x150c21b808b0aca 0x1b3415141d383ae 0x11c02981d31212 0xc3c26187250df2) (w 0x19cc04581d7100a 0x77c46f41d3886e 0x94426341d983ce 0x77e39986c10c92)) (q (w 0x180439b8cfb13c5 0x1e4443786270e82 0x293c47e81d901c6 0x77c23b896d1242) (w 0x74c24d80430082 0x3840548e7f0df2 0x171c72f80eb18c2 0x15942dc85bb0b6e))) (q (q (w 0x1c9429785190a86 0x201418781d70986 0x38621b86730116 0x293c3a0837b13c5) (w 0x79c2038bc883a7 0x2d6c1b586f283b3 0x397c2b285b901c2 0x10dc04581d70a86)) (q (w 0x2346ce408b8ce6 0xb34256408d8e7a 0x2c439e892311fe 0x81c39e88fe81c3) (w 0x14bc05480e1003e 0x75e008851281c3 0x386045858d01c2 0x4da06dc0db1245)))))))) (q (q (q (q (q (q (q (w 0x75c21b80e10692 0x1c02070c08b0b1a 0x12c209bc5450a86 0x17e449841df866a) (w 0x114021838e859b 0x14441542d78932 0x1a94128864880a3 0xf5e0968ce8861f)) (q (w 0x23423bc6ad1489 0x144c00880b10e7a 0x144a046c08b0b1a 0x322a24ac08b0b1a) (w 0x297c6ce44ad8d72 0x10dc0468349098f 0x12b625684950022 0x1002263c011098d))) (q (q (w 0x1cd439b86bb0b82 0x131c37780111b3a 0x10dc373808d0692 0x125438c84ad0416) (w 0x18fc7468d9c895b 0x2340708673095a 0x127a256c4950022 0x16dc662449f8a86)) (q (w 0x187c32544c794be 0x1e3c45881650dee 0x2bcc3ef87e71636 0x6cc2638ee501d6) (w 0x367419a8e49148a 0x4421b83490e7a 0x92c24f822d092a 0x234316867316b6)))) (q (q (q (w 0x4400f84ad11f6 0x257a00fc0a9092a 0x1c4c2db85bb17ca 0x273c0d9808d87be) (w 0x19cc0ef8e490e7a 0xcd421b8349003e 0xf76070867307ba 0x3674045858d03ad)) (q (w 0x82a1eec3dd03af 0xf7c04687350d72 0x192435284eb0dce 0x10dc38c8b7316b6) (w 0x1da2105c01f0ce6 0xa4c04680090a1e 0x95c00280270932 0x3842c68673086e))) (q (q (w 0xa4e1ee820b0116 0x19cc14986a51d41 0x13aa105c20b01c2 0x163410589c30022) (w 0x3672105c08b003e 0x82e6f6820b0742 0x82c149cded09d5 0x7c149420b803e)) (q (w 0x398424581b2803f 0x7c1f38ded0e7a 0x17140cf895e8527 0x1c1a0cfc7130c16) (w 0xa4c47d80f501be 0x2dba06fc01f07ce 0x24149c0a70d72 0x9438c8b5b0932))))) (q (q (q (q (w 0x67c06f8005005e 0x3842c68673086e 0xf9c04585610416 0x3a8432440df803e) (w 0x38433984370d4a 0xb5a06fc0df033f 0x13424c42d780a2 0xc7c139807b0612)) (q (w 0x2d6c15f82570d76 0x10dc16b86ef06a2 0x67c1ef80e10ce6 0x185c12b4309803e) (w 0x16c400f819f07be 0x22c2c680df0612 0xa4c23943dd8152 0xf7407a8b5a8527))) (q (q (w 0x19cc05483090b62 0xf7c06f808b0b1a 0x126206fc01f033e 0xbc0128b5b0526) (w 0x19cc21b80df000a 0xf7c070808b0b1a 0x39a012c01f033e 0x9c24c80a70a22)) (q (w 0x4dc24f86a5000a 0x2d6c32088fb0dd2 0x10dc0128ce91dca 0x384045858d0ce6) (w 0x75a012c01f0416 0x7e00f80250742 0x10dc18783df05ad 0x963398b5b0dde)))) (q (q (q (w 0xc3c3a08a5f13c5 0x7c2cc84370ce6 0x1ec0cb40df8116 0x1e1c16684ce81c3) (w 0x86c12040f5917a 0x126402680cf01a6 0x3d447e833900ea 0x2a9c070899b04ce)) (q (w 0x1634518854f08ea 0x19cc21b8649061e 0x16644e680051486 0x942cf801f0116) (w 0x22c00f854f08ea 0x153c23a859e804b 0xdc203ac08b003e 0x38637780d38236))) (q (q (w 0x9407087fb1409 0x2d6c0458599003e 0x37c39a40258ce6 0x9432486c10dce) (w 0x9621b867316b6 0x278a06fc5e507ad 0x2bf4449821f188e 0xc3c05480df0ed2)) (q (w 0x163451884370ce6 0x7c0c785290a5e 0x2002054c08b0b32 0x1b0438b81d30b7e) (w 0x63c09b80a90c82 0x166400f85290a4a 0x10dc339830f0116 0x81418d86d48153)))))) (q (q (q (q (q (w 0x19cc3a089e31052 0x7c1a580250496 0x2a6054808b0b32 0xb3206fca5f0b3d) (w 0x38621b8673061e 0x11cc0268241019d 0xce424c86d71c92 0x22f40b488fd00ae)) (q (w 0x65e64984ce81eb 0x7fc07a819f8f0e 0x3d651886730352 0x20d447e819f1179) (w 0x278c07080f51286 0x37c55382550e82 0x2734012824b1336 0x10dc339830f0152))) (q (q (w 0x166400f858d1462 0x2a623a854f0116 0x146431380e10b3d 0x22f43c8886f040e) (w 0x266c054852f11fa 0x2a9c2cc80250496 0x22c2a78475003e 0x3b940968942804b)) (q (w 0x4dc01285c70bb6 0x7c05485290a4a 0x28c4564808b0b32 0x22c2c68599003e) (w 0x2a60088a30804b 0x22c2c68599003e 0x1cd42db8f0e81bf 0x1d044f18a5f1262)))) (q (q (q (w 0x2d6c32486e70d4a 0x293c33984370e32 0x22c2cc801f01be 0xeec0e589cc81c3) (w 0x179439b84d31286 0x3924373818f1122 0x1a9416a86410dae 0x37c52780e1086e)) (q (w 0x153c23a8aa7004a 0x19cc0458599003e 0xedc07d83e881eb 0x250c4e681cb83fe) (w 0x23652785e5011a 0x266c19c82bd0541 0xedc07d81df0962 0x293c4a185f503fe))) (q (q (w 0x1ae418d8e4883a7 0x2340e985eb1186 0x11d4553867301ea 0x7c06f80250a9e) (w 0x384116808b0b32 0x11d406f8a4f0b3e 0x22c2cc801f0a9e 0x33a447d8136811b)) (q (w 0x37e04684371dca 0x7c51880751591 0x1d6045858d0b32 0x1e3c5478d3f02c9) (w 0xd943ef87e714fa 0x3ac65289cd067a 0x2a9c258849f1dca 0x234116854f08ea))))) (q (q (q (q (w 0x940458599003e 0xcd412684370692 0xfec34940e180ea 0xeec1ea89cd067a) (w 0x3d416a83fe81eb 0x3b9407582571486 0x234070899b0f2e 0x8b403a84370ce6)) (q (w 0x22c2cc801f004a 0x12640538930804b 0x94c01380df0a4a 0x1d40128005005e) (w 0x22c2c68673086e 0x1cd436183fe804b 0x192435286e714be 0x10dc339802516b6))) (q (q (w 0x293c2a784750b3e 0x22c2cc801f16e6 0x1732012c437004a 0xff2013c1651a6a) (w 0x7c4bb402f961a 0x9441b8401f80aa 0x1d62f58c6680ab 0x1d84081806f08d1)) (q (w 0x147423f406f9172 0x381c560408b8836 0x1c7c2ae408d958a 0x37e3b78094814f) (w 0xf3435782511779 0x28c2070cefd0806 0x245207aca171c0a 0x11120e9cf030f5a)))) (q (q (q (w 0x38627280e104aa 0x2a720ebc24906e9 0xf0c54741df8eaa 0x197c4188844840b) (w 0x2b72105ce1d083e 0x5142b78a171646 0xee284803a8483 0x2702126c65f1081)) (q (w 0x5bc4a242938556 0x19c45f0416f849e 0x2ca449c424f8d42 0x2834035859707c2) (w 0x28a4057827f0cfa 0x1bd40c689170ce2 0x3fc03082a08557 0xaae15586fa80c3))) (q (q (w 0xaf60358c27153d 0xaac166ce890161 0x40c71342ab89be 0xb5e01e848285ab) (w 0x1412184c68b1161 0x37fa1a4c1270f26 0x5140bf83d7808e 0xd261a48591024e)) (q (w 0x9ba1eec2a50161 0x138c24b426f8226 0x384c20043fb89ce 0x10061a6895087fb) (w 0x2c221bc6ef06dd 0x92c0584445866a 0x120e614840688d3 0x311a24ac6f106dd))))))) (q (w 0x5dc62344978432 0x95612a8876893f 0x1cf4256ce030051 0x138e39e8028898f) (w 0x92c33a8bab0549 0x2c142c342a58f46 0x28140a28a171646 0x9d7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150409306713055330424),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,2072663),(14,312064763353001452994820997300640330659934752020275206),(15,117109263638633),(17,1607818055877165076),(18,15369674953),(19,123622995529543825678925849),(20,138548733771828),(23,846835615589746794295130841113),(24,8322211925),(27,16979255381),(28,9298122889581065871412),(29,129757339050160),(31,15975195640698048151559),(40,896320791733747847),(42,1031422182813761588),(48,18135842833758628912242693),(54,12953313433),(55,113945870675636319288590361),(56,7969714099905612619911),(58,7859236301295347466385),(67,138546787024920),(69,12101532533449124552774),(70,8458022326779689454908237087744053),(74,1207024624592855044),(82,36573843294895178854375444),(83,102763306844201000429395988),(84,139104865665144),(86,136902150922312),(87,1026867997530464281),(88,1376296),(89,544992731462836244),(91,5839167553),(92,3984960646211910934569),(93,11363433067675876794373),(97,3468379745757778149401),(98,7181353014),(99,12953419945),(101,60453633577601448048566417),(102,61964864567030738534408327),(105,959364588171845684),(107,544992735825420358),(108,15237573608719084118071),(109,1134990678645768225),(110,470472529852196690280275697737),(111,1783485376896278532),(112,5132016670342460933408017215643700),(113,1261030437329993745),(114,720662262176702604),(115,1126030763625996460),(116,7748474768760792842387),(120,14942245541958624911366),(121,4464607518978239553574),(122,103372308125991633848950878),(123,2535563669436711720926666868187157),(124,14942159953224739758086),(130,341682879392931493082508766518321676976268),(134,125906028175412),(135,67103426741923787264565398),(137,84122639949876),(139,7969961814378463568007),(141,117107988783156),(142,65289410570969868984828037),(143,462801633149624998881082190203459379568646),(145,84122639835188),(147,117108257234996),(148,11363937490076401287193),(150,117108525670452),(151,117107988668468),(152,5756068780064155664437),(153,309516445693139239664316129348),(154,7822104116319625445429),(155,117112150016204),(158,574469468118841478306992275589),(164,968384431541919879),(165,999917878961758355),(173,65894427067769522454855813),(175,33249260523575288963399721),(176,1585381974108504096),(183,138552693456989),(184,16711688264),(185,3800484172986658922521),(188,1139536614974365892),(193,12101532534548770398216),(197,4464612022574645682223),(198,117658012811350),(199,1117012568382709880),(200,562197647966791730944219014152751562432537),(201,66499000721093323551645828),(202,14905446628855839596585),(203,124830741000754660395900969),(204,1116958685332807753),(206,51509735027119074660969479674926350340),(207,84936188953471897630597161),(211,52291945368091361583186060),(213,13892944031),(215,139102986543301),(217,1135026966690889852),(219,75564874330933330707718293),(223,564564738362135384879714967593),(224,138552828133500),(225,95118024548404),(228,391859900516835353),(229,562980193548083225),(231,119860593524838),(232,16980238495),(233,954848893110493205),(234,3800299525401936732180),(235,92918665748532),(236,96767492497433),(238,927846536733384838),(239,207996898847158495410928009220),(240,616563056453364185377967079556),(241,3394583743570578186260),(244,1261024940040331272),(245,13208364209366677250121),(246,125357748330601),(248,4464580480333213016081),(249,3136239256746529644569),(253,1117015317564457080),(256,9150485859658302169097),(258,1396148323769294879),(261,31133566511757490439618580),(263,4612068853535188713497),(264,14362550358),(267,28412966764657727915663385),(272,154487692648499),(274,4464580470439084851220),(275,257522057164249040121491521541),(276,13893116063),(277,623987674226953477861527462021),(283,3726481021160122458137),(286,7221260807318735326679160785797124),(287,247607956756593339174915981316),(288,74961592138833777457561672),(289,95119098552372),(292,92919806599220),(293,125905424130100),(294,13134568225872584286281),(295,139104932896932),(296,125905692565556),(298,125904350126132),(299,774711505958502453),(300,106115624206369),(301,1026913085091250229),(302,1026915284114505781),(304,3210116310531607797785),(306,2535563674273374365196001340727337),(311,10268860468),(312,402911604467305548626650698080924291088388),(320,544992731664162824),(321,255046176679795866753950859272),(322,14429814943),(323,869291496649777305),(324,10921215611965601529864),(325,100067236438153),(327,7674768878700193783944),(328,83571205922840),(329,1135023666544484406),(330,548888),(331,1396172513494884393),(332,10330307299411780313096),(336,18135842811238431282331656),(338,74961850217619221224816692),(339,1950081180720373777),(340,9335052405979439415348),(341,139104932773974),(342,1873549128207302688),(343,93091014645392451370721300),(344,138555176222792),(345,307041168638452088749129244700),(348,2150158270771006118239077379776518),(349,972865490711109768),(350,255037713018322819097787834388),(351,12483674284),(356,13134550210374361554989),(357,16980418653),(358,2039848),(359,8191322758109136871577),(361,31133566480215799031472148),(362,3136216737648679845913),(363,99135754459967082723344391),(369,732891939054826197901163962393),(370,2398315440155648008200),(371,16845537332),(372,116011228913830),(373,120411020517526),(374,1396146124410445839),(375,12953567415),(376,906280311418238056168472035369),(378,12953452703),(379,2231322579063310801896093310566414),(380,16980345006),(381,31435023117833409923325960),(382,137451705606319),(383,105015575634054),(384,113260906135695),(386,11363464594522804396052),(387,104465886789684),(388,13909259409475991150612),(391,1044961020786090036),(392,89464348029149190027550728),(393,36573991008493446672064585),(394,238710573607624723),(397,15973490865),(398,292764215905853465),(400,1135028616763678876),(402,1071984268622946449),(406,544759510864017286549810069644),(411,31435871731111196889595942),(419,17613974854745491238302311272268480516),(420,118211795427380),(421,12282388532),(422,12550823988),(423,12013690932),(426,120411020517576),(427,837769598262722613),(428,1044961021390094500),(429,11946467380),(431,1866130252360779871084523250941964),(432,7449862207),(437,98417364869172),(438,11946721332),(439,11946590260),(440,97867541938228),(441,116559574925396),(442,11007066164),(444,93695662009130803884531716),(445,130856783454380),(446,106113409359935),(449,3837386685926659776553),(450,250085952787434856848778534932),(456,36573843348944971653914632),(457,7674624745370176069774),(458,3991983132392807325053001755908692344842821636),(459,42041297754332823351920070234126581768),(460,3837386685926861103145),(461,3468379745757778141209),(463,65289927048272686871511094),(464,12953509940),(465,1044947826982265005),(466,11363577191111498047513),(469,32644797613767974040477737),(472,13909313462568936325175),(476,12101532526851584761873),(478,5756068781163868618805),(479,7969961827575354613913),(483,990910129817329812),(484,2029367048981818015752),(485,106115691372716),(486,106115691282591),(487,154485075099686),(488,53199082504204645391433781),(491,7969961830870466764935),(494,1044931881580167208),(495,12819292332),(496,30527775260712291088408584),(497,968391031363395743),(500,2213857015963857395732),(501,136903425425480),(503,9335047910077265846336),(504,725166955476254736),(505,37178453918299661143810121),(506,14698340511),(507,1540287703248609331),(509,8744729581171271843976),(510,869299193633931418),(512,106114886017076),(517,8117540287063797211188),(518,13423403151),(519,118209782268051),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(526,107599010100150317097787465),(530,12282265652),(531,122609238007910),(533,59157217612753264864292968906874978313),(534,30225949719762040749342724),(535,6653432566578965862610439078215684),(538,16711688375),(539,15234924596),(540,100616321007668),(546,12953460776),(547,1026932878649892996),(548,1026937276696404133),(549,4706083592785844875715963922743428),(551,468422195304538120),(555,463918595274367017),(558,70125667467949770584162437),(559,31435871780660140451348487),(560,12027664488512367419398),(561,153933574250516),(562,106115154231348),(563,9195003956),(564,125905154768936),(565,4706083593995028985776417889378436),(567,113263121064070),(568,119310435016855),(569,117661570228358),(571,9297717526027552858153),(573,12101532526851450544145),(577,8412584584709689049220),(581,14698397855),(583,8597155634079757156489),(586,14161182772),(587,12953297049),(591,119309964877973),(593,269902968788186869195566759980),(594,8458391268877382425687335111139353),(595,2109620690476139497335204344004625),(596,4575283464424686755886),(597,12953452716),(598,106113140752436),(599,990910129817288852),(600,125907840344240),(601,15053020595190753755202),(603,112709740839044),(605,1261030437732687889),(606,113809252466820),(608,7969952812676565639318),(609,120406322233476),(610,11363577188362450542621),(611,106113140727860),(613,104465886683271),(614,1135012665455452224),(615,1860038328989442086),(617,137453853221047),(619,3800484193329906098249),(620,11363757346091440709661),(622,129661279064764051601522700),(623,14362001472),(625,138548733747252),(626,9335083942172886859828),(628,12953297041),(629,5030569959396757869709833154510920),(630,1031448573240705188),(631,1697913688058929193),(635,2535556246633138598867306583105544),(636,8191322758108935544991),(637,1004424227167240348),(640,69288118900976797830923147639467089926),(641,12986931216839199686673),(646,7637744768020833730696),(649,14362288214),(650,983009018435119845220649476114),(651,10330415394599735599109),(661,1139534965237276850),(667,9335043410326197608596),(671,3800484189479467655209),(678,8117526747124300128389),(681,116556353429588),(682,9298118361792853803060),(684,117110270566452),(685,20771378191899166632398626289141383188),(687,419244659253953566905695262797196106547206),(691,12544348967910376906777),(696,9224241331644792496182),(697,11363649258601207734313),(703,153933775577093),(713,1135044009858662472),(720,136904834859108),(722,9335169515514951745656),(725,544758907138963729185699332228),(726,106115154108468),(727,7261357684284088551168453196193858),(728,7895918115861831000198),(729,71334740861516989099909265),(730,118209782366367),(734,1139532216055480348),(737,16711753921),(742,15089733919008555704326),(748,869299193499558033),(750,564561109960881122918252380185),(751,6896633329747963785767876605657140),(752,623990693146725068796143673369),(759,9335047913376740253780),(761,138553297895580),(763,3088737),(769,68916741670855888258367620),(775,9150409302313867870260),(778,15235055668),(780,84634105432843987057975321),(781,3726625148993387438100),(782,16980336853),(791,1868003),(793,1121521665835827272),(794,139102650818719),(795,118761685917903),(797,186922815889428),(798,12101532526851450413073),(801,139103590490305),(805,15237483539476121313335),(806,257522057164172480027539349524),(807,1044961022799651021),(809,137999716352052),(811,108202919607636518030991401),(820,1026926276277772352),(827,22951977047),(828,13208413752811003355174),(833,12953313425),(834,126034354072506568653963316),(836,3948067158065498464297),(837,15384998935372755279892),(838,1121517267924459716),(839,614076595801589187452196012063),(840,972894623742074901),(841,11437445230550093045801),(842,11363649245956354228265),(846,1639370194458083372),(847,1639378441399271468),(854,544992183452082217),(857,2535563674272857721242952596185113),(859,201218077605934),(867,15637946545),(871,20771337580029169195290098871176470532),(882,14295392308),(897,1022569908321486752808014635049),(898,126035128804232467466305562),(900,9187505492032373579828),(901,99135717629532080812924953),(908,125907840344228),(913,139105000005852),(916,4464607518978239553577),(919,1017936125426655410),(927,117109935022132),(931,1751936540138848260),(932,104465886666804),(933,1769950938648330244),(934,1787965337157812228),(935,93997782959210404992327709),(936,16980418747),(937,1823994134176776196),(938,1842008532686258180),(939,9924825742699498405954),(940,126034501659974905484714052),(942,544992733073481753),(943,3514653),(944,3547445),(945,33249260523579137388331049),(947,122058072907929),(948,14899667116),(949,1026926824623685660),(950,3514711),(952,11363577191111229612061),(953,7932964710997578661918),(954,14899601567),(955,124258908332084),(956,3481873),(957,13134568225872583925796),(958,1751958533056086060),(959,1769972931565568044),(960,14352044320389790793794),(961,950370032562618505),(962,1004420927289032734),(967,3514649),(968,3547417),(970,1121513969187749961),(972,14905446628856040955950),(973,3416349),(974,106114684543129),(975,262470492037476332793191841836),(976,3547421),(978,8154330172075734704180),(979,1540287703718486023),(980,3547423),(981,136902620020800),(982,702645110458195989),(983,11363757328498919055401),(984,10537295924),(986,11363433064927097757716),(987,14610298719827592028177),(990,3481897),(991,30528070408617471045271577),(992,3547433),(995,1783483730447679532),(996,14942340130748496445506),(997,1819512527466643500),(998,1031441424602669108),(999,106113073643544),(1000,76167972019532010070442038),(1003,14899749047),(1004,99135754491495030974652441),(1005,37480722203628425615786028),(1006,1139531116745236680),(1009,16980418780),(1012,138551887462465),(1013,117109934989364),(1015,1121514519010779269),(1018,3547447),(1019,106115154460822),(1020,1126006022466846874),(1021,1044961021926613044),(1022,1121512868870815831),(1023,75264081897717704300724277),(1025,906280312082334367367880622150),(1027,2150098843603716459575852614696964),(1029,16710983780),(1031,1139534964633034804),(1032,126034501659974902866935813),(1033,886396201694690895436865437737),(1036,3252551),(1040,4612077878327770497053),(1041,3481929),(1042,3514697),(1044,1031430430359216180),(1046,14610298737421724516418),(1047,5030582340612753309935096401281144),(1049,9297843628468399939605),(1050,106115624050833),(1051,9335034403677772824780),(1052,1639378441399271473),(1054,16980304079),(1057,8449626711987856973876),(1059,309515538334606165947242061853),(1061,1044961022799355956),(1064,7969961814378463568020),(1066,1135029716073283614),(1067,36573843294890230783574033),(1068,1062963875161890992),(1069,2190757759251544510709586683265044),(1071,11953868506667541897220),(1072,1026900988382969956),(1075,9335083949869669654580),(1077,3514721),(1078,900800198816596040),(1080,954843394345042004),(1081,864771401797632064),(1084,118211795869897),(1088,8191327264453851922564),(1090,693321382779867144933582512148),(1091,3481959),(1095,1134987379439861884),(1096,9150589484786903531640),(1097,136347495620673),(1099,963850593599782998),(1101,113949449321478517550407721),(1102,819735405523927094),(1105,80273342496870),(1106,8120885333),(1107,684627416702812184),(1108,1121512867729973332),(1109,981897982155816976),(1110,881506399244266231986032812052),(1114,3088743),(1117,544994935452770340),(1118,153934379556881),(1119,126034354072493372836585513),(1121,1117012568181407864),(1122,15973703895),(1123,3416445),(1124,9150409303414520447096),(1125,3800484190580187119647),(1127,9187442435588799922260),(1128,968374535534575763),(1129,1121514518943006775),(1132,864771401797632121),(1134,1139528367697477686),(1136,106115154231443),(1137,136903425556564),(1138,1062972121566142640),(1141,1491011),(1142,1031444175731146949),(1143,5030515478852723785504544193970192),(1144,9187442435589269807188),(1148,12953510038),(1154,9150553451591300604024),(1155,7933005263191407755399),(1159,106115154288793),(1160,12953534636),(1167,3726625148993387438105),(1171,69219046926241691201503365),(1173,153936527040529),(1176,14899749036),(1177,100617260728470),(1183,8449599695888791535749),(1184,1387177408666705956),(1187,2072781),(1189,1121518367771648213),(1192,12953534641),(1193,711649014467035166),(1203,13208364209366676987945),(1205,125352446599209),(1207,31133566511758590756855849),(1208,1130507972356915350),(1209,13134545706772720951337),(1211,109962438058089),(1212,900803498021822473),(1213,4464575992129231691817),(1215,626434233611070915574023757865),(1216,1950115267191676969),(1217,66498779337617298539855896),(1228,15052993570294320373764),(1234,9335052405979909374110),(1235,14499438108649850052614),(1241,126034243319974085320417305),(1246,3800421132487614677033),(1253,107598235323386772274356229),(1257,71335183677961896652873934),(1264,108203325431501441642864647),(1271,36573806527536961952342057),(1272,7933059328379182063750),(1273,7969961814377993674887),(1274,12953313437),(1275,106115154362518),(1276,99135754595081671299113028),(1277,89464348038143194538647559),(1278,16980238526),(1279,139104060350621),(1282,1116972980930379896),(1290,869295345343234198),(1296,886464203882927368394676707396),(1297,14647097636781151133702),(1302,1531274456545263635),(1303,206716307038249),(1308,11363487112520941248532),(1320,12618036868861838114889),(1322,8191322752610840264838),(1327,12953575596),(1328,3416421),(1330,3468379737510031597576),(1332,108313439240333),(1333,188022327394335),(1336,860288146155643045),(1337,3383639),(1338,257522056684620191652699734036),(1341,544992184458731561),(1342,3383607),(1343,2547993),(1344,2287643992258695602196),(1345,3136225745947647541273),(1346,15973728467),(1348,154487692648533),(1350,188022797295667),(1351,170428463505461),(1352,16980476124),(1354,972895731106177177),(1356,11363757328498918924313),(1357,4503227309703474807797720865194118),(1359,89464311009554755215458329),(1362,977365239832674376),(1363,977347095474798616),(1364,2072796),(1368,1261054628464943129),(1369,64987179143083960426365063),(1371,137453383458975),(1372,31433842382078812268691464),(1374,100616455315606),(1376,126034354072506568654004260),(1377,188024743452742),(1378,3416405),(1379,75566055071188231870718099),(1380,136347764326487),(1381,1139538264443338948),(1382,31133566403653505653219348),(1385,83571205734424),(1386,1866192158128120523177374324523020),(1387,28413151344703301518360596),(1389,2072812),(1391,972895730502197383),(1392,534855084482621883929247006868),(1393,136904567349461),(1394,1135017065582633065),(1397,16980222109),(1398,7969952819276588228756),(1400,227806659853984634505198206984),(1401,1387138925356941332),(1402,9150274193224595308596),(1403,16980476083),(1404,16040542380),(1407,89464348029142593159110694),(1409,12953567401),(1410,968384434159108228),(1411,103064911087296948547690516),(1412,1396172513025105961),(1414,188022595969055),(1415,7969898772232433639560),(1416,32039670540121858879045636),(1417,24093073512),(1418,1121522216464916676),(1420,1135032458745421929),(1421,3416373),(1422,2793781),(1425,977365239832690760),(1426,1076464776828543126),(1428,16980287645),(1431,3514709),(1432,1134990675222896664),(1433,1044941227764777096),(1434,16980344941),(1435,31132533327436932286980103),(1436,3383655),(1438,16980336797),(1439,255046176163273525740431646761),(1441,995412629462950021),(1443,106115624149152),(1444,122609909473438),(1446,85838345148890670566637580),(1448,905329639316308104),(1449,106114684526745),(1451,869295345343258784),(1452,7969714102104837128325),(1454,8560262140434176311432),(1455,8560262144832491298952),(1456,16711852233),(1457,8117504253867792375965),(1458,11363757328497979400217),(1460,16980492510),(1462,188022327394323),(1466,1387141674270367780),(1469,12581147876616525348872),(1471,93997782959226897801060393),(1474,1531270608053510173),(1475,188022797295635),(1477,8412616123095850721344),(1478,89464975092337560468619289),(1480,136904768676053),(1481,767554863252613549362604507166),(1483,16845750444),(1484,3468379744108645072934),(1485,106114684543133),(1486,12544240884268099321929),(1487,1044947826982125741),(1488,1873515038850056200),(1490,1531274456545517588),(1491,13909259409475521249300),(1492,1540287703248609299),(1496,8412616117598292582454),(1497,1031438677635891369),(1501,11363649245956488470569),(1503,11363577184513824161817),(1504,126035128849273411609174061),(1505,12953510057),(1508,105563585519641),(1509,2287643984012358393864),(1510,3394583752916427022356),(1512,139103590449316),(1513,12751593567),(1515,99135754595077822269685767),(1516,1135012121739755550),(1518,3394583760613008416788),(1519,27808430166941764950327304),(1521,3136275292689568866329),(1523,1396151622304055327),(1525,28409332016491339223692379561339399893000701337625),(1527,16980295782),(1528,11363649242107862032389),(1529,170427993727014),(1530,170429872791590),(1531,1134975283939319849),(1532,108211478896886720403791879),(1533,1261048030589878297),(1534,12953264273),(1535,89464237222577361335427080),(1539,13208337187768711503919),(1541,89464237222577360865640473),(1542,1126024165952250003),(1546,11437274089915827929119),(1550,972895731307806868),(1553,102762421323924269040902169),(1554,130857454641328),(1557,15237506058024617959494),(1558,6715317487940734992405),(1560,2040037),(1562,16711868617),(1563,1544752266052009992),(1564,12544348966810663755796),(1565,2150128559605231334346751075393563),(1566,1535745066797269000),(1567,9150553435095270719608),(1568,16980304031),(1569,423388948346871828),(1571,1581216),(1575,257515709381291294091886362632),(1576,896316943107244164),(1580,3800443658184346378260),(1583,1607802660835196936),(1586,1121524412534521910),(1589,47522051017481406482645614444041871364),(1590,3481957),(1591,972865490711134341),(1594,31133566520768538924982345),(1596,188022327517215),(1597,106115154460838),(1599,3468379745756368805908),(1600,16980590821),(1609,1116958681976872999),(1614,16778772591),(1619,13208364209916567396390),(1621,869295345141801113),(1623,1026940575633997924),(1626,106115624067217),(1627,27808430103891370167140360),(1629,106115624067225),(1632,12654934852911363571720),(1637,1130533264211607716),(1638,15237474527328594223145),(1639,9298185943824139460677),(1641,89464348038147043567673352),(1642,16711868629),(1643,2150190453584585897409895756611588),(1644,16980361406),(1650,16778797231),(1651,7969952794534355320979),(1652,1022438075987951764),(1655,968380035039117471),(1656,106115154444463),(1657,16980287693),(1658,31133566489232894025154598),(1660,106115690315806),(1663,9335169512215812751480),(1665,27808430076882417256439828),(1666,7046903955029422710792),(1668,981897982156210240),(1669,139102650900639),(1670,25390246441303524251942918),(1671,108202698242201286787850313),(1674,76170370389032406965518484),(1676,108202698242201285109932073),(1680,972895731106570441),(1681,1139547059462455416),(1682,120410953269398),(1683,544992731664162836),(1684,968391028141875336),(1686,170427993604115),(1687,1396146124410396679),(1688,4464580466589988864008),(1690,1261030437799796743),(1691,7969961814378463568008),(1692,9298285031266909650974),(1693,16980123839),(1697,107599010100150317097787460),(1698,1121517267924459668),(1700,2072749),(1701,139101174169624),(1702,139104999653550),(1706,16980361409),(1707,139104865411192),(1712,32038895664264827462058000),(1713,89464348029139843910148101),(1716,169876694179860),(1720,7969961829224622252167),(1721,13134568226422474448964),(1722,9150287705672744869909),(1723,12953510064),(1727,3800421132486674997273),(1728,257506036793989633953746812936),(1730,22079807592),(1732,13208337187768912715823),(1733,4464580457792821952520),(1735,4464580480333884162073),(1739,120960507150420),(1740,1116978477548675157),(1742,16913006713),(1743,32038895686787773401235486),(1744,127555160875089),(1747,999917329072046230),(1749,31433842382079912250122248),(1750,9335169515514481582200),(1751,11438098323418923851817),(1754,138550679445558),(1755,869287647956467848),(1756,119996218156275477900427289),(1758,906280311455140562511805857838),(1759,2941239),(1762,11437445232199360462895),(1763,1396172513025081351),(1764,421967749342159459622661963987299036446724),(1765,215511728767022),(1766,120411020517574),(1767,12544240884268098854917),(1768,131405062922374),(1769,16711868569),(1771,12953510048),(1773,1044961021591658672),(1774,15975150612950527803412),(1777,16980345005),(1781,65289927305007556807803014),(1782,2072805),(1787,3468402264857574285341),(1791,972895731307823254),(1793,2072769),(1797,56826646987983072070380302455825514500),(1799,2040009),(1800,122058073063596),(1801,12953567407),(1802,70126147164364328548991125),(1805,7969961830873688367239),(1806,12544240884268099248148),(1807,1134975279509610535),(1810,1387141674270367764),(1811,2213848007115335213076),(1813,990910679573217413),(1815,871584746370926597404671680544),(1816,138555109081153),(1817,1121513969188143256),(1818,1261037034802487321),(1820,16711753881),(1824,14899724463),(1825,1004424227301474462),(1827,8117540287063193264261),(1828,127557242003632),(1830,118211795476633),(1831,107598198429891477224464425),(1832,977398225181523992),(1834,106114214764697),(1838,9150337241971252297848),(1840,13893091487),(1841,139104999874717),(1843,2072669),(1845,972895731106570390),(1848,807160482324201356930176049158),(1849,972894631594926228),(1850,16711852185),(1851,8560158537849188327559),(1854,206716306792489),(1856,1130525566757953671),(1859,972895731106242695),(1860,2039977),(1865,206716307021865),(1867,1121515609998917656),(1869,999919528296767623),(1871,129757943029936),(1875,1261054628464951321),(1880,16980123824),(1881,9150292209824074612856),(1883,136904567349401),(1889,981897982155882520),(1890,139104864895076),(1892,1860038328989499447),(1898,12027736547755672788998),(1900,1116998821131255824),(1902,1135017066924834897),(1909,178283314408939000453610389508),(1910,262470492037476332790507159556),(1911,9335047910074916995096),(1915,981897982156275784),(1918,139103590424753),(1919,11363649242107862130708),(1923,968389931113570457),(1926,14610298740171107565634),(1929,990909029500002437),(1930,13134550210374361653293),(1931,2150190453584401461496005454520324),(1932,36573843380487762640928788),(1935,544992733677674549),(1938,968378385771577497),(1939,16980582583),(1941,968374537145335961),(1945,113263121064103),(1949,1012738319093439253098075930628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141609d81451409 0x129e336841f094d 0x75c288ca3b0162 0x75e1ba822d04aa) (w 0x24420ccc1991581 0x66451d82510eee 0x17e42bd862710ca 0x8b4290843703ce)) (q (w 0x380c01485d306ea 0x311c0bb8bfd11fa 0x6666e98349144a 0x24c412182510a21) (w 0x174c1ba822d0332 0x2ff4014817711fa 0xd245128e03188e 0x8442638b231ba6))) (q (q (w 0x174c554802882ef 0x87403841998b8e 0x219456285de80e3 0x374c1378a04843b) (w 0x18242c0815a84ab 0x75c498817f142e 0x9540e184670066 0xd24512819906ea)) (q (w 0xce6e98bfd11fa 0xcc09181131409 0x1b1c47240339ba6 0x7ec24e87f907f6) (w 0x904582818f0dd2 0x140058a1709d6 0x189a0adc14505d6 0x161c2fc8533043a)))) (q (q (q (w 0x297c1fe41d78b12 0x290c1058a3b04a2 0x68c116836b02b6 0x2c24b814505d6) (w 0x28940cc81770066 0x5d407582130692 0x131c1088dd3188e 0x107c2768a3a843b)) (q (w 0x2c40348af10832 0x11b402988c31b6e 0x51429081d7089a 0x1bc40ad41d781d6) (w 0x87430a81d709d6 0x23f40f384ad02ea 0xbac0d1800517fa 0xcc0058497028a))) (q (q (w 0xd24512819902ee 0x8446e98c470426 0x12542c3415b898e 0x5140ad817f008e) (w 0x84426381770066 0xdd410984828067 0x90c19a828682b7 0x1004143417586ea)) (q (w 0xdd40ad825106de 0xf3465d415b82ea 0xffa0adc15b0386 0x5d652f82bf05fa) (w 0x214c08387a918d5 0xb041dd8c791886 0x291c4a8817507fe 0x1d8c52141778c02))))) (q (q (q (q (w 0x166c20541998d6a 0x2d242848e430a62 0x28940cc87330da6 0x176c51d80b102ee) (w 0x94416e82430776 0x23f40ba83ff1286 0x2ff44a880290432 0x258c4e68e03188e)) (q (w 0x15bc0ae829502b6 0xcec1ba82e70066 0xdbc1a5834d0de2 0x2d2428485308053) (w 0x129a0adc7330da6 0x13c465788ab02de 0x1cc435c86c50b8a 0xb6c05881a102b6))) (q (q (w 0xffc46785f305ba 0x2ff4224879d16a6 0x5d47448c311c06 0x5c433e86c70b3a) (w 0xd3c01486fb0dfa 0x15bc1b786f1069a 0xdd411682e70066 0x9451d4029898e)) (q (w 0x5de036896282b7 0x18ec41f8a7318f2 0x11d4056802901d6 0x154c57a41998066) (w 0x2b409380330347 0x6620e1c4750052 0xcc0e1803709c6 0xa409381a2806f)))) (q (q (q (w 0x127c37e41278066 0x49e01481270333 0x2cca0d1c1990051 0x7b44bb80770496) (w 0x285c43680010cb6 0xa408981230066 0xde0d18127006e 0x2c451d83350549)) (q (w 0x68c33386630cbe 0x40bb4113806e 0x29cc52886010226 0xa4075863b107e) (w 0x68c01981270a6a 0x22940194001806e 0xde03b80b08067 0x49c00080331485))) (q (q (w 0x2572000c0290332 0x2c419a879d18f2 0x29cc6188a35108e 0x42429a8c39107e) (w 0x19fc05840298002 0x28d413289c68067 0x39540588c311bae 0x4014893d0432)) (q (w 0x2c2014c0ad147e 0x4744833d137a 0x24ea03bc0ad0052 0x30c426b89c5121e) (w 0x44c0848c588227 0xa400085d300ee 0x8d42534029815a 0x44e6e9818c80ef)))))) (q (q (q (q (q (w 0x44a014c6f50052 0xa637a80290062 0x33d2091c6f506e6 0x44a093c267067a) (w 0x49c05841138dea 0x270450f80010246 0xa408980ad1152 0xa673a802911c6)) (q (w 0x273439e8cf3139d 0x3a1c735800d13ee 0xe7c0a2802905d6 0x36dc05840ad9a52) (w 0x28f4112822d046a 0x2c0a089c0010e7a 0xf4415b83570e5e 0x28ec59f80b1066a))) (q (q (w 0x290c1bb80010c5e 0x2eca091c029142e 0x7540584127866a 0x23b42b28891024e) (w 0xedc17581fb0246 0x5fc0758d290002 0x2b452184c11286 0x143c22681450052)) (q (w 0x6bc006412380a6 0x293c2d285650fba 0x37fc014850f0246 0x48e0a28585028a) (w 0x7e32d8e77003d 0x44a093c1450b09 0x3447684e71522 0x2b400f82eb0c1a)))) (q (q (q (w 0x48c0a2817f01d6 0x2b674381270aca 0x3b7437b85f70c4d 0x3400f85e90e7a) (w 0x171c2db860d1d0e 0x79c03885f9015a 0x7e09181450302 0x1c62f485e30019)) (q (w 0x7e0a2801f0b09 0x37fa056cb510161 0x34a40a2801f160a 0x10442098b0e803f) (w 0x48e5a380b08227 0x22fa093c1550719 0x186c4588551011a 0x19ac37b897f083e))) (q (q (w 0x186c058408d8162 0x5de19782e082ab 0x3aca0ccca5f0805 0x52601482190292) (w 0x249206ec5f901b9 0x2ba0d1c20303f2 0x3a2461880b10022 0x6bc3a18962835f)) (q (w 0x17b42f741af92ca 0x75633a8aca8387 0x44e04485950225 0x225c2ca808d10d9) (w 0x73a046c8610022 0x225c046839f0a7e 0x12dc26184bd0022 0x892046c0b110c2))))) (q (q (q (q (w 0x16441cf856901d6 0x225c11a808d10e2 0x19ac20884150022 0x2362046c0b110c2) (w 0x30d4502808d0002 0x75e35680ae839f 0x14da0fcc011112d 0x380c44742118bda)) (q (w 0x87605780b08427 0x374c120c7431409 0x223c0fc821310e6 0x92e008888e83f3) (w 0x15a42b285ed0261 0x163c338867f043a 0x7e445382411722 0x10441098873082a))) (q (q (w 0x4c61258897111e 0x4c441b8113039d 0x5e425e84b70986 0x44e20b8411111e) (w 0x349a0e7c6810161 0x342c4a981f983ea 0x1974081874310e6 0x229c208817910c2)) (q (w 0x281420b88a30226 0x130c41b8ef7186a 0x21c444784bd096e 0x55443041138262) (w 0x161c0ab8ded1786 0x104c3a188731a16 0x223c2618837082a 0x21c408184bd096e)))) (q (q (q (w 0x11d4098815d0b52 0x378a0aac6f50226 0x23472a80c70be2 0x3b0c3a188731bda) (w 0x223c261813102aa 0x1292046c4bd096e 0x3a9c5e687890b8e 0x31e104841f0206)) (q (w 0xb320aac1d50ffd 0x21846e988a7123e 0x44c04688c302aa 0x20dc4388411082e) (w 0x12dc44784c30262 0xc4057408d897a 0x2c46e988a710e2 0x130c09888371d12))) (q (q (w 0x223c04684bd096e 0x12602481dc8227 0x352a0aac0110555 0x43e741d58002) (w 0x84e2ca83be83bb 0xc2066c20d0199 0x14b4147420d8ace 0x9061ec8e12843b)) (q (w 0x249a125c66d05c5 0x199c38142518876 0x996136845e84ab 0x89a137c6870945) (w 0x1974401410b8216 0x41608281c4844f 0x107c018865f0265 0xa1e19380b08267))))))) (q (q (q (q (q (q (w 0x2c2147c3290161 0x91405842a58656 0x90e12180b0848b 0x2c2171c3330161) (w 0xc7c05842fd8cea 0x21604280b0863f 0x2c2044c0890161 0x1cc058407f80fe)) (q (w 0x1ee03d80b080e7 0x2c2124c2490161 0x9d4058427384e6 0x91e12380b084eb) (w 0x2c2041c0830161 0xa74058427784ee 0xa6e14d80b0853b 0x2c2151c2a30161))) (q (q (w 0x9fc13c40b1853e 0x9ee13f827a84f3 0x96a12bc27f04ad 0x9fc047425b84fe) (w 0x353467288d8811f 0x23420b870d0eee 0x44c502888f082a 0x9fe407889c8227)) (q (w 0x33c40ab81db01c1 0x16a415f85871102 0x104c0008efd0ea2 0x12f42618837082a) (w 0x5e443384b70262 0x104435086410ce2 0x386046888f082e 0x99c5f38c4112a5)))) (q (q (q (w 0x12dc25e84c3106e 0x21cc37b88b90fea 0x4c445182fd01c2 0x190432d8671140a) (w 0x223c20b84110d42 0x23420b827f0226 0x1cf4046c88f082a 0x44e414830681c3)) (q (w 0x95a098c74110e5 0x55e320864505ba 0x28120bcc4450545 0x23439e827f9862) (w 0x2240e7849a853f 0xbbe1ea82ee860f 0xc1a193c44516a5 0xd2c3f543078b36))) (q (q (w 0x22e04585ae8653 0x21cc195c7410119 0xcce0708a050052 0x234098c1710261) (w 0xcd437b8a04866b 0x22ea19acb1b1162 0x5c450286f700de 0xcd41b483af10e6)) (q (w 0x2343308235123e 0x1be19988a70206 0x218219ac67102ad 0x1be451806f053e) (w 0x107c12680a71365 0x29e5308ac50206 0x15c1268da1090d 0x8b442283dd18da))))) (q (q (q (q (w 0x29c1058e1d103e 0x11140b8865f083e 0x2343a085d310e6 0xcc19988a70206) (w 0x1bc14f88611146 0x21c2019c0e1140a 0x2812019c03319aa 0x191a019c03301c2)) (q (w 0xcbc0ab82570d96 0x17d40f0406f888a 0xba425b89f5077a 0xa0c1fa825f071a) (w 0x254c430889d19f2 0x35fc19a806b08ae 0x28140b888a3059a 0x105c208887301c2))) (q (q (w 0xccc453808d0e2e 0x2343a08033112e 0x218448f81308067 0x38450282cd066a) (w 0x1044046803310e2 0xce19988a7082e 0x25bc43086710dfd 0xccc23a85a3059a)) (q (w 0x174c2a7856f1146 0x29e0468131011a 0xb3422b8b6110d9 0x29e05388711146) (w 0x11943eb81db02b1 0x15bc19588731bae 0xccc053889d0066 0xb3450240a7940a)))) (q (q (q (w 0xccc05788a681c3 0x9fc07080a70066 0x3861ed8a54814f 0x236046873d014d) (w 0x259c4f783610701 0x79c6eb413184ce 0x22d433c415982d2 0xf720f0ca3d0dee)) (q (w 0xe411a8445039e 0x8b40e08025147a 0x1d5440a8d9d0856 0x15c00a87a7170e) (w 0x7d430082811a4e 0x298451e8031140e 0x1bdc4578a731162 0x70450c80251632))) (q (q (w 0x9450c427f8ade 0x91c058429f947a 0xb8c20342e9854a 0x9dc04642e38436) (w 0x3c451687528657 0xd7c3718ad48667 0x4e00b80190026 0x5e523817113bd)) (q (w 0xcf45f88b1d1b9d 0x1b8c36f885a8033 0xcd611a8b070aae 0xd2648d802913b9) (w 0xafa1abc2a507b9 0xa3218fc2a5063e 0x207c3dd805f05ae 0x285c591810e851b)))))) (q (q (q (q (q (w 0x43e25f84b50ade 0x4f6002859b0279 0x150421f812b0ad5 0x1a8c21e864885af) (w 0x17e435a837a86bf 0x29cc22a85791856 0xb6c015825686c3 0xdd2015c64709e2)) (q (w 0x50c04642db825a 0x339a0a1c2bb0302 0x132c04642bb8272 0x44404641438286) (w 0x8644288c6f022e 0xdc00f4117828e 0x49e13b812686d3 0x77a1b5c1150119))) (q (q (w 0x77e3358b8d1ac6 0xdce077834106c9 0x64a1bdcb431c8d 0x21e41bd8dcd0bca) (w 0xe241f2827a8327 0x27c0d3437b881e 0x3a60cd80e88713 0x97c3758c9d0cf1)) (q (w 0x66e1ea89f70fee 0x1c4c3fb816d1a29 0xe1a0b6c6e90dd6 0x14b4067439f84f6) (w 0x88e111828f013a 0x3722147cdeb1bfd 0x110c60e43bd8a72 0x144f9801e877f)))) (q (q (q (w 0x15041b443cd8a82 0xd4418f4369800a 0x2d7218fcf2b0546 0x393a1e8c4330ce6) (w 0x29a1ecc2350046 0x10e21fdcc511c36 0xa3a1fec12f0fde 0x10c1eb428f8a82)) (q (w 0xd4c0a6837a87af 0xe2c53882a2829b 0x9cc15f437b871a 0x24cc1ef8351071a) (w 0x15dc27e85748803 0x103e222879c8817 0x18e209cc13911c1 0x1c82208c69b0472))) (q (q (w 0x2984463863906ba 0x160a1aec6df0db6 0x192436b84890922 0x182449882470d4a) (w 0x1a9449844138a8e 0x105e2838858882b 0x79c2bf8d350e95 0xc6c35b84031132)) (q (w 0x13fc17983450776 0x1ca41bf83810d6a 0x22e43c887f514f6 0x28ba179c2670dee) (w 0x4ec69243098612 0xd161aa846f0b52 0x2f24201c0fd1a4d 0x165409d85848857))))) (q (q (q (q (w 0x275c1a2842b121a 0x152437a86090bc6 0x34221a2c3ef125e 0x276c32e8345128e) (w 0x2344ee883d1bda 0x175478c43459552 0x10ae11a866b0212 0x10de175848d1a49)) (q (w 0x3c21cc6091aa9 0x20f40468345128e 0x7d40818d26868b 0x18244a380088877) (w 0x914058443f907a 0x19a422280831262 0x3c7c32d896b03da 0x10fc66c83bb05fe))) (q (q (w 0x4428983451bda 0x10e400441ed8e86 0x20f40f689b9128e 0x1d0c0088513068a) (w 0x51c2378d2483db 0x10fe3048547059e 0x243421d861d13ad 0x134c334894f087e)) (q (w 0x20f4386860907ea 0x91415282e08877 0x10ac35387690142 0x33cc4eb8aeb125e) (w 0x148406788e88887 0x27545c58ad70a32 0xa9405f83dd039e 0x100415a80a1048a)))) (q (q (q (w 0x2432050c14700fe 0x110c2fc80a10eba 0x4242ea842b03de 0x1dcc4eb892f038e) (w 0x33cc1bb89db0cd2 0x20f421d800915d6 0xd146f681ed05de 0x1d0c39e80110a26)) (q (w 0x14ac49882a88143 0x35244a380090c12 0x20f431780a11882 0x4428983451bda) (w 0x10e400640a18e86 0x144c050883d128e 0xe744d240bf8022 0x13ec2958cd90ed2))) (q (q (w 0x1aa43538285001a 0x301c17b41ed907a 0xbb40c58d8904d6 0x28b41d3874d0f8e) (w 0x1fd4562868b1672 0x22e445888af0472 0xcf437b82250216 0x2aa2085c1090c56)) (q (w 0x7b2038c83d00e2 0x1c45548adb07de 0x37b4050862f017e 0x1d0c0088513107a) (w 0x2861218a5e80e3 0x2fe22283ff0f4a 0x62e522866505e5 0x21c2d689cf017e)))))))) (q (q (q (q (q (q (q (w 0x1e455940bf940e 0x2c244e741ed84f2 0x28bc45c87f505de 0x2c6c5794279948a) (w 0xf0c1e282b30f12 0x7d46818e271d4e 0xcf45a989231066 0x9e41778445139e)) (q (w 0x27d44b281a91496 0x171c2f980bf0353 0xbbc4e740bf8a9e 0x248c4198d2684f3) (w 0x6a43118b530567 0x6a639e8d9d0e86 0x1fd451e8ccf0039 0x22c417e81cf04d6))) (q (q (w 0x1bdc39480f31172 0x16b40fa89cf1a4e 0x1ad452281a9010e 0x281c36b86d30cb6) (w 0x27d44b280351496 0x21a00ec73d1b3a 0x259457281a903e2 0x1cf450c8d9d13ea)) (q (w 0x14a429688ff01e7 0x16a2176c73d003a 0x1494542858b028a 0x34283860d0c6e) (w 0x2179c8c50da6 0x367457285a90352 0x1ae400686091d36 0x70417686f505e6)))) (q (q (q (w 0x6a639e80710a9e 0x2a0c18781d70545 0x124449180db009e 0x165429784370926) (w 0x134c1dd89cf0352 0x1c4c39b89311d36 0x7400686c50c12 0xbb417986b9148a)) (q (w 0x7040188d9d0dea 0x7639e80710a9e 0x24c402186a50895 0x2c1400686091a4a) (w 0x1b0435f800b000a 0x12640eb807a8353 0x1b040d484e70d46 0x1458280310d7e))) (q (q (w 0x6a6005854f0382 0x1a8c61281d7039d 0xc40d488c5001a 0x9e40d4c54f0382) (w 0xbb639e8d9d148a 0x36741768b531245 0x13a447f42ed8e7a 0xbb439e8d9d01e6)) (q (w 0x51409a836c81e7 0x162c16e82df065a 0x2a1449886eb0e2a 0x1ae4306846d0e66) (w 0x3cc002800b097e 0x2fc2a781c1003a 0x1d0c39e80711b3a 0x34c413389ce803b))))) (q (q (q (q (w 0x2914332806905de 0xbbc0a281ec817f 0x34c470f89ce81e7 0x248c15980650b5a) (w 0x7dc05f8a1901e6 0x1ae447f80bd0cca 0xc8c18d8339148a 0x259400e830b088a)) (q (w 0x36742a781c113ea 0x49a00ec0710e7a 0x76420140bd87aa 0x8fa05fc945010e) (w 0x157451683b30842 0x8944588ac50d16 0x2fc084810b0dee 0x292c5038a4515ca))) (q (q (w 0x28644a2816f006a 0x70405e89cf088a 0x2bc04340bf8a9e 0x3ce0188a3d0856) (w 0x29633780fd0149 0x28b44e7880717e9 0x2b1411982ef170a 0x2e9c1d983a70fea)) (q (w 0x39f418488b91162 0x291405281dd0212 0x292c5038a19017e 0x2fe4a2854f02de) (w 0x205c32a84a108c1 0x1d2c36f8cd7085a 0x8cc5c2855d145a 0x22bc5d38ac51672)))) (q (q (q (w 0x28bc1d983a71162 0x4d633281090612 0x4d404380fd0165 0x3cc3188a450cca) (w 0xc401a8a4b140e 0x2c640f040b388ea 0x1b44234825f0d6a 0x21c0d483dd0546)) (q (w 0x291405e89cf00f6 0x7040e784451c92 0x13c69240fd8a9e 0x8b425880b1001a) (w 0x281c0858225147a 0x1458280351496 0x1ec005854f0382 0x42e08481cf1c92))) (q (q (w 0x3494498804f05d1 0x2c64258800d0c12 0x273c52280fd0216 0x73c03d80bd1c92) (w 0x2fc58280b3088a 0x70400e816f128a 0x1c46ce873d0a9e 0x2fca00ec0050016)) (q (w 0x1fd415180b384be 0x73c03d86f71172 0x2fe51e865d088a 0x1ec0e7827702f1) (w 0x3f405f89ce81fb 0x16340278dfe817f 0x2fc01c82a3160a 0x940e7807b148a)))))) (q (q (q (q (q (w 0x2fe22280050016 0x11415f824307b9 0x15c0b440fd84ea 0x22e43c880fd0546) (w 0x150431786f70eee 0x11414e40fd810e 0x79c07e846907ba 0x11145138039188e)) (q (w 0x2ce05989ce81fb 0x23fc6d381f110a9 0x11c03980431246 0x1fd405982a3006e) (w 0x198c05e86f71172 0x11e1d886f68087 0xf5413b84cb0545 0x137c22a8047139e))) (q (q (w 0x10e3318a270086 0x7c4547837d11fd 0x3ec4a28b9b12ca 0x1bdc45c87f5044a) (w 0x10c07e40478cc6 0x2fc50c8663088a 0x1cf43a18d9d144e 0x69402681e48087)) (q (w 0x122c0a887151b4e 0x34e442a83db13ea 0x672026c00b12ca 0x11c07783c30472) (w 0x2ce5258a07151e 0x89c2e38d0f0c4d 0x106423e84790ad6 0x3e43d9889f047a)))) (q (q (q (w 0x2cc623821b128a 0x1fd45308b3910d6 0x22e445888af116e 0xa04075801511fe) (w 0x7d469381f10dee 0x198c2228a27140e 0x16441b440158c56 0x2f44e780151246)) (q (w 0x5651380350a82 0x137c22a860101ad 0x2fc50c8663002a 0x23fa00aca3d144e) (w 0x79c10a80fb10ae 0xe42028923128a 0x1341ed879d13ea 0x10c17e801512ca))) (q (q (w 0x2fc50c84450cc6 0x1cf43a18d9d144e 0x4c200ac73d148a 0x22e445787f51672) (w 0x2ce40cd40399d26 0x273c0a78a2f115e 0x145c4cc40438072 0x1f643858625004e)) (q (w 0x32ec148402788aa 0x13243c88825004e 0x39f400688b9116e 0x199439e85ad07ea) (w 0x952013c3db0452 0x22bc05ec89b0bf2 0x115401389cf0dee 0x10c51e80251432))))) (q (q (q (q (w 0x1d0c4b2804d09be 0x1cf45138a071b3a 0x35a013c0150cca 0x137c22a86010cca) (w 0x19940fa8d8e8087 0x1bc369404d9432 0x18a435a81210642 0x195c3518e730aca)) (q (w 0x34476844d1a32 0x39ac2c38b39139e 0x51445783cd06aa 0x7744918e7d0b22) (w 0x28640218541009a 0x289c0028a3d004a 0x273a026ca450cca 0x248c2c883cd0d5a))) (q (q (w 0x225441c406f83ba 0x145c1b9875503be 0x1e443e0876109aa 0x28bc11a88b91176) (w 0x1bc05781f512f6 0x289c01a8a070ade 0x2c4c0cd40358c62 0xe414889cf0fa2)) (q (w 0xd426f804304fe 0x29143328027009a 0x2c002801d002a 0x1c46ce873d0e86) (w 0x18046668278802b 0x27da00eca2f115e 0x9e09f8cab04f6 0xd645784550179)))) (q (q (q (w 0x273c01a8039053d 0x28bc00e8965004e 0x289c1488a450cca 0x22e43c88158803b) (w 0x115c4e78e7d00d6 0x1d0c26f801d148a 0x1cf40388d9d002a 0x12a419f8efe804f)) (q (w 0xdcc0ef8d0d1b12 0x8d44bd84c91176 0x8a41fa83a10366 0xe44f08965139e) (w 0x1d843e08a0704fe 0x1bdc4578b391172 0x28640128a3d0cd6 0x740138a45144e))) (q (q (w 0x546ce874309be 0xd1a00ec73d00e2 0x145c78a8eff1b12 0x7d42808d0d03be) (w 0x2ce44b289fb06e6 0x1e443e0876114c2 0x22c445784d507c6 0x25ec45d89cf1172)) (q (w 0x2bc11a81d7145e 0x15bc5138a4b140e 0x28f4315866b1432 0x273c0a3819a804f) (w 0x28bc45784ef1672 0x291401381dd1246 0x289c50c8025147a 0x22e44c089ce804f))))))) (q (q (q (q (q (q (w 0x7744918e7d13e2 0x38201aca4508ea 0x186201cc96510aa 0x194c69c4043838e) (w 0x8b435685550086 0x22e43c887c1153e 0x13601a8a4508ea 0x25941bf8a7f0085)) (q (w 0x29140268a2e8087 0x18242be8d14809b 0x71c0a9803880df 0x28bc45c87910c32) (w 0x291401a804d139e 0x74513802708ea 0x540388d9d0e7a 0x1bac672827a803b))) (q (q (w 0xf5479281470fee 0x9c23b89ce804f 0x153c0e081dd1246 0xe6503818a806b) (w 0x6cc35286091261 0x14bc2588e490dae 0x1e4407188ff0672 0x19cc5228a2f1172)) (q (w 0x25940fa82b2809b 0x134079894513ea 0x153c0e083a10206 0x27d44b2404d82ba) (w 0x362c05281f5128a 0x28641d0806b0206 0xe44e78bf7009a 0x367439e801d006a)))) (q (q (q (w 0x1b5200ec01500e2 0x28f201ac6b90c6e 0x286434b86a30626 0x297c121829c8073) (w 0x111417783ff04fa 0x36c0338391009b 0xe436b852d11fe 0xd40d98c250d76)) (q (w 0x286457285a906aa 0x153c52281c1088a 0x259201ac6f502ba 0x2e7c58c828503f2) (w 0x2a0a01cc4450962 0x34e44e783bb03ea 0x182438984d30e6e 0x6ca052c54f0382))) (q (q (w 0x70408180a50072 0xe62228e490a9e 0x1aec4628c250365 0xd47248039009a) (w 0xd62a781c1088a 0x23fc10d84031289 0x311c0f38d850c7a 0xbf40e78ccf1432)) (q (w 0x349a01ac0350cb6 0x22e43fa81f50166 0xe6023823b0dee 0x25944fa875d1289) (w 0x1cf450c8d9d0072 0x73c51e8a4504f2 0x111439e865b05fa 0x9457240399b3a))))) (q (q (q (q (w 0xbfc15140479632 0x7d43c7816900ae 0xf6c54789650fe6 0x273c22283ff0776) (w 0x5400e803905de 0xe639e80711b3a 0x15541ff80a106e9 0x1cf401a8a270072)) (q (w 0x367400e8445002a 0x11c78f403580e2 0xf541dd873d139e 0xd40ee83ff1b3a) (w 0x1cf46ce801d088a 0x1114255403980e2 0x6cc21f827c808f 0x2247248b9f0546))) (q (q (w 0x892026c445039e 0xbfc4e7829b045a 0x251408483ff07aa 0x2d4c120804d15ca) (w 0x387451e40a1888a 0x22c414e8ac505fa 0x9f411286f7045a 0x1fc0468139139e)) (q (w 0x25140848ae50142 0x2d4c120804d1432 0x7040b78047088a 0x248c5a98039144e) (w 0x74222803503ba 0x1cf40388d9d002a 0x760168104802b 0x1b5a016cde30ed1)))) (q (q (q (w 0xd617e86a5054a 0x62400d87570129 0x248a00dc1b1036a 0x332a01cca270bc2) (w 0x11e35882530882 0x1365228457139d 0x232038c2050321 0x26007800d0012)) (q (w 0x25440028351073d 0xaec2028143088a 0x14ec05d8e0a801b 0xca007ca510dc6) (w 0xf72019c03700fe 0xcaa03fc2d905ba 0x160a050c37b048a 0x1ce43748e811ba2))) (q (q (w 0x2b1c54d40a58e6e 0x12e4389854708de 0x2841ee40b3897e 0x8645ac40a18802) (w 0x2cf457580088177 0xbac00440bd907a 0x2fe2ca82130282 0x1cac30486a90ed1)) (q (w 0x2bac41e8eef0012 0xb206bc90b1246 0x2bac00486090bce 0x90c1ab402d907a) (w 0x386304800881b7 0x392425884130011 0x282079c1cf088a 0x2860448139028e)))))) (q (q (q (q (q (w 0x251c07ec8c50011 0x2c94073410b907a 0x47a073c2b507ca 0xc0c13d411f8bfa) (w 0x1bc4028873b071e 0x1e140fa890c8263 0xf0c1e287c6826b 0x4c42c4413f86f2)) (q (w 0x367a098c147059e 0x5061c0837f0686 0x242a0a1c3d50bb1 0x3820a7c9b90002) (w 0x38666c883d128e 0x1eba0a8cbd9139d 0x448c4159867a 0x60c007417993b6))) (q (q (w 0x3c1c6b8400f80d6 0x22013c3d5004e 0x13c2c5418b8bc6 0x2c0d2419b9e66) (w 0x1034238846f03ca 0x696095893e833b 0xadc27c89f50339 0x29426987131262)) (q (w 0x6761ea87390d72 0x1bac02980e704f5 0x54c27c85b5157a 0x6a647684ae81cf) (w 0x39ca09ac2090269 0x2245af41b38242 0x7bc4a741c7839e 0x376a0d1c1a3125e)))) (q (q (q (w 0xf4c09341d785fa 0x236c48f88f4824f 0x1af4327800883b3 0x77e36b86d10dce) (w 0x230a0f0ce671c61 0x34840c9882f15da 0x7962a0858d120a 0x7820f6c4511059)) (q (w 0x184407341f1859a 0x8d4011897281cf 0x1ba40cd89708047 0x54c730873714aa) (w 0x2f4527419b87ce 0x2aa452240bd8e82 0x365a0fcc7410b8e 0x1d040f085c719aa))) (q (q (w 0x66e308819a8427 0x1f243cf819519a5 0x28e4310848508a2 0x2c6c3de8823074a) (w 0x1ac0b587890f1a 0x82437c85930cce 0x20cc51e89230ce2 0x17247338a071496)) (q (w 0x1b8c53a41958ba2 0x8963308235159a 0x18c473380390561 0x3adc0cac54f032a) (w 0x11fc51181ec844f 0x2984412828d0c42 0x28644b9822510fa 0x292c0ae8295199e))))) (q (q (q (q (w 0x174451e8661046a 0x399c1138e390b92 0x7840fc8213032a 0x5320cac1f10e82) (w 0x247c51d414d8016 0x7b626689d683c3 0x77e39186a103bd 0x7c652285d3143d)) (q (w 0xc120fccb311229 0x1ac62f4213876a 0x2754166822592e6 0x23b400489db0862) (w 0x1824306841901d6 0x252c3468d45026a 0x4d62e389dd03da 0x27d446985d30085))) (q (q (w 0x10d4149833d04ce 0x7c40b7817108ea 0x114422c82b88087 0x10e66a804282df) (w 0xeec0f38a8311a5 0xbbc1ff84070526 0x4d40218cd5088a 0x10c66a81f88087)) (q (w 0xe5a021c1951cce 0x4d650b806b0cda 0x1c8c17e870f03bd 0x24c20efc2f9088a) (w 0x250c6f18aeb03f6 0x86c2a641ed8baa 0x142c04c853083e3 0xd436882e106be)))) (q (q (q (w 0xbf422286a5048e 0x8f638e82a0844f 0x1bbc15f81b70331 0x6a44e986bb0e5a) (w 0x182430686a3184a 0x89c4988a5f03f6 0x6de22281e505fa 0x27c17780b30659)) (q (w 0x1c4fa8931056e 0xb5c0fd4007800a 0x250c0f2812b000e 0x293c2e98a250bb6) (w 0x6544f185c71cce 0xf143cf40078086 0x17341f48a810752 0x124692409f8966))) (q (q (w 0x32c41a88ef1186 0x19c100821b043a 0x146c22882fb00ae 0xcf459b809f09e6) (w 0x291c16082ef139a 0x290c50b84451406 0x1264fa896303ea 0x27c2e683b507d1)) (q (w 0x87410040678966 0x146c17d409f80ae 0xcf459b806708a2 0x30fc20040b383ea) (w 0x7ec04f80b3139a 0x291c00380491262 0x24842e585d71406 0x28ec32f89f512c6))))))))) (q (q (q (q (q (q (q (q (w 0x250c0f28a17036e 0x293c2e98a250bb6 0x278c52185c71cce 0x290a003c043032a) (w 0x280c52389cd0166 0x2952024c92100d6 0x134c6d386eb00a2 0x69402483d5187e)) (q (w 0x27d44b181e5142e 0xb5c12d81768093 0x1ae446180a30d56 0xf5426987390e26) (w 0x12451d86b3139a 0x285c4908a471262 0x1264fa896303ca 0x18a41b186b50729))) (q (q (w 0x332c58d8b390e6a 0x1e243c383d50c8e 0x8b411782330e3a 0x2cc11e816b139a) (w 0x1a8c0d48a4301d6 0x175c5018a47087a 0x79450b806b0b96 0x7d42e385d3144a)) (q (w 0x6544f189f512c6 0x9c2028c5db1286 0x1e3401e816f0f7a 0x1ac5fd87bf05f6) (w 0x8f407780ff046a 0x14451d82350d66 0x172c2eb8a03148e 0x28940f28a1700d6)))) (q (q (q (w 0x258c0fa85c70ba6 0x250c0ca89e313ea 0x10404740518bb6 0x7c410e809b01a2) (w 0x148447e821b0672 0x182430680510a32 0x172c2eb804903f6 0x79450b819513c6)) (q (w 0x176c4a18921000e 0x399c52785d3144a 0x290a020c0430b8e 0x79450b80410cce) (w 0x176c5128943000e 0x10c7338a4f0ba6 0x16cc47e40078b8e 0x38ac1b4836a8083))) (q (q (w 0x28942a08e511306 0xc9c6cc815d0ade 0x19344e640438b8e 0x290c1e6862b0cc2) (w 0x3ac08a80a70832 0x39444c18e2b0aca 0x171c2b78a250a82 0x6544f1800702ba)) (q (w 0x10c1658a3b03da 0x278c00385c7149e 0x4844c14043832a 0x176c51289430a82) (w 0x171c2b780430ba6 0x1c6e9800702ba 0x10e04183dc800f 0xbf43508e9f0b49))))) (q (q (q (q (w 0x2f72024c44503be 0xf0c1d98a7d077a 0xb543c38019078a 0x38d451d8a251502) (w 0x20f44b18c811a46 0x291c0038d0b0e1a 0x250c07d81ff1406 0xedc7134019867a)) (q (w 0x3ec0ff8019149e 0x67200cc33d1286 0x73c02140518c22 0x29c15f824500a2) (w 0x1bc41a9835104e6 0x49c1e98cef071a 0x2732021c44502a6 0x290c00c808385de))) (q (q (w 0x23e4fa80199242 0x7d454083bb19fd 0x111c04b8a688137 0x8446f183c7020a) (w 0x17b473189ff0092 0x2bac0758103144a 0x23c04d89628093 0x248400c804915d6)) (q (w 0x23413b838a8093 0xb844688245187e 0x6ec0de81b915ee 0xffc1e58de30d52) (w 0x111402489cd1bae 0x179400440498032 0xed43e340978bd6 0x734313409b8752)))) (q (q (q (w 0x285c10085210192 0x2204fc8fd03ea 0x79443c81930bd6 0x8419940a38b1a) (w 0x28c02b8a25196e 0xc5c04f81cf0162 0x1f4c116825f04da 0x1f2c3be836506fe)) (q (w 0x29f43bc886f106a 0xeec1e28b1b158a 0x1e243c3878d0f22 0x59454083a9076a) (w 0x280c523800707d2 0x7d419e844507da 0x26c5ba40219486 0x27c1e283170586))) (q (q (w 0x29f43bc886f151e 0x1e1c3c687911636 0x291c47e892b0f12 0x86c091409b942e) (w 0x7ec0728da6813f 0x2640658075034e 0x26c10d809f14be 0x2cdc4d3874d0faa)) (q (w 0x3bc51280a3142e 0x84075810301fe 0x11141f68a03000e 0x258c52181f5067a) (w 0x293c00c8921011e 0x348a00cc0830092 0x1d045278021907a 0x3a9a03ac9e30093)))))) (q (q (q (q (q (w 0x23e512868b0f12 0x250c1d680fb00ea 0x644f18209000e 0x2f44f140759242) (w 0x23a00cc01900ea 0x1d63a08a4f0042 0x2c6c5628ba51dfd 0x398c00e84468137)) (q (w 0x17b43f1872b095e 0x4a45e8401d95d6 0x155c51d84190dc6 0x84512891f17c6) (w 0x1e245628b1b000e 0x3ec0ff806b02d6 0x19542298746813f 0x199c78b888d04de))) (q (q (w 0x258c521869d0312 0x1c842a0805109b6 0x8d41198a25139a 0x6d436e86e10682) (w 0x2d943458e250362 0x27c52783b71532 0x2c6c4638b390f6a 0x5ac3c487870f36)) (q (w 0x291c0038a1700d6 0x14607d81ff1406 0x1e246dc88d50e89 0x28943218a3b0136) (w 0x280c00387170042 0x278c02880fb03fe 0x27e49080191286 0x28ec11a8d6916c9)))) (q (q (q (w 0x1052053c0fb004a 0x12c436b80b183f6 0x29c04740b38ce6 0x14404f8a4f076e) (w 0x7fc00c800713c6 0x146490894301f6 0x1c02883ad00e9 0x24844a180fb03fe)) (q (w 0x28ec0fa813480a3 0x17b43f1896301d6 0x6449089f5003a 0xffa00ec9e300a2) (w 0xaa03ac9cd1b5e 0x274c00486c50bd6 0x1b9c38986b911da 0x1d41ea84d30e72))) (q (q (w 0x64498832f0d4a 0x1484020402b80a2 0x17ac351843d0a32 0xac2fc81fb0c4e) (w 0x258c0fa8a17000e 0x29f4490805113ea 0xae3c8886f0f0e 0x19b4150871b1159)) (q (w 0x29840158a3b046a 0x1ac0b587891636 0x258c0fa8019142e 0x106490805113ea) (w 0x285c00c802b17f5 0x1444fa896303ea 0xf4242402b9242 0x35843e385210e9a))))) (q (q (q (q (w 0x92c5ff8c0b1782 0x2c6c3de88231282 0x8d403587890f1a 0xac51d8bfb0cda) (w 0x7d402080ff01de 0x7452789f512c6 0x645018a47000e 0x278c4908a1700a2)) (q (w 0x105c01d8582803b 0x1f8c6408dad0dd2 0x38ba015c6a11dfa 0xee05288350bf2) (w 0x21bc36789cd07aa 0x221465b87910842 0x293c4fa896303ea 0x40c48f8a3b0056))) (q (q (w 0x278c00e8a250b52 0x1ac0288a47000e 0x764908019142e 0x36b451287e303c1) (w 0x1d04527883d0042 0x644908a17003a 0x1e24558401d80a2 0x190c4b18a3b0136)) (q (w 0x40c4f1800713ea 0x14400e80a3144a 0x1922015c9210032 0x2efc11687190162) (w 0x155c2ae86e30832 0x40c0038b1b158a 0xce4059403d8ce6 0x1e2407188fd0a5e)))) (q (q (q (w 0x83a01ec103007a 0x7d401e8a3b046a 0xac52789f512c6 0x24844f180a3144a) (w 0x2f400e80510032 0x27d44a1401980a2 0xd541158504803b 0x5747288541051e)) (q (w 0x4941df402b8ade 0x106306810e807b 0xf9c54a86e90261 0x2c42028c5950c22) (w 0x1b7c6e3865508a2 0x15745c284210836 0x1fb444187e7165e 0x42419e868b098a))) (q (q (w 0x278c1b4802a80eb 0x842b7815d1ca2 0xf5c00f408f8032 0x39442a0803d0056) (w 0x64010856f02ba 0x28ec3a78b08803f 0x278c4a1808f003e 0x3ac200fc9cd1486)) (q (w 0xdc13e402b888a 0x75a01bc29d07ba 0x17e40fd886b02c2 0x91c1b389310fce) (w 0x1c17e8037045a 0x11144e6833d0032 0x116402c803e806f 0x6c3aa80ab04d6))))))) (q (q (q (q (q (q (w 0x6240c284b31876 0x208c34c81b11442 0x21142ad87a11672 0x8ec11c8849107e) (w 0x18ac70e841f0cbe 0xedc01b8a3b0416 0x7bc0158a4f0482 0x1c222879d12c6)) (q (w 0x290c00c8a03148e 0x250c08489e3139a 0xf66f68a4e806f 0x199c51d8075076e) (w 0x42401b82d304ce 0x1c521801f144a 0x273450b8943148e 0x39441e689f0803f))) (q (q (w 0x258a01bc15d0ade 0x641bb868f0086 0x258c1e98f0701ce 0x285c01b8a250d1e) (w 0x278c00f801906ee 0x2cbc70e8ec4803f 0x1c50b87710fce 0x7c0248a250212)) (q (w 0xde00f8e311286 0x51c69b82230801 0x10e024801e807f 0xf7427080850a61) (w 0xbf43f18035048e 0x146c4fc4035854a 0x62426d87db00b3 0x31b40d881b51ae6)))) (q (q (q (w 0x212442287a11046 0x28ec70e841f0cbe 0x20f431a8963006a 0xb0450b8a030e2e) (w 0xeb471881470802 0x289408482031486 0x7c01b89cd0086 0xd600380191286)) (q (w 0xd452183d91d89 0x42400f83ad142e 0x38c44a18043144a 0x2414235401f803e) (w 0x284120827d000a 0x111404482a301e6 0x6400f8595039e 0x220c409400593c6))) (q (q (w 0x1a4c69785010786 0x19841db86990d36 0x258c52780b90e9e 0x9472680211476) (w 0x11d44a180190a9e 0x2c2201ac33d003e 0x293c26c87df14fa 0x4241698a3b0c86)) (q (w 0x9c4e68035144a 0x16544a189e3000a 0x165218019003e 0x1f543a680910631) (w 0xfe4163877f0f8e 0xf040c3818504da 0xcf46e283ad17e6 0x14a422e8a04804f))))) (q (q (q (q (w 0x184456f80bf0296 0xd604481cf0b2a 0x20240d880270369 0x1f9c58d8a7d0ebe) (w 0x289408487710fbe 0x291c50180070092 0x9e4a18203075a 0xbac180803f1185)) (q (w 0x27340a3831f0082 0x22401a8963004e 0x7c2ca8475039e 0x141f68a430032) (w 0x52c3c183d0804f 0x258c3088a95017e 0x1f7c51d8a7d182a 0x2894084877105a6))) (q (q (w 0x16544a182670092 0x2bfa01ac019003e 0x223466b877d061a 0xb4434f8187030a) (w 0x1d7c3bd81b1036a 0x1f9c21487bd18da 0x198415780230fca 0x1c5c6f68a3b046a)) (q (w 0x13241d68a471406 0x1245128e310212 0x10417589631186 0xd44e6814700a2) (w 0x290c0028203004e 0x165423a8943000e 0xca002c019003e 0x7e0c0817d0222)))) (q (q (q (w 0x4ec28280330175 0x640028219003e 0x141938018803f 0x114408f402393c6) (w 0x1214313841b08b2 0x2b14411886b08f6 0x199c3f687f10fe6 0x2c240fb852100d2)) (q (w 0x23f419c8b52804f 0x1644013ca25004e 0x258c5238a03000e 0x8646eb89cd13ea) (w 0x24c2019c0050032 0x4ec28280358712 0x15040d98ae103f6 0x9c4fa82190242))) (q (q (w 0x258c6eb89cd0066 0x278c10c802313ea 0x645238a03000e 0x8e50b8a43000a) (w 0x8c013c0bd0009 0x7e00f89e28047 0xce00c81490009 0x254461283a315f1)) (q (w 0x28142a480e9091e 0x230c019890702f6 0x11d402082eb023a 0x278c00c82190b2a) (w 0xd2019c023000a 0x2dfc51d82510c12 0x14145848eb30102 0x2894019813b028a)))))) (q (q (q (q (q (w 0x45c4e680a313ea 0x144f1801f0432 0x6401185951486 0x2dec2ae4005804e) (w 0x7f43458ba08033 0x270200fc103075a 0xa2c1ee40239152 0xb340024027853a)) (q (w 0x28d448f8a1e8067 0x335400240358692 0x3c5c3de8c0a806f 0xe1421182c50f1a) (w 0x8941508d8102d6 0x271201fc06b046a 0x33540df4041923e 0x1260fa803e8087))) (q (q (w 0x5cc1e481031439 0x5c4035833d04ce 0x10602089c080a3 0x27ac50e804912ad) (w 0xbbc02040498cce 0x5c4618803500a2 0x76427487ac806b 0x246411a80770416)) (q (w 0xd448d89151862 0x5c40198007006e 0x30c40214035800a 0xce0028033006a) (w 0x2f3201ac7411489 0x28d450f8103083e 0x24da01bc2091422 0x10e4e081c3063a)))) (q (q (q (w 0x25544ad865f018d 0x2540da405183e6 0x2aa441e804280eb 0x14402089be8087) (w 0x335401b80431882 0x1c0198c31059a 0x12450f4037800a 0x1d7c03a40439416)) (q (w 0xabc6dc87e70ede 0x28445078661066a 0x194035878913ce 0xeb400f80130d16) (w 0x3140e980430bba 0xdc1bb819b005a 0xb3466a82090ade 0x1c00280331862))) (q (q (w 0x1fa43a080388027 0x33541668c310026 0x248a009c0050066 0xebc2b9401f8e82) (w 0x260459780d7173a 0x1eb443f887d0ec2 0x30c448c861b1c9e 0x2454489891b059a)) (q (w 0x1c019801319aa 0x374c0028c35000a 0x80414c4005800a 0x11c0ab400791fa) (w 0x2b245184013972e 0x85a019c005005b 0x230a01bc209075a 0x169c3ee822919e6))))) (q (q (q (q (w 0x248201cc9e3000a 0x2e6c4a140438396 0x28c422b84450086 0x1c82021ca17000a) (w 0x2b0c04985ff04de 0x197c0da867701ea 0x313c3cd88c714e6 0x1c29087890f0e)) (q (w 0x115450188fd0402 0x7fc2ed8a171462 0x13241ed8005196a 0x3ec11483f51186) (w 0x273400e83b71242 0x290c01c8a4f0086 0x72c00e400793c6 0x445278921139a))) (q (q (w 0x290a01cc0051462 0x248408185d318b2 0x28940028a310062 0x313a003ca17000e) (w 0x278a021c521040e 0xf4c1ff40398072 0xe601c89e3088a 0x1dec28a80df1699)) (q (w 0x31b43c7875f00ca 0x1f943f382a100c2 0xc5407d8b65076e 0x280c019823503fe) (w 0x7401c8a431242 0x1c4f180251476 0x21243c88462800f 0x3b6200ec20d0206)))) (q (q (q (w 0x834424879101c6 0xe40038a250206 0x14518892113c6 0x134428d8eec800f) (w 0x6d43138189030a 0x293c1db85db0362 0x58c02e80630022 0x7d45238a0301f6)) (q (w 0x1c4b186011242 0x120201cc0051462 0x14840b186270d22 0x11e50b88fd0402) (w 0x278c01c82e31285 0x83451280471afe 0x1e84562882310c6 0x21344278a730f22))) (q (q (w 0x290c22a80f510a6 0x258c300892103ea 0x169c50b8a31000e 0x29f40384039800a) (w 0x1a6407f8810808f 0x104422d80671b92 0x2fe45868b8704d6 0x133c325820514d6)) (q (w 0x298453e8a731672 0x18040fa87890f0e 0xab2024c62b067a 0x1a64775835d0a3e) (w 0xbc5fc85750bae 0x18045398b390c96 0x594077857f02d2 0x3baa028c1f50092)))))))) (q (q (q (q (q (w 0xbc3d385d70a06 0x7d42bf81690c02 0xed411c8b74805f 0x81454783c51b92) (w 0x218c01788530fea 0x15fc07780510fbe 0x28ec019804902ca 0xcf40e48a25004a)) (q (w 0x24840fa8a471406 0xe423a800712c6 0xbe0028a311486 0x278c024c4451aed) (w 0x38d2017c02f139a 0x14630082370442 0x20d443f82a711f9 0x378c34b83cb0ef6))) (q (q (w 0x157a02ec5ed0e56 0x1dec3d38a8d0d32 0x2c6c5308a7312e6 0x18e11a87890f0e) (w 0x35404c83cb1069 0x23f429783390436 0x18c0b484bb00ae 0x1444a1805d149e)) (q (w 0x5cc11a89cd062a 0x30c51280251476 0x24840fa89e31486 0x28c400389630c02) (w 0xbc01c8475000a 0x1c3a0802c800f 0xfdc1b14007800a 0x1e243c38b1b14e6)))) (q (q (q (w 0x99c19b402d82ce 0x103c003402f867a 0x14845fe88fc8073 0x3d453988630c4e) (w 0x176c0f78a171486 0xe44b18601000e 0x250a01cc0051462 0xe60038039064e)) (q (w 0x5fc18385630b89 0x2c02780530342 0xffc1ea873104fa 0x97415b807f0da2) (w 0x230c09b8713027a 0x142cd8025038e 0x392404483dd0546 0xc9c12081cf088a))) (q (q (w 0x37dc512400b800e 0xc9c4a185db0016 0xe43ce89630c02 0x1c0028a31088a) (w 0x2732005c03313c6 0x11543338767005e 0x1451885f91486 0x330407a4039800e)) (q (w 0x1a429084550cce 0x1e7419c88fd1486 0x28c450b80070072 0xce40a14039800a) (w 0x1441dc88fc80a3 0xbc42789cd1046 0x1c22a866701ea 0x290c0028a31142e))))) (q (w 0xe44b18601005f 0x289201cc0051462 0x57c410805182b6 0x250c4e6830b067a) (w 0x1ad44fa87670f3a 0x258c1ed87391486 0x1451885f90c02 0x2ec039000e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953264180),(1,9150409306713055330424),(2,14429388853),(3,136349643374645),(4,14631420108),(5,1116958682580951080),(6,534854479392477754758054281369),(7,255944746921214765678304912344138586762300580467908633),(8,2072663),(9,5091459283914139717462837663539241),(10,121),(11,65977878904896),(12,257519336601517054287587475464),(13,212523987742980980700956184073507477238047535863595024),(14,391859900382421017),(15,138548666179608),(16,1139547059596730488),(17,1121512865716142134),(18,15369674953),(19,8560109002102114910248),(20,16711688345),(21,16980123688),(22,255041944922859834691742236680),(23,74960780382997197741269033),(24,8322211925),(25,136347764326453),(26,16912269377),(27,3468379734762661847065),(28,9150485886596337279017),(29,3925268750942892343357909156559018171042439200),(30,136354810790008),(31,144297005627761387544207700422984357584916),(32,564564737697516615993705963545),(33,31434764849880839290494984),(35,562197647966791730944219000640852363304985),(36,12953509928),(38,9297978736457355436073),(40,1117003216560357460),(42,1031422182813761588),(44,12101532543344863420484),(46,74960521822335391213461545),(48,18135842833758628912242693),(54,12953313433),(55,623989185347334508000576725140),(57,79723788034088),(61,110510113611816),(65,136352394838070),(67,138546787024920),(69,3992279858284435097083131964796627905686323266),(70,9798992004),(75,121510330744989),(84,139104865665144),(86,905329639114735656),(87,1026867997530464281),(89,614087478421758364801689845880),(91,5839167553),(102,7564070381167729320071),(105,959364588171845684),(108,15237573608719084118071),(109,1044930230432989224),(110,552178688250021325833803325513),(112,16980304062),(113,1261030437329993745),(120,14942245541958624911366),(123,2535563669436711720926666868187157),(124,14942159953224739758086),(126,130856313798860),(133,16980492503),(134,125906028175412),(137,1031430429822074932),(141,117107988783156),(150,117108525670452),(151,117107988668468),(153,463926292795531337),(156,106115154256019),(159,980542206775998777279083962372),(160,767554863252586522816635256862),(166,118209782112297),(167,819690320177823768),(168,1135012117779759134),(170,16980582614),(172,11363757329598632009769),(182,5111788731309795649193426589810841),(184,16711688264),(185,3800484172986658922521),(186,137451907006636),(188,1026875694917255192),(193,12101532534548770398216),(197,1139532216055480524),(198,117658012811350),(199,1117012568382709880),(200,562197647966791730944219014152751562432537),(203,124830741000754660395900969),(204,106114684649632),(207,84936188953471897630597161),(209,105563720744993),(213,13892944031),(215,5829729609383630061593),(224,138552828133500),(225,1139532215585316948),(228,391859900516835353),(229,562980193548083225),(231,15638011944),(232,16980238495),(234,139101173350424),(238,106111194005528),(241,3394583743570578186260),(244,1261024940040331272),(245,13208364209366677250121),(252,1135023664531218456),(253,1117015317564457080),(256,9150485859658302169097),(261,31133566511757490439618580),(262,1531271707766464537),(265,11363757328498583478292),(276,13893116063),(288,1581231),(289,95118829191208),(292,90718635196456),(294,13134568225872584286281),(295,139104932896932),(299,774709854475821097),(300,106115624206369),(304,3210116310531607797785),(306,31435871780660140451487751),(314,96218475716648),(315,100616522227752),(317,95668719894569),(321,255046176679795866753950859272),(322,14429814943),(323,106114751766568),(324,10921215611965601529864),(329,1135023666544484406),(330,548888),(331,1396172513494884393),(333,792724804889280552),(334,1044931881714614312),(340,9335052405979439415348),(341,139104932773974),(350,255037713018322819097787834388),(351,12483674284),(356,13134550210374361554989),(358,2039848),(365,117108995498036),(370,2398315440155648008200),(371,16845537332),(375,1581239),(376,906280311418238056168472035369),(378,12953452703),(382,15638241320),(383,105015575634054),(392,89464348029149190027550728),(394,238710573607624723),(402,1071984268622946449),(403,106113409425448),(404,117110270533684),(420,136896043286552),(421,12282388532),(422,12550823988),(423,12013690932),(428,1044961021390094500),(429,11946467380),(431,1044961021927202980),(432,124828712093099231600631881),(439,11946590260),(440,97867541938228),(442,11007066164),(449,3837386685926659776553),(457,7674624745370176069774),(458,3991983132392807325053001755908692344842821636),(460,3837386685926861103145),(461,3468379745757778141209),(469,32644797613767974040477737),(484,2029367048981818015752),(487,154485075099686),(494,1044931881580167208),(495,12819292332),(496,30527775260712291088408584),(501,136903425425480),(504,725166955476254736),(505,37178453918299661143810121),(506,14698340511),(509,534855084593225797072973758584),(510,9187446939737511731252),(517,188022327492687),(526,107599010100150317097787465),(530,12282265652),(531,122609238007910),(535,6653432566578965862610439078215684),(546,12953460776),(551,468422195304538120),(555,463918595274367017),(562,106115154231348),(563,9195003956),(564,125905154768936),(569,117661570228358),(573,12101532526851450544145),(581,14698397855),(595,30528771529025052471492625),(600,125907840344240),(614,1135012665455452224),(615,1860038328989442086),(622,129661279064764051601522700),(623,14362001472),(626,9335083942172886859828),(628,12953297041),(635,2535556246633138598867306583105544),(646,7637744768020833730696),(650,983009018435119845220649476114),(661,1139534965237276850),(684,117110270566452),(696,9224241331644792496182),(703,153933775577093),(720,136904834859108),(725,544758907138963729185699332228),(726,106115154108468),(727,7261357684284088551168453196193858),(728,7895918115861831000198),(734,1139532216055480348),(737,16711753921),(769,68916741670855888258367620),(775,9150409302313867870260),(778,15235055668),(791,1868003),(793,1121521665835827272),(798,12101532526851450413073),(809,137999716352052),(833,12953313425),(834,126034354072506568653963316),(836,3948067158065498464297),(842,11363649245956354228265),(859,201218077605934),(867,15637946545),(882,14295392308),(898,126035128804232467466305562),(900,9187505492032373579828),(901,99135717629532080812924953),(908,125907840344228),(927,117109935022132),(932,104465886666804),(934,1787965337157812228),(937,1823994134176776196),(938,1842008532686258180),(940,126034501659974905484714052),(944,3547445),(949,1026926824623685660),(950,3514711),(954,14899601567),(955,124258908332084),(957,13134568225872583925796),(959,1769972931565568044),(960,14352044320389790793794),(968,3547417),(970,1121513969187749961),(972,14905446628856040955950),(976,3547421),(981,136902620020800),(984,10537295924),(987,14610298719827592028177),(990,3481897),(992,3547433),(998,1031441424602669108),(1003,14899749047),(1009,16980418780),(1012,138551887462465),(1019,106115154460822),(1021,1044961021926613044),(1022,1121512868870815831),(1029,16710983780),(1033,886396201694690895436865437737),(1036,3252551),(1041,3481929),(1042,3514697),(1050,106115624050833),(1054,16980304079),(1057,8449626711987856973876),(1061,1044961022799355956),(1071,11953868506667541897220),(1077,3514721),(1090,693321382779867144933582512148),(1091,3481959),(1097,136347495620673),(1118,153934379556881),(1124,9150409303414520447096),(1125,3800484190580187119647),(1134,1139528367697477686),(1137,136903425556564),(1141,1491011),(1142,1031444175731146949),(1144,9187442435589269807188),(1148,12953510038),(1159,106115154288793),(1176,14899749036),(1184,1387177408666705956),(1187,2072781),(1192,12953534641),(1203,13208364209366676987945),(1207,31133566511758590756855849),(1212,900803498021822473),(1235,14499438108649850052614),(1246,3800421132487614677033),(1253,107598235323386772274356229),(1274,12953313437),(1275,106115154362518),(1278,16980238526),(1279,139104060350621),(1282,1116972980930379896),(1290,869295345343234198),(1296,886464203882927368394676707396),(1327,12953575596),(1328,3416421),(1330,3468379737510031597576),(1333,188022327394335),(1337,3383639),(1342,3383607),(1348,154487692648533),(1351,170428463505461),(1359,89464311009554755215458329),(1362,977365239832674376),(1363,977347095474798616),(1364,2072796),(1371,137453383458975),(1372,31433842382078812268691464),(1378,3416405),(1385,83571205734424),(1393,136904567349461),(1412,1396172513025105961),(1416,32039670540121858879045636),(1418,1121522216464916676),(1421,3416373),(1428,16980287645),(1431,3514709),(1434,16980344941),(1436,3383655),(1451,869295345343258784),(1456,16711852233),(1457,8117504253867792375965),(1460,16980492510),(1462,188022327394323),(1481,767554863252613549362604507166),(1484,3468379744108645072934),(1485,106114684543133),(1486,12544240884268099321929),(1492,1540287703248609299),(1496,8412616117598292582454),(1501,11363649245956488470569),(1509,2287643984012358393864),(1513,12751593567),(1515,99135754595077822269685767),(1519,27808430166941764950327304),(1525,28409332016491339223692379561339399893000701337625),(1527,16980295782),(1533,1261048030589878297),(1539,13208337187768711503919),(1542,1126024165952250003),(1553,102762421323924269040902169),(1558,6715317487940734992405),(1560,2040037),(1563,1544752266052009992),(1564,12544348966810663755796),(1566,1535745066797269000),(1567,9150553435095270719608),(1568,16980304031),(1569,423388948346871828),(1571,1581216),(1575,257515709381291294091886362632),(1580,3800443658184346378260),(1586,1121524412534521910),(1590,3481957),(1594,31133566520768538924982345),(1596,188022327517215),(1597,106115154460838),(1599,3468379745756368805908),(1609,1116958681976872999),(1619,13208364209916567396390),(1638,15237474527328594223145),(1643,2150190453584585897409895756611588),(1652,1022438075987951764),(1657,16980287693),(1660,106115690315806),(1666,7046903955029422710792),(1676,108202698242201285109932073),(1682,120410953269398),(1686,170427993604115),(1690,1261030437799796743),(1693,16980123839),(1697,107599010100150317097787460),(1700,2072749),(1707,139104865411192),(1712,32038895664264827462058000),(1721,13134568226422474448964),(1722,9150287705672744869909),(1727,3800421132486674997273),(1747,999917329072046230),(1749,31433842382079912250122248),(1754,138550679445558),(1758,906280311455140562511805857838),(1759,2941239),(1765,215511728767022),(1769,16711868569),(1771,12953510048),(1774,15975150612950527803412),(1782,2072805),(1787,3468402264857574285341),(1793,2072769),(1799,2040009),(1800,122058073063596),(1802,70126147164364328548991125),(1806,12544240884268099248148),(1817,1121513969188143256),(1820,16711753881),(1824,14899724463),(1825,1004424227301474462),(1838,9150337241971252297848),(1840,13893091487),(1848,807160482324201356930176049158),(1850,16711852185),(1867,1121515609998917656),(1892,1860038328989499447),(1898,12027736547755672788998),(1919,11363649242107862130708),(1926,14610298740171107565634),(1929,990909029500002437),(1931,2150190453584401461496005454520324),(1939,16980582583),(1949,1012738319093439253098075930628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2e645dd853500a1 0x28c466682670fbe 0x1a028c33d000a 0x3774445406380da) (w 0x97c2d58ca701d6 0x1fdc4fb80790676 0x390c78988c9140a 0x1cd439b86b50d72)) (q (w 0x28ec0b682350cc2 0x28945528025001a 0xf540028a4308ea 0x37dc12080070272) (w 0x28c438b89430bb6 0x290c02889cd000a 0x243c01c805d00c6 0x1c5218051139a))) (q (q (w 0xcc005803900ba 0x27d44b1400b93c6 0xc9c017800d8c02 0x28c401983b71286) (w 0x2c4f18007000a 0x310c07b8b98805f 0x204c6df8b088073 0xc9c0128a3b1486)) (q (w 0x1c10c8dd7139a 0x14d42e9803880a3 0x273419e8051144a 0x864193800d1bae) (w 0xedc1d483b51286 0x278c005802f0066 0x1c0028a31148e 0x1e0028a311126)))) (q (q (q (w 0x2e30281890e09 0xbe48d81cb1489 0x276a019c23300c1 0x275a01cc9190052) (w 0x245a028c9150052 0xaac519405d831a 0x18e0148e3280c3 0xa6489802913a9)) (q (w 0x2452033c33d1379 0x1426f40238046 0x23b46748b1480d3 0xfd41f38e610012) (w 0x1843a0806880db 0x2912034c007000a 0x1a038c00517de 0x140aa4075859a))) (q (q (w 0x2d844eb4077800e 0x2aa203cc17113aa 0x62a03fc1d10386 0x33cc5b48aa90d72) (w 0x109c7218aa88103 0x34ec679808113fa 0x28d41af80088103 0x8a4245822d0b42)) (q (w 0x25744a083bb1776 0x11c0c88a8f1726 0x1e1c58d8a7d02b2 0x277451f80750f12) (w 0x1c4e3833d00d2 0xce45cd895c808f 0x22f45fd88f703ea 0x134017893d008e))))) (q (q (q (q (w 0x271c0e48a1f0102 0x1d40ae800513ba 0x33cc031402f80d2 0x4a023c475009a) (w 0x15c447687750dce 0x299463289c50bf2 0x115403588eb09ee 0x33e42458009008e)) (q (w 0x115c6bf894d0452 0x14003806900ea 0x20943b6800e8027 0x199c44588890ec2) (w 0x81c34188e6801f 0x11c0098e32808f 0x115c6bf89b9129a 0x5740038005005e))) (q (q (w 0x4e23a807500d2 0xbe009874100e1 0x1fc023c7410099 0x27142a783e1125a) (w 0x35fc4a68c310082 0x1a4003802f08ae 0x4e03a801300d6 0x26e4618817313b5)) (q (w 0x1c009817113ba 0x383c508402f80ea 0x18ca020c0070026 0x383c4df404d9862) (w 0x1c009804d02e6 0x238a009c04100ea 0x1c034826102e6 0x4c020802f00ea)))) (q (q (q (w 0x10446e8db48083 0x4e009802f000a 0x22017c6a113fd 0xbbc4ee40418a5a) (w 0x14ec79d404d8026 0x10bc40688150f02 0x146c53988231752 0x313c3c3878d0a3a)) (q (w 0x7fc01f803302d6 0x1154333806b01f6 0x279403f892e8067 0x1ac0164063929e) (w 0x28f2016c06900ea 0xfc61889db1c06 0x1c603a8667000e 0x79c0ff8dd700c5))) (q (q (w 0x3ec177806280ff 0x35fc009807f00e2 0x18e0348075009a 0x1b2038cc310ed5) (w 0x276c1f38e61012e 0x1fe038894f125e 0xd4427b895104b1 0x2061bb8cf9070e)) (q (w 0x3c0f5844f0d6d 0x398400484c91e1a 0x2044a783f507ce 0x9a44d3874d1132) (w 0x1fc141825f04c6 0xb407580ff01de 0x11d4478806b0066 0x199c00280070026)))))) (q (q (q (q (q (w 0x1a403a804d1afe 0xe4c12b400f80c6 0x2405a835f0a5a 0x39841f88671011a) (w 0x4ac08c83f507ce 0x253c49789db11d2 0x1d4003807100fe 0x358455c402d8026)) (q (w 0xb411a828304c6 0x1154333806b0086 0x1a403a804d1afe 0x1fc66b8282805b) (w 0xb407580ff01de 0x3c1db83a9076a 0x11d4478806b00c6 0x35fc00280070026))) (q (q (w 0x3e0348075009a 0x115400786891015 0x1d40348007009a 0x4c17789d0801f) (w 0x3e0038079001e 0x57400380050f29 0x10e007802d8a9e 0x11cc12b807d0931)) (q (w 0x33438c84330662 0x39841fa80090962 0x4c03a800507ce 0x13629780070cfa) (w 0xe52031c6010735 0x19843158eff1396 0xc9402686b513b6 0x23a42978063129e)))) (q (q (q (w 0x2ce463680e30426 0x20fc42287910ec2 0x74106892f1092 0x3c081803100ea) (w 0x275433e89d1002e 0x1c021817113ba 0x33cc01a400f80d2 0xf9c73083f50012)) (q (w 0xd200bc00f0026 0x180401b893d005e 0x1a451a801712ba 0x2ca401a4017801e) (w 0x287c00b83e1127a 0x5e007807500d6 0x28da00ec3ad0065 0x74525822d049e))) (q (q (w 0x1ac007874105ca 0x1c0348075002e 0x1f8c0e885bc803b 0x2d8a019c925128a) (w 0x4ac62782570a32 0x24036835f01d6 0xfd473088ed012e 0xcc017896502a2)) (q (w 0x1ac00983770ce2 0x24ea017c00700ea 0x740178a3d1652 0x11543a08d7f0412) (w 0x1d400780170cce 0x1c00288f100d2 0x1a5200ec4750026 0x1f043b083111e2e))))) (q (q (q (q (w 0x222c0c18dbc805f 0x22843cc802f104e 0x9a407f87550ea6 0x1a2401f831504c6) (w 0x7411a862b0506 0x199c007820900d6 0x1a400b845500ea 0x209c3c88bfa803b)) (q (w 0x5c00e84090e16 0x3c03a80690412 0x33cc3f44017805a 0xf9c1fa8e610012) (w 0x1c0098b61001e 0x2ca43f44013802e 0x25543008037126a 0x1a400b8b610026))) (q (q (w 0x702009c007001e 0x4c03b80178e82 0xd22007c00f000a 0x1402e800700ce) (w 0x2f4c3134013801e 0x208c59c886903d6 0x176c2908485103a 0x854480897911b6)) (q (w 0x1154333847513ea 0xbbc485401d83ce 0x39d4007890d0026 0x1d4003800f00a2) (w 0x3c03b801e8027 0x7e00380131cea 0x4c00f8155002d 0x1a009c005000e)))) (q (q (q (w 0x3c0098aa70dfa 0x5e73a890c8027 0x17fc59c88230115 0x31d441f88450bf6) (w 0xe422a865f173a 0x174c29a82950692 0x1c61887410062 0x14007805d0062)) (q (w 0x2dc486401f8026 0x4c003801f02e2 0xb6002800f00ba 0x3c00f8e390051) (w 0xc43a0802d000e 0x14007805d0026 0x17a40c54005802a 0x3e02f8bd6800f))) (q (q (w 0xcc40e2850d012d 0x2b8c52740138132 0x5341fd401f802a 0x2a46f6801e8053) (w 0x290a00fc015149e 0x30c400f402d88ae 0xbe00a8920803f 0xdc2019c01513c5)) (q (w 0x7a01ac33b045a 0x44f180378e82 0xe60178015000a 0x2e29d85cf0015) (w 0xb6a01fc34f01a5 0x1401f4043800a 0xf7472e829c807f 0xfc17e84450ff6))))))) (q (q (q (q (q (q (w 0xdc4f1800508d2 0x102c738403f802a 0x1d3429e8d2d16da 0x1361bb88eb1032) (w 0x1ef41bf8035153d 0x99c3c3878d14fa 0x258c0fa8169000a 0x250c096806b13ea)) (q (w 0xdc4f18a43000a 0x9401c8a17007e 0x1b9c4214035802a 0xa14245800911da) (w 0x141ed8229156e 0x1dfc2288dca80a3 0x1b841618d190ca2 0x2ce43de837f153e))) (q (q (w 0x1e341e283c314fa 0x7a45e58dab0f0e 0x1d044f1805112c6 0x7fc0358a47003e) (w 0x199c1338039006a 0xfc00a8025142e 0xb400a8a311486 0x540128a17007e)) (q (w 0x28543e68c3e803f 0x28c401b89e3021a 0x7c00a89cd0696 0xd843c34035800a) (w 0x1194001896303d2 0x156408689430f9a 0x199c01a803713c6 0x9450b803f00d6)))) (q (q (q (w 0x7c4e68a430696 0x30c40028039002a 0x1bd42c780288007 0x21a00fc0050696) (w 0x960028ded0e82 0x54490800113c5 0x152012c005004a 0xa6002884b0dde)) (q (w 0x143d884670119 0xd403d8e14806b 0x11141ba861507ba 0x1417e84690006) (w 0xde3a0803c806b 0xda01ac03513c6 0x1f8c5274039802a 0xc51285c70ba6))) (q (q (w 0xfe3418962807b 0x81c0fa805191fa 0x1c643de828880ab 0x19445e81fb0f1a) (w 0xce419788fd1262 0x1cda02fcc930616 0x23f438980651a0a 0x12c4297818f03f6)) (q (w 0x154649805f0166 0x297c41a88fc80bf 0x3ac3c38029117a 0x28c40068c7f099e) (w 0xc512867300be 0xea014c0551926 0x2f2c3c883bb10de 0x285c035805517f6))))) (q (q (q (q (w 0xec0168a308077 0x324c0148a170b52 0xd401c89e3007a 0x2734001802502ba) (w 0xaf45214029802a 0xc272822d08d2 0x904013402d800a 0x143398469088a)) (q (w 0x39040fd8a30806b 0x290c01382ff18b2 0xd641ee829d008a 0x289423482fd088a) (w 0xee0028a170006 0x28940b281e3079d 0x175401a8c930006 0x35d401b89e303fe))) (q (q (w 0x250c0ae8003144a 0x5401289cd0052 0x30e437183c8806b 0x1ac6498789158a) (w 0xb4527803b110a 0xdc4f18035142e 0x250c6ba85d503fe 0x2894012815d0052)) (q (w 0x30c400a89cd0006 0x9601880608007 0xdc2014c0151449 0x141b7402d800a) (w 0xde0028374806b 0x46a01dc0050259 0x14097403d800a 0x17e002834a808b)))) (q (q (q (w 0x1092030c0050699 0x143074063800a 0x1a6002868480cf 0x1c22036c00505cd) (w 0x140574071800a 0x1de002873e80eb 0xd6a03cc0050e91 0x140ea407d800a)) (q (w 0x20600281dc80ff 0x1ec2042c0050551 0x143724089800a 0x23e00285ac8117) (w 0x21a048c0050ca5 0x142ac4087800a 0x25600287768127 0x44a000c0050001))) (q (q (w 0x140d74097800a 0x26e00282488133 0xca204fc0050485 0x1406d40a1800a) (w 0x29600283fc8147 0x53a053c00502f1 0x115c50b4005800a 0x149c02040a99462)) (q (w 0x30c401c4041819e 0x2ae000802e8073 0x278c04b808f00cd 0x30c401c8003002a) (w 0x22c03e808c8007 0xf4022808c8073 0x11404d802c807b 0xa1c04f829a805b)))))) (q (q (q (q (q (w 0xde04d803680cf 0x1f603d82750159 0xde0468045006d 0x18404f807d057d) (w 0x26c046803b006a 0xda022c0890086 0x1d0404340378116 0x171c59a81f880c3)) (q (w 0x207c5308069049a 0x198420f88db08f6 0x245448c891b09d2 0x1f6001800102e2) (w 0x3b22044ce751225 0x1bc4301408b8776 0x10c01d80770136 0x3ac61b40978006))) (q (q (w 0x2b600a8a3a8137 0x2be4818001129d 0x2c648e800113bd 0x3c2059ca8902d1) (w 0x16e0598c7f00b6 0x2ce4f180011241 0x1e602f80790071 0x172056c0030159)) (q (w 0x4400a80218042 0x21429540b5810e 0x20f44a387310012 0xfb4004c10b01c2) (w 0x1c55440858c5e 0x293a003cd490356 0x31040018a31010a 0x21600a8a31149e)))) (q (q (q (w 0x212004cc410011 0x1d0400a8a4f0022 0x2340368c0c810b 0x27c031406d807a) (w 0x1b413b838707be 0x212016c05f005a 0x169c04b4063859a 0x297a022c001008a)) (q (w 0xdc1ff807b0146 0x278c50b8445039e 0x1b60148063002a 0x10c375809f02e9) (w 0x111417a404380ee 0x10404e81fa80ef 0x13c0258d251b4e 0x1cc15f806700a6))) (q (q (w 0x25422280370482 0x150403189e30c5e 0x10c03b821f0006 0x5742a0862f012a) (w 0x18c4f18c470166 0x80427b40378006 0x1060018a3b08ea 0x1074313851b0b5d)) (q (w 0x2984005888710c6 0x29ac426884f14e6 0x10410a89630c02 0x28ec315865f08aa) (w 0x290c00185db03ce 0x1144a1802b149e 0x278c62380371462 0x23ac03180150166))))) (q (q (q (q (w 0xb2005c02900da 0xc014800b0c5e 0x9c04f8a5e8017 0x11140e7824107fe) (w 0x9e031801513c6 0x1a447e881f0c79 0xc51d841f09d2 0x107438d801a805b)) (q (w 0x208c6368a211ae6 0x20fc42287a11672 0x387410580c11092 0xb46ba8943043e) (w 0x258c2e9862b0cbe 0x1dc52781e71486 0x280c523802b188e 0x18c05989e302ba))) (q (q (w 0x2c00a8a3b083e 0x540138a170006 0x18c00a89e30092 0x8b4048400b859a) (w 0x2d45b080888037 0x245471c8a0a804f 0x301c0a0402b8052 0xb600582670702)) (q (w 0xac01387410065 0x2a9c37e40278156 0x1d2013c0270dea 0x224a015c00b0006) (w 0xce013802b16c2 0x86c19c80130331 0x22f40b488fd00ae 0x67c00580550076)))) (q (q (q (w 0x360058b61001a 0x290c3bd8ccd10e9 0x2c51d869b0462 0x19846a140138006) (w 0x3b5442f84f50a46 0x15e42ba86270dbe 0x1fcc530876d10d6 0x1804009813f0fda)) (q (w 0x2c51d883b148e 0x1d142ed803f0006 0x1d5446b88151036 0x23f407680f90a2a) (w 0x22f469a857f02ca 0x278c006894303fe 0x36005802716c2 0x4e0058601032d))) (q (q (w 0xb4164869b0755 0x4c52186610c56 0x29f459c8011149e 0x343c4878714c2) (w 0x9c01588eb0066 0x2c5b08a3b148e 0x545b089cd0006 0x2d846ab8a4e801b)) (q (w 0x4e00680150e82 0x278c016c08f0071 0x54009805f16c2 0x4403a400d801a) (w 0x1fa4008c0030016 0x5450b80270f56 0xfac014400d801a 0x84030400d801a)))))))) (q (q (q (q (q (q (w 0x182009ce751126 0x99c465805d0012 0x242c481862f1236 0x2c1f680131232) (w 0x1c03040138006 0x1e00680150026 0x2844908f2700c1 0x1d2003c007002a)) (q (w 0x2c001800d008e 0x2912008c0070022 0x1d43a080991afe 0x355a009c0030016) (w 0x4e00980219e4e 0x4c013c3e700f1 0x340038011002a 0x2bc1ed801c800f))) (q (q (w 0x311c37e8e971196 0xd24569890d04ce 0x29c00a80b31cea 0x2c003800d000a) (w 0x2a452140118006 0x2c009c56f139a 0xffc0458786803b 0x1b1c0fa860102d2)) (q (w 0x115c37d895d13ba 0x271a019c00b00d6 0x2c019894d1afe 0xaa00ec475003a) (w 0x2772009c00b0026 0xce00589b908ae 0x1bec1ed86c707fd 0xac00e80130066)))) (q (q (q (w 0x34008801508ea 0x3743eb4011800e 0x1bf400b8e9707aa 0x29c00a80b30692) (w 0x4402f8007001a 0xf403740178006 0x24c47c808f0fae 0x29400f401d8a82)) (q (w 0x8400e89e30016 0xd404d8a6a803b 0x253c4ee81a308aa 0xb4005806b00be) (w 0x137c049802700be 0x4400b8015003a 0x3a5a003c00d000e 0x197c01486fd0732))) (q (q (w 0xc0058a1f143a 0x2c22b80748023 0x4650f80110006 0x23c400bc56f00e9) (w 0xa400889c10046 0xc0068475000e 0x448940078016 0x153c003400d93aa)) (q (w 0x21c31780088023 0x278c518802b0e82 0x278c4498003002a 0x116c5f5401d802a) (w 0x1c3308383052e 0x1d4030401f8016 0x24001800b0ade 0x2432004c0030c5e))))) (q (q (q (q (w 0x742b780751ba6 0x2600580030012 0x7400487410049 0x227c1784021800e) (w 0x213c02d83c5110e 0x31e430081f5003e 0x2c330838308b6 0x404026401f800e)) (q (w 0x29f453980d90f6e 0x81c3c38dab17be 0x2c29a88bd00ca 0x383c4ea4023800e) (w 0x9438b84cd12de 0x276400e89dd13b6 0x2c00380210012 0x4cc00340098006))) (q (q (w 0x861f68008803b 0xba000c0010011 0x2423a81710056 0x8c02840258002) (w 0xddc47585d3003e 0xc400a8a4704ce 0x18ac29a866104ca 0x5c40178025015a)) (q (w 0x1c005800908ea 0x54521401f8002 0x2423a8171003e 0x149c36280fc803f) (w 0x1a444140238a5a 0x2c00386b512ce 0x2c4428e84dc804b 0x38743908107035a)))) (q (q (q (w 0x233402c800f173a 0x21f4636881f165e 0x107c12683f30eb2 0x3e00580070cda) (w 0x129c55b80eb0035 0x25e446d821f0032 0x1a5c36985190046 0x1b1c4808025001e)) (q (w 0x7462384df00fa 0x1bec1a4841f0cda 0x1fc017800d03f2 0x7c05380b10102) (w 0x400580070012 0x3600180210022 0x3400f83770025 0x5c2d1400f802a))) (q (q (w 0x3400f800f0dfa 0x4008800b0006 0x76c2d88034801b 0xad45ab8e110afa) (w 0x23c37e8c7b04f6 0xbc002805f11f2 0x3400480010016 0x5404140058042)) (q (w 0x207a007c00d0012 0x2ec4149847b00d2 0x13a417788e7138a 0x380c37d865b08ea) (w 0x34008800b000e 0x4e00780090006 0x3c00180710fad 0x30f461140158012)))))) (q (w 0x2714149892d185a 0x380c0f38013002a 0x5c426f806b188e 0x3400580050012) (w 0xc0088001000e 0x43fe800f0042 0x3c2e18011001e 0x12))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h115 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z792 48),Z4094,(R u48 Z792 48),(R u48 Z792 48)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u48 Z2389 48)⟩,⟨⟨Z182,Z3784,Z182,Z182⟩,Z990,(R Z1840 u44 44),(R u120 Z2692 120)⟩,⟨⟨Z474,Z3918,Z474,Z474⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z616 u92 92),Z4013,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2214,Z3410⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z826 u112 112),Z4118,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1727,(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨Z292,Z3825,Z292,Z292⟩,(R Z1039 u92 92),(R u37 Z1873 37),(R u120 Z2790 120)⟩,⟨⟨Z498,Z3937,Z498,Z498⟩,Z1216,(R u48 Z2029 48),(R Z3183 u58 58)⟩,⟨⟨(R Z665 u69 69),Z4035,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),(R Z2270 u112 112),Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R Z4149 u115 115),Z908,Z908⟩,Z1757,(R Z2588 u122 122)⟩,⟨⟨Z353,Z3870,Z353,Z353⟩,Z1076,(R u101 Z1896 101),(R u120 Z2888 120)⟩,⟨⟨Z545,Z3956,Z545,Z545⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨(R Z720 u94 94),Z4054,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1559,(R u101 Z2317 101),Z3515⟩⟩,⟨⟨⟨Z155,Z3756,Z155,Z155⟩,Z941,Z1787,Z2651⟩,⟨⟨(R u65 Z440 65),Z3898,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1128 u94 94),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z3976,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R (R Z1310 u28 28) u58 58),Z2147,Z3339⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,(R u127 Z1595 127),Z2354,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z796 48),Z4100,(R u48 Z796 48),(R u48 Z796 48)⟩,(R u37 (R u1 Z1666 1) 37),(R u127 Z2420 127)⟩,⟨⟨Z187,Z3791,Z187,Z187⟩,(R Z1010 u28 28),Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z478,Z3923,Z478,Z478⟩,Z1180,(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨Z622,Z4020,Z622,Z622⟩,(R (R Z1390 u92 92) u123 123),(R Z2221 u123 123),Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1732,Z2488⟩,⟨⟨Z305,Z3840,Z305,Z305⟩,(R u21 Z1048 21),(R u37 Z1878 37),(R u120 Z2794 120)⟩,⟨⟨Z502,Z3943,Z502,Z502⟩,Z1220,(R u120 Z2049 120),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z671,Z4039,Z671,Z671⟩,Z1507,(R Z2275 u112 112),Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4157,Z923,Z923⟩,Z1762,(R Z2593 u122 122)⟩,⟨⟨Z378,Z3875,Z378,Z378⟩,(R u21 Z1080 21),Z1905,(R u120 Z2895 120)⟩,⟨⟨Z550,Z3963,Z550,Z550⟩,Z1256,(R u121 Z2106 121),Z3318⟩,⟨⟨Z734,Z4059,Z734,Z734⟩,(R Z1577 u63 63),(R u48 Z2330 48),Z3522⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,Z946,Z1798,Z2661⟩,⟨⟨Z455,Z3903,Z455,Z455⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z3983,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R Z2167 u122 122),Z3351⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,(R u127 Z1599 127),Z2372,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3635,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z808,(R Z4107 u115 115),Z808,Z808⟩,(R u101 (R u65 Z1692 65) 101),(R u127 Z2427 127)⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,(R Z1015 u28 28),Z1855,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z486,Z3927,Z486,Z486⟩,Z1193,(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨(R Z642 u5 5),Z4024,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1447,Z2253,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z896,Z4130,Z896,Z896⟩,Z1749,Z2541⟩,⟨⟨(R Z323 u5 5),Z3859,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1057 21),(R u37 Z1885 37),Z2798⟩,⟨⟨Z506,Z3947,Z506,Z506⟩,(R u120 Z1224 120),(R Z2059 u112 112),(R u127 Z3257 127)⟩,⟨⟨Z694,Z4044,Z694,Z694⟩,Z1514,(R u37 Z2287 37),Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,Z927,Z1771,(R Z2616 u59 59)⟩,⟨⟨Z403,Z3887,Z403,Z403⟩,(R u21 Z1086 21),(R u37 Z1909 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z556,Z3967,Z556,Z556⟩,(R u121 Z1274 121),Z2124,Z3323⟩,⟨⟨(R Z746 u11 11),Z4065,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1584,(R u48 Z2340 48),Z3539⟩⟩,⟨⟨⟨Z172,Z3767,Z172,Z172⟩,Z962,(R Z1815 u115 115),(R u120 Z2684 120)⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,(R u21 Z1143 21),Z1957,(R u121 Z2944 121)⟩,⟨⟨Z596,Z3990,Z596,Z596⟩,(R (R Z1338 u92 92) u122 122),Z2181,Z3380⟩,⟨⟨Z782,Z4084,Z782,Z782⟩,(R u64 Z1610 64),(R Z2377 u112 112),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z815,Z4112,Z815,Z815⟩,Z1712,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z287,Z3820,Z287,Z287⟩,Z1028,Z1867,Z2770⟩,⟨⟨Z492,Z3932,Z492,Z492⟩,(R Z1205 u56 56),Z2011,(R u64 Z3172 64)⟩,⟨⟨Z648,Z4029,Z648,Z648⟩,(R u21 Z1461 21),Z2263,Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z4143,Z901,Z901⟩,Z1753,(R Z2563 u58 58)⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z541,Z3951,Z541,Z541⟩,(R u120 Z1228 120),(R u57 Z2074 57),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z701,Z4050,Z701,Z701⟩,Z1524,(R u101 Z2310 101),Z3508⟩⟩,⟨⟨⟨Z148,Z3739,Z148,Z148⟩,(R Z932 u81 81),Z1775,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z414 1),Z3892,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨Z560,Z3971,Z560,Z560⟩,Z1288,(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨Z751,Z4069,Z751,Z751⟩,(R u127 Z1588 127),(R u48 Z2344 48),Z3548⟩⟩,⟨⟨⟨Z176,Z3778,Z176,Z176⟩,(R (R Z984 u81 81) u115 115),Z1822,Z2688⟩,⟨⟨Z470,Z3912,Z470,Z470⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4001,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1352,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3395⟩,⟨⟨(R u48 Z787 48),(R Z4090 u115 115),(R u48 Z787 48),(R u48 Z787 48)⟩,(R Z1627 u28 28),Z2382,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3612,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u48 Z793 48),Z4097,(R u48 Z793 48),(R u48 Z793 48)⟩,(R (R Z1656 u94 94) u128 128),(R u48 Z2391 48)⟩,⟨⟨Z183,Z3786,Z183,Z183⟩,Z992,(R Z1842 u44 44),Z2693⟩,⟨⟨Z475,Z3919,Z475,Z475⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z3105⟩,⟨⟨(R Z617 u92 92),Z4017,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1367 u11 11) u59 59),(R Z2217 u123 123),Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z827 u112 112),Z4119,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1728,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,(R Z1040 u92 92),(R u37 Z1874 37),(R u120 Z2791 120)⟩,⟨⟨Z499,Z3938,Z499,Z499⟩,(R u120 Z1217 120),(R Z2034 u56 56),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4036,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1496 u94 94),(R Z2271 u112 112),Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R Z4151 u115 115),Z920,Z920⟩,Z1758,(R Z2589 u122 122)⟩,⟨⟨Z366,Z3871,Z366,Z366⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R u120 Z2889 120)⟩,⟨⟨Z546,Z3958,Z546,Z546⟩,(R u57 Z1248 57),(R u121 Z2096 121),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R Z722 u94 94),Z4055,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1565,(R u101 Z2322 101),Z3517⟩⟩,⟨⟨⟨Z156,Z3758,Z156,Z156⟩,Z943,Z1788,Z2655⟩,⟨⟨(R u65 Z441 65),Z3900,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z3978,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R (R Z1311 u28 28) u58 58),Z2161,Z3341⟩,⟨⟨Z775,Z4076,Z775,Z775⟩,Z1596,Z2361,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,Z4103,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R u127 Z2424 127)⟩,⟨⟨Z188,Z3792,Z188,Z188⟩,(R Z1011 u28 28),Z1847,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z479,Z3924,Z479,Z479⟩,Z1182,(R u101 Z1987 101),(R Z3129 u63 63)⟩,⟨⟨Z625,Z4021,Z625,Z625⟩,(R (R Z1391 u92 92) u123 123),(R Z2222 u123 123),Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4126 u115 115),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1734,(R u57 Z2490 57)⟩,⟨⟨Z308,Z3841,Z308,Z308⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,(R u120 Z1221 120),Z2050,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z677,Z4040,Z677,Z677⟩,Z1511,Z2276,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,Z4158,Z924,Z924⟩,Z1763,Z2604⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u120 Z2898 120)⟩,⟨⟨Z551,Z3964,Z551,Z551⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3319⟩,⟨⟨Z740,Z4060,Z740,Z740⟩,Z1580,(R u48 Z2332 48),Z3524⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,Z954,Z1800,Z2662⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3985,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1322,(R Z2168 u122 122),Z3359⟩,⟨⟨Z779,Z4081,Z779,Z779⟩,Z1600,Z2373,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4108,Z809,Z809⟩,(R u101 (R u65 Z1698 65) 101),(R u127 Z2428 127)⟩,⟨⟨Z261,Z3816,Z261,Z261⟩,Z1018,Z1862,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z488,Z3928,Z488,Z488⟩,Z1194,(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),Z2257,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4131,Z897,Z897⟩,Z1750,Z2551⟩,⟨⟨(R Z326 u5 5),Z3861,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨Z507,Z3948,Z507,Z507⟩,Z1225,Z2064,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z695,Z4045,Z695,Z695⟩,Z1517,(R u37 Z2291 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,Z928,Z1772,Z2617⟩,⟨⟨Z404,Z3888,Z404,Z404⟩,Z1102,(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z557,Z3968,Z557,Z557⟩,(R u121 Z1277 121),Z2135,Z3325⟩,⟨⟨(R Z747 u11 11),Z4066,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1585,(R u48 Z2341 48),Z3545⟩⟩,⟨⟨⟨Z173,Z3773,Z173,Z173⟩,Z967,(R Z1817 u115 115),(R u120 Z2685 120)⟩,⟨⟨Z465,Z3908,Z465,Z465⟩,(R u21 Z1144 21),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z598,Z3993,Z598,Z598⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2191 u44 44) u59 59),Z3382⟩,⟨⟨Z783,Z4087,Z783,Z783⟩,(R u64 Z1615 64),(R Z2378 u112 112),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z817,Z4114,Z817,Z817⟩,Z1723,(R u48 Z2439 48)⟩,⟨⟨Z288,Z3821,Z288,Z288⟩,(R Z1036 u92 92),Z1868,Z2771⟩,⟨⟨Z495,(R Z3933 u115 115),Z495,Z495⟩,(R Z1206 u56 56),(R u48 Z2016 48),(R u64 Z3173 64)⟩,⟨⟨Z650,Z4031,Z650,Z650⟩,(R u21 Z1462 21),Z2264,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z903,Z4145,Z903,Z903⟩,Z1754,(R Z2565 u58 58)⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z542,Z3953,Z542,Z542⟩,Z1235,(R u57 Z2076 57),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z710,Z4051,Z710,Z710⟩,Z1553,(R u101 Z2311 101),Z3509⟩⟩,⟨⟨⟨Z149,Z3746,Z149,Z149⟩,(R Z933 u81 81),Z1782,Z2647⟩,⟨⟨(R u1 Z415 1),Z3895,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1108 85),(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,Z1296,(R Z2142 u58 58),Z3333⟩,⟨⟨Z757,Z4071,Z757,Z757⟩,(R u127 Z1589 127),(R u48 Z2345 48),Z3551⟩⟩,⟨⟨⟨Z177,Z3780,Z177,Z177⟩,(R (R Z985 u81 81) u115 115),Z1825,Z2689⟩,⟨⟨Z471,Z3913,Z471,Z471⟩,(R u85 Z1157 85),(R u37 Z1962 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z613,(R Z4003 u115 115),Z613,Z613⟩,(R (R Z1363 u28 28) u59 59),Z2197,Z3399⟩,⟨⟨Z788,Z4091,Z788,Z788⟩,Z1640,(R u48 Z2383 48),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4098,Z794,Z794⟩,(R (R Z1657 u92 92) u128 128),Z2395⟩,⟨⟨Z184,Z3787,Z184,Z184⟩,Z995,(R Z1843 u44 44),(R Z2697 u115 115)⟩,⟨⟨Z476,Z3920,Z476,Z476⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,Z1384,(R Z2219 u123 123),Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4121,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1729,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1041 u92 92),(R u37 Z1875 37),(R u120 Z2792 120)⟩,⟨⟨Z500,Z3940,Z500,Z500⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4037,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,(R Z2272 u112 112),Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R Z4152 u115 115),Z921,Z921⟩,Z1760,(R Z2591 u122 122)⟩,⟨⟨Z370,Z3872,Z370,Z370⟩,(R u21 Z1078 21),(R u101 Z1901 101),(R u120 Z2891 120)⟩,⟨⟨Z547,Z3959,Z547,Z547⟩,(R u57 Z1251 57),(R u121 Z2100 121),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R Z723 u94 94),Z4057,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1570,Z2325,Z3519⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,Z944,Z1791,Z2656⟩,⟨⟨(R u65 Z443 65),Z3901,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z3979,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R Z1312 u28 28) u58 58),(R Z2164 u122 122),Z3347⟩,⟨⟨Z776,Z4077,Z776,Z776⟩,(R u127 Z1597 127),Z2362,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z4104,Z805,Z805⟩,(R u37 (R u1 Z1677 1) 37),(R u127 Z2425 127)⟩,⟨⟨Z190,Z3810,Z190,Z190⟩,(R Z1013 u28 28),Z1849,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,Z1187,(R u101 Z1988 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z631,Z4022,Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2251,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4127,Z883,Z883⟩,Z1735,Z2511⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,(R u21 Z1050 21),(R u37 Z1880 37),Z2796⟩,⟨⟨Z504,Z3945,Z504,Z504⟩,Z1222,(R u120 Z2053 120),(R u127 Z3251 127)⟩,⟨⟨Z688,Z4042,Z688,Z688⟩,Z1512,(R u37 Z2278 37),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,Z4159,Z925,Z925⟩,Z1765,Z2610⟩,⟨⟨Z401,Z3877,Z401,Z401⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u120 Z2901 120)⟩,⟨⟨Z554,Z3965,Z554,Z554⟩,(R u121 Z1268 121),Z2112,Z3321⟩,⟨⟨Z744,Z4062,Z744,Z744⟩,Z1582,Z2335,Z3525⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,Z956,Z1809,Z2663⟩,⟨⟨Z460,Z3905,Z460,Z460⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z592,Z3987,Z592,Z592⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2169 u122 122),Z3372⟩,⟨⟨Z780,Z4082,Z780,Z780⟩,Z1606,Z2374,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4109,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),(R Z2430 u112 112)⟩,⟨⟨(R Z270 u5 5),Z3817,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,Z1865,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z489,Z3929,Z489,Z489⟩,Z1199,(R u101 Z1998 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z645,(R Z4027 u115 115),Z645,Z645⟩,(R u21 Z1452 21),Z2258,Z3446⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨Z898,(R Z4141 u115 115),Z898,Z898⟩,Z1751,Z2560⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2806⟩,⟨⟨Z509,Z3949,Z509,Z509⟩,(R u120 Z1226 120),(R u57 Z2067 57),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z697,Z4047,Z697,Z697⟩,Z1518,Z2299,Z3496⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,Z929,Z1773,(R Z2618 u59 59)⟩,⟨⟨Z405,Z3889,Z405,Z405⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z558,Z3969,Z558,Z558⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨Z748,Z4067,Z748,Z748⟩,(R u127 Z1586 127),(R u48 Z2342 48),Z3546⟩⟩,⟨⟨⟨Z174,Z3775,Z174,Z174⟩,Z968,Z1818,(R u120 Z2686 120)⟩,⟨⟨Z466,Z3910,Z466,Z466⟩,(R u21 Z1145 21),(R u37 Z1959 37),Z3052⟩,⟨⟨Z602,Z3995,Z602,Z602⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3384⟩,⟨⟨(R u48 Z784 48),Z4088,(R u48 Z784 48),(R u48 Z784 48)⟩,(R u64 Z1616 64),(R Z2379 u112 112),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z820,Z4116,Z820,Z820⟩,Z1724,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,(R Z1037 u92 92),Z1869,(R Z2776 u56 56)⟩,⟨⟨Z496,Z3934,Z496,Z496⟩,Z1213,(R u48 Z2022 48),(R u64 Z3174 64)⟩,⟨⟨Z651,Z4032,Z651,Z651⟩,(R u85 Z1484 85),Z2265,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z904,Z4146,Z904,Z904⟩,Z1755,(R Z2567 u58 58)⟩,⟨⟨(R Z350 u69 69),Z3867,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R u120 Z2842 120)⟩,⟨⟨Z543,(R Z3954 u115 115),Z543,Z543⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z712,Z4052,Z712,Z712⟩,Z1554,(R u101 Z2313 101),Z3512⟩⟩,⟨⟨⟨Z150,Z3750,Z150,Z150⟩,(R Z934 u81 81),Z1784,Z2649⟩,⟨⟨(R Z429 u11 11),Z3896,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1109 85),Z1931,(R u57 Z2925 57)⟩,⟨⟨Z565,(R Z3974 u115 115),Z565,Z565⟩,Z1305,(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨⟨Z767,(R Z4072 u115 115),Z767,Z767⟩,Z1591,Z2346,Z3559⟩⟩,⟨⟨⟨Z180,Z3782,Z180,Z180⟩,(R (R Z988 u81 81) u115 115),Z1831,(R u120 Z2690 120)⟩,⟨⟨Z472,Z3915,Z472,Z472⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4006,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2203,Z3401⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,(R (R Z1653 u92 92) u94 94),(R u48 Z2386 48),Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z795 48),Z4099,(R u48 Z795 48),(R u48 Z795 48)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2408 u63 63)⟩,⟨⟨Z186,Z3789,Z186,Z186⟩,Z1001,(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨⟨Z621,Z4019,Z621,Z621⟩,(R (R Z1389 u92 92) u123 123),(R Z2220 u123 123),Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4122,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1730,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨(R Z298 u69 69),Z3835,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1046 21),(R u37 Z1876 37),(R u120 Z2793 120)⟩,⟨⟨Z501,Z3941,Z501,Z501⟩,Z1219,(R u120 Z2047 120),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4038,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,(R Z2274 u112 112),Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,Z4156,Z922,Z922⟩,Z1761,(R Z2592 u122 122)⟩,⟨⟨Z377,Z3874,Z377,Z377⟩,(R u21 Z1079 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2892 120)⟩,⟨⟨Z548,Z3961,Z548,Z548⟩,(R u57 Z1254 57),(R u121 Z2102 121),Z3317⟩,⟨⟨Z724,(R Z4058 u115 115),Z724,Z724⟩,(R Z1575 u63 63),Z2329,Z3521⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,Z945,Z1796,Z2657⟩,⟨⟨(R u65 Z446 65),Z3902,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z3981,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R Z1313 u58 58),(R Z2166 u122 122),Z3349⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R u127 Z1598 127),Z2365,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,Z4106,Z806,Z806⟩,(R u37 (R u1 Z1678 1) 37),Z2426⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,(R Z1014 u28 28),Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,Z1188,(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨⟨Z634,Z4023,Z634,Z634⟩,(R Z1393 u123 123),Z2252,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,Z4128,Z894,Z894⟩,Z1737,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨Z318,Z3858,Z318,Z318⟩,(R u21 Z1052 21),(R u37 Z1882 37),Z2797⟩,⟨⟨Z505,Z3946,Z505,Z505⟩,(R u120 Z1223 120),(R u120 Z2056 120),(R u127 Z3253 127)⟩,⟨⟨Z693,(R Z4043 u115 115),Z693,Z693⟩,Z1513,(R u37 Z2284 37),Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4165,Z926,Z926⟩,Z1770,(R Z2615 u59 59)⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z555,Z3966,Z555,Z555⟩,(R u121 Z1271 121),Z2117,Z3322⟩,⟨⟨(R Z745 u11 11),Z4063,(R Z745 u11 11),(R Z745 u11 11)⟩,(R u127 Z1583 127),Z2339,Z3528⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,Z959,(R Z1814 u115 115),Z2667⟩,⟨⟨Z462,Z3906,Z462,Z462⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z595,Z3989,Z595,Z595⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2170,Z3375⟩,⟨⟨(R u48 Z781 48),Z4083,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1609,Z2375,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z814,Z4111,Z814,Z814⟩,(R u101 (R u65 Z1704 65) 101),(R u48 Z2437 48)⟩,⟨⟨Z284,Z3818,Z284,Z284⟩,Z1027,Z1866,Z2753⟩,⟨⟨Z491,Z3930,Z491,Z491⟩,(R Z1204 u56 56),(R u101 Z1999 101),Z3158⟩,⟨⟨Z647,Z4028,Z647,Z647⟩,(R u21 Z1456 21),Z2259,Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z899,Z4142,Z899,Z899⟩,Z1752,(R Z2562 u58 58)⟩,⟨⟨Z332,Z3863,Z332,Z332⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z539,Z3950,Z539,Z539⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z698,Z4048,Z698,Z698⟩,Z1519,(R u101 Z2304 101),Z3500⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,(R Z930 u81 81),Z1774,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z411 1),Z3891,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1105 85),(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z559,Z3970,Z559,Z559⟩,(R Z1282 u81 81),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨(R Z749 u11 11),Z4068,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1587,(R u48 Z2343 48),Z3547⟩⟩,⟨⟨⟨Z175,Z3776,Z175,Z175⟩,Z970,Z1819,Z2687⟩,⟨⟨Z469,(R Z3911 u115 115),Z469,Z469⟩,Z1154,(R u37 Z1960 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z604,Z3997,Z604,Z604⟩,Z1341,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3388⟩,⟨⟨(R u48 Z786 48),(R Z4089 u115 115),(R u48 Z786 48),(R u48 Z786 48)⟩,(R u64 Z1621 64),(R Z2381 u112 112),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z825 u112 112),(R Z4117 u115 115),(R Z825 u112 112),(R Z825 u112 112)⟩,Z1726,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z290,Z3824,Z290,Z290⟩,Z1038,Z1870,(R Z2777 u56 56)⟩,⟨⟨Z497,Z3935,Z497,Z497⟩,(R u120 Z1215 120),(R u48 Z2026 48),Z3178⟩,⟨⟨Z660,Z4034,Z660,Z660⟩,(R u85 Z1488 85),Z2269,Z3456⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3707,(R Z113 u11 11),(R Z113 u11 11)⟩,⟨Z906,(R Z4148 u115 115),Z906,Z906⟩,Z1756,Z2574⟩,⟨⟨(R Z352 u69 69),Z3868,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),(R u120 Z2886 120)⟩,⟨⟨Z544,Z3955,Z544,Z544⟩,(R u57 Z1242 57),(R u57 Z2083 57),(R u64 Z3277 64)⟩,⟨⟨(R Z718 u94 94),Z4053,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1558,(R u101 Z2316 101),Z3514⟩⟩,⟨⟨⟨Z151,Z3754,Z151,Z151⟩,Z936,Z1785,Z2650⟩,⟨⟨(R u65 Z434 65),Z3897,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z576,Z3975,Z576,Z576⟩,(R Z1309 u28 28),Z2144,Z3337⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,(R u127 Z1592 127),Z2348,Z3563⟩⟩,⟨⟨⟨Z181,Z3783,Z181,Z181⟩,Z989,(R Z1839 u44 44),(R u120 Z2691 120)⟩,⟨⟨Z473,Z3916,Z473,Z473⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z615 u92 92),Z4011,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2205,Z3408⟩,⟨⟨(R u48 Z790 48),Z4093,(R u48 Z790 48),(R u48 Z790 48)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u48 Z2387 48),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
