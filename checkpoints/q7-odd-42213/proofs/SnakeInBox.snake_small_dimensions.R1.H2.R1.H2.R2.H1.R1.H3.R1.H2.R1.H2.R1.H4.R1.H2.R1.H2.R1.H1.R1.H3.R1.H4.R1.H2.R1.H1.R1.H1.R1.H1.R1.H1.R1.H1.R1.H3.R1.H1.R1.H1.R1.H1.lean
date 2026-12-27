import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (lf 30239724199943) (lf 1468229558850871302) (lf 132506789404841)) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834789) (lf 14564368537) (lf 8255168575)) (node (lf 14966841487) (lf 139101174472885) (lf 1843297) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 6241787981) (lf 13429788193594314162220)) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 14698602707) (lf 2056403)) (node (node (lf 118209782145171) (lf 1867876) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 1810525) (lf 141303419248833)) (node (lf 1581217) (lf 4228309039) (lf 9445746397716005191840) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 7584211047)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 119311307415701) (lf 16510681304)) (node (node (lf 720660063086346376) (lf 131956428636256) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228358203) (lf 15101305051) (lf 3514795)) (node (lf 123708011454609) (lf 1441187619047702560) (lf 1603336999258325028) (lf 3408183))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009381) (lf 16040845519) (lf 1974385)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 119311441649815) (lf 1711436586065690716)) (node (lf 14832328845) (lf 68723839311931) (lf 53332690034775) (lf 3375385)) (node (lf 125906229469349) (lf 55531042086981) (lf 1612349146650951718) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 10847144907794660253702) (lf 117661570228358) (lf 15638241449)) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (lf 91277957943850287122137102) (lf 1080987069898670224) (lf 1007715)) (node (node (lf 10256777044238822162438) (lf 138550679928886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387141674136125476) (lf 6376104027) (lf 210014908956734)) (node (lf 999903581619568782) (lf 12685058221) (lf 53332555735073) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 7315497029) (lf 132507057823917)) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 1744981) (lf 1728691)) (node (node (lf 118209782145159) (lf 117661971955796) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 53332555767885) (lf 3195139)) (node (lf 15100813465) (lf 106115691372719) (lf 1859683) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 7449747535) (lf 7584210991)) (node (node (lf 29138736029701) (lf 116558433779736) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849705) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 972865490711134344) (lf 138553766936676) (lf 972865490711134344) (lf 972865490711134344)) (lf 94905178124558541550665754) (lf 123709890928845) (lf 3211529)) (node (lf 29139809902597) (lf 141300197744817) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 1712209) (lf 62129722499121)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 8191327264458147414166) (lf 14020088513050138345532)) (node (lf 846764701211852940) (lf 68723839311917) (lf 6510338127) (lf 3490073)) (node (lf 125905692565637) (lf 125908377247941) (lf 127008828350631) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 745551) (lf 68727060930661)) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (lf 16040468655) (lf 6107603027) (lf 811059)) (node (node (lf 10268893319) (lf 123158187999296) (lf 10268893319) (lf 10268893319)) (lf 103915996995749) (lf 14967087323) (lf 17249050849)) (node (lf 35736342700049) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (lf 1333091880732508196) (lf 15906513101) (lf 139104127590573)) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (lf 62125695672361) (lf 1531274456545771540) (lf 2023607)) (node (node (lf 18143619768329) (lf 131955623329876) (lf 18143619768329) (lf 18143619768329)) (lf 135802505322663) (lf 105181121531399715726983244) (lf 3293443)) (node (lf 10805780625) (lf 12819292335) (lf 15436906723) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3506533) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 7449862223) (lf 7449731119)) (node (node (lf 10182836929063844724740) (lf 126454038577176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 106114751766697) (lf 52232641372183) (lf 8255135803)) (node (lf 1269907) (lf 12819325107) (lf 15101305037) (lf 3293453)) (node (lf 55528894341157) (lf 141300197630113) (lf 1044961022799544484) (lf 3211583))) (node (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 62128917192721) (lf 1657386792661942320)) (node (node (lf 14295408773) (lf 117659824472116) (lf 14295408773) (lf 14295408773)) (lf 11289668611578937106450) (lf 9076798001593970114710) (lf 141304224768189)) (node (lf 990895282450497676) (lf 106115557187765) (lf 123710025195735) (lf 3277083)) (node (lf 1026915284316102788) (lf 116561924366468) (lf 8781695141208057757862) (lf 3162439)))) (node (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 1794255) (lf 68727060930605)) (node (node (lf 97316511015049) (lf 3506557) (lf 97316511015049) (lf 97316511015049)) (lf 12819226767) (lf 6107586579) (lf 2023651)) (node (node (lf 118207768879239) (lf 138551351017536) (lf 118207768879239) (lf 118207768879239)) (lf 846776247694688404) (lf 14967070875) (lf 141304224555201)) (node (lf 1297071879269580816) (lf 35738356211759) (lf 123709890961569) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 13758931085) (lf 1080994217999302828)) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 121510599237843) (lf 17248887001)) (node (node (lf 1261025489527685128) (lf 126458199326806) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1107986125593821334) (lf 12839492372788973043788) (lf 3416479)) (node (lf 15100813457) (lf 35738356260897) (lf 55531981545509) (lf 3473717))) (node (node (node (lf 22541666164743) (lf 3424615) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 14027448463) (lf 132507191861423)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 1540282755446259734) (lf 138555311210682)) (node (lf 12550627475) (lf 16845856923) (lf 16980353237) (lf 3277077)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 1207006484530069517) (lf 3506545) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8707709976289488437388) (lf 123709085573265) (lf 141303419363505)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 123709622509721) (lf 1153060609606910140)) (node (lf 12819112087) (lf 139100906021045) (lf 15101321423) (lf 3326241)) (node (lf 56628003282983) (lf 47834057990151) (lf 132506789404901) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 127008023109831) (lf 15638257833)) (node (node (lf 11610988677) (lf 3506547) (lf 11610988677) (lf 11610988677)) (lf 4228243495) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 15101272217) (lf 7449862207)) (node (lf 855771900466610318) (lf 12953559213) (lf 53332690051153) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 7315529805) (lf 13429788191944442740780)) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 14430134419) (lf 2056371)) (node (node (lf 12282159239) (lf 1884262) (lf 12282159239) (lf 12282159239)) (lf 34638307581975) (lf 53332555817045) (lf 1157563658807279808)) (node (lf 1843361) (lf 11732417495893935570990) (lf 9445746397716005126304) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 1695823) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 990910679573217476) (lf 17181769944)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124083) (lf 139103053766869) (lf 3547567)) (node (lf 1351717) (lf 1441187619047604256) (lf 1603340847750348836) (lf 3424567))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 14966972559) (lf 62129856946257)) (node (node (lf 10268876933) (lf 123156577386536) (lf 10268876933) (lf 10268876933)) (lf 8855301943827497320616) (lf 118211661586583) (lf 1711436586065690684)) (node (lf 12684894357) (lf 68723570860085) (lf 6510338139) (lf 3408153)) (node (lf 125905424130181) (lf 55531042021381) (lf 128108608413863) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (lf 10847144912192706764806) (lf 126457663250566) (lf 16175145129)) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 1080987069898653840) (lf 1007699)) (node (node (lf 10268893331) (lf 1572928) (lf 10268893331) (lf 10268893331)) (lf 1387141674136125460) (lf 6241869907) (lf 210014103650366)) (node (lf 999903581619536014) (lf 139100905971885) (lf 1585320401457348688) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 7315628109) (lf 139104396091597)) (node (node (lf 82814444134824463330082835) (lf 83572547584016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446959) (lf 51132995624981) (lf 1126035161941164210)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 68725987057749) (lf 3227907)) (node (lf 12953329809) (lf 12953575607) (lf 6913040483) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 6375989319) (lf 62129856700463)) (node (node (lf 46730922074117) (lf 117657945423896) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783057) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 972865490711117960) (lf 131956831289446) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819341499) (lf 139103322218709) (lf 3227913)) (node (lf 55528894308389) (lf 141300197744801) (lf 130307497435301) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3309935) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 62128917192783) (lf 1657386792662171728)) (node (node (lf 117108257235077) (lf 105565196386356) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 9076798002144061571222) (lf 1711436585126035516)) (node (lf 990879889287708812) (lf 68723570810925) (lf 6376087639) (lf 3522841)) (node (lf 125906229436549) (lf 117111747289221) (lf 131407143297191) (lf 3260741)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 181425459019852) (lf 62129722662989)) (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 5704933395) (lf 679987)) (node (node (lf 12282175639) (lf 125357211287616) (lf 12282175639) (lf 12282175639)) (lf 103366241173668) (lf 14832853203) (lf 17249050817)) (node (lf 53328528744465) (lf 1564735) (lf 123710025212121) (lf 3506473))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333088032240467976) (lf 14027432077) (lf 130307497500845)) (node (node (lf 14161191059) (lf 1179664) (lf 14161191059) (lf 14161191059)) (lf 35737416605713) (lf 1531270608053633044) (lf 16577781975)) (node (node (lf 18143619751945) (lf 138552693194836) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 12839366271999406669900) (lf 3318163)) (node (lf 12953329817) (lf 864796144299327662) (lf 1876069) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 10182981044251920580612) (lf 131951596797976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 97318390276241) (lf 1540282755446358086) (lf 16980599003)) (node (lf 1532059) (lf 12819325083) (lf 16980386013) (lf 3391763)) (node (lf 55528894275589) (lf 869299194305052832) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 684626317392527492) (lf 3441009) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906218149) (lf 12396644407632502292496) (lf 1657386792527724592)) (node (node (lf 14295670933) (lf 123157382692916) (lf 14295670933) (lf 14295670933)) (lf 12282405043) (lf 123709622509781) (lf 139105067180221)) (node (lf 990895282853150860) (lf 12953559227) (lf 15101321435) (lf 3211553)) (node (lf 1026919682631049348) (lf 125358017388676) (lf 9076843046387410583718) (lf 3211591)))) (node (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 14631420108) (lf 68726792429645)) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (lf 16040583343) (lf 14430150867) (lf 2023635)) (node (node (lf 118209782161559) (lf 1736788) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 14698569883) (lf 17248952545)) (node (lf 1297089473536073744) (lf 4362592311) (lf 141302345441441) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 12013756563) (lf 125353990062096) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 119311307530437) (lf 140753999036632)) (node (node (lf 1261025489527668744) (lf 131955757547606) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1107989974220062870) (lf 12839492374438441812044) (lf 3449251)) (node (lf 15101075617) (lf 35738356162593) (lf 59930162274341) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 3457383) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 14966972615) (lf 131407143362735)) (node (node (lf 117108257235091) (lf 105564391079976) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 119311441748167) (lf 2072701)) (node (lf 10805797013) (lf 9224227824150620029082) (lf 16980353229) (lf 3277079)) (node (lf 95119098552453) (lf 1153027620231053472) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 9731940485) (lf 3539313) (lf 9731940485) (lf 9731940485)) (lf 1433647) (lf 132505178595473) (lf 141303419347121)) (node (node (lf 47830433718291) (lf 1490998) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 14564384921) (lf 1153060609606779068)) (node (lf 14966841505) (lf 16980091067) (lf 14967070935) (lf 3178789)) (node (lf 30239321546759) (lf 56630151012359) (lf 15638257893) (lf 3162443))))) (node (node (node (node (node (lf 141838207991812) (lf 3342667) (lf 141838207991812) (lf 141838207991812)) (lf 56628540137479) (lf 118211393151111) (lf 16175145189)) (node (node (lf 918828891648401540) (lf 3539315) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 1080987069898670284) (lf 9445818464106941382832)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 29140480991253) (lf 1008925627905638552) (lf 210014909087838)) (node (lf 999887088542466190) (lf 139101174472877) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 5436448781) (lf 139104396091621)) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 14698569875) (lf 1859795)) (node (node (lf 14429642887) (lf 1966192) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711974) (lf 68725987057755) (lf 3162371)) (node (lf 10805780625) (lf 106115691405495) (lf 9445746397715736690848) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 5436465223) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 990910679573217428) (lf 2056315)) (node (node (lf 972865490711134356) (lf 126459138850916) (lf 972865490711134356) (lf 972865490711134356)) (lf 8254890043) (lf 14832853205) (lf 3383707)) (node (lf 29140078370853) (lf 1441187618913386528) (lf 130307766132933) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 16040714383) (lf 62129856946225)) (node (node (lf 12147957909) (lf 125355600674856) (lf 12147957909) (lf 12147957909)) (lf 1466419) (lf 122609976533143) (lf 1711436586065559612)) (node (lf 14832279693) (lf 35738221977645) (lf 53332690001999) (lf 3424537)) (node (lf 99517413499013) (lf 1459212463857246212) (lf 131407143526599) (lf 3547567)))) (node (node (node (node (lf 9798992004) (lf 3293521) (lf 9798992004) (lf 9798992004)) (lf 10847144912193109417990) (lf 647245) (lf 1080992019110461608)) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 1728595) (lf 1007667)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 1387137825643986964) (lf 8255152219) (lf 1720442135247568958)) (node (lf 999903581216882830) (lf 16980091061) (lf 1585320401457348640) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 14027432133) (lf 139104396091565)) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 51132995510293) (lf 2023655)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 68725987057741) (lf 3252619)) (node (lf 15100813457) (lf 12953575599) (lf 194620404039779) (lf 3227955))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 7449731143) (lf 7449927759)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 1761367) (lf 1007707)) (node (node (lf 155037179535378) (lf 138553901154406) (lf 155037179535378) (lf 155037179535378)) (lf 12685107355) (lf 15101305045) (lf 3293449)) (node (lf 55528088969221) (lf 141300197728433) (lf 1062977070778040516) (lf 3178813))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 62128917192781) (lf 1657386792662171696)) (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 9076770979996205891734) (lf 141304224768237)) (node (lf 990895282853200020) (lf 11658630518499585720364) (lf 6376054863) (lf 3162395)) (node (lf 810742502202318980) (lf 125907840311429) (lf 9076870068535266394310) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1695949) (lf 62129722662957)) (node (node (lf 44532435656713) (lf 3441021) (lf 44532435656713) (lf 44532435656713)) (lf 11745419407) (lf 6107619411) (lf 1666398938913718322)) (node (node (lf 14429659287) (lf 126456722931776) (lf 14429659287) (lf 14429659287)) (lf 103366241173652) (lf 16846135515) (lf 141304224686305)) (node (lf 53330676293657) (lf 35738356244535) (lf 141302345490649) (lf 3522857))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 1333091880732508168) (lf 14832738501) (lf 139104127393965)) (node (node (lf 10403111059) (lf 116557896908816) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 12544200348022960848916) (lf 16577781943)) (node (node (lf 1261025489527685140) (lf 123159664394326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1107989974220161190) (lf 12839492374438441861204) (lf 3326211)) (node (lf 15100813465) (lf 1581121) (lf 59930162520133) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3359079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 14966989007) (lf 132507192058063)) (node (node (lf 10182981059645083369476) (lf 138548666662936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132503030833321) (lf 1540282755446358038) (lf 16980598971)) (node (lf 1794203) (lf 16845889723) (lf 139103053717709) (lf 3522835)) (node (lf 10773132750418941878276) (lf 1153027620231151792) (lf 1892455) (lf 3326271))) (node (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 12396716465226540220432) (lf 141303419363565)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 14564384981) (lf 141304224653533)) (node (lf 10805797015) (lf 139101174472891) (lf 123710025162959) (lf 3277089)) (node (lf 1368103) (lf 1630279) (lf 9076870068535266164902) (lf 3227975)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298439) (lf 1679437) (lf 68726792429613)) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14698586323) (lf 2023603)) (node (node (lf 12282159251) (lf 1753174) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 16846119067) (lf 17248952513)) (node (lf 1319065) (lf 4362592303) (lf 9445746397716005191888) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 14832738445) (lf 1135037413527748780)) (node (node (lf 14161240211) (lf 126453501706256) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 121510599237829) (lf 17181884648)) (node (node (lf 119307817394327) (lf 125359358771296) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 123709890978005) (lf 3457285)) (node (lf 106113677861009) (lf 11806208975238779502624) (lf 1603340847750594628) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 3506535) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 16040714439) (lf 131957436039342)) (node (node (lf 12147925139) (lf 1376296) (lf 12147925139) (lf 12147925139)) (lf 106114751733905) (lf 119311441748119) (lf 68727732019293)) (node (lf 10805797005) (lf 1548349) (lf 9298167940976811344076) (lf 3293463)) (node (lf 125905692598437) (lf 1153027620096835744) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (lf 3288719399) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 30238247673863) (lf 116560447045686) (lf 30238247673863) (lf 30238247673863)) (lf 837769598330101906) (lf 15101272277) (lf 1139548160517701820)) (node (lf 10403111055) (lf 106115557138605) (lf 14967038159) (lf 3227941)) (node (lf 56628540153895) (lf 56630687883271) (lf 128108608659625) (lf 3195211))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (lf 10846928735012546469894) (lf 127008023044231) (lf 132506789388457)) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (lf 7449600047) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (node (lf 10256632912558071889926) (lf 131953610063926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 33538661720085) (lf 1794139) (lf 210014909087806)) (node (lf 999903581619568790) (lf 16980123837) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 6241755205) (lf 132507057823949)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 981902380739747986) (lf 1859763)) (node (node (lf 14429905047) (lf 2064508) (lf 14429905047) (lf 14429905047)) (lf 1396149973036711958) (lf 68725718605909) (lf 3187075)) (node (lf 12953329817) (lf 12953575611) (lf 9445746396616225063072) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 6376005711) (lf 7584211023)) (node (node (lf 46732801122323) (lf 1245208) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 972894631594852500) (lf 1024123)) (node (node (lf 972861642219094152) (lf 131956697071716) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341811) (lf 16980353243) (lf 3178761)) (node (lf 55528357437477) (lf 106115691421873) (lf 130307766132901) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3211631) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 14295441557) (lf 131952670539816) (lf 14295441557) (lf 14295441557)) (lf 3691421747) (lf 9076798002144061571270) (lf 14020088513050138345532)) (node (lf 14832607381) (lf 68723839311925) (lf 6510338135) (lf 3473689)) (node (lf 125906229502117) (lf 1459221259950268420) (lf 131407143526567) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 745549) (lf 1941613)) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (lf 11879702671) (lf 5839167571) (lf 811091)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 6376087635) (lf 17249050865)) (node (lf 1318945) (lf 16980091053) (lf 1585320401457250336) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 14832771277) (lf 139104127590605)) (node (node (lf 10403094675) (lf 100065222246416) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 1531274456545771588) (lf 2023639)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 100617327796375) (lf 68725718556749) (lf 3260675)) (node (lf 15101075617) (lf 12819325111) (lf 15504023779) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (lf 163831125229612) (lf 5302181903) (lf 7449927727)) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849681) (lf 52232641470535) (lf 1007675)) (node (lf 155037179789339) (lf 16845873339) (lf 139103322218701) (lf 3326217)) (node (lf 29140078338053) (lf 141300197728417) (lf 1062977070778040484) (lf 3309885))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 53331750395921) (lf 13577312605488510795824)) (node (node (lf 12147925125) (lf 116560312827956) (lf 12147925125) (lf 12147925125)) (lf 3691405331) (lf 9076798002144061472918) (lf 141304224768221)) (node (lf 990895282853200012) (lf 11658900734477227950124) (lf 12913153249393756520526) (lf 3195163)) (node (lf 1026919682631073957) (lf 125908377182341) (lf 9076870068535266394278) (lf 3342661)))) (node (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 1794253) (lf 68727060930637)) (node (node (lf 97316511015053) (lf 3473789) (lf 97316511015053) (lf 97316511015053)) (lf 16040452263) (lf 5839151123) (lf 2056439)) (node (node (lf 100615582834823) (lf 131954281152576) (lf 100615582834823) (lf 100615582834823)) (lf 99517749035156) (lf 16846151899) (lf 141304224686273)) (node (lf 53330676293649) (lf 4362592315) (lf 141302345474265) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (lf 1333091880732491784) (lf 15906480325) (lf 1135039063399366860)) (node (node (lf 12013723795) (lf 117657408552976) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 1531274456545656852) (lf 16577650871)) (node (node (lf 1261021641035644936) (lf 125358687682646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1107989974220161174) (lf 12839492374438441861196) (lf 3350935)) (node (lf 12953329809) (lf 35738356260913) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 16040730831) (lf 132507192058031)) (node (node (lf 10268876947) (lf 98967321215016) (lf 10268876947) (lf 10268876947)) (lf 106114751766673) (lf 1540278906820018198) (lf 16846119099)) (node (lf 14698111123) (lf 12550824091) (lf 14832804045) (lf 3178773)) (node (lf 10773348923201055662084) (lf 1153027620231151776) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 756688309946753158) (lf 3482023) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218125) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 15101272279) (lf 1153060609606910172)) (node (lf 12819112091) (lf 12685107381) (lf 15101321431) (lf 3293473)) (node (lf 30239724216359) (lf 56630687948871) (lf 9076870067985174806694) (lf 3293511)))) (node (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 819750800968704134) (lf 5436448837) (lf 13429734148748914294828)) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 14295916691) (lf 2056419)) (node (node (lf 14429642899) (lf 1835104) (lf 14429642899) (lf 14429642899)) (lf 34638307680295) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 1319057) (lf 4228341815) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 15906480269) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91880723694654925561987088) (lf 121510599237781) (lf 17181884632)) (node (node (lf 119307817394325) (lf 126458870415456) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 139103322218715) (lf 3482023)) (node (lf 123708011454617) (lf 1441187619047702576) (lf 1603340847750594596) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3539303) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 13893165199) (lf 131407076245678)) (node (node (lf 14295408787) (lf 116559507521576) (lf 14295408787) (lf 14295408787)) (lf 132504104607913) (lf 122610110881991) (lf 68726792364093)) (node (lf 10403094669) (lf 35738222026805) (lf 1826911) (lf 3326231)) (node (lf 99517145063557) (lf 1613893) (lf 1612345298024710182) (lf 3473729))) (node (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (lf 4228259887) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 123709622493337) (lf 1153060608667254972)) (node (lf 12819062935) (lf 12953559221) (lf 1008928926708973774) (lf 3309861)) (node (lf 56627600613383) (lf 1468220762757849094) (lf 16175145191) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x253e1fb856509a5 0x324a8c5590df9 0x2556032895380d6 0xcce199869d0675) (w 0x1d9419dc8891075 0x14ac09a858d12af 0xe2418d4959819a 0xcda4adc0ef03ca)) (q (w 0x77c18d495d85e6 0x1b1c384495f81de 0x258e24784d492c3 0x212a4b2c68b0e11) (w 0x25a643889679126 0x1d843a2881d09b1 0x334185496b8272 0xc524b7c2e712db))) (q (q (w 0x227c40e497186fe 0x25d644f87be92e7 0x4d419389778ec2 0x22424bcc0cd05ce) (w 0x25f641c897b9126 0x26062c6897f8dc2 0x124c1c61b0a5a 0xc924c2c05900ba)) (q (w 0x75c12783a103ee 0x1c9c396877b0f36 0x261e00287250e56 0x262634e86a70bdd) (w 0x1c1a4c5c1010269 0x25cc3b0498d8c82 0xc9a4c8c4d5131f 0x1f1c38489938d1a)))) (q (q (q (w 0x209439d87411146 0x1a4c26a49959042 0x266606f800c932f 0x266e26184c5005e) (w 0x267637b86a10989 0x324cfc48f0961 0x102a4d0c0d901d2 0x268e27484eb0d66)) (q (w 0x223c4d2c89f1139 0x42c088800c934f 0x13a434d84ee9353 0x13be4bd887089d3) (w 0x1c324d5c66b0dc2 0x227438549ad8d12 0x228438549af8e8a 0x1c4c38889109363))) (q (q (w 0x250c38f89189367 0x1a5c37b49439366 0x26d60d481489367 0x26de1d383ad04ad) (w 0x1c324dcc1a70291 0x16ac2ed470d8d8a 0x26f6280891a9377 0x140c48f49bf918e)) (q (w 0x20424e1c8c71383 0x271e40e89c5913e 0x1f6a4d6c9ad0bb5 0x22343fe49c99126) (w 0x273644f88369397 0x27462c789cf913a 0x21f63a2887d0d29 0x1f643a2889d0e11))))) (q (q (q (q (w 0x275644487b693a7 0x24424ebc8370b1d 0x27660a481a91372 0x276e42d88771045) (w 0x204a4eec9750f65 0x278641c89df9126 0x134c4e6c9cd1039 0x27964d7883693c7)) (q (w 0x20fa4f3c7450f65 0x27ae3f089e99082 0x27243da49ed8b1e 0x27c6363870493df) (w 0x20524f9c0110619 0x1eec18649f59112 0x1c124fbc8190e82 0x1d0445349f98d16))) (q (q (w 0x1ce441c859093f7 0x1b1c38349fd9026 0x28063ed83c493ff 0x95a501c9ed0789) (w 0xe6c3844a0583b2 0x152504c6c7140f 0x227c3ec4a0b842e 0x1dbe446876e941b)) (q (w 0x22743a287d90785 0x284644f888e941f 0xc94509c9750fb1 0x1f744ea830e942b) (w 0x1a7418a43bd877a 0x28660ce8140942f 0xf0a50dc2d104ad 0xb7c1ee4a1d8736)))) (q (q (q (w 0x28860ce8184943f 0xc32511c7bf0649 0x3b44764a2585ce 0x21ba514c91b144f) (w 0x28b642a8a2b913e 0x1d72517c6250dfd 0x20d440147338e66 0x1d7612784130f3e)) (q (w 0x2474518c6af0d7d 0x28d635886be9467 0x3251bc2f70629 0xe0437d4a3981c2) (w 0x14841ae86fa9477 0x93c39b87a0947b 0x28fe24d84c48f43 0x152520c96509a5))) (q (q (w 0x1a442e04a438426 0x291e1c686fa948b 0x1c2a524c6d504ad 0x15642624a4b8c82) (w 0x293e2ab841a949b 0xbcc18a4a518a8a 0x1d7e39b875e94a7 0x1ed252ac26704ad)) (q (w 0x18ac37f4a579126 0x21043dd4a598ab6 0x27dc2594a5b9032 0x247252fc2e714bb) (w 0x21dc40b4a6189f6 0x17042598a63909e 0x85435a85f494cb 0x29a61c6831494cf)))))) (q (q (q (q (q (w 0x29a2535c20f0665 0x283444e4a6d85e6 0x283e507870a941b 0x12da537c9ef0789) (w 0x210440c49fd93fa 0x29ce29588d494e3 0x1bfa53ac6a909d9 0x15dc2744a778c1e)) (q (w 0x29ee44f885494f3 0x1b343844a7d9092 0x1a6c354833894ff 0x2a0e34687089503) (w 0x1672542c0d70019 0x151c20d4a878a9e 0x2a2e34984b29513 0x22723cfc79f049d))) (q (q (w 0x2a363388a2b9456 0x28ac3834a8f8e16 0x2a4e10b82469523 0x106a54ac553148d) (w 0x55c28f4a97886a 0x1a341864157894a 0x1ce444e87b50e12 0x12963ec87db0e8a)) (q (w 0x2a6616881d90491 0x91a54dc96509a9 0x3940a54a9d858a 0x1adc19c4a9f8366) (w 0x45c086800c9543 0x6cc1c383dc821b 0x2a96201891c9547 0x2252553ca130781)))) (q (q (q (w 0x29444cd49d593aa 0x2aae44488949553 0xc3c4eac9d50dc9 0x28e607a8a38955b) (w 0x72c15c8a6f061d 0x2ac61cd83c0955f 0xc2a559c0db0019 0x38c5424ab593de)) (q (w 0x2ae636386e4956f 0x2aee12a85170db1 0x223a55ec63d0d01 0x1b941928abf92ea) (w 0x2aa2560c6c70736 0x157c5034ac38936 0xc9407b868d1346 0x1d143df889d0656))) (q (q (w 0x268e1cd83c30fb2 0x1efc562c39b0649 0x2b263d98ac78e8a 0x2b2e149828b07a5) (w 0x2a9e1cd8aa70649 0xf044e4c9c91121 0x1ed4449878c959b 0xae41848231159f)) (q (w 0x6cc5654ad18396 0x2b56071814a95a7 0x2b5e3c788890fb9 0x15fa56cc4370c75) (w 0x60c22d85198a32 0x2b1c3ec4adb8316 0xf1256eca1d158f 0x1b5c3554ab5956a))))) (q (q (q (q (w 0x2b863a1889a95bf 0x134a571c9d50611 0x1d1440e8ae58ace 0x2ba6056800c95cf) (w 0x194c20989cb10cd 0x2902576c39d15d7 0x1cec3a088a3104a 0x159c19287c30f8e)) (q (w 0x22244104aef8736 0x2bce26988a315e3 0x2bbc3468693140e 0x67c0c54aef8ace) (w 0x1f2457086e295eb 0x1f0e44487c295c3 0x1c241928af79146 0x2bee443872a95f3))) (q (q (w 0x17342e882730c75 0x9b4139824895fb 0x1b643554aff8c76 0x2c0e1c582569603) (w 0x21cc582c8890f1d 0x2c0e1bc8b02960f 0x2bec3ff4b09862a 0x194a57dc413000a)) (q (w 0x1b1c4b08705073a 0x2c3600d82329617 0x1aac19b83550db1 0x25fc2c54b0f85f6) (w 0x2c4630b852d12ff 0x2c4e39c88910dc9 0x2bf258ac97d0dc9 0xb9c1844b1787de)))) (q (q (q (w 0x2c6e44387fe9633 0xc5a58ec6890b7d 0x2b9c4084b1f85e6 0x2c8e2a3851e9643) (w 0x2c8a511c7451445 0x18bc2e74b2382aa 0x2c9e36a86aa964b 0xc92594c35d0629)) (q (w 0xb9c1924b2b8d22 0x2cbe03f809e965b 0x2cc61bd838f04ad 0x1102544c55b1511) (w 0x95c0068635005e 0x5540a980af0836 0x2a24598817302de 0x3436981568883))) (q (q (w 0x110403f807b0836 0xb413c41579512 0x1b540578257001a 0x26c37e817302de) (w 0x55c24284310866 0x2a2414a80931662 0x2be0e585c08137 0xeca0abc9cf0e11)) (q (w 0x10ce0c5818506a6 0x2b62220c7370e69 0x9242e8826d0cf6 0xc4a39ac1e10b9e) (w 0x95c17a86ab069e 0xc9239bc24905aa 0x16f256cc4af0d26 0x204c42584af0d1e))))))) (q (q (q (q (q (q (w 0x9bc12b484b8e72 0x257418b8315075e 0x3740064b3385e6 0xc5459bc0ef166b) (w 0xbe43554b3985e6 0x16041da87229677 0x2cfe27086c0967b 0x27a42c54b418316)) (q (w 0x223a5a2c8a71687 0x198c3824b4792e6 0x223c451858b0dc2 0x20843a2873b106e) (w 0x20925a4c4d3103a 0x2d363e38b4b9082 0x3451bc0dd146d 0x1b143844b4f92be))) (q (q (w 0x72c1184b518726 0x2d5617c825696a7 0x25825abc0ef14d9 0x228c2c686e50772) (w 0x1d1439d8837111e 0x123c269881d1042 0x1b82410c52b0d8e 0xe6c5964b598d8e)) (q (w 0x106c31a825696b7 0x1bfc37d86d30daa 0x2d025aeca891662 0x72c2e14b418342) (w 0x25f64be859096bf 0xf025b0c3a507ad 0x16325b1c58d13d6 0x184448349e393c6)))) (q (q (q (w 0x123c2694b659206 0x2da64f783c096cf 0x1efc5964b6b8616 0x16325b6c88f0e8a) (w 0x13d435d4b6f962a 0x2dce15c83c296e3 0xf145bac9c90dc5 0x2d341944b7786ce)) (q (w 0x40417384d916f3 0x23ea5bec56716f7 0x2e064858b7f95de 0x1b8a5c1c1f507ea) (w 0x19943714b858c32 0x23e45bd88ea970f 0x1d0c3b54b7b96fe 0xa541498b408ed7))) (q (q (w 0x2dfe1c189b69683 0x2e260d083dd07b6 0x1af25c5c4710b1d 0x2e3e2f18b8d8d5a) (w 0x12dc5c8c9f51129 0x174430783df0dc2 0x1a2c2584b938b9e 0x1d0444a88190dca)) (q (w 0x2e563db87bb0e76 0x1cb45cbc79b049d 0x3f45ccc0050e56 0x23ec5b683290742) (w 0xc341b583630036 0x12c434984930616 0x1efc3db8815096e 0x223c44a87450e76))))) (q (q (q (q (w 0x1cac0024b6d819a 0xd744b74b9b8e5a 0x1cec40a84b0973b 0xc2c44a8693173f) (w 0x4ea5d0cb950dca 0x2c842584ba38ec6 0xa2c1ea4b21891e 0x1a4c2584ba58526)) (q (w 0x1a14218863c974f 0x94c36c46858cfe 0x2eae0a981869753 0x2eb649086111249) (w 0x24940ca839b16e5 0x2dce46e890b11f6 0x2b625d7c05f0271 0x1d1439d87bf102a))) (q (q (w 0xfc256cc88f112a 0x173c3408031085a 0x2b7e2508ade9763 0x18a431382570836) (w 0x2ed601881ec9767 0x2ede06683671741 0x21b25dcc52b11da 0x183c340486d8f42)) (q (w 0x16443708bbb88d2 0x1cec41c8895177b 0x14ac40988150e72 0x20dc4478bbc977f) (w 0x22343944bc18a56 0x15a4329800510ce 0xcac503870701fa 0x2f1621486e09787)))) (q (q (q (w 0x1ffc39c84131122 0x158c1e1872d0fb6 0x1c2414086510e56 0x22745e180050e0e) (w 0x2f0425887450196 0x65429586c7177e 0xcac07c80fd0cc2 0x2ca2328c3250d26)) (q (w 0x23b425886e50182 0x1f6c39c88131122 0x1a4c32882a10786 0x6540fa832505ca) (w 0x160436d83b50e46 0x1946363852b176e 0x1f645e082a10785 0x2f0e10a88dc9653))) (q (q (w 0x187c2dd88fb0462 0x104c3fd872710c2 0xda421485630ad2 0x20fc37286e10b1a) (w 0x1cec3a088910f1e 0x1f6c3ee87e10e72 0x14ac36381f50786 0x224441f8bbc978f)) (q (w 0x1f6c3f087390e82 0xb459a483f8a56 0x23b459c88fa966b 0xa8441f83c106ba) (w 0x1d143df8651178e 0x19840ca85d51652 0x160436d83b50e46 0x1946363852b176e)))))) (q (q (q (q (q (w 0x86441fcb55066d 0x23ec59f895c9653 0x19441c9839b11da 0x178c02986ad176e) (w 0x194629586c70bd6 0x2eca59ccbc311f5 0x18a410c8b29065a 0x2ec65d885cc967f)) (q (w 0x2ec41458239043d 0x2b64370860f0b9e 0x14c0fa88fb0736 0x1b1c2f485eb0bc6) (w 0xed4391852b0952 0x2c3a56cc5810db6 0xc400683f1082e 0x2cfc587c5cd0b9e))) (q (q (w 0x1b0427084db15b2 0x17a42f180530d5a 0xed439184a90806 0x2b6632885810db6) (w 0xd7459fca5311d9 0x20e439c88910dca 0x12dc23480cd0b22 0x2ec62958bbf0d02)) (q (w 0x1aac4ae835504ad 0x12da0f7c1ef05e6 0x14ac5df8bb10182 0x7be13381ee9763) (w 0x23b25d9c2f30625 0x1cec44a86e506ce 0x2ef629584b7102a 0x23b219dc33b0f1d)))) (q (q (q (w 0x2ecc5de8bc3819a 0xd543554bbd84d2 0x95c59482f9178f 0x7bc5de8bc98432) (w 0x1ab427084db1762 0x6542f485eb0bc6 0x1e520f7c219042a 0x2ec611a87958e86)) (q (w 0xc943e4c7430f91 0x2ee63638bb8977b 0x8e611c823b0e6d 0xc544af82f70019) (w 0x2244372835d0477 0x3042c888390e72 0x2efc34084b708d2 0x1b1c108852b0472))) (q (q (w 0x2b1447d4239832a 0x12bc3a286930f7e 0x87c1458bbf1782 0x1b0426d81ef0472) (w 0x14c0fa86ad1772 0x1b1c2f485eb0bc6 0xed439181950a56 0x2b6432885810db6)) (q (w 0x8e6108825683df 0x2cca39bc5bd1205 0x1b0427087370432 0x23d239bc5e30d5a) (w 0x2b1439b8bb98b7a 0x1a4c06087bf109a 0x12dc3a2873b0d1e 0x2efc5e08895095e))))) (q (q (q (q (w 0x7bc307867b0dc2 0x1c8c3288ad9176e 0x7d42c083b5032a 0x1b6c46385eb0bc6) (w 0x7be29586c7171e 0x213425b80cd1771 0x1b8444a873b102a 0x184438e88f68ca3)) (q (w 0x239a33dc8f511d6 0x2bc46d4737815e 0x248430887370e3a 0x12dc40b873f109e) (w 0x1946328867b019a 0x2f241398bc31725 0x194436084e1161e 0x14c356848d0d1e))) (q (q (w 0x1b1c36d85e90bc6 0x2c3a39bc2150952 0x1cfe36084e109b6 0x33418685b71241) (w 0x1cfc328867b0d22 0x22543dd86e10c1e 0x205440c873b0e82 0x14c3568737095e)) (q (w 0x1b1c36d85e90bc6 0x1c1a328c2150952 0xa8433283d30726 0xc340e589208cf7) (w 0x1edc40a84b10d26 0x2eb437088950e76 0x2ce4066890b0e3a 0x1cde29586c711da)))) (q (q (q (w 0x9cc27084db1791 0x1cdc2e685d10d82 0x1ab418e865107be 0x194629585e90bc6) (w 0x289239bc15302dd 0x54c12b4741819a 0x23ec3a088ec91b7 0x1b8444a873b0f6e)) (q (w 0x17342e8860f0386 0x1ef23dbc52b0d8e 0x206c3a087438e86 0x3345c984b70386) (w 0xf7c29586c711da 0x24823dbc8fb0f6e 0x2db437048f587c6 0x7d449089250c22))) (q (q (w 0x242c295871d0d8e 0x178c32887b711da 0x1c7448546518bd2 0x2e3c32888c68f6f) (w 0x79c5d9465183de 0x2b6621b83f0944b 0x173c2e88b0f804a 0x87a5b6c1e10e6a)) (q (w 0x1aac36c82550e7e 0xfc425182f7082e 0x17342e78031001a 0x47c0c6473f80a6) (w 0xa4c55d86d90a3a 0x1b6c10f8255052a 0x14740908bc88a3b 0x3425182f70d56)))))))) (q (q (q (q (q (q (q (w 0x1ab42e881e703d6 0x9443db863a8a3b 0x12dc0608b1f043e 0x14741ef85cb086e) (w 0x1b8444a873b102a 0x178c029860f16da 0x14ac36d84a90bd2 0x19440f786c7171e)) (q (w 0x173c0f0873e8a3b 0x178c35686510a3a 0x147636d84a90bd2 0x1cfe3468b950615) (w 0x2aee5db8367019a 0x2db63708b910961 0x223c258868b0dc1 0x1a4c5b64b959022))) (q (q (w 0x2eb43704bb78d1a 0x205439d88951773 0x63c09d4bbf8a56 0xdfc5d9821f1596) (w 0x2f0e3ff84129783 0x19b439586470e5a 0x70c5e0822d130a 0x1d8c438884d0b7e)) (q (w 0x224444a87390e76 0x24945d683e10dc2 0x160436d87231242 0x124c248868f096e) (w 0x14ac3638bbf0962 0xdfc5a74bbf91ba 0xdc61b88256969f 0x1edc3918b4f177d)))) (q (q (q (w 0x14c2c081ef0ca2 0x14745c786db118e 0xbcc5a0821e8a3b 0x137c1bf8b4f062a) (w 0x14c2c087230d82 0xddc12b4b418db6 0x2efe11d8b4f8712 0x1edc5a04bc18422)) (q (w 0x178c35681ef0ca2 0x7be28e80c1171e 0x1b9228ec9c90dd5 0x204c44884af0d16) (w 0x21dc43a46518e72 0x19cc5a0c83d10eb 0x1a8c18c4bcb8b22 0x224c3b14bcd948e))) (q (q (w 0xc41f84bcf8f6a 0x2f4e15c8b5297a3 0x237449288ed1242 0x204c545830c97ab) (w 0xae44d14bd78f6a 0x268e46e892511f6 0x2dca5ecc19f0139 0xb94563c8fb158e)) (q (w 0x1bb413986ab1792 0x242a5edc90b03ea 0x2b3c5ea4ac7958e 0x23b40f480cd061a) (w 0x2f2417d82f3001a 0x70c0fa82e5158e 0x1e3c1184bdd9216 0xe4c1e187dd0e76))))) (q (q (q (q (w 0x70c0fa86ad066e 0x2f7e48588dd0572 0x12cc0f883df0b99 0x204c18a80c1005a) (w 0x1a4c173873911da 0x2dcc56382510fb6 0x1bc45ef821f11f6 0x6545ed8bdd0d56)) (q (w 0x1c4c0fa86ad1216 0xb418a4bdb8e1e 0x138426d8bda97bb 0x231c5c786ad0d82) (w 0x2f6e02985e30bd2 0x24925efc26f0629 0x2f6e5c7870f17b6 0x76417b8b2704ad))) (q (q (w 0xb9c5648740964f 0x7d448588fb11da 0x1ab40068b2717c3 0x8540e185e900a6) (w 0x77c5f04b278422 0x136c5ed8215164e 0x70c5c787130d82 0x2c9e46385e30d5a)) (q (w 0x24925edc0cd0619 0x8445ae8be18e1e 0x1c4c35e4be38806 0xc4c37886aa97cb) (w 0x344ad825697cf 0x14c5f382f705ea 0x2fae04d843297d3 0x2faa5f6c581031e)))) (q (q (q (w 0x19842c08093033e 0xd440c64beb80a6 0x2fbe36a86ab06ae 0x9e205dc0bb05f9) (w 0x106c45982d30102 0x1aac37686f10da6 0xecc12b818d0176 0x8445f48beb17de)) (q (w 0x23b2040c5e9042a 0xaf447d8add05ce 0x2fa45f6890b0102 0x1b0426f84e109b6) (w 0x100c2f4805303ea 0x178c5f28211042a 0x18a040c6610d5a 0x1439287270e8e))) (q (q (w 0x1bc63468a068767 0x1d143df889d158a 0x2fae23888b297d3 0x2d745f18b270101) (w 0xf0a040c4030422 0x1cac4c24b5d8fba 0x104c3ff82350e5a 0x1c2420e85630ad2)) (q (w 0x1b4c44e878f0836 0x1f7435587450e76 0xb9434682ef0fb2 0x23ec5638b730736) (w 0x237448582b90cc2 0x2b1e31885ce8fff 0xf7c03b80330019 0x67c0ae815102b6)))))) (q (q (q (q (q (w 0x72c3c6873917ae 0x2b1c066892117aa 0x86412b895d11da 0x7d43568bef0ffe) (w 0x62c46e890b0cc2 0x136c3604077831a 0x100c2f4805300ee 0x231c0408be5164e)) (q (w 0x26a03bc6ad0bc6 0x1dc14a8093033e 0x198420180530b02 0x138c09389a280ef) (w 0x26e02981f509c2 0x136c5638be717a9 0x1af436082570f1e 0x1f7419683af0e76))) (q (q (w 0xe4c14983c3043e 0x1b020adc05303ea 0x26c0ad807709be 0x198459384030bd2) (w 0x2f9448582b9032a 0x237435685e3118e 0x1c3c35e40778102 0x178c35689250103)) (q (w 0x56e5418ac48137 0x57619589770271 0x1d8a03bc0770135 0x138e259809b93be) (w 0x1c9639387250009 0x1de0f78077124d 0x7be39c88130961 0xc52393cacb043d)))) (q (q (q (w 0xbcc5a78bb3166a 0x21dc3c8473b8432 0x135a3c8c7670f1f 0x4044c587ff931e) (w 0x27ec3824813891e 0x123c57249a3904a 0x2c9e28286c093f7 0x208259acb7909ad)) (q (w 0x3dc26c48218ace 0x2f5e3a18bda97ab 0x2f8e258809b0269 0x178c2c086ad164d) (w 0x87a03bc0770952 0x224455c4b27977e 0x2ac43ed8bbf8e72 0x2f9607e81389563))) (q (q (w 0xe8a5f3c1ab07a5 0x55420d47d18fa2 0x1d96444876497db 0x2fc609a8bef8fba) (w 0x21b24f1c56713c5 0x1c241438653072e 0x2bd44594bf38e0a 0xc325fac45f08b6)) (q (w 0x3240e4813b179e 0x1cb43958005130a 0x654476824f0f36 0x1cb62ac86fe8e57) (w 0x24723cdcaef11f9 0x2fde48d898589ea 0x246a5fcc2e70651 0x159c48e407780ee))))) (q (q (q (q (w 0x30429084c497f7 0x150e2a1841a97fb 0x2ffe26384c5086a 0x130c2a1c5550a85) (w 0x2ffc056800d005e 0x100c27a849b09d6 0x157c5fd80530d5a 0xe5c1ce872a9803)) (q (w 0x227457289650d26 0x300e07f80fb103a 0x163c1c9847117e9 0x2fd63ec88370786) (w 0x123460182591791 0x1d1440e8ae509b2 0x6542f483f517ea 0x2fd610a88dd0572))) (q (q (w 0xe5c1ce83650e55 0xf1402c80c30606 0x1f6409c81350786 0x136440e87450ec2) (w 0x237415c8bf501ee 0x8541fa819511da 0x242a395c0530812 0x1cac4924bf58e26)) (q (w 0x1ab427a891d17ea 0x2e3c03b8c010e1e 0x178c35686c1118e 0x300e333858e8e57) (w 0x15644cd849b1239 0x7d41fa8b7b00a6 0x1c4c39580771802 0x24724cdc8c7171e)))) (q (q (q (w 0x2dee1fa88fb15de 0x23e44758b7d121d 0x1cac4cd84f516f6 0x1c4c46381f507ea) (w 0x8ea395c077171e 0x2ffa4cdc2111606 0x2c0e20484f50936 0x2c2610f82f31611)) (q (w 0x247458482191701 0x7d41fa8b030806 0x1cac0298a390e26 0x2c0e1128b8f00ee) (w 0x28e4581899b11b9 0x1cae02980770e56 0x266e0298a391781 0x163239dc73b043d))) (q (q (w 0xfbc2e84b03906e 0x1a041bf87229613 0x345848b818c7a 0x28e42c0831705ee) (w 0x1af42048453082a 0x340f58b809473 0x114c20a86ab093e 0x28e418886bd0812)) (q (w 0x1cac2c082510516 0x14c2f185eb0bd2 0x1a4c26b4a398d5a 0x1cac36c8a389703) (w 0x14c204841904aa 0x100c27a8ac29473 0x28e60298a391587 0x2a92561c0531585))))))) (q (q (q (q (q (q (w 0x2e0e02984091706 0x2e0a5e0c0310019 0x2af25c1cac30432 0xbdc006872303d6) (w 0x2af635e83150636 0x2e0c5ffc1a107a5 0x28e6149828b1472 0x1cea5c1cbef0271)) (q (w 0x1cee029899b1472 0x1da4cdc5670b19 0x32409d473b8e76 0x1b8c1508bba9473) (w 0x20dc44783c50b1e 0x1efc1944bbb8fb2 0x14c55447458e8a 0x1da554c49b09ea))) (q (q (w 0x14c2044ac39586 0x30160a8816c9803 0x2b0c5be8aa51801 0x23ec1fa81f5118e) (w 0x2df603e80a09587 0xc2c603c68d0dc9 0x1ce639c87b51122 0x30023b6c88b0ed9)) (q (w 0xb5c05047b59552 0x54c00682570106 0xeac56d8189023a 0x116c229845f1166) (w 0x5ca554c0530812 0x3c412b83830106 0x4740c4800d02a6 0x30261d58ada9803)))) (q (q (q (w 0x300436c84b90d55 0x6246048153065e 0x10642c0818f0756 0x14c204845b08be) (w 0x13644e6858e8973 0x2aa423885671803 0x3dc10c83f5154a 0x14c204845f1812)) (q (w 0x12e40d089250b02 0x1ab438e86c109ea 0x1dc39585e90bc6 0x28225ccac30432) (w 0x12e44854aa985b6 0x2b0e1f784ca8973 0x2f22604c72b124d 0x325d4c6a11752))) (q (q (w 0x159c4704bc9817e 0x30362b38aa49817 0x231c0ca88390b1a 0x2efe6048367177e) (w 0x303e24f82fb0d55 0x227c433889d1615 0x1b1c3fe8bbb111a 0x110c2ea8c0d0826)) (q (w 0x14b42928b3d0cc2 0x178c6048367177e 0x231c0ca872b0bd6 0x219e0a880be8e57) (w 0x1cac4764b0b81be 0x12e4476472b8e76 0x1ed45c7873b0e56 0x20dc4cd407780ee))))) (q (q (q (q (w 0x1b9e36386e68973 0x274051807f0909 0x1cee4f585908e57 0x129a3dac1b10145) (w 0x15740b6499b817a 0x160436a834f06b2 0x210442885c2967b 0x2eee27d86c0971f)) (q (w 0x2efe03b85e30d5a 0x1da604c4a70d55 0x20c12b4c0d833a 0x50419786ab167a) (w 0x2b6a013c01f004e 0x1bbc355832d065e 0x14c5988ab702e6 0x242538c0d004e))) (q (q (w 0x249c20a845f0b02 0x2efc02984090832 0x1ab42f4821900ee 0x340a88a20804f) (w 0x117c22d8027021a 0x1dc5df80530812 0x9e2f186ad0d7a 0x9c377c5010d81)) (q (w 0x9e03b85e30d5a 0x2c9459ecbb50b99 0xfc42e84b258c5e 0x1aac17e800903da) (w 0x3036592841b0da6 0x2c9460684a10835 0x303644f878a964b 0x7d45bd47bf8f7e)))) (q (q (q (w 0x1af2013cbbf004e 0x1ab40138b7b97ea 0xc22013c9270bc6 0x18443704b6996d2) (w 0x5441968c089823 0x2ea40ce8a2115b6 0x266c3554ba988be 0x6141a980bb0db2)) (q (w 0x6740c540bb95b6 0x266e22d840886a7 0x2ea2436c86d0ca5 0x13ec204841908b6) (w 0x14c35686ef0d82 0x1dc2c085e90bc6 0x2ea5d4c0270db6 0x102420c845f033a))) (q (q (w 0x14c37786c109f6 0x102205dc2ff0b02 0x2ec22d80531776 0x17a42f186ad1752) (w 0x2ee01386db00ee 0x1bba5d4c49b09d5 0x302603b85e30d5a 0x1aaa580c2fd1601)) (q (w 0x2f1a1abc35906ae 0x2c041ab818906a2 0x117c089810b094e 0x13ec09e84090832) (w 0x14c3568c090d82 0x1b6c03b85e90bc6 0x4f605d82ff004e 0x4f402984e51335)))))) (q (q (q (q (q (w 0xdac37140bb8176 0x272c419413d8c32 0xd341c843518826 0xd6615b83c4869b) (w 0x30421c8cb4d09ad 0xfd441044e59132 0x1dc37788ef004e 0x2efc47886ad0bc6)) (q (w 0x159c5a448338176 0x23ac38e88f70d8e 0x23bc295848f1066 0x2ec01383f511e2) (w 0x178c03b86ef177e 0x2b2c59340bb8d5a 0x1c9c485483386fe 0xd7411d831505e6))) (q (q (w 0x63c44f888f0dca 0x1b1c57289e3103a 0x14c4d083f5091e 0x69c41947278a56) (w 0xdc2419c0531342 0x86418a837186fa 0x1c9c487883305e6 0x2efc03b80bb1342)) (q (w 0x87a393c02700a6 0x8ec18a82f315a6 0x24341bf80531342 0x178c05d86ef0e4e) (w 0x1e6a393c0770d5a 0xfd45a781f50432 0x1bbc5df89290e4e 0x1dc35685e30176)))) (q (q (q (w 0x7941458abc8f37 0xbdc179800d043e 0x79611d831b062a 0x12bc2478ac111fd) (w 0x22541ef8889102a 0x183c31e86eb0ba2 0xb9418887230d02 0x8ee1ae83b50db6)) (q (w 0x123c26b80f71431 0x2244449881f14c2 0x1aac01186c50dca 0x1b04377800d094e) (w 0xc464d083170a56 0x1aac05e80b90319 0x86411d83110db2 0x94412a828b0526))) (q (q (w 0x10642f483f503ea 0x1e6c295835d08be 0x114c39383b503ca 0x2efc204841508b6) (w 0x1b6c05d80771342 0x14c2f185eb0b02 0x7945a780270d5a 0x10542298727076a)) (q (w 0x2efc05d89a10812 0x17ac2f180530d5a 0x9c36d80770b02 0xdcc1c18256804f) (w 0x1c14515866c80ef 0x79632482a70177 0x1aea11dc113066d 0x9c5c643118a02))))) (q (q (q (q (w 0x277418540278bc6 0xf0c509832a8c7b 0x1c9e21b85ce8d03 0x167a3cdc3df0995) (w 0x2e44257481588a6 0x224658382349067 0x131a478cbf10789 0x1a442df48f78936)) (q (w 0x21344d0c30d1337 0x22543f288890f7a 0x13d436047bd9136 0x284e20185049397) (w 0x176a548ca910cd9 0xb2c1b84abd8d1e 0xc4a569c3db07ae 0x1a74580c6f90b8e))) (q (q (w 0x2c9e36186bf0d2e 0xc4a518c4f71461 0x9b437c86a304ce 0xbcc5ee8bb29693) (w 0x2f1e3208704977f 0x228a546ca8d0e09 0x13f435f4bdd9112 0x304e38d86bc9813)) (q (w 0x17ca60ac6ad0bfe 0x305e35685fb0b5e 0x30661d283a904ad 0x2132518c71f1461) (w 0x306e3718aab9556 0x139a60ec57509cd 0x3260fc4a10ae2 0x1a243704c218242)))) (q (q (q (w 0x2076606881c9847 0x271e4b189c70961 0x2172612c05f1165 0x209641285e11082) (w 0x17743718a1110a9 0x135a508c5ab0c22 0xc4a613c5e113b6 0x30a612982f503e2)) (q (w 0xce2615c1bb07b9 0x1972616c05100a6 0x193c3ae4c2f88ba 0x1a3c2ef4c318c9a) (w 0x30d62d785ee9867 0x2164336888910e5 0xe842b5875c90e7 0x111c2118619073e))) (q (q (w 0x19c433687070e0a 0x227c444886f1146 0x7f42f0885510b2 0x177244fc6410d8e) (w 0x2842439c61110e6 0x21ca508c6c70c82 0xc5a439c5ab0c82 0x30de074814b0046)) (q (w 0x176a61cc9690cd9 0xea403b4c3b8c82 0x2d8261ec3db07ba 0xb64166825700ee) (w 0x19043364b61987a 0x190441284d2987f 0x310634485da904b 0x186c25a8b910dd1))))))))) (q (q (q (q (q (q (q (q (w 0x222442644b587c2 0x213653185bc8dd3 0x1be24f3c9e71139 0x2f7442c4c438c1e) (w 0x22764e2889c97bb 0x26da4e2c6c71519 0x2a361eb83dd05b2 0x169242dc87710b5)) (q (w 0x15d42d24c458aee 0x15442d34c4788ee 0x15c42a085a09893 0x215660688549897) (w 0x2062606c6110dc5 0xce240cc611171e 0x213a2f1c4ed0bc6 0x840a2484f90ee))) (q (q (w 0x17ec3604b8f8292 0x1b0a627c6ad189b 0x314e38d8c518bfe 0xf6a62ac0e50635) (w 0xdc44db8c578516 0xb5c4db4c5986fa 0xa7a62dc3d707ba 0x31644db82cb0116)) (q (w 0xa7e62d837d06e2 0x1bec62cc6a30629 0x12bc25985210182 0x1a8c62185c298bb) (w 0x317e18d83150386 0x135a630c2190669 0x154c37d4c339866 0x31961d2825698c7)))) (q (q (q (w 0x2ea2633c15306b5 0x8c18d4ba989e6 0x189437c4c698042 0x24c4320892e98d7) (w 0x24bc247893898db 0x31c638c8a9498df 0x17ca52ac28d14a9 0xbd452a4c738092)) (q (w 0x31d61ee83150636 0x131a63bc55f0315 0x13bc3394c7981da 0x1a9c1894c7b8dc2) (w 0x31fe353831698fb 0x12640c4310b4d 0x1b1c63d44418882 0xd741c983d698f7))) (q (q (w 0xea462b83349907 0x321610e833898af 0xcd2643c1eb062d 0xa4c19c4c89852e) (w 0x1772645c2f312ba 0x1ad46304c8d8b56 0x324635a895c991f 0xcca5efcbdf062d)) (q (w 0x22fa649c1f50726 0x1f8a64ac2b9056e 0xa540c547e38fca 0xcca64bc3b10666) (w 0x1b1437c4c998516 0x322c5994c9b8c1e 0x22ac15d88d29667 0x22d415d8930993b))))) (q (q (q (q (w 0x11c025809c993f 0x249415d88b29943 0x6bc4db83da9947 0x329e0278334994b) (w 0x12ca654cbdd0e15 0x222442c48199032 0x32ae2a584c490b3 0x95a656c55f0b41)) (q (w 0x17b2657c38506ea 0x32641ed4cb18b5e 0x123c4e34c998752 0x32ce01284c6938f) (w 0x32b265ac1130289 0x2c6c3f44cb78a42 0x185c58dc3e70826 0x31d41eb4cb98c22))) (q (q (w 0x9c40f84c758702 0x1ac44ae4cbb8052 0x2dc63578b70997b 0x272a65fc6b10d79) (w 0x3944b849cb8d5e 0x8ee358823a92e3 0x2ca21c5c38b1691 0x6ac62d4b298d6a)) (q (w 0x12d629784b49693 0x1214fc1ab053d 0x1ca400247318e62 0x1639780048e53) (w 0x2aa00ec73d0039 0x1d54055472f8ea6 0x1cf63cb824e8157 0x93a3a9c799049d)))) (q (q (q (w 0x1e8c144424f8f3a 0x1d563d682f08513 0xbc23cbc7af05e1 0x1f2c1a442f18f62) (w 0x1e663fd84128693 0x104a3cec7fd0825 0x200c20947a39002 0x104e40284128f5b)) (q (w 0x16b23d7c8470b59 0x21fc34a45ad908a 0x1f2e44086948f63 0x1a523fdc8850d29) (w 0x224c39746959106 0xd2644983488e5f 0x723d8c8930f61 0x22243e5401d90ee))) (q (q (w 0x1da642087688f97 0xa22055c7e50155 0x222c3f842898fca 0x1cf6445873c8fcb) (w 0x20aa3ccc88b0f31 0x223439447f1911a 0x1d4e44687528e53 0x1d2a3cec88d0f39)) (q (w 0x221c3be474b910e 0x1e1644387848efb 0x1fd23f4c8870fd1 0x221c3aa47f5910e) (w 0x1fae43487ea8eab 0x93a002c8690009 0x21a43d1424f90d2 0x1d3641a874c8f47)))))) (q (q (q (q (q (w 0x1dda3a8c8350ea1 0x20d43f64777906a 0x1fde41a87f68fdb 0x20ba3fec8351019) (w 0x20d43984801906a 0x1eb641a87ac8e63 0x1e023eac7d70fa9 0x1f5c3c447818fae)) (q (w 0x1d3e3eb874e8f13 0x1eaa3bcc7d70ef1 0x2ca419947ab8fae 0x1cd630487348faf) (w 0xc22401c1cb1341 0x2e62402c1cb148a 0x724406c2eb05d2 0x7c2415c30f0616))) (q (q (w 0x20be18b8bdf0046 0x201652b89671009 0x1ba441ac99b0611 0x1b8c44d88950e86) (w 0x17ca420c1cb0c22 0x211e10a88458d6a 0x22a4434c7c9064d 0x18e413a86fa90ef)) (q (w 0x132c21b86a110ff 0x22062a5899d098a 0x220e0f082f7062d 0x170412f84290eb9) (w 0x77c18b48858b7e 0x21fe43f86f6910f 0x258a444c49f0019 0x2c1c339488b932a)))) (q (q (q (w 0x17c2388237111b 0x213c2df48938576 0x1a244d0c7b9133b 0x18440e588410612) (w 0xb2c16b8c64948b 0xf6a583c3dd07ae 0x2c1c65782cb0752 0x316e1ef84c89653)) (q (w 0x2106420868d1489 0x1adc0948ca10671 0xa3414c809c948b 0x319601683128533) (w 0x95c614cc2905ea 0xf741eb838b051a 0x1f9c1f24cc198ea 0x16f43cc81cd1987))) (q (q (w 0x14ac296846b0b7e 0x1bac33986890d92 0x259c4bd8875181a 0x18441e287db0fbe) (w 0x32ec0b94cc58572 0x308c2df4cc78636 0x2bea611c96712f6 0xc9a664c4930922)) (q (w 0x26c25b499b9336 0x70c2e04ccb8276 0x12bc060868f0636 0x9cc31c4ccd896e) (w 0x277c4b38ccc999f 0x33460ca8cc4999b 0x1bec189843b199d 0x333e34b869d0df2))))) (q (q (q (q (w 0xc2a669c55f09e1 0x2a2e52b89df1516 0x1bfc37d826d1491 0x1cfe39f8ba09493) (w 0x2e8635784f50d7d 0x33560fc81ff1731 0x7c2660c3811981 0xc4c18a802d04e6)) (q (w 0x335e37f86fb0d46 0x30a617a8c290629 0x336616b82cb04ad 0x177266dc0f91735) (w 0x33762d5864103fa 0xe7c11881c70f3d 0x29fa66fc3a10646 0x11b42094a7f8ac6))) (q (q (w 0x184c2094ce188d6 0x33842c786730ad2 0x11043988cdf14fe 0x4d402e805901f2) (w 0x184c3354cdf8276 0x161c333870a99c7 0x3396115832a8ccf 0x23420d4ce7826e)) (q (w 0x33ae0fe8c8c99d3 0x33b609c83230469 0x734677c2ed1731 0x1c1a678c233064a) (w 0xdba64dc66b1936 0xf121b7c73d0f9a 0x12845914cf38572 0x2fa591c6d30af6)))) (q (q (q (w 0x54417b84a3023e 0x33644574cf581ba 0x1e543b58cec99ef 0x33e667a800c99db) (w 0x1d6a67dcc2919b1 0xc9a67ec109000a 0x259434684b1025a 0x33fe2c485870e12)) (q (w 0x34063d688630c45 0x1102681ccc9095d 0x4e406580c501fa 0x31409a4d058276) (w 0x1642204d0781f2 0x341c6828d0980ba 0x14a42b484129a0f 0x341c67085910b1e))) (q (q (w 0x34364e7858c9a17 0x343e291856314fe 0x19c430986470825 0x338441e88750ce6) (w 0xc9a688cd071a16 0x1e8422082ed01f2 0x7340e381fb03ee 0xc9a689c237046a)) (q (w 0x345e07c8d1585de 0x342668b8d091a25 0x344e09383ab066d 0x12ba68cc6b705e6) (w 0x158c2c64d1b8a46 0x148453b4d1d8a46 0x26944b284b09a3f 0x163441c883713be))))))) (q (q (q (q (q (q (w 0x3040e183189a43 0x1f743b28d109a47 0x348c11b4d259a1e 0x348e58287650276) (w 0x30923acc0050eb1 0x99c0f84d27836e 0x1e6441485389a53 0x34b60cf88b09a57)) (q (w 0x34be3e487951a11 0x1564698c0f30989 0x34d607a84c49a67 0x34de2be857b0835) (w 0x19ca61dc5ab1875 0x1a341924d398b76 0x1b3c294875c9a77 0x1c2c384858b0c8e))) (q (q (w 0x7ec1944d3d94fe 0x32c0fd8cee9a7f 0x345c673832b064e 0x33be03e809c99cf) (w 0x346447d4d41810e 0xf841f18cc89a87 0x351607e84b1096e 0x336a6a3c46d0b21)) (q (w 0x4b46a24cdb81fa 0x34f467385850ad2 0x199e33382b1054e 0x1642673c6110b79) (w 0x1b1c6064d3d8a56 0x3526499892d1a8b 0x1f3639e87cd06d9 0x308a6a5c7a119c1)))) (q (q (q (w 0xf626a6c6110a56 0xac1f94d4f8726 0x3cc0b984c90872 0x354e2be84e89aa3) (w 0x2d626aac6cb0dc9 0x4940064d578c22 0x4a46104d59823e 0x9fc14087069ab7)) (q (w 0x357e3ce88089abb 0x35863cc88610c41 0x8ca6b1c9b707b1 0x34ec6ae4d658386) (w 0x1e9269dc27f04fa 0x170a161c2c30e7a 0x357c23a47a58032 0x359e12f86209abf))) (q (q (w 0x641f284410fdd 0xd1c3aa8b969ad3 0x35ae12e86ea8eab 0x35b630d83e11095) (w 0x3526aac3611aa9 0xfc2ef40d58eb2 0xa0413e8c8c8eb3 0x174065813a9adf)) (q (w 0x12dc1f08cc89ae3 0x11442ed4d738962 0x29c2204d758896 0x8b40e6813b0272) (w 0x35e601681f09aef 0xf923acc03d0eb1 0x16ac2de4d7b883e 0x1e960e687a49afb))))) (q (q (q (q (w 0x11d26bfc3811765 0x170a6c0c411081e 0x14e26c1c4270856 0x1e8c5cd882d018a) (w 0x49c19e4d859786 0x359c3d088649b0f 0x362e36787089b13 0x12b46b44d8d872e)) (q (w 0x36461bf831a9b1f 0x1bda6c9c42b0b79 0x11243824d958c1e 0x1b8a6cbc5690b1e) (w 0xf026ccc61d04ba 0x16dc43e4d9b872e 0x29c06a4d9d8dba 0x367e31681f081ab))) (q (q (w 0x126c1c6819f1aa1 0x2f9602c8be49aa3 0x1cc26d0c0170465 0x15646a84da380ba) (w 0x31405484b09aa3 0x35ae12f8d6a8153 0x36960e6805d046d 0x8d26d3c7690269)) (q (w 0x8da6d4c7670f1e 0x365a6d5c13b0f22 0x6544854dad8d12 0x36c61c987089b5f) (w 0x212a6d9c1c30b85 0x11d2425c41f0846 0x1b3c383480b9016 0x6140b080a09b6b)))) (q (q (q (w 0x21c20d857d08f6 0x11ec0504161824a 0x3403d841b011a 0x100c233416182c2) (w 0x15f4046847b0caa 0x1eb4431861e9b6f 0x366e1b08d9a9b73 0x36ee15182ad0f3d)) (q (w 0x36f632b82190bdd 0xf526dfc0f314a5 0xe2c6bc4dc18756 0xe045368d7f1b82) (w 0xe7c1d087cc9af3 0x35544e48d9a9b83 0xf0c56b82349b87 0x37160fb839915af))) (q (q (w 0x73402e87a50039 0x16445cd841f084a 0x1ba44f48d1717ca 0x225c44c87c90ed6) (w 0x186c370889b112a 0xa8c1568b970eba 0x342430d8412884b 0x25d44bd8b050dc2)) (q (w 0xf0c3ec87db0fba 0x1b1c2b48563084a 0xf02212cdc30736 0x36343ae47a593a6) (w 0x1d943ee83c093a7 0x36361d782569a13 0x1bf26e1cbef0275 0x1cc46dd4dc78daa)))))) (q (q (q (q (q (w 0x269437883269b93 0xf0c3ec86f192ea 0x36fe1bf8dbe9b97 0x16f26e6c8550465) (w 0x107c3708aab9556 0x37342ef4dcf8c36 0x3f422083ff039a 0x37360fe85ab01f2)) (q (w 0x29ec195870319d5 0x7f409c876112ea 0x104c3fa8dcc9ba3 0x1c0c6784dcd9786) (w 0x8cc6758d3b04b6 0x1e5453d89a51a46 0x210c41b883b0f92 0x3f407c81fd0b22))) (q (q (w 0x11342ef47039ba2 0x348e0fe85ab19d6 0xffa69dc63f0e09 0x341c69185df0ff2) (w 0x210c41b876b14f6 0x177a6e9c1fd0b56 0x357c1ff884b10ae 0x203c6c087f90b56)) (q (w 0x1d8c4ef8d729097 0x212c2208d07018a 0x37561fa84e89097 0x210c6e9876b17c9) (w 0x376603d80a09baf 0x13c425180ef0019 0x2ccc19c8027043a 0x376e17986af024e)))) (q (q (q (w 0xb6c0cf807d1489 0xce41d7822104ae 0x376c0938cbd1916 0xbcc61286af044a) (w 0x95c16d8cee948b 0x322c1d7817b0302 0x1abc5228127197a 0xfca0c0cc2500ae)) (q (w 0xb6e26284c7086a 0x27a522c00901c2 0x376e046847b033e 0x106a566cacd1571) (w 0x1be26eecddb0a8a 0xac6ee4ddf8daa 0x3d426284c7086a 0x139c0288a45001a))) (q (q (w 0x1abc24d84f509d6 0x343668689609bbb 0x3786295839b084a 0x345a425c1fd1095) (w 0x2e6c6838de392ee 0x106a683cbc30826 0x212c2c84de59646 0x37946db89231ba6)) (q (w 0x158c683841d0a52 0x16402e86610ad2 0x379e1cd8c2500be 0x110c37f862b1bc9) (w 0x14842948d07071a 0xf0a6f4c05900ba 0x210c3f187c919ca 0x37a4690858d025e))))) (q (q (q (q (w 0xe6c6f38ce59a1e 0x246c6f089270e1e 0x248461280571bba 0x345c6e44ddd91f6) (w 0x1f8c3e48d9b0786 0x37261cd89611152 0x249c24d84f51a65 0x34ce02e80591b92)) (q (w 0x1c3c6998ce51235 0x157c1cd8dc9124e 0x1740c088fb1bba 0x2eca0c0c90b00b2) (w 0x1f741e0835d1aca 0x4ec3b387650f1e 0xce41c980c103ea 0x1abc0938cbd1666))) (q (q (w 0x339648588fb05e6 0x34ce5d98bbf03e1 0x8ca6e1cdc30785 0x1b1c5b74ddd8f22) (w 0x379e07984c69bc3 0x106c07984350989 0x2a5c2634de79bce 0x6046724a97898a)) (q (w 0x89c6cb888499cb 0x1a3434882ed03ee 0xc9c1958a7f0786 0x25d43b189670736) (w 0x20ec3ee8761134a 0x13ac07b81390eca 0x248424d86af09ea 0xc943e4885e9077)))) (q (q (q (w 0x2dd65ba83c09bd3 0x37ae2b485630f59 0x34bc5f28d770465 0x3712697c76b0f2a) (w 0x158c5e14d778546 0x22a43834dc58ad2 0x104c4358d2f0ca6 0x194e2b185691bd6)) (q (w 0x259c2e081c719e1 0x228434887c90f2a 0x21ae3848af91152 0x336c5cd8de30271) (w 0x242c41d891a99e3 0x2be241dcce50302 0x37145cb86cf05da 0x3f41f183e119e2))) (q (q (w 0x14ac2124cf182ba 0x37343678652884b 0x194e2b4815d0eba 0x1a8c491884b0e05) (w 0x332c37d8db70196 0x107429481611bca 0x1c3c591838d0ca6 0x19842b48425124e)) (q (w 0xa840ae80fd1a1e 0xab4678819f19ea 0x2b5c15b88b31aee 0xdbc55341618736) (w 0x21ac34686c70d9e 0x2b5c1568cf102c2 0x3f407c82ff1aee 0x341a0aec39b02ba)))))))) (q (q (q (q (q (q (q (w 0x17d20b0c3e307c2 0x3722329c655154a 0x1094381cd210196 0x3792212c39b0a56) (w 0x212e387838d14b2 0x194c4258425124d 0x7f40fd89230bfe 0x576357815d03ea)) (q (w 0x1e2a212c4911a35 0x1a9427846539446 0x242c0ae892090d7 0x57667281811076) (w 0x56e4ba89a502b5 0x60624d84f50989 0x126c2bd857d1bcd 0x22a4385483b89ea))) (q (q (w 0x57441d891a9447 0x2a964f5858c9077 0x212e493857d1095 0x56c41b858d0a56) (w 0x1c0a0adc55f0736 0x157c1cd884b0a56 0x29620adc15b03f6 0x242a381c70f071a)) (q (w 0x33940ae883b02b6 0x70c1c48bb282b7 0x95c3ee8b050462 0xe4c1d781f50786) (w 0x49c65e8c8b0672 0x23ec17982b90d5e 0x5760ad890b124a 0x67c0b4817d013d)))) (q (q (q (w 0x33445e5835d08d2 0x354415c89270c22 0x131c0c0802b0a42 0x13ac028800d01ea) (w 0x309402b86af09ce 0x13d424d8a451242 0x21d44f48cde9077 0x3044d28765160a)) (q (w 0x1f643ee87df0fc2 0x15ec2be8b73152e 0x242c15c831d044a 0x20ec24d8921124a) (w 0x242c492891b09ea 0xe6c6928b729077 0x242c15c831d044a 0x248441d884b924a))) (q (q (w 0x212c6d280d49077 0x1d9458281390276 0x2dcc56b87dd03f6 0x242c49282b90736) (w 0xc7411282ff1242 0x3560ad815d1076 0xa7c569829b06e1 0x30940adc1ab1692)) (q (w 0x14ac2c6415d8e3a 0x14a42378590853f 0x374407e8dcd1ba6 0x3302237c5690ac6) (w 0x20ee29589270342 0x20ec6eb846f0b19 0x5746a1815b1166 0x894490891b1246))))) (q (q (q (q (w 0x1c7435e85ff1742 0x95a0aec6af01aa 0x31ea16cc2d9059a 0x2944598ca308e2) (w 0xc6c24283cf079a 0xfac01580250a42 0x3d426381811782 0x2494493800d175a)) (q (w 0x126c52287130b02 0x101c20183cf89ea 0x13d44e584e70c1a 0xfae35782250936) (w 0x27a468e8d0b1a85 0x1b8444d88990ed6 0x249c3638bad0a56 0x163a237c9251236))) (q (q (w 0x1a942f9483b92ae 0x14ac484484b89e2 0x1c4c1f5846e952f 0x224a1f5c15d01aa) (w 0x6dc18988b30386 0x1bec37f86a30c1e 0x343c6884ad38a42 0x1644421876b19da)) (q (w 0xa8466c88b308e2 0x5843238c9a96e7 0x33344d2887517ca 0x20e441b883d0ed6) (w 0x58668785911086 0x58423881b71165 0x2b4c5b983d50726 0x33046148d431a4e)))) (q (q (q (w 0x249448d846f071a 0x5865d082251242 0xfae0ae80d507d6 0xf3c092840709d9) (w 0x13d424d86af0afa 0x11bc11289cb0c1a 0x5741f581610e26 0xc46c840d581aa)) (q (w 0x131c0c0843507e6 0x57624d84f501e6 0xe4c3338cff18f5 0x1dac4d289f513d2) (w 0x225444c83d30f92 0x1b8467d889b111e 0x2eb429586c706fe 0x246c4938d431166))) (q (q (w 0x63c1128921124a 0x1c74389815d0326 0x22ca0aec0d51b5e 0xdfc546416182b6) (w 0x5740b08dae879f 0x28206ac0d50326 0x25d4193415d859e 0x1b2437043eb8fb2)) (q (w 0x147628e83c488df 0xf12333c3690c32 0xe6c3784ad39392 0x17b414b821e8de3) (w 0x1d945ae4b738be6 0x326e1cd8dca96bb 0x2b5e1cd81fd15ad 0x12c2665c1fd0d01)))))) (q (q (q (q (q (w 0xc52666c58d13c2 0xd746214c6598ca 0x3234113866c9887 0x32668c8750b7e) (w 0x273c3824cdf8946 0x1b1c32089cf8b1a 0xb3c04580a099cb 0x31861d88c608143)) (q (w 0x33b60798b4f0629 0x106a06ac0d51239 0x367c1894cf18886 0x1a5c34e86f918ca) (w 0x33fe3898d7899f7 0x32683c4570cb9 0x35bc1e14d0b80f6 0x346e21b83f29a23))) (q (q (w 0xffa690cd750b1d 0x29c42574d258082 0x80c1924d2790a2 0x8141944d2f8732) (w 0x112422285da9a87 0x32690cd211aa3 0xf126bac06700da 0x83c19a4d778566)) (q (w 0xf8c06584b69af3 0x36de1b386e29b3f 0x15246e4c53d0835 0x373605c84a69b97) (w 0x374635784fb0d7d 0x374e39e88610c3d 0x1d6e002875b020d 0x26aa6ebc0e50629)))) (q (q (q (w 0x22826f1c6410d8e 0x1b1c05d4de58f62 0x1c4435f4de78c82 0x18443638a909bdb) (w 0x37be023800c9523 0x37c628186b11bd9 0xf5a6f9c6250ded 0x1c2a64ccc99195e)) (q (w 0x11c1104caf914e 0x321635a8c849beb 0x102a6fbc8750ce1 0x11c6394df98092) (w 0x20dc4b984d498e7 0xce402381469bf7 0x37fe34584d49bfb 0xd9c3088aab0dd5))) (q (q (w 0x37ee6fd858c9557 0x3806411885b1875 0x2c4e3638b131141 0x14c14b85eb0441) (w 0x3816035814a9c07 0x32703c7130d7d 0x1ac0864e0980ca 0x383638786be9c17)) (q (w 0x383e08d8a8109d9 0x37be5c78def0291 0x2f2e15e84711795 0x3846275845b0815) (w 0x384e35784a309da 0x69470ac1110291 0x2d042c84e1780ca 0x3dc0a34e198ce2))))) (q (q (q (q (w 0x33ec6674e1b80ae 0x38762908dfa99f7 0x387e01885c903e1 0x38860a280450295) (w 0x388e39287e707cd 0x7c24bec97d0dd5 0x389e18b8e2597be 0x113432486cf0eb9)) (q (w 0x2694269870b0e12 0x79c2e74e2992e6 0x17fc35e4e2b8c52 0x9c2f74e2d8d5a) (w 0x2d2c6574e2f8bda 0x38ce2d785ce9c63 0x50271ac6050d79 0x173271bc0e300d6))) (q (q (w 0x183c71cc5fb0b5e 0x22c145809c9c77 0x322614d8c889c7b 0x47471fc1230019) (w 0x390e24d84ec9c83 0x32f2722c21d182d 0x329e17986b1194e 0x1a0a723c70f1c69)) (q (w 0x2e22341c60f08d2 0x16321b9c37319b2 0x16bc717415782ae 0x1af2724c6ad0bf6) (w 0x2e82725c6ad0bf6 0x191c3824e4d8e26 0x13644ed85da9c9f 0x18944d98e469ca3)))) (q (q (q (w 0x339e2d58ce69367 0x19aa4edc9db0bbd 0x19045e38a2b9456 0xdce1b98b489ca7) (w 0xf4a70fcbdf1c3d 0x28fa72ac1ab19b2 0xe9452a4a3f89e6 0x396614582209caf)) (q (w 0x1bfa72bce571765 0x2f743834e5b8a96 0x397e42684b29cbb 0x2892594c1c11651) (w 0x3bc64343898712 0x39862d585be944b 0x14942b084951bf5 0xda46b583c49cc7))) (q (q (w 0x142428784b09ad7 0x399608084d68a1f 0xc2a733c5af0d55 0xe6c1934e6985ce) (w 0x369e6d387ba9cd7 0x1682736c3671081 0xbc2624e6f8e3e 0x216c2ef4e718986)) (q (w 0x1bc56a4e738f8a 0xc5417b8bc095ab 0x65409a4e758636 0x39d673a84c89cef) (w 0x39e62b3839b1329 0x2e1e1df8b870e0d 0x167a73dca5b0615 0x15d440a4e7d8372))))))) (q (q (q (q (q (q (w 0x39fe22c818a902b 0x7b2740c6b309d9 0xe1c37f4e8384e6 0x3a1e2e584c89d0b) (w 0x2a52744c869104d 0x11e42d24a958e22 0x3a363a188529d17 0x3a3e275845b09d9)) (q (w 0x3a4635784f509d5 0x3a4e43e87b30615 0x50274ac7b10f81 0x1aea74bc1a500e2) (w 0x2a2c40f4e998d5a 0x131421a84c69d37 0x3a7e44d8ab89d3b 0xf0a750c3eb0781))) (q (q (w 0x17ec74c4ea3856e 0x3a9e3a1830c9d4b 0x3aa6273805109d5 0x3aae357849b09ea) (w 0x1abc27b871b0d75 0x3abe31285ce9d5b 0x19aa758c04f09d9 0x16824b4c5bd12d2)) (q (w 0x1a5c54a4eb38346 0x189431583f29d6b 0x2bbe0fe8aee8c57 0x3ade42e8b4b15c9) (w 0x2e2a75cc5671411 0x39c5264ebb8326 0x320664086fe9d7b 0x131275fc1b50b4d)))) (q (q (q (w 0x18946ef4ec1893e 0x3b0e2d785d09bbf 0x1bda73dce7b0965 0x10b421884c30d42) (w 0x5be03f816e9d8b 0x167a5c2c3691709 0x39aa763c5510346 0x3b2e0808ec985ce)) (q (w 0x147a766c2750c75 0x180c360451f8a82 0x3b4615c86709d9f 0x288a769c8750cdd) (w 0x3940a24a238f92 0x3b5e4e8870a9dab 0x29276cc0e70301 0x4da76dc48100fe))) (q (q (w 0xe34517409b8136 0x1a1c22b867e9dbb 0x174e0e185d29dbf 0xcf232cc6590cfd) (w 0x1284275467f8726 0x3b8e10a82449dc3 0x5126fec1171bf9 0x11a42d14ee5836a)) (q (w 0x3ba635b833c9dcf 0xcda775c0530815 0x152c2614eed8d52 0x3bc610a83389ddf) (w 0x383a779c0ed062d 0x383e35b80470092 0xc5a77ac6b10ddd 0x7b277bc1e101b2))))) (q (q (q (q (w 0x13042e84ef984e2 0x3bf61b383c09df7 0x337a77fc9970651 0x1acc27484eb080e) (w 0x101c0438a0a99bf 0x3c06071800c9417 0xca41ca80a71731 0x2eea781c3251a5e)) (q (w 0x2be2782c6b70c0a 0x1b1c5538ac10b0a 0xa4432e4aa78736 0x78417a83129e0f) (w 0x3c2e1fb89fa9e13 0xcd250dc2c51435 0x14242094f0d8d6a 0x1ad459d4f0f8856))) (q (q (w 0xe7c1d0875c9677 0x3c4e27e86ba9e23 0x2ed62e6826f1769 0x1bdc34f8f158b9e) (w 0x3c5e3878625145e 0xc5a78cc5af108d 0x273a78dc2f301e6 0x371a78ec52b0d8e)) (q (w 0x11026e3c2571662 0x194278fc0c7019e 0x265c1934f218a56 0x3c8e4b989750202) (w 0x1b8c00b84411e1d 0x3c9618486e50616 0x31d2793c80d0615 0x17f478c4f298e26)))) (q (q (q (w 0x41469f81d69e33 0x1e7c5cb87310efa 0xc2413186ea8efb 0x3cae4bd8a5706d6) (w 0x2a6a796c4450801 0xefa797c39b0ace 0x1c22798c9750fb2 0x4d2799c7cb1146)) (q (w 0xadc6e14d099a12 0xe4c11d4dc380be 0x3cde2808c789e6b 0x30d279cc0f5110d) (w 0x27e426a4c358432 0x3cee02f813a93f3 0x135279ec6a9062d 0x69c1eb4b7996f2))) (q (q (w 0x282e0338a0a9e7f 0x1c1a654cca90bb9 0x3d0e1cd8f4195ee 0x2f1a7a2c0c11725) (w 0x159c5e34f478abe 0x1a747794f498d8e 0x159c3824f4b8dde 0x14ac4cf4f4d8d8e)) (q (w 0x3d3e22e8408933f 0x1a40a04f518bde 0x4b426c4117822e 0x1ab42ff86ee9ea7) (w 0x3d5e17c83349eab 0x30327acc5030d85 0x3d6e363887d111e 0xc227aec6b10d81)))))) (q (q (q (q (q (w 0xd7453b4f5f8e86 0x10fc13b86389ec3 0x3d9602b82329ec7 0x3d726a3c5291a8d) (w 0x156437d4f678a0a 0x3dae25e8e389ed3 0x169a3cdc0c10f35 0x108429c4f6d88aa)) (q (w 0x30d635a8c349edf 0x3dc621584210ce5 0x12c27b9c2f918cd 0x126c75e4f7594b6) (w 0x3de6295873e9eef 0x31127bdc06f0295 0x156c5e84f7d8906 0x1a7c37f85cf0b9a))) (q (q (w 0xa845514f7f98d6 0x153e2a78c809f03 0x320624d84f31955 0x3a42655cbdd178d) (w 0x1ab47174e918936 0x318635a8c609c5f 0x399a762c42f1d89 0x1c3c4d94e678d5a)) (q (w 0x282e0928a0a9367 0x384a6b6c52f1ad9 0x10846e74e138016 0x2ca638c8b289b9f) (w 0x178a6e1c1911b85 0xad433345e38d6a 0x122c20a84888ccf 0x17c434c85f48913)))) (q (q (q (w 0x17c617b8ef68917 0x3c5a2fac49f1489 0x14a42094a458c0a 0x16ac0574ef78a46) (w 0x3b762a98edc815f 0x1bfc5e686a11d0d 0x3cc1c685590df6 0x13240188d1a9d0f)) (q (w 0x291c5e686ff0d42 0x3c5e2ac80f3071a 0x5ca7c1cc25118d 0x2e627b1c6ff1ec6) (w 0x9fc1a080a70eb2 0xca4118830d0612 0x1f243ca8743165a 0xc227c2c1fd05ce))) (q (q (w 0x1d0c7c2823104ba 0x3e160fe82e70f2a 0x35bc14386530461 0x1cc2329cceb03fa) (w 0xca400c8759014e 0x259c4ba830d0b82 0xb9c3c6878b14ae 0x35be0fe81cb0b56)) (q (w 0xb9c3a189f31f09 0x1b2424987fa93e7 0x19946b3873107ca 0x16fc44280150852) (w 0xec4f988530b82 0x21846b782330462 0x348c3cf873d0fda 0x194c2d581fd0bbe))))) (q (q (q (q (w 0x194e67581cb05ce 0x126636884990ff5 0x1b2c1f28cc90ff5 0x10a45e18d610fd2) (w 0x1c942488cc2910b 0x221436884990ff6 0x10a4332825f0ca6 0x27cc42985c10b7e)) (q (w 0xec1188ceb1a46 0x16ac0fe85df0466 0x22163d7887c8933 0x8ca4f9c1d30619) (w 0xc3a661c1ff00b2 0x14841ae84b114b6 0x271a52dc6f70df2 0x68c0b94ceb8202))) (q (q (w 0x151c5234d239976 0x182c0404a478da6 0x1c3c3128f7e9acf 0x3dfe21b86fe9adf) (w 0x1a7463c8e1f1de5 0x140407686bf0d36 0x25d44b98efe98f3 0x2f4621a8bd09c3f)) (q (w 0x26cc2e68f858b9e 0x182c65f4f878c4a 0xc3474685c09f13 0x263e4c789629f17) (w 0x18241204f8d826a 0xd041a183249f1f 0x2cae59585dc9f23 0x172601885c907e5)))) (q (q (q (w 0x35a27c9c56709a9 0x3e5609d8139014e 0x9127cbc0fb09a9 0x2bea7ccc0690426) (w 0x134c07d8f9b87ee 0x149c2574f9d92c6 0x11047118f9f8826 0x40c17783289f43)) (q (w 0x14bc5e284ae9f47 0x3425e2c97b13be 0x3812068c7250eae 0x3640a24e0581d2) (w 0x38947794fa5821e 0x42c0064e2581da 0x3ea623889249f4f 0x2a9e1738367154d))) (q (q (w 0x258a7b6cf6d0b41 0x2736295858b139a 0x404081810501a1 0x11f42a885a29f57) (w 0x9f414286709f5b 0x393e3458e4e9f5f 0x200a7d8c4f31ddd 0x3ed63a18fb392ce)) (q (w 0x19ac338825f1a01 0x3ee64e88bc69f6f 0xefa6bbc1911aed 0xe6c17383eb87d6) (w 0x38444185f49f77 0x11402484e89107 0x10a430a875c9f7b 0x1c127dfc5c10b7e)))))))))) (q (q (q (q (q (w 0x6127e0c6cd0ad6 0x1fe42004fc3835a 0x15ac2b6875c9f8b 0x226c3f183be9f8f) (w 0x3f2e174896c9f93 0x11fc7e6c4790835 0x3f4635284c89f9f 0x3f4e2c784210b19)) (q (w 0x3f56357870f0d75 0x38327ebc6091eb9 0x14044654fd98d5e 0x84c12348cb89ea) (w 0x1ab44824fdb80d2 0x24a427d88c89fbb 0x24cc38789309fbf 0x191c326894a9fc3))) (q (q (w 0x234c28089309fc7 0x3f9e3878f889fcb 0x3fa639887870411 0x3dbc7f5c7a31059) (w 0x357c159875c9edf 0x232e4658fde8567 0x2daa7efc9890671 0x17f42f74fed819a)) (q (w 0x18827f7c5af042a 0x16ac05785bf0852 0x1c943a34ff18396 0x27cc0e583b28e8f) (w 0x1cc43bf43b3861a 0x8b4009877f83ae 0x8b60668bdb0766 0xece0d880710291)))) (q (q (q (w 0x3fce5cb8785040d 0x37b27fac56d0e15 0x148c6664ff789ee 0x159c3854ff98ac2) (w 0x3ff60808f8c9ff7 0xfc3d8830301a1 0x258c00c85b5014e 0x12bc37286e109a6)) (q (w 0x277c4bd8af10962 0x1b1c7a688a11146 0x2bea2dac567091e 0xf84053803f088a) (w 0x134c4b1858b0032 0x2bc44f484b1095e 0x228445188a713be 0x36ea7ffc567091e))) (q (q (w 0x40061e083c5072a 0x1772615c0771855 0x29ec19490038d22 0x2cb2803c7c9200b) (w 0x80c32783a11e82 0x10d621a8f7e9e83 0x9027bfc1cb0619 0x1bda804c2470046)) (q (w 0x9d40b9500b8d46 0x3ef40a1427784ee 0x20a4299500d8232 0x5c3bf45338f32) (w 0x170a3bfc3090616 0x101c2f94799860e 0x342414c6b3042e 0x15845e1500f814e))))) (q (q (w 0x83c5aa50118aca 0x2d563588333066e 0x3bc2809c0e9190d 0x1a9c1ad4ef18d6a) (w 0x404193435b8d3e 0x1ad47f7501585ce 0x40662a685a0a02f 0x100280dc0490811)) (w 0x17da80ecbc30fea 0x7f4596501f8812 0x2043 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,128450877253388956818538501),(19,127006949040225),(59,12953559214),(64,139104731668712),(77,1535741218305245192),(80,8892267488468502978700),(84,12544200348019135275027),(85,130869245464505973024653331),(87,13134545706772720951337),(93,4501514521223411515440),(104,1918569481602930360324),(106,8412530502476195242009),(134,100615582834820),(139,6752269527285920596103),(158,14020088513050473570349),(171,4501442454832206561312),(173,140750441848977),(174,72845455265533976401526924),(176,140750441848848),(183,8117490733720645353617),(192,120960709206164),(242,4501514520122959978537),(247,1878051627853299732),(278,419242000169142919526458906160229339176966),(284,1040433780048076967),(285,104465887019161),(295,220455974060076),(315,1067474069577007252),(324,130870278536229392593764366),(332,7047444454062500708488),(335,12987070831177568526368),(345,2271852729299684337512623165022254),(353,33852284393686771224117264),(364,132504104681649),(365,8412688192243149996164),(376,14905230450026009223186),(392,1153056760108064921),(409,104465886920854),(413,2892073),(420,126035017979635242799349786),(422,9298023808193998979227),(424,192970331111500),(425,999903581149773966),(427,1108009767241474203),(428,11806208974137992675345),(429,1022421581635739802),(439,4575067281746565644332),(440,106115557138606),(441,17181450385),(452,125906363785389),(453,1153060604975915181),(456,1400667318371532822),(473,972870438513459345),(478,160950945671151468505186172948),(487,1153054008711487648),(501,19647332235249081641205782),(521,224306412503116),(530,1531277205727518788),(537,67102467358087024095707278),(538,1153060606586691772),(544,224851335888900),(567,1711436585126035547),(580,131956429430928),(581,1071984270166769830),(588,59488956659663841706005026728650768388),(594,11843233067774922489876),(602,309521885785468468857410125844),(604,1855536378965319712),(625,1265558230038773780),(626,15790975944126590918748),(628,999917878962077846),(631,3121521),(647,1531276106215890964),(652,1008928926440472731),(654,37782916774043986845630496),(655,9224385468831423414426),(665,3542193746401240399948),(673,139103053717710),(679,77380587521266241387331744),(726,222108194734179),(730,309518259008063673663643885592),(740,128106796458149),(745,1062977070777794597),(753,576949881743031782161245421718),(760,1031423831812808851),(762,1026939476591943827),(789,1139543212782297220),(798,1400652473018236948),(808,15385147558010427047996),(809,886396201694690895436865437737),(812,77380144848956864486310063),(819,4612194975767178092576),(829,945844527621523350613574656049),(831,9076622340864584368191),(832,19647332212727234408218646),(833,9445818464103182475345),(834,633901471333153050184327233708),(842,1927607717301207090),(883,1711436585126035516),(884,3449189),(887,135255501217945),(888,1860038327513047062),(897,139104395829429),(902,1720513053747560510),(914,213856219611140),(915,8560320698774472663204),(916,216055242866692),(917,594278926303732231058777817224),(918,1153060608667197628),(919,126033542186047456325828627),(920,222652312633348),(921,3318039),(922,77682782100701645718757512),(923,990895284665188492),(924,15385147558008749203476),(925,1445708812874547232),(926,213858904293420),(927,4612100396326377136148),(928,11363577185613537116185),(929,3547445),(930,1860016886029533206),(931,145686498689028),(933,3252489),(934,3318025),(935,3350793),(936,3318029),(937,216057927548972),(938,19042574141505591390339090),(940,1612345298024325127),(941,1992356458997280194564),(942,3320765255823988736044),(943,3350807),(946,3449113),(948,3514649),(949,3547417),(950,3186971),(951,3219739),(955,3318049),(956,3350817),(958,421966752096624259329823143097241952206852),(959,6247229764068414440926157362839558),(960,3350821),(962,3252519),(964,3350823),(967,3481897),(968,2433305),(970,3547433),(971,14757656497436332810258),(972,107598382897322867665838101),(973,990910679572062229),(974,216060075294796),(975,222105241501740),(976,224854020571180),(977,220458121805900),(978,4501428928088392564768),(981,3350833),(982,222657145061452),(983,224307217989731),(984,1878068121400131634),(986,7674638252319962153096),(987,17248952384),(990,14056905428455328612372),(991,2548009),(993,3449143),(996,3547447),(997,1896082519909613618),(998,2361457992901419450412),(1000,14462535618802949210158),(1002,3350847),(1003,1040435979809554582),(1009,3547457),(1010,3187015),(1012,3252549),(1013,3285317),(1014,3318085),(1016,3219805),(1018,3252551),(1019,3318087),(1021,1945622115810689074),(1022,3318097),(1023,1265559329550417942),(1024,3318109),(1025,107605761626495690282967060),(1026,15385039458423552778281),(1029,14610325754071686414352),(1030,1955584580685928644612),(1033,26297272838392927807021076),(1034,68010194893611054185111712),(1036,309519165702374335941162860564),(1038,2810153),(1040,4612122915425703477313),(1042,34155954856778657585217574),(1044,8560329705974398263431),(1045,762589200042650530363560067078),(1047,8412530547011919970441),(1049,1715922041267961924),(1050,107605761626495690752827428),(1053,1265564827913945120),(1055,9076653868811292082326),(1056,4612194980714644938793),(1058,8560329705973257527462),(1059,8560329705973257527465),(1061,609136625549340423124380074134),(1062,1535786853340037188),(1063,3481957),(1066,2941225),(1068,3449191),(1069,3481959),(1075,945853788350218387),(1076,1950092727203282966),(1077,9076820523440733208726),(1078,33854018585804027250196524),(1081,4612194981816907989030),(1082,3481969),(1083,1724912745834758166),(1086,1860053722890649650),(1087,77380587633869427754893516),(1088,633901773527669425848832401556),(1089,972894629648474259),(1090,124836643967869845626306610),(1091,815249400431542405),(1092,117112149426308),(1093,3468379745758382317590),(1094,1337631218984419376),(1096,1661854653530554376),(1097,34156139337704901708029969),(1102,3137877),(1103,309519165776170312837313724457),(1125,119302783664152),(1133,11678351515),(1144,19647258394216945212899348),(1146,125350030385157),(1147,972895731307806868),(1185,141295566454848),(1191,12618036870511105556559),(1192,1139548160517644476),(1193,689131017068421254),(1194,84122438606985),(1195,2892057),(1196,309514329740841444447195701270),(1197,12148121733),(1198,1107989974220185750),(1199,103366241099909),(1200,210015110283326),(1201,1540282755446382614),(1202,210013029818430),(1203,3416421),(1204,34156213174253781957345348),(1205,28412966809682178847457288),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,106115020243097),(1209,3383639),(1210,3383607),(1211,2547993),(1212,25691961310803128658108438),(1213,3416445),(1214,37782916796576829731733536),(1215,37783433354953239219109968),(1216,37783433354953239219109920),(1217,37783433323428041827393568),(1218,14564368470),(1219,51509613221243524374061317447175159812),(1220,1071984270166614182),(1221,10330568524683647590420),(1222,1720442135448969278),(1223,1265563178176782358),(1224,1265563178176757782),(1225,1396183508611162134),(1226,1544786353395785750),(1227,1540282755446104086),(1228,117107988676740),(1229,881507003707162507061395488790),(1230,1914089222039158820),(1231,12544348973408069525524),(1232,1391671665264181284),(1233,188574432346206),(1234,3383679),(1235,3137917),(1236,10268893316),(1237,37783433377478385121067088),(1238,115465624137406452391788606),(1239,227056533880894),(1240,228705801322558),(1241,139104396026076),(1242,1013428673683046536),(1243,12953575596),(1244,972883632652992648),(1245,1612349146651205702),(1246,14563876948),(1247,14563311640),(1248,14563876960),(1249,14563409944),(1250,4612194985664729186352),(1251,3468402264857574031380),(1252,3121473),(1253,15571017941),(1254,37782510954693660796125206),(1255,4501501003276764282912),(1256,1724931989905735712),(1257,945814603091556729632995000364),(1258,1391681012522254396),(1259,1855536379099480096),(1260,7969682573058013659200),(1261,1544791303614152742),(1262,2548021),(1263,3416405),(1264,2892117),(1265,3579082729299630407712),(1266,194071185047614),(1267,3137845),(1268,3514721),(1269,2892097),(1270,1445708813008764960),(1271,2629941),(1272,210015110414430),(1273,11363649242107861958661),(1274,3449173),(1275,1535756613347213332),(1276,14094852763866106617878),(1277,1540284404713824326),(1278,29319845709414273399390228),(1279,210015110414398),(1280,1873533183140954144),(1281,29319919473864323226796064),(1282,837769048171552933),(1283,1720442134173589559),(1284,1720443783441031223),(1285,1040449722765156487),(1286,3137857),(1287,4058707070319363227680),(1288,4612194981816908087334),(1289,69823731201487537983512728),(1290,1445689568937787430),(1291,135802303979668),(1292,84122707067016),(1293,106115355779241),(1294,1441187618577842208),(1295,9445818439364976648352),(1296,999883789940473998),(1297,170981440864318),(1298,125906229543045),(1299,117108257234996),(1300,84122639433780),(1301,1724940787072729168),(1302,3023207),(1303,9445872508951536042172),(1304,15101255873),(1305,17181638742),(1306,17181638839),(1307,12617949331),(1308,10330415389651463372805),(1309,9445872513898734166197),(1310,1153060609605738557),(1311,1013430876867567764),(1312,14094852755069543694398),(1313,59848580340445931772117127),(1314,9335137994716076212392),(1315,140754468692149),(1316,9445872497403912134830),(1317,1720437186975481918),(1318,1139529467276443796),(1319,121510666346702),(1320,14832804046),(1321,103366375415956),(1322,105015844151461),(1323,3416373),(1324,1153060609002676412),(1325,5192923331761277002917761473871892),(1326,25692699239112873404039188),(1327,25692699239113973116993556),(1328,14563876950),(1329,2924885),(1330,30528992889958886600376340),(1331,8781695141206178586793),(1332,139100369076372),(1333,855784546259771542),(1334,139100503318676),(1335,1391648023012311072),(1336,3514709),(1337,9297843613625530097688),(1338,9076770979995400429718),(1339,1153060607593250925),(1340,1013428677844189334),(1341,3383655),(1342,2941285),(1343,210013231210558),(1344,116010759012502),(1345,210013029646387),(1346,84122639843460),(1347,77380587521269540660576461),(1348,16980353230),(1349,15384967400829514850324),(1350,1153054008711544992),(1351,4169459608299785142320),(1352,4612194985665198800944),(1353,8560329678483520290951),(1354,139104999973045),(1355,9297978721614351212598),(1356,8560158544446727987336),(1357,14094852755069543628822),(1358,8560158541147924643976),(1359,972883634532065416),(1360,968374537145335958),(1361,1153060605781213337),(1362,1445708813008863264),(1363,4612122903329062166566),(1364,72845455256526777146785932),(1365,309519165702432888233877053493),(1366,37783433282875301464145940),(1367,279804976653788186213557207060),(1368,4612100385331260874784),(1369,959350843269759108),(1370,19647258416744840497987604),(1371,10268876934),(1372,208915598639164),(1373,4612100396326712680473),(1374,1612349146651058246),(1375,3121463),(1376,37782326356633689086378022),(1377,8449599696438547349637),(1378,1396151622304153638),(1379,9335097462319832473764),(1380,1391648022676783142),(1381,869298093920936096),(1382,4612100385331395133472),(1383,2531625),(1384,279804976653788186214161260582),(1385,1715907196182986784),(1386,972870438983245957),(1387,31132238179530654026563592),(1388,130306356584580),(1389,67707742001203571661652110),(1390,2398324455052759318560),(1391,9076816018191838306482),(1392,1400688211777126460),(1393,37783433282875301464260644),(1394,1540284404713799750),(1395,1860039978257104966),(1396,83023128215684),(1397,33854018585810625662386222),(1398,277332120254960645426268086335),(1399,31133418915278655752429609),(1400,3449175),(1401,1724930340168548422),(1402,999903580948406414),(1403,3137847),(1404,4501428926438655279142),(1405,3320765255821304053764),(1406,76171182117838041390874820),(1407,76171182140357687318487176),(1408,633901773896626827518304231602),(1409,1855536379099578400),(1410,3449129),(1411,9445602263833748177041),(1412,8560320698775009263749),(1413,959382181297438867),(1414,10920783262552881692677),(1415,130306356584585),(1416,37783433377471237355864141),(1417,210564866080828),(1418,1589839396126556220),(1419,623994323909329235074650570885),(1420,1387141674270367780),(1421,3689754181594427990020),(1422,1603349094557589540),(1423,100617461989524),(1424,3579082729299831734292),(1425,16980336855),(1426,23112737947774411899109361344386833404154432815272),(1427,9445872502353593598133),(1428,1139534413736370321),(1429,108210298332287599078989862),(1430,1396149973036736550),(1431,7674768860557446594696),(1432,16980091054),(1433,1107986125795016852),(1434,26297162157928486757777430),(1435,12147925126),(1436,127004800630824),(1437,9224412492627606724791),(1438,584377824689863836486870565029),(1439,103366375145524),(1440,3023201),(1441,1932097572764876880),(1442,1724931989905834064),(1443,3121495),(1444,140750441906321),(1445,3514711),(1446,2810167),(1447,12685058222),(1448,210023566794846),(1449,10920927384338698674214),(1450,855784546058444950),(1451,139100503318661),(1452,208915598770268),(1453,1396151622304178214),(1454,1265547233580154912),(1455,13134568224770857803817),(1456,1153054008711504032),(1457,29319919527907518889558048),(1458,8855464076159572877366),(1459,1540282755446382662),(1460,19647332235247982129479712),(1461,19647332235247982129446932),(1462,37783433354950489835978772),(1463,37783433305411993916112928),(1464,140753059373269),(1465,609136625549358428175966994566),(1466,37783433354935644885319712),(1467,37783433354935644281241632),(1468,28412966863738020437475350),(1469,139104731594816),(1470,7674638263316085088398),(1471,12953575613),(1472,1540278906014556182),(1473,1445673074249875464),(1474,14020088513050473668653),(1475,7748821399743472795646815998820412),(1476,17181450416),(1477,12987016787982039646225),(1478,17181769959),(1479,972865490711134341),(1480,3121493),(1481,4706086072895540145821421006397460),(1482,15200680126069894455316),(1483,217707194990636),(1484,2140029502323630850052),(1485,218254266122244),(1486,11364045576467592421401),(1487,1896066026362781716),(1488,17181630677),(1489,1873515038850056200),(1490,1153027620096827559),(1491,1531274456545517588),(1492,9076811516241478590614),(1493,999903583431557270),(1494,131956697178221),(1495,10330361346455935041553),(1496,1950085029682266120),(1497,103366375415972),(1498,584377824689863841435209760933),(1499,4612172457770383466516),(1500,14020606485282543321180),(1501,135255501234329),(1502,1950092727203282982),(1503,103366375415941),(1504,108312969494662),(1505,217709342736460),(1506,15385147574503101579341),(1507,1720442135448969310),(1508,63475173264295088192798852),(1509,34156139337732941200752657),(1510,77380587498732848476881044),(1511,2531609),(1512,121510263562405),(1513,89464680070542517336350758),(1514,1540314091997552710),(1515,15975263202941212065817),(1516,792713258540826760),(1517,11363577184513824161817),(1518,3137895),(1519,99517749108884),(1520,17249050736),(1521,27808430166941764950343700),(1522,10330424401798990340103),(1523,869299194305052817),(1524,1860038327513047078),(1525,79172421296209),(1526,13826097307),(1527,2629913),(1528,1445673074249875476),(1529,945823066384058867567972327468),(1530,17249050688),(1531,14563328084),(1532,1396146124611698710),(1533,14362091615),(1534,972894631594008597),(1535,106115624304816),(1536,29319919505397767626555414),(1537,106389641590200916993515552),(1538,990895282853150867),(1539,1711436584052031539),(1540,140753998979285),(1541,963862685744357416),(1542,14020088513050473963580),(1543,9224480046622218576019),(1544,14020088513050473963612),(1545,135256105353441),(1546,16175128801),(1547,127008962560166),(1548,106115691372716),(1549,1607853794636169276),(1550,74357239914028594649227462),(1551,9076811514592278274246),(1552,968374535333134468),(1553,15385147566807594008612),(1554,79167588868105),(1555,33249260460539738727956502),(1556,1026924081684324520),(1557,1153045212618424494),(1558,1107994922022486151),(1559,131957435981998),(1560,4095641104608263618604),(1561,108211478892374323542409238),(1562,8781695141208258961583),(1563,7969808689242353901701),(1564,1607847196761096240),(1565,1612350795918647366),(1566,1153027619761291424),(1567,1657386792527913008),(1568,1612356293946564678),(1569,1153060609605869629),(1570,9445746394417134698656),(1571,77380144799408473029337248),(1572,9445746394416664912032),(1573,9445746396066469306528),(1574,135255434240216),(1575,15504023768),(1576,140753663484120),(1577,132506655138008),(1578,103366241058969),(1579,77380329122715877623849120),(1580,138001327235220),(1581,990909030103941189),(1582,841876607301413200737071677508),(1583,881490688558545369538071666756),(1584,127005875388591),(1585,1153060609606820028),(1586,103366241173637),(1587,1126004373065261234),(1588,103366240837765),(1589,9445872513900143747260),(1590,1080990368634101844),(1591,1035945576267300947),(1592,1139548159779283125),(1593,9076843046387410083975),(1594,9445872482560035258516),(1595,855771900198109279),(1596,9445782421562604191897),(1597,4612194984565083340848),(1598,124807187701924),(1599,124806717800596),(1600,1139534415213011092),(1601,1153027618216861757),(1602,1040432131183132807),(1603,1031423832416747653),(1604,1108016912255041711),(1605,1107986125795221654),(1606,1612349146651205670),(1607,1040435979809603759),(1608,1040435979809628310),(1609,100615380787239),(1610,1080943079768596521),(1611,999899734335553686),(1612,77380587377136758183690390),(1613,3468280650072966037526),(1614,8855121781692070961176),(1615,8855391997672062066729),(1616,6494006103054195196039),(1617,131951059410985),(1618,1153045212618424492),(1619,104465887043719),(1620,4058747620860099018790),(1621,1616859344019447902),(1622,9445746396616224669791),(1623,235302871089214),(1624,9076870068535266418886),(1625,7969952822021810364549),(1626,972878135564640404),(1627,9445746394413442785373),(1628,37783101318059662709923844),(1629,125355601207437),(1630,104465887043734),(1631,17181769911),(1632,77380587534764394274947232),(1633,10920936384940078211079),(1634,309519165702428369790305640480),(1635,68916889132202542184530068),(1636,3136320334185749331972),(1637,255035295425001063863829135382),(1638,29319919527918515347783700),(1639,77380587620358628872519861),(1640,70622499260159227230391533803200593961),(1641,9076766473646993752159),(1642,31131979875570177766735876),(1643,77380587534779238151790760),(1644,106115355779217),(1645,1787959290313760772),(1646,13208377720165559099433),(1647,8523395679932774531204),(1648,1837530776884428881),(1649,13577312605488041033805),(1650,37783101291041914310328352),(1651,13134644792563942072388),(1652,119860458823823),(1653,28413151353713248679698452),(1654,117110136520878),(1655,6494033124651959435400),(1656,14631403599),(1657,11806425149670160670752),(1658,14429888659),(1659,7121280982050014674960),(1660,118209647788164),(1661,77380587620352029118341288),(1662,3173083187703512612868),(1663,9335079428127228076200),(1664,37480722248671019093557292),(1665,841827035144207538489986695172),(1666,123622995615113317506555912),(1667,131957436063918),(1668,19647332235236435579551764),(1669,80274080768134),(1670,4612122919274463871008),(1671,436899197338763296),(1672,886461785994385625646570528800),(1673,1108003718786638002),(1674,1396149973036482579),(1675,1396149973036507155),(1676,118210453495989),(1677,130307430326404),(1678,1585320401255964704),(1679,1153060605445120093),(1680,108211847827261846859669536),(1681,68917073743762315646640276),(1682,1468220762757849127),(1683,1607835650211070020),(1684,1026918033095172228),(1685,4575211414528975290444),(1686,105563921317904),(1687,11437445232199360462895),(1688,990910679573217461),(1689,8412562074958963245224),(1690,8117540287063797440645),(1691,14967038156),(1692,111225344823614089892069413),(1693,210022760923230),(1694,12987070831176964505632),(1695,11437229051169969717255),(1696,6494033124651959386247),(1697,11437445226701466550279),(1698,1711436585461653564),(1699,12987016787981436035104),(1700,114857251049340192068108348),(1701,34155733477832074415423532),(1702,126035128889805808591347748),(1703,9445602263833278414911),(1704,1612345298024800335),(1705,972895730905170070),(1706,1711436584052072507),(1707,1711436585461653596),(1708,14429642884),(1709,118209782145156),(1710,210014908588079),(1711,4132476041012858945552),(1712,37480832969667857997201452),(1713,9445602263833278513312),(1714,1333156202162733064),(1715,139104731668649),(1716,3099395315889445421062),(1717,114859759342597481028755488),(1718,1878069770868924493),(1719,9335137996365947895996),(1720,10330559509787811454981),(1721,841829755485587614731245502468),(1722,92918531629193),(1723,11806208974138261053457),(1724,9076653868811560542377),(1725,1459212464192790532),(1726,1603340847884836932),(1727,1139516820879220900),(1728,1513271053555212304),(1729,1603336998922854436),(1730,2515249074903823188992562502352900),(1731,9076766462650871070886),(1732,307042983687456031321362907180),(1733,210013029646395),(1734,105015642800300),(1735,3431436709216217350150),(1736,106115020128404),(1737,13134536697925876686916),(1738,1153060609606778989),(1739,14094897806459651350560),(1740,14020088513049668231213),(1741,1441220604597854240),(1742,1022576255403432186992226877477),(1743,12544240884268098854917),(1744,10920657160112907026437),(1745,14942047361034562379782),(1746,10920927381589449711621),(1747,1391629878721429524),(1748,1265537886321950728),(1749,14508622630536774728974344),(1750,14094897793815267631136),(1751,105559626096665),(1752,210019539697758),(1753,1603372184301772868),(1754,210014103388219),(1755,14020088513050138124341),(1756,33853944789827131569438764),(1757,1819489987478298665),(1758,74357830281905344559374511),(1759,117110941868213),(1760,2361467001750143008812),(1761,2398355975300804935697),(1762,217709812637772),(1763,1139540462862188716),(1764,1013431426489106636),(1765,123709890928846),(1766,981902380739747991),(1767,4612235513113841639501),(1768,17181630617),(1769,33853944789819433645621292),(1770,999917878961684551),(1771,103366241173657),(1772,7674638256168252850309),(1773,1085481319381696648),(1774,1265534037829910536),(1775,9445872508951535780027),(1776,4612122919274463854624),(1777,4612194984565821636688),(1778,1724945734069534770),(1779,4612194984565821653040),(1780,1616826354777866278),(1781,222657614962764),(1782,139104731537624),(1783,7969745628951496278162),(1784,139103321907353),(1785,9445872513900143747292),(1786,1035923583082487945),(1787,1914091971422060592),(1788,126457663250569),(1789,29319919527919614859411478),(1790,74356907723996135383269511),(1791,1540298698834763798),(1792,1544796801508089926),(1793,131404995559591),(1794,7969808679346279424133),(1795,139104731463873),(1796,689131017068421252),(1797,824242854582952073),(1798,139104731668696),(1799,7969961814377993674887),(1800,609136020532996765652402487430),(1801,1035946675980648595),(1802,972865490711019655),(1803,118757524643975),(1804,34156213124709237045723168),(1805,972861642083852297),(1806,66796730625444760787353622),(1807,15237433991081509568534),(1808,972865490711117959),(1809,3689691126247949647876),(1810,68916630846258663591714948),(1811,8412530547011919970436),(1812,8376914969170095947767647966838828),(1813,8892375604550803300525),(1814,17181843687),(1815,1071984270166999137),(1816,188573626908734),(1817,1062977070912282788),(1818,140753999110373),(1819,720660063086321797),(1820,129757876101316),(1821,127008962543725),(1822,6457112614906776092808),(1823,100615448576132),(1824,12282159236),(1825,9076770979996407218326),(1826,1040457421293019271),(1827,139104731668709),(1828,130857387728993),(1829,17181761765),(1830,139102651064513),(1831,1720437186371412047),(1832,33249260510085932839911446),(1833,4501514520123564343376),(1834,869299194305134737),(1835,7121303503347090104497),(1836,1035925232349929606),(1837,9445872506202488479932),(1838,197370525368382),(1839,32644723813297375276466196),(1840,1603340847884836900),(1841,4612122917624860639254),(1842,12617964804669589348377),(1843,1126026915805282482),(1844,1387141674270367764),(1845,1396151622304153622),(1846,4612194980714980483113),(1847,8302034753247350628512),(1848,990910679573217413),(1849,1400676115538296870),(1850,66498779337639292866560134),(1851,10330613566177009647636),(1852,12654903331561725681686),(1853,25692699239116721896177684),(1854,8302034753247350751377),(1855,8191295734861366821014),(1856,8523368657784919343254),(1857,1067452079008948356),(1858,1153060608667254977),(1859,1153060608197435573),(1860,1544768760739938326),(1861,77379554490087314904318097),(1862,2924853),(1863,9076770979996205965462),(1864,122060220833942),(1865,36875853429412795251048468),(1866,1400686560898859058),(1867,761192459732680849),(1868,140753059504344),(1869,12654849277920501211156),(1870,972894631594926228),(1871,237502900961340),(1872,19647332235249081641074710),(1873,11806208975237504303121),(1874,140752992379096),(1875,1950087779065298964),(1876,9076798002144061571207),(1877,122060220833927),(1878,132506722246871),(1879,9335137996365948010660),(1880,74356907868128918665224327),(1881,1153045214564942040),(1882,139104798646453),(1883,1616845598379098182),(1884,14093875475599671697463),(1885,12987016787982039588881),(1886,1139529467276443801),(1887,9445746396616225063065),(1888,990910679572709523),(1889,1044962122512498852),(1890,9445872495206566863053),(1891,1013431976446263501),(1892,1396151622304178198),(1893,11437373174605322559513),(1894,1135039063399170237),(1895,135255434133673),(1896,13577312605486631624745),(1897,15680241429891399680048),(1898,972877036053012630),(1899,4058720597062372016160),(1900,120960709206169),(1901,8892253978219376681096),(1902,9445872508951536083125),(1903,9445818463007429746864),(1904,9076798003793396162710),(1905,8560329682331811217544),(1906,1013428673683046548),(1907,9445746397716004733009),(1908,7932955736241568268438),(1909,126457663250599),(1910,1108001519562055830),(1911,9335065929974743187652),(1912,1040432131183288470),(1913,959366238378950809),(1914,127557644509337),(1915,1837521980522930254),(1916,810740302977540228),(1917,70126147164367078200475797),(1918,11806479192865823432736),(1919,103374594981762691779313686),(1920,84122639941766),(1921,51509674085803495879067913687473897476),(1922,1085493418707574937),(1923,131957436039345),(1924,1031427681311695017),(1925,12618036870511105581135),(1926,1040435979809603750),(1927,1837528577726980174),(1928,3320765255824324354092),(1929,1153056760108163285),(1930,71335183677961894706446504),(1931,1153060608130326709),(1932,1040457421293019305),(1933,117110270763172),(1934,4612181467719021535264),(1935,1842018980395655174),(1936,15385147560759206117436),(1937,15237433991081979469849),(1938,517280375533267470266346813816649917022214),(1939,762589200042650530362150666244),(1940,1139516820744831124),(1941,15385147558008279416877),(1942,1468229559052197894),(1943,115465033783040500491018262),(1944,1400655222401368112),(1945,4501446958431162843186),(1946,100617260572735),(1947,959382182505652377),(1948,959366238378991749),(1949,10330361346455935025169),(1950,116010624778388),(1951,1153027620231151769),(1952,549495783079452719),(1953,1400686561704026167),(1954,4706086072895540253909463344054357),(1955,1720497661390233703),(1956,14093875484396838723671),(1957,1044952223686361241),(1958,1720443784515035223),(1959,131406002446470),(1960,609136625549358436973200851078),(1961,103366625956788304536084501),(1962,132506655039641),(1963,1107989974488637606),(1964,140753059455129),(1965,37783101282035264005832754),(1966,15571026103),(1967,1950091627557437476),(1968,1153060607592603709),(1969,633901773527669423098173849748),(1970,1333140808999944228),(1971,8560298174179735691416),(1972,1153060609606721724),(1973,8707903660213745164501),(1974,9445746396616225054880),(1975,37480131907821365780660300),(1976,1657386791521067056),(1977,1126004373065261239),(1978,1391662868097286164),(1979,1139529467410686105),(1980,4612122914324513988628),(1981,7969754636150751002757),(1982,77380144799408473028952209),(1983,11363649242107862130708),(1984,1153060605781024817),(1985,83572547723273),(1986,71335183677961896854192325),(1987,9335137996365948010708),(1988,140753663090857),(1989,30528992813381748808515604),(1990,28412966877236173258014740),(1991,1031421083033845924),(1992,1396149423549374502),(1993,1540284404713799702),(1994,693271812246240726328182636550),(1995,12617996332616565071891),(1996,8560113501852780404871),(1997,255042852133805447216663412740),(1998,465523393665058907057361380230751223595012),(1999,1010261835363606417278461640772),(2000,56494725369673081613575009960063975428),(2001,1396163716931960851),(2002,7969961813278951940243),(2003,84122774061188),(2004,131947905556497),(2005,3209981195393813356548),(2006,9445818456959444689056),(2007,1657386790648406055),(2008,9335065929424987373764),(2009,126041880375618785197236244),(2010,130881605044285370578313236),(2011,7464233777429770628539699872514124),(2012,36876406926330942429200416),(2013,2398346975800010866710),(2014,999917878961578119),(2015,7220817623877866079342033702862884),(2016,210014103625815),(2017,8302034716959037333646),(2018,1837524728295251974),(2019,3505273228957730586668),(2020,1715907196317302832),(2021,11363577188362718978073),(2022,1013429776953213073),(2023,123709689569425),(2024,1022438075987951764),(2025,1585320401457225760),(2026,1139543212446908631),(2027,125908578394281),(2028,139104395919575),(2029,8560113505701406646407),(2030,135801900679222),(2031,74357719601440899416244374),(2032,1157541660789178452),(2033,131956831281231),(2034,1080983215097413656),(2035,139104395649193),(2036,30829305680793252013326340),(2037,191870819483724),(2038,210469454010749894714980565017),(2039,9076870067985376010409),(2040,7383678546518012167724833513504809),(2041,17531416839961858464342022),(2042,1720435536634175550),(2043,139104731537623),(2044,29319808824936074953621524),(2045,1720435537305329726),(2046,28412966877248818111520788),(2047,115758373907303380237869141),(2048,122113313990051685577596960),(2049,1612349146650796070),(2050,124833028351988749761298454),(2051,130881457479341079802462230),(2052,1044931881915957381),(2053,1153060608667254963),(2054,67103352950413652806238343),(2055,1918569482702643314692),(2056,1783478785128718412),(2057,1031423832416788613),(2058,11437373172956055117849),(2059,1071983720276615337),(2060,9445746397715736731808),(2061,117661570228361),(2062,3763541157889266212870),(2063,609138438938087858917432672390),(2064,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2694811c6c71319 0x409e3208a90a04b 0x1782814c76b026d 0x18643ae4dd59baa) (w 0x21e65a18878a057 0xc241cf82650ca5 0x25d452b82e72042 0x259c2df878b14f6)) (q (w 0x40b62d581cb0f1a 0x2b3c184502f8462 0x40c60e582e7046e 0x1362819c1011c3d) (w 0x17c11a50358202 0x3f162208fc4a06f 0x2f5619e83f517a9 0x19b281cc02f07e1))) (q (q (w 0x1a4c732503b8c22 0x2cf42e7503d8652 0x40fe0718140967b 0x3eaa820c10309a9) (w 0x326a821c4af0032 0x326e2b381950202 0x41162b38e7909b1 0x3ec2823c4f70811)) (q (w 0x126c7384fb18936 0x2a0427550498a96 0x25cc4d28a40a097 0x16fc1f181d49483) (w 0xd7c1b287a083ab 0x27be4f783bea09b 0x8143268f1f1e1d 0x281c18586e31572)))) (q (q (q (w 0x295c4bd8b2d0e0e 0x1f643ed8975134a 0x1b1c1cd82e7077e 0x72c817504f86ce) (w 0xbac66a502f83fa 0x14ac55d505185d2 0x1863a38060a0a7 0x1d1e1fe81051865)) (q (w 0x1b82619c1950785 0x22a282ac6c90a4e 0x2a042784f5f9ebe 0x1a741895057824e) (w 0x416e063875aa0b3 0x1d72758c0531d61 0xc1c1e2505d8c8a 0x41860808fbaa0bf))) (q (q (w 0x21565a988551919 0x72c7308a7d0ca5 0x1844420836b06c6 0x29f634d8ebc8ca7) (w 0x39e44cb88770e15 0x3af62b381010736 0x2f5a831c3e31f39 0x16344e788430d1a)) (q (w 0x41960fe8aa697af 0xc2c19380a70efd 0x303410282e72042 0x1b1c1b38b5b170a) (w 0x25ec45487430f92 0x419e1cd90231142 0x41144cb85d915f1 0xe6c75e85671cf2))))) (q (q (q (q (w 0x149461850458202 0x398411385dca0d3 0x3342835c96710b2 0x225444b8a7b0dd2) (w 0x2122668c5ab111e 0x2632836ce61204a 0x2294606866d076e 0x29ec42d897b10de)) (q (w 0x1b1c320861110ae 0x41c607384c6a0df 0xf12839c0e70289 0x184c3ae4aa5954a) (w 0x265c43b50758c2a 0x4045048877932a 0x2bcc5e349958736 0x41de8378c3a95e7))) (q (q (w 0xc2283cc0650291 0x3f24606507b8396 0x41fe2908c7aa0fb 0x42068118a0d077d) (w 0x62c841c04d0815 0x336c5cb508589d2 0xf641ae830aa10f 0x40d62b39034a113)) (q (w 0x1c12845c2e90611 0x8da846c5690c9a 0x2c2a0e3c1c7055a 0x2c2e24f82fb023a) (w 0x423e0e683e30b81 0x36d2848ccdb0269 0x393c2695093872e 0x2a467e4e4f888a)))) (q (q (q (w 0x4256323867099fb 0x7ec5cd5097888e 0xae41df5099972e 0x163c2928ce0a137) (w 0x3fc220509d8b1a 0xd8c371509f81f6 0x428e3ae90a18d96 0x2e5a852c46b0eb9)) (q (w 0x2f1a853ccdb0c92 0xad41df50a98d8e 0x33842c750ab86d2 0x3bf60ca8efca15b) (w 0x42be3d1882d0a6d 0x109c85750b18ada 0xec01c903ca167 0x1d4c3c1503d8202))) (q (q (w 0xe5c3cf50b58412 0x123c5e250b7873a 0x42e601284ca978b 0x42ee38c85531d09) (w 0x1782561c0f11585 0x1a242ee50bd83ea 0x43063208bc7217f 0x2e6a81fc06f207d)) (q (w 0x8143a350c3820a 0xa0c14385dc8e8f 0x2cb41138308a18b 0x1f8c3e48743077e) (w 0x41ce0d99072844f 0x3a8a433c2fb10cd 0x33c5cd4ea3832e 0x16407f8136a18f)))))) (q (q (q (q (q (w 0xec0208234a193 0x1cc485b50cb8802 0x433e71184aea19b 0x427c22083fd09ad) (w 0x434e85b8ff4a1a3 0x364e1f08d93095d 0x3e7e3f783e71f3d 0x15b4269844d13e1)) (q (w 0x435e2bc841aa1ab 0x14da86cc19100c5 0x6b42d350db9062 0x437e79684d2a1bb) (w 0x4386209874f00c5 0x1b8a871c56b0825 0x154420d50e58c3a 0x17c11b45518a82))) (q (q (w 0x43a684f8ef6a1cf 0x1c12875c0410465 0x43be37e90ed8d8a 0x1b8a76ec7151db9) (w 0x7ac00650f18d96 0x43d60fd8fc4a1e7 0x8da87bc39b0e0d 0x109c71150f984c2)) (q (w 0x43f600a8e22a1f7 0x4dc22580151635 0x54c0c150ff89ae 0x258c28790fea203) (w 0x123c25884b3084e 0x440e2ec870aa1ff 0x104a178c73105e1 0x15ac2b686c7178a)))) (q (q (q (w 0xd940e8830ea20b 0x44261dc8a82a20f 0xe8a86cc03b21b1 0x71c85b47d58faa) (w 0x43961b490e4a217 0x3f0420085d710f9 0x14364d284110a1a 0x43c2886c0e514d9)) (q (w 0x2c34711510f86c2 0xf72586d0fd03fa 0x1d72888c3810e32 0x21f2889c3f703f2) (w 0x40835115868a 0x109c77b8b1b0ebe 0xeac3eb475f8a46 0x43046498a4aa22f))) (q (q (w 0x446610e85f29927 0x2d4637d8b5107ad 0x1a5c3628db1066d 0x2f343078db29b63) (w 0x446d04db38dfe 0x1114226866a9b43 0xa961528b96a237 0x44760e28365061d)) (q (w 0x104a82dc0cf20b5 0x1c2c384844d0d9a 0x36361d88d8ca23f 0x9dc4db51218fae) (w 0xc3c1328620a247 0xf5a892c1cb1006 0xe7c6c55127936e 0xb9c0e289869b17))))) (q (q (q (q (w 0x21c02a51298396 0x44b62268fc4a257 0xf9a897c4450b1d 0x109c29b882d0fd6) (w 0x20b61c388f88fd7 0x2f0a898c42b0c45 0xa92899c52f0a4e 0x154c48f42a5855e)) (q (w 0x9f40308232855f 0xa965cd8b97054a 0x8c2845c3632115 0x21f2152ccd5054a) (w 0x12ca368cb970da2 0xf5a87dc4b121f6 0x1a343705135870e 0xc8e19183bea26f))) (q (q (w 0x8ca875c03b21d5 0x43ac26b803d006e 0x12c485984b2a1d7 0x44ee369841aa273) (w 0x3be27b8cf71215d 0x14247b84ef98052 0xd941df4f71a12e 0xc06180887ca27b)) (q (w 0xc9c0fe87011109 0x142429b47018652 0x7f42f048859b06 0x143e28790b08bc3) (w 0x231a6c1c0191635 0x109c28750b1a21a 0x143e4ef84b10966 0x345289fc5f90b99)))) (q (q (q (w 0x18c40f64d158206 0x44fe2d7913ea283 0x1d6a88ac2ed2229 0x112c80e5143814e) (w 0x69c0d788cca28b 0xf3e39083cea28f 0x19ca8a4c1230665 0xe643cf514b8572)) (q (w 0x453e0fe9144a29b 0x34b28a8c1a1122d 0x6ec50f4d2d8342 0x18a42e74a1f86fe) (w 0xf4a8a9c60703ba 0x6bc1eb51559436 0x456617a8a1aa2af 0xf741eb83a51435))) (q (q (w 0x456e06688c2874b 0x1ec01948e991d2 0x1bae1b386ea8067 0xc228aec03b09ad) (w 0x1c4459515f8d1a 0x17f62fe8ec2a2c3 0xc243bf825b077d 0xd7c1b2879e8eff)) (q (w 0x459608e800ca2c7 0x459e46680cd11e5 0x170a8afd15f0dc9 0x7842fe45c38c22) (w 0x45a6045809c8bfb 0xb2616482d504ad 0x5cc0b6807d11b5 0x54c8aa516b9662))))))) (q (q (q (q (q (q (w 0x45b60ec8bb2a2ab 0xc228b7c01b21f5 0x2bea8b8c36503a2 0x1914338517387c6) (w 0x427c2228412a2eb 0x32c2c78d1d1fa6 0x328bbc567025a 0x26dc8aa517992be)) (q (w 0x2128bec16d22f7 0x5a41e9843d05ba 0x77c8bd89b722fa 0x68421ec31b03b2) (w 0x6bc480517b86fe 0x45fe1099148a2fb 0x31661c08c591475 0x502390c721143d))) (q (q (w 0x26da50fc0690222 0x3cfc1ee918185a2 0x460e50d8ca49e7f 0x221a142c2850411) (w 0x32c220488785e6 0x19243835185818a 0x46261d88a6aa30f 0x259c4ef85ab1b25)) (q (w 0x3b0e0f08ec2a317 0xfdc5e386cd215d 0x3c646178feea31b 0x30450c4fef8d6a) (w 0x98e13183089433 0x95a8c7c0cd118d 0x45525d5cd8d1756 0x35741df515580ee)))) (q (q (q (w 0x464e16f8b88a323 0x450a8cac6490cd9 0x446c7e25197807e 0x40240f98240a333) (w 0x4676034800ca337 0x467e10387851785 0x75a103c283040d 0xa1438551a184c2)) (q (w 0x159c48f4285965a 0x6c2dc8e22a347 0x4696259830d084e 0x1da16cc2d907b1) (w 0xe9461e91a7858a 0x3b960898ee4874b 0x35e28d4c1131665 0xc545ef8b4f1b1a))) (q (q (w 0x17ca6bcc2f30d62 0x17ba7a8c6031ea2 0x140c0a251ab985e 0x2d0433851ad836a) (w 0x258c8bb84d2a35f 0x45de2478b4b13d2 0xe960d0871f0749 0xa1c132c2650f99)) (q (w 0x27c437286e10682 0x46c6363852b12c2 0xec46c68b4f22d9 0x70c4b38e60a2db) (w 0x259c0ea84b2a367 0x3bc71f41d593be 0x32f26bccd7901ba 0x35e64768d7922da))))) (q (q (q (q (w 0x2d2c42d88a72181 0x67408b516d9046 0x318e3888c62822f 0x95c16a901b048d) (w 0x211c14d8c2f08ba 0x1a9c19986031312 0xb56358833905f2 0x30328dac6031719)) (q (w 0x28248d844ef89de 0x207c5a5897b114e 0x10f28d8c56712c6 0x195c2f7443d86fe) (w 0x46e62a0841aa36f 0x39928ddc47f0835 0xf8485749db93b6 0x159c73c8962a15f))) (q (q (w 0x43fa8dfc101237b 0x1f1c4ef87691696 0x39421e51c18f82 0x35060338d40887b) (w 0x3152620c6411881 0x18c412b4c55871a 0x4716146818aa387 0x3c2463e8ac704ad)) (q (w 0x914124828b071a 0x46b450f8fa69e13 0x6a456a81a901ca 0x1c6c36151c78a06) (w 0x3e9a8e5c60b2393 0x473e0a291cd9c42 0x28228e8cd7911f5 0x159c37291d3934e)))) (q (q (q (w 0xdfc48f890b0a56 0x1b1c072831b06ba 0x22cc0cb8b6ea3ab 0x242c51b8e9706ba) (w 0x287c21e80f7001a 0x67429585672362 0x1b1c8ea81df123e 0x10f607291d1238e)) (q (w 0x253c20987470881 0x4746037919ca38f 0x2d3c12b82f51bad 0x10f621e8926a3ab) (w 0x173a8ebd025111d 0x3e9c0a251d995b2 0xc6a50fca1f23b7 0x37b28eec0e5169e))) (q (q (w 0x10c475f51df8a06 0x21ea8f0c87f0dee 0x1a412351e38fc6 0x1a9c2f78f510522) (w 0xe348ea8dd70422 0x317c5318c5ca3cb 0x1b344a78fbe94c7 0x1ec44b38af10d9e)) (q (w 0x9ec17288a11146 0xe348ea8dd70e16 0x123c2b386410736 0x31762d581d90386) (w 0x242a62fcd270b81 0x247c62a88fb18ba 0x248c6b3892523be 0x31d60d98c7498bb)))))) (q (q (q (q (q (w 0x35e421e8c5d0e26 0x180c0ec91e498bb 0x10f462a84cd18ba 0x349e1fe844098bb) (w 0x10f462e838d142d 0x3c2262ec92101ca 0x17c48e88dd783c2 0x10f621e8c5d0c12)) (q (w 0xe6c08088691135 0x23442f8c6c7181a 0x21a64a6894b122a 0x16ac4928f5b124d) (w 0xc5c1ae82e510d2 0x1e040ea48698636 0x265445082b5220a 0x19041cd87071522))) (q (q (w 0x24944858bad0d8e 0x248c2d588c7124e 0x23ec43480c103ab 0x1e06247871b0e3e) (w 0x23ec434837d2305 0x123c18d831705ea 0x75624781d490d3 0xdfc5c491590625)) (q (w 0x21a406088fb03aa 0x8943c086bd0c16 0x1e06490843d1af2 0x21a610882c70481) (w 0x249c49285f11215 0xc5c1ae82e5118e 0x64445945f18636 0x914409806718bb)))) (q (q (q (w 0x1fd401a82170802 0x3740778bc3001a 0x265429785270ada 0x242c5d686c716da) (w 0x17c406088c7124e 0x10f46bc848f11f6 0x2e3438f8c150baa 0x17c649087810c06)) (q (w 0x46c23c0c60b1825 0x231c493891f0202 0x35e42f8881391f6 0x120c45945f1887a) (w 0x6442af81670b46 0xe6c6848995031e 0x59e08080c106ba 0x242c16f837d1949))) (q (q (w 0x23ec463892702ce 0x1a7418b90590e36 0x23ec1bf81d482cf 0x10f46bc822502ce) (w 0xc5c06090590d5a 0x248440985f10d3a 0x46520b3c43d1af2 0xc7c38341d59aba)) (q (w 0x29ec4d2887d0bba 0x16ac3208e611092 0x304e0208fc48be3 0x1f244b9832b1cca) (w 0x329608088531092 0x308c684c7c1064d 0x170c2df84ad0d22 0x123c06280cb194a))))) (q (q (q (q (w 0x43647324ca58202 0x1da45a58135026e 0x21444cd4d5d8202 0x20641f18d5d0f8e) (w 0x32945b691330e96 0x242c1cd89950ada 0x248c3018b8d0e3e 0x89424786c70be2)) (q (w 0xf8462f474b8202 0x46145cd84132266 0x1d2a40cc0c50196 0x231c4938925175a) (w 0x70c21e8d7911f6 0x40a4413474b82ce 0x2ae0a780aa9337 0x317e3c0874b1241))) (q (q (w 0x206457888590e8d 0x1c1c2b6856b1146 0x1a141cd863f132a 0xddc1bf82c91216) (w 0x1b1c24780c1142e 0x242a40cc5ab124e 0xbbc34a8d5d0e42 0x15ac209874f21a2)) (q (w 0x123c732896307ee 0x1d3e3638101044a 0x1c8461890f71215 0x16fc17685270c3a) (w 0x259c3d888a70962 0x1d3c40f8b4b13be 0x206453283e107c6 0x249c49186c70b56)))) (q (q (q (w 0x182c38d88fb118e 0x10f46bc848f0e96 0x1ab40b381d90386 0x204a0b3c92118be) (w 0x59e21e81671af2 0x298a390ceb51acd 0x1c3c361474b871a 0x1ab4767474f8c16)) (q (w 0x183c0e185f09027 0x1a8c36286ff0626 0x16041578a95071a 0x46d4491848f0e22) (w 0x23ec39089250e22 0x185412d866c8be3 0x80c1cf8f111f7e 0x229c2ee8a4b1f82))) (q (q (w 0x259c8c5885b10ea 0x207c4118b4b07ee 0x19042d589631ca2 0x204c49289230ace) (w 0x17c4282891f0e9e 0x12a447d88c70202 0x10f46bc848f099a 0x173a0b3c92102ce)) (q (w 0x3b0c8da8735161e 0x17c60f086090b5e 0x9d421b87810c75 0xc6c2e885cf0d3a) (w 0x7843048c7f062e 0x173c0178ad88e43 0xa847c747358ba2 0x4704195908103ea)))))))) (q (q (q (q (q (q (q (w 0x231c493839b0202 0x248c492890b11f6 0x1e0435e835d0e3e 0x30439a869918fa) (w 0x78430485b30e42 0xc5a2f8c4a90be2 0x1c8634c869d0e6a 0x1af428287110be1)) (q (w 0x18240f087210d82 0x35e426684a902ce 0x37946da4167887a 0x226221ec6cf05da) (w 0xbd450245f1a2ee 0x2d3c3c0c3150636 0x28161698d409033 0x159423583f71801))) (q (q (w 0x191410185dc94c7 0x2c3e30b902a95b3 0x12ba0b3c16711d9 0x1a24272484d909a) (w 0x1844257884d14e2 0x12cc009809a89cb 0x21623c80848137 0x1b8262fd03d026d)) (q (w 0x213453886891132 0x329630d83e1095e 0x2bf26a0cb5d0271 0x154c7594d5d87e2) (w 0x216c45389ac9af3 0x193426988231696 0x1afa4d6c3f70ada 0x1ac44a08de58a06)))) (q (q (q (w 0x140c8e54eb59f12 0x78439086bc9d87 0x3943a54ecf8c12 0xf5c31889b68e97) (w 0xc142e04f098df2 0x277c4b387b10966 0x3d6e0e98a5e9e23 0xbac2b690d11e1d)) (q (w 0x20440e98d9d12c6 0x12cc5328e5f103e 0x16ac363848f1e22 0x16ec6db4d9d819a) (w 0x207c3a1897b061e 0x407272fc367104e 0x258c26b856d0076 0x123c3b1881f026e))) (q (q (w 0x3c461ce91908077 0xc3c88381d31e4e 0x1f6c450881b0e86 0x46627c7c4b31516) (w 0x16ac02080c7019e 0x21d4194830b09ae 0x1f243a1897310fa 0x303444d888f112e)) (q (w 0x40a61738611091e 0xaac209864b0cd9 0x74c0e88f27213e 0x225c3de874310ea) (w 0x46b2325c0ff1136 0x3852815c503239a 0x40ac06b800d00d2 0x3856281819d15aa))))) (q (q (q (q (w 0x134a815c2ab2329 0x3c9c7e3875d07f2 0x416618582e92056 0x1ef4883852703a6) (w 0xea86cc73f096a 0x1b1c25a8a8b1b3a 0x24926cec527091e 0x4147f451598e36)) (q (w 0x59a8c1cac520ce 0xf8c82c5191a31e 0x12d425991070a4e 0x27d443a919116da) (w 0x225444b874312e6 0x123c606889b111e 0x1b1c0b3861106ce 0x456670a9159096b))) (q (q (w 0xe6c4b789dd2029 0x46664699191920e 0x23a417391832051 0xbfc11280c7019e) (w 0x21d4815889b0f92 0xd9c3638c0d112e 0x21d486c861102ce 0x223c44b874312e6)) (q (w 0x123c3638c0d1136 0x4366308816706ce 0x122a8acd159124d 0x85416a51838c7e) (w 0x2994180881085ab 0xfdc72843018966 0x46744da51ad8ada 0x2b5450f811301ae)))) (q (q (q (w 0x3f2a4dac503036a 0xaac454875d0e86 0x420481189ad04b2 0xd9c24783931b1a) (w 0x287e55d85270a5e 0x405256ac6651b6d 0x24828d8c1012382 0x1d0c3bf5159a2b2)) (q (w 0x1d1c78f477f8fc6 0x2d2c3d6830b0b5a 0x44143d88bc510b6 0x1f1c2b6856b14ae) (w 0xc9c44587c10f8a 0xd9c24786c70736 0x29c487f45ad85ce 0x1ecc3dd89730ed2))) (q (q (w 0x3d42882c96f21ff 0x1ac42d791cd842a 0x18244e18f5ca3a3 0x104c6938c26a3ab) (w 0xbac19a91ad03ea 0x43fc18582e50d22 0x3c4918641143e 0x474091800d23a2)) (q (w 0xd9c2d984cd124a 0x334358848f01ee 0x59c55d85270a5e 0x23ea613c58123aa) (w 0x16cc0b38c270b5a 0x2e446db4c2781ee 0x173c1ef860f0966 0x1d8c09b4d278ba2)))))) (q (q (q (q (q (w 0x474600d80131516 0x47448688b1b1d35 0x241432091ad0826 0xbac0e18d270b5e) (w 0x149c185830f0d22 0x23a455d90ff0a5e 0x36345aa4e9b9186 0xcdc3538d2696ab)) (q (w 0x123c5d58a1f03ba 0x325c0b380cd0d8e 0x270c64b8fef1246 0x18247ae86b1124a) (w 0x16047ae859b0b2a 0x248a50fc6090e36 0x313c47d892520ce 0x3a6a64bc1670a06))) (q (q (w 0x16cc17f848f0b5a 0x1fea693c6c706ce 0x4143bf8f1f0f5e 0x23a4173839b20ce) (w 0xd9c17f848f018e 0x1f6c5c347fb8d8e 0x1dfc52b889b1152 0xe6c08281030616)) (q (w 0x23a6363836705ce 0x466469387fb11f6 0x18242d98225192e 0x44125c3c16706ce) (w 0x287c5c34c978202 0x249c38d9159184e 0xc242dd86ea943f 0xd9c52b897b1e42)))) (q (q (q (w 0x11d2613c2e70a56 0x16342c5880f032e 0x1d1c4a785611e3e 0x33c063848f238e) (w 0xca42258c128e8f 0x304e24784d712c6 0x40445b38f2d0b15 0x2ae45a389629a4f)) (q (w 0x248a74dc52b0ace 0xb9c60951058c06 0x2e6c1fe88fb22b3 0x258c2589011018e) (w 0x1f244b989f509ae 0xf8c44d888f112a 0x249430884e50dd6 0x123c0b3852b194a))) (q (q (w 0xd9c74d891e89cb 0x225482d8b9ea023 0x123c4108ab9007e 0x247c5cfc52b06ce) (w 0x40460b3831d2022 0x1ec418485b70dc5 0x2e7a2dbca5712f6 0x159c74d8ab923a6)) (q (w 0x14ac095816706ce 0x2f2a8ccca1f123e 0x3a5c4594bcb832e 0x27d425880c11796) (w 0x249430886eb112a 0x474e2958167091e 0xaf42c889eb0789 0x3a5c45d8fa9032e))))) (q (q (q (q (w 0x474c4a3873f0182 0x27ae295816706ce 0x323250fca1f123d 0x2e7c74d4e5d9cba) (w 0x70c7304b9f86ce 0x414c18e8b9e9d37 0x228475c51d382ce 0x414c8e988c3184e)) (q (w 0x287c82988cf02ce 0x328ccc1672332 0x466449351d3985a 0x47560ce903ea333) (w 0x88a8f2d0ff0615 0x1dfc45451e78516 0xe6c75c803d0eff 0x31c1738aa7237a))) (q (q (w 0x2e7c29583670e7e 0x16cc8298225173f 0x249c8cc8a1f02ce 0xb4403b83d2943f) (w 0x19c2535cb5514d6 0x1d728ccc4690542 0x40a487f51e98c8e 0x1d72814c0cd12de)) (q (w 0x46b48f5c52f0a4e 0x123c30885ab16da 0x242a8f6c6410d8e 0x47b28f7ca1f0e3e) (w 0x1b028f6c6c71e82 0x47bc48f51f18c12 0x1d042dc84b2a3df 0xec52b89df0f62)))) (q (q (q (w 0x47b45b6852f0a4e 0xb9c066848f0c22 0x404814836b06c6 0x6c04d50298d8e) (w 0xe8439e877b03ae 0x47b650f890a8137 0x69c535c3ab14d5 0x1c74469811323e7)) (q (w 0x47de08988c6a3eb 0x1b1c7a686630dc1 0x207c5a5897b114e 0x5028fcc963139a) (w 0x2f1c4685161a2c2 0x229c8b082d50d8e 0x3045a5818f08e2 0x271c4b18dfb139a))) (q (q (w 0x14ac24784cd0ace 0x3d343318b6ca3f7 0x162c295848f0d8e 0x20444ef89a51072) (w 0x47cc8f651fd8962 0x31c0678fa0a3e7 0xfc4ef8bc50962 0x2bcc1fb85b51142)) (q (w 0x1b1c4688641178e 0x47ec2b391f305aa 0x123c26691f523ee 0x47bc29591ed02ce) (w 0x14ac2b391f8a3e7 0x1ddc3cf51f581ee 0x207c2388f2b0332 0x37ec4e683a1073e))))))) (q (q (q (q (q (q (w 0x24923bbc88b12c6 0x47bc8f6871d23ea 0x63c23891609e57 0x271c6fd89cd0182) (w 0x433a4e6c52b091e 0x20e430b861113be 0x3ea4867c58b12fe 0x14ac06080cf22c2)) (q (w 0x14ac24791fca3ef 0x23ec08291f6a3f3 0x47e4063848f034e 0x38ea4e6c9cd0d8e) (w 0x159c4e64e3b87be 0x47bc8f6871d02ce 0x14ac2478776a3ef 0x3cb23bbc2e70ace))) (q (q (w 0x6644f18f1d0c82 0x159c295848f08e2 0x1ca43fc8773219e 0x33c3bb81051e3e) (w 0x1b1c2b391f9018e 0x249479591f71186 0x59c247852b23e6 0x47b438e91ef143e)) (q (w 0x29ac4834199924e 0x271c8a880f70202 0x1dce066852b0ace 0x1642535c56723f1) (w 0x1dca795c19308e2 0x249c3b9c0cd14d6 0x59c8f6871d0332 0x324a0ccd1ef143e)))) (q (q (q (w 0x208c5a5885b114e 0x286c1e48f56943f 0xc9c2db87c09e5b 0x1b1c1b3848f0b5a) (w 0xfc22d6c39b05ce 0x269c75c45b788fa 0x1fcc6934f579572 0x456408287291736)) (q (w 0x207c41c88570e8e 0x123c6138ca50f82 0x14ac39f80cf018e 0x437c2c5474786ce) (w 0x21d40e89058984f 0x225c3de8e5f0e86 0x18446068d9d1136 0x1b1c0668367091e))) (q (q (w 0x474455d85270a5e 0x1844606864b0f7a 0x14bc36380cd06ce 0x162a325cabb0a4e) (w 0x169a4f0c4b113c2 0x18fc3414ca588fa 0x159c7a686e10b16 0x26c19346838d8e)) (q (w 0x47041b1836b0e82 0x1ac48e6409ba1fe 0x36760cc8f889a4f 0x23ec72fc1010b59) (w 0x3b0c0b388c71216 0x4044b14d9d9b3a 0x36766ce89269f13 0x234a82cc609197d))))) (q (q (q (q (w 0x233a25ace15096a 0x231225ac4b5136a 0x1b0a25ac4b5136a 0x367425a49b58c06) (w 0x1fea25ac19920b2 0x234c46185ad21b2 0x23a23fdc167044a 0x230c3fd85ad21b2)) (q (w 0x59c1128e1511a6 0x12d66ce84b51216 0x12d625a8e1511a9 0x3674492864b1241) (w 0x59c25a819920b2 0x43648c845ad9216 0x192e0b383670256 0x325a3fdc15502d5))) (q (q (w 0x2e1c48148e9819a 0x59c1b3864b11d2 0x23e481489168c97 0x16b46ce84b50c96) (w 0x26c4744b8782ce 0x23e41738101170e 0x89424785ad0c96 0x59c25a80cd1b3a)) (q (w 0x4044485409b924e 0x414c48f44b58136 0x26c25a890b02ce 0x27ac07b84e4896b) (w 0x23ec46387470cc2 0x13962d98167123e 0x247a2d6c6090d79 0x13940b38225173e)))) (q (q (q (w 0x414c72f890089cb 0x12d404d816709ca 0x159c4e3409b9216 0x249a272c101096b) (w 0x1ac46f2409b8136 0x1d1e48f88c70c97 0x27ae79f91a71711 0x2e1e49f88d1037e)) (q (w 0x27aa342c29b0d09 0x46d45c349eb834e 0x3cfc1ae8c0c970f 0x123c363887d111e) (w 0x6fc17385ab124a 0x26c0cc86c30c16 0x23ec48f88c702ce 0x6643a38b871386))) (q (q (w 0xb7c34141bf8136 0x16d629585b48e8f 0x2d825c3d1b51245 0x22843414b618366) (w 0x21f43d8888f106e 0x2d8447d82e70d8e 0x16ac295848f05be 0x19042da4683970e)) (q (w 0x231c5c38683124a 0x66404d8167037e 0xf6c1288684837f 0x7ca2dac1bb1856) (w 0x1ab47a84683a012 0xb7c2da891e8d0b 0x16cc04d81990c16 0x23ec814892485bf)))))) (q (q (q (q (q (w 0x26c0b3891f074a 0x1d1a16fc2df037e 0x20444d2809b0332 0x29c444c89df1072) (w 0x33416f852b0962 0x16d60b3848f037e 0xb7c04d83b50ee5 0x6fe2da8167037e)) (q (w 0xb7e04d81992325 0x24842dac6090d85 0x6fc0cc87479386 0x159c8fa89cc8ee7) (w 0x277c5e28f9e939b 0x41445083f71e3e 0x23443bb90a915e6 0x29ac06789cd1186))) (q (q (w 0x248482c91b5124a 0x59c24786c70ace 0x6fc04d83b50332 0xf5a16fc77305be) (w 0xd7480a83930342 0x23ec08088e92382 0x26c0cc892120b2 0x59c16f80cd037e)) (q (w 0xff47cd409b924e 0x6fe5ee8a4a8333 0x467a16fc3f52305 0x46b47e083fd0506) (w 0x462c61d8a4b2182 0x89424785ab0c82 0x229c411885b103e 0x3efa3b9c9631696)))) (q (q (q (w 0x1b3c56c879f03a2 0x259c3d8885b0f5a 0x207c41185290a46 0x123c4b189c7235a) (w 0x19042d582e70ace 0x27cc36691c68eef 0x462c3d88af110b2 0x22a445088a30e86)) (q (w 0xb9c2b3848f1496 0x1dde3bb81030b56 0x12ca474c4710ce1 0x277c18690fb0036) (w 0xaf41e149cd94ae 0x1db43bd4b61832e 0xd7c0eb8523029e 0x4081872f06ca))) (q (q (w 0x2734185830d0962 0x123c1738a5713be 0x12cc85784b083af 0xf848b94c2b93be) (w 0x12c400d87ea992f 0x295c4ef830d0966 0xb9c24783270f82 0x36761f18f5a8fd7)) (q (w 0x379616982c704ad 0xa1440885d915cd 0x123c7ff84af0e16 0x18843cc83be95cf) (w 0x92c13e87e312ce 0xa147f488a91142 0x2b9c2948ef7135a 0x1b6c112848f16b6))))) (q (q (q (q (w 0x3c7c432839b0136 0x46f408287290f06 0x18860b380c7019e 0x12bc4fd8529223d) (w 0x1f244ef8b4b1152 0x1e6624787c10f8e 0x188453f889d0849 0x41478f839b0f32)) (q (w 0x2b92310c167237a 0x26b488f8285169a 0x89424784131ffe 0x3a244b1479982ce) (w 0x65c4f68b60913b 0x16ac10186d093db 0x20e41929171184e 0x277c3e4874312e6))) (q (q (w 0x1b46173881b1022 0xa124f6c47113d9 0x26944fd870b0bb2 0x1ca45ad878312e6) (w 0x206c40881d30f92 0xe6c24784b314be 0xa168de8103020a 0x42b2368c6d10961)) (q (w 0xd941dc87a11ff2 0x2ac3944a5f891e 0x27cc03187490ede 0x39ec40d835f0e86) (w 0xf8c87040ab8966 0x4dc0c880ab07c2 0x3346158763026a 0x1a341808f8e8157)))) (q (q (q (w 0xbac64b83018d22 0x2e5c309902a8e93 0x27cc2208b9b0826 0x206c1b2835f0e86) (w 0x2b9e64b84b31cf6 0x30ac055887101f6 0x1b6c112848f0e92 0x2ae0b380cd0136)) (q (w 0x1d8c40f915d026d 0x277c89c4b4d81fe 0x12c41f190e8984f 0x19ca64bc48f0966) (w 0x20048694e158556 0x14de85985370c8e 0x1ff418784731a71 0x1c2485b83b90776))) (q (q (w 0xf8429b84110d9a 0x21d445391070966 0x2d2c0c8874313be 0x3e34413881f1046) (w 0x1b6c2478963138e 0xeee0b380cd0136 0x1d24615887115cd 0xf8c84f90da8a6f)) (q (w 0x33424784b30962 0x3fd41db867095cf 0x269443a830b1c9e 0x204440b874312e6) (w 0x191c2068ae71036 0xeec07d80ff0a6e 0x59c04d86db019a 0xaac1444ae7891e))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c85b844f0416 0x1e0c88384d31f3a 0x1ca4398874315e2 0x1c141f188a91146) (w 0x2b9c34682e90602 0x123c29b840d0c8e 0x33404d86db044a 0x3fc07d810102ce)) (q (w 0x42dc799420b8776 0x1cc42589107234a 0x134a144c4b307c6 0xa243d989730a1a) (w 0x12c41f1909f0ff2 0x3ec066848f0966 0x1c22206c6cd01fe 0x269488389f3219a))) (q (q (w 0x103440d88110e86 0x1b3407f80fb019a 0x2a3c0c88472881b 0x42dc1558649141e) (w 0x18544d0444f8f3e 0x203c227910703a2 0xc041f1909f0e62 0x103c206869105d2)) (q (w 0x3ec07f820b0822 0x59c066848f0776 0x27cc874858c8417 0x206c4ef87431072) (w 0xc060ca80cd192e 0xd7c2dd8e150f3d 0xc2c5ed84b30e62 0x277c43a910713e6)))) (q (q (q (w 0x210c41c883d0e86 0x123c180846b0b1e 0x3fc07d8195019a 0x3fc07d90fc8603) (w 0xe6c6158d088777 0xb9c247856d0ad6 0x8141fe8b34881b 0xe541cc8b988823)) (q (w 0x229c6c08b42889f 0x1e646878a7f032e 0xe6c31083e1095a 0x1cc43c38f1f101e) (w 0x14360b380c7019e 0x1faa2ddc3952299 0x281a310c56b0736 0x28bc362835d0efe))) (q (q (w 0x1dfe1cd82e71be6 0xdec59882c90cb1 0x377c1648ede86f7 0xb26303862506f6) (w 0x191c23589d10e09 0x3fe4180868d0e92 0x159c7c680ff091e 0x95a180c0cd032a)) (q (w 0xcf435382f9236e 0xc3a1bdc6b51b1a 0x295c4ef8a8b22de 0x1e661e287db0cb3) (w 0xee4413874312dd 0x3347fe8963113a 0x247a3f5c10105ce 0x274604d880f8e22))))) (q (q (q (q (w 0x404206c40d0c41 0x28be2b389d08c43 0x22f2573c1971715 0x44c6498e9705aa) (w 0x2d2c453882310b6 0x2f865f0809a9687 0x287c684c2d51245 0x23ec46384cd0226)) (q (w 0x34e6517896317c2 0x1ae47ed82671f31 0x34226c0c0690292 0x3cd45474d09899a) (w 0x3423882bd05f6 0x47540ce811722c2 0x35c6c0800c822f 0x2d540ce91d5022e))) (q (q (w 0x27445178d090c82 0xaf48d78ae6822f 0x45c4634b5588e2 0x26c387892511f6) (w 0x1c4c4858d3901ee 0x3b2448541178136 0x28bc4b188270f92 0x26c3898167022e)) (q (w 0x3dc06091609a13 0x28bc5f089ed033a 0x45c68489d10736 0x7cc6178e489a73) (w 0x91402a82d3058e 0x228202ac217048e 0x123c5258777139a 0x1523bbc39b05ce)))) (q (q (q (w 0x47540068923010e 0x1c41d986b90eee 0x34e48b088b301ae 0xbfc5f089ed033a) (w 0x3dc517809b0e1e 0x27446848103020a 0x231c08b839b02ce 0x15604d87131216)) (q (w 0x407486082071495 0x3f4c670846b0f12 0x269441c89fb0b1e 0x20444ef897314f6) (w 0x2a0c1ce8a5e822f 0x27344d2884306be 0x1d8c3b0876b0cb2 0x12cc87d80150276))) (q (q (w 0x1fac1128301022e 0x3fc5f0848f1ff2 0x3340ca8f8d01f6 0x59c4e88a2f00aa) (w 0x1545fa809a80ab 0x230c761890680ab 0x3ad446941179202 0x1f2476442079fce)) (q (w 0x1e266bc91668767 0x16823a7c74f1249 0x1e240ce891f055e 0xbfc2af85671386) (w 0x59c06680550136 0x1a6c34e80be8f13 0x344a081511ace 0x51403780690a06)))))) (q (q (q (q (q (w 0x231c060819d1432 0xb9c1cd889d01ee 0x15404d8207022e 0x2fe3c48167019a) (w 0xabc2d9869723c1 0x270c3a386bf123e 0x26c05f8661118e 0x2fe0b380cd00aa)) (q (w 0x31ac0cb835d16c5 0x3a5c77b89211166 0x3dc0828f1f0a1a 0x1a5c1cd91bd135a) (w 0x248c7f38d6711f6 0x26c24791b5124a 0x1e240b380c100aa 0x2a243bf4117817e))) (q (q (w 0x41428689210592 0x234c7f388c3237a 0x15404d8225022e 0x1e240b380cd018e) (w 0x2d0c47d4117817e 0x258c41387c91d92 0x22cc0d8916101ee 0x46d4491864116aa)) (q (w 0x59c0608055099a 0x231c08b80bf0f12 0x1d3a05fc167019a 0x45e04d812b1386) (w 0x231a103c4410f5d 0x32fc47d4117822e 0x14367f389248593 0x23ea3a7c55f1af1)))) (q (q (q (w 0x18843f5450d8a1a 0x1b6c0b381170a1a 0x26a08bc09b017e 0x1b44209450d8a1a) (w 0x2e6c1f087f31dee 0x367414287290882 0x4141cd8567091e 0x2d9a142d1bd0206)) (q (w 0x207c4508b5b2206 0x26b414281d70f82 0x159c05f8225091e 0x45c8de81050736) (w 0x1545c3850d02ce 0x75e51a88fa822f 0x441416442859386 0xff470084d68a1b))) (q (q (w 0x416449080ab01fe 0x15b408b8055091e 0x143414288fb0ad6 0x82c49040ab80aa) (w 0x23ec08b805520b2 0x2ae02a82850156 0x35c00680871485 0x6c41fa9161207e)) (q (w 0x287c45989fb00e2 0x1dcc32080f716aa 0x1afc49091050a0a 0x23ec3589059197e) (w 0x45c02a84cd0952 0x2ae05585670b02 0x41408185370e8d 0x15b42b5840d0202))))) (q (q (q (q (w 0x15404d86db091e 0x2ac0b38117017e 0x441474c89228417 0xa243668c2a850b) (w 0x22843a189df139a 0xa1452589ad1152 0x22744e181050206 0x1b6c247820b0fd6)) (q (w 0x45c05f80550136 0x2ac1cd816705ce 0x40c3bb8b868137 0x26c2b391bd020a) (w 0x59c05f81170156 0x2d042c7409b80aa 0x46041eb40ab8cd6 0xe1c0d080bf9712))) (q (q (w 0x1bec61890ec822f 0x25bc3a0835d04c2 0x209c5a58743114e 0xe7c29085230a52) (w 0x159c44e89c709aa 0x82e17380cd091e 0x209c37d87431739 0x123c4e384d50a42)) (q (w 0x34ec7174285819a 0x242c02a81168513 0x2fe0d780be822f 0xf8c206ca7b0931) (w 0x40b41868f8b0f66 0x143617381cb0b56 0x2c3453885290961 0x123c1858e7b0f76)))) (q (q (q (w 0x724894453785ce 0xf5415082310c43 0xe4c1cf853706ba 0x27343e0878d2042) (w 0xb9c2478103020a 0x40821eac50d03fa 0x15c1c982350f7e 0x6cc0a082a107ae)) (q (w 0x3041c388c71546 0x7f45bc80f707aa 0xb9c247856711ba 0x96c0e4898687ab) (w 0x408411a8233073e 0x5243e0878d00ae 0x40c08281a7139a 0x7f4173848f01ee))) (q (q (w 0x109c58d45378a1a 0x273425884b30002 0x1f041fb856b13be 0x10441948b3516f2) (w 0x123c28688c70a6e 0x14de0fe89c305ce 0x8d2208c1050821 0xca43e2878f1f02)) (q (w 0x5140a580f700ae 0x14dc06088c70366 0xf544e188dd03fa 0x29221eac2e7022e) (w 0x1b461eb8537851a 0x1a5c3b9c38718c5 0x392c49e4777a3be 0x4454310477f927e))))))) (q (q (q (q (q (q (w 0x1e2640d88110f92 0x24fa3d7c9f70961 0x1afc35688d10eee 0x81c3c447779386) (w 0x1d0c185830d0392 0x8da103c2e71036 0x6c1ee87898542 0x43ec25981b3002a)) (q (w 0x27343c68387040e 0xe4c386420785ce 0x11341c383d70df6 0x14842918529203a) (w 0x29c457284b10366 0x1ecc3dd8973134a 0x123c10381cb061a 0x414081856705ce))) (q (q (w 0xe4c0d99134840f 0x159c1738207113a 0x162c19d8236840f 0x22cc4908fa90396) (w 0x2a345a485210bf6 0x15c4918a49171a 0xa3444e80f70282 0x6cc1eb82a10726)) (q (w 0x81c06083871546 0x1ddc2b388dd118e 0x81e173811707aa 0x12b437f860f16bd) (w 0x119421943d58a42 0x305a226c65b08c2 0xa5c14d829d15b6 0x81c485470d8cba)))) (q (q (q (w 0x1ec43668198840f 0x258c728881f2316 0x30f23bbc5ab091e 0x3dc64946d18da2) (w 0x25cc53d89a509aa 0xbac0cc8af28fd7 0xeac47d489d8d1a 0x231c1c381b307ae)) (q (w 0x1ac447d4207840e 0x240c6358906930f 0x26b634b86b1105a 0x1ac4480882d18c5) (w 0x1b3c88949d18d2e 0x81e103890a93ef 0x214c42487950819 0xb9c2d581cb0b7e))) (q (q (w 0x286663a88ec881b 0x26da50fc31511d9 0xe041eb83dd0716 0x381c50c88ed027e) (w 0x28be67d88ec9433 0x23b4593813f1e11 0x1a7450f8697145e 0x45c46383871432)) (q (w 0x166466b4207840e 0x2c0250cc3811982 0xe2c12b86d505ea 0x81e103890a945f) (w 0x2dca386c44d0e19 0x2f042e64a439e9e 0x2eac0a88631158e 0x196c23284611442))))) (q (q (q (q (w 0x54608985af0bf6 0x19742048297182d 0xec4617415182a2 0x54410e8e450666) (w 0x2fd410341518226 0x28860c98bae840f 0x148445390ed0df5 0x2a264b189c71696)) (q (w 0x8dc40186690b15 0x1e543a1884f1072 0x4c440d881713be 0x72c0668bd70962) (w 0x22a47da88a08cd3 0x1bfc362860f0e0a 0x2a2433485210df6 0x19a60668567091e))) (q (q (w 0x12cc11485b911c9 0x1d0c4ef81370e82 0x207c5a586950ed6 0x258c5bc86c5104e) (w 0x123c08082e7050a 0x2a2647d85b9819a 0x12a4551c5051c0d 0x1604103812b099a)) (q (w 0xe1c66c83d89603 0x82c36a8393117a 0xa14445818f0326 0x3342b381011ffa) (w 0xa160c98f3a8417 0x2c360c98b8b12ae 0x7e436787d519c1 0x2f1c5258fc10b16)))) (q (q (q (w 0x29ec4d288392182 0x123c258881113be 0x358a367c6410ace 0x1bfc36a863119ee) (w 0x2c3436785210df6 0x20b432086691206 0x19a62b380cd0342 0x2992367c3731175)) (q (w 0xf8425947d58d22 0x1eec52b8a710076 0x72c3a0403b8e82 0x40543e091c114ae) (w 0xea416c0cd0202 0x404066848f0396 0x23ec2b589210077 0x1dac11481369683))) (q (q (w 0x43fc5bc88270e82 0x123c08082e712c6 0x266c4b14b43819a 0x16cc5a188fa9337) (w 0x1d82544c7131512 0x8a43d081370e02 0xe841948741038a 0x20b48e090ff073e)) (q (w 0x334247810105ce 0x2d042d988fb0e03 0x20b646e85d51512 0x1f5a544cb291849) (w 0xeac0d783d7070a 0x143c3b14b4181ee 0x2a245a081371336 0x237406686db091e)))))) (q (q (q (q (q (w 0x12a441686bf0a0a 0x143e389812b099a 0xea380c7011685 0x248a01dc0cd0a1a) (w 0x23ea416c8fb0a1a 0x143c066882d0e02 0xdd466c450f91ba 0xeac0d58b0707b6)) (q (w 0xeac0d78c9886eb 0x2d0e4cd8b4181ee 0x123c09b8c270ec5 0x15b40668a890db6) (w 0x2a245a18b410ad6 0x4ac26684a90a0a 0x1c4c28786bf019a 0x17ec50c450f91ba))) (q (q (w 0x1c4c47686bd0d7e 0x31642cc86be9683 0x1c4c06088ed1e52 0x44441658a2e9687) (w 0x4da5a4c3810382 0x4040fe8ca31b52 0x4ac7c188fb1246 0xf5c1d68a2e96cf)) (q (w 0x28be1c081af2222 0x28647238b4916cd 0x2d0c47686bd0d7e 0x13342548aa31682) (w 0x2d0628787130256 0x1af435f8a2f1431 0x1c4c5a088d711c6 0x315c5244a198a1e)))) (q (q (q (w 0x154c0dd8c3d0d46 0x42ea517c38718c6 0x23b46bf8cff0b8e 0x286455187130d7a) (w 0x13342548b010a1e 0x143e103812b022e 0x26b22e3c669120d 0x23642e38661105a)) (q (w 0x45c066820b120a 0x1ac43568713040e 0x56c457420b8a1e 0x31ac6758907161a) (w 0xc5467d85210182 0x1c4c47683811476 0x159c358869d0d2e 0x82c2878207022e))) (q (q (w 0x3e340c78f088b8f 0xc540808cfb0182 0x171c46b88d90702 0x81c08b85670416) (w 0x1ac434e86970e26 0x15ac01d420b8a1e 0x12c201dc7010b72 0x1d0c538830f147a)) (q (w 0x183c2df885310a2 0x240c0e585ab14b6 0x334247803b120a 0x16cc38089d08b73) (w 0x1ab434b87130b72 0x81c105850f0d62 0x16e608b88dd022e 0x171e389838119f5))))) (q (q (q (q (w 0x1a5c2e3877311e5 0x17c6ee898a8b8f 0x56c78488b9031e 0xc5418980c10386) (w 0x24fc47981fd0702 0x1a5c2e387730e26 0x45c4e886ad0d3a 0x16e4105850f040e)) (q (w 0x235c63888e2840f 0x1a5c10585b9040e 0x200a08bc1170a1e 0x206c40b8743109e) (w 0x259c3078802840f 0x209c40f86ff0e86 0x123c4e384d50a42 0x143e10384b08417))) (q (q (w 0x53a08bc1171215 0x1d0c18745b98eda 0x82c4b1835d104e 0xba466a45c78396) (w 0x29ec43e8615191a 0x19a62d58811040e 0x1db61878f611005 0x347402c846b1b09)) (q (w 0x4e46fd858f1a8e 0x209c3b580cb091e 0x159c4b18973106e 0x16e62dc87e68ee7) (w 0x4da3f3c6210619 0x3dd44f9482d979e 0x7ec5bc48d7819e 0x446c80e49ad820a)))) (q (q (q (w 0xf8c3ea88d693a3 0x45042e848d7819e 0x13c2f94a198b9a 0x28f650d82469477) (w 0x1262580c8390b15 0x259c3c7885b211e 0x72c2d587c10f8a 0x22a48604b4185ce)) (q (w 0x2d263628af89687 0x2d9e53d89a52181 0x259c2588d1f1005 0x17ca401ca5713be) (w 0x23404f4b87a356 0x2eae31c86fc973b 0x228c4e688592005 0xcf438281f51142))) (q (q (w 0x2ebe34b86a30d8a 0x25ba16cc9b705b1 0x1dee3bd87412342 0x2b925e7cbcf061d) (w 0x18b412b4bd7a23e 0x2b948978c9697c3 0x1eec4b98a7113d2 0x3341878f8d0f66)) (q (w 0x6542b3848f0396 0x30ae35a8fde984f 0x1ecc4b989a517ad 0x123c6ce830d0882) (w 0xe6c445810305ce 0x1c3c7164bd78ace 0x31667b9825698af 0x31c606681951999)))))))) (q (q (q (q (q (q (w 0x43ac4b191430961 0x21443ca897314e2 0x159c63888531092 0x21948924c75891e) (w 0xbac3a1884f21a2 0x12c43d7881b102e 0x16ac53283e107c6 0x325e066848f0396)) (q (w 0x1d0c43e911d1019 0x95c429884904f6 0x18b436286d50b7e 0x1bec5a683e30c1e) (w 0xabc4018a650dfe 0x228407b8db0901b 0x159c24788030416 0xec46fa420b8d46))) (q (q (w 0x67411d83390282 0x1a8c10580c10226 0x16fc463860f0df2 0x123c46b8c7518e2) (w 0x16ac0e586b1063a 0x82e08b85671246 0x253c77b8f1f0e91 0x1e544b9887d21d6)) (q (w 0x1b142df88531092 0x148c37f86fb0c1e 0x45c247820b0a42 0x82e49185ab0396) (w 0x37c446380cd1019 0x72c2d5820b123e 0x315c24789211246 0x4082105c1170e1e)))) (q (q (q (w 0x23ec3a4c39b1682 0x21f64908923101b 0x21f24eec9dd2041 0x82e62b81170416) (w 0x1e544d2910b223d 0x3fc84f812f0e62 0xf844218837018a 0x33346fd89e307c6)) (q (w 0x183c290884d0b1a 0x159c24786f90df6 0x1e5a37cc117032a 0x2694002911f068e) (w 0x3fc84f918b0f62 0x20e441b80c50196 0x16346668dfb13c6 0x162b385ab091e))) (q (q (w 0x3982105c20b11d9 0x296c3dc860f109e 0x1d6a1a3c1cb061e 0xbac4b9878f21d6) (w 0x3a4c3d987b907c6 0x123c18785c714ca 0x45c61381cb0ace 0x1e3c7b281408f2f)) (q (w 0xc241a387b90182 0xccc17286a303ea 0x44c0ce8d8d0476 0x309c49188c7071e) (w 0x45c387848f0396 0xef2426c92106ba 0x3dc098833d0726 0x8c40fa88850b8e))))) (q (q (q (q (w 0x1cc44188dbb046e 0xbac1748c9721a2 0x25cc3c7884f169a 0x1ee452b83e31d26) (w 0x299435186c50f66 0x72c2d58347061e 0x45c1ae86db091e 0x270c4918921019a)) (q (w 0x1ac442686bf0d62 0x82c3878c570cc2 0x82e62b811710fa 0x23b21deca0d1505) (w 0x207c831420b8416 0x29947fc80ff0a52 0x6547c68c711006 0x72c08b848f019a))) (q (q (w 0x358473048318b56 0x1ebc3dc8523109e 0xd7c15282eb061a 0x29941f083e306ca) (w 0x3982152c5ab0396 0x1ebc427852114ee 0x1e5c187868d0f72 0x215c3ac894f054a)) (q (w 0x200c2e3878d103e 0x16ac0e586db091e 0xa962b381171062 0x450c01f8eb70eb1) (w 0x1e5e13386868eb3 0x18142d78f851c71 0x1a6478a8c6a9063 0x181438786250d2e)))) (q (q (q (w 0x173a105c20b1c8e 0x173a3cbcb3d0f2e 0x1bf2426cb3d04ce 0xb7a43ec6d30a8e) (w 0x82c46e42df83ea 0x1c141cb8c308417 0x269450348858e12 0x18fc0fa848a94b7)) (q (w 0x2a0c38583f5158a 0x1f244b989a515ca 0xe6c2b3881b1022 0x2d063028d6e94ef) (w 0x1d0c613d11d1055 0x31d62fc8e3298d7 0x3332287c48f0a1d 0x20444d285672212))) (q (q (w 0x247c64bc48f0962 0x1d0c0e5830f0f5e 0x45c24784b11036 0xe40304c999242) (w 0x65c3ca8bd3046e 0x72c26989e3104e 0x1352660c2b90ace 0x10401f8b53103a)) (q (w 0x159c15c8cc11f8a 0x2484492891f16a7 0x33c063841b0886 0x175408b848f019a) (w 0x325c3d74c999932 0x12c440d8743061e 0x3f044fb4c97891e 0x19042368bc716ce)))))) (q (q (q (q (q (w 0x325c0e58947128a 0x269459085670b16 0x44744ef88391022 0x123c258881b0e86) (w 0xbac33449f7822e 0x235c3d786410d1a 0x250449e893f0396 0x19a624784b113ee)) (q (w 0x1844b1881d046d 0x33045aa83fd0eb2 0x1d2449282b90c82 0x123c2b389230b56) (w 0x72c06680c7019e 0x1d2451a89008eb3 0x1d643d7c93f1386 0x248406681170eb3))) (q (q (w 0x1d66066875891af 0x156c64c88d70cd1 0x151e10585210a8e 0x72c2878f61061d) (w 0x12c440d87431242 0x27445724669891e 0x1e3440f887121d6 0x14a429189251006)) (q (w 0x183c0e585d5091e 0x425246bc6ff123e 0xae4557901d0b12 0x2b944b18925007e) (w 0x175424785670a46 0x29c425983e1123e 0x1ee43dd897310ea 0x235c1ae830f0f66)))) (q (q (q (w 0x235e08b848f0396 0x1dac4ef8d7121f5 0xa224fbc8a91142 0x2482144c69f0d8a) (w 0x151c105866911ae 0x252c28682a48cd3 0x2b945e389d0854b 0x207c43888a121d6)) (q (w 0x148c15288030f1a 0x72c24785670a52 0x235e438866c854b 0x24fc15c86411006) (w 0x1b1428782a51282 0x123c37f86fb0c1e 0x3f8c83a42a5822e 0xe5c1ce914b0ce2))) (q (q (w 0xae455783bf0b12 0x1ee443a8523124a 0x29c42588a570fb6 0x123c0e5830f0f76) (w 0x30ec7b8918c8a1f 0x143c4a0893f0572 0x29c425884b307c2 0x1eec53d89a510ea)) (q (w 0xd7418787b30f72 0x1b6c24781cb054a 0x1b1405d42a5822e 0x2ee37f86fb0c1e) (w 0x71401f87431055 0x325c59089c71036 0x143e2b3848f0962 0x8dc00d8f0b1635))))) (q (q (q (q (w 0x15c3ca8a8b12e6 0x27c43d887110de 0x183c21f84310cda 0x22ec15c86f710fe) (w 0x159c08b864116aa 0xff463549d1928e 0x1b143828af31152 0x143c294852313a2)) (q (w 0xd74598827b0116 0x2d5445d819f0176 0x251415c85670c82 0x19a41528947127a) (w 0x151c08b820b091e 0x1e544b990ea854b 0x3bdc42988491e3e 0x2ec3238b5307aa))) (q (q (w 0x31c067848f0ace 0x45c15c81cb019a 0x191c43c867087ab 0x159c15c8b5308d6) (w 0x258c1cd905a8cd3 0x1e3440f83bf21d6 0x19a425688050fb6 0x247c2b383d506ba)) (q (w 0x248449281cb0572 0x33408b848f0baa 0x2ea43cc0c7019e 0xae41ea80bb8c82) (w 0x1821eac567022e 0x20e4875823715ce 0xd74402878d103e 0x33c247856707aa)))) (q (w 0xae40e580cd018e 0x12b449287af022e 0x248408b80cd0eb2 0x82c2a382a510f2) (w 0x54b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,166074910916627259106934488975561917202457),(14,128450877253388956818538501),(19,127006949040225),(25,7231862348606625349765),(29,42540427879298467814212609396800036889),(42,141298586280021),(48,885524789128048197636),(59,12953559214),(64,139104731668712),(66,68009789024702986265403524),(77,92914571714625),(80,8892267488468502978700),(84,12544200348019135275027),(85,34156213174251582665654304),(87,13134545706772720951337),(93,633901772789619457335120085040),(95,1153045212618522793),(104,1918569481602930360324),(106,8412530502476195242009),(134,100615582834820),(139,139094060081216),(158,14020088513050473570349),(168,5132043913184570748968727850778777),(171,4501442454832206561312),(173,140750441848977),(174,72845455265533976401526924),(176,140750441848848),(179,92914571714612),(183,8117490733720645353617),(192,120960709206164),(204,31133160660864922755940356),(223,1616854395545960510),(227,10920927390935567114248),(234,14094969864054763257903),(235,17181638710),(242,4501514520122959978537),(247,1878051627853299732),(259,12581165902558564524052),(261,9335137967774550909013),(275,1072075721353374567144484126761),(278,419242000169142919526458906160229339176966),(284,1040433780048076967),(285,104465887019161),(295,220455974060076),(305,11363685274753373192237),(306,4021678471983831351342),(315,1067474069577007252),(322,10330613552982870097937),(324,14094443003379419193438),(332,7047444454062500708488),(335,12987070831177568526368),(338,42540427879315396207155428278627901481),(343,16980353120),(345,2271852729299684337512623165022254),(353,33852284393686771224117264),(356,17181769782),(362,1040449173949063318),(364,77380144655277889844248736),(365,8412688192243149996164),(367,1044962114592628775),(376,17531416866987303042596868),(384,279804977834501421714704343065),(392,1153056760108064921),(401,96716463916146133651742743),(409,104465886920854),(413,2892073),(419,348491185633265131640499836321929690947604),(420,126035017979635242799349786),(422,9298023808193998979227),(424,192970331111500),(425,999903581149773966),(427,1108009767241474203),(428,11806208974137992675345),(429,1022421581635739802),(439,4575067281746565644332),(440,106115557138606),(441,17181450385),(442,1153060605781270673),(445,72846340961463739788607638),(452,125906363785389),(453,1153060604975915181),(456,1400667318371532822),(466,123708011634857),(473,1950094376470749206),(477,30226355566146061338861577),(478,176477924999219),(487,1085491218207908000),(501,19647332235249081641205782),(518,32644797613767974375989252),(520,3800421137435417001991),(521,224306412503116),(530,1531277205727518788),(537,67102467358087024095707278),(538,1153060606586691772),(542,4058725094063721635895),(544,224851335888900),(550,72241841050086835198623894),(551,19647369106213181461676036),(567,1711436585126035547),(580,131956429430928),(581,1071984270166769830),(588,59488956659663841706005026728650768388),(594,11843233067774922489876),(602,3579082729299831341076),(604,1855536378965319712),(625,1265558230038773780),(626,29319845718424220560728084),(628,999917878962077846),(631,13614260143428863828028),(646,31133566480215799031472148),(647,16118755646002899820307617155457032212),(652,1008928926440472731),(654,37782916774043986845630496),(655,9224385468831423414426),(665,3542193746401240399948),(667,9445872497404113551537),(673,139103053717710),(679,77380587521266241387331744),(680,15101305038),(726,140753999012009),(730,140752858054825),(731,8892344070006422151300),(732,178676679786523),(733,1819489987813892140),(737,13134644792563807584292),(739,42540427564839332708063147832373329940),(740,128106796458149),(745,1062977070777794597),(752,13208364209364596613161),(753,576949881743031782161245421718),(760,115153763410029927976869909),(762,1026939476591943827),(766,1040457421158785193),(784,767540355810700743991263117318),(789,1139543212782297220),(798,1400652473018236948),(805,140752589349017),(808,15385147558010427047996),(809,37783101291044110716018729),(812,8458012418423302845925057982775302),(819,4612194975767178092576),(820,10322992789144821913298883685019906669578824073220),(829,945844527621523350613574656049),(831,9076622340864584368191),(832,19647332212727234408218646),(833,574473093641755076055350427813),(834,8523413693228685508742),(842,1927607717301207090),(871,1153046861885243408),(872,77380587498735597725868192),(883,1711436585126035516),(884,3449189),(885,14020088505352482988085),(887,135255501217945),(888,1860038327513047062),(892,348491185633475581447658033883418955423769),(896,30226355606670763282997273),(897,139104395829429),(902,39881687941440266354469380632582815894),(912,9113736533434378395812),(914,213856219611140),(915,8560320698774472663204),(916,216055242866692),(917,594278926303732231058777817224),(918,1153060608667197628),(919,126033542186047456325828627),(920,222652312633348),(921,3318039),(922,8560320698774942154901),(923,990895284665188492),(924,15385147558008749203476),(925,1445708812874547232),(926,213858904293420),(927,4612100396326377136148),(928,11363577185613537116185),(929,3547445),(930,1860016886029533206),(931,1153014420051066904),(932,31133566480221296723927081),(933,633901771350615787000539267140),(934,3318025),(935,1153060607929024607),(936,3318029),(937,216057927548972),(938,19042574141505591390339090),(941,1992356458997280194564),(942,3320765255823988736044),(943,16617317571325542482079106699482030086),(946,3449113),(948,3514649),(949,3547417),(950,59156893428488453847937601113900220436),(951,3219739),(953,20605326087138073562838464697930530837),(955,18278974280324070277005075244021596164),(956,3350817),(957,7870337527507329603326250598998020),(958,421966752096624259329823143097241952206852),(959,1153044656755081312),(960,846776247426293908),(962,3252519),(964,1333162799232483336),(967,3481897),(968,2433305),(970,3547433),(971,5192893616968946859784893688610984),(972,136127071479149137956886385403760730062854),(973,990910679572062229),(974,216060075294796),(975,222105241501740),(976,224854020571180),(977,220458121805900),(978,4501428928088392564768),(981,3350833),(982,222657145061452),(984,1878068121400131634),(986,7674638252319962153096),(987,17248952384),(990,14056905428455328612372),(991,2548009),(993,3449143),(996,3547447),(997,1896082519909613618),(998,2361457992901419450412),(1000,14462535618802949210158),(1002,30528513261094473547677716),(1003,1040435979809554582),(1009,3547457),(1010,3187015),(1011,51513831962441084032216986714621755398),(1012,3252549),(1013,124828342892504829034946642),(1014,3318085),(1016,3219805),(1018,3252551),(1019,3318087),(1021,990912325283381388),(1022,3318097),(1023,1265559329550417942),(1024,3318109),(1025,69291202203601757821288934124799991828),(1026,15385039458423552778281),(1029,14610325754071686414352),(1030,55009925276655107587874857),(1031,17249050720),(1033,15503917225),(1034,68010194893611054185111712),(1036,99517480640660),(1038,2810153),(1040,4612122915425703477313),(1042,34155954856778657585217574),(1044,8560329705974398263431),(1045,762589200042650530363560067078),(1046,1391626030229389320),(1047,8412530547011919970441),(1048,8892393620049026064596),(1049,1715922041267961924),(1050,107605761626495690752827428),(1053,1265564827913945120),(1055,9076653868811292082326),(1056,4612194980714644938793),(1058,8560329705973257527462),(1059,8560329705973257527465),(1061,609136625549340423124380074134),(1062,71335183677961894102442152),(1063,3481957),(1066,33249260523574189116170278),(1068,3449191),(1069,3481959),(1075,945856537129287827),(1076,8560329677933764706449),(1077,9076820523440733208726),(1078,33854018585804027250196524),(1081,4612194981816907989030),(1082,3481969),(1083,14130629346659406372886),(1086,139104060399804),(1087,77380587633869427754893516),(1088,633901773527669425848832401556),(1089,972894629648474259),(1090,945823066051981443245023961132),(1091,824258248953725061),(1092,117112149426308),(1093,3468379745758382317590),(1094,1337631218984419376),(1096,1661854653530554376),(1097,34156139337704901708029969),(1102,18777434761411044253515567910713974788),(1103,309519165776170312837313724457),(1125,119302783664152),(1131,1873559574775955504),(1133,11678351515),(1140,13577312605487772336145),(1144,19647258394216945212899348),(1146,125350030385157),(1147,972895731307806868),(1185,141295566454848),(1191,12618036870511105556559),(1192,1139548160517644476),(1193,689131017068421254),(1194,84122438606985),(1195,2892057),(1196,309514329740841444447195701270),(1197,12148121733),(1198,1107989974220185750),(1199,103366241099909),(1200,210015110283326),(1201,1540282755446382614),(1202,210013029818430),(1203,3416421),(1204,34156213174253781957345348),(1205,28412966809682178847457288),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,106115020243097),(1209,3383639),(1210,3383607),(1211,2547993),(1212,25691961310803128658108438),(1213,3416445),(1214,37782916796576829731733536),(1215,37783433354953239219109968),(1216,37783433354953239219109920),(1217,37783433323428041827393568),(1218,14564368470),(1219,2023478),(1220,1071984270166614182),(1221,10330568524683647590420),(1222,1720442135448969278),(1223,1265563178176782358),(1224,1265563178176757782),(1225,1396183508611162134),(1226,4612109404625479065625),(1227,1540282755446104086),(1228,117107988676740),(1229,28412966877232324765974536),(1230,1914089222039158820),(1231,12544348973408069525524),(1232,1391671665264181284),(1233,188574432346206),(1234,3383679),(1235,3137917),(1236,10268893316),(1237,37783433377478385121067088),(1238,28412966863738020437499911),(1239,227056533880894),(1240,228705801322558),(1241,139104396026076),(1242,140752992272553),(1243,12953575596),(1244,972883632652992648),(1245,1612349146651205702),(1246,14563876948),(1247,14563311640),(1248,14563876960),(1249,14563409944),(1250,4612194985664729186352),(1251,3468402264857574031380),(1252,3121473),(1253,15571017941),(1254,8458012418423302814398211323740166),(1255,4501501003276764282912),(1257,945814603091556729632995000364),(1258,1391681012522254396),(1259,1855536379099480096),(1260,7969682573058013659200),(1261,255045269985471697525504524313),(1262,11400551742402673942569),(1263,3416405),(1264,29319919527918515348176916),(1265,3579082729299630407712),(1266,194071185047614),(1267,3137845),(1268,3514721),(1269,140750441750681),(1270,4169401061503622692881),(1271,1391648023146627120),(1272,210015110414430),(1273,11363649242107861958661),(1274,3449173),(1275,63638818749637803752906047344479453190),(1276,14094852763866106617878),(1277,1540284404713824326),(1278,29319845709414273399390228),(1279,210015110414398),(1280,1873533183140954144),(1281,29319919473864323226796064),(1282,779215655006249095),(1283,1720442134173589559),(1284,1720443783441031223),(1285,1040449722765156487),(1286,3137857),(1287,4058707070319363227680),(1288,4612194981816908087334),(1289,69823731201487537983512728),(1290,1445689568937787430),(1291,135802303979668),(1292,626467786025566774630070681732),(1293,106115355779241),(1294,1441187618577842208),(1295,103366039601204),(1296,10330613552982870114321),(1297,170981440864318),(1298,125906229543045),(1299,117108257234996),(1300,84122639433780),(1301,1724940787072729168),(1302,3023207),(1303,9445872511700046454967),(1304,15101255873),(1305,17181638742),(1306,17181638839),(1307,12617949331),(1308,10330415389651463372805),(1309,74357498236005667501695111),(1310,8560158547195238596744),(1311,1013430876867567764),(1312,1860038328989564990),(1313,4990064567963310287404147288637574),(1314,9335137994716076212392),(1315,140754468692149),(1316,9445872497403912134830),(1317,1720437186975481918),(1318,1139529467276443796),(1319,121510666346702),(1320,14832804046),(1321,103366375415956),(1322,105015844151461),(1323,3416373),(1324,1153060609002676412),(1325,1860053722622074935),(1326,25692699239112873404039188),(1327,32154296145428759739743264644879573253961833365524),(1328,14563876950),(1329,34155954870289456265691158),(1330,30528992889958886600376340),(1331,8781695141206178586793),(1332,139100369076372),(1333,4612194978517433884692),(1334,139100503318676),(1335,1391648023012311072),(1336,3514709),(1337,9297843613625530097688),(1338,9076770979995400429718),(1339,844345233012999655025262731319),(1340,1013428677844189334),(1341,3383655),(1342,1139546509908025497),(1343,210013231210558),(1344,116010759012502),(1345,210013029646387),(1346,84122639843460),(1347,77380587521269540660576461),(1348,76472859994753800746508297),(1349,15384967400829514850324),(1350,1153054008711544992),(1351,4169459608299785142320),(1352,4612194985665198800944),(1353,8560329678483520290951),(1354,139104999973045),(1355,9297978721614351212598),(1356,8560158544446727987336),(1357,14094852755069543628822),(1358,8560158541147924643976),(1359,972883634532065416),(1360,968374537145335958),(1361,76473634897633538903384216),(1362,29319919527907518755242016),(1363,4612122903329062166566),(1364,72845455256526777146785932),(1365,309519165702432888233877053493),(1366,37783433282875301464145940),(1367,279804976653788186213557207060),(1368,4612100385331260874784),(1369,959350843269759108),(1370,19647258416744840497987604),(1371,10268876934),(1372,208915598639164),(1373,4612100396326712680473),(1374,1612349146651058246),(1375,3121463),(1376,37782326356633689086378022),(1377,1031445275444158597),(1378,1396151622304153638),(1379,9335097462319832473764),(1380,1391648022676783142),(1381,869298093920936096),(1382,4612100385331395133472),(1383,2531625),(1384,279804976653788186214161260582),(1385,1715907196182986784),(1386,940872213290266487855325290545),(1387,31132238179530654026563592),(1388,13208377720165357772847),(1389,67707742001203571661652110),(1390,2398324455052759318560),(1391,9076816018191838306482),(1392,1400688211777126460),(1393,37783433282875301464260644),(1394,1540284404713799750),(1395,12987016787982039916561),(1396,83023128215684),(1397,33854018585810625662386222),(1398,277332120254960645426268086335),(1399,31133418915278655752429609),(1400,3449175),(1401,36876406926329292692013126),(1402,999903580948406414),(1403,3137847),(1404,4501428926438655279142),(1405,3320765255821304053764),(1406,76171182117838041390874820),(1407,76171182140357687318487176),(1408,1873550777609060432),(1409,1855536379099578400),(1410,3449129),(1411,9445602263833748177041),(1412,8560320698775009263749),(1413,14295687315),(1414,34155733495824480477544465),(1415,37783101318059662709833774),(1416,37783433377471237355864141),(1417,210564866080828),(1418,1589839396126556220),(1419,623994323909329235074650570885),(1420,1387141674270367780),(1421,3689754181594427990020),(1422,1603349094557589540),(1423,100617461989524),(1424,3579082729299831734292),(1425,16980336855),(1426,23112737947774411899109361344386833404154432815272),(1427,9445872502353593598133),(1428,1139534413736370321),(1429,108210298332287599078989862),(1430,1396149973036736550),(1431,7674768860557446594696),(1432,16980091054),(1433,1107986125795016852),(1434,26297162157928486757777430),(1435,12147925126),(1436,127004800630824),(1437,9224412492627606724791),(1438,71335183677961894102401192),(1439,103366375145524),(1440,1139543212245549244),(1441,15939599230480971186214),(1442,1724931989905834064),(1443,3121495),(1444,9260688897455719596070),(1445,3514711),(1446,15348082927575582801927),(1447,12685058222),(1448,945863570601529265620656586846),(1450,4169459609949992132625),(1451,139100503318661),(1452,208915598770268),(1453,1396151622304178214),(1454,1265547233580154912),(1455,13134568224770857803817),(1456,11806425167262682431505),(1457,29319919527907518889558048),(1458,8855464076159572877366),(1459,1860048775423967270),(1460,19647332235247982129479712),(1461,19647332235247982129446932),(1462,37783433354950489835978772),(1463,37783433305411993916112928),(1464,140753059373269),(1465,609136625549358428175966994566),(1466,37783433354935644885319712),(1467,37783433354935644281241632),(1468,28412966863738020437475350),(1469,139104731594816),(1470,7674638263316085088398),(1471,12953575613),(1472,1540278906014556182),(1473,1445673074249875464),(1474,14020088513050473668653),(1475,74357793388417197140197542),(1476,17181450416),(1477,12987016787982039646225),(1478,17181769959),(1479,972865490711134341),(1480,3121493),(1481,4706086072895540145821421006397460),(1482,15200680126069894455316),(1483,217707194990636),(1484,2140029502323630850052),(1485,218254266122244),(1486,7674777867756701319304),(1487,2535548817783977121013675195695128),(1488,17181630677),(1489,1873515038850056200),(1490,1153027620096827559),(1491,1531274456545517588),(1492,9076811516241478590614),(1493,626473226597592430477972045996),(1494,131956697178221),(1495,187837855789334673661024472356209840628495005522214918),(1496,1950085029682266120),(1497,103366375415972),(1498,584377824689863841435209760933),(1499,4612172457770383466516),(1500,14020606485282543321180),(1501,135255501234329),(1502,1950092727203282982),(1503,103366375415941),(1504,108312969494662),(1505,217709342736460),(1506,15385147574503235821645),(1507,1720442135448969310),(1508,63475173264295088192798852),(1509,4169450602750603173905),(1510,77380587498732848476881044),(1511,1265544484197007380),(1512,121510263562405),(1513,89464680070542517336350758),(1514,6937193211099269804917620864696407),(1515,137490194890288139640525038727839510331398),(1516,792713258540826760),(1517,11363577184513824161817),(1518,3137895),(1519,99517749108884),(1520,1139543212782207150),(1521,27808430166941764950343700),(1522,10330424401798990340103),(1523,869299194305052817),(1524,1860038327513047078),(1525,79172421296209),(1526,13826097307),(1527,2629913),(1528,1445673074249875476),(1529,945823066384058867567972327468),(1530,17249050688),(1531,14563328084),(1532,1396146124611698710),(1533,14362091615),(1534,972894631594008597),(1535,106115624304816),(1536,29319919505397767626555414),(1537,106389641590200916993515552),(1538,990895282853150867),(1539,1711436584052031539),(1540,140753998979285),(1541,963862685744357416),(1542,14020088513050473963580),(1543,9224480046622218576019),(1544,14020088513050473963612),(1545,56830784619348350871457587738250985476),(1546,16175128801),(1547,127008962560166),(1548,106115691372716),(1549,1607853794636169276),(1550,74357239914028594649227462),(1551,9076811514592278274246),(1552,968374535333134468),(1553,15385147566807594008612),(1554,79167588868105),(1555,762590711458210991978865393670),(1556,1026924081684324520),(1557,8781695141205171814550),(1558,1107994922022486151),(1559,131957435981998),(1560,4095641104608263618604),(1561,11806353092076257017881),(1562,8781695141208258961583),(1563,7969808689242353901701),(1564,1607847196761096240),(1565,1612350795918647366),(1566,1153027619761291424),(1567,1657386792527913008),(1568,1612356294147891270),(1569,1153060609605869629),(1570,9445746394417134698656),(1571,77380144799408473029337248),(1572,9445746394416664912032),(1573,9445746396066469306528),(1574,135255434240216),(1575,15504023768),(1576,140753663484120),(1577,132506655138008),(1578,139100368961689),(1579,16980517095),(1580,9224227824150351560876),(1581,990909030103941189),(1582,79169199546393),(1583,6937351691901245574964989965533191),(1584,127005875388591),(1585,139104999973052),(1586,103366241173637),(1587,1126004373065261234),(1588,103366240837765),(1590,1080990368634101844),(1591,1035945576267300947),(1592,240188780772708477731258933273),(1593,9076843046387410083975),(1594,1085497268072390820),(1595,855771900198109279),(1596,9445782421562604191897),(1597,4612194984565083340848),(1598,124807187701924),(1599,124806717800596),(1600,1139534415213011092),(1601,1153027618216861757),(1602,1040432131183132807),(1603,1031423832416747653),(1604,1108016912255041711),(1605,1107986125795221654),(1606,1612349146651205670),(1607,1040435979809603759),(1608,1040435979809628310),(1609,115465624466195064988426334),(1610,1080943079768596521),(1611,240188176125331220332921782292),(1613,3579060199205053530137),(1614,8855121781692070961176),(1615,8855391997672062066729),(1616,6494006103054195196039),(1617,131951059410985),(1618,77380144799410672119685280),(1619,104465887043719),(1620,4058747620860099018790),(1621,1616859344019447902),(1622,9445746396616224669791),(1623,235302871089214),(1624,9076870068535266418886),(1625,7969952822021810364549),(1626,972878135564640404),(1627,9445746394413442785373),(1628,37783101318059662709923844),(1629,125355601207437),(1630,104465887043734),(1631,17181769911),(1632,10322981633326873908330500883897546980704332693508),(1633,10920936384940078211079),(1634,309519165702428369790305640480),(1635,68916889132202542184530068),(1636,3136320334185749331972),(1637,255035295425001063863829135382),(1638,29319919527918515347783700),(1639,77380587620358628872519861),(1640,115154353777909426801123369),(1641,9076766473646993752159),(1642,31131979875570177766735876),(1643,77380587534779238151790760),(1644,106115355779217),(1645,1787959290313760772),(1646,13208377720165559099433),(1647,8523395679932774531204),(1648,1837530776884428881),(1649,13577312605488041033805),(1650,37783101291041914310328352),(1651,13134644792563942072388),(1652,119860458823823),(1654,117110136520878),(1655,6494033124651959435400),(1656,14631403599),(1657,11806425149670160670752),(1658,14429888659),(1660,118209647788164),(1662,6896247072203837765527830072967172),(1664,37480722248671019093557292),(1665,841827035144207538489986695172),(1666,123622995615113317506555912),(1667,131957436063918),(1669,80274080768134),(1670,4612122919274463871008),(1671,436899197338763296),(1672,886461785994385625646570528800),(1673,1108003718786638002),(1674,1396163717401862163),(1675,1396149973036507155),(1676,118210453495989),(1677,130307430326404),(1678,1585320401255964704),(1680,108211847827261846859669536),(1681,68917073743762315646640276),(1682,1468220762757849127),(1683,8523413693229625057414),(1684,1026918033095172228),(1685,4575211414528975290444),(1686,10805051408),(1687,11437445232199360462895),(1688,990910679573217461),(1689,8412562074958963245224),(1690,8117540287063797440645),(1691,14967038156),(1694,12987070831176964505632),(1695,11437229051169969717255),(1696,19647332181193240051105800),(1697,11437445226701466550279),(1698,1711436585461653564),(1699,12987016787981436035104),(1700,114857251049340192068108348),(1701,34155733477832074415423532),(1702,126035128889805808591347748),(1703,9445602263833278414911),(1704,1612345298024800335),(1705,972895730905170070),(1706,1711436584052072507),(1707,1711436585461653596),(1708,14429642884),(1709,118209782145156),(1710,623994323909329235074583462020),(1711,4132476041012858945552),(1714,1333156202162733064),(1715,139104731668649),(1716,3099395315889445421062),(1717,114859759342597481028755488),(1718,1878069770868924493),(1720,10330559509787811454981),(1721,841829755485587614731245502468),(1722,92918531629193),(1723,11806208974138261053457),(1724,1153060607929073880),(1725,1459212464192790532),(1726,1603340847884836932),(1729,3689754181594427990037),(1731,9076766462650871070886),(1732,307042983687456031321362907180),(1733,210013029621815),(1734,12819292332),(1735,3431436709216217350150),(1736,106115020128404),(1737,107606942186589563183054925),(1738,1153060609606778989),(1739,14094897806459651350560),(1740,14020088513049668231213),(1741,1441220604597854240),(1743,12544240884268098854917),(1744,1333088032240345093),(1745,14942047361034562379782),(1746,10920927381589449711621),(1747,1391629878721429524),(1749,14508622630536774728974344),(1750,14094897793815267631136),(1751,105559626096665),(1752,14094442976437827977310),(1753,7221171720672784290419942993207364),(1754,210014103388219),(1755,14020088513050138124341),(1756,33853944789827131569438764),(1757,1819489987478298665),(1758,74357830281905344559374511),(1759,117110941868213),(1760,2361467001750143008812),(1761,2398355975300804935697),(1762,217709812637772),(1763,1139540462862188716),(1764,1013431426489106636),(1765,123709890928846),(1766,981902380739747991),(1767,4612235513113841639501),(1768,17181630617),(1769,33853944789819433645621292),(1770,886432171481282684980134993958),(1771,9335097462316812542088),(1772,7674638256168252850309),(1773,1085481319381696648),(1776,4612122919274463854624),(1777,4612194984565821636688),(1778,102266461036689),(1779,4612194984565821653040),(1780,1616826354777866278),(1781,222657614962764),(1782,139104731537624),(1783,7969745628951496278162),(1784,139103321907353),(1785,9445872513900143747292),(1787,1914091971422060592),(1788,126457663250569),(1789,29319919527919614859411478),(1790,74356907723996135383269511),(1791,1540298698834763798),(1793,131404995559591),(1794,7969808679346279424133),(1795,139104731463873),(1796,689131017068421252),(1797,824242854582952073),(1798,139104731668696),(1799,7969961814377993674887),(1800,609136020532996765652402487430),(1801,1035946675980648595),(1803,118757524643975),(1804,34156213124709237045723168),(1805,972861642083852297),(1806,66796730625444760787353622),(1807,15237433991081509568534),(1808,972865490711117959),(1809,3689691126247949647876),(1810,68916630846258663591714948),(1811,8412530547011919970436),(1812,8376914969170095947767647966838828),(1813,8892375604550803300525),(1814,17181843687),(1815,1071984270166999137),(1816,188573626908734),(1818,140753999110373),(1819,720660063086321797),(1820,129757876101316),(1821,127008961830981),(1822,6457112614906776092808),(1823,100615448576132),(1824,12282159236),(1825,9076770979996407218326),(1826,1040457421293019271),(1827,139104731668709),(1828,130857387728993),(1829,17181761765),(1830,139102651064513),(1833,4501514520123564343376),(1834,869299194305134737),(1835,7121303503347090104497),(1836,1035925232349929606),(1837,9445872506202488479932),(1838,4501501006575768682534),(1839,37782141979267693317365785),(1840,1603340847884836900),(1841,4612122917624860639254),(1842,12617964804669589348377),(1843,1126026915805282482),(1844,1387141674270367764),(1845,1396151622304153622),(1846,4612194980714980483113),(1847,8302034753247350628512),(1848,990910679573217413),(1849,1400676115538296870),(1850,66498779337639292866560134),(1851,10330613566177009647636),(1852,12654903331561725681686),(1853,25692699239116721896177684),(1854,8302034753247350751377),(1855,8191295734861366821014),(1856,8523368657784919343254),(1857,1067452079008948356),(1858,1153060608667254977),(1859,1153060608197435573),(1861,77379554490087314904318097),(1862,2924853),(1863,9076770979996205965462),(1864,122060220833942),(1865,36875853429412795251048468),(1866,1400686560898859058),(1869,1603372184301789285),(1870,972894631594926228),(1871,237502900961340),(1872,19647332235249081641074710),(1873,11806353092076256960529),(1874,140752992379096),(1875,1950087779065298964),(1876,9076798002144061571207),(1877,122060220833927),(1878,132506722246871),(1879,9335137996365948010660),(1880,9076770979996205637767),(1881,1153045214564942040),(1884,14093875475599671697463),(1885,12987016787982039588881),(1886,4058720593213074628633),(1887,9445746396616225063065),(1888,990910679572709523),(1890,9445872495206566863053),(1891,1013431976446263501),(1892,1396151622304178198),(1893,11437373174605322559513),(1894,1135039063399170237),(1895,1153047412916789417),(1896,13577312605486631624745),(1897,15680241429891399680048),(1898,972877036053012630),(1899,4058720597062372016160),(1900,120960709206169),(1901,8892253978219376681096),(1902,1139543212245655733),(1904,9076798003793396162710),(1905,8560329682331811217544),(1906,1013428675696337044),(1907,9445746397716004733009),(1908,7932955736241568268438),(1909,126457663250599),(1910,1108001519562055830),(1911,9335065929974743187652),(1912,1040432131183288470),(1913,959366238378950809),(1914,127557644509337),(1915,1837521980522930254),(1916,98967322140813),(1917,70126147164367078200475797),(1918,96718677692073663508422681),(1919,103374594981762691779313686),(1920,84122639941766),(1921,51509674085803495879067913687473897476),(1922,1085493418707574937),(1923,131957436039345),(1925,12618036870511105581135),(1926,1040435979809603750),(1927,1837528577726980174),(1928,14094753691269427855407),(1929,1153056760108163285),(1931,1153060608130326709),(1932,1040457421293019305),(1933,117110270763172),(1934,4612181467719021535264),(1935,1842018980395655174),(1936,15385147560759206117436),(1937,15237433991081979469849),(1938,517280375533267470266346813816649917022214),(1939,762589200042650530362150666244),(1941,12987016787981905371153),(1942,77682560577619534850367654),(1943,115465033783040500491018262),(1944,1400655222401368112),(1947,959382182505652377),(1948,959366238378991749),(1949,10330361346455935025169),(1950,116010624778388),(1952,549495783079452719),(1953,1400686561704026167),(1954,4706086072895540253909463344054357),(1955,1720497661390233703),(1956,14093875484396838723671),(1957,1044952223686361241),(1958,1720443784515035223),(1961,103366625956788304536084501),(1962,132506655039641),(1963,37782510945686460199043127),(1964,140753059455129),(1966,15571026103),(1967,1724911646188912676),(1969,633901773527669423098173849748),(1971,8560298174179735691416),(1972,1153060609606721724),(1973,8707903660213745164501),(1974,9445746396616225054880),(1975,37480131907821365780660300),(1976,111225750706035704868872240),(1979,1139529467410686105),(1980,4612122914324513988628),(1981,7969754636150751002757),(1982,77380144799408473028952209),(1983,11363649242107862130708),(1985,83572547723273),(1987,9335137996365948010708),(1988,12617996332616766644249),(1989,30528992813381748808515604),(1990,28412966877236173258014740),(1992,1396149423549374502),(1993,1540284404713799702),(1994,693271812246240726328182636550),(1995,12617996332616565071891),(2000,56494725369673081613575009960063975428),(2001,1396163716931960851),(2002,7969961813278951940243),(2003,84122774061188),(2004,131947905556497),(2005,3209981195393813356548),(2006,9445818456959444689056),(2007,1657386790648406055),(2008,1139534415213011140),(2009,126041880375618785197236244),(2011,7464233777429770628539699872514124),(2012,36876406926330942429200416),(2013,2398346975800010866710),(2014,999917878961578119),(2015,7220817623877866079342033702862884),(2016,210014103625815),(2017,8302034716959037333646),(2018,3763487110841554223108),(2019,3505273228957730586668),(2020,1715907196317302832),(2021,11363577188362718978073),(2022,1013429776953213073),(2023,123709689569425),(2024,1022438075987951764),(2025,1585320401457225760),(2026,1139543212446908631),(2027,125908578394281),(2028,139104395919575),(2030,135801900679222),(2032,1157541660789178452),(2033,131956831281231),(2034,1080983215097413656),(2035,139104395649193),(2036,30829305680793252013326340),(2037,191870819483724),(2038,210469454010749894714980565017),(2039,8855477612800871088297),(2040,7383678546518012167724833513504809),(2041,17531416839961858464342022),(2043,139104731537623),(2044,29319808824936074953621524),(2045,1720435537305329726),(2048,122113313990051685577596960),(2050,124833028351988749761298454),(2051,130881457479341079802462230),(2052,1044931881915957381),(2053,1153060608667254963),(2054,67103352950413652806238343),(2055,1918569482702643314692),(2057,1031423832416788613),(2058,11437373172956055117849),(2059,1071983720276615337),(2060,9445746397715736731808),(2061,117661570228361),(2062,3763541157889266212870),(2063,609138438938087858917432672390),(2064,11437445230550093045801),(2065,1720443784716410942),(2066,1860055373164896318),(2067,4612194981816908103728),(2070,10957829906074121445417),(2071,3800484172986658979881),(2072,30527590802285351592599560),(2073,15237433991081509568537),(2074,12618009843414642122777),(2075,10920688686960707051537),(2076,116561924366485),(2077,13577366650333441073200),(2078,103374594950219900188172295),(2080,12617996332616565317651),(2081,6896247072506069346548771553730581),(2082,36876037964422370969444377),(2083,1013429226996031622),(2084,9335065929974877429893),(2085,74357129233564150579642518),(2086,1842007985816510510),(2087,37782732275078052023017520),(2088,31131795439656287464644612),(2089,4612122914324849532953),(2090,1711436585126027349),(2091,9076798001593164685478),(2092,140752857784489),(2093,25691666153874806527926278),(2094,279808000370424894123485380652),(2095,96716463884617087231197205),(2096,26296534923593984560726041),(2098,37782732329121247551463465),(2099,4612194981814492127285),(2100,309518561313305554164793163820),(2101,8539926918379562255679575762018345),(2102,37783101313563211451580452),(2103,13245325257006199382081),(2104,972894631594852505),(2105,972894630453649558),(2107,4612194981816908169281),(2108,7969714099905612619911),(2109,11363649245956354228265),(2110,309521886228262374873621823536),(2111,8154023892662698508336),(2112,37783101291024319976538160),(2113,126457663250575),(2114,569519521424225365397653946518),(2115,17531453733450004876681220),(2116,6247616041562509957151867961491476),(2117,1387177408666705956),(2118,1720442134777831503),(2120,119996218021148796307800068),(2121,210014103412795),(2123,1657386791655301168),(2124,143617668984422448746939432964),(2125,11806425149670295044137),(2126,123323420671532149682978848),(2127,1842020078028251140),(2128,1711436585125765173),(2129,7707625167041774001019491640000556),(2130,279803768650400363507559546924),(2131,279807998710060282807547256836),(2132,1720443784716410974),(2133,11806479219254303899693),(2134,123323420617480157860151328),(2136,139100503318552),(2138,30829748429675369062522886),(2139,222105711403052),(2140,8117540287059636330629),(2142,1612380483202375750),(2143,1612356293946564646),(2145,14647106637931078631428),(2146,1612345298024652847),(2147,14647097629632178044934),(2148,10330568516986596392967),(2149,98538375230493961503506473),(2150,2398360480549229871108),(2152,1012738319093439253095324467204),(2154,14094852772111974023247),(2155,123710025187532),(2158,9445746396616225063057),(2161,1837520880608591948),(2162,14020088513049668362285),(2163,10920688686960572833809),(2165,103374078441400680801665031),(2167,115461750888668854173417566),(2168,1711436585125773371),(2169,1031423831544316038),(2170,252563344687385440337195581444),(2171,1720442135247331383),(2172,10920747237604623458312),(2173,841829452995864751357164568580),(2176,855786744276238478),(2179,11363649248705133256724),(2182,139100503318681),(2183,1711436585125814331),(2187,1040437629076996246),(2188,74357498236005667501957255),(2189,1657386792527716423),(2190,11363487112520941248532),(2192,127005875339414),(2193,8744747588972040159380),(2195,1153027620096802976),(2197,7305658333200229924999),(2198,4095636590559383044100),(2199,12986944728737727963168),(2200,13429788191944442880044),(2201,1783494178157273166),(2203,1711436585126035507),(2204,841836706956646873289265365012),(2205,139105066926284),(2206,11806208975238309740589),(2207,1085497268072390852),(2210,3763563682484472832006),(2211,106113677393944),(2212,104465886920839),(2213,13577312604387119996969),(2215,235235811099388466403981189126),(2217,1085493419445690537),(2218,7121298992049941643419),(2219,1153045212618539196),(2221,6715299436706505596949),(2223,114859316620739711664037924),(2225,1819489987679658030),(2226,100615448477828),(2227,8264952076524132671509),(2228,6494042131851214160008),(2229,9335043388883304874129),(2230,1544796801508032550),(2232,11363649248705133297709),(2234,13577312601638340788271),(2235,129660873245405478073344021),(2236,846776247090561158),(2237,106115020169364),(2238,869294794445946934),(2239,104465886945415),(2242,1842018978516606982),(2243,1720442135448633391),(2244,100617059377302),(2245,15385048483766427336781),(2246,63473152097326167998838627066333200455),(2247,83568588398613),(2250,1657386792527462447),(2251,2619680866042317545476),(2252,1657439573716639854),(2253,70126110063690805182537894),(2254,761192459464155268),(2257,15033163863),(2259,106115557105833),(2260,1107986125795041428),(2261,609139043437913678974176051366),(2263,1589832798251384880),(2264,247614305129878419112022188052),(2265,1878091761571389541),(2266,17181761705),(2267,74357830281905344559308966),(2268,123709890871500),(2269,1013429776953229457),(2270,3579060210200840953878),(2271,3579060210200840953881),(2272,93997672215712058747043860),(2273,1139541013222080686),(2274,8191151602079091572878),(2276,132506722246872),(2277,132506252411049),(2279,972865490711117956),(2281,9076694401208206639236),(2283,1715940185089040446),(2284,70126147164364328347664516),(2285,7969714099905478312068),(2286,99517480599705),(2287,139104731537561),(2288,5192923331761425220963724154306713),(2289,3023169),(2290,2028456387623890213380542404149268),(2291,1035927981732978822),(2292,34156249986663389503799340),(2293,37782363340203724858834988),(2296,135255299915945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7430789a10611 0x1e1c3fe847287ab 0x12c4210805f0c8e 0x2f4c11b866d041a) (w 0x2d3410391952296 0x200c307878d10e2 0x45c15c848f0dfe 0x3dc42e345478396)) (q (w 0x29c411b84b10262 0x1ee43dd878f10ea 0x151c1ae8aaf061e 0xae436d848f0076) (w 0xc3201dc1cb022e 0x157c1738a0713ce 0x47842d088fb0d8a 0x270c46381b51be2))) (q (q (w 0x249449081cb0076 0x154c2c081170baa 0x200c30788d68077 0x3f040cc45478dfe) (w 0x29ec4d282eb1876 0xc3c36287b31d26 0xf842a3835d068e 0x16ac3208a6507c6)) (q (w 0x45c15c81cb091e 0x24842a989251246 0xee152820b0076 0x157c1738f5f140d) (w 0x168447d86c506ba 0x6d46f891e11ec6 0x30449088c70396 0x39821a3c553019a)))) (q (q (q (w 0x82c1a345479872 0xec06689c3022e 0x167201dc2a50b02 0xec46e42a58af2) (w 0x197403e8b9c8077 0xd1e0cf8d0704ae 0x45c49283011241 0xb9c4d68bd68603)) (q (w 0x325c2948567091e 0xe748f445c78396 0x40723acc9ed16aa 0x2b9487586710c8e) (w 0x1ee44b9878f10ea 0x2abc18785890f66 0x26223c3c1cb0572 0x385c19c83470d72))) (q (q (w 0x35c006821d00ca 0x94c03e817301c6 0x674089912104a2 0x1d6446388fb1166) (w 0x1e1c1ae836506be 0x171c29085d50d5a 0x72c64b85290a46 0x45c18089250ace)) (q (w 0xe5c7df40d7891e 0x25cc714884f1e16 0x227418687b30f72 0x151c1f181f90c2a) (w 0x16ac3208a6510aa 0x14a42b382b9091e 0x248c0e58c970a46 0x35e08b892501ae))))) (q (q (q (q (w 0x2482180c1130291 0x82c388891f01ae 0x1efc59640d78076 0xd1e1cc81f717a6) (w 0x25cc3ed832312c5 0xc2456887b314ae 0x123c4d6873122c6 0xd1c17381cb0572)) (q (w 0x191c6fb88228647 0x416c77b8ce109aa 0x159c066848f1e3e 0x207c87545c78a46) (w 0x2bc487547598f1a 0x1e1e45488a30f2a 0x1c143d7c64923d1 0xd941af86890f0e))) (q (q (w 0x1d644b388050b82 0x12b429485230b8e 0x72c19182b9091e 0x171e06780c70ace) (w 0x18543bb82e90f3d 0x151c398905b03f2 0x330432083fd10aa 0x159c19185c70cd2)) (q (w 0x33406380cf091e 0x249440782b90396 0x82c06b8921022e 0x470a01dc8dd0076) (w 0x3ec3cc40d78daa 0xc8e24788f101fe 0x1bf43188d8d18b1 0xf0c1cc8a5e8b8f)))) (q (q (q (w 0x19a61af87db1072 0x40c39785b907cd 0x277c4e684b30002 0x3fe4173835f0cd2) (w 0x2ad42478ccd0a52 0x22144a545b985ce 0xd9437d86c50512 0x44bc572466986ba)) (q (w 0xab440f883913a6 0x19a419186590546 0x14a42908ff913ee 0x3ec07f848f18e2) (w 0x159c08b81951f1a 0x3f8c3d690b68cd3 0x27dc14487050e12 0xd9437d86c5032a))) (q (q (w 0x3ec15c832306ba 0x3fe4290852901fe 0x6546388f8d0cd2 0x19a608b8567091e) (w 0xfc3e486210eb5 0x2c844e3881b0392 0x1bec29084b1192e 0x159c247835d06be)) (q (w 0x2ec4914709822e 0xc8c29085fb06ba 0x123c0ca8c710cd2 0x249415c85670b66) (w 0x1b1438440bb822e 0x1f6c45083bf140e 0x46f40828103139a 0x159c24782e70736)))))) (q (q (q (q (q (w 0x11ac6804669822e 0x3b4433685290a46 0x2044437911d0962 0x248c32087eb0f66) (w 0x19a447d8cbf0bf6 0x237449282b90176 0x45c36d848f0ace 0x35c486640bb8b66)) (q (w 0x1dac3f182b90786 0x3fc02c899a8cd3 0xbac07d91e48e13 0x44741ce882a8eb3) (w 0x1f8c3a18b4d077e 0x1dde89c881b13be 0x11e407b8f831335 0x15e404885a30316))) (q (q (w 0x18c420d82571b1a 0x1bfc36986d50c5e 0xd7415781a318c6 0x248a3c3c91f0256) (w 0x3c8c68a190b5e 0x12cc87d83df084e 0x309c3dd8a710962 0x22841df84d3073a)) (q (w 0x123c32c87db103e 0x45c15c85b30db6 0x19b45d78d948f33 0x248c1c980f70c82) (w 0x21c42fd83bf12c6 0x19643cc87db103e 0x1c243c382af0eb2 0x1c0447d82b9091e)))) (q (q (q (w 0x452a32cc1170b66 0x205c234860f10ea 0x44e40d185a30dfe 0x247c36d835d055e) (w 0x157c2b6856b0eee 0x123c49282b90cb2 0x196605d81170db6 0x7fe0ff83fd1049)) (q (w 0x281c1ae86c518c5 0x27343ed88a1077e 0x123c44589ad0206 0x1d3c08b839b05ce) (w 0x231c15c8df111f6 0x19644e18925123e 0xec05d85b3022e 0x38c205dc8dd0416))) (q (q (w 0x416c39884d5216e 0x33406380cf091e 0x207411746598ace 0xfc01e803715ca) (w 0x19040ff8658807b 0x1c2c3238400845f 0x25cc4d2902115ca 0x3c7c3ec87f912ea)) (q (w 0xb9c1cd89ad077e 0x17ec11789228e03 0x159c247831d197e 0x1c2c57b8b5a845f) (w 0x1cc48b1864903ee 0x8bc47d839b135a 0x33c247830306ca 0x1e2a3a7c567018e))))) (q (q (q (q (w 0x15c11b89230fd6 0x44c0a085fb038a 0x3042478cbf045e 0x231c0ce82b90ace) (w 0x1c0447d422f819a 0x249415c874f045e 0x237408b8567091e 0x1c0657b8a4a845f)) (q (w 0x157c547474fa042 0x23ec2d084690736 0x37c40da85a70c82 0x231c15789230572) (w 0x3a9446e8925123e 0x2ec066822f1386 0x2ee01d820b022e 0x43ec1dd81c91b55))) (q (q (w 0xd94334881b0966 0x3e34191852901f6 0x123c0ca8c710e12 0x3b4a117c2b90ace) (w 0x2184670883d2262 0x1e8452f8ff9199a 0x123c1ce83b90e7a 0xd7c1b285670db6)) (q (w 0x1c347244323822e 0x22842c481ee8777 0x19045258a8f141e 0x3bdc66641ef8572) (w 0xc8c1dc87a10c8e 0xee63d090ac8647 0x6c40a8c1511c91 0x27b40f788b31246)))) (q (q (q (w 0x24942b3848f099a 0xd941914669822e 0xe741cb8567091e 0x5444914323822e) (w 0x258c01f875f1e16 0x143c3d9897315ca 0xb941918e7b0616 0xe4c1ce819d0476)) (q (w 0x123c266831d0cd2 0x8bc46382b90ace 0x54608b85b3124a 0x3dc0c783bb1245) (w 0x46f44d685b90e9e 0x54447d82e70736 0x159c46e89250572 0x45c1da848f099a))) (q (q (w 0x1c4448f87110b66 0x458c324865882a3 0xd9406380cf0e62 0x2d2c31f8cae845f) (w 0xf449184d51c92 0x123c183822f03fe 0x258a01ec2b90ace 0x1f644b98ae5232e)) (q (w 0x334247803d077e 0xf615c8567019e 0x3401280230ba1 0x1a9c17d80470d72) (w 0x8ec0a081450666 0xf41c98113033a 0x30408b831d118e 0x6741dd403d819a))))))) (q (q (q (q (q (q (w 0x46f43a780f71246 0xf446388fb0736 0x1c4408b83b5099a 0x249446e8567019a) (w 0x2ec388891f02a2 0x4e201dc20b0076 0x43e485b403d80b2 0x4bc1e183c50e62)) (q (w 0x1dcc3f0879301fe 0x6548bb80c50196 0x159c08b82b90db6 0xee01d88ec8177) (w 0x21fa0a8c0071485 0x140c75f41ff8862 0x1bec06b86fe8417 0x7fc37b40d79662))) (q (q (w 0x8be1f88a1883ff 0xbe411d4323800e 0xefa287cd8d04ae 0xaac8b145b9a3c6) (w 0x19a6321905c8cb3 0xc22386c1971405 0xef45b54759838a 0x2f428d84a6877b)) (q (w 0x295c541830a817b 0xefc3ec87db134a 0xe6c4f7830a8a37 0xa7480f475f85ce) (w 0x3ce2047c091011e 0x1abc7fb409185e6 0x1dde17990128ee7 0x363a3c3c4f32091)))) (q (q (q (w 0x1ad46de4793884e 0x1efe12f8d888f33 0x212a1e3c3c71cad 0x1adc82b47fd8d66) (w 0x207635b904a9007 0x23a412c6051f0d 0x1a8c6d8408f852a 0x21860d091549097)) (q (w 0x126221ec39f0879 0x33247d044998396 0x22761c68a3690f3 0x172c73a80071a35) (w 0x1a8c37e86a90992 0x3cc18d8559062a 0x39c41f945cb871a 0x130c21b86c30b8a))) (q (q (w 0x152c37b84fd0d36 0x17163888c090d2e 0x281237bce871e2d 0x2cc42e348d7833e) (w 0x23c66168e448b8f 0x20924cdc3931865 0x3f12412ce470d32 0x35c44fd858f088a)) (q (w 0x229c3b58af113d2 0x27362b388a91146 0x2cdc10e81230671 0x274617986b114da) (w 0x279e1c682af19ad 0x6624e8c9d10075 0x27a46b889fb1fa6 0x229c4e6876b15e2))))) (q (q (q (q (w 0x1aac42588a91146 0x34cc139887d094e 0x343c2b384cd0b62 0x2ecc0ca8cbd0726) (w 0x45c254800b071a 0x322c17983390442 0x79c6c645b18d62 0x32f41c68bb30b62)) (q (w 0x1c247c680f701f6 0x42c408b8567032a 0xe342a98cd68b63 0x16c448f87110e13) (w 0x39046c68cbc8b63 0x27442d88b570712 0xa4412b45b18076 0x168c2188fcc9097))) (q (q (w 0x370c44588b30abe 0xe3452381a30dfe 0x247c388839b055e 0x23ec08b8101237a) (w 0x123c2b381ee90fb 0x22a43488bbc83df 0x27363208a4b1952 0xb940cc86cd15f1)) (q (w 0x1d2c18a88f507c2 0x2bbc081838d01ca 0xe6c2478567237a 0x24840fe870f022e) (w 0x315c49184a9104a 0x12a4387882513ce 0x16c443e88c711f6 0x25540a049d18076)))) (q (q (q (w 0x39444e819d1166 0x159c8de89ed01ee 0xe6c35691df123e 0xd742dc4955822e) (w 0x18342348b271da2 0x157c36181a90b4a 0x7bc4e689c3123e 0x255449181fd0c82)) (q (w 0xae443e88c70736 0x23ec08b89d1124a 0x12c22dcc03b0b62 0x51429086b914ee) (w 0xeec1c680e5198e 0x3dc1da848f099a 0x27b445981a5237a 0x1c4448f85670736))) (q (q (w 0x248a1ddc117124a 0x1c4448f83bb03de 0x231c4e889250b72 0x16c447d839b10fa) (w 0x7be46e803b022e 0x1bec37f86d517c1 0x26c08b43bb9662 0x1e3c24c41ef83de)) (q (w 0x6642ef45b194f6 0x1a5c351833c8b73 0x191c3208fc490fb 0xef61de83c092ab) (w 0x1be24e6c0c114d9 0x3bdc2d580050d8a 0x427c46c8903120a 0x45c0ca80cb1f56)))))) (q (q (q (q (q (w 0x14842568db2800b 0x159c8bb8dfb10a2 0x654060848f1206 0x1600291bd022e) (w 0x2ee46c80bb120d 0x4044ed86911669 0x2ee8df80ba8d23 0x1be602f81911a81)) (q (w 0x106c2218c510009 0x1c3c3818b41148e 0x45c17f838d0952 0x273446381170176) (w 0x247c26684a90a0a 0xea002c1ef0076 0x1d2a05dc005221a 0x123c807892107c6))) (q (q (w 0x209438782ff0256 0x1c0e47d81050952 0x1c0c08b91bd11f5 0xe3451b8e088e07) (w 0x6748078141001e 0x30449289ed1166 0x41407b82ff0256 0x45c2b3839b1116)) (q (w 0x2ec48f870311f6 0x160f780050076 0x65c238873b16c1 0xe346918bcc8177) (w 0x7bc06087110aa6 0x168a381c03b000a 0x11e42d1473b8346 0x5cc04285a28e97)))) (q (q (q (w 0x18bc20d81a30af2 0x2f3437f81e703d6 0x1c442a9838d148e 0xec00281ef0182) (w 0xe6c3a740058e06 0x2163248a0e8077 0x26320f7d1c50865 0x40f409c4433a17e)) (q (w 0x1f744ba89730eca 0x288c69747038fb2 0x31423a7c39b0c9e 0x26c00248518e1e) (w 0xff43ad4005822e 0x91c17c8de4822f 0xaac3d0475b866a 0xe343c0488b856a))) (q (q (w 0x26362b3917691b3 0x273629f85730b41 0x274634c86a7066d 0x276e2d78bb518e9) (w 0x18fc19e83930e15 0x3dc2f9848b0d4e 0x269457284d507ea 0x279e2b386b512e6)) (q (w 0x23424f6c29b1fdd 0x3dc76449f7819a 0x1c146cb8aec9407 0x210c4548fd312ca) (w 0x3c4c48f4a058d16 0x259c3b64a239236 0x4d23b6c1cb14ae 0x129461949919322))))) (q (q (q (q (w 0x3ec6d3830c894b 0x365c5f94a4785d6 0x4474186868d1497 0x1dac52b89a51086) (w 0x297e0e587630ec2 0xd946dd90b70949 0x2802536c1cb06be 0xc3c1cb8a571b76)) (q (w 0x1743988a6d077a 0x159c52f813b2192 0x28060ca81cb148e 0x36ac53680591b45) (w 0x291c50082b9155e 0x28062b381950396 0x42dc8b18a6f2239 0x291c2528731073a))) (q (q (w 0x17402c8567032a 0x42dc042879e894b 0x125c07d8990810b 0x2141af851a9323) (w 0x12940e28731216e 0x264415c805900ba 0x212252c1950ace 0x21632c835f06ca)) (q (w 0x290228dca571f65 0x30cc50787d912aa 0x2482520c567032a 0x42dc1e04a019402) (w 0x175450088dc94bf 0x125c4aa4a0191da 0x29b626c84d513f2 0x288a537c7111e25)))) (q (q (q (w 0x24f253bc91f0e22 0x212547c92d14de 0x6e427e8711195a 0x3e0c157891f0e62) (w 0x291c6d5805900ba 0x72c49282b9155e 0x3b1489d887e956b 0x21fe2a585a71eda)) (q (w 0x63c48f84fd0e22 0x2484002891b156a 0x273420d4a019402 0x27362d38f6d1d8a) (w 0x315c4768a0111b9 0x1e0c01c820c9403 0xd7c1b282830ea6 0x83650088c68073))) (q (q (w 0x210c88e8fc10771 0x1d843b58a57134a 0x4ec1cb839d0ec6 0xee62b384a5141e) (w 0x18945228f6b0a09 0x6541dc44a590a2 0x129449283b98572 0x13342c08e490c7e)) (q (w 0x129478988309403 0x1ab43878625148a 0x280453b44a58bf6 0x8342fd86ad000a) (w 0x15562aa841a841b 0x231c476820d11b9 0x20c63898b8c841b 0x2932500d1af0b1d)))))))) (q (q (q (q (q (q (q (w 0x22ca522c0df093e 0x1db43b1828506ea 0x23ec38989210ab2 0x1604266890b1546) (w 0xdd6356820d11da 0x293636d89431719 0x2a246d58b29193d 0x2a8e496892b0396)) (q (w 0x2a8c55ac5c5123d 0x1db45d14aa3800a 0x2a8e55188fa95a3 0x1db41ee878d0f11) (w 0x72c5448553070e 0x1e260c7892d1256 0x1e242ac83870da1 0x13f443f46d1831e))) (q (q (w 0x63c36888fd1202 0x1b6c4a1890b1546 0x171447946d1800a 0x29342ff86d111de) (w 0xdd6106800506ea 0x2dea368c9570269 0x83446e83750bf6 0x1564742420d8d5a)) (q (w 0x83610688c686eb 0x2c243c4c02d0995 0xb2c524487f87de 0x1448d494387b2) (w 0xf0432c83c29493 0x5ca526d0b70cb3 0x27a544c07b01e2 0x2a8e0aa817d1f9e)))) (q (q (q (w 0x2bb62bc808d0315 0x2340c584550145 0xf5c29b83dc88ab 0x13343018f668a6f) (w 0x349c02888469643 0x9cc0f94b298c06 0x36325a6c2412012 0x1bf419a8b4d04da)) (q (w 0x2ca434f86a70b5e 0x1ad4266860305aa 0x8345908559042a 0x268e4d184d29643) (w 0xd2c146c28d04ad 0x2ca413486a71e1a 0x85430182d50482 0xd7418781c316a7))) (q (q (w 0x2c8610684cd1642 0xe4c2b3896513cd 0xb5459486a7066a 0x85435a84cd0c06) (w 0x83459087b3134a 0x29de3018a769643 0x83435a80051642 0x46d2590c8fb11da)) (q (w 0x180c5374b578e22 0x2d5c5904b7b8d5a 0x1c4c8da420d841a 0x2e3615a90b69643) (w 0x18fc245898917a9 0x1a2c4b287050726 0x25cc35a856713ce 0x76c7714965934a))))) (q (q (q (q (w 0x48c08e800d1b1a 0x27b64f6901693cf 0x2a8e03d81a31545 0x2e361e08b8d0789) (w 0x458a5cec42d07e5 0x29365268b8d0496 0xba41854b8d8e62 0x387c16f89f89747)) (q (w 0x5bc31c42dfa06a 0xb1c12b8dc702a6 0x37c602416f85a6 0x2ed63568a6e975f) (w 0x305a5bdcb7b1219 0xb1c0b785af2356 0xb8430186ad0486 0x2ebc00682170486))) (q (q (w 0xc341ae81c31512 0x5be2ac86030616 0xd94187825b0789 0x143568a768487) (w 0xb1e10681011cee 0x29de3b089751d91 0xb1e1068101058e 0x4044b989a505bd)) (q (w 0x5bc45842df8ace 0x4d402b818f0326 0xb7c3b087b3026e 0x24345bd86031222) (w 0xb9c0028101058e 0x236c0c4416f841a 0x5be590816e858f 0x23cc73b82df0ec1)))) (q (q (q (w 0x180c5908a6f11d6 0x4040b788ef0d5a 0x39da0b7c005041a 0x171448d48db94ee) (w 0x40446d891e91d7 0x242c002820d11d6 0x135424b87e691b7 0xca40fd8567073e)) (q (w 0x6bc4e647e785ce 0x237c475c4fd0a96 0x1c4c47548ef8e26 0x1174783908891d7) (w 0x17ec2528c170bde 0x6bc7bf892d0b5e 0x1426688ef11d6 0x295c46d87130d5a))) (q (q (w 0x7d480a83930ec6 0x5bc3b089750652 0x129610682e70202 0x157c40f88a114d9) (w 0x24844928e6f0eda 0x17ec2ff84fd0a96 0x288c48d90c900ba 0x4dc09a818f11ba)) (q (w 0x141068101094a 0x236c38986ad02de 0xdcc61244a58b02 0x23ae08081370e26) (w 0x25d44b987e71e45 0x23ac3b1876114ae 0x237448f81010ace 0x129446d820d02de)))))) (q (q (q (q (q (w 0xad43af416f91da 0x5bc463420d86ca 0x1296229841a82df 0x106a3f3c1cb1069) (w 0x1645c6483587d2 0x236e06180c90266 0x1806300821512c9 0x32407f812d1719)) (q (w 0x14419948eb8186 0x23ce0dd853691df 0x13644fc80592259 0x3fc01e49cd8272) (w 0x288e0808f2e807b 0x1df60e581c50ef9 0x23ce1c3871911e5 0x3f44786802513cd))) (q (q (w 0x390409186850d4e 0x133448082d5042a 0x122a342c603176a 0x27e41fa863f1672) (w 0x894342856709b2 0x1a164d289730c06 0x1a1407b82d511f5 0x2542342c0c1099a)) (q (w 0x170430781c316a6 0x3f4454783df0b7a 0x2ca434f85a90b5e 0x2ed4356890105aa) (w 0x279c78645a98c06 0x2ca409c86a700ae 0x242c10a82d5032a 0x3dc5908603099a)))) (q (q (q (w 0x21242d488fb05aa 0x1426686850ec2 0x16a62ac816f0182 0x91c3ad82a11335) (w 0x4e45738057116a 0x6543ec8761106e 0x24ac4b280f70ace 0x2d5c10a82d51fc2)) (q (w 0x16a447e890d197e 0x1ab400286db099a 0x22022d4cb210c06 0x16f638884fd1d4a) (w 0x1f84342d05f046d 0x4e43b387690f1e 0x16f62de891e8eb7 0x247a4a8c16f0182))) (q (q (w 0x2544428899b89fa 0x236c15c875a94db 0x1da43b587e1140a 0x30c0648195139a) (w 0x159c26a8495134a 0x175446e890b12e6 0x281658281c6939b 0x23ac39890b70fba)) (q (w 0x3242fd8a411242 0xae409780ff0186 0x1f74502892094df 0x1cc42ac85c7216e) (w 0xa2410c8a4111d6 0x32415c8a6f12ca 0x3fc2b389a50186 0x23744858925025e))))) (q (q (q (q (w 0x236c46e4289939a 0x1f640ca8139124a 0x171e144890b0ec2 0x67c8b582512241) (w 0x23ac48548db917e 0x163c2908fa911b6 0x171c07b812d0b1a 0x30414487d9106e)) (q (w 0x16a40b788fb0ace 0x2d42144cc5714da 0x1c4c1c385590342 0x3042de8567134a) (w 0x63c5c588b28b53 0xe1c2ac8537036e 0x159c2d48837124a 0x315c38980c10b7a))) (q (q (w 0x23ca144c16f0512 0xa2452445a98aa6 0x39e457b8a9a8513 0x16f62b3839b1d92) (w 0x4042de8b211215 0x387c87a90348b8f 0x236e2b3810112e6 0x22cc0db91231285)) (q (w 0x110c46d87611442 0x1b4c26484350836 0xe1c1ba86fb0d42 0x242c38988dd0ab2) (w 0x17544a885bd0b8e 0x5bc06180c90182 0x292462b82890202 0xe5c6dd416f91da)))) (q (q (q (w 0x1df2144c3c50782 0x1e54342443585ce 0x125426a44c98fc6 0x1a160b788c68b8f) (w 0x34e392875701a5 0x1d5e06980170611 0x34a3bec4972081 0x7dc59648db814e)) (q (w 0xaf445648eb8742 0x21c04f48ad8572 0x2546012800c91e7 0x106a4b2c1051a7d) (w 0x30462d49cd88fa 0xc3a502c76d100a 0x39a23cdc8050f36 0x18b416c47578eae))) (q (q (w 0xb6637d86ff0daa 0x3bba316c62518e9 0x2b3c18746d587e6 0x3db420d4805846e) (w 0x27be4f7907a9483 0x276a536cc790d85 0x29be31289db8bf2 0xb662ac81a105b1)) (q (w 0x29de34d86a90669 0x62a547c68f09a5 0x22c22a81830a32 0xb661c382d888ab) (w 0x381a28cc1d90625 0x140453e8a9b8a02 0x1d0c6d08f7e959f 0x103473088530f2a))))))) (q (q (q (q (q (q (w 0x10360fe82e70396 0x2b92573c3871ed1 0x1ac47ee4b398d26 0x1034621907a96a3) (w 0xf5437d4b5385ce 0xcf443e82e52016 0x21f65e7813a87ab 0x37ca5abc4bd0b99)) (q (w 0x195425e88350da6 0x21443128e491c72 0xca43478e728da7 0x14045364b35966a) (w 0x1a443498b3494db 0x2cd61ef8b5e8d23 0xc525bdce8d061d 0x39c436a4b8b81da))) (q (q (w 0x40434846d58a96 0x18f480a469183fa 0x2e362808a348c7b 0x1b525dac5010d85) (w 0x1a8477746d58d42 0x2ef672d86fb1a36 0x2f3646e840d11d9 0x2f3e64a8f83046d)) (q (w 0x1b52152c4770549 0x7fe2a581ff1d8a 0xfc211fd1b3047d 0x2d4a36aca19082a) (w 0x1bdc47649dd93ba 0x286615183c28def 0x28625a9c38119ad 0x1a2c3f54a19873a)))) (q (q (q (w 0x3ea445f47eb978e 0x2f5e1508d4e97ab 0x36525f0c1fd16cd 0x259c50287e70d42) (w 0xf0415a85ba8fcf 0x1940a04a05878a 0x309602e909e980b 0x2b9251cc05d1471)) (q (w 0x365c22288a315e2 0x3952613c5670b1e 0x115261cc39305ea 0x19047e04c43859e) (w 0x316e2e588ec98b3 0x1102631c1032185 0x176a635c0c90186 0x1faa267c68f099e))) (q (q (w 0x10b42e647eb934a 0xdd2218c4850862 0x335238bc90b0e2e 0x318c6a14c71872e) (w 0xe542dd8b970e62 0x3fc1fe84d898eb 0x325e24b8f9698f3 0x439a64cc0f311d9)) (q (w 0x2fd45da4ca98576 0x248c5e68920976b 0x140453e8310979b 0x23b41cd89dc8623) (w 0x2776491892111ba 0x23b449285670075 0x1c3c491891f11ba 0xc465da83110077))))) (q (q (q (q (w 0xc461888ef511f5 0x18345e6860f0e2d 0xb6447c47178622 0x1c5c3878501146a) (w 0x2d2238bc3110c1a 0x7f4173839b0ace 0x247c46e88ed13ba 0xc44306870f1246)) (q (w 0x140451a88fb0e2e 0xc46188860d0e1e 0x242c5e6860f06e9 0xb64306437597ea) (w 0x242c47d86b10d7a 0x411216cc37517ea 0x247c46389dd0d8a 0xec18882d91246))) (q (q (w 0x295c3f3403b85b2 0x259c7f843758f1a 0x1d6c09c82ad0ec6 0x7d41ba82328e2f) (w 0xec438b80f707aa 0x1104398886522c6 0x16ac36d80c30192 0x9ec2ac81950396)) (q (w 0x6542ac83bb15a2 0x48c685427b8cc2 0x22c22a809d023a 0xeec16783b1033e) (w 0x9ec02b8f830ab2 0x247c46386b1099a 0x1641fe896a84f7 0x6542b3827b01fe)))) (q (q (q (w 0x31c213dc91f118e 0x215406180c90c2a 0x19041dc8547141e 0xb3e49282b90ace) (w 0x72c01d88fb04f6 0x65449088dd1246 0xb6448f8311118e 0xec38782ce8077)) (q (w 0x237446381cb032a 0xb64491891f1242 0xee2e288ed0622 0x4048228e791bfd) (w 0xb3e47d827b8ace 0x1a1201dc5cb0075 0x254201dc03b0b96 0x67416cc14b1c42))) (q (q (w 0x15640738a450996 0xc2201dc03b0a02 0x1e0c0e9875306be 0x4148b882091fd2) (w 0x1d0c5968d15064e 0x168a082c2e70f92 0x3bac19943118372 0xee607a8c8686eb)) (q (w 0x1c2a1eaceed09d5 0xccc40e83930abe 0x168e506870688ab 0x39ba2e5c6551961) (w 0x1c7c51a47178376 0x1b4e38786d28eb7 0x42623c1c0cd0269 0x44cc06947e783ee)))))) (q (q (q (q (q (w 0x2b5438340d39736 0x1ecc3a189a51136 0x1b1c173830b0ebe 0x15e473f859e92a3) (w 0x35442238a8e92d7 0x13846168408888f 0x17bc2f983390caa 0xe841018e5c93bb)) (q (w 0x17b4029821e94fb 0x14fc75940538bde 0x14fe002891c843f 0x91a1c2c3850dfd) (w 0x28ba37fd00900e6 0x2cf2517c6b10e32 0x3dfa138c5cf04e2 0x1a942fb49a19342))) (q (q (w 0x2a3e2ba8e8a8bef 0x35e210fc571043d 0x191c3854ad18aee 0x5425b4ad58ad2) (w 0x210c3b580cb0276 0x4d25a4c83913be 0x3f1a5dac1390022 0x11025e6c36906c2)) (q (w 0x25d43b28d17176a 0xfaa5dac7d90fba 0x41ac45143eb8b76 0x42a43208de71142) (w 0x254a5fac6110b56 0x51471088b30216 0xdac3ac49538296 0xdc00a8cc88eb3)))) (q (q (q (w 0x4d409d84b70962 0xaa41558d5e98e3 0x28fe0798a3e8553 0x32b634e86a909cd) (w 0x41f2657c1ad1ef9 0x23f2658c39b0d8e 0x188a47fc8ff000a 0x338a311c7a110ca)) (q (w 0x44c648486588da 0x331e2fd85d09983 0x8643eb829b1855 0x1c6c51a47d784a2) (w 0xd9c1df4cd78a06 0x33ae15c908099c7 0x33de0dd807707ad 0xdfc1eb83c71879))) (q (q (w 0x6441ac43c78376 0x2bfe0128afe99f7 0x1e0231ec2e70c79 0x354470478186e2) (w 0x174474185cc99ff 0x11fc7634d018c0a 0x342e2a684c29a13 0x15ba299c42b0a65)) (q (w 0x3a741f9435186a2 0x346e06390c68adf 0xafa229c4530815 0xe7c6da42bf8f56) (w 0xe7c1d08b0e8f57 0x177469285da9a3f 0x11be292846e9a47 0x2672692c3931df9))))) (q (q (q (q (w 0xae46d5499d8d12 0x16c43dc4d27832a 0x132a2d8c2e70f66 0x6bc6224d338a9a) (w 0x10be21785a09a73 0x190436384ef0cd9 0x58c5de44ef8c22 0x152c44081ff0b4e)) (q (w 0x152e29e85a083ff 0xf12440c97b1a89 0x3cea5dec2bd0322 0x153451f4d3b8322) (w 0x7fe27981fe947f 0x13e627c811514f1 0x16ea53cc5270dc9 0xd9c7504d3f86d2))) (q (q (w 0x185c3704d4185ce 0x31406587309a87 0x17b414b865c9abf 0x13d42634d618be6) (w 0x35be3fa8d229ac7 0x1f143e4885b1685 0xf5c52a83dc9687 0x2db44ce88169af3)) (q (w 0xaec339499d8962 0x1c7c35f4d7f88e2 0x342e27e8d0a9b03 0x3aa227fc4ff1a65) (w 0x43146884d338ae2 0x27246794d118b56 0x3a742e484c69393 0x41ea6c2c31b0b93)))) (q (q (q (w 0x301e52b897b180e 0x457a1acc19706b1 0x291a6c4ca5712f6 0x3cda6c7c0c30396) (w 0x2a4a2b7c5010ade 0x19d471c4a9380ce 0x367629685909b2b 0x4045fcc1fd17f1)) (q (w 0x1e2601887889b47 0x6dc05284590139 0x1ac438e8e34813b 0x116631385cc814b) (w 0xb2c03b4da78c0a 0x36c615c82309b53 0x2da26d9c57b1dc1 0xae46714b6986ce))) (q (q (w 0xc243468c0c99c7 0x214c4278743112e 0x358a6dac6111cc2 0x15242524d638936) (w 0x14f62d085a50a7a 0x13b4288845b1069 0x1446359849b19be 0x1acc2f6846109cd)) (q (w 0x117423084e89b7b 0x28ee51d8b729b8f 0x155c2a2809d0835 0x1acc2018c1c813b) (w 0x37762d58f8a983b 0x1f9a652c5491949 0x425c8654ddf86c6 0x5ca26bc4d509ae))))))))) (q (q (q (q (q (q (q (q (w 0x1b0a1a6c16b069a 0x37726fac71b0c0a 0x1c6c2ce4ddd8396 0x16bc663459d88ee) (w 0x37fe2a284c4998f 0x51227fc0e709fd 0x3842624e018a02 0x944444e09893e)) (q (w 0x13fc710814b098a 0x39c27fc1b50a9a 0xa8c61948898a06 0x38a608784ec9c2b) (w 0x2a726f0c5671bc1 0x1c8c32e80272036 0x2a7623086ad1ac2 0x409a718c39b2101))) (q (q (w 0x1b8a641c4ef1906 0xf6c1ae839323ae 0x184464182a107ba 0x11a463d43dd8d8e) (w 0x38ce3048f589907 0x191c1b0836923d5 0xe6c15c8a911962 0x393e32391ea9c6b)) (q (w 0xbbc7d184971d29 0x37143668bc6892f 0x39463f987f50f3a 0x7d41fa8a750679) (w 0x2e5a53ac5dd0bb6 0x2d0c77f4d6f9ade 0x204a72bc1fd22da 0x30bc6154e5d89f6)))) (q (q (q (w 0x337a737c4e10fae 0x21645954e739ab2 0x11dc4e64b2b8f92 0x1c443c381fe88ef) (w 0x7340658daa83ff 0x3eb48dc85a0839b 0x15c423b4e75988e 0xf7223bc5a10b4e)) (q (w 0x14847734e798376 0x7ce16881f29cf7 0x2ea635b81271751 0x372273fc45f2105) (w 0x13cc23b8c47194a 0x174421b8afe88ef 0x33320f1c1e30b9e 0x162a57fc52b091e))) (q (q (w 0x20ea58ac52b162a 0x20ee0c98a2108e2 0x311e44d9007111d 0x1f9a6e4c0bd06ad) (w 0xaec81b4e8385da 0x22a459588a29d0b 0x1c746284b2b8e0e 0xeac09383d498a3)) (q (w 0x344e3588d1287ab 0x348a743c2512335 0x29ec4d28e519ca2 0x21de43b89609d13) (w 0xb3654682cd00ed 0x3a2e2b3810110ed 0x2c1e61e8da9160d 0xc9c19582591d05))))) (q (q (q (q (w 0x1aaa6d4c393136e 0x2b405884eb0a2e 0x144405b86aa8163 0x2c426284c70a2a) (w 0x2c62d786b30936 0x13c205bc5570985 0x3b82263c1270d6e 0xe6c6e04511822a)) (q (w 0x1abc27d85108a2b 0x13d424d84e68a23 0x253c3ae45178d5e 0x1aa419784f08d67) (w 0x139c1fa85da9b83 0x43da74ac48d0d1e 0x19447949939326 0x91c0f9824480cb))) (q (q (w 0x340e0658d0283e7 0xce2740c4071d01 0x3a5e35b82fb0242 0x42e2659c0eb1965) (w 0x28b43354e9981d6 0x26ee83789ba8cd7 0x3a424ccc0f11331 0x2662516ceab15d2)) (q (w 0xfa469b4ae99d56 0x3aa60928e809d3b 0x2f0a2a4c5490835 0x15143fd4eb399b6) (w 0x3ad603b816c8ff7 0xb2c66c80770e6d 0x39c451681808597 0x3a8a39bc49b09ea)))) (q (q (q (w 0xa6c32e4ea38736 0xac21c83f09d6f 0x23b407288c68057 0xffc3f288069d7f) (w 0x10422282bd08e6 0x17744dd8e531bce 0x1b1c2d5864120de 0x10ac3d643ff8c22)) (q (w 0x1b8c372856d216e 0x226c7e089f10e0e 0x1b1c3d98743134a 0x26ee35183348fcb) (w 0x111a4dcc1151371 0x9a41464447888a 0x37e427642698696 0xe9c880428d9d1e))) (q (q (w 0x26fa1d3c19f19b2 0x37e657885d913f6 0x29c1a1832105e1 0x1f2c3728307002e) (w 0x258c29583fd0962 0x1b1c4df85db091e 0x22844bd89df0ace 0x228c6fc885915e2)) (q (w 0xc8418182f0860f 0x1b941f180a70686 0xff42e084b10f96 0xc1c24789630a56) (w 0x1b1c6fc89bf0bb6 0x25ec4b389df0ace 0x228c42c8af11142 0xf8c06842f18b56)))))) (q (q (q (q (q (w 0x12bc37280a70606 0x14ac1fe84b10f96 0x26fc2ef848f12c6 0x2bc4450897b13be) (w 0xbc42d588a310b2 0x3bc2068c5670d8e 0x42f46c342f1824e 0x13ac27486a907ea)) (q (w 0x541f24303824e 0xc863478f8a860f 0x14d21a1c4b30d26 0xcf2275c53b081e) (w 0x1ad410c8c350536 0xbcc1a583148a6b 0xd2c05c8c908697 0x48420440b98166))) (q (q (w 0x294c0568c908243 0x2e4355834f06aa 0x2e617985af0d6a 0x173c13a80dd0631) (w 0x16bc10c825703ce 0xce21a5c0b905e6 0x1ad41a582f3015a 0x173c13a8318815b)) (q (w 0x48429a427583ce 0x1174056827504ae 0x2e41a588450bde 0xbcc2d786b50016) (w 0x7ac39a8c86815b 0x79c39a82748173 0x2112090c2f30b5e 0x16bc35a821d185a)))) (q (q (q (w 0x2e4056800d05e6 0x106a05cc2f30b5e 0x1aac24e883508b2 0x1024028833d06aa) (w 0x38ac12b82f30bd6 0x1ad405c85af0f32 0x87487942758caa 0x1166584800c8697)) (q (w 0x17cc1a5c21d0696 0x2e42d780ad04ea 0x7ac22c42758d6a 0xd2c2f74459801a) (w 0x1ad405c80ad0b5e 0x14429a8c2e8697 0x16bc22c821d108a 0xd2c05c80ad05e6))) (q (q (w 0x116205cc34b04ea 0x446213ac5af015a 0x18ea1a5c6b5080e 0x173c20d83790caa) (w 0xbc5e083ed0632 0x1742017c5af001a 0x95c56f802f21e6 0x17cc2f682190242)) (q (w 0x9d405682f30d6a 0xbe2d780b90696 0x8648db86f30c75 0x2b7c25082570d56) (w 0x1cd41f683190836 0x340f585d10b9e 0x2b417986b50242 0x100c2d7834b04ea))))) (q (q (q (q (w 0x33ca017c0b9005e 0x15cc7e140ad9706 0xec419a40b982aa 0x1b6420c865c8243) (w 0xbe2fd802e84eb 0x23821bcc53f1235 0x173222cc8df000a 0x1aa405b4535906a)) (q (w 0x10fc21c8e38816f 0x30bc12a86d88873 0x14ee17c8a54887f 0x2a3a132c34104c9) (w 0x18d41c241c18382 0x105420b857e8683 0x44fc5e8862c870b 0x26fc4a9457f8c4a))) (q (q (w 0x177e0888c048b83 0x1484188c4830621 0x1bce68184b68c5b 0x21164b0828713e1) (w 0xcaa470cde50145 0xe4624781010722 0x381a529c1530311 0x1c4c6e84adf8d62)) (q (w 0x2e0e3578bba9613 0x14425d4c5771751 0xdf428c45118af6 0x2bb60d68aec8a33) (w 0x34ca2e5c5f90b95 0x128c71444a18942 0x2eee2018dbc8bf3 0x15ba24cc2e70931)))) (q (q (q (w 0x6dc165456f81da 0x1be615b86f88597 0x3dba523c0c3148d 0x4ac2e04bd18842) (w 0x1ad635a89dc8b83 0xaca0e6c05d0399 0x1adc53a42a98552 0x362430785d28567)) (q (w 0x25ec1ef84ad0dd6 0x9bc0b944ad86ce 0xca2137cef9069a 0x12c22e9c2e72382) (w 0x1cea4eec4af1b06 0x35da39dc5410ae6 0x7848ec4a7586d2 0x1af2602c5af0bfa))) (q (q (w 0x144964c2d8e3a 0x2bc426a4c35926e 0x2f1c4e788a3025a 0xcd2681c5670c82) (w 0x4640064d339832 0x360e074831a9aef 0x16c400a80111f15 0x7f48168b190466)) (q (w 0x460e585ab05ce 0x24840088cd711f5 0x2a346fa892306ba 0x1c6c46e850318a2) (w 0x32dc57c45b18352 0xb9c0fe839b1582 0x140c4918cd711f6 0x6a438d86c711ba))))))) (q (q (q (q (q (q (w 0x314c2d8890b06ce 0x3afc71345b18a06 0x1afc6fa869d186e 0x4ac0d485b111da) (w 0x14493871b0a06 0x1c6c5368a331236 0x15ba2d8c5032396 0x59c719891b1e72)) (q (w 0x1afc34e869b1466 0x13e2560c8ed0a06 0x1824490907707ea 0x242c0b3891d1706) (w 0x248c38889270e3e 0x1c6c49285031026 0x3b427f4cb79236 0x13fe4768503196e))) (q (q (w 0x38840a580230019 0x3afc0da831b196f 0x140c095835d146e 0xe4c6604cd791da) (w 0x226c47d87e3077e 0x24845d686e31962 0x33063638925189e 0x248465e87771351)) (q (w 0x38c4277839311f6 0x335c66089232102 0x249427f88dd0572 0x1c4438d890b124e) (w 0x13fe47685030e3e 0x2cac1cd89711215 0x249449386410d8e 0x246c0fe85b1000a)))) (q (q (q (w 0x1ab446e8a6d1246 0x28cc56088fb0d3a 0x140c27f8a350d7e 0x1c5472d44ff91da) (w 0x1dde06f8ec08b63 0x453a4b8c6051d59 0x399426a852f0a4e 0x25cc25889650652)) (q (w 0x1d8c3b089df12ea 0x3341738101091e 0x29c48998d729353 0x305c3dd87f51242) (w 0x112c49187410802 0x7d40fe822907ea 0x25cc1948e6509aa 0x4324173848f12ea))) (q (q (w 0x249c4d4813700ba 0x10060668101000a 0x43ec11491c11f45 0x1ecc40887411efe) (w 0x432409b805d0802 0x123c17380cd1352 0x100600289270202 0x404732914509a9)) (q (w 0xdfc38f83d69353 0x2b061cd890a94db 0x4e40c78cc194da 0x6e46604cd78726) (w 0x10044768cd71f06 0x247c4d488270ed6 0x123c295852f0a4e 0x4040958005124e))))) (q (q (q (q (w 0x6bc5364cc18726 0xe4c1cd890b19af 0x10044768101064e 0x355c2b385f09b0f) (w 0x313c4928921096a 0x17c6002892718a2 0x14142f891bf1215 0x13342548d87123e)) (q (w 0x7f466089230256 0x40419389650652 0x237440989228be3 0x12a409584cd0a0a) (w 0x6546b58c749983 0x334476917b1216 0x12c406080cb018a 0x207c3f189df12f6))) (q (q (w 0x2374141848f104e 0xca42f88cc10a56 0x144938101064e 0x247c2478f93123e) (w 0x469c1ed42838202 0x242c38f80bf035e 0x17c446e82830736 0xa0e08083270726)) (q (w 0x59e14182e702cd 0x36ec8008d3f0785 0x1f8c01e898b1abe 0x32c09b45f18ed6) (w 0x30425a4c7580ba 0x247c295837f062a 0xb940808005124e 0x1f2414182e711da)))) (q (q (q (w 0x23b41c98cd71216 0x242c3e4828305ce 0x29b468a8da88507 0x1f243b5828318ea) (w 0x237420088ed0202 0x19ca141c90b035e 0x24845d68c111cf6 0x347c33644b5924a)) (q (w 0x392c49190230c82 0x43542af856b096a 0x21ec44d88a909aa 0x24946518283104e) (w 0x123c0d783cf02b6 0x1004476871f0202 0x249c363890b11ba 0x10bc622415b800a))) (q (q (w 0x38d46ab42838aee 0x576241815c879f 0x312c54791bb0b4d 0x12d61ae8a58885f) (w 0x1a9c17c915304ad 0x152e2b9854a94db 0x216c3e488a51325 0x28724c9c39b10be)) (q (w 0x3112547c191057a 0x399a141c283094a 0x190459544a58db2 0x32424c4c4583fa) (w 0x1e3c3e08a571efe 0x358224cc7c510b6 0x1f5452e4cc18812 0x147e0aa851e8fab)))))) (q (q (q (q (q (w 0x2a661238a990471 0x8ea66bc7e31d45 0x85435a4d1f85f6 0x1174737901a8d6b) (w 0x26247ae8847147a 0x28f610a86a705f2 0x174a337c5830cdd 0x2b6a2e9c10103fa)) (q (w 0x23c14d840900a2 0x3572047cc2f08ba 0x35845b98415000e 0x6740474adb8b5e) (w 0x17ec72485af15b6 0x196c2ae8eb49a7f 0x458a2aec4150832 0x10245b94d6b868e))) (q (q (w 0x8c415d80609b0f 0x1c7454640618466 0x36f62b3877c951b 0x395a6f2c7e71589) (w 0x46a26fcc1010ace 0x7242204e2981ca 0x27ae02a89ea9c57 0x3582719c3850315)) (q (w 0x1aa47124e3588c2 0x3cf22b7cc4f0ade 0x3b60768cb30046 0x2a822efc1a50bbd) (w 0x1c8c6e84aa185e6 0x4d4612813a9ba3 0xda430e851c984b 0x33846ce451d855a)))) (q (q (q (w 0x42742b285610826 0x389660883e69b3b 0x43c272bc5671089 0x396e1b083971f92) (w 0xc1a732c1951a79 0x35a47ca8c250fde 0x41546bd4307807a 0x107c3cf875d0fda)) (q (w 0x19140fc85dc883f 0x18442378ce08bbb 0x19162b3899488df 0x39ee1b082ed1d41) (w 0x2ed64f48bb51b39 0x30cc34087e10402 0x8060ca81010556 0x1a060808bb50fc1))) (q (q (w 0xc9a381c1010e05 0x2e064ba89731702 0x2f3432391eb1a85 0x461c383896106c2) (w 0x225445190ab077e 0x31225dac6c70fba 0x335c4544c498346 0x439486a89d299af)) (q (w 0x25ec4b989a51432 0x210c41c88370fc6 0x2b4c8724d438d8e 0x2862569c369055a) (w 0x283472b4eb5941a 0x31cc5b94e579432 0x1c8c7524ec1a036 0x14ac24784ae9d87))))) (q (q (q (q (w 0x335e66b8eb89d8b 0x2aa2132c2650dc9 0x108c3704aa980fa 0x39f2763c52d0b16) (w 0x1c4c1eb4e7d8a9a 0xdc44764edf8702 0xdc40f3831a9dc3 0xc6a1d6c3ad136e)) (q (w 0x2a1a771cc7d1df6 0x1a6c59947158e2a 0x1dc1659168950f 0x277c3318b009dcf) (w 0x198e29584b116da 0x336416b89b714a5 0x8544f68f0c85af 0x2c06740800c93db))) (q (q (w 0x3a02620cc41178d 0xbbc7414eed8232 0x3bbe1798ef29d07 0x6cc166c2cd1711) (w 0x23b2779c9250e3a 0x2c9c6674efb86fe 0xe0670383810e26 0xc52593c0d511b9)) (q (w 0x30445f88771872 0x159c6fd89c70326 0x22fe24781010a56 0xb0a4e3c5d92069) (w 0x14ac25842c380be 0x333e0668f789873 0x1396066852b09c9 0x97c4758f910585)))) (q (q (q (w 0x40b424c80110466 0xb9c0e5840d205e 0x1ef4370401183fa 0xb0e066850c8467) (w 0x103617384992041 0xb36492871d0599 0xb32111c2930445 0x159c57f42938342)) (q (w 0xa1c01f8b98859b 0x33c0ab836b06c6 0x378478e8dfb018e 0x159c16689e30d8e) (w 0x55a143c52b091e 0x12662b38dfb0d16 0x4062286c5730a3d 0x2cd4265451f8376))) (q (q (w 0x323dec5210dbe 0x118c0c149e39c42 0x1141994463830e 0x36fc4764aff808e) (w 0x36fe2969068966b 0x3d323e8c7530fa1 0x1c7432e4eff934a 0x173c1f4863a8e3b)) (q (w 0x7b42fd85af198e 0x19742328b7c9e13 0x3a02683c2511a0e 0x26ca785c4071476) (w 0xc42db457f8afe 0x173c0f58b3c8b6f 0x105457e863b07e2 0x17b4128821b0812)))))))) (q (q (q (q (q (q (q (w 0x86e2d780530bde 0x411c14e80510315 0x3c3622e8c2f1d6e 0x204278ac5fb1809) (w 0xc2278bc99f1dfe 0x228c3a18af11672 0x197259ccf4d1152 0x1054216871d0d0e)) (q (w 0x2cf4018825107e2 0x15fa343c5cd109a 0xd7c7e5457f8da6 0x28648b182889e47) (w 0x1e6453686b48513 0x391235ac5af0bf6 0xe4c477c21d11de 0xb9417d8b691782))) (q (q (w 0x29b60e1802f11da 0x3bf2478c6ad11e1 0x47419b83930b46 0x1b1c53688f1001a) (w 0x19d42e685cf0062 0x16bc717863f0d5a 0xbc47681950bf6 0x130413745a39c96)) (q (w 0x14840cf85cd0b9e 0x36dc37288ab0c1e 0x22843f1897b06b2 0x23043638f4d1152) (w 0x23b41b383b50a02 0x3d3233ac8cb1236 0x17ec717863f1626 0xbc47683670b5e)))) (q (q (q (w 0x168c46348c18a56 0x19d44608a61124e 0x38bc31f86b50b46 0xbc49385af0bf6) (w 0x38e22d1c5fb1eba 0x21fc58b83ef0876 0x392a33ac5fb0b5e 0x168c1da85810e46)) (q (w 0x230659482d48b47 0x16bc3568275181d 0xbc784825304a2 0x18ee31d8b3c91e3) (w 0x29b62c68d891071 0x1212589c6c716ed 0x39bc460448588ae 0x16bc10a8fd71e32))) (q (q (w 0x380c7374b298bf6 0x399c26e912096d3 0x173c56384dd8dda 0x14141a58e4b1782) (w 0x8bc0048581189e 0x17ec2d18b29005e 0x18c426e422f8b5e 0x11846e0822f1c72)) (q (w 0x2da42f98d61082a 0x1ab46278e4b0a0a 0x17ec2d78e2f0b02 0x8be47d8b290b46) (w 0x2b1c32e81e90da9 0x2ca408991210fae 0x16bc717802f045e 0x7a647d85a30bf6))))) (q (q (q (q (w 0x1bd4607887f0019 0x19741288b3d0dda 0x2dc41a5849b1776 0x17ec0178b2909ea) (w 0x2472117c6ad0b5e 0xbc2d184dd8d0a 0x38bc0f48ef5045e 0x23ec2d185fb0b5e)) (q (w 0x7a647d85a30afe 0xbc7f38a6f1681 0x15fe35a8fd6845f 0x2940f4c1e91215) (w 0x3344cf40a591f6 0x1ad627d8f5c8b47 0x391458b88f10019 0x16bc38e8c2f082a))) (q (q (w 0x1b5672587130bf6 0xa6c60b88ef0811 0x13d436a82190cb6 0xf2c2ae4409989e) (w 0x27b2059c0b3066e 0x2ca1e5c5fb147a 0x344c2538dcd017a 0x18ec12982750d56)) (q (w 0x322438e84150832 0x10242c0802f0d5a 0x1c4c2d78e2f0796 0x3302059c5fb1c96) (w 0x9cc0f68415000e 0x1ab471c8cc715fa 0xd4a05ec5fb0b5e 0x11942f9832f065a)))) (q (q (q (w 0x94438e8c2f08c2 0xbc35683ed0c76 0x1c4c2fd85af1c5e 0x1972139c3cb1c96) (w 0x357408684150fae 0xbc28280bd04e6 0xf2c2048c4f0b02 0x392c38985af1c5e)) (q (w 0x3702139c0b30bf6 0x2da42f98d6108c2 0x313c1e580b304e6 0x1ab471780a503d2) (w 0x29647d85fb0b5e 0x2ce725871f123d 0x87a0f4c4f7123d 0x313a139c71109ee))) (q (q (w 0xf2e052835383d2 0xcb4725859b0315 0x1b64355832d865e 0x18ec0048253094e) (w 0x106422f845b07e2 0x13f482380bd082a 0x17bc10e85ed005e 0xcbe2d786ad0bf6)) (q (w 0xcbc1f6c7230efd 0x2cc62785b30baa 0x129c1968e66865f 0x3574129800904ea) (w 0x106423084650c76 0x17cc6b08219082a 0xbc2fd85af0d5a 0x10dc31d421989fa)))))) (q (q (q (q (q (w 0x8646178251167a 0xbc2fd85af017a 0x16cc2ea832f07da 0x2941e580b3189e) (w 0x1449a40bd91f6 0x13742818ef51236 0x17ec1e58c4f017a 0x2f647d80a5005e)) (q (w 0x21444d98b57045d 0x8662fd85af0c4a 0xbe41ab821d1791 0x8be3cc825706f6) (w 0x5c4006817711dd 0x276c1388b0b04de 0x390411786290b9e 0x130425e84bb07de))) (q (q (w 0x17ec10c85af0d5a 0x29420b8c02f0166 0x22e40cf834d1bb6 0x36dc44d87e319f6) (w 0x18a477c802d0046 0x38e46638d010c1e 0x23341b386c702e2 0x3bd427e88e31222)) (q (w 0x2cc01788ed0bf6 0x5c610c89270b5e 0x1d0c187850f22cd 0xd9c3638db71136) (w 0x5de47689111256 0x294c20d845f0b95 0x8be2cc85930a82 0x363411781a30699)))) (q (q (q (w 0x3be4016825702ee 0x369c30786290386 0x1ab471c8cc71a02 0x17ec3cc80b3005e) (w 0x5c410c89270b5e 0x173c2db8796805b 0x68c017834c82ef 0x189c81c802b0432)) (q (w 0xbc38d81770c52 0x399a10cc5af0bf6 0x5a2117c6d70a26 0x8bc2538b3b069e) (w 0x246e482190b32 0x95c81c83f105f2 0xac0bb86290c4e 0xbc35684f70e36))) (q (q (w 0x247c2d785fb0f32 0x313c0598171005a 0x2605288fb017a 0x23ec004857f1651) (w 0xae4f2858c8013 0x1a9c42384e11181 0x85435683350666 0x30ca016c6031eba)) (q (w 0x854401402f97e2 0xa6c6178eb708c2 0x137439140a5805a 0x12fc1338baa8167) (w 0x1c8c05988d90626 0x840b640b38a0a 0x4740bf89e7001a 0x9a43538ef10246))))) (q (q (q (q (w 0x3d742cb859b005a 0x9a40598603197e 0x32fc10a86ad1e5a 0x1a7c75b84151eba) (w 0xa6c61788470d4e 0x2943018009005a 0x91c0229164814b 0x3bc410a80a52012)) (q (w 0xa6c61788470d4e 0x3bc40898603005a 0xa6c61788470d4e 0x5a2052c02d0c06) (w 0x279c8e98021003e 0x9a408e817f02f2 0x2ce3568603005a 0x854059900922c9))) (q (q (w 0x30ac4c480510c06 0x180c10a80a514ce 0x2a245d7800c814b 0x84434188688167) (w 0x2a4c059838300ee 0x2ce301872305ba 0x45e2052c0a511f5 0x293205ec89d071a)) (q (w 0x223465441719bd6 0x3043de41778576 0x72c4b38c230a36 0x5fe0f2875c82f3) (w 0x260210cc47f0b4d 0x52a117c6c90ac2 0x2372134ce011c16 0x29446e426f9cda)))) (q (q (q (w 0x231a13ace6d04e3 0x192a13ac27509fe 0x3b9214dc90b0e3e 0x9d414d42bb8182) (w 0x2449088c711f6 0xa6e38f83c684eb 0x2c1a137c26f1241 0x242c459871f0376)) (q (w 0x72c28d878d1952 0x9bc46e80cd11f6 0x2405289210c22 0x210446e432d84ea) (w 0x294137890a865f 0x302448d426f8012 0xcb4356826f0e3e 0x2f3c0dc829884df))) (q (q (w 0x242c84d87dd160a 0xd745a78c8f0726 0xc5441781c31976 0xa6614d82f3163e) (w 0x2cdc14dc1231909 0x23b417988dd0532 0x29447d800904de 0x1d6a137c2750256)) (q (w 0x3f3c2d3427589fa 0x9cc3c68bcf0372 0x242c48e876d09ee 0x72c3888581055e) (w 0xa64066891a8533 0x37c434288ed145e 0x24dc27b8ad08533 0x37c434287110532))))))) (q (q (q (w 0x29400488c711ba 0x9bc49388fb1be2 0x1c4405280090e12 0x247214cc26f124e) (w 0x249c14c803b03fe 0x9be052800904de 0xa660e58a570f35 0xa6614c8521180d)) (q (w 0x2efc51b829b0019 0xa6e1798c61169e 0x2c02137c26f1249 0xbec2f1432d9ab6) (w 0x248217dcd5b065a 0x13741a6c9271cda 0xe411b435791da 0x1e3467983c317a6))) (q (q (w 0xe615c81cb0fb6 0x2121bdc5590301 0x1643988b9b1b8a 0xae448d81cd1a4e) (w 0xe0e0ca8aaf0396 0xd3448543c785d6 0x8cc345899c8797 0x1aa401384ec8467)) (q (w 0x1ab411d83ed8666 0x3a5a11dc11b09f6 0x102635685f9004e 0xcb4006821d1501) (w 0x43b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(4,15504023606),(8,277329702366310821784260517913),(14,128450877253388956818538501),(19,127006949040225),(21,4058720597063177322528),(22,127006345191593),(23,240180014953544966570481205268),(25,7231862348606625349765),(28,8437762200399308327543783171629088),(29,1139536064345866327),(30,10330568516987066195975),(41,609138438975003871658447847592),(42,141298586280021),(48,6003873029522664707172846482276356),(50,7674566194725924208775),(59,12953559214),(64,139104731668712),(66,122105677168612308198793248),(71,4990067045959009042495797848498336),(72,959367338091946117),(77,92914571714625),(78,66801010715975157009186952),(80,8892267488468502978700),(82,131956898865206),(84,12544200348019135275027),(85,34156213174251582665654304),(86,279794096136858633875023380488),(87,13134545706772720951337),(88,571997517233665424539738333316),(89,2865988802518567054392796480180332007339065489),(91,972894631259308211),(92,1013430322749120654),(93,4169401060404111065105),(94,139100369002630),(95,1153045212618522793),(104,948327658930465328926311505944),(105,309513120224451282288920018948),(106,8412530502476195242009),(107,1153060608197492910),(118,7969952806079227306117),(130,71946534327728328561881216470743367720),(134,100615582834820),(139,255041944849045820856086970372),(144,1107986125593895078),(158,14020088513050473570349),(168,4990064567963310287404147288637573),(171,4501442454832206561312),(173,68008275851191558607396889),(174,72846082454832482526281868),(176,140750441848848),(179,11437742481871408128025),(183,9335092931777203462169),(184,792315780876143723259682529312),(187,34156139261143708042731537),(188,8458299659199629918006480336232489),(191,20273019115428641263709302696475721769),(192,120960709206164),(204,31133160660864922755940356),(223,1616854395545960510),(224,77379554463065167384551569),(227,10920927390935567114248),(230,30528513107957241534947333),(234,14094969864054763257903),(235,17181638710),(241,76171182117838041390588037),(242,4501514520122959978537),(244,14564384864),(247,67102467358088673363148942),(249,574473094121388434720839237764),(255,9335133490567028859093),(256,2535581004224998450827180892348441),(259,12581165902558564524052),(261,1153045214430625945),(262,4169256924874264649748),(268,77379554481080115515359377),(269,343045504485543991795495103969040855908520),(270,69823436044559212631703684),(271,9445872500154771898583),(273,1035932929870848134),(275,1072075721353374567144484126761),(278,419242000169142919526458906160229339176966),(279,37782916796576830470152224),(281,309517654545131344500346880020),(284,1040433780048076967),(285,8523364140439584317537),(287,1032495191735817362175567913061),(289,96725429056282854917668884),(295,220455974060076),(305,11363685274753373192237),(306,7707625171273715408989293098991662),(308,65289853396412078711013521),(311,131956899323958),(312,131956897923112),(313,139103322202327),(314,123709353894071),(315,1067474069577007252),(317,3800466176181140906009),(321,77379554472072916932026528),(322,10330613552982870097937),(323,4612122915425703338016),(324,14906410399175761272864),(326,74357424381469331744276617),(329,1581168),(332,1032507282617142320124358205481),(333,15503646901),(335,12987070831177568526368),(338,9445818456959310561487),(340,277325772619590373231521382449),(343,16980353120),(345,7261637493191042687327402715832418),(349,1013428675696336917),(351,123615026459538941398024208),(353,31133566480215799031472153),(355,8191210148325296963726),(356,17181769782),(357,990898032773046412),(358,4612122915425703165972),(359,6715078766924048900121),(362,1040449173949063318),(363,8191223660772641087630),(364,7969880736940317376658),(365,8412688192243149996164),(367,124830151204845509595815961),(376,1040449723704950953),(381,70428452361209934345855108),(384,972878135564640392),(385,7261711771709979369298513823121511),(387,5679290115979549802650395752996882),(392,9445818456959444811921),(400,30528439411059537521967124),(401,5132024103121443089840328007811207),(407,6198669020849016111157),(409,104465886920854),(413,2892073),(416,9445872497405053116589),(417,102762421292389724458352660),(419,34155880939180379420876841),(420,126035017979635242799349786),(421,8560329705974398378119),(422,9298185895991423967273),(424,3542202753600629358668),(425,127008962699360),(427,571997214817580915917435969577),(428,11806353092076122742801),(429,1022421581635739802),(439,4575067281746565644332),(440,106115557138606),(441,17181450385),(442,8486430124843791212694),(444,16980295892),(445,139102651064468),(448,1139542661617164469),(449,288578224543159832262075398089727191187474),(450,123160269340877),(452,125906363785389),(453,1153060604975915181),(456,26297272838396777641328665),(466,123708011634857),(467,869292044929081486),(470,1031430430359199892),(473,1950094376470749206),(476,1031441424804364421),(477,1153060609002799278),(478,28412155116929533650141204),(483,288578224543159832262075398095225823109140),(485,9298185939425354489897),(487,7707625168553337135426549930377257),(490,9076798002144061431991),(494,77378373619193386508279909),(501,1000275199001013014158245199894),(502,4990044756086387984904244281131105),(511,2535581006038903828712371236995137),(512,3210116305033915342873),(516,69823436044559212833038433),(518,31133566376633007601950745),(520,3800421137435417001991),(521,224306412503116),(527,63140865368403492533226020150628941828),(530,1531277205727518788),(535,77379554481080116186448017),(536,72544109497576526230200526),(537,115465624150921100168511526),(538,51509349549918677013035279974718914564),(540,127008962617485),(542,495449840583925815),(543,9298289548613520146631),(544,224851335888900),(547,13209409044479287631951),(550,72241841050086835198623894),(551,19647369106213181461676036),(553,126457864577158),(554,115460385735011465050636398),(556,1139528367697362984),(561,932349587209011350),(567,123324453689200277686329425),(571,9445818456958974992544),(578,1080995317242536140),(580,131956429430928),(581,1071984270166769830),(587,4501446954581060010003),(588,3579082729298287919126),(592,9076811514592278274183),(594,76170850062927867348992178),(598,8458339278116590225033410459901973),(602,1153060609002676285),(604,1855536378965319712),(611,999917328870719671),(612,1072075721021279122924192833544),(615,13208364209366274596947),(619,500952475217239648821273494983495706288150),(622,1139537713680515224),(625,1265558230038773780),(626,37782510923167361879416857),(628,999917878962077846),(629,1567320846489067604),(631,4612194981816908087344),(636,123709488152729),(639,15100747828),(646,137454054760658),(648,14698602649),(650,283760315320401964),(651,122060220833990),(652,869294245831614633),(653,15385071001762416369684),(654,37782658519626953905217568),(655,9445746397715736731841),(665,4021822604766240997454),(666,71335183677961896652873934),(667,9445872497404247769248),(669,860288146155643045),(670,77379554490087315307290784),(671,16980295765),(673,139103053717710),(675,34156213174254881670037540),(676,1013431426824708302),(677,9445746396066469290144),(679,77380587521266241387331744),(680,15101305038),(682,1139532216391082190),(695,69823436035550915073351812),(718,8892344075504718643407),(721,102763306790158905553362969),(724,16980385985),(726,140753999012009),(728,9335137998564702724284),(730,140752858054825),(732,7261357683377394186456379252948996),(733,1819489987813892140),(734,3579060199205053571094),(736,720660062951604240),(737,13134644792563807584292),(738,16980386005),(739,1540282755714834454),(740,8597155632980245651604),(745,2089335803481251900559381196120084),(750,13208377720165357707305),(751,84122572824711),(752,13208364209364596613161),(760,71947000788486286987382497846445211673),(762,1026939476591943827),(763,9076870067984168173734),(766,1040457421158785193),(768,124830483246286120871010391),(784,767540355810700743991263117318),(785,37480722248663321169739820),(789,1139543212782297220),(790,9445818456959444197469),(798,26296424243129542303227924),(802,4612122915424361177113),(808,15385147558010427047996),(809,37783101291044110716018729),(812,122113314206227216940310560),(817,2535603291982294453978966109339668),(819,4612194975767178092576),(820,34156250045217882449068076),(821,1616854396015837264),(823,911158025127214133908488298544),(826,76171182113334441092489349),(829,945844527621523350613574656049),(831,9076622340864584368191),(832,53337808911873974398702570825924681734),(833,574473093641755076055350427813),(835,39715473597214221067693863103297290405),(840,3800421130838347161625),(842,1927607717301207090),(857,56826586148181901351099326660969087020),(858,127557778727065),(871,1153046861885243408),(872,1589788262325731348),(873,9335137995816192090209),(883,1711436585126035516),(884,3449189),(885,14020088505352482988085),(887,135255501217945),(888,1860038327513047062),(889,841827035144207538489986850822),(891,140754468642868),(892,2398355975300804952081),(895,70124191552762044587573382),(896,1400681613432176702),(897,11843201538727830822919),(902,29319919473864323226796049),(906,76473450434700799750308045),(907,1013431976714764481),(910,1157556509699743918),(912,9113736533434378395812),(914,213856219611140),(915,8560320698774472663204),(916,216055242866692),(917,594278926303732231058777817224),(918,1153060608667197628),(919,126033542186047456325828627),(920,222652312633348),(921,3318039),(922,8560320698774942154901),(923,122060556394709),(924,15385147558008749203476),(925,140752589643984),(926,213858904293420),(927,4612100396326377136148),(928,11363577185613537116185),(929,3547445),(930,1860016886029533206),(931,1153014420051066904),(932,31133566480221296723927081),(933,77379554490089513927573649),(934,3318025),(935,3800452653286959759407),(936,3318029),(937,216057927548972),(938,19042574141505591390339090),(939,6247190149987231109247751772323846),(940,11363757328498919055401),(942,3320765255823988736044),(943,2398346975800010866708),(946,3449113),(948,3514649),(949,3547417),(950,1032519373351505834276999733268),(951,3219739),(953,16980386007),(955,120960776315027),(956,3350817),(957,7870337527507329603326250598998020),(958,1540282755446136851),(960,869294245563146388),(961,10330559516384881221654),(962,3252519),(963,1139534415213011077),(964,990910679572848773),(967,3481897),(968,2433305),(969,418872699906048006),(970,3547433),(974,216060075294796),(975,222105241501740),(976,224854020571180),(977,220458121805900),(978,4501428928088392564768),(981,210014103363639),(982,222657145061452),(983,4169464109700120789036),(984,1878068121400131634),(986,7674638252319962153096),(987,17248952384),(991,37480832969660160073408558),(993,3449143),(996,3547447),(997,1896082519909613618),(998,2361457992901419450412),(1000,2361467000100808409132),(1002,30528513261094473681895444),(1009,3547457),(1010,93394131746692323263086636),(1011,17531453724441157293981700),(1012,3252549),(1013,15237834825745218388055),(1014,3318085),(1016,3219805),(1018,3252551),(1019,3318087),(1021,986405427121127564),(1022,70126220933327874010955926),(1023,1265559329550417942),(1024,3318109),(1026,18135842865286575351300104),(1029,14610325754071686414352),(1030,55009925276655107587874857),(1031,17249050720),(1033,15503917225),(1034,68010194893611054185111712),(1036,99517480640660),(1038,8191327264456335212694),(1040,4612122915425703477313),(1042,139104396026068),(1044,8560329705974398263431),(1045,762589200042650530363560067078),(1046,1391626030229389320),(1047,8412530547011919970441),(1048,139103792062657),(1049,1715922041267961924),(1050,1031444175731146949),(1053,34155733495824480477560849),(1055,9076653868811292082326),(1056,4612194980714644938793),(1058,210015110283311),(1061,131404123218092),(1062,71335183677961894102442152),(1063,3481957),(1064,139104396042456),(1066,33249260523574189116170278),(1068,3449191),(1069,3481959),(1072,869299193365471387),(1074,13577312605488041173069),(1075,945856537129287827),(1076,8560329677933764706449),(1077,9076820523440733208726),(1078,33854018585804027250196524),(1081,4612194981816907989030),(1082,3481969),(1083,4612109404625277739030),(1084,6896328780477671077391603794493444),(1086,18135842811238431282331656),(1088,1878069771674361916),(1089,972894629648474259),(1090,945823066051981443245023961132),(1091,824258248953725061),(1092,15101239449),(1093,1842034374364053553),(1096,1661854653530554376),(1097,34156139337704901708029969),(1102,16980025491),(1103,309519165776170312837313724457),(1110,756683909819277361),(1119,326703143683040413584073145368094435631129),(1125,119302783664152),(1131,95119098388615),(1133,3099161103420054618116),(1136,62871005569952444725706888),(1140,13577312605487772336145),(1141,1396146124611772457),(1145,7674566190327542120583),(1146,125350030385157),(1147,972895731307806868),(1151,1139528367697477686),(1185,633901772789642017670159401105),(1191,12618036870511105556559),(1192,309519164374105167747145441300),(1193,972865490711117840),(1194,4169464099250867585028),(1195,2892057),(1196,309514329740841444447195701270),(1197,12148121733),(1198,1107989974220185750),(1199,103366241099909),(1200,210015110283326),(1201,1540282755446382614),(1202,11437373169107428777991),(1203,3416421),(1204,34156213174253781957345348),(1205,68010194893606654997430422),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,132506520920279),(1209,3383639),(1210,3383607),(1211,2547993),(1212,25691961310803128658108438),(1213,3416445),(1214,37782916796576829731733536),(1215,37783433354953239219109968),(1217,37783433323428041827393568),(1218,14564368470),(1219,2023478),(1221,10330568524683647590420),(1222,15827743312241110491157),(1223,1265563178176782358),(1224,3468379716618840866835),(1225,1616852743728062486),(1226,4612109404625479065625),(1227,1540282755446104086),(1228,14295408774),(1229,14564368480),(1230,309517654545131344502293037076),(1231,12544348973408069525524),(1232,267425577478387965482737369108),(1233,4501501001627026997318),(1234,3383679),(1235,3137917),(1236,6936836651420926546700975831457798),(1237,37783433377478385121067088),(1238,28412966863738020437499911),(1239,227056533880894),(1240,228705801322558),(1242,140752992272553),(1243,12953575596),(1244,972895729965277320),(1245,1130538759152394406),(1246,14563876948),(1247,14563311640),(1248,14563876960),(1249,14563409944),(1250,4612194985664729186352),(1251,846784538363160590171068751897),(1252,14056927926662725967904),(1253,15571017941),(1254,1085491219885859022),(1255,4501501003276764282912),(1256,124807321936022),(1257,945814603091556729632995000364),(1258,1391681012522254396),(1259,1855536379099480096),(1260,7969682573058013659200),(1262,841829453254155232924540715084),(1263,3416405),(1264,29319919527918515348176916),(1265,7969714099905478410372),(1268,3514721),(1269,869287647083421781),(1271,250083535267882063511752671273),(1272,210015110414430),(1273,11363649242107861958661),(1274,3449173),(1275,8486186877130551762965),(1276,14094852763866106617878),(1277,1540284404713824326),(1278,29319845709414273399390228),(1279,210015110414398),(1280,34156213124710336557350944),(1281,1396198901975277621),(1282,122113314206227216806109216),(1283,1720442134173589559),(1284,1720443783441031223),(1285,1040449722765156487),(1286,3137857),(1287,4058707070319363227680),(1288,4612194981816908087334),(1289,69823731201487537983512728),(1290,1445689568937787430),(1291,135802303979668),(1292,1441187618040913952),(1293,106115355779241),(1294,1441187618577842208),(1295,103366039601204),(1296,10330613552982870114321),(1297,115465033783040500491018265),(1298,125906229543045),(1299,117108257234996),(1300,84122639433780),(1301,1724940787072729168),(1302,999917329071644804),(1304,15101255873),(1305,17181638742),(1306,17181638839),(1307,12617949331),(1308,10330415394599735599109),(1309,609136625549358428175966994583),(1311,123709488275637),(1312,77379554481081215765545120),(1313,4990064567963310287404147288637574),(1314,139102718173331),(1315,3209972179399069605907),(1316,16980279383),(1317,63477776509001441591300705135129624608),(1318,14906410425564845744160),(1319,121510666346702),(1320,14832804046),(1322,105015844151461),(1323,3416373),(1324,1153060609002676412),(1325,1860053722622074935),(1326,25692699239112873404039188),(1327,14906410399176231059488),(1328,14563876950),(1329,34155954870289456265691158),(1330,30528992889958886600376340),(1332,139100369076372),(1333,4612194978517433884692),(1334,309514329740872973494287368224),(1336,3514709),(1337,9297843613625530097688),(1338,11806479192864682352657),(1339,116011228913830),(1340,14020088513048997437500),(1341,3383655),(1342,4501501006575768625199),(1343,210013231210558),(1345,210013029646387),(1346,84122639843460),(1347,950360138837049492),(1348,8117526762517664243845),(1349,15384967400829514850324),(1350,132504104698016),(1351,11806425149669824995345),(1352,4612194985665198800944),(1354,139104999973045),(1355,9297978721614351212598),(1356,574474000815780173888225616008),(1357,1139545959950721177),(1358,2865988802518729323575261849421583508533747809),(1359,972883634532065416),(1360,968374537346662550),(1361,8301732974134400450693),(1362,29319919527907518755242016),(1363,4612122903329062166566),(1364,8892267487368991350926),(1365,309519165702432888233877053493),(1366,37783433282875301464145940),(1368,4612100385331260874784),(1369,959350843269759108),(1370,16980287584),(1371,10268876934),(1372,208915598639164),(1373,4612100396326712680473),(1374,1612349146651058246),(1375,3121463),(1376,12885418039),(1377,1031445275444158597),(1378,1396151622304153638),(1380,1391648022676783142),(1381,869298093920936096),(1382,4612100385331395133472),(1383,139102516682905),(1385,37783433323410446352719904),(1386,1720437186572705854),(1387,31132238179530654026563592),(1388,13208377720165357772847),(1389,41875671934268693385341596796362080424),(1390,2398324455052759318560),(1391,139102718009527),(1392,1400688211777126460),(1393,37783433282875301464260644),(1394,1540284404713799750),(1395,1153060609606721729),(1396,122060220833941),(1397,33854018585810625662386222),(1398,1013423728363749521),(1399,31133418915278655752429609),(1400,3449175),(1401,36876406926329292692013126),(1402,999903580948406414),(1403,3137847),(1404,4501428926438655279142),(1405,3320765255821304053764),(1407,104465886683271),(1409,1855536379099578400),(1411,1153027619761160337),(1412,139102650900633),(1413,14295687315),(1414,34155733495824480477544465),(1415,37783101318059662709833774),(1416,37783433377471237355864141),(1417,4612172442924828983328),(1418,37783433305411993446514748),(1420,1387141674270367780),(1421,3689754181594427990020),(1422,1603349094557589540),(1423,100617461989524),(1424,139103724642473),(1425,16980336855),(1426,23112737947774411899109361344386833404154432815272),(1427,8412530541509596594201),(1429,4501501006573151379494),(1430,1396149973036736550),(1431,7674768860557446594696),(1432,16980091054),(1433,1107986125795016852),(1434,117110941868084),(1435,12147925126),(1436,309518258860444672981253660708),(1439,103366375145524),(1440,1139543212245549244),(1441,1400681613432176678),(1442,1724931989905834064),(1443,3121495),(1444,13023815693936053395461),(1445,3514711),(1446,71637415128336662732808358),(1447,12685058222),(1448,16576725046),(1449,77380587534779238487335080),(1450,4169459609949992132625),(1452,208915598770268),(1453,1396151622304178214),(1454,1265547233580154912),(1455,13134568224770857803817),(1456,11806425167262682431505),(1457,29319919527907518889558048),(1458,8855464076159572877366),(1459,1860048775423967270),(1461,19647332235247982129446932),(1462,37783433354950489835978772),(1463,37783433305411993916112928),(1464,140753059373269),(1465,609136625549358428175966994566),(1466,37783433354935644885319712),(1467,37783433354935644281241632),(1468,28412966863738020437475350),(1469,1607818055877165076),(1470,7674638263316085088398),(1471,12953575613),(1472,15237402456538739040278),(1473,15571017881),(1474,14020088513050473668653),(1475,74357793388417197140197542),(1476,17181450416),(1477,959370086871089305),(1478,140751784042649),(1479,972865490711134341),(1480,3121493),(1481,4706086072895540145821421006397460),(1482,15200680126069894455316),(1483,217707194990636),(1484,2140029502323630850052),(1485,218254266122244),(1486,125358352932996),(1487,2535548817783977121013675195695128),(1488,17181630677),(1489,1387141674538803220),(1490,1153027620096827559),(1491,1531274456545517588),(1492,123709488275639),(1494,131956697178221),(1496,1950085029682266120),(1497,103366375415972),(1498,1039907416100938408636520579120),(1499,4612172457770383466516),(1500,14020606485282543321180),(1501,70126220951342823417462991),(1502,11806425149670160539665),(1503,103366375415941),(1504,108312969494662),(1505,217709342736460),(1506,15385147574503235821645),(1507,1720442135448969310),(1509,4169450602750603173905),(1510,37782437136186119910039598),(1512,4575211414528975315022),(1514,1080943082923106385),(1515,9445602263832203878449),(1516,792713258540826760),(1517,11363577184513824161817),(1518,3137895),(1519,99517749108884),(1520,15237519568273140015145),(1521,27808430166941764950343700),(1522,10330424401798990340103),(1523,869299194305052817),(1524,1860038327513047078),(1525,79172421296209),(1526,13826097307),(1527,2629913),(1529,945823066384058867567972327468),(1530,4612194981816908365865),(1531,14563328084),(1532,11437445226701668032534),(1533,14362091615),(1534,972894631594008597),(1535,106115624304816),(1536,29319919505397767626555414),(1537,106389641590200916993515552),(1538,70126220964851420994281604),(1539,126035128835757662777286697),(1540,140753998979285),(1541,963862685744357416),(1542,14020088513050473963580),(1543,9224480046622218576019),(1544,14020088513050473963612),(1545,56830784619348350871457587738250985476),(1546,16175128801),(1547,127008962560166),(1548,106115691372716),(1549,1607853794636169276),(1550,8523409190731657134287),(1551,9076811514592278274246),(1552,968374535333134468),(1553,15385147566807594008612),(1554,123622995624112820179902484),(1555,106389973568538350619058208),(1556,1026924081684324520),(1558,135256105353409),(1559,131957435981998),(1560,4095641104608263618604),(1561,11806353092076257017881),(1562,1139536064413335652),(1563,7969808689242353901701),(1564,12544348973407935283220),(1565,1612350795918647366),(1566,1153027619761291424),(1567,1657386792527913008),(1568,14094924823110016024646),(1569,4888615376302194322883018631553160),(1570,4501514517372033490985),(1571,14056914436754229215254),(1572,1153045214162190541),(1573,9445746396066469306528),(1574,135255434240216),(1575,15504023768),(1576,132506655064257),(1577,132506655138008),(1578,139100368961689),(1579,16980517095),(1580,1720437186975457367),(1581,16980287540),(1582,79169199546393),(1583,6937351691901245574964989965533191),(1584,127005875388591),(1585,1787976884513071108),(1586,103366241173637),(1587,1126004373065261234),(1588,103366240837765),(1589,1842001386330562566),(1590,1080990368634101844),(1591,1035945576267300947),(1592,6896712539471997906047565113270292),(1593,9076843046387410083975),(1594,10330559509787341668357),(1595,855771900198109279),(1596,12618036868861837647879),(1597,4612194984565083340848),(1598,124807187701924),(1599,124806717800596),(1600,1139534415213011092),(1601,7711302034893669367856),(1603,1031423832416747653),(1605,1107986125795221654),(1606,1612349146651205670),(1608,1040435979809628310),(1609,115465624466195064988426334),(1610,1080943079768596521),(1611,1540282755445891091),(1612,14295408692),(1613,3579060199205053530137),(1614,8855121781692070961176),(1615,8855391997672062066729),(1616,6494006103054195196039),(1617,131951059410985),(1618,77380144799408472895103136),(1619,104465887043719),(1620,10920981420936351916049),(1621,1616859344019447902),(1622,999917878962077875),(1623,9445818456959042117777),(1624,37783101282017120587538480),(1625,7969952822022145908869),(1626,972878135564640404),(1627,7969736621752241520786),(1628,37783101318059662709923844),(1630,104465887043734),(1631,17181769911),(1633,10920936384940078211079),(1634,309519165702428369790305640480),(1635,127008962543780),(1636,3136320334185749331972),(1637,255035295425001063863829135382),(1638,29319919527918515347783700),(1639,4612122914324513988633),(1640,115154353777909426801123369),(1641,9076766473646993752159),(1642,31131979875570177766735876),(1643,37782510923156366763040785),(1644,106115355779217),(1645,1787959290313760772),(1646,13208377720165559099433),(1647,8523395679932774531204),(1648,1837530776884428881),(1649,96718677764131257546350633),(1650,37783101291041914310328352),(1651,13134644792563942072388),(1652,119860458823823),(1653,37783101291024319976538153),(1654,117110136520878),(1655,6494033124651959435400),(1656,14631403599),(1657,11806425149670160670752),(1658,14429888659),(1659,1153045212618539182),(1660,118209647788164),(1661,11806208974137992618001),(1662,6896247072203837765527830072967172),(1663,68916667739741308687400985),(1665,2474733777227801225469692737691669),(1666,123622995615113317506555912),(1667,8855513612460160712849),(1668,1013431976446238865),(1669,123709354033348),(1670,4612122919274463871008),(1671,436899197338763296),(1672,108210667235642776568061984),(1673,118210453495986),(1674,1396163717401862163),(1675,1396149973036507155),(1676,118210453495989),(1677,1787975784867209222),(1678,1585320401255964704),(1679,104465886814355),(1680,108211847827261846859669536),(1681,108210888628097960200814670),(1682,96721112788409775122980889),(1683,279803767727882993844539785224),(1684,1026918033095172228),(1685,4575211414528975290444),(1686,10805051408),(1687,11437445232199360462895),(1688,990910679573217461),(1689,9076667379610442629286),(1690,8117540287063797440645),(1691,14967038156),(1692,9445746394417134698689),(1693,10330469437794794242065),(1694,12987070831176964505632),(1695,2810228772745434396491713920713461906237759585),(1696,37781330218940160975044630),(1697,480499473328555379621044476124264151719968),(1698,1711436585461653564),(1699,12987016787981436035104),(1700,114857251049340192068108348),(1701,34155733477832074415423532),(1702,126035128889805808591347748),(1703,9445602263833278414911),(1704,1612345298024800335),(1705,972895730905170070),(1706,1711436584052072507),(1707,1711436585461653596),(1708,14429642884),(1709,118209782145156),(1710,623994323909329235074583462020),(1711,1824004580007124998),(1712,74357793388417197140459718),(1713,118211795779732),(1714,1333156202162733064),(1715,139104731668649),(1716,3099395315889445421062),(1717,1000289707623526445796582400041),(1718,1878069770868924493),(1719,7261375016049396599701194888560684),(1720,10330559509787811454981),(1721,841829755485587614731245502468),(1722,92918531629193),(1723,968358042658816132),(1724,9445602263833949544608),(1725,1459212464192790532),(1726,1603340847884836932),(1727,13577312604388260651025),(1728,135255031480513),(1729,846776246755074181),(1730,70427898945374173921714324),(1731,4990047236500344315688310736748678),(1732,15385147558008749203492),(1733,210013029621815),(1734,12819292332),(1735,30528586917451534510006291),(1736,106115020128404),(1737,107606942186589563183054925),(1738,9482711952804049363140),(1739,14094897806459651350560),(1740,14020088513049668231213),(1741,1441220604597854240),(1742,123323420671532149682921504),(1743,12544240884268098854917),(1744,1333088032240345093),(1745,93695551441256352915464217),(1746,10920927381589449711621),(1748,767581162074636132973155598340),(1749,14508622630536774728974344),(1750,14094897793815267631136),(1751,105559626096665),(1752,10920981434130827100196),(1753,1108005919353659542),(1754,37783101291044111051563044),(1755,14020088513050138124341),(1756,33853944789827131569438764),(1757,1819489987478298665),(1758,1540284404713578515),(1759,37783027504065619404734508),(1760,74357129229051205103542439),(1761,2398355975300804935697),(1762,217709812637772),(1763,1076479072627450006),(1764,9076816015442857910427),(1765,123709890928846),(1767,4612235513113841639501),(1768,9298240000219915223193),(1769,33853944789819433645621292),(1770,886432171481282684980134993958),(1771,9335097462316812542088),(1772,7674638256168252850309),(1774,31133566403653505653219348),(1775,2535452245765937192140834678652932),(1776,4612122918174616682528),(1777,4612194984565821636688),(1778,6287707926868578682323789244678148),(1779,4612194984565821653040),(1780,1616826354777866278),(1781,222657614962764),(1782,139104731537624),(1783,7969745628951496278162),(1785,9445872513900143747292),(1786,132506520920280),(1787,1914091971422060592),(1788,34155954870289454655152153),(1789,29319919527919614859411478),(1790,74356907723996135383269511),(1791,986407079945846932),(1792,959354691829022868),(1794,7969808679346279424133),(1795,139104731463873),(1796,990910679572979859),(1798,139104731668696),(1799,7969961814377993674887),(1800,609136020532996765652402487430),(1801,1035946675980648595),(1802,96717644530288697423503385),(1803,118757524643975),(1804,34156213124709237045723168),(1805,972861642083852297),(1806,66796730625444760787353622),(1807,15237433991081509568534),(1808,972865490711117959),(1809,3689691126247949647876),(1810,7708117872316525064986577489928196),(1811,8412530547011919970436),(1812,135252212621465),(1813,15089675365617135403014),(1814,17181843687),(1815,1071984270166999137),(1816,37783101291024319842279472),(1817,67707742028225169425875086),(1818,609139043696172602356328554694),(1819,720660063086321797),(1820,129757876101316),(1821,127008961830981),(1822,6457112614906776092808),(1823,100615448576132),(1824,12282159236),(1825,9076770979996407218326),(1827,139104731668709),(1828,130857387728993),(1829,17181761765),(1830,139102651064513),(1831,309519166071345247860969291820),(1832,63477898181175538368174589953589231692),(1833,4501514520123564343376),(1834,869299194305134737),(1835,37782510923156366226169888),(1836,1035925232349929606),(1837,563009331411771440),(1838,127008022798489),(1839,37782141979267693317365785),(1840,1603340847884836900),(1841,4612122917624860639254),(1842,106390084249001693230407705),(1843,1126026915805282482),(1844,1387141674270367764),(1845,1396151622304153622),(1846,4612194980714980483113),(1848,990910679573217413),(1849,1040453574210543748),(1850,77380144799411771631394976),(1851,10330613566177009647636),(1852,77379554359432891622809701),(1853,37781330218942360132517910),(1854,8302034751048126169233),(1855,15436669071),(1856,8523368657784918950023),(1857,2029371555881054167044),(1858,10920981420936486133777),(1859,70126110063690805383864486),(1860,8376914974006278891119924023509068),(1861,4612122915424159850521),(1862,2924853),(1863,9076770979996205965462),(1864,122060220833942),(1865,36875853429412795251048468),(1866,886439425257565840973453123667),(1867,118209782268051),(1868,8117540287059971874949),(1869,1603372184301789285),(1870,1031446924644491461),(1871,237502900961340),(1872,19647332235249081641074710),(1873,11806353092075787198481),(1874,140752992379096),(1875,1950087779065298964),(1876,1040450275608510599),(1877,122060220833927),(1878,132506722246871),(1879,9335137996365948010660),(1880,9076770979996205637767),(1881,27203708975708465048772612),(1882,1724914394565255200),(1883,131957436039359),(1884,14093875475599671697463),(1885,12987016787982039588881),(1886,4058720593213074628633),(1887,9999646744),(1888,4990047236500344315688310736748681),(1889,76171182113334441629384896),(1890,12544348973408069525572),(1891,114860939934234693262360653),(1892,1396151622304178198),(1893,11437373174605322559513),(1894,1135039063399170237),(1895,1153047412916789417),(1896,13577312605486631624745),(1897,15680241429891399680048),(1898,972877036053012630),(1899,4058720597062372016160),(1900,120960709206169),(1901,8892253978219376681096),(1902,1139543212245655733),(1903,1139516821348982944),(1904,106115557081140),(1905,70126147123832480853303460),(1907,66498041373285356730941576),(1908,7932955736241568268438),(1909,126457663250599),(1910,8523368657784918974599),(1911,959367338091905177),(1913,12953264240),(1914,127557644509337),(1915,1837521980522930254),(1917,12953559092),(1918,96718677692073663508422681),(1919,1860055372963520599),(1920,84122639941766),(1921,51509674085803495879067913687473897476),(1922,1085493418707574937),(1923,131957436039345),(1924,5111761501162993580262940938141828),(1925,40878466961410820707946165641032302727),(1926,72544367733976960161341600),(1927,1837528577726980174),(1928,14094753691269427855407),(1929,1153056760108163285),(1930,8523427202928861323396),(1931,4612181467718551773204),(1933,117110270763172),(1934,4612181467719021535264),(1935,1842018980395655174),(1936,15385147560759206117436),(1937,11363577191111498047513),(1938,517280375533267470266346813816649917022214),(1939,762589200042650530362150666244),(1941,12987016787981905371153),(1944,1400655222401368112),(1950,116010624778388),(1952,549495783079452719),(1953,1400686561704026167),(1954,4706086072895540253909463344054357),(1955,1720497661390233703),(1956,14093875484396838723671),(1957,1044952223686361241),(1958,1720443784515035223),(1961,103366625956788304536084501),(1962,132506655039641),(1963,37782510945686460199043127),(1966,15571026103),(1971,8560298174179735691416),(1972,1153060609606721724),(1974,9445746396616225054880),(1979,1139529467410686105),(1981,7969754636150751002757),(1983,11363649242107862130708),(1985,83572547723273),(1988,12617996332616766644249),(1990,28412966877236173258014740),(1992,1396149423549374502),(2001,1396163716931960851),(2002,7969961813278951940243),(2003,84122774061188),(2006,9445818456959444689056),(2007,1657386790648406055),(2008,1139534415213011140),(2011,7464233777429770628539699872514124),(2012,36876406926330942429200416),(2013,2398346975800010866710),(2014,999917878961578119),(2015,7220817623877866079342033702862884),(2016,210014103625815),(2019,3505273228957730586668),(2023,123709689569425),(2025,1585320401457225760),(2026,1139543212446908631),(2027,125908578394281),(2028,139104395919575),(2034,1080983215097413656),(2037,191870819483724),(2038,210469454010749894714980565017),(2041,17531416839961858464342022),(2045,1720435537305329726),(2048,122113313990051685577596960),(2050,124833028351988749761298454),(2052,1044931881915957381),(2054,67103352950413652806238343),(2058,11437373172956055117849),(2064,11437445230550093045801),(2065,1720443784716410942),(2066,1860055373164896318),(2067,4612194981816908103728),(2072,30527590802285351592599560),(2073,15237433991081509568537),(2074,12618009843414642122777),(2077,13577366650333441073200),(2081,6896247072506069346548771553730581),(2086,1842007985816510510),(2087,37782732275078052023017520),(2088,31131795439656287464644612),(2089,4612122914324849532953),(2090,1711436585126027349),(2092,140752857784489),(2096,26296534923593984560726041),(2098,37782732329121247551463465),(2099,4612194981814492127285),(2102,37783101313563211451580452),(2103,13245325257006199382081),(2104,972894631594852505),(2105,972894630453649558),(2107,4612194981816908169281),(2108,7969714099905612619911),(2109,11363649245956354228265),(2111,8154023892662698508336),(2112,37783101291024319976538160),(2114,569519521424225365397653946518),(2115,17531453733450004876681220),(2117,1387177408666705956),(2118,1720442134777831503),(2120,119996218021148796307800068),(2121,210014103412795),(2127,1842020078028251140),(2128,1711436585125765173),(2129,7707625167041774001019491640000556),(2130,279803768650400363507559546924),(2131,279807998710060282807547256836),(2132,1720443784716410974),(2133,11806479219254303899693),(2138,30829748429675369062522886),(2139,222105711403052),(2143,1612356293946564646),(2148,10330568516986596392967),(2152,1012738319093439253095324467204),(2154,14094852772111974023247),(2155,123710025187532),(2158,9445746396616225063057),(2161,1837520880608591948),(2162,14020088513049668362285),(2167,115461750888668854173417566),(2171,1720442135247331383),(2179,11363649248705133256724),(2183,1711436585125814331),(2187,1040437629076996246),(2189,1657386792527716423),(2190,11363487112520941248532),(2192,127005875339414),(2195,1153027620096802976),(2197,7305658333200229924999),(2201,1783494178157273166),(2203,1711436585126035507),(2206,11806208975238309740589),(2211,106113677393944),(2212,104465886920839),(2213,13577312604387119996969),(2219,1153045212618539196),(2221,6715299436706505596949),(2225,1819489987679658030),(2226,100615448477828),(2234,13577312601638340788271),(2238,869294794445946934),(2239,104465886945415),(2242,1842018978516606982),(2243,1720442135448633391),(2244,100617059377302),(2245,15385048483766427336781),(2247,83568588398613),(2252,1657439573716639854),(2254,761192459464155268),(2257,15033163863),(2264,247614305129878419112022188052),(2265,1878091761571389541),(2266,17181761705),(2270,3579060210200840953878),(2271,3579060210200840953881),(2272,93997672215712058747043860),(2276,132506722246872),(2277,132506252411049),(2279,972865490711117956),(2285,7969714099905478312068),(2286,99517480599705),(2289,3023169),(2291,1035927981732978822),(2293,37782363340203724858834988),(2296,135255299915945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ec40e802709d1 0x5ec11d432d8236 0x102410e8b8f065a 0x5ee47d84fb0236) (w 0x1ab468983ab07d9 0x128c17d423b824e 0x5ec463421d843a 0xbee1b988b282f7)) (q (w 0x1ae448d80cd161a 0x37042af857d1ac2 0x23b43538333004e 0x1ab468c8d130756) (w 0x9c40bd892509ea 0x8ee47d823b11f6 0x126c7388e8f0aa9 0x1ab4360821d1236))) (q (q (w 0xcb606a88ec843b 0x36cc10e84cd0796 0xf1c5ed421d8d5a 0xe428d8a570c26) (w 0x65447681cb019a 0x248401cc90b01aa 0x23ec2ea821d0952 0x240bd84cd124a)) (q (w 0xe206ac23b04e2 0x5ec26689250baa 0x13d411d82710012 0x246c004892101aa) (w 0x23ec09380d509ea 0x35600489208073 0x1f400680b5222d 0x6dc0b9816d1512)))) (q (q (q (w 0x35ec37485c2816b 0x1484608897f112a 0x30c5cd8035016a 0x1fa430880c10192) (w 0x22841d18960816b 0x79412787d30a36 0xd8c2b386110d8e 0x246a0b6c84106d6)) (q (w 0x2e5c0b680cd016a 0x22cc2b386c703ca 0x224c1ae836b06c6 0x5bc49386111082) (w 0x3540e5890b123a 0x249447d812b06ae 0x2d600482ff0072 0x3a645f58ca320fd))) (q (q (w 0x6cc086814b00d6 0x2a6c493861120e6 0x246c4de80e70d5a 0xfc4aa406b918e) (w 0x159c4fd8f4d12c6 0x228406380cf007f 0x14ac6a6899d103e 0x123c00289270c22)) (q (w 0x1ae0e5891d00d6 0xd34002803b1235 0x248448e806b1216 0xd7c1cb89ee80d7) (w 0x6c413440d585d2 0x4522086c0e70a02 0x225c6a2416d8756 0x2405a806a82e7))))) (q (q (q (q (w 0xe449288fb014a 0x20443318efe8073 0x159c24785a3019a 0xe446e406b8d8e) (w 0xa6c4764039814a 0x247a01cc8fb0072 0x247a01cc03904de 0x309a052c039182a)) (q (w 0x3c5c48740b59a86 0xa4a0bdd053019a 0x137449341e58cc2 0x20e44508a4a843b) (w 0x3241fc87308477 0x422c187879f0eba 0x260c292823b14ae 0x363c5b78ad31cae))) (q (q (w 0x159c3638367032a 0x2d2127c8ed0396 0x422c83d886d0d26 0x2b4c4c1823b14ae) (w 0x395c0e5824f1672 0xd9c0ca8b6f0a4a 0x2d62b388ed0d8e 0x39c211dce2d0071)) (q (w 0x3184676424f94a2 0x4024006426985e6 0x17fc717834b0cf2 0x3a5c11d80a50072) (w 0x1edc11d426f91f6 0x17fc35a42718072 0xa6e48e88fb0072 0x9ba1a5d0530659)))) (q (q (q (w 0x23ec10a82f10d4e 0x231c1a588dc842b 0x2414d891d042a 0x246a10ac271014a) (w 0xe42ff891d1396 0x1c3c4934215842a 0x8ee01c823b04df 0x1f646924215842a)) (q (w 0x29401c8601005a 0x8ec10a827111f6 0x11144508bf2805b 0x2c5446e8259180e) (w 0xb54890852b1042 0x231c7aa81131236 0x159c47d86610baa 0x1b1c01c8215099a))) (q (q (w 0x9c4004892106ce 0x237214dc0a50476 0x248414d802d016a 0x198400485d505fe) (w 0x8541388039014a 0x9a428240098476 0x23ec36080a50b02 0x38a401c85ff0d5a)) (q (w 0x23b447d8215099a 0x2582004c6ad0012 0x26d2016cefd141a 0x317c4d440398e3e) (w 0x149c4ba89730ed2 0x2aec3d987bb0a5e 0x123c08080cd12de 0x296002892706ce)))))) (q (q (q (q (q (w 0x30b205ac2b92075 0x249a10ac6ad0bfe 0xc8a11dc005133e 0x30bc32e8b73082a) (w 0x154c86e42698b5e 0xa6e2b085c684e3 0xb5610882c50481 0x72c7bf8e8d0b85)) (q (w 0xc8e2dd8ea085e3 0xd2e24d84f50985 0x23b41a6c0f31b21 0x1e841cc820086af) (w 0xe54100c1951b3a 0x1f84381868113d2 0xe5473d43c7832a 0x16bc0f18f148797))) (q (q (w 0xaf438643ed8c06 0x12bc00c803e87f3 0x25cc4d289f50efa 0x41200cc88f112a) (w 0x1dda01fc3bf04fa 0x3c40064105949e 0x231a204c37b148a 0x246c30186ad0dde)) (q (w 0x116e09e90a2886f 0x29ac247852b0031 0x1548da40198ace 0x254221bc91d086e) (w 0xd943d7445f8736 0x46f4821899e8947 0x3d5c450836713be 0x12ee295848f1d72)))) (q (q (q (w 0x223c3e489731825 0x85c3fe44bd9136 0x231a25fc407024a 0x2bdc76444c19706) (w 0x13b42af80f70e16 0x1ff226ec39b09ce 0x3b245ad80f703ea 0x3c1c2f58e8689cf)) (q (w 0x3974463450f985e 0x143c6b04437886e 0x150635686be8a27 0x15564e1891f0e3e) (w 0x25ec3288e3b0dcd 0x2a4432483ce8abb 0x25ec1e7c2b90736 0xc9c741832a8aff))) (q (q (w 0x155456080088b27 0x89e17382268b2f 0x92c15189ef0c3d 0x11443d68aeb10c6) (w 0x282438385090856 0x226c4548ab90dc6 0x1ab46f64599844e 0x1b1c2cc45a38a06)) (q (w 0x17542ccc36705ce 0x247c2d189270012 0x239a2dbc8c70b2e 0x247c28185b718a6) (w 0x337a2dbc437118e 0xd7479845c79aee 0xb9464a8c69064e 0x3a461b8e050296))))) (q (q (q (q (w 0x3dc0858111001a 0x314c47381b51daa 0x140c00485b711da 0x10dc4638597123e) (w 0x247c17f84fe8b6f 0x280c0a245cb918e 0x2dd444d818f0f92 0x3043638611181a)) (q (w 0x3c922f1c36712a2 0x43dc5ad864703f6 0x29c4ba8a571412 0x1f643ed889b1152) (w 0xae467182271f76 0xd9c4a885e311ca 0x313c2e588ed05ce 0x1b1c00485b70a06))) (q (q (w 0x165c48f85a3124e 0x15544858437118e 0x36c776800c814f 0x155624d81811ce2) (w 0x165e184836b1bbd 0x168e2e3810f19bd 0x148429585551261 0x1d0c44d86e51a8a)) (q (w 0xdfc47682e70616 0xf4c0a2835d0182 0x314400481a7022a 0x155636380a709f6) (w 0x1d0c1738f7f11b9 0x17da2dbc9611152 0x342038ea9008e 0x157c2db88ed1f4a)))) (q (q (q (w 0x2e3c0a285a30182 0x16de0d381151372 0x10dc35683931d6e 0x171e00484fb18a2) (w 0x1494296897b08b5 0x31ec51488710c8e 0x18443638673138a 0x246c70b8ab28b97)) (q (w 0x60a2e5c5cb17d6 0x336404c800d02b2 0x14ac63d8beb1c2e 0x2e3c15086110b96) (w 0x157c14981a7028a 0x16dc5c783a10b46 0x3c1c0d381151372 0x10dc35685c70aaa))) (q (q (w 0x29c00484fb18a2 0x56608a8d528133 0x13ec04c85558806 0x26627d8c4f1242) (w 0xdfc7d28c6913c5 0x16de0d98a9f01ca 0x249a2e3cb09124d 0x249a04ccb090132)) (q (w 0x242c35689bf1c0e 0x381c0028a608b97 0x242c35685cb124e 0xc743568d3e8b97) (w 0x2642c084370012 0x29c14986610db6 0x14ac00c8d568bc7 0x178c2f5c9210033))))))) (q (q (q (q (q (q (w 0x14044de829314c2 0x172c48580a70012 0x29c00c80088bc7 0x17b662789210526) (w 0x21c40738d7f12a5 0x17de46e884102f2 0x28a42b780ed0295 0x29c0d385f711da)) (q (w 0x10dc5d689210526 0x17b448d8c4f18a2 0x172c2f18099123a 0x1aa46c240999216) (w 0x15be1bf80f3062a 0x172e201857d0a2d 0x9a22f1c71316a5 0x2418e86ad0cb6))) (q (q (w 0x94478445ed8bf6 0x26604c88c68bef 0x19224ec49d1bfd 0x290c7244065834a) (w 0x9b6136884c8bf3 0x1ab42d785fb0bf1 0x29c21b8009063a 0x17e646380651242)) (q (w 0x392a300c39b0b31 0xa4413582e30cf2 0x290c63980870146 0x1ab42d785fb1c92) (w 0x29c21b8009063a 0x24840d28099076a 0x3572135c8c70bf2 0x392c37783f11b2a)))) (q (q (q (w 0x17ec2d786db0d5a 0xc52148c0a71c92 0xd541a78187027e 0x95c17a8dc91cce) (w 0x129c39183850cae 0x7b43608e4b0dde 0xed42c084370d5a 0x39242fd85af0132)) (q (w 0x129209fc417014e 0x79c17e8535094e 0xc7409f82530c66 0x2c2fd85af0012) (w 0x2e20b84150222 0x2c09fc727198d 0xc743568a430522 0x231c36d84370012))) (q (q (w 0x29c72485fb0b5e 0x17ec72481510017 0x2418e86ad0b5e 0x22ea0a8c0a7086e) (w 0x9ac0a888e519ae 0x26405384370012 0x89c4b2844e82a3 0x2a129c2e70f92)) (q (w 0x19dc71c85cf0062 0x29c72485fb0b5e 0x17ec72484570862 0x16040a889210b5e) (w 0x70c58c400b814e 0x2e005891c82a3 0x264135c39b0011 0x1ab45218e2e8523))))) (q (q (q (q (w 0x29c21b8009063a 0xd740cb8cc485c7 0x31a47028931116a 0x42c354800d1966) (w 0x52c0a28e21105e 0xbf62d988ed033a 0xbf41a7ce6d1249 0x231c04c80a7086e)) (q (w 0x38148ed42fd8016 0x22ca1aac1a51c2e 0xd5449286111796 0xbf4295834f11da) (w 0x2c4638099014e 0x247400c80a685fb 0x231c4de800b0012 0x10dc46e82fd124a))) (q (q (w 0x23747368ebe85fb 0xd5607288ec869f 0x10dc17e834f1249 0x36da17ec00b0132) (w 0x198417e434f963a 0x10c6295891a870b 0x3d54363856702ae 0xa4448e88c7014e)) (q (w 0x1f8c01f444f85fa 0x3ae455385991152 0x29c00485d506ce 0xe1448e800b0132) (w 0x1a9c171403f8522 0x22d40a085df105e 0x12ec47684371452 0x3d542b3887701ee)))) (q (q (q (w 0x242ff8291007e 0x2c2d9891d118e 0x29c2278197031e 0x231a005c2fd0132) (w 0xed405385811ba2 0xfe00586db0132 0x1302148c5811ba1 0x2e005803f0bfe)) (q (w 0x247201fc03b1259 0x283c2b38a611ce6 0x2dcc2268007031e 0x24842d785fb1476) (w 0xed418e86ad0572 0x264004839b086e 0x118431f88c7014e 0x13ec0ac42e388ba))) (q (q (w 0x22b45078c0b02b3 0xed4226818f034a 0x231c05380990736 0xc742d78a3b0c7e) (w 0x17ec22e86ad0012 0xb8e171843711ca 0xbf615087b51929 0x283c2b381591275)) (q (w 0x11c17e844d031e 0x17ec60b8a3b16e6 0xb8c47389470b5e 0x1954232845d08ae) (w 0xed418e86ad0c7e 0x264004839b086e 0x30d20acc8c7014e 0xfa171c4fb0a02)))))) (q (q (q (q (q (w 0x155449b403f800a 0x39244a482e3007e 0x29c005843702b2 0x17ec2604159918e) (w 0x22d21c2c92105c7 0x10b43f180651d46 0x18bc7fd8e391152 0x2c493892908b2)) (q (w 0x18fc46380990736 0x17ec6c380a71c92 0xc740ac84370b5e 0x1bbc21c86ad0012) (w 0x231c35683850836 0x19649085fb02b2 0x249a0acc6ad0d81 0x194005842d8a7e))) (q (q (w 0x10e627d8c4e80cb 0x19649082e300c9 0x25241c2803f126d 0x313401fc00b086e) (w 0x2fec50742e38d5a 0xe140c7808e870b 0x3584242804d05fa 0x11641f88e390c4a)) (q (w 0x1c1718501124e 0xc743568d871d82 0xe6c00584370b02 0x106446380990012) (w 0x17ec2d78065082e 0x29c01f8e490c7e 0xfe01f88c70872 0x1d2026c00b124d)))) (q (q (q (w 0x6c401186a91d02 0x31540a28147062a 0x21444924065871a 0x33c6f24075809a) (w 0x295c4ba8f7f018e 0xd941af878d0f16 0xae40e59031046e 0xb9c03a88dd1236)) (q (w 0x1940a188ed00ae 0x10dc04c8115033a 0x3ddc026803f0012 0x1a247df4065809a) (w 0x213c53f8ad5140e 0x157c3d987b9134a 0x72c06a83471efe 0x38c47685a305ce))) (q (q (w 0x304004839b01ca 0xae401f80a700ca 0x10dc46e80750132 0x2474524804c80cb) (w 0xec48e407580ca 0x10dc026806500ea 0x298401fc03f0b66 0xfc28089271492)) (q (w 0x802005c8c70016 0x429c2c9403f9086 0xe6c24c404d8f92 0xb7c25c4065832a) (w 0x3d43c48f3c80eb 0x382400680999a6a 0xb6c3548e26814f 0x29c003881301e6))))) (q (q (q (q (w 0x191449340a78bf6 0x29c36040d59216 0x101c24540a78d5a 0x29e05388ec81c7) (w 0x1b02072ccff1269 0x1b020a1c6ad0ade 0xb8e35682018bfe 0x242c032c10100c9)) (q (w 0x2c00480e5123e 0xb8c761841b0b96 0x50c2ac85450aae 0x204c05385210a9a) (w 0x133459340a791da 0x50e409800b123e 0x13344768b27123d 0xb8e00588130bf6))) (q (q (w 0xf2c1b485f1007d 0x6540028927198a 0x242c49089251236 0x39446e891f0202) (w 0x204c005800905c6 0xfe2fd80a711da 0xb8e63a87911b49 0x443a17ec57f0f19)) (q (w 0xd1e74187e7097a 0x35b44b990551351 0x4dc3b1876112f6 0x8d40fd8347018a) (w 0x404171848f038e 0xda43e18592838f 0xb8c1cd8cb1176a 0x246c15c8005124e)))) (q (q (q (w 0x4044858921124a 0x17ec004800b014e 0xe1666d8592868f 0x2a441b4804d1135) (w 0xe6c65883cf1cb6 0x1e546d2404d8572 0x2eb41e7804d1136 0x246c490800b0012)) (q (w 0x153a026c9250572 0x1a8460e841b0346 0x9cc388838d152a 0x13648e804d124e) (w 0x10ba10cc1b90431 0x17ec02642738372 0x23b405383471216 0xfe40988dd007e))) (q (q (w 0x10fc36c825500a5 0x357417b84171cce 0xc7456d85af001a 0x121a026c6ad0012) (w 0x5ae5f6816b00f6 0x3b5a01fc03f02b1 0x5666e28bc30c8e 0x35c45f28d4715f5)) (q (w 0x1d944f485691a2e 0x1f743f08a0f12ea 0x343c619863f0fb2 0xe6c0ca82b91c92) (w 0x2374492891b123e 0xd1e004800b1216 0xf3e2018a3b1b8d 0x1afc38f8c4f0285)))))))) (q (q (q (q (q (q (q (w 0x395445941438d5a 0x22fa1f8c9311076 0x30a41c983f10bd6 0x247c2b3837f10ee) (w 0x249c072810111ba 0x313c35f871f0286 0x24356803f0702 0x29c47688130016)) (q (w 0x29e2288350807f 0xfe3568201007d 0x2c0958c150a09 0x16bc09f40e5807e) (w 0x3c3410d413f8bf6 0x166c2ca83ed15b6 0x14140728e4b0e22 0x4ac004831d0d5a))) (q (q (w 0x17ec01f88ed0016 0x2be2072c03f03d2 0x304534414399a6 0x2f946b88b988403) (w 0x1dac6cd8a191a2e 0x86e1cd87e30f92 0x3440c81df10d1 0xd4667a8a0b166e)) (q (w 0x135a1c0c1e9007d 0xf2c2f8882710f6 0x4048c281330ff2 0x4ce02c82b9091e) (w 0x207c177814f0e5d 0x1e8c4d48b9b0ee2 0x40429785272266 0x8a43a2414f891e)))) (q (q (q (w 0xbbe4ce8b95176e 0x452c224910f029d 0x208c4bd8875016a 0x14bc29389a9103e) (w 0x71c02c813305de 0x184415c82fd05c6 0x304205ac48f0202 0x4ce29783e11066)) (q (w 0x2c0a7c12b0a09 0x1d720e3c381007e 0x15ac887918721ca 0x22a4363839b0ada) (w 0x1f043e4897b1ada 0x2eb405a88dd02ce 0x240058995124a 0x24744858c150baa))) (q (q (w 0x3940e38921085a 0x23b205ac91b0702 0x266c05a40e5969e 0x2b2c02940b5807e) (w 0x23c2f740538bde 0x85c00641c78be6 0x1e045c380f501c2 0x38616a837118fa)) (q (w 0x4fc2e78ecd0635 0x101c02681eb0e6a 0x56a026cadb09b6 0x247c38f91b5076a) (w 0x246c004800b016a 0x247448f803f09fa 0x2d605a891f1462 0xc74356804d0a09))))) (q (q (q (q (w 0xfc005812b0012 0x16bc10a80b50b02 0x23b472587130bf6 0xf4c6338a1a809b) (w 0x2a620adc1a1136e 0x95416286a718e6 0x28dc3c08315001a 0x3840ef837f01e6)) (q (w 0x38635682150c06 0x1a9c17a884b00a5 0xd341e9831504ce 0x2418e86ad06fe) (w 0x3410b80e280a7 0x157c4d740e38c06 0x11409d87fd0ec2 0x85c203824700ae))) (q (q (w 0x249c322891c842b 0xfc005800909ea 0x1ab46b3891b016a 0x354369803a84cf) (w 0x2448d84f5123a 0x2494133800b016a 0xee01f82931216 0x2d44768b270015)) (q (w 0x99e62b892481ab 0x1c1c1b4821b1151 0xb8e1cd86c71562 0xec00591bf0011) (w 0x18fc17142ef816a 0x14ac06a88dd1c92 0x249c00581950012 0xbbc05a803b04ce)))) (q (q (q (w 0x28dc25f800c85c7 0x55c1ae855f12be 0xb8c1cd86c71562 0x65449285ff0a0a) (w 0x23b4005812b0012 0x99c493852b0b02 0x2d401d803f0952 0x58201dc2931216)) (q (w 0x1ae446e890b1076 0xec05a803f11da 0x3cc02942678016 0x4ac282890b0342) (w 0x160401f88ed0016 0x3a2c1c98267016a 0x133405a85670c8a 0x14e004800b0202))) (q (q (w 0x2c09580e10a09 0x23b405a8581007e 0x180c35e872301c3 0x160435684cd00a6) (w 0x2d401d86db0cc2 0x1a9c28c815a80a7 0x257c00688290d3e 0x1c8c1bf8a3701c2)) (q (w 0x23b435e80b50b02 0x198436d86030d5a 0x35c466440e18076 0x1f743b289dd17ca) (w 0x6543d685bb1866 0x185c769883c85c7 0x30ca177cd4708da 0xb8c2dd881b0fc6)))))) (q (q (q (q (q (w 0xae433382ef0f5a 0x2374026890b032a 0x2400589850076 0x354724863f0b66) (w 0xfc02980b501c2 0x35c48c2909085c7 0x359409f42ef97ca 0x7ec5b9845d0836)) (q (w 0xc74356803500b2 0x39242fd85af0012 0x14c07088dd01aa 0x2c3c682e30a0e) (w 0x101c67c413f816a 0x32c43c41fb8a0a 0xc5661c82fd818a 0x1e7c1b683991c29))) (q (q (w 0xa9c118434d8f9e 0x3e473b87cd03ee 0x220fbc34d0e62 0x72118c63f0f56) (w 0x1d4403c81f700ba 0x70c2078f2b069a 0xf7c118834d1abe 0x183c30c8e390b9e)) (q (w 0x29c444c90550dca 0x228409f8315102e 0x1f6c3b1878d1072 0x16cc004800b0076) (w 0x35472485fb0b5e 0x14c07088dd016a 0xb8c3648491081e 0x109471d9054803b)))) (q (q (q (w 0xb8c00e89df12f6 0x14c07080d5016a 0xd40fd8b72803b 0x1e62c0812b063a) (w 0xd341b683991429 0x4fe3e787e70f3e 0x95c14b81fb182d 0x1e46af813f067e)) (q (w 0x12dc34984930196 0xf7c01881e7095e 0x183c30c8e390b9e 0x1604476812b0d5a) (w 0x16bc004800b130a 0x277c46e8e490bf6 0x14c07080d50aba 0x2d6401f80b50076))) (q (q (w 0x15a42c5407992f6 0x7423580791072 0x2fdc29580b50076 0x7605a803f00a6) (w 0x14e30185fb01a9 0x160406a804d068d 0x1401d8661016a 0x13600e84a9124e)) (q (w 0xe6c05d83511165 0x240268b211216 0x14c01d80b511da 0x14e00e8927000a) (w 0x14e029801d0859 0x242c59082671061 0x404493856700ca 0x2c004805317ee))))) (q (q (q (q (w 0x14e00e80b5007e 0x2c843898e4b0bc5 0x196029852111da 0x300a03ccebd1215) (w 0x1bc40ca8c9b106e 0x4042b380791216 0x1e40268bf680f3 0xec01f800b0012)) (q (w 0x3012026c065016a 0x966eb85fd004a 0x18e405dc4151e0d 0x1bf410081d9042a) (w 0x38c34f86a718fa 0x227405e895f1052 0x242c0ca839b071a 0x2c09580090a0a))) (q (q (w 0xec29086610b02 0x9402980b500ca 0xfc0268603130a 0x18fc071402591da) (w 0x941c6889d12be 0x2c09589850a0a 0x13405a8581007e 0x24032807911da)) (q (w 0x249c01d80b50016 0x21ac717401d803a 0x106c50986550afa 0x3dc1ae8b2314b2) (w 0x654135897916d6 0x17fc149870f1216 0x261417386ad0cc2 0xbfc0b78bf7019a)))) (q (q (q (w 0x2400e800b0256 0x4ea012c4f7123e 0x295c3b482bd045a 0x7d43e087c715ba) (w 0x83417387fd09ce 0x3f407c80f7019a 0x1cc201dc39b12f2 0x248415c8d6b039a)) (q (w 0x7430185fb11ba 0xfe5fb800b0012 0x23741a383831241 0x3e449280cd130a) (w 0x242c0ca839b12f2 0x2c5fb801d123e 0x19bc6b9404d8012 0x192456a870b13e6))) (q (q (w 0x269452b89df10ea 0x1f643ed87df216a 0x2d341508a1d15ba 0x38bc34f86fd0c1e) (w 0xbfc2ea89210a1e 0xd7c1ae80cd041a 0x3f449282e71fda 0x740ca839b12f2)) (q (w 0x894013800b0012 0xa7457a86fe80a7 0x39245c38f071d6e 0x156c02680530b5e) (w 0x284c203841b083a 0x2c8c01f803b004e 0x25e407b80f901fa 0x242c0ca839b1fda))))))) (q (q (q (q (q (q (w 0x2fdc4c282e70d5a 0x4ac00e82ff02de 0x9449280090016 0x2c92013c4f7123e) (w 0x9a42f6825104aa 0x1ab42d785fb1c92 0x7417f8009063a 0x36a453f8eb28077)) (q (w 0xe1c16b83d90726 0xfe0d58443011a 0x156c1a089b71285 0x6ac59183870836) (w 0xb5c6a78d1680a7 0x14c01fc08d007e 0x23d41f081ab070e 0x29c465483431166))) (q (q (w 0x1eec4ba89a50f1e 0x3dfc0e587b30f72 0x1c4c46e803b1242 0x261417380271642) (w 0xbfc0b78bf7019a 0x2400e800b0256 0x13dc48f8025124a 0x1c4c2be8052804f)) (q (w 0x72c1a183e1009a 0x5bc5fb80cd11ba 0x74005812b05fe 0xee013802509ee) (w 0x2dac23587ad0109 0xe6c68e8d470b1e 0xec590890b032a 0x241738ebb1166)))) (q (q (q (w 0xbfc0b78bf7019a 0x249400e800b0256 0x157c27b891f004a 0x9f485a403b804e) (w 0x1365f48a1d01fa 0x2c8448581951cee 0x3dfc6c5826111ba 0x1d0c4d2896f17b6)) (q (w 0x210c41b80658fc6 0x2417385d50076 0xbfc0b78bf7019a 0x247c00e800b0256) (w 0xee013855f09ee 0x242c0ca804d0de1 0x362c13088dd1642 0x1f844b78bdb1efe))) (q (q (w 0x1d843b48a57134a 0x2417385d50ec6 0x13600e800b019a 0xec40d80651021) (w 0x2417385d5009a 0xbfc0b78bf7019a 0x247c00e800b0256 0xee013855f09ee)) (q (w 0x16bc2fd8e351c91 0x9c26f803b1242 0x1ab427b891f004a 0x7417f86db043a) (w 0x2972012c00b0256 0x20b47bf40278642 0x136754800c8077 0x2474012849b1ce2))))) (q (q (q (q (w 0x4ac00e82ff02de 0x15640128a450016 0x1e6012854080cb 0x246a05ac35f16d5) (w 0x94627406580ca 0xbfc0b7891c817b 0x356005812b003a 0x336c2208ce102b1)) (q (w 0x3e468788f507c2 0x1a2c52d40e181fa 0x39cc52e87b30abe 0xb9c00781d313e6) (w 0x56429489fc81c7 0x38c66d844119c2 0x343c066892101c2 0xe6c4bc80fd01f2))) (q (q (w 0x740048925032a 0x2c032802510a2 0xfa070c0d5017a 0x34b402983870afa) (w 0x26943c78ca91166 0x1ee447a83e112ea 0x72c7bf80270f66 0x2484409871311ba)) (q (w 0x33401282e71216 0x19407080d5017a 0x2494004800b003a 0x1e2012c02510a2) (w 0x3b22012c025101e 0x3a82013c6c71e86 0x17401d403f8736 0x165c194403b8192)))) (q (q (q (w 0x14e17387c90e86 0x1cda032c2931215 0x1e624d8c1d1b96 0x126c27a85cb049d) (w 0x3560128926817b 0x242a070c6d11a79 0x35400e800b20a6 0xb6c06f804c81c7)) (q (w 0x13d405e804d8936 0x34058810481bf 0x13d462780de8163 0x2c2082c0e3121a) (w 0x226c1a740b19776 0xc243dc8743109e 0x1484558413f86ce 0x9ac5b580c10302))) (q (q (w 0x4140ca83671236 0x2c00482e701c6 0x1c72071c01d01aa 0x3a9433a83cf0bee) (w 0x1ab42d785fb1c92 0x7417f8009063a 0x13d44098c51004a 0x41427a804c820b)) (q (w 0x72c119404d817a 0x246c46e80cd0a56 0x35400e81058c22 0x2484149800b009a) (w 0x74082829282b3 0x562082c9210016 0x6840c441599026 0x1c1c0b7c39310c2)))))) (q (q (q (q (q (w 0x62636387c91152 0x3dc1c988610319 0x7d40c48329165a 0x1184232865b0be6) (w 0xbfc09585131426 0x63631f858105ce 0x62407b816f064d 0x1184232865b0ffa)) (q (w 0xb520b7c63f05ce 0x3c1c12881898d06 0x17942f3816f0e3a 0x2c00486ad031a) (w 0x13406a801d05fe 0x6220b7c60302b2 0x6261288211058a 0x2f6c3a1889b1771))) (q (q (w 0x9040e1891b0a56 0x4ac0f9807305ba 0x1ce36382e705fe 0xf241e880930315) (w 0x101c039900905ba 0x62424584e109be 0x10ec13b407385fe 0x92413c80210c6e)) (q (w 0x50a010c1db0106 0xf4c0068393023e 0x6840ad82d10042 0x7d42f4821700ee) (w 0x62436382e700e6 0x1a94353869f05fe 0x7c03b82788043 0xd6a00fc1db0492)))) (q (q (q (w 0x26dc03b83d302ea 0x47c006801f0472 0x85c352857d09e2 0xd6c0be8466803f) (w 0xf2450d83cd0912 0x15f400f84f105ba 0x105450986370916 0x5bc71786a50042)) (q (w 0x5642c0812b0d5a 0x7417f86030312 0x13400580d50012 0x7e0f291b5004a) (w 0x8614289571e55 0x13406a801f0209 0xbfc34385ce803f 0x1ce2fd85af003a))) (q (q (w 0x1b840e18ea71135 0x1cc363860f1726 0x17ec2d7800905ce 0x7400580cd1c92) (w 0x2ec1e940738a56 0x7740d08d5d136e 0x1cc3638b9303c6 0x39242fd85af004a)) (q (w 0x33439f835d0cc2 0x14ac00e82930016 0x38c026801f1236 0x1544139401f81aa) (w 0x1e3465488b30382 0x2eb449081cb0a36 0xe43308ea511ba 0x247c14984f70e3e))))) (q (q (q (q (w 0x94493800b003a 0x136005801d019a 0x1ce27b871f1d49 0x2f44098f0b0161) (w 0x1cc49584f50936 0xc7435685af0bf6 0x24aa039c04d0012 0x20e039804d01be)) (q (w 0x342c05e8b9d0b4d 0x24e27b849b0a9a 0x169c45a846902ed 0x2c20d85510432) (w 0x237c38f81bb1896 0x2c649884f70072 0x169464f85211905 0x2c42ba81c11eda))) (q (q (w 0x1c7c62989310c22 0xe446f81cb0376 0x24c496801d09ee 0x1cc041871f0376) (w 0x1360128927009a 0x2492039c4f718a5 0xe6c1b380cd12a2 0x226c09683b28107)) (q (w 0x18444a88d4916ea 0xe6c041892d1262 0x1b1c039890b06ce 0x94493800b0012) (w 0x117a026c04d003a 0x15dc03c407386ce 0xd4c48f84f7009a 0xfa00fc91d003e)))) (q (q (q (w 0x13f401c890b06ce 0x7c080801d05ce 0x59a01cc0090016 0x246c066898b12ee) (w 0x2c004801d0072 0x2cc4594039803e 0x246c75d91b50342 0x198401282ff09ca)) (q (w 0x20dc322890b0ace 0x2400e801f05be 0xfe005891f0c06 0xe448f80750a42) (w 0x7c00580090c06 0x14b4183404d8b66 0x1f1c5af8c230ed2 0x14c19488530f82))) (q (q (w 0xb9c01d8d8f0fce 0x4052029c1cb0202 0x1f04438867317ae 0x1c7c2d3817908d2) (w 0x247c0dd854d09fa 0xd741b5836300a6 0x39b4420891b1216 0x184402688dd0802)) (q (w 0x7c0058009003a 0x14e27e8c4e809b 0x1d61b383c719e5 0x1c7848251170d) (w 0x290c00e82ff004a 0x16bc00f84cd0bf6 0x1e6004831d0d5a 0x288445981b719dd))))))))) (q (q (q (q (q (q (q (q (w 0x12c19487c70ed2 0x1d4485807903ea 0x31cc784825904da 0x247c7248a43000e) (w 0x894200891b00a6 0xb9c17f831d0d5a 0x4042668025003a 0x1984004800b003e)) (q (w 0x13449085fb0b5e 0x163c09e90a480eb 0xe7c44788371fa6 0xb7c2b38e8b0742) (w 0xe448f8e630d8e 0x24842fd807511ba 0x2c00f8101003a 0x16b201cc04d0012))) (q (q (w 0x1dc05f404d8e3e 0x7417f81890e3e 0x199457040758c06 0xd9c7dd8ecb004e) (w 0x74041c6c70202 0x24e005801f0012 0x157c194877d0fcd 0x5e428f87c1103e)) (q (w 0xd8c1b5871f09fa 0xb9c00f81010076 0x2c6005801d0012 0x207c1948dbd0fcd) (w 0x2ce08082e70f82 0x16143c9868f1359 0x308c5af85bf0186 0x247c05989670a36)))) (q (q (q (w 0x404173803b0162 0x2c00f84011236 0xdac48581cb0012 0x39b4420801d06c6) (w 0xee00e80390c22 0x13c78483a719dd 0x1e40038c73010e 0x392448588b31486)) (q (w 0x14c48f81950326 0xec49085af0bf6 0x1ab411284011236 0x2400e82ff063a) (w 0x7c26680250016 0xee01c818f0cc2 0x341c1088465058d 0x23c6b08393153a))) (q (q (w 0x3a2c2d682dd038e 0x64c724890b1166 0x243568581032a 0x7c26680250016) (w 0x13e2d78603031e 0x247c02680831215 0x2c00486ad009e 0xe4330801f003a)) (q (w 0x242a01cc03b11ba 0xec46e809300ea 0x223c6ab404d8072 0x247c01f82df0a42) (w 0x180c01c8921009a 0x2c004803b11ba 0x960128927003e 0x7c322890b0526))))) (q (q (q (q (w 0xe6004800b01aa 0xee1b582630dc5 0x246a01fc6451215 0x17fc38d8f13014a) (w 0xa4c492891f1216 0x2435685d50072 0x9400f801d0016 0x16b42ca8fd68013)) (q (w 0x269c6a2400b8d62 0x24da00fd0a9003b 0x220449040258aee 0x23ec854800b1142) (w 0x249c2af80091246 0x2eb48d94039924a 0x2c5d988a11242 0x2449188fb2152))) (q (q (w 0xd9c476835d0abe 0x2e49289270072 0x2c47d83a51215 0x446c0e9841e8017) (w 0x29f47298d7d2142 0x19043088c3b1cc2 0x21d4451885912ce 0x25ec363813d114a)) (q (w 0x19a201cd0a91142 0x13633686730842 0x224360823d11c1 0x3cf40068fcf04aa) (w 0x127404c88190d36 0x220c2a680f31a62 0x2482027c1b909fa 0x106c304841d07fe)))) (q (q (q (w 0x13dc2b885750d82 0x246c0b3891d0d5e 0x2a3c47688b3009e 0x1f8c005858120ce) (w 0x248c85488a90f92 0x24942af89270012 0x24747c4891a80a7 0x24842da8a3109fa)) (q (w 0x242c38f81bb07ba 0x228c578800b00a6 0x249c00489232152 0x1d1a029c9250abe) (w 0x419c485871f07ba 0x14c46384ff036a 0x249c492800b1246 0xde2005c5810012))) (q (q (w 0x2472029c5c50ee6 0x14c00540758aee 0xe6c3808eca8017 0x2c27e91ca80a7) (w 0x242c04d807480f3 0x246c00586610526 0x26c485400b80f2 0x13dc48e86610526)) (q (w 0x246a03ac4fd1236 0x47040b340798136 0x23ec4768101019a 0x1c7c49090591d9e) (w 0x247448d80791216 0x13f42c089c309ee 0x1e4485871f1cf2 0x144938075124a)))))) (q (q (q (q (q (w 0x13dc27e891d1236 0x242a03ac0091246 0x472c49280791cf2 0x249c03a80091246) (w 0x246c02a891b000a 0x1fdc12d90b680ab 0x348c8118e610cda 0x35444d286e910ea)) (q (w 0x26ac4478895112e 0x190483785ab1aae 0x44ca044c6c70c22 0xffc2258d230fea) (w 0x41dc32080890a5e 0x242c492892720de 0x160438f871b0e22 0x28cc00489230b56))) (q (q (w 0x15648d805500ea 0x1c7c48e80791215 0x1d436086c30d5e 0x15602a89210c12) (w 0x1f8c547804f1165 0x249432090f71152 0x2449180752396 0x1542e289270d8e)) (q (w 0x2284150823e809f 0xce48119027008a 0x3465382130726 0x2441798921175a) (w 0x13c47d86b11fae 0x249400489231106 0x171449380752396 0xc14793404580aa)))) (q (q (q (w 0x96c15587cb0e86 0x133c44d889503a6 0x30346da84ef07fa 0x16ac8379077003e) (w 0x20c47d8fd71242 0x1b1c00489230c82 0x2ea447d404f86ce 0x13c833891d00f3)) (q (w 0x24491804511da 0x249c03a91cb124a 0x147a022c0550b8a 0x2c022890b0e3e) (w 0x231a005c05500ea 0x15400580459112 0x13e2d58aaa8017 0x350202ac54d0eed))) (q (q (w 0x1c4435d40758736 0x223c2368e888107 0x19043088c111356 0x355a047c6c70b56) (w 0x3942048c97b23d6 0x23c29685830cd6 0x1b1c2d590a9211a 0x340c535408f8c22)) (q (w 0x24e363852b091e 0x3b5a047c641011d 0xe6c320874f1a96 0x18540e885468133) (w 0x7f46d8409b856a 0x2c63578c1e814b 0x145a059c8350985 0x42a205dc4f70a7a))))) (q (q (q (q (w 0x155c1a540bd968a 0x23c4d38d56817f 0x35634589ce811f 0x23b206fcc6511d9) (w 0x15d42ce40e3947e 0x41623e871481e7 0x1a4c174827f0d65 0x90c2928efd078a)) (q (w 0x1ce44b987e10616 0x1d8c3b0876914ae 0x1cfa096c19506ce 0x32f4476414386ce) (w 0x4b4296873882b3 0x185c4be412d8ec6 0xbdc476415b88da 0x1b242928b6e82cf))) (q (q (w 0x347c6f7833282df 0x23b20bac1a90226 0x34245f64177977e 0x23b20bccaed030e) (w 0xc4c476417d83b2 0x62618b88ec830f 0x23b20c6c95b11d9 0xdf447641c192ba)) (q (w 0x74e18c88ec838f 0x23b20ecc31b11d9 0x37447640ef81de 0x36606c88ec81bb) (w 0x23b2074c0e911d9 0x77c47640f581ea 0x78e17988ec83bf 0x23b20f2c2f511d9)))) (q (q (q (w 0x78447641f386ee 0x79e0f388ec83c3 0x7b20f5c1eb11d9 0xe3447641ed85fe) (w 0x7ee5d988ec83ef 0x23b2100cb3311d9 0x31a44764211963e 0x85e1c588ec842b)) (q (w 0x23b210ccbdf11d9 0x321c476421d9916 0x8c663e88ec845b 0x23b2119cc7f11d9) (w 0x20bc476423999ea 0x90e2fa88ec847f 0x23b2127cd1911d9 0x329c476425b99da))) (q (q (w 0x5860b088ec84c7 0x23b2133c38911d9 0x3c6c4764269944a 0x9b676e88ec84d7) (w 0x23b2139cf4b11d9 0x324447642779c0a 0xa1659b88ec84fb 0x23b214bca3711d9)) (q (w 0x4774476429d942e 0xb1e39088ec856b 0x23b216acc5511d9 0x2e2c47642d7913a) (w 0xb8e6c288ec85bf 0x23b2179c3b911d9 0x3cf447642f59542 0xbfe6c188ec85ef))))))) (q (q (q (q (q (q (w 0x23b2182c88711d9 0x3bbc47640ed81da 0xc2654388ec860f 0x23b2189c3ad11d9) (w 0x3b8c47643159dbe 0xc662db88ec862f 0x2f6a18dcd3111d9 0x5400984b30d26)) (q (w 0xc86004892e802b 0xcfe2d586411a45 0x25820eac1d508b5 0x29e3638707014e) (w 0xb9c19488eb210d 0xd0e1cf86208683 0x714596839f0681 0xaac56e43418392))) (q (q (w 0x2d246a343478406 0x2642b48deb1dee 0x458c1af904d0e62 0x3fb407c80fd041a) (w 0x2664bc8d0f019a 0x2902106c7e302e1 0x24e21a6c7190a9e 0x28a1a7c321000a)) (q (w 0x3940dc828b052a 0x13cc24d80b28373 0xd4e11985d086a3 0x36d21adc56716cd) (w 0x56a1b6c36b03a2 0x109c1f2415b8a5a 0xdde0d18fac86e3 0x16c43c3862b1f61)))) (q (q (q (w 0xdf6002892686f3 0x1afc1bfc69d0311 0x7600e90228703 0x1f14595885b217d) (w 0xe6c5ad86410707 0x7f41cd8b2a8713 0xe0434d85c88717 0xe36295808e8703)) (q (w 0x50c1b384ad1e41 0xd5450f43a58a56 0xe0c81043ad83ee 0x3dc63b438383fa) (w 0x7f44478c4717c2 0xd540a543b38c82 0xf1e15391748773 0xf264b989a513f1))) (q (q (w 0x31aa1e5c56719c9 0x36741e6cc25007a 0x29ec55e84d2879f 0x159432183f712e6) (w 0x159c32089f887a3 0x27e21f2c973134a 0xfb64d289730ace 0xfc609a83e50ec1)) (q (w 0x3f4c4538fc11a55 0x13546fd88371696 0x298c2b386410792 0x8a4828830c8793) (w 0xffe652841a8453 0x1d0c3f2889b0279 0x1047f944038d8e 0xd744b681f68083))))) (q (q (q (q (w 0x101e38290ef0d1a 0x13dc05884a10815 0x1adc18140b18d5e 0x2420c80b08607) (w 0x103e0fb8b408163 0x3a5220ac4bb06f9 0x105e320868b1e8e 0x1d0220cc5790e95)) (q (w 0x2449143418682 0x23741618922883b 0xb0e004891b0016 0x87c1c381bb0699) (w 0x105c258421f8e32 0x87e2a9821e869b 0xa2220bccab1875 0x3220fca390e62))) (q (q (w 0x4624072829701be 0xc1206fd17f03c6 0x37e06f8e4101de 0x10ca182cd7511b9) (w 0x10963208a7b134a 0x29e2217cbfd0dc9 0x327447444338d92 0x1c9221bc8d31156)) (q (w 0x23f207ec0f901fa 0x1d0c3bd4439952e 0x1644070884301fa 0x1445b40e1819a) (w 0x10943c54005916a 0x10ee098899281fb 0x21f2138c48304e1 0x107a21fc0c900ba)))) (q (q (q (w 0x1f8c3b587951986 0x30c464683e68893 0x8ac3f6852914ba 0x2a42498397055a) (w 0xf141448d1d05d6 0x16421f841f0782 0x29c43d98a7b10fa 0x4d452b87db13d2)) (q (w 0x65418787bb0ed2 0xa2638786f68457 0x21ea1f3c1a10a6d 0xae47688a01041a) (w 0x2140e2822a841b 0x160c3d68a0f216e 0x14a4291820d08d6 0x33432081950572))) (q (q (w 0x35606a8ccc841b 0x1f744ef876518e1 0x11ac06a81710fb6 0x1c1a06ace1908da) (w 0x45940ac444b9456 0xe6c04c444d84c6 0x2660ca82e7068e 0xc62124c24911b9)) (q (w 0x1a9c50f431989f6 0x7860f088dc868f 0x622227c6a9143d 0x2f5206cc0d902ce) (w 0x7ac17f445197d6 0x24047892285ff 0x2e3c8ce44579242 0x13ec35791f088b3)))))) (q (q (q (q (q (w 0xc6618c891c88bb 0x13b20dec1bd20f1 0x4640a38049089e 0x113e762837c8093) (w 0xa74377850105c5 0x237216fc2df0d52 0x1c7c6bc42e3a3e2 0x69c0ec8a1f03ca)) (q (w 0x3534730893e88bf 0x248449289670c22 0x3dc8d18963103e 0x70c17f82150282) (w 0x7946bc8713124e 0x59c65b89bd0012 0x76422f81a7143e 0x38cc6ae42ff8632))) (q (q (w 0x353441c43138626 0x24842b3858b1de6 0x247c228852b0626 0x4442ef81410086) (w 0x1ae44de82ff001a 0x1c4c49382df196e 0x7940b38d7908be 0xc6426681a7143e)) (q (w 0x2a340ec81c3068e 0x10e1aa8efb0366 0x75a0b3c06911b9 0x2f216fc91f0a06) (w 0x19842b38b0708a2 0x24779892311f6 0xb7e0d982df0a56 0x25ec3f78e251d89)))) (q (q (q (w 0x22842368f1f13be 0x2bcc5e380bd07fa 0x159c363852b091e 0x10c20e8a6b019e) (w 0x1c7c17fc91f1de6 0xfdc8f542df85be 0xecc09e86e5113e 0xd741508077051e)) (q (w 0xe4c1cf83d707b6 0x1b1c3208f410706 0xb7c4f588dd034e 0x3bcc17f871f0086) (w 0x115a147c0091246 0x1174005891f0a56 0xb7e779828f123a 0x1144651855f1389))) (q (q (w 0x2e3c00681bd1f7a 0x69c08a89b91c26 0x2448f89230c82 0x2374779866109f6) (w 0x42a45ee85e0837b 0xb7c0de42ff8c82 0x13ec6c0828f123a 0x6f6147891d0d5e)) (q (w 0x4544dc8e1308b1 0x69e27d8009034e 0x13ec004810f1c25 0xdf42e3891c821f) (w 0xa344dc41bd837a 0x1abc27d8009022a 0x246c5678926851b 0x6f448d428f837a))))) (q (q (q (q (w 0x1846d0830c837b 0x1ecc1fe8fa30686 0xd6c17f8b430f16 0x1b1c59582e70ace) (w 0x18646e864103fa 0xb620d3c1a71239 0x6cc83980e70216 0x47c430486990b9a)) (q (w 0x183c0de85011242 0x24820d9c28f0c22 0xf7c34d8ce723e2 0x140414784cb098a) (w 0x1b8429080e7037a 0x6f4147888f1092 0x3d3408889d885b3 0x28b4006891d00d2))) (q (q (w 0xa3c1da80db01d6 0x473a034c1bd0a02 0x140409591471ef6 0x159c0d340db837a) (w 0x42a42af806901b6 0x19040d982d9134a 0x23ea034c28f0d8e 0x6f448f80db84ea)) (q (w 0x6f424d828c81d7 0x25ec2178e688223 0x134485441a794ae 0x215c45083290bc2) (w 0x6ce0fe86410f82 0xd740d9869b034d 0x247c38f8c0907ae 0xe4c8a38111123a)))) (q (q (q (w 0x4ac07582e70706 0x1b1c0de85010086 0x1a446e8641051e 0x184146891c81d7) (w 0x3ac14780690256 0x18448e41b38086 0x6f409581b30936 0x10c0758069051e)) (q (w 0x114465189c480c3 0x24742b388fb021a 0x237407580610222 0x6f4147864100d2) (w 0x2c19740618cc2 0x2403089228017 0x91446e40619de6 0xe5c15687a080d3))) (q (q (w 0x286482683c1078a 0x185c2968de281d7 0x5e00b88da8223 0x3632053c9a5014d) (w 0x6ce0f18aff0432 0x8c1bf821d0569 0x44c0c780e90282 0x6cc433800c81d3)) (q (w 0x6ce1aa81410612 0x6ca0dec6b10401 0x3a60748113031e 0x106c0af847f11e5) (w 0xcc40238aed0306 0x21c34d86970a1a 0x8545518168808f 0x65445c415f80f6)))))))) (q (q (q (q (q (q (w 0x65c46641699156 0x295465041838322 0x39403e800d03f6 0x36341d780ef01ba) (w 0x5640de8339043a 0x5a40c781e30d62 0xcd206ec0e90306 0x363407280231c7a)) (q (w 0x86450f818900f6 0x78c142800d0d62 0x5a406e8123023a 0x376074818f0306) (w 0x11e423f855102d5 0x3bc03d8dd902ba 0xa2c0aec00d0116 0x27a0b5c11d0246))) (q (q (w 0x3bc116807b047e 0x14347208fcf01be 0x5ac19a8a770d2e 0x22e0f183b10116) (w 0x39472080ef02bd 0x22e06e818f0116 0x27e62e80e9118d 0xa5c006408b8116)) (q (w 0xec46c680e5031a 0x3964433815c81d3 0xccc06f869b0442 0xa1407481c104fa) (w 0x11c0dc829c81bf 0x11e0e0833315fe 0x235c5be8d29030d 0xec46c680e504ce)))) (q (q (q (w 0x21c05c8fcf008e 0x22c04f80df000e 0x1e0c781e301ba 0x2492023cc971735) (w 0x19f2045c9230112 0x1adc33f409f8cbe 0x37e0c1816881bb 0x38da074c82106f9)) (q (w 0xb341be40ef8362 0x57e0d6841882bb 0xdf20b4c29f06f9 0x6dc583416b978a) (w 0x6360f18d328307 0x1022035c06b06f9 0x641be41ad89ea 0x6ce3588dfc8033))) (q (q (w 0x2720dcc64f14f9 0xa1c1be409d80f6 0x706292822e837b 0x3b9a10ac6c71e21) (w 0x11c41fc421d8356 0x8be0e48434845b 0xba11fc0cd2361 0x32c00a402f832a)) (q (w 0x91617383ea802b 0x237213ac60b11b9 0xb4c46e427d85a2 0x76e0ed88dc850f) (w 0x23720bec17d11b9 0xb7446e428d858a 0xa7630488dc851f 0x237214fc60711b9))))) (q (q (q (q (w 0x1c446e42b585c2 0x1be03788dc80e3 0x2372036c06d11b9 0x77c46e406780ce) (w 0x83e10788dc83bf 0x23720eec1dd11b9 0x84c46e423d847a 0x90612088dc8427)) (q (w 0x882123c24711b9 0x8940f84221844a 0x7b611281ec83e3 0x4b2112c2250c19) (w 0xdf41e4412d86ce 0xb364db8bfe858b 0xb4613a85032391 0xccc1e9820f00ed))) (q (q (w 0x297a03bc1270756 0x107a169c19114ea 0xb663ed8763007a 0xc3216ec71b1811) (w 0x4e06481370026 0x303c09bc2130019 0xb7e35889d10666 0xb861cc8b5d1a09)) (q (w 0x12c4349868f1341 0x2452103c1cb040e 0xc2600488d100c2 0x39a2186c52b0dd5) (w 0x9d4756431386ce 0x13dc38d8e748633 0x3ce27b80f28653 0xcca197c5771251)))) (q (q (q (w 0xdd2198c2130252 0x1adc24d8e431d1e 0x5147078a848687 0xd1e5c7811b0292) (w 0x46008839b0819 0x9121adc29d1705 0x9165e187ad18c6 0x1b9437386c90c2e)) (q (w 0xe54117437586ce 0x155c1f484ca845f 0x127c0d9800c872b 0x8bc05243998d52) (w 0x1e3c1928fa31a5e 0xb9c3d987b912ea 0xad412440a583fa 0xc967088e42845f))) (q (q (w 0x157c27683f505fd 0x126c3578eab024a 0xebe1f788f685ff 0x2fe69b83e9017d) (w 0x11542af81f51ba9 0x190453d89a51926 0x289c1c086c28767 0x1e2c11a43818d7e)) (q (w 0x9ce0f082728793 0x17221ebc29d1eb9 0x3d7451383070732 0x157c0df8c3a8733) (w 0x1abc7218e9107ea 0xc9624d8324837f 0x14602884dd1201 0x8d21e4cb670791)))))) (q (q (q (q (w 0x9ca07ec2b901fa 0x59c55b4273853a 0x1a20a2c1450292 0x91a034c24923ce) (w 0x91e19983390a76 0x34a19cc20f04ad 0x34e20880cf018e 0x2e8a1f5c6410805)) (q (w 0x38ac20943ef86c6 0xfe658786172116 0x1bc11e80d90019 0x213c0b940d982ce) (w 0x20613a808082e7 0x27fa117c06d045d 0x3c9a11ec39d0c9e 0x16e2001c0030186))) (q (q (w 0x1b7474982eb20a2 0x3984258861d0a4e 0x1eec53d884f14e2 0xf841f187b30f72) (w 0x16ac0e58a65061e 0x4322201c37d091e 0x103607f83fd0ffe 0x106602e81c91009)) (q (w 0x2694212909319a9 0xae485b83bf0fb2 0x4c420f44258c82 0x1e3c3b487db046e) (w 0x44743dc87bb14ae 0x10643988425038a 0x7f41c441318572 0x18740e885be8833)))) (w 0x7461b5861d1836 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,762589200042650530362486317060),(2,1139528367697166352),(3,100609676443681),(4,231),(5,8301597845251904995381),(8,33853723433382603550695449),(9,93097618525725993520513029),(10,102770058244427991996243973),(11,3099219650765100589062),(12,4169419077552876199991),(14,4612194981816908103740),(15,4612194981816908365884),(16,34155733486817281222803473),(18,1026944425064693846),(19,4612181450124217982998),(21,4058720597063177322528),(22,37782510954681564624494617),(23,29318849481633906582274068),(25,7231862348606625349765),(28,37783101291044113333280821),(29,114859316620756203868667949),(30,10330568516987066195975),(31,7084112727590042001433),(32,21460573363691889757585447),(33,12953264180),(34,15101239320),(35,119998505593084558329298948),(36,609131789255612997773428842548),(38,7464206541237490789713134821441580),(39,309519165776233375327597371445),(40,2743296588313544931519498404904884390792273973),(41,279805582186730753591247020057),(42,123709555384467),(48,1581209),(50,917568),(51,79723788034088),(52,70126183859667699789512744),(53,4169401057656674099225),(54,79723788017704),(55,84121834528808),(56,84122371432488),(57,4612194960923100094484),(58,4611978782643293782038),(59,7932969247040316112936),(60,123709488275510),(64,139104731668520),(65,1139545961226051800),(66,122105677168612308198793248),(68,37783101291044113199317057),(69,72544035242157141809348673),(71,37783101291044113534910550),(72,8458074323888448941119745254866988),(73,37783101291041913840508953),(76,279805582297402210834249588761),(77,34156213151735781605679149),(78,66801010715975157009154181),(79,633898146602654646518383493294),(80,8892267488468502978700),(82,765081100233190251251412410409),(83,124826202993623937699119166),(84,12544200348019135275027),(85,34156213174251582665654304),(86,279794096136858633875023380488),(87,13134545706772720951337),(88,15101288663),(89,69219120722233432773116110),(90,19647332230744382502076436),(91,972894631259308211),(92,1013430322749120654),(93,9445746397715669622944),(94,37783101291041914310328400),(95,125909048418517),(104,948327658930465328926311505944),(105,1393936786697375604102686555968974218789584917),(106,153825908700827766292210273257325781524500),(107,1153060608197492910),(108,1049422835011190824),(109,123709353893942),(110,7932924208294592167999),(111,1008889889078911009),(112,1393932703973687962780995878808659251452649476),(113,123709488275508),(114,12685000756),(116,436896998315573313),(117,15090877839912856789024),(118,7969952790684990742580),(119,84122707042437),(121,1085491220020125903),(122,117107988668468),(126,34155954726160521744400392),(130,9335137992517187469517),(134,117110270533777),(135,14429659283),(136,4612194981816639815757),(139,255041944849045820856086970372),(144,1107986125593895078),(150,5699666614769359649473808560234516),(152,153824744977215109339161637775136727908358),(153,37783433377473435775156301),(155,824250550828695592),(158,14020088513050473570349),(159,37782916814576383022219300),(161,4612100396326712680468),(162,972865490711134248),(167,1008925627905638425),(168,1387199398966386741),(171,4501442454832206561312),(172,104465886789684),(173,4612194978516762591264),(174,436896998315261972),(175,1153045214430617745),(176,140750440792080),(179,84121834545192),(180,12986944728738264948768),(181,1878068120661958733),(182,106115154362503),(183,4612122919274396745760),(184,792315780876143723259682529312),(185,1607853794032132156),(186,1013428676166344857),(187,103366375022644),(188,68010268680573601973452945),(189,529896369865665727575628357657),(190,95118829191208),(191,20273019115428641263709302696475721769),(192,120960709206164),(193,140750441865361),(195,103366039732276),(196,97867541938228),(198,9076667379610039926836),(204,31133160660864922755940356),(211,8458299659202765941071749430304821),(214,139102651064454),(217,7969817696441138839687),(220,549495786166476847),(222,436896998315434016),(223,534855084593077142548256694334),(224,4612172460519565484064),(227,106115557072948),(230,30528513107957241534947333),(232,4612235513113841410093),(233,846774597487591476),(234,520014602449230011706042340917509599363125),(235,17181638710),(236,103365100077108),(237,95118829854760),(238,125905692565544),(239,90718635196456),(240,125905154768936),(241,12282388532),(242,12550823988),(243,125905692565556),(244,14564384864),(245,125905155432500),(246,774709854475821097),(247,67102467358088673363148942),(248,1026915284114505769),(249,12685107252),(251,16980090932),(253,103366375276596),(255,9335133490567028859093),(256,1107986123714625588),(259,32644723786275775565864980),(261,1153045214430625945),(262,2292167330180614149136842089635865),(263,100617059360808),(264,100616321007668),(265,100616522227752),(266,14094753692918695297071),(267,1153060604707446836),(268,97868145918004),(269,8782592869083066629900508305031193),(270,8117436691073865973896),(271,1139534415280136385),(272,1035923583015108649),(273,1035932929870848134),(274,1080992019110461481),(275,130868618329269356340879401),(276,6247237189592697886953732162265092),(277,17115778049931800012599025409225596948),(278,4169401061503622676497),(279,8892375568811239186472),(280,124807187562548),(281,124805576818740),(284,14429610036),(285,1531277205459083284),(286,1720443784045010991),(287,30226355606674611708010521),(288,1044931881714614312),(289,1026939476591665204),(290,122516109028208143424992784200576392331268),(291,609136623778200762978118205480),(292,1044931881580167208),(295,118210453495860),(297,71946230002444430340019658803351011332),(301,117109935161396),(305,104465886666804),(306,7707625171273715408989293098991662),(307,125906363719732),(308,125906027847732),(309,117110270623796),(310,1139543212245655604),(311,17248952444),(312,9445872508951267573905),(313,1031441422924283944),(314,16175145000),(315,7969714099905276977204),(317,3800466176181140906009),(318,106114751766568),(321,77379554472072916932026528),(322,10000318516),(323,97318390079528),(324,139104395894836),(326,106114751782952),(327,106114751537192),(328,9298239995270569074785),(329,1581168),(331,12617670708),(332,1032507282617142320124358205481),(333,1540284404982276118),(334,15638241320),(335,132506789388328),(338,9445818456959310561487),(340,277325772619590373231521382449),(343,16980353120),(345,7261637493191042687327402715832418),(346,132503030603816),(349,1013428675696336917),(351,123615026459538941398024208),(353,8301989651819329396761),(354,307043285697644597631449825302),(355,9113736533434378256436),(356,17181769782),(357,990898032773046412),(358,106115489988780),(359,6715078766924048900121),(360,132506251894824),(361,122113314260270412334309393),(362,139099228020788),(363,16979746868),(364,1029992409220328449805249617938),(365,8412688192243149996164),(366,135256105296085),(367,75565722894674268269871144),(368,8295715997347285644825613551476744),(369,135255299915816),(375,1012754948353597334298070089753),(376,309519165702297758803371040788),(377,1031441424602669108),(378,968374536339898420),(379,116009483796532),(381,17181450256),(382,6896328780477671077391604264378374),(383,4381532852985934603481800774180905),(384,972878135564640392),(385,886432171481282706975266553959),(386,80274080735272),(387,959367336950964276),(388,6845628440),(390,114852565035850290759737397),(392,9445818456959444811921),(393,11363757335096324431892),(394,1139516821348810804),(395,70126147123832480853164084),(396,132506252402728),(397,990910679573217332),(400,14227914836),(401,1000275199001013014157976666134),(402,74357424381469331945603206),(404,1085491220154343584),(406,8412152194057900466201),(407,1013432525932642388),(408,968378385771323432),(409,104465886920854),(412,837770147548946472),(413,2892073),(415,108210888641608759284252750),(416,767615914781240316533848457241),(417,69521204589672050697101462),(419,7969961814378463568022),(420,126035017979635242799349786),(421,120960709206212),(422,520010946504633744188172064864064636624916),(423,1139537163924963430),(424,69219305198682468769243342),(425,8560320682279046381620),(426,10268876852),(427,117110941712436),(428,11806353092076122742801),(429,125908511039528),(438,4612194981816908029997),(439,4575067281746565644332),(440,1459217412196442116),(441,17181450385),(442,4237311747681490503694134105015292247201382404),(443,1153054010859307213),(444,9335137992516717682876),(445,139102651064468),(446,8322211925),(447,135800693096500),(448,1153040266158088244),(449,4058747601066272399401),(450,983018085231256059342441619460),(452,4169428067157797150758),(453,4501501006573352706089),(454,37783101291044113534861397),(456,26297272838396777641328665),(458,1031443076219510932),(460,7969952807178738892852),(466,1032512118910716586802417246261),(467,869292044929081486),(470,139100167544884),(471,8449581681490282053765),(473,124829560837024840080564327),(476,972865490711019572),(477,1153060609002799278),(478,28412155116929533650141204),(483,13577312601638340780073),(484,34155954856757214356750344),(485,37783101291041914176069664),(486,123622995624119417853706265),(487,58491711198744486430295590488705859609),(488,15237519568273341603919),(490,9076798002144061431991),(491,125908578394152),(494,77378373619193386508279909),(498,15237519568273341603862),(499,1153060607593291964),(501,765084727379656046302464540725),(502,1860047125753815062),(503,1387177408666705940),(504,279805582297411199889548951572),(508,419248647526212509642303481267949611925510),(511,633898146196763218805744320672),(512,3210116305033915342873),(513,255046176679849913798575333396),(515,7748643116132403840877671530274841),(516,1139529467410686086),(518,31133049957863237821300743),(519,1139543212245549108),(520,3800421137435417001991),(521,224306412503116),(522,436896998315532343),(523,4501514517374651056198),(524,4169428067157797150761),(526,102),(527,6491064339237534456891779808641030),(534,14362312789),(536,116556621946973),(537,1711436583985127484),(539,911196410071675537309932265496),(540,9298113876332685008950),(541,108505150886873399094878217),(542,495449840583925815),(543,18135842833758628912242693),(544,224851335888900),(547,13209409044479287631951),(548,8782538393676266190182704407060498),(549,4501514521223411400766),(550,104465886642228),(551,1531277205459083332),(552,131951059804241),(553,126457864577158),(557,63140865403075486146672815893079564334),(561,932349587209011350),(567,123324453689200277686329425),(571,9445818456958974992544),(587,4501446954581060010003),(590,120411020501140),(593,279807999890746490664421638197),(602,1153060609002676285),(608,15571017752),(611,999917328870719671),(612,1072075721021279122924192833544),(615,13208364209366274596947),(625,1265558230038773780),(628,999917878962077846),(629,1567320846489067604),(631,4612194981816908087344),(636,123709488152729),(639,15100747828),(646,137454054760658),(648,14698602649),(650,283760315320401964),(653,15385071001762416369684),(654,37782658519626953905217568),(665,4021822604766240997454),(667,9445872497404247769248),(673,139103053717710),(675,34156213174254881670037540),(676,1013431426824708302),(677,9445746396066469290144),(724,16980385985),(734,3579060199205053571094),(736,720660062951604240),(737,13134644792563807584292),(738,16980386005),(745,2089335803481251900559381196120084),(750,13208377720165357707305),(751,84122572824711),(768,37783064393032572460245033),(785,37480722248663321169739820),(790,9445818456959444197469),(798,26296424243129542303227924),(802,4612122915424361177113),(809,37783101291044110716018729),(812,122113314206227216940310560),(829,945844527621523350613574656049),(840,3800421130838347161625),(842,1927607717301207090),(871,1153046861885243408),(883,1711436585126035516),(884,3449189),(887,135255501217945),(889,841827035144207538489986850822),(892,2398355975300804952081),(907,1013431976714764481),(916,216055242866692),(917,594278926303732231058777817224),(918,1153060608667197628),(920,222652312633348),(921,3318039),(922,8560320698774942154901),(923,122060556394709),(924,15385147558008749203476),(925,140752589643984),(926,213858904293420),(927,4612100396326377136148),(928,11363577185613537116185),(929,3547445),(932,31133566480221296723927081),(934,3318025),(937,216057927548972),(938,19042574141505591390339090),(939,6247190149987231109247751772323846),(940,11363757328498919055401),(942,3320765255823988736044),(943,2398346975800010866708),(946,3449113),(948,3514649),(949,3547417),(950,1032519373351505834276999733268),(951,3219739),(953,16980386007),(955,120960776315027),(956,3350817),(961,10330559516384881221654),(962,3252519),(967,3481897),(970,3547433),(974,216060075294796),(975,222105241501740),(976,224854020571180),(977,220458121805900),(978,4501428928088392564768),(981,210014103363639),(982,222657145061452),(984,1878068121400131634),(991,37480832969660160073408558),(996,3547447),(997,1896082519909613618),(998,2361457992901419450412),(1000,2361467000100808409132),(1002,30528513261094473681895444),(1009,3547457),(1013,15237834825745218388055),(1016,3219805),(1021,986405427121127564),(1024,3318109),(1029,14610325754071686414352),(1030,55009925276655107587874857),(1034,68010194893611054185111712),(1038,8191327264456335212694),(1042,139104396026068),(1045,762589200042650530363560067078),(1050,1031444175731146949),(1053,34155733495824480477560849),(1055,9076653868811292082326),(1058,210015110283311),(1066,33249260523574189116170278),(1068,3449191),(1069,3481959),(1074,13577312605488041173069),(1081,4612194981816907989030),(1082,3481969),(1083,4612109404625277739030),(1090,945823066051981443245023961132),(1092,15101239449),(1093,1842034374364053553),(1096,1661854653530554376),(1125,119302783664152),(1140,13577312605487772336145),(1151,1139528367697477686),(1191,12618036870511105556559),(1196,309514329740841444447195701270),(1200,210015110283326),(1201,1540282755446382614),(1202,11437373169107428777991),(1203,3416421),(1204,34156213174253781957345348),(1205,68010194893606654997430422),(1207,11363577188362450542617),(1208,132506520920279),(1209,3383639),(1210,3383607),(1213,3416445),(1217,37783433323428041827393568),(1219,2023478),(1222,15827743312241110491157),(1223,1265563178176782358),(1224,3468379716618840866835),(1225,1616852743728062486),(1226,4612109404625479065625),(1227,1540282755446104086),(1228,14295408774),(1233,4501501001627026997318),(1234,3383679),(1238,28412966863738020437499911),(1240,228705801322558),(1243,12953575596),(1245,1130538759152394406),(1247,14563311640),(1248,14563876960),(1249,14563409944),(1251,846784538363160590171068751897),(1252,14056927926662725967904),(1253,15571017941),(1254,1085491219885859022),(1255,4501501003276764282912),(1256,124807321936022),(1257,945814603091556729632995000364),(1258,1391681012522254396),(1259,1855536379099480096),(1263,3416405),(1264,29319919527918515348176916),(1268,3514721),(1272,210015110414430),(1274,3449173),(1275,8486186877130551762965),(1279,210015110414398),(1280,34156213124710336557350944),(1282,122113314206227216806109216),(1284,1720443783441031223),(1287,4058707070319363227680),(1288,4612194981816908087334),(1292,1441187618040913952),(1294,1441187618577842208),(1295,103366039601204),(1296,10330613552982870114321),(1297,115465033783040500491018265),(1299,117108257234996),(1304,15101255873),(1306,17181638839),(1308,10330415394599735599109),(1314,139102718173331),(1315,3209972179399069605907),(1318,14906410425564845744160),(1320,14832804046),(1323,3416373),(1333,4612194978517433884692),(1334,309514329740872973494287368224),(1336,3514709),(1337,9297843613625530097688),(1341,3383655),(1345,210013029646387),(1348,8117526762517664243845),(1349,15384967400829514850324),(1352,4612194985665198800944),(1362,29319919527907518755242016),(1364,8892267487368991350926),(1366,37783433282875301464145940),(1368,4612100385331260874784),(1370,16980287584),(1372,208915598639164),(1373,4612100396326712680473),(1375,3121463),(1377,1031445275444158597),(1378,1396151622304153638),(1380,1391648022676783142),(1382,4612100385331395133472),(1385,37783433323410446352719904),(1387,31132238179530654026563592),(1388,13208377720165357772847),(1390,2398324455052759318560),(1391,139102718009527),(1393,37783433282875301464260644),(1394,1540284404713799750),(1395,1153060609606721729),(1396,122060220833941),(1399,31133418915278655752429609),(1400,3449175),(1401,36876406926329292692013126),(1403,3137847),(1404,4501428926438655279142),(1409,1855536379099578400),(1413,14295687315),(1416,37783433377471237355864141),(1417,4612172442924828983328),(1418,37783433305411993446514748),(1420,1387141674270367780),(1421,3689754181594427990020),(1425,16980336855),(1429,4501501006573151379494),(1431,7674768860557446594696),(1432,16980091054),(1434,117110941868084),(1436,309518258860444672981253660708),(1439,103366375145524),(1443,3121495),(1444,13023815693936053395461),(1445,3514711),(1448,16576725046),(1450,4169459609949992132625),(1453,1396151622304178214),(1456,11806425167262682431505),(1457,29319919527907518889558048),(1458,8855464076159572877366),(1459,1860048775423967270),(1462,37783433354950489835978772),(1463,37783433305411993916112928),(1464,140753059373269),(1467,37783433354935644281241632),(1468,28412966863738020437475350),(1469,1607818055877165076),(1471,12953575613),(1472,15237402456538739040278),(1473,15571017881),(1474,14020088513050473668653),(1476,17181450416),(1478,140751784042649),(1479,972865490711134341),(1480,3121493),(1483,217707194990636),(1485,218254266122244),(1486,125358352932996),(1487,2535548817783977121013675195695128),(1488,17181630677),(1490,1153027620096827559),(1491,1531274456545517588),(1496,1950085029682266120),(1502,11806425149670160539665),(1504,108312969494662),(1505,217709342736460),(1509,4169450602750603173905),(1510,37782437136186119910039598),(1512,4575211414528975315022),(1516,792713258540826760),(1520,15237519568273140015145),(1521,27808430166941764950343700),(1523,869299194305052817),(1525,79172421296209),(1527,2629913),(1530,4612194981816908365865),(1531,14563328084),(1532,11437445226701668032534),(1536,29319919505397767626555414),(1539,126035128835757662777286697),(1540,140753998979285),(1548,106115691372716),(1552,968374535333134468),(1554,123622995624112820179902484),(1560,4095641104608263618604),(1561,11806353092076257017881),(1564,12544348973407935283220),(1566,1153027619761291424),(1567,1657386792527913008),(1568,14094924823110016024646),(1569,4888615376302194322883018631553160),(1570,4501514517372033490985),(1572,1153045214162190541),(1580,1720437186975457367),(1581,16980287540),(1589,1842001386330562566),(1590,1080990368634101844),(1591,1035945576267300947),(1596,12618036868861837647879),(1600,1139534415213011092),(1606,1612349146651205670),(1610,1080943079768596521),(1611,1540282755445891091),(1612,14295408692),(1618,77380144799408472895103136),(1620,10920981420936351916049),(1622,999917878962077875),(1623,9445818456959042117777),(1624,37783101282017120587538480),(1626,972878135564640404),(1627,7969736621752241520786),(1628,37783101318059662709923844),(1631,17181769911),(1633,10920936384940078211079),(1637,255035295425001063863829135382),(1639,4612122914324513988633),(1640,115154353777909426801123369),(1642,31131979875570177766735876),(1643,37782510923156366763040785),(1645,1787959290313760772),(1646,13208377720165559099433),(1648,1837530776884428881),(1651,13134644792563942072388),(1652,119860458823823),(1653,37783101291024319976538153),(1656,14631403599),(1657,11806425149670160670752),(1659,1153045212618539182),(1661,11806208974137992618001),(1662,6896247072203837765527830072967172),(1666,123622995615113317506555912),(1669,123709354033348),(1670,4612122919274463871008),(1671,436899197338763296),(1672,108210667235642776568061984),(1674,1396163717401862163),(1677,1787975784867209222),(1678,1585320401255964704),(1679,104465886814355),(1680,108211847827261846859669536),(1683,279803767727882993844539785224),(1685,4575211414528975290444),(1692,9445746394417134698689),(1693,10330469437794794242065),(1698,1711436585461653564),(1699,12987016787981436035104),(1706,1711436584052072507),(1707,1711436585461653596),(1708,14429642884),(1709,118209782145156),(1711,1824004580007124998),(1713,118211795779732),(1716,3099395315889445421062),(1718,1878069770868924493),(1719,7261375016049396599701194888560684),(1720,10330559509787811454981),(1732,15385147558008749203492),(1733,210013029621815),(1734,12819292332),(1737,107606942186589563183054925),(1739,14094897806459651350560),(1740,14020088513049668231213),(1741,1441220604597854240),(1743,12544240884268098854917),(1745,93695551441256352915464217),(1746,10920927381589449711621),(1749,14508622630536774728974344),(1750,14094897793815267631136),(1751,105559626096665),(1753,1108005919353659542),(1756,33853944789827131569438764),(1757,1819489987478298665),(1759,37783027504065619404734508),(1761,2398355975300804935697),(1762,217709812637772),(1767,4612235513113841639501),(1769,33853944789819433645621292),(1774,31133566403653505653219348),(1776,4612122918174616682528),(1777,4612194984565821636688),(1779,4612194984565821653040),(1780,1616826354777866278),(1781,222657614962764),(1782,139104731537624),(1785,9445872513900143747292),(1786,132506520920280),(1787,1914091971422060592),(1788,34155954870289454655152153),(1789,29319919527919614859411478),(1792,959354691829022868),(1795,139104731463873),(1798,139104731668696),(1803,118757524643975),(1805,972861642083852297),(1806,66796730625444760787353622),(1807,15237433991081509568534),(1808,972865490711117959),(1809,3689691126247949647876),(1816,37783101291024319842279472),(1823,100615448576132),(1824,12282159236),(1827,139104731668709),(1830,139102651064513),(1831,309519166071345247860969291820),(1833,4501514520123564343376),(1834,869299194305134737),(1837,563009331411771440),(1839,37782141979267693317365785),(1840,1603340847884836900),(1842,106390084249001693230407705),(1844,1387141674270367764),(1845,1396151622304153622),(1846,4612194980714980483113),(1848,990910679573217413),(1854,8302034751048126169233),(1855,15436669071),(1858,10920981420936486133777),(1861,4612122915424159850521),(1863,9076770979996205965462),(1864,122060220833942),(1869,1603372184301789285),(1870,1031446924644491461),(1871,237502900961340),(1878,132506722246871),(1879,9335137996365948010660),(1880,9076770979996205637767),(1882,1724914394565255200),(1885,12987016787982039588881),(1891,114860939934234693262360653),(1893,11437373174605322559513),(1894,1135039063399170237),(1899,4058720597062372016160),(1900,120960709206169),(1901,8892253978219376681096),(1904,106115557081140),(1908,7932955736241568268438),(1909,126457663250599),(1914,127557644509337),(1915,1837521980522930254),(1917,12953559092),(1920,84122639941766),(1921,51509674085803495879067913687473897476),(1922,1085493418707574937),(1927,1837528577726980174),(1929,1153056760108163285),(1934,4612181467719021535264),(1936,15385147560759206117436),(1937,11363577191111498047513),(1941,12987016787981905371153),(1952,549495783079452719),(1954,4706086072895540253909463344054357),(1956,14093875484396838723671),(1958,1720443784515035223),(1961,103366625956788304536084501),(1966,15571026103),(1971,8560298174179735691416),(1972,1153060609606721724),(1983,11363649242107862130708),(1985,83572547723273),(1990,28412966877236173258014740),(1992,1396149423549374502),(2003,84122774061188),(2007,1657386790648406055),(2011,7464233777429770628539699872514124),(2012,36876406926330942429200416),(2013,2398346975800010866710),(2019,3505273228957730586668),(2023,123709689569425),(2025,1585320401457225760),(2026,1139543212446908631),(2028,139104395919575),(2034,1080983215097413656),(2037,191870819483724),(2038,210469454010749894714980565017),(2041,17531416839961858464342022),(2048,122113313990051685577596960),(2050,124833028351988749761298454),(2054,67103352950413652806238343),(2065,1720443784716410942),(2066,1860055373164896318),(2067,4612194981816908103728),(2073,15237433991081509568537),(2074,12618009843414642122777),(2086,1842007985816510510),(2087,37782732275078052023017520),(2089,4612122914324849532953),(2096,26296534923593984560726041),(2098,37782732329121247551463465),(2099,4612194981814492127285),(2102,37783101313563211451580452),(2103,13245325257006199382081),(2104,972894631594852505),(2107,4612194981816908169281),(2109,11363649245956354228265),(2112,37783101291024319976538160),(2114,569519521424225365397653946518),(2118,1720442134777831503),(2127,1842020078028251140),(2132,1720443784716410974),(2133,11806479219254303899693),(2139,222105711403052),(2143,1612356293946564646),(2152,1012738319093439253095324467204),(2154,14094852772111974023247),(2155,123710025187532),(2161,1837520880608591948),(2162,14020088513049668362285),(2171,1720442135247331383),(2179,11363649248705133256724),(2183,1711436585125814331),(2195,1153027620096802976),(2197,7305658333200229924999),(2201,1783494178157273166),(2203,1711436585126035507),(2206,11806208975238309740589),(2219,1153045212618539196),(2221,6715299436706505596949),(2238,869294794445946934),(2245,15385048483766427336781),(2247,83568588398613),(2252,1657439573716639854),(2257,15033163863),(2272,93997672215712058747043860),(2289,3023169),(2293,37782363340203724858834988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x632212c56718f1 0x6360e38ee1041e 0x435a018c03103d9 0x9e20e3cca50a96) (w 0x1f60ee807d050e 0x77631881dd0b9d 0x1be0b3806f0019 0x4de12381db026d)) (q (w 0x59e109812905e9 0x74a0edc88b0825 0xa1400682e503be 0x8e407b8125064e) (w 0x91e1fd85da83db 0x53436582ed0691 0xb043d3876f0ea6 0x9e60fa8240829b))) (q (q (w 0x1f2143c2bd11d1 0x185c373407d8c62 0xbd689984331786 0x91a193c1b50771) (w 0x32e43448e230c86 0x10cc37386e50c2e 0x91e4bd852b1e42 0x33da1a4c28f17cd)) (q (w 0xee60dd83db051a 0x42e0a5810b00dd 0x8820c3c1e5030d 0x8c439a43db852a) (w 0x12e02583da87f7 0x1d621edc4291ba5 0x10c467442f85ce 0x3c846aa83da8087)))) (q (q (q (w 0xd9c4bd852b061a 0x10e021891287b7 0x89a219c36715c5 0xeac198422786ce) (w 0x3b6c67480a28663 0x11ec20d40a3833e 0x28e15a8edb0146 0x37617280dd1505)) (q (w 0x15a42c280eb1ded 0x54e0a9846285cb 0xce205ac2e90169 0xcdc199825905f2) (w 0x1d7431a8cf08673 0x95c59882590dfa 0xccc35182f9041e 0xe4c1cb839d066e))) (q (q (w 0x674037830084b3 0xa1a180c4fb021e 0x76a143cb6123c6 0x10d676b8a0f08d6) (w 0x5c40ed8df70fbd 0x10d40b8c5690b06 0x148c00489230c82 0x3340ca80b50a52)) (q (w 0xef4251843488ab 0x2c8c12c43bd816a 0x148422a86b7024e 0x231a12cc5290a46) (w 0x96649282590602 0x13ec180c1150291 0xc0221ac19d00e2 0xc06087806f033a))))) (q (q (q (q (w 0x336c52b89df0029 0x196401782e10fb6 0x1eb45e181db0eba 0x2d429485231dee) (w 0x6547f68365019a 0x5c41de402f85ce 0x2d62948523016a 0x183c3a189a5080d)) (q (w 0x163c0558843106e 0x2ae320856908d6 0xc3c0b8c01b1635 0x26c3ed8a571516) (w 0x1eb43ae904d149a 0xe5c1ce80ab1dee 0x14844828641016a 0x65406685290a46))) (q (q (w 0x15a41de42e18012 0x3342948523005e 0xbe170839b032a 0x26c2d5843d172d) (w 0x2d449084ab1a36 0x19041ad8203040a 0x2449188c70712 0x10d445940b58736)) (q (w 0x23ec05a8197118e 0xbe4928259005e 0x202051c19f0145 0x5c2017c02f0d5e) (w 0x295c545830f220e 0x22a46d68d20816b 0x29320b8c84310be 0x14e40b888010fc6)))) (q (q (q (w 0x2fdc35d42059a56 0xbc266870f04ea 0xbc48d42598d5e 0x1b1416f88fa805f) (w 0x6fc20b83930736 0x13b41fa89231242 0x1abc00483e9024a 0xb862af84f50936)) (q (w 0xb841f9829d1395 0x13d47388409124a 0xbc24d87370696 0x3f52017c52104b2) (w 0x1c8c5d0425984ea 0x1af2170c3b50b02 0xb84218435b853a 0xb860178927005e))) (q (q (w 0x42da1c4c2751395 0x246a19cc3930672 0xb8629582e10712 0x249a1decd8d107d) (w 0x2ba017c02f05c2 0x2212170c1cb16f6 0x16ac14c81d11142 0x20d449189210d8e)) (q (w 0x13d42af857d0af6 0x241b387370696 0x14ac29685251236 0x2342203c521005e) (w 0x13ec1a3443581ce 0x3040c0891a868f 0x8944e544558a42 0xd2c22bce9d0012)))))) (q (q (q (q (q (w 0xbc48d85210e6e 0x117608d834688b3 0x118647d845f833a 0x1c2c61882ad2279) (w 0x1f6445482e51b16 0xe6c5ad89750f92 0x83446342e583fa 0x1d72106c41908c2)) (q (w 0x8a40fc874302e2 0x72c0e68dab10aa 0x146c4d841719862 0x36ec3df83b71bd6) (w 0xd7c61881710546 0x72c0ca822b06ca 0x1164106892482e3 0x17320e6c41d005e))) (q (q (w 0x37cc34f8eaf0062 0x21244d280dc8063 0x377405781291d62 0x157c1ef800d1212) (w 0x13d473887770022 0x235424d87370696 0x377206ec6af1266 0x107c51c82eb06e2)) (q (w 0x65466180eb0fde 0x1e343b187db0396 0x115406e870f0eda 0x101c20e81cd0cc2) (w 0x3f62075c521005e 0x37407584cd1196 0x73422a85210cc2 0x37620e802f080e)))) (q (q (q (w 0x148406e8ed91235 0x1cdc74e834a81bb 0x3ae29089331292 0x3f6427a88251259) (w 0x37420381cd01d6 0x1814312803081bb 0x94449080318e1e 0x249c290870f0776)) (q (w 0x463c0b888c681d7 0x83633085290a46 0x72c6ee86930fa9 0x3ae10680ea8453) (w 0x28d4302880d1241 0x3ac27d870f1faa 0x3c141728438841b 0x3ac29485230952))) (q (q (w 0x117c484422b841a 0x83411589490e92 0x10740e680dd01d6 0xde2017c02f080e) (w 0x24b4640847702c6 0x12d417040dd927a 0x39c41ef83f30182 0x126c1a584f50302)) (q (w 0x1c3c1dd82510062 0x106c197810481d7 0x24ac05884f701e6 0xc406e84cd01d6) (w 0x37638783bb04a2 0x9d45b88ead1255 0x24491870f01ba 0x3ae74e893c81bb))))) (q (q (q (q (w 0x142082c1ff1279 0x26c85b81bf1ab6 0x7fc08289410c82 0x60473889991d3a) (w 0x126c39b834b09ea 0x246c00489230d5e 0x1b6c275880101ba 0x92028c02f0a42)) (q (w 0x9626680eb12e2 0x30401282e11245 0x1cdc1a5818107be 0x3122012c3670012) (w 0x1c6c058841b08fa 0x41627b80dd81e6 0x9601281639256 0x1c6c10580b11399))) (q (q (w 0xe240b140f381e6 0x7c0754025804a 0xd9c004893f1282 0xd2c2bb855f124e) (w 0x25ac84240eb8e6e 0xcbc1c981a3024e 0x13348338ceb11fa 0x24c427b83670012)) (q (w 0x13a4109845282c7 0x68c093881d0b3e 0x133483388fd065e 0x24ac0b184f70012) (w 0x9407583211262 0xbc2908051124e 0x1461c7807c804b 0x1dcc03ec02f123d)))) (q (q (q (w 0x34ec5f78cfa81d7 0x189c050809e82c7 0x1fe0cf848100fe 0xc0204fc0a70f65) (w 0x148406e40a789f6 0x3bac40e40dd89ee 0x2409384e9102a 0x22ba0e6c57709ee)) (q (w 0x82e461915b02c6 0x82c82789f70ebd 0x7340588fcf192a 0x13dc2cf83670012) (w 0x148406e81a30aee 0x1f401280eb124e 0x3043af88fa81bb 0x102c7e7900d192a))) (q (q (w 0x13e4288859f102a 0x13dc1b380090aee 0x148407981b508ba 0x1f4075892701ba) (w 0xe6c04f896e81bb 0x27e1b388d3120e 0x133404f906711f5 0x27e0d181cd020a)) (q (w 0x252c48280cd00e5 0x68c0e6809f11a2 0x3c02039c1050012 0x1bc0a4814b0232) (w 0x37403981b5021e 0x149c297807d09ee 0x148401280eb124e 0x83c1de4025805e))))))) (q (q (q (q (q (q (w 0xbe4e8833303ba 0x1ce330802500c9 0x246203ec66100c9 0x27e48689110a56) (w 0xea437d8ba51375 0x89435e40d781ae 0x1c4c357800901bb 0x14841c383e681d7)) (q (w 0x190422540f38e26 0x94079890a820b 0x35e38980d681e7 0x240a08cc0251215) (w 0x5b20a4c90917ea 0x14840c089991d62 0x6d624d86af09ea 0x252c4a38011120d))) (q (q (w 0x377417f89488023 0x52627a814905ce 0x251448282e705e1 0x3a740088149129a) (w 0x1cdc2af8009036a 0x2664060834b07be 0x46446385210302 0x2482008c07301e6)) (q (w 0x248c49388fb0072 0xb8c1988009124a 0x6042af89990022 0x1abc290873709ea) (w 0x4603980f30232 0x232201cc431124d 0x13345fb407394e6 0x92403382228233)))) (q (q (q (w 0xd740e183490482 0x526147896f0e82 0x3cc0088039123d 0xe604383a68023) (w 0x2a2403d806d0439 0x68403b40f38342 0x15c42ba835080ef 0x7363248e4e836b)) (q (w 0x77661e827d1831 0x148427b85770e2d 0x46012890b0022 0x44105c0611215) (w 0x2b646b74011804a 0x9f414683bc804b 0x1de35b8077024e 0x33846a38b4901c1))) (q (q (w 0x1b1c4e785631bd6 0x8364ea8e6881c3 0x25642c68b4919b5 0x8765cb879f1bd6) (w 0x29346a38deb0b19 0x1da43b587e11086 0x277c41c8f2a8447 0x42400080a900c6)) (q (w 0x601b874d0e66 0x295c4ef801519f9 0xdc0008a4d0fb6 0x654111813b0f06) (w 0x29441654001819a 0x561d38097011a 0x295c4ef8ba71efd 0x1aa40258ee8806f))))) (q (q (q (q (w 0xf52025ce7f098e 0x2ca031c6b70aee 0x126c7478db30a86 0x12e025818a812f) (w 0x190433883b310dd 0x2ce05786228153 0x2e240d0827d224d 0x4ee1c387130213)) (q (w 0x3634017418b9216 0x604c8000805f 0x2426688c71246 0x247c0088119124a) (w 0x1eca04cc18b09ee 0xd240a48393204a 0x1e8407081931166 0xd741b1836b0f3e))) (q (q (w 0x1dc47d820d1e82 0x19043638921053a 0x242c49380cd071a 0x246c26688c71246) (w 0x87203bc00909ea 0x8347a0836306d6 0x1dc49240e18d8e 0x2aec49340778022)) (q (w 0x4403b891b118e 0x13dc48f809909ea 0xa9c0fc889080ef 0x1c4c1b94099878e) (w 0x65415c80d48233 0x46445940d5819a 0x35448580cd0042 0x246c46389230c82)))) (q (q (q (w 0x1bca08cc00909ea 0x16402e89df1972 0x1d741e3809910e2 0x4446f185690ac6) (w 0x49c0254099817a 0x3842af88fb0756 0x12e49180cd1e3a 0x124405ec5dd0eb9)) (q (w 0x277c42c84b10d1e 0x161c85488a11146 0x264235846d0096 0x249c667836306d6) (w 0x35448581ab0232 0x33432080211166 0x246c00488c71246 0xd02010c92509ea))) (q (q (w 0x3863a187c903fa 0x1dc27b8021123d 0x49c1a140218022 0x49404b40778756) (w 0x6fa04bc6af0812 0x25c2048921024a 0x249400489230736 0xd0a04bce4d1216)) (q (w 0x44600481bf0726 0x248408881290359 0x2449186af05c6 0x44404b88fa8223) (w 0x44854097924a 0x133404b891b1c0e 0x231c01086af0022 0x649280091246)))))) (q (q (q (q (q (w 0x23c04bc2e31241 0x442668001124e 0x2449180210d5e 0x115c2614001924a) (w 0x126c1bd855915d2 0xd32088c0010042 0x38440d885f1152 0x3344858adf11f6)) (q (w 0x1904088891b01aa 0x231c01086af0022 0x2400089251246 0x47c1d7800c81ab) (w 0x1abc17f83251332 0x249c49280091246 0x23ec00480768223 0x272455c40778222))) (q (q (w 0xaca088c19506ce 0x30e409383ab0d1e 0x3844ef885911f6 0x42a445488a11146) (w 0x264236804b0b0e 0x333c1b1836b0342 0x242c03b891b019a 0x190404789210222)) (q (w 0x231c0048923099a 0x406a8927124a 0x7fa000c0210022 0x12e3578083053a) (w 0x1c7c0dd81dd0771 0x242c044809680ef 0x13340258a31124e 0x249400489230d5e)))) (q (q (q (w 0x242c03188fa8097 0xb8c49080890586 0x13340258ded124e 0x2449188c70d5e) (w 0x84008891f124a 0x15240da404b8002 0x6ec05d40638aea 0x1c7c789822500c6)) (q (w 0x18e05886af0012 0x18c485841900f1 0x244918925123e 0x34e48cc83d880c7) (w 0xe0c372839306ba 0x21ec44d86c70376 0x23ec10f80e1124e 0x1904463871f146a))) (q (q (w 0x1e60048923124a 0x20e0008773123d 0x215c1c985770605 0x249c1b387392102) (w 0x106415c88fb0106 0x246c06680791216 0x248c492864100c6 0x8400888c7123e)) (q (w 0x6004804b0002 0xa0c27c4021814e 0xd9c1138e9e8097 0x6a402540638736) (w 0x46c0d483468097 0x385c5c7800c80f3 0x2265f58083834a 0x2a40448079123d))))) (q (q (q (q (w 0x13ec20c88fb0236 0xae40048923021e 0x8449280611216 0x34740b840018002) (w 0x8a401b84291072 0x3a747484021840e 0x13d41d78d631ab2 0xdc05f8ae8806f)) (q (w 0x1e603e8000806f 0x249a044c6051395 0x1abc48d90530102 0x414c7238926812f) (w 0x22604486af1236 0x231c0448971123d 0x246c82989268113 0x25e1c480968133))) (q (q (w 0x2a604b81e904b1 0x249c55d83191255 0x231c04b83890152 0x13d47ec8000812f) (w 0x1e3466187308153 0x362406480c3216e 0xd9c3638aad159a 0x248449381cb0a3a)) (q (w 0x22400480a91246 0x6540088001012e 0x33401040a980f2 0x1b6c49189211236) (w 0x25c04486610012 0x2a40ca80110002 0x2a403c809900f2 0x1abc16e891e8043)))) (q (q (q (w 0x9c2054c0210002 0x1db2058c4f70e1e 0xadc11b878d055e 0x3340588f831166) (w 0x247c490891b0396 0x22638780970112 0x22cc27b871b195d 0x226c3f18cfb123e)) (q (w 0x22449383671572 0x404b80210152 0x8646380790022 0x22ca03cc6011299) (w 0x226c3f183590106 0x13ec49383671572 0x1abc7068115021e 0x20e10580a709f6))) (q (q (w 0x144427d871b0095 0x40108083123e 0x2dfc1dc40018022 0x14b40bf40118212) (w 0x8636385670a4a 0x2f44215842712d1 0x21d40ea404b9a56 0x1d843b3897b134a)) (q (w 0x408a041c6c70ec6 0x1d0c4d283ef0746 0x1b1c22d889b111e 0x2bca044c7a30fa6) (w 0x25a204bc3f70ada 0x105a053c4270842 0x2a636383f70ada 0x66c43d805f1761)))))))) (q (q (q (q (q (q (q (w 0xa9c0fc8c25009a 0x224041824d0496 0x1363d187750826 0x66c58d81c91951) (w 0x1da45388c250966 0x3343dc87bb0f1e 0x1e8c3ba8413091e 0xbac0e48b9a80bf)) (q (w 0x1b7c02f830b061e 0x10342e9806b009a 0x149c5e1848f019a 0x3fac298405f8a5e) (w 0x20e21580a680d7 0xdf4284856700d5 0x13ac3f8880880d7 0x3ebc619819108e6))) (q (q (w 0x3fcc1ce82ab1a22 0x216443a82e9191a 0x22941fe87e30f62 0x105c45488a11146) (w 0x12c366850b18b2 0x26c1be806b00a6 0x12e32085ab0106 0x2d40e7881f21a1)) (q (w 0x76c1759081216e 0xfac791830b061e 0x1eb424780cd06ce 0x21143e840538826) (w 0x1ae2b589a512c2 0x309411a80950335 0x25609681348113 0x26e1e8846b13ad)))) (q (q (q (w 0x1d204ac1950129 0x97c3d040a78202 0x8f46cd83c51e1e 0x26943f08ab90dc6) (w 0x1d8c3b0876912f6 0xec0a640b18d8e 0xa0452b897b0186 0x3eec01387c10c7a)) (q (w 0xb9c0808ecb0736 0x1b8a013c6c706ce 0xee3638ab90a66 0x10947e98d69015d) (w 0x1124413884310a6 0x65406180cd0396 0x33ec5f78a20815f 0x8636f8020816b))) (q (q (w 0xc8a05dc3b11885 0x10bc1898b19002e 0x1f6c4ba8a5712ca 0xd9c17390010fb2) (w 0xab40e583da817f 0x2a94536883904fe 0xd9c295816916c6 0x2afc73540d586fa)) (q (w 0x12c58140e19a8a 0x246a025c09b0fd6 0x72421f4109971a 0x2324030890c8223) (w 0x1740e48d26822b 0x3fc09880850e62 0x1762b383f11322 0xf72042caf72151))))) (q (q (q (q (w 0x3f1c6204119a2fa 0x186430b8a7b134a 0xae46798b770fb2 0x33ac1ce83970d8e) (w 0x49e32985d2823f 0x244a6813b1229 0x1b142288fb88253 0x14dc37d818f036e)) (q (w 0x159c1c385590e26 0x4a448e891f124e 0x2432094c0011216 0xdf409489330276) (w 0xf9a094c001123a 0x25341c385590e26 0x37e447d412d8012 0x35c06e4131923e))) (q (q (w 0x1c4c57386970262 0x249c00483870ab2 0x4b40948001123a 0x35e4858061118e) (w 0x60c41b8ebb0009 0x37e42b388ff0fd6 0x454004834f0e26 0x35c499892b121a)) (q (w 0x448e837d0252 0x6740a54005924a 0x3dc017406f80de 0x3f4c1028495058a) (w 0x22cc41b80510b1a 0x19041be8b550fd6 0x9ec47d8567032a 0x159c0ca804a805f)))) (q (q (q (w 0x248414e802e8097 0x9ec47d86b10096 0x2474002841d123e 0x1ba017c9270002) (w 0x26fc4638a4501ce 0x4017891d06fa 0x67408581448097 0x2354073850100a3)) (q (w 0x2ca017c02f0096 0xf461f8d6906ca 0x11b41ce839719e6 0x1d84424886f0186) (w 0xfc45008a0f0fb2 0xdf4320856707ca 0x12e20e81950572 0x132467088a918b1))) (q (q (w 0x3fc02e812f18d6 0x159c0ca86411402 0x247420e804b0572 0x247c002802f0002) (w 0x1760ce8cb48097 0x1be00485bd120a 0x1bc07b819d1c01 0x2446884350a02)) (q (w 0x39c02e406f923e 0x106402ec8c711f6 0x26fc002802f00de 0x12c000891d06fa) (w 0x448e837d1236 0xbe1be891a800b 0x14492404b923a 0x1460738050800b)))))) (q (q (q (q (q (w 0x14037c5c5124d 0x448e837d1236 0x2ce000891c800b 0x2c2c006821302d9) (w 0x3cc182809c81af 0xa6c0cc409d851e 0xb9c08090350026 0x35a009c567192e)) (q (w 0x4c47d8b0b013a 0x27a47638ebb1166 0x1dac3a1897b15e2 0x22a445088a3114e) (w 0x1b1c2b3890b1e9a 0x2cc20e891f0c82 0x159c0594013800a 0x2484358835a813b))) (q (q (w 0x419c00f872311f6 0x35e1b383b50db6 0x4c002809d083a 0xf32009c925123e) (w 0x3ce3ee84130eca 0xfe441583f71ea5 0xf3c2928589078e 0x1b8c3728c9718f2)) (q (w 0x2bc443a89e9027a 0x229c3b5874312f6 0x22a445088a3114a 0x42e2b386c72152) (w 0xd8c010c0210795 0x88208ac3f706d6 0xbe400a83350246 0xeac72a83d304aa)))) (q (q (q (w 0x2f200ac0090d62 0x1a3c24a885b1d8e 0x1f1444788370d16 0x7f45fc903316f2) (w 0x5447d82e70202 0x4540c781931166 0xd8c1ae856707ee 0x8205ec10b06d6)) (q (w 0x5445940218136 0x23ec010818f0326 0xd8c1b580bd0d22 0x562b3810b06ba) (w 0x26c0ad816f01e5 0x242c1b3819519e6 0x1420e8567002a 0x249448f80130166))) (q (q (w 0x48d1891c8027 0x4c25489be802b 0x26e10588c68043 0x2404d80d71245) (w 0x5600a8013000a 0x2f61058013118d 0xd9c0ad87ad017d 0x1f244b28f02817f)) (q (w 0x2fc2c283751136 0x10bc1898b190392 0x17417381fd014a 0xae41b384a90ac2) (w 0x26b400b8b7880bb 0x9142368b10802f 0x72400b868b092a 0x29421783131632))))) (q (q (q (q (w 0x43447d82e703fa 0x110c02e822d1166 0xd9c49083950836 0x39c24e8e6d0572) (w 0x1448e841d118e 0x4c000891f017a 0x249400a80210952 0x13f438b890a8027)) (q (w 0x4200ac0130a9a 0x1c7c1dc40118e3e 0x8614e86c2802f 0x1a6c6858e711739) (w 0x6ec38f85a71812 0x1c7c010854d09fa 0x86009890b09fa 0x2400090671271))) (q (q (w 0x2afc01d405d800a 0x26542b5856d1d96 0x17425483670b02 0x2f600280210026) (w 0x28441ce83970081 0x24841b69077003a 0x10741b388fb07ae 0x4c27e8005017a)) (q (w 0x8600980450042 0x2cc20e80851b45 0x8400280150abe 0xae4830805c802b) (w 0x84002801506ce 0x4c06d890a802b 0x2dc19e4041802a 0xf2420d883503ea)))) (q (q (q (w 0x2d9a02ec55f0ae6 0x30c268861919aa 0x2c4c05681110fb2 0x6445de8163023e) (w 0xae409588b31f06 0x2161b38ceb072e 0x3f3c20d8057165d 0x21c0bc80b900ba)) (q (w 0x68c2a6812312d6 0xd9c6758393010a 0x3473689210572 0x23ec49086b11586) (w 0x10473680b3083a 0x1542a68005002a 0x114010801309fa 0x64401340138026))) (q (q (w 0x4044ca80750ad6 0x4e0098924802b 0x8648f80931235 0x1400480b31246) (w 0x10604d80278026 0x1a2022c099123d 0x1c42ef874302a2 0x65c17a88b31136)) (q (w 0x207c3988a05129e 0x31c0678d1b0fb6 0x10440a183a50182 0x123c1b3831d05ce) (w 0x1c8c16440558a56 0x2484463829d00aa 0x4c36d80091236 0x247c0028041076a))))))) (q (q (q (q (q (q (w 0x10740008027123a 0x177c0198fa680ab 0x398406081c30282 0x1ba403881b10476) (w 0x22541ef88b313ea 0x14ac186804f1796 0x154308891b118e 0x140208013083a)) (q (w 0x4013891d123e 0x217c12387c08067 0x104421782531e06 0xd9c17381fd014a) (w 0x33c063848f1cda 0x33aa027c52b0286 0x3bc0068d1f0726 0x8b445981130bbe))) (q (q (w 0x30402788fb0ace 0x246c463852b0286 0x247c48e8033083a 0x40208367004e) (w 0x17a013c013000a 0x14bc093804d0c22 0x1de404440338a4e 0x1ac33881f90826)) (q (w 0x1fac43a867b1f8e 0xd8c3b58795134a 0x205c30c861706ba 0x2db439f881b1022) (w 0x68404b80330962 0x49c24786c70c82 0x135408b84d28067 0x9e01389248083)))) (q (q (q (w 0x8fa026c0131235 0x1dc1c988fb0586 0x2cc04d890b002e 0x4e02680270026) (w 0x4c059840111f5 0xcc4854017809a 0x334059841d002e 0x1340138581000a)) (q (w 0x14a009c09b0026 0x25c55d85270a5e 0x13420e848f0d8e 0x5e05980050026) (w 0x23ec49089c307ad 0xd9c2c090670016 0x9c0098017083a 0x5d4463400b800a))) (q (q (w 0x42041c989c311f6 0xd9c2c0841d20ce 0x4c15c8027000a 0x1649280170016) (w 0xb9c0fe8ac90625 0x1ec3fd80a28017 0x271c70f401380da 0x5e2b3897307da)) (q (w 0xef2013c07d0009 0xad412480bb026e 0x71c2d04033860a 0x13f40d1804d8a9a) (w 0x22a4511891e809f 0x3b2c3e387c91696 0x14e47d80b3004e 0x3b2c36381a70f81))))) (q (q (q (q (w 0x246a02ac69b06ce 0x198400a805300de 0x15e0598027000a 0x68c28682a507fd) (w 0x3c4c34b869b0a9a 0x14c02b88fd09fa 0x9d465f800504ea 0x544804053800a)) (q (w 0x15e72f837c802b 0x14c01380b311f6 0x1413a86bc80a7 0x23ea029c0530d62) (w 0x14c3878927014e 0x17601380b3000a 0x249c02e81950029 0x1c6c38780270cc2))) (q (q (w 0x56059800500a6 0x176002826f00a5 0x1cc4351800f05bd 0xaa2007c339066e) (w 0x1f8c45383c5211a 0x300426c88271696 0x25406480c30332 0x3784296816f0d8e)) (q (w 0x159c016839706ce 0x3ec07f800e80bf 0x1ac4330805f01ee 0xe4c0028015083a) (w 0x9c02e8567005a 0x174829891b0166 0x14c38d891f004e 0x3c4009400f800a)))) (q (q (q (w 0x11458580331c82 0x4007818f01be 0x1c3c01382750256 0x1ac400280530e36) (w 0x13f4026400f802a 0x249c2e288fc8027 0x2ca00ac90106fa 0xce013841d059e)) (q (w 0xdf44938ab51235 0x302402a88fa808b 0x11448f871b09fa 0x1405980270066) (w 0x23ec02b891a8067 0xce05980270066 0x1564396838f0061 0x248400286250e1e))) (q (q (w 0x193459c4031801e 0x1e7c0cc8413038a 0xe5c296909f0e62 0x44407d80ff073a) (w 0x17c0168de102de 0x159c0ca892706ce 0x291c3b682d8805b 0xc40e580af0ab2)) (q (w 0x65420e80050e1e 0x2cc00780270ace 0x3c0028661005a 0xb601380b3083a) (w 0xab40014031956a 0x1d0c50c83c5083e 0xf401d889b0fc6 0x4442b5856d0162)))))) (q (q (q (q (q (w 0x1c6c789400386ce 0x248401dc605123e 0x209c63c8730809b 0x291c3d28449216e) (w 0x1b1c1b381110006 0x247c38d80128007 0x2cc2548003031e 0x3c01381d10396)) (q (w 0xcc358804d0b56 0x249c363841d000a 0x201a001c02d0062 0x11d41b1836b0e7a) (w 0x193c3268ccf0846 0x1b1c5b689e10326 0x3340de852b02f6 0x2454486837d091e))) (q (q (w 0x159c00180090002 0x1433082930166 0x65406a891a805b 0x143308567005a) (w 0xb600180b3001e 0xc603f873b0835 0xc2001c0031235 0x1c6c0af84830c0a)) (q (w 0x2448f88b31242 0x19341fb89a28063 0x100c01840338ada 0x14840b1802d000a) (w 0x3c06683670e7e 0xc1be8027083a 0x1c6c02740038166 0xb61738756801f)))) (q (q (q (w 0x1ecc29289a513a5 0x4fc83d84330c36 0xd9c000891d0ace 0x207a018c1cb0d8e) (w 0xba45728dbf180e 0x16ac0e880310d26 0x1b1c1b38001123a 0x231a026c64d0c9e)) (q (w 0x246c00189bf00a2 0x14600188c6809f 0x295c016835d1ed1 0x2be408187c10d8a) (w 0xe6c2de8ac507fa 0xc48e82e715de 0x1c3c02781fd0002 0x274013841d000a))) (q (q (w 0x42447d402d924e 0x1401680510e1e 0x2403c402d924e 0x9c83280050cc2) (w 0x181449040538db6 0x265a02ac8fb1dea 0xff439982eb020e 0x423402690b70062)) (q (w 0x74410a89f112c2 0x24741b385670d8e 0x22842d580010006 0x15414c87db103e) (w 0x26c1b38051083a 0x26fc002802d00a6 0xb648d804f0006 0x14438d81a90025))))) (q (q (q (q (w 0x246c016891f000a 0x113c5c8830c8027 0xb61be83e10c36 0xc48e8b9f06f9) (w 0x102018c0130002 0x123c2b38ab9168e 0x50c06780c706ce 0xc48e837d0a56)) (q (w 0x18c20e80130002 0x24741be852b0062 0x247c01380130002 0x65c68d880a8063) (w 0x6f41fe8b150286 0x1b1c07485670066 0xd9c295848f0cc2 0x247c013802d06fa))) (q (q (w 0x24740098031000a 0x18a016c41d0002 0xb44173800b01a6 0xcc016800500a2) (w 0xdf43638027091e 0x4001891d0026 0x248415d84028007 0x140c00188fb1bea)) (q (w 0xb4002805105a2 0x4c1be802706ce 0x620e8001123a 0xe48585a9123d) (w 0x1d742b284470b1d 0x36340a98256800b 0x2e046847b1552 0x249a009c00104e5)))) (q (q (q (w 0x316a013c00118b6 0xb3c48f402d8002 0x414440319246 0x1366fc89248083) (w 0x39f2027c6410715 0x41ab40519f9e 0x1562118db880a7 0x230c468804f11a5)) (q (w 0xb8c64c837e80af 0x247202ec00103c2 0x3b342e74037806e 0x1b6c1a9823307d2) (w 0x17e64c8001004e 0xc2009c013118d 0x13f400980370012 0x6742e0401380ba))) (q (q (w 0x335c2548c99118e 0x153418d40638002 0x1ae34d80698002 0x18c48f871b1e26) (w 0xc4035803a80db 0x18140368e8b0012 0xe6c01b80270026 0x13f401889be8077)) (q (w 0xdc00484a90076 0x1b603180268077 0x1b448f888900ad 0x1b1c00980370012) (w 0x249202bc03b004e 0xcac3e488a92046 0x1b6013810103fa 0x22f464c849d00a1))))))))) (q (q (q (q (q (q (q (q (w 0x24fc4ca86f90abe 0x3a2c080800900da 0x146000839b004e 0x15c02884fd0061) (w 0x4c01b80090076 0xc64ba90048027 0x26c009c01311f5 0x146009807c8077)) (q (w 0x174028805f062d 0x15e00081e1053a 0x14401b804d0075 0x79472a404d80ae) (w 0x22f464c8efb143e 0x159c745883b0726 0x245400080090202 0x14402b804d1296))) (q (q (w 0xdc00480270076 0x1ac35f40378026 0x247c01dc4fd0e3e 0x23ec00980371216) (w 0x2c2c71f82008027 0x1ac40f182f31932 0x246c009c0010026 0x15a42c18fb6806f)) (q (w 0xb02026c64117c2 0x3414104805b0c82 0x3bdc3c28b9b0f52 0x3e446cb8dc51bd6) (w 0xdbc1a28d8b0f56 0x412e852b0a52 0x16442b1805480a3 0x2f0a02acd970b1a)))) (q (q (q (w 0x3d1202bcef705de 0x1b8202dc1d90462 0x210c44d88a900aa 0x1b1c55883690436) (w 0x402d4055832a 0x17620a809a80b7 0x18145c1891d006e 0x3202fc8c711f6)) (q (w 0xd540d88e2104ee 0x17c492406b8002 0x40f9818680bf 0x1be1fd81d880db) (w 0x4009840f124d 0x156295805480e3 0xe844478265226d 0x159c745801716f2))) (q (q (w 0x5e00081010d8e 0x1a5202dc35d00b5 0xda42eb839d0eaa 0x343478e80c5131a) (w 0x159c0ae8de101d2 0x424781950d8e 0x1b1c02d8ab080eb 0x14ac0ca860503c2)) (q (w 0xdc02a8001006e 0x17c03880650b66 0x49401c405591f6 0x7ac4db800d07a6) (w 0x477d829703ce 0x15602a89248073 0x16e000801300dd 0xb541aa819d196d))))) (q (q (q (q (w 0x17e27d810f0002 0x40f0829d00b5 0x247402f88c680b7 0x17e01b892706fa) (w 0x1be1da86610521 0x154037805d1239 0x231c01b805f0db6 0x2b7202fc8fb0136)) (q (w 0x7f415c804f0d1a 0x3cac19d8e8480df 0x1de0fb872280e3 0x41da86610b02) (w 0xa7402d82c70d7a 0x4009805503c2 0x17c02a819500de 0x1da03cc8fb083a))) (q (q (w 0x3bea03bc0011df6 0x160403b407b8002 0xb1c1ad805b0cc2 0x4009829d03c2) (w 0x21d4026407780aa 0x15a026c7610ece 0x148405585290a46 0x15c0c7853680af)) (q (w 0x42908efb0e26 0x148c294804d124e 0x1c4c0b0404d8b66 0x1340388001124e) (w 0x13601b81fd1216 0x68401c806d1ca9 0x242c48e88b31df6 0x1b1c0388b2b0726)))) (q (q (q (w 0x37e4320804d0a56 0xe6000803703fa 0xc545c48217136d 0x13600081a10e26) (w 0x1dc00480391245 0x23ec03c805f00aa 0x15600081888073 0x74a02bc001143d)) (q (w 0x40ec405f8002 0x1c60008c9880db 0x78a03bc00101e9 0x40f240798002) (w 0x1fe00081f680fb 0x562042c00103f5 0x410040898002 0x25600080e4811b))) (q (q (w 0x5da04bc0010421 0x410c40998002 0x2960008238813b 0x90a053c001167d) (w 0x419640ad8002 0x2c6000825a815f 0x99a059c00104c5 0x413440b78002)) (q (w 0x2ee000826a8173 0xa1205ec00104d9 0x43e640bf8002 0x31e00082c68187) (w 0x38a064c00105ad 0x428a40cd8002 0x34e00084fe819f 0x3b206ac00105ed)))))) (q (q (q (q (q (w 0x418340d78002 0x37e0008b3481b7 0xd52071c001049d 0x451340e58002) (w 0x3a600083ac81cf 0x1132076c00103c1 0x402440ef8002 0x3c600081de8093)) (q (w 0x5f2003c001000d 0x41cc40f38002 0x40e000838081eb 0xc9a06cc00101b1) (w 0x40f641078002 0x42e00081668213 0x10a086c0010319 0x31c1ad40018002))) (q (q (w 0xe448f40438e36 0xe44e08df48223 0xe649288c70222 0x44205ec0bd124d) (w 0x5ac17e411392e2 0xff43e091c113be 0x45608083910656 0xa7c07680130085)) (q (w 0x7f408a40438222 0x246c48e848f0066 0xe6c01c80130b66 0x10c00489230d8e) (w 0x1940888113017a 0x10e00489148073 0x249205ec0c100ad 0x13dc17140398072)))) (q (q (q (w 0xe447d41138d5e 0x45e03d80568073 0x442001c003124d 0x34c46341138226) (w 0x42fa08fc11101a7 0x1bc02780fd0876 0x248c1cd81fd0c82 0x1be08f81130072)) (q (w 0x2cac3468de9217d 0x44e3b9892681fb 0x49e15882a70f3d 0x242a037c00900dd) (w 0x1be088806f1462 0x38c408a82a104f1 0xd6c38f890b0736 0x31c247835d0066))) (q (q (w 0xa7448e805b1246 0x47c21686c70012 0x4c2d980ed006e 0x4e03781110072) (w 0x10b4363804f0839 0xe40378013006e 0xc43c58e848067 0x7f432082fb0063)) (q (w 0x24080871f1246 0xcc48e80d31216 0x1bc08880390026 0x2dc6c6401391f6) (w 0xce00980890026 0x3201bc52b00e9 0xcc091811d0172 0x28a009c01300f2))))) (q (q (q (q (w 0x21c033818502aa 0x2482019c19f024a 0x3c402a40398026 0x14ac686405580ee) (w 0xa3403d82cc80b7 0x3cc02b807d04ae 0x14e038805300f6 0x2fc00680f100d9)) (q (w 0x1b6038811680cf 0x1be06080f70119 0xcc00680f1045d 0xce13a84c0801b) (w 0x65402dc39b00b5 0x4c489892d1292 0x19402d892680ef 0x1b046d7866117ee))) (q (q (w 0x16e01982750d5e 0x25c04680f11841 0x226357810b017e 0x16e044805b11f5) (w 0x35b46e788391cc9 0x16ac36381b90eba 0x14ac558836106d2 0x2403289271246)) (q (w 0x15a45fb80390cc2 0x1b04019805b0ac6 0x32051c2750d5e 0x6540c988b1014a) (w 0x3405188fa801b 0xcc044805b0abe 0x2fc02b400d84ea 0x2dbc1c9835d0166)))) (q (q (q (w 0xce03c86c702ae 0x247202dc20f0241 0x14ac045400d801a 0x22e004803917ee) (w 0x2454486838d122d 0x24493808b1226 0x1abc5d086bf0026 0x247c0068723123a)) (q (w 0x122045c02d001b 0x12635784fb01ca 0x3e450e80510781 0x1f243b589e9114a) (w 0x217442d89930fc6 0x1e743f9833f10be 0x80c29085290156 0x654687864101fa))) (q (q (w 0x101439540518736 0x67c043912b03de 0x144015855f024a 0xd448d88b3060a) (w 0x3f40fa8287032a 0x231c1cd89250c82 0x1fc06480670092 0x20404580390112)) (q (w 0x23ec006891d0d5e 0x24491891d0112 0x602006c91f1216 0xe34290891b00e2) (w 0x24844938923011e 0xb6a015c0130012 0xac149403580e2 0x34026891f001a))))))) (q (q (q (q (q (q (w 0x386c56b400d923a 0x232015c39b1996 0x65c01588fb0236 0x39403588b3056e) (w 0x2bc46384fb021e 0x34004890b1246 0xa4c015c0130d5e 0x49405f805e8093)) (q (w 0x247a026c4e9195a 0x37ac09340498092 0x1c4c4938bf510e6 0x219421b87ab06e6) (w 0x29ec42d886f114a 0xc2466e864103fa 0xed433080af0002 0x240a028c01300c2))) (q (q (w 0x34015805101c6 0x3aa02fc0130092 0x148439b40678026 0x157c66886e111fa) (w 0x1b1c5fa8b65071a 0x4c32086611212 0x19c028805f01c6 0x3402486610056)) (q (w 0x17c071890480bf 0x34004802b00a2 0x33a006c91f0092 0x7f462288730562) (w 0x18446688d450d8e 0xe4c836402b8c82 0x36006891c8093 0x9ec34e80e91191)))) (q (q (q (w 0xc8448689310102 0x13342168027124e 0x1ac40404051801a 0x9c493893111fa) (w 0x34266842d00a2 0x4c02a803480a3 0x1b0401ac69b0d3a 0x344468405584ea)) (q (w 0x282402a8501119e 0x4c004800d0ace 0x140401a86ee80ab 0xd613a8055118a) (w 0x234c7f287230205 0x12a402886db006a 0xd6028800d007e 0xfe006805d1235))) (q (q (w 0x1ec443b831f002d 0x16ac2478963103e 0x1dc48a890d013e 0x342b381010c8a) (w 0x5e01f86c70db6 0xd60288009006a 0xfe058805b11f5 0x261c01f807911f5)) (q (w 0x1c019403f806a 0x156295856711f6 0x17e04d805b9236 0x23f4482843900e9) (w 0xdc49640678db6 0x37ea01bc013128a 0x123c295815d00de 0x16c006406b8ace))))) (q (q (q (q (w 0x16c7b388f880b7 0x133413a805f0256 0xd401f8925001a 0x3dc70e403580a2) (w 0x132c8388147091a 0x14675a8844807f 0x10649380411249 0xfa02dc0630019)) (q (w 0x6cc07a8bc101ae 0x23ec03c800701b6 0x4c28080e7015a 0x342b3805b118e) (w 0x23ea01fc041006a 0x2f64459405b8c8a 0xe4c19a828b052a 0x1e940148023016a))) (q (q (w 0x2341ae81f101ee 0x2ec0588057013a 0x16c03c86b100e2 0x342b3803f032a) (w 0x4c02086c7006a 0x366c00240239216 0x1f8c578885913d2 0x221445488a3114e)) (q (w 0x1ac19080330a4a 0x260c56980510d62 0x19140ca8067006e 0x1b1c004800d0ace) (w 0x246c02e8054800b 0xd4006802f000a 0xa405040058046 0x15c04e809503e2)))) (q (q (q (w 0x8e0098079012e 0x23ea002c00500c9 0xbc006402981be 0x1614980048067) (w 0x12a44df8103118d 0x379c1b081da806b 0x18442b3801f0152 0x6544c181c11246)) (q (w 0x159c01c86111216 0x1c8c01a86c70012 0x1401386610db6 0xde0198035801a) (w 0xdc01a8009002d 0x75c0a7805e802f 0xd400684cd002e 0x198401b86db0e46))) (q (q (w 0x97415f4017800a 0x379c447847108de 0x7c0dc83e51ca6 0x1b403e8e54806b) (w 0x20ec1c988bd00f6 0x4040298df91d16 0x18446380090ace 0x1400680270052)) (q (w 0xa60198027802e 0x223c4d28f490611 0xed400080731aae 0xce00986db00c2) (w 0x4c49680931289 0x24bc5fa8034806f 0x1b1c2b381010032 0xca00cc0370c22)))))) (q (q (q (q (q (w 0x5c01380290042 0x29a010c00d000a 0x2414535810d0182 0x64010832116a2) (w 0x9c01480330012 0x340028017076a 0x1e403d80bc8043 0x2fd4190890514d6)) (q (w 0x2401b80190042 0xed401380290066 0x342b38005002e 0x360668005923e) (w 0x41a00bc2750d85 0x1604001401981b2 0x68c1944003800a 0x249448e80050aee))) (q (q (w 0x9e06980048043 0x2e0419585d913fd 0xb02014c975134a 0x1eb41df87a905a6) (w 0x21248728d93179a 0xa43ec888f1022 0x40401c85ab0372 0x15b424786c70736)) (q (w 0xa601089950ad6 0x277c8c58d9f0331 0x7f424b832b0f82 0x123c08085ab0d22) (w 0x258486a90e28067 0x11044b989a502d6 0x31407f87d90fb6 0x370c37c83c30196)))) (q (q (q (w 0xdf4363848f056e 0x35c401e8046806b 0xd843b58af1172e 0x25843d288a91146) (w 0xde1be86c700a2 0x35c201fc98f0271 0x357c39883e309c6 0x10624780ff01f6)) (q (w 0xfc7c680591abd 0x1d8c01e8d5e807f 0x3f1c8f5816b17c6 0x42dc020803f0ada) (w 0x2b4c247839d072e 0xe4010837d0d8e 0xfe2c08044807b 0x2447d80291245))) (q (q (w 0x32fc00b84fd1236 0xfc013871b04ea 0x5e03280050042 0xca007c00f0009) (w 0x157c2b588b30c5a 0x246c49189950df2 0x5c002871b0012 0x8408080390d8e)) (q (w 0x3c02580270736 0x19447d8021099a 0x142c089c2801f 0x48c050800a8053) (w 0x1cec05f81650836 0xddc24183110046 0xd42af88b30346 0x1c569803d006e))))) (q (q (q (q (w 0xa43638039002e 0x246c1be871b146a 0x3c358800505ba 0x1e49280650042) (w 0x19845c182250031 0x247427b8009000e 0x2e4638013000a 0x2e146ab910f0399)) (q (w 0x1f6c4d2897b13fe 0x1c30886c70fb2 0x5e0898004801f 0x41bc08284450049) (w 0x1b1c32085ab20ee 0x42200cc0070c22 0x22a41ae84e90f92 0x41dc811801d07ea))) (q (q (w 0x13dc0038321065e 0x861cd8017000a 0x1c00e83610031 0x3c85589230736) (w 0x24003839b0042 0x3401c88fb002e 0x240c0278944801b 0xe12007c013000e)) (q (w 0x2443e0878d1b4a 0x19243238c6d172e 0x32c45488369019a 0x396c33080050736) (w 0x6600382b90c22 0xfd41ae81c30099 0x41dc27785770a8e 0x184400c89050c82)))) (q (q (q (w 0x1c00682b9001e 0x1b1c00284f70012 0x222005c00b002e 0x13dc0058f5d044a) (w 0x1c33080050012 0x28c4485891d0026 0xac003400b800a 0x2e005891c801b)) (q (w 0x16fc404801b0e51 0x259c2398d1519ce 0x228415e8dcf0f92 0x43dc81381051152) (w 0x1b1c00285810736 0x16ac32080a90c22 0x2c003907707fa 0xd740b985c2801f))) (q (q (w 0x3541ef80570386 0x1c403484cb0d52 0x1427e80070a9a 0xe40168927002f) (w 0x6e017800a8033 0x2f340ed86491521 0x15b41cd800706c2 0x8600589950ad6)) (q (w 0x32c407082ed03b5 0x4cc2b6856b0042 0x3c4978c6f132a 0x2c26681010072) (w 0x23ec3638009000e 0x3e00c801b004e 0xc7c53d84cf0f95 0x7c508888f112a)))))))) (q (q (q (q (w 0x1b1c0058d45003a 0x662d580070c82 0x3c00180171225 0x5e002803b0026) (w 0x30c12e82610a8d 0x123c32081b9087a 0x10c30885ab0032 0x1b1c0058913121a)) (q (w 0x140088013000e 0x1c7c08c40118006 0x4447c8903120a 0x16040018009002e) (w 0x4c0078007000a 0xe00780028023 0x355c6cc80831f8d 0x6e46688873073e))) (q (q (w 0x7f45fa8c450b56 0x418486110c82 0x1b1c008800f0016 0x600980070006) (w 0x3c489800d1229 0x4c00480030022 0x7f401886ce801b 0x40400389450c82)) (q (w 0x248a00bc0130016 0x1c7c00b81af07ba 0xc0048001001a 0x60028011000e) (w 0x1c7c48281190029 0x447c89030012 0x1c0028581001e 0x12000c0130016)))) (q (q (q (w 0x212001c00b007e 0x22841ae89671d36 0xcd41c99023003a 0x19048378c8d03ea) (w 0x184400086b100f2 0x4c4908003000e 0x455a005c0091246 0x1438f810d0756)) (q (w 0x2c48580010d62 0x1438f80dc801b 0x1ac400480070cc2 0x16009800d0002) (w 0x2640e1804901dd 0x33446a2835d010a 0x184400680010c82 0x1c00580051226))) (q (w 0x1448a80130006 0x90016 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h92 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,Z953,(R (R Z1788 u33 33) u36 36),Z2680⟩,⟨⟨Z289,Z3837,Z289,Z289⟩,(R u21 Z1133 21),Z2053,Z2908⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1293,(R u124 Z2265 124),(R u63 Z3227 63)⟩,⟨(R u79 Z770 79),Z1539,Z2435,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),(R u37 Z1907 37),(R Z2777 u53 53)⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,Z1182,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z554,(R (R Z4106 u36 36) u100 100),Z554,Z554⟩,Z1355,Z2329,Z3310⟩,⟨(R u79 (R u78 Z806 78) 79),(R u63 Z1571 63),Z2484,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1037 u92 92),Z1957,(R u63 Z2811 63)⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,Z1205,Z2158,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨(R Z612 u92 92),Z4137,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1449 21),(R u78 Z2359 78),Z3337⟩,⟨Z823,(R (R Z1629 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3810,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2859⟩,⟨⟨Z495,Z4024,Z495,Z495⟩,Z1227,Z2205,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u78 Z706 78),Z1504,Z2383,Z3432⟩,⟨Z924,Z1729,(R (R Z2619 u52 52) u59 59),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z959 u17 17),(R (R Z1813 u97 97) u100 100),(R u124 Z2688 124)⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,Z1154,(R Z2062 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R Z538 u15 15),Z4063,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u79 Z774 79),(R u78 Z1543 78),Z2450,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u37 Z1911 37),Z2792⟩,⟨⟨(R u1 Z421 1),Z3886,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,Z2117,(R u121 Z2944 121)⟩,⟨⟨Z558,Z4114,Z558,Z558⟩,(R (R Z1365 u28 28) u59 59),Z2340,Z3319⟩,⟨(R u79 Z810 79),Z1584,Z2488,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u37 Z1961 37),(R u63 Z2815 63)⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,Z1215,(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R Z616 u92 92),Z4146,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1470,Z2366,Z3352⟩,⟨Z897,Z1641,Z2583,Z3579⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,(R u85 Z1104 85),Z2011,Z2875⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R u57 Z1242 57),Z2218,(R Z3183 u58 58)⟩,⟨(R u78 Z718 78),Z1515,(R u63 Z2390 63),Z3437⟩,⟨Z928,Z1755,Z2636,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u37 Z1879 37),Z2764⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z543 79),Z4070,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1319,(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨Z794,Z1548,(R (R Z2461 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),Z2797⟩,⟨⟨(R u65 Z440 65),Z3903,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1195,(R (R Z2140 u44 44) u58 58),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z570,Z4120,Z570,Z570⟩,Z1385,Z2350,Z3325⟩,⟨(R u78 Z814 78),(R u79 Z1596 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3782,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u63 Z2826 63)⟩,⟨⟨(R Z480 u14 14),Z3933,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1219,Z2188,(R u57 Z3124 57)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1484 85),(R u78 Z2370 78),Z3378⟩,⟨Z901,Z1652,(R Z2591 u122 122),Z3608⟩⟩,⟨⟨⟨Z184,Z3827,Z184,Z184⟩,(R u85 Z1108 85),Z2031,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u78 Z503 78),Z4040,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1256 u17 17),Z2222,Z3188⟩,⟨(R u78 Z722 78),Z1527,Z2409,Z3446⟩,⟨(R Z932 u81 81),(R (R Z1760 u97 97) u100 100),Z2643,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u101 Z1895 101),Z2768⟩,⟨⟨Z385,Z3878,Z385,Z385⟩,(R u85 Z1169 85),(R u57 Z2083 57),(R u121 Z2936 121)⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3306⟩,⟨(R (R Z798 u14 14) u15 15),Z1558,Z2474,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u101 Z1938 101),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z447 65),Z3909,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2144,(R u124 Z3095 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4126,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1391 u92 92),(R Z2354 u14 14),Z3331⟩,⟨(R u78 Z818 78),Z1609,Z2551,Z3568⟩⟩,⟨⟨⟨Z149,Z3787,Z149,Z149⟩,Z1076,(R u101 Z1988 101),Z2842⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,Z1223,(R (R Z2195 u44 44) u59 59),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z656 79),(R u85 Z1493 85),(R u78 Z2374 78),Z3417⟩,⟨Z920,Z1656,Z2613,Z3614⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z3831,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1128,Z2046,Z2894⟩,⟨⟨Z515,Z4050,Z515,Z515⟩,(R u121 Z1274 121),Z2256,(R Z3206 u122 122)⟩,⟨(R u79 Z756 79),Z1533,(R u79 Z2417 79),Z3475⟩,⟨Z943,Z1783,Z2674,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,Z1808,(R u124 Z2682 124)⟩,⟨⟨(R u78 Z290 78),Z3840,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1140 21),Z2057,Z2909⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,Z1294,(R u124 Z2268 124),(R u63 Z3231 63)⟩,⟨(R u79 Z771 79),(R u78 Z1540 78),Z2437,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u81 81),(R u37 Z1908 37),(R Z2778 u53 53)⟩,⟨⟨Z404,Z3883,Z404,Z404⟩,Z1187,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z555 79),(R (R Z4107 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1358,Z2330,(R Z3314 u127 127)⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1574 u15 15),Z2485,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z1958,Z2812⟩,⟨⟨Z462,Z3924,Z462,Z462⟩,Z1206,(R Z2164 u122 122),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,(R u21 Z1452 21),Z2361,Z3339⟩,⟨Z883,(R (R Z1631 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z2862⟩,⟨⟨(R u78 Z496 78),Z4025,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1230,Z2211,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u78 Z709 78),Z1507,(R u63 Z2385 63),Z3433⟩,⟨Z925,Z1732,Z2630,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z960 u17 17),(R (R Z1814 u97 97) u100 100),(R u124 Z2691 124)⟩,⟨⟨(R u79 Z334 79),Z3866,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),(R Z2063 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z539 79),(R (R Z4067 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2281 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u79 Z775 79),Z1544,(R (R Z2456 u44 44) u64 64),Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u37 Z1913 37),Z2793⟩,⟨⟨Z429,Z3895,Z429,Z429⟩,Z1191,Z2124,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,(R (R Z1366 u28 28) u59 59),Z2341,Z3321⟩,⟨(R u79 Z811 79),(R u79 Z1585 79),(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),(R u37 Z1969 37),Z2816⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1216,(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z617 u92 92),Z4150,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1475 85),Z2367,Z3353⟩,⟨Z898,Z1642,Z2586,Z3591⟩⟩,⟨⟨⟨Z178,Z3824,Z178,Z178⟩,(R u85 Z1105 85),Z2019,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z500,Z4035,Z500,Z500⟩,(R u57 Z1245 57),Z2219,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u78 Z719 78),Z1518,(R u63 Z2394 63),Z3439⟩,⟨Z929,Z1756,Z2639,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2765⟩,⟨⟨(R Z349 u69 69),Z3875,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z544 79),Z4071,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),(R u124 Z3303 124)⟩,⟨Z795,Z1553,Z2462,Z3514⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),Z2798⟩,⟨⟨(R u65 Z441 65),(R (R Z3906 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1196,(R (R Z2141 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z576,Z4122,Z576,Z576⟩,(R Z1388 u92 92),(R Z2351 u14 14),Z3326⟩,⟨(R u78 Z815 78),(R Z1601 u127 127),Z2541,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R Z2829 u53 53)⟩,⟨⟨(R Z481 u14 14),Z3936,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1220,(R (R Z2191 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1487 85),(R u78 Z2371 78),Z3403⟩,⟨Z903,(R Z1653 u92 92),(R Z2593 u122 122),Z3610⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3828,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1109 85),(R Z2033 u36 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u78 Z504 78),Z4041,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u121 Z1265 121),Z2250,Z3193⟩,⟨(R u78 Z723 78),(R u78 Z1529 78),(R u79 Z2412 79),Z3470⟩,⟨(R Z934 u81 81),(R (R Z1761 u97 97) u100 100),Z2644,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2770⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z548,(R (R Z4103 u36 36) u100 100),Z548,Z548⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),(R u124 Z3307 124)⟩,⟨(R (R Z801 u14 14) u15 15),(R u63 Z1560 63),Z2480,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R u101 Z1939 101),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z449 65),Z3910,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,Z2145,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4129,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1392 u92 92),(R Z2355 u14 14),Z3333⟩,⟨(R u78 Z819 78),Z1614,Z2560,Z3569⟩⟩,⟨⟨⟨Z152,Z3789,Z152,Z152⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2851⟩,⟨⟨Z489,Z4019,Z489,Z489⟩,Z1224,Z2198,Z3158⟩,⟨(R u78 Z698 78),Z1496,(R u78 Z2375 78),Z3427⟩,⟨Z921,(R Z1657 u92 92),(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3832,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1129,Z2047,Z2900⟩,⟨⟨Z516,(R (R Z4053 u36 36) u100 100),Z516,Z516⟩,(R u121 Z1277 121),(R u124 Z2259 124),(R Z3207 u122 122)⟩,⟨(R u79 Z760 79),(R u78 Z1536 78),(R u79 Z2421 79),Z3488⟩,⟨Z944,Z1784,(R u124 Z2675 124),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3670,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z956,Z1809,(R u124 Z2684 124)⟩,⟨⟨(R Z296 u69 69),Z3841,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),(R Z2058 u100 100),Z2910⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1296,(R Z2271 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u79 Z772 79),Z1541,Z2439,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u37 Z1909 37),Z2790⟩,⟨⟨Z405,Z3884,Z405,Z405⟩,Z1188,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z556 79),(R (R Z4110 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1363 u28 28) u59 59),Z2332,Z3317⟩,⟨(R u79 Z808 79),Z1580,Z2486,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),(R u37 Z1959 37),Z2813⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,Z1213,(R Z2166 u122 122),Z3105⟩,⟨⟨(R Z614 u92 92),Z4141,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u21 Z1456 21),(R u78 Z2362 78),Z3341⟩,⟨Z894,(R (R Z1632 u28 28) u64 64),Z2579,Z3577⟩⟩,⟨⟨⟨Z172,Z3817,Z172,Z172⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z2863⟩,⟨⟨(R u78 Z497 78),Z4026,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1235,Z2214,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u78 Z715 78),Z1511,Z2387,Z3434⟩,⟨Z926,(R (R Z1734 u33 33) u36 36),Z2632,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3694,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z962 u17 17),(R u37 Z1873 37),(R Z2696 u100 100)⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),Z2064,(R u57 Z2925 57)⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u79 Z776 79),(R u78 Z1545 78),(R (R Z2458 u44 44) u64 64),Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R u101 Z1932 101),Z2794⟩,⟨⟨(R u65 Z434 65),Z3900,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,Z2135,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,Z1378,Z2343,Z3322⟩,⟨(R u79 Z812 79),(R u79 Z1587 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R u63 Z2823 63)⟩,⟨⟨Z475,Z3931,Z475,Z475⟩,Z1217,Z2170,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4152,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u85 Z1481 85),(R u78 Z2368 78),Z3357⟩,⟨Z899,Z1647,(R Z2588 u122 122),Z3598⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,(R u85 Z1106 85),Z2025,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z501,(R (R Z4038 u36 36) u100 100),Z501,Z501⟩,(R u57 Z1248 57),Z2220,Z3186⟩,⟨(R u78 Z720 78),(R Z1521 u14 14),(R u63 Z2399 63),Z3441⟩,⟨(R Z930 u81 81),Z1757,Z2641,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u101 Z1889 101),Z2766⟩,⟨⟨Z371,Z3876,Z371,Z371⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z545 79),Z4072,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2310 101),Z3304⟩,⟨Z796,Z1554,Z2467,Z3515⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),Z2799⟩,⟨⟨(R u65 Z443 65),Z3907,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,(R Z2142 u58 58),(R u121 Z3040 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4124,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1389 u92 92),(R Z2352 u14 14),Z3327⟩,⟨(R u78 Z816 78),Z1606,Z2547,Z3564⟩⟩,⟨⟨⟨Z139,Z3784,Z139,Z139⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z2838⟩,⟨⟨(R Z484 u14 14),Z3938,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1221,(R (R Z2193 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1488 85),Z2372,Z3410⟩,⟨(R Z904 u17 17),(R Z1654 u92 92),Z2594,Z3612⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3829,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1111 85),(R Z2034 u36 36),Z2887⟩,⟨⟨Z505,Z4042,Z505,Z505⟩,(R u121 Z1268 121),(R u124 Z2252 124),Z3198⟩,⟨(R u79 Z751 79),Z1530,Z2413,Z3472⟩,⟨Z936,Z1765,Z2645,Z3645⟩⟩⟩,⟨⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z982,Z1905,Z2771⟩,⟨⟨Z400,Z3880,Z400,Z400⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z550 79),(R (R Z4104 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1341,(R u101 Z2322 101),(R u124 Z3308 124)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u63 Z1562 63),Z2482,Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u101 Z1940 101),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z450 65),Z3911,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2154,(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z598,Z4133,Z598,Z598⟩,Z1393,Z2356,Z3334⟩,⟨Z820,(R Z1627 u28 28),(R (R Z2562 u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨Z155,Z3791,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u78 Z491 78),(R (R Z4022 u36 36) u100 100),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1225,Z2200,Z3166⟩,⟨(R u78 Z699 78),Z1500,Z2376,Z3428⟩,⟨Z922,(R Z1658 u92 92),(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3833,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1130 21),Z2051,Z2906⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,(R Z1282 u81 81),(R u124 Z2261 124),(R Z3209 u122 122)⟩,⟨(R u79 Z761 79),Z1537,(R u79 Z2426 79),Z3491⟩,⟨Z945,Z1785,Z2677,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z957 u17 17),Z1811,Z2686⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1144 21),(R Z2060 u100 100),Z2911⟩,⟨⟨(R Z533 u15 15),Z4061,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1305,Z2276,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u79 Z773 79),(R u78 Z1542 78),Z2444,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z990,(R u37 Z1910 37),Z2791⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,(R Z2112 u97 97),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z557 79),(R (R Z4112 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1364 u28 28) u59 59),Z2335,Z3318⟩,⟨(R u79 Z809 79),(R u79 Z1582 79),Z2487,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u37 Z1960 37),(R u63 Z2814 63)⟩,⟨⟨Z469,(R (R Z3928 u36 36) u100 100),Z469,Z469⟩,Z1214,(R Z2167 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z615 u92 92),Z4144,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1458 21),(R u78 Z2365 78),Z3351⟩,⟨Z896,Z1634,Z2580,Z3578⟩⟩,⟨⟨⟨Z173,Z3820,Z173,Z173⟩,(R u85 Z1103 85),Z2009,Z2869⟩,⟨⟨(R u78 Z498 78),Z4030,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u57 Z1239 57),Z2217,(R Z3182 u64 64)⟩,⟨(R u78 Z716 78),Z1513,(R u63 Z2388 63),Z3436⟩,⟨Z927,(R (R Z1735 u33 33) u36 36),Z2633,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z967,(R u37 Z1875 37),Z2753⟩,⟨⟨(R u79 Z343 79),Z3873,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),(R u124 Z3301 124)⟩,⟨Z777,(R u78 Z1546 78),(R (R Z2460 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1010 u28 28),(R u101 Z1933 101),Z2796⟩,⟨⟨(R u65 Z437 65),Z3902,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R (R Z2138 u44 44) u58 58),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z567,Z4117,Z567,Z567⟩,Z1381,Z2346,Z3323⟩,⟨(R u79 Z813 79),(R u79 Z1591 79),(R u121 Z2516 121),Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1971 37),(R u63 Z2824 63)⟩,⟨⟨Z479,Z3932,Z479,Z479⟩,Z1218,Z2181,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2369,Z3359⟩,⟨Z900,Z1648,(R Z2589 u122 122),Z3603⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,(R u85 Z1107 85),Z2026,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z502 78),Z4039,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u57 Z1251 57),Z2221,Z3187⟩,⟨(R u78 Z721 78),(R Z1525 u14 14),(R Z2404 u15 15),Z3443⟩,⟨(R Z931 u81 81),Z1758,Z2642,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 Z1891 101),Z2767⟩,⟨⟨Z382,Z3877,Z382,Z382⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2316 101),Z3305⟩,⟨Z797,(R u63 Z1557 63),Z2473,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R Z2800 u117 117)⟩,⟨⟨(R u65 Z446 65),Z3908,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R (R Z2143 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4125,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1390 u92 92),(R Z2353 u14 14),Z3328⟩,⟨(R u78 Z817 78),Z1608,Z2548,Z3566⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),Z2839⟩,⟨⟨(R u78 Z486 78),Z4017,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1222,(R (R Z2194 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨(R u78 Z651 78),(R u85 Z1490 85),(R u78 Z2373 78),Z3412⟩,⟨(R Z906 u17 17),(R Z1655 u92 92),Z2606,Z3613⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3830,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1112 85),Z2045,Z2888⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R u121 Z1271 121),(R u124 Z2255 124),(R Z3205 u122 122)⟩,⟨(R u79 Z753 79),(R u78 Z1532 78),(R u79 Z2415 79),Z3473⟩,⟨Z941,Z1782,Z2646,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z983 u81 81),(R u37 Z1906 37),(R Z2776 u53 53)⟩,⟨⟨Z401,Z3881,Z401,Z401⟩,Z1180,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z551 79),(R (R Z4105 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1352,Z2325,(R u124 Z3309 124)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u63 Z1566 63),Z2483,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1036 u92 92),(R u101 Z1941 101),Z2806⟩,⟨⟨Z455,Z3914,Z455,Z455⟩,Z1203,Z2156,(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨Z604,Z4134,Z604,Z604⟩,Z1447,Z2358,Z3335⟩,⟨Z822,(R (R Z1628 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨Z158,Z3792,Z158,Z158⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u78 Z492 78),Z4023,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1226,Z2201,Z3178⟩,⟨(R u78 Z702 78),Z1501,Z2382,Z3430⟩,⟨Z923,Z1712,(R (R Z2618 u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3835,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1131 21),Z2052,Z2907⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,Z1288,Z2262,(R Z3210 u122 122)⟩,⟨(R u79 Z762 79),(R u78 Z1538 78),(R Z2429 u127 127),Z3495⟩,⟨Z946,(R (R Z1787 u33 33) u36 36),(R u124 Z2678 124),Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
