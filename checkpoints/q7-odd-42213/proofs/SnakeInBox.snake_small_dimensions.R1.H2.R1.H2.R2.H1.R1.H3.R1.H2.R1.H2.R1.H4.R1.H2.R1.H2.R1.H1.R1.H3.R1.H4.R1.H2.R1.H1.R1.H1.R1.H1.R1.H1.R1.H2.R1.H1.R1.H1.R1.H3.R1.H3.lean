import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2549785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597470) (lf 57349) (lf 57349)) (lf 1925307) (lf 5436465223) (lf 679987)) (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 1531274456545656852) (lf 3383707)) (node (node (lf 963870385950048390) (lf 15772336214) (lf 963870385950048390) (lf 963870385950048390)) (lf 4362592303) (lf 1585320401457348688) (lf 3350935)) (node (lf 55528894275589) (lf 56629748359175) (lf 9150634525732254580904) (lf 3359079))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 1712209) (lf 3080313)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 1794139) (lf 3490077)) (node (node (lf 14631002258) (lf 15435915366) (lf 14631002258) (lf 14631002258)) (lf 11806208975238779502624) (lf 6913040483) (lf 3375433)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 13429720636300764741676) (lf 3375473))) (node (node (node (lf 1543577607) (lf 2064547) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 101553901283135817486237712) (lf 210014909087806)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 12282282134) (lf 6241820749) (lf 3424553)) (node (lf 86441664369572614550798350) (lf 9445602264933595480224) (lf 1612349146651181094) (lf 3277139)) (node (lf 8486322024707295297670) (lf 1044945627757707400) (lf 7449927727) (lf 3187075))) (node (node (node (lf 1122313) (lf 16912810024) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 30238650327059) (lf 131954818023496) (lf 30238650327059) (lf 30238650327059)) (lf 4094074925) (lf 6510338079) (lf 3391797)) (node (lf 123708011454609) (lf 46734412128261) (lf 132506789404873) (lf 3408225)) (node (lf 8560081976655523119240) (lf 1925339) (lf 132507192107217) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 15033171998) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 7449731143) (lf 2040021)) (node (node (lf 13490266249) (lf 117659958689846) (lf 13490266249) (lf 13490266249)) (lf 8855301943827497320592) (lf 52232641470487) (lf 3522833)) (node (node (lf 10805747849) (lf 125359358771296) (lf 10805747849) (lf 10805747849)) (lf 4228341791) (lf 1585320401457250336) (lf 3506497)) (node (lf 95119098552453) (lf 98531217785703672605851654) (lf 909419) (lf 3506535))) (node (node (node (lf 78582687194285503361908741) (lf 14227767331) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 62128917192783) (lf 17181909224)) (node (node (lf 88520417992841) (lf 12885778496) (lf 88520417992841) (lf 88520417992841)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 3522847)) (node (node (lf 6241345549) (lf 16913317990) (lf 6241345549) (lf 6241345549)) (lf 1441187619047604256) (lf 55531981545509) (lf 3490121)) (node (lf 88858040197222780681601030) (lf 12101424440460528091144) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 2617434119) (lf 11274838056) (lf 2617434119) (lf 2617434119)) (lf 16040452239) (lf 132506252353743) (lf 141304224751857)) (node (node (lf 5704425491) (lf 16107044931) (lf 5704425491) (lf 5704425491)) (lf 8254906427) (lf 139103322218709) (lf 3162411)) (node (lf 4362346527) (lf 581699) (lf 128108608413863) (lf 3473749)) (node (lf 26940786647049) (lf 745551) (lf 131407143362735) (lf 3383707))) (node (node (node (lf 40133315338245) (lf 13087703092) (lf 40133315338245) (lf 40133315338245)) (lf 62126769446929) (lf 6107619411) (lf 3252619)) (node (node (lf 47830836371463) (lf 123159530176596) (lf 47830836371463) (lf 47830836371463)) (lf 139101174472885) (lf 6376054863) (lf 3522869)) (node (lf 417827) (lf 117111747322053) (lf 128108608430249) (lf 3514795)) (node (lf 385069) (lf 6241787981) (lf 132507057660081) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 1925150) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14027448519) (lf 2072757)) (node (node (lf 5167521805) (lf 12214689846) (lf 5167521805) (lf 5167521805)) (lf 3959873587) (lf 1540278906820018198) (lf 3211543)) (node (node (lf 10067542152) (lf 131956428636256) (lf 10067542152) (lf 10067542152)) (lf 4228243487) (lf 141302345490593) (lf 3227973)) (node (lf 125905424130181) (lf 127008023060679) (lf 1958123) (lf 3244397))) (node (node (node (lf 13221568645) (lf 15302156388) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 62127843418185) (lf 141304224522429)) (node (node (lf 7674638256168252833928) (lf 16913006656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 122060556427418) (lf 3326245)) (node (node (lf 6241624097) (lf 16644923512) (lf 6241624097) (lf 6241624097)) (lf 106115691323553) (lf 1603336999258325028) (lf 3244363)) (node (lf 127005338443943) (lf 1477224663142137864) (lf 9298226494919463764140) (lf 3252619))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 132506252353741) (lf 141304224686273)) (node (node (lf 5704687637) (lf 2064451) (lf 5704687637) (lf 5704687637)) (lf 104466222637210) (lf 1826911) (lf 3326251)) (node (lf 53330676293663) (lf 1630403) (lf 1071984270166769830) (lf 3408215)) (node (lf 1333091880732491784) (lf 1695949) (lf 1974385) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 123157382692916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030849705) (lf 1744981) (lf 3326211)) (node (node (lf 10256777031044682629126) (lf 15772319828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564735) (lf 123710025162959) (lf 3473719)) (node (lf 1351717) (lf 7822338331541218279556) (lf 136904835899561) (lf 3309923)) (node (lf 1433773) (lf 7315628109) (lf 9445818464107209818288) (lf 131951059927056)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 16040714439) (lf 2039929)) (node (node (lf 25840603766799) (lf 16912924726) (lf 25840603766799) (lf 25840603766799)) (lf 29140480991253) (lf 122060220711062) (lf 3326231)) (node (node (lf 3959676955) (lf 15772450916) (lf 3959676955) (lf 3959676955)) (lf 105565935583406) (lf 1013431976714698912) (lf 3211591)) (node (lf 30239724216359) (lf 118211393151111) (lf 62129722466349) (lf 3244399))) (node (node (node (lf 13221666949) (lf 16107462768) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 53331750363153) (lf 8255299647)) (node (node (lf 5570224147) (lf 14362001475) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 6241869909) (lf 3309863)) (node (node (lf 10478164998020239884300) (lf 16913399920) (lf 10478164998020239884300) (lf 10478164998020239884300)) (lf 141300197630113) (lf 61029808365639) (lf 3359055)) (node (lf 100617059360903) (lf 128107132035209) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 11208417415) (lf 11275165736) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 132505178546321) (lf 141303956119745)) (node (node (lf 12147925125) (lf 123158724870216) (lf 12147925125) (lf 12147925125)) (lf 4094124085) (lf 6510338135) (lf 3178801)) (node (lf 53330676293649) (lf 55531042054213) (lf 132506789404901) (lf 3539287)) (node (lf 128104984289445) (lf 1695939) (lf 1657386792662171696) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 15772057652) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 1531274456545771588) (lf 3449251)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 35738356211759) (lf 53332690051153) (lf 3391803)) (node (lf 55528894308389) (lf 47834058006599) (lf 132506789159081) (lf 3424613)) (node (lf 1433763) (lf 14832738501) (lf 1007699) (lf 11274616862))))) (node (node (node (node (node (lf 155653) (lf 13422362654) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 11342585993) (lf 13087719478) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 121510330671253) (lf 3178761)) (node (node (lf 10805764245) (lf 131955757547606) (lf 10805764245) (lf 10805764245)) (lf 4362592287) (lf 12986944728738600452128) (lf 3375425)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 9150666052578913616040) (lf 3408231))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 53331750412361) (lf 3080313)) (node (node (lf 82209907356971112272592904) (lf 123158187999296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1387137825643986964) (lf 6376104027) (lf 3522845)) (node (node (lf 14631256219) (lf 15772467302) (lf 14631256219) (lf 14631256219)) (lf 1441187619047702576) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 56627600613383) (lf 1646665) (lf 139104396091621) (lf 3408241))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 101553901350691461298487312) (lf 210014908956734)) (node (node (lf 84672462880915) (lf 1925187) (lf 84672462880915) (lf 84672462880915)) (lf 104465886920854) (lf 123709890978005) (lf 3457321)) (node (lf 86441664369572614550765582) (lf 1153027620231053472) (lf 1612345298024710182) (lf 3375445)) (node (lf 1384489) (lf 1044949476249747592) (lf 7449731119) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 100067638165556) (lf 22541129293831) (lf 22541129293831)) (lf 35737416572945) (lf 5839167571) (lf 3187075)) (node (node (lf 47830836371475) (lf 136352864600136) (lf 47830836371475) (lf 47830836371475)) (lf 106115557187765) (lf 6376087639) (lf 3424565)) (node (lf 123158188531856) (lf 55531042021381) (lf 132506789404841) (lf 3440993)) (node (lf 1044928033423917192) (lf 1053962173398220994) (lf 141303419363505) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 15301640222) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 5302181903) (lf 2039989)) (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691421747) (lf 52232641372183) (lf 3424531)) (node (node (lf 87970997764232) (lf 126458870415456) (lf 87970997764232) (lf 87970997764232)) (lf 34638307647519) (lf 1585320401323032608) (lf 3522881)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 876643) (lf 3539303))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 53331750412305) (lf 1007707)) (node (node (lf 6493974569610265067656) (lf 15772155968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 14967087323) (lf 3178789)) (node (node (lf 6241624091) (lf 16107044971) (lf 6241624091) (lf 6241624091)) (lf 1441187618913386528) (lf 59930162274341) (lf 3539273)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 4764917767) (lf 13087604776) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 123709085573265) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 16107724912) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3195179)) (node (lf 6509830175) (lf 680003) (lf 131407143297191) (lf 3490133)) (node (lf 1333091880732508196) (lf 876623) (lf 1080995317913796814) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 91880723694654925561987088) (lf 5839151123) (lf 3260675)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472877) (lf 6376054815) (lf 3359031)) (node (lf 811043) (lf 112713432342661) (lf 132506789388489) (lf 3539297)) (node (lf 876591) (lf 7315529805) (lf 9445818464107210014928) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 16107044894) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 14966989007) (lf 1876181)) (node (node (lf 112711552868493) (lf 15772074038) (lf 112711552868493) (lf 112711552868493)) (lf 3691405331) (lf 1540282755446259734) (lf 3227927)) (node (node (lf 10738647176) (lf 136354475212896) (lf 10738647176) (lf 10738647176)) (lf 96111964126363120197550110) (lf 123709890896033) (lf 3293509)) (node (lf 6641602578041397330052) (lf 118210990497927) (lf 1941613) (lf 3309933))) (node (node (node (lf 10000375941) (lf 15436374118) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 62128917192781) (lf 16980353213)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 1396149973036711958) (lf 1810525) (lf 3162407)) (node (node (lf 6241624085) (lf 2064491) (lf 6241624085) (lf 6241624085)) (lf 141300197744817) (lf 1603340847750348836) (lf 3260747)) (node (lf 100616656707719) (lf 114912455614661) (lf 1957999) (lf 3375481))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 123709085556881) (lf 141304224555201)) (node (node (lf 46732801122309) (lf 2064579) (lf 46732801122309) (lf 46732801122309)) (lf 1548349) (lf 53332690034775) (lf 3440941)) (node (lf 4362346513) (lf 1613893) (lf 127558852591782) (lf 3424599)) (node (lf 97318121824421) (lf 1679555) (lf 62129856946225) (lf 3539327))) (node (node (node (lf 9731907719) (lf 125356405981236) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 51132995625029) (lf 3350935)) (node (node (lf 12282159251) (lf 131955623329876) (lf 12282159251) (lf 12282159251)) (lf 35738356244535) (lf 123160269373646) (lf 3506487)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 128108474212521) (lf 3342691)) (node (lf 1417379) (lf 14027432133) (lf 9445818464106941382832) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 16040845519) (lf 3080313)) (node (node (lf 43432789811215) (lf 13087801408) (lf 43432789811215) (lf 43432789811215)) (lf 33538661720085) (lf 14899929238) (lf 3277083)) (node (node (lf 6107160603) (lf 131956697071716) (lf 6107160603) (lf 6107160603)) (lf 105015844192430) (lf 1153045214564941984) (lf 3227975)) (node (lf 25841275035655) (lf 127008023044231) (lf 13429734148749317144652) (lf 3285391))) (node (node (node (lf 13221798021) (lf 16643981347) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 62127843385361) (lf 8255168575)) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104465886920854) (lf 53332555767885) (lf 3326247)) (node (node (lf 18144022454295) (lf 16913465464) (lf 18144022454295) (lf 18144022454295)) (lf 869299194305052832) (lf 56631493189671) (lf 3178833)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 7584211023) (lf 3473785))) (node (node (node (lf 13355901063) (lf 15771959336) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 132506252353681) (lf 141303419248833)) (node (node (lf 14295408773) (lf 125357748158536) (lf 14295408773) (lf 14295408773)) (lf 35738221977645) (lf 53332690001951) (lf 3227955)) (node (lf 12953329809) (lf 46734143692805) (lf 128108608659657) (lf 3359067)) (node (lf 128104984289417) (lf 1794255) (lf 1657386792661942320) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 106114751766673) (lf 1531274456545771540) (lf 3482023)) (node (node (lf 14429905047) (lf 125358687682646) (lf 14429905047) (lf 14429905047)) (lf 35738356211743) (lf 53332690051105) (lf 3440955)) (node (lf 55528088969221) (lf 56630151028807) (lf 136904835670185) (lf 3457381)) (node (lf 1532079) (lf 15906480325) (lf 1007667) (lf 12080021534))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 7449747535) (lf 2072825)) (node (node (lf 13490069641) (lf 109963377180726) (lf 13490069641) (lf 13490069641)) (lf 132504104607889) (lf 120960574849172) (lf 3211529)) (node (node (lf 10134659209) (lf 136353804124246) (lf 10134659209) (lf 10134659209)) (lf 34638576148511) (lf 1585320401457348640) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1925227) (lf 3424615))) (node (node (node (lf 4630683653) (lf 1597603) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 62127843434569) (lf 3080313)) (node (node (lf 82209907429036952849072136) (lf 125357211287616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 8255152219) (lf 3359007)) (node (node (lf 2214813717) (lf 131956831289446) (lf 2214813717) (lf 2214813717)) (lf 1441187619047702560) (lf 1876069) (lf 3424585)) (node (lf 56628540203047) (lf 40136939708425) (lf 132507057823917) (lf 3441009))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 123709085573321) (lf 210014103650366)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 139103322218715) (lf 3506473)) (node (lf 1318945) (lf 1153027620096835744) (lf 1612349146650951718) (lf 3391829)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 105565196386356) (lf 40133315338247) (lf 40133315338247)) (lf 62126769446953) (lf 6107603027) (lf 3195139)) (node (node (lf 47832446984211) (lf 16913072200) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472891) (lf 52232909938719) (lf 3473717)) (node (lf 303139) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3473761)) (node (lf 1044931881915957384) (lf 1679437) (lf 132507191877809) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 15435874334) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 7449731087) (lf 2072805)) (node (node (lf 1140957189) (lf 125356540198966) (lf 1140957189) (lf 1140957189)) (lf 3959857203) (lf 1540282755446358086) (lf 3490067)) (node (node (lf 87970997764232) (lf 15033262176) (lf 87970997764232) (lf 87970997764232)) (lf 4228309039) (lf 123710025212113) (lf 3547567)) (node (lf 99517145063557) (lf 118211393167559) (lf 1007723) (lf 3178861))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 62127843434513) (lf 1007675)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239992635415) (lf 14832853147) (lf 3227941)) (node (node (lf 4093911061) (lf 16108052592) (lf 4093911061) (lf 4093911061)) (lf 106115691421873) (lf 1603340847750594628) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 1477220814650114056) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 4765048839) (lf 109962437656616) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 123709085556937) (lf 141304224751809)) (node (node (lf 3556941829) (lf 16643981379) (lf 3556941829) (lf 3556941829)) (lf 12819341499) (lf 1008927827197329612) (lf 3244331)) (node (lf 35736342749201) (lf 811075) (lf 130857454854342) (lf 3539285)) (node (lf 1333088032240467976) (lf 876635) (lf 1080995317913600174) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 116560312827956) (lf 40134926016521) (lf 40134926016521)) (lf 91882494649641645491191824) (lf 6107586579) (lf 3293443)) (node (node (lf 47832446984199) (lf 126458065109076) (lf 47832446984199) (lf 47832446984199)) (lf 864795044787683500) (lf 6375989279) (lf 3408183)) (node (lf 1351843) (lf 117111478853765) (lf 132506789388457) (lf 3162467)) (node (lf 876603) (lf 6241755205) (lf 9445818464107210014896) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 16643981342) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 16040730831) (lf 1876149)) (node (node (lf 112161729912964) (lf 131953610063926) (lf 112161729912964) (lf 112161729912964)) (lf 92484965266054652776169490) (lf 122609976533143) (lf 3277079)) (node (node (lf 10738630792) (lf 16913268832) (lf 10738630792) (lf 10738630792)) (lf 106115691405495) (lf 141302345375905) (lf 3342661)) (node (lf 8412526040113556504708) (lf 127007083520135) (lf 62129722662989) (lf 3342701))) (node (node (node (lf 11074117765) (lf 1335403) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 62127843418129) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 53332555817045) (lf 3211559)) (node (node (lf 10478020867438598586380) (lf 2064619) (lf 10478020867438598586380) (lf 10478020867438598586380)) (lf 141300197744801) (lf 1062977070777794724) (lf 3293515)) (node (lf 127005875314855) (lf 114912455614601) (lf 7584211047) (lf 3408249))) (node (node (node (lf 13355786375) (lf 125355600674856) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 132506252353737) (lf 141303956250849)) (node (node (lf 12147925139) (lf 116561655005256) (lf 12147925139) (lf 12147925139)) (lf 35738222026805) (lf 6510338139) (lf 3522861)) (node (lf 6509830161) (lf 46734412161093) (lf 1071984270166769830) (lf 3473751)) (node (lf 92919941079177) (lf 1794253) (lf 62129856716849) (lf 9663922192))) (node (node (node (lf 11342520455) (lf 126455917625396) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 51132995624981) (lf 3391749)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 35738356244511) (lf 122610177982670) (lf 3522871)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 136905372803273) (lf 3375461)) (node (lf 1532077) (lf 15906513101) (lf 9445818463007429755056) (lf 16912613392)))) (node (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 16040714383) (lf 3080313)) (node (node (lf 113261375783055) (lf 109964048269376) (lf 113261375783055) (lf 113261375783055)) (lf 11363464594523139899412) (lf 14430027926) (lf 3375389)) (node (node (lf 10404369013426501148690) (lf 136354743648356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 1153045214564843680) (lf 3293511)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 13429734148749317144620) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 16644333688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 62128917192721) (lf 7449862207)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 12752183462) (lf 6510321749) (lf 3375401)) (node (lf 34636831121431) (lf 1153027620231151792) (lf 61029808136231) (lf 3211601)) (node (lf 6715398561535624495238) (lf 936859236700815496) (lf 7584210991) (lf 3506553))) (node (node (node (lf 13356032135) (lf 131952670539816) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 8855446076609906966728) (lf 1157563659344281824)) (node (node (lf 954862087049461892) (lf 13422649416) (lf 954862087049461892) (lf 954862087049461892)) (lf 4362575925) (lf 6510338127) (lf 3277107)) (node (lf 15100813457) (lf 55530236715013) (lf 128108608659625) (lf 3318163)) (node (lf 792726454291169416) (lf 1925327) (lf 1657386792527724592) (lf 100065222246416))) (node (node (node (lf 11342520453) (lf 136351522422836) (lf 11342520453) (lf 11342520453)) (lf 132504104607917) (lf 1531270608053633044) (lf 3514795)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 4362592311) (lf 53332689952801) (lf 3473723)) (node (lf 29140078338053) (lf 56630687899719) (lf 9150666052579048063176) (lf 3506533)) (node (lf 1925295) (lf 8707854109071898083468) (lf 811091) (lf 12214255646))))) (node (node (node (node (node (lf 1106053) (lf 14362001438) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 6375989319) (lf 2040037)) (node (node (lf 110512261177481) (lf 116560447045686) (lf 110512261177481) (lf 110512261177481)) (lf 8855234388183685070992) (lf 1761367) (lf 3326217)) (node (node (lf 10805764233) (lf 16913186902) (lf 10805764233) (lf 10805764233)) (lf 4228341815) (lf 12986944728738600452128) (lf 3440961)) (node (lf 88255274414894044026257412) (lf 98530627489893313900199942) (lf 893035) (lf 3457383))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 44535523123217) (lf 17249018089)) (node (node (lf 82209907429036952849055752) (lf 126456722931776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387141674136010772) (lf 6376087635) (lf 3440927)) (node (node (lf 6241345557) (lf 136354877866086) (lf 6241345557) (lf 6241345557)) (lf 11806208975238779502624) (lf 59930162520101) (lf 3457353)) (node (lf 56628540137479) (lf 1477224663142154308) (lf 139104396091597) (lf 3457393))) (node (node (node (lf 1543626759) (lf 105564391079976) (lf 1543626759) (lf 1543626759)) (lf 16040583343) (lf 132505178595529) (lf 1720442135247568958)) (node (node (lf 3556941843) (lf 1925315) (lf 3556941843) (lf 3556941843)) (lf 4228358203) (lf 123709890928845) (lf 3522857)) (node (lf 2214846481) (lf 565315) (lf 131407277777095) (lf 3424597)) (node (lf 22542605918217) (lf 647245) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 40134925950983) (lf 12080144436) (lf 40134925950983) (lf 40134925950983)) (lf 62125695639569) (lf 5704933395) (lf 3227907)) (node (node (lf 30238650327047) (lf 117661971955796) (lf 30238650327047) (lf 30238650327047)) (lf 106115557138605) (lf 6376087583) (lf 3506485)) (node (lf 319523) (lf 97926681079912863791333380) (lf 136904835915945) (lf 3490145)) (node (lf 1044931881915941000) (lf 5436448837) (lf 132507057856721) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 876574) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 100949364644900102929432590) (lf 2072789)) (node (node (lf 3020038157) (lf 126456051843126) (lf 3020038157) (lf 3020038157)) (lf 3557187603) (lf 1540282755446358038) (lf 3162391)) (node (node (lf 10738647188) (lf 15772418144) (lf 10738647188) (lf 10738647188)) (lf 4228309023) (lf 123710025113761) (lf 3178821)) (node (lf 125906229469349) (lf 127007486189767) (lf 1941739) (lf 3195245))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 53331750395977) (lf 8255135803)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 14967070875) (lf 3309861)) (node (node (lf 6241394709) (lf 16643981419) (lf 6241394709) (lf 6241394709)) (lf 106115691421857) (lf 1603340847750594596) (lf 3195211)) (node (lf 100617059377319) (lf 1477224663142154248) (lf 8855504637150434525356) (lf 3539315))) (node (node (node (lf 9597689991) (lf 116559507521576) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 132505178579145) (lf 141304224686305)) (node (node (lf 5704425477) (lf 16644595832) (lf 5704425477) (lf 5704425477)) (lf 12685107355) (lf 1135028616763703500) (lf 3309867)) (node (lf 53328528793617) (lf 1614019) (lf 130857454854310) (lf 3359063)) (node (lf 1333091880732508168) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 117659824472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 14227955796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1135011022429913260) (lf 123710025195735) (lf 3424567)) (node (lf 1368227) (lf 125907571875973) (lf 136904835899593) (lf 3228003)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 8892402629997261095088) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 2064414) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 14966972615) (lf 1745077)) (node (node (lf 17043571204103) (lf 136351656640566) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 14899929286) (lf 3293463)) (node (node (lf 2080595987) (lf 15301697636) (lf 2080595987) (lf 2080595987)) (lf 106115691372719) (lf 1153045214564942032) (lf 3162439)) (node (lf 1368103) (lf 127008023109831) (lf 62129722662957) (lf 3211631))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 62128917192777) (lf 8255299679)) (node (node (lf 3422740499) (lf 14228676692) (lf 3422740499) (lf 3422740499)) (lf 1396149973036613654) (lf 6510321755) (lf 3227943)) (node (node (lf 10478164998020239933460) (lf 136355548954736) (lf 10478164998020239933460) (lf 10478164998020239933460)) (lf 106115557105825) (lf 1892455) (lf 3342667)) (node (lf 127004935774343) (lf 128106595147913) (lf 62129856897103) (lf 3424633))) (node (node (node (lf 11208351879) (lf 126455112319016) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 123709085524113) (lf 141303956250817)) (node (node (lf 14295408787) (lf 117661166649416) (lf 14295408787) (lf 14295408787)) (lf 4362575931) (lf 53332690034719) (lf 3457327)) (node (lf 6510092321) (lf 55530505183301) (lf 130857387475110) (lf 3490135)) (node (lf 128104984289447) (lf 1925325) (lf 1657386792662171728) (lf 10939924496))) (node (node (node (lf 13490004103) (lf 12080472116) (lf 13490004103) (lf 13490004103)) (lf 106114751766697) (lf 51132995510293) (lf 3416479)) (node (node (lf 12282159239) (lf 16913170516) (lf 12282159239) (lf 12282159239)) (lf 4362592315) (lf 1843297) (lf 3359035)) (node (lf 29139809902597) (lf 1630279) (lf 136905372803241) (lf 3391845)) (node (lf 1925293) (lf 14027432077) (lf 1007715) (lf 1335326)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 8781650092566125265038) (lf 3080313)) (node (node (lf 113261375774854) (lf 116561118134336) (lf 113261375774854) (lf 113261375774854)) (lf 1387141674136125476) (lf 122060220711062) (lf 3440925)) (node (node (lf 12483518610) (lf 16913301604) (lf 12483518610) (lf 12483518610)) (lf 35738356260913) (lf 1153045214430625952) (lf 3342663)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 13429734148749316948012) (lf 3342703))) (node (node (node (lf 1105927) (lf 2064419) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 101553310987325458780586000) (lf 210014909087838)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 12752183446) (lf 6510321741) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 1153027620231151776) (lf 1612349146651181126) (lf 3342673)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 7449927759) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 136350717116456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 8265082710607389065360) (lf 1157563658807279808)) (node (node (lf 1237015) (lf 15772221512) (lf 1237015) (lf 1237015)) (lf 4362575917) (lf 53332689936415) (lf 3375413)) (node (lf 15101075617) (lf 55531042086981) (lf 136905372803303) (lf 3375457)) (node (lf 1044931881915957412) (lf 1794243) (lf 132507192107241) (lf 105562780467216))) (node (node (node (lf 13490004101) (lf 16912908340) (lf 13490004101) (lf 13490004101)) (lf 106114751733905) (lf 12544200348022960848916) (lf 3547567)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 35738356146207) (lf 53332555735073) (lf 3211583)) (node (lf 55528894341157) (lf 47833655336967) (lf 9150666052579048063144) (lf 3539301)) (node (lf 1532067) (lf 1695823) (lf 811059) (lf 12885426206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f60a482fb0649 0x123a49fc37d0919 0x17e4321494188c6 0x25163e287769287) (w 0x1baa4a3c7c90e9d 0x66415849498f92 0x1b340c281ef061a 0x199c33186690d56)) (q (w 0x19024a5c0050cc2 0x2fc08f494d8b6a 0x253e2fd82b2817f 0x1f3437989518c86) (w 0x1d4c3ab86790cfa 0x2556300848e92a7 0x3ac4abc28b0565 0x256e3e487c692b3))) (q (q (w 0x3ac2758953091d 0xe3424c495d88c6 0x1f1c322495f89e2 0x168c43949618d02) (w 0x24ea4b1c87b10fe 0x259e30589658c22 0x192e326864b1145 0x192c48a86591161)) (q (w 0x25a6290853e8c97 0x187c3e387c90f65 0x25b6302887e92d7 0x2584381496f90fa) (w 0x1edc31049718642 0x25ce3b186798cf2 0x25d63a787c90e85 0x4e437187b90d3d)))) (q (q (q (w 0x1f14382429d853a 0x25e63e1872e92ef 0x44c4bdc15f1011 0x1f1c3e4875e92fb) (w 0x11f24c0c50912ff 0x2616246898392ea 0x1eae34087ab0c05 0x141a371c7b90dc5)) (q (w 0x228a4c3c6770ec2 0x57c3ff497d92fa 0x1d524bec11312fa 0x18a24c4c7870f52) (w 0x17f4298498b8af6 0x263e3e28744931b 0x15cc45249918ec2 0x1d7a4c9c847113a))) (q (q (w 0x2656281896192c2 0x1d9a4cbc3910aa5 0x25dc37047678ed2 0x141a4ccc32112ef) (w 0x1b84151499b8ece 0xe4424e499d8cee 0x261e4c38744933f 0x1d1a4d0c01d0545)) (q (w 0x4e423f869f0f72 0x19f437382a28d3f 0x17e431f47478e96 0x142a4d2c48d1347) (w 0x269e3a286770ec2 0x18824d4c9870901 0x26b633b89ab8f6a 0x26c623e89af8e8a))))) (q (q (q (q (w 0xbf432149b388c6 0x26de3e48702936b 0xca44dcc6790e0d 0x1a0438183289377) (w 0x1a4407749bd8f8e 0x27064a48702937f 0xc8438386e3054d 0x270e2ba86288dc7)) (q (w 0x80a4e2c69101e1 0x26b437049c784ee 0xa2c4e4c2a3135b 0x273600f801d1397) (w 0x8be119822f0561 0xd12119c3690909 0x1bac15849cf8502 0x274622a851e8dd7))) (q (q (w 0x1e824e9c28b0545 0x182c4b649d58f92 0x275e2fd864092db 0x1a5a4ecc5a30c69) (w 0x19f4350466f8cde 0x1a5e30788f48cfb 0x183c43646a18c0a 0x14224eec61113b7)) (q (w 0x1d7439a49df92e6 0x27860f783cf0d9e 0x278e308860510f9 0x26924f2c1b30581) (w 0xcf2206c40b081a 0xe4c00c49a58502 0x27a617882be93cf 0x1b460f786730da1)))) (q (q (q (w 0x12724f5c94308fd 0x1f143da49ed8726 0x6cc15d49ef8dc2 0x27ce2ff853093e3) (w 0x1a4a4fac3770919 0x16d432246938f62 0xf041f983c293ef 0x1a66339869893f3)) (q (w 0x1b824fdc2170405 0x233c00c49fd8f8a 0x169c31a48cf907a 0x1d2c3b486e693ff) (w 0x1d1e3a3847c9403 0x11f43bd87a90e91 0x26dc3e34a038a62 0x26f64de8644936f))) (q (q (w 0x1d2a502c9a70901 0x57c4324a078ed2 0xd444f34a0990e2 0x23a40af889e93cf) (w 0x23e40af88a09417 0x283e0af882e941b 0x28460b6816f03c5 0x1eda509c5930c69)) (q (w 0x285e3838a158f72 0x1e0250cc98f0f69 0x18ac3214a1b8f92 0x287e2fd8642943b) (w 0x145a510c335057d 0x180423e4a238996 0x1b3e36781ee944b 0x19142ed89d50f8d)))))) (q (q (q (q (q (w 0xb3411f831a8f8f 0x187433d87ba93ab 0x173a33dc5db0f4e 0x6d41604a278832) (w 0x12ac1fc83e29453 0x28ae28e851f082e 0x123a516c5b30c89 0x200400c4a2f9286)) (q (w 0x3e407a88018fee 0x207a519c8071463 0x17b251ac16f0582 0x28de2bc81e7043a) (w 0x28e62bc828103c9 0xc9251dc9c10649 0x19dc3828a3d85fa 0x28fe14582a10dc2))) (q (q (w 0x514520c0610229 0x29160aa85069487 0xac2523c0850225 0x28ec1584a4985fa) (w 0xb741458a3b85fa 0x1f1435f4a4b82ae 0x293e0e58a4d8dc2 0x294606f80c50221)) (q (w 0x1b0636087b90e0d 0x1d3c529c4d90919 0x18041504a558d02 0xf3c4bc879694af) (w 0x1ee43a949798b8a 0x296624687538f9a 0x296e0a883030651 0x1bbe3e687b90ddd)))) (q (q (q (w 0x1b3452ec7b10ccd 0x29743984a5f800a 0x73252ec3cf000a 0xa2c14f4a61804e) (w 0x29963d8873094c7 0x1c8a52aca550e85 0x1baa533c7450f8a 0x12f428546818d02)) (q (w 0x29a62ff82b08dd7 0x14c2535c28b0561 0x25fc3214a6d82f2 0x19c6339867094df) (w 0x11e4339c5fd0a59 0x19de33b87450eee 0x72a3abc7690ead 0xbf45354a7182f2))) (q (q (w 0x29d6068847a94e7 0x5e42994a77897a 0x29ee2a4862894f3 0x29f645283591139) (w 0x123253fc9910a09 0x25dc1924a8188c6 0x1ca2541c2a112ef 0x2a1e3628a858ed2)) (q (w 0x11e2544c43d0a11 0x199c0024a8b86b2 0x299c1d446678cd2 0x295423d46698902) (w 0x8e419e4a5588c6 0x180423d4a8d847e 0xd641d64a8f8546 0x136427088069523))))) (q (q (q (q (w 0x21ac1ac88729527 0x22341ac8884952b 0x1b1e33f86c6952f 0x80a37ac67f0de9) (w 0x19fc3744a998362 0x1ba652f81ee8cff 0x14b2366c6cd03dd 0x1cc41e74a5f8bee)) (q (w 0xb8e17182028e63 0xe9a3d3c7a90f4d 0x9945384a9b86b2 0x1d1451282a2953b) (w 0x2a141d34a9f8dc2 0x2a8e4a286be9543 0x11f2393c7a90e4d 0x12f42804aa594ce))) (q (q (w 0x2aa62fd89b4954f 0x11e2555c4bd0a09 0x19840024aad8976 0x5e448f46618cc6) (w 0x2952331c60712da 0x12f423d4a55897a 0x1b0e3d486c2955f 0xad2558c46314a5)) (q (w 0x13844024ab38516 0x2ade0bc81cc956b 0x295255cc4d10935 0x2aee4838a5581a2) (w 0x12f43344abd91ee 0x43c21b8061018a 0x195c19a89390226 0x2adc0628a428cd3)))) (q (q (q (w 0x1d8c3628a9f0a12 0x1c8c3dc87690f8a 0xd641d387250e52 0x1da43be85328d8b) (w 0x11f42f7874b0b26 0x1f2c0e589430496 0x34454f87c50d7e 0x19a432f86c50842)) (q (w 0x247c268866306b2 0x126c47b88e510c2 0xafc302860705e2 0x15241bb819701f6) (w 0x6d44b684f70a96 0x1d2e3a88ab08cd3 0x167c21b84d90d89 0x1cb410987c10f1a))) (q (q (w 0x12ec2ff83cf053e 0x11e45368533096a 0x1f1437087450eee 0x118c33183590e96) (w 0x241c4728861123e 0x181c47b88d11266 0x19a41ce83ff0c0a 0x1741a88377032e)) (q (w 0x1524314896d036a 0xe443028abc8cd3 0x19a4304896d06ee 0x1f2435e46698c12) (w 0x1b86187895c8d8b 0x205a3a5ca4b1161 0x195c3a5477789c2 0x1d2e0cb84371272))))))) (q (q (q (q (q (q (w 0x1c943dc8763154d 0x23941bb874b1536 0x181c48f860911ee 0x18143bb86051132) (w 0x29ec4b686690722 0x181430488f71576 0x43a334c37712da 0x514087474b818a)) (q (w 0x1df617d8a6a8ec7 0x14123e5c977053d 0x29f423c49778296 0x292e04481149487) (w 0x72a171c2e705c5 0x1f243ba42e78d8e 0x13ac181864294f7 0xa8c2ff852e953f))) (q (q (w 0x906120809e9563 0x14fa55bc4eb0925 0x18fa55dc4910bfa 0x46c4f04abd8b6a) (w 0x11542bf4abf8232 0x1f322bfc3bd0782 0x7d418c4ac18f72 0x13c424b4ac383e2)) (q (w 0x2b1e2778496958b 0x11ea564c0fd0939 0xb8a4bac94112ea 0x11f2171c2e9126a) (w 0x1f143c14acb94fa 0x16c02e82c0959b 0x2b4620c85cc959f 0x2b4e2df85c113c1)))) (q (q (q (w 0x1e9256ac5fd0a85 0x8fc0df47a58f72 0x2b66029811295af 0xb0415f8acf15ad) (w 0xae256bc0fb093a 0x1f3437886470bf6 0x1e143c387b90f52 0x2b6e2da853e8573)) (q (w 0x14fa56ec5b50bb1 0x113428f4adf8bee 0xae42a04ae18996 0x12a608d84a88573) (w 0x1a723bcc7b90ef1 0x12a409b875b0f92 0x1e1208dc4690236 0x1ea43c344a99582))) (q (q (w 0x1d1656687448d3b 0x2b5c3adc0fb1469 0x1124278851c8f0f 0x1b163628780946b) (w 0x1ba23c0c099157d 0x46408b80970132 0x25e0a3813f0286 0x16cc04cc3770aad)) (q (w 0x241c27588169583 0x12742a482c0959b 0x1ea43bd454981f6 0x44c016810e8ef7) (w 0x2b8e259848495af 0x1954572c55f0c51 0x1c963d2872495cf 0x80a574c2390685))))) (q (q (q (q (w 0xd1418a831704fa 0x251c3d94aeb867e 0xdf430d849315db 0x186c576848e95df) (w 0xc541014af188c6 0x1d4e3a9894095e7 0x118c30d8a1908f5 0x23cc2da88ec9433)) (q (w 0x14c453d874e95eb 0x14841be83590922 0x27ee11d89fa8e9f 0x186a53dc0550aa5) (w 0x1ca639487690f7a 0x2bc2576caed0c35 0x10ec1d84af789d6 0xfd61fa851e95f3))) (q (q (w 0x2afa338c6710009 0x51c09b8139011e 0x2bf6277849895f7 0xec257fc5590aa5) (w 0x2bdc4804b0180da 0x2c0e06f80fb1022 0x25c2582c2430579 0x1c941d749718b6a)) (q (w 0x1c9621d85b50bb6 0x186a583c5210a81 0xe541e14b098f66 0x1e963d287b6872b) (w 0x40600480070201 0x25c23dbcaa50759 0xaea4b8c4eb0606 0x2c2e0cb8aa585e2)))) (q (q (q (w 0x1c343854b0d8c8a 0x2c3e11c82ba8e17 0xdf4588c5210a85 0x1fd413389389627) (w 0x1f9413388f2962b 0x2c662548644962f 0x1d6a3c2c7b90f09 0xb941014b1b8556)) (q (w 0x7ec1774b1d85d6 0x2c3c1a14b1f83e2 0x118c4ba4b0f862e 0x2c862d9855692eb) (w 0x26ea354c70d0d51 0x29943884b238606 0x2262388c367079e 0x247a532c81701d6))) (q (q (w 0x902592c8e506b2 0x16442e7405780ae 0x172e2c885ca8483 0xe7a1d0c3510741) (w 0xd441ce439f86a2 0xdd61a78374873b 0xdca1b8c34f06e1 0x5bc0de4373869e)) (q (w 0x7060b781c0837b 0x17320dfc16f037d 0x163c2d745cd8b22 0x16c62c785b08b5f) (w 0x6520c9c16d0325 0x1644513419582da 0x198e30286628b9f 0x2b424fdc16d13f5)))))) (q (q (q (q (q (w 0x19544e14a278b22 0x166e2c3859a9387 0x167a2d0c5870b41 0x161c2ce459f8b0e) (w 0x6a60b381a88b3b 0x6aa0d6c1670359 0x5a414a416782ce 0xa561a5846e8357)) (q (w 0xe1a1b3c34706cd 0xd241c543878692 0xe261a483888717 0xd920c1c1650305) (w 0x16242e24365868e 0x148e2c5852288df 0x61a0c2c1650309 0x9e451b418782ca))) (q (q (w 0x28ae1a78a2a8b8b 0x46a206c4e90819 0x1624569411b89ca 0x1e1e155878689cb) (w 0x124a5c1651295 0x1994002466d8cda 0x1633580048ccb 0x2ea014c6750051)) (q (w 0x1a3405d466b8d16 0x19d636481ee8177 0x8520f7c6cb03dd 0x1b5410a468b8da6) (w 0x8de36b8236842b 0x6aa346c6db0355 0x1bdc16541ab8dba 0x1b2e37c82ca8d93)))) (q (q (q (w 0xb2a369c6fb0595 0x1cb41e742cb8dfa 0x1b5e39783ce8dab 0xf3a36dc733079d) (w 0x1cdc1e746dd8e6a 0x103e39c840e879f 0x148a14ac7410529 0x1dcc29146f78ede)) (q (w 0x1bee3b885228df3 0x180a291c76d0a45 0x1ebc30146fd8f5a 0x1a963e486a48c07) (w 0x103a364c7c90d91 0x1f14014440f8f92 0x1b2e3e286ca8053 0x8da37ec7c50df9))) (q (q (w 0x1ee433542378f52 0x2ee3b480ba8cd7 0x1a22351c70d0d45 0x1c3410a46898e1a) (w 0x1a3e3e0868e842b 0x1c5a359c7c10d65 0x1f0433a470d8f82 0x1b563e086d48ceb)) (q (w 0x1e3a291c7c10a45 0x1f0c33247178f86 0x7be3e181ee8ccb 0x1ab236bc7c30dad) (w 0x1ec435b46ad8f62 0x1c6e3d8871a8d6f 0x1bda346c7b10d19 0x1e6c00246f78f62))))) (q (q (q (q (w 0x1b6e3cd86da800b 0x1c72389c75d0e25 0x1d74336471d8eba 0x1b763ae86dc8cdb) (w 0x1aea358c7010d61 0x1c0434346bb8e02 0x1c0646380188d0f 0x621ecc3d90031)) (q (w 0x231400c434f869e 0xd461a880188e5b 0x621e9c3d30031 0x212c00c43df87be) (w 0x1cce45f80188e5f 0x6239ac8b30031 0x226c00c4737916e 0x1d0646980188e73))) (q (q (w 0x623aec8cb0031 0x220c00c47699176 0x1dbe46080188edb 0x623b8c8bd0031) (w 0x1f8400c477390d2 0x5e00b83e28033 0xf8a3c7c82507c5 0x4c1f1400d801a)) (q (w 0xf8e41b878e8027 0x1cb2380c8370e01 0x5ac37c472d906a 0x1bee0b586fa8df3) (w 0x1bda291c16b0a45 0x2064397416b82d6 0x1cbe41887328def 0x1cda399c8270e69)))) (q (q (q (w 0x208439c47359056 0x1ce642087408e6f 0x1da23a0c8390eb9 0x207c3b6475d905a) (w 0x1db6419876e8ed3 0x1dca3b7c82f0ee1 0x1f5c00c4771903a 0x1dce0bc8ab08033)) (q (w 0xc823c7c9b90655 0xc8617d89591382 0x1e6e0bc89f3053d 0x5dc147828d0dd1) (w 0x1e6a3d4c2a70542 0x233a3cdc9fd128a 0x24c40068013002e 0x11541b783c48f5b))) (q (q (w 0x3cc1a747af8ad6 0x3cc46747b181ee 0x6d42a947b981ee 0x1f0e37a82b28f83) (w 0x2c3458347c58fa6 0x8ec14447c98b6a 0x1f5e18789588513 0xa2c30e89ef0541)) (q (w 0x187c50b83248fc3 0x1e3a41bc303104b 0x3444d8484b85ba 0x11542bc83c290d3) (w 0x226e16e88369107 0x161c10583ef13c1 0x21d2459c52f0a62 0x199a45bc86b06fa)))))))) (q (q (q (q (q (q (q (w 0x123c249846b06fe 0x21ec2da88749177 0x22fe13489ba917b 0xf02460c9b91279) (w 0x3cc07b87b106a2 0x231622485168f63 0x26c09f87810285 0xb7419041438286)) (q (w 0x1e064a989408643 0x10ec30d87a50bb9 0x9cc13d8af28f4b 0xd0a463c345067e) (w 0x2c7413988cb862e 0x16cc32048d3918e 0x8ec12280aa93e7 0x8ee38783648157))) (q (q (w 0x285e233846514b9 0x14c251bc4370761 0x3142fe82a902e2 0x263c4a2848108f2) (w 0x263c51282a094bb 0x68c3744ab193fa 0x65c0e54ad1833a 0x9ec139820295a7)) (q (w 0x16d40d0854084f7 0x135450e4af38a42 0x10a421983ce961b 0x2c9e2ea86448853) (w 0x1412594c1a1160d 0x99419544d789ae 0x161c2c485d89657 0x1b743c985a0965b)))) (q (q (q (w 0x2c344bf8504965f 0xaca598c4b509aa 0x1b0c3dd4b338526 0x11e2312c625166b) (w 0x13542824b37896a 0x72a59dc4b51673 0x284a59ec529035a 0x12d426b4b3f8966)) (q (w 0x2d064a1847a89af 0x1d843af898f12b6 0x1840e84b438a0a 0x2ce625b8b38968b) (w 0x13843224b478852 0x148456d4b49861e 0x4c00b873695b7 0x17ec1584b4b801a))) (q (q (w 0x2d3e0cf82b4969b 0x2d4625e84330a15 0x19025a9c3090c85 0x19125aac2290456) (w 0x167a5abc2290456 0x2d662c386d50f1a 0x8a41138b4d16a9 0x9b433a86d896b7)) (q (w 0x110436a873a84db 0x2d7e1c8849696bb 0x1c525b0c20b0b3d 0xd1c01283650ce2) (w 0x2d8e2c5852e86cb 0xac25b2c5ff0a85 0x12c2a14b678452 0x8ac1138b0696d3))))) (q (q (q (q (w 0x2db63bd87ba96d7 0x2dbe29086210a5e 0x14b25b4c04916d1 0x108c3984b718a42) (w 0xfb41f8853296e7 0x2d84368879496eb 0x162431f4b778b0e 0x18b43214b798b1a)) (q (w 0x14b25bec2f716f7 0x185c47b4b7f87e2 0x2e0e1c8854c9703 0x18fa5c2c52116d1) (w 0x2e1e26e8509080a 0xd3a5b1c58716c5 0x4c3974b898076 0x2e025c5c00d002e))) (q (q (w 0x2cd40e84b818c22 0x2a143de4b358c46 0xba442082e2971b 0x2e260b68b8885c7) (w 0x12625c7c0df0931 0x22ac5a54b9189a2 0xf9c1f586769697 0x2e461bb8b909727)) (q (w 0xca23ccc79908dd 0x162c2964b9585fe 0x18b43204b978b0e 0x2e6e34e87ba9733) (w 0x5c1a84b9d8c42 0xe2c38d8730973f 0x93412c86ce9743 0x171c0dd854e9747)))) (q (q (q (w 0x34009875c974b 0x73a5d3c901002e 0x3fc24e46c18d82 0xc925d5c3931753) (w 0x2df44f04bad8e16 0x2ec62328478975f 0xaca5d9cb191651 0x2aa64a4895b1552)) (q (w 0x6842988aa30399 0x10242a14aa38a42 0x2ed60d085211652 0x12625dbc20b0a5d) (w 0xf442794bb986ee 0x2ef61c883c29777 0x1b725dfc6f50f15 0x1cc25e0c4dd09aa))) (q (q (w 0x2cda5e1c4dd09aa 0x1a0435e4b3788ca 0x9f413a82028d03 0xe341c98b9e978b) (w 0x5c0098740973f 0x25241594bc7925a 0xdac1e24bc98e06 0x2f361c884989797)) (q (w 0x2f3e4fc83750781 0x6f2554c2fd1551 0x2f462a9854d0486 0xeea5e9c9910901) (w 0xeea5eac3c30062 0x13844de4bd786ea 0x264423d4bd98606 0xef25eec50517b7)))))) (q (q (q (q (q (w 0x16d44064bdf80a2 0x2efe5df82b697c3 0x2f8e1c980ff0931 0x25fe282897f0c7d) (w 0x17325f2c4bd11cd 0x94c5ca4be7882a 0x2fa65b58328972b 0xac25f5c04d070d)) (q (w 0xad25f6c2f9034a 0xe040d44bef834e 0x2fc626f85088703 0x14120c1c2110305) (w 0x10641cf4bf392e6 0x1d9c3de45478a8e 0x1434a80ee97eb 0x15d432b862897ef))) (q (q (w 0x2bc01580948aeb 0x55c555402b815a 0x2fee222851c97f3 0xe8208bc1170cd5) (w 0x36408a466b882e 0x3c0454bfd80fe 0x2b5c087811301ba 0x18d410c828697ff)) (q (w 0x2f144654c01868a 0x300e57582e5163a 0x43a23fca0708fd 0xdf43924c0581f6) (w 0x301e02a839e8e4b 0x302624d849d09e2 0x191253dc05314f5 0x17e42474c0b9642)))) (q (q (q (w 0x303e07d849a981b 0x300a0dcc1b90575 0x10dc4ef4c038ca2 0x304e03d81149823) (w 0x127260ac0fb0939 0x105c1cf4c17876e 0x306e24e849b1833 0x256c18184e113ed)) (q (w 0x2aaa60ec50b0ebe 0x3ac4a04c1f92e6 0x43c02881149843 0x309621083be9847) (w 0x309e330870f06cd 0x24fa614c4090711 0x3444ba4ad595aa 0x19a42a74c2b897a))) (q (q (w 0x136c2844c2d8a9a 0x91c5824c2f82a2 0x30c602c81be960b 0x18fa537ca6f0a09) (w 0x8445ac4c338b76 0xde4206840e986b 0x10364ad89470b76 0x2aea207c9890a7d)) (q (w 0x17d24c4c9471436 0x12a43204abb88aa 0x234e0b088d2986f 0x1202339c67308f9) (w 0x14842974c3986b2 0x30f64b586409877 0x11ea61fc4550a39 0x186a620c4a3094e))))) (q (q (q (q (w 0x25243d94c4396da 0x311e1598c458c3e 0xa2c1504c498516 0x313617e82b29897) (w 0x2fe2627c60511a1 0x28041504c5189b2 0x314e0a78a889403 0x3441a3834b1361)) (q (w 0x184445a88671363 0x26ca62ac8d10c1e 0x315446649b381a2 0x55c51e4c4f989e) (w 0x1c2c62ac2dd147b 0xea639483a898af 0x153a394c14d1645 0x34415041d383a6))) (q (q (w 0x18845b6853098b3 0x2bb6576849096db 0x11f262dc0890221 0xd1c1a58c5d81a2) (w 0x2f5e5ea8bd698bf 0x1d62630cb9d0a7d 0x315c3df47c38f86 0x112c28e4c578c3e)) (q (w 0x319633f877e98c7 0x319e24d84170939 0x2562634c15f021d 0x20c0854c6b8dea) (w 0x31be5e4832498db 0x18a2638c2630651 0xbc41a146598cb2 0xa2c37e4c738496)))) (q (q (q (w 0x125c02d849a98eb 0x31e625e8a8a98ef 0xca21ccc3990931 0x127263dc2fb02a2) (w 0xb3c08f4c7d80b2 0x320616e82a098ff 0xaca641c5fb188d 0x194c28d4c85861e)) (q (w 0xfd431a4c8782be 0x32260a9882487eb 0xe62645c24b1645 0x1eba1ccc4f101f2) (w 0x13bc25847af80fe 0x2806500847c991b 0xef2647c2fd0645 0xe442aa4c9180fe))) (q (q (w 0x324e16e8a828aab 0x313264ac15f0a39 0x10ec2ed4c4d8516 0x15dc3144c9784d2) (w 0x326e13285da9933 0xe445e88c7d0aa5 0x26043224c9d8aca 0x327e0ab884a9303)) (q (w 0x125a650c0310229 0xf545dd4ca3873e 0x329622a83c49777 0x44a653c1b503c5) (w 0x32ae07b8ca980ee 0x1bf2656c64f13b1 0x12ac27942998532 0x32c65ce8b10995f))))))) (q (q (q (q (q (q (w 0xf12659c0fb057d 0x5c45b64cb58112 0xc401c811096db 0x32e602a8c14996f) (w 0x44a65dc1491135 0x1adc0d64cbd8112 0x3400b8734997f 0x1732660c8f10026)) (q (w 0x9bc4e3423d847a 0x2bb62318aec938f 0xdd601c848306e9 0x12f453b814b14fd) (w 0xfc425183ce8907 0xc1c18689e094ff 0x32c06986709987 0x32362628c8c998b))) (q (q (w 0x2f1e496800d178d 0x331e01b802d03b9 0x332621c814f0a11 0xa2c147802717ed) (w 0x2fde23b82a1054e 0x1f02665c0fb0931 0x1342484ccd8aba 0x1ecc37a8947056a)) (q (w 0xe22667c0ed0f7e 0x1d5c4a04cd18802 0x1bce4ac80eb0de6 0x1e1a3a7c4630e9d) (w 0x3fc4f245498a92 0x27961ac853092b3 0x1502669c611107d 0xc925cdc61d1736)))) (q (q (q (w 0x164c2974cd58292 0x12f40a58b4299af 0x33661f38b5c9687 0x44a4d1c9a3091d) (w 0x5545444cdb9972 0x2c6658c854099bb 0xe7266fc15f0685 0x79a670c54f0832)) (q (w 0x19fc14f4ce38312 0x284e1698a1299cb 0x5a40b280d11391 0x59641d8cd31036) (w 0x5920b4c37d14a9 0x1bb20b2c83f0c0a 0x183c414481b933a 0xa7a0b2c83f02ca))) (q (q (w 0x104c28f4829935a 0x20fe18183249077 0x2e1c20085f914a5 0x26b62108508933b) (w 0xa9a4e4c6571931 0x1f408a4a5585ba 0x32661698b3e970f 0x28a2669c0f5133d)) (q (w 0x10541204ce781f6 0x29aa674c5ed0bea 0x132c1fa4ceb988a 0x57422d851c87eb) (w 0x33be2548abc99db 0x33c608983350575 0x5aa37dc34d0df5 0xd3437c416b869a))))) (q (q (q (q (w 0xd361a685228df3 0x29fa1bac3f906e9 0x52419043f98b0e 0x148e0078c1a8643) (w 0x2cba53fc14d1729 0x5445ec4b2f8b0e 0x234e32988d2972b 0x2e4a206c4e90819)) (q (w 0x10942064b9387d2 0xf0401c8bce881b 0x217c03c88ce97b3 0x33d60bc89ca99e7) (w 0x33de25a84bb079d 0x310c67cc52114d9 0x18ac14c847c9887 0x7c0218b59142e))) (q (q (w 0xe9c1d683eb0422 0x14b42988adb1622 0x263c4a28a1b150a 0x14843da87b30f7a) (w 0x326453c401f82ca 0x263c4a2879b1516 0x1ed214cc6210f6a 0x1ba21f5c6211562)) (q (w 0x8a416380b516d2 0xad40e582a3053e 0x1bd4363867f14d6 0x1ba60b281a10516) (w 0x1ba40e58209053d 0x68414586c70cfe 0x8d434081ca8dd3 0x1a0659481a116d6)))) (q (q (q (w 0x945b480b50cd9 0x25241518531056a 0x1afc35e89fd128a 0x5e42908c4f0516) (w 0x1ba2588c1650342 0x313c145867f1342 0xfbc2e98b608dd3 0x1ba43bf85310a5e)) (q (w 0x1e3458881cd0396 0x14840d086cf0cea 0x16240bc828b0d02 0x180a340c1651652) (w 0x2d62236c62f08da 0x119411d49a187de 0x18bc23686030cc2 0x174c10586811342))) (q (q (w 0x14c429783a507de 0x2ed462786e90efe 0x1140e58b290b12 0x14840d08543039a) (w 0x1be43d5423b82ca 0x180e0c082a288db 0x33da317c165184d 0x594545847d198a)) (q (w 0xa8c63285309343 0x29a653485409623 0x14fa114c22b0452 0x2dae2908b6186fa) (w 0x142a5c5c9191715 0x3725dac61b17ea 0x1242613c00f000e 0x16542964c6586fa)))))) (q (q (q (q (q (w 0xad264cc5fd06ae 0x61a67dc0e50526 0x3646094cfd840e 0x3d406a810e9827) (w 0x34060af811499ff 0x28ba681c14b1821 0x341607584eb061e 0x186c3d9894712b6)) (q (w 0x265618789949a0f 0x34260a581550fa9 0x14c429682110b3d 0x5c00c4d0b8bfa) (w 0x34363f78013001a 0x176a41dc83b0a35 0x30ca687c2270462 0x82c5974c338bf2))) (q (q (w 0xa52688c5d70bb6 0x2f241914295894e 0x3c25e4c2fd0516 0x344e15982b10092) (w 0x345602c805d0931 0x345e02880550931 0x14bc1f7859713c1 0x2b1a68cc1650a62)) (q (w 0x3ac15b4d1b8722 0x138c31f4d1d861e 0x320c3204d1f8c56 0x348638f83889907) (w 0x59427184e913c1 0x187c55087bc9a47 0x114c225800c9543 0x14241f485049a4b)))) (q (q (q (w 0x34a633b87b49a4f 0x2afa04bc165012d 0x59457d4abf82ca 0x13960b284e495f7) (w 0x2b423d4c1650f51 0x5944594ad182ca 0x19860b286609167 0x1992002c1650009)) (q (w 0x59450b466582ca 0x19c60b28670942f 0x19b2333c1650ccd 0x594367466d82ca) (w 0x50e0b281428d9f 0x1b32368c1650da1 0x59433a46cd82ca 0x7be0b281ee8ceb))) (q (q (w 0x2eba45dc1651175 0x5944f04baf82ca 0x2e8e0b28ba293c3 0xd92136c16504d9) (w 0x5945bb436582ca 0x330e0b28cc296ef 0x33125fbc16517ed 0x6cc0f2416582ca)) (q (w 0x5445414cc580ea 0x34ae18184e1143e 0x34b633686b902cd 0x4fc0a080470ce1) (w 0xf3c0668127018e 0x14142848d27080a 0x1d9c38186a50b12 0x156c5c140478e12))))) (q (q (q (q (w 0x187c4668046824f 0x5441928707142a 0xc0c2708b0d0c8a 0x19b4367413f9a56) (w 0x2d7412f89e08e0f 0x34be2848d270e13 0x22d2698c0e9091d 0x11c4c78c5f0c12)) (q (w 0x34ac09f83250e0a 0xc0c3228151161a 0x15742a7404789c2 0x5e442848b5836a) (w 0x20c0ee4c5f91f6 0x239421c87f49a57 0x34d612085ee9a67 0xc0c0238bad0fa5))) (q (q (w 0x16d458c404782a2 0x19b43574b198a42 0x1adc0d44bad830a 0x13a43224d378d9a) (w 0x34ee21b85da9a73 0x1dba69ec0750225 0x243c00b800d0026 0x350633883ce9a7f)) (q (w 0xa8a6a1c0fd0935 0x351e1458d4582f2 0xbe0f2802f03bd 0x2a626a4c15f0a3d) (w 0x8c5d64a9982de 0x14ca5d6c29f0542 0x263c4a2847d0536 0x352e1ac861b0f6a)))) (q (q (q (w 0x353627483790919 0xbb24dfc665137d 0x20a26a7c1f103f6 0xe6c2a9482982fe) (w 0x8ac2374d51836e 0x27064e0893c9aa7 0x350262cc2dd18b1 0x36c2424d5586aa)) (q (w 0xb41de4d5786da 0x24d26acc36d090a 0x17fc5364d5b8c0a 0x1d2433f877b0546) (w 0x12cc06884810e9a 0x5e41ac858f0c6a 0x29b61968333126a 0x12026aec1b50aad))) (q (q (w 0x147c25980d1135e 0x216c13f828108c2 0xf5c1d1835914da 0x24c4199833107ba) (w 0x286448049af9ab6 0x16442b48a6d9706 0x263c5474d5f9262 0x2a3e3df87b50cfe)) (q (w 0x216c0bc8d618c36 0x24d26afc9311abe 0x357c6b1c4b30c6a 0x3446ad83330b1e) (w 0x26be19689af11be 0x24d26b2c0df0225 0x26bc6b3c9190c1a 0x35a60cb854e935f))))))))) (q (q (q (q (q (q (q (q (w 0x18345c5858314e2 0x188c3df86c7126a 0xf741eb85910496 0x356c498885b07c2) (w 0xec454381d09ad7 0x15645c5835902f2 0x117c21c806d0bd6 0x216c6b582851a1a)) (q (w 0xccc2c785910496 0xf841eb83dd1a7e 0x285c4d0445f91be 0x19403484090b2a) (w 0xec454d8d3b0bba 0x1eec4c78a850f4e 0x230c2c287b50f7a 0x18846b383590872))) (q (q (w 0x9fc1408d0d125a 0xf7469f824b08be 0x356c49883e107ae 0x163c6b1406591be) (w 0x24642ad8a6c88bf 0x194068845f1abe 0xcb41998591135e 0x24d2032cd5b1262)) (q (w 0x1944d0c8f10c1e 0x42c06289d280cb 0xacc53580df038e 0x7424d7c0610516) (w 0x7640e94a6d82f2 0x1742a641d38b22 0xac20ecc5910a9e 0x184449a4a87988a)))) (q (q (q (w 0x1946b1c8791abf 0x1cc438d838880cb 0x187417387be9ad7 0x35b607d82c085cf) (w 0x2a1e14581a1150d 0x18340e881791715 0x18843df89350d8e 0x224c07b811300c2)) (q (w 0xf841ee83d7150e 0x31244494a8785e2 0x44c06f80f71893 0x92c543885b00ea) (w 0x194491833105e2 0x29d2543cd5f10f2 0x188423187b5131e 0x1274044839e9adf))) (q (q (w 0x35bc5d380f50226 0x18d430784b311e2 0x163c1f083dd07ae 0xcb41998331126a) (w 0x1c046af887900ca 0x3cc1604d71950e 0x44c05e81149ae7 0x1b0c0e780611aeb)) (q (w 0x224c0d08a6b0de2 0x35c442d81bf1ae6 0x7f41258a870e02 0x194491833105e2) (w 0xaca543cd5f10f2 0xaac18d481b9036 0x1c026b8c20103fa 0x6fa6b9c0f301ee))))) (q (q (q (q (w 0x44c160805303b6 0x18a46b888931ae6 0xcc40fe8a871262 0x237a199c0650666) (w 0x36c08a807f15de 0x356c4988af111e2 0x24042758ad701be 0x19449180fb1022)) (q (w 0x196198833315ae 0xbc46ad8c471261 0xccc1988ad701be 0x224c6af88790516) (w 0x293c151406580ca 0x29aa198c28b0342 0x10f45da43338342 0x2a1e25e8bb4949f))) (q (q (w 0x224a623c6511269 0x35c60cb81a1057a 0x35d408980f90e01 0x2ee65dc85449aef) (w 0xada2b7c56f0c51 0x204444981a1061e 0x73a6bcc0df01f6 0x32e40df4d7b8342)) (q (w 0x1846bd88930576 0x35f642d853703fa 0x20442708aab1341 0x92c6be8113028a) (w 0x1ef43b386c700ca 0x186c3df86f51af2 0xf741f08ba710b6 0x35c40e74d7987ae)))) (q (q (q (w 0x21e40bc83309ae3 0x3ec06280d91126 0x57c08981151aee 0x359c42d824b00c2) (w 0xcc43128d708663 0x1941258d79121e 0xf741f08ba710b6 0x84c340433187ae)) (q (w 0xa2c199829f060e 0x1af450d894913fa 0x5e435f89450a5e 0x30c415f46258a42) (w 0x18944498681857a 0x216c29b806503fa 0x3ec15d46bd9ace 0x65c0d088930d7f))) (q (q (w 0x92c0bc86bd0396 0x2e9c42d8d6700ca 0x21e41eb83dd07c2 0xcc619889310c16) (w 0x1efc37a8d1d1021 0x24c419881a10c3a 0x1a0442d88930c16 0x1af629b806503fa)) (q (w 0xdf4151846b06c9 0x2bc42498955091e 0xaec06f881109d6 0x251c0e581970346) (w 0x1efc3d986c70cfe 0x310c3108b6f07de 0x5e419880650496 0x1af443c885b1ace)))))) (q (q (q (q (q (w 0xcc606d8d008347 0x356c4984c3180fe 0x72a0d1c1a31887 0x68c44981a10c4a) (w 0x92c35e887902f2 0x19ea0d1c85b1ace 0x1af63298d3f087a 0x57c19f86330a3d)) (q (w 0x19ec210843d121e 0x347606d81148cf7 0x3434032824b0cf5 0xf5c1f083dd04fe) (w 0xa0449689350b6a 0x343412586bd0346 0xf5c1f083dd04fe 0x68c140892d0b6a))) (q (q (w 0x181449841a3926a 0x147a0d1c9350346 0x293414f467b82c2 0x1af60bc828b03a2) (w 0x34fa526c6711a41 0x14d2690c659185a 0x117a0e9c58f03a6 0x31408a8339066e)) (q (w 0x74c1a9847d08f2 0x248c30988f10112 0x187c621445f8346 0x29b60368a6c9887) (w 0x15842ac88df1716 0x35c61f083dd07ae 0x92c0368d69039d 0xa0442d82851a1a)))) (q (q (q (w 0xf741f081a31246 0x4526b4c59107ae 0x71c4e98d79818a 0x35fe2c8854e9afb) (w 0xafa6c0c1a31246 0x1c040de8d8381e6 0x246429a836f03b2 0x65c0e5817102f2)) (q (w 0x163c0fe824b1b02 0x248c140885b00ca 0x1b1c6b488df0346 0x23c26b4cc430f7e) (w 0x184c22f890108c6 0x68c49185911706 0x117e62187b5131e 0x10ec1d383770a99))) (q (q (w 0x74c1a9845f11be 0x2a140d189230b22 0x9fc6868c430f7a 0x74e1eb83e107ba) (w 0x23c222fc0eb1021 0x15341bb8a9b0c1e 0x68c49187bd150a 0x237c21d89350b22)) (q (w 0x2e2c621827f1a1a 0xf846b4892d03a6 0xad20e9c3dd07ae 0x6d4449828b08be) (w 0x2e0c4808d7f032e 0x310c3df86f503a6 0x74e2c881a31246 0x37c07d8aed1201))))) (q (q (q (q (w 0x23c41bb81bd057e 0x2464309854d03b2 0x216c0fe819714e2 0xf741f08d211262) (w 0x29020ecc59107ae 0x7642a7445f818a 0x1942c8824b03a6 0x1efc36381a31246)) (q (w 0x35c468641d39886 0xf741eb824b050a 0x7660d1892307c2 0x73c15a80611ac9) (w 0xa2c3df86c70dea 0x19fc0308d7c9483 0x7dc143815b1482 0x1efc36381d903fa))) (q (q (w 0x216c1258c4303a6 0xacc187881095db 0xa2c37a811301be 0xeb2690cc430f7e) (w 0xa541c5873106aa 0x16ec37e8489094e 0x2e6431682b30c86 0x252c37d871f060e)) (q (w 0x199c3368671000a 0x1cc03d8700852b 0x237c14a80b31a42 0x5cc0bb89190ab6) (w 0x67c57681d102f2 0x230c2c2824b1482 0x1bd43da81a31246 0x1ef454287b312b6)))) (q (q (q (w 0xa1c0ad892d0516 0x1b1c0e9885b03b2 0x7f40fb8c430f7e 0x240455b881083b3) (w 0x155c06f80fb06ee 0x16440ec88930576 0x251c0d1892300ca 0xafa0eccc430f66)) (q (w 0x5e46b342879ae6 0x1b1c0cb885b0396 0x7641258c430f7e 0x18f4099850083b3) (w 0x37c32982b31a7e 0x314169810b067e 0xa5614589d3053e 0x2a82253c0e5091d))) (q (q (w 0x164414a852b0132 0x248c1f083dd07ae 0x24d421d867f0dea 0x18d42598bb4852b) (w 0x57c19c83371a7e 0x1efc2c78295028a 0x76c0eb87bd0ece 0x24d42ed85671262)) (q (w 0x15a446f843b0bba 0x1e9c125827f1a1a 0xa044968c430f76 0x74c0ec855d1716) (w 0x248c1ee83d707c2 0xe720edc0650346 0x155c07d829581ee 0x75c0ed88930576))))))) (q (q (q (q (q (q (w 0x16440e981d90ad2 0x68c491806507ba 0x68e06b810e80cb 0x2b62032c0651ac5) (w 0x524591405980b2 0x3d406b811083a7 0x76607d811283af 0x1cc20edc1491021)) (q (w 0x290633384b90982 0x1bd44ad8a1f0561 0x187c55bc7bf0f66 0x2bb62c88d5c95b3) (w 0x2042621c1530651 0x16c1d04d218606 0x19416e88aa9a7f 0x359614d84809abb))) (q (q (w 0x92c6ae8d210645 0x22ac30f87bf0e16 0x122c15b406580ca 0x1960328d629a43) (w 0x357610682130a5d 0x1e0a6b1c0830fdd 0x250c49f47839562 0x328a6b3c94712b6)) (q (w 0x2d945244ca398ee 0x286c3df86f50342 0x19c438f4b658f66 0x271633289c49ad3) (w 0x250a56ac37d15a9 0x1f4a552c0df154a 0x24c2672c2dd19ca 0x3482032cd5b00ca)))) (q (q (q (w 0x1efc5b28ab70dea 0x31f2690c1a105fa 0x286c56a4c7d80ba 0x1741cf4ad5928e) (w 0x16e62dc89e080bb 0x1b1653886c5160d 0x304c38080731aed 0x2b6a609c15b19fe)) (q (w 0x13844084d7786fa 0x165c2ca89e09afb 0x1f164aa87c49aff 0x2d8252cca591579) (w 0x29643e685fd0f0a 0x36061be85b5157a 0x2b8a6c2c0730225 0x5e414f4ae386a6))) (q (q (w 0x36261ac847c9b0f 0x60e29881830a59 0x7426c5c6750f19 0x14c26c6c17504b2) (w 0xbdc5cc4d8f8046 0x100c2dd85da9b23 0x1b340cf86669b27 0x365e13283229b2b)) (q (w 0x18d26ccc5bd0d99 0x82c2eb4d9b85a6 0x9546914d9d8bb6 0x368625d850a9b3f) (w 0xe9a6d1c1ef0d69 0x59a201c403080e 0xbdc3674da59b46 0x2b7c4a64da78602))))) (q (q (q (q (w 0x36a65548b08929b 0x35c41d7837d1245 0x237c3f7826300da 0x17c4210845508b6) (w 0x163c2c8864f0bda 0x367c50f4dab80ca 0x2464178817f0646 0xa3430684c1050e)) (q (w 0xb7462c8a19054e 0x1c0406280d711e2 0x230c2c28ad7021e 0x256c3df867f0e16) (w 0x21e4455861d0f66 0x367e6ad89311abe 0x2d84589853d003d 0x248c2908d4d06b2))) (q (q (w 0x158c48c88df08c6 0x216c2b6845511e2 0x36ac2f685f10c1e 0x163c2c285910c9e) (w 0x1efc36380651186 0x2a143d98a1b128e 0x357c43c861d0f7a 0x7e49a8d5b1262)) (q (w 0x98c39285571245 0x1cc03a87ef10b6 0x16446f806100aa 0x16446cf8cab0226) (w 0x328424240599156 0x35cc47884c901b6 0x356c49880591606 0x22ac00f892d126a)))) (q (q (q (w 0x9a45914059921e 0x5140ae88110fde 0x23c2581cd5b1262 0x358c0864b1398b2) (w 0x1f8464780c504d2 0xbf415980df0e16 0x24c430e87bf0dea 0x2c0c16e828b1ab6)) (q (w 0x357c43c801f125a 0x5e44a54b61921e 0x74416f82d502ee 0x216c13289af191e) (w 0xacc07680e516c2 0x164449828b05fa 0x161400f892d1606 0x1b1c37a870b1186))) (q (q (w 0x22ac30e87bf0cfe 0x24c44878d5f10f2 0xc64143401f9ab6 0x8040fe8b0315ae) (w 0x160202cc0fb1156 0x216c1318d710c1a 0x302408942879ab6 0xbb431a458181f6)) (q (w 0xa1c2b185810a26 0x17c422a845b0fde 0x164496864f0bda 0x163c100859103ee) (w 0x18743df86c700ca 0x24c46af88791156 0x183c58940599ab6 0x240402c88930516)))))) (q (q (q (q (q (w 0x1efc33f8935003e 0x357c43c88ab0c3a 0x7e6ad8931121e 0x16615381730f51) (w 0xf3a018c0310909 0x191c33882878812 0x17ec01383ed0972 0xa84153847b091a)) (q (w 0x19fc4c7894712b6 0x1ecc55880e901c6 0x188457887bf0f6a 0x230c2c284eb08c6) (w 0x144e0688d5b1262 0xed446f835907d5 0x183431989191a92 0x2b5c08780dd1592))) (q (q (w 0x144c48080fb0226 0xbc4169881101a2 0x21e40328343068a 0x57c6ad89311abe) (w 0xfae329860f11e2 0x21e46ad87e11261 0xc6c1a045139abe 0x224c068851305a6)) (q (w 0x194c30788f107d6 0x21e4032820103fa 0x7c49a815f1abe 0x116c2f8401f921e) (w 0xfae2fb85408683 0x2782289c5b5157a 0x2d5c6938581880a 0x30bc3228b0d05b6)))) (q (q (q (w 0xc0c09f8a5b02a2 0x230c2c28b7d1022 0x256c3df870b09b2 0x188c3de87670f66) (w 0x21e46ad8931003e 0x2d1c284413f9abe 0x24640bc8d188c67 0x16142b0855b125a)) (q (w 0x4bc3f045859186 0x52c55588f08f53 0xd0c32e86311aae 0x7c27b80650676) (w 0x2a243f7465d9ab6 0x230e00f814502b6 0x2a24210802b0fdd 0xaec02b814b0a12))) (q (q (w 0x1744461865d1ae6 0x1941ee83d703ee 0xd0a32ec811003e 0x17c2461c065188e) (w 0x1424210890f988e 0x197449688c3028a 0x1d9c032858f0b22 0x24c400f86230f7a)) (q (w 0x340c498465d9ab6 0xbba461c01f1ab6 0xd0c461892d0ca2 0x33243f7815b0676) (w 0x8040fb865d11be 0x1ef43b384d900ca 0x1bd440887d71126 0x24c400f86230f7e))))) (q (q (q (q (w 0x22ac6af88791ab6 0x16142a6465d827e 0x16444fb85bd1246 0x342428445858c8a) (w 0x19442f8842108b2 0x163c2c88585125a 0xaa2c2c01f00ca 0xf5c0fb85d108ba)) (q (w 0x7c27b806507ba 0x52c284402b82b6 0x19442f8842103ef 0x155c02b802b125a) (w 0x332449f87ef1246 0xddc204858511be 0x24d452985f70c5a 0x250c3228b0d0c86))) (q (q (w 0x216c408865d05e2 0x1942c783dd0b22 0x251c3da894509b2 0x1ef43b387b312b6) (w 0x356c498801f0c46 0x4fc4558d5f10f2 0x15e432885ec8057 0x27dc49f892d11be)) (q (w 0x294c1bb8aed1246 0xbc418d8943126a 0x4fc455802b0cba 0x188c3d9894712b6) (w 0x163c10081fd0b22 0x13646ad893100ca 0x8d42a0402b803e 0x76c1924057845a)))) (q (q (q (w 0x4fe31187bf0e16 0x4fa100cd5b1262 0x356c49882bf05e2 0x4fe015890101f6) (w 0x22aa1ebc0db0221 0xbf4100413f827e 0x4fe455813f1126 0xc8c53581c5053d)) (q (w 0x80638586f50cfe 0x117668980050d29 0x16160158cb31201 0x24b232ec155003d) (w 0x1424210843d121e 0x1942c785910cba 0xb8c19d458f803e 0x1d9c2c787ef02b6))) (q (q (w 0x1940fe86230f7a 0x23c20fecd5b1262 0x7f443c80d10c26 0xa7c0bc891905e2) (w 0x1f8430e87bf0cfe 0x224c0fe88790516 0xbc46ad89310b0a 0x1fba0fec85b027e)) (q (w 0x1ef43b3858f1826 0x24046ad89310c36 0x163e09f85858056 0xac48082f11965) (w 0x197606287628b23 0x10e43f7815b18d9 0x19742848c5b11be 0x77232ec0c5003e)))))))) (q (q (q (q (q (q (q (w 0xad4380819700fa 0x19406f80f901ea 0x1d9c14f81710cba 0x1efc3de86f50cfe) (w 0x224c14587e10c3a 0x7f401589010b22 0x24c42c78879027e 0x514555413f9ab6)) (q (w 0x13cc24d41fd803e 0x7c27b83e107ba 0x31221eec02b1202 0x24041ee80df01f6) (w 0x163c43c813f0056 0x2aaa015cd5b1262 0x7c30b88f103b6 0x188c43c87bd0ece))) (q (q (w 0xcca09fcd5b1262 0xb7401541db85fa 0x161409fc8ab027e 0x20444a1848287bb) (w 0x1d9c0fe833b05e2 0x188c3d987bd12b6 0x4fc01582d300ca 0x356c49883dd10f2)) (q (w 0x1ba40e6402b803e 0x2682032c1790a42 0xd6452e402b8056 0x7f61ac898c827f) (w 0x29da1eec15918e1 0x7a1f0cc590c02 0xf8200fc02b1afa 0x1ed4015c67f131e)))) (q (q (q (w 0x199a2c2c6230f7e 0x10242ed458f81a6 0x11402681ce8b23 0xb7c6d3465d8712) (w 0x16f459e46e98f1e 0x2dc3158d1f0f56 0x1c7c33286d70d76 0xd1c4ad865d0e32)) (q (w 0x33442c847018096 0x12c338871f0cba 0x1b1c2318af1091a 0x1e9c3d989470f7e) (w 0xc8a2c8c6210f76 0x16423f7c9bb025a 0x16466278af101ca 0x204623c83f90a59))) (q (q (w 0x216e1af8b7f08f1 0x16340f681ab0f55 0x7b637489ba8357 0x11e2374c58b0355) (w 0x16246a0487986be 0x224e0d08b2919f6 0x7340e882270359 0x230e02681cc9157)) (q (w 0x61c0e781e90359 0x24aa0c3c8ab19fa 0xbf432048df8bae 0x1ad4357818691e3) (w 0x732480c6650cda 0x243e0d08d7b19fa 0x24660e68cfd039d 0x248e01083a50c5d))))) (q (q (q (q (w 0x7b65be8ba303d9 0x1912496c17914a9 0x14f445549318a7a 0x26361c189e0926b) (w 0xf3c68886bb1269 0x2de249ac1cd0692 0xa9a4d0c7b312b6 0xa1a4d7c2db02fe)) (q (w 0x369c3218645094a 0x36346d342878cda 0x54c09880710646 0x1b743438ba303da) (w 0x29565be8c4f079e 0x34e252ec0e30ffd 0x256c44082bf05e2 0x118c4a3848d0812))) (q (q (w 0x5d45db82e69513 0x18b4157830d0d9e 0x2a2431f8d390bee 0x19b433883cf0812) (w 0x256c06f8c4f14ba 0x118c4a3848d0096 0x193c4e842e786c6 0xc0c15f87fc9513)) (q (w 0x102469c82f105fa 0x1c2c06f82e714aa 0x1ed44a287bf0d8e 0x123402583ed12b6) (w 0x118c31087b3128e 0xb9e1ac836315e2 0xb9a52ac3030ff5 0x263c23e847b0972)))) (q (q (q (w 0xb9e23186210f6a 0x2bb62b084550775 0x354581c0770e71 0x2c945fe810f0226) (w 0x2452589c15f0c22 0x37c5898b3d8c22 0x1c02589c52515e2 0x176c20485b50b22)) (q (w 0x1e9c3df86c715e2 0x1ecc4a3848d0f76 0xd641b184630c42 0x108422b87db04ce) (w 0x2a24329887b0a3e 0x21c454a887f1412 0xb9c18e85251626 0x11f423d83ed0966))) (q (q (w 0x118c31087b5131e 0x6ac4498a4c85cf 0x162c3d580b7000a 0xb9c2c683cb079a) (w 0x1bd4627836306b2 0x11f41f68a1b0f7e 0x12c3da898f08f6 0x18843d98947091a)) (q (w 0x1eaa0d5caf108c6 0x129468f83890a72 0x1c2173c95b0792 0xe0c0f6818702a6) (w 0x1ac434382e70e22 0x1c5438986b30e1a 0x18bc1b380b70e1e 0x12c1f6895b189e)))))) (q (q (q (q (q (w 0x61a038c947091a 0x1b5439886ab0d6e 0x19c407281868797 0xf361e786b10d76) (w 0x16461bc83a506fa 0x2462343ca5d0c5d 0xf32380c7ab055a 0xde41d2837d0972)) (q (w 0xf3602583ed0d0e 0x1be435586bb030d 0xdf43d5834d869a 0x26fc03880b7074a) (w 0x256c6278a9f136a 0x1a1e4a3848d0096 0x313c31780e500e1 0x251c246804b07da))) (q (q (w 0x313c34384a50b22 0x251c246804b07da 0x1b1c5788c4f079a 0x1ecc4a3848d0f7e) (w 0xb02038c4630c42 0x28b42a843cd832e 0x684453855b0b23 0x22741e68881055e)) (q (w 0x12341bb80df114a 0x26321e6c19708c6 0x1b3434681ad05ce 0x1912173c1ef0d6a) (w 0xb9c17e8d211852 0x2df412c8ba30e3a 0x7440e68227079a 0xc1ad8021004e)))) (q (q (q (w 0x1efc3638c4f00e2 0x123402583ed12b6 0x118c31087b3128e 0x12941e5407195e2) (w 0x240405b834d0f56 0x1abc252870085cf 0x1c7437d434d8df2 0xf2425283890f56)) (q (w 0x684530862e8793 0x35021e5c92306fa 0x11f21e6c35b06f2 0x1ed44c7847b00e2) (w 0x1c60d584630c42 0x1eac358853b1231 0xd9c05b84a50e2a 0x12c1f6862f0e22))) (q (q (w 0xb8c58788988d0f 0x24e2171c34505d2 0x57c17186530cb6 0xba432889d885c7) (w 0xb8c48489151222 0x24d4133843e85c7 0x2a2443d443f83a2 0x21c4435887f1412)) (q (w 0x1cec21f82e385c6 0x92c29e8d1f0daa 0x1a1c01381d1039a 0x256c3df86c701be) (w 0xfb425987bb0f4e 0xdf418e8af10096 0x1ecc4a3848d0706 0x347a21fc4630c42))))) (q (q (q (q (w 0x2dc25287ab0a72 0x10fc01089230e22 0xfb44ad837d0706 0x1ecc4a3848d0096) (w 0x10fe57884630c42 0x1c5435986b1030d 0x175a0c3c3670e1e 0x1024171825d0b42)) (q (w 0x1c5c38e838919a2 0x22ac12586b50d72 0xc740c3802703a2 0xd6c1bc82e6830f) (w 0x37c3d98463030e 0x1eec3d387bf0d8e 0x12c1f684b30c42 0xb8e3088816830f))) (q (q (w 0x61c49180e30ff6 0x123402583ed087e 0x118c31087b3128e 0x102469c418795e2) (w 0xabc15683c91ad6 0x256c3178027039a 0x12c07283cb1246 0x19b41a642ad87da)) (q (w 0x118c1ad83cd0ce2 0x12c07283cb1246 0x1b1c0c382ad07da 0x1ecc4a3848d0f7e) (w 0x61e57884630c42 0xab617486530689 0x11f40388c4f030d 0x18843da898f08f6)))) (q (q (q (w 0x2cb2038c1ab08c6 0x2684310418784ca 0x19c4143407180e2 0xe0c0ce89e08357) (w 0xb9e65f86cc850f 0x1c4434c800301dd 0x12d41f68c4f19ee 0x11ec25e8070869b)) (q (w 0x118c31087b5131e 0x144c58589f680e3 0xc5c0b7820286cf 0x7c15f82c1062a) (w 0xf2e0678a408793 0x10fe00e802303a1 0xbf432284090795 0x123402580b5189e))) (q (q (w 0x2de45788463128e 0x129631087b312b6 0x24c229cc6111161 0x1adc07788ab0606) (w 0x9645d186cd0cde 0x8c21f81cd049a 0x19be02580b5003a 0x26fc0978133106d)) (q (w 0x2de45be84a50cde 0x1c405a8c4f0a72 0x12c4ad87bf0d8e 0x18843d98947091a) (w 0x1eaa097caf108c6 0x1f52252c58d0b16 0x10242eb453982ba 0x31a448a46878802))))))) (q (q (q (q (q (q (w 0x4bc06f86110d1b 0xa5c03880c515e2 0x7b60a481ec825f 0x2df417e8ba30fdd) (w 0xd541e746b396f2 0x26fc0f688b08e03 0x14336895b0dd2 0x1ecc4a3848d0096)) (q (w 0x313c57884630c42 0x1ba435988b08dd3 0x256c3df870b0c22 0x263c23c80250cda) (w 0x1c405a812f0f6a 0x12340258c4f052e 0x118c31087b3128e 0x93c366412f95e2))) (q (q (w 0xab60af82ac849f 0x1ace57880df18d1 0x24641e682af1439 0x1efc363835906aa) (w 0x12c33686af12b6 0x18843d98947091a 0x2452374caf108c6 0x31409786110d66)) (q (w 0xa9a097c29700e2 0x287a359c17305b6 0xa8c15381d1063e 0x1b3218fc021004e) (w 0xa6c16d81cb0462 0x2e8c18183230c8a 0x32c333866d137e 0x6aa14dcc4f01a6)))) (q (q (q (w 0x11f435983ed063e 0x26fc33681ec8357 0x2d40258c4f0cde 0x30843fd41ed96fa) (w 0x1c443b886503da 0x256c3df86c7025e 0x18843d98947091a 0xa9a0f6caf108c6)) (q (w 0x2d4a18fc1730412 0x2d5c366466f8c5a 0x18ac1e7470f863e 0x1c4e32286430812) (w 0x7442ff8d5d1245 0x1b340b982a3054e 0x19bc38787130622 0x25143df867f0d8e))) (q (q (w 0x11ec23e83ed12b6 0x19c433387b5131e 0x1ecc4a3848d0096 0x26fc57884630c42) (w 0x251c246804b189e 0x2de457884630e1f 0x1c5631087b312b6 0xa3c0718c590ffd)) (q (w 0x2bc43df867f0e2a 0xc1c50e47158c42 0x5cc317894b079a 0xa2c07289d302f2) (w 0x256c3df867f0dea 0x1ecc4a3848d0096 0x11ec23e83ed15e2 0x18843da898f08c6))))) (q (q (q (q (w 0x2de462787150e2f 0x1c5631087b312b6 0x22b435b8abd1155 0x8241138cad0d9a) (w 0x22942fd828d05a6 0xa9c0e881cd1146 0x840d589d30546 0x1c54001817706c6)) (q (w 0x313c23d847d0966 0x263c3df867f0d8e 0x251c246804b0f6a 0x256c5bc8af108c6) (w 0x7b406886210f66 0x31406f810e8007 0x1c418e8a0915e2 0x11542b583ba8357))) (q (q (w 0x12341d286e88e2b 0x118c31087b3128e 0x4bc0d58002874b 0xa9c109859e8357) (w 0x1c5a374c1790ee6 0x1cee4e9871782ee 0x118c310870f0f65 0x20c4575470f95e2)) (q (w 0x183400f888d1236 0x202a449c65302be 0xa8c0bc89018c1a 0x2bc4387828f01c6) (w 0x256c5bc87bf0cfe 0x6b2498c6210f66 0x7bc44986b5157a 0xa341698209044e)))) (q (q (q (w 0xa9c0e881cd0bf6 0x5dc1b180210546 0x19fc3638b791262 0x1234025895b0f7e) (w 0x11f457887b3128e 0x18843da898f08c6 0x274c25287169127 0x313c23188930516)) (q (w 0x18843df867f0f66 0x20c4601891a8e2f 0x1912418c01f111a 0xd6414c48938b7a) (w 0x246e1838b7a8533 0x24c614581731295 0x6ac00180d10e2d 0xa8c147870e8007))) (q (q (w 0x1efc33f817906c6 0x1ed44c7846308fa 0x38c40447178c42 0x243457881770e1e) (w 0x7345858a1e926b 0x24d4151828f1246 0x37c627888b0e2e 0x256c3df867f0d8e)) (q (w 0x1ecc4a3848d0096 0x11f41f6890d15e2 0x1ed44c7846308f6 0x19fc627873b0c42) (w 0x1c5e48686210f7e 0x1c5a491c1791261 0xe0d5800301a2 0x21c40f6815f0e95)))))) (q (q (q (q (q (w 0x2bc406f812f00e2 0x2bc40718816825f 0x22ac25c82868357 0x89c18f86cd0d6e) (w 0xa8c0e681d1051a 0x19fc36381770042 0x251c246804b0f7e 0x11f41f68af10f66)) (q (w 0x1ed44c7846308f6 0x6ac38740218c42 0x864998c4f0042 0x24cc337829b1161) (w 0x12c06980cb137e 0x84062868d189e 0x1efc363870b01be 0x2bc42318947091a))) (q (q (w 0x8631087b312b6 0x18843df867f0e75 0x4bc499802101a2 0x26fa001cc4f0006) (w 0x313c55580cf0296 0x12c3de8767016a 0x186c3d98947091a 0x1102010caf108c6)) (q (w 0xf9c3178cd115e6 0x14040aa83a50802 0x2aac38f873f08f2 0x263c6278671097a) (w 0x1ef43b38a1b0f6a 0x1234025895b16f2 0x118c30d87b3128e 0x4be0108af1016a)))) (q (q (q (w 0x1b7412e879d1aa5 0x1c4c204862d0da2 0x68425d86450c86 0x11e459b8b57055e) (w 0x94011843f039a 0x1c4010812f003a 0x1efc3638af1189e 0x251c24687b5131e)) (q (w 0x1ecc4ad8b7908c6 0x190a010c0030c36 0x82038c62d058e 0x186c3da898f14ee) (w 0x1bea001c00308c6 0x1bec3d540218dba 0x97412886cc825f 0x7b612d824e8357))) (q (q (w 0x93e17a82ff0d99 0x4ee09e813b0d91 0x11ec23e83ed0c5d 0x34c0bb89d2827b) (w 0xa1e380847884b7 0xa6e15882c90f55 0x2e8a163c8311149 0xdfc1e642c9851a)) (q (w 0x11446142f586aa 0x12402081cc85ff 0xc8a17fc2ff0922 0x369c16e8c590592) (w 0x183449942c98dba 0xfb41648917063f 0x34423d847d0d66 0x19fc3858c4f08c6))))) (q (q (q (q (w 0x18843da898f0f7e 0xdfe00184e909c6 0xe961e78b7510f1 0xbfc06980cb0ce2) (w 0xdfc0bc892d16c6 0x313c23184e309d2 0x1efc33f86c70006 0x251c3da8945131e)) (q (w 0x22921bfc6210f66 0x1834163890902be 0x193c32888a2858f 0x13ac1638816879b) (w 0x199c3c842c789b2 0x2dd41b1828f0dd2 0x5e423d847d0546 0x138c27483a4887f))) (q (q (w 0x2d8c17f843f02ca 0x118c1bf82c702f2 0x19fc3638003189e 0x1ed44a2898f0f7e) (w 0xb1e31087b3128e 0x310435983ed0591 0x364c0c3847b08fa 0xfbc2ee418784ca)) (q (w 0x61a164c429079e 0xc627846301a2 0x263c3df867f0e16 0x18843dd87a70f6a) (w 0x13ac3ff4187858e 0x13446438808858f 0xb1e16384d909d6 0xdfe0b982e1054d)))) (q (q (w 0x118c23d84b3058d 0x61c31087b5131e 0x121c56680d10006 0x39405d41878006) (w 0x1ef416c812b1246 0x1ecc252825b0dea 0x11ec14582a1199e 0x274c3da898f08c6)) (q (w 0x2ee31087bf0cfe 0xacc0d0863b08d9 0x34405d412b856a 0x203a05dcc4f030e) (w 0x1834439418789d6 0x4b7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544987237797503017),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(15,235),(16,262474119626695511910847709250),(20,126033025614159698469126149),(21,15976758422209103929397),(23,1044931881915957381),(24,990909025943101573),(35,436884902009806879),(43,1612345298024652847),(44,6247244621162532862840330308976646),(46,1035941177416278183),(50,71951727107389222510579413653704220710),(56,210013029638203),(75,47522051017481406482645614443572109316),(76,130857387212871),(85,7047444454062500708488),(93,544983389372325929),(95,12483518613),(128,117659959222405),(139,127242468005664834279604243),(141,302085178237183191116620750868),(147,1071983720276877513),(149,68629671273067622827868845546506887190),(151,124836496393917255949893682),(157,1022575346901097381969671741463),(158,56494218272293882079899336603882012676),(159,126037453485803870320500809),(161,389300641935232441916208542080817074192401),(178,15089819494550180372486),(179,10847144907794660253702),(180,3800466176182483230773),(181,218259904036963),(193,881501563282706316697627066372),(194,10773348923201055662084),(195,7181426775),(201,810742502202318980),(202,1026919682631049348),(209,117108727005331),(212,10846928735012546469894),(213,14610330271413866733609),(214,10847144912193109417990),(220,855784546259615879),(222,819750800968704134),(223,1035923583082487942),(224,1035927981531652230),(233,66524815949855),(235,118211795378312),(236,118209782218888),(237,11437445232199360487465),(246,14610298719827592028177),(247,1769972931565568044),(251,1585320401457250335),(254,13134536690778379984932),(256,1072075721353374567144484126761),(266,130870204740245898366582796),(276,108210298300736012535848998),(279,1396146124410445839),(281,990909029768831124),(283,128452426897000134244352014),(285,59488956659663841706005026728650768388),(286,131957436039345),(288,131407076245678),(295,14610298723676822274079),(301,139100301328436),(310,277330607695589446404865884176),(317,8633945523490613641361),(323,67797524066767048029186841210625007682),(324,8855301951524280041616),(330,7896134315035445354647),(332,5192923292768438699446070352977961),(333,1022632167816675406883517251622),(334,227799103071384261606997393420),(342,1139534413736353968),(348,272377942098623948079652716566),(356,67798091991571342324599619614803509296),(357,128150638163960843855085594),(369,1482782),(371,262474118076966323544475885574),(378,2150158273491421285300415744196626),(383,103374078441400680801665031),(399,1876075),(400,3210026233041367990303),(408,1013427027099844741),(409,11437445230550093045801),(416,77380144857966263972266129),(422,1182075624587667325345406371240480246419611654),(423,887298196832829572),(424,896305396087570564),(434,25390246441303524251942918),(435,115465624466195064988426334),(440,954875284611965060),(441,1026932878649892996),(442,125359158239381),(447,1387137825308483604),(448,727939875633203098366972854311),(451,12027664488512367419398),(452,12027736546106405347334),(453,12027736550504854511622),(458,8560329696077853819015),(460,123709488226439),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(468,4464472393944773722120),(484,106115154411670),(485,262471398990104467993778077702),(486,1157564208629153856),(487,15053020595190753755202),(489,923326993851793540),(491,117108055801989),(492,932334193106534532),(494,11806353092076256960529),(495,986377388634980484),(496,12545173132139743944757),(497,119860593524899),(501,1612356293946564646),(506,9445872500153832145056),(508,15053034108739421585474),(513,1477232909882040388),(518,1860048774350102601),(519,1544795152240623686),(532,123314603042287727034376258),(558,51509329287318229683920250671667920900),(559,10737590281),(567,13503521126143398363182),(575,15827720793143261036564),(577,3579091735399373381663),(594,227056332455986),(595,12617996332616565317651),(596,3137895),(619,12986944727088862855199),(626,33551491928950896100589612),(649,14094924823110016024614),(657,1035946125218201747),(668,123705862897680),(675,1076488417469587590),(676,128107534540968),(682,8781695141207319584934),(695,140754200338633),(698,136905372541121),(703,5030607103040759198264794079887496),(704,2251609936497483573855380341899308),(706,544988886930563125),(711,119989023840511190087385094),(712,115460976102887664130965566),(717,1639371844329701452),(718,1639371844329701420),(719,1639371844329504812),(720,1639370194458083372),(727,1080994217999302828),(728,1135037413527748780),(732,18777597050402363529304283675741339692),(738,77380144857947019029061768),(741,131957436235982),(742,131957436039342),(743,131407076188334),(769,11363649242107861958661),(786,10957829906074121445417),(791,247610980104290664207699984388),(793,1010265461698437987236542169120),(805,141303955062848),(812,136904768757953),(814,807226369888206533188024401961),(816,1751936540138848260),(817,16710443045),(818,1769950938648330244),(819,1787965337157812228),(820,1121523314164293729),(821,1035950524204638342),(822,1823994134176776196),(823,210013029621791),(824,1842008532686258180),(825,107606942218116409841975316),(826,1751958533056086060),(827,15385071001765033975876),(828,3448953),(829,9445746396615688069265),(830,3514653),(831,3547445),(832,1035932380182200488),(835,1657386792527716423),(836,3547409),(837,126941195826498353548787724),(839,3186967),(841,3252503),(843,139104864895060),(844,3350807),(846,3481959),(847,227806659927749087301925502988),(848,16979525716),(849,3547421),(850,3383583),(852,3547423),(854,3252517),(856,3350821),(859,3252519),(861,3350823),(862,30527590802285351592599560),(863,118210252169382),(864,1445681871416770568),(865,3481897),(866,33249260523574189116170278),(867,3547433),(868,124826092160020613624643610),(869,126035017979635242799349786),(870,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(873,126941712344346214680379418),(874,14352044320389790793794),(875,14499618272979467206722),(877,14794766178158820032578),(878,14942340130748496445506),(880,47834460512287),(881,160950945671151468505186172948),(885,1585320400853270560),(887,3137847),(889,28412966877252667945951263),(890,3547447),(891,756685010740740136),(892,224307217989731),(894,1878068121400131634),(899,262463237744553761983627837444),(900,1248986025796747394734326425294449235749904430),(901,3547457),(902,3187015),(904,2150183033198643116711202311913476),(905,1010274528383776625181474701374),(906,8892362091551220351172),(909,3252551),(910,3318087),(914,34155954825245761330094088),(915,3481929),(916,544971292261212177),(918,80273342496875),(919,1026900988382969956),(920,14610298737421724516418),(921,900800198816596040),(922,954843394345042004),(923,864771401797632064),(924,138548264091780),(928,1080944183911415920),(930,2941269),(931,25692699239112873404039188),(933,10738647061),(935,31133566489239492302766102),(937,1724930340168572950),(939,3514711),(941,118209782243382),(942,963850593599782998),(945,10067542049),(947,3514721),(948,819735405523927094),(950,1035908187637710950),(951,1008886589873487968),(952,810728206269186100),(953,107605761626495690282967060),(955,16912228447),(956,3449189),(957,3481957),(958,11437274089915827929119),(960,3468379745758382317590),(961,13245145088279206862868),(962,3449191),(963,126458267099304),(967,544971293066657824),(972,14610325770565971460142),(973,15385039458423552778281),(978,4464621031974131597329),(979,3481969),(980,4464530933592097202209),(981,1860053722890649650),(982,1117012568181407864),(983,1085493419378811013),(984,70125113953013925757911172),(987,25692699261640218597556232),(988,1116993323036344440),(992,1044962120432017577),(993,1544768760739938326),(994,115767265224433358701256726),(995,4169459608299785142320),(996,945894395627069972385188585566),(997,19647332235247982129479712),(1003,1396163716932083743),(1008,544968543952085012),(1015,11806461178467313909781),(1024,80273342496798),(1032,555399980357053359880263014483896390156354),(1037,18740379584593130716053524),(1042,544971293200973856),(1044,4464566962388981923885),(1051,544971293066526751),(1053,1153045214430617760),(1055,1441187618913255455),(1061,544971292596895776),(1069,107606942186589563183054925),(1076,544982289659494453),(1089,8892344063958369771656),(1097,1720437186371239983),(1101,544971292596764703),(1109,732949363068065805943653335046),(1113,59152694578462176571797440854736879652),(1114,1071983720276615337),(1115,8486403092793753395252),(1117,983027757818548728225922727940),(1118,1080990366486618164),(1119,4464621008333893271569),(1120,544971293066715167),(1122,9445818456959444811983),(1123,633896029395852146353091379345),(1125,9445602261084499468448),(1127,1116972980930379896),(1129,76473192180267822683013265),(1135,13577884562641187070032),(1144,1720442135247331383),(1152,16979361822),(1159,6004316230797366559186940187443204),(1164,732948758531360015135107252228),(1165,210013029621815),(1169,421967748591690496340153399992239440052228),(1174,11363649248705133223956),(1182,1441187618913443871),(1183,12618036868861838114889),(1184,1540282755446382614),(1185,210013029818430),(1186,3416421),(1187,3383639),(1188,3383607),(1189,3456759802112509794809503356636015011421011972),(1190,115465624150921100168577086),(1191,1396183508611162134),(1192,14094708639879789994006),(1193,1544786353395785750),(1194,1540282755446104086),(1195,1396149973036736534),(1196,118209782292615),(1197,3383679),(1198,391859900986613791),(1199,1013428127551529110),(1200,194071185047614),(1201,1067452075250319412),(1202,16644481144),(1203,1482872),(1204,1612349146651205702),(1205,3137657),(1206,2039860),(1207,12080578612),(1208,279805581928377254618262143007),(1209,2891897),(1210,3468402264857574031380),(1211,1585320401457348639),(1212,2271904730338006202848682145497134),(1213,106113677393950),(1214,675614717339238430),(1215,4501501003276764282912),(1216,4058720597062372016160),(1217,1544781406935744532),(1218,28412966877263664068984852),(1219,12581116359116990316576),(1220,15237506057473788264470),(1221,140754200109225),(1223,3416405),(1224,2892117),(1225,8597047484457519939624),(1226,272376128562311576242564104223),(1227,1044962121573015718),(1228,11400380605617169367072),(1229,15827743316089871400992),(1230,945892588104166460805685567520),(1231,127008023060630),(1233,14094852763866106617878),(1234,9445818439365111021737),(1235,1535780805421957152),(1236,240188780772708476631948460052),(1237,3407993),(1238,1585381974309847072),(1239,11363649248705133256724),(1240,66526158282805),(1241,544983389372448821),(1242,1720442134173589559),(1243,3137857),(1244,2629753),(1245,544971293200875552),(1246,4058707070319363227680),(1247,19949268407121976427069444),(1248,1400655222267109407),(1249,136905372737737),(1250,25994340227052891329839108),(1251,8633945523490613698722),(1252,136905372475561),(1253,544965795038658580),(1254,544965795038437381),(1255,9445818439364976648352),(1256,9445818456959310438560),(1257,1387138925356941332),(1258,105016045519015),(1259,210014103388211),(1260,9445872508951536042172),(1261,139100301197364),(1262,16979230772),(1263,544988887534665760),(1264,262470492037476332793191841836),(1265,16979525684),(1266,13134536697925339783204),(1267,7933005284632488460420),(1268,12282150975),(1269,945888952177100037259702812692),(1270,118210990096519),(1271,3088693),(1272,855784545856962695),(1273,210022760923198),(1274,1540340480276619346),(1275,1720437186975481918),(1276,1044947826982305928),(1277,1053947328648847525),(1278,3416373),(1279,9445872508950931939516),(1280,25692699239116721896177684),(1281,30528992889958886600376340),(1282,29319845709414273399390228),(1283,3514709),(1284,810736450055700532),(1285,954851638131720256),(1286,963858837386477632),(1287,106113812144224),(1288,127554691555464),(1289,1153060607592603709),(1290,3449209),(1291,262468981064678267941168398340),(1292,544986138285875220),(1293,3383655),(1294,210013029883966),(1295,210013029646387),(1296,1157531219388539030),(1297,9445872500154973159629),(1298,1531270607113969684),(1299,131957435981998),(1300,127005875314838),(1301,77379886544987041975279776),(1303,14094852755069543628822),(1304,118207634505758),(1305,83021986971678),(1306,9445818456958974943392),(1307,12101573072442572177416),(1308,8892235973167320187016),(1309,2398346975799809458208),(1310,1441205211435073591),(1311,2398346975800010735636),(1313,841868142865338991989878308928),(1314,12986944728738600452113),(1315,110511657238673),(1316,1396151622304153638),(1317,110512261300372),(1318,252563344724350999821138575364),(1319,4464621025928092581905),(1320,9126993941),(1321,1540284404713799750),(1322,98960409092148),(1323,1387154318989631508),(1324,36876406926329292692013126),(1325,1441205211434975263),(1327,1603349094557589572),(1329,1387141674270367780),(1330,138550679625751),(1331,2793801),(1332,108210298332287599078989862),(1333,1396149973036736550),(1334,89464237222577361335427089),(1335,4501442454832206561312),(1336,10920927384338698674214),(1337,1396151622304178214),(1338,1531274456545771573),(1339,1531277205324841013),(1340,13134568224770857803817),(1341,127558852092039),(1342,8412616123095850721344),(1343,1441187618040832017),(1344,1540282755446382662),(1345,19647332235247982129446932),(1346,3514697),(1347,544988886930685984),(1348,9335137992517053128864),(1349,12544240884268099321929),(1350,1153027620096827559),(1351,13909259409475521249300),(1352,12101519022649973981192),(1353,14362091615),(1354,8412616116498780954676),(1355,8412616117598292582454),(1356,8634116660276118233255),(1357,12101519022650443767878),(1358,89464680070542517336350758),(1359,1720442133703827487),(1360,544979540276461636),(1361,31133566403654604560826376),(1362,14094136722311680253975),(1363,1585320401457291344),(1364,1860038327513047062),(1365,1585320401457291296),(1366,12544222866021097775172),(1367,1531277205324840980),(1368,15384967400829514850324),(1369,1396146124611698710),(1370,116554742882388),(1371,1697908740726382630),(1372,14429634655),(1373,77380144848956865694474416),(1374,1720442135448969310),(1375,262466865186185465618499887131),(1376,127004733988935),(1377,12886466733),(1378,123709488226502),(1379,123709756727494),(1380,118210789040275),(1381,841868142865338988141386137620),(1382,16913186911),(1383,13356163207),(1384,2150190453584585897409895756611588),(1385,1333157302144147492),(1386,15237474527328594370598),(1387,10738647173),(1388,544987236119535654),(1389,1612350795918647366),(1390,1657386792527913008),(1391,1612356293946564678),(1392,9445872500153832251552),(1393,117107921231941),(1394,140754200436967),(1395,136905372786913),(1396,9445602264932722991264),(1397,633898146528692006746655572128),(1398,8892371098750475092164),(1399,4464575988282216226838),(1400,544987237797502998),(1401,13208377720165559099433),(1402,1080990368634101844),(1403,544983389372145686),(1404,12101573059248096681992),(1405,386578382959305069783817540949021254909969),(1406,1013430327111630998),(1407,1085494519158849702),(1408,12101424440460393652241),(1409,1135017616814973060),(1410,16040517807),(1411,1612349146651205670),(1412,3375225),(1413,100615380787239),(1414,210013231210558),(1415,9445602261084432236694),(1416,30528992813381748808515604),(1418,1135039057156775977),(1419,8855391997672062066729),(1420,4169428086951623770150),(1421,14429905059),(1422,9335106449725394895010),(1423,138551150149807),(1424,127006881923183),(1425,544971292261220383),(1426,1135032463845400645),(1427,14093821430754473132081),(1428,13208364209366676987945),(1429,11806425149670160670752),(1430,202317723689008),(1431,32946918338680239438708780),(1432,436899197338763296),(1433,1396149973036482579),(1434,544961945942654984),(1435,1531277205727518788),(1436,193520556793888),(1437,1585320401255964704),(1438,15033868384),(1439,1153060605445120093),(1440,115464959982556156892004372),(1441,3579091735398031024148),(1442,1333140809469730852),(1444,1720435537305067551),(1445,981897982156210240),(1446,1396183508611162150),(1447,11437229051169969717255),(1448,12987016787981436035104),(1450,210014908588079),(1451,210013029539887),(1452,33853944744784538091667500),(1453,1720545485649223727),(1454,2271892346101135253292025345753104),(1455,127008492937417),(1457,195720251220004),(1458,13909308940825890578473),(1459,11437229051170506792998),(1460,1612345298024325127),(1461,13208364209366677250121),(1462,743160465748410436),(1463,544994935452770340),(1464,1603340847884836932),(1465,980480551227314684194674253890),(1467,33853944681723146380099628),(1468,25636462686),(1470,210013029670971),(1472,1482836),(1473,1071984270166909129),(1474,1612345298225651719),(1475,92919471177861),(1476,108312969494662),(1477,1026940575633997924),(1478,3088713),(1479,122060220710935),(1480,118207567093831),(1481,1878056575655616589),(1482,495449289687171103),(1483,195720251220036),(1484,210014103388219),(1485,544996034964373542),(1486,2941049),(1487,579421832775745762476176982148),(1488,2150187984959095415146879673450502),(1489,14905446628855839596585),(1490,1085495069048758447),(1491,981902380337037398),(1492,118210789040263),(1493,118210990366855),(1494,51177306242105847302383458256748167174),(1495,63472786966907651102848931733105393708),(1496,1531274456948449348),(1497,33249260523596730044178473),(1498,544988887400448032),(1500,108207052178234428816678950),(1501,15034212557),(1502,8560329699926614810760),(1503,1616826354777767958),(1504,14942340134597927993410),(1505,14610298741271156064322),(1506,8892384591956164354210),(1507,1080983771162443888),(1508,2398346975800010866710),(1509,8560226111637156855941),(1510,1040453574143320214),(1511,70126110207819738898301060),(1512,8560329690579020873862),(1513,1589821251701473300),(1514,1044949476249747589),(1515,70126110207823587592184006),(1516,70126110207819738898407560),(1517,1589821251701587988),(1518,29319919527918515347783700),(1519,7674750867053080666247),(1520,126451421405214),(1521,999917328266616967),(1522,963886875000152150),(1523,131957436063918),(1524,886461785994385625646570528800),(1525,12027664488512367419431),(1526,11437445232199360462895),(1527,11437445226701466550279),(1528,12986944721041146249247),(1529,544988887534764064),(1530,3088737),(1531,51177164312283063796289460847652298758),(1532,1585320401457291329),(1533,9445746397715132653728),(1534,110513066606725),(1535,64080447947945132722143376),(1536,42540427909024748703890405990354649232),(1537,76473450475217251263070368),(1538,118209782218900),(1539,1035941177416278153),(1540,8486515702033475092617),(1541,14094352912690812010558),(1542,1540298698834763798),(1543,14899929271),(1544,4464621025928227135520),(1546,14430027959),(1547,1049456924167422089),(1548,1035950523265114246),(1549,1035946125218201734),(1550,279805582297433744278649307167),(1551,544988887534706720),(1553,10738630791),(1554,8560194582591139020881),(1555,116560313360519),(1557,3579091736499086336022),(1558,1121527164670107745),(1559,12986944724889504325663),(1560,1013427027637182597),(1561,1720437186371412047),(1562,33853944744784538091667493),(1563,197370525368382),(1564,12544240884268099248148),(1565,1603340847884836900),(1566,67078330368062),(1567,9445818456959444656288),(1569,1441187619047604241),(1570,2547833),(1573,1387141674270367764),(1574,1396151622304178198),(1575,67),(1576,1585320400987529281),(1577,12987016787982039638033),(1578,1441205211435032629),(1579,544988885588303925),(1580,1387155418836803634),(1581,110512261218452),(1582,1531270608053633077),(1583,8412679160296561352741),(1584,544996034964373574),(1585,9445746397715132317841),(1586,12618036865013211799574),(1587,14430101654),(1588,123708011364500),(1589,15975272215088604815391),(1591,19647332235249081641074710),(1592,11806208975237504303121),(1593,1153027618216861745),(1594,15385134050509878386741),(1595,14899929223),(1596,12544240887016878391369),(1597,11806353092075787255839),(1598,14429773959),(1599,12684845202),(1600,1387144422915194900),(1601,14093857468346309992470),(1602,1396146124410314774),(1603,1139534415682830529),(1604,544971293200973841),(1605,797203658860396575),(1606,1139534415481462938),(1607,1441187618913443888),(1608,936859236700815493),(1609,2398355981899552522260),(1610,1153045214564843713),(1611,13577312605486161862673),(1612,13134590742770001485897),(1613,13577312605486631624745),(1614,9187518998432269648040),(1615,544988885588287536),(1617,1035949974515990728),(1618,8892375602350102446216),(1619,8560329682331811217544),(1620,110511657238663),(1621,110513200824455),(1623,123160269398222),(1624,544992186539229222),(1625,14429962423),(1626,1044949476249731241),(1627,13221675141),(1628,118209782030471),(1629,66524815990815),(1630,110512261300374),(1632,981901280825409620),(1633,262470492037476332793527459884),(1634,1044935730676441223),(1635,792726454291046533),(1636,12986944728737324982289),(1637,122060220711095),(1638,1040457421293019305),(1639,13909236889828251287559),(1641,127008023060627),(1642,1441187619047702559),(1643,1603411766250586148),(1644,2271892346101135253289826121170960),(1645,968374535937245319),(1646,1585329197751713809),(1647,1153045212618539184),(1648,70126220897290830721892486),(1649,8560081978854747472005),(1650,1724914394967982116),(1651,127008022913193),(1652,77380144848956866029813934),(1653,544969643463712806),(1654,1153054010859307153),(1655,1616859344019447902),(1656,9482495749231247278216),(1657,74960817064825511073480744),(1658,4464566959640202780692),(1659,123314344747336099095494722),(1660,13134545706772720951337),(1663,118209648001171),(1664,123708011348104),(1665,4464621025928227135519),(1666,1720563079982800927),(1667,66526292402207),(1668,9664471073),(1669,110025384171170425272369220),(1670,981897982155816976),(1671,1657386790648406055),(1672,7464206541841843005539712053641282),(1673,767606847874518221259964399634),(1674,122060220457095),(1675,122060220211335),(1676,484580867991042345405566264820243863289892),(1677,1040455223679312073),(1678,117108726890629),(1679,210014103625815),(1681,262472003526792244406432153644),(1682,8634089656273022886021),(1683,1585320401457225760),(1684,13909331475868269846596),(1685,792726454291169425),(1686,252559716987521837668862312452),(1687,263407902779857504551511232188004648206913078919807008),(1688,12617996332616565121031),(1689,1135017066924613713),(1690,596758434119235748101247860910),(1691,262460819745340580137078677510),(1693,13577312605487772540976),(1694,92919471194247),(1695,1035945575865442455),(1696,262470492037476332790507159556),(1697,122060220588179),(1698,11363649242107862130708),(1699,11363649243207575085076),(1700,1153045214430625985),(1701,299614134230816775455837233205),(1702,1540278906820091977),(1703,105565801316527),(1704,1044962121572753543),(1706,17614096571487847391846150224063021060),(1707,120960574890117),(1708,8117526773515532419205),(1710,1603336999258267693),(1712,4464526443736230821908),(1714,102762089250996398223433765),(1715,15237474527328594370622),(1716,1472713363241877508),(1717,2150187984958800258232302042628102),(1718,14429905062),(1719,544986138285875253),(1722,10738622600),(1723,13208377720165559361609),(1724,10738532373),(1725,10920936392637465042952),(1727,2292182188181463838263381710028846),(1728,4501514517374181236809),(1729,12752183443),(1730,87970997739655),(1731,11363649245956354228265),(1732,12544240880419607224340),(1733,1643872141999194156),(1735,13134536697924198506501),(1736,210014103412795),(1738,17613609726801645310645872814238875652),(1739,11806425149670295044137),(1740,14610330274165867102252),(1741,1153060608667254845),(1742,1657386792661942317),(1744,12986944723789992796192),(1745,1328620168083259436),(1746,262474118076930293647676858374),(1747,1819512527936544812),(1748,544987236320862230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2549785,get4 s2549785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2549785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1e438864f10f5 0x4be31b85b5025d 0x205c27586110ff5 0xc05d83a589d6) (w 0x2ee07b87388007 0xf2a21fc4eb0ff5 0x39459943cb8192 0x11b600e83b08883)) (q (w 0x28aa101c01f0405 0x7c4fd468d803e 0x1ba600f8aea8d67 0x3237dc01f1639) (w 0x7c463400d803e 0x9ee00f827a8e03 0x5a009c01f0025 0x7c5e24017803e))) (q (q (w 0x1c5e00f8c028e1f 0x234a39dc01f173d 0x7c4e3473f803e 0x1e7600f8d248f23) (w 0xa6a00fc01f1531 0x2d44df429b8522 0x92c19d4831989e 0x21e600687708677)) (q (w 0x1b3a461c2650bb9 0x184456648c785f2 0x24c61e5847c91a7 0x24d600680170ed1) (w 0x1db24c6c0170e71 0x268600680170026 0x333a1ddc5690775 0x15e465249c78516)))) (q (q (q (w 0x4c43c49fb8112 0x5c37b4879802e 0xc543c84a2b801a 0x232a516c345067e) (w 0x28b417286fb0f22 0x232e022849085cb 0x263600680131319 0xa7c5d682070645)) (q (w 0x297629d81669483 0x298616a82db0d9d 0x452441c0891105 0x185453e4a998106) (w 0xddc66688b695d7 0x27c607b89f0916f 0x1eaa589ccbd1139 0x91404e47ab94ba))) (q (q (w 0x17e1de805f088a 0x141204ec0d31061 0x1ef406287670ec6 0x2bc406f861b1432) (w 0x56422c87da8ec7 0x316c5214159877e 0x1ed4062898f0c2a 0x290e231861b1432)) (q (w 0x1faa52ec0df15e1 0x17ca3f5c0830c2a 0x226258ec4550af2 0xbd449840bb8176) (w 0xde625c846306f2 0x24c64858ccd1211 0x2cce16d817f053d 0x2d1e5928ccd1251))))) (q (q (q (q (w 0x1e3c192825f049d 0x93e53f8a61029a 0x23923c7c0131455 0x4c49a4a2b997a) (w 0x2d1e5a38898926b 0x1bea101c3150405 0x30ba516ca2d161e 0x2d4e1a68573184a)) (q (w 0x210c5b0c61110c1 0xc5b04b758006 0x2dee0b88cd696c3 0x21025bfc1b50579) (w 0xc343d54b9f8c22 0x1eae15982b50c76 0xa1e1e58671050d 0xf2e26c84eb1011))) (q (q (w 0xa1a469c48711a5 0x11f2143c0cf0192 0x1d8a5d6c35b019e 0x57c59e8763897a) (w 0x80e18b8202967b 0x43a59ec3a51679 0x29761d28b3d14ba 0x2bc406f8d3d0e71)) (q (w 0x297406a80d90c22 0x29761d28b75167a 0x123444e83791485 0x3a44c7894718b6) (w 0x1ed43d980df01c6 0x313c231861b15e2 0x17c53e4a438ffe 0x27c40d9835306ee)))) (q (q (q (w 0x220423e848d0c2a 0x1ecc075898f128e 0x118c30d8af10f6a 0x1d8c451897d02ba) (w 0x36408481030e6e 0x2dd452180c501aa 0x290a081ca5d074a 0x290e5ba83a514ba)) (q (w 0x2c4c23e83a315d5 0x2bc43da80df131e 0x290c06284630c36 0xe945ba8a5d0206) (w 0x290e3b18a088207 0x297651680eb10c5 0x7740f2856d0329 0x258c2b685ec95d7))) (q (q (w 0x21c24b1c87b10e6 0x1d8e08183a50ec6 0x2bdc40e80df14b9 0x21fc3b186530ff6) (w 0xe9408188651486 0x741d6410396ea 0x35521d2c35b08fa 0x10c4236476386b6)) (q (w 0xd841c4846f08fa 0x1b5c332871d0f3e 0x59c35a86b90d76 0x18ac204853d0462) (w 0x26d40728645156e 0x1ed44c7800305fa 0x12c3de8a8512b6 0x1ecc4a38463091a)))))) (q (q (q (q (q (w 0x19021b0caf10c36 0x1854405446d8b7a 0x2b6c16f85a08a7b 0x20341bb832715ba) (w 0xbc4514805f04d2 0x5140ae85391026 0x27ec4f881b301ee 0x200c40080891956)) (q (w 0x263c1d2405f9012 0xe963de8a850f6a 0x14e630a8c5b11b5 0x12c1a480cf137d) (w 0x118c57880b5091a 0x1e7e30d87b3128e 0xfa41d849b591a6 0x2a7c3158286937f))) (q (q (w 0x256c3da898f136a 0x2bc4246804b0692 0x1ecc4a384631a9a 0xa1e08188d30c36) (w 0xd2429e80e306f1 0x286423e83590096 0x12343da898f050e 0x186c3d9894708c6)) (q (w 0x363a143c8d315e2 0x216c1e78671004a 0x18ac32284090a72 0x1e7c54f83030bee) (w 0x256c3da8945131e 0x12c1a480df16c2 0x1ecc4a38463091a 0x2bc405a82870c36)))) (q (q (q (w 0x1c4a29ec10311a6 0xc0c071879f8ce2 0x256c29c836305c6 0x1234025834901be) (w 0xb8e1f6894708c6 0x13946978d5d064d 0x14e629086450b82 0xc0431c81a9160d)) (q (w 0x18e44fb85388c73 0xd3405b85210dfa 0x12d41f6894501de 0x2864171847c816f) (w 0x118c3da898f0a7a 0x234c578861b0f66 0x3be1438b610206 0x1e3440683830da9))) (q (q (w 0x1ff41a48a2900be 0x286c3df870b0972 0x186c3dd87a70f66 0x1dbc2b98cc480bf) (w 0x1fc2171c8d91212 0x44c0ae87e31106 0x222a1a6c7eb06ee 0x92c12f834d05c6)) (q (w 0x27dc27282df064e 0x5243388d6b06c6 0x18ac32287130812 0x17c54f830301c6) (w 0x256c5be87bf0e16 0x1234025834901be 0x186c3d9894708c6 0x31441f6835315e2))))) (q (q (q (q (w 0x35406c8a1908fa 0x263c14380ef018a 0x2d843de87670f6a 0x40c30d846311a6) (w 0x234c246834906c2 0x186c3d9894708c6 0x3be21f805f8206 0xa1e6668a271169)) (q (w 0x12c02f886706f1 0x11e43d98947091a 0x263c231847d016a 0x3bc578861b0f6a) (w 0xb8c62d886a85c7 0x31406f80031086 0x1ed44c78af108fa 0x17c07784630c36))) (q (q (w 0xd3645b8a9485c7 0xc42180c518b5 0x34421b0caf101be 0xef43e48d1f0842) (w 0x219c441887b117a 0x10fe51488750112 0x38c2bc8159016d 0xd8c3e4867110f6)) (q (w 0x1d9c3df870b0f6a 0x2240258b7d0f7a 0x21c467b86990d76 0xd4c1d183ed087e) (w 0x286c4ad87bb0f4e 0xddc51488750706 0x28644338af101be 0x118c246834d06c2)))) (q (q (q (w 0x218c30d87b3128e 0x3bc17180031086 0x21ca05bc10300be 0x10fc43880b716a6) (w 0xe0c1b08a1907da 0x286c0448a2910ea 0x1e9c3de876712b6 0x12c1bb80df0f76)) (q (w 0xd341d1835315e2 0x1ecc4a38463091a 0x210c43181030c36 0x3bc171805f0006) (w 0x2dc68287fa816f 0x1ecc4a3895b00be 0x2de4d9805f8c36 0x2454488897b0e2d))) (q (q (w 0x110a077c8a3105e 0x54c31e83af0bb2 0x124409a83230082 0x4741088207041e) (w 0xa340c2876305ea 0x1e9c62c82a7051e 0x19fc3518947150a 0x1ecc3de87bb0e16)) (q (w 0x118c16e861b0f7e 0x13ac26c805f0006 0x1a6c36b873d08ee 0xfb41e786b10db6) (w 0xd6c1a384e909c6 0x193c458410386b2 0x3334406411d8cb6 0x251c2488c6506ee))))))) (q (q (q (q (q (q (w 0x186c51687b301be 0x202c3ff897b0ca6 0x1fdc23183590206 0x40e275881709b2) (w 0x369c6918b550645 0xa340138711135e 0x256c62c82a70bf6 0x1efc3d9870b0cfe)) (q (w 0x321c3ff82dd0c36 0xfb436e88170206 0x134402f84b308ee 0xd1c27484e309d6) (w 0x35bc02f4103816e 0x13ac3fe83cb0206 0x4d62de85d88207 0xc27581030ff1))) (q (q (w 0x56651488328207 0x28b2171c15f1459 0x32f45158b13104e 0x1c4c03789be85eb) (w 0xd8625e888a869b 0xd1c65d82dd17ed 0x123421fc04b0797 0xb8a221c463128e)) (q (w 0xde407187ff0ca6 0xe8c1be8b4702b2 0x12c1bb80df068e 0xbd43298b1282b3) (w 0x1f244c942e39456 0x28a41e088ad114e 0x57c44e80891106 0xddc221815905c6)))) (q (q (q (w 0x251c50d895b091a 0x1ecc06f867f131e 0x186c57887bf0f6a 0x40c02f800308c6) (w 0x10fa0acc0b706a6 0x251c24687bf0cfe 0x2bc4231861b0f66 0x77a171c05f0206)) (q (w 0x24c217ac02f032a 0x2dc1ac837d097a 0x251c246837702b2 0x40c231861b0f66) (w 0x14e627286448887 0x17144ec801b0329 0xf3c12086fb0ce2 0x7941c18447035e))) (q (q (w 0x2240f3890b077e 0x38c1408a290af2 0x228c48883cd11b2 0x12e4417891501de) (w 0x12cc14b846314ee 0x37c1f6834706a6 0x242a077c04b06ee 0x3bc1b38a771452)) (q (w 0x256c2468443087e 0x19fc4c789471436 0x1efc3da87b301be 0x17c231861b15e2) (w 0x3be0ac80b70206 0x123407180e906f1 0x1ecc4c789470ffa 0x118c30d8af10f6a))))) (q (q (q (q (w 0x3bc05b83470206 0x6a435b873082b3 0x144c29084b900ae 0x223c446838313ee) (w 0x12c1e085690ae6 0x286c4ad848d06ee 0x186c57887b3128e 0xc23189fb112a)) (q (w 0xfb41a383530206 0x5644428089016e 0x2de077836101de 0x10242ed8c730c89) (w 0x2dc6b740ef8802 0x111c12040b780be 0x93c342834c82b3 0x199c33686650606))) (q (q (w 0x32c0698165013a 0x212402f82e308fa 0x1ed44c787bf0e16 0x12c3de8a8512b6) (w 0x18843d98947091a 0xc05b8af108c6 0x1bec600409d8206 0x1cfc3298717161e)) (q (w 0x274423815f10c2 0x2bc406f88451032 0x12cc0818003016e 0x17c1e58868813b) (w 0x123402587bf0cfe 0x118c31087b3128e 0x35aa0b2c10315e2 0x2a2442e836701de)))) (q (q (q (w 0xfb425c88610ca6 0x57c08780c508fa 0x2744268165108e 0x37c42288490966) (w 0x256c50d87b5131e 0x123402587bb0f4e 0x118c31087b3128e 0x40c00180b715e2)) (q (w 0x1ed44c7805f14ea 0x214a04ec4630c42 0x1ed44c7809d14ee 0x2dc02f84630c42) (w 0x352c414409d8006 0x7bc1fc86fd0df2 0x1aec116863b060e 0x1eac15a82b30d6a))) (q (q (w 0xa2c231848b06fa 0xe9a05bc4e9189e 0x19c43b183cf07d2 0x2dc24883a501ca) (w 0x313c23189c70006 0x251c3df86f50f6a 0x186c3de8a850f66 0x13a4271805f013a)) (q (w 0x1bf429d8388816f 0xacc35c863b0e3a 0x13a424587ab056a 0x1efc33f8c5881df) (w 0x3502081c28b0c36 0x11f415183ed004e 0x3bc24880e501a2 0xc27184e9016e)))))) (q (q (q (q (q (w 0x313c23189c70516 0x251c3da898f0cfe 0x186c3df86f50f66 0x1c4a001c09d00be) (w 0x19c433386cd061a 0xa8c0388027041a 0x317423b83ed17ee 0xc5408af101ca)) (q (w 0x313c23189c70516 0x251c3da898f0cfe 0x1bd43eb87b312b6 0x27402f861b0f7e) (w 0x1ed44c7846314ea 0x18fa001c05f0c36 0x186c3d9895b030e 0xc02fc5890b1a))) (q (q (w 0x159c67085528007 0x2de513854e813b 0x2592077c605102d 0x181439c41658006) (w 0x8b607b80f3030f 0x25bc0b2c60b02c9 0xdac1de424f8006 0x52c40a42e3889a)) (q (w 0x314425e8bda869b 0x24434f436188c6 0x2a7a1bcc4c106be 0x12a42a243898ea6) (w 0xefe3a28ada874b 0x1eb21e5c5c70a9d 0x147a1f4c44b08a6 0x269a1f6c64f08b6)))) (q (q (q (w 0x2572200ca8b086e 0x10fe44b881505f6 0x2b7a221c0eb1029 0x13ac40a44778b6a) (w 0x15dc32a86288917 0x1f403a87388a77 0x12f40ab84008a7b 0xefe1df847c8803)) (q (w 0x17622e2c26912e1 0x275c15945c7840e 0x18e60ae87da8bb3 0x85c04e80070329) (w 0x21fa31dc1e303ca 0x17dc68c416582ca 0x1a6e21087c68d0b 0x11ba34fc2310c81))) (q (q (w 0x343c69646db8462 0x1d1637088148e7b 0x1a323a9c2550651 0x27ec441815f08aa) (w 0x1f2625584cc8f57 0x1f8e26284cb10f1 0xe223f5c0031275 0xe262438817159a)) (q (w 0x13ac5ec837714b1 0x205c2bd808918b6 0x1e0c5b547f191ca 0x24a42da87f106b2) (w 0x3441c480df1452 0xe2623184711132 0xe2417e895d102d 0x2b344fa83c08713))))) (q (q (q (q (w 0xd4c592857b0112 0x1b9c4a38a0708fa 0x121c06882a10dbe 0x93c1c485fb08c6) (w 0xe821c4c24f05ba 0x1e0e1e083c50822 0x24e22a8c5b30aa1 0x247c3f586550712)) (q (w 0x2760da809c8713 0xacc37689fd18b1 0x1faa3f8c28b05fa 0x1e0a1c4c3890c0e) (w 0x3dc0c8836f194e 0x20a604485730f72 0xd82434cacf06a1 0x22de127836181a2))) (q (q (w 0x93c1c483611229 0x78c11c81c08713 0xbec379423983ce 0x234e2ae8ca68de7) (w 0x24ea498c5bb13c1 0xe261c480030c96 0xdf449f85f7081d 0x120c40b440f9b02)) (q (w 0x93c4aec46309b2 0x1f441b343898712 0x1d563aa87570d3a 0x1154441868d13f5) (w 0x29dc21c898692cb 0x25be0a2815b0fe6 0x25c623d89910a01 0x17d24bdc4510a3d)))) (q (q (q (w 0x5c46534987889e 0x269e29d87ea9323 0xefa4d7c5670c51 0xdf4592846301a2) (w 0x159c494898b11ca 0x24e43148571123e 0x269c3f58389049e 0x27453d863a877f)) (q (w 0x18ee3038567036a 0x22c41df88b71229 0x31403087b6877f 0x1ede0af8c690226) (w 0x77a4d3c17f13c1 0x31924d9c16d02de 0x1edc3c480df0eae 0x247c592837d1aee))) (q (q (w 0x24e42b385711252 0x2394231853b0cb2 0x18ec0b489288a77 0x262c4728297090e) (w 0x12f4532897482d3 0x24540b484d901a2 0xe24127898b0a76 0x35020b4c7eb077e)) (q (w 0x93a1c1c3850706 0x37c514438581a2 0x251c40a84eb1282 0x15f41c2847d0e86) (w 0x238c1ac852508c6 0xc0b489130c9e 0xefe25489f68713 0xddc2a8453b9aee)))))))) (q (q (q (q (q (q (q (w 0x256c24686450aa3 0x34423e8743128e 0xc0c29d8927036a 0x24dc1c4881509d6) (w 0x244c329864f115e 0xd640b4824f08c6 0x120a1c4c00311c6 0x118c29dc81509b6)) (q (w 0xc12783890ae3 0x120e24188148713 0x1d1231dc0030ae1 0xe243a2c8970006) (w 0x1d5424643898006 0x91c15d475586fa 0x249c0da88b5050e 0x249a143c9370eaa))) (q (q (w 0x1d5c46987d113ee 0x1ee44a0807d0322 0x13ac181828701be 0x193c4578937102a) (w 0xa1e00184630ca6 0x238c14385711225 0xd8448942878006 0x2474143874486c3)) (q (w 0xc1c4824f02d2 0x15a44c88d18850f 0x17dc31585bb0b7a 0x2a7c3378645124e) (w 0x1d5c4a287d113ee 0xc0c27588cd0ea2 0x1fcc16e85c48713 0x28a40a2815d124e)))) (q (q (q (w 0xe244a080df197a 0x224127881509d6 0x10fc1c4c003126e 0xc329864f115e) (w 0x14ec489443f82d2 0xc231843f0a77 0x1fc444b443f849e 0x121c06f88290ae3)) (q (w 0xddc1a989848b8b 0x20541e183c509d6 0x17140688cbd0a2a 0x2242318653115e) (w 0x9c23e45738ae6 0x27f44c782a3027a 0x286c4ad8366827b 0x24742b9853a8b8b))) (q (q (w 0x5a41278463087e 0x2502143c2870006 0x1364489443f8f86 0x2f2229dc8af0ca6) (w 0xc245457384d2 0x280c2ff82a48917 0x131426587ac8e8b 0x1d5e22188968eab)) (q (w 0x238c1c4c9fb0711 0x11f444b835306b2 0x1d4437a898f189a 0xc23189410eb2) (w 0x244c2458385049e 0x40406e47b78006 0x292c65e8d7505ca 0x11f41ac88e30112))))) (q (q (q (q (w 0x25043a8898f01a2 0x11c43db88af02be 0x93c14b8463090e 0x122c143883d02d2) (w 0x249a3dbc0031226 0x251c246837d1452 0x118c1ac847d0e86 0x12340c0879e8f73)) (q (w 0x19fc4a3895b0e8a 0x118c23e874d0e86 0x1d1600188cd049e 0xde43a283530711) (w 0x3a407187f305ba 0x20540a2815d0606 0x118c3dc88e3197a 0xde600180df049e))) (q (q (w 0x256c33887131501 0x1b7c1af8363128e 0x39416e8c591402 0x225c14582fd01da) (w 0x2334127846306f2 0x1edc00189130916 0x28b43ab4379870a 0x37c1bc88af02be)) (q (w 0x20f40b489130f6e 0x93a1bcc003050e 0xe161bc848b1856 0x249a179c2f3118d) (w 0x65c0da85b3160e 0xa0451c85790be6 0x224210843d126e 0x286c3b088e30a06)))) (q (q (q (w 0x1fcc3a1898f12de 0x5140ad8a77097a 0x20f42318897145a 0x22dc45784430006) (w 0x122c1bc838501be 0xc1438169049e 0xa1e18189f6849f 0x93c1bcc60d1239)) (q (w 0x5a2127c00302d2 0x103a1c2c24f0c0a 0x286c11d43898b6a 0xa8c58886df06c6) (w 0xa2c0bc85210c4a 0x110e0bb8922881f 0x122e0bc83590e8d 0x256c24780df06cd))) (q (q (w 0x2be2312c9471436 0x10e4580471380da 0xa6e4a4829a8e8b 0x122c3abc5ff1405) (w 0x4ae368812a8917 0x1e7e0b3817f1b45 0x1ede0bc83590915 0x1d8a3dcc4c50f1d)) (q (w 0xc3c21f4763868e 0x2a34340443f89d6 0x164c3b947c3857a 0x1d4431a867f128a) (w 0x25d424784b30eb2 0x19fc15347f188c6 0x1fc44a082d30eb2 0x284c3b947f182f2)))))) (q (q (q (q (q (w 0x3443db4829854e 0x10fe075843e8f6f 0x18ea241c4630905 0x22d64f1863b8c0a) (w 0xa2c21f48b78006 0x1b1c5a28112887f 0x11ec3f8874d01be 0x86431a84b301a2)) (q (w 0x118c19f83450406 0x1cfc3f9826702f2 0x57c41e8717126e 0x37c3f842198006) (w 0x86437d8b0f01a2 0x205421f889709d6 0xc489815f107a 0x217c45b861110fa))) (q (q (w 0xde43028003049e 0x1a1210cc6050006 0x191432185bd0b76 0x14ec241443f8cde) (w 0x181410c86531226 0x86600189e30006 0x120e508879103c9 0x120a29dc2031b05)) (q (w 0x24ba342c089003e 0x86630282190006 0x144e50d895b0a25 0x22de09c809115f5) (w 0x251423d8b3f0ee5 0x154a463c9fd131e 0x183448440b7816e 0x34009873291a7)))) (q (q (q (w 0xc4574923802e 0x2bb210cc6050432 0x13ac1a9848d06ee 0x251c503881508fa) (w 0xb7415386df0dce 0x118c45a891301a2 0x238c4f181790432 0x193c1b0447d8c0a)) (q (w 0x181423e891c86c3 0x22d64db8a1e88fb 0xe0c25c862b0235 0x5243f8848d01c6) (w 0xd7c40a84eb05ba 0x231c501875106c6 0x864466892f08c6 0x46e068852102f2))) (q (q (w 0x1b8a1b0c3610431 0x57418187f304c6 0x12cc5448815028a 0xa9c3738a0708f6) (w 0x5e410c88e308c6 0x46c31d891305a6 0x247423e892706c2 0x21f4068860510fa)) (q (w 0x154208dc60d0c0a 0x18ec4214361832e 0x11f657087b88707 0x21344e1838310a5) (w 0x1eda08dc11b10be 0x217c43e837908c6 0x24c208dc11b0c0a 0x1bbc4fb43838b7a))))) (q (q (q (q (w 0x12c41845518666 0xbb616682ec8097 0x16e231dc28b18b1 0x22d454145b78b6e) (w 0xb740a483230b73 0x99440a84eb0606 0x21f442f8219126e 0x21f406886050236)) (q (w 0x287c150411b8c0a 0x1c144ad89fd0433 0x285a3a8c3230e06 0x82c5bb47b78696) (w 0x18be1a3862e8f73 0x14ea3f8c3491499 0x15a4342453b802a 0x22d62708c528d0b))) (q (q (w 0x35fa388c3470e21 0x16242db48c78b0e 0x8a60d282288b6f 0x50a11dc1790475) (w 0xd1c1644143828e 0x1ac6a042c9965a 0x3dc04e43478862 0x24bc127811a813b)) (q (w 0xeb208dc6110c0a 0xef2127c3a7068e 0xc921a3c11506ea 0x18ac4f043758b72) (w 0x6845df8af28b73 0x25d63b1824e92df 0x31aa4c2c0d110c5 0x1e9c3784991861e)))) (q (q (q (w 0x26de10286cc936b 0x294c55b83610c89 0x1ecc4ad894709b2 0x26fe001811a86c3) (w 0x3132274c4e90fe1 0x251441447f181be 0x6b2414c17913fa 0x5bc16041ad8086)) (q (w 0x26764ce8508938f 0x22aa13dc27b0159 0x13a424848ab82ee 0x1246300828f12aa) (w 0x13a626284cb1981 0x275e54f84eb1819 0x77c017821d0329 0xdd616e837493b3))) (q (q (w 0x27c616b82df0d9d 0x27d616c82e10d9d 0x268a4fdc28d0541 0x251c4ad84931582) (w 0x284e1f289e09403 0xd8250bc2dd1895 0x13643d9895b1286 0xad4026849286c3)) (q (w 0x27f46404a1981da 0xd2c2464a2b8dda 0x10243cc43498692 0x1e6624989a31176) (w 0x250a516c0df1615 0x1e644d1848f046a 0x2e8a3ccc94712b6 0x290e195832505ee))))))) (q (q (q (q (q (q (w 0x123e2718469091d 0x11a43cc804b0919 0x12e4a38c4f09c6 0xa7c5ad81c502cd) (w 0x199435a82dd0fde 0x256c33f870b189e 0x29cc17e828b0f66 0x11a630f87bf0dea)) (q (w 0x17742ed85991b31 0x6ae39881ab0862 0x10c633380e91175 0x1f5a253c46b094d) (w 0x2ce45b944e3988a 0x29aa2cccd270a12 0x327a3ccc30d0332 0x9a43ec47ef84ca))) (q (q (w 0x285c3b44a4d84ca 0x294e1698836942f 0x27be30f89ef142d 0x4ba50bc0ed169d) (w 0x2e6415986430912 0x110c33683070c5a 0x4be1458a1712b6 0x12c6a682ff1a81)) (q (w 0x1804147802506ae 0x5e46c3879b054e 0x19fc36387b5189e 0x187c3d989470f7e) (w 0xd5e0bc852e8097 0x11a2244c203057d 0x19fc625829f0046 0xb74145861f0f7e)))) (q (q (q (w 0xbf4626844101da 0x31c066866c88d3 0x37c4eb880494b3 0x73c02088ca94bb) (w 0x16430082c3032e 0x65c16140418542 0x3140868061039e 0xc8c17883010082)) (q (w 0xb74514884f04ca 0x1c2c4778c4f11e6 0x29743df867f0d8e 0x187c3d9894712b6) (w 0x26fc30788f510da 0x12c41884908083 0xa9c0128a9f05fe 0x5e43cd85fb0c02))) (q (q (w 0x19fc36387b51b0e 0x1ecc4ad89470f7e 0x1834475404b8c3e 0x213c16e804b0587) (w 0x297402085d11452 0x251c47785370556 0x21b430f87b312b6 0x1064df860f11ea)) (q (w 0x1bd40208469110d 0x21b429b861f0f7e 0x1064df860f11ea 0x10d432e806b014d) (w 0x51c38f866d0122 0x18ac36886cf13c2 0x16ec2de8d3101c6 0x28bc321848d00e2))))) (q (q (q (q (w 0x256c10286451286 0x13ac3638689128e 0x1efc3d982f10406 0xcfc3f28b17100a) (w 0xb9439f884f0c3e 0x194c41588ef189e 0x12e16989bf11e6 0x2012038ca5913e9)) (q (w 0x187c3df86f50fae 0x21b402580a7910e 0xb94053404b937e 0x29e32989bf1056) (w 0x816153845f03a1 0x2c5c10281790585 0x816474882b0e7e 0x110425383070255))) (q (q (w 0x5cc097846b01ca 0x1f846c3829f0046 0x814443828b0f32 0x23bc62788f30096) (w 0x19fc36386f5109e 0x187c3d989470f7e 0x14dc43688e9014e 0x23bc038404b937e)) (q (w 0x4ae67a82c281cb 0x4ac0728d870585 0x221c1458799142e 0x1bd433f804b0e2e) (w 0x29c427861f0f7e 0x20ac6278041113e 0x183c43688f511d2 0x32ec4024041937e)))) (q (q (q (w 0x21b447a80411416 0x10630289bf0c1e 0x1bea025c28b1b0d 0x29e1a18345047e) (w 0x39637d832f0371 0xd92095c0cd0c05 0x1d02097c2a7051e 0x33411d41b981ae)) (q (w 0x27f4361869d1a8a 0x81614586ed0de2 0x276211dc0891471 0x158c00f85ed0b46) (w 0x7c40fa831a803f 0x10d616e8880851f 0x5ee0bd835d0a61 0x145a22fc4470785))) (q (q (w 0x9042f84469888a 0x1236187896e88d7 0x192248c15f0e2d 0x1bea032c6c70342) (w 0x2d8c03244a784ea 0x56c38b465d82f2 0x24fc0cb8aa49063 0x256c4a38ad515de)) (q (w 0x232e26c861f0f66 0x10bc49fc4bf0a15 0x2766126832892df 0x1ffa505c14b0ff9) (w 0x1f145174a178296 0x1f1618780eb12a6 0x17c24a9c30113b1 0x6b40e549ad935a)))))) (q (q (q (q (q (w 0x2af42fc8624835b 0x36042fc83888c4b 0x1f1627587c48713 0xcac192826105e5) (w 0xbce219893e84c3 0x10c645d80e30861 0x5e46c3812f0f35 0x1ac1ae8a36825f)) (q (w 0x256c4a3899c9177 0xb7c12c832a927f 0x18fc11a846e84b3 0x211c328885c88df) (w 0x134c25b8504933b 0x5bc11d882689a7 0x4c609887a893b3 0x1ea660884370a02))) (q (q (w 0x28be31187bd0ece 0x191211dc1af0475 0x91437d4a598622 0x2bc1a2834314bb) (w 0x29d613f808302b6 0x27c20dcc0db0371 0x2de441f8b2316ae 0x27c417c87529503)) (q (w 0x285a130c6dd04c2 0x34ac00c475382ae 0x2c008816d02de 0x2a261408a17802a) (w 0x237e2c3858911bd 0x1892130c2f304c1 0x189658482f392b6 0x120e24183150579)))) (q (q (q (w 0x3352546c15d0a31 0x3ac5544a9f85ba 0xabc2a24aa589d6 0xb42157ca1b1312) (w 0xb5c41242d1862a 0x194445742f785ee 0x55c3e545458c92 0x19d436c464985ba)) (q (w 0x230c29581d08db3 0x1b0c21b8265146e 0x10fa295c7a70e4e 0x11c409443f943a) (w 0x1a401447cb85ba 0x6041ae80cd011a 0x7bc16a829e8053 0x59c69686b50302))) (q (q (w 0x110415980ed1666 0xa2c37a867f14d6 0x3b607d899e80d3 0x237a1abc357122d) (w 0x280a1aec92b086e 0x5e41ac8b110c02 0x237e03f83d68d6b 0x4c00680170e59)) (q (w 0x32cc1788c3c8e5b 0x224644885890b1a 0x126c17884d10c89 0x181449949898576) (w 0x162c2c48b9a9407 0x280c448892e943b 0x280e1ac8b969123 0x1cb626284cb0e59))))) (q (q (q (q (w 0x11ea448c89111fd 0xb740234ac194ae 0x3652577c81715bf 0x4643654af18332) (w 0x245432a89388d97 0x2ba611f8ae895e7 0xf257bc0c118fd 0x7d4111821d017e)) (q (w 0x16bc1d983b506a2 0x18d4306849718ee 0x47a01ec0c115ee 0x126c060803d03fe) (w 0x145c22a83d5191a 0x212c437403d898a 0x9a40a289bf0c22 0x26fc28d803d1206))) (q (q (w 0x2fe262851708aa 0x146c27b803d1419 0x2fe4df80bf098a 0x115c05f803d0fcd) (w 0x2fe4df84c50a2e 0x20dc15b843510c5 0x31343fd42238606 0xe9a111c2230ffa)) (q (w 0x2a14111889d14fa 0x186c3df87bd0dea 0x179c2f0854f032e 0x3ec1bb86350c22) (w 0x126c24b80df15ee 0x10840a28c8d1946 0x574230860d190e 0x13141ed85170a36)))) (q (q (q (w 0x21ba05fc0bf07aa 0x22844038cbb0c22 0x26fc2628c87017e 0x181401e8904817f) (w 0x241201ec0bf137e 0x15c445742238c0a 0x37c07d8ae713c6 0x11841118ca30936)) (q (w 0x2fc643815d007a 0x146c1ea83db137e 0x277201ec4c50a2e 0x201444f86a11136) (w 0x146c0a28c870c1e 0x227a01ec03d098a 0x19cc43940bf8c1e 0x13bc01e43b3952a))) (q (q (w 0x18d22d7c653076b 0x21ba2f0c5a905d6 0x1a822f3c86d137e 0x19ce482811b8236) (w 0x278e30789bf0e69 0x231c506c60d11f5 0x176c2ee85bd0b76 0x134440384210cde)) (q (w 0x1314250851b0a3e 0x1c5c48182671172 0x1f9c32982e510a2 0x1e9c2d7882d0e7e) (w 0x18743d987bb12b6 0x88e0af85af0446 0x1894476411b8236 0x23cc4df860f0082))))))))) (q (q (q (q (q (q (q (q (w 0xf441584d10922 0x88c4df811b0c1e 0x46e329861109ee 0x88e41689bf1055) (w 0x11a22d7c38d092d 0xd645b8446989e2 0x2bee1f5864095ef 0x73a2d7c4f10b5d)) (q (w 0x6120cdc19b16aa 0x13c45fd4b0b85c2 0xd3c39d8aec9627 0x5c0068bc71342) (w 0x2c6c4164b2d8026 0xd1c3638b44967b 0x147430e84170f7e 0x111462f8267168b))) (q (q (w 0x2e9c43789030fce 0x3725a3c851120a 0x43c56b8b4f802e 0x2d4e0af80fb1626) (w 0x2d1e57089bf168d 0x2c5c22281791689 0x23d4660884f11d6 0x1814248873f168e)) (q (w 0x46c5708b530bce 0x194c30686110992 0x18445a9822302be 0x57c3298ae10236) (w 0x2c06e4b458992 0x292c17286111aea 0x194c2648b450112 0x30545d34b4582be)))) (q (q (q (w 0xd443078cc1137e 0x20ec1f18017001a 0x194c6558ae1168a 0x13d25a2c15f0236) (w 0xfd437d8b0f01f6 0x146c41d851f08c2 0x2d140af811b0ca6 0x330208dc73f0922)) (q (w 0x88a587cba7137e 0x183c08d82239636 0x2be41ac8a0c8237 0x1b431087bd150a) (w 0x241448187e711ae 0x2d1430289bf10a2 0x88c172873f0922 0x57c329811b0992))) (q (q (w 0x10439288ec941b 0x213c58b87e500da 0x1c964df88d511e6 0x18443928a0d11cd) (w 0x124432982e50e7e 0x2d1408d84c90446 0x2ffa248c4f702be 0x1cfc308849101f6)) (q (w 0x46c264822305ca 0x46e329815f168a 0x88e06e808b0229 0xb9628e8411092d) (w 0x3d4111800d09e2 0x57c3298bff01f2 0xb0a111c4c50996 0x1b41698b170d7a))))) (q (q (q (q (w 0x21b444383f508a2 0x2354660884f0fca 0x13bc41d8d490236 0xb0e329815f0a36) (w 0xb4c248c0d11895 0x2c041ac8b8a8e4b 0x248c3c78d0d0b46 0x1c9431a83f508c2)) (q (w 0x1efc3de867f150a 0x1084329883b0c3a 0x99c35e83788b47 0x114403682d3126e) (w 0x1eb43f988e307ea 0x352430285a310be 0x57c28d84ef1076 0x22322d1c2c30ca6))) (q (q (w 0x26143da88290c1a 0x168c44b88450c42 0xb0c32986050236 0x16ec10885b88b47) (w 0x1f1c0e8866f0c86 0x99c363895b0f4a 0x21ec3df87b3044a 0xc3c03686210df6)) (q (w 0x1f6c1f283f508a2 0x21f443588790ff6 0x168c43b88631086 0x20ec21084d109de) (w 0x313c1118d490a36 0x194c302815f0236 0x207443c84530b73 0x146c277883b1a92)))) (q (q (q (w 0x302a35ec65302be 0x1ecc4d0819712b6 0x18741878551156e 0x24d41f183511002) (w 0x2f1c00980170f1e 0xfb41f484530f3a 0x134427786bd0b46 0x46c6a4851b1076)) (q (w 0x11c4329860502be 0x168e1a8849687db 0x1e74009801707c6 0x1314265844b0a1a) (w 0x38416c894a8897 0x29ac1598c4b033e 0x19fc0bb817902e6 0x18843df8a8f0dea))) (q (q (w 0x200414580d1061e 0x5c006878f126a 0x13c43aa872d0026 0x57c08d8c4f0a3a) (w 0x132c25986530c0a 0x112c111450d898a 0x1f8a111c3ed08e2 0x88c28e850d09e2)) (q (w 0x88e0af865307da 0x20ac2788c630b71 0x57c32984c909d2 0x183c66043ed8446) (w 0x183c161444b88a6 0x146c41d84ef0896 0x194c11183ed1a92 0x13c4631422382be)))))) (q (q (q (q (q (w 0x88e30882228587 0x2ac2298cc70129 0xbac37d8a75014e 0xd141a18a17022a) (w 0x194c050827f0106 0x2bf400b40a182be 0x309c06e8105073e 0x18443078aeb003e)) (q (w 0x91c57481fb03e2 0x88c329826f0686 0x13145a7401f82be 0x7c2308d490992) (w 0x194c11180a10c22 0x1fcc3f087da803f 0xb2c38343ed8fba 0x16ec04b8abf01ce))) (q (q (w 0x256c152864702fe 0x1c9c354867f0052 0xeac39587230e42 0x238c49b891d06b2) (w 0x1f8447a892f102a 0xb2e21082f10516 0x22144438a970751 0x2a541d4444b912e)) (q (w 0x18444ee887d10d6 0x39c33343a98c1a 0xa940bf80970d9a 0x1c8c354867f0052) (w 0x18b41ac83ab0e56 0x1a8440a88e3123a 0xb2c14587e10b1a 0x18341f6844b0752)))) (q (q (q (w 0x35d4030849d06ee 0x134406e80b301ea 0x146c210860f08a2 0x7c1f284cb1a92) (w 0x181408d8c4f018a 0xb4c11280a10c22 0x9bc1a182f1068a 0x7e0af82230ca6)) (q (w 0x1bb406889fd1895 0x183c14582b30e6a 0x37c07a87690ee2 0x46c00f810f1846) (w 0xbc41a282d30c22 0x88c329826f0686 0x331c5c3401f82be 0x194c1378ae9003e))) (q (q (w 0xfd200fc22302be 0x194c005800d0df6 0x20ac06887e08053 0x183c40f881d107a) (w 0x46c1fa82d30df6 0x57c30886530c0a 0x256c0688b408597 0x13443da87b3131e)) (q (w 0x352428e861b0966 0x183c140873508c2 0x1bec4008345061e 0x5c3d68013126a) (w 0xa416583e310f2 0xed4302811b003e 0x2840af86110ca6 0x57c172401f8446))))) (q (q (q (q (w 0x7e329801f09e2 0xa6044826f03b9 0x287c050c4d1092d 0x37c518830f0566) (w 0xf8c006873b0226 0x2e2c0bc88788447 0x26845e8855b0c22 0x34341338d7b03a2)) (q (w 0x256c1118061010a 0x1efc3d986f50d8e 0x2ba4014878f0c3a 0xf8c08d89350e76) (w 0x2b843d6800d0026 0x57c00f8b13076a 0x2682014c6530c0a 0x88c0308d7b0aae))) (q (q (w 0x1ecc37a86c712b6 0x1e3c0de861d0f7e 0x4c08d89350e76 0x92c30287ad001a) (w 0x2b841f186fb068a 0x194c1da801f1626 0x184406e41bd82be 0x17340de82239496)) (q (w 0x2b8400680170c1e 0x57c00f8b13076a 0x57c11141bd8ca6 0xba4359833e8447) (w 0xa41118193055a 0x183c0de81f103f6 0xed45e3800d002e 0x194c00f8ae11626)))) (q (q (q (w 0xc3c535402982be 0x6844008879040a 0x2cb43c786111716 0xa42e887ab0e2a) (w 0x4c49a873b069e 0x2c4c1f1800d002e 0x57c1da801f15c2 0x191200fc11b0ca6)) (q (w 0x2d72014c4dd0b76 0x30a0c9c25304aa 0x25ac5ad41bd81fa 0xbec0a8882483f7) (w 0x22244df88868447 0x9be00188a084a7 0x1e542d040bf817e 0x181447b42ad8da2))) (q (q (w 0xb960dd82c08597 0xea61e883f31a69 0xeae4df860f11d1 0x20b41c8816f0aa5) (w 0xfce30785e687db 0x19141fac4d1181d 0x16cc30e87b312b6 0x5bc35f82f10a9e)) (q (w 0x118614089b28897 0x1a1441c85b50ed9 0x2c00a81f313b2 0x7ce1d181ff0022) (w 0x2102274c16f0aad 0x1d6c3b4450d8c0a 0x155e008800b002a 0x2da2d0c50d1079))))))) (q (q (q (q (q (q (w 0x278c42045b98aca 0x5ea342c82d0bcf 0x2e6405a8af10bee 0x31344e98b3313e6) (w 0x1da414582fd14e6 0x25144ad81790896 0x1ed43d986f50cfe 0x2c00a861d0f7e)) (q (w 0x16cc41a88230022 0x20720bdc16f0a9e 0x1cbc37b817b0c22 0x544f1875d0c1a) (w 0x620bdc0110016 0x26cc041824b1886 0x54008800b1422 0xbf430e87bf0e16))) (q (q (w 0x1ccc0bd8b1b0ed2 0x2c42089e30eba 0x1da200cc011002a 0x5ee17886bf05fa) (w 0x112e008800b002a 0x2c41980190e6d 0x1a1200cc0150022 0x1ace00a80110016)) (q (w 0x1cd435ec60f1081 0x4400a800b0e0f 0x1cdc0b7817a8e2b 0x54008800b0d66) (w 0x254c1048bae82f7 0x13fc27c88251376 0x1e4c37b8d0b1516 0x2e4c3a086dd0ac6)))) (q (q (q (w 0xd641d384370846 0x54586860d0e5e 0x20d441180110016 0x25144c787bf0e16) (w 0x2a143d9895b0f6a 0x13fe420861f0f7a 0x7ec1048a1307c5 0x74c4608c8d05ee)) (q (w 0x13b4273811f0292 0x20d441181ff002a 0x187c3df86f5072e 0x2a045d6866c823f) (w 0x263c3df870b0292 0x187c3d9895b0f6a 0x2adc554804901c2 0x13fc417811f1286))) (q (q (w 0x1afc4ad87691082 0x5bc30f83190f66 0x1cdc41181ff03f2 0x20cc274871506ee) (w 0x2c39980190d66 0x1fdc0bd80150022 0x19141818800823f 0x44005801509a2)) (q (w 0x37c17e8c8282f7 0x5ec66584990ed2 0x256c008800b002a 0x642a386230f66) (w 0x5439b811f0b66 0x112a00cc0110016 0x64342411f82de 0x66008800b002a))))) (q (q (q (q (w 0x54005811f0eb9 0x17643b4411f8022 0x37c07d86f512b6 0x187424c87bf0f66) (w 0x158408f85cd0836 0x278c3ae83ed0722 0x1cdc0fc85b31082 0x20cc008800b002a)) (q (w 0xe44274411f8032 0x5400885e682f7 0x5ec35941fb8016 0x6600c811f1066) (w 0x3ec6078c190939 0x7fe5cf881c823f 0xc6616e80d11561 0x18743df86f514e5))) (q (q (w 0x1cdc00c86f70342 0x440058b3d0ed2 0x34c22e444b802a 0x27ba274c28b0196) (w 0x13fe00a80110016 0x298433681a714e5 0xad22a3c8351046 0x199c0c281a7170a)) (q (w 0x20d441186cd0d5a 0x1764316813a8bb3 0xc940d3820709d2 0xbf46268a73191e) (w 0x1c2c22581c31046 0x32c069854714c6 0x286c1458bed09fe 0x1efc33f86f50f66)))) (q (q (q (w 0x1c5439b80190c3a 0x7ec0ff8b3d0ed2 0x54008800b0b42 0x4ee065858e8033) (w 0x32c225c46708f5 0x13fe683882c8197 0x28bc6648a890e81 0x54420801f105e)) (q (w 0x151e00c80110016 0x20bc1cf84111929 0x151c26884e10932 0x163e00c80110746) (w 0x7cc65e8b49141d 0x206406f858f104e 0x13fc18783330566 0x1bd414585370032))) (q (q (w 0x1d9c3d9895b0f7e 0x7720f9c6210f7a 0x37c0448cbd0672 0x5b419982b31032) (w 0xc3c145801902de 0x21020b6c6f5104e 0x13842c7c82f003e 0xc3c19988190a8e)) (q (w 0x1efc37a801902da 0x7cc31087bd0ece 0x143446787f709fe 0x5b600880150016) (w 0xe7a0f9c30f0665 0x2c6c34244118822 0x2c00a816d0ed2 0x12620b6c1ff0022)))))) (q (q (q (q (q (w 0x100c4f041ff9466 0x278c58d875c89ff 0x28043af81f68a8f 0x155c41683891066) (w 0x200427089c701be 0x4400580150ed2 0x1db20fbc43702de 0x4c43b8455782da)) (q (w 0x1ef43b385010c2e 0x7dc21b861b1822 0x4400a800b0e6a 0x1ef43b38aa683ef) (w 0x7de21b81f70c42 0x1402135c6d904d5 0x7dc2d045d997a6 0x16861838b9883ef))) (q (q (w 0x119c64c801d1a81 0x20d44118a8b1872 0x1ed44c78b37128a 0x2a6c02281f70806) (w 0x18743de8a850762 0x1cbc1ac850d119e 0x20ac008800b002a 0xe2a00ec4370d7a)) (q (w 0x12ec398871b02da 0x100c1d88045003a 0x263c5428b371536 0xc30e87b50f7a) (w 0x1cbc1ac850d119e 0x208c008800b002a 0x20ac0fb8437106a 0x1834420401d8d7a)))) (q (q (q (w 0x16e4419401d803a 0x7de0fc816f02da 0x14fa286c5b51729 0x7fa2a0c54117d6) (w 0x256c2e68b490836 0x30543b4861d0f66 0x20cc1c8817b0b66 0x17444f1875d02da)) (q (w 0x233c00e882703f2 0x210400880150016 0x174400e882703ee 0x5ee1878550803b) (w 0x54008800b0aad 0x13bc261851a83ef 0x1d7400e858e83f3 0x4400a800b03f6))) (q (q (w 0x61c3d6401d8032 0x37c07d87691b52 0xf641e98351093a 0x7ee268801d07be) (w 0x168a0ffc96b13ed 0x1da20fdc01d03f6 0x121c07d8a33061e 0x741a8849c8aa3)) (q (w 0x1c341c545518aa2 0x153412185cc8aaf 0x1c6c2a0458f8aa6 0x16e630887388b47) (w 0x179e00e83511829 0x27dc3228b210ed9 0x65c06f849f09a2 0x1da41458a6b0566))))) (q (q (q (q (w 0x256c2dc87710bce 0x18743df87b30dea 0x233c2a8801d06a2 0x183c587449f830e) (w 0xf4c1ec849f0e72 0x1ce224fc01d07be 0x13bc63b45518c1e 0x196c22d867a8b73)) (q (w 0x1a1c0228ba08bcf 0x12d421b8a9b146e 0x1d7233dc3590976 0x2fa2342c0f301ee) (w 0x11e202bc52100ae 0x1a1e4c7894503fa 0x7c410b821d19d1 0x153420d8496843b))) (q (q (w 0x106420d84988d67 0x1af61cb8ac48837 0x2e1a35fc4c712f5 0x13bc24d46d9806e) (w 0x1c361c88aec8def 0x1c560f18c7d0471 0xae3b5802b0ec1 0x1d42390c60506f1)) (q (w 0x31c2395c2dd01a2 0x187c43e472d829a 0x1d462d589868e7f 0x323adc0f50939) (w 0x27a39dc73b071a 0x30dc59442498492 0xc6e166831a8ebb 0x1b323b6c30f0ff5)))) (q (q (q (w 0x2d343ae45a38b46 0x2ca43c586f50342 0x1dc627087fa8ebb 0x1e4e2848b511785) (w 0x1e5632284fb0651 0x2a6c51b80670715 0x1ab45e1479d886e 0x29a23d5c9190f4b)) (q (w 0x21e23c2c6f50f0a 0xed451a87e312f6 0x112422888788f8f 0x125c208851c8fef) (w 0x652208c4f10732 0xfcc43f481984ee 0x21fa411c487103f 0x208c414c86f003e))) (q (q (w 0x2b741038c3a9057 0xe6c5d4482d8b2e 0x20ce21e8a44905f 0xddc1c88adb10e9) (w 0x1f4c3c287cc906b 0x10dc2eb47858c82 0x195e32b8ae48fa7 0x18a217ac1f105e9)) (q (w 0x107412445658aca 0xdce30983728493 0x2532134c2690e51 0x10762da8a1b12b6) (w 0x2b621b9c3730909 0x183c43f47298342 0x167c2e18d8a9247 0xd7c4ed45c396b2)))))))) (q (q (q (q (q (q (w 0x276c43f435f90fe 0x2a5441a83ba926b 0x210c2ee8421126a 0xd7c4f08175040e) (w 0x22f4463852d06a6 0x174421f85bd0b76 0x191448d887710ce 0xc3c321862b0bee)) (q (w 0x1ed44a2887f07e6 0x1eec3d387b31436 0x14944b6887d0c36 0x252e2bc8cb48777) (w 0x210c39486db156d 0x101436b87971296 0x21f443b88670842 0x18ac3228aa710f6))) (q (q (w 0x1ef43b3830f0c86 0x1b6e4b6887d0c36 0x2c74647828110c9 0x13944218d5d040e) (w 0xb1c38688750e52 0x219c54a86db10e2 0x190c31585f71236 0xfcc18786450b66)) (q (w 0x25143df870b10fe 0x25b443e861b0f6a 0xd4c1dd887b0a4a 0x21d439488429297) (w 0x11542f5870d0af2 0x14bc43882c70b26 0x21b454a894b0db6 0x190c2fb83531246)))) (q (q (q (w 0xfcc18786450b66 0x186c3da894510fe 0x21ec292896d10fa 0x8442e146db8776) (w 0x219c36d852d0a62 0x17dc322891b10ee 0x251418786430c56 0x25b443e861b0f6a)) (q (w 0x216c4ee43bb8776 0x17dc43f89430776 0x25144c7830f0c86 0x25b443e861b0f6a) (w 0x14c6306887e8777 0x19122e1cb6917dd 0xed236dc4e10606 0x1ca61f98871058e))) (q (q (w 0x2aaa2a0c5b30a81 0x52c5f9494b89c2 0x52c4a5494d89c2 0x25ae00f83f29297) (w 0xddc29f498590ca 0x156c12185529343 0x172e2e585cd0722 0x19124d9c0770779)) (q (w 0x332c1f949c794aa 0x253e4a788f093b3 0x256c4ec886305fa 0xfcc24c80df1292) (w 0x13444b6887d1612 0x27645ce883493b3 0x21f4306887307e6 0x256c4e349d992da))))) (q (q (q (q (w 0x21f44ec861d0f66 0x37c4cf49c792da 0x271c45e8aa913b3 0x18743d9886307e6) (w 0x2844b6887d0ba2 0x17444e388bd0722 0x296c3fd40a187e6 0x22f407680a093c7)) (q (w 0x2862e883f3138e 0x26124e3cb890781 0x52c60f40a18142 0xeec60a8862930b) (w 0x286c4ad88350777 0x21cc1f9861d0f66 0x13844b6887d0c1a 0x2863fd80a110e2))) (q (q (w 0xb1c22a87e30a2d 0x20d6050887b10e2 0x24d24edcaab13b5 0x186c3de87671556) (w 0x13443fd87db029e 0x21924f7c96d10fa 0x25ac4f9c63514a6 0x147c39d81450b4e)) (q (w 0xb1c39484550fc6 0x21ec40e89ef10e2 0xfcc3fd838d0142 0x276a4f7c96d10fa) (w 0x186c3de876709c2 0xe344f78835029e 0x1fec4b6887d07e6 0x20c443148358fb6)))) (q (q (q (w 0x17cc2bc88430342 0x116440e8651050a 0x16cc2908543106a 0x286c4b480a110f6) (w 0x1834439861b0f66 0xfcc1c8887506ee 0x278a2f9c96d10fa 0x303c1f949db8496)) (q (w 0x186c4218b6510c6 0xfcc1c8887506ee 0x17cc432896d10fa 0x17bc5bd81e08be7) (w 0x17cc2bc8283010e 0x25a42a185b3032e 0x1ed43d989451436 0x21d429083770c36))) (q (q (w 0x25b443e83f30722 0x20d422c860d10e6 0x7822f7c0a110f6 0x21c141857916da) (w 0x17cc0cb8cb08be7 0x21c1e283530a42 0xddc30688730af2 0x20d422c839110ea)) (q (w 0x21f41f980a110f6 0x1c2c4ed45f392da 0xa14432861b0f7e 0x25b443e80a110f6) (w 0x1c2437549db906a 0x54452d886d1a4e 0x1cec3fd84a10c1e 0xe8c40e887710ce)))))) (q (q (q (q (w 0x1ef43b387bf0e16 0x186c3d9895b16fa 0x16fc2e085ef09a2 0xddc328886518c2) (w 0x21d430688730a42 0x25b443e83f30722 0x17bc5dd80a110f6 0x19bc27246eb89ee)) (q (w 0xd7c0ba87fb0942 0x169c5b8852f0e76 0x25a42d985f10b26 0x1ecc4a28a1b12b6) (w 0x2074433861b0f6a 0xe4443a852106ee 0x21cc4b6887d07e6 0x21ec41a84590c1a))) (q (q (w 0x210c2f784d10142 0x5d637589db0be6 0x27ca1afcd9b106d 0x179c3fd81450b4e) (w 0x1ca43f1851f0e76 0x11640ba8871058e 0xfcc40e838d106a 0x28443d896d10fa)) (q (w 0xb4c41b87fa82eb 0x25ac265863510ca 0xb1c3e381450b4e 0xfcc43880a110f6) (w 0x17c222cc96d10fa 0x27c4125871d0a82 0x1ecc50d883703a6 0x2a42bf45418c3a)))) (q (q (q (w 0x1f6c5b8841f06a6 0x150439685930bbe 0x25144a987fb0606 0x18743df87b50e16) (w 0x21d40af852110ca 0x2f5c2bc85611086 0xffc27884690992 0x121c43b845910f2)) (q (w 0x5d430688730746 0x1f1c0a284550e52 0x21c4050887b058e 0x2864b6887d07e6) (w 0x20da054c157183d 0x297c321441f82a2 0x19e43da87cd128a 0xeec1f944598c36))) (w 0x1ecc4ad817510e6 0x25b443e860d0c36 0x28605087710ff6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1573027),(14,1335409),(15,139103322169537),(16,262474119626695511910847709250),(20,1720437186572705854),(21,1589824000480518197),(23,1044931881915957381),(24,990909025943101573),(30,1153060607929073883),(32,1139537711398125655),(35,436884902009806879),(37,11363649245956488470569),(43,108210667235642776568061984),(44,6247244621162532862840330308976646),(46,1035941177416278183),(47,8121049175),(50,1072164276793168497290850508841),(52,4828255632155160073100154185134072239816556584),(56,32038969464754120205443078),(75,47522051017481406482645614443572109316),(76,130857387212871),(78,75264155630653003640676503),(80,139101711269940),(83,77380587377129060528570528),(84,544988887534706753),(85,7047444454062500708488),(91,1080991469421314214),(93,1134990129024237622),(95,1139528366354800704),(101,1531274456545533971),(114,626455997522892332621903347847),(118,127008023060663),(119,2039838),(128,117659959222405),(129,544982288518537269),(139,127242468005664834279604243),(141,139103321989303),(142,141303419248704),(143,1035946125218472070),(147,1071983720276877513),(149,1387164214124494853),(151,69292256512535942771689632878729437190),(152,544986685893943329),(154,1657386792527462447),(157,14647097636781151133702),(158,567607605098280528745254893184366885879814),(159,126037453485803870320500809),(161,47522051017484428944849675546907557905),(172,8892407130296810021038),(178,138544304267316),(179,10847144907794660253702),(180,138549807210581),(181,218259904036963),(182,1335399),(189,34155954856761063452778527),(193,881501563282706316697627066372),(194,10773348923201055662084),(195,136898996650116),(201,17614096561584327188257083269163917359),(202,1026919682631049348),(205,115463336795153718052978695),(209,117108727005331),(212,10846928735012546469894),(213,65804249997893968256935446047940362281),(214,6004321182253595113821105285267465),(220,1080981018557595760),(222,968374535534575763),(223,1035923583082487942),(224,1035927981531652230),(233,66524815949855),(235,118211795378312),(236,118209782218888),(237,11437445232199360487465),(246,14610298719827592028177),(247,1769972931565568044),(249,11437445226701668032543),(251,1884323),(252,9445746396066402181280),(253,7932757550916841644097),(254,13134536690778379984932),(255,544997684231782462),(256,1072075721353374567144484126761),(257,869299743725289634),(258,11474338740137988890665),(266,130870204740245898366582796),(268,115463779390918945128488980),(270,9445818460808271995045),(273,4464548950739721314335),(276,13209264929289064030255),(278,136901479817348),(279,1396146124410445839),(281,990909029768831124),(283,128452426897000134244352014),(284,70126183859670450447646854),(285,8892235973168259784873),(286,131957436039345),(288,131407076245678),(292,16040190086),(295,3657476037802967013552518815928230494878187526),(297,1139528367697477686),(300,1441187617906696224),(301,139100301328436),(304,479170744036687511012086748975743252226080),(308,544997681681129489),(309,262462633281657466569179332624),(310,277330607695589446404865884176),(311,963875881494421568),(317,515041393876433066745964642444),(323,14093821435703147896863),(324,8855301951524280041616),(327,12819284141),(330,7896134315035445354647),(332,5192923292768438699446070352977961),(333,15237452002731508555814),(334,227799103071384261606997393420),(342,32947139744644019507281964),(343,124825649622825273462874167),(348,272377942098623948079652716566),(353,9445746393866841620625),(355,9482765963555997745204),(356,1010270297401675909507230244912),(357,16711843924),(360,869298094726373530),(369,8301958181607116439685),(370,127005875363990),(371,262474118076966323544475885574),(374,864796144500637868),(377,15237834825745218388055),(378,70126110063690805383864486),(379,66524816039968),(383,103374078441400680801665031),(396,1878047778421612597),(397,105016045519022),(399,1876075),(400,3210026233041367990303),(408,1013427027099844741),(409,11437445230550093045801),(413,869299194304921649),(416,77380144857966263972266129),(419,68916926115773679280586888),(420,188022797295683),(422,136347495702561),(423,887298196832829572),(424,896305396087570564),(427,107602810147447198309589033),(430,1657456611449118793),(431,633901773380059387277397458975),(432,113949818828313847023517751),(434,25390246441303524251942918),(435,115465624466195064988426334),(440,954875284611965060),(441,8117526771316441645188),(442,3468280653921592279060),(444,139104864895076),(447,1387137825308483604),(448,727939875633203098366972854311),(449,279808000481105357465559973932),(450,92915846799445),(451,12027664488512367419398),(452,508963389050642505),(453,12027736550504854511622),(458,8560329696077853819015),(460,123709488226439),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(466,1724939137335214118),(468,596758434119235746451376439470),(469,139103254085719),(473,7221379687042859955882811900461076),(474,1153060607929049303),(479,1616854395545960510),(484,106115154411670),(485,1085495069048692902),(486,1157564208629153856),(487,15053020595190753755202),(489,923326993851793540),(491,117108055801989),(492,932334193106534532),(494,11806353092076256960529),(495,986377388634980484),(496,12545173132139743944757),(497,119860593524899),(500,9150598490336890331256),(501,1612356293946564646),(502,1044962120633180246),(505,139102583685172),(506,14429904991),(508,15053034108739421585474),(512,34155881083312062117519425),(513,1477232909882040388),(518,1860048774350102601),(519,31133566480215799031472148),(520,77379738971038301126459552),(525,131406069620886),(526,1860048775423770686),(527,544988885588344863),(532,123314603042287727034376258),(536,983027757818548728225922801668),(538,864791188107345973),(543,63477857616355122065209119692523077663),(544,1396163717401862163),(545,51509734935509093791522631834990166022),(549,1531274456545263635),(556,4464598510129113497662),(558,51509329287318229683920250671667920900),(559,8892375592454497812616),(560,1085495066498506915),(565,633898146602645627224366383278),(566,1720442135448633391),(567,945896811228035281817214500927),(571,1612356294147891270),(574,5192923324204937773005101417627688),(575,15827720793143261036564),(577,8560158545545971155080),(580,869295344940499094),(581,2048733844561170060473979378106388),(582,34155954888286260038983702),(583,188022595969046),(584,1387155418501275701),(591,80273342496881),(594,227056332455986),(595,9335137974922786513058),(596,3137895),(617,1585320401255981088),(619,12986944727088862855199),(625,544983387359059999),(626,33551491928950896100589612),(628,51509329334361160360861263422269071366),(639,446468079598267178725527622712277674082348),(646,4169428084750654242847),(649,1860048775423967270),(657,1035946125218201747),(661,1052283189273656539128162230280),(664,15369404468),(668,7748135512656108407471392260833324),(669,106115154411667),(670,138549807693961),(674,1157564208629350464),(675,9334876749648838574212),(676,128107534540968),(680,117107787350148),(682,8781695141207319584934),(683,14352026303792258015238),(690,140754200355017),(695,140754200338633),(696,74960115971428527999721494),(697,34154552751089074196103185),(698,136905372541121),(703,5030607103040759198264794079887496),(704,2251609936497483573855380341899308),(706,544988886930563125),(711,1080991469421576390),(712,115460976102887664130965566),(716,980554900497293909559706402848),(717,1639371844329701452),(718,1639371844329701420),(719,1639371844329504812),(720,210014103363639),(721,487302628465916385529830490323858858819628),(727,123709488226505),(728,1135037413527748780),(731,279808000370424893023302664236),(732,123709756727431),(737,108210298300759652438523911),(738,15237834846086854664286),(739,13577312605488510509093),(741,8855513641600037798089),(742,131957436039342),(743,131407076188334),(748,29319919527918515213860884),(752,9445872508950931841197),(769,11363649242107861958661),(786,6752053328661927673943),(791,30225949719762040749342724),(793,1010265461698437987236542169120),(796,1013408883009814544),(797,1387155418836820021),(804,3578961118363849736228),(805,141303955062848),(811,136905372786881),(812,136904768757953),(814,1072164286016540534145626316841),(816,1751936540138848260),(817,16710443045),(818,1769950938648330244),(819,1787965337157812228),(820,1121523314164293729),(821,1035950524204638342),(822,1823994134176776196),(823,210013029621791),(824,1842008532686258180),(825,139104865665144),(826,1751958533056086060),(827,15385071001765033975876),(829,33618195134648902717275233144048062754070867812418),(830,3514653),(831,3547445),(832,1035932380182200488),(834,963870935705747542),(835,126034243351505880654315556),(836,3547409),(837,126941195826498353548787724),(838,9445746390018014355616),(839,3186967),(841,3252503),(843,139104864895060),(844,3350807),(845,7711247990047933710384),(846,3481959),(847,1720442132025958439),(848,16979525716),(849,3547421),(850,3383583),(852,3547423),(854,3252517),(856,3350821),(857,1044962121573064902),(858,30528992889953937791459348),(859,3252519),(861,3350823),(862,127008694264015),(863,9445818456958840709280),(864,1445681871416770568),(865,3481897),(866,33249260523574189116170278),(867,3547433),(868,124826092160020613624643610),(869,126035017979635242799349791),(870,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(873,126941712344346214680379418),(874,14352044320389790793794),(875,14499618272979467206722),(876,92919806820485),(877,1720435537305149471),(878,14942340130748496445506),(880,47834460512287),(881,160950945671151468505186172948),(884,77380144655277889642840224),(887,3137847),(889,28412966877254317213392927),(890,3547447),(891,123709756727446),(892,224307217989731),(893,1139516821281816738),(894,1878068121400131634),(896,77378373745326065200660625),(899,734167012603887700),(900,1248986025796747394734326425294449235749904430),(901,3547457),(902,8892371098751414640836),(903,1085473625552068770),(904,262473514794756239832910438404),(905,12101573059248096878609),(906,70126184008296385312227464),(907,9335137974922383736992),(909,3252551),(910,3318087),(912,16979525732),(914,1387212594783641653),(915,3481929),(917,3468370727564011282480),(918,11806208975237504294929),(919,1026900988382969956),(920,14610298737421724516418),(921,900800198816596040),(922,954843394345042004),(923,864771401797632064),(924,138548264091780),(925,8043748802220925706402),(926,61146779970955291758093282631647019012),(927,206724830494772),(928,1080944183911415920),(930,12101501001654058950673),(931,25692699239112873404039188),(933,10738647061),(935,31133566489239492302766102),(936,77380144830927622167199917),(937,12885696545),(938,9335169517714511872120),(939,30528513261094473547677716),(941,14430027923),(942,4058747622507218919465),(945,262470492295739760873408970758),(947,3514721),(948,819735405523927094),(950,98960274808884),(951,1008886589873487968),(952,98962556837940),(953,107605761626495690282967060),(955,16912228447),(956,3449189),(957,3481957),(958,11437274089915827929119),(960,3468379745758382317590),(961,70126184003803232857030790),(962,4501501006573151379494),(963,126458267099304),(967,981897982156013608),(968,869296994543542434),(969,8032705746989783946349439571476512),(970,945882908138320296868516970544),(972,1396146124611772457),(973,15385039458423552778281),(974,3657765959542901595302930772347239478151643177),(975,17614340000011127101951973209923690502),(978,10810269462086988431426),(979,3481969),(980,871546361832352117565677822005),(981,3300654585723424279130376888513577347461480452),(982,1117012568181407864),(983,1085493419378811013),(984,70125113953013925757911172),(987,32039670540121858879045636),(988,4132561606655657517102),(992,1044962120432017577),(993,77379738826909367880048808),(994,5838921759),(995,633901773564549397697394901044),(996,1008928926910283980),(997,1080925489730166837),(1001,13577312605488510935113),(1003,1396163716932083743),(1008,544968543952085012),(1009,9335065932723052249140),(1013,138555108810837),(1015,4464621025926280814633),(1016,1396198901975277621),(1019,8892344073304956895284),(1024,80273342496798),(1032,555399980357053359880263014483896390156354),(1036,68915892971991565893673092),(1037,18740379584593130716053524),(1039,14362771508),(1041,12080308276),(1042,544971293200973856),(1044,1013416031110742068),(1045,123708011610164),(1046,13578406981846893895725),(1047,127008022913159),(1048,9335137974922383736977),(1049,12987016787982040137745),(1051,544971293066526751),(1053,1153045214430617760),(1055,1441187618913255455),(1061,544971292596895776),(1069,107606942186589563183054925),(1076,896316942033502340),(1084,981897982156111924),(1089,1085491218744918185),(1096,7181353014),(1097,1720437186371239983),(1101,544971292596764703),(1109,6004321182253595136336352428212229),(1113,59152694578462176571797440854736879652),(1114,1585329197751197713),(1115,386578382959305066761281567925472438943761),(1117,99136086627477144262221829),(1118,1080990366486618164),(1119,4464621008333893271569),(1120,544971293066715167),(1121,13577312604387119996969),(1122,9445818456959444811983),(1123,279807395833728110513388732462),(1125,6752053323163966824521),(1127,1116972980930379896),(1129,139103254118496),(1135,117111478468741),(1144,1720442135247331383),(1152,16979361822),(1159,6004316230797366559186940187443204),(1164,732948758531360015135107252228),(1165,210013029621815),(1169,14295662644),(1174,11363649248705133223956),(1176,2292187139941215088357867306467372),(1178,12080283700),(1182,1441187618913443871),(1183,124834577819939200553312288),(1184,1540282755446382614),(1185,210013029818430),(1186,3416421),(1187,3383639),(1188,3383607),(1189,193520556744735),(1190,66526963793951),(1191,115463853249954483406299158),(1192,14094708639879789994006),(1193,1441187618040913952),(1194,1540282755446104086),(1195,1396149973036736534),(1196,118209782292615),(1197,3383679),(1198,1134960438250479669),(1199,1013428127551529110),(1200,194071185047614),(1201,633897237842002364170351968308),(1202,9445818456958035108000),(1203,1482872),(1206,2039860),(1207,1585320400316342304),(1208,29319919527918515348176916),(1209,2891897),(1210,3657476037802967030885190633887544271446360070),(1211,1585320401457348639),(1212,2271904730338006202848682145497134),(1213,9445818456959310471328),(1214,675614717339238430),(1215,4501501003276764282912),(1216,4058720597062372016160),(1217,1544781406935744532),(1218,544988887534706719),(1219,77380144848956864352297136),(1220,14094280846850437333102),(1221,140754200109225),(1222,138553096519884),(1223,3416405),(1224,1950106471098654751),(1225,8597047484457519939624),(1226,272376128562311576242564104223),(1227,1044962121573015718),(1228,11400380605617169367072),(1229,15827743316089871400992),(1230,9482765956958927716392),(1231,127008023060630),(1232,1612398075388420194),(1233,14094852763866106617878),(1234,9445818439365111021737),(1235,17614319690372888063741565640496234533),(1236,240188780772708476631948460052),(1237,3407993),(1238,7140042078632064448836949919907872),(1239,140754200354985),(1240,66526158282805),(1241,936859236700815495),(1242,3023159),(1243,1783520567308533806),(1244,2629753),(1245,544971293200875552),(1246,4058707070319363227680),(1247,16979255381),(1248,1400655222267109407),(1249,136905372737737),(1250,25994340227052891329839108),(1251,70125114020569569100365958),(1252,136905372475561),(1253,544965795038658580),(1254,544965795038437381),(1255,9445818439364976648352),(1256,9445818456959310438560),(1257,1387138925356941332),(1258,105016045519015),(1259,14094852751219776282646),(1260,127008023060503),(1262,16979230772),(1263,544988887534665760),(1264,262470492037476332793191841836),(1266,13134536697925339783204),(1267,7933005284632488460420),(1268,12282150975),(1269,945888952177100037259702812692),(1270,118210990096519),(1272,1819512527936528430),(1274,1819512527668027438),(1275,1720437186975481918),(1276,1044947826982305928),(1277,1387141674538803220),(1278,3416373),(1279,9445872508950931939516),(1280,15238051027663786270742),(1281,1603340297994674249),(1282,29319845709414273399390228),(1283,3514709),(1284,810736450055700532),(1285,100062068129825),(1290,3449209),(1292,103374594981762691779411975),(1293,3383655),(1294,66527634972710),(1295,210013029646387),(1296,1157531219388539030),(1297,9445872500154973159629),(1298,1531270607113969684),(1299,131957435981998),(1300,127005875314838),(1301,1400655221797306388),(1302,100609542119447),(1306,9445818456958974943392),(1307,12101573072442572177416),(1308,8892235973167320187016),(1309,2398346975799809458208),(1310,1441205211435073591),(1311,2398346975800010735636),(1312,3568538476257635046128936893837132156448686086),(1313,122113314174702019414401056),(1315,110511657238673),(1316,1396151622304153638),(1317,110512261300372),(1318,756683909819277361),(1319,4464621025928092581905),(1320,9126993941),(1323,1387154318989631508),(1324,1720435537103675423),(1325,1441205211434975263),(1326,9334921801041160978575),(1328,14905446628856040955950),(1329,1387141674270367780),(1330,138550679625751),(1331,2793801),(1333,1396149973036736550),(1334,89464237222577361335427089),(1335,4501442454832206561312),(1336,10920927384338698674214),(1337,1396151622304178214),(1339,1531277205324841013),(1340,13134568224770857803817),(1341,127558852092039),(1342,8412616123095850721344),(1343,1441187618040832017),(1345,19647332235247982129446932),(1346,3514697),(1347,544988886930685984),(1349,12544240884268099321929),(1350,1013431976714698897),(1351,13909259409475521249300),(1352,12101519022649973981192),(1353,14362091615),(1354,8412616116498780954676),(1356,92919471177873),(1357,12101519022650443767878),(1358,89464680070542517336350758),(1359,1441187619047645215),(1360,544979540276461636),(1361,31133566403654604560826376),(1362,1860034479222349855),(1363,1585320401457291344),(1364,1860038327513047062),(1365,1585320401457291296),(1366,12544222866021097775172),(1367,1531277205324840980),(1369,1396146124611698710),(1370,116554742882388),(1371,1697908740726382630),(1372,14429634655),(1373,77380144848956865694474416),(1374,1720442135448969310),(1376,102770058275970783923052564),(1377,12886466733),(1378,123709488226502),(1379,123709756727494),(1380,118210789040275),(1381,841868142865338988141386137620),(1382,16913186911),(1383,13356163207),(1384,2150190453584585897409895756611588),(1385,1333157302144147492),(1386,15237474527328594370598),(1387,10738647173),(1389,1612350795918647366),(1390,1657386792527913008),(1391,53330676457503),(1392,9445872500153832251552),(1393,117107921231941),(1395,136905372786913),(1398,8892371098750475092164),(1399,138544975192117),(1400,2150098843603716459575852614696964),(1401,1157563659410341984),(1402,1080990368634101844),(1403,13134568225872584286281),(1405,14094924821460748320806),(1407,1085494519158849702),(1408,12101424440460393652241),(1409,1135017616814973060),(1410,16040517807),(1411,1612349146651205670),(1412,3375225),(1413,88255274455431388676268036),(1414,210013231210558),(1415,9335034403677772824780),(1416,30528992813381748808515604),(1418,1135039057156775977),(1420,4169428086951623770150),(1421,14429905059),(1423,138551150149807),(1425,544971292261220383),(1426,1135032463845400645),(1427,14093821430754473132081),(1429,11806425149670160670752),(1430,4564081967666118052877509807964262),(1431,32946918338680239438708780),(1432,436899197338763296),(1434,544961945942654984),(1435,1531277205727518788),(1436,193520556793888),(1437,1585320401255964704),(1439,1153060605445120093),(1441,3579091735398031024148),(1444,1720435537305067551),(1445,981897982156210240),(1450,210014908588079),(1451,210013029539887),(1452,33853944744784538091667500),(1453,1720545485649223727),(1455,127008492937417),(1457,195720251220004),(1458,13909308940825890578473),(1459,11437229051170506792998),(1463,544994935452770340),(1468,25636462686),(1470,210013029670971),(1471,127006345191593),(1472,1482836),(1473,1071984270166909129),(1478,3088713),(1479,122060220710935),(1480,118207567093831),(1481,1878056575655616589),(1490,1085495069048758447),(1491,981902380337037398),(1493,118210990366855),(1496,1531274456948449348),(1497,33249260523596730044178473),(1498,544988887400448032),(1500,108207052178234428816678950),(1501,15034212557),(1502,8560329699926614810760),(1504,14942340134597927993410),(1505,14610298741271156064322),(1508,2398346975800010866710),(1509,8560226111637156855941),(1510,1040453574143320214),(1511,70126110207819738898301060),(1514,1044949476249747589),(1515,70126110207823587592184006),(1516,70126110207819738898407560),(1518,29319919527918515347783700),(1519,7674750867053080666247),(1520,126451421405214),(1521,999917328266616967),(1522,963886875000152150),(1523,131957436063918),(1526,11437445232199360462895),(1528,12986944721041146249247),(1530,3088737),(1532,1585320401457291329),(1534,110513066606725),(1538,118209782218900),(1539,1035941177416278153),(1540,8486515702033475092617),(1543,14899929271),(1544,4464621025928227135520),(1546,14430027959),(1547,1049456924167422089),(1549,1035946125218201734),(1550,279805582297433744278649307167),(1551,544988887534706720),(1553,10738630791),(1555,116560313360519),(1558,1121527164670107745),(1560,1013427027637182597),(1561,1720437186371412047),(1562,33853944744784538091667493),(1564,12544240884268099248148),(1565,1603340847884836900),(1567,9445818456959444656288),(1573,1387141674270367764),(1574,1396151622304178198),(1575,67),(1577,12987016787982039638033),(1578,1441205211435032629),(1579,544988885588303925),(1580,1387155418836803634),(1581,110512261218452),(1583,8412679160296561352741),(1586,12618036865013211799574),(1587,14430101654),(1588,123708011364500),(1591,19647332235249081641074710),(1594,15385134050509878386741),(1595,14899929223),(1596,12544240887016878391369),(1597,11806353092075787255839),(1598,14429773959),(1600,1387144422915194900),(1601,14093857468346309992470),(1602,1396146124410314774),(1603,1139534415682830529),(1604,544971293200973841),(1605,797203658860396575),(1607,1441187618913443888),(1608,936859236700815493),(1609,2398355981899552522260),(1610,1153045214564843713),(1611,13577312605486161862673),(1612,13134590742770001485897),(1613,13577312605486631624745),(1614,9187518998432269648040),(1618,8892375602350102446216),(1620,110511657238663),(1621,110513200824455),(1623,123160269398222),(1625,14429962423),(1627,13221675141),(1628,118209782030471),(1629,66524815990815),(1630,110512261300374),(1633,262470492037476332793527459884),(1635,792726454291046533),(1636,12986944728737324982289),(1637,122060220711095),(1641,127008023060627),(1644,2271892346101135253289826121170960),(1645,968374535937245319),(1646,1585329197751713809),(1647,1153045212618539184),(1649,8560081978854747472005),(1650,1724914394967982116),(1651,127008022913193),(1653,544969643463712806),(1654,1153054010859307153),(1655,1616859344019447902),(1656,9482495749231247278216),(1657,74960817064825511073480744),(1659,123314344747336099095494722),(1660,13134545706772720951337),(1663,118209648001171),(1664,123708011348104),(1665,4464621025928227135519),(1666,1720563079982800927),(1668,9664471073),(1671,1657386790648406055),(1672,7464206541841843005539712053641282),(1673,767606847874518221259964399634),(1674,122060220457095),(1675,122060220211335),(1677,1040455223679312073),(1678,117108726890629),(1679,210014103625815),(1683,1585320401457225760),(1684,13909331475868269846596),(1686,252559716987521837668862312452),(1689,1135017066924613713),(1691,262460819745340580137078677510),(1693,13577312605487772540976),(1695,1035945575865442455),(1697,122060220588179),(1698,11363649242107862130708),(1699,11363649243207575085076),(1703,105565801316527),(1704,1044962121572753543),(1707,120960574890117),(1708,8117526773515532419205),(1712,4464526443736230821908),(1714,102762089250996398223433765),(1715,15237474527328594370622),(1716,1472713363241877508),(1718,14429905062),(1722,10738622600),(1724,10738532373),(1730,87970997739655),(1731,11363649245956354228265),(1732,12544240880419607224340),(1736,210014103412795),(1739,11806425149670295044137),(1742,1657386792661942317),(1744,12986944723789992796192),(1746,262474118076930293647676858374),(1747,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2549785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab20bacb7d0a71 0x108c55343bb86aa 0x17444338b5909ba 0x1402234c0a110d6) (w 0x11a425d8b930ee2 0x25144f2852d0422 0x263c59b87bd0ece 0x284435861b0f6a)) (q (w 0x190a234c96d10fa 0x10241d3446f88de 0x14e626e84230c7e 0x2a5423485fd18f1) (w 0x21cc30d87b5131e 0x25b443e80a110d6 0xd7a2a0c9dd08d3 0x219443c81450b4e))) (q (q (w 0x1f8c1da87c70ff6 0x150443882c7003e 0x17444b6887d07e6 0xec4022838a858f) (w 0x108c280435f874e 0x20640f1454189ba 0x15746a845df83ca 0x17be18789808bcf)) (q (w 0x12722f9c9731991 0x3f416046798736 0xa1432d83408dd7 0x1ca6050887e8683) (w 0x2192018c0db0061 0x1ca443547cd9056 0x20ae2708d029033 0x2fc2194c2090651)))) (q (q (q (w 0xbf41ee48358846 0x34452b8a7687bb 0x1d844c7876b0cfe 0x91e12385cc90f3) (w 0x12a614384a915b5 0x17366698391138d 0x5d416f825f064d 0xb7e26c893e84bf)) (q (w 0xc9e07b80f30e69 0x301a49fcc170a45 0x25a6633849d076e 0x153a4b5c5fd1621) (w 0x127c3a04247848e 0x7600e88388e83 0x214241cc4eb1379 0x21ba4e3c84f137e))) (q (q (w 0x276e436887d0006 0x27761ac8d290c45 0x278e06b80db07b1 0xd3c3a085610781) (w 0x25bc4f049ef86a2 0x188c3de876705ee 0x28a41cf849c85ef 0x231c22c49f392b2)) (q (w 0x18ac3068a9510e6 0x191432185bd0b76 0x13445be87fb0606 0x1166491886d10ce) (w 0x1a12230c4610039 0x5bc053468581f6 0x5be2c382ac814f 0x336a156c3970d65))))) (q (q (q (q (w 0x4407246b381ee 0xf8e1f18b2c81cb 0x1a1a1d4c3fb0751 0xd24218468786b2) (w 0x64e0f581928693 0x4ba0f5c147116d 0x64c384412f93fa 0x10c662784e88327)) (q (w 0x98221fcb63087d 0x57c61f426182ae 0x12ac4e844e98cb6 0x133a384c15f09d2) (w 0x343a048b787a2 0x129401086fc941b 0xd4460a87688043 0x17be27085ee894b))) (q (q (w 0x227a507c42f1b41 0x2846457826f84de 0x265a0e5cb670395 0x26fc47249978ab6) (w 0x183c4764a1391aa 0x136c4ef4a17937e 0x20e24efc43d029e 0x183c42748398606)) (q (w 0xb742b94a2f90c2 0x15ce27b864b15e6 0x3192518c0d11925 0x241a4c1c4631306) (w 0x23dc4998385870a 0x309c0884a338c12 0x12746338969073e 0x182430c89671466)))) (q (q (q (w 0x22c2522c5670af6 0xa2c0a2815f1462 0xc3c0a483749463 0x19b4233811694a7) (w 0x25e04b86cf0d4e 0xb8457b87790d15 0x25c2cb817f011e 0x1e4413f82c50fea)) (q (w 0x331c1258a531162 0xae40cb81a7034a 0xe7c062849709a2 0x6c5188411022a) (w 0x61c2da828b061e 0x3e440b853d1132 0x234449980f501f6 0x182447b896d1082))) (q (q (w 0x24e42bd88e50c4e 0x159c49485210aee 0x291406f8607123e 0x182447b8933070a) (w 0x205c56686f2812f 0x8b407a8899120e 0x3444b641178a7a 0x45a15cc60911ee)) (q (w 0x1964458811500fa 0x25c30488f712da 0x1c540b88b10822f 0x148429b82ab0516) (w 0x23dc4c18906858b 0x15cc44c438591ca 0x25b40ae80fb0fea 0x2c9408b83850c52)))))) (q (q (q (q (q (w 0x25c30488f70c0e 0x2241628898822f 0x247c04b896d01f6 0x14541e242c58c0e) (w 0xb141a980891496 0x218415c80970c52 0x18240b488f6858b 0x45c1628a3282d3)) (q (w 0x8e208bc2b910c2 0xe401b878301f6 0x2f45ec805b0e72 0xdc38a4039820a) (w 0xe1407d80f9030e 0x181c0828039164a 0x218404b860911ee 0x45c05e85370572))) (q (q (w 0x2dfc32a82468073 0x26ba02dc98b036a 0x28ac3f841178c96 0x45c4b681878516) (w 0xe3c02d424789ee 0x91c44c87c1013a 0x61c44c405b812e 0x24a408b805b01f6)) (q (w 0x25b427b82b90072 0x1c0c54f403990c2 0x25b451488991552 0x45c181849b09a2) (w 0xe440b84f710c2 0x192c2548af280b7 0x16c4948629013b 0x126c1bb84d1102e)))) (q (q (q (w 0x181c48f84f7093a 0xe601c8861012e 0xe4483816910c1 0x43c0628a528073) (w 0x2744948a291132 0x134428888170c96 0x127424d862906ee 0x25c51980df09ee)) (q (w 0xe44b68607123e 0x182447b403990c2 0x1bd43e7894e80b7 0x25e17e878b0d3a) (w 0x2f2204ec15d1531 0x1b8447b411785ba 0xaf20b4c8170c12 0x226417886c315a6))) (q (q (w 0x24b419086e30dca 0x22c4068826305ba 0x5140ae815f0fea 0x91e3358346830f) (w 0xd1c24a84171a7d 0x21428e851f0226 0x15942b7815d08ae 0x1474123851e8573)) (q (w 0xbc434d85650ade 0x3ec0cb8acd057a 0x123443f88990d8a 0x44c39c80df17fa) (w 0x15bc48f88171aea 0x159449489390b6a 0xe44e182b9162a 0x13446078898848f))))) (q (q (q (q (w 0x20e44de875d120e 0x5140af88b10606 0x15bc48f8817048e 0x159449489390b6a) (w 0xe44e182b9162a 0x13445f18898848f 0x20e44de875d120e 0x5140af88b10606)) (q (w 0x123405d42c58b6a 0x1c162811301be 0x247c40b8247001e 0x24e42b289290ade) (w 0xe44e182b9162a 0x3ac49f8906848f 0x3ae494848d01be 0x147c25588b709e9))) (q (q (w 0x198c48381870a3a 0x3ac44c8ac912da 0xee41db80770e72 0x247c49c824700fe) (w 0xe42b785651386 0x18a430488f7102e 0x247c592848a81d7 0x241c23186070cc6)) (q (w 0x239430488f70072 0x17f423f424781d6 0x351458884b30dce 0x2c94229828b0a3e) (w 0x198c4c68899123e 0xb0c37b85490c0e 0x31406a887f048e 0x3c045815d021e)))) (q (q (q (w 0x23dc01c81c30012 0x2607586290c12 0x1ce41878a3115ad 0x152424e839b1132) (w 0xe40e1896d12d2 0x182447b8629102e 0xc3c3c040098012 0xae640b889914ca)) (q (w 0x91c48f81870e95 0x241c4b686070cc6 0x23dc40b80390012 0x2b9c49440098c12) (w 0x74448f874f162a 0x1b1c03d86070cc6 0x250415c8759045a 0x23dc01c8907159a))) (q (q (w 0x18407588e50c12 0x742116c00901be 0x1bc42af86c3162a 0xa2c55182b31252) (w 0x247c592807b061e 0x181c33187391132 0x8b407a80fb12da 0x18400480df00a2)) (q (w 0x182447b88170072 0x206a004c0eb0c52 0x44c08a80df018a 0x2264187828b1462) (w 0x70c4b686630a92 0x182447b88170072 0x35e2075c0090c52 0x198c123891f030e))))))) (q (q (q (q (q (q (w 0x3ac483896d0c0e 0xe430488f70012 0x45c44c4009902e 0x45e0b4890681d7) (w 0x205c56683030e55 0x192c579826501f6 0x25b401c84f70012 0x99406f896d01d6)) (q (w 0x13dc004864b15e6 0x134439540eb8072 0xbf401c82650936 0x13dc0048af30c96) (w 0x205a08bc11701d6 0x1b0419141698606 0x18416082dd032e 0x2b320c3c2650226))) (q (q (w 0x61c288872b0936 0x99408b889902d2 0x13dc004864b15e6 0x16c4b680eb0072) (w 0x3ae3468ca48013 0x205a08bc7570e8d 0x322c0ee4169861e 0x270415b4187831a)) (q (w 0x61c154819705a6 0x226417d80d9031a 0x98c0e941879162 0x241c07d818710c2) (w 0x1fd40a280df0006 0x57c458881702ba 0x1a1a0c3c0d9022a 0x20467141d1897a)))) (q (q (q (w 0x91e00487ea845b 0xae606c80d50e71 0x79a162c3e70e21 0x1fc58141918322) (w 0x91c4ae89148643 0x3cc05d416582ca 0x91e2b083a08177 0x274a05dc0bb1131)) (q (w 0x1ce2038ca6300e2 0x24e2039c07b00e6 0x3d439c43859a76 0x2e34389439b81f2) (w 0x26e4396439f8c46 0x2b545168492876f 0xdf426c89471ace 0x2e4c30a891e86fb))) (q (q (w 0x2ed426f82610326 0x26ec25e82d717f2 0x54417d822309ae 0x1c2c3da88d11266) (w 0x187c3de87670f7e 0x23da0c9c61711ee 0x138445886170152 0xacc1498af08153)) (q (w 0x96416b86f5056e 0x18744dc88c10f7e 0xbec468893310c2 0x1ddc5fc42238292) (w 0x61c48a897304c3 0x594483839b00fe 0x1ce21dcc61711ee 0x36406a839b13da))))) (q (q (q (q (w 0x185c47b8165120e 0x79c2f28b828823 0x118e2bc823917aa 0x22c421e815b0fe9) (w 0x51449c8193176a 0x118c1c882388327 0x12f40c942398af2 0x22640c689150472)) (q (w 0x3e41cd8187102e 0xe8c62d811501f6 0x185c47b8165120e 0x182c49d84110112) (w 0x126c25781228327 0x44429e80c3059e 0x185c47b8165120e 0x1ddc60f40c38552))) (q (q (w 0x41c0c38123922a 0x241c0a280c30736 0x30e30b88f702ca 0x30c08a8cff0a79) (w 0x185c47b8165120e 0x61e0a58aaa8187 0x1ef43b388170eee 0x8e630b88f70c42)) (q (w 0xb3e47b87771555 0xb5c29984c10f71 0x1a1c59188bf14fe 0x1ed4460870b128a) (w 0x188444c82fb0f7e 0x7540a286eb102e 0x44408788b10fea 0x8e448a8c69013a)))) (q (q (q (w 0xe6c39c891f164a 0x30c0b8818d031e 0x64c4728165120e 0x44204ec61711ee) (w 0x241c04e80f900ea 0x259c30b88f702ca 0x56c0548816813b 0x182c49d8bb51a66)) (q (w 0x23dc25e8193028a 0x13b43db40a98c2e 0x11ec1aa835b1286 0x1ecc4c7895b0902) (w 0x24cc18186210f6a 0x182c49d803f018a 0x185c47b819311ca 0x36406a8739102e))) (q (q (w 0x24540af88b1013a 0x27c446040c38152 0x303c36e85c11132 0x19e426884ed1252) (w 0x24cc2fc89430c82 0x24e20eac30311a2 0xddc0f1841d0ada 0x97c26884991a2a)) (q (w 0x247c0c785e71252 0x263c4ad81d51b12 0x1efc3da87b30e16 0x31446883030c42) (w 0x14f40b289070736 0x23940a2860b1276 0x35439c88170326 0x1fd40af88b101b2)))))) (q (q (q (q (q (w 0x1304054891502ba 0x23dc04e80c30972 0x119c3b140a98c2e 0x2a408940c388ca) (w 0x36406a839b0a7a 0x23dc0b28907013a 0x30c23d409d8c2e 0x10241d740a98902)) (q (w 0xc3c2fc84270c8e 0x2a1440b847b0152 0x13443fa898f12b6 0x1ed43d987bd1132) (w 0x32e468b8073018a 0x44c087862100c2 0xfc007893311ca 0x23dc0b2890701f2))) (q (q (w 0x3e465440c38c2e 0x2bfc58a8384831f 0x64e1bd84091252 0x1c6c0eac90f0715) (w 0x64c67b87310d62 0xebc592835906b6 0x1b1c54287a70e8a 0x34cc3df87bd0f76)) (q (w 0x24cc31084b50976 0x1fd4472816511a2 0xd641ad81d48327 0x4720eacb01075e) (w 0x10ec28f89390e5a 0x1c6c0ea42398842 0x5020eac7310d5a 0x75420580a30252)))) (q (q (q (w 0x12e40a38239075e 0x205c268830f0982 0x1aa43448a851a2e 0x1efc3de870b0d8e) (w 0x22640c98621122a 0x15402987f50582 0x12cc089806100e6 0x24cc0c788e50186)) (q (w 0x274430829711a2 0x241c07c803f001e 0x3e30b88f702ca 0x25202acb651251) (w 0x267c494409587ee 0x152051cab70342 0x134424c83770722 0x59448383b90146))) (q (q (w 0x23dc04e88610c3a 0x241a02ac2fd0c2e 0x185c47b81650936 0x1cc21d87f48147) (w 0x1d8c2ac80b31272 0x2a441d68405123e 0x153c4998061075e 0x24a408680990b66)) (q (w 0x1240cb81a10b66 0x2aa455b86450c56 0xae405184d10c86 0x2a143d9895b001e) (w 0x274430861d0f7a 0x239417e861711ee 0x96417b405580aa 0x2fe40ab84dd12a6))))) (q (q (q (q (w 0x1ef43b387bf0e16 0x6c11140998c3a 0x15406f839b102e 0x23dc04e8165120e) (w 0x204448f40558c2e 0x67c30a87630ce2 0xadc2ff86010526 0xc3c27684e70566)) (q (w 0xc8440b801b11ca 0x45467f80df0736 0x24cc3bb891518d2 0xae40b2890711a2) (w 0x263c3df86f5001e 0x218430e87b5128a 0x22c430b88f7013a 0xc3c4a8401b80aa))) (q (q (w 0x28e06f881700ab 0x43a059c4bd11ed 0x1bd44ad801b0146 0xae430e87bf0f66) (w 0x301444c401b801e 0x241c00782b90036 0x3e30b88f702ca 0x3c00dc60b1275)) (q (w 0x5741308914801f 0x98c3de87f50ece 0x205c0a28b230c3a 0x185c47b800f10c2) (w 0x27600d809d1162 0x48a051c2fb076d 0x51400d809d02be 0x3e30b88f7001e)))) (q (q (q (w 0x141204ecd910b45 0x30e38b81451526 0x12046c483f10f6d 0x15ac1a3412386b2) (w 0x330c34c8d128253 0x18042328467079e 0x64e0da84828283 0x1d7c4a2895b087d)) (q (w 0x56c52341d58ec2 0x48c2fc85388447 0x42c06283b31b12 0x18403380fb02b6) (w 0x256c54288bb146e 0x1ef41ac898f128a 0x188c43687b50f66 0x21dc08d88711246))) (q (q (w 0xfcc050886b0a4a 0x8e643f896d10fa 0x2a6c20487b70801 0x19c2ca892310da) (w 0x14ac45d88c31936 0x1ef43dd8a850f4e 0x21ac43b84370c46 0x25b443e887f0142)) (q (w 0x434062812284bf 0x48e030806b00ce 0xfcc05084591995 0x98643f896d10fa) (w 0x48c08680c50765 0xe9c548842500c2 0x256c542826106ee 0x1ecc3de898f128a)))))))) (q (q (q (q (q (q (q (w 0x3ec0ae86230f6a 0x21ac292887706b2 0x21f443f83f30142 0x219412f887112da) (w 0xe7a091c9350472 0x1f6c491886d06b2 0x21ac4b6887d0246 0x21d2091c87f0142)) (q (w 0x8e60cb81a10aa6 0x1c6c14d85b70f39 0x34ec20487310f6e 0x165c0e881c90a4e) (w 0x121c43388770b2a 0x2cdc3dd87a70f66 0x8e403388bb131e 0x28dc21b8aa106ee))) (q (q (w 0x1ef454287cd10e2 0x21ac1ac86210f6a 0x21f41f9812310c6 0x149443f80a10b06) (w 0x7260e1896d0ba2 0x72433b8af70cf5 0x219c43b87cd10e2 0x25141ac83f3090e)) (q (w 0x1e9c3de8a850f6a 0x28443586210f76 0x7264b6887d10fe 0x1fec17d81491375) (w 0x48c43181c904ca 0x48e49a896d10fa 0x2f2a0e4cb050d01 0x138453741d18102)))) (q (q (q (w 0x21ea11cc30302a2 0x25b439f425f8246 0xe5c2788cca84c3 0x21cc163825e8537) (w 0x21fc1f9829b0c1a 0x55c59c425f90e2 0x21fc050886b0132 0x1d9c436886710ee)) (q (w 0x21f412f861f0f7a 0x20c443f409992da 0x10dc21c887b0fb6 0x1ef43b38771154e) (w 0x2194394886b0c42 0x97c40e886d0132 0x266491896d10fa 0x207c04c8ce71085))) (q (q (w 0x21fc29882c68133 0xa6e607825f89e2 0x5d215bc4230a11 0xc0c52d841f0412) (w 0x256c3df870b10ce 0x1d9c50784d70f66 0x25b443e861b0f7a 0x21d4394886b02a2)) (q (w 0x138414d88710132 0x25b44ed829b10e2 0x1344665417588e2 0x256c20e89f706ee) (w 0x2c24181809910ea 0x11c40ba887b13b6 0x21fa0bac96d10fa 0x5d43fd429b8c9e))))) (q (q (q (q (w 0x33244354175926a 0x1d9c43f84e10142 0x25b443e861b0f7a 0x3ec1b3887a8573) (w 0x219443a881d1062 0x21fc270809902ea 0x9843d98a1b12b6 0x208c43782b90fb6)) (q (w 0x2040c840998ff6 0x21c408d887e8323 0x2660ba88650132 0x21fc436860d08d1) (w 0x119c689417590e2 0x19c3d542618c02 0x2a41aa835b033e 0x218c43388770902))) (q (q (w 0x19c48c42b98132 0x219c3568667033e 0x1b4a163c09910c6 0x6ac31683070522) (w 0x3240678125058e 0x140426a82b9025a 0x219c43b84bd0a82 0x1b1c50a812310c6)) (q (w 0x1d9c3da898f0f7e 0x188c3dd87a70f7a 0x10dc4b6887d0132 0x21ec438884310da) (w 0xe2c12740c982ea 0xa4c163800106b6 0x18f431b82610042 0x1a4c38d8d110b6a)))) (q (q (q (w 0x283c3c984e109ba 0x10dc0648c111676 0x48c431886710ee 0x1ecc3da886d0006) (w 0x2a143df86c70dea 0x1eec3d387bd0ece 0x21c40ba887b0c46 0x25b443e80991086)) (q (w 0x502010c9231032 0x21cc2ca8a8b0b2e 0x264431886710ee 0x1efc37a886d090e) (w 0x13842a087b5131e 0x21ac43d84370a02 0x248c30f87bd0ece 0x1ca4298896d10fa))) (q (q (w 0x11a443f40c990e2 0x1e343478260819f 0xa044b141238b3a 0x84c64788650ca2) (w 0x13842d981230416 0x842fc89430c82 0x174443f870b090e 0x256c06480cf0a4a)) (q (w 0x1bd404c88630f66 0x25b443e861f0f7e 0x86438892310da 0xeec36a878d0b35) (w 0x174406785250042 0x21b443388770192 0x1d9c2a087b5131e 0x2c34394886b0f7a)))))) (q (q (q (q (q (w 0x248c30f87b312b6 0x864b6887d10e2 0x21fc01089dd04b5 0x1ca4435892310da) (w 0x218a010c96d10fa 0x12f401080990eda 0x207c438892310da 0x258c2c989dc8043)) (q (w 0x17444b6887d0be2 0x28443580210c9e 0x37c64140c990fe 0x1f8c06485b30836) (w 0x256c3fb85170966 0x21fc3d9864f007a 0x84591861d0496 0x21b404c886305fa))) (q (q (w 0x97c4b6887d1246 0x843fd814510ca 0x193c3e3403d903e 0x32643f802107e6) (w 0xa6c676403d807a 0x1fec051825f0fb6 0xc437809910c6 0x844b6887d10da)) (q (w 0x219401e89231086 0xc7450480c8807b 0xf601084f7007a 0x28e4f08cc308d9) (w 0x7c4328459092d 0x1ecc4ad887b0042 0x21f405083f30c42 0x9aa064c03d12da)))) (q (q (q (w 0x33e2eb85db0416 0x1462064c0c910fd 0x1f8c210843b0c72 0x219422c80c9072e) (w 0x18843d9895b003e 0x284435803d10f6 0x21fc4b6887d07e6 0x183454a41238042)) (q (w 0x1ef45428123074e 0x21ac491886d0c42 0x25b443e887f0142 0x2192050c0c906ee) (w 0x190447882af1052 0x286c4ad853f0bee 0x21d445e86230f66 0xf406483770142))) (q (q (w 0x21f404c88630042 0x2a4c0c3402192da 0x1014661403d900e 0x312c4a1863f05c2) (w 0x1efc3d9867f12b6 0x17e4232861f07ce 0x281c0688a770902 0x26625e87670a02)) (q (w 0x9cc0558095015d 0x25cc01e409583e2 0x14241048580807b 0x2d5c586866f1a4e) (w 0x256c3b3883f0db6 0x1efc3d987bd0e16 0x28618181511376 0x66437a86c70395))))) (q (q (q (q (w 0x34430788e68193 0x222416987e10247 0x48c6a241258236 0x23ec30e87bf0cfe) (w 0x222414588510c1a 0x48e09289cf0236 0xa2c16e89990541 0x132c5d3412581a2)) (q (w 0xe64009412d898a 0xc47541758b72 0x193c51141878c1e 0x250c6198cc28333) (w 0x82e23b8abc8397 0x2392109c0f90cf1 0x181449c424f8c0a 0x23da12dc24f0aea))) (q (q (w 0x70212fc90702ca 0x5642f64261847e 0x8a411b41598bea 0xc3411785c1034a) (w 0x8de5ad82368453 0xc3411785c1034a 0x183c4df88f2834b 0xe444d9874084d7)) (q (w 0x25dc409427399a6 0x12f41c8849709a2 0x27d42e1866c8523 0xa440138925034a) (w 0x312c24085fd08ce 0x34425e8a771396 0x240c14588c91256 0x19fc37a87bb04d6)))) (q (q (q (w 0x286c3da898f0f7e 0x1ef43b387b312b6 0x183c47942918c3e 0x96c49b89390522) (w 0x7c49c429191c2 0x24e214dc9110527 0xa6c157c90304d6 0x131c11942918522)) (q (w 0x33fc0c787408467 0x185c479429b97fa 0x57c14d89030006 0x24dc47082910042) (w 0xa6c15742b984b6 0xa6e148802111c2 0x35606a80f518b5 0x1264163c4d1183d))) (q (q (w 0x24e217bc39301f2 0x3640c682a905d2 0x23cc06a82f70e82 0x51448889370c2e) (w 0xa4412d88e10042 0x35614d82af0572 0x68406f899f1249 0x138450f82b10566)) (q (w 0x1ecc37a895b061e 0x35442e861d0f7e 0xae448882af1026 0x356470825b126e) (w 0x1e1a06cc4e1183d 0x240c0c6c0fb133e 0x2254470893904d6 0xb1c607429181aa))))))) (q (q (q (q (q (q (w 0xa6e49b8911028a 0xa6c481826b0fd5 0x237c5d587408537 0x23cc15780fb03ae) (w 0x96c14880890536 0xa4606a889511c2 0x2b5c3a08cd30f0d 0x63e07d818f197a)) (q (w 0x35444a88e1055e 0x6e408742918522 0x3f43a041b99956 0x3cc3a0429b81fe) (w 0xc47981b91862 0x57c655818f1206 0x238406a88950522 0x16c206ac25b126e))) (q (q (w 0x2aec0c881d1045a 0x196c08d82810af2 0x3ec1e4419188aa 0x17c42b081c88373) (w 0x115432d83371576 0x15841c88bd48393 0x9042e78ac483a3 0x196c0af86e8845b)) (q (w 0x8b42f842918016 0x80c18b832d0442 0x1a02116c4550cb6 0x7241a142a984ea) (w 0x8840dc41c98cb6 0x8b415481c8855f 0x74400587c3055e 0x64632d819108aa)))) (q (q (q (w 0x2c0c8822d0521 0xb8a0c8c45503a2 0x1c03f8ca5048e 0x7260c8836b07a2) (w 0xe8401685611949 0x342618d59090a 0xb61b6800708aa 0x13a20e8c38f15d9)) (q (w 0xb40e880070cd6 0x11541b68c9106da 0x74632d8708805b 0x7440af84cf0a3d) (w 0x8b608d84550cb6 0x3540c881c9005a 0x64627a84e8805b 0x14e02980510575))) (q (q (w 0x2ec65589e3021d 0x46c155815f1082 0x3540e8822d0322 0x1bdc39d40bb805a) (w 0x4a0e4c0fd1592 0x74607f85b912be 0x74415581c90949 0x2ee01680bb1636)) (q (w 0x11aa0e4c56107d9 0x80c18b870f0b56 0x11aa0e8c3d1062a 0x9f43a885ab0ac2) (w 0x115432d83c903e2 0x3f41e9422d87a2 0x3fe58d822d01fe 0x3fc1ea83d10321))))) (q (q (q (q (w 0xb606a802d0176 0x200a05dc11b11ca 0x1c5c0a280d981b2 0x35446c882711ca) (w 0x13844bb40ff8176 0x8b630788e48323 0x3fe07f824791aa 0x742148c00f0041)) (q (w 0x74622787510ac2 0xa4601086110521 0x6361d5818d11f1 0x303c30f8bf50185) (w 0x2ec0c684b30f92 0xc54387820303a2 0x183c06a80ff0ca2 0x194410185a90c6a))) (q (q (w 0x2240c9418d81aa 0x16a40c6857902b2 0x194407f82030e1e 0x56618b831501aa) (w 0x5400580110a8d 0x63437d8158831b 0x285c47e4159862e 0x7461d588f88327)) (q (w 0x19440ac89a50f85 0x2f9406142a981aa 0xddc4a387670926 0x187c5eb87b30f7a) (w 0x355c31a8a930bd2 0x1ec41ea84ad03a2 0x48406f80fb020e 0x1c3c29d82bf05a2)))) (q (q (q (w 0x183438b833d04fa 0x2ec15485610ca2 0x30e06a80ff02b2 0x30ea083c5611749) (w 0x271a090c8fb18be 0x183c0c38b6f02f2 0x18743da89450242 0x1bec0838cb30326)) (q (w 0x4864d681d0820f 0x361a0c3c18711f5 0x268c428863f0bf6 0x90c15d818701be) (w 0x256c3b381210b66 0x1ecc3de867f128e 0x744549861d0f7e 0x164c38b8cb3028a))) (q (q (w 0x194407f80bb020e 0x1bec13a82d302b2 0x183414880d50186 0x3fc06186fb0476) (w 0xc4a061c18d01aa 0x290a07fc1ef0dfe 0x2452083c95314c2 0x258428241218012)) (q (w 0x636302889882b3 0x22620b2c9bf02c9 0x181400441ef8c1e 0xb04334849c8013) (w 0x6360c680fb031a 0x201a11dc3590631 0xb2a121c2dd008e 0x1ec24f42758c12)))))) (q (q (q (q (q (w 0x43c08a8c2301e6 0x1ad42fe811680f7 0x9f63028906822f 0xaa6304860504bd) (w 0x181448a418d831a 0x6360c682af8012 0x45a075c45501d5 0x1a208bc35902f2)) (q (w 0x31c4e242b9844e 0xb1e3248a830046 0xa8c168c0490861 0x1bd433f8c4d14e6) (w 0x3132174c28b05fa 0x134406f86450dde 0xbde17e8497093a 0xa2c15982d10561))) (q (q (w 0x55c015850a85a3 0xc4e5c78c4c8057 0x289c11e854b05e9 0xe601c865e85eb) (w 0x18a4302831d0386 0x30b409043158ace 0x191218bc5670c0a 0x3d424d84d119ca)) (q (w 0x77c017817106a2 0x16cc2f182f70a96 0x354417e8315062e 0x182c010828b0c52) (w 0x641548567031a 0x195c458402f863a 0x163a017c02f0c0a 0x182c616802f05ea)))) (q (q (q (w 0xaa42b382ad0c0e 0x1ffa017c6050242 0x183c40242a9861e 0xa2c10042ad937e) (w 0xbd60a487f88403 0x4c00b81fb161d 0x7ee26584c9001a 0x1ffa18ac77b087d)) (q (w 0x1814458431789c2 0x181430480b28643 0x52c0ea8506865b 0xcb43bb8817061e) (w 0x24e421b802102f2 0x2394430801b123e 0x181464e86570c0e 0x6341558c4f0c32))) (q (q (w 0x205a0eac2af005e 0x1814483832d8f8a 0x75619081d5031a 0x63219bca7b0729) (w 0x247a1a3c1d505fa 0x1f921b5c6070c0a 0xd1c324437b87ba 0x63414581d5055e)) (q (w 0x186400d802102f2 0x6e017886106d6 0xbe4268359109d 0x283200dc6050035) (w 0x22820c6c0170026 0x36920eac89f137e 0x25ac3a3434785aa 0x89405b436b8302))))) (q (q (q (q (w 0xe1629b81971b4a 0x17721c7c44d0319 0x330a1caca7907ce 0x193448f439786aa) (w 0x3ec51043999316 0xce436c439b831e 0x2c640cb85df03ca 0x205c44c8715061e)) (q (w 0x3c044839b0eee 0x6c1cc892904be 0x15d412d86070af6 0x192c190898b0c9a) (w 0xdb43c1400f9316 0xe6630288608673 0x17ba1cdc47d10c1 0x17e44bf439f8b6a))) (q (q (w 0x21443e287f88743 0x17441d1802d108a 0x11541cd851e805b 0x28d21cdc15f0cb6) (w 0xb432d839b02be 0x11e40a78cd8805b 0x53e25e85050a02 0x255a1cdc60f10c1)) (q (w 0xc42843ab861e 0x15521d9c39910be 0x16fc0a743b78ac2 0x16cc0cb83b710ae) (w 0x2d245868943156e 0x21840618845061e 0x263c4ad87670766 0x187c3da87b30f7a)))) (q (q (q (w 0x216442484e1145e 0xb442985d10746 0xcfa016c39910be 0x820a7c343094e) (w 0xb43fc433f8c22 0x165c2e3852e805b 0x1b5c3cb846e8767 0x2821dbc42309f2)) (q (w 0x216442480a189c2 0x188a1dcc8470c46 0x132c4bd43d58142 0x1b221eeca350f1e) (w 0x11440cc43e78232 0xfb64c783ba8333 0xfc62de8b550bb5 0x53a1f9cd051009))) (q (q (w 0x183c1f9414f8ca2 0x1ecc4ad89470006 0x19442f043f38c46 0x10060a5880487ef) (w 0x372202c0f9133d 0xa5c17740dd852e 0x65614b819485df 0x82205c297163d)) (q (w 0xa5c61344119702 0x107e14b8d4e8837 0x102176c29705d9 0x4fc0104041852e) (w 0xd8c51286028043 0x274409483c2827f 0x4a60af84550cb6 0x11ec14bc0d1067d))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc4c7895b1286 0x12cc473861b0f6a 0xc3c222851d09a2 0x46c129812d100e) (w 0x39c64244258ca6 0x2a423d8601100e 0x4b41ff842511ae 0x1bd447f82530966)) (q (w 0x187c3da898f0f7e 0x239c14b811b11ce 0x10fc42d89a6825b 0x250c3da8945131e) (w 0x16f42dd86430bee 0xa5e3d9895b0c8a 0x39c14b80d10279 0xc3c159894301c2))) (q (q (w 0x2c3c403891b0942 0x240c6438ae109a2 0x1ed445c88ff0246 0xa2c1d187b312b6) (w 0x1efc37a812d1076 0x46c12988e70c3e 0x240a09ec33f0ca6 0x48c48d830f052e)) (q (w 0x18342508187100e 0x20ec28d8ba709a2 0x256c32988b911fe 0x239c129861f0f66) (w 0x48e096833f0236 0x14b42fe80d11b11 0x25144c7818706b2 0x235c473861f0f6a)))) (q (q (q (w 0x18d42c9813d067e 0x48c2d6812d0ca6 0x1c9409686530c6a 0x187c3df867f067e) (w 0x57c08d825311ce 0xc2c367412384be 0x19b434a80f1060a 0x5dc4e54005800a)) (q (w 0x26fc40340f181a6 0x11141c7412d900a 0xe446488272827b 0x3564563813c84e7) (w 0xc1665d8816852f 0x632185c0190949 0x24a20c6c3e30ba2 0xf8e68d838f8c1e))) (q (q (w 0x24a2212c4ed118d 0x632213c8a7003e 0x1d020c6c5af07c6 0xa5c05e83bd00a2) (w 0xe3c386899f0722 0x63422683690466 0xe4c5ef849c80a3 0x35c0b68350817b)) (q (w 0x5b41e9418d9aae 0xda405e8d5701ae 0x2f60288233089a 0x220c30481050afd) (w 0x6343a0834f093a 0x2f429b861302ea 0x1440b680d71aae 0x1440b6834e820b))))) (q (q (q (q (w 0x4140ba848506da 0x3042584051817a 0x14400b84ef0936 0x22b2028c0bd0b5e) (w 0x16bc4c640bd81aa 0x14426484c3098e 0x1ff408d87fe80a3 0xc4418688171012)) (q (w 0x117c5a540c18602 0x12082c8210e76 0x119c15a82b10b86 0x24c13d40058c02) (w 0x27cc3d6808b08a6 0x1bdc0898c67013e 0x7d40f8883d02be 0x2d0a049c0fb0792))) (q (q (w 0xafc17884e101a2 0xe8c07d80931226 0x27e328893a8127 0x7b418482d907cd) (w 0xd6c04d8667014a 0x2a430085f908ce 0x1a244c78a770902 0x140c3b587610ebe)) (q (w 0x12f4068843909c2 0xfc466885f00da 0x244c0ad87f3028a 0x24c359895902be) (w 0x1b407d8ad680db 0x263c61c872080db 0x1384281893b0ec2 0x10e425e80d1028a)))) (q (q (q (w 0x57c489815b0fe6 0x263c560406d80da 0x1b4482409393fa 0x1b64978165112e) (w 0x26e0cf80e70569 0x29651a87550a3d 0x28ec63781a7058d 0x5d613e890482db)) (q (w 0x1bc43c2869d07d5 0x63617e8a730b6a 0x1f9a0d3c1511839 0x263c61c41ed9992) (w 0x162fe800483eb 0x8ce118823519d5 0x205213dc4bd1299 0x277c40b427d95be))) (q (q (w 0x241c49c87f5122a 0x10f40aa850a852f 0xac6270866e82ab 0x1fe215ac3030ff1) (w 0x188c42488590142 0xc260c887f8858f 0x1ecc4ad82870ff1 0x13469b42878c3a)) (q (w 0xd4616a89fa869f 0x224a1b4c60d10c1 0x81c53143018602 0xe3e38c835e840f) (w 0xe4e1aa842f074d 0xf3a194c3291049 0xfaa1e7c4e709da 0x213a1f1cb55044e)))))) (q (q (q (q (q (w 0x21421f3c39b02ca 0x1244ab43eb803e 0x34c6b4404994d6 0x28dc1af8467008a) (w 0xd541dd83930902 0x4ec05443bb886e 0x217c01683b88277 0xddc54843b98732)) (q (w 0xe3e36b838e888b 0x18ac5d884a30c7d 0x175c2ed8255118e 0x153442b444d9b22) (w 0xddc22685b30b6a 0xe6c4278849074e 0x4fa226c36910aa 0x11433040d381a6))) (q (q (w 0x2e4c1c986ab0762 0x263c6b28686827f 0x119c09f81828727 0x2a2c2938b590046) (w 0x251433b85410902 0xe3a011c98f166e 0x17dc25d8539076e 0x251457b852d13ba)) (q (w 0x1ef454287b312b6 0x188c3da898f166e 0x60e1da83dc827f 0x217c1c7c89b067d) (w 0x60c3fc81450732 0xf9c428802d108e 0xf9c1f5418390c2 0xc6419f43b190c2)))) (q (q (q (w 0x1ed443083b1108e 0x21540c1802f0c46 0x217c1cd884f06d2 0x2cdc61a41838732) (w 0x108c217898f0d0e 0x27743118bb50f6a 0x2154424884d005e 0xe6442f84bd06d2)) (q (w 0xec60ab839b109e 0x214c1d883b90ff1 0x8a1d8c5d10306 0x1d9c61c821101a2) (w 0x1ef44c78687150a 0xbc310813f0f6a 0xec4423802d109a 0x21640c18853097a))) (q (q (w 0x21541cd884f1092 0xe6442f83e706d2 0x267443040238ba2 0x2182016c0230ba2) (w 0x217a011c0230c9e 0x214c09fc399058e 0x272011c02d0046 0x15c56d85b5080e)) (q (w 0x21642908287105a 0x21741f3836910aa 0x25143df870b0046 0x1ecc4ad8a1b0f6a) (w 0xe6442f87bb0f4e 0xb5c12a8424805b 0x11e45d886771286 0xd4c181883703a6))))) (q (q (q (q (w 0x346c09e82730ff2 0x2154424802d10ae 0x21741cd884f06d2 0x214409f88530746) (w 0x256c3da898f07ce 0xe6442f86230f66 0x215a02bc2f50046 0x1f6468d8153005a)) (q (w 0x188c1d18457027a 0x4fc429839910be 0xb61f388510046 0x217452681d30ff1) (w 0x5741cc885f0046 0x214c02b84b30a32 0x1912016c02d027e 0x52418183291262))) (q (q (w 0x13445be83010ff2 0x15c25c84c1005a 0x1efc3d9870b12b6 0x213c42488590c46) (w 0x21741cc885f0736 0x18c4010402d8046 0x57454682c30966 0x1134210843b0fb2)) (q (w 0x160c42e83ff09e2 0x1ef454287b312b6 0xc6443087bb0f4e 0x188c3da898f005e) (w 0x2154016884d0046 0x214c1cd884f06d2 0x217c1f38851027e 0x13140fd40218732)))) (q (q (q (w 0x325c2dd844c80af 0x2154017885d0876 0x1ed44c783690b06 0x1ef454287b312b6) (w 0x213431187bb0f4e 0x217c011839b005a 0xad4322409d8732 0xe9c22684090806)) (q (w 0x1ecc4ad858310ba 0x1eec3d387bd150a 0x188c3da898f005e 0x2154016884d0046) (w 0xe6442f839b06d2 0xc0c59381d2805b 0x108454684d10ff2 0x15c04e87d9005a))) (q (q (w 0x1ecc4ad88610042 0x217c09f88530c46 0x86011885d0732 0x7c42984bd0611) (w 0xf9c428839b109e 0x187443087bd0ece 0xe6442f8021108e 0x8e26589fe8043)) (q (w 0x5d423889bf0245 0x26443df402d937e 0x1a84473861d025a 0x7c016860f0822) (w 0xbe147833c805b 0x245a02bc4ef0f59 0x4b204ec8dd1406 0x124696413f8f8a))))))) (q (q (q (q (q (q (w 0x74e2da8c968307 0x29aa0fdccef15b5 0xc344a4895b0d3e 0x95625e88868423) (w 0x9ce44380031111 0xa1e3f289bf0fcd 0xa3e1e883db0999 0xad6016811b1111)) (q (w 0x1ed2161c3a117b9 0x362446b42c78126 0xa9c3008c5f12ca 0xb744fe898f18b2) (w 0x26ac47380d111f6 0x183432781750c1e 0x5141c7880685af 0xb5c19f42f582ea))) (q (q (w 0x79c01042d785ea 0x27bc0e4874083cf 0xc260c8880285eb 0x235218cc1911025) (w 0x12f446a40d981b2 0x23cc57a8d3a8653 0xe3e0a5839e86d3 0x233a1ccc4e11029)) (q (w 0x36121cdc0f501f2 0x51c3f4439f82b6 0x820a3cd091012 0x2b5c24f407580ea) (w 0x6c07d86b30a46 0x6c07a85228743 0xe841c78898874f 0x6c49483a3086e)))) (q (q (q (w 0x5d4302812101de 0x2eca1c7c61902ca 0x247c44c8021061e 0x2394303818f001e) (w 0xc7407784e1071e 0x16d409085d108e2 0x5940ba86051252 0xb0a007c01b0c32)) (q (w 0x514059877701a2 0xa4423885b5001e 0x1814090801b1252 0x1dd450d8064801f) (w 0x247c67c88990efe 0x181c59280210f0e 0x96c49c83a31392 0x18144948933001e))) (q (q (w 0x6c148816502ea 0x3e302805b0c32 0x221202dc6131119 0x2c6c25240658be6) (w 0x1943ee40b38ed2 0x279c44b888b0ffa 0x31dc24e886909a2 0x3e4089839f02be)) (q (w 0x75c00780b30022 0x8414081dc80cb 0x272c49c817102f2 0x514472891f1822) (w 0x24ec0af89150522 0x31f424e84d113ce 0x3c307861318ee 0x44c008806503ae))))) (q (q (q (q (w 0x2ce07c8111018a 0x82077c1e30041 0x19fc4e940f99472 0x121c66982f483c7) (w 0xbd606480708587 0xae637a82b914d5 0x1ed423a83930f35 0x188414c8359022e)) (q (w 0x304236438f8042 0x6b60d68b348727 0x1f9c3f980030fc9 0x8e3278022873f) (w 0x2202129c60f04a5 0x12405443a187aa 0xe3c39943b185a2 0x46c0168768871f))) (q (q (w 0x642b18460876f 0x7241c743b983ee 0x3c0fb83b9119e 0x1944306872f0522) (w 0x6438381650e82 0x15e401040198e72 0x1d9c4a588008393 0x154439a86210f7a)) (q (w 0x19fc31d84a483ef 0xedc39b86210f7e 0x2c3c39a81f70ede 0xf4c39c83df0aa2) (w 0x1eb20fbc01907b2 0x1ce41ef81f70c0a 0x7de00c83d907a6 0x6209ec4550279)))) (q (q (q (w 0x16244bc4015802a 0x25612280948033 0xe52115c22b07c5 0xd2c0e542458b2a) (w 0x9de13b80208397 0x8213cc2790041 0x9fc01041898312 0xa06140802084ff)) (q (w 0x821a5c57b0041 0x1574010438f8ada 0xede2b18020872b 0x821dcc5690041) (w 0x9c401042838506 0x20e041802084e3 0x82043c0870041 0x1f401040898112))) (q (q (w 0x1e603c802080fb 0x820d7c1af0041 0x6dc01041b18362 0x6d60da8020836f) (w 0x820c5c18b0041 0x6cc01040818102 0x77e0ef80208367 0x820eec1dd0041)) (q (w 0x78401041e583ca 0x6fe0e181be8043 0xcfa045c1c30115 0x7920e1c73903ee) (w 0x2241e041e18502 0x2294309889e83ef 0x4bc30082fe867f 0xb2451b412f853e)))))) (q (q (q (q (q (w 0x1f437581c2853f 0xbfe04480ee8593 0x80a1e0c4551779 0x62607782bd0312) (w 0xc8209ac2510269 0x3c453425b84b6 0x1e2410543d18036 0x1c19c43d38fa2)) (q (w 0x2240e483c28673 0x15e278805687b3 0x5c009800d0385 0x2c402780ac801b) (w 0x5e03e83308027 0x35d408980f70385 0x68e07981a2809f 0x14e02780530385))) (q (q (w 0x6d450080df0581 0x70a1edcb090663 0x5c0d1804f00ea 0xf7e156881687bb) (w 0xf9e1ed83e389d6 0xb9c336806b039d 0x38c0748a6105b6 0x275c18082651b2e)) (q (w 0x22c2071c4eb0606 0x19bc5bc80e3017e 0x1c2c24383df09d6 0x256c4a387bf0d8e) (w 0x22aa05fc61b0f66 0x1adc1a4800100d6 0x12242de89b680d7 0x6ac68f848f01be)))) (q (q (q (w 0x13ac3378b7900d6 0xf7c15585d1003a 0x313c15583e7017e 0x256c4a387bf0d8e) (w 0x1eec3d387b3081a 0xcb43fe401d8c36 0x94c44c40bf855a 0x7405f87d701c7)) (q (w 0x121c30d87bf0dea 0x740018246803b 0x2fe0c98928803b 0x91a00ec01d090e) (w 0x741f180030712 0xaec63e8c1a803b 0x268424c40e981f6 0x190406f84d10bee))) (q (q (w 0x1bd4187895703fe 0x1ecc4ad8a1b0f7e 0x2ca0ffc5b50c3a 0x20c089424780ea) (w 0xab606b81c284a7 0x105419b8bd50385 0xe44093855b0b96 0x3ec1d5888a824f)) (q (w 0x6d46b642e781be 0xd2603e83d6866f 0x262426881971771 0x16d450d895b06ce) (w 0x1c65c80b286cf 0xe2617388088167 0x652123c007048d 0x79407782770312))))) (q (q (q (q (w 0x6520c4c3b9036a 0x9de0f280ef04ee 0x256c4fb8b910839 0x49e669812687af) (w 0x172027cd1d009d 0xefc56d405d882e 0x127424d837709a2 0xf7e0da82c8877f)) (q (w 0x1bac15f823f037d 0x74448a40fd81fa 0x290211fc48703a3 0xc8c2208bed0572) (w 0xbe414582010092 0x80633f86f50e16 0xae60da83b703c9 0x96013802513a5))) (q (q (w 0x9e0da83950aa5 0x47a0c6c1a10319 0x3ec16081b3036a 0x734031826c85f3) (w 0x1c40638af114e2 0x351406482e105b2 0x4ac363804b02f2 0x1872025c28b0cfe)) (q (w 0x4400a4063858e 0x12f46b0400b8016 0xe1a008c17901a2 0x18bc38c8543078e) (w 0x112c33285fd15a2 0x286c0bb8a770902 0x1ed43d98a8f131e 0x18c30e82e105b2)))) (q (q (q (w 0x6cc0f0401581a2 0x652031c0790392 0xbac01740798436 0x77c03e8194805f) (w 0x350a064c19703ca 0xb240e18ac900ba 0xbe202ec07500fa 0xa620bbc0c30746)) (q (w 0xf2a0e6c17903fa 0x261a0fec3b70362 0x1314006421b8392 0x13c4462426d8996) (w 0x17ac13882408533 0x221210dc1c90436 0x221a138c02d0236 0x46e44f802d0236))) (q (q (w 0x205a163c15f0689 0xb26494889903e6 0x32175c6bf0019 0x1afc28d84490986) (w 0xf7217cc15f192a 0x7e4175432382be 0x275466f41f9946a 0xa04163832303be)) (q (w 0x1f40e141df876e 0xd7446e407580ea 0x944e68a3685d7 0xf2e0ab84d2870f) (w 0x21e13f808703cd 0x2240af80eb0251 0x8241a340eb8392 0x31ec11383250092)))))))) (q (q (q (q (q (q (w 0x4a63be815105f6 0x2240fb836f0585 0x265c0db83910772 0xe1c21b873c8413) (w 0x2a143df867f189e 0x187c3dd87a70f7a 0x95e12b89e0844f 0x1efc33f828b05e9)) (q (w 0x2b5c02942f58c3a 0x4be0bc812e80a7 0x237c24e81d713cd 0x230217dc0fb0112) (w 0x2264458881705ba 0x36e06d81c2864b 0x342404181d7022a 0xa6c15f41d7828a))) (q (q (w 0xcdc63a87fc8537 0xd64688816b0c6e 0x2f0c38d835f08e6 0x14dc24388050976) (w 0x5ae27084dd086e 0x2b6c58385a10701 0xfe459789e10d76 0x8ac3e98d9d097e)) (q (w 0x12f41b488ed15ea 0x10dc6088bb509ba 0xd743d9895b1436 0x8ae30d87bb0f4e) (w 0xc6647984bd0631 0x1ef4542816b0f69 0x128c30d87bb0f4e 0x8ac21b8bb51822)))) (q (q (q (w 0x10dc6088bb50946 0x1eec3d3835d189e 0x1ef43b383190c36 0xca4184416b8c36) (w 0x5ac30d87bd0ece 0x8ae07d810a82d7 0x30e45478b0b0125 0x43da898f01a2)) (q (w 0x1abc54384f90276 0x263c62786dd1786 0x1ef43b38a0f0f6a 0x203c26a84dd0c42) (w 0x29741a2400189c2 0x56c32880af029e 0x1d9c0008aaa815f 0x2012000c6210f7a))) (q (q (w 0x2bc44f413b95be 0x1f9404182830276 0x2ad428484210872 0x186c47b87bd0ece) (w 0x3640b580010016 0x162447888908003 0x9433240af8b1a 0x344c16886910902)) (q (w 0x32c1458c4f0092 0x1be4294835e81b3 0x1aec37e82a30e3a 0x59c05c80b50d72) (w 0x18b42d085b5044e 0x256c3df867f0f6a 0xa2c3de8a850f66 0x186c3dd87a71a1e))))) (q (q (q (q (w 0x2e627087fc816b 0xd54688833717c1 0x1c5c2408c391026 0x26c440b87ff01a2) (w 0x1eec3d387b5131e 0x13740a2800b0c36 0x13f405c84e109aa 0x200c000815709f6)) (q (w 0x27a44a140b989c2 0x20c11580c508f6 0x263c0a28d0901f6 0x186c3d9895b0f6a) (w 0x405c8a0b097a 0x4c600081310173 0x120423282e1072d 0x34453b84910762))) (q (q (w 0x5061aa814082cf 0x1bd4627848702cd 0x1ed44c787bf0cfe 0x203c27084dd0c3e) (w 0x1ef43b3830909c2 0x4c605c81310c3e 0x313c0988b790131 0x187c3de87b312b6)) (q (w 0x600084010172 0x2e612e81730359 0xb64033819b13c1 0x24c05485f906aa) (w 0x3441bf8a770902 0x3fa033c98f09aa 0x250c16c863f046a 0x29dc0c880930bf2)))) (q (q (q (w 0x263c03380d106fe 0x1efc33f86c70a82 0x1ef43b387b312b6 0x188c3da84871122) (w 0x462784bd0b0a 0x236c30688e480cf 0x403380ff8022 0x29dc0a0848080cf)) (q (w 0x19fc37a80d106fe 0x15043da898f0f7e 0x1d9c0c887bd0ece 0x272098c6230f7a) (w 0x121c25e8131063e 0x188c3da8945189e 0x407f800100ce 0x16f41288d3a80cf))) (q (q (w 0x3fe687834e813b 0x2602098c36306d5 0x50626e84230b7e 0x9f430484bd0275) (w 0x59e56f880c8277 0xbf44a487f107ad 0x5ce09d82ae82d7 0x29428d845100ad)) (q (w 0x2b0c17640a58c9e 0xed414c800c8337 0xde20ccc64f0332 0x1fcc13186e302f2) (w 0x17c41258124844f 0x8ae15f8241112e 0x152c0928d6d112d 0xedc2fa85eb0496)))))) (q (q (q (q (w 0x4962d3849d0456 0x8ae06f80fb0ae1 0x8ac09280d1044d 0xc0c20f819b0d42) (w 0x57428788150046 0x193c2788057028a 0xb7418e8199014a 0x2960ae825280af)) (q (w 0xc0c0a484d106e9 0x34434b4125902a 0x28fc60788968293 0x1bdc1f4419985ba) (w 0x5140a985190fe6 0x494350822b0332 0x5cc48984b30292 0x4ee0b9893b0276))) (q (q (w 0x3fa0a4c34b0c51 0x144c1e982b10766 0x256c27085b50a42 0x1bac0408cf281ff) (w 0x20600581b50312 0x24ec48984bd0d41 0x5ce270817a82a7 0x66644b817b902a)) (q (w 0xab20cdc6a11275 0x24ea113c247002e 0x22bc0a98235803e 0x182444f41538276) (w 0x54c00788a3097a 0x4ee0a980090276 0xc341178d0f046d 0x257c37b800c82a7)))) (q (q (q (w 0x8de00586e8845f 0x1ec2120c00b0df5 0x2c38042518016 0x80e005820284a7) (w 0x53a12ec00b1061 0x2c4f3414f8016 0x626005818884c7 0xd02005c00b05f5)) (q (w 0x88400980ad0492 0x94c1a18203043e 0x4e32d845b02c2 0x83c0e587a50309) (w 0x2b614582a50272 0xb640e584dd0145 0x17e423280ad05c2 0x1a8c4c7895b08f6))) (q (q (w 0x1dac3b0875f0cfe 0x2814285835b06aa 0x225c1a680d1086e 0x24dc466892f0276) (w 0x28e29288e31226 0xaac036c06d1029 0x238c35080a3015b 0x14dc2ab40a3915e)) (w 0x79c037857d0d06 0x11403081710302 0x8b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,64987585124560023427915816),(1,8120885333),(2,3992255358286323751320279086555384421076484100),(4,2040033),(5,968391031363395624),(6,14631420108),(7,2040001),(8,4464566982732094545961),(9,8892344059559316684945),(10,11053788212023427930937364852288910145433119301638),(11,1013427027099820072),(12,277332120254960645426268094510),(13,2040039),(14,900786453511594037),(15,139103322169537),(16,8560081975006121230376),(17,1139543211977056444),(18,1387146622072692741),(19,1040457421293019176),(20,1720437186572705854),(21,3579082728199984521269),(22,139103321989175),(23,9445872482560102498477),(24,120960574365829),(28,9482761497898112253992),(30,963836847221030997),(32,1139537705760907317),(34,185597556968845900256696573084697532557822945642283017),(35,436884902009806879),(36,1396149973036736519),(37,8782560688990233978114063139774505),(39,117110270591112),(40,123709488275657),(41,855784545252982930),(42,14094708639879320035350),(43,5132063720829440823399705190342709),(44,6247244621162532862840330308976646),(45,117110202990646),(46,8486470657789723222056),(47,8121049175),(49,8892235973168259457064),(50,7933059324527737077814),(51,64987585124560023428177973),(52,4828255632155160073100154185134072239816556584),(53,540425229171115895995281000623014943203359),(54,74960521799798150146736181),(56,762603103169231981860301864966),(57,138548264181897),(58,9799016488),(60,1026924629963341877),(61,824246702672322673),(62,9195003944),(64,41210753670516480689284055328568549416),(65,9731907624),(67,8560194579840212541480),(68,13490004008),(69,7379346223155702169641),(73,15384998935372755279892),(74,58337718240859920180248708),(75,1616852743728062486),(76,8701453333496186985422967819132981),(77,11437229051169969790983),(78,13577312598339336134697),(79,1157561459850879096),(80,113945723088179528672485407),(81,344406966260204406539167625809891586121768),(82,123705125642280),(83,9445872482559699771552),(84,841831266642862133021270769670),(85,7047444454062500708488),(86,74960522083544168930025525),(87,210013902258241),(89,968391030826524807),(90,90553272372940959647232688031806941687487999384936454),(91,1080991469421314214),(92,49187399172081006313390656078796398633),(93,1013416031312281672),(94,131948912115776),(95,15436791910),(96,6442967087),(97,9334921796638550655048),(100,70126110045674199662788647),(101,1531274456545533971),(103,61146779990770190921103793021832724496),(105,12545173134338767101957),(106,131954348261448),(108,56498478130434929283111430253613326366),(109,117107988775046),(110,954845044417790005),(113,14362787894),(114,76471679385118692879810695),(116,1035946125218529463),(117,9445818456958035304488),(118,127008023060663),(119,1044926384022028328),(120,4464494902046164852741),(124,8892235973167118614568),(126,8486470648441458442281),(127,39099774403439946681235903009949307013248995098655),(128,117659959222405),(129,544982288518537269),(130,4888635184552671176412663670440000),(131,122113314174702018944639008),(139,3726625148993387438100),(141,1139534415010627648),(142,141303419248704),(143,1035946125218472070),(144,16913473632),(145,8301998720050741059670),(146,9150589429251901399060),(147,1080990919531618505),(148,53175407640847886449845611897240748063),(149,1387164214124494853),(150,139102583947294),(151,4650170931352864449880342329170961495587463209),(152,3726625137998069661701),(154,1657386792527454249),(157,118205553811509),(158,123709689569481),(159,1139528367696699447),(160,3800466171783631323168),(161,47522051017484428944849675546907557905),(163,15033565217),(164,140754200109096),(167,1139543209829449888),(169,70622986067759815520636314615705649199),(170,1585329197751697425),(172,4058720597063177322528),(178,712789),(179,1035883995898322997),(180,16911949879),(181,124829523484125544499830837),(182,1148620421573232170585545595513459014382125086),(183,4021840609816753848364),(185,34155954870271862334890015),(186,14362280022),(187,76472491059872331924897832),(189,614054531429565139975189995561),(193,421967083977702507402531253650557306552324),(195,1139536064412590180),(196,571997214338024133840117080104),(197,125905692565544),(198,4169428067157797150761),(199,1080982121559285920),(200,193520556802079),(201,139103657705574),(202,1026915284114505781),(204,614073270038068623056958824489),(205,16643981396),(209,117110270591123),(210,128462463042699176935047215),(211,34155954870292205112139807),(212,10846928735012546469894),(213,65804249997893968256935446047940362281),(214,6004321187997763671444367593512996),(215,100617059360808),(216,127005338427432),(217,100616522227752),(218,127005875298344),(219,127004801294376),(220,118210453495980),(222,968374535534575763),(223,1035923583015108649),(224,1035927981531652230),(225,9798992004),(228,132506789158952),(229,7748160275083819210933109015371820),(230,7221171720669131443227399329062953),(232,15034138720),(233,13577312601637871165457),(234,1139528367697559616),(235,7933059292089526059041),(236,118209782218888),(237,11437445232199360487465),(238,792724804889280552),(239,633898146418155671237040570408),(240,8892375584755567099944),(241,1950088878778253332),(242,1044931881714384936),(243,1044931881580167208),(245,47189744013587044282383003897085198353),(246,871574470501356290264854503455),(247,14295679030),(249,11437445226701668032543),(250,15385039471619370197012),(251,1044945627757707304),(252,9445818456958974992544),(253,4501514517374651056198),(254,132506654728232),(255,64984227425315542285066271),(256,8782545827966073633790317451190319),(258,11474338740137988890665),(259,11363464595622852960301),(260,1040457422434017320),(261,14094924823110016024646),(264,1860053720004730927),(265,15503908999),(266,130870204740245898366582796),(268,115463779390918945128488980),(269,5192893616968872978222011358191656),(270,9445818460808271995045),(273,110513871831185),(275,8302003224200124473384),(276,128461577598983638876569647),(277,74961333596168224074375221),(278,14295826504),(279,1013428127350202518),(281,544996581498593327),(282,1117016417075994744),(283,9445818439364976763040),(284,549492487027695647),(285,15385039467770274127925),(286,131957436039345),(287,15033172055),(288,139101174472878),(289,963823652343128117),(290,911231467481404650877782196265),(291,968391030826131496),(295,16711745608),(296,8560194574341781913732),(298,954863183070994486),(299,18777495598732707710884516554229514257),(300,1441187617906696224),(301,136896714440768),(302,1139543209829392529),(303,16913187028),(304,1035932929870848134),(305,968384434159108228),(308,544997681681129489),(309,139104327958615),(310,139103322218702),(311,963886881375723584),(312,1139534414206214216),(313,963886880704634934),(314,2039892),(315,574473094121325366181831811112),(316,132503030833192),(317,66526963736607),(318,1116958684795641909),(319,106114751537192),(320,132504104607784),(321,132503030603816),(323,1139528367697166352),(324,8855301951524280041616),(327,123160135106767),(328,52),(329,1080987620057030768),(330,7896134315035445354647),(331,9298240000219847721081),(333,1080982120821088388),(334,227799103071384261606997393420),(335,67798092523887674837497463422750949384),(340,105557411749943),(343,2039904),(344,210013230948383),(346,1139534415145738326),(347,12986944728737727979552),(348,8892371075659052679208),(353,8523364146483743998084),(354,262473514794769751731304177668),(355,1153045212618522800),(356,11438116359262070808617),(357,16711843924),(359,1585405621527388192),(360,767548819398283230912360726549),(363,9335137992516649533505),(367,15238595925285077114912),(369,8301958181607116439685),(370,127005875363990),(371,93700016129835722374291487),(372,1072082069062500289336427446302),(373,1657456617690325089),(375,1135011022429847605),(377,15237834825745218388055),(378,299613528476499759047693860870),(379,7932991724898828607541),(380,9445818456959444754625),(383,1044945625609961512),(384,1720437186371264559),(386,138546585804853),(389,7932964723096904826934),(393,93699942342885263978979381),(394,8620969901897855030498421259927583),(395,105559626604608),(397,105016045519022),(400,16711680064),(401,1013427027100229672),(402,1135012671428436021),(403,954863736451006548),(406,16912146487),(408,15238051037009635106856),(409,11437445230550093045801),(411,127008022913064),(412,70126184003809830262341765),(413,869299194304921649),(415,105559827841088),(420,117108055777320),(424,1387144423317872660),(427,107602810147447198309589033),(431,812187196989031197201966637124),(432,113949818828313847023517751),(434,25390246441303524251942918),(435,15237978979419355488359),(440,954875284611965060),(441,8117526771316441645188),(444,139104864895076),(445,792345703524182139857755627561),(446,15237834820247257538633),(447,1387137825308483604),(449,279808000481105357465559973932),(450,4868352778874006371916325094481926),(451,6653392957636123137696526896635909),(452,11437990250224087203893),(453,12027736550504854511622),(455,132506789388328),(457,1720442135448911919),(458,128108608659496),(460,136347495702623),(461,1117010915222388856),(462,963883583378350214),(463,1117010369560313872),(464,475423985674967991917669171231),(466,1724939137335214118),(467,136903627702419),(468,72846340956972236466946222),(469,1396146124611641366),(474,1153060607929049303),(475,132506789404712),(476,128108608430120),(477,31060567269318825506855496232324535221783078912053),(479,7932775553768532779070),(480,72846340961486832418758792),(484,106115154411670),(485,1585320401255981121),(486,1157564208629153856),(487,15053020597939398524959),(488,16710942784),(489,1927602769834524742),(490,4464589500728956428319),(492,1085481872896081960),(493,8523219987312384073768),(495,8523364136588206456872),(496,12545173132139743944757),(502,15385021453372368724041),(504,14094969864054763028527),(505,139096341798967),(506,14429904991),(507,1139543211641413805),(513,1477232909882040388),(514,127008023060615),(517,138551150108725),(519,31133566480215799031472148),(525,116558232870965),(531,1035951623782580288),(532,123314603042287727034376258),(536,6287759928510736227634059071889414),(538,864791188107345973),(543,7748761916058790362494394700169247),(544,1396163717401862163),(545,51509734935509093791522631834990166022),(546,12101960384210354642952),(558,51509329287318229683920250671667920900),(584,1387155418501275701),(625,544983387359059999),(626,33551491928950896100589612),(639,446468079598267178725527622712277674082348),(646,4169428084750654242847),(649,1860048775423967270),(672,1585320401323024457),(674,1157564208629350464),(712,115460976102887664130965566),(716,980554900497293909559706402848),(719,1639371844329504812),(720,210014103363639),(737,108210298300759652438523911),(738,15237834846086854664286),(742,70126220901794977823129734),(748,29319919527918515213860884),(786,6752053328661927673943),(793,1010265461698437987236542169120),(797,1387155418836820021),(814,1072164286016540534145626316841),(819,1787965337157812228),(822,1823994134176776196),(823,210013029621791),(824,1842008532686258180),(825,139104865665144),(826,1751958533056086060),(830,3514653),(831,3547445),(834,100615448461398),(846,3481959),(848,16979525716),(850,3383583),(857,118209782218887),(859,3252519),(861,3350823),(862,127008694264015),(867,3547433),(869,126035017979635242799349791),(870,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(878,14942340130748496445506),(885,118209782268051),(890,3547447),(891,123709756727446),(901,3547457),(904,262473514794756239832910438404),(909,3252551),(910,3318087),(914,1387212594783641653),(915,3481929),(920,14610298737421724516418),(937,12885696545),(938,9335169517714511872120),(941,14430027923),(947,3514721),(953,107605761626495690282967060),(957,3481957),(970,945882908138320296868516970544),(972,1396146124611772457),(973,15385039458423552778281),(975,17614340000011127101951973209923690502),(979,3481969),(980,871546361832352117565677822005),(983,1085493419378811013),(994,5838921759),(997,1080925489730166837),(1001,13577312605488510935113),(1003,1396163716932083743),(1008,544968543952085012),(1015,4464621025926280814633),(1042,544971293200973856),(1045,544997683828957215),(1046,13578406981846893895725),(1047,127008022913159),(1049,12987016787982040137745),(1050,12986944720490987782175),(1051,544971293066526751),(1061,544971292596895776),(1084,1589824000480477237),(1096,7181353014),(1113,59152694578462176571797440854736879652),(1114,1585329197751197713),(1123,279807395833728110513388732462),(1125,6752053323163966824521),(1127,1116972980930379896),(1129,139103254118496),(1135,117111478468741),(1144,1720442135247331383),(1152,16979361822),(1165,210013029621815),(1174,11363649248705133223956),(1182,1441187618913443871),(1186,3416421),(1187,3383639),(1188,3383607),(1193,1441187618040913952),(1194,1540282755446104086),(1195,1396149973036736534),(1197,3383679),(1199,1013428127551529110),(1207,1585320400316342304),(1208,29319919527918515348176916),(1210,3657476037802967030885190633887544271446360070),(1214,675614717339238430),(1218,544988887534706719),(1223,3416405),(1225,8597047484457519939624),(1226,272376128562311576242564104223),(1229,15827743316089871400992),(1231,127008023060630),(1236,240188780772708476631948460052),(1242,3023159),(1245,544971293200875552),(1259,14094852751219776282646),(1260,127008023060503),(1264,262470492037476332793191841836),(1266,13134536697925339783204),(1268,12282150975),(1269,945888952177100037259702812692),(1274,1819512527668027438),(1275,1720437186975481918),(1276,1044947826982305928),(1278,3416373),(1283,3514709),(1288,1117010369560707136),(1289,116561655029832),(1292,103374594981762691779411975),(1293,3383655),(1294,66527634972710),(1296,1157531219388539030),(1307,12101573072442572177416),(1310,1441205211435073591),(1316,1396151622304153638),(1319,4464621025928092581905),(1320,9126993941),(1324,1720435537103675423),(1329,1387141674270367780),(1331,2793801),(1333,1396149973036736550),(1334,89464237222577361335427089),(1336,10920927384338698674214),(1337,1396151622304178214),(1339,1531277205324841013),(1342,8412616123095850721344),(1345,19647332235247982129446932),(1346,3514697),(1353,14362091615),(1357,12101519022650443767878),(1358,89464680070542517336350758),(1359,1441187619047645215),(1362,1860034479222349855),(1367,1531277205324840980),(1369,1396146124611698710),(1371,1697908740726382630),(1372,14429634655),(1374,1720442135448969310),(1380,118210789040275),(1381,841868142865338988141386137620),(1383,13356163207),(1387,10738647173),(1389,1612350795918647366),(1390,1657386792527913008),(1391,53330676457503),(1392,9445872500153832251552),(1393,117107921231941),(1399,138544975192117),(1402,1080990368634101844),(1405,14094924821460748320806),(1414,210013231210558),(1418,1135039057156775977),(1429,11806425149670160670752),(1431,32946918338680239438708780),(1432,436899197338763296),(1434,544961945942654984),(1436,193520556793888),(1437,1585320401255964704),(1439,1153060605445120093),(1444,1720435537305067551),(1452,33853944744784538091667500),(1455,127008492937417),(1468,25636462686),(1473,1071984270166909129),(1493,118210990366855),(1498,544988887400448032),(1501,15034212557),(1502,8560329699926614810760),(1504,14942340134597927993410),(1510,1040453574143320214),(1511,70126110207819738898301060),(1515,70126110207823587592184006),(1521,999917328266616967),(1523,131957436063918),(1526,11437445232199360462895),(1540,8486515702033475092617),(1543,14899929271),(1549,1035946125218201734),(1551,544988887534706720),(1564,12544240884268099248148),(1574,1396151622304178198),(1575,67),(1577,12987016787982039638033),(1578,1441205211435032629),(1579,544988885588303925),(1587,14430101654),(1591,19647332235249081641074710),(1600,1387144422915194900),(1604,544971293200973841),(1607,1441187618913443888),(1612,13134590742770001485897),(1621,110513200824455),(1623,123160269398222),(1627,13221675141),(1629,66524815990815),(1633,262470492037476332793527459884),(1636,12986944728737324982289),(1641,127008023060627),(1646,1585329197751713809),(1647,1153045212618539184),(1653,544969643463712806),(1654,1153054010859307153),(1656,9482495749231247278216),(1664,123708011348104),(1668,9664471073),(1672,7464206541841843005539712053641282),(1677,1040455223679312073),(1683,1585320401457225760),(1697,122060220588179),(1698,11363649242107862130708),(1699,11363649243207575085076),(1707,120960574890117),(1718,14429905062),(1731,11363649245956354228265),(1732,12544240880419607224340),(1739,11806425149670295044137),(1742,1657386792661942317),(1746,262474118076930293647676858374),(1747,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2549785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc16c83f1118d 0x1144f282a50a66 0x150426a87f304fe 0x2334243850102aa) (w 0x256c3a6867f0516 0x1d843d3877b0e86 0x28dc21b8a9b131e 0x4ec61c87490e4e)) (q (w 0x24dc48e835901a2 0x2b444b80a311c6 0x244c47188af0d42 0x67c31e8a6a808b) (w 0x13541dd80a91a22 0x1bb439187a3140e 0x24c37385010a82 0x34421b849110f2))) (q (q (w 0x1204533835e80df 0x27d44f0871d06aa 0x24e16c82e101a2 0x2763cc89b50139) (w 0x24e26a84dd0125 0x1d7c232895b0395 0x1764280897106aa 0x10dc03782e10126)) (q (w 0x121c0bd809d01a2 0x238c466892f0276 0x1b6471806d0a4a 0x1b4037c1171239) (w 0x24dc48986a101a2 0x116457804511c6 0x24ea036c0d700e9 0x2d2407f4045808a)))) (q (q (q (w 0x27aa04ec95b0b6a 0x7dc44b8353061e 0x249c1c883b90102 0x1e9c306891d013a) (w 0x1d9c4c7894512b6 0x141c3b0875f0eca 0x1384350892f0276 0xcc1cd4081902a)) (q (w 0x9fc11180b1022a 0x108421e87f302b6 0x1a8406880810112 0x244c49b88150296) (w 0x662040c045115e 0x99c2ed87a106ce 0x2762da82230fe6 0x274051c0fb0331))) (q (q (w 0x10f411187f2813b 0x24dc49380a3013a 0x244c45780450102 0x1b944ad8314813b) (w 0x225c1878d470dbe 0x5e41cc881501da 0x24dc4668127123a 0x244c04086a101a2)) (q (w 0x11649d8045013a 0xb740b587031479 0x244c13e80448103 0x27611a88ae808b) (w 0xb02051c60f1275 0x18ec0cd40a9836a 0x205449e870513fa 0x11404e82dd112e))))) (q (q (q (q (w 0x3440928c0e815b 0x27405680a311ea 0xdc04a4045808a 0xd1408581dd0482) (w 0x56c04180a7029e 0xd405540378502 0xd141cd81dd0482 0x20c01b80a7029e)) (q (w 0x1d8201ac28102b6 0x1834281891d03ea 0x138421c86a101a2 0xd440a87f3028e) (w 0x114489813b0a8a 0x1ba01bc93b115e 0x238c35080d10c1a 0x8d447180371276))) (q (q (w 0x33422e4037915e 0x5b2037c28b018e 0x23342438adf05fa 0xdc0ab828b05ba) (w 0x1fcc0f58814812b 0x1d541ff84f119da 0x24bc09d864f00ae 0x24ec16e8045119a)) (q (w 0x1b9c4a4867d17da 0x23d4068863b0dbe 0x244c01b828b0146 0xda04ac927012a) (w 0xdc204ec91304fa 0x79c29a807d0752 0x319c3aa40a38316 0x3ec01b804500ae)))) (q (q (q (w 0x25604a8897013a 0x24ea053c75500ad 0x1af43aa4095812a 0x27401b804500ae) (w 0x70201bc93b012a 0x19b420d86cf044a 0x39c07081190222 0x19f40a1813701be)) (q (w 0x23c048808d0d4a 0xa9414e86df0dce 0x1c13040578516 0xb4c306833d032a) (w 0x11c406887f300ae 0x19443508035005e 0x4ec44b830f1276 0x5c40f2892f119a))) (q (q (w 0x1140e4828103ce 0x22440a84e10296 0x27c10e4035806e 0x79c01a80fb0792) (w 0x22402281c90502 0x205201ac8af006e 0x24741028333061e 0xde202bc8970c26)) (q (w 0x15c47a80d1081e 0x244c01a8897124e 0x3f446740579276 0x23607d80b311be) (w 0x32ba048c1f10371 0x6fc1fb8be3051e 0x35b407d80910792 0xd402b808d008a)))))) (q (q (q (q (q (w 0x24ec01b88af1226 0x173201ac91304fa 0x2240f381e5036e 0x127202bc5610502) (w 0x1b7c4a482b301be 0x1834068891d1a8e 0xc3c49d860f11ea 0xe4440a88970516)) (q (w 0xdc01a88af00ae 0x244c0768adf008a 0xd601b8035102a 0x29c0224057846a) (w 0x14447a822b12be 0x22bc49d8037006a 0xfb44f0403580ae 0x5042fc87610b82))) (q (q (w 0x14140ac82db05aa 0x11c18182391662 0xf6201bc15109c2 0x199a022c447071a) (w 0x2b6a023c0e701c2 0xefc1bb80df012e 0x1462da82fd05ee 0x15e00d816707a1)) (q (w 0xddc0a2899b07a5 0x2d22046c49d0226 0x2b6c3ff869d0f9e 0x16d4007849706ee) (w 0x1ffc3a989948123 0x2294440809109a2 0x232048c5b5001e 0x1ff2046c49b09a2)))) (q (q (q (w 0x3ec04881a70102 0x2b3c24e4081811a 0x24607d808d823e 0x31ba040c4370101) (w 0x55c16e8a8314a2 0x2254456828b05fa 0x4ec02b80910102 0xe9c03a86070036)) (q (w 0x222a02bc035001e 0x6c485809100a2 0x228c30389091222 0x2401a8057001e) (w 0x14601a824f006a 0x15e45381730ffd 0xd9c3af83170a01 0x229c02b888101f6))) (q (q (w 0x15e21b800f0036 0x15c304802b0595 0xbc4029402b886e 0x1c0c5958d97028a) (w 0x222c16e80fb06ce 0xac48588a3031a 0xae00d83a7001e 0xaa02bc0090069)) (q (w 0x4ec01a80510012 0x22b43e589108057 0xd40158057001e 0xe2015c035049e) (w 0xe63028149001e 0x24a2007c00f0641 0x1c0a028c01b0c0a 0x15e132832b06ce))))) (q (q (q (q (w 0x15a040c50d0ff9 0x3ec0c7814505ba 0x634132808100af 0x206007803900a2) (w 0x1440c680091115 0xac0408039001e 0x3c01c8057006a 0xae01a802b00a2)) (q (w 0x244201cc7cb001d 0xd401580390012 0x9e42d280a28013 0xdc40b402b83e2) (w 0x24a447288f71266 0x18240078c4f0036 0x96a007c2af0c0a 0x3e00783a30ba2))) (q (q (w 0x484007860515dd 0x4ec01a80090c0a 0x6d41ca854e8013 0x6e2cb8214801f) (w 0xd600486731275 0xbc0ca81010691 0x176c25b8382806f 0x99c21e8833048a)) (q (w 0x14606b80da8073 0x3aa02bc0f300e9 0xa1400940818cb6 0x2600481748027) (w 0x4d2048c613123d 0x59413a4095965e 0x13a004c009006a 0x226201ac15d0106)))) (q (q (q (w 0x54a04bc8170f8a 0x1efc37a828b0466 0x1eec3d387b312b6 0x369204ec0090c3e) (w 0xfbc1af409f8092 0x2403388f28147 0x23c401688a8814f 0x16342c488911266)) (q (w 0x2ae15a88a0805b 0x23da04ac09513c1 0x2ac48340ad8236 0x2c630780ac8157) (w 0x239a066c5f91b11 0x36e00488e90002 0x39e2c3858b06ad 0x3ae004806711ed))) (q (q (w 0x1b72079c067110d 0x25bc59c8bc1056e 0x1efc10681e28203 0x42e004861d0fc2) (w 0x323a08ac1570201 0x209208cc2db040e 0x55c16e81151b4e 0x2430e87bd0ece)) (q (w 0x46e2708a58822b 0x1efc37a818319d5 0xa82090c0090c46 0x23e2092c28d05b2) (w 0x2b447441358156 0xbf404f8a72826f 0x4e609e8bbc813f 0x4ee45080c31111))))))) (q (q (q (q (q (q (w 0x50644f80c3110d 0xc4c0cb84d10b21 0x1efc37a82fd14e6 0x23520a1c7b312b6) (w 0x235a0a4c00900ce 0x17c47f414f9426 0x227413888d882a3 0x566016890c82a7)) (q (w 0x17040ce80c115f5 0x48e09188a08183 0xe720b0c0470d99 0x2a434280f70f5e) (w 0xcdc20c81d11206 0x79207bc00f004e 0x106446b8089047a 0x6d40078027066e))) (q (q (w 0x241c16b813482cf 0xc6c163416b83a2 0x5b6140865b19be 0x22c444c810311ed) (w 0x7f4309816d0c1a 0x16cc2d041038012 0x1240cb83850a9e 0x256c0b9c11914e6)) (q (w 0x1ecc38586f50cfe 0x22b430f82fd0f7e 0x24ac44a8939003e 0x77a081c0090206) (w 0x196c00b82c700f2 0x5ac48140798502 0xedc04483c082eb 0x606307832482f7)))) (q (q (q (w 0x221a0c1c009063a 0x5ec442888d0476 0x2419b861d0f6a 0x32ec0378c8082f7) (w 0x124145867f189e 0x18743df86f505fa 0x60c0bd81858012 0x102c163417b866e)) (q (w 0xcdc140865b02da 0x226400f888082db 0x7e40af81808307 0x22c20c0c11d0012) (w 0x1c94011416d82da 0x2b40b683b5001a 0x18743df867f0302 0xcdc08e86bd0306))) (q (q (w 0x2a7a006c17b0012 0x3ec15d881305e2 0xee409c4023836a 0x61444a41398112) (w 0x18743df870b0046 0xa4c45640238012 0x360ba800d0046 0x3222011c3031019)) (q (w 0x2943f6802305ba 0x223a011c00901f6 0x109c011c023030a 0x360ba800d014b) (w 0x242c19b81851115 0xc3c0648a6a82db 0x24541e6802f1012 0x1bd40b688a30502))))) (q (q (q (q (w 0xcdc1db87bf1116 0x3448589110c36 0x201a006c00902ea 0x4d4017c0091976) (w 0x5b60c288888193 0x1ff209ccd1b0271 0x606004817b9976 0x6140648023066e)) (q (w 0x4842018cc28317 0x17e423381cb0726 0x42c56584c10972 0x313c09580d10902) (w 0x1ed44c787bf0cfe 0x1ef454287b312b6 0x2274452828b0c3a 0x183c0568a7d0012))) (q (q (w 0xcdc0c181391162 0x1d6c22280ac831b 0x43c0308075044e 0xc3c4ab80df0226) (w 0x57c472891f102e 0x60c016818d003e 0x1ef437a895b150a 0x2430e87bf0f66)) (q (w 0x32419b81390316 0x3240c58427001a 0x20241738cb680eb 0xe441dc81f7179e) (w 0xe4c27f41398112 0x17e464c84650396 0x34408581251b12 0x263c3df867f189e)))) (q (q (q (w 0x1ecc4ad87b5128a 0x2430d87bd150a 0x23a409c88d906b2 0x245419b888b0c1e) (w 0x242430d87bf0dea 0x32403a890d1216 0x40a006c009001a 0x5d4006839501ee)) (q (w 0xb3401582ee80eb 0x2041a182c703f2 0xa0432d801f02be 0x249401188a7071e) (w 0x8e03a8175001a 0x17241d1829505c9 0x3c0138167016e 0x23f40b68395036a))) (q (q (w 0x4d400680230ba2 0xcdc3068898801f 0x9c17e8172804f 0x1bd433f895b015e) (w 0x18743df87b30e16 0x22c2013c3950012 0x174400780270c1a 0x29aa015c00d0046)) (q (w 0xb641708049070a 0x7c40b8491061e 0x256c01680ad0056 0x1efc3d986f50cfe) (w 0x184c01381830c3a 0x17440068395066e 0x294004800f0046 0x183448a400f801e)))))) (q (q (q (q (q (w 0x205a006c00f001a 0x226405480df13ae 0x18743d9894712b6 0x3e004800d0c1e) (w 0xa0c1cf814d1375 0x201415c83030496 0x9cc054832700fa 0x121c30c800f11e6)) (q (w 0x3e004800d0006 0x8fc30783231161 0x8c03c88808047 0xc8c4564023847e) (w 0x8e11f8023112a 0x6d4054805703c1 0x23cc1398a11076e 0x121c30c800f0046))) (q (q (w 0x3e004800d0006 0x1efc03482dd0401 0xbf448f805f0c3a 0x34004860f189e) (w 0x8c03c88b08047 0x34307800f047e 0x97a007c60f1272 0x3424380238082)) (q (w 0x205a007c00f004f 0x226401a87f504d2 0x24006823f0c1e 0x1ecc55288168057) (w 0x24307802b0c3a 0xa2415e402b801a 0xd417f81e5042e 0xee404481b50646)))) (q (q (q (w 0x1440db8276805b 0xb444080171a02 0x2400e80890772 0x205a00bc5d1047e) (w 0x5c271801d8c1e 0x3c004800d0056 0x44a007c613004e 0x8a00bc10f00da)) (q (w 0x2fc0068487001e 0xb0a007c00d090e 0xe4420281f706da 0x201a011c3b90112) (w 0x244488c4f07aa 0x3ec1ef8110804f 0xac1ea87fc8057 0x313c013821300a2))) (q (q (w 0xaa013c8910012 0x3a016c82f00a2 0x38a013c537004e 0x1ecc24384d90662) (w 0x9c29b800f0c3e 0x4a400740278012 0x14dc62b800e8083 0x79a013c0270012)) (q (w 0x22c202fc08304fe 0xc3403840698c1e 0x313c02f836102e2 0x1efc37a8a190cfe) (w 0x256c5bc89470516 0x3c26c861f0f66 0xcb202fc0090a6e 0xf6c44c406d8c1e))))) (q (q (q (q (w 0x3c30784d900da 0x1a2036c0090a6e 0x8c400c4075804e 0x2c3425f88350033) (w 0x2d240c8814b14d6 0x1bd44ad8767061e 0x1efc3d987bd100e 0x3c62788d70c3e)) (q (w 0x29aa03cc5d10012 0x25bc1878b490032 0x183c4728817106a 0x1bd44ad87671672) (w 0x187c3df87b30f7a 0x75c2e88009189e 0x1d403c800f048e 0x205a00cc53700da))) (q (q (w 0x183c00489391056 0x14dc0078019045a 0x194401b81e68033 0x16f43cf40378502) (w 0xac421f8049156e 0x201c549830f1692 0x1ecc37a894512b6 0x35430e87bf0f6a)) (q (w 0x23ec47f8907006e 0x184c01180890772 0xaac03a80190746 0x2429b800f189e) (w 0xb4440401980da 0x1f4342402d9142 0xb41db80a903c2 0x6d4013806d0032)))) (q (q (q (w 0x1d64158902806f 0x222446b8807006e 0x640048537001e 0xac0f7403780da) (w 0xb401b824700a2 0xae013806d0032 0x8c04481891111 0x64016802b0c26)) (q (w 0x23ea00cc02700da 0x27c3068211019a 0x12406d843106a2 0xbf41ea811906c2) (w 0x97c0a7815103aa 0x1c2c3d98c4f076e 0x263c3df867f0dea 0x3c27b861f0f6a))) (q (q (w 0x8e00480190a6e 0x11041c383010241 0x3c627826b09b2 0x256c3df867f0dea) (w 0x187c3de8a850f66 0x2782013c2fd0012 0xa405a84bb013a 0x36c48180d9086e)) (q (w 0x29240248b0d004e 0xf5417e8119189a 0x9bc12f814f02a2 0x1c2c1458c4f0046) (w 0x263c3df867f0dea 0x187c3d9895b0f6a 0x6429b800f09ee 0x8c43ca40238012)))))))) (q (q (q (q (q (q (q (w 0xd44010809f0496 0xba416880d902e2 0x29241b0819711ce 0x75402082fd0232) (w 0x2241dc825f02a2 0x19fc4c7895b0046 0x1ed43d9870b0dea 0x14dc007861f0f7e)) (q (w 0x86004828b0032 0x1bd44ad80550ffd 0x187c3df87b30286 0x267c5af80df09a2) (w 0x8400083b90722 0x2429b800f0032 0x4b43eb80788043 0x187c3df86f504be))) (q (q (w 0x8e00480190a6e 0x26424884bd0125 0x19fc3de8009189e 0x240c21b809d0f7e) (w 0x53c0a883f301b6 0x13dc30f802304be 0x2400c8537001e 0x194404b88068047)) (q (w 0xb4c178830f067a 0x5c40cb8a6314d6 0xaac14081e703ca 0x187c3df867f0dea) (w 0x337414340278012 0x1ef43b384d900be 0xee401380d50c3e 0x8429b800f0112)))) (q (q (q (w 0x6412f80230746 0x21c143402b8012 0x12f4151815502e2 0x1efc33f828b01a2) (w 0x35430f87bd0ece 0x2404483b9004e 0xe8c0108537001e 0xac473825f0046)) (q (w 0x2f9c5c140238032 0x3bc0f381b10502 0x2f5c0fb8bcf0076 0x2241dc839113f2) (w 0x8401180010412 0x2400c8537001e 0x1ecc19882728043 0x136400480210c3e))) (q (q (w 0x8e00c8537001e 0x3c011803d11cd 0x8e00480190a6e 0x9e62783a10011) (w 0x342412a80d11351 0x1ff42708027010e 0xf0c1a9803b0842 0xe445e7888703ee)) (q (w 0x82404483b901da 0x8c24380011122 0x14dc00780190042 0x15c00b400f8012) (w 0x1440884017809e 0x8630780968033 0x18c19c82510031 0xc1445840198392))))) (q (q (q (q (w 0x9e00480238c1e 0xdf447280890031 0x186c31287b31272 0x9c19181d109b2) (w 0x3c3078021017e 0x860c280198012 0xac402a817f02c1 0x201c54980710256)) (q (w 0x6942e18021026a 0x1bd433f8a1b12b6 0x18743df87b30f76 0xa2c30988fb0a42) (w 0x23f447f8009189e 0x90a010c019001e 0x74c3f340278032 0x23e40b580351206))) (q (q (w 0x18743dd87a7004e 0x23f446b802101c6 0x9e004800f0032 0x33243f3825d00e9) (w 0x1ef43b388071526 0x9c45081350c36 0x38c00c890711ae 0xba013c0090042)) (q (w 0x33c459f402b8032 0x6cc07288330bae 0x1714028875f0f42 0x10f42da80170222) (w 0x25143d380fe805b 0x1d843af87650ece 0x1a146ab84b30a0e 0x2a4c3f3843d005a)))) (q (q (q (w 0x4d409d815b100e 0x23ec0a2802b1142 0xe8c3098089002e 0x241c01080e3004e) (w 0x2400c88ff11fa 0x4fc0714017801e 0x4b200cc01704be 0x2412f81d51976)) (q (w 0x232c0614021802e 0x59409b84d90c4a 0x8418e825f017e 0x2400780170032) (w 0x86096825e8033 0x9e00480171976 0x262015c0170041 0x239c627802b09c2))) (q (q (w 0x187c3de813511fe 0x2400b8019004e 0x97466482868057 0x240ea89030276) (w 0x6a435d8428805b 0x46c067862b009a 0x314c55e820b0a26 0x2a4c158802d0b6a)) (q (w 0x256c3b387a7100e 0x1ecc3de87bb1436 0x23f447f8c4f0c36 0x9c09a825f001e) (w 0xac07180170032 0x5f433340178012 0x139407080710e62 0x2ce469380490b7e)))))) (q (q (q (q (q (w 0x13845a482b100aa 0x6943ff8753061e 0x229c45488810516 0x19fc37a87bb189e) (w 0x1d9c3d9895b0f7e 0x24007861d0f7a 0x5c24381850033 0x6405780a10ffa)) (q (w 0x1ecc4ad8487189e 0x6600b80090c3a 0x5c013c4870309 0x24034817b0057) (w 0xbe65d8008805b 0x86a015c02b0301 0x1141e2810507f6 0xd604484550392))) (q (q (w 0x183433680d31149 0x124070849113ea 0x19fc627830f0566 0x22c445487b5131e) (w 0x121c006828b0452 0x1efc37a87b31436 0x2400b861d0f76 0xac44f88810ffe)) (q (w 0x3e200cc019005a 0x7fc53580bd032e 0x1efc37a831d061e 0x5c1d180090c3a) (w 0x94333402b8112 0x17f424086cd0b86 0x34408582d90196 0x201424884bd14ee)))) (q (q (q (w 0xac40b880f0c1e 0x1eec1458c4f0452 0x263c3df867f0dea 0x18743d98a1b0f6a) (w 0x2614476402d8012 0x2034307803789c2 0x24007802d1252 0xacc06f8c1a805b)) (q (w 0x91c145800f061e 0x7400480170002 0x1efc37a802d0002 0x2400c80170c3a) (w 0x202400f8816805b 0x121c006802b0077 0x91c60d402b802e 0xd1201ec017001e))) (q (q (w 0x24e40af811d0502 0x2422020c31d122a 0x27d4336860d0262 0xb4c020801f121a) (w 0xf409b849101a2 0xacc02480df01c2 0xc74627830f03fe 0x1ecc50d82290cfe)) (q (w 0x1bd4243800d0516 0x2430e87bb0f7e 0x5c01d80170056 0x221a015c019005a) (w 0x138460f802d8c1e 0x2401587fd0296 0x222a01dc02b1132 0xc74015803b0306))))) (q (q (q (q (w 0x227a00cc0170032 0x242708adf183e 0x2240ec81450016 0x307a015c0170032) (w 0x3ec00488051572 0x2240ec81450016 0xae01580170032 0xd645183cd0069)) (q (w 0xddc0cb83a513ed 0xa6c56486eb05e2 0x44420d82ab0616 0x16d400580fb0112) (w 0x121c00c802b001a 0x10b412b403b802e 0x175c56e862b0c5a 0x264c2c981fb105a))) (q (q (w 0xb8c1e283fd06ee 0x313c01d8cb70066 0x4441d182ab1122 0x2240ec815d0fbe) (w 0x8bc1f286f7027a 0x1e843ba85b51146 0xac00688ad06ce 0x6400b80fb090e)) (q (w 0xd44af826d07ea 0xbc45888a30dee 0x6401580fb001e 0x27a44124033802e) (w 0xac019897d05ba 0x2404481d9028a 0xae00b801901f6 0x6407d800f0119)))) (q (q (q (w 0x32ec4514033802e 0x3c60440358012 0xee00b801901f6 0x872015c02b0065) (w 0x79c1e482bf066a 0x2240ec82810392 0x288431a403381f6 0x12cc6b681af0482)) (q (w 0x23dc2eb85070b26 0xd9c21e875f0f42 0x307c47687e515ea 0x88c68481d909c2) (w 0x3ec044803301aa 0x5c00480190016 0xf61d1802b001e 0x20143ea84bd149d))) (q (q (w 0x342401980d5007a 0x3c1d1800b0446 0x5c00c80fb0012 0x91c08f400b8056) (w 0x3c004800b0002 0x60158019002e 0x76419781770081 0x24488803301d2)) (q (w 0xac00c8017001e 0xd9c488803300ba 0x4006861b0f66 0x3ec004800f090e) (w 0x601580170032 0x57c0ec80890075 0x40158019002e 0x10d4025833e8003))))))) (q (q (q (q (q (q (w 0x18743df8c4f05ba 0x16a005c0090002 0x2c3f082a702f2 0x19fc238861301ce) (w 0x18743da89450f7e 0x2e06280090002 0x36443837b113d 0x3e4438c55113d)) (q (w 0x22a444080250589 0x2cec5da848109ba 0x4425e8c1f07c2 0x1c2c2e8800b001e) (w 0x1ed44c787bf0cfe 0xe8c30e87bd0ece 0x4440628113028a 0x1a200bc0010012))) (q (q (w 0x24088800b0fde 0x94388400b8002 0x22a444088ad0866 0x2cec5da848109ba) (w 0x4425e8c1f07c2 0x1c2c00b800b001e 0x1ed44c787bf0cfe 0xe8c30e87bd0ece)) (q (w 0x4440628113028a 0x1ff2005c0010012 0x313c0578c4d0142 0x256c3df86f50012) (w 0x104c65740178f66 0x2d7c1b68d57077a 0xeac3ff40198722 0x1bd400b8881004b)))) (q (q (q (w 0x121c00580df0f7e 0x43a005c0090c3a 0xae07a80d702c6 0x18042fe85c30029) (w 0x4445388a91102 0x3441f08aaf097a 0x121c627802b001a 0x1efc33f86f50e16)) (q (w 0x1ecc50d87b5131e 0xe8c00480010c3a 0x1dc0e18cd3010a 0x242a005c00b00fe) (w 0x228c0ed8389133e 0x1efc37a800b1116 0x2e00480010c3a 0x2bc4a982dd00b1))) (q (q (w 0x19fc3858001189e 0x363d9895b0f7e 0x22140ab82590229 0x121c62780af004e) (w 0x1ecc4ad87bf0e16 0x5600480010c3a 0x229c44082a90665 0x18743df86f5002a)) (q (w 0x221200ac0090002 0x51408380270202 0x1efc3858c4f021e 0x84c02887bd0ece) (w 0x18743d9895b015e 0x9e00484870002 0x121c01380df002d 0xeb200bc0090c3a))))) (q (q (q (q (w 0x1840a2850515c6 0x44408784d106ee 0x84c028849b093a 0x9c06f8024804f) (w 0x1bd400b8881113a 0x1ef43b38a850f7e 0x2c00a80090c3a 0x54033800e802b)) (q (w 0x2430e87bf0e16 0x614451400b8016 0x2e00584871116 0x12bc6ab81bd04c5) (w 0x14460784f3195e 0x3ec633849d1756 0xdcc062800c801f 0x121c5dd8caf02ae))) (q (q (w 0x319c60d803f000e 0x1e0078c0f01f6 0x51416e8837102d 0xdcc018860f021a) (w 0x1440048bbb195e 0x18740078007105e 0x3ec6338c0f0012 0x2012003c0690016)) (q (w 0x1efc33f802f07c2 0x2430e87b5131e 0x9ec3ff400b800e 0x24003800b113e) (w 0x1c01a8808800f 0x2e0178816800f 0x2014068892d1201 0x2c01780010c1e)))) (q (q (q (w 0x2430e87bf0cfe 0x22b410588a68017 0x36669837709a2 0x110c31682d90d95) (w 0x26c15982f501c2 0x1ed4627828b061e 0x430e87bf0dea 0x34564400f8012)) (q (w 0x9b40e183cd0a32 0x1fc117813d15c2 0x256c50d84f712be 0x1bdc004861d0f66) (w 0x2c458800701f6 0x45c30688a4801b 0x200bc89d002b 0x22c40688015802a))) (q (q (w 0x2eac44e40258016 0x2292012c00b004a 0x82c2cf860d0ee6 0x19d4368878d079e) (w 0xddc1c888a70182 0x251427b8c4f05c6 0x1ecc4ad8a1b0f6a 0x1efc33f837f024a)) (q (w 0xf9445880010c3a 0x3c44080fb045e 0x1c00588a90012 0x220407d8110804f) (w 0x2c45487ff001e 0x70c66980fc8057 0x5c019c00100fe 0x2c406880250056)))))) (q (q (q (q (q (w 0x220445880070002 0x2c45487ff001e 0x22c4307841a800f 0x2272012c0070016) (w 0x94028889f002a 0x2c4588007018a 0x37416180fc802b 0x3c4408001004e)) (q (w 0x31400588a90ffe 0x5c003802500a2 0x227c06288b10002 0x2c003802500a2) (w 0x4240068014802f 0x22040038025002e 0x2c45487ff001e 0x1fc66981c2800f))) (q (q (w 0x222c0f98808801b 0x1200ac0011216 0x3c453b80d106fe 0xccc50e830f100a) (w 0x19fc37a8c4f0342 0x286c3da898f0f7e 0x24000861d0f66 0x5e13d8886800b)) (q (w 0x121c30980050ffa 0xc3c40540058012 0x1bd400083330cba 0x286c3da89450f7e) (w 0xb416440258f66 0x14012888d0022 0x430e87bf0dea 0x248400740058012)))) (q (q (q (w 0x14406888f004f 0x18743df86f5002a 0x65c2a940058012 0x158424e80df1566) (w 0xae1c887bf0dea 0xb627089d900a9 0xb440580111009 0x1efc37a87b312b6)) (q (w 0x4004861d024e 0x2f34268843e8023 0x20241c48179061e 0x35409380111212) (w 0xe8c0038c4f0056 0x1ed44a287bf0dea 0x430e87b312b6 0x3466981c30032))) (q (q (w 0x222a008c009080a 0x6400887fd002e 0x10140068cd30386 0x2032002c009000a) (w 0x1bd4164400d804e 0x4004861d0f7e 0x460038005003e 0x1bd40b489d912ad)) (q (w 0x7c004861d0f7e 0x60c0028011000e 0x160028007063a 0x1ef43b382cf1229) (w 0x237c01980648023 0x3ec00382ab0166 0x242c01b880c802f 0x51c00880c306ce))))) (q (q (q (q (w 0x3ec00382230746 0x18743d98005002e 0x17440c740118012 0xe8c003815f0176) (w 0x1407680050022 0x343068024800b 0x1bd416480090c3a 0x24000861d0f7e)) (q (w 0x714368829e801b 0x1c40858125038e 0x29ac0248b0d00de 0x256c33f8c4f0052) (w 0x1e9c3de8a850f66 0x1efc37a87990f76 0x4600480010c3a 0x183c00280f30011))) (q (q (w 0x60c44c8015002f 0x1efc37a8007063a 0x3600680090c3a 0x184c407804b1015) (w 0x313c06f8957061e 0x1efc37a8007063a 0x5600480010c3a 0x183c00cc00f102d)) (q (w 0x256c24d84d116f2 0x96004861d0f66 0xbac405817905e9 0x1744187819f0c26) (w 0x37c00a89571566 0x1bd40028c4f004a 0x18743dd87a70f7e 0x5a200ac0090002)))) (q (q (q (w 0x37c1c48957003e 0x1efc37a8007004a 0x5600a80090c3a 0x96306804b11d5) (w 0x92013c7a90011 0x430e87bf189e 0x19c003831d11de 0x9600a8009000a)) (q (w 0x1c6c46380a302dd 0x18f40d587d31b3a 0x9c18384dd09aa 0x23dc01284370022) (w 0x1d9c5428487189e 0x14dc3dd87a70f7a 0x1bd43cc8149001a 0x3c000861d0f7e))) (q (q (w 0x1400a806711de 0x7c46940118012 0x244432881cc804b 0xc7400f8153004a) (w 0x1ed44a28005000e 0x4400480010c3a 0x944998018804b 0xc7400a8011026e)) (q (w 0x16ec0d54025800e 0x246c32186450c56 0x25d2013c001189e 0x9c27684e70716) (w 0x38402386710e3e 0x2024187809b12ae 0x313c00c801f02a6 0x256c3df86f5000a))))))))) (q (q (q (q (q (q (w 0x1e9c3de8a850f66 0x3429b861d0f76 0x4dc07884870516 0x1c18e80150022) (w 0x56401280090002 0x18743d9895b0022 0x222a006c009090e 0xc740c18899002e)) (q (w 0x442006c00d000e 0x32bc02883730062 0x303c0598c671776 0x20ac053401181f6) (w 0x1d9c66487e504ba 0x188c40287bd09c2 0x440a4806701d6 0x14003800909ee))) (q (q (w 0x45c4694015801a 0x2454008813701a2 0x54006800511b2 0x460008007063a) (w 0xebc32285d5039d 0xddc268819705e2 0x350c37589390536 0x22c0e180131592)) (q (w 0x44c35988e500c2 0x440af801f15ae 0x1ef4363895b150a 0x430e87bf0f66) (w 0x3ec00380050012 0x5440074005801a 0x38c00e8009000a 0x3c1394007800a)))) (q (q (q (w 0x24003800502a2 0x1c0028020801b 0x2a4c0f64007801a 0x72006c25d003a) (w 0x1447f8c4f07aa 0x3409d400f8012 0x1ef43b3800f1142 0x1c15580090c3a)) (q (w 0x240c0e888e7120e 0x174c0d6400d800a 0x1b3455e863f0d6e 0x35141bf87730bf6) (w 0x19fc36380070556 0x256c3da89450f7e 0x5e4004861d0f66 0x56c03d400f8002))) (q (q (w 0x23c099801a8023 0x1f9c419803904ce 0xc4400780c50022 0x313c15884e1087e) (w 0x25143df88ff000e 0x1d9c3d9895b0f6a 0x18743dd87a70f7a 0x43f788a102f2)) (q (w 0x61c00e80050012 0x74448380090c26 0x14473800d000a 0x3e017801c801b) (w 0x1400680ab11ce 0x1d9c45a812c801b 0x140e8861d0f7a 0x64409640118012))))) (q (q (q (q (w 0x1d9c48381d1097a 0x34238861d0f7a 0x4b2009c009000a 0x11c40098123005e) (w 0x140048907001a 0x1fd4536891e801b 0x70a009c001162a 0x68c0278cab00fe)) (q (w 0x17fc14688b2802b 0x5e40978d87078e 0x55c4258091049a 0xc62783cb05ba) (w 0x25143df867f0d8e 0x1d9c3d989470f6a 0x183c000861d0f7a 0x1dca00bc009001a))) (q (q (w 0x4bc170813316b2 0x142469384b70856 0x743fa84db0a0a 0x239400a814502b6) (w 0x1c62788b10122 0x1efc33f86c70006 0x1ecc4a387b5128a 0x430e87bd0ece)) (q (w 0x5c004800d0c1e 0x540ad82968033 0x183c00388b111ca 0x642e880170012) (w 0x3200bc00503a2 0x6600281d109b2 0x313c0a5806b0b31 0x1efc36380070556)))) (q (q (q (w 0x1ef43b387b3128e 0x2400680010c3a 0x1ecc1be801d0037 0x5c00c8151000e) (w 0x3400281d10c3a 0x184c00940178012 0x2405d80228027 0xd9200cc017000e)) (q (w 0x91459a8043018e 0x99454e892d0f36 0x19fc363800305ba 0x1e9c3da89450f7e) (w 0x24006861d0f76 0x5200ec00102f2 0x239400e88b102be 0x5c30780070122))) (q (q (w 0xbc410c40158032 0x19fc0878053018a 0x18743d9895b0f7e 0x57c0d180070012) (w 0x247a00cc017000e 0x37c4aa86131b0e 0x8dc26882d30032 0x22c408e815f05f2)) (q (w 0x19fc0038939001e 0x18743d989470f7e 0x2400b860f0002 0x1cc0094019801a) (w 0x22c40af804f0346 0x1efc3638007001e 0x5400b860f0c3a 0x3e00c85d10012)))))) (q (q (q (w 0x5041be801b1009 0x23bc30e87b30556 0x4dc26c88f7000e 0x24001800f0016) (w 0x7a405c4013801a 0xb7c31980950d76 0x64425f84b70296 0x1b1c1558c4f0cde)) (q (w 0x1ef43b3895b0f7e 0xbcc47787bb0f4e 0x1ecc09b84d90026 0x3400180010c3a) (w 0x1c004800f0016 0x3c47b812d0a4a 0x14004800d0006 0x29c4120833a802b))) (q (q (w 0x1b1c15e81970376 0x136417981930f7e 0x430e87b3026e 0x44143815b000e) (w 0x2b4009801511d6 0x9bc006800311ee 0x24002800f0016 0xbc421f8804800b)) (q (w 0x544758179000a 0x313c09b84d90026 0x1ecc4ad87b5128a 0x3400180010c3a) (w 0xa44004800f0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2549785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3968 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨Z183,Z4050,Z183,Z183⟩,Z1226,(R (R Z2143 u44 44) u58 58),Z3341⟩,⟨⟨(R Z564 u79 79),Z4128,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u63 Z1562 63),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z903,Z1775,Z2697,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),Z2011,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3456⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z4148,(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,(R Z1627 u28 28),(R u57 Z2490 57),Z3652⟩,⟨Z945,Z1817,(R Z2778 u62 62),Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4014 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),Z2034,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u14 Z2347 14),Z3510⟩,⟨Z748,Z1656,(R (R Z2616 u52 52) u59 59),Z3703⟩,⟨Z988,(R Z1868 u108 108),(R u63 Z2824 63),Z3866⟩⟩,⟨⟨⟨Z141,(R Z4032 u62 62),Z141,Z141⟩,Z1197,Z2060,Z3317⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,(R u14 Z1517 14),(R u63 Z2392 63),Z3564⟩,⟨Z823,Z1730,Z2679,Z3759⟩,⟨Z1038,(R u101 Z1901 101),Z2888,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u76 Z187 76),Z4055,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1232,Z2183,Z3399⟩,⟨⟨(R u76 Z602 76),Z4133,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u63 Z1569 63),(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨Z921,Z1788,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨Z61,Z3995,Z61,Z61⟩,(R u21 Z1131 21),Z2019,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z384,Z4073,Z384,Z384⟩,(R (R Z1335 u89 89) u92 92),Z2299,Z3467⟩,⟨⟨(R u14 Z680 14),(R Z4152 u62 62),(R u14 Z680 14),(R u14 Z680 14)⟩,(R (R Z1631 u28 28) u64 64),Z2551,Z3658⟩,⟨Z957,(R Z1840 u44 44),Z2794,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1171 85),Z2045,Z3301⟩,⟨⟨(R u14 Z466 14),Z4095,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u21 Z1462 21),Z2367,Z3517⟩,⟨(R u14 Z780 14),(R u37 (R u1 Z1672 1) 37),Z2630,Z3712⟩,⟨Z1001,(R u37 Z1879 37),Z2851,Z3881⟩⟩,⟨⟨⟨Z154,Z4037,Z154,Z154⟩,Z1202,(R u57 Z2076 57),Z3322⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,Z1539,(R u63 Z2399 63),Z3570⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,Z2683,Z3763⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),Z2901,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u14 Z262 14),Z4059,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4137,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u63 Z1573 63),Z2471,Z3635⟩,⟨Z925,Z1799,(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2023,Z3200⟩,⟨⟨Z405,(R Z4077 u62 62),Z405,Z405⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3496⟩,⟨⟨(R u14 Z687 14),Z4157,(R u14 Z687 14),(R u14 Z687 14)⟩,Z1640,(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨Z969,(R (R Z1844 u44 44) u52 52),Z2804,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,Z2051,Z3305⟩,⟨⟨(R u14 Z478 14),(R Z4099 u62 62),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3525⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3718⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1889 101),Z2859,Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4041,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1215,Z2117,Z3327⟩,⟨⟨(R Z534 u12 12),Z4119,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1553,Z2413,Z3577⟩,⟨Z883,Z1760,Z2688,Z3773⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),Z2909,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z3052⟩,⟨⟨Z308,(R Z4063 u62 62),Z308,Z308⟩,Z1296,(R (R Z2218 u105 105) u108 108),Z3430⟩,⟨⟨(R u14 Z621 14),Z4143,(R u14 Z621 14),(R u14 Z621 14)⟩,(R (R Z1603 u79 79) u127 127),(R Z2483 u108 108),Z3644⟩,⟨Z941,Z1809,Z2769,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2029,(R u63 Z3226 63)⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1367 u59 59),(R u14 Z2336 14),Z3505⟩,⟨⟨(R u14 Z697 14),(R Z4163 u62 62),(R u14 Z697 14),(R u14 Z697 14)⟩,Z1652,Z2606,Z3680⟩,⟨Z979,Z1863,Z2813,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,Z2056,Z3309⟩,⟨⟨(R u76 Z499 76),Z4105,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u14 Z1506 14),(R u63 Z2388 63),Z3545⟩,⟨Z797,Z1726,Z2674,Z3724⟩,⟨Z1028,(R u101 Z1894 101),(R (R Z2881 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨Z177,Z4045,Z177,Z177⟩,Z1221,(R (R Z2138 u44 44) u58 58),Z3333⟩,⟨⟨(R u76 Z547 76),Z4124,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1558,Z2437,Z3591⟩,⟨Z898,Z1770,Z2692,Z3778⟩,⟨(R u85 Z1065 85),(R u101 Z1936 101),(R u57 Z2924 57),(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3969 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z184 76),Z4052,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1227,Z2161,Z3351⟩,⟨⟨(R u76 Z592 76),Z4129,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u63 Z1563 63),(R Z2457 u44 44),Z3614⟩,⟨Z904,Z1782,Z2699,Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2016,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z375,Z4070,Z375,Z375⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3458⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z4149,(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,(R (R Z1628 u28 28) u64 64),Z2511,Z3653⟩,⟨Z946,Z1818,Z2790,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),Z2035,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4092,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1393 u89 89) u123 123),Z2356,Z3512⟩,⟨Z749,(R Z1657 u92 92),(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z989,(R Z1869 u108 108),(R u63 Z2826 63),Z3868⟩⟩,⟨⟨⟨Z147,Z4034,Z147,Z147⟩,Z1199,(R u57 Z2067 57),Z3318⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,Z1527,(R u63 Z2394 63),Z3566⟩,⟨(R (R Z827 u78 78) u79 79),Z1732,Z2680,Z3760⟩,⟨(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),Z2894,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,(R u57 Z1239 57),Z2188,Z3405⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4134,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1570,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨Z922,Z1791,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),Z2020,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,Z1341,(R u101 Z2304 101),Z3488⟩,⟨⟨(R u14 Z681 14),Z4154,(R u14 Z681 14),(R u14 Z681 14)⟩,(R (R Z1632 u28 28) u64 64),Z2560,Z3660⟩,⟨Z959,(R Z1841 u52 52),Z2795,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4021,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2046,Z3302⟩,⟨⟨Z469,Z4096,Z469,Z469⟩,Z1470,Z2369,Z3519⟩,⟨(R u14 Z781 14),(R u37 (R u1 Z1677 1) 37),Z2639,Z3713⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1880 37),(R Z2853 u127 127),Z3882⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,Z1203,(R u57 Z2080 57),Z3323⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1541,(R u63 Z2401 63),Z3572⟩,⟨(R u21 (R u1 Z849 1) 21),Z1751,Z2685,Z3764⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),Z2906,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3977 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),Z3425⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4138,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1574,Z2476,Z3639⟩,⟨Z930,Z1800,Z2753,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),Z2025,(R u122 Z3203 122)⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3498⟩,⟨⟨(R u14 Z690 14),(R Z4158 u62 62),(R u14 Z690 14),(R u14 Z690 14)⟩,Z1641,(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨Z970,Z1845,Z2806,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,Z2052,Z3306⟩,⟨⟨Z479,(R Z4100 u62 62),Z479,Z479⟩,Z1500,Z2383,Z3530⟩,⟨(R u14 Z791 14),Z1712,(R (R Z2644 u113 113) u123 123),Z3719⟩,⟨Z1016,(R u101 Z1890 101),Z2863,Z3886⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4042,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1216,Z2122,Z3328⟩,⟨⟨(R u76 Z541 76),Z4120,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1554,(R (R Z2432 u79 79) u127 127),Z3578⟩,⟨Z894,Z1761,Z2689,Z3774⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),Z2910,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z309,Z4066,Z309,Z309⟩,Z1305,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3446⟩,⟨⟨(R u14 Z622 14),Z4144,(R u14 Z622 14),(R u14 Z622 14)⟩,(R (R Z1605 u79 79) u127 127),(R Z2484 u108 108),Z3645⟩,⟨Z942,Z1811,(R Z2774 u62 62),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2030,(R u63 Z3227 63)⟩,⟨⟨Z429,Z4084,Z429,Z429⟩,(R (R Z1388 u89 89) u92 92),Z2340,Z3506⟩,⟨⟨Z725,(R Z4165 u62 62),Z725,Z725⟩,(R Z1653 u92 92),Z2610,Z3689⟩,⟨Z980,(R Z1865 u108 108),(R u63 Z2814 63),Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,Z2057,Z3310⟩,⟨⟨(R u76 Z500 76),Z4106,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1511,Z2389,Z3557⟩,⟨(R u76 Z820 76),Z1727,Z2676,Z3733⟩,⟨Z1034,(R u101 Z1895 101),(R (R Z2884 u52 52) u64 64),Z3901⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4046,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1222,(R (R Z2140 u44 44) u58 58),Z3335⟩,⟨⟨(R u76 Z548 76),Z4125,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1559,Z2439,Z3593⟩,⟨Z899,Z1771,Z2693,Z3780⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R u57 Z2925 57),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u37 Z1961 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u76 Z185 76),Z4053,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1228,(R (R Z2165 u105 105) u108 108),Z3352⟩,⟨⟨(R u76 Z593 76),Z4130,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1565,(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨Z906,Z1785,Z2700,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2017,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,(R Z1313 u58 58),(R u37 Z2284 37),Z3460⟩,⟨⟨(R u14 Z672 14),Z4150,(R u14 Z672 14),(R u14 Z672 14)⟩,(R (R Z1629 u28 28) u64 64),Z2541,Z3654⟩,⟨Z954,Z1822,Z2792,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),Z2042,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1447,Z2358,Z3514⟩,⟨Z777,(R Z1658 u92 92),(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨Z990,(R Z1870 u108 108),Z2829,Z3875⟩⟩,⟨⟨⟨Z148,Z4035,Z148,Z148⟩,Z1200,(R u57 Z2070 57),Z3319⟩,⟨⟨Z528,(R Z4112 u62 62),Z528,Z528⟩,Z1530,Z2395,Z3568⟩,⟨(R u21 (R u1 Z836 1) 21),Z1734,Z2681,Z3761⟩,⟨(R Z1040 u92 92),Z1905,Z2895,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u37 Z1974 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u14 Z258 14),Z4057,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),Z3408⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4135,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u63 Z1571 63),Z2463,Z3620⟩,⟨Z923,Z1796,(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),Z2021,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1355,(R u101 Z2311 101),Z3491⟩,⟨⟨(R u14 Z683 14),Z4155,(R u14 Z683 14),(R u14 Z683 14)⟩,Z1634,(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z962,(R (R Z1842 u44 44) u52 52),Z2796,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,Z2048,Z3303⟩,⟨⟨(R u14 Z476 14),Z4097,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u85 Z1475 85),(R Z2377 u78 78),Z3521⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3715⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1885 37),(R Z2856 u127 127),Z3883⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,Z1206,(R u57 Z2083 57),Z3325⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,(R Z1547 u78 78),(R u63 Z2402 63),Z3574⟩,⟨(R u85 (R u65 Z862 65) 85),Z1753,Z2686,Z3765⟩,⟨(R u21 Z1057 21),(R u37 Z1910 37),Z2907,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3978 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,(R u101 Z1987 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4061,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1256,Z2214,Z3427⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4139 u62 62),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1580,Z2481,Z3641⟩,⟨Z934,Z1801,Z2765,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2027,(R Z3208 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4081,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1365 u28 28) u59 59),Z2330,Z3500⟩,⟨⟨(R u14 Z692 14),(R Z4159 u62 62),(R u14 Z692 14),(R u14 Z692 14)⟩,Z1642,(R Z2590 u113 113),Z3668⟩,⟨Z971,Z1851,(R u63 Z2811 63),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,Z2054,Z3307⟩,⟨⟨(R u76 Z488 76),Z4103,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1501,(R u63 Z2385 63),Z3534⟩,⟨(R u14 Z792 14),Z1723,(R Z2645 u123 123),Z3721⟩,⟨Z1018,(R u101 Z1891 101),Z2869,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4043,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1217,Z2124,Z3330⟩,⟨⟨(R u76 Z542 76),Z4121,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1556,(R (R Z2434 u79 79) u127 127),Z3579⟩,⟨Z896,Z1763,Z2690,Z3775⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),Z2911,(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4067,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1309 u28 28),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3451⟩,⟨⟨(R Z644 u5 5),Z4145,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1606,(R Z2486 u108 108),Z3649⟩,⟨Z943,Z1813,(R Z2775 u62 62),Z3824⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,(R u85 Z1159 85),Z2031,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u14 Z2342 14),Z3508⟩,⟨Z730,(R Z1654 u92 92),Z2613,Z3690⟩,⟨Z983,(R Z1866 u108 108),(R u63 Z2815 63),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z2058,(R Z3311 u127 127)⟩,⟨⟨(R Z510 u78 78),Z4108,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u14 Z1512 14),(R u63 Z2390 63),Z3559⟩,⟨(R u76 Z821 76),Z1728,Z2677,Z3756⟩,⟨(R Z1036 u92 92),(R u101 Z1896 101),(R (R Z2885 u52 52) u64 64),Z3902⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4047,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1223,(R (R Z2141 u44 44) u58 58),Z3337⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R u63 Z1560 63),Z2444,Z3594⟩,⟨Z900,Z1773,Z2694,Z3782⟩,⟨(R u85 Z1068 85),Z1957,(R u57 Z2926 57),(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z186,Z4054,Z186,Z186⟩,Z1231,Z2170,Z3359⟩,⟨⟨(R u76 Z596 76),(R Z4131 u62 62),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u63 Z1566 63),(R Z2459 u64 64),Z3616⟩,⟨Z908,Z1787,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2018,(R u122 Z3089 122)⟩,⟨⟨Z379,Z4072,Z379,Z379⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3463⟩,⟨⟨(R u14 Z678 14),Z4151,(R u14 Z678 14),(R u14 Z678 14)⟩,(R Z1630 u64 64),Z2548,Z3656⟩,⟨Z956,(R (R Z1839 u44 44) u52 52),Z2793,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4019,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1170 85),Z2043,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u14 Z465 14),Z4094,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u21 Z1449 21),Z2366,Z3515⟩,⟨(R u14 Z779 14),(R u37 (R u1 Z1666 1) 37),Z2626,Z3710⟩,⟨Z992,(R u37 Z1873 37),Z2839,Z3880⟩⟩,⟨⟨⟨Z151,Z4036,Z151,Z151⟩,Z1201,(R u57 Z2074 57),Z3321⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1537,(R u63 Z2398 63),Z3569⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,Z2682,Z3762⟩,⟨(R Z1041 u92 92),(R u37 Z1906 37),Z2897,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),Z1983,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u14 Z261 14),Z4058,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),Z3422⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4136,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R u63 Z1572 63),Z2470,Z3632⟩,⟨Z924,Z1797,(R u101 (R u85 Z2736 85) 101),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2022,(R u57 Z3124 57)⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,Z1358,(R u101 Z2317 101),Z3495⟩,⟨⟨(R u14 Z684 14),Z4156,(R u14 Z684 14),(R u14 Z684 14)⟩,Z1635,(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z967,(R (R Z1843 u44 44) u52 52),Z2802,Z3841⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,Z2049,Z3304⟩,⟨⟨(R u14 Z477 14),Z4098,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u85 Z1481 85),(R Z2380 u78 78),Z3524⟩,⟨Z786,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3716⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127),Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4040,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1213,Z2086,Z3326⟩,⟨⟨(R Z533 u12 12),Z4118,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1551 u78 78),Z2409,Z3575⟩,⟨(R u85 (R u65 Z868 65) 85),Z1754,Z2687,Z3769⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z2908,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3979 u62 62) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z305,Z4062,Z305,Z305⟩,Z1288,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3428⟩,⟨⟨(R u14 Z619 14),Z4142,(R u14 Z619 14),(R u14 Z619 14)⟩,Z1584,(R Z2482 u108 108),Z3642⟩,⟨Z936,Z1808,Z2766,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,Z2028,(R u63 Z3225 63)⟩,⟨⟨(R u1 Z420 1),Z4082,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1366 u28 28) u59 59),(R u14 Z2333 14),Z3501⟩,⟨⟨(R u14 Z694 14),Z4162,(R u14 Z694 14),(R u14 Z694 14)⟩,Z1646,Z2594,Z3670⟩,⟨Z972,Z1854,Z2812,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,Z2055,Z3308⟩,⟨⟨(R u76 Z489 76),Z4104,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u14 Z1503 14),Z2386,Z3540⟩,⟨(R u14 Z793 14),Z1724,(R (R Z2646 u113 113) u123 123),Z3722⟩,⟨Z1022,(R u101 Z1892 101),(R (R Z2880 u52 52) u64 64),Z3899⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4044,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1219,Z2135,Z3331⟩,⟨⟨(R u76 Z546 76),(R Z4122 u62 62),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u63 Z1557 63),Z2435,Z3589⟩,⟨Z897,Z1765,Z2691,Z3776⟩,⟨(R u85 Z1064 85),(R u101 Z1935 101),(R u57 Z2923 57),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),Z2009,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4068,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2222 u105 105) u123 123),Z3454⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z4146 u62 62),(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,Z1608,(R Z2487 u108 108),Z3651⟩,⟨Z944,Z1814,(R Z2777 u62 62),Z3825⟩⟩,⟨⟨⟨Z88,(R Z4013 u62 62),Z88,Z88⟩,(R u85 Z1166 85),Z2033,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u14 Z2344 14),Z3509⟩,⟨Z747,(R Z1655 u92 92),(R (R Z2615 u52 52) u59 59),Z3696⟩,⟨Z985,Z1867,(R u63 Z2823 63),Z3864⟩⟩,⟨⟨⟨Z139,Z4031,Z139,Z139⟩,Z1196,Z2059,(R Z3314 u127 127)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R u14 Z1514 14),Z2391,Z3563⟩,⟨(R u76 Z822 76),Z1729,Z2678,Z3758⟩,⟨(R Z1037 u92 92),(R u101 Z1898 101),Z2886,Z3903⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4048 u62 62),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1225,(R Z2142 u58 58),Z3339⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,Z1561,Z2450,Z3608⟩,⟨Z901,Z1774,Z2695,Z3783⟩,⟨(R u85 Z1069 85),Z1958,(R u57 Z2927 57),(R Z3966 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
