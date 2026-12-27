import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2748055 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1384489) (lf 14966972559) (lf 1720444884832075838)) (node (lf 92919001391241) (lf 11879686313) (lf 1008925627905638600) (lf 3260715)) (node (lf 86321931657349) (lf 139100906021021) (lf 69825364418639) (lf 3539287)) (node (lf 51129237069845) (lf 118210990497927) (lf 16980484301) (lf 98966515908636))) (node (node (lf 13221601413) (lf 163831125229612) (lf 14027448465) (lf 3260675)) (node (lf 96216999387271) (lf 1387141674136010772) (lf 68725718605909) (lf 3424567)) (node (lf 47830433718291) (lf 1040447) (lf 193520556802128) (lf 3375461)) (node (lf 1288081174635397134) (lf 119310502109321) (lf 17248936173) (lf 123159530176596))) (node (node (lf 11208302727) (lf 15906218149) (lf 12470404365078758055954) (lf 3457297)) (node (lf 5570207763) (lf 105015642742935) (lf 123709890978005) (lf 3227973)) (node (lf 100615582834823) (lf 46734412161093) (lf 194620404039779) (lf 3211631)) (node (lf 55528894275589) (lf 7315529805) (lf 1666398938913718322) (lf 55528894275589))) (node (node (lf 22541666230281) (lf 16040468655) (lf 1540282755446358038) (lf 3522845)) (node (lf 29138736029701) (lf 1548349) (lf 8265136760400524181660) (lf 3293515)) (node (lf 6789122479188201341064) (lf 125908377182341) (lf 61029808365639) (lf 3391869)) (node (lf 56628540153895) (lf 1695823) (lf 68726792364093) (lf 56628540153895)))) (node (node (node (lf 9798992004) (lf 1333088032240467976) (lf 44535523123217) (lf 14093884496544365527102)) (node (lf 24740957921293) (lf 3959857203) (lf 1794139) (lf 3178801)) (node (lf 117108257235077) (lf 139100905906333) (lf 123710025195735) (lf 3277149)) (node (lf 10478164998020038557708) (lf 963883583378350214) (lf 69826438291535) (lf 98967321215016))) (node (node (lf 1105927) (lf 12483674284) (lf 123709085556881) (lf 3416479)) (node (lf 1187857) (lf 103366442524820) (lf 68725987057749) (lf 3391803)) (node (lf 30238247673863) (lf 8523341871) (lf 141302345490593) (lf 3506533)) (node (lf 123705863905425) (lf 972888033719779464) (lf 140753462198480) (lf 126458870415456))) (node (node (lf 13355901063) (lf 4228259887) (lf 1531274456545771540) (lf 3408153)) (node (lf 10403111059) (lf 101717107974297) (lf 121510733455517) (lf 3227975)) (node (lf 963870385950048390) (lf 55530236715013) (lf 1603340847750594628) (lf 3342703)) (node (lf 99517145063557) (lf 7315628109) (lf 1892567) (lf 99517145063557))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715618958) (lf 14967038103) (lf 3522847)) (node (lf 46731190509573) (lf 68723570860085) (lf 53332690034775) (lf 3277139)) (node (lf 7969822190145161576584) (lf 1630279) (lf 1612349146651181094) (lf 3506557)) (node (lf 10846928735012546469894) (lf 5436465167) (lf 14020088513050138345532) (lf 10846928735012546469894)))) (node (node (node (lf 4630585349) (lf 6789194545579406164104) (lf 53331750363153) (lf 17249067233)) (node (lf 86321394720901) (lf 11289668611578937106450) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 117110136348821) (lf 4228341815) (lf 140202833862863) (lf 3375457)) (node (lf 103914654638221) (lf 40136939708425) (lf 1648386740299874350) (lf 123157382692916))) (node (node (lf 4764803079) (lf 4094009381) (lf 14027399313) (lf 3547567)) (node (lf 7674566190327676371080) (lf 1499191) (lf 68725987057693) (lf 3375425)) (node (lf 5838659603) (lf 4228358193) (lf 141302345375905) (lf 3424615)) (node (lf 1351717) (lf 745551) (lf 140753461969072) (lf 138553901154406))) (node (node (lf 13745036271623) (lf 7449468967) (lf 121510330671253) (lf 3522841)) (node (lf 29138736029715) (lf 101717040758936) (lf 123709890928797) (lf 3424585)) (node (lf 1261021641035644936) (lf 11953940561512800755716) (lf 1603340847750348836) (lf 3506547)) (node (lf 125906229436549) (lf 15906513101) (lf 8389615707) (lf 125906229436549))) (node (node (lf 92919001325703) (lf 3288719377) (lf 119311441764505) (lf 3375401)) (node (lf 83418980732527781374738436) (lf 4094009373) (lf 69825498701911) (lf 3473749)) (node (lf 3959660571) (lf 47833655336967) (lf 68726792429645) (lf 3408255)) (node (lf 127005338443943) (lf 7449862223) (lf 139104127525053) (lf 127005338443943)))) (node (node (node (lf 78582687194285503361908741) (lf 828759099802173576) (lf 123709085573321) (lf 3187075)) (node (lf 1140973575) (lf 1387141674136125476) (lf 1810525) (lf 3506485)) (node (lf 7822230220957683957892) (lf 516151) (lf 1585320401457348688) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1477220814650114056) (lf 17114718415) (lf 1490998))) (node (node (lf 4764917767) (lf 11879686309) (lf 5704933395) (lf 3244301)) (node (lf 7674638256168252833928) (lf 1396149973036711958) (lf 68725718491165) (lf 3506497)) (node (lf 5838921751) (lf 175926021685296) (lf 9445746397716005126304) (lf 3178861)) (node (lf 29139809902597) (lf 1794255) (lf 1007667) (lf 29139809902597))) (node (node (lf 13745036271621) (lf 91277957943850287122137102) (lf 120960574849172) (lf 3326235)) (node (lf 46732801122323) (lf 4228341811) (lf 139103053717709) (lf 3162443)) (node (lf 88520954929289) (lf 125908377215173) (lf 15369535652) (lf 3187075)) (node (lf 1368103) (lf 15906611405) (lf 8255135803) (lf 1368103))) (node (node (lf 110510650499205) (lf 3288670225) (lf 123709622493385) (lf 3506473)) (node (lf 117108257235091) (lf 68723570810909) (lf 8523620447) (lf 3408215)) (node (lf 120409073885339) (lf 118211393167559) (lf 1639378441399271468) (lf 85771570872336)) (node (lf 819750800968704134) (lf 14966972615) (lf 139104060407996) (lf 819750800968704134))))) (node (node (node (node (lf 1106053) (lf 26940786663461) (lf 16040714383) (lf 1720444884831944766)) (node (lf 110511187435657) (lf 11879686289) (lf 1008925627905638552) (lf 3309867)) (node (lf 99516339658901) (lf 103915996946589) (lf 6376054863) (lf 3359067)) (node (lf 51131384569883) (lf 127007083520135) (lf 16980484269) (lf 116558702215196))) (node (node (lf 11074183301) (lf 1433773) (lf 123709085556937) (lf 3293443)) (node (lf 113809185431687) (lf 103916265447589) (lf 51133398294557) (lf 3473719)) (node (lf 1677910023) (lf 69823216705591) (lf 141302345490653) (lf 3391845)) (node (lf 88521223381137) (lf 972891882211819716) (lf 17248919761) (lf 1736788))) (node (node (lf 13355786375) (lf 15906218125) (lf 1744981) (lf 3178773)) (node (lf 1812127763) (lf 12282290327) (lf 139103322218715) (lf 3260741)) (node (lf 118207768879239) (lf 55530505183301) (lf 1876069) (lf 3244399)) (node (lf 10773132750418941878276) (lf 5436448781) (lf 2089191) (lf 10773132750418941878276))) (node (node (lf 40133852274697) (lf 16040452263) (lf 1540278906820018198) (lf 3359007)) (node (lf 46730922074117) (lf 4094124085) (lf 9298167940976811278492) (lf 3342667)) (node (lf 7969714099905612644488) (lf 954875284611965060) (lf 61029808365607) (lf 3416479)) (node (lf 56627600613383) (lf 5436465223) (lf 1711436586065690716) (lf 56627600613383)))) (node (node (node (lf 1089541) (lf 1333091880732508168) (lf 53331750412305) (lf 1153061708313116862)) (node (lf 42333143965709) (lf 3557187603) (lf 6376104027) (lf 3211569)) (node (lf 117110136316053) (lf 851282596235411612) (lf 140202833862875) (lf 3293533)) (node (lf 88521223397525) (lf 1035941177416278150) (lf 69826438291503) (lf 1376296))) (node (node (lf 1006706695) (lf 3288703013) (lf 14027432081) (lf 3449251)) (node (lf 44533509398537) (lf 101167217803412) (lf 53332555767837) (lf 3277117)) (node (lf 47830433718279) (lf 139650796044470) (lf 123709890961569) (lf 3539301)) (node (lf 88521156264080) (lf 972891882211819656) (lf 140753462198448) (lf 1835104))) (node (node (lf 13356032135) (lf 3288719375) (lf 1531270608053633044) (lf 3424537)) (node (lf 84672462880915) (lf 101717107875993) (lf 139103053766813) (lf 3342663)) (node (lf 1253401) (lf 55531042086981) (lf 1603340847750594596) (lf 3482023)) (node (lf 125906229469349) (lf 7315496973) (lf 1892535) (lf 125906229469349))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 999917878962077846) (lf 3309861)) (node (lf 46732801187861) (lf 4094074925) (lf 69825498701915) (lf 3375445)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 1612345298024710182) (lf 3539325)) (node (lf 10847144907794660253702) (lf 6375989319) (lf 1711436585126035516) (lf 10847144907794660253702)))) (node (node (node (lf 2483200005) (lf 828759099802173604) (lf 12396644407632502292552) (lf 17249050849)) (node (lf 95118293082253) (lf 1482805) (lf 14967087323) (lf 3391797)) (node (lf 117110136283269) (lf 516155) (lf 1144037465621479630) (lf 3408225)) (node (lf 121508719763613) (lf 44535120453641) (lf 17114718439) (lf 126455917625396))) (node (node (lf 1543626759) (lf 7315234853) (lf 15101206673) (lf 3383707)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 68725718556749) (lf 3408193)) (node (lf 47832446984211) (lf 175926021685296) (lf 9445746397716005191888) (lf 3457383)) (node (lf 29140078370853) (lf 181425459019852) (lf 140753327751344) (lf 139653412798566))) (node (node (lf 22541666164743) (lf 4228243471) (lf 120960776315076) (lf 3244315)) (node (lf 46730922074131) (lf 4228358203) (lf 139103322218701) (lf 3457353)) (node (lf 153933305790472) (lf 117111747322053) (lf 130307497435301) (lf 3539315)) (node (lf 810742502202318980) (lf 14832738501) (lf 8389615675) (lf 810742502202318980))) (node (node (lf 110511187370119) (lf 3288703017) (lf 123709622509769) (lf 3408169)) (node (lf 83418980840616371454885892) (lf 8389107757) (lf 6510338135) (lf 3490133)) (node (lf 6107144219) (lf 56630687948871) (lf 68726792429613) (lf 3441023)) (node (lf 100616656707719) (lf 7449731087) (lf 140754468831452) (lf 100616656707719)))) (node (node (node (lf 10000343173) (lf 828759099802157192) (lf 14027448521) (lf 3195139)) (node (lf 3154255887) (lf 1387141674136125460) (lf 53332555817045) (lf 3522869)) (node (lf 1237015) (lf 8523341879) (lf 193520556818524) (lf 3539297)) (node (lf 1288081172219478030) (lf 1477224663142154248) (lf 17114718383) (lf 116561655005256))) (node (node (lf 4765048839) (lf 12685025453) (lf 6107619411) (lf 3211535)) (node (lf 1204243) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 47832446984199) (lf 21475344432) (lf 9445746397715736690848) (lf 3244397)) (node (lf 55528894308389) (lf 14631420108) (lf 811091) (lf 55528894308389))) (node (node (lf 22541666164741) (lf 11879702695) (lf 990910679573102740) (lf 3375389)) (node (lf 15944596496389) (lf 94905178124558541550665754) (lf 121510330736797) (lf 3195211)) (node (lf 101715631349911) (lf 117111478853765) (lf 129757741613220) (lf 3219847)) (node (lf 30239724216359) (lf 14832738445) (lf 13946306041455445753914) (lf 30239724216359))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 123709622493337) (lf 3522857)) (node (lf 99516339626131) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3424599)) (node (lf 102265051635858) (lf 127007486189767) (lf 16980484325) (lf 1179664)) (node (lf 1035927981531660455) (lf 16040714439) (lf 1153060608667254972) (lf 1035927981531660455))))) (node (node (node (node (lf 1204357) (lf 22542605918217) (lf 1712209) (lf 14093884496544365527102)) (node (lf 110512261177481) (lf 11879653521) (lf 977398781112287384) (lf 3326251)) (node (lf 117108525703317) (lf 139100905971885) (lf 8523604055) (lf 3391835)) (node (lf 51131384569877) (lf 127008023109831) (lf 1135037413527748780) (lf 126454307012636))) (node (node (lf 13221666949) (lf 1532077) (lf 14027432137) (lf 3326211)) (node (lf 113811198713999) (lf 103915996881045) (lf 68725718605853) (lf 3506487)) (node (lf 3691192343) (lf 69823216672815) (lf 123710025212065) (lf 3424613)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 17248919729) (lf 1753174))) (node (node (lf 13355835527) (lf 1433647) (lf 51132995510293) (lf 3277077)) (node (lf 10134659219) (lf 855785096552431766) (lf 123709890977949) (lf 3293509)) (node (lf 819738705199775878) (lf 55531042054213) (lf 59930162520101) (lf 3285391)) (node (lf 10773348923201055662084) (lf 6241755205) (lf 2089175) (lf 10773348923201055662084))) (node (node (lf 40134926016521) (lf 16040583343) (lf 1540282755446259734) (lf 3440927)) (node (lf 46732801155093) (lf 4094124061) (lf 9298154428528259072156) (lf 3178833)) (node (lf 7969822190145161576596) (lf 1026932878649892996) (lf 61029808136231) (lf 3441021)) (node (lf 56628540203047) (lf 6376005711) (lf 1711436586065690684) (lf 56628540203047)))) (node (node (node (lf 1409359877) (lf 1333091880732491784) (lf 53331750395977) (lf 17249067261)) (node (lf 9887797121270329483268) (lf 3959873587) (lf 6241869851) (lf 3326257)) (node (lf 99516339626117) (lf 1135011022429847708) (lf 123710025162959) (lf 3342685)) (node (lf 103914654638235) (lf 1035945575865442438) (lf 69826438094895) (lf 109963242962996))) (node (node (lf 1543577607) (lf 4094042157) (lf 15101206729) (lf 3457285)) (node (lf 10035389073414974177288) (lf 103366241058964) (lf 68725987057741) (lf 3309885)) (node (lf 47832447000599) (lf 139650796044462) (lf 141302345474209) (lf 3359079)) (node (lf 123156108116120) (lf 972891882211803272) (lf 130857723101360) (lf 1867876))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 12544200348022960848916) (lf 3473689)) (node (lf 1220629) (lf 101716973658265) (lf 123709890928845) (lf 3375433)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 1603336999258325028) (lf 3359091)) (node (lf 125905424130181) (lf 14027432133) (lf 1761463) (lf 125905424130181))) (node (node (lf 84122371432583) (lf 3288719401) (lf 123709622509781) (lf 3211559)) (node (lf 46732801122309) (lf 4094074909) (lf 6510338139) (lf 3391829)) (node (lf 1269787) (lf 56630151028807) (lf 130857387475110) (lf 3359103)) (node (lf 100617059377319) (lf 7449731143) (lf 141304224653501) (lf 100617059377319)))) (node (node (node (lf 4630683653) (lf 792726454291169416) (lf 12396576851988690042896) (lf 141304291885280)) (node (lf 112710479126669) (lf 29140480991253) (lf 14832853147) (lf 3424565)) (node (lf 6641530511650192507012) (lf 8523341883) (lf 1843297) (lf 3440993)) (node (lf 8117414157133615939732) (lf 44535120437257) (lf 16040911055) (lf 1474612))) (node (node (lf 4764852231) (lf 7315365933) (lf 5839167571) (lf 3178761)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 51132995575837) (lf 3440961)) (node (lf 3691175943) (lf 175926021685296) (lf 8302034753247350751392) (lf 3506535)) (node (lf 24741763391493) (lf 1695949) (lf 1007715) (lf 2064508))) (node (node (lf 40133852209159) (lf 7449600047) (lf 120960776315028) (lf 3277083)) (node (lf 29139004465171) (lf 4094124083) (lf 123709890863261) (lf 3490121)) (node (lf 153933305774088) (lf 125907840344261) (lf 15839568068) (lf 3252619)) (node (lf 1026915284316102788) (lf 15906480325) (lf 8523833435) (lf 1026915284316102788))) (node (node (lf 110512261111943) (lf 26941055115281) (lf 123709622509721) (lf 3424553)) (node (lf 86321931657363) (lf 8389107741) (lf 69825498701903) (lf 3539285)) (node (lf 10404369013426366930962) (lf 56630687883271) (lf 68726792233005) (lf 3506559)) (node (lf 127005875314855) (lf 14027448519) (lf 140754468831420) (lf 127005875314855)))) (node (node (node (lf 11074084997) (lf 385069) (lf 15101206735) (lf 3227907)) (node (lf 5301739535) (lf 1387137825643986964) (lf 68725987057755) (lf 3359031)) (node (lf 1677910035) (lf 516143) (lf 1585320401457348688) (lf 3228003)) (node (lf 1288081174635429910) (lf 1477224663142137864) (lf 16040714415) (lf 123158724870216))) (node (node (lf 9597689991) (lf 15906250925) (lf 5839151123) (lf 3293455)) (node (lf 1543675923) (lf 1396149973036613654) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 100615582834835) (lf 21475328048) (lf 9445746396616225063072) (lf 3309933)) (node (lf 55528088969221) (lf 5436448837) (lf 811059) (lf 55528088969221))) (node (node (lf 40133852209157) (lf 12819243183) (lf 1761367) (lf 3440925)) (node (lf 29139004497941) (lf 12819341499) (lf 139103053717661) (lf 3244363)) (node (lf 101715631349909) (lf 125907571875973) (lf 129757741613220) (lf 3277179)) (node (lf 56628003282983) (lf 15906480269) (lf 2072701) (lf 56628003282983))) (node (node (lf 110511187370117) (lf 11879702697) (lf 119311307448473) (lf 3162411)) (node (lf 117108525670547) (lf 103916399665309) (lf 6376087639) (lf 3473751)) (node (lf 119859250954395) (lf 113812943986823) (lf 15906676941) (lf 98966247473176)) (node (lf 1035927981128999046) (lf 13893165199) (lf 2089087) (lf 1035927981128999046))))) (node (node (node (node (lf 1204359) (lf 1333091880732508196) (lf 53331750412361) (lf 1720444884026638398)) (node (lf 110512261243017) (lf 3691421747) (lf 1008925627905540248) (lf 3457327)) (node (lf 99516071190661) (lf 139100905971869) (lf 8523604047) (lf 3178845)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 1957999) (lf 1277980))) (node (node (lf 13221798021) (lf 1532079) (lf 15101206733) (lf 3350935)) (node (lf 113261375774854) (lf 103366442524836) (lf 53332555767885) (lf 3522871)) (node (lf 5838675991) (lf 8523341879) (lf 123710025113761) (lf 3457381)) (node (lf 123705863938193) (lf 936859236700815496) (lf 17248690353) (lf 139652339056726))) (node (node (lf 11208417415) (lf 3288719399) (lf 1531274456545771588) (lf 3375385)) (node (lf 10403094675) (lf 101717107974313) (lf 139103053766869) (lf 3342661)) (node (lf 963853893275631750) (lf 46734143692805) (lf 59930162274341) (lf 3309935)) (node (lf 99517413531813) (lf 7315497029) (lf 2089143) (lf 99517413531813))) (node (node (lf 40134926082057) (lf 16040452239) (lf 12617996332616565440534) (lf 3490079)) (node (lf 29139004465157) (lf 8389107771) (lf 1826911) (lf 3342673)) (node (lf 7969822186296669536392) (lf 1026937276964839556) (lf 1612349146651181126) (lf 3473789)) (node (lf 56628540137479) (lf 7449747535) (lf 1711436586065559612) (lf 56628540137479)))) (node (node (node (lf 2483101701) (lf 97318121808009) (lf 53331750395921) (lf 141304359002337)) (node (lf 9887797121271134789636) (lf 3691405331) (lf 6376087635) (lf 3227955)) (node (lf 117108525670533) (lf 1564735) (lf 140202833862871) (lf 3318163)) (node (lf 103914654638229) (lf 1646665) (lf 1648378493358686254) (lf 116560312827956))) (node (node (lf 2617319431) (lf 7315267629) (lf 123709085524113) (lf 3514795)) (node (lf 79724190736521) (lf 846777897163456660) (lf 53332555702301) (lf 3350935)) (node (lf 3691175955) (lf 139650796011694) (lf 141302345441441) (lf 3408231)) (node (lf 123156108116112) (lf 647245) (lf 1153052362329948336) (lf 1884262))) (node (node (lf 1122313) (lf 4228243495) (lf 1531274456545656852) (lf 3490073)) (node (lf 15944596496403) (lf 101717040857256) (lf 139103322218709) (lf 3408201)) (node (lf 153933305790484) (lf 11953868503918762827780) (lf 13134568224772871192612) (lf 3391859)) (node (lf 125906229502117) (lf 14832771277) (lf 8523849851) (lf 125906229502117))) (node (node (lf 110510650499207) (lf 26941189333009) (lf 119311441764553) (lf 3309863)) (node (lf 83417800140907063963435012) (lf 8389107765) (lf 53332690001999) (lf 3424597)) (node (lf 1946378259) (lf 56630687899719) (lf 1941613) (lf 3383707)) (node (lf 96218610196615) (lf 5302181903) (lf 141304224522429) (lf 96218610196615)))) (node (node (node (lf 4630814725) (lf 828755251310133384) (lf 12396644407632502292496) (lf 3162371)) (node (lf 918828892453707908) (lf 33538661720085) (lf 122060556427418) (lf 3473717)) (node (lf 7822122132367603810436) (lf 4228309039) (lf 53332690051153) (lf 3490145)) (node (lf 8117414155484147122316) (lf 1477224663142154308) (lf 16040911023) (lf 126456051843126))) (node (node (lf 2617434119) (lf 7315234829) (lf 6107603027) (lf 3178765)) (node (lf 7674638256168252850312) (lf 1396149973036711974) (lf 68725718556701) (lf 3473729)) (node (lf 5838659591) (lf 21475344444) (lf 9445746397716005191840) (lf 3539303)) (node (lf 55528357437477) (lf 1794253) (lf 1007699) (lf 2080894))) (node (node (lf 40134925950983) (lf 7449468943) (lf 118761551593620) (lf 3293467)) (node (lf 46731190509587) (lf 4094124059) (lf 139103322218653) (lf 3539273)) (node (lf 88520954929301) (lf 112713432342661) (lf 15839568036) (lf 3449251)) (node (lf 1026919682631049348) (lf 13758931085) (lf 8523833403) (lf 1026919682631049348))) (node (node (lf 84122371432581) (lf 3288702993) (lf 119311441666201) (lf 3457321)) (node (lf 99516071190675) (lf 68723570810925) (lf 6510338127) (lf 3359063)) (node (lf 102814874558611) (lf 12027736546106405347334) (lf 1639370194458083372) (lf 3539327)) (node (lf 127004935774343) (lf 14966989007) (lf 140754468700348) (lf 127004935774343)))) (node (node (node (lf 13221568645) (lf 483375) (lf 123709085573265) (lf 3252619)) (node (lf 9961593105863934074886) (lf 11363464594523139899412) (lf 53332555816989) (lf 3408183)) (node (lf 30238247673875) (lf 8523341871) (lf 193520556818512) (lf 3309923)) (node (lf 1288081174635429902) (lf 114912455614601) (lf 1144045712428351662) (lf 1638472))) (node (node (lf 10134560903) (lf 12684992677) (lf 6107586579) (lf 3326223)) (node (lf 1812111379) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 118207768879251) (lf 1613893) (lf 6913040483) (lf 3342701)) (node (lf 55528894341157) (lf 6241787981) (lf 679987) (lf 55528894341157))) (node (node (lf 40134925950981) (lf 11879702671) (lf 1540282755446358086) (lf 3490077)) (node (lf 46731190542357) (lf 12685107355) (lf 139103053652125) (lf 3260747)) (node (lf 119307817394325) (lf 125908377247941) (lf 1892455) (lf 3375485)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 68727732019293) (lf 30239321546759))) (node (node (lf 110512261111941) (lf 11879702673) (lf 123709622395033) (lf 3244331)) (node (lf 117110136283283) (lf 139100906021045) (lf 8523604059) (lf 3490135)) (node (lf 1286173) (lf 127008023060679) (lf 15906676909) (lf 1245208)) (node (lf 1035927981531652230) (lf 16040845519) (lf 1720444884832075870) (lf 1035927981531652230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a3dcc319066d 0x13bc22f47bb86de 0x13743c347bd86e6 0xb8417685f90f7f) (w 0x1f0e3ab87148f83 0x1f1e28d87c58c96 0x1f2608681c9055d 0xc9c3e5c5cf0c05)) (q (w 0x1f3e21a84608f9b 0x1f462f185b7088d 0x1c8a3e9c5b70c05 0x1bdc23247d58ec6) (w 0x54c3ebc6470c66 0x11923edc4f30fb3 0x39414d47dd89e6 0x1dbc37b47df850e))) (q (q (w 0x1a72366c6cd0fc3 0x1f9632387e38ede 0x1f9e143814f0572 0x13e43e647e981ca) (w 0x1fb63b187608fd7 0x146c2f187ef8e26 0x1fce2b884ad0fe3 0x1fd61eb83d3032d)) (q (w 0x2ca3fbc12d029d 0x28e1dd80970146 0x11542bd802506c9 0x5ea3fcc5f308a6) (w 0x191a0c5c18b018e 0x1ff623087fb8fc2 0xae23ffc06302a6 0x1a94400c6030b72)))) (q (q (q (w 0x1bfc315862f0ee6 0x16fc23048038df6 0x4e414382b8900b 0x202621a8448900f) (w 0x1d7c405c76f0ed9 0x14142f38603101b 0x4e4231480f8b9e 0x200c2304811886a)) (q (w 0x204e21a81390a0a 0x2056286837908d5 0x44c40bc35b08ad 0xbb406e829a9033) (w 0x49c3ee481b8b7e 0x1e7c23e87a28fbb 0x1e7a40fc77f103b 0x1dfc410c7ab08fe))) (q (q (w 0x209608584549047 0x1bdc413c76f0dd5 0x20ae3b186b29053 0x1b6a416c57b0be5) (w 0x1dbc388482f8eb6 0x147c419c76d1063 0x20de414844a906b 0x1d342e0483988be)) (q (w 0xb343c5474d8c66 0x1e7423e87a09077 0x11fc23d879a8f3b 0x1d5c34a479b8f3a) (w 0x1361c0804c8f3b 0x1e86399874b0df9 0x153241ec7e30d21 0x1d8c376483f8b76))))) (q (q (q (q (w 0x1552421c7131083 0x20c437b48458af6 0x1c5e38c87169063 0xce428f88478d72) (w 0x212e41586929093 0x1c4c28e484d8666 0x21463ab86ee909f 0x19760c4844d0cba)) (q (w 0x1e52429c35308a5 0xe04235483b9076 0x215e18d860290ab 0x17da42cc76f0d61) (w 0x10b41d5485b8c1e 0x217e3f186b090bb 0xccc35a879d0541 0x1e04085878290c3))) (q (q (w 0x1e0e1a9845a8f03 0x14f234ec69d056d 0x42c3d14863885a 0x15ec2fd48658f2a) (w 0x197e317865e90cf 0xecc341870f0dc1 0x3fc15448698442 0x21b61c0800890d7)) (q (w 0x1a12437c2e10bed 0x1132342c2210c4e 0x1f4c22f48718fa6 0x21d60f982c490e7) (w 0x17da43bc5bd0a99 0x4143c74879860e 0x11523c0c7810206 0xf341d5478f89ba)))) (q (q (q (w 0x8e4114487b8752 0x21fe3b1869290fb 0x17ea440c2cb0f31 0x221626f88838b02) (w 0x1bcc443c7190d31 0x112c445c29d1113 0x1e92447c287111b 0x1bc2448c79f08ee)) (q (w 0x112c449c7270e96 0xc1c15448958a9a 0x1db244cc111112f 0x227619d889b90b2) (w 0x17ea44fc7190de5 0x142442a48a18ade 0x22963b7872c9147 0x16a2453c5d50c05))) (q (q (w 0x134c29948a98af6 0x22b624c85f69157 0x882457c5bf0895 0x133c42d46838d06) (w 0x22ce26b88789163 0x16a245ac3fb0b3d 0xf4c1dd48b787aa 0x14ec29e83f90926)) (q (w 0x22e63e9846087f3 0x1d9245dc85f066d 0x179c14d879d8f3a 0x22f606e84b105f2) (w 0x179a45fc7570ec9 0x136c3c1479d8f3a 0x230e04181629183 0xcda462c31b056d)))))) (q (q (q (q (q (w 0x22ec15b48c78d62 0x20ac3b048c98636 0x59a465c3371057 0x4040b548cd819a) (w 0x19d43ab86b4919f 0x234e1ac855891a3 0x23561a984250759 0x1d0246bc5bf0535)) (q (w 0xc7c2c783b3105e 0x1dcc37f8872905f 0x1a84352862b0c5e 0x21ce18d84f1056e) (w 0x1dcc46cc7570df5 0x16fc42b845f11b7 0x21ce27888730b72 0x1b4246ec3210675))) (q (q (w 0x237e38a86d18eae 0x238e28f88e18736 0x1dcc350c7570d41 0x239e30182b711cb) (w 0x19fc474c7550c39 0xc1411448eb8002 0x23be3ab867491db 0x1b72476c2ff11d9)) (q (w 0x23a61d9800111d2 0xa623f7c7ef0bcd 0x1d5436e48f1850e 0x23d6278845e91e7) (w 0xcea34ec6330d39 0x16f415b48f78636 0x23ee14382b691f3 0x23f618083090451)))) (q (q (q (w 0x180a47fc1bb0a99 0x13e428f89019066 0x189c31249038642 0x111c2dd85488c4b) (w 0x189e31486ed0e46 0x1a94391c7190dfd 0x241e388851a920b 0x1bdc22f49098952)) (q (w 0x242621a89090c66 0x81a485c0fb0551 0x18cc483490d8376 0x241e22f86338dee) (w 0x112a487c31b11f5 0xc9c47349118b76 0xcda489c5cf09f2 0x245e28d8915908e))) (q (q (w 0x117a48cc2ef0535 0x232c2f3491b886a 0x212e4258336923b 0x1fbc28d491f8536) (w 0x16c411e85a88fdf 0x1792490c5a90b0a 0x241415d49239056 0x1f6e09387da924b)) (q (w 0x194236ac7190da9 0xd1422346518c62 0x21464288764924f 0x1bcc2f385b70891) (w 0x1a64315862f0eca 0x1874000462f8d2a 0x1bbc224461d8c3e 0xa6c3b285bf0c56))))) (q (q (q (q (w 0x55230fc62f0bce 0xbbc30f462b8f8e 0x16c41e885848d2b 0x19c0aa43d18b56) (w 0x13c431988f48ddf 0x1f1e27889088de7 0x1d2234ac0e50d29 0xf1c2f149098d0a)) (q (w 0x14843e186749253 0x19ea33ac4110416 0x18c4353467b8c62 0x1f0e0f882288d4f) (w 0x882318c6310d35 0x15bc2f1469b91d6 0x18be317829a91d7 0x1a5417780e50b72))) (q (q (w 0x882495c4a90d2b 0x1b741d9467f8cfe 0xc0c17e82288dbb 0x111c2db85e6925b) (w 0x1bb631486ed0ec2 0x155a497c04f02a9 0x1d8c32449318af6 0x1f5436749338d26)) (q (w 0x24de3ea8672926b 0xa7249cc23f0551 0x1d2c369493b81ca 0x24f604881988da7) (w 0xaf249fc7c50a41 0x16e43014941824a 0xaf43f281529287 0x251e4208648928b)))) (q (q (q (w 0x24a4c4a7088d 0x250230bc6190c2e 0x1d2c33b4619864e 0x118a4a5c64d0cef) (w 0x10d409687f70ff6 0x253e255851a929b 0x24ea492c92508c5 0x251c0a749518c62)) (q (w 0x54a4aac44912a7 0x1d5c32549578252 0x53c4acc6b50c97 0xc6415e495b8676) (w 0x257e21a88f492bb 0x9542c783151211 0x5524b0c5ff0c06 0x216437b496380ba))) (q (q (w 0x2596027815290b3 0x54a4b3c5bf08c5 0xc6c48e496992b2 0xbbc2f2496b8b9e) (w 0x25be070815492db 0xa6c4b8c5b90bcd 0x18a631486930ec2 0x53c32788870535)) (q (w 0x1194418851e8d27 0x221e3b786708ec3 0x18ba4b9c3271025 0xa62317c2f901d6) (w 0x1192425c2ef1096 0x180a319c4f30c66 0x236422f49758642 0x25e6043816a92ef))))))) (q (q (q (q (q (q (w 0x118a4bdc2790679 0x2414231497d8df2 0xc3215fc2bf12ff 0x13c43e6423f847e) (w 0x260641e829a861b 0x260e19d885f0579 0x111a3f2c7e5029d 0x26161a285eb10a2)) (q (w 0x18ba4c3c67b040d 0x1dbc390462f896e 0x25d628289749313 0x187e17c84b70c3d) (w 0x262e14e85bd0a95 0x12dc40488510bcd 0x25124c6c2f901d6 0x264618d898f824a))) (q (q (w 0x264e2b385b50c11 0x45a4cac4cf08a5 0x8f42fa4117818a 0x265e25b8448847b) (w 0x26660b8817310d1 0x1dca4cdc9470299 0x894196499d8eae 0x22fc392432d8446)) (q (w 0x1f3c4148448917f 0x8940ea82a6933f 0x16242c588689343 0x26962dd856a9347) (w 0x5a24d3c6cd0731 0x20a423149a98082 0x26ae21a836f1012 0x41c0b5801d0555)))) (q (q (q (w 0x26be28287cc935b 0x16f438c87350ad5 0xafe23182bf0dfe 0x134c37fc4230a79) (w 0x26c60b984908e6b 0x15c422688510bd1 0x1d5c392444d8696 0x224e44985488e4b)) (q (w 0x196a4d9c56f0be9 0x26c40c387030ede 0x1cc20b9c43b02e6 0x209c3b6465b933a) (w 0x1cce3a587328e07 0x14ea3b6c41d0a75 0x1cb2413c41d0a1a 0x1f4467472d910e))) (q (q (w 0x267604d8998910f 0x5bc04c809b0d35 0x2660ce81a102e2 0x8fa393c74b0e4d) (w 0x8fe15582a905ba 0xe924d2c9a508c5 0x236c3e749b1867e 0x26de2bd85f4936b)) (q (w 0x118c2a689890ded 0x262629f836f068a 0x26ba43ec25d10f9 0x26be09c8505136a) (w 0x33408189970f0d 0x26e60858456936b 0x16c24ddc9ab0f3d 0xf7404b49bd885a))))) (q (q (q (q (w 0x18963128000937f 0x61c0c480891331 0x61e0f087ae8113 0x203a4e0c50908d5) (w 0x12dc2f3480f8642 0x27160e882aa9387 0x112c22381810339 0x1dbc3ab86eb0cca)) (q (w 0xd1423086f70df6 0x226c3034665886a 0x1bee29f85688def 0x52249cc9390555) (w 0x1e7a0a4c0050006 0x12dc40749b19362 0x14b40b549c785ea 0x1aee35e86ba8a5b))) (q (q (w 0xb124e4c7770672 0x10cc05c49cb84b6 0xdbc29f856a939b 0x25d446d8460939f) (w 0x274e2e789d18a0a 0x181a4eac5cf0bcd 0x1d5c39849d78cb6 0x1d5e26784548e63)) (q (w 0x267a4ecc0eb132d 0xdbc3d7499f886a 0x7c22b49db88be 0x1dcc282897693bb) (w 0x173c4e4897492ef 0x1af433449c98642 0x277e2e786008cd3 0x25d21c1c38310b9)))) (q (q (q (w 0xbd43c249e18b9e 0x23cc36049e38f62 0x2272479c3510766 0x1f2a4f2c9e10642) (w 0x11cc40a49e78a0a 0x27a623889b8902b 0x8f24f5c13912b9 0x3ac30f423d860a)) (q (w 0x1136259844c8c3f 0x20b9c4fd02e5 0x186c00046238c46 0x631080008c37) (w 0x88200cc62d0031 0x1a0411046218cfa 0x96634382588443 0xb6a148c68f0521))) (q (q (w 0x1b641d942db8d52 0x19f636d83b28c5b 0xeca340c6df0765 0x1b8c1d946878dc2) (w 0x110637484408767 0x1502248c7050921 0x1c7c2a0468f8e3a 0x1aa63a785c08a83)) (q (w 0x170236cc7530b81 0x1d742ed45c18ea2 0x198e3b786628bb7 0x124216dc76305b5) (w 0x1d8c35444918ec6 0x19063a586408d53 0x96200cc74b0031 0x1c6432742598e96)))))) (q (q (q (q (q (w 0x199e38c86668c9f 0x1882330c6bd0cc1 0x1d6431646218eb2 0x186e3ad861a8c5b) (w 0x1b0233ec75b0cf9 0x1d5436446bd8eaa 0xa463aa82908d83 0x1b0a347c7550d1d)) (q (w 0x1d1400046c38e8a 0x8863a282208003 0x18f2340c7450d01 0x1c3c32b463d8e1e) (w 0x1b1638786c48caf 0x188a364c70f0e15 0x1c3c34346238e1e 0x18fe357863e8d0f))) (q (q (w 0x1a3232cc6af0cb1 0xedc3fc468d8d5e 0x28e00180a2876f 0x156a357c1bb1315) (w 0xcca36dc5eb0ade 0x1b7e18c880710be 0xa62370c1bb0aa1 0x1a6a371c1bb10ee)) (q (w 0x6e4374c28b0512 0x7520dcc2a10536 0x761558939003a 0x1b8e43f87d50dc5) (w 0x1c16216835d0759 0x1c2e0a0813d0011 0x1c3e18c81390571 0x1ddc38cc6a70571)))) (q (q (q (w 0x1c7e0e582aa8e3b 0x1d1628585110775 0x153411783c710d1 0x164c2d5474b8a96) (w 0x10f41b8861c8e9f 0x1c3a3a8c46108ca 0x7241554753850e 0x1d6620e85328eab)) (q (w 0x26740d0475b8a22 0x1d760d0809d033a 0x201a36fc2ed0dbd 0xc643b1c2871302) (w 0x1fe640187ce8edf 0x116243bc4990a35 0x23441034981867e 0x26762eb88569317))) (q (q (w 0xa9a4f6c2e10679 0x26864d089ef8046 0x23a235fc6bf069d 0x113a4f8c439086e) (w 0x251c22749f381be 0x15324fbc15513eb 0x3342dd82af0362 0x21043ea844f088e)) (q (w 0x2104457829a93f3 0x78c34d48af90fe 0x268415449fb83ba 0x27f608f861c9343) (w 0x552453c4eb114d 0x78437d49ff81b6 0x13b6276851a9403 0xad60a982b50415))))) (q (q (q (q (w 0xad2501c28d0d35 0x189215ac67b0ca2 0x54c07180d30252 0x34c0a74a0582aa) (w 0x14c3124a07823e 0x281c5028a0980b6 0x282e419851a940f 0x283624d84eb114e)) (q (w 0x1894146811f0571 0x6dc0ef81db0d0a 0x283e106820b037a 0x47c508c28f0571) (w 0x284c5048a0e9427 0x283e24d84469413 0x126c50ac4eb0a35 0x286624c88a0942f))) (q (q (w 0x53a276c49b09d9 0x112250dc0d3023a 0x1c44420880b0fa6 0xae250ec51b0e26) (w 0x1f8c2248a1f8b7e 0x53c32486471082 0x6c41564a21824a 0x8843554a23819a)) (q (w 0x288c106422185f6 0x432246ab82aa 0x4c07981290c8b 0x5540a9820d1426) (w 0x19ec32886a7056a 0x285624f8a14856b 0x15aa1ebc3d7012d 0x13e43034a2383c2)))) (q (q (q (w 0x28241d94a25864e 0x1a9c33d8a08944f 0x28ae08884549453 0x131c1dd4a2d89ba) (w 0xf662fa85f707b2 0x2372517c4d910a5 0x13e428f871b0d76 0x28ce06786229463)) (q (w 0x2e251ac5b9056d 0x112203cc09100f2 0x48c0a94a378932 0x4a44fe4a3980a6) (w 0x28ee033815293fb 0x67251ec1250571 0x200251fc7770cd2 0x1c4435388019016))) (q (q (w 0x12a42904a418e36 0x291623784549487 0x1e1a523c5d30bcd 0x9343004a4985ea) (w 0x3340aa4a4b8492 0x18b439c8578949b 0x294611783c1149f 0x9241238a351495)) (q (w 0x295600a855094a7 0x105620a862d0dc9 0x1b1a52bc22f0af1 0x1b1e00a834f0c4a) (w 0xa4616c82910cfd 0xeca131c26311d9 0x91c15e42d98d1a 0x8b42f5468d8492)))))))) (q (q (q (q (q (q (q (w 0x15c41a5862694b3 0x291e1738a4694b7 0x15aa079c64501e5 0x91c37d46458072) (w 0x38c0aa4a5d849a 0xd2c4f84a5f80b6 0x159a530c449089e 0x1912531c3eb07e2)) (q (w 0xf0452b4645806e 0x164e2c985b094cb 0x2952533c53f0a91 0x101c36e4a55837a) (w 0xf141e4855094d3 0x34c06784be94d7 0x1b74340861d0e12 0x29be342873e94db))) (q (q (w 0x175c3014a7194ae 0x16f42a44a73862a 0x29de1e4854894eb 0x67a53cc53f0c89) (w 0x19fc189833705ae 0x17ca16bca390c3a 0xf9c2ff4a7b8ade 0xcda53ec4f50a3e)) (q (w 0x15143a64a7f862a 0x9c0044a818bbe 0x2a162f085509507 0x2a1e1738313066d) (w 0x8224abc05312ad 0x8bc52c4a898026 0x2a2e30685f694b3 0x832546c64f029d)))) (q (q (q (w 0x29f24a5c1551296 0x19ec3554a8f8b6a 0xf0431346ab8ca2 0xc7419d4627877a) (w 0x2a4e2eb86009523 0x2a5618285830be9 0x2a5e1de83c10fa1 0x2a66343873d0aed)) (q (w 0x54a54dc7490b1d 0xb9c53f4a9d8f8a 0x9b4139868294ff 0x2a563068a94953f) (w 0x237e28f88df0739 0x1e94550c5cd0f31 0x2a9635d8a7e9547 0x2a9e358880b0c05))) (q (q (w 0x1e92554c5c50f6d 0x2ab63db8aab8b8a 0x2abe523882b14fd 0x2ac619d88d10415) (w 0x202c46e83310f95 0x1fbc38d87110d76 0xcc62e784f90a36 0x192c559c12502a5)) (q (w 0xb9c18883370d6a 0x2ad454f8a28956b 0x1a1c1d9839d0dae 0x12b418d84f50a2e) (w 0x2a7a28bc067093a 0x1aec15a868714fe 0x215c46f8777080e 0xcfc3cf80670a2e))))) (q (q (q (q (w 0x44422a845908de 0x12b424e87a30f0e 0xa4c24c84a90962 0x295400c42b58b9e) (w 0xef41e181bd00b6 0x284c4ab85210c3a 0x1a9c32887250e2e 0x1dac3b287670ed2)) (q (w 0x19fc43485710bc6 0xeca1e1c26d04e6 0x23bc2f18a090ae2 0x1acc35a87e30fda) (w 0x13ac1e1833b0d62 0x2abc18d85cf09ea 0xf0c50588568787 0x2a8c55685cf056a))) (q (q (w 0xcda15ac7a50f5a 0x27b435543c38d76 0x238429045178d76 0x1b5e55383368d57) (w 0x175c25f876785ca 0x18b44348707062a 0x1944526845891c3 0x147c46f871b067e)) (q (w 0x2826539886893db 0xcda514c437088d 0x1e8a526c64b0d6a 0x295646f89ed068a) (w 0x23843bb8651140d 0x9cc1368a090766 0x1e8c44c878691c3 0x1ed4470849b093e)))) (q (q (q (w 0x289a470c5c50f6e 0x1ad445387e311de 0x145c19d87770d62 0x29541df840711c2) (w 0xc6c03387ad0932 0xb442e287b709f2 0x289e100814b0562 0x88454f80db0c45)) (q (w 0x9b413988570bae 0xcdc509895702aa 0x1a9c32885171016 0x146c38d87110d76) (w 0x1edc18d84f9144e 0x1e7c0338aa30b8a 0x145e15a87a50526 0xfcc11085d70c09))) (q (q (w 0xc8450d82d7066e 0x1c6c33486510d76 0x9cc13687111016 0x202c30346058526) (w 0x1bde37b833a944f 0x295626f84cb0775 0x1c6c302865114bd 0x297c50d82d68c0b)) (q (w 0x1ddc35d86510cd2 0xf9c1f483210c0e 0x9b413986050a3e 0x6740c1833685af) (w 0x191c32586630d6a 0x11540668125029e 0x2312302c46f0932 0x215c2dc85c9030e)))))) (q (q (q (q (q (w 0x1c6c38886a71016 0x28b43c386050a36 0x23820c3c31b08de 0x1e8c25584a705ae) (w 0xeca16bc7b5030e 0x1c5c503851f07ce 0x1bdc35a86b90c96 0x283425382d70676)) (q (w 0xc6c3da81870f46 0x9cc2eb822085af 0xcec19b885704da 0x1c4406f86bb1016) (w 0xb5c28d8a1d0e36 0xb4427c81870f46 0x145c55182b10636 0x17143db87b50526))) (q (q (w 0x52c10087a5056a 0xad63f18800830f 0x82a16bc33b0d62 0x1b4c1ce45178e5a) (w 0x24dc10446058c9a 0x200629f81e10a9a 0x14fc50083ed0ad5 0x18fc04f48e183c2)) (q (w 0x10941dd463f8342 0xf4c1b249378836 0x3fc503c45508ae 0x232c4ea4aa3800a) (w 0x282e50587ca9197 0x1872553c3e50a35 0x28e651c8a1b14be 0x1cda557c5cf0fdd)))) (q (q (q (w 0xbd448e4ab58d4e 0x248c19b491d8962 0x13d427586869247 0x13d427586dc956f) (w 0x175c14688e69573 0x12ac06f8a1c9577 0x283e21b8a0e957b 0xcca55fc69d0ce1)) (q (w 0x289c3884ac191a2 0x2b0e3bb8606944f 0x146a4c7c319131d 0x145c2b54847908e) (w 0x146a28bc53f03c2 0x12a450e4ac58952 0x2b262078520958f 0x12c428d4acb894e))) (q (q (w 0x27e417086ec959b 0x2b460898008959f 0xae2569c3790775 0x16e456ac6b10fc6) (w 0xbd448e8ad7866e 0xcf256cc319024a 0x1bc1d5482b9056 0xd9c1d44adb8702)) (q (w 0x3fc568487b90f6 0xad618d82b495a3 0x2b7603784310755 0x2b7e1d5801f0745) (w 0xb5a570c3670745 0x7844c142d78636 0x2b9607f845695c7 0x1122573c1e11561))))) (q (q (q (q (w 0x2ba628d88439086 0x26ca4f7c9ef0551 0x20cc2ff49b385c2 0x16644904aeb8a36) (w 0x2bbe04a819895db 0x2bc62c084d90be5 0x2bce088892d0551 0x2bd627c83210ded)) (q (w 0xcea57bc2711521 0x15c42a44af994ba 0xc6415c4afb8686 0x2bfe2df8afd824a) (w 0x147a580c3d506c9 0x227c2234a6394c6 0x2a9c2904b038e52 0x49418c81a0954f))) (q (q (w 0xc5c0f282b6960b 0x27f40f382ba960f 0x2c26341867f0c46 0x2c2e1f383e30acd) (w 0x9ac10c4a6394c6 0x1642586c04f03b2 0x6c415547418e82 0xbcc13b833c961f)) (q (w 0x13de27b851e9623 0x25720e1c2330385 0x38c227495d824a 0x104428f4b13869a) (w 0x2c5e207851c962b 0xaa258cc31b066d 0x106429d4b1b8206 0xcac113832e8833)))) (q (q (q (w 0xcbe30985f28657 0x133c22d4b1d8af6 0x2c861fa8388963f 0x238a591c57d0b65) (w 0x16dc2304b2586de 0x146c4188460964f 0x2ca62b785489063 0x20c2595c07702d5)) (q (w 0xfc0b54b2d89e6 0x24e40ea4b2f82ca 0x2cce279851e9663 0x1c442db87e108c1) (w 0x27ca59ac51f1206 0xdbc23249f3868a 0x2406480851a966f 0x2ce6090812b0c49))) (q (q (w 0x1d4636e83b30ea2 0x2cee23287a10acd 0x225259ec7a10ad5 0x114a59fc53f068a) (w 0x2d0e23c8b4186b2 0x17ea5a2c46d08a9 0x10b42d94b47899e 0x196e32d86009693)) (q (w 0x152a449c8930895 0x10ec4184b4b8a7e 0x2d3e24e84e9169b 0xbcc52cca590679) (w 0x284c0f28a0296a3 0x14ea5a9c2bd0572 0x123c2244b55885a 0x4b42314b578916))))))) (q (q (q (q (q (q (w 0x2d6e143829a96b3 0x2d76229802508a9 0x37c25589f5029d 0x2d8625b896a96bf) (w 0x53a467c07b119d 0x76410b4b6381ba 0x2d9e18c833a96cb 0x2da606f84ab089d)) (q (w 0x2dae278831b1005 0xa6a4a7c4f1129d 0x1f8447a4b6d9112 0x2dc609c8b2c96df) (w 0x14ca5b9c47b1049 0x116a5bac42d08e6 0x14e2087c10f06b6 0x2de63098b778866))) (q (q (w 0x2dee2cc85110c15 0x115a5bec0eb0535 0x13742fc4b7f86b2 0x2b7e56f8ae09703) (w 0x2d2421684730b02 0x1c6638c870095c3 0x1caa5c1c4cf16b9 0x107c29d4987930e)) (q (w 0x2e16318872a883f 0xc640928a410a35 0x28f61438a3c970f 0x2da25c4c6730419) (w 0x115a5b4c6b31082 0x15325c5c45507a6 0xcda5c6c6970e4e 0x2e3e1778ad595aa)))) (q (q (q (w 0xcea5c8c2870632 0xbd44b54b9384f2 0x2e5e18d8600972b 0x11aa5ccc3271479) (w 0xc6445d4387870e 0x2e7633386a49737 0x49457e8319033a 0xa1c18d82b8973f)) (q (w 0x15ec2c083649743 0x2e8e031815286cb 0x21ca5d2c6a71189 0x1a2413d487383c2) (w 0x2ea62378a2e974f 0x11c45d5c1050f1d 0x2ebe0c685f6975b 0x2ec60ce8b9d0571))) (q (q (w 0xe925d9c4230a69 0x32a1aac42306aa 0xeea211c13f01ee 0xe1a451c8151146) (w 0x2ed628683878286 0x228a382c07d0e09 0x1cc0a1838106aa 0x228e170819486ab)) (q (w 0x112a5dbc509092d 0xbbc2f54b6d96da 0x2b0e3538ac28bd7 0x725dcc8350c0d) (w 0x25405c4bbb810e 0xc1c43340958856 0x2ef618389b68857 0xe8a5dfc41b0b61))))) (q (q (q (q (w 0x2f061bc841b06b2 0x58a5e1c5990b61 0x13cc28d4bc580e6 0x42c2388454978f) (w 0x2f2e21683ac9793 0x2dfa5e6c1f5042d 0x1cc0b44bcf81f2 0x139c202853897a3)) (q (w 0x2f56309886697a7 0x2f5e2bd860d0be5 0x2f662a4849914f5 0xaaa5edc2950d51) (w 0x940b34bdd8216 0x61419b4bdf803e 0x72c07b82aa97c3 0x11fc043816897c7))) (q (q (w 0x2eee5dd816697cb 0x2bb25f3c2c70e3d 0x2bb630883b5083a 0xa9a5f4c8050575) (w 0x9f410c4beb8396 0x11441b34bed83e2 0x8141cc4bef804a 0xeca102c9cf06de)) (q (w 0x1fc25f8c3c90916 0x74a5f9c4a90b9e 0x9440f44bf5804e 0x2baa0f4c5670ad6) (w 0x17e25fbc4a90b9e 0x3b43124bf991fa 0x3fc0654bfb81b2 0x2ede2618bb697fb)))) (q (q (q (w 0x1f8c09688050571 0x1ba414d4bff8fc2 0x300608389388dd3 0x1f3a429c4cd10a5) (w 0x4e4601c6a50e46 0x10d44c44c05900e 0x273c3d084649313 0xbd43f74c0786de)) (q (w 0x29340a747ef8962 0x19c1b787da949b 0x302e27c851a9813 0x1d52606c46f1031) (w 0x20623aac2c7020e 0x1840aa4c0f88fa 0x304e2678bc89823 0x2dfa168c20105a1))) (q (q (w 0x1a042204c1588de 0x275e4eb85688883 0xd8a60bc8e50c01 0x13c42ff4c1987aa) (w 0x12a44044c1b8b9e 0x30761ac84589013 0x218a5dfc599177d 0xb84450486388fe)) (q (w 0x25e623f8978983f 0x5940b080870901 0x308e26e85f69843 0x14f2612c08702c5) (w 0xc8419b4c2787ee 0x30ae1df84be9853 0x30b621684790a79 0x29f41f185b711e9)))))) (q (q (q (q (q (w 0x233602788cc985f 0x30c62c084270b65 0x30ce0d484330a75 0x16aa61ac46d0ead) (w 0x10bc03c4c3784d6 0xf4c5f74c39834e 0x2f3e23e8bce97df 0x1c123adc6110eb5)) (q (w 0x18345de470588fe 0x2f062378bc0977b 0xeda5f1c2cd17c5 0x11e43ab43b7898e) (w 0x296e2598a5a9877 0x2cd21aac47706a9 0x184c5704b3589e2 0x189e1df862695c3))) (q (q (w 0x21ea54bc4b3152d 0x1dea61ec3a9004a 0x2261fc78b010a 0xeca620c78b00ea) (w 0x23fa621c49b094e 0x36c5194c458a7e 0x10ae26b842a9467 0x112a611c3071845)) (q (w 0x191434d4c4797b6 0xa6412482d3017a 0x23ec15d8207053a 0xa1c353867b0c62) (w 0x8b414c424983c2 0x19ec3188249040e 0x81a124c1e1050e 0x78452e8255157e)))) (q (q (q (w 0x2f43114a5d9402 0x153415d80150c8a 0x21fc3ea87e3053a 0x14fc14386730ce2) (w 0xa72338c1e10376 0xa1c3188249001a 0x174421c86d88493 0xf1c52b8623069e)) (q (w 0x152c3a580110722 0xc4124872b0a9a 0x1ce43388209040e 0x238434186210d8a) (w 0x297429f81e10ad6 0x1b62338c1bb050e 0x1b6221fc5d9087e 0x1af42e9834f13e2))) (q (q (w 0xd3e1e386dd149e 0x1b6430b84370d7d 0x19c41a785d9087e 0x152c1c883c7045e) (w 0x2384124872b0a9a 0x15ac1048031040e 0xa72124c53f03c2 0x14c104434f8382)) (q (w 0x18445bb41e383c6 0x112444482a0878f 0x17cc2fa849905c2 0x174e2658878887f) (w 0x2fa22ecc3d50bf5 0x310a338c7e30fc2 0x1af6493844b17f6 0xdbc21e812108c5))))) (q (q (q (q (w 0x1b165c6829c8d7f 0x14dc29c842d0909 0x53c3fd87ce8db3 0x238647c85688ff7) (w 0x14fc2b3c36f0acd 0x160c18285fa91f3 0x10b423c853294bb 0xb361668b1a957f)) (q (w 0x5540a980bd0d8d 0x2dde09084609637 0x2e3603881f3042d 0x46600380030231) (w 0x4845f4c37311d1 0x118a624c7cf08be 0x24a42234c4b86de 0x24a63f688410966))) (q (q (w 0x3be30b864301dd 0x592595c1071655 0x2f72626c13f01ee 0x1e9a598c10b1662) (w 0x1e1a3d3c4f909e6 0x309c29b4c4f8962 0x4cc09d80ee984f 0x135429c4c51825a)) (q (w 0x11b44ca4c53884e 0x315617985e6932b 0x315e01f804308d5 0x316619381390579) (w 0x316e2ea84fb0bfd 0x317609384fd08c1 0x54a365c6cb06ed 0xefc28d4c5f824e)))) (q (q (q (w 0x11c43d24c618a3e 0xcb40eb4c638efe 0x21a41a1854898cb 0x3d4080800898cf) (w 0x13e44a1891e98d3 0x31841d94c6b8642 0x188c33781ea98db 0x31c6340870898df)) (q (w 0xcc3124c739856 0x60406a819d033e 0xcc0cf40e781ce 0x3645fd8175033a) (w 0x196438380e71856 0x31841f383b30c5a 0x1ac4331851b0a3e 0x672019c6b90e2e))) (q (q (w 0x1d0a073c0bd017e 0xfb41b8858f0c3a 0x21a20c0c7bb11ea 0x31843a1c41504ee) (w 0xcc19b4c2b8a3e 0x229c30185d718d6 0x13e419086070f96 0xf0e1e187768067)) (q (w 0x16b2019c3210066 0x18d2120c2410472 0x1ae03586358c2e 0x7160e286230cd5) (w 0x2ba2635c4f11439 0x1fea63ac4e90936 0x10942d44c77825a 0xf8c4744c798b02))))))))) (q (q (q (q (q (q (q (q (w 0x541a580bd0072 0x111c22f87cf0a32 0x210446c87170892 0x10d43b887730eea) (w 0xc4454f451989e2 0xe5a63dc337067a 0x23ea63ec40706d6 0x7942c58325182e)) (q (w 0x31fe2bd85b2982f 0xa722ecc3d30bb1 0x16e43174c818376 0x1f0c2b6498d931a) (w 0x50c62b81628f87 0x18b438384ba9907 0x17241c5846a8977 0xa6c00981c4990b))) (q (q (w 0xa5c2a841c58532 0x322609387fa990f 0xc2e11182270615 0x230a645c2c7054d) (w 0x2f407748c388ee 0x3236126858e81df 0x323e08382c91389 0x2df2648c31915a9)) (q (w 0xd044744b7d85da 0x42423e845a9927 0x44c22c4c9586b6 0xa1c09682b8992f) (w 0x1b7436083769933 0x1b0609c82be86ef 0x326e0b480c502d5 0x250264ec1e111f5)))) (q (q (q (w 0x13fc4d1494183c2 0x152a64fc6010f96 0x4240b54987930e 0x1b2e31286ca9943) (w 0x328e15d85bf16b1 0x2fd62ab8bf50aa9 0x26a2652c10102c1 0xb841564047808e)) (q (w 0x111c00a8c509353 0x940638008802b 0x13c409682d6818f 0x13c45b5846485af) (w 0x2cc61648b3098a3 0x152a653c4d10a71 0x3222118c231046a 0xbac3424ca981ca))) (q (q (w 0x1f4c3dd4cab85c6 0x2fc2656c7e11016 0x20c1d54caf97f6 0x32ce1c08adc9963) (w 0x32c265ac58b0cfd 0xd146224cb188ee 0x1a631a8068996f 0x18d61ba813b1349)) (q (w 0x26962e884a10bc5 0x1bea65cc1270fb1 0x3262396c90d0e5a 0x42c15448bb9176) (w 0x201438e86069977 0x13c4096831b16d6 0x32fe1a68c48997b 0x239a660c7e11895))))) (q (q (q (q (w 0x2dac62888050aca 0x4b418d8cbd09e2 0x1eec2dd856698a3 0x306c3b988d90e62) (w 0x394457456789e2 0x152449a83969837 0x211e423833c926b 0x200c38ec8050e39)) (q (w 0x330e18d812d0f9a 0xa62428c851124d 0xc6c5734cc58376 0xcf4468820c95cf) (w 0x116022838a91a3 0x53a663c3450895 0x70c2a4411f823e 0xa3415b41c38a9a))) (q (q (w 0x13d42c485fe9993 0x3941a288ae9997 0xd142508a28999b 0x10ec27d845e999f) (w 0x9cc1064cd186de 0xd342a64cd3836e 0x14041d94cd5837a 0xe741e2852099af)) (q (w 0x186c3454cd9881a 0x1a2e13d805d00aa 0x14d266dc3151525 0x77c30e4cdd885e) (w 0x10f430e4cdf8cfe 0x338e14482da99c3 0x328a672c4a70a41 0x328e0968031005e)))) (q (q (q (w 0x1a0a673c03b0c49 0x24a2674c31f062a 0x16d42b44929886a 0x329603d8ca499d7) (w 0x13cc09c88050e1d 0x2b262568ac899db 0x15a231ac1e70c69 0x842127c24f04aa)) (q (w 0x21a2677c1d90362 0x20fa678caf70816 0x3b430e483f868a 0x270e17a89c299e7) (w 0x2ce4312837508c5 0x33de30988b299eb 0x29de1a58a77088d 0x33e634087090979))) (q (q (w 0xea41d3842d0905 0xec61d884bc99f7 0x14e095805302a5 0x310a67ec5730bc9) (w 0xec1044cff9672 0x10ae309842a9a03 0x23ca681c2730cfd 0x5441f580110722)) (q (w 0xf143e78b5708c6 0xe4621a84490896 0x14042e789290765 0xf8c28f4b5789f6) (w 0xbac0df82a09a0b 0x33f61798cfc9a0f 0x22ca684c61310c5 0x184436c48b38c1e)))))) (q (q (q (q (q (w 0x342e54f83328db3 0x22686c28d0d05 0xb2444b4d0f80e6 0xacc3a64d118206) (w 0xd1c1b588e88567 0x128c25a88e88e9b 0x345444d1381d2 0x9be137867e9513)) (q (w 0x6ce0d982eb0541 0x180c1f685d50765 0x8d42bc43ed8c0e 0x8d60dd86af0542) (w 0x34562eb82d30c05 0xd4268bc57b0ab5 0x1c2431686c306d6 0xd461e284bd0e0e))) (q (q (w 0x1b72361c1a510c5 0x9ba383c4b30942 0x1a4104426f84ea 0x187433f826f048e) (w 0xc4c18e867e80d3 0x9d61d783b084df 0x81e4fd8069040d 0x1d32189c73f0469)) (q (w 0x2fea18ec34106e2 0xc741d98463026e 0xec606c84350682 0x1b0a384c47f16a9) (w 0xc4680474d89ae 0xdc01682089a03 0x1ea2680cd0108c6 0x170c2fb878509ae)))) (q (q (q (w 0x29ac24584bc8f0b 0xdc402b8398897b 0x29ae06b8d128f53 0x3ba508c1331421) (w 0xc5c3414d13826e 0x346e42089269a33 0x2f2a414c8291895 0x2fbc2994d1d810e)) (q (w 0x156268fc42d1796 0xb8436d4d218396 0x1ec10d46db855e 0x16e414c4d2386c6) (w 0x284467384629a4b 0xecc18c813913d6 0x309623f8c2499cf 0xa640e2822b0669))) (q (q (w 0xb8c1758682838b 0x349e0d289788457 0x2172692cd250bcd 0x118a694c47f010e) (w 0x13f46734d2b86e2 0x11fc68e4ce78a06 0x34b629f854c9a3b 0x34aa68fc47f1a3d)) (q (w 0x23f42fb4d2f8276 0x21c23f816691fb 0x34ce093814e9a63 0x8a243ac14110e9) (w 0x2d8a69ac27d0502 0x4dc6954b63824e 0x34de0e58c8a9a57 0x347e0438d1f1a61))))) (q (q (q (q (w 0x23b269cc5830be5 0x17d42d98d3b84c2 0x31e62c0842518f2 0x3472248c5d10921) (w 0x6fc14c4d3d867e 0x6a43bc41bf85d6 0xf8c1d94779834a 0x147c50b8c611672)) (q (w 0x7aa69fc4f101c6 0x11fc5e241eb84a2 0x324e1a38c92978b 0x350606980e30c49) (w 0x846476825d0421 0xfb20fbc1f7042d 0x8c419c4d438c4a 0x181c2c589a31856))) (q (q (w 0x14fc53b4c2b8a7e 0xcd26a2c7d51082 0xcd2646c601191a 0x18743834d479496) (w 0x111c06c80ed1a93 0x269c22f4d4b8896 0x6946124d4d86de 0x23ec0f586069a9f)) (q (w 0x349e0818d2683d7 0x2f9c4ea88510f59 0x1e1c3ca84b705ea 0x273a6a8c14b1046) (w 0x1dfa6a9cc4b0f42 0x1eda6aac78701be 0x1e846254d578b8e 0x356619f83a68f43)))) (q (q (q (w 0x355a6adc4f30f55 0x34b43d74d5d8a0a 0x172c1a680130faa 0x25d40938d130ee2) (w 0x2f9c3d6843513a6 0x225c3da85cf02fe 0x1d543854d13819a 0x152453d87b48eab)) (q (w 0x1f546a8852f0a56 0x13c37c816102ce 0xdbc1a28d4d08be 0x14fc28a8d310f3e) (w 0x10d43aa85cb0f5e 0xfb2295cbe70f5a 0x351440586250642 0x1c4c38889070072))) (q (q (w 0x1eac4a784ab1062 0x35c2e587af0a56 0x344c3c38d5501d2 0x2f9c6ae84350f5a) (w 0x117a295c795019a 0x1c8c38b87cf1a7e 0x14ac6ab452f886a 0x13c1a28d4c8a57)) (q (w 0x25e40b0879f0a0a 0x2f9c3d68435034a 0x31aa53dc5cb0f5e 0x1eac689c4a90642) (w 0x225c3da875514f6 0x34fe09389d294f7 0x1ed453d8d518efe 0x29ee2958435112e))))))) (q (q (q (q (q (q (w 0x10d469f8cf70f69 0x112c1ca89b09abf 0x19444208405029a 0x1f3c38086f9166a) (w 0x10d408d803f0092 0x1f545a5439589e2 0x15bc37c87ad0362 0x17e43e78d371916)) (q (w 0x1ed424c8127060e 0x1ebc1878ac718d6 0x13c41ca85cb058a 0x7cc6af87ab0906) (w 0x3ec086877f0012 0x11742218a7b0206 0x2c3c59f43958a56 0x2f9c3d68d310f3e))) (q (q (w 0x10d43aa85cb0f5e 0x253c25588428907 0x16d43a54755886a 0x25d4539860707e6) (w 0x1f543ba83390342 0x6c412286bb0cd2 0x1c0437c872305c2 0xaa415588ed0946)) (q (w 0x49c3da899f0f9e 0x1dfc2828321138e 0x1eac5f387ad0906 0x842241c7870eaa) (w 0x34f43cf4211854a 0x6c429f8b3f112a 0x84469b8c8b0f5a 0x21d40f989c70f6a)))) (q (q (q (w 0x172c00487af00e2 0x1eac21a810701ee 0x22c32e42118eaa 0x23a2152c4b50696) (w 0x440b783f30056 0x6740d0844b0c0e 0x19a44208775029a 0x1c0437c87230ca2)) (q (w 0x267c3e784b50946 0x1dfc2828321024e 0xe543c384830422 0x5366ab852b086a) (w 0x5be15488ed047d 0x1e52108c97713c1 0xb1c3ca414d829a 0x1e620a6c14d058f))) (q (q (w 0xeea1cac14d135e 0x314c20e83f3898a 0x3102241c53b0a6e 0x804157821701f6) (w 0x1844241452b8f92 0x166c13e83d08907 0xc0c2a183d18c22 0x1eba32ec5dd125a)) (q (w 0x2bb41f9474b8b86 0xfce30886d918a6 0x339a166c65d0599 0x1f8c3f0844b01c6) (w 0x1924323884114b6 0x10d403187ff18be 0xeea32ec12d068a 0x144428587ff89aa))))) (q (q (q (q (w 0x10cc241853d1087 0x1fda241c1a70c22 0x10d422588e9928e 0x1974241877a928f) (w 0x1e7c166877f090a 0xb363db845d0886 0x1f845ff8a5b19cd 0x1ac435980e30fc6)) (q (w 0x4b421a87b9149a 0x96435b465d8632 0x161c57b81e50136 0x2d242d4886904d6) (w 0x10b418c856f0ae2 0x12c19f8cfa84b3 0x3ec0ff89471882 0x110c157852b019a))) (q (q (w 0x1dfc3cc820108ba 0x16430e452b8f92 0x284462f867f03ce 0x1a9c3288af713d6) (w 0x6c42a5872b0d76 0x1ebc29f82590a56 0x349c3bf87990632 0xfcc0d3877b0b86)) (q (w 0x110c273850309fa 0x349c2ee854308ba 0x2c344f542598c22 0x191c353833b18be) (w 0x1f3c5ff87010d62 0xf421f9c319025a 0x1e641f982590446 0x349c3bf85dd0a86)))) (q (q (q (w 0x197417082e705e6 0x1e641668d270efe 0x9661ca87b7029a 0x2dc2166cb3d16b1) (w 0x12a41e8c799086a 0x9660a682590f56 0x265a1f9c953132d 0x10d46aa877f11d2)) (q (w 0x1d3c3d7452b8f0e 0xce4625861104d6 0x2b3c2b786b30df2 0x1d3e21a8345130a) (w 0xcfc1b48acf12f9 0x21c21a8d1d10ba 0xc643a7879f1042 0x1edc17a852b0272))) (q (q (w 0x1e6428a8787096e 0xe5612c8395029a 0x1e1c25b814d07a1 0x9661ca87ab04b2) (w 0x184c1cac4330a79 0x1d3e1a58cf887a3 0x1ebc4c48cef1aa5 0x1f2613e843517da)) (q (w 0x165c3e18b210b61 0xaac0d889890f5e 0x1ec038800901ee 0x23b417f827d0f92) (w 0x16ba3e1c79f08ba 0x17c413e87c98b3a 0x35544aa48e991da 0x2dac3e749538efe)))))) (q (q (q (q (q (w 0x21e43c3497789e2 0x1c4a4bec4990956 0x98c10c49859a8a 0x1f0c13e8087137a) (w 0x29742fb861311da 0x34f44fc42638c26 0x1f3c33286f90f3e 0x1ebc68e89ba8f87)) (q (w 0xaa42e180cd17de 0x23a43e185050f6e 0x134c3c383bb083a 0x98c24c84d70986) (w 0x2932131c6130a86 0x1dfc17083071aaa 0x33dc24c89528f87 0x1f0c40987b710b6))) (q (q (w 0xc6409c843504c6 0x10d4414892684c7 0x1ed413187aa9027 0x331c61542638f32) (w 0x95c0ba858f01ce 0x2a2c3db8a2514e6 0x1d1c3c383070632 0xfa462186590d0e)) (q (w 0x1dd40d0819d1666 0x19a442087d50e22 0x12ac253849b0d76 0x1be43f087230932) (w 0x13cc3e788310e02 0x10d409c831904c6 0x53412c87b50f32 0xf5413e8d2281cf)))) (q (q (q (w 0xabc690892d0aae 0x9660e58d270206 0x76418c804f1289 0x24b413e821b0426) (w 0x72c12c877f17d6 0x193c391839084b3 0x98e34f86a51082 0x110c25b82590f0d)) (q (w 0x9663d587ad0f32 0x1ebc1b78d290f3d 0x85c0fb84630096 0x2437580710fc2) (w 0x10d438f8107136a 0x7de3d68be30396 0x1fb4376833f0db5 0x1ee452686b3019a))) (q (q (w 0x1dfc0e582e10632 0x3344aa43d58f32 0x1dfc1ea82af0db7 0x72c21a825903ee) (w 0x1e6409c87ab0f5a 0x12a421a8b2c83ef 0x7dc1eac13904b3 0x7de073814d0f32)) (q (w 0x1ed43d681cb1261 0x1e1c25589528e3f 0x39c0fb871e91d3 0x7de42885e681cf) (w 0x1c7e081892d055d 0xae2428cb030a99 0x1a7c15c499794ea 0x26c60968a8c935f))))) (q (q (q (q (w 0x251a428c34b10a1 0x79434249b581be 0x155c0128c189377 0xafa012c2ab0ab2) (w 0x1f2a15fc37503ce 0x1a945094a5d863e 0x54a4d8c6251362 0x6c45b24a759946)) (q (w 0x29ee21a89891aa6 0x1e523ffc4c50ffd 0x2f6422340e781ce 0x112c007899a951b) (w 0x35044d8834d112a 0xafc29f84b30766 0x1e624cdc435025a 0x2b1e0a689b192e6))) (q (q (w 0x2d4a567c0cd18ed 0x112c2a480e30ae6 0x1be435388410faa 0x266c1b98b590e02) (w 0x12840968435057e 0x11144a64b038a7e 0xc644cd8b0306e6 0x1dfc25085c30f5e)) (q (w 0x1e7a4cdc7b70f5a 0x166c4da89bd068a 0xbfc47687871a6a 0x266c3da885b19ee) (w 0x18443d6877f0932 0x2be242dc7b70f56 0x1f8c34187330d62 0x38c5a986230d46)))) (q (q (q (w 0xb9c17982bf01a6 0x1ebc32e83191442 0x4b442d87b70b86 0x197621a87ad0efe) (w 0x254c32e88b30f69 0x1dfc096843510b6 0x20ec56387b70f56 0x39c0a687990402)) (q (w 0x1e6409682588cbb 0x39c100883b0efe 0x265a12cc65d029a 0x1c0439084450d4e) (w 0x13cc3e78bff18ee 0xc1c24c85f90ade 0x96418c812d0f6a 0x1e64096865d11d2))) (q (q (w 0x80441d877f029a 0x2cb421a80e70f5a 0x1dfc09684350cba 0x39c3cc82011076) (w 0x10d44e94259829a 0x216e3bf812d0cbb 0x1ebc15f85031a91 0x10d442d87b70b86)) (q (w 0x1dfc07180d3025a 0x251c18e894c90b7 0x26ea459c4a10efe 0xecc01d837705e6) (w 0x22cc281894d149a 0xaf450982b9051a 0x150c096885b04c6 0x128425987990efe)))))))) (q (q (q (q (q (q (q (w 0x112a01dc7990632 0xab242dc1510022 0x1aec19b82e1159e 0x22ce09687cf0e02) (w 0x1dfc0e5803b0632 0x26a419b403b8f32 0xcfc2ac48e98d76 0x72c47486f5088e)) (q (w 0x1dfc09684350db6 0xee3cc803b0632 0x1dfc09687c317a9 0x1b6e24c87b50f56) (w 0x10d436d842b12a5 0x1eac3da877f025a 0x13cc459442b8632 0xc643bf842b0396))) (q (q (w 0x5343cc82590076 0xee10080e71076 0x39e6978371134d 0x2de20a6c60502a5) (w 0xec3ca4259834e 0x1ccc3ba89928077 0x162422f86fd0e46 0x1d2a215c3730a02)) (q (w 0x54c32387e11896 0x1214241877b00c6 0x10d422e84430f3e 0x1dfc295812d0f56) (w 0x40c44b44838f6e 0x1816409874a8a57 0x262437c8841188d 0x14fc1a284351896)))) (q (q (q (w 0x112c14a854c8db7 0xa5642087d50d52 0xecc0d88bfb167d 0x13c58581d9042e) (w 0xe641cb89cf0c8a 0xdbc14a86cf0e5e 0xec21a853f0db6 0x34bc6a546cf868a)) (q (w 0x1a9428088410e46 0xc6c15c87f90d3e 0x19743db46db850e 0x70444747c38c22) (w 0x1c1c1d9861d17f6 0x246a447c4a10966 0x14041b587cd11b6 0x4cc09d888f112f))) (q (q (w 0x1f0c2e58799111f 0x12cc25086cf0f5e 0x10d43cf834503ee 0xbbc30887b70b9e) (w 0x33d45f846cf8076 0x2a043e7828b0a02 0x224c37c86eb0382 0x10d414a844b112a)) (q (w 0x224e072853f0b9e 0x2ec67d807f1881 0x11742318cf506d2 0x25b205dc77f0402) (w 0x1fb42a3c2a10a8e 0xbbc38086f90c62 0x1f3c05d8cd69167 0x224c19f834d1166))))) (q (q (q (q (w 0x39434a844d0942 0xbbc21a84430efe 0x312205dc5cf0076 0x1dc44f0489399ae) (w 0x173c01d8435052a 0x224a14ac53f0f6e 0x4ac59c88b30942 0x34743bf80e50d2a)) (q (w 0xa5419f834d0696 0x173c01d84350cba 0xc41bb42958f6e 0x5443e784630a02) (w 0x54621a86490df2 0x21fc3f68547115d 0x1a5422684a102a2 0x271c3c3415181ca))) (q (q (w 0x1e62226cbe5034a 0x1dfc09685478b96 0x1ebc32e811b089a 0x1b3c3db87ad052a) (w 0x1b6a14ac6110f5a 0x10d4447465d886a 0xc7c6a346cf868a 0xa8468381c10dd2)) (q (w 0x1acc3b886f50c62 0x3940958ccd0896 0x1f0c36788810efe 0x10d43cf834503ee) (w 0x18443db85cf05de 0xda44bf82b88db7 0x220469482870636 0x1dfc05d81508dd3)))) (q (q (q (w 0xec17784350dd2 0x2db205dc38f0b9e 0x3094143833f019a 0x5464408d1d034a) (w 0x1e1c05d811b1aa2 0x173c17784350c3e 0xec36d86110f6e 0x1e6205dc7ad052a)) (q (w 0x5ac38580cd0ede 0x21c0d288cf02d2 0xa563cf85151042 0xe3205dc0bb0f69) (w 0x187e1d483ad07ea 0x1b6e28083731675 0x1dcc2e588d913b5 0x10d43cf850513c2))) (q (q (w 0x1134382870a8dd3 0x2ec21a8d510dd2 0x18443db46e98f6a 0x1eda374c6e90f87) (w 0x224e21a888f9a7e 0xb2c3bf888f0f69 0x22ce402829a911f 0x10d43748611111d)) (q (w 0x1b74625868e8dd3 0x140427d86a90e46 0x1fe434f86a50682 0xa1c21a82b90cba) (w 0x71232ec31b0b9e 0x21fc39186b11a56 0x36434f86a50fc6 0x10d43b7870f0632)))))) (q (q (q (q (q (w 0x18c40e2468f850e 0x128464941c58d76 0x1bd43b58d4b13aa 0x4ec0998897038a) (w 0xbbc21a831b0cba 0x1a3c3cf41c5850e 0x1e6417785430402 0x18d45fd465d8076)) (q (w 0x1c8c343829b0a82 0x2d5c35489290e66 0x1a9428084fb10fe 0xae43fc869f0d46) (w 0xbbc21a85cf0636 0x46c3e18541850e 0x1ba401d87990a86 0xa5231ac0bb0f6a))) (q (q (w 0x3343b7415182a2 0x1e1c17781a5184a 0xe4214ac2870c5e 0x1a643f0864f113e) (w 0x1dfc07287df0d22 0x18d409c82ef052a 0x1ed437487990cba 0x2ee05d85430076)) (q (w 0x7341ae8bcd0c3d 0x21c165870b0282 0x3ac6a78786839b 0x2dc43cc4295819a) (w 0x185425483918b8e 0x2ec21a87b50f56 0x18d617780328177 0x1aa414c85450bc9)))) (q (q (q (w 0x7da2a2c87f0fda 0x196c37d41f78d9e 0x1a3e07587548cbb 0x1eea367c88916f9) (w 0x1ba621a8345106e 0x30120ffc25b03fd 0x21a237dc4f30632 0x15da3e1c4b30942)) (q (w 0x46c4e947df94de 0xdac18e8d4a8ff3 0x128442088d908be 0x4c409b87710ee6) (w 0x274c4f08505101e 0x1fe4226879f063b 0x1ed417784350596 0x1a7a226c7ab0076))) (q (q (w 0x10d42a082b90a8a 0xc6c14385cf05de 0x10d40fb81c48a83 0x1e7a0e2c5cf05de) (w 0x150408d81c502a2 0x1e64143862f0f0e 0xbbc1008435089a 0x355c3d5803b0f6a)) (q (w 0x34ac6a541518efe 0x13f442087230762 0x301434f86a50a06 0x10d43b78319100e) (w 0x1ed401d81c585de 0x1b3c4ec41f78f32 0xfe468e43b1850e 0x208c3cf842d1a52))))) (q (q (q (q (w 0x1e1c0d280bb03ee 0x1ed40a887990762 0x1dfc3d584350076 0x2754406830c8177) (w 0x7de31a87b682a3 0x1ed425484350721 0xec3da80bb03ee 0x7de2e387988177)) (q (w 0x17f40a5838f0906 0x104c05643919126 0x1dec01a8031011e 0x187431b86e51a0e) (w 0x1c1c31688f3034e 0x139c28184630db2 0xa6c00b88050516 0x22bc3f086410542))) (q (q (w 0x126425984a110fe 0x255432486470c9a 0x110c1f98787029e 0x52c177843508ba) (w 0xe4409387ab01ca 0x2ec3da88930076 0x1ed401d80bb1256 0x23e213853c8063)) (q (w 0xeea056c4250b65 0x241438740bb8a16 0xc643f443919022 0xfce1ba8be88763) (w 0x104e01886130f55 0x10d437488cd1a99 0x1eda226c4f1068a 0x46c53d44838c1a)))) (q (q (q (w 0x10d46a6844d009e 0x1eba226c4f1068a 0x1e7c22685418b96 0x110c22e85150902) (w 0x1dfc01884130906 0x11364b987b68827 0x12063d580310c1e 0xec20987990df6)) (q (w 0x241c24c85f88827 0x15ec2e587af06de 0x13c43cf803305c2 0x120c30987ab086a) (w 0x3e00783988a8b 0xc43d685451361 0xe6a316c4130076 0x1bec3d5462f805e))) (q (q (w 0x1e6431687b70c1e 0xec20987ad0a8a 0x184c01844138062 0xfa412b8a088a8b) (w 0x19a43ba81a10c0e 0x1f3c1df87010e46 0x13c421a8b35165a 0x2e32316c321141a)) (q (w 0x3d4004887518ca 0x19066108ca50c6f 0xe9c0bb87f506cd 0x86c00485a71a6a) (w 0x21421b3c087171a 0x7644eb89a3094e 0x6c40eb832d058a 0x169e29f85430bfa))))))) (q (q (q (q (q (q (w 0x275c48384a71345 0x85c1b381d906d2 0x21c21a84430b4e 0x14fc50684f10a86) (w 0xecc4c2851a86cf 0xd9c00586251886 0x172c3d7842b02be 0xc8450684f1086a)) (q (w 0x4c409b82e305c2 0xbac316811b0c82 0x1eac34787870066 0xa4c2fe85430a8a) (w 0x57e221845d0076 0x57c0b381010c6d 0xcc175862d0236 0x1e1c2a180870526))) (q (q (w 0x17f401d87ab0d1e 0x26c20afc9b10a8a 0x73623f845d039a 0xd9e1b4833f1071) (w 0x14c41d583ad0a0a 0x11fc0e6829517ca 0x35620e6c087086a 0x12642658447126e)) (q (w 0x1bcc1b487131082 0xb842fc84990a36 0x13c404384350066 0x1eac34787870af6) (w 0xec0af87ad039a 0x2fec14d415f8062 0x176c18882e3057e 0x351435483b30d02)))) (q (q (q (w 0xc42ee843510fe 0x73629f803b050e 0x1c3a14dc0790ef5 0x14c627982bf9806) (w 0xec14381cd135d 0x151634f870e839b 0x1e62298c1390a61 0x57c24145a78df6)) (q (w 0x57e3bf84130062 0x57c3bf84811101 0x2494369862e8827 0x120669783710dfa) (w 0x220414385310825 0x57e01d877f02be 0x2df4225874f0891 0xd42209c87f1082))) (q (q (w 0x112c2248463002e 0x21043918b7d053a 0xae434f86a510fe 0x2dba00bc287086a) (w 0x181c0f586eb0aca 0xd4621a8519088e 0x1f542bc8c870669 0x1dc410e82470d76)) (q (w 0x10ac0f58c6f0eee 0x243c1a884a71886 0xc42ee8201086a 0x19b45fd873f0636) (w 0x3b44bb813b0c36 0xfb21a8c03b01b2 0x1ddc223895f094e 0x1a9435388410e46))))) (q (q (q (q (w 0x283a2bcc4350d3e 0x15e41a888a70e06 0x25dc09d8bfb0636 0x241447a43518076) (w 0x146421583ed03d6 0xec10084350766 0xfb638c87ce83d7 0xc430785050f6d)) (q (w 0xd3467f442b8f56 0x146621a844b0892 0xea215c4f30855 0x57e0af842b1952) (w 0x732215c2710ded 0x249c24582750632 0x20a401885dd086a 0x10d43db85c30f5e))) (q (q (w 0x16d414b8c8c839b 0x1ddc4938a77097a 0x21043ea8d450d62 0xae434f87e30d4e) (w 0x140427d831b0766 0x2fec3868749039a 0x35743cc82870902 0x14dc29c8823080a)) (q (w 0x3ac3c384d7034a 0xc42ee803b086a 0x1eac273877f02be 0x1f846258540839b) (w 0x1e7c1a2844b0dd6 0xb0c10b4275886a 0x347c68e870b004e 0x139c2a18275010e)))) (q (q (q (w 0x16f414f42758596 0x57c13a4297912a 0x9d60e687ab0efe 0x13ec18d8413135d) (w 0xa7e14384350a02 0xb843f08c4b0f09 0xd142258b6d0dd6 0x135c0d285371046)) (q (w 0xb0e143843502fe 0xb0c3c382ed1921 0x1e64143829f0f6e 0x177401d81cd04ea) (w 0x139c3bf815f0062 0x134c1dd41cd8f56 0x4e43cc42758986 0x734161cd5d053f))) (q (q (w 0x35343d741cd89e6 0x2a32209c04f0b96 0x57c01889750b6a 0x25e421a879f068a) (w 0x1f543ba8ba11102 0x1be439186a71082 0x3343db87cf0e02 0xec0758787034a)) (q (w 0xa1c15f44818f56 0xec24085c70f32 0x1e7a15fc1cd0efe 0x112c19f83451a3a) (w 0x10d43e786f91082 0x1dfc0e687ab057e 0x1e7c4118734857f 0x104c0b044818f56)))))) (q (q (q (q (q (w 0x73421a829f0596 0x3ac3c381a5019a 0x46c14a879f068a 0xec3bf87ab057e) (w 0x117c1b78540852b 0x112c37587e10827 0x350a245c435068a 0x202c14b845f0382)) (q (w 0x1bd437586310fc2 0x1edc01d84350896 0x1dec17682a51a7a 0xc8409b81310f0e) (w 0x1e7c5f281a50352 0xec21a82cb0916 0x1dfc14f87b70236 0xa5415f87ab039a))) (q (q (w 0x70615f829f0b8e 0xa5601982eb0c59 0x169c2e387b70076 0x67a14bc1c10076) (w 0xa7e0ba86b10cc6 0x1a0c329809b15ee 0xb8c50686230c3a 0xcc190813705d6)) (q (w 0x1a3c3c381a30ef6 0x26e07680d90f6e 0xd2c2228a0d03d5 0x19bc5fd831b06a2) (w 0xec06c80ed0c46 0x26c61088810276 0x145422e8443019a 0x4ee01d87b70236)))) (q (q (q (w 0xc8417088ad1439 0xec3db813b0066 0x346209dc15f0062 0x4e40fb41eb8622) (w 0x7340e082970276 0xdbc1c8413b8efe 0x14143db85c30f5e 0x14dc3cc8823050e)) (q (w 0x1e1c26b81a51aba 0x57c018803b01d6 0x70627387ab0efe 0x5a0e6cd5d0f31) (w 0x7040e684fd0632 0xc409d85dd0076 0x135c58e40178586 0x73626b882c8383))) (q (q (w 0x1ebc22f836f0f3d 0xfec2ca87e11a52 0x107422485a90dd6 0x134c3c383bb01d6) (w 0x2c7424c84d70986 0x1eac3bf84350af6 0x1eb40af803b002e 0x13cc00bc0310276)) (q (w 0x33404d8c20852f 0x12644188c6b0236 0xcc19082e110ce 0x10d422e84430bfa) (w 0x1eb40af80310076 0xa5c00b85150276 0x1e646ab877f1102 0x5e00b803b0df6))))) (q (q (q (q (w 0x355c018c5051911 0x1e6401d801701ca 0x4ee24c8ae88137 0x5c04d812d0761) (w 0x6c421f40178076 0x2294124409b9262 0x6ec1a2888c82bf 0xa964458448852f)) (q (w 0x11142fd856f0dc1 0x19ec0af42bf8932 0x6ec2a5872b0e42 0x8d20afc2870a7e) (w 0x225211ac87f0faa 0x6ec1a282970b7a 0x141419383ec852f 0x1f542b786ae8587))) (q (q (w 0x1c0437c85fb0c62 0x10d44cf84610932 0x1c0431882a086a3 0x6ec1a887cf05c2) (w 0xa8460f86ae86a3 0xfb62ca856c8723 0xb0a21fc5950b61 0x7442ac42c38272)) (q (w 0x3354124435d86ba 0x1a8c3ea86770e66 0xa1c0dd853f0d3e 0x62404580888493) (w 0x112450c86ae8113 0x22e43f88410faa 0xa82222c42d18fd 0xdec1f644bd9266)))) (q (q (q (w 0x10fe20d843e87db 0x1eda2a5c9730a8d 0x152e2a585798b86 0x1c5c47a8d050a31) (w 0x1a4434c87e1113e 0x6ec07282a10ff6 0xca28cc4f1086a 0x95c14f45db85c2)) (q (w 0x1a0c32a8af511ba 0x4dc3118001153e 0xa5417582e3141a 0x1a3c27883210066) (w 0x343a000c0d901da 0x394574413780fa 0x1c9c67a8312852b 0x1bd4378828b0c62))) (q (q (w 0xd2c1a68449054a 0x10d40dd853f112a 0x20f464e429f81ca 0xc4e143831b16fa) (w 0x250a316c59d0b51 0x18de19b862f9136 0x32fa320c31b1192 0x31d409584a70df2)) (q (w 0x1fec14a808b112a 0x14fc0dd843501ca 0x1c9c5278b4a852b 0xa7415286970936) (w 0xbac17182070516 0x6ec44a834b069a 0x1ef401982078a7e 0x19cc37c872f0c8a)))))))))) (q (q (q (w 0x177421a808b06a2 0x427882950a7e 0x27ec54f8986852b 0x24ec171828b0c46) (w 0x1cac31882a10366 0x12642fd856f1696 0x22541a685dd053e 0x6ec37c8d010a7e)) (q (w 0xa7e21a808b0ce6 0xfcc25185d502e5 0xbb41a8845f0262 0x1dfc3a687870a0a) (w 0x1be41a6834b053e 0x1e7c21a808b112a 0x22e3d5853f0376 0x3ac3bf874d0f0d))) (q (q (w 0x1eac045813181ca 0x1cb2045c79f052a 0x268c4fd8623153e 0xbac171812b0242) (w 0x13c428c87fb18ea 0x6ec44a834b069a 0x293a0b9c53f086a 0x1f5435784490936)) (w 0x81c339887f1082 0x177447a87bd0072 0x10d40dd88950696 0x103c2eb0a7e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38386973832974676332453909),(7,12101392913613734584325),(10,56494056017969720086927536568496480277),(11,11342110805),(12,128450877253388956818538501),(14,8412544059460069523593),(18,8449563658843489476772),(24,572004987136319508),(25,69825498415157),(29,92914571714612),(34,1035941177416278159),(35,7969822193993922060423),(38,64987179143083960426365063),(41,1261055727171215367),(52,402906286662854293418835332236383812108292),(53,21762140573662811898560516),(60,62871559003799854209179781),(68,703177750485909449380766842897),(69,348491184375815157941035196439811869548585),(71,9445746396616225038496),(74,7563957791726800871560),(76,708130114515592900495888490500),(77,633901773380099899883975516180),(81,4422080338314117699579800034803847),(86,1153051260737888432),(93,1148541615004565708),(99,108312298430598),(115,26297162171446432800768007),(119,15717068780757343856017412),(121,25389360799403214108672004),(135,8117540287063193264261),(139,7822122132367738052740),(140,954862087519248519),(143,1261038133911388179),(152,77380587521257986995953685),(155,110511187443849),(157,8153897781426228183060),(164,117659959222405),(166,2951807851951399550984),(168,38388006895682650913603639),(175,32644797613767974375989252),(183,7047484998005965422740),(185,21103583771367923201290377869540925460),(192,465527381693864558343302455483131960115204),(195,8412530502476195242009),(197,102265387180181),(217,1387137825308483604),(220,762589200042650530363560067078),(223,1387164214124494893),(224,139103590686877),(225,881501563282706316697627066372),(226,4612077878329112715317),(230,1153060608197533853),(241,10920936384940078211079),(244,886453927976544622506294968326),(245,222105577119788),(251,2089014),(255,1035927981732978822),(258,7261914757906635710466344683380773),(259,2096643228582447126256592296281789580255843275985106690068),(264,572025877991931974),(272,37478951172067865758367772),(277,222105442885678),(280,1603336999258267693),(282,1032552009588839516148100046868),(286,1153060604975915181),(287,9298019301845659517076),(288,130855843766437),(292,93997782959226897801060393),(295,1612345298024652847),(300,9335065933273747398801),(305,93997672215712058747043860),(311,26575626284),(314,139103322218702),(328,19042574141505591390339090),(331,30528513261097222461005844),(333,62871559003799854209081360),(345,124826092322162294569361431),(346,1860056471401062422),(351,59155838735741774290433435736448770069),(353,572004987136565298),(355,101717107875892),(358,255045269985471697525504524313),(360,101717040627753),(363,4685909891718528237593),(364,167681563672652),(365,126035017979635242799349786),(389,103915929854108),(390,14093884498192760496183),(393,38387195184879868917915677),(398,314474552120465866864751771701),(405,17047216310),(406,17047216301),(407,139104060448988),(408,69827377766492),(423,11363649242107861958661),(426,8449622213886123122823),(430,125907571744901),(434,1139541011276013700),(435,60151327966379042438529044),(443,30830929165428868883472390),(449,8523409190730717003911),(451,8191327264457945718919),(456,59156893428488453847937601113900220436),(458,9445746396616224669841),(472,382836208453230614),(473,224306412503116),(475,9445872496856035664072),(481,25703202876),(483,9408852909568585629841),(488,9335065932173967360145),(490,563003285574426679),(491,887303695062114436),(492,1153060607123636412),(502,127007486189734),(505,31133160660864922755940356),(508,77379554463061318557016224),(521,12618397156832027754569),(522,3320778767723590647824),(524,77379554490087314904653984),(527,77379554490087314904318097),(529,968373436022988947),(533,4685968442362444505105),(543,1153048512093036720),(544,27204004159657838140555282),(546,9445872502354197684400),(550,139643815895095),(576,77380587431163455198527512),(577,17249050750),(581,55312082913058373505720340),(584,126035128804232467466305562),(605,29017651170518961356374044),(606,1265544484197007380),(630,193520556793941),(635,193520556703823),(651,31133566412661804285370376),(661,1139511872942481561),(662,636369190424472543453699539080),(663,1062190940680720776838831611925),(664,436896998315450418),(672,1499238),(674,228704257499186),(675,1892406),(677,15502860373),(691,38388006954235494054682697),(700,1892478),(713,1153061707843240112),(723,819708464334544949),(736,1927607717301207090),(745,1153060607526084765),(748,1153060606586691772),(749,103912372445237),(757,1711436585126035509),(770,77072747657114499395690518),(779,213856219611140),(780,1396185707164516377),(781,216055242866692),(782,218254266122244),(783,69521204585161854402232454),(784,213858904293420),(785,222652312633348),(786,224851335888900),(787,1878056575655616589),(788,15385147558008749203476),(789,3579091739243838603272),(790,1153051260939264175),(791,1445725305683034163),(792,3547445),(793,436899747228860438),(794,69827377766453),(795,572008833883799603),(798,3318031),(799,8296213658008639173179419511619590),(800,572008833749540902),(802,1612345298024325127),(805,3449113),(807,3514649),(808,3547417),(811,3318043),(812,3350811),(813,1616862093402554430),(814,38387896273771052065603622),(815,3514653),(816,3547421),(817,3383583),(818,250092300902524074245352562710),(819,3514655),(820,3547423),(824,15237433991081509568534),(826,240188175608655739887695306760),(827,3481897),(829,3547433),(830,216060075294796),(831,217707194990636),(833,222105241501740),(834,224854020571180),(835,222657145061452),(837,1480737233094692327419541605974025),(838,1396146124343336982),(839,4685909891720541544477),(841,2213848007114865426452),(842,563000536660877337),(845,2140029502323630850052),(846,1860020734655873062),(848,3449143),(851,3547447),(852,1878068121400131634),(853,3579082725450735730696),(855,107605761626495690282967060),(861,3547457),(862,56494238584414953737772551930726752262),(863,12618036865012607426579),(864,31133049957879183223218214),(865,9445746396615218012313),(866,30528992813381748808515604),(867,25390246441303524251942918),(868,3318109),(869,30830486416546749686530052),(870,2810185),(872,3449161),(873,3481929),(874,3514697),(875,572024229194088508),(877,38387453520385335926317078),(878,217709342736460),(879,391843407708160029),(880,13134568224770857803817),(881,15385039458423552778281),(886,15385147558010427047996),(887,1261048030589820948),(889,4685909894469455069254),(891,572017632124321840),(895,77379554481080115515695264),(898,1031448023216103557),(899,1783494178157273166),(900,9445746397714729664665),(901,100615582834820),(903,170430141227058),(907,3514721),(910,115767265224433358701256726),(911,6789217066326187810969),(913,3514711),(914,3449189),(915,3481957),(920,3449191),(921,3481959),(928,1765480330611507246),(929,222853690697250034379311685678),(930,140202833862860),(933,2089062),(934,9445872500153563455641),(936,6936816844380297962602180143947780),(937,170430141227061),(938,4685909891720541347860),(939,1139534415280119956),(940,9445746397716005191887),(941,1148541614803321039),(942,708130115032182807599855616017),(944,3579091736498750930966),(945,3210012724991399206932),(947,4686022485557973049373),(950,9445746397715736682656),(951,391846156621488148),(956,1013398437112283152),(960,689132662241525788),(961,8117540287063462060180),(967,1139529467276009620),(973,977365238222061640),(974,1391681012522254396),(976,13245226163519336554518),(979,139652338819167),(980,12101455965657785245703),(988,21475328055),(989,12618036868861838114889),(991,139103053717532),(992,1139540462391500853),(993,37782363340203724858834988),(994,2892057),(995,4686035998007800537158),(996,9445795929614452129967),(997,1720444885033271358),(998,1720444885033271351),(999,1540282755446382614),(1000,114860497212369227316109380),(1001,1720444882952806462),(1002,3416421),(1003,1265563178176659478),(1004,3468379737509561810952),(1005,436896997308571656),(1006,1540284404713701401),(1007,4021840609816753848364),(1008,3383639),(1009,3383607),(1010,170975736021012),(1011,2287643992258225815572),(1013,1720444885033295927),(1014,3416445),(1015,563017030140936221),(1016,4612235516962065334364),(1017,4612235513113774637133),(1018,7564052382712138514580),(1019,1261055728110739476),(1022,1265563178176757782),(1023,123709890871453),(1024,31133566403654604560826376),(1025,12655038443398636167190),(1026,1540282755446104086),(1027,1396163717401862197),(1028,12544348973408069525524),(1029,3383679),(1031,572025878327517244),(1033,31133566511758590756855830),(1034,1013428127551529110),(1035,972894630990479493),(1036,972894630990749829),(1037,1387154318519672857),(1038,119307279958088),(1039,119302649348120),(1040,119307280056392),(1041,119303454654488),(1042,990910679572979865),(1043,9445746394417134690464),(1045,25568968752),(1046,140754468774108),(1047,38387490409365485067534399),(1048,3579091739247999860758),(1049,3137889),(1050,210562987049040),(1051,1544781406935744532),(1053,101715093651496),(1054,2548021),(1055,13134536690778379984932),(1056,3416405),(1057,1148541615004688541),(1058,16980418756),(1059,436900847075950640),(1060,3579091732649252192304),(1061,562984041838952484),(1062,169878707732528),(1063,1873550777609060432),(1065,1013428677710029001),(1066,8191327264457543041159),(1067,1720444884831944759),(1068,2810177),(1069,841883854657747412419073966085),(1070,1013428676904665224),(1071,2629943),(1072,2287666510257906286612),(1073,9445746396615218036889),(1074,84122639433780),(1076,3320765255823988736044),(1077,959370087072440467),(1078,968384434159108228),(1079,140754468700221),(1080,7748722306208515335563014614532116),(1081,38387195238940657773371433),(1083,193528878342238),(1084,1153060607593193629),(1085,68916741666347340694356100),(1086,105015844151461),(1087,3416373),(1089,1153060607593390268),(1090,1153060606586618013),(1091,65289410679057909577621637),(1096,119307279974472),(1098,30528992889958886600376340),(1100,1139527816062607517),(1101,3137857),(1102,25703202864),(1103,3514709),(1104,1153060607593250925),(1105,8117288054694580748349),(1106,3383655),(1107,1720444883154198590),(1108,1153060608801546448),(1109,77380587521269540660576461),(1111,15384967400829514850324),(1112,1148557008301629628),(1113,846844077627690166491336065044),(1114,1144045712428294318),(1115,1153052360450875589),(1116,115465033918152339079282710),(1117,3210012724991399206937),(1118,37783433305389451108917273),(1119,3121509),(1120,7969952819276588228756),(1121,64987179116064012466552977),(1122,1396185707164614694),(1123,27649359932),(1124,571990141716283430),(1125,572025878327312444),(1128,270242368673054728),(1129,125908377215140),(1130,972894631259349128),(1131,1387154318989631508),(1132,3449175),(1133,3137879),(1134,21475876912),(1135,3579091732649990455304),(1136,108210298332287599078989862),(1137,3579091732649990471688),(1138,3137847),(1139,38387896201690914952200230),(1141,1711498158918287452),(1142,139100905971886),(1143,3449129),(1144,1387141674270367780),(1146,12618144956902162448454),(1147,175930383720496),(1148,13208364209366677250121),(1149,1396149973036736550),(1150,1153060607593136285),(1151,13134536697924198768681),(1152,4686022487209388245054),(1153,69827176439888),(1154,2810167),(1155,3579091739247999860806),(1156,201764276387884),(1157,846777897163399315),(1158,10920927384338698674214),(1160,1531278304836354068),(1161,4686035998005652766758),(1162,23689936956),(1163,436900847075967036),(1164,1387177408264028180),(1166,563017030140674077),(1167,279256165802983444),(1168,9445868003702574022860),(1169,563017030878871612),(1170,26297162157928486757777430),(1171,12544240884268099321929),(1174,103915996954781),(1175,153940822007828),(1176,16980418724),(1177,2531609),(1178,32644723813294625893433412),(1179,14631444681),(1180,101167217877140),(1182,66497856775238581375606917),(1183,154487894016080),(1184,11437445230550092947481),(1185,1720444882952634419),(1186,2287643984011888607240),(1188,12544222866021097775172),(1189,1771072098453726330888),(1190,3210116313280386637844),(1191,12987079838376353505309),(1192,15975263202941212065817),(1194,3394583760612538630164),(1195,1261038134985170951),(1196,2629913),(1197,279249566853939220),(1198,170427993604121),(1200,115457101795687044351639596),(1201,1261048029516038149),(1202,153940822007830),(1203,1540278906014556182),(1204,176473294159880),(1205,572025878327296055),(1207,1261037034399662085),(1208,1711436584052031539),(1209,69824827531319),(1210,210015244730455),(1211,4685909891720541560854),(1213,175925887311889),(1214,9445872475957327798357),(1215,1400667318371532822),(1216,120960574455877),(1217,279253416688271382),(1219,32644723813277031559643172),(1221,1445681871416770596),(1222,562997787881807901),(1223,30239120105480),(1224,571987391796158472),(1225,945894393560854486646461612094),(1226,1139534415213011140),(1228,2878034374362090676251),(1230,1720444882952609847),(1231,3468402264857574031380),(1232,8412562077158187901096),(1233,38387490413869084560539692),(1234,1711436585126027349),(1237,31133234447846165530722324),(1238,7969822201690503454853),(1240,100064081666133),(1241,140754467790909),(1243,140754468774076),(1244,972894630655205529),(1246,1153052361591693488),(1247,1067447680156934276),(1248,8302021240249378193558),(1249,1711436586065502237),(1250,1031425481885515909),(1251,572025877991956509),(1252,572025877991751728),(1253,7010591510958259429526),(1254,8301827554674377588872),(1255,13208332683068834390054),(1256,572024228724490262),(1258,1711437685778513980),(1262,972894627433619589),(1263,1720444885033402430),(1264,210015244755031),(1265,1135033560404377661),(1266,69827377684528),(1267,1720444885033214014),(1268,968391031027835033),(1269,170430141227046),(1270,544757996164553532609157865480),(1271,103366442524805),(1272,3136320334185749331972),(1273,102762421323924269040902169),(1274,1265562078530797588),(1275,3394583752915957219336),(1276,1032498819066746063026261762116),(1278,1787959290313760772),(1279,1261023840260128773),(1280,13208364209366676987945),(1281,16624611794786442849337348),(1282,15090697706923012333576),(1283,8412688192242478907524),(1284,945824576877196547209141010476),(1285,4686035998008270356542),(1286,572010485097603134),(1288,1396163717401862163),(1289,1396149973036507155),(1290,1585336894333083677),(1291,1585336894333083733),(1293,153937332346899),(1295,1396161518378606614),(1296,3394583749619435642900),(1297,13208332681418425950249),(1298,1720444884026662967),(1299,1589840494832894014),(1300,1531274456948449348),(1301,990910679572979869),(1302,1139529467276206237),(1303,1139529467276402889),(1304,69825498578992),(1305,1823973793681547270),(1306,1396183508611162150),(1307,1531345375045763092),(1308,1788082989398564889),(1309,1261048030589820950),(1310,1396149973036736537),(1311,1724930338490368022),(1312,13023973324872827199510),(1313,1585335794821406800),(1314,990910129817329812),(1315,208915598639163),(1316,10470006845),(1317,1720444884831576111),(1318,279256163923705876),(1319,4575283472122610548780),(1320,4575283472122811891761),(1321,14094708658021262041135),(1322,139103053660317),(1323,1639378441399271473),(1324,14020966716625669029933),(1325,1878069770868924493),(1326,1720444885033271343),(1327,1261054627659587589),(1328,841829755485587614731245502468),(1329,13209454080476299665487),(1330,1639378441399312433),(1331,1603340847884836932),(1332,14610258205025279508553),(1333,3431477246561202905094),(1334,2515249074903823188992562502352900),(1336,37480722140567033904218156),(1337,210015244501051),(1338,846844688952788766475218501639),(1340,1612345298225651719),(1342,14094897809210108289103),(1343,175930384293947),(1345,108312969494662),(1346,107599010086635118155767844),(1347,21475860539),(1348,1333088032240345093),(1349,140204712886460),(1350,7221379695507295692267161215713348),(1351,14094897809208564785231),(1352,21475229743),(1353,1720444884026376251),(1354,140204712566957),(1355,14021056788617746849869),(1356,4021840617514677665836),(1357,1837529677708247086),(1358,194065480204296),(1359,222105241526313),(1360,1761334),(1361,8412688192242479177875),(1362,238052791263291),(1363,193520556802127),(1364,1761406),(1365,2089046),(1366,1032278),(1367,4686035998008270356540),(1368,279249567927812104),(1369,153935319080968),(1370,2941239),(1371,1824027674583752780),(1372,1783495277937418316),(1373,4685896367176019271718),(1374,38386973864499874327928857),(1375,9445746397716005167305),(1376,163281637965872),(1377,1400689310483333182),(1378,1585335794821480533),(1380,1585335794821341201),(1381,1585320400853245969),(1382,1585335794821480477),(1384,117110136283270),(1385,981902929958609095),(1386,279256165937201174),(1387,553976843054014486),(1388,563003283426484249),(1389,7969961828125110313095),(1390,972888033719361671),(1391,68916741666351189388239046),(1392,626466576952123676612821041328),(1393,3800308532600855928854),(1394,972894630655205523),(1395,4685936895723636596744),(1397,4686022494356415168604),(1398,1148556458747240655),(1399,66498484090639526938181777),(1400,140754468643021),(1401,959367887847800989),(1402,69826371133488),(1403,21475221521),(1404,13209309965288424849455),(1405,13134644785966536564809),(1406,170427993702425),(1407,170429872791577),(1408,1067478469435760772),(1410,1288081174165659662),(1411,1396172513025081391),(1412,51509674068472335329081600336944316420),(1416,175930249420817),(1417,12544240884268098854917),(1418,1585320401457192977),(1419,12986944728738600427537),(1420,175930383761463),(1421,693271812246254257468029861894),(1422,139103590686940),(1423,9335065929974743072916),(1425,1153047412648550576),(1426,31133418946813199999639560),(1427,1540298698834763798),(1428,1603411766250586180),(1429,65288783476248604302254213),(1431,7969822190145161560199),(1432,68916630855267512113897604),(1433,193520556761168),(1434,572010484829126678),(1435,12618036868861838041110),(1436,1842020078028251140),(1437,33249260510085932839911446),(1440,1031445275444158665),(1441,1031448024491663561),(1442,1013430876867567764),(1443,9445872506202488479932),(1444,1153051262080065712),(1445,1603340847884836900),(1446,3579091739248268337174),(1447,563003285842878486),(1448,1711543788650594349),(1450,9445746397715736633504),(1453,1387141674270367764),(1454,120960776315013),(1455,3579051193653321211926),(1456,4686035991408918585373),(1457,1261055727976554521),(1459,21475287088),(1460,11843246591219194896409),(1461,12655038445049581330454),(1464,436899747228958775),(1465,1013430876733087897),(1466,9445746397716005183689),(1467,12617996332616565071891),(1469,1153061707440578750),(1470,1387155418031472669),(1471,1031443076219478164),(1472,1139540462392541341),(1473,1139534415280119941),(1474,2924853),(1475,4685909895569302020121),(1476,1873523836016951304),(1477,118761551667348),(1479,4611965271844411818006),(1480,68723168157718),(1481,175926021529617),(1482,572025878327255069),(1483,1720444884832075831),(1484,1396185707164639257),(1485,20871348279),(1486,2547999),(1487,423368604898246681),(1488,1396185707164639254),(1489,1261048029516054545),(1490,1950128461331185702),(1491,14314894102872073764880),(1492,1139528917520589001),(1493,1139529467276009625),(1494,1139528917520195737),(1495,9445872497402100031643),(1496,3468267139274218094614),(1497,68010268698602297154412704),(1498,8302007728900203028615),(1499,1139534415481462938),(1500,4685968444013859700798),(1501,564565947324812474808181899412),(1502,1148557008569802909),(1503,1153061706232570032),(1504,1031442526463713481),(1505,1153061706299728048),(1506,68009493665100585403318407),(1507,193520556802135),(1508,990910129817165977),(1509,1013428676904648840),(1511,1031441426146336915),(1512,65289410679057909309161607),(1513,9445746396612466040913),(1515,140204712960220),(1517,126035018141776923609833493),(1518,959367887847719065),(1519,7969880750134456926341),(1520,1441203012210237461),(1528,1837528577726980174),(1529,4686036004055785652309),(1530,1062975418221822120),(1531,4686036005155297280085),(1532,1139540462862188701),(1534,959366236768223379),(1535,15237433991081979469849),(1536,828761848849571973),(1539,31133566520765789206003734),(1540,3800466176181677662233),(1541,193522570109020),(1542,968391031363379333),(1543,959377233696465029),(1544,1261030437329993745),(1545,9335065929424987136153),(1546,1031442526463664276),(1547,4686022490505305563183),(1549,15384967400829514850329),(1550,1031445275242733716),(1553,1153060607123431581),(1555,9445746396616225054880),(1556,21475876924),(1558,9445746396616023679136),(1559,945892588104301574292467490895),(1560,1153060607928934576),(1561,9445746397715736240273),(1562,1139534415213011092),(1563,140753462198321),(1564,8301940153461960220805),(1565,1139534415078695060),(1566,68916741666347340694462600),(1567,110510112833552),(1568,905303798645293096),(1569,1837521980522930254),(1570,13134545706772720951337),(1573,12618036865013211799574),(1574,65289927187903518518485139),(1575,85770296369245),(1576,38387896242242555199545369),(1578,1711436586065559597),(1579,999917878961578119),(1580,1396185709312139302),(1581,1720444884026613847),(1582,1540281106178916377),(1583,153937466564616),(1584,193520556818509),(1585,119311306506264),(1587,59152836562759460663617828604738912300),(1588,86321931657350),(1590,15054128484548451450958),(1592,191870819483724),(1593,307037240588872628475169177628),(1596,1153060606586724533),(1597,1819630175345106985),(1598,12101501009351378804804),(1600,11363649242107862130708),(1601,67103352950413652806238343),(1602,67103352950438944727810182),(1604,423386199433093140),(1607,1031424932129742981),(1608,32989040230422),(1609,27203967239142594794635270),(1610,990909029500002437),(1611,990909029164687493),(1612,11437373172956055117849),(1613,7969822190145161552008),(1614,11437445230550093045801),(1615,7748194943148349920961368431214636),(1616,65289853400915678338285701),(1619,77379554490085665703985309),(1620,423386199433322521),(1621,224854221955118),(1622,124826276812127629019258942),(1623,269899643983905993933721870342),(1624,7933036810931807658129),(1625,972895730502082695),(1626,14610393324560448962604),(1627,107598198429891477224464425),(1628,423386198426460168),(1629,959370087072440473),(1630,4685968444013389733913),(1632,15237474523479968129046),(1633,4686035996358532849689),(1634,11363649245956354228265),(1635,12544240880419607224340),(1636,1396149973305188390),(1637,14093884496543895789647),(1638,126034243319974085320417305),(1639,12544348975607361216585),(1640,12618144960200965808201),(1641,1333121018059104264),(1642,13134536697925339521029),(1644,12987985061900783788040),(1645,210015244632123),(1646,68010268698602296885641361),(1647,143617668984422448746939432964),(1648,1787976886391980036),(1649,126035017979635242799374362),(1650,1585320400853270605),(1652,222109872152620),(1653,1612356293946564646),(1654,1540401503373287479),(1656,792310944914547797315796959249),(1657,14647097629632178044934),(1659,139103321890973),(1662,1711436586065633325),(1664,103374078441400680801665031),(1665,1783457341564633129),(1668,9335065932172960727193),(1669,14906410397526963732521),(1670,1819484489450373164),(1671,905307647540011140),(1672,1139511323186667673),(1673,4686035998007800537108),(1674,1720444882952626235),(1675,139103590449316),(1677,15385039471619370270793),(1678,1013420430231675033),(1682,114859316620739711664037924),(1684,1013420430365892761),(1685,1540278906820042759),(1686,1603338098971279396),(1689,153937466564628),(1691,1031427681043259561),(1692,140754468700333),(1693,1139542110049312945),(1695,572025877991931929),(1696,1842018978516606982),(1706,85772108210197),(1707,1499262),(1709,15033163863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748055,get4 s2748055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce4322828b0c2d 0x18c411a8733053a 0x6ec38086f90dfa 0x81c01942358a7e) (w 0xd2c1a685dd046a 0x14fc21a81bb112a 0x1b6c527417382e6 0x6cc35782e31346)) (q (w 0x126c31887d50542 0x1f3c4cf87010df2 0x10d444a834b02e6 0x13c429f81bb0bba) (w 0x5ce30987ab0002 0xc843bd827910c1 0xc43bf8d090352 0x1a6444f84490932))) (q (q (w 0x6ec3cf84350542 0x22c2ed87ab05c2 0x152c3d78d5702e6 0x1eac09887950f5a) (w 0x355c0b9808b0bb6 0x1ebc3d6879f0f2a 0x924387408b8a96 0x1ebc0458799050e)) (q (w 0x22e2a587950f5a 0x171c3db85db136d 0x8e42ab41318f2a 0x15ec3d5844517ea) (w 0xcc3db41738f3e 0x5ca103c5c70367 0x2fd2098c08b0262 0x5ce2bd89b70612)))) (q (q (q (w 0x1e1c07582ed0edd 0x22c098879902e6 0x132c2fc41318f2a 0x184c09d87aa82e7) (w 0x10d42ed857b0bf2 0x1eac30687b709e2 0x1edc00087950c26 0x1e5430987ab0c1a)) (q (w 0x63c5808b0262 0x1af2045c36f10e5 0x1b5444f8c7d0f52 0x151a098c345086a) (w 0x19fc54f890d03b6 0x1f84680861d0c46 0x3b415f89270dd6 0x19e421a829701b2))) (q (q (w 0xb840df8cb70f5e 0x23fc2de829905c6 0x4c434c83450e52 0x1b3463e413b8376) (w 0x17fc4b0858d0302 0x4ec30687b709e2 0x32dc2de85b5037e 0x1dd434c872911fe)) (q (w 0x36407683450262 0x1512098c435052e 0xa1c1a282e10dc6 0x1cac353870e8277) (w 0x4ec2fd856f0dc2 0xd142e58799050e 0x4c43d584d70c26 0x10d414b80eb0f0e))))) (q (q (q (q (w 0x117c5e983968277 0x1c8439487e10daa 0x4ec3d7836f196e 0x1eac30984d7034a) (w 0x3ac3bf87870262 0x10d41a2829701ca 0x4c44db87ac8263 0xb8410387aa8277)) (q (w 0x43ca878b0276 0x4ee3d587950b4e 0x9c1b184df0bf1 0x2fd42aa85570612) (w 0x1e1c2bd838f0886 0x1e2c09887ad0d1e 0x4ec30687b70f2a 0x1eb209dc0010f56))) (q (q (w 0x4ec3098131039a 0x6fe00087950f16 0x1eb42bd84350135 0x1e1c07586130262) (w 0x1e2c09d81bf0f2a 0x241423040018002 0x4c61438b7c8137 0x14da09dcbff0c8d)) (q (w 0x40449e40bb8176 0x736317891e837f 0xf5a103c06d0011 0x11b45c140218042) (w 0x8e63098c30846b 0x1112124c6130e99 0x8bc53842958c26 0xa6621d8c5c852f)))) (q (q (q (w 0x2b8214ec1250761 0x4b44aa429f852a 0xcfc1b483a2854b 0x16a469d85f4857f) (w 0x1b02184c295085a 0x18c0aa43518632 0x1dfc01887b6872f 0xec600b80008063)) (q (w 0x10d469483671a39 0x34443aa878686cf 0x1eac01887b70762 0x1cc1d543d78f32) (w 0x117c0048369088b 0x2eec3f080f7020e 0x267c224811b0dd6 0xafc22544cb886a))) (q (q (w 0x1acc3f0884108be 0x1dec13c83330d62 0x34242fb81a905c2 0xec421a84cb0932) (w 0x1e2c23f842d0c26 0xb24282832106ce 0x1e643db85430062 0x26da15fc3d70762)) (q (w 0x15ec2d4826111da 0x10b415f87ad052a 0xafe1eb86130762 0x1e643db85050915) (w 0x272a1b3c2bf0f3e 0x10742ce85af10fa 0x130c1b183bb0ab6 0x23b417f882d09a6)))))) (q (q (q (q (q (w 0xb24647870b136e 0xd9c3d6857b0062 0xec42218613057e 0xc622683d70f32) (w 0x17642d4859711d9 0x15540e88363084e 0xafe2bd86130aae 0x267a1b1cab50ad5)) (q (w 0x1e6409c860d12fa 0xd9e1d880310b8e 0xa34139820300d1 0x1c3c1998a1103be) (w 0xd34644831913d6 0x2a2c58e82e10f5a 0x1eac4cf844b0932 0x1c0433d86a70d76))) (q (q (w 0x4e423086f91082 0x10d401885c70f32 0x28dc299406986ce 0x210432787f71046) (w 0x10b44f5869f0d4a 0x1ebc0f084f30f56 0x1e7c03484e70b86 0x171c3cc860d086a)) (q (w 0x7841a840698062 0xd9e2e187af06de 0x171c3cc843500d2 0x5c3c540318062) (w 0x216423340318062 0xe9413c83690666 0xb840d480270ef6 0x41c4f789ad0556)))) (q (q (q (w 0x1a6164878b00fa 0xfb421f825b03f1 0x2dc200827480fb 0x20c0d48c3307a2) (w 0x184c13582790ef6 0x309c05d43b1885a 0x9d428884188177 0x183c3cf84810176)) (q (w 0x57415640bb8f56 0x14fc4c381b1054e 0x15bc2e187af03c2 0x1dec13c860f0bea) (w 0x73419b415d8352 0xc03e83ba839b 0xb342de892480fb 0x345411042cd825a))) (q (q (w 0xcec19b826d04e6 0x14bc35c87750642 0x17743bf80e501be 0xf46278878b0062) (w 0x188c1908a731a15 0x20c435d880b0072 0xb8438d87110de6 0x3a406b894f0956)) (q (w 0xb2468887870552 0x13c401880cd086a 0x1edc1e880011362 0xe9a1e8c78b0f56) (w 0xbfc4d043a7809e 0x1f45a587ae87af 0x1e7c0d881d50faa 0x201430282ad0df2))))) (q (q (q (q (w 0x15bc29884f30272 0x22144be85d30bea 0xc4066860d152a 0x418387990f5a) (w 0x2dc203ec3d10b8e 0x1e6403e87870956 0x1f61e884350b8e 0x138412e84930c15)) (q (w 0x20b42bd8c790b56 0x26dc476859b177a 0xdbc1a8443f8c1a 0x1ebc0f0843f0f3e) (w 0x110c2e387990b86 0x1dc0b14351886a 0x1e2c1a8807c887f 0x1f63d583d10002))) (q (q (w 0x316202bc05701cd 0x26e28281390136 0x39e0008cf700f9 0x1814332850314d5) (w 0xd1402b81390632 0x1e1c3d6878b086a 0xc407385c70f32 0x78428186ca80af)) (q (w 0x27ac230846303be 0xccc35887e30fc2 0x2ec0ae831905c2 0x1e7c41081390762) (w 0x1f428a843500ae 0x3a406f87ad0f16 0x171c3cc878701ae 0xc40738d550002)))) (q (q (q (w 0x2a3429f87ae80af 0x1be42e588410faa 0x199409c87990826 0x20841a285050642) (w 0x1eb403e8515086a 0xc40738d550f0e 0x1a20aec0570f6e 0x24e45dd81d50236)) (q (w 0xcca034c2c90556 0x1aec33f835185e2 0x77c0ed87010c3a 0x4e404d828d08c2) (w 0xc8403487990586 0x1e7c21683b10a0a 0x1e2c03e80cd086a 0x35c0748d550002))) (q (q (w 0x1edc01880e70f0e 0x59a034c15d00ae 0x4e43cc82c9003a 0x141419086650236) (w 0x1eb4066815d00d2 0x39c6aa87870002 0x184c02b87b70062 0x49c4e8401d80fa)) (q (w 0x135c43c879480af 0xc43bf8d5501ca 0x974305406980fa 0x144420e85990b5e) (w 0x2f5c2fa827511da 0xc243cf40d78af6 0x10742d740e78af6 0xccc58e826b04ea))))))) (q (q (q (q (q (q (w 0x15ec16482a905c2 0x1e640f0809a81d3 0x1dd44c9858701d2 0x1bf439186bb0e66) (w 0x1ebc1b787bb0e02 0xc84073838f057e 0x110c06b87b70a0a 0x1f401880cd086a)) (q (w 0x4034801d0f16 0x29d2000c07d0c26 0x1ad43f187e10c96 0x2b0c583401d8d62) (w 0x2018c31b0b16 0x23b42fb4001802e 0x1a61768032802f 0x1ff203ec3210399))) (q (q (w 0xa5a04dcd33024e 0xa843578cd905c6 0x21fc3ea86d30e36 0x1924326865104da) (w 0x19c0dd81551296 0x17fc53e882e81af 0x1c6c3bb8c610fa6 0x1f541c840e78b6e)) (q (w 0x53a074c1bb10fe 0x57621e81210ffa 0x21120e6c7d7029d 0x1f140a741df86b2) (w 0xafe27981270a3e 0xb0e4ba8505164d 0xc2626384d90775 0x1eda12ec25d0451)))) (q (q (q (w 0x133c2fb43919852 0xf4600087a30763 0x104e17282f10d05 0x22ea226c42f0759) (w 0x202c16144638632 0xd7c1dd44678fc2 0x1541b887d88903 0x229c18f818086e3)) (q (w 0x101c3a8843b18b6 0x122e24384548303 0xdc20c0c4f10301 0x1c8c16143718256) (w 0x2e8435387770d4a 0x132e2a38795025a 0xcf419b8315153d 0x137e1438afc89b3))) (q (q (w 0x1182265c4cb0af1 0x13ee27d84e18876 0x3c630b864301e1 0x318428f8a1514d1) (w 0x14c6265877e8a33 0x309c1db84270775 0x11ec26788630a7a 0x201c2a345458c26)) (q (w 0xbb419b86b10fc6 0x6943db87870642 0x26022a5c5310a8a 0x3a607486e3019a) (w 0x1eaa2adc6851535 0x6e22a5c7950a96 0x152c3d141b98052 0x2134662454b8002))))) (q (q (q (q (w 0xbb43df85f68ad7 0x131c229459985c2 0x16ae0f086708b4f 0x16be066878f0f0d) (w 0x26c324887f1035 0x2d6a04dc0dd16c6 0x22ca2e9c14f1266 0x1924323887f0fc2)) (q (w 0x4e42d545d9829e 0x27c31e8a9e8b57 0x11940b883ef006a 0x1c8c13c819d0342) (w 0x1ac435283330cce 0x4e40f085ab13d6 0x1f8467640358632 0xd43a543ef8fc6))) (q (q (w 0x13cc17088ed048a 0x1e643c58c230f0e 0xbc448445ab8b8e 0x5c412b80350b22) (w 0x199c500819d0342 0x27ac35186a50e66 0x1d2c18c813903c2 0xf644db83e10f5a)) (q (w 0x1e1c279878b0b56 0x171c3cc85fd1846 0x1dec031879e806b 0xa3c05f8b9e8b23) (w 0x18c45448c80817f 0x57c5a5872b0cf6 0x57e0f082870376 0x1f8466285bf11e9)))) (q (q (q (w 0x16ae39587210c62 0xa1c0af89b31989 0x37425e815482bf 0x16ec1b144bd85da) (w 0x16fc15dc9250576 0x133c07442cd859a 0xa82074c4cf10de 0x19c62f4363970a)) (q (w 0x7844e745db8f3e 0x1f8c4a087ae8beb 0x17fe2678b728bf7 0x9fc03780a10165) (w 0x6f41a4854c8143 0x174e09685d28c0b 0xb32305c0dd16b5 0x183e0f082cd825a))) (q (q (w 0x185e0f0836f0599 0x1e7a317c0c50229 0x191c62f463d8c2e 0x4ec699464397fe) (w 0x18c40af413b8632 0x16fc625415f8e6e 0x190a322c1390e1e 0x32e2321c31b0a0a)) (q (w 0x101c1d946538a0a 0x1a1c54f4655881a 0x31ec12284128ccb 0x126424f8687002e) (w 0x147c28d8c61080e 0x19c62098c7a8cdb 0x19ce20684af0a41 0xc5c33cc26d0675)))))) (q (q (q (q (q (w 0x294410643178ce2 0x6f402f8551073a 0x1a1c1a187a90c46 0x200c38e88b880bf) (w 0x11121cec3270272 0x14fc531444588fa 0x1a063888bc68ce3 0xd6c64b468f87de)) (q (w 0x19e618f86788d2f 0xe92357c27f0451 0x11f422946bd8106 0x11f45bf46c186b2) (w 0x1b3608584588d97 0x27fa367cc71097d 0x16c4b746d580b6 0x1f84617851e8db3))) (q (q (w 0x9cc19e46db9016 0x12bc536433d85e2 0xca430346e1893e 0x19f412887408653) (w 0x189233ec8f9139e 0x22e2371c0e101a2 0x1eea372c7e11016 0x1f844ba85050b6e)) (q (w 0x11e451746e99016 0x1c0e0d485348df7 0xe8a387ca330825 0x312a021c3ad0086) (w 0xdd42324719943e 0x10f45bb412b8256 0x1c760d38cdc887b 0x188a394c4cf1639)))) (q (q (q (w 0x5a396ca3312c6 0x57c2fa4227844e 0x1eb43c587af0f2a 0x22c241415f8f3e) (w 0x1eac3cf878b0f5e 0x16642d5408b82be 0xc7c14b415f86de 0xbb448b8847062a)) (q (w 0x17cc24c84dd0f0e 0x15345a583430ade 0x13cc2e387b702be 0x6ec29f87990bba) (w 0x1c820afc78b0f5e 0x41422c42978dd2 0xcfc034878709ba 0x18343db82970a9a))) (q (q (w 0x1e5429f81bb02be 0x1e7c3d6878b0f5e 0x1a22045c08b0f56 0x194a0afc27b0c42) (w 0x12f42d7429780ce 0x121c0dd806701ae 0x11742ee87ad0f16 0x1e7c3d5808b0efe)) (q (w 0x10ec24f890681af 0x36e06d8b390766 0x1e443c68c090f11 0x22c06b87930efa) (w 0x9e40328b888117 0x1eb43bd81bb01d2 0x6a43c580d78c26 0xd0e045877f0a8a))))) (q (q (q (q (w 0x1eb407486490bb5 0xd0c04586130f16 0x30da045c7950f3e 0xc242f888470b3a) (w 0x27bc1708c970932 0xf5c5ee8a830452 0xb2400280031802 0x13c443987991662)) (q (w 0x1eac3bf80350f6e 0x16045878b06de 0x1f8440586050301 0x55432486470faa) (w 0x10343ec812101b6 0x13cc3db88e3080e 0x19c30787990b8e 0x1eb43c587870a7e))) (q (q (w 0x22c611836f0f56 0x17bc22c4005800a 0xb245ee82a9004e 0x1dfa06dc10b1662) (w 0x21cc3cc80db1812 0x18343d5878b0f6e 0x1ebc002836f0116 0x31445b58b26800b)) (q (w 0x21a206dc4f1025a 0x143cf40e9862a 0x22c2ff877e800b 0x194c3db4005800a) (w 0x19c31e87990b8e 0x1ebc1b7878b000a 0x166401940058f3e 0x142e187b70f2a)))) (q (q (q (w 0x1aec43783368117 0x334a090c31b0e36 0x23bc47a8a090726 0x39c20387e11016) (w 0x318435886b50d76 0x4843368a150a3e 0x39e2788017048a 0x4cc18b88a700bd)) (q (w 0x19ec3ea880b0da2 0x1c4438a8a410d76 0x146c1f0871b0e26 0xc6c07384990612) (w 0x13c461187870bba 0x157c01a87b70a8e 0x14045878b0f5a 0x1e6201ac7ab0f3e))) (q (q (w 0x13c400285cb073a 0x17e2098336800b 0xd430680050f6d 0x35c3ca40058f56) (w 0x1e2c2a281a90bfe 0x22e6ab8798806b 0xf4417087b91852 0x1e2c2ed864f0d72)) (q (w 0x143cf80350efe 0x35e282839c806b 0x1600286130069 0x248a01ac6df0f31) (w 0x16fc44a40e785de 0x4860dd83450d8a 0x39a099c1131389 0xc8430340e78642)))))))) (q (q (q (q (q (q (q (w 0xc5e46b84488303 0x3c21a1c1db19bd 0x187436e8707094a 0x2361e5808c81e3) (w 0xc9619281e50cb9 0x32416f818d02f5 0x11ac003838a8193 0x17dc16f80c902f6)) (q (w 0x14dc5d78bb68193 0x1724064417b8986 0x2edc26185370772 0x10b400087a502f6) (w 0x62a064c4c30a66 0x130c3ab849705be 0x130c29b85f70f46 0xd1453340c98192))) (q (q (w 0x11cc286841882f7 0x636286841e8317 0x113a064c5090191 0x194407181550022) (w 0xe2e38988410e36 0x53a1c9c2f90c15 0xb32006c153001a 0x23421cec1e706ea)) (q (w 0x27aa1e5c27305e6 0xac0178b05173a 0x54c56280f3005f 0x191c38880bf001a) (w 0x4b427983ef0276 0x2d44523867e87a3 0x10c414180b887af 0x5540168a608833)))) (q (q (q (w 0xeca20fcb13029e 0x444f84483893a 0x5542278449005a 0x9c420a4011829e) (w 0x12f60888b44805b 0xb8417a87810551 0x2b0410645338526 0x238a106c27900ca)) (q (w 0x16ec66345998822 0x13545d945ab8242 0x17d606c8cf28b5f 0x2a4a2ffc4cd0dfd) (w 0x3942d546058646 0x116e268845a8b57 0x182e28484c10a6d 0x152225ec4d10979))) (q (q (w 0xa1c5c7460f9142 0xae402a8a028c7b 0x1a840a9800d1426 0x38c31146538c96) (w 0x11b4229465d81a6 0x126456884588cdb 0x116e23d845a8d13 0x1a8654f81eb0675)) (q (w 0x186a36fc10908ad 0x3264079461b81a2 0x93c57c46ff9422 0x1fb4692424f8a7e) (w 0x1c5638d87130c62 0x21043ea883f088d 0x103425685208e5f 0x23c449981528e6b))))) (q (q (q (q (w 0xdbc15d4739825a 0x101c3b042bb83c2 0xffc235474189de 0x133404743ff87f6) (w 0x37417c82a0811f 0xdde1f583768e93 0x183a1f5c7a70a35 0x306c22582e10b76)) (q (w 0x1b7a225c8410faa 0x132422a460f86b6 0x116e082845a8dbf 0x247a3a6c0ff08a9) (w 0x18023a7c28701ba 0x202c07887cd07e2 0x1ac400980d5006e 0x212c48f8ad50972))) (q (q (w 0xa1c464896b066e 0xbd418d874f0b9e 0xc6c143891e81ab 0x1d3e268845481e3) (w 0x2a422c9c6110b25 0x101c3438869153e 0x2d4429084ed081a 0x1fb435c871b148e)) (q (w 0x12a4324864f0ca2 0x178c62a85768ea3 0x101c36e8ccf0ba2 0x210439d84a9081a) (w 0x9bc19d45778fda 0x148438d86bb16a2 0x1fb45238a9f0aee 0x13b432a426f8952)))) (q (q (q (w 0x189413787130a42 0x297c51d81230c46 0x12a43a88a391436 0x15de2788aae84df) (w 0x1264258878108a9 0x239462c45d18886 0xfd61fa846a8cab 0x280239dc267014d)) (q (w 0x56c40a465b8cb6 0x1c940bd418b8316 0xc8446547258eca 0x1d5656b89228ea3) (w 0x27921cac1a90729 0x290428e476584f2 0x1a065ff86808edf 0x1a9c0f08a350cb5))) (q (q (w 0x45232dca010e6e 0x1cc447041158006 0xa341a1477d8d4e 0x1ddc3be87728687) (w 0x1094591477d8c02 0x100e201873a8f03 0x1cee02e80550c39 0x16862fc85a10bed)) (q (w 0x147a0c0c4f90301 0x2b4c23545f789f2 0x1e261a089488f0b 0x30624780c10881) (w 0x16243dd8ce10db9 0x4244ee444189e2 0xcbe580832e891f 0x125a08ac0070229)))))) (q (q (q (q (q (w 0x2bc2063c453018e 0x101c27b44978c1a 0x1e3618d8b9289ef 0x25a3c7cc6308a9) (w 0x2de05980b70346 0x1b6a30dc0e10c35 0x8ec12e46db89e2 0x29e4220423b85ba)) (q (w 0x1eec23283490876 0x23643988afb0a9a 0x13c43b887730faa 0x9762b3836f0a7e) (w 0x10ec2208349001d 0x23e42328afb006e 0xdbc12e89cf0f76 0x23643b887d509e2))) (q (q (w 0x14fc3b987310da2 0x1c5c562881e801f 0x3e00784f10eea 0x9760e783050559) (w 0x237216ec89d0c01 0x12042aa434992d2 0x1e8c00087a48883 0x1b54029861c8a9b)) (q (w 0xf1e0d383c68c03 0x17923c8c73510d1 0x8be1798335045e 0x1e4e26084cd0775) (w 0x10d4096897f0579 0x23611b808c8f4f 0x9620dfc1a3037d 0x11e4429425989ae)))) (q (q (q (w 0x2ee41180ba8f53 0x1cba3a0c36b0e81 0xefc639472f868a 0x1a062798680877f) (w 0x112a016c02d0e85 0x97c053444b81ca 0xeaa053c0b90162 0x10b42c940b188fe)) (q (w 0xe9e19f83a684bf 0x30a22c9c8b71241 0x33923a1c9e11136 0x350408f47bb881a) (w 0x281402e80550c4a 0xb5416982b88f7b 0xb5618d877c85a7 0x2e5a3dfc613168d))) (q (q (w 0x11521e1c31b0786 0xddc23047c581fa 0x118619086d686ef 0x19223acc50d0eb1) (w 0x20dc62547d38896 0x10d466347d7886a 0xe8c1e98ade8fd3 0x1bd42de89508ff3)) (q (w 0x3940dd85ab0242 0xfe61fc8bca8243 0x2d0a2d5c5af15a5 0x1c6c36d45af8982) (w 0x10623fdc6470ca2 0x99c05944198126 0x1ff613c8ab084cf 0x81a403c6511471))))) (q (q (q (q (w 0xdfc658407780ee 0x50c09f800886ff 0x20462608b72901b 0x112421b84391925) (w 0x11dc5e84437889e 0x19c31544398286 0x206e082816a8c57 0xf7612183dd0b09)) (q (w 0x2afa410c4f114b9 0x13c466148298c22 0xb9c1468ad4905f 0x76096801c906f) (w 0x1f8c3f089670571 0xa0e14186ae9073 0x1a0a357c3fb1241 0x13e4480483f8cba))) (q (q (w 0x2a943bb484b8642 0x33f2426ca0910d2 0x20ae17982731056 0x2082428c89b0cf1) (w 0x1b6a410c6791136 0x1b6e35886b90e2e 0x288a0dac1b50795 0xaec2de85bf0f42)) (q (w 0xf2e3de83b28577 0xdae203836b11c5 0x10ec48347a1909a 0x48c6a0443b89d2) (w 0x1b7439d815502a6 0x147a426ca1b0766 0x13dc4264853880e 0x10fa27bc4ed0f76)))) (q (q (q (w 0x49c232443f8202 0x90e12189be88cb 0x1122d5c4730b55 0x184c454404587fa) (w 0x1446288876c87fb 0xb6a305c46d0c15 0xb6e2eb828d0646 0x2b52191c6131155)) (q (w 0x1db65b584f1100a 0x2f721a1c28f0685 0x3c3e548058592 0x11262548448909b) (w 0x156a42cc9fd1571 0xe434d48619346 0x240417b82e904aa 0x2fdc41880d901da))) (q (q (w 0x344c37985cf0aee 0xe6254843509e2 0x13c441885b71201 0x3b6266878281b3) (w 0xe8a12ac47f0216 0x2a9c20f42e986fa 0x10401f82c485ef 0x3b623c80ec86fb)) (q (w 0x1b3a20fc01b0011 0x8ac26c46f398c2 0x1c5428d44d98cf2 0x39e2e780e68e2b) (w 0x18023c1c4351a7d 0x10a429e4867887a 0x21ce17986848853 0x20843f9849d0f41))))))) (q (q (q (q (q (q (w 0x1e8627885cf0aee 0xfe20c3c1870f29 0xbbc3a143f9885a 0x16541c2856c9043) (w 0x21d61438918870b 0x1b1243cc0ff0559 0x14c2362c2870376 0x13a427045318526)) (q (w 0x132e14984ca89c3 0x193c3f686b914b1 0x20da43ec2f30c92 0x4e464843118622) (w 0x25dc00a8808906f 0x5443b882ef1082 0x562548435061a 0xaf2404c80b0f99))) (q (q (w 0x319a1a1c2b90686 0xaa43ca48818462 0x222641c86b08553 0x191a445c31b01b1) (w 0x222a446cba31072 0x69c214488b825a 0x255c52f869a8853 0x194453f86791426)) (q (w 0x1a6e18d86bb0d4e 0x2d32447c7e30685 0x53a274c4e9093e 0x289c28d489397c2) (w 0xbde25582f6912b 0x247a44bc58d1771 0x29042fb489b85c6 0x17de09284f9064e)))) (q (q (q (w 0x22863bb86a71731 0xe5a31ec31b0c79 0x2d22454c0e50c92 0x22d413082230b0a) (w 0x16162168adf1242 0x43a214c4d50851 0x120422948ab89ba 0x22b635388fa8903)) (q (w 0x2302450c8a11449 0x1a243ca48b3820a 0x22d64f787948d13 0x20fe0f281e7107d) (w 0xe4e51e883d0725 0x1e5225ec4bd0f29 0x109c19141118222 0x10ee24e843a8647))) (q (q (w 0x1e5241ec4ef10a5 0x32b446341038206 0x1e264208788916f 0x1e52181c3030f29) (w 0xa9c3ca41c7838e 0xaae1558794854f 0x1e52085c10b0f29 0xabc3ca42ad855a)) (q (w 0x4360868794855f 0x1e5207dc0fb0f29 0x3fc3ca40f781ee 0x41e083879481ff) (w 0x1e52089c1130f29 0xb243ca41c98392 0xbf617e87948593 0x1e5217fc2ff0f29))))) (q (q (q (q (w 0x73c3ca41cb8396 0x7460e88794839f 0x74a167c293059d 0xa4c0eb41d38526) (w 0xa8e151879483af 0x1e52183c3070f29 0x20943ca4305860a 0x22e64968794904b)) (q (w 0x1e5245dc9b90f29 0x8f43ca48c193d2 0x231e49c8794847b 0x1e5211fc23f0f29) (w 0x28b43ca48cb91da 0x233e4fc8794919b 0x1e52468caa30f29 0x2bcc3ca48199032))) (q (q (w 0x23865b9879491af 0x1e52211c4230f29 0x2ff43ca48e39826 0x23a6606879491cb) (w 0x1e52476cc0f0f29 0x31343ca48ef9792 0x23ce595879491e3 0x46247acc230f29)) (q (w 0xa4c18541198526 0x23e668887948617 0x1e5247dccf70f29 0x34dc3ca416f82de) (w 0x1c7e38f879491ff 0x1e52012c0250f29 0x22643ca49019216 0x14ae29587949133)))) (q (q (q (w 0x152a1aec35d0f29 0x89c3ca454b8526 0x5e00b8794844f 0x18ba299c5330f29) (w 0x32ec3ca462f8526 0x1d363a68794920f 0x1e52366c6cd0f29 0x21ac3ca490995ca)) (q (w 0x97612e879490d7 0x452485cad10f29 0x4cc3ca41158526 0xa4e40887948267) (w 0x1e52402c8050f29 0x1a5c3ca481190f2 0x95612a87948d2f 0x2e423caca2b0f29))) (q (q (w 0x26c43db48798272 0x16cc1e6855c921b 0x173c45e490f8afa 0x6c417082ac917b) (w 0xbf415645e98bd2 0x5f624a817c85fb 0x125607582f90ec5 0x1d3a240c46d0901)) (q (w 0x1bbc3cf474f88f6 0x1d8e17388728ddf 0xeea439c2871179 0xf1a45ec493079e) (w 0x219a48cc50b098a 0x1ac435a87e10c96 0xcdc19e8ce890cf 0x13c434386dd10ce)))))) (q (q (q (q (q (w 0x57248dc4af093e 0x19fc029861d1466 0x19e436a831519d2 0x1b6c3fd8337067a) (w 0x282248dc4f11236 0x202c38d8a1518c2 0xcf432386510ff6 0x33c0ae491f8cf2)) (q (w 0x1054338874a819f 0x14170838f12f6 0x8045eb8a8b0f5a 0x126424f845d0a9a) (w 0x1ed428d851f18c2 0x229438d87b7159a 0x18043238651123e 0xb0a0aec0cf10ce))) (q (q (w 0xb0e40587e10236 0xeea338c07d0f6d 0x2d743178815018e 0x32ca063c7a908e6) (w 0x27041dd486788e6 0x247e1c08473102a 0x10b429a88670355 0x2448f846908e6)) (q (w 0x11a63d4847316ba 0x20541dd8509018d 0x11cc003874d018a 0x247a063c4690f52) (w 0x325407c80090286 0xfc42e44698f52 0x11cc1c0891f007f 0x11cc08780090f52)))) (q (q (q (w 0x115423480c701fa 0xc9c1c940c788e6 0x1e643c387b70f6a 0x95c4cc410f8efe) (w 0x3045d881a10c12 0xc9c2e785730ae2 0x1f542f4854e8183 0x30435442578fda)) (q (w 0x173c64f40c18b9e 0x1f94060828d0727 0x1a9435386670eee 0x205408d83e108ba) (w 0x15c42b983270a7e 0x21a427f84908183 0x16fc14681e51332 0x15c406082b90c32))) (q (q (w 0xf8422182570ae6 0x46c22b833f021e 0x4fc3bf84730932 0x1eb429f84d10f0e) (w 0x1ed42e780c5182a 0x1edc40a8327099e 0x13041dd87990b8a 0x30606384cd0b9a)) (q (w 0x304324896510b9 0x1dfc08d8ad308e6 0x13041dd8815027e 0x25aa060c0c7099a) (w 0x1ecc3cb87b113c6 0x134426784990182 0x31c2e485c50b9a 0xe9462b841e8183))))) (q (q (q (q (w 0xfc0a240c588a2 0x11cc1bc88150182 0x205c004403f8b9a 0xfc1c38379018a) (w 0x30406384730a1a 0xfe0638793085a 0x30626184d315a5 0x229415b85bd1445)) (q (w 0x4e42798c06818b 0x8d41b28994818f 0x1ed2087c03f0f7e 0x56c15541458002) (w 0x210418b415b88d6 0x1394613425790fe 0x14f218bc3b50772 0x1cba1b2c82704ea))) (q (q (w 0x107e1a287d5150a 0x1cc23b814302c5 0x2e84169822088a3 0xc6c35d86a7066e) (w 0xa1c1768ad485a7 0x2b542dc83c288d3 0x24dc1d644918636 0x13363998cea8987)) (q (w 0x3a216ac1e105a9 0x3a619b8679067a 0x5aa266c4cd0d45 0x41436544e58206) (w 0xbe425886288bd3 0x1824279884e8c13 0x18263d587870f6a 0x22314cd0f0759)))) (q (q (q (w 0x1a8e23e860f179e 0xe043d280cd0c11 0x1cc1dd83a9098e 0x2dfc2f488bb0d46) (w 0x1b041e784050932 0x183c314841b085a 0xe061ac8bcf08fa 0x1106271857b0881)) (q (w 0xbe439c85770115 0x1ed43d587870f4a 0xe0446981b10efe 0x18bc235842d009e) (w 0x124c2638b7f0036 0xf3c216841b0882 0xe041ac83a90746 0x169c220408b8932))) (q (q (w 0xe8e5e083591752 0x74a1d4c01b16fd 0x21cc3db43cf841e 0x1ed43d587870f32) (w 0xe042e685c50efe 0xe8e01f83a3007e 0x16b43b5856f0bd5 0x74c3a4820f0c62)) (q (w 0xe7c1d483fb0482 0x12641ac861f071a 0xe043bf83a30116 0x74e3da81b10f0e) (w 0x1e4c3d585770af1 0x1ed417c81d306f6 0x1e943c3808b0932 0xf3c2d641d38746))))))))) (q (q (q (q (q (q (q (q (w 0x8c1fd861f0482 0x15ec18484cb126e 0xd640e985a716fe 0x1e941c0877f0116) (w 0x8e1ac85590746 0xe04011811516fd 0xba2011c35908a6 0x22045c3bb0836)) (q (w 0x13240458b7f01fa 0xd640118b4109b6 0x3f41d484c281fb 0xd640118b410992) (w 0x8c48480088047 0x109402140fd86b2 0xd741ac80fd0116 0x24fc608408b8046))) (q (q (w 0x1eac3bd878b0efe 0x101421888d30396 0x114c06684990086 0x22c2d7800916fe) (w 0xd64011890906ba 0x12c41e840238702 0x1da438b8bc68117 0x173c27887f081fb)) (q (w 0x12643d281159aae 0x74e23784790f56 0x1e942aa856f0229 0x11e43d5835908de) (w 0x44460e41158046 0x1eac08a84b10f0e 0x15542b781d308f2 0x1a3a08ac3590046)))) (q (q (q (w 0x4543cc881f0116 0x11e43d5846f0f4a 0x22e1c784430046 0x232a08ac1e10e95) (w 0x1ed20e9c5ef0c5a 0xd64045820f908a 0x15bc07e85ea8117 0x11e43d583590aba)) (q (w 0x1ed424c846f0f4a 0x3f6045802303be 0x6c417784f30e29 0x12640ef87b501fa) (w 0x11bc3d284790f56 0x1e9207ec08b0046 0x1eac23781df89e6 0x1762120c02308f2))) (q (q (w 0x307406682e9824e 0x3f423787a50482 0x110c04582ef103e 0xd64107838f0046) (w 0x78418c89828047 0x13fc28384ba8117 0x83e3088b7a81fb 0x29ca0e7c1cf0559)) (q (w 0x4e4234424189f2 0x3941cb43598632 0x1b40a1816086bb 0xe5e23a870280db) (w 0x2a643ef83f119b5 0x13fc28383b2873f 0x292c1238cea8747 0xf3e3098b748753))))) (q (q (q (q (w 0x5121e8c9c70289 0x2da458c43fb931a 0x113c1de8010884b 0x5600a81448023) (w 0x11062da8b290bf1 0x12dc21a80df0549 0x134c44142a5828a 0x1e7c59b87a4889f)) (q (w 0x124e2a2854c88d3 0x153225dc5090775 0x35c3db43b18762 0xec630983b08987) (w 0x1f8c2e186450f5d 0x14042c744cb8fc2 0xc6c15a84910e32 0x232c12284cb0f6e))) (q (q (w 0x1f843f1812d05c2 0x192c3fb8a330e8e 0x1ee435886b5003a 0x22243dc449185c2) (w 0x1dfa269c3190997 0xec418387870922 0x42c3ab43b18f4a 0x41d887a308f6)) (q (w 0x1d6c1dd40018f4a 0xedc26184cf092e 0x118a1d8c38f0c26 0x1dfc26188b105c2) (w 0x43d283b108f6 0x20c00240018a9a 0x224442a40058102 0xec60a1845d0f3e)))) (q (q (q (w 0xede09283270fcd 0x124636c862309b1 0x1e2a00dc01b08ad 0x1943fe445791fe) (w 0x1ed425487a2892f 0x21043f687d089b3 0x63623a818c89c7 0xc7621a82ef0639)) (q (w 0x194433d81e30921 0xd3442c41e38d76 0x67a27fca4d0696 0x1dda280c507013a) (w 0x28fc30145558cd2 0x15e60d488628ab3 0x1e2a1d2c9370749 0x72c3c5421b8436))) (q (q (w 0x169e07b82aa8397 0x11dc21c88f10011 0x16be07b82a88873 0x1e2a04cc6690131) (w 0x4143a7407180e2 0x85e10b878a8bd3 0xff21f8c3f10ab5 0x184c22743fd885a)) (q (w 0x17ae21886bc889f 0x112a301c59f0b51 0xfdc45e444b868a 0x18263e3814487ef) (w 0x51221fc1a3087d 0x11e42ff460f9a26 0x187e56281448bff 0x14ca14fc03f053d)))))) (q (q (q (q (q (w 0x162c192453385de 0x18a618d876c864b 0x5121b5c4ef06d5 0x9341d44495892a) (w 0x13be278852e8753 0x74a01cc0390289 0x177c5ed41d38be2 0xec29f881302f6)) (q (w 0x1ccc36982050f16 0x1f5469687d70dfa 0x51421a8c4b0df2 0xa043c5403b868a) (w 0x71e0e3878a840b 0x1e2a140c2850f15 0x2043c5427d84fa 0x216042878a8103))) (q (q (w 0x1e2a043c0870f15 0x1d43c5407b80f6 0x7260e4878a80eb 0x1e2a142c2cb0f15) (w 0x7b43c542c7858e 0x7be0f7878a83db 0x1e2a0f8c1f10f15 0x1fc3c541f583ea)) (q (w 0x7ce0f9878a80ff 0x1e2a109c2130f15 0x8543c542198432 0x7f610081fc842b) (w 0x7e20fdc20103f5 0x8040ea41f98402 0x80610082ce83ab 0x241a165c0df05ed)))) (q (q (q (w 0xbd40a842cf8592 0x25aa00ac01502a3 0x292c0af42f785de 0x27322efccfd0a5f) (w 0x852316c281034e 0x21c10c462f83ea 0xa1404382168c8b 0x1a8e0f980088cf7)) (q (w 0x8a235ec4f9170d 0x1eba360c20504fa 0x22443c246cb8b92 0xee41da845d0f3e) (w 0x1b4e04383aa8773 0x1e7c3d2836f08c9 0x12ee28684ba88cb 0xd7e2be835f0ab9))) (q (q (w 0xf605c803d0169 0x326c0b481410011 0x1fe03f8c40816b 0x137e34887e309bd) (w 0x6ba2bec1c91009 0x1b660b381650102 0x41a1b0c3611181 0x5a60b181690402)) (q (w 0x2d237cc2f516c1 0x9ac10c47039942 0x41c0e482ae8e2b 0x6e00f801a8e33) (w 0x7e10d81ff042d 0x9cc54f81eb1991 0xc7c2c589de83d7 0x1afe35f873a83ff))))) (q (q (q (q (w 0x86a397c4f10255 0x7bc0208229038e 0x16a413e859e8083 0x1f540bd459f815a) (w 0x1d260e589308e73 0x8162bf82050b65 0x222aec1cb0ab9 0x2f0a2bfc70506aa)) (q (w 0x1041094705883a 0x130428585388083 0x142e20e83ba8983 0xeea29cc08f0775) (w 0x182c29c474f904e 0x2d5229cc46d104e 0x17fe2ff874508f2 0x1c4305c07b0011))) (q (q (w 0xc140e382a68eb7 0x182c10d41c7858e 0x1c7c17e827d0082 0x72c41d85a70206) (w 0x243c38283ba8083 0x2d210dc6110396 0x21c14280b5910e 0x16aa153c47f034a)) (q (w 0x1c740d383ab098a 0xc16239842f010a 0x20ec262c1a509c9 0x7a272c47f010e) (w 0x862025c2170096 0x2bba2d5c27d03e2 0xc0c0e7460b8346 0x179425987de839f)))) (q (q (q (w 0x197408f43038bce 0x10c41bf411f8c46 0x1796031868a86ff 0x2210ac1cb0429) (w 0x42c5c541098212 0x21c46a45e788e2 0x30e06181748d17 0x21a20bac1a1033e)) (q (w 0x226a0cfc9a30652 0x1c5c27b42898512 0xca635a86b90c96 0x57a061c0c30341) (w 0x2ee401886f70816 0x22b2205c31b09ea 0x181c37b8777048e 0x163618d84f50b1a))) (q (q (w 0x2c1c0f284cd182d 0x2fe2266c2871346 0x4bc30e47058af6 0x1c1638287ac825f) (w 0x21a436589a30815 0x1eba205c2eb050e 0xb8c2e4840b099a 0x126c253803305d6)) (q (w 0x345a205c7991552 0xa843d6833f0362 0x21fc0728ccd115e 0x92c3348174899b) (w 0x162c0cf86f70eee 0x17342054175843a 0x101c2c48bb8843b 0x2a3c531424b89ea))))))) (q (q (q (q (q (q (w 0x102e38d87370eee 0xa1c275848d173d 0xbac05f85e48e3b 0xcc1db8a3111be) (w 0x32ac48a43b789f2 0x101c2c6870d0a3e 0xc6c36784bf09ea 0x28c412683b68b1b)) (q (w 0x16341e2840d1142 0x1edc0bf85dd0e3a 0x2eb43bf879f0b8a 0x225a1dbc21d0f46) (w 0xcc1758cab19d2 0x13d4203870d0d92 0x57a2c6c6cf097e 0xcec58a82eb05c6))) (q (q (w 0x1dd435d8717066e 0x1c3627588a70eee 0x1dec2c8841113d9 0x93c382471d8f3e) (w 0x1dcc12286bb0e62 0x93e453870d0eee 0xe141dd85810f81 0xcc12787af03ea)) (q (w 0x17143db84890642 0x57a127c7a30f3e 0xbac17180a90b16 0xcc518871d1772) (w 0x2eb43bf832109f2 0x57e3d185c50f6e 0xbac171824d0ab5 0xc840198a311772)))) (q (q (q (w 0xebc206815f09f2 0xedc3cc824f0b1a 0x1edc0bf85dd0f3e 0x57e24c821d0b8a) (w 0x106c0b985a307b1 0x3c41d582e1126e 0x334620886d0f32 0x291445585cd0f8a)) (q (w 0x57c2e287b708de 0x57e10e87a30932 0x171410ec0690f6d 0x57c1d7c787049f) (w 0xede082878e82bf 0x1e8c3c3845d0efe 0xa1c0928c9087b3 0x12c41ec82ef0f32))) (q (q (w 0x12640af87b50952 0xcc554415f8b9a 0xd8c62243d985de 0x2a7c51843638376) (w 0x1b3c25f84070d92 0xefc1e288de897f 0x194424843c5897e 0x1ddc091811d0d76)) (q (w 0x175424688a70ab2 0xc84171824b078a 0x1edc27c80670066 0xf640af879f0b8a) (w 0x1b1208ec6cb0886 0x1e64229853f067e 0x173423787ad019a 0x1b2c08e8023148a))))) (q (q (q (q (w 0x3a208ec15f0932 0x171435c87b70816 0x19c0aa864f0ca2 0xcfc1b143c58f3e) (w 0x8c23787ad08a6 0x3742e487af078a 0x474257849f05da 0x19fa08ec15f0932)) (q (w 0x6041368777100e 0xbac17189a315ea 0x129c2e287b70066 0x4743d186cb0936) (w 0x2eb41d7411d82be 0x1dfc1ec87a30f6a 0x68c461411d823a 0x1a9c64e8aa086c7))) (q (q (w 0xb8c4d181810eee 0x1edc019832105d6 0x129c24d815f0b8a 0x7ea08ec6cb023a) (w 0x63c29c415f84b6 0x43e61a810f0c26 0x39c36b83c901f9 0x1ed42e782ef0642)) (q (w 0x1eac3d1817f021e 0x1aca07ecaa9023a 0xf7c199833f1836 0xd943bd819104f2) (w 0x1604213842905c2 0x1d641dd8321110a 0x63e309877f0192 0x1e7c090882d0f59)))) (q (q (q (w 0x184c3bf818f08e6 0x1e7c22588a88243 0x1b0459180ad0f5a 0x109c21483010ef6) (w 0x1d641dd88850b02 0x252056c6130192 0x69c14084bb125e 0x3941ae877b04b2)) (q (w 0xd143e9818f8efe 0x11cc3cf882d0f5a 0x1dfc3098121015a 0x4743d584990243) (w 0x268c365419181fa 0x21fc4ef82a10466 0xa2435886b31016 0x39419080e71852))) (q (q (w 0x12cc25082ef0efe 0x39e0c887b501fa 0x1edc3bf829d03ed 0xeda073c0fd01ce) (w 0x12ea07ec14b08ba 0x184c1b28537084e 0x1edc2e784608323 0x96e17784e70a1e)) (q (w 0x1b5c01b8507195d 0x3c4464863d1246 0xc842e68799050e 0x14dc30887b70b9e) (w 0x6443da82ef04b6 0x69423a80fd0f46 0x126408e87ab01ce 0x139c2878670806f)))))) (q (q (q (q (q (w 0x1e1c3bf80dd05da 0x3243ac83ba81cf 0x2a82078c6130646 0x96e3c380fd81aa) (w 0x3c43da8aa9006e 0x4743d5803701ce 0x1acc61442898932 0x2aa417687b5099a)) (q (w 0x11cc3d1879f096e 0x1e1c3bf828908da 0xa2608e87ab006e 0x143430985c90c05) (w 0x12ec2c081910a4e 0x17ca14ec47501e2 0xc2c14e43018b02 0x11d407884bb089e))) (q (q (w 0x1264185c5fd053b 0x4743d58289006e 0x47407e87b4823b 0xde55480370f0e) (w 0x3f620388351995 0x1e7c3bd85910b31 0x14242868480823b 0xede28388688513)) (q (w 0x2d6a1e2c07b1019 0x13241dd43c98f3a 0xdc35e43d989b6 0x1dfc2e287b71542) (w 0x93c3d543df8f56 0x2a74605424f8f0e 0x112e31a87b48853 0x3c2237c6950f45)))) (q (q (q (w 0xa2623684cf0512 0xd742d982810ef5 0x133413a8649083a 0x15ec14487a3105a) (w 0x1e7c3bf83df0c26 0x1ed412d8aa886bb 0x1e1c176835d04b7 0x2654267832e86bb)) (q (w 0xf7c3d18235846a 0x1ebc0468a66865f 0x6c439d862f0c72 0x62414087990516) (w 0x18c0988b7d0542 0x1c9c027859100ba 0x1bc44fb86310cc2 0x1e7c4f983450dea))) (q (q (w 0x236176877f01ba 0x1eb4046832f04b5 0x23601b878706ba 0x1edc3cc85cf0791) (w 0x11542e285cd019a 0xf7c01b846d09a2 0x7043da846f05de 0x2343bf83df006e)) (q (w 0xd144fa818e8313 0xdc08787a301ca 0x1eda0c7c3df0efe 0xbbc01b85c50ea2) (w 0x1eb40c7828b8f6a 0x2363cf808d0312 0x1e8c37782570c91 0x133c07380f08313))))) (q (q (q (q (w 0x62412d83df08da 0xdc3c380dd05da 0x2aa2046c77f011a 0x135c08787a30242) (w 0x236145808d07be 0x32411c8ad3053d 0x1fe2073c4730c26 0xa040d5410f8182)) (q (w 0x184c216836501ce 0x6261ef808d08e6 0x63e01b82f71541 0x171c3cc84df10e9) (w 0x6243da818f0f6e 0xf7c01f87a301ca 0x2b20c4c08d0efe 0x1e8c239877f09ae))) (q (q (w 0x6241ef808d007e 0x1ed41778750815b 0x17143db80ad0313 0xc4c55040ad806e) (w 0xfc3d185c90f5e 0x17143db8787015a 0x482056c3df011a 0x1edc01f87a309ae)) (q (w 0xf7c04680ad0b8a 0xdc2e287b70312 0x1714267829c811b 0x35455440ad811a) (w 0x1e1c05681218f6a 0x30cc044877a8313 0xc2c13a83e10a1a 0xdc30985c50f6e)))) (q (q (q (w 0x23423a878705da 0x1f8c32f8b070242 0x3ac09886910d32 0xa1c3c381890f46) (w 0x2a843d783af0f56 0x2b406a87b48113 0x1edc2e687990f0e 0x2b612780890b86)) (q (w 0x1ed41c282750615 0x1dac46289d503b2 0x4c434886310fc6 0x1edc14380ad0f46) (w 0x2242e685c30f32 0x1e1c176808d006e 0x1e244344089849e 0x92c2db87130b16))) (q (q (w 0x146c44a82eb05c6 0xcc190884b141a 0x112a056c7a309f2 0x2b4044808d175a) (w 0x1ebc3db879f006e 0x8a2056c7ab0b8a 0x15ec0b940d58b36 0x1b4c43d893701d7)) (q (w 0x11dc07a810110da 0x1b4a07acbad010e 0x40623b841b06f2 0x33c2090c135025d) (w 0xad428e86b1081e 0x4be27c831b1482 0x21c2075c0eb0f59 0x1a4434c880b113e)))))))) (q (q (q (q (q (q (q (w 0x17d4075834f069a 0x122409781350242 0xb8427c831b050e 0x1ed401982e305d6) (w 0x16842d640eb8c6a 0x1fd400481770d82 0xeb42c083b106ae 0x3ac49b83bb0a26)) (q (w 0xe3c01b83630ef6 0x2eb43d1879908ee 0x295401982e101ea 0x173431a87b50202) (w 0x1edc04680870112 0x229c67840eb8f56 0x1ac43bb877b081e 0xad416981bf0a3a))) (q (q (w 0x3ac08d880d1482 0xb8c3da867f14aa 0x18d401882e105d6 0x1edc18d84f90066) (w 0x1e64143817f006e 0x4043d580890b9a 0x21b2018c5c5011a 0x68c64d83ab110e)) (q (w 0x1e343bd80830862 0x80446287e30d62 0x224158828703c2 0x67a01bc08d08ee) (w 0x202c38b88a7162e 0x2bd435886b90b12 0xc8427c82791726 0x1edc01b8aa081d7)))) (q (q (q (w 0x17143d780ad0062 0xde23a8bb48063 0x1ed2056c4d70321 0x11d40d280ad031e) (w 0xc45548089011a 0x22627c876e8063 0x82a018c5c90061 0x222046c1dd0752)) (q (w 0x2142264089864e 0x3d637a8436815b 0xe540d4818d04e9 0x4c643c87b4825f) (w 0x1d041d986e30bb1 0xc40ef413586e2 0x191c2df8cc082e7 0x49c1778d330d26))) (q (q (w 0x27a0c4c0310f4a 0x12340cd819d04a6 0x1d043198c610d9e 0x318409a409f89e6) (w 0x18ec04f82ef169e 0x18c30d86690e22 0x32a40e687010fc2 0x26c3ee87db06e2)) (q (w 0x1ebc1b7812709e6 0x1eac018879f0f4a 0xc43d285310efe 0x171c000879880c7) (w 0x18c3cf85050f6e 0x27e01887a50f6a 0x9143a2822b0721 0x69c14080950c46))))) (q (q (q (q (w 0x34447e86bb04b2 0x1c04027859100ba 0xdc43ec81cd0f0e 0x1dfc093809b08ca) (w 0x18c309854d099e 0x1ed429887af06de 0x27c3cf80310f4a 0x4d40338cb8826b)) (q (w 0x14c43d7836f013e 0x1dfc018879f0f4a 0x6243a587b6813f 0x1e943c380dd0e86) (w 0xbbc3bf80310f3e 0x329c2424135813e 0x1f8c3a981f68313 0x1d0c3db8c5f0c8e))) (q (q (w 0xc43d282ef0efe 0x62429d418d813e 0xc43a187a48313 0x62204fc09f05de) (w 0x4d40d380950e8a 0xa0404f87b70c22 0x13c2c880670866 0xc43cf8063031a)) (q (w 0x184c55f40638efe 0x1e9204fc54d099e 0x356a09ac0310a0a 0x174c0fb4189813e) (w 0xbb4018818d8f4a 0x4d43db877f01ba 0x6243da40dd8f0e 0x1dfa0c4c4e70f4a)))) (q (q (q (w 0x18c0c482ef031a 0x62609a87b70062 0x6220c6c4d11051 0x6343d1877f01ca) (w 0x4d43db81730f56 0x37603184e701ba 0xc43d287870136 0x1f8427d409b8efe)) (q (w 0x36432387fb077e 0x49c15f83211a66 0x162c2154135828a 0x1874311867f19d2) (w 0x5fc09a405980b2 0xc43d2877f0136 0x17640968798826b 0x1edc54582e10b8e))) (q (q (w 0x1e9406e877f026a 0xc43da854d09ba 0x21bc03e41358136 0x184c37d87450f6e) (w 0x137409a87ab013e 0x18c01887b50a9a 0x1e9203ec09b01ba 0x3743bf803105d2)) (q (w 0x31b203ec07d05de 0x1f8438d86e309c2 0x191c32887fb06ea 0x16204fc1530fb2) (w 0x1b1c622405980a2 0x1c6c395872f18c2 0x3940dd81e30e02 0x19a40d0413581a2)))))) (q (q (q (q (q (w 0x1ac095802b0e02 0x27c17582e300b2 0x4d409383210066 0x3741c785310f5e) (w 0x8c3d680d101c2 0x18c03e80e50f46 0x1dfc01887a50f6e 0xce61d87a28057)) (q (w 0x1eac01988210f69 0xc43d287b70056 0x1f407280cd00c6 0x118c3cc402b8efe) (w 0x137454582e10b8e 0x1e8c04d80310f4a 0xac3bf807d01ca 0x1e642e3802a8067))) (q (q (w 0x1ed4177877f08c6 0xae01887a50066 0x1d84399840d0cf9 0x1d041b784e90dfa) (w 0xce3d2879f08d2 0x2baa02cc47d1035 0x35c3d240638ab6 0x22da035c0310f6e)) (q (w 0x3e4084407d89e2 0x1942088b248137 0x3460358546813f 0xefc66888db114d) (w 0x92c38883eb1666 0x3443d783210dd2 0x8740d982ef028a 0xc43d287b70f3e)))) (q (q (q (w 0x1e8c40e8baa81a3 0x1a401c87b50f0e 0xac01887a50c6a 0xe6068838f0f6e) (w 0x1e9401c835903ed 0xb8441b40698062 0x1e942a684dd1516 0x1e1c3d280390262)) (q (w 0x1e64143803100d2 0x1a42e3803880d3 0x1a61ea81448073 0x34601883590f49) (w 0x14dc29e83cd0e89 0x1e8c0e2814481bb 0x346068879881c3 0x27843db861101b9))) (q (q (w 0x1ed43a986a70eee 0x694268845b0a8a 0x1e9423d80d10f0e 0xe43d5802b0062) (w 0x1e7c07080d18f32 0x3763cc80310f4a 0x1edc0d2861107f1 0x51424a89e10f0e)) (q (w 0x1a9c3bb80d10f46 0x21c36987530632 0x1e6406e847f085a 0x1eac01580310f4a) (w 0x7cc10c40d18072 0x11ec14281670136 0x2c04c870081c3 0x38408d870b08d2))))) (q (q (q (q (w 0x1ac419c826b04ee 0xc8428287af195a 0x1e942e387b70a96 0xbb40d4877b0062) (w 0xa1438181a50f0e 0xe43d580d108f6 0x272204cc79f0056 0xc43d287b70e2a)) (q (w 0x171c01580d1050a 0xbb40b3809b03e6 0xa1438181a50f0e 0xe43d580d108f6) (w 0x19a43ae40e18056 0x27243bb84b904ee 0xc844f08505101e 0x1ed4070811b1aae))) (q (q (w 0x1dec3c382ed0132 0x1e9438181a9034a 0x34423d82850062 0x26601580390f56) (w 0x19a42808ce310d1 0x129425c827104ee 0x173c4e487770ee2 0xbbc19089e1101e)) (q (w 0x5b40d287871aae 0x1d5c06581650f6a 0x20407c813d0ef6 0x1e9423d80990eb6) (w 0xa1401c87ab0062 0x84204cc02b01a2 0x2643d18145086a 0x3442e587af06de)))) (q (q (q (w 0x355c3cf80310f4a 0xcb40eb409981a2 0x26c0f9867b058a 0x1edc1e887a30046) (w 0xa9c3c380310f4a 0x3441428bdf02ce 0xac043847f1796 0x171c04c80390f56)) (q (w 0x83c1c6409b81a2 0xf440fa82c10f6e 0xd6c01387a3042e 0x1e1c04d870b0282) (w 0x21c1538bcb0da6 0xa1404c847f085a 0xac01887a501a2 0x1dea04cc0390f56))) (q (q (w 0x1e7a04dc7451866 0x1e943db8145063a 0x1ba435840cb8062 0xbb419082790666) (w 0xc43d281a90ef6 0xe43d580990056 0x3862c389de81a3 0x1ed4072c2f90e85)) (q (w 0xfec3d1854501f3 0x1ebc06880310f4a 0x1eac3cf87870f6e 0x3e2068c02b0072) (w 0x1e943db80d10a96 0x3463c380390062 0x34406ec5c701b9 0x3e6267854c81a3))))))) (q (q (q (q (q (w 0x11ec04787451865 0x1ed2084c1a90c22 0x32c3d1412b8eca 0x41423d84548197) (w 0xe43d5802b01a2 0x126440740cb8196 0x1ed417787a50196 0x34401881a50926)) (q (w 0x1edc01580390f56 0x18dc2b540cb81ba 0x1eb417682790642 0x32c04c854d0046) (w 0xc43d287b70a0a 0x264095877b0f0e 0x1dec01887a50f6e 0x344124812a81a3))) (q (q (w 0x1eac04c802b0ef6 0x1e943db80cb0072 0x3943c340d18062 0x6a424987b50f4a) (w 0xac01c87ab01a2 0x31a206ec7b70062 0x1c2c0b180cd0372 0x8bc135826d00f2)) (q (w 0x1aec31887ed066a 0x278419087770ee2 0x374035879905de 0x6a424987b50b9e) (w 0x1edc068842f0106 0x11fc04c80310f4a 0xe43d5802b0196 0xc401a87a480d7)))) (q (q (q (w 0x1e1c04c82790b8e 0x1245e2403180d6 0xf4c05385eb0232 0x2ec18b874507b6) (w 0x6a408485791866 0x52c018877b0106 0x32c216847f071e 0x1eac03586110056)) (q (w 0x210c38440318072 0xc401ac1a50d86 0x1eac065806b0c22 0x146a015c02b0072) (w 0x103435540318de6 0x13d407e4039895a 0x11b426780f08093 0x1e6213850a80d7))) (q (q (w 0x285455b88530d0d 0x126452240998ce6 0x29e0a7851b019a 0x1e4a05dc4ad0905) (w 0x32e011882915da 0x144404784c10775 0xac3a4408f8c22 0x26420980e881a3)) (q (w 0x39641d82aa81bb 0x3a6015810b0396 0x16b4135898b16cd 0x3ac0d8877b0842) (w 0xb8417882e5055a 0xac0f084f90c82 0x20343cc83ff0f5e 0x15ec2e287870f6e))))) (w 0x3a424c8bad0216 0xd8447783090b92 0x238c3d5802b08e2 0x3ae3da85cd0056)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139534415144755255),(2,76472970765273749857050711),(6,153933305790469),(7,7768700182563646550120300613918744),(8,841883854916015371039973515284),(10,38388006895682650913808439),(11,1153060607593136180),(12,128450877253388956818538501),(13,118761551110277),(14,1445703312832929799),(15,69520023849405603923410984),(16,108313439338637),(17,15369674953),(18,8449563658843489337396),(21,53),(22,27203819665191654587318321),(23,3468379729263224496135),(24,871547267936407505181686218780),(25,4340930869282135424891569582612502),(26,9445881507352818196633),(27,1013428127551135879),(28,4612122909927340032008),(29,3800484190580992712726),(30,7674638256168252833927),(31,123709488275657),(32,1031410636598706216),(33,972891882211803271),(34,126457260597391),(35,7969822193993922060423),(36,4686022490508124348489),(37,69520577260744911948415016),(38,64987179143083960426365063),(41,1261055727171215367),(43,572024228724490265),(44,64382716314346937696592008),(47,1819630175479250973),(49,21103969139626272919885149391475294252),(52,53332153114679),(53,1139534415682789589),(54,64986551926765506207555719),(56,84121834545192),(58,110510113611816),(59,84122438606985),(60,15101280465),(61,84121834528808),(62,38387195238940657974755388),(63,110510717607976),(64,84122371432488),(66,110510650499112),(67,110511187370024),(68,4685909894468985085974),(69,463901001410486294),(70,945894399795930544750801002504),(71,9408852906269581377696),(74,7563957791726800871560),(76,14943448036599069745181),(77,77380661308242536158142480),(79,31133418946813199529615377),(80,7674750854405274304647),(81,4422080338314117699579800034803847),(83,7140101491895009824721952095543318),(86,8302007721202883371048),(88,8301971692405998690440),(90,534850852282945979700842012808),(91,4219246330294658315468693994274948),(93,1837537373954220110),(95,423368603220484115),(96,9335065932723656401095),(97,5801467373239612149856074912194574),(98,1022632168001088806074351689766),(99,31133566534276588088254502),(100,9445872500154771898583),(101,9408974508407926726857),(103,423386195674996755),(104,16980418600),(106,140203773083820),(107,8523538487),(108,4685909894469454905366),(109,4685936918815998140441),(110,479170744320618960426440082879334261792797),(112,1720506457818898494),(114,738674461460824104),(115,1139534415212912816),(116,125908376821800),(117,1031442526463271036),(118,1013427027905683604),(119,15717068780757343856017412),(120,9335065933273747882199),(121,25389360799403214108672004),(122,130567383102138367604850694),(123,84122639949876),(124,139103322218710),(125,86321663205428),(127,117107988783156),(128,968387732828266536),(129,86321931657268),(131,84122639835188),(132,1148541614333042833),(133,117108257234996),(134,86321663090740),(135,5132014198392018537763210515841225),(136,117108525670452),(137,117107988668468),(138,140191423864871),(139,7822122132367738052740),(142,7379346201162784751641),(143,122414069795498687861932036),(144,218256749289476),(151,77380587521266242058133649),(153,1031441425005322292),(155,110511187443849),(157,423386197419827220),(162,8322211925),(164,117659959222405),(166,2951807851951399550984),(168,38388006895682650913562653),(173,4503229787094710572013413173723188),(174,119989466688488441722937369),(175,1035927981732978729),(180,534845108999723981186414977065),(183,7047484994156466700340),(186,383859613470572621433385585990679965065244),(189,13134568225872584286281),(190,121508518396059),(192,210015244632161),(195,8412152194057900466201),(197,77379554458557169307951257),(218,562974695184465925),(224,139103590686877),(225,881501563282706316697627066372),(227,1139511322648936488),(228,90718635196456),(229,125905154768936),(231,1031419432960950324),(232,125905155432500),(233,9335047911177784369204),(234,1026915284114505769),(244,886453927976544622506294968326),(245,14906365357681660993574),(246,100617059360808),(247,96218475716648),(248,127005338427432),(249,100616522227752),(252,819750800901324841),(253,1035927981531652137),(254,1035927981061619753),(255,1720444885033345071),(258,1153047412648288296),(259,689131017068421252),(262,2693503890926592098321),(263,140202833731774),(265,828759099600830504),(266,8449401510561984184360),(267,828753601908244520),(268,828759099600601128),(269,77077470622648143599534120),(272,37478951172067865758367772),(275,1153060607593242676),(279,14020966716627682312237),(280,1603336999258267693),(282,9335079445721561866440),(284,139103322087600),(285,12819341489),(286,1153060604707446836),(287,9298019301843981729844),(288,210015244525627),(289,130302598029444),(293,4685936918815461417022),(298,8301994212603360124980),(302,1139536611417161780),(303,1148544913673625776),(305,93997672215712058747043860),(307,72240992360238507778736264),(311,4612122914325386305561),(314,139103322218702),(318,11879702568),(320,11879456808),(321,12483698833),(324,1139536614907371733),(328,19042574141505591390339090),(329,1013430326977044532),(330,1139536614907257008),(331,4685864848026679713817),(332,188022595969049),(333,62871559003799854209081360),(337,103916265316404),(338,391859900516638745),(340,103366442254388),(341,101166076821556),(342,103365100077108),(343,846777896022474804),(345,124826092322162294569361431),(346,1860056471401062422),(349,31133049917346786107006998),(353,227059285614679),(355,101717106917416),(356,101717107744820),(357,871612556682206555180565241881),(358,3800421130838347137049),(359,959370087005102132),(360,101717040627753),(361,1072094461990952336090133135382),(362,4686022494356817502249),(363,4685909891718528237593),(364,167681563672652),(365,15385156547615750807578),(366,572024230267830320),(382,842263300809064500),(383,139100906020916),(384,140754468700365),(385,7707625171273383336068569576620076),(386,68010268676076049458667560),(387,139100905775156),(388,139103053717710),(390,14093884498192760496183),(392,68723436609558),(401,1139534415682797773),(402,4686022490508392587311),(404,1445708812404727833),(405,17047216310),(408,69827377766492),(414,175924880678941),(417,93694038664121072536961028),(420,571983542633021448),(424,1441185968840613917),(426,8449622213886123122823),(431,125908377247908),(432,8449577176787116400692),(433,64987179102553213584441489),(434,77380587521266242058584224),(435,9408231335844328693801),(437,436896997912944648),(440,423386198627786759),(443,56826565848440230270574403360238256134),(446,855785096552194183),(447,1040449724912705681),(448,125908377215129),(449,8523409190730717003911),(451,8191327264457945718919),(453,1589821251701121029),(457,945824578020953225473837973548),(459,68010268698601747599532177),(462,463918594066161671),(463,7748194938311834949742509013975084),(465,224308895670348),(466,8043753304171084284040),(467,936859236699774985),(473,224306412503116),(475,38386900059504232909619244),(476,8191322756456647934024),(481,572024230267813943),(482,968358042658742312),(483,9408852909568585605265),(485,693273625967052098187840380953),(487,9335065933273747873993),(488,69824827531293),(490,563003285574426679),(491,14611532850166615474222),(492,121510330744989),(494,138554371768461),(502,127007486189734),(503,227055661408311),(504,4095636603756207259692),(505,31133160660864922755940356),(506,8191327264458080379030),(507,14967087313),(510,1139541562978214089),(513,16040190086),(517,1945624864925425743),(521,222105442828317),(522,3320778767723590647824),(524,7416370328338242347144),(527,126035128835753815359070244),(529,968358592548855860),(530,314466089565865014876189204505),(532,4685909894465293828104),(539,102762089251001896586608646),(540,64987179224154252015337524),(541,563003285842878534),(542,1540282755445891091),(543,7969700589106730508421),(544,107603732989098573951705156),(546,7859249834636969451655),(548,12544348973407935283220),(551,139103322087612),(552,7933005263191407755399),(555,1031427681042202664),(560,69827176415292),(563,227057674674198),(564,12618536826695666352150),(581,67707963429699097654919316),(583,972894627769163909),(587,328796860410282001),(605,123710025162956),(606,1013428127953821748),(609,17046364215),(610,68010047175511386971242548),(613,3210048754888265359382),(617,391851654515187734),(620,138552692973661),(625,15385147566806989971524),(626,8301940143016330559528),(630,193520556793941),(631,129661980063560699528552469),(635,12987768889119206875161),(637,1540300897656692758),(639,172880225866912489856185561263796316741652),(640,10552109610749409837073),(651,31133566412661804285370376),(652,119696643221686665119080477),(661,1139511871331835956),(662,636369190424472543453699539080),(663,945824577910070084203733909520),(665,828746452464992317),(672,1499238),(678,16980295892),(682,3137823),(684,4686022485557972779030),(685,4095636594410358423596),(686,1062975419294580776),(691,38388006954235494054682697),(699,4686035998008136097852),(702,7859137218253643218984),(703,8449622213886123122834),(706,42540448221147936904397734546700337353),(712,109960826658825),(713,9445868003702574022853),(719,5192925803409894398109158735421480),(723,828752501658509364),(725,1040432680737505320),(727,846777895284269108),(736,1927607717301207090),(744,65289853261284844677865524),(749,1261117852665323545),(751,63478344428853673977727883506583142416),(754,180754056774254434499455762441),(755,968391031631585332),(756,123709353599129),(763,572010484359159833),(765,15238046466886936633369),(767,9445881507353623863456),(768,119996218165268932454457362),(770,1720444884026351671),(772,572010484829167686),(773,66498484090637877402304657),(775,572010484829167636),(779,3800421132487614603289),(780,1396185707164516377),(782,218254266122244),(783,1585320401457307733),(784,213858904293420),(785,222652312633348),(786,224851335888900),(787,1878056575655616589),(788,4685909891718863839254),(789,29319919527911915526496276),(790,8301741978034784763944),(799,8296213658008639173179419511619590),(800,572008833749540902),(801,572004985123053576),(802,7416419876730840490024),(805,3449113),(807,3514649),(808,3547417),(809,1042367578262142146858711195670),(810,1724948482110185510),(811,3318043),(812,3350811),(813,38387453520386983515840553),(814,1824004580007124998),(817,3383583),(818,3320765255823988760617),(819,3514655),(820,3547423),(822,1013430876867567812),(825,1585320400316342301),(826,240188175608655739887695306760),(827,3481897),(828,175930383654953),(831,217707194990636),(832,3579082729298288107545),(833,222105241501740),(834,224854020571180),(835,222657145061452),(836,959374481762787380),(837,7969952819276588195880),(838,1396146124343336982),(839,53332488675383),(843,990909029499838516),(845,1072094462027980937174175784985),(846,1860020734655873062),(848,14906410395327604817961),(849,824250550828695592),(851,3547447),(852,1878068121400131634),(855,77380550641284494938177735),(861,3547457),(862,572010485164466201),(863,119998505633616958197014537),(864,12483698728),(869,1761382),(870,990909029164458036),(872,3449161),(873,7969930299079226761256),(874,1261030437598470149),(875,572024229194088508),(876,554662426383214017919933644840),(877,1445725305884565583),(878,217709342736460),(879,986407079945412756),(880,2515258979330831625076551089963012),(882,15237582613719651172374),(886,15385147558010427047996),(887,1261117849578184724),(891,572017632124321840),(892,572025877857493021),(893,1139534415078727881),(895,51509349614293674749765282574907785220),(899,1783494178157273166),(901,100615582834820),(903,2250709958520020836358),(907,3514721),(908,6936804518167793008680),(913,3514711),(914,14056905429558061867081),(916,139103590686933),(918,122414069741441198682423302),(921,3481959),(922,1585335794821341257),(924,15385071002865149583433),(928,436896997912944662),(929,69827377684540),(930,140202833862860),(933,2089062),(934,990910679572701236),(935,77379554472072916932067488),(936,69827377725500),(938,4612172441276031361046),(939,1139534415280119956),(945,224858516987950),(946,572025877991596049),(947,4686022485557973049373),(956,1013398437112283152),(958,38387896273771049448300582),(960,1153047412447191216),(961,572025877991956505),(966,1441221703438245905),(968,7139717694814981225207089441652780),(969,123709890928846),(970,990910679572783156),(973,977365238222061640),(976,21104029984379203537985665362032926728),(979,26297272838396777641328665),(988,21475328055),(989,1585320400853246025),(990,15090697706924220538905),(993,37782363340203724858834988),(996,9445795929614452129967),(997,1720444885033271358),(998,1720444885033271351),(999,1540282755446382614),(1002,3416421),(1004,3468379737509561810952),(1005,436896997308571656),(1008,3383639),(1009,3383607),(1012,12544240881519320178708),(1013,1720444885033295927),(1014,3416445),(1015,563017030140936221),(1017,4612235513113774637133),(1019,1261055728110739476),(1023,123709890871453),(1024,31133566403654604560826376),(1025,12655038443398636167190),(1026,959367336950964276),(1028,1860056473481756727),(1029,3383679),(1030,118207768879236),(1032,959370085729984564),(1034,1013428127551529110),(1036,972894630990356532),(1038,119307279958088),(1039,119302649348120),(1041,119303454654488),(1042,990910679572750388),(1044,9408852909568586064073),(1045,563017030408970281),(1047,4686035998007800291353),(1048,3579091739247999860758),(1049,3137889),(1052,15237402456538739040278),(1053,101715093651496),(1054,1585320400987480137),(1055,255041339906525182220868722709),(1056,3416405),(1059,436900847075950640),(1060,3579091732649252192304),(1061,69827176439900),(1062,36057885561201650202538956973117259800),(1064,210564999929897),(1067,1720444884831944759),(1069,841883854657747412419073966085),(1071,2629943),(1072,314470320990746151607964385324),(1074,84122639433780),(1076,3320765255823988736044),(1077,959370087072161844),(1078,968384434159108228),(1083,193528878342238),(1086,154489773064237),(1088,59152836562759460663617828604940337198),(1090,1153060606586618013),(1093,4685909894469454848025),(1094,215423632314687558549367865361),(1095,124823878519197773785645060),(1097,96724396164720463477678102),(1098,4685968444013859799102),(1100,1139527816062410804),(1102,25703202864),(1105,8117288054694580748349),(1106,3383655),(1107,1720444883154198590),(1113,7969952819276588228761),(1114,103366442131508),(1115,38387195225429859092643900),(1116,103915527053364),(1119,3121509),(1120,968391031027605556),(1122,1396185707164614694),(1123,101166680801332),(1125,139100905914420),(1126,1139529467276009524),(1127,1032498819066385770107799896116),(1128,8412688192242478899252),(1131,959367887377899572),(1132,3449175),(1134,21475876912),(1136,1013430876732858420),(1137,9335065929424986906676),(1138,959351393092788276),(1139,38387896201690914952200230),(1140,968391031362986036),(1141,1711498158918287452),(1142,959377231817252916),(1143,990910129816936500),(1145,65288783381669163299807284),(1146,1153060607123234868),(1147,175930383720496),(1148,1139511321576022068),(1149,139103321694260),(1152,846777895552704564),(1153,69827176439888),(1154,2810167),(1155,959370087072210996),(1157,117107988676660),(1158,139650191253589),(1160,1531278304836354068),(1161,4686035998005652766758),(1163,436900847075967036),(1164,1148541614735728785),(1165,314466089861098488447522545689),(1166,563017030140674077),(1169,563017030878871612),(1176,16980418724),(1178,32644723813294625893433412),(1179,14631444681),(1184,11437445230550092947481),(1185,1720444882952634419),(1186,2287643984011888607240),(1190,3210116313280386637844),(1194,3394583760612538630164),(1195,1261038134985170951),(1196,2629913),(1197,279249566853939220),(1198,170427993604121),(1205,572025878327296055),(1208,1711436584052031539),(1209,69824827531319),(1217,279253416688271382),(1223,30239120105480),(1224,571987391796158472),(1230,1720444882952609847),(1233,38387490413869084560539692),(1234,1711436585126027349),(1237,31133234447846165530722324),(1243,140754468774076),(1246,1153052361591693488),(1249,1711436586065502237),(1263,1720444885033402430),(1264,210015244755031),(1267,1720444885033214014),(1269,170430141227046),(1272,3136320334185749331972),(1283,8412688192242478907524),(1285,4686035998008270356542),(1286,572010485097603134),(1289,1396149973036507155),(1290,1585336894333083677),(1291,1585336894333083733),(1293,153937332346899),(1296,3394583749619435642900),(1300,1531274456948449348),(1309,1261048030589820950),(1312,13023973324872827199510),(1313,1585335794821406800),(1315,208915598639163),(1316,10470006845),(1318,279256163923705876),(1320,4575283472122811891761),(1321,14094708658021262041135),(1323,1639378441399271473),(1325,1878069770868924493),(1326,1720444885033271343),(1330,1639378441399312433),(1342,14094897809210108289103),(1343,175930384293947),(1347,21475860539),(1355,14021056788617746849869),(1356,4021840617514677665836),(1359,222105241526313),(1360,1761334),(1364,1761406),(1365,2089046),(1366,1032278),(1368,279249567927812104),(1369,153935319080968),(1371,1824027674583752780),(1373,4685896367176019271718),(1374,38386973864499874327928857),(1380,1585335794821341201),(1381,1585320400853245969),(1385,981902929958609095),(1386,279256165937201174),(1388,563003283426484249),(1389,7969961828125110313095),(1390,972888033719361671),(1393,3800308532600855928854),(1395,4685936895723636596744),(1398,1148556458747240655),(1403,21475221521),(1407,170429872791577),(1408,1067478469435760772),(1410,1288081174165659662),(1411,1396172513025081391),(1412,51509674068472335329081600336944316420),(1416,175930249420817),(1418,1585320401457192977),(1421,693271812246254257468029861894),(1423,9335065929974743072916),(1431,7969822190145161560199),(1434,572010484829126678),(1436,1842020078028251140),(1437,33249260510085932839911446),(1444,1153051262080065712),(1447,563003285842878486),(1448,1711543788650594349),(1454,120960776315013),(1455,3579051193653321211926),(1459,21475287088),(1466,9445746397716005183689),(1472,1139540462392541341),(1481,175926021529617),(1482,572025878327255069),(1483,1720444884832075831),(1485,20871348279),(1489,1261048029516054545),(1490,1950128461331185702),(1491,14314894102872073764880),(1493,1139529467276009625),(1500,4685968444013859700798),(1503,1153061706232570032),(1507,193520556802135),(1509,1013428676904648840),(1515,140204712960220),(1520,1441203012210237461),(1528,1837528577726980174),(1529,4686036004055785652309),(1531,4686036005155297280085),(1535,15237433991081979469849),(1541,193522570109020),(1556,21475876924),(1558,9445746396616023679136),(1564,8301940153461960220805),(1565,1139534415078695060),(1566,68916741666347340694462600),(1567,110510112833552),(1568,905303798645293096),(1569,1837521980522930254),(1573,12618036865013211799574),(1575,85770296369245),(1584,193520556818509),(1601,67103352950413652806238343),(1602,67103352950438944727810182),(1608,32989040230422),(1609,27203967239142594794635270),(1626,14610393324560448962604),(1630,4685968444013389733913),(1635,12544240880419607224340),(1642,13134536697925339521029),(1652,222109872152620),(1662,1711436586065633325),(1665,1783457341564633129),(1670,1819484489450373164),(1677,15385039471619370270793),(1685,1540278906820042759),(1689,153937466564628),(1692,140754468700333),(1696,1842018978516606982),(1706,85772108210197),(1707,1499262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f601583071701 0x172c3d7832100f9 0x35c3cc82cf05c2 0x1f601583810f3e) (w 0x2f5c3cc84990d1d 0x1e9403e87b70b8e 0x1eac23d875680fb 0x3ac015810b00fa)) (q (w 0xac466407d8f6a 0x41603e877e81d7 0x1eaa068c0d10f69 0x15ec07e41198512) (w 0x15ec2fc412b8f6a 0x162c091870e8263 0x225448b84290c56 0x13e419081310932))) (q (q (w 0x1e7c08280d100ce 0x1ebc2e287b70046 0x1ed409587870b92 0x285433980dc8263) (w 0x1ae438d840b011a 0x1944452880b0cee 0x236323864d0c9e 0x48c48b824b0dc1)) (q (w 0x4c417084f90642 0x23436a81551476 0x1edc3d7812b0f0e 0x34403385c50b92) (w 0x464011879f020a 0x1ca43d5408d8f6a 0x33a42eb86d681bb 0x554396867f0e1e)))) (q (q (q (w 0x1aec328833d0cf2 0x57406785190e36 0x41603384f106e2 0x1e6408cc6170e95) (w 0x1e1c08287b70b8e 0x8c3cf857b01fa 0x2343d2807d0efe 0x1ed406e80d10f6a)) (q (w 0xac17f89b680fb 0x1dfc08580e4811b 0x25aa06ec02b0396 0x174408582ad05c2) (w 0xfd2072c02b08e2 0x3942a985a907ee 0x161c5ca878707b2 0x17243d781e10efa))) (q (q (w 0x23bc18d85cf101a 0x11c42e883611182 0x3743d2802b00fa 0x17742fe85150c2a) (w 0x2e543c340dd80fa 0x23bc24c87ab097a 0x3743d2802b00fa 0xcea06ec77f01ae)) (q (w 0x3184543883d0cca 0x13cc5a786b10e22 0xc6409c87ab07de 0x2e4c084877a81cb) (w 0x1f8c08a89ea820b 0x1edc18c81050d62 0x1f41c0879f01ca 0x3163f180c481cb))))) (q (q (q (q (w 0x3a43db80e51555 0x76c68640dd81ba 0x1dfa072c2bd0572 0x3fc15540dd81ba) (w 0x3fe09280dc81d3 0x85414781d91225 0x34027805501e6 0x110c07f8153029e)) (q (w 0x374011879f00fa 0x1e1c08882fd0d82 0x1e4207fc02b0396 0x7fc4538a7f045e) (w 0x1fb440586b90e36 0x1924323864f0ca2 0x173c024831b01fe 0x1f43cf85c90f5e))) (q (q (w 0x173c18d891d0046 0x257207fc7ab00fa 0xa0410a41059736 0x48e015804f0b22) (w 0x6207fc0ff1551 0xcfc0668233046e 0x11541cf86250246 0x2fc40ec81e70cda)) (q (w 0xaf424c84a50972 0x284c092896b0eaa 0x1ac435b87e31016 0xcdc36b85890b16) (w 0x150c2e7831b0786 0xbd406e846d0046 0x3fc25e878700fa 0xac3d285c90f5e)))) (q (q (q (w 0x3ca00cc7a51552 0x4ec05f837100ba 0x110c01584f30fb6 0x21a202ec7ab0f3e) (w 0x48c0a9803910fa 0xc4416681d903ca 0xdbc0968741169e 0xdbc02e84b10f3e)) (q (w 0x20bc3db85c30f5e 0x1e7c06e801900fa 0x3a202ec7ab0046 0xc6444640e98056) (w 0x1edc3a283c70ef6 0x4b43cf84d101ae 0x3fc52484ca81ff 0x1f43cf836f025a))) (q (q (w 0xc6406e80230032 0xac02e81cb06be 0x1ebc2e184c280bb 0x1afa00cc01900ba) (w 0x53c33f86ff120a 0x191c1798153001a 0x4b418888390996 0xf0454c405d86de)) (q (w 0x19c0f0898e81ff 0x37401180190f3e 0x190a095c7a50d96 0x1ebc2e187b700ce) (w 0x6406e812b0c2e 0xdf200cc0230f3e 0xb1c10982170476 0x1f206ec02b03e6)))))) (q (q (q (q (q (w 0x1edc16782e10e86 0x1e642e385cd0f4a 0x1f6015877f0032 0x3a409980dd0011) (w 0x1e640e582c708ae 0x118206ec02b0032 0x5d43b140e989f2 0x127405d82e70cb2)) (q (w 0xc8442580e9095a 0x2a82074c5cf09f2 0x372095c7a50032 0x4ac1b7807d052e) (w 0x172c3d780230f3e 0x1e646ab80190f32 0x13443ca40198032 0xdbc15d40238056))) (q (q (w 0x1b5c0da8ce880fb 0x1a1c1d98b390ec6 0x10ec01c87d90b16 0x19c27885670092) (w 0x1dfa01cc5cf06de 0x11a024c02b1076 0x85c00f8add035e 0x72c2e480870096)) (q (w 0x11e23b802b0082 0x7e004807b003d 0x72c00c80470049 0x1243bf802b0a2a) (w 0x12a419840478f4a 0x643da87a30f6e 0x231427c894280f7 0x1e3435887e31016)))) (q (q (q (w 0x203418d83630ef6 0x376015893103a2 0xac08183070559 0x16e45d2871a8257) (w 0x4ce4258c0b0263 0x1e8c09587870956 0x146a095c1e10032 0x17e424c884b0262)) (q (w 0x15ec3d781e109f2 0x17243d7812b0546 0x1ec01587990f6e 0x9e433a407b808e) (w 0x40c156412b80ca 0x25c415b41318056 0x1ac435987e30fda 0xc6409882e1066e))) (q (q (w 0x4c600c87a30952 0x247435885b90d39 0x1e1c17a83190f72 0x1ee2e2807a826b) (w 0x1eda09ec86d0755 0x1e8c25485c50662 0x40c06e41418032 0x17243d781e10f6e)) (q (w 0x21b206ec02b0b8a 0x10c417083ab0b5e 0x13e40d786410106 0x37401584770a2a) (w 0x7443d7843903c2 0x171449887b70b92 0x37601581410f6a 0xc6433b86b7066d))))) (q (q (q (q (w 0x16bc02782e10412 0x1b4406800902c2 0x4c40d181b103a2 0x1e7c095877b0206) (w 0xac00c87a30952 0x17243d781e1026a 0x1ec3cc80dd0f6a 0xac295406d808e)) (q (w 0x1edc0f0813281bb 0x643d184ab0b8a 0x1b436580dd0f0e 0x1e94023807b0f32) (w 0x12a400a40478efe 0x1a43cc4015828a 0x11e02380190f46 0x146c29084eb01fd))) (q (q (w 0x285c1e5406d94fa 0x12a449887b480f7 0xac0e580190f46 0x1fb4475855681ff) (w 0x14bc20788608257 0x23dc5218b9714a6 0x1acc34f87130ee2 0x282c50684f50256)) (q (w 0x25ac18d82e705e6 0x1e8c01585cf0396 0x260a098c0ff0032 0xecc0168d4103ce) (w 0xc6427683111442 0x146c52183e5024a 0x643d18ac9005b 0x1edc2e187af01fe)))) (q (q (q (w 0x138c34f41338262 0xb44ae83c1077a 0x30fc140821503b2 0x170c3d781330ef6) (w 0x4c43db80ff0f3e 0xac00c87a31486 0x1f8c3468868805b 0xcec323887d150e)) (q (w 0xc6427b832909da 0x146c52183e5024a 0x643d1802d0e6a 0x34c224402d81fe) (w 0x16e42db8b071612 0x72c2e187af0256 0x1e8c3f68a471082 0x1fb45a8802b0032))) (q (q (w 0x1c4c1c586bb0d4e 0x1e8c07f802d0e36 0xb609887b70032 0x1e942e286bd0f6d) (w 0x3fc0168131828a 0x17e2016c0190f46 0x12a43da857b060e 0xac00c87a30932)) (q (w 0x1ddc03685e281ff 0xbcc34d871b0ed6 0x263a036c5cf12d6 0x1e643db811500c2) (w 0x1fb454b4061808e 0x13b434f84151082 0xf940308a4312ba 0x1edc08a8a430a36))))))) (q (q (q (q (q (q (w 0x643d180ff00da 0x1e64023802d0a86 0x2d443504061871e 0x1fb44ab811f148e) (w 0x1c4c1c586bb0ca2 0x9bc3cf406d8e36 0x643d1806d00c2 0x11c3cc802d01fe)) (q (w 0x643d180ff0262 0x1af2016c0470f32 0x18600c87a30956 0x643d182a51555) (w 0xb43c380610f6e 0x22016c799008e 0x40c0d18b2f11e6 0x191c27b40478056))) (q (q (w 0x1860928a41056a 0x158418f82910b81 0x2fdc06984ef05e6 0x183c2bb86091416) (w 0xac21a85cf09e2 0x1c5c3dd807a80db 0x1ee35a86b90c96 0xaaa07fc0190f45)) (q (w 0xac154411f8056 0x4ce01582ac8263 0x44209ac02b055d 0xac07b41118056) (w 0x41e015810681ef 0xbea089c02b0225 0xac0e841418056 0x586015830682ab)))) (q (q (q (w 0x21920b9c02b1049 0xac45c41758056 0x63601588c08313 0x231a0c7c02b0479) (w 0xac11f41918056 0x67e01588ca8337 0x23420d0c02b119d 0xac14841a98056)) (q (w 0x6d601582208367 0x3ca0dcc02b1031 0xac0c340f38056 0x6ee01588d6830f) (w 0x108a0dfc02b1169 0xac47241c58056 0x74601588e8839b 0x23ba0ebc02b11d9))) (q (q (w 0xac47a41dd8056 0x3be01580ee83bf 0x23ea0f1c02b11f1 0xac0b741f58056) (w 0x96015802482df 0x89a0fbc02b1201 0xac00b42018056 0x82601584bc802f)) (q (w 0x1d32108c02b120d 0xac36642138056 0x85e0158688842b 0x70a10ec02b10d5) (w 0xac12e41c38056 0x89e015890a8443 0x2042115c02b1009 0xac34b42338056))))) (q (q (q (q (w 0x8ee0158254846f 0x238a11ec02b1131 0xac149423f8056 0x3ee01580fa8493) (w 0x40a127c02b0591 0xac08541038056 0x436015810c8217 0x56a129c02b05f9)) (q (w 0xac0e9415b8056 0x72e01581ca83a7 0x16ba12ac02b1075 0xac0e442578056) (w 0x96601588e08393 0x169a12dc02b058d 0xac020425d8056 0x86e015821a8083))) (q (q (w 0x1c62137c02b059d 0xac27242718056 0xa1e01584c4850b 0x15720e3c02b038d) (w 0xac2be42898056 0x73e01581ce8517 0x7a015c02b0bcd 0x72c12a825d06aa)) (q (w 0x3dc11082288523 0xff42bf808d04c2 0x8863d58613052a 0x4be23a8613025d) (w 0x1adc19982e1136d 0x9e4032820b0cee 0x184c3cf812f0ef6 0x78418d82210f56)))) (q (q (q (w 0xb407f81450f4a 0x8863bf80d10f6a 0xa4e07f81451559 0xa4401242218442) (w 0x960e582550032 0x26aa058c42d0161 0x12dc058879f0272 0x1eac01287a50f0e)) (q (w 0x1c4025811f019a 0x954020825d003e 0x960e5855f005a 0x195c04e80c30a01) (w 0x1d8c34187c30746 0x12cc17982e715ee 0x943bf40418942 0x1eaa012c22101fe))) (q (q (w 0x2024358404b805a 0x1dec29a8b9309ce 0x11d40d283630ffe 0xc6c09f881501ee) (w 0x2c637c8786813b 0x10b42bf87b7013a 0x10fc10340c38b8a 0x2e2103c10302c6)) (q (w 0x55404882530506 0x40c03b8207101a 0x1fb4117830280ef 0x1ddc3b8828d0d76) (w 0x6643e688e705c2 0x29423587ff09ce 0xa0c1348045015e 0x73c0bb81630452)))))) (q (q (q (q (q (w 0x1c0e2813f03fa 0x125c3bd843300ee 0x1e7c23a85430656 0x69418d85cf0bfa) (w 0x161c2c580b10206 0x7842af85cf05aa 0x279a003caa90186 0x1e940f0831b0caa)) (q (w 0xd63088034808b 0x9ac13c87810135 0xd43c382f50666 0xc644f587e30d62) (w 0x1de23f87b70c22 0x1f63cf813900f9 0x2a7c34f87ed148d 0x784062409183d6))) (q (q (w 0x11403b807c8137 0x12c00387a503c2 0x1dfc07f8221004a 0x1ebc2e1890c800f) (w 0x1c07f86cb0f4a 0x960908342800f 0xc6c614885f1281 0x16241d98763008b)) (q (w 0x1de25984a10b16 0xcdc1c985550081 0x4f2020c4b31622 0x1f608680fb1882) (w 0x15bc40580e10b59 0xb8419b89230d62 0x1f412981330d82 0x173c0e5842d08e6)))) (q (q (q (w 0xecc3b187b8815f 0x194a05cc58b0b12 0xc6c092861903ca 0x1a9c3f6822f0187) (w 0x277c3bb87710ee6 0x173c25984a10172 0x2bc3cf80190f46 0x12c00380d10636)) (q (w 0x179441f89908173 0x2d9c54382f301a6 0x31618d87511442 0x2e8a070c5cf0255) (w 0x269420b875f0566 0x18944f8856f0dce 0xd1c1a08c930512 0x48c1cc839b067e))) (q (q (w 0x7640f385650ac6 0x643d18007005a 0x7fc062402d8f3e 0x34400c87a30f3e) (w 0x2e40708771000e 0x72c068831b015e 0xb430c40b98096 0x192c50989df0b12)) (q (w 0x1ad43f1880b0da2 0xc6c05780b90d62 0x12c00380d10b9e 0x34400c87a30162) (w 0x8a2016c6cb1552 0xff414a818f04c2 0x268a046c613011a 0x9cc2b484a3096a))))) (q (q (q (q (w 0x82c2de828d086e 0x19dc09488c506da 0x21043f188a50136 0x1924323864d128a) (w 0x2343cf86ef00ce 0x1ed40e087871aaa 0x52c00c81e10f46 0x23614986cb0636)) (q (w 0x1dec56d8c390011 0xb84135827903ee 0xc6c092804515c6 0x10b40a582d108e6) (w 0x1a6c32e80f48137 0x251413980910252 0x1dc033831b1562 0x26c3cf82d50b12))) (q (q (w 0x1e8c05885cf03c2 0x12c016808d0032 0x141c15a402d800e 0x76c13986470f86) (w 0x26441a48ab30622 0xb4365408d824a 0x15343da402d9552 0x1e9204dc0190123)) (q (w 0xb400c87a312e6 0x20fc42d861c815f 0x16e4146822f0cfe 0x1c043538a130572) (w 0x1ac43af86470dd6 0x10d40968bff0f9e 0x20fa05cc1e703ca 0xae456a826305e6)))) (q (q (q (w 0x2552068c12d0622 0x3860f2883f0f86 0x132c071857507e5 0x3841798a4d1246) (w 0x10d409684fd0a06 0x2e406885b9051e 0x2e609683110632 0x3344de825301a9)) (q (w 0xaf44c1826304d6 0x184409685430172 0x8143d787870632 0x1edc30885c3054a) (w 0x6421687a30f4a 0x86a05cc1cb0136 0x2e8c3bd82811232 0x1e1c62587010ca2))) (q (q (w 0x10d42e182a50f5e 0x1e943cf87b7025a 0x2e600c80b90f46 0x1c1c4c783a7088d) (w 0x210407180d30c3a 0xdcc1ba869f04c6 0xc643d382bd06d2 0x10d408a85c30f5e)) (q (w 0x1e8c3d287b7025a 0x2e404d80190a86 0x4643db40d1885a 0x2e406887a50f3e) (w 0x12c003802d015e 0x11c3bd40078f32 0x11e0b882da805b 0x1acc2dc87ed1385)))))))) (q (q (q (q (q (q (q (w 0x3841b9894c8097 0x4b421a8145107e 0xa1c1e28164815f 0x95423a8103034a) (w 0x1ee40258c908173 0x514025c2f50272 0x34e2e6800681a3 0x3563db85c7000d)) (q (w 0x1bac38880110a41 0x34c04d40118c8e 0xb8408181308137 0x93c1e887430f0e) (w 0x34c3d280ff0efe 0x1c04d8d57000e 0x1e0c06987a4800f 0x1c00c809b0f46))) (q (q (w 0x88c051400781aa 0x1340d781fb02be 0x8ca00cc45100e6 0x5f411282df03aa) (w 0x13600381dd038a 0x50c1c384010031 0x74420d804d0012 0x74a00cc02b0216)) (q (w 0x6bc099802b8842 0x6c0c6802702d2 0x131c1848019140e 0x6e003810b03ba) (w 0x13620280890f31 0x126402681d30265 0x281c013801b0236 0x95426383090032)))) (q (q (q (w 0x157c08581dd031a 0x10842d4401b800e 0x17bc2f881af0b3a 0x9c4026c16b033e) (w 0x42c0808a07091e 0x1ce00381dd0612 0x281c098848f0099 0x131c18480730032)) (q (w 0x66003810b03ba 0x1374026c3310f69 0x6a039c1dd0932 0x1cc02686cb08e2) (w 0x6e3bf81dd0932 0x1ed40ee84990661 0x2eac2e48018809b 0x6c3bf8471009a))) (q (q (w 0x663d187ab0f4a 0x2fc3cf805501e5 0x340a780a7030a 0x191c3dc86bd1566) (w 0x13e452082b50d62 0x1e8c3cc831b024a 0x663d580190f4a 0x6e08981c9023d)) (q (w 0x663d285cd0031 0x30f2026c2550db1 0x59c07b810710da 0x1560038477010e) (w 0x20340e485c9003d 0x95402a8143027e 0x1a7c3ea8230803f 0x162c32088c5036a))))) (q (q (q (q (w 0x250c2da86cb03c2 0x1eb40c0824110ae 0x5fc3d584f90636 0x46c1b14055800e) (w 0x19e4139877b05a6 0x1ddc35d88dd0f1a 0x1dfc081817f00aa 0xd8c005880c80ab)) (q (w 0x19e41eb877b004a 0x1aec35387ed0f1a 0x1fac41587770ee2 0x40c02a85cf0952) (w 0x1eb43cc831b0f56 0x1c221877f003e 0x237453285488017 0x1ac41a5873f0a3a))) (q (q (w 0x1a1c34287d50e2e 0xbc434f86a50fc6 0x162432088c50826 0x1be427c81e10b16) (w 0x250c2da86cb0956 0x229c0c0824110ae 0x7c3cc831b0f5a 0x1e1c3d584f90886)) (q (w 0x14fc66a4055800e 0x19fc1bf80250f5e 0x19e419e82e50ef6 0x1a9c3ea83370f1a) (w 0x1543bb87710d76 0xc6c3d6800b0f0e 0x110c3bf801f0f32 0x3743da400b800e)))) (q (q (q (w 0x5fc18d824b01d2 0x1ed426c8a0a803f 0x1e6400f86ca80ab 0x68200fc77f04aa) (w 0x245c389807385c2 0x7c3c384ab0a36 0xd143cc831b09f2 0x1c3bf82550f5a)) (q (w 0x29443ea8550803f 0x240c3b88203080e 0x6d42eb82411576 0x237419b867904e6) (w 0x1102044c4f90636 0x1f5438b885710ee 0x1ac435986b91016 0x1542ee81610112))) (q (q (w 0x1e6418d87ad02fe 0x346a02ac00709f2 0x302c42587130b6e 0x110c02a87870956) (w 0xc6c50687ad068a 0x1e7c00f80070f32 0x2e3d580190016 0x54a00fc5551609)) (q (w 0x191c28f833b0156 0xc6c15a8a410d62 0xfa400f860680ab 0x17dc02a841507ce) (w 0x129c27c831b024a 0x1af43cc831b141a 0x18200fc7990f56 0x5ec2c740618636)))))) (q (q (q (q (q (w 0x1f54405821f0c0a 0x8b432486470282 0xcec19b87bd14ae 0x310c356873d0e8e) (w 0x18427a8ab700f6 0xc6c3d684a9094e 0x1e6435e800702fe 0x147c419899c80c3)) (q (w 0x1eac030801e80f7 0x188c1c58aca803f 0x12ac172841310d2 0x2af427f842480c3) (w 0xd2c5af40898636 0xb9403088690252 0x1c5c165406185e2 0x1ad435c88410c96))) (q (q (w 0x1845d3409b8d66 0x26c19d8a530c42 0x284c04482e505e2 0x13d400887e31016) (w 0x1e1c6aa84ab157a 0x52c0c38a0d003e 0x1eb43d5831b0016 0x173400380190f32)) (q (w 0x72409a400b8f4a 0x4610e82270012 0x661a6891119a9 0x1b5c3b885e10e71) (w 0x7e18d85cf0f9a 0x1f0c1b683e51269 0x14fc17382f30bc2 0x1f8c0614061868a)))) (q (q (q (w 0x248c35886b50ae6 0xc6c00f8061066e 0x1bb200fc5cf064a 0xbd4022406180e6) (w 0x1ce00387ac808b 0x18fa044c47d02e5 0x9440f383b30cd2 0x92c20887011676)) (q (w 0x1e7c234836f018e 0x127c2578b350112 0x14fc278845d0932 0x2c09c831b0f0e) (w 0x8f4039813901b2 0x1dfc005831b0092 0x2c3da81450f46 0x28e35783ba8137))) (q (q (w 0x21c34589370756 0x2c5401640a7800e 0x1b7c053879f0352 0x542016c0070216) (w 0xb4053c7870962 0xc343ba800f0e2e 0x1774005804909e2 0x185400a877f0f46)) (q (w 0x1cc2fe809b0bba 0x3e00580db0016 0x26e2d5819f0421 0x15b42ad83e10711) (w 0x9140f8859704ee 0x67c03d8bb91092 0x443cf841105c2 0x1403880870ef6))))) (q (q (q (q (w 0x11743d7831b0136 0x2c024800f09e2 0x1ed43d1877f000e 0x6ea002c00b028a) (w 0x2c543bd40718b56 0x1c40168081103a 0x1dd438b80a70886 0x2c27887af0f9a)) (q (w 0xb62fe85dd0c2a 0x2c01680150f45 0x3c02480050efe 0x13ec1f382d8800b) (w 0x200c28f827b18c2 0x154116824d1482 0xb5c65e831b0c52 0x2c002812d09e2))) (q (q (w 0xc8445b881c800b 0xb842e5804d0f5e 0x78c145826f0e16 0x1dfc3d181750f32) (w 0x2c27887b5028a 0x954322400f800a 0xc3c4268a06802b 0x7b413e82c5002a)) (q (w 0x42c145825509e2 0x7343514015800e 0x6ec0b782df058a 0x64438580150452) (w 0x954085828b04de 0x15cc0d986a8802b 0x20c405e87130b16 0x187c5fb8bf31416)))) (q (q (q (w 0x1e8c21a84a90c1e 0x173c278853f002a 0x1c3cc87ad0efe 0x2c00787990a82) (w 0x169410c400f800a 0x5c00885f900ea 0x17b40084015833e 0x8642d685b100ea)) (q (w 0xb600a827d04ca 0x8408e82810079 0x6a4229836f0012 0xb1401684870f3e) (w 0x153400d823d0296 0x1c12d81c708ba 0x7cc0cf80108037 0x6a008c25b03da))) (q (q (w 0x2cd406c84050932 0xb140d6830f024e 0x96c11e814b09e2 0x2c22e854d0022) (w 0x84c1d084588037 0x86403a807f044e 0x7a200ac01504fa 0x51c33787330052)) (q (w 0x6a41b780990dfa 0x54243879f08d2 0xb0c388851b0932 0x13c429f801b0236) (w 0x8f43c387ad0296 0x11742a6801104b6 0x150400387990016 0x3c00287b50f32))))))) (q (q (q (q (q (q (w 0x11541d082168023 0x7b412d821900ea 0x1264245849904fa 0x6ec09882e10aee) (w 0x96c005845d0222 0x12a403685408037 0x1fbc3c3801b0f46 0x52c00885cf0f32)) (q (w 0x2c2788005001e 0x4cc11181d4800b 0x106c22281d303f2 0x6e418483ed06f6) (w 0x2a007c00708aa 0xac184401181ae 0x9bc04f877b042a 0x9c0eb85410f3e))) (q (q (w 0x93c115819103aa 0x1dfc0ba80110f32 0x51400284f10f6a 0x1e1a008c0070016) (w 0xc6c35886471126 0x1ed415a823d1116 0x13c4158812d05a2 0x180436e401b8296)) (q (w 0x8663081450062 0x752014c58301f9 0x1374014802b846e 0xa60b08133000e) (w 0x245c42383151a05 0xb840cf891b048a 0x160c2fc402d89e2 0xac278815d005a)))) (q (q (q (w 0x246c423402b800e 0xc6278827305e2 0x245c44a82e51969 0x5740158499007b) (w 0x19fa015c03109e2 0xac026c31f062a 0x57401681330062 0xa627880290f0e)) (q (w 0x268c33f826d0ded 0x12bc48d849f05ca 0xc4278803d09e2 0x1e1c0ae8031009a) (w 0xa627880290222 0x82015c5d70ecd 0x202c3258717114e 0x1ac435a86b90db6))) (q (q (w 0x33c015867f0cf2 0xc4026803109e2 0x1502010c4f102ba 0x3aa014c00b0052) (w 0x843c38029090e 0x52c22e87b50f32 0x2c008801b0016 0x2c0a287a3000a)) (q (w 0xc01382168023 0x64429981d50aee 0x35c3cc824f0456 0x110c005877f02ea) (w 0x6e0088005000e 0x16c2dd8b1b0a9d 0xf8c0d8861d08be 0x19fc029843d0a3e))))) (q (q (q (q (w 0x236438b88690266 0xb9c2f086510faa 0x1dcc3ba849d05c2 0x282c36b87770ee2) (w 0x13c43f984430f96 0x44419085cf1056 0x13c43d687ef0f0e 0x86003838f0b9e)) (q (w 0x18a014c85114b9 0xdac17387630176 0x1e7c03380390f42 0x1eb441580290042) (w 0x1c00585cf09e2 0x1600880050036 0x173c3d184a91095 0x1fda002c011000a))) (q (q (w 0xe7432381e50e1e 0xdbc41c82cd0996 0x143d5400b825a 0x10b40878b74800b) (w 0x1c035861308e6 0x143413a82008023 0x4607380110d82 0x95c1dd80370011)) (q (w 0x32412a844f04e2 0x1d3a00dc4750c26 0x2214010c6130192 0x184c23a8161034a) (w 0x96012867e8053 0x9d42f8841d0f91 0x12ea015c19f0c26 0x9f401580f10472)))) (q (q (q (w 0x6e23a801b033e 0x5641d28027023d 0xee40c5880d02ae 0x32407882750182) (w 0x11d42168365071e 0x149418040278c26 0x10b41b280270976 0x11aa013c4750c26)) (q (w 0x6c41b4815b02ae 0x17243d788010a2e 0x8623a83230042 0x1acc3f180470049) (w 0xccc0db81bd0d62 0x5c1708245041a 0x143425d8275089e 0x1e7c1a280650042))) (q (q (w 0x1dec3c38279004e 0x184c09780290f46 0x1e6418d8005047e 0x143da801b0b9a) (w 0x12640ee401b80e6 0x1be417a87a312d6 0x2a8400280b90f0e 0x12645ca40218036)) (q (w 0x1410481dd0f0e 0x9ac13c829a804b 0x240b1811b15c6 0x114404e87af026e) (w 0xc6c23a842d0b92 0x2600281a50206 0x10cc30584bb072d 0x198c28040278206)))))) (q (q (q (q (q (w 0x1ac457381db0ab6 0x2e4c032849705ba 0x5b4013877b04f2 0x694081831b032a) (w 0x1c942f14027800a 0xe4c135889c8053 0xa42b785710b5a 0x20ac18d865b0b0e)) (q (w 0x1ffc20e86cb0b9e 0xb8417380270932 0x1e7c03985cf1056 0x1e8c37c87870012) (w 0x3212013c005004a 0x14d4072841d0236 0x141c34387e31906 0x128425986b109ce))) (q (q (w 0x25ac19b86d70932 0x11d44158009004e 0x40c18d80730b9e 0x1e8c37c8787034a) (w 0x8400d8005004a 0x263d2877f1542 0x30ea008c6130021 0x4411a401b844e)) (q (w 0x7d43da4021800e 0x1f8c57f8cc6804b 0x53c32486471082 0x843d180251aaa) (w 0x443cf814b024a 0x12ec1e740118f6a 0x184c26b8161110a 0x6fc08b846a8043)))) (q (q (q (w 0x113c25d8ad30262 0x184c23980c9007e 0x39a012c7b50042 0x6ac012819f04fe) (w 0x10b416883650042 0x1ed4158861308e6 0x1c11a4021800a 0xd0c1398350804b)) (q (w 0x1f543f186b90032 0x1924323864f1082 0x1e8c3c380df029e 0x7d40928021004a) (w 0x52c3da831b0022 0x2a840048073000a 0x5b40cb40118f4a 0x139c491855905c2))) (q (q (w 0x167c5ba856f07ba 0x17f42c283b509aa 0x11cc01f85cf0bba 0x660038005085a) (w 0x862f185710725 0x1b5c2ac816d1145 0x1427385230a52 0x53c4ac8040804b)) (q (w 0x494188831b1442 0xd2413b883e804f 0x33f2015c125131e 0x19ac34181c3117e) (w 0x1445e5865d067e 0x9c071802b009e 0x6401283050ef6 0x5fc18d81250622))))) (q (q (q (q (w 0x14fc239842d00fa 0x2c42e487af064a 0x173c002803f0f46 0x1fb43bb80208033) (w 0xb5434f86a700ee 0x1b2c18d85cf1282 0x173c092882b0622 0x64002803f0f46)) (q (w 0x15cc32986b48033 0x7c1928029018a 0x49418d85cf00e6 0x1f0c514401f8012) (w 0x91c13b884110d2 0xd2432486270812 0x16445d1814d1322 0xd1409283110ef6))) (q (q (w 0x14ba010c79f0f46 0x293432382f31016 0x962e7895b029e 0x8a41dd81790329) (w 0x16b42cb85950312 0x18b404a83dd0126 0x1c0d382810866 0x1fb440585de804f)) (q (w 0x2acc1a486490c8e 0xa609285cf00e6 0xf743ff85950b59 0xa4027862d004e) (w 0x10cc1408025019a 0x7c3d780210152 0x177400282090f46 0xc6c03980190f3e)))) (q (q (q (w 0x4400481250622 0x9441db401f800e 0x1b5c25c84a50ae6 0x25ac49181050786) (w 0xc4400f878705ea 0x1cc2e78009024a 0x192200fc31b0022 0xd140468ab300c2)) (q (w 0xac416880670f46 0x76c1f840218296 0x11408283c30dae 0x84104878705ea) (w 0x14092882b0622 0xc6c2e7800900e6 0x4400c879f003e 0x1e9455080730012))) (q (q (w 0x4617a87428013 0x17cc5ae80891601 0x11ec30980f9163e 0x1ed200cc0070216) (w 0x1e1c00c80118022 0x1dfc22e80050bd2 0x3bc009841e803f 0x1fa43e787431a56)) (q (w 0xa1442088d90f3e 0x27843c387710ee6 0x1cc002850507a2 0x2421a81450efe) (w 0x4e004801f0f46 0x1d40d5824304cd 0x30b45a485b10006 0x1e7c13e842d0036))))))))) (q (q (q (q (q (q (w 0x1534000801703be 0x96c3cc861301f2 0x1e6406b80088007 0x52010c25b003f) (w 0x184c00b801b03de 0x191c396805e802b 0x1b9406783710d62 0x1e7c28281270642)) (q (w 0x77c1228787002a 0x184c07c854d002e 0x9622e80050f6a 0xbd409881110f0d) (w 0x94013c74305c2 0xa600480130042 0xa43d1843500ad 0x4c01080250b9e))) (q (q (w 0x9642a640138012 0x8622e800501f2 0x2d2012c24f004d 0x93c3cf88230106) (w 0x4d40d8841f0efe 0x1de43b882e10206 0x27843a1877b0f0e 0x1428a876507a2)) (q (w 0x943d1824f00e6 0x1ed400f80090efe 0x4c004877f0042 0x6ac04b80a0803f) (w 0x6c616802196ba 0x1e7c21684790df6 0x400b8d3903be 0x9630980f90a9a)))) (q (q (q (w 0x14f400b8d390041 0x184c07c86fb0036 0x463c38011085a 0x1400bc4790045) (w 0x191c2ed84790022 0x52c22e800508ce 0x1e0c0a24005824e 0x4c00480050f46)) (q (w 0x28c3694005803e 0x21c29680888013 0x52008c4790216 0x44004401381f2) (w 0x11e421682490476 0x21c02c4009800e 0x14556401184aa 0x2efc1848088802b))) (q (q (w 0x11f40b581af0502 0x1e1c2798033010e 0x4e411e860d0f56 0x9540ba87b70032) (w 0x5422e877f0f32 0x1422187b500e6 0x6e05280b68033 0x2aa200fc26b16cd)) (q (w 0x640488021800a 0x4ec3588be08033 0xc64279868107de 0x1eac00180128047) (w 0x18340ef87870046 0x11742a687b70296 0x340794003800a 0xfbc09d8647017e))))) (q (q (q (q (w 0x4e09684f30046 0x543cc80030031 0x4c3d540038f6a 0x1e7c0008023873a) (w 0x5422e81450006 0x600c87990f6a 0xe2b982f30ea9 0x16cc20183dd0165)) (q (w 0x21405682810b26 0x66003842d0356 0x4404481930261 0x1a3a008c11104aa) (w 0x40088027989e 0x1eaa008c799002a 0x42ee80110012 0x1eaa004c77f0092))) (q (q (w 0x1e8c3cc800107aa 0x1e1a008c0150012 0x1e8c008828501a2 0x1dfc3cc80150012) (w 0x17840f288808013 0xc4426587410e42 0xfbc34780c7169e 0xdbc29f81390632)) (q (w 0x1e7c3cc800100e6 0xea008c0150012 0x1eac2f487a30272 0x1e6400a80730022) (w 0x46004879f0efe 0xdbc3cc813909a5 0x1e7c008878705ea 0x2600080150012)))) (q (q (q (w 0x44407687450195 0x1d141a980428023 0x10b406585ff0032 0x17743db80110c22) (w 0x440114019800a 0x243db80010bba 0x1422180150f32 0x1eac23c80188023)) (q (w 0x443c3814b15b2 0x463cc80090002 0x3450d829907e5 0x1a9452d864f0e46) (w 0x2bc4f587a70d3e 0xc6409683110006 0x5400887a30007 0x2403980010f32))) (q (q (w 0xec005805c801b 0xb340f2839d025a 0x24000831906de 0x1cc006879f002a) (w 0x1d2c0028d570f32 0x2aca000c0050f6e 0x4c1f78647005e 0xa641bb400989e6)) (q (w 0x743f0883914b6 0x4b421a86b10d66 0x1600287b68017 0x2f1a006c60d03bd) (w 0x1ac40ce87b90306 0x1a943f186670e2e 0xc644f5813909e6 0x1eac0f087a50f0e)))))) (q (q (q (q (w 0x3a008c0010042 0x207c3cf87af0216 0x1ed400680110efe 0x363cc8001000a) (w 0x3e00082790115 0x94c11482830035 0x10640b1814903aa 0x3c3bd81a30106)) (q (w 0x22cc49b83bb0272 0x44440f879f0dbe 0x43d18aab0b8a 0x3e3bf874b000e) (w 0x3c00a80270f55 0x1e6400287a3001a 0x2bb2006c0050b8e 0x1e7c11d83bb0eae))) (q (q (w 0x1454085879b0492 0x1dfc0038005001a 0x240c3400d8f46 0x1e640038001001a) (w 0x171c00240098f56 0x1e92004c009001f 0x66c1074011807e 0x3b43a288290f26)) (q (w 0x191c1c185fa8027 0x3341138d3300de 0x940d583190026 0xb4400b80110f32) (w 0x340a586110bfe 0x2423c803f000a 0x1e7c00285c70002 0x31c55540098f46)))) (q (q (q (w 0x1eb43d587af03c2 0x1e642e180070002 0x142e380050012 0x6dc0de888e801b) (w 0xbd4199820d0d62 0x9e409c83190f0e 0x1e643da877b034a 0x1d5c03c808f0f5a)) (q (w 0x42c124847b0212 0x2aac3bf80070002 0x3400480050f46 0x464000400d801e) (w 0x340048aab0f32 0x110c004c00f000a 0x1eac0348014801b 0x142e380090f32))) (q (q (w 0xd40258786801f 0x243cc80910f4a 0x7c12f4011801a 0x1eb400187af0016) (w 0xc6400380090f3e 0x1e943cf80110efe 0x171c00687990122 0xe0028021001e)) (q (w 0x1e643d2843506cd 0x8400180090002 0x285c7000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h123 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2748055 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z989,(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z184,(R u120 Z1221 120),(R Z2270 u124 124),Z3522⟩,⟨Z496,Z1536,Z2399,Z3724⟩,⟨Z678,Z1800,(R u120 Z2793 120),Z3944⟩⟩,⟨⟨(R u65 Z68 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2047 120),Z3323⟩,⟨Z332,(R (R Z1314 u28 28) u58 58),Z2335,Z3575⟩,⟨Z516,(R u32 (R u15 Z1563 15) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3775⟩,⟨(R (R u15 Z749 15) u16 16),Z1859,(R u120 Z2887 120),Z4115⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R Z2086 u33 33),Z3395⟩,⟨(R u1 Z415 1),Z1384,Z2356,Z3635⟩,⟨Z546,Z1723,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3820⟩,⟨Z903,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z903⟩⟩,⟨⟨Z158,(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),Z3458⟩,⟨Z473,Z1500,Z2377,Z3668⟩,⟨Z612,Z1758,Z2606,Z3874⟩,⟨Z945,Z1958,Z3178,Z945⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1013 u28 28) u52 52),Z2018,(R Z3237 u59 59)⟩,⟨Z261,(R u57 Z1242 57),Z2276,Z3545⟩,⟨Z500,Z1546,Z2409,Z3746⟩,⟨(R Z697 u16 16),(R Z1813 u97 97),Z2823,Z4017⟩⟩,⟨⟨Z88,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2052,Z3331⟩,⟨Z353,(R (R Z1337 u89 89) u122 122),Z2341,Z3591⟩,⟨Z520,(R u15 Z1573 15),Z2471,Z3782⟩,⟨Z821,(R Z1868 u116 116),(R u120 (R Z2906 u116 116) 120),Z4134⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),Z3433⟩,⟨(R u65 Z443 65),Z1423,Z2362,Z3645⟩,⟨(R Z564 u79 79),Z1728,(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨Z923,(R u37 Z1913 37),(R u123 (R u121 Z3039 121) 123),Z923⟩⟩,⟨⟨Z163,Z1180,(R u123 Z2215 123),Z3467⟩,⟨Z477,Z1507,Z2383,Z3703⟩,⟨Z616,Z1765,(R (R Z2616 u52 52) u59 59),Z3878⟩,⟨(R Z957 u17 17),(R u37 Z1962 37),(R Z3183 u58 58),(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1036,Z2029,(R u120 Z3298 120)⟩,⟨Z284,(R Z1256 u17 17),Z2299,Z3563⟩,⟨Z504,(R u32 Z1554 32),Z2416,Z3758⟩,⟨Z711,Z1822,(R (R Z2830 u53 53) u56 56),Z4041⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1081 21),(R u120 Z2056 120),Z3339⟩,⟨Z401,Z1341,Z2345,Z3614⟩,⟨(R u15 Z525 15),(R u32 Z1608 32),Z2481,Z3787⟩,⟨Z883,(R u37 Z1879 37),(R u120 (R Z2910 u116 116) 120),Z4152⟩⟩,⟨⟨Z146,(R u21 Z1142 21),Z2161,Z3439⟩,⟨Z462,(R (R Z1445 u96 96) u124 124),Z2368,Z3654⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1735 u33 33),(R (R Z2567 u52 52) u58 58),Z3840⟩,⟨Z929,(R u101 Z1934 101),(R u57 Z3111 57),Z929⟩⟩,⟨⟨Z175,(R u32 Z1190 32),Z2253,Z3508⟩,⟨Z481,(R u32 Z1514 32),Z2388,Z3712⟩,⟨(R u15 Z621 15),Z1774,Z2770,Z3882⟩,⟨Z969,(R u37 Z1972 37),Z3204,Z969⟩⟩⟩,⟨⟨⟨Z61,(R Z1040 u116 116),Z2042,Z3318⟩,⟨(R u15 Z305 15),(R (R Z1310 u28 28) u58 58),Z2329,Z3569⟩,⟨Z510,(R u32 (R u15 Z1559 15) 32),(R (R Z2456 u44 44) u64 64),Z3763⟩,⟨Z723,(R (R Z1842 u44 44) u52 52),(R u120 Z2840 120),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),(R u57 Z2074 57),Z3375⟩,⟨Z405,(R (R Z1364 u28 28) u59 59),Z2349,Z3618⟩,⟨(R u15 Z531 15),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2485,Z3810⟩,⟨Z897,(R u101 Z1895 101),(R u57 Z2925 57),Z897⟩⟩,⟨⟨Z152,Z1154,(R (R Z2168 u105 105) u122 122),Z3449⟩,⟨Z469,(R u21 Z1458 21),Z2372,Z3661⟩,⟨Z596,Z1752,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3866⟩,⟨Z936,(R u101 Z1939 101),(R u57 Z3124 57),Z936⟩⟩,⟨⟨Z180,(R u32 Z1199 32),Z2260,Z3514⟩,⟨Z489,Z1519,(R u15 Z2392 15),Z3718⟩,⟨Z654,Z1796,(R (R Z2777 u53 53) u56 56),Z3896⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),(R (R Z3209 u122 122) u125 125),(R Z983 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z990,(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z185,(R u120 Z1224 120),(R Z2272 u124 124),Z3524⟩,⟨Z497,Z1543,(R u15 Z2400 15),Z3733⟩,⟨Z681,Z1801,(R u120 Z2794 120),Z3950⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1060 85),Z2048,Z3325⟩,⟨Z333,Z1325,Z2336,Z3577⟩,⟨(R u15 Z517 15),Z1566,Z2464,Z3776⟩,⟨Z814,(R Z1865 u116 116),(R u120 Z2899 120),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),Z2117,Z3412⟩,⟨(R u1 Z417 1),(R u123 Z1387 123),Z2358,Z3637⟩,⟨Z547,Z1724,Z2541,Z3821⟩,⟨(R Z904 u17 17),(R u37 Z1909 37),(R u123 (R u121 Z3036 121) 123),(R Z904 u17 17)⟩⟩,⟨⟨Z159,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3460⟩,⟨Z474,(R u32 Z1501 32),Z2379,Z3670⟩,⟨Z613,(R Z1760 u97 97),Z2607,Z3875⟩,⟨Z946,(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),Z946⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1014 u28 28) u52 52),Z2020,(R Z3261 u125 125)⟩,⟨Z262,(R u57 Z1245 57),(R u37 Z2278 37),Z3546⟩,⟨Z501,(R Z1547 u96 96),Z2411,Z3747⟩,⟨Z698,(R Z1814 u97 97),Z2824,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1077 21),(R u120 Z2053 120),Z3333⟩,⟨Z372,(R (R Z1338 u89 89) u122 122),Z2342,Z3602⟩,⟨Z521,(R (R Z1602 u79 79) u96 96),Z2474,Z3783⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1869 u116 116),(R u120 (R Z2907 u116 116) 120),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1132 21),(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨(R (R Z455 u89 89) u105 105),Z1428,Z2365,Z3651⟩,⟨Z565,Z1729,(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z924,(R u37 Z1915 37),(R u123 (R u121 Z3040 121) 123),Z924⟩⟩,⟨⟨Z164,Z1182,(R Z2218 u105 105),Z3495⟩,⟨Z478,(R u32 Z1511 32),Z2385,Z3707⟩,⟨Z617,Z1770,(R (R Z2618 u52 52) u59 59),Z3879⟩,⟨(R Z959 u17 17),(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1037 u116 116),(R Z2032 u56 56),(R u120 Z3304 120)⟩,⟨Z287,Z1288,(R u101 Z2304 101),Z3564⟩,⟨Z505,(R u32 (R u15 Z1556 15) 32),(R Z2432 u79 79),Z3759⟩,⟨Z713,Z1825,(R u120 Z2837 120),Z4043⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1083 21),(R u120 Z2057 120),Z3341⟩,⟨Z402,Z1355,Z2346,Z3615⟩,⟨Z528,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2482,Z3789⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 (R Z2911 u116 116) 120),Z4153⟩⟩,⟨⟨Z149,(R u21 Z1143 21),(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨Z463,(R u21 Z1449 21),Z2369,Z3656⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1749,Z2586,Z3841⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),(R u57 Z3112 57),(R Z930 u81 81)⟩⟩,⟨⟨Z176,(R u32 Z1193 32),Z2254,Z3509⟩,⟨Z484,(R u32 Z1515 32),(R u15 Z2389 15),Z3713⟩,⟨(R u15 Z622 15),Z1782,Z2771,Z3883⟩,⟨Z970,(R u37 Z1974 37),(R (R Z3205 u122 122) u125 125),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1041 u116 116),(R u120 Z2043 120),Z3319⟩,⟨(R u15 Z308 15),(R (R Z1311 u28 28) u58 58),Z2330,Z3570⟩,⟨Z512,(R u32 Z1560 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩,⟨(R (R u15 Z746 15) u16 16),(R (R Z1843 u44 44) u52 52),(R u120 Z2841 120),Z4103⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1104 85),(R u57 Z2076 57),Z3384⟩,⟨Z406,(R (R Z1365 u28 28) u59 59),Z2351,Z3619⟩,⟨Z532,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2486,Z3813⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2926 57),Z898⟩⟩,⟨⟨Z155,(R u85 Z1156 85),(R Z2169 u122 122),Z3451⟩,⟨Z470,Z1470,Z2373,Z3663⟩,⟨Z597,Z1753,(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨Z941,(R u101 Z1940 101),(R Z3129 u53 53),Z941⟩⟩,⟨⟨Z181,(R Z1205 u56 56),Z2262,Z3515⟩,⟨Z491,Z1525,Z2394,Z3719⟩,⟨(R (R Z665 u69 69) u79 79),Z1797,(R u120 Z2790 120),(R (R Z3915 u60 60) u124 124)⟩,⟨(R Z984 u81 81),(R u101 Z1996 101),(R Z3210 u122 122),(R Z984 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z992,Z2011,(R Z3235 u64 64)⟩,⟨Z186,(R u120 Z1227 120),(R Z2273 u124 124),Z3525⟩,⟨Z498,Z1544,(R u15 Z2401 15),Z3735⟩,⟨Z690,Z1808,(R Z2804 u117 117),Z3954⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1062 85),(R u120 Z2049 120),Z3327⟩,⟨Z336,Z1331,Z2339,Z3578⟩,⟨(R u15 Z518 15),Z1571,Z2465,Z3778⟩,⟨Z816,Z1866,(R u120 Z2900 120),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2135,Z3417⟩,⟨(R u65 Z434 65),(R Z1388 u89 89),Z2359,Z3639⟩,⟨(R Z559 u79 79),Z1726,Z2548,Z3823⟩,⟨(R Z906 u17 17),(R u37 Z1910 37),(R u123 (R u121 Z3037 121) 123),(R Z906 u17 17)⟩⟩,⟨⟨Z160,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3463⟩,⟨Z475,(R u32 Z1503 32),Z2380,Z3689⟩,⟨Z614,(R Z1761 u97 97),Z2613,Z3876⟩,⟨Z954,(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1015 u28 28) u52 52),Z2022,(R u120 Z3292 120)⟩,⟨(R Z270 u5 5),(R u57 Z1248 57),(R u37 Z2285 37),Z3551⟩,⟨Z502,(R Z1550 u96 96),Z2413,Z3749⟩,⟨Z700,(R Z1817 u97 97),Z2826,Z4038⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1078 21),(R u120 Z2054 120),Z3334⟩,⟨(R Z375 u16 16),(R (R Z1339 u89 89) u122 122),Z2343,Z3603⟩,⟨Z522,(R (R Z1603 u79 79) u96 96),Z2477,Z3784⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1870 u116 116),(R u120 (R Z2908 u116 116) 120),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z139,(R u21 Z1133 21),(R Z2142 u58 58),Z3436⟩,⟨Z459,Z1434,Z2366,Z3652⟩,⟨(R (R Z587 u16 16) u44 44),Z1732,(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨Z925,(R u101 Z1932 101),(R u123 (R u121 Z3041 121) 123),Z925⟩⟩,⟨⟨Z172,(R u32 Z1187 32),Z2250,Z3500⟩,⟨Z479,(R u32 Z1512 32),(R u15 Z2386 15),Z3708⟩,⟨Z618,Z1771,(R (R Z2643 u113 113) u116 116),Z3880⟩,⟨Z967,(R u37 Z1970 37),Z3199,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1038 u116 116),(R Z2034 u56 56),(R (R Z3313 u96 96) u124 124)⟩,⟨Z288,Z1296,(R u101 Z2311 101),Z3566⟩,⟨Z506,(R u32 Z1557 32),Z2435,Z3760⟩,⟨Z720,Z1831,(R u120 Z2838 120),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1085 21),(R u57 Z2067 57),Z3351⟩,⟨Z403,Z1358,Z2347,Z3616⟩,⟨(R u15 Z529 15),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2483,Z3791⟩,⟨Z895,(R u101 Z1889 101),(R u57 Z2923 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z150,(R u21 Z1144 21),(R (R Z2166 u105 105) u122 122),Z3446⟩,⟨Z465,(R u21 Z1452 21),Z2370,Z3658⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1750,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3854⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),(R u57 Z3117 57),(R Z932 u81 81)⟩⟩,⟨⟨Z177,Z1194,Z2256,Z3510⟩,⟨Z486,(R u32 Z1516 32),Z2390,Z3715⟩,⟨(R Z643 u5 5),Z1785,Z2773,Z3885⟩,⟨Z971,(R u101 Z1985 101),(R (R Z3206 u122 122) u125 125),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1044 21),(R u120 Z2045 120),Z3321⟩,⟨(R u15 Z309 15),(R (R Z1312 u28 28) u58 58),Z2332,Z3572⟩,⟨(R u15 Z513 15),(R u32 (R u15 Z1561 15) 32),(R (R Z2459 u16 16) u64 64),Z3769⟩,⟨(R (R u15 Z747 15) u16 16),(R (R Z1844 u44 44) u52 52),(R u120 Z2842 120),Z4105⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),(R u57 Z2080 57),Z3388⟩,⟨(R u1 Z408 1),(R (R Z1366 u28 28) u59 59),Z2353,Z3620⟩,⟨Z541,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2487,Z3816⟩,⟨Z899,(R u37 Z1906 37),(R u57 Z2927 57),Z899⟩⟩,⟨⟨Z156,(R u85 Z1157 85),Z2170,Z3454⟩,⟨Z471,(R u85 Z1475 85),Z2374,Z3665⟩,⟨Z603,Z1754,(R (R Z2593 u116 116) u122 122),Z3870⟩,⟨Z943,(R u101 Z1941 101),Z3158,Z943⟩⟩,⟨⟨Z182,(R u120 Z1215 120),Z2264,Z3517⟩,⟨Z492,Z1532,(R u15 Z2395 15),Z3721⟩,⟨(R (R Z668 u69 69) u79 79),Z1798,(R u120 Z2791 120),Z3923⟩,⟨(R Z986 u81 81),(R u101 Z1997 101),Z3211,(R Z986 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1011 u28 28) u52 52),Z2016,(R (R Z3236 u59 59) u64 64)⟩,⟨Z187,(R u57 Z1239 57),(R Z2274 u124 124),Z3540⟩,⟨Z499,Z1545,(R u15 Z2402 15),Z3742⟩,⟨(R Z694 u16 16),Z1809,Z2806,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),(R u120 Z2051 120),Z3328⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1336 u89 89) u122 122),Z2340,Z3579⟩,⟨(R u15 Z519 15),(R u15 Z1572 15),Z2470,Z3780⟩,⟨Z818,(R Z1867 u116 116),(R u120 Z2905 120),Z4132⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),Z3432⟩,⟨(R u65 Z437 65),Z1422,Z2361,Z3641⟩,⟨(R Z560 u79 79),Z1727,Z2560,Z3824⟩,⟨Z920,(R u37 Z1911 37),(R u123 (R u121 Z3038 121) 123),Z920⟩⟩,⟨⟨Z161,(R u85 Z1171 85),(R Z2196 u59 59),Z3465⟩,⟨Z476,(R u32 Z1504 32),Z2382,Z3696⟩,⟨Z615,(R Z1763 u97 97),(R (R Z2615 u52 52) u59 59),Z3877⟩,⟨Z956,(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),Z956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1027,Z2026,Z3293⟩,⟨(R Z272 u5 5),(R u57 Z1251 57),(R u37 Z2287 37),Z3557⟩,⟨Z503,Z1553,Z2414,Z3756⟩,⟨Z709,Z1818,(R (R Z2829 u53 53) u56 56),Z4039⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1080 21),Z2055,Z3337⟩,⟨Z380,(R Z1340 u122 122),Z2344,Z3613⟩,⟨(R u15 Z524 15),(R (R Z1604 u79 79) u96 96),Z2480,Z3786⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1873 37),(R u120 Z2909 120),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z141,(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),Z3437⟩,⟨Z460,(R (R Z1442 u96 96) u124 124),Z2367,Z3653⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1734 u33 33),(R Z2566 u58 58),Z3835⟩,⟨Z927,(R u101 Z1933 101),(R u57 Z3106 57),Z927⟩⟩,⟨⟨Z174,Z1188,Z2251,Z3505⟩,⟨Z480,(R u32 Z1513 32),Z2387,Z3710⟩,⟨(R u15 Z619 15),Z1773,Z2753,Z3881⟩,⟨Z968,(R u37 Z1971 37),Z3200,Z968⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1039 u116 116),(R Z2035 u56 56),Z3317⟩,⟨(R Z298 u69 69),Z1305,(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨Z507,(R u32 Z1558 32),Z2437,Z3762⟩,⟨Z722,(R (R Z1839 u44 44) u52 52),(R u120 Z2839 120),Z4058⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1086 21),(R u57 Z2070 57),Z3372⟩,⟨Z404,(R (R Z1363 u28 28) u59 59),Z2348,Z3617⟩,⟨(R u15 Z530 15),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2484,Z3792⟩,⟨Z896,(R u101 Z1891 101),(R u57 Z2924 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z151,(R u21 Z1145 21),(R (R Z2167 u105 105) u122 122),Z3447⟩,⟨Z466,(R u21 Z1455 21),Z2371,Z3660⟩,⟨Z592,Z1751,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3861⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),(R u57 Z3118 57),(R Z934 u81 81)⟩⟩,⟨⟨Z178,(R u32 Z1196 32),Z2258,Z3512⟩,⟨Z488,Z1518,(R u15 Z2391 15),Z3716⟩,⟨Z650,(R Z1788 u33 33),(R (R Z2776 u53 53) u56 56),Z3886⟩,⟨Z972,(R u101 Z1986 101),(R (R Z3207 u122 122) u125 125),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1050 21),Z2046,Z3322⟩,⟨(R Z323 u5 5),(R Z1313 u58 58),Z2333,Z3574⟩,⟨Z515,(R u32 Z1562 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3773⟩,⟨(R (R u15 Z748 15) u16 16),Z1851,(R Z2858 u117 117),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),(R u57 Z2083 57),Z3390⟩,⟨(R u1 Z411 1),(R Z1367 u59 59),Z2354,Z3632⟩,⟨Z542,Z1712,(R u57 Z2490 57),Z3817⟩,⟨Z901,(R u37 Z1907 37),(R u57 Z2928 57),Z901⟩⟩,⟨⟨Z157,(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3456⟩,⟨Z472,(R u85 Z1481 85),Z2375,Z3666⟩,⟨Z604,Z1755,Z2594,Z3873⟩,⟨Z944,Z1957,Z3166,Z944⟩⟩,⟨⟨Z183,(R u120 Z1218 120),Z2267,Z3521⟩,⟨Z495,Z1533,(R u15 Z2398 15),Z3722⟩,⟨Z671,Z1799,(R u120 Z2792 120),(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),(R Z988 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
