import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2722819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475212896) (lf 57349) (lf 57349)) (lf 15906250925) (lf 123709085573265) (lf 141303956119745)) (node (lf 13892706439) (lf 12617949348) (lf 123160135155916) (lf 3277119)) (node (lf 1253401) (lf 17114325179) (lf 61029808136231) (lf 15771828248)) (node (lf 55528894341157) (lf 43985163288584) (lf 62129856946257) (lf 105565196386356))) (node (node (node (lf 1409359877) (lf 16644923512) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 5503483924) (lf 3350935)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 140202833862871) (lf 3293535)) (node (lf 972865490711117960) (lf 141300197728417) (lf 8121098345) (lf 876572)) (node (lf 10846928735012479320070) (lf 1925327) (lf 1007667) (lf 125356540198966))) (node (node (lf 4764803079) (lf 62126769446929) (lf 136354476007638) (lf 3277083)) (node (lf 29139004465157) (lf 4362575925) (lf 141302345490641) (lf 3187075)) (node (lf 999903581216882830) (lf 630853) (lf 876643) (lf 14362001443)) (node (lf 128104984289445) (lf 15906480325) (lf 17249018089) (lf 136352327729216))) (node (node (lf 1140924423) (lf 8855301943827497320592) (lf 6510321755) (lf 3162411)) (node (lf 47832446984199) (lf 35738356211759) (lf 55531981545509) (lf 131951059927056)) (node (lf 15100813465) (lf 6912794631) (lf 1067481769849749676) (lf 17046986878)) (node (lf 1925293) (lf 1712209) (lf 2089087) (lf 16644595832)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 132506252353681) (lf 1157564758855778496)) (node (lf 44532435656713) (lf 1499191) (lf 69825498701915) (lf 3227975)) (node (lf 18143619751945) (lf 9371810785588751548590) (lf 495453140528185382) (lf 286748)) (node (lf 99517413531813) (lf 647245) (lf 508967238012370992) (lf 123157382692916))) (node (node (node (lf 4630683653) (lf 139654083887216) (lf 4630683653) (lf 4630683653)) (lf 11745419407) (lf 52232641372183) (lf 3178765)) (node (lf 15944596496403) (lf 12819341499) (lf 17114587355) (lf 3309923)) (node (lf 119859250946194) (lf 1153027620231151776) (lf 132506789404841) (lf 17046683676)) (node (lf 127005338443943) (lf 1679437) (lf 67076786634802) (lf 131953610063926))) (node (node (lf 9597689991) (lf 132503030849705) (lf 1794139) (lf 3293473)) (node (lf 83417800140907063963435012) (lf 33538661785629) (lf 141302345441489) (lf 9663963152)) (node (lf 53328528777241) (lf 565253) (lf 1941613) (lf 15301640227)) (node (lf 1044931881915957412) (lf 5436465223) (lf 1007707) (lf 15033172035))) (node (node (lf 1677860873) (lf 3959873587) (lf 6241869853) (lf 3309867)) (node (lf 10268893331) (lf 69823216672815) (lf 486445941139456036) (lf 10200834072)) (node (lf 106113677861009) (lf 1035945575865442498) (lf 62129856897071) (lf 1376323)) (node (lf 1532067) (lf 53331750412305) (lf 69827176546366) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 679955) (lf 3187075)) (node (lf 7674638256168252850312) (lf 34088551858198) (lf 69825364451415) (lf 3244363)) (node (lf 17593863946248) (lf 35738356162593) (lf 66527500755045) (lf 12214255644)) (node (lf 125905424130181) (lf 876635) (lf 141303419314353) (lf 15772057652))) (node (node (lf 10000375941) (lf 16040452239) (lf 51682885550102) (lf 3162391)) (node (lf 1946329107) (lf 35738222026805) (lf 53332690051153) (lf 3309933)) (node (lf 51129505521685) (lf 1597507) (lf 136904835899561) (lf 12080930868)) (node (lf 8486322024707362447522) (lf 6241755205) (lf 2039991) (lf 13087801408))) (node (node (lf 11208351879) (lf 97318390276241) (lf 6376087635) (lf 3227941)) (node (lf 98966046916740) (lf 95507501207548606221221916) (lf 9445746397716005126304) (lf 100065222246416)) (node (lf 35736342700049) (lf 6778560517) (lf 7584194637) (lf 1925155)) (node (lf 1044931881915941000) (lf 7449731143) (lf 8255135803) (lf 15435874371))) (node (node (lf 84122371432581) (lf 33538661834773) (lf 6510321741) (lf 3260721)) (node (lf 12282175639) (lf 12953575611) (lf 129757943210148) (lf 100065759117336)) (node (lf 1335331) (lf 5436399685) (lf 69826438291503) (lf 15302197348)) (node (lf 3288703013) (lf 62128917192781) (lf 141304358969585) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6241804309) (lf 3260675)) (node (lf 3422724115) (lf 1531963) (lf 12913288357382577635406) (lf 3293521)) (node (lf 720660063086346376) (lf 292768064666468384) (lf 8121032807) (lf 14362001436)) (node (lf 30239724199943) (lf 1794253) (lf 9445818464106941382832) (lf 105565330604086))) (node (node (lf 13221798021) (lf 62126769446959) (lf 136904298930391) (lf 3293463)) (node (lf 1946361877) (lf 4094124085) (lf 53332622934096) (lf 3285391)) (node (lf 999887088542466190) (lf 811075) (lf 1117024664621465768) (lf 12886237248)) (node (lf 92919941079177) (lf 14832771277) (lf 1892567) (lf 126456722931776))) (node (node (lf 13356032135) (lf 106114751733905) (lf 14967087323) (lf 3211559)) (node (lf 30238247673863) (lf 103916332548268) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 10625612834976674545680) (lf 5839118407) (lf 110016382146554406048989228) (lf 16107462768)) (node (lf 876591) (lf 16040730831) (lf 8188166236) (lf 1925315))) (node (node (lf 9887652997286160605188) (lf 32988906012692) (lf 6241755165) (lf 3178813)) (node (lf 118209782161559) (lf 12953575599) (lf 1892455) (lf 123155503644696)) (node (lf 811043) (lf 7047012361) (lf 132507192058031) (lf 16107503728)) (node (lf 7315234853) (lf 7583965201) (lf 141304358904001) (lf 126458870415456))))) (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 12684992677) (lf 132506252353741) (lf 141303419248833)) (node (lf 927837190414786694) (lf 12617949332) (lf 15034196172) (lf 3309887)) (node (lf 18143619768341) (lf 12819292335) (lf 495453140528414790) (lf 131951596797976)) (node (lf 55528894275589) (lf 57179302821896) (lf 62129856946225) (lf 12080144436))) (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 50583038361620) (lf 3178761)) (node (lf 10134659219) (lf 4228341787) (lf 15101321431) (lf 3318163)) (node (lf 1270064574820999186) (lf 141300197630113) (lf 132506789404901) (lf 1925148)) (node (lf 10847144907794593103878) (lf 1794243) (lf 811091) (lf 126456051843126))) (node (node (lf 2617434119) (lf 11215908654132681342992) (lf 123159866687640) (lf 3326235)) (node (lf 1946329093) (lf 35738221912093) (lf 123709890961617) (lf 3219847)) (node (lf 1318945) (lf 6778626117) (lf 1007723) (lf 14362632278)) (node (lf 128104447385737) (lf 13758931085) (lf 17249018073) (lf 139650862661696))) (node (node (lf 1677795335) (lf 3691421747) (lf 53332555816989) (lf 3195179)) (node (lf 10256632912558071889926) (lf 69823350956087) (lf 57731139018789) (lf 136349106503696)) (node (lf 12953329809) (lf 56630687948871) (lf 1957999) (lf 12080971828)) (node (lf 1433763) (lf 6510223439) (lf 69827243532351) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 131956697071716) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 1080987069898670284) (lf 1157564758318907584)) (node (lf 44533509398537) (lf 34638307680279) (lf 53332690001999) (lf 3293511)) (node (lf 144128933447761928) (lf 1581121) (lf 1071984270166769830) (lf 1335324)) (node (lf 125905692598437) (lf 745549) (lf 508966138500743216) (lf 125356405981236))) (node (node (node (lf 4630814725) (lf 139654620758136) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 51682885648454) (lf 3178773)) (node (lf 29138736029715) (lf 12819325083) (lf 14967038159) (lf 3342691)) (node (lf 33537319477275) (lf 9445602264933595480224) (lf 136904835915945) (lf 1376291)) (node (lf 100616656707719) (lf 5436448837) (lf 2089209) (lf 136351656640566))) (node (node (lf 10134560903) (lf 106114751783057) (lf 6376104027) (lf 3326241)) (node (lf 99516071190675) (lf 4094074925) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 35736342732817) (lf 6778560517) (lf 7584194661) (lf 15302156388)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 1007675) (lf 15033983072))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 6510321741) (lf 3326251)) (node (lf 100615582834835) (lf 11732417495893935570990) (lf 468429893160960036) (lf 10939990040)) (node (lf 123705863905425) (lf 963883583311200390) (lf 69826572574799) (lf 1597608)) (node (lf 1925307) (lf 6510223437) (lf 69827176415294) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 6107619411) (lf 3195139)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 69825364418639) (lf 3293515)) (node (lf 17593863929864) (lf 35738221944865) (lf 7047274597) (lf 12885426204)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 131953475846196))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 119311441649815) (lf 3211543)) (node (lf 3556941843) (lf 35738222026781) (lf 53332690051105) (lf 3342701)) (node (lf 51131384602653) (lf 565315) (lf 136905372803241) (lf 12214255651)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 2089191) (lf 117660629778496))) (node (node (lf 13355835527) (lf 132503030833321) (lf 8255168603) (lf 3309861)) (node (lf 1237015) (lf 106115557187765) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 53328528744465) (lf 112163408068740) (lf 7584194605) (lf 1335403)) (node (lf 385069) (lf 7449862223) (lf 8255283293) (lf 15436636262))) (node (node (lf 92919001325701) (lf 29140480991253) (lf 53332555702301) (lf 3309873)) (node (lf 14429659287) (lf 140200686117051) (lf 1062977070777794724) (lf 105563317338136)) (node (lf 303139) (lf 7047012421) (lf 110620845065368920025317422) (lf 15436415078)) (node (lf 4094042157) (lf 53331750395921) (lf 141304358969569) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 16107044971) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 6241689621) (lf 3293443)) (node (lf 1812127763) (lf 4228358203) (lf 123710025195735) (lf 3211615)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 66528037642341) (lf 15033171996)) (node (lf 56628540203047) (lf 1925325) (lf 9445818463007429755056) (lf 13087719478))) (node (node (lf 1105927) (lf 62125695688721) (lf 123709622509721) (lf 3326231)) (node (lf 29138736029701) (lf 4094124061) (lf 53332622934048) (lf 3309935)) (node (lf 999903581619568790) (lf 1614019) (lf 1925227) (lf 1597475)) (node (lf 97318121824393) (lf 15906513101) (lf 1892535) (lf 12885778496))) (node (node (lf 7305658333200028598407) (lf 132504104607913) (lf 14832853147) (lf 3227943)) (node (lf 47830433718279) (lf 1564735) (lf 1876069) (lf 125353990062096)) (node (lf 10625756967207516209168) (lf 6912860231) (lf 132507057823949) (lf 16643981347)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 8188166204) (lf 16107044931))) (node (node (lf 112161729912964) (lf 29140413874196) (lf 761885) (lf 3309885)) (node (lf 12282159251) (lf 140200686117039) (lf 61029942616135) (lf 125354526933016)) (node (lf 1351843) (lf 7047094341) (lf 140203907735727) (lf 16644374648)) (node (lf 7315365933) (lf 62128917192721) (lf 141304358772929) (lf 15033262176))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 15906218149) (lf 123709085556881) (lf 1157564758855909600)) (node (lf 1187857) (lf 12148048020) (lf 1826911) (lf 3326271)) (node (lf 13745439023113) (lf 17114325175) (lf 495453140528414758) (lf 136349643374616)) (node (lf 10773132750418740527108) (lf 57179973926920) (lf 508967238281003088) (lf 13087703092))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 6174572564) (lf 3211529)) (node (lf 10403094675) (lf 8254906427) (lf 15101321423) (lf 3342687)) (node (lf 1270064576834273307) (lf 869299194305052832) (lf 136904835916005) (lf 16107044892)) (node (lf 100617059377319) (lf 1925339) (lf 811059) (lf 12214689846))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 136354006220952) (lf 3178785)) (node (lf 3557007381) (lf 4362575917) (lf 141302345474257) (lf 83572547584016)) (node (lf 18143888220177) (lf 5167947781) (lf 1941739) (lf 15033172003)) (node (lf 128104984289417) (lf 14832738445) (lf 140754200363224) (lf 14362001475))) (node (node (lf 1140924421) (lf 3959857203) (lf 761947) (lf 3244331)) (node (lf 10256777027746147745798) (lf 69823350956079) (lf 59930162274341) (lf 139647641436176)) (node (lf 15100813457) (lf 56630687883271) (lf 69826572574823) (lf 12215189558)) (node (lf 1532079) (lf 7583965263) (lf 69826438225983) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 136354743648356) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 712787) (lf 1157561459784024256)) (node (lf 114908697059465) (lf 34638307581975) (lf 69825498701911) (lf 3162443)) (node (lf 17593863946260) (lf 35738356260913) (lf 1908841) (lf 1376284)) (node (lf 99517145063557) (lf 745551) (lf 132507192107185) (lf 126455917625396))) (node (node (lf 10000343173) (lf 12819226767) (lf 51682885648406) (lf 3227925)) (node (lf 1677893651) (lf 104466222637210) (lf 9371954918371161194702) (lf 3178861)) (node (lf 33537051025429) (lf 1153027620231053472) (lf 136905372803301) (lf 1376419)) (node (lf 127005875314855) (lf 6241787981) (lf 2040039) (lf 139650191573046))) (node (node (lf 11208302727) (lf 132504104607919) (lf 6241869907) (lf 3178789)) (node (lf 99516071190661) (lf 4094074909) (lf 8302034753247350751392) (lf 11275468816)) (node (lf 53328528777233) (lf 6778626117) (lf 62129722662989) (lf 15435874339)) (node (lf 1044928033423917192) (lf 7449747535) (lf 8523833435) (lf 15301640259))) (node (node (lf 84122371432583) (lf 92484965266054652776169490) (lf 794717) (lf 3178801)) (node (lf 118207768879251) (lf 11732696719620923932718) (lf 486445941139210276) (lf 11275534360)) (node (lf 123708011454617) (lf 1035941177349128326) (lf 69826572574767) (lf 14362673238)) (node (lf 1053944579064430754) (lf 7583965261) (lf 69826371108926) (lf 14362173526)))) (node (node (node (node (lf 1335431) (lf 131956831289446) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 5839151123) (lf 3227907)) (node (lf 1204243) (lf 34088551759894) (lf 12913153249393756520526) (lf 3342667)) (node (lf 119307280490633) (lf 35738289143856) (lf 66528037642343) (lf 548892)) (node (lf 125906229436549) (lf 1695949) (lf 8892402629997261095088) (lf 136351522422836))) (node (node (lf 11074183301) (lf 1450033) (lf 14564384919) (lf 3227927)) (node (lf 15944596496389) (lf 4362575931) (lf 53332689952801) (lf 3211631)) (node (lf 51131384569877) (lf 581699) (lf 1117024664621465828) (lf 12215148598)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 2089175) (lf 123158187999296))) (node (node (lf 11208417415) (lf 106114751766673) (lf 6376087579) (lf 3326245)) (node (lf 30238247673875) (lf 106115557138605) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 53330676293657) (lf 125357547602052) (lf 7315693645) (lf 1925283)) (node (lf 876589) (lf 14027448519) (lf 8255152189) (lf 1925187))) (node (node (lf 92919001391241) (lf 33538661720085) (lf 6510321693) (lf 3326257)) (node (lf 100615582834823) (lf 106115691372719) (lf 127558718357668) (lf 13087473688)) (node (lf 319523) (lf 4765294601) (lf 110621361578709332567638062) (lf 1376363)) (node (lf 7315267629) (lf 7584096337) (lf 141304358969537) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 16108052592) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 6174687300) (lf 3318163)) (node (lf 3422740499) (lf 4094124083) (lf 15101321435) (lf 3244383)) (node (lf 972865490711134356) (lf 35738154827808) (lf 7584161893) (lf 15301640220)) (node (lf 56628003266567) (lf 1695939) (lf 1007715) (lf 117659958689846))) (node (node (lf 1543577607) (lf 35737416605713) (lf 136903762043033) (lf 3195163)) (node (lf 1677893637) (lf 35738221977645) (lf 53332622835744) (lf 3342703)) (node (lf 999903581619568782) (lf 1630403) (lf 893035) (lf 1335363)) (node (lf 128104984289447) (lf 14027432077) (lf 1761463) (lf 15772155968))) (node (node (lf 1122313) (lf 132503030800529) (lf 1810525) (lf 3309863)) (node (lf 47832447000599) (lf 35738356244535) (lf 59930162520133) (lf 126453501706256)) (node (lf 10805780625) (lf 6912925767) (lf 132507057823917) (lf 16644333688)) (node (lf 1433773) (lf 13893165199) (lf 8188035132) (lf 16107724912))) (node (node (lf 9731956871) (lf 32988905898004) (lf 6241755165) (lf 3211583)) (node (lf 12282159239) (lf 17114341567) (lf 61029808365639) (lf 126454038577176)) (node (lf 1368227) (lf 5436383241) (lf 8855513644349823500462) (lf 17047027838)) (node (lf 11879686309) (lf 101553901350691461298487312) (lf 141303956250849) (lf 15772418144))))) (node (node (node (node (node (lf 548871) (lf 15301697636) (lf 548871) (lf 548871)) (lf 12684992653) (lf 132505178579089) (lf 1157564758855909568)) (node (lf 26940249612297) (lf 103366241058964) (lf 53332690034775) (lf 3350935)) (node (lf 18143619768329) (lf 17114325167) (lf 468430992672604198) (lf 139648178307096)) (node (lf 10773348923200854310916) (lf 57179973910536) (lf 508967238281003056) (lf 117659824472116))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 1761367) (lf 3326217)) (node (lf 1220629) (lf 4501284810151336230938) (lf 17114603743) (lf 3228003)) (node (lf 12550627475) (lf 1153027620231151792) (lf 128108608659625) (lf 16643981340)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 679987) (lf 15772074038))) (node (node (lf 4765048839) (lf 106114751783081) (lf 136354476007576) (lf 3211553)) (node (lf 3556941829) (lf 4362575901) (lf 123709890896033) (lf 9663905808)) (node (lf 35736342732825) (lf 827461) (lf 1958123) (lf 15033720928)) (node (lf 792726454291169416) (lf 1695823) (lf 1040507) (lf 14362894422))) (node (node (lf 1677795333) (lf 3557187603) (lf 6241869853) (lf 3260715)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 486445941139456068) (lf 10200776728)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 62129856897103) (lf 12886278208)) (node (lf 1925295) (lf 62128917192783) (lf 69827176546398) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 745555) (lf 3162371)) (node (lf 6493974569610265067656) (lf 34088551858214) (lf 69825498701903) (lf 3195211)) (node (lf 13745371906056) (lf 35738356260897) (lf 62129454243941) (lf 12080021532)) (node (lf 125906229469349) (lf 876623) (lf 132507057660081) (lf 12080472116))) (node (node (lf 13221568645) (lf 16040583343) (lf 47834259308566) (lf 3326229)) (node (lf 29139004465171) (lf 1548349) (lf 1843297) (lf 3244397)) (node (lf 33537319477269) (lf 1153027620096835744) (lf 132506789388457) (lf 12080021539)) (node (lf 127004935774343) (lf 7315529805) (lf 2040023) (lf 12885450816))) (node (node (lf 13355786375) (lf 106114751766697) (lf 8255152219) (lf 3195173)) (node (lf 83572884127876) (lf 4094009373) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 53330676293661) (lf 5167947781) (lf 62129722662957) (lf 15436374118)) (node (lf 1044931881915957384) (lf 6375989319) (lf 8523833403) (lf 15302418532))) (node (node (lf 92919001325703) (lf 1482805) (lf 6510321693) (lf 3211569)) (node (lf 10268893319) (lf 106115691405495) (lf 129757943210180) (lf 98966247473176)) (node (lf 123708011454609) (lf 1035945575395639430) (lf 69826438291535) (lf 15033761888)) (node (lf 1417261) (lf 5436448785) (lf 1153061708313116862) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 6107586579) (lf 3252619)) (node (lf 1543675923) (lf 104465886920854) (lf 12913288357932669026382) (lf 3178833)) (node (lf 119307817394313) (lf 35738289143840) (lf 7584161895) (lf 1597468)) (node (lf 1368103) (lf 1679555) (lf 9445818464107209818288) (lf 139650057355316))) (node (node (lf 13221666949) (lf 35737416622097) (lf 999917878962077846) (lf 3277079)) (node (lf 29139004497941) (lf 33539064504349) (lf 53332555735073) (lf 3244399)) (node (lf 855771900466610318) (lf 680003) (lf 1080992019110461608) (lf 12885426211)) (node (lf 97318121824421) (lf 3984911095072614285324) (lf 2089143) (lf 125357211287616))) (node (node (lf 13355901063) (lf 132504104607917) (lf 4501428942933745877018) (lf 3162407)) (node (lf 47830433718291) (lf 105565801365676) (lf 6913040483) (lf 117657408552976)) (node (lf 53330676293649) (lf 1630279) (lf 7315693613) (lf 16107044899)) (node (lf 483375) (lf 14966989007) (lf 7315628093) (lf 1597547))) (node (node (lf 756683911430455428) (lf 32988906012708) (lf 761933) (lf 3309875)) (node (lf 118207768879239) (lf 12953575607) (lf 129757741613220) (lf 117657945423896)) (node (lf 417827) (lf 5436399625) (lf 140203907735783) (lf 1925288)) (node (lf 4094009381) (lf 6510223377) (lf 141304358904033) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 16643981419) (lf 1089541) (lf 1089541)) (lf 4058562945784431820814) (lf 6174687252) (lf 3326211)) (node (lf 5570224147) (lf 8254890043) (lf 123710025162959) (lf 3277151)) (node (lf 972865490711134344) (lf 141300197728433) (lf 8121032805) (lf 15435874332)) (node (lf 56628540137479) (lf 1794255) (lf 1007699) (lf 123157516910646))) (node (node (lf 2617319431) (lf 62126769446957) (lf 136904298930329) (lf 3244315)) (node (lf 3556974613) (lf 35738221977629) (lf 53332488618016) (lf 3252619)) (node (lf 999903581619536014) (lf 1613893) (lf 909419) (lf 1597603)) (node (lf 97318121808009) (lf 14832738501) (lf 2039929) (lf 131954281152576))) (node (node (lf 13745036271623) (lf 8855301943827497320616) (lf 6510321755) (lf 3326247)) (node (lf 47832446984211) (lf 69823350956091) (lf 59930162520101) (lf 15771762704)) (node (lf 12953329817) (lf 5839052807) (lf 1080994218401956012) (lf 17046683683)) (node (lf 1417379) (lf 16040714383) (lf 7248511036) (lf 16643981379))) (node (node (lf 11745239183) (lf 103366241058964) (lf 15034196186) (lf 3244351)) (node (lf 14429905047) (lf 12819325111) (lf 56631493189671) (lf 10201423896)) (node (lf 1351717) (lf 57179973926980) (lf 1974385) (lf 100067638165556)) (node (lf 12685025453) (lf 132506252353743) (lf 141303956250817) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa416c35d0855 0x432417c3630916 0x171c2f54831817e 0x20d6206842c9067) (w 0x20de2ec859f0839 0x152c1a3851d09d9 0xbcc17d81ec9073 0xbee2cf85ea85e7)) (q (w 0x98c41dc0bf04f1 0x20fe23884ba907b 0x183c308864d030d 0x6ec19248418012) (w 0x211606e810c9087 0x442423c5650bd1 0x1684148484980d2 0x129424e83a69097))) (q (q (w 0x213e2d3842c909b 0x107a428c2630521 0x3bc00e4853881a 0x58408f485581d2) (w 0xbc417c81ec90af 0xbe60af811e85e3 0x1a3a42cc4d70a05 0x1034215485b8d86)) (q (w 0x217e28a858890bb 0x47c0b082f90f69 0xc16182829690c3 0x1eda431c5a309d5) (w 0x21963b387c10a62 0x179a433c5c70bcd 0x103421048698b3e 0x21b62e385e890d7)))) (q (q (q (w 0x6240c7880903d9 0xb8c2f5486f82f6 0x18f2439c5c710e3 0x18cc071463d8d86) (w 0x21de12781ec90eb 0xa3a43cc26304f5 0xcba10bc21b042e 0x16bc3fa421b84b6)) (q (w 0x187431c487b8b56 0x18e62b2885e8c3b 0xe4c33486a30d25 0xbf4196487d83b6) (w 0x1884335487f82be 0x6ac14b466b83b6 0x16a441c2f71103 0x1694275405b8356))) (q (q (w 0x18d635f8634910b 0x18ea443c5650bd9 0x7f40f6463b8c42 0x1d743f0801c9113) (w 0x1e240b687808fc3 0x1f9c0b687b29117 0x223e12d81d0911b 0x22460bd817d0399)) (q (w 0x4fa449c2e30635 0x128c21b4895894e 0x22662e685ea912f 0x46244dc0a5026d) (w 0x169c210489d82be 0x19a633481da913f 0x2286127818903a1 0x2152451c25b0659))))) (q (q (q (q (w 0x215607987430f8e 0x1772452c5bd0e69 0x1772453c475059a 0xb8c14748a98b8e) (w 0x22b623685dc9157 0x1ad2457c2cd04ed 0x15cc35ac39310b6 0x22ce2d088709163)) (q (w 0x199445ac6bf0c29 0x8142af48b78012 0x74245cc4ef09ea 0x8062af8201040a) (w 0xe4c00488b50d21 0x22d623a84be840b 0x9da45dc2c10bb5 0x167427448bd84c6))) (q (q (w 0x230615785da917f 0x1072461c48d0855 0x231e23688c5868e 0xa3a464c5a5051d) (w 0x14741bf48cb84c6 0x4e41558308919b 0x188430f48cf827e 0x188605384248c3f)) (q (w 0x139a468c5490bb1 0x235620e88d38b46 0x232a46bc5c70bb1 0x31420f48d985c6) (w 0xfd425e48db88de 0x237e16085dc91bb 0x1eda470c0c50dcd 0xb6c46548e3868e)))) (q (q (q (w 0xdae19e836a91cb 0x1ea2473c2af0655 0x12fa474c7a10a96 0x23b60aa88eb87ea) (w 0x1234477c0dd0861 0x23ce2a985da91e3 0x176a47ac2350639 0x34c08848f78b06)) (q (w 0x23ee1a3842491f3 0x13c247ec0b90e1d 0xb0441e48ff91a2 0x171c23688de9203) (w 0x185c30a80089207 0x17642cf841e8c2b 0x2fc482c46d0c2f 0x24260a984be920f))) (q (q (w 0x164c2cc83bb0ac1 0x242e1a3878a8ac3 0x1762486c3470f41 0x6a40f6490f8766) (w 0xc9416d85e89223 0x245611a85831227 0x1c3a48bc0bf10f1 0x152c2ec49198292)) (q (w 0x247624785ea9237 0x242245bc8b703b5 0xfdc25f490987ea 0x24862d08278923f) (w 0x237e46f82c1017e 0x76a491c3f506fd 0x11b447546658cca 0x249e2ce84e6924b)))))) (q (q (q (q (q (w 0xe4a494c1430225 0xb4c0f646918d22 0x24b62cf85dc9257 0xd1c466492f883a) (w 0x24c62378728919b 0x1c32499c46f0849 0x2e4212493588de 0x23aa49cc46f126f)) (q (w 0x90418d493b88de 0x24fe05f827a927b 0x1c4a4a0c0b90e49 0x23f24a1c1550292) (w 0x1a436648fd817e 0x251e19f8420928b 0x44a4a4c5a10bd5 0x11ac20e494b80ce))) (q (q (w 0x18443078008929b 0x18460a488ea8c1f 0x107a4a7c2f70649 0x374217495188de) (w 0x2556157832492a7 0x214a4abc46f0975 0x21724acc46d017e 0x171c48d495b891a)) (q (w 0x257e23684ba92bb 0x4324b0c33f0839 0x1c624b1c0d3014e 0x98c149496588de) (w 0x25a60aa88dc92cf 0x44a4b5c5a70525 0x90418e496d8176 0x9e42d085dc92df)))) (q (q (q (w 0x2dc166827892e3 0x1ca44bac26312e7 0x25e624684b892ef 0x25ee3b6848d0ef9) (w 0x24ea4bec48d0975 0x11bc429493b829e 0x31413c497f818a 0x260e38c8981859a)) (q (w 0xe12052c0a50271 0x2604394498580ba 0x26260628424930f 0x176a4c5c0a7083d) (w 0x261a4c6c5530596 0x4624c3c7ad04c6 0x216c34d498f80ba 0x126624c885b8726))) (q (q (w 0xc624c8c2290105 0x247c37043198482 0x11b425f4993924a 0x265e2cf842a932b) (w 0x24aa4ccc157097d 0x2314407492b85aa 0x267623688a89337 0x17124cfc14d0975)) (q (w 0x10344a949a1887e 0x13d41e084f09347 0x269e206842e934b 0xc724d4c0c50e51) (w 0x23124d5c2c7028e 0x11ec47d49ad88f6 0x11ec2ee49af8172 0x214a4d9c2cd1363))))) (q (q (q (q (w 0x26de06289b588f6 0xeee2cc83bb0b25 0x26e621785a30a05 0xcb4194824b1255) (w 0x26f605c87109377 0x179a4dfc0b91369 0x11ec20f49c18aca 0xd1c43184209387)) (q (w 0xcbc0fe827e938b 0x271e19f84f683fb 0x14124e4c8e30841 0x171c4d849cb89ae) (w 0x273e0bf827e939b 0x27462b7857110f9 0x132a4e9c5a30a0d 0x15944e549d588ba))) (q (q (w 0x27662b2850493af 0x140a4edc24d0659 0x127409449dd8b3a 0x1e143c8884c893b) (w 0xcbc12b82f0909b 0x128c26949df8652 0xffc24f84d293c3 0x27962a585da93c7)) (q (w 0x4724f3c54b09d9 0xcb24f4c11f005a 0x24ac17889eb8442 0x95417849ed85aa) (w 0x8ca12ac329065e 0x27b4178824b00fe 0x8ce12a82d51256 0xbbc17a825703d9)))) (q (q (q (w 0x10ba125c329065e 0x180c2c942ef93a6 0x27be1ae843093db 0x22224f8c35d085d) (w 0x270c39348898446 0x273c27649f3814e 0x27de1fc838693eb 0x24aa30fc61f0011)) (q (w 0xbd449549f9849a 0x1ca217ac32f065a 0xd7428449fb88f6 0x27fe0ca828493fb) (w 0x1622500c3e109a5 0x161a501c3f90aca 0xabc4e74a058aca 0x281e1ae87b8939f))) (q (q (w 0x141a504c3f90b15 0x28361ae8a0b89ae 0x283e15789cd0dcd 0x23a4fec56513f9) (w 0xcb2508c04d00a2 0x269a509c16705e2 0xfe43624a1586ba 0x229614488a48d8b)) (q (w 0xa5a50bc0c51385 0xb1c3884a1985ee 0x2876163871e9437 0x92e17a89f90495) (w 0xbd616a8257065d 0x26424fcc9c30e49 0x5f40d8499180a2 0x15f62a3857c8363))))))) (q (q (q (q (q (q (w 0xdb21b4c33d06d1 0xcec1a9436d867a 0xd5619d835486a7 0x6ca0dac17d0369) (w 0xcf41b741b382fa 0x157e2a2855e86df 0x1562444c17b1111 0x5d40d045598a7a)) (q (w 0x68e0ba81a28343 0xd9a136c17704d9 0x5cc0c24367866a 0x15d629f8574830b) (w 0x13622b9c53f0ae5 0x5cc0c344d98a82 0x220e07e8882830f 0x802506c5131419))) (q (q (w 0x58c12a42018a8a 0x275e28789d684ab 0x8ca4e8c53f13a1 0x145c501423382c6) (w 0x21060b988409407 0x2230dc61b0011 0x186400446138c26 0x186633081da8013)) (q (w 0x76a330c66303b5 0x19dc13641db8cce 0x198e346839284db 0xe4a333c68f0725) (w 0x1a541c946778d26 0x1a3635384d88727 0x1362347c6ab09b1 0x1b0431844d98d52)))) (q (q (q (w 0x195e36086568c63 0x198a30cc6c10c31 0x1b0c32746638d82 0x184e36186128c9f) (w 0x199a330c6c30cc1 0x1afc31646678d86 0x194635f86508c5b 0x1a2232dc6bf0cb5)) (q (w 0x1afc34646898d7e 0x19c635c86708d1b 0x76a004c6b90011 0x1a8c32441db8d72) (w 0x1a2e351868a8c93 0x1a82349c6a30d31 0x1a8c30d46958d46 0x19de35186768c37))) (q (q (w 0x1952342c6870d09 0x1a1c32146558d0e 0x197e343865e8c87 0x18ba313c6870c4d) (w 0x1a1c325462f8d0e 0x19d634386748c97 0x72343c7d90039 0xcec00e439d873a)) (q (w 0x1a6639d801c8677 0x72350c7d70039 0xcf400e43318662 0xe5e1cb801c867b) (w 0x721d1c3a30039 0x1f3c00e46a38ed6 0x1aa63d8801c8d4f 0x72355c7e50039))))) (q (q (q (q (w 0x1f1c00e46b98fba 0x1b063cd801c8d7f 0x72361c7d30039 0x1f2c00e46f58dea) (w 0x1dae3c2801c8e77 0x7236ac6d50039 0x6c1d3401d8e2e 0x1c5e39f83a68037)) (q (w 0xe9a008c011074d 0x1d5438b4017802e 0x1a1e3aa8686874f 0x1a8234cc1710d31) (w 0x1cf419846a18ea6 0x1a3e0bc868e8663 0x1a3226cc17909b1 0x1cb4351468d82f2))) (q (q (w 0x1a9e3a586a68d47 0x1aaa354c7390d51 0x1d6435c46ab8ec2 0x1afe3a186be8d73) (w 0x1b0a360c7350d81 0x1bac37a46c38e9e 0x1c5e3a3873a8deb 0x1b5239cc7310ed5)) (q (w 0x1c2c00e46cb8d96 0x177c2a484f6803b 0x99c13288b68dab 0x5c00d87e08e77) (w 0xa1239fc8210022 0xb5c1414755831e 0x1e1613182788ed7 0x28223cdc2bf0639)))) (q (q (q (w 0x1e323d8c2410a96 0x15dc2c947c786ba 0xd7c30a47cb8a52 0x1f3e2168431082a) (w 0x1f4e3c985650f19 0xa123ebc347101d 0x147c40747d9831a 0x1f9628f87a08fbb)) (q (w 0x287e16082c70e1d 0x1ce2510c51f0f15 0x2822511c0f501d6 0x158c2f44a098a42) (w 0x289e01a8280944b 0x28a6274859d0bb1 0x816208840f0409 0x13aa515c3f5070d))) (q (q (w 0x29c2d1827f02fe 0x9e2516c425083a 0x35430a4a2f913e 0x28ce16d83249463) (w 0xe4a44cc4891131 0x48a51ac3e707e2 0x15342c2409b8136 0x14f429f8586946f)) (q (w 0x28ee05c841e9473 0x28f607380090c6d 0x35451fc26b0521 0x290e2de87aa9483) (w 0x1072522c4dd0b51 0x122425d4a4788be 0xa42525c45f1493 0x118c5244a4d8b4e)))))) (q (q (q (q (q (w 0x2926054861a88c7 0x135c527c5650a05 0x5c00d86a894a3 0x16841474a538022) (w 0x14f429f858494ab 0x5e4274874894af 0x3645184a5982e6 0x296e2b285849463)) (q (w 0x1f3452ec54b09cd 0x176a52fc3330672 0x2792530c53d0a86 0x19e41684a638b8e) (w 0x29962e48a348cf3 0xa6c17681db0d01 0x299e2a185d88d03 0x1772534c2690b51))) (q (q (w 0x29b615d8a6b8b96 0x29be10882130bd1 0x29c619b83330839 0x8441078a5514dd) (w 0x1a5e331869694ab 0x29ce108820f0529 0x177a533c53d14cd 0xd3446a4a7583e6)) (q (w 0x29aa53cc55514ef 0x1142834a6b856a 0x84c10789ca94f7 0x29fe26b84e894fb) (w 0x107c212834d0409 0xf4c2814a8194e2 0x10c53d4a83879e 0x2a1601484ea94f7)))) (q (q (q (w 0x1a42543c4d709cd 0x14fc2f34a8987c6 0x173c2f54a8b8a86 0x15dc2f74a8d85be) (w 0x2a4626b8a7a951f 0x123c25e83cd0bcd 0x155c0f985da9527 0x2a5e16f8316952b)) (q (w 0x2a5254cc9270bb5 0x1c7245fc557117e 0x5c3534a958172 0xe4a54dc0110036) (w 0x7d453a4a9d8766 0x2a7e242843694eb 0x2a7a529c7bd14a5 0x1adc2b94a9f86ae))) (q (q (w 0x14f42a084e69543 0x2a962e785e89547 0x2a9e1d583af106d 0x2aa633b86b10ab1) (w 0x1af42b94aab83f6 0x2abe16288b6955b 0xc6a54bc2b5152d 0x5c35f4ab185ca)) (q (w 0x2ace3f7801b0022 0x115a55ac2af1151 0x103c20e412d825a 0x22ce4598290956f) (w 0x15ca55cc34b0705 0xe7c2404abb8d76 0x2af61e584ba8903 0x2afe24784890ced))))) (q (q (q (q (w 0x2b0624784890d21 0x24aa523c40f148d 0x95411989bb045e 0xfcc25f423382c6) (w 0x95c12681ec84ab 0x95e1fb84bc849b 0x24ba4ddc17b0501 0x2b165168ac3855e)) (q (w 0x11b4563c54b11a9 0x2b2e2e485d89593 0xa0a459c2e31165 0x171c4234a27944e) (w 0xdfc1e784bc959b 0x2e44e14acf87c6 0x506094814095a3 0x139a53eca7d0635))) (q (q (w 0x12f2569c3430aaa 0xd6c1bf4a839506 0x15541a6883695ab 0x2af655e84be95af) (w 0xa3a56cc1b50395 0xa4a56dc2e10336 0x186c5188add833e 0x140a56fc6690cca)) (q (w 0x2a0c570c3cd0792 0x2b8e1a38ac49507 0x612572c5c90bb9 0x2f42124ae783f2) (w 0xfd425c4ae986a2 0x120c1cc847e95d7 0x11fe35685588733 0x38a241c14912ad)))) (q (q (q (w 0x95a576c0090c6e 0x53c4ab4aef82a6 0x2bce069829695e3 0x20a57ac47b0e19) (w 0x8b609d8139045a 0x161a57bc56510cd 0xb540fe4af98a96 0x1c320fec5fb05e6)) (q (w 0x1c40904afb818a 0x1c603886a295fb 0x1b40ae80ef023d 0x159c1ad850295ff) (w 0xbd417983289603 0x2c1628c87729607 0x2c1e08e804b0241 0x2c2611485bb0365))) (q (q (w 0x65c4e9c9d31059 0x27bc16d80d3052e 0x2c2e1ae85191066 0x2c362ae819309e1) (w 0x263a587c5210ef1 0x147c5714b11814e 0x2c4e1ae895a95c7 0x13ba58ac40d1059)) (q (w 0xb1c4544b178a4a 0x24de1a389369633 0x152c58dc3f50b15 0x2c7e2b585e6963b) (w 0x1f3c06b80db0c3d 0x1a42590c6910726 0x13aa591c1850ca2 0xd1c2104b25868e)))))))) (q (q (q (q (q (q (q (w 0x234e4698420964f 0x2ca626b850f09d1 0x2cae23084870975 0xc72596c47111d5) (w 0x107a597c2c514ea 0x297a228c44b08a2 0x21b252fc7cd0a36 0x171c2d44b3185b6)) (q (w 0x2cd616389cc9667 0x43259bc46d14e1 0x53c4754b3982aa 0x108e23d84229677) (w 0x2cf638a8333066e 0x16a247bc8f70bd1 0xce419b8b3f84c6 0x2d0e23d8a709683))) (q (q (w 0x2d162f78231027d 0x2cf659e80c50e29 0x248a38acb430e29 0x248e19983350a42) (w 0x9fa5a1c40909a1 0xa7c5344b47831e 0x31415f8278853f 0xe0a5a5c2631693)) (q (w 0xf6c09f4b4d80ba 0x2d4612d887e969f 0x57c08e4b538bf2 0x2d5e25385ee96ab) (w 0x61a5acc2cd0f09 0xb8c18a4b5b8ca2 0x2d7e034811296bb 0x4725b0c15f0651)))) (q (q (q (w 0x4625b1c43f02da 0xc5a5b2c15d00ea 0x18042e24b6785c6 0x17cc2e24b69887e) (w 0x2db6171884696d7 0x2db25b7c0130251 0x12344394b718b8e 0x2dd6178832496e7)) (q (w 0xb1c5bbc147062d 0x2dee077811896f3 0xcb25bec4a709a1 0xc725bfc1c9044e) (w 0xcd41c14b818296 0xf642f74b838666 0x2341164b8587ae 0x4e408d804907b6))) (q (q (w 0x46e1318980811b 0xa42116c2c511e5 0x23ce13183db85c6 0x2e1e12083f90b11) (w 0x17122afc2090abd 0x5fc2794b898a66 0x2e360a783169717 0xc525c7c46d0839)) (q (w 0x8642ba4b9185b6 0x2e561608a629727 0x215a5cbc1610239 0x2e4414b4b9981f2) (w 0x63c06582849723 0x2e7607881189737 0x293e19c8335149d 0xab2349c6930cb9))))) (q (q (q (q (w 0x4241c14127824e 0x2e7e4278292855b 0xa4c16e8097116d 0xa0245bc28f15b6) (w 0x91c43b4ba1831e 0x142c2dc836a90ef 0xed4225839286d7 0xb9c174887c9747)) (q (w 0x2e9e06e8848974b 0x140c28382190341 0x2c0628b8b009753 0x2eae05980c70c3d) (w 0x1bd25d6c46d125d 0x1c0400880170036 0x29605180a4975f 0x2052155c2ab0251))) (q (q (w 0xa425d8c5190a42 0x2e8a427c0dd109e 0x9e42ed80270c3e 0xa5a5d9c2770bba) (w 0xb40e34bb581e2 0x1cec13c4bb7806a 0xaae15581388e77 0x1772453c5c7114d)) (q (w 0x110408e4bb98596 0x2ef61b884b89777 0x98c133802b15d9 0x2bb620d827904fa) (w 0x177a5adcb5b0cc9 0xf7c2be4bbf83f2 0x2efc13b42318462 0x11c21743df8596)))) (q (q (q (w 0x1c222bec0e10526 0x5d414948af915e 0x1d543a44bbf82ee 0x27fa5e0c5110e56) (w 0xd742834bc3819a 0x27625e2c17902ea 0x2c925e3c17902ea 0x29625e4c17902e6)) (q (w 0x27643a64a598a96 0x1cac293852f0eae 0x2766286817902ea 0x5cc4ec8b250e91) (w 0x1d7a4ecc50d02f2 0x1a624ecc9d90b6e 0x22225e5c0f501d6 0xa5c0e781cd05fe))) (q (q (w 0x33434c81ab00de 0x22264ec87510196 0x2f042de8bc50e81 0x1d6c44485bb0e9a) (w 0x3343ec48898b62 0x1a623ecc8891796 0x432444c0cb019a 0x103459949d9828e)) (q (w 0x1ba44df87089667 0x16f43a047d98fb2 0x10b23ecc72b0fb2 0x5d4455486990d2) (w 0x3745df4bc182ee 0x2f161d9837e977f 0x1d7a5e5c3c106a5 0x5e40bb85ab1666)))))) (q (q (q (q (q (w 0x27020bcc5af0e82 0x179a599c5c7091a 0x1ba25e6c5c7091a 0xfdc45a4bcf977e) (w 0x2f465b286c90e12 0x29c5e9c46d10a5 0x1b240ab8bd097ab 0x1ccc14980d316ca)) (q (w 0x1b260bb81750fb2 0x1caa5e8c5590bb5 0x2efc3748bd50d92 0x1c22364c7d90e66) (w 0x1a625ebc0a7136a 0x2f6608c807300de 0x2e6c3a489ad0e11 0x34c0b0872b17b2))) (q (q (w 0x5dc0ba840d0526 0x1b243a287d90e66 0x1f643998bcf17ae 0x5d42da874082eb) (w 0x1f643998bc10ebe 0x1b262da875e82eb 0x2e82384c8890ea9 0x1d160e481a91256)) (q (w 0x1d24395825b031e 0x1434290851f0eae 0x5e43ad875102e2 0x1d123afc1750e6e) (w 0x1cdc3a8817104b6 0x1d16293818f02ea 0x1d6c3a4851b14b1 0x2efc3994a5982f2)))) (q (q (q (w 0x1d7c5e447338fb2 0x1d1639587450e92 0x29643958bd70ea9 0x16e43a087450eae) (w 0x142c1ea836a8e8b 0x29660af8b748ebf 0x44a5bac2d31741 0x2f1c3644bbf828a)) (q (w 0x1d6c28a87330e82 0x1b263a2874d02f2 0x63c0d388890509 0x1c2603787088e67) (w 0x63c3848733038d 0x5d439b8b7510ee 0xa02399c75102e2 0x1cdc0c787331256))) (q (q (w 0x1cce3a8817102ea 0x1b2639986c90dd1 0x44c34c81431135 0x28c02e80a7005a) (w 0x8a43aa802d0d32 0x1c240da86e9044e 0x14bc0e881c9009a 0x2dd443b86c90eae)) (q (w 0x1f643a88171031e 0x1cac3a281750e6e 0x24ac17989da805b 0x2f220b8cb0305ea) (w 0x1d3401687490a22 0xb60bc875b0e8a 0xb43978173115d 0x2fc20f402d82ee))))) (q (q (q (q (w 0x5d61ae88ee82e7 0xc720bbc5cd0b51 0x1cc090417982aa 0xe601c83528453) (w 0x1a3226cc33909b1 0xce4347468d8672 0x1a662888a0a8d1f 0x2a42364c5111395)) (q (w 0x14f45d146e98a22 0x1cae2878a508e13 0x29fa397c51d0f61 0x11dc56b47338a22) (w 0x5c62fc81708e6f 0x22fa3a0c24716fd 0xe54240474583e2 0x120623b8a78872b))) (q (q (w 0xe4a3a4c477154d 0x29223a6c45f08d6 0x16a23a8c02d016a 0x37c145861f0d1e) (w 0x10b4419835f06ba 0xd2401687150856 0x103420e840d068e 0x1d5e0c1827a8517)) (q (w 0x2d0a3adc40d1189 0x37441a47b18bee 0x22261ae89a28fb3 0x23142108bab0e99) (w 0x35c217489b805a 0x22fe1ae88af882a 0x722477c445099d 0x232428249db8a62)))) (q (q (q (w 0x140a464c2130422 0x292626b8a0b86ba 0x2a6a528c0dd021d 0x168c20f4a799012) (w 0x4c00580d094ff 0x199c34d84969523 0xd0c2a684e69537 0x9ac1494aa78b46)) (q (w 0x243c20e4ad781be 0xa45574b0388ee 0xb420f841d0bba 0x183c31580c8955f) (w 0xf2c1c24b43805a 0x2bf25bfc35910ba 0x32c08e4afd819a 0x11d44544ba381da))) (q (q (w 0xfdc0a684be9783 0x1ca43728bc788ea 0x148428f880a9793 0x2f5e23a86c6979f) (w 0x1c5a5ecc54b1411 0x2f760778bdb81d2 0x1b2a5efc54b14b5 0x1b7c00b80110036)) (q (w 0x2f8e23684b897c3 0x37406f80e11685 0x10941a4820497cb 0xb42eb8551083e) (w 0x83c10c858897cf 0x2fae2cf8b1e97d3 0x3925f6c2c50bb9 0x2fbe148828f0086))))))) (q (q (q (q (q (q (w 0x2fc6025804f086d 0x13a41d9854f10f9 0x17a25f9c02d09d6 0x124c43e4bf59096) (w 0xdfa5fbc02d0922 0x99441d4bf98a3e 0x274601689d09077 0x22307c02d0c1d)) (q (w 0xb43094009805a 0x81601682048c27 0x185230fc02d0c3d 0xb430d4615805a) (w 0x19a601686688c37 0x1992335c02d0cd5 0xb430c4665805a 0x198601686608c33))) (q (q (w 0x1f3a0edc02d03b5 0xb454047cf805a 0x28f60168a3c9503 0x1a0243ec02d10f9) (w 0xb45184681805a 0x2b7e0168ade9463 0x22da590c02d1641 0xb45d248b7805a)) (q (w 0x2bb60168aec974b 0x2eca39dc02d0e75 0xb45d54bb3805a 0xb60168b5a9757) (w 0x2d6e29585311009 0x2fee2b5856f1029 0x2ff630d865d0345 0x61a5ffc61b0cd1)))) (q (q (q (w 0x8f443e4c018c9a 0x301603a81c69807 0x1eb2603cbab0725 0x302e2d88c098b56) (w 0x3036332865b0341 0x2c92607c3f50b11 0x16b440c4c1189ae 0x5c38b4c138b56)) (q (w 0x30563fe801b0022 0x21f260bc61f0725 0x177c2e585c90aaa 0x1b143814c198bba) (w 0x5b421d84d48d8b 0x24460be891089ab 0x306e2dc836d086d 0x9dc13c80271081))) (q (q (w 0x21b410c88ca983b 0x11dc2328ba510fa 0x161260fc2cb0572 0x30862b585e70796) (w 0x147c210827509d9 0x15c42844c23868e 0x2eac346835f033a 0x67643e83930d22)) (q (w 0x1a3624983590855 0xd741af8bab0d1d 0x21d63098874984b 0x36c01181f10e75) (w 0x309e086811304fa 0x2d0a614c18104ed 0xf8c1024c2b812e 0xd041a484bf083e))))) (q (q (q (q (w 0x122c2438690985b 0x30c61098572985f 0x11ec619c0c512e1 0x30de1a08c16986b) (w 0x26d420e80c30162 0x30e61af8359081a 0xd4c01780370241 0x30f629587769877)) (q (w 0x30fe13180dd0521 0x310640e825b0eed 0xe6c277803909e1 0x148462040398a8a) (w 0x311624688329887 0xe2623c2cd0e45 0x162c2a588090a4e 0x16b44108c43046a))) (q (q (w 0xe8412c8be107f2 0x96c40e839b074a 0x6f43bb4c438eee 0x29c4da87229893) (w 0x171c246828a9897 0x313e6238278989b 0x314608f80a30241 0x3ae07580f50d0d)) (q (w 0x1594629c5b51049 0x14546204c55981e 0xb6c5668c4098af 0xbf44128c431026) (w 0x31662b28af89883 0x43a62dc14d1169 0x151c5ab4c5d817e 0x31862a9887c98bf)))) (q (q (q (w 0x317a631c2b90cd1 0x162c1fd87fd0bf6 0x9645f082350a96 0x20741cd83a50742) (w 0x208462b877704b6 0xd4a62fcc410b56 0x63c14284f7006e 0x162a632c5450736)) (q (w 0x305460e83fb0aa6 0x1c045b084a7055e 0x27bc06e80df01c2 0x1e9c632879104c6) (w 0x16d42db84850fde 0xe941d0839b0bde 0x31962a388090faa 0xe6c1d08be31829))) (q (q (w 0x2dbc0414c67874a 0x7ac0f3813b027e 0x9da5b7c3a50742 0x289c0c387910572) (w 0x3a40778687003e 0x21f4328826916de 0x319c2428487185e 0x15442a985690ace)) (q (w 0x1f5429d858b10be 0x30541fd85ab1042 0xe845f08c650bf6 0x1e9a513c39b074a) (w 0x1fbc5138b6f8b6e 0x2e9c3d34a278b6a 0x54c2da85b70fde 0x17ec60a8a27175e)))))) (q (q (q (q (q (w 0x8d4632831f0646 0xe941d0825917c2 0x1ddc12d881d0736 0x31042d5882118ae) (w 0x8d4501432398be 0xe941d0825917c2 0x207419188250736 0x21f2191c77704b6)) (q (w 0xd5c2854a038896 0x2e9e06e8b9e944f 0x2ebe14985a712a5 0x269a5f0c1b709e1) (w 0x37c2164c4181a6 0xc8c621881298af 0x32c06686868647 0x15402881409887))) (q (q (w 0x32c09440558026 0x317e15789cc8283 0x317c14180a71369 0x16e441287ef0e46) (w 0xd1c4044c658b66 0x31a61e58c1698cf 0x13c2635c14f0e45 0x7ac0f3880910de)) (q (w 0x25241474c6d8a8a 0x31c6163872298df 0x29344a94c73862a 0xafc3914a4d81ba) (w 0x31de2d9882498eb 0x8d46394c7985c6 0xc8c3de8c7918f7 0x31f42dd87a698fb)))) (q (q (q (w 0x31fe160831498fb 0x320632c81f70cc1 0x7ec5708adb10f9 0x16842ce85cd075e) (w 0x211c5028589154a 0x1f5429d85150aca 0xb8c63e8813046a 0x1c8a641c3230f7a)) (q (w 0x97436f8c858296 0x2d7418d8c83103a 0xc8c3de823505c6 0x211c2ce8a0a9907) (w 0x207428a8c878aca 0x31f440986df04ba 0x8d4642831a9913 0x1fbc64483230f7a))) (q (q (w 0x321664187a70b7a 0x159428a835d1371 0x2bcc645cc7d1026 0x54436f825d103a) (w 0xc8c3de8bb50e02 0x1ef411a831d05b6 0x258c14b4c8d8646 0xc3c63a87910506)) (q (w 0x2ed43808c8d055e 0x16f43f78c8505b6 0xc8c3de8c830f4e 0xc8c63887bc92c7) (w 0x31f450a8812990b 0x258c41285b50fde 0x32341468a0c991b 0x16dc3d385b50fde))))) (q (q (q (q (w 0x204c6368963104a 0x51c3914c8d98fa 0x8d46468c72991f 0x3062639c3230f7a) (w 0xd8c22984970966 0x1054217842d0b52 0x1f54149819f0c2a 0x198434d866509ae)) (q (w 0xa3445b43638a76 0x6040c1836301c2 0xc7413b827905ba 0x8d43ea853b062a) (w 0x31f4409826315b6 0x1ef463a83230f7a 0x31d413b43638646 0xd8c40484f102fe))) (q (q (w 0x1e9c639879104c6 0x20942da85b70fde 0xc8c3de854512c6 0x22de61a872286c7) (w 0x258e1918c750f79 0xc72639c18d0d0d 0x34c4f84c8d98d6 0x324e01381849923)) (q (w 0x32560fb81fb09d1 0x314a64bc0f30231 0xc8c3de823516ba 0x326e1718c529933) (w 0x32643d380f9052d 0x1ef411a831505b6 0x12c42c540f98646 0xd8c2d588209933)))) (q (q (q (w 0x3fe07f8296993b 0x1c8a64fc2fb1059 0x143c62c4ca188f6 0x32962fe881d1947) (w 0x2d72653c4931765 0x20943de82350582 0x208464e85b10f4e 0xa0264ec32306c6)) (q (w 0x32a60f581e105ae 0x29c655c9c30e45 0xc8c0f581e10ed6 0x1fbc64e8791081a) (w 0xd8e1b188210b5e 0x274a3b5c46d11bd 0x38417748df86ba 0xd8c3bb42ef86ca))) (q (q (w 0x121458a87ee86c7 0x204c2a385ef0b6a 0x121c3f749d398fa 0xad443e84b918aa) (w 0x15a40fd85510bae 0xfd460785670b16 0x55c36f825d103a 0x274c16d83150636)) (q (w 0x1ef411a87d50a76 0x143463e88130646 0x18324e9c3630eee 0x164419184af0b56) (w 0x17624e9c36313a6 0x32a262ac5c908ca 0xab43c24c9d8646 0x1fbc3d3833f06ba))))))))) (q (q (q (q (q (q (q (q (w 0x15142da85b709ee 0x462156cc7d1026 0x1e145b74c419882 0x1fbc1ae8c41014e) (w 0x50c156870101f2 0x32743c882c1063a 0x97c0e281c10a6a 0x79c0f085f30b22)) (q (w 0x204c19187bd046a 0x1ff41b1850d18fa 0xb6c5ab40f993a6 0xc8c3de8c7b0a8e) (w 0x3e64e987fd01f2 0x14c440482351945 0xd8c3bb8533103a 0x31f440980f9104a))) (q (q (w 0x70464188208383 0xab63bb80f9104a 0xd8e36f825d0eed 0xab615685bd0f4d) (w 0x29c391813310a5 0xc6c18a82af0506 0x1fbc19187bd046a 0x4ce14b82db055a)) (q (w 0x204c09980d31429 0x4ce15687ef18fa 0xb0418e815106c5 0xc8c3de8791046a) (w 0x2e421b1c1330e02 0x8d41b180f10582 0xc8c3de81330f22 0xd8e16d8af28267)))) (q (q (q (w 0x97c0428c891916 0x784099881d04c2 0xc8c0e0882103ce 0xab43f780f9104a) (w 0x8d46428b5c8267 0x3e441281330f4e 0x6ca07cc3230f7a 0x2f82099c04d0376)) (q (w 0x6ee07c8545037a 0x3e43d38c830361 0x1af20d8c1e718fa 0x1641b641c18cd6) (w 0x6f40db84f280b3 0x2c1a98777055b 0x164607c85450736 0x171c4e9c9b30e45))) (q (q (w 0x2bce0de8c6d0f22 0x79c40485910366 0x10da2c8cc7d01f2 0x128c0a8806911f2) (w 0x1c0247cc3230f7a 0x97436f88f91732 0x79c63e80f90266 0x28343f781b10eee)) (q (w 0x204c1d080590b22 0x16607c819718fa 0x121430389d50839 0xf8415689c1067e) (w 0x1624404859d0b46 0x97c2b289cb0a0a 0x79c0f08059103a 0x3e40cb82350a8a))))) (q (q (q (q (w 0x178463e88130b7e 0x31f440985190646 0x31f428c881280b3 0x97e57980f88363) (w 0x1ef411a879b0e45 0xd743f742ad8646 0x1e423cdc43b0b23 0xc7415682af0502)) (q (w 0x1c040a881b7046a 0x1b7c02c86990f36 0x272c2b2881d04ba 0x6c407c819704be) (w 0x31f440983230f7a 0x6ec3bb40598eee 0x6ee2da87ee8363 0x3e40cb869906ba))) (q (q (w 0x1644128c7d1026 0xe440440598ffa 0x16607c8c4900b2 0x1dda12fc17f04ed) (w 0x15a443e42ad98da 0x55c0aa806a8ad3 0x184c18e83870c4a 0x814208896307d6)) (q (w 0xd84275889b0306 0x8d43ea853b068e 0x1a644e583d109ae 0xc8c3de80590a22) (w 0x31f440981b11012 0x23ea44dc0f9032e 0x202413f80a708da 0x226c3c880590362)))) (q (q (q (w 0x32320d8c0f9036e 0x16411a81b1055e 0x1663bb83230f7a 0x31f40f385b10369) (w 0x6c607c80591042 0xabc19188f50f79 0x226e19187bd18d6 0x1fbc21f88890e01)) (q (w 0x31f440985af0b8a 0x1e9c0de80591042 0x329407c81b10356 0x208411a85ab104a) (w 0x3e40de8c6d00b2 0xa020d8cc7d1026 0x6dc0d887fd1136 0x16c43d340f981f2))) (q (q (w 0x16ac5ae88248363 0x8d42d882c10f4e 0x3e43c883230f7a 0x1663bb80591042) (w 0x209207cc5c70bb5 0x6de1ae85ab1186 0xd742b280dd1371 0x209459987ee837b)) (q (w 0x16b440985ab0b5e 0x151c02c8593103a 0x15944dc43238a8a 0x204c412851706ba) (w 0x164c40e85ad0b56 0x1fbc2a2854700b2 0x1fbc06e85c50872 0x1c0419187fd0872)))))) (q (q (q (q (q (w 0x10340db88128647 0x10f43fe87ef0b5a 0x171419185c5087e 0xc8e1a3886a836f) (w 0x6dc0d8489b817e 0x143c1fa85848363 0x159401c88090a96 0x17fc40e85ad1026)) (q (w 0x18043fe85f5104a 0x233440441b78362 0x1fbc01c83f506ba 0x20742d688130b5e) (w 0x204a01cc1b10be2 0x16bc3f785ad1626 0x1e9a01cc039104a 0x16b42d8881316e2))) (q (q (w 0x17f440e81b70f7a 0xe43fe85f3104a 0x11844e840398362 0x6de61e80388363) (w 0x1dda47ac17f04f9 0x1caa47cc8090a62 0x14cc3bb496386ba 0x297440e49d58072)) (q (w 0x6dc40984d713aa 0x6de01c850d068e 0x135c2a5834709cd 0x28360a4872293ab) (w 0xe601c81b711f1 0x25e207fc2f701fd 0x2fc51741b787ea 0x2b261a38ac891f3)))) (q (q (q (w 0x4fc029c05306d9 0x17e43e5877695e7 0x26523e5c0590a8a 0x2c4e1f087fd141a) (w 0x1a42da85910709 0x1fba2c8c3e10dbe 0x17bc2da848502ea 0x1f2c409854705fa)) (q (w 0x5d62fc85b70f4e 0x2ec3e5c0ab15bd 0x151c589859696df 0x2c4e40e80590a8a) (w 0xcb25c8c4370fdd 0x229c3914b9985ee 0x319a61ec79117c3 0x1a41f083870a5e))) (q (q (w 0x14342cb84090dbe 0x15142a380590b26 0x28c43324c498eee 0x2c4c624881c98f7) (w 0x3540864b138e02 0x31f62368ae29893 0x31b2585c48d1615 0x30f401c882118fa)) (q (w 0x1ff40ba88250eee 0x30f640e87bd0c06 0x99c087809f0b51 0xe1c1a586150156) (w 0x31b64aa8278813f 0x139a5f0cbe11049 0x2672641c4eb15ce 0x31f43c84c85855e))))) (q (q (q (q (w 0x5d4297880917c2 0xe441086030ffa 0x20743de8c3d0eee 0x123c2b785e682eb) (w 0x1c040ba8b1297c3 0x2c4e0aa899482eb 0x151c2ca83e10e02 0x5d440e80590a8a)) (q (w 0x1c043b58174987b 0x2cbc59184ea9913 0x11b41a38a4715d2 0x2b4c0aa87d50a76) (w 0x14bc40484d71506 0x208428c8155103a 0x30f464487770072 0x204a61ec1750e02))) (q (q (w 0x182461e8c898b66 0xe40ba830b095e 0xd5c1ae8b90987b 0xe44108519070a) (w 0x322e2dc87ee9723 0x204c2dd87a701ba 0x54408880d31722 0x132420486df00d2)) (q (w 0x151c2ca83e10982 0x27a260c0590a8a 0x91403481110dd2 0x29bc33286610cde) (w 0x1f5429d8a97063a 0xb042ed855709ae 0x27e2e380391042 0x132605f8347145d)))) (q (q (q (w 0xd1c1c34b918582 0x15c43a28bfe991b 0xb8c436831b1482 0x1d1654b87d50a76) (w 0x13ac1ad85571645 0x2b14232837f09ce 0x14ec6468067068e 0x1e4426b8ad30faa)) (q (w 0x155c3298184958b 0x2f427384eb0c36 0x44c04b86e9068e 0xe441087d50222) (w 0x2ea20c2c80909ae 0xddc3a283fd0d26 0x2b4c033806900c6 0x20240c284d715c2))) (q (q (w 0x1a4e2328ab6830b 0x323c0c24745868e 0x204c4048b91158a 0x130428685290a5e) (w 0x20743fe85f7104a 0x130630c86ac830b 0xff2591c2671479 0x6143bb43fd8d2e)) (q (w 0x6160ba8701187a 0x1a5e06b80ad021d 0x1b7a61ec3650d31 0x5540a887fd0812) (w 0x209404f8ac4991b 0x32341f084090b22 0x202429488130a1a 0x164c2cb87770a5e))))))) (q (q (q (q (q (q (w 0x20742a2854700b2 0x27c4ca87fc813f 0x6142cb83e1191a 0x207402c85450a8e) (w 0x12fa04fc70102ea 0x5d61f583870762 0x2a920c2c6130cdd 0x11dc2ec459185be)) (q (w 0x1762562c5510b27 0x214a646c5c90896 0x187a647c8350206 0x204a64ec0d701b6) (w 0x7cc43e4ca58b76 0x32be2db8824995b 0x27c2dd881315ee 0x199c55388089963))) (q (q (w 0x142c32c850d0a4e 0x27045f588130346 0x27c3ea853b0a8e 0x2a9e2cf81970eee) (w 0x2fae2d989ef1025 0xd5c2098aa7104a 0x10c42168215008e 0x32c43d380dd173e)) (q (w 0x213c3d34aa78e02 0x2a9e3808aa71962 0x2e92659c5bd0fdd 0x176c23b84650aa6) (w 0x171c3ea853b1152 0x27c16d805912aa 0x15ac64d87bd02ce 0x1fbc3fe85c70bce)))) (q (q (q (w 0x32c43d3809f154e 0x2a9c3f785b5104a 0x202443784f692ab 0x1fbc4198c529963) (w 0x23724aac955154e 0x27c4aa8701141a 0x16240fa858492ab 0x32d619f886a954f)) (q (w 0x2eba65bc0b90e45 0x2ebe06e8041007e 0x269c30f83651949 0x1f5408180ad017a) (w 0x11744774cb98e02 0x2c0c1c98cb910a6 0x181c2e384930922 0x14ec18585b7104a))) (q (q (w 0x2554242857f0faa 0x1fbc2068039013e 0x32341c94cbb8286 0x20241e7854b0902) (w 0x40c65c8755134e 0x1ddc3ea853b014e 0x32ac04f870112aa 0x2a6a655c7ef081a)) (q (w 0x32c265cc7d50a76 0x2adc2a58cb1867e 0x7ac0f3844b191a 0x27c4aa87770a8a) (w 0x32de65b8700956f 0x9ac05082a30249 0xe4c321861f1482 0x294423b8baf004a))))) (q (q (q (q (w 0x32dc4e1886b10a6 0x1e9c06e8953079e 0x25543ea853b1956 0x1c043f78ab7081a) (w 0x16dc24988249957 0x36c01286150d22 0x44c23b87a701ae 0x21ac4298845021a)) (q (w 0x14ec55b8cab196e 0x1c043f789550faa 0x198432c4cab8f22 0x32f60d18269196f) (w 0xa54148856d008e 0x8b45268acd10da 0x27c29d85c705c6 0xc442c44cbf8e02))) (q (q (w 0xf2c1e783d3149a 0x177c1d6858a9983 0x330e2a8830f0622 0x204c1e783d31371) (w 0x1ff265ccc791972 0x17245d94cbb9976 0x2ac4098cb9033e 0x1e141498c791986)) (q (w 0x37461f8cbf1982 0xb0465d87a704c6 0x1fbc4aa87d50a76 0x31e6655809f0e02) (w 0x32e617b82d90649 0x9bc02c81eb03c2 0x31e43de81431956 0x17641d685849977)))) (q (q (q (w 0x26345d24cbf8aa2 0x124c24885e5197e 0x25543ea853b0b8e 0x33063808c3f013e) (w 0x330441285fb0bdd 0x32ec3d38c3f05b6 0x12142a38c790f7a 0x1c043f787fd12aa)) (q (w 0x2fc6134c799956 0x14ec160831d0472 0x27c38087ef0faa 0x32e2613cc791956) (w 0x78461387bd02ce 0x9bc3fe805903d6 0x97c0e34c279956 0x17bc2fd87bd0582))) (q (q (w 0xb6c412819700ba 0x30fc66082930222 0x309c3d3826301ba 0x151c3f78cab18f2) (w 0x12143bb870100b2 0x314a12fc7fd12aa 0x326c2dc8813159a 0x97c04f85bd0f4e)) (q (w 0x31e662f8722984f 0x125434d8ac50ccd 0xc9416d85e90ad6 0x1f5429d8ab718f2) (w 0x171c04f895500b2 0x2b161e7837e92ab 0x1ef40a1842712a9 0x97c629825f184e)))))) (q (q (q (q (q (w 0x160c2c9887c984f 0x14ec55b831b0472 0x15ac04f822d0faa 0x16f43d38c9b0bd2) (w 0x2ade2e3809f152e 0x25563fe816712a9 0x1ef2562c3cb1589 0x97c2138ab712aa)) (q (w 0x255612f8c53184e 0x1e4255bccb70345 0x314c2e3895513a6 0x2834492425f84be) (w 0x97e04f870104be 0x1c0617282df0cd1 0x208404f852104bd 0x27f4409409f8072))) (q (q (w 0x25564ee884684bf 0xa5c2dd819704bd 0x168c2f2842a84bf 0x204c1ae85070a12) (w 0xb6c14b85bb032e 0x310c5b281b293a7 0x4fc2dd80551322 0xe840f581e7052e)) (q (w 0x15604f80f1074a 0x197c5d486e9134d 0x22a42ed84d70e12 0xd746548c7110de) (w 0x79c3bb85bb1026 0x171c14487d503d6 0x3c44e988330926 0xe4410809f0f7a)))) (q (q (q (w 0x103458141b39966 0x46403780829323 0x27c1d081e716ca 0xe94467813b0282) (w 0x79c0f58309013e 0x1cc0c681c68107 0x3bc14a8687032e 0x1ddc04180d301d2)) (q (w 0x178404f805902c2 0x1e9c439848505c6 0x20720a0c7bd0366 0x164196825f0c06) (w 0x20220d9c09f02da 0x3ac40e89e51786 0xc940d98603055e 0x171c02c82f7065a))) (q (q (w 0x3ae659809f02da 0x154c5d28bf7163d 0x176c39184690aa2 0x180c157881d0bba) (w 0xb9c174832d064a 0x1643ea853b05b6 0x6ce04f816d0b8e 0x38406f83490c3d)) (q (w 0x204c1ae89f10706 0x10344c8839318ca 0x1f5429d811900ba 0x312c3d3809f02da) (w 0x2fcc4e789e484bf 0x21f2467c7d50a76 0xabc2ed8ad30aae 0x233c40e8603065e))))) (q (q (q (q (w 0x9a410c89ff1012 0xa4414a86870b4a 0x97c06980e901de 0x17a41e984911896) (w 0x1f5429d81b31066 0x27c0b685c700b2 0x3ae0a080eb0f4e 0x47c4f48bf10d0d)) (q (w 0x2e8c25180f3013e 0x5b407587ef0876 0x204a075c09f0282 0x27a0a0c38506ba) (w 0x311c45b41b382c2 0x3ae3fe80eb0f22 0x47408f806f1885 0x17dc2cb425f813e))) (q (q (w 0x1cbc1c3881d07c2 0x1a1c5cd8809068e 0x1bc03a80730dbe 0x1642a2854700ba) (w 0x65c14a4809813e 0x31043cd8c88916f 0x312c0d987771012 0x1e6e3de8825013e)) (q (w 0x6cc3bb88090241 0x1ff404f879b1896 0x6ce3de80eb104a 0x1640d985fb10fd) (w 0x3ac41287fd013e 0x1e4450b87228367 0x1c8a0d9c40d0366 0x6cc0dd479b818a)))) (q (q (q (w 0xab2075c0eb104a 0x143401c88210a3e 0x20820ddc0eb0367 0xab607580390a32) (w 0x20cc02180df194d 0x171c16088d90522 0x98c3ea853b05c6 0x204c2dd87a71013)) (q (w 0x6ee0dd8791055a 0x151c29089ed1039 0xe441080590a8a 0x3ae075850d0ffa) (w 0xab440981bb1915 0x204c63b80eb0f7a 0xfdc36f40eb855a 0x28ca156c4bd0377))) (q (q (w 0x3ac02c8833190a 0x15416d8c9e8ffb 0x12b424685bb1026 0x109c1d283a1095e) (w 0xab202ac0eb104a 0x123402a814302ba 0x15604f80eb104a 0x20fc18d8c030dbd)) (q (w 0x230c0a1815d07a2 0x17b444c80830432 0xb8c0698c6f05f6 0x2a3402a87a71166) (w 0x27c3ea853b0616 0xe941d084af095a 0x3ac412848d084e 0x50c4af40558eee)))))))) (q (q (q (q (q (q (q (w 0x1ef4075848d0ffa 0x141202ac82500aa 0x15944e080838b3a 0x65c46f8812855b) (w 0xe8604f8bb50b76 0xb6c17d882d1949 0x1e9c075848d0742 0x1543c888251012)) (q (w 0x12340af87fc80ab 0x1ef404f80eb104a 0x1784657405580aa 0x31ac07543a180aa) (w 0x3bc6398ca8895b 0x90436f8b6501d2 0x27c3de8c4b063a 0x20743bb84ad18e2))) (q (q (w 0x6d23fec7bd0f22 0x6340e881c70a52 0x2d9407480ef0d0e 0x27c02c81e700ea) (w 0x95e12b80ea9013 0x21f212ac47104a9 0xc5c108823d05ba 0x1e9c3ea853b063a)) (q (w 0xb8418d423d8742 0xad4162866b046e 0x121c12a8393047a 0x202436f82570916) (w 0x1ff43bb8c4b095a 0x3ac3ea853b0f7a 0x8de3c883a10f4e 0x10bc11ec5c91871)))) (q (q (q (w 0xabc06985dd0e46 0xbf40af83251776 0x109c02c87d50a76 0x27c257846d081a) (w 0x8dc625803901d6 0x38430a423780aa 0x12b656b8b9f04af 0x328425c8a650bb9)) (q (w 0x2b5c5cf80e10c3e 0x1ff607587d50a76 0x1e9c02a828d17d5 0x7e458d48098742) (w 0x20242568665047e 0x1f5429d82dd05c2 0x3ac13c8277004e 0x8dc1d087a704c6))) (q (q (w 0x15341a683b6895b 0x1744348874d146a 0x135c20685a9105e 0x18a433481a300f2) (w 0x187c30d86150cb2 0x37c60e86130c1e 0x90411c814f01c2 0xc5c4658291047e)) (q (w 0x1f5429d84ad062a 0x3ac13c8277004e 0x8dc1d087a704c6 0x7c40ab824480f3) (w 0x184c18a83170cde 0x67c4f780df051a 0x16cc4098adb11be 0x9e413b802700f2))))) (q (q (q (q (w 0x1e9c13180550faa 0x1e607582370742 0x1e21dbc441023d 0x50203cc23718ea) (w 0x1d436f85b307f6 0x1ff40cb81c700ba 0x1ddc04f805500b2 0x9e413b802702fe)) (q (w 0xe843d3826301d6 0x16443f4141846e 0x311c0a044ad813e 0x1ef425685f9103a) (w 0x1e611b805500f2 0x7e418e84b50b15 0x67c1774141847e 0xb6c30685ee85df))) (q (q (w 0x121402a84af0a8e 0x12b6075803900f2 0x3074617854d14ed 0x12cc07080df0c2a) (w 0x50425683170522 0x1e43ea853b103a 0x9e413b80270f7a 0xe843d3826301d6)) (q (w 0x30640c34141846e 0x21f433284710ca2 0x12b607587d50a76 0x7c41ef84b30639) (w 0x98c16e82e1095a 0x61412245d181d6 0x7c40ab80e101be 0xc5c4658291041e)))) (q (q (q (w 0x5042bf85d1062a 0x1f5413c8277004e 0x8dc1d087a704c6 0x1ef403c84870916) (w 0x8dc3de8c7501d6 0x61c32a87088283 0x1f544f285db0bba 0x85410e8504830b)) (q (w 0x16742e584ad041f 0x2074243848b030a 0x16cc40985ef0bf2 0x9dc0138547090a) (w 0x57c19282af04f2 0x15417e805900f2 0x98c075809f0282 0x174611b83a10f4e))) (q (q (w 0x7e40f88c9907bd 0xa3c0cd84ac8c53 0x18a40c285d10b96 0x204c13c8277004e) (w 0x17e42d982af103a 0xbf40af85ef064a 0x121424584870282 0x1e9c11b826300f2)) (q (w 0x1642a380550742 0x32cc02ac0eb013e 0x2fbc004863680f3 0x31f46588bac8283) (w 0x20842a281eb03ce 0xe63bb80eb0072 0x1e43d3879b0f09 0x21ba01cc0390f22)))))) (q (q (q (q (q (w 0x1c8c0e3846f11f6 0x7ac0f380a7022a 0x456075809f00b2 0x3ac0a189570e45) (w 0x2e6c6338386830b 0x1bc36f868707ee 0x27c02e807300ea 0x53436f41e781d6)) (q (w 0x1c8c03d89571422 0x4640668c43022a 0xe6c0f0825f03ce 0x27c075818500b2) (w 0x1fbc04f877701e6 0x7ec2c5405980aa 0x1e446238038830b 0xd1c516403980b2))) (q (q (w 0x7861a3886280b3 0x2d2411bc5a711b5 0x5a40dd84be8737 0x6ee075809f0286) (w 0x310c212803b1859 0x27c3ea853b014e 0x2d9436f43a181d6 0x27c25f83a107ee)) (q (w 0x11bc3de814f0eee 0x1e421d0c0eb0e46 0x1ef439183a10736 0x14409c43a181d6) (w 0xe4242825f022a 0x32c0948c430eee 0x57c1d281eb013e 0x46201cc3a1013e)))) (q (q (q (w 0xe8401c81bb03ce 0x1c8c2378777013e 0x98c627403981d6 0x1c8c01c8791018a) (w 0xe403c87a68073 0x27c02a87ef01e6 0x1e446238c328073 0xe4391846f0366)) (q (w 0xf2c2c4403981d6 0x114615405587a6 0x27e16389b080f3 0x327430f8365085d) (w 0x45622785a881d7 0x1ec209cc3d110cd 0x119457241b3894e 0x187c3a283928377))) (q (q (w 0x7ae2ab85da83cf 0x1c4212fc0b90e19 0xe9639483a18b6e 0x21f435685cb17a1) (w 0x176a227c4650cc6 0x161440d44ad8b96 0x151611a832a8a77 0x43a2a3c2e30bd1)) (q (w 0x1c322abc42f06ea 0x10822e8c40d1386 0xa522abc40d0aae 0xd7c30f46298a02) (w 0xeac25f46878726 0x1c8e12f85d08dbf 0x20cc14d821d05d5 0x9b23bbc8a910ce))))) (q (q (q (q (w 0x26441c9426d8c36 0x1e4624884930b8e 0x9f23cdc155097d 0xbaa0c0c2bd0302) (w 0x1e9e10e83930d0a 0x1a3a0f5c2c503d5 0xad422747b18caa 0x12b2227c46510fa)) (q (w 0xd6460b47bd856a 0x11e460b47d58692 0x16a23f7c0c308ce 0xe4a3fec5430a82) (w 0x14f446b48098682 0x20762e683929027 0xd043ea8c2502ed 0x2086059840d068e))) (q (q (w 0x20962e7829b0bd5 0xd74417c67709b1 0x21be2d4886386b2 0x1a42459c3b10baa) (w 0x1072467c47708ca 0x2a8c3f748099012 0x4b246fc347118a 0x11ec20681bb0b92)) (q (w 0x10341ac88de825b 0x10ac014807891bf 0x1c542068835083a 0x274e01e838480f3) (w 0x27761a0835f0fa9 0x28d41c983b30b15 0x27fe06f80a093db 0x18dc1e780e3085d)))) (q (q (q (w 0x10345d580090726 0x2605980c70e2a 0x1fba31bc0511611 0x148c2774a0d8162) (w 0x284606f8a3e8a47 0xca251fc021070d 0x299601c816d03fa 0x4c609a8131062d)) (q (w 0x7b209ac03905e5 0xe417841ed8072 0xbce01c856085e3 0x24aa2b0c0391171) (w 0xe44ef48b98072 0x92e01c824a9257 0x424efc0391425 0xe400b40118072))) (q (q (w 0x6e01c801a802f 0x8ca0fec03903f9 0xe412642338072 0x5c601c8170849b) (w 0x296243bc03910ed 0xe44884a138072 0x53c36f83928073 0xa438a8b430c3e)) (q (w 0x1c5404b88748dbf 0x1d842d9874e9223 0xcb411288b894b3 0x8962fd816d14ca) (w 0x322532c5cb14d1 0xe4c31789f1012e 0x1be2534c0290e2a 0x1c6a53bc15f02ce))))))) (q (q (q (q (q (q (w 0x8942f74b0982da 0x92a58dc1fd044b 0x2c7e392824b8c06 0xc924c2c9850231) (w 0x4439c4bd1846a 0xa5c31b813e97d7 0xa5a31bc0f105ee 0x264443e4bf181fa)) (q (w 0x19a25f9ca6b17da 0x273c2ef4c0385c2 0x32541684a299452 0x174e2e98a4485a3) (w 0x2a6a33cc6190cf1 0x28342104a45974a 0x306639186ec982f 0x309e38981630d8d))) (q (q (w 0x682616c8b90651 0x186c136865d03ae 0x135c42c850506ca 0x86461e826c8343) (w 0x1af40d0857503ae 0x2ba420f809901d6 0x3ae26b840d0b52 0xcb419482d310ed)) (q (w 0x29dc0d0c2fd0bf6 0x1bac37987070df2 0x2c41b286148aeb 0x107c348842f0186) (w 0x301a240c40d0902 0x2f4c131834d0afa 0x1c5420686ef171e 0x1e5c0b98706980f)))) (q (q (q (w 0x7f42fd822482e7 0x28a20fec72d0ede 0x29c42942258a96 0x30ce131857c9453) (w 0x2eaa5a8cb510f25 0xbd44ef4c3d9866 0x7f2620c60304b6 0x10343b7816d1316)) (q (w 0xcbc16a813483fb 0x4d4194498b865a 0x262c123824f1172 0x25064a087029317) (w 0x2b408489dd0709 0x1d5437d4c438666 0x306447584b51886 0x10345c780a7090e))) (q (q (w 0x63c29784f49887 0x311c54a86fa988f 0x2e3c19f8c431282 0x103420f8c19081a) (w 0x59c38d4a958eb6 0x17ec385898a971f 0x2e45c7871b1317 0x1ca2621cc190aea)) (q (w 0x310c625c7070172 0x69445c4a95952a 0x2a5654a88529887 0x23f4627c8e10ddd) (w 0x313e54a8c4e98a7 0x2fae00d801717d5 0xca4197824f0269 0x2a5447e8c4e98cb))))) (q (q (q (q (w 0x30e43864a9590a6 0x110408e80d3085e 0x7f4257848702be 0x1c5424285bf084e) (w 0x7f6206841f014e 0x564030c0610709 0x27b43258bab13ba 0x313e05980c50e2a)) (q (w 0x2bec3b14c6797a2 0x10343be841f03fa 0x1d5440541fd952a 0x31ae0bd828495f7) (w 0x10bc38a8c390e39 0x2eec3aa840d01a6 0x12bc24388eb0286 0x31c605385bf084e))) (q (q (w 0x2c6e2fd816d1635 0xabc20e833f0da9 0x31c43fb818f168e 0x29c6358b1b081a) (w 0x2d4c57d4b1b890a 0x1c9257dc0a71636 0x307258dc793018a 0x3145844c7187be)) (q (w 0x1bc0da4b099116 0x2bec5a98b1a98e7 0x2c6e3ad8a9503fa 0x2c1c07480730e71) (w 0x29c220811d0242 0xbf46334b538286 0x107447581430202 0x8ec0ac4c67881a)))) (q (q (q (w 0xecc1c9887d0c96 0x17742ef8a750b96 0x10744758715189e 0x319c15780c5081a) (w 0x23ac25a8b530202 0x109c257848b090e 0x2a540fe8afb0b7e 0x1520accb1b0eb6)) (q (w 0x1c5454d887f046a 0xd0422987890bf6 0x3194157892f0bba 0x8ee39887890bf6) (w 0x21fe63285fb0e35 0xf2c21780d31309 0x114c1d98a9b079e 0x1c5420e85dd0bbe))) (q (q (w 0x314206887f055e 0x2c6c0ac8b090476 0x7f4053875b15f6 0xbf4194487f952a) (w 0x30cc1ef8c1d055e 0x16dc2fd86c104c6 0x6400780150e8e 0x2c2411d80b310fe)) (q (w 0x103457d8b1b02b2 0x2a540fe87150eb6 0x62c2ae84f282b3 0x26a43cb423b8a5e) (w 0x63c3a088b890ff 0x2d1c15786d4930b 0x274c21746d5831e 0x1b5443f49d38796)))))) (q (q (q (q (q (w 0x564407841d067e 0x7f43ad840d014e 0x314389415990a6 0xcfc36a878103fb) (w 0x1edc053840d083a 0x214c3ad81590ece 0x21fe05f88e082b3 0x2386008801b0d45)) (q (w 0x1c4a53ac8770659 0xc1c0f64a958172 0x204155813e95f7 0x16cc3d1408181de) (w 0x1dfc05f86f08557 0x2c6e2068c3c9613 0x28c40888baf0c29 0x2c2458d86ef015a))) (q (q (w 0x18540708a7296a7 0x2ebe1708a110636 0x1bea61ecb2f0cd1 0x2d4c1c94c4f918a) (w 0x122c1d584b5185e 0x31c25a9c029090e 0xb0461980b304c6 0x2d4c3cd8c070dde)) (q (w 0x214c243848b1612 0x2d4e538840d083a 0x2ebc603ca6b1879 0x243261ec765175f) (w 0xcfc61e8c47175e 0x29ec5d44c478052 0xb8453481a298cf 0x3240028a1115ae)))) (q (q (q (w 0x122c617862d0cb6 0x160a78029090e 0x1944316c4e5030d 0x1684617827707be) (w 0xb042ef85dd0766 0x84418b4a698ec6 0xb04603cc07063a 0x29c45d7877f18eb)) (q (w 0x214c206841d0052 0x12d461786770b6e 0x29c4243848b0756 0x48263bc40d083a) (w 0x29c36880750882 0x31e458d800498f3 0x12bc2df84270726 0x107453884870916))) (q (q (w 0x55c0a18101081a 0x322616085de98f3 0xc3c4254c8b8efe 0x31e264ac9910bbe) (w 0x29c40148a690682 0x19dc0028c3c98f3 0xa4243848b185e 0xc3c5f2884a987b)) (q (w 0x264425f85df029e 0x1d9461e83ab0766 0xa453887230b6e 0x564429840d083a) (w 0x187c020842e8e47 0x5540568c9d0222 0x145d7484b881a 0x19dc42586f1187b))))) (q (q (q (q (w 0x121c2458c2f0726 0x103420e802914e2 0x1e6c36a86fa9933 0x326e19f834d0756) (w 0x29c64d85b71931 0x564429840d083a 0x1ea2391c26f0e46 0x10745388c4711d6)) (q (w 0xe92623c853081a 0x2eba1d2cc47029e 0x103420e802914e2 0x19dc1d2800510a6) (w 0x29c4243848b185e 0x564429840d083a 0x16391810104de 0x32521d2c6d50f41))) (q (q (w 0x1c8e206841d0766 0x103420e83410009 0x168413b40058b6e 0x31dc63c84be988f) (w 0x1074429800516a6 0x162db8159081a 0x1e6c42583ab0725 0x103420e802914e2)) (q (w 0x19dc61e479b90a6 0xa4243848b185e 0xd3436a880e9097 0x29c4053826f1096) (w 0x1df4206841d067e 0x2c6c54e8c888dab 0x143d686d50f2e 0x29c4206841d10a6)))) (q (q (q (w 0x56424584870f36 0x120437486de8dab 0x16ec40c87290162 0x143be8755101e) (w 0x107442980a704de 0x121c3cd8a71081a 0x120636a81590916 0x31d45b281570dc9)) (q (w 0x14383879701e2 0x122c243879b014e 0xa42408a690daa 0x103420e8a7110a6) (w 0xecc64446d582b2 0x1436a87970cee 0x121c20e8a710902 0x160ac840d0916))) (q (q (w 0xe92240c7151535 0x214c05386d5868e 0x3064206841d067e 0x52c0358b7e8dbf) (w 0x183c30d8623180e 0x188e5f280e1058e 0x25c38a86df12a6 0xa424083cf085e)) (q (w 0x564002826f083a 0xaaa240c853081a 0x1bc41d2822501d6 0x107419f826f0e2a) (w 0x306442980a7081a 0x1d7 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,311997463817137343127475683415),(4,17614197995917986236759108926377730054),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,32040223829836485148057604),(28,1040433780048076967),(41,126457663250575),(42,508963938873499696),(44,846776242728116316),(45,59848580340445931772117127),(48,468418346409402375),(56,6198795139783477764230),(60,28413151353695104925892629),(64,67103426701361150625464455),(65,554003234286264358),(70,549710667148427715454281367700),(77,1270064574820999191),(79,8187813917),(82,999887088206897294),(117,2843592768452639536638448696824517387048566838),(124,8523710524),(127,118210453495974),(138,441403896880578610),(141,3691421725),(147,104466222637203),(150,423388398590599189),(152,418870503634346005),(153,1035925232752582793),(154,1148524020670759074),(156,69825297244231),(160,1744450652739608897723787269685252),(172,311997463817137342027762688064),(184,9408924951217087725728),(185,9371756720948719091794),(186,468427692728123400),(187,572011034853392434),(188,436884902009765913),(192,454899300049461268),(194,4169432579004164341805),(195,1315106069726666756),(206,95042366073926828306492360847609303329589477415157781),(208,77077322904560024413290656),(209,1324114368627269638),(216,2576140873485902440565880637571116),(217,9408924968811890999441),(218,1035927981531652230),(219,572019281593335895),(221,745532),(222,38387564205356126589870105),(224,1652879341253935148),(237,1806001728584532012),(240,57181383319588),(243,262473816583480273020737601540),(245,67076987822125),(246,102266259734690),(254,105557411667989),(256,8855504636049311998088),(258,32039596730626465721270276),(263,468430992672546863),(267,30239925592079),(269,9445818439364976648352),(274,6678387949557095637084),(276,7969754636150751002757),(278,67077793128493),(280,131957436235919),(281,1153027619626958993),(283,53329871134749),(285,1085493417432424617),(286,37178380077272472786321437),(293,72846082535909922618753184),(294,1085473625552068770),(298,53331481591825),(299,119989097627488584571437060),(303,11274493973),(310,163425616602537183589726994436),(325,4686022485559986544695),(335,441397847553171511),(342,4685981958661636603942),(360,6409498956811092008436259306766364),(375,468430991934283783),(376,106115691282594),(377,77380144857964065150337196),(378,9445818439364506919072),(380,972883632652992648),(381,69825297276990),(386,140200014823574),(396,4169256928723025002513),(401,6778707988),(408,80273342496835),(413,887298196832829572),(414,896305396087570564),(425,13691822212),(426,15302434948),(433,100616454529047),(435,12027736550504854511622),(436,126458200178887),(437,8781695141206715318406),(438,126457663250566),(439,126458200121478),(457,15053020595190753755202),(458,15034196175),(459,923326993851793540),(460,1835229),(461,53330676457501),(462,932334193106534532),(464,17113202716),(465,986377388634980484),(467,119860593524899),(475,74961665921310322167300232),(477,9445818464106941358256),(493,571992890495352854),(495,50581092057133),(510,2271892347914856037619194541916176),(529,45084540379156),(551,18611342124022927558134717719314284588),(552,6376087572),(561,572010485097168925),(575,14315177864286972772396),(576,2029614202757825268464289420305007074697994316),(577,53332622417945),(588,311992929939422362203222278210),(590,1013432524188377234),(598,7248248891),(608,1643872141999194156),(612,55529364168729),(618,77379554481079565961142425),(620,222108194734179),(657,1085497268072390852),(669,8854932610720404930640),(674,9445602264933595349041),(675,572024230267854903),(683,47830433710100),(684,13429734148748914294828),(687,131957301805245),(688,1080991469287342276),(692,18777597050402363529304283675741339692),(697,13503521126143398363182),(698,54710129021675303019741208),(702,391858251249369095),(712,69826370871355),(713,8188166221),(744,11275001876),(745,4021845122763840856114),(775,1751936540138848260),(776,508960090381066265),(777,1769950938648330244),(778,1787965337157812228),(779,7248510996),(780,1751958533056086060),(781,1823994134176776196),(782,3318039),(783,1842008532686258180),(784,9999974468),(785,79328117647818124569281116647234073649300248681660420),(787,3350793),(788,4095641094161963606038),(790,10773389469341865779204),(791,3350805),(792,3186967),(794,3252503),(795,8191223664071712964761),(796,4686017992406457778224),(797,3350807),(798,3219739),(801,3350811),(804,3318049),(805,3350817),(807,3219749),(808,3252517),(810,3350821),(811,3186983),(813,3252519),(815,3350823),(816,1769972931565568044),(817,14352044320389790793794),(818,1783483730447679532),(819,14499618272979467206722),(820,1819512527466643500),(821,1842030525603495980),(824,3285297),(826,3350833),(827,14942340130748496445506),(828,262462633392378466706752110620),(832,38085074315869460290191404),(834,3350847),(835,2150158273491163044394182490865668),(836,3252551),(837,3318087),(838,69824827506767),(839,224307217989731),(840,14610298737421724516418),(841,745540),(842,3318111),(843,47830433685512),(844,544992186539229222),(848,80273342496875),(849,92368775725188),(851,1026900988382969956),(852,864771401797632064),(853,1143994578694602878),(858,13540387581146570522690),(860,1080944183911415920),(863,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,1080947483116970008),(868,544996034964398118),(869,657604719426961424),(874,485327508203144077777824161846),(884,544992186538844167),(890,684627416702812184),(896,14905541226988472623148),(900,15053034108739421585474),(906,67),(907,1008886589873487968),(913,27808503931418205606912022),(917,572019281996062790),(919,62129185497105),(921,544994935452770340),(923,827469),(924,810728206269186100),(925,2150098844208105591415719610859524),(927,1117012568181407864),(928,77379812613877415105822880),(930,827483),(932,663629),(934,15053020599040051101762),(936,14942159953224739758086),(938,125906229469332),(939,454892702778163205),(941,6778749015),(943,8781695141206916644998),(949,53330676457497),(955,11732701239715171926070),(962,32989040254996),(968,15053115179580162498626),(979,18445188599786478742658568088633950262),(984,161085299392611),(990,7248289851),(995,1035926876180766772),(997,1182079702824601934320332160512943456423944196),(999,14647138180723541983236),(1001,8855473082259450224692),(1002,2150158273491089234898790004178950),(1003,139653278580805),(1004,51682885427225),(1006,1144039658134380649),(1008,1116972980930379896),(1010,1026920778719633462),(1015,262471398731795987425350795270),(1022,7181320242),(1028,123314344724816451489873986),(1033,8523702364),(1038,123315119627687931564097602),(1040,21103644583926554374315151878623764486),(1042,69825297096763),(1046,56631157776466),(1047,262474119626695511910847709250),(1048,29139205824534),(1049,8523595838),(1050,6308945942),(1051,7248511044),(1052,7584129060),(1053,32989308690457),(1054,32989040255001),(1055,53332622811168),(1056,30225580658762184805892100),(1057,58337681405923517195878537),(1058,391843406298685460),(1059,572024230469492798),(1060,17593863946257),(1062,1013432525396541492),(1063,423386197889835033),(1064,34088551882774),(1065,6174728212),(1066,84122774044758),(1067,1013428673683046536),(1068,495453140528439366),(1069,12950091770787864870978),(1070,6308945990),(1071,4464621033075656753200),(1072,7969682573058013659200),(1073,262473515126851682402793218114),(1074,1049444274347475008),(1075,8523726942),(1076,572017632124526614),(1077,5839028244),(1078,8523726910),(1079,20272877118753166036968185995280793650),(1080,572024229194113079),(1081,69825297129527),(1082,19949268380100378662846468),(1083,869296994543542434),(1084,30240126828564),(1085,16711139414),(1086,262470492037476332793191841836),(1087,10200981525),(1088,855784545856962695),(1089,106115154387079),(1090,468429891147554852),(1091,572019281996005438),(1092,56630687752217),(1093,6641553030194527731764),(1094,7895931627206777421888),(1095,8892375584755768656008),(1096,127554691555464),(1097,571992890495336480),(1098,9408852891972372971662),(1099,1013428677844189334),(1100,69825498669118),(1101,55531176108057),(1102,869278850789572744),(1103,4563820564),(1104,8560158544446727987336),(1105,9445818439365110866080),(1106,14429905059),(1107,69825498357789),(1108,8523579452),(1109,571992890495352870),(1110,8188076092),(1111,47833453633555),(1112,2271904730338006202848682145497134),(1113,144296340810912168600721011455683478396978),(1114,53331682918429),(1115,91813382119446),(1116,869298644079460514),(1117,67077457584181),(1118,32989040255012),(1119,56630687506451),(1120,12684574828),(1121,572010484829143110),(1122,6778749010),(1123,6778789970),(1124,3837386668333064380454),(1125,34088551882790),(1126,62129185620038),(1127,1783483732796751938),(1128,15905800284),(1129,486445941139210260),(1130,486445941139406916),(1131,8523710556),(1132,571992890495377446),(1133,53331817308189),(1134,62128917299232),(1135,2109620688964465682436214797516806),(1136,981897982156013702),(1137,125357211033664),(1138,105007051874342),(1139,9445602264932790042685),(1140,1080989267109191734),(1141,62128917282848),(1142,508960090381361177),(1143,633900261816965561004399526040),(1144,4685909891719534927897),(1145,571992890495377430),(1146,90713736257556),(1147,4686022496003333521457),(1148,37387422310425),(1149,6778748948),(1150,12079800341),(1151,1044961018638188636),(1152,35737819324441),(1153,69825498456117),(1154,7248551956),(1155,59380137893913),(1156,508960090381033489),(1157,125356405727284),(1158,125356539945014),(1159,67076383940677),(1160,1992356458997481521156),(1161,58337607564899076342235246),(1162,477901680581208801499799199793),(1163,30240126828569),(1164,810701262730567705),(1165,67077793423452),(1166,572024229395554366),(1167,53332488224785),(1168,67623992074260),(1169,66528037576771),(1170,7584096288),(1171,554002134774620228),(1172,88512363921416),(1173,9445818439364976591008),(1174,6174695484),(1175,6174572604),(1176,139646433239133),(1177,53330877587476),(1178,11275083869),(1179,55531511455769),(1180,53330877587481),(1181,62128917061661),(1182,508942496181780497),(1183,29140413874201),(1184,131951596797973),(1185,105559626096665),(1186,92368640614409),(1187,13221117972),(1188,69825297104947),(1189,17593863929861),(1190,53331817504836),(1191,869298094457880736),(1192,53331817111572),(1193,391858252256043033),(1194,38387564232378275183771710),(1195,53332622442525),(1196,53332152852505),(1197,69825498636358),(1198,69826572492892),(1199,6510329888),(1200,13221199954),(1201,572019281996062807),(1202,117654254493782),(1203,30240126844950),(1204,508960090515578905),(1205,45633423851542),(1206,238708374114467845),(1207,508942496047562769),(1208,50581561843732),(1209,29140413816857),(1210,30240126771225),(1211,1143983578276077593),(1212,572010485164728400),(1213,1144031964371361887),(1214,572010485164728352),(1215,53332152852509),(1216,3557179421),(1217,117653515968562),(1218,5192871331931180512407868379775136),(1219,139650191573045),(1220,50582098714653),(1221,77077322904560024413274140),(1222,67077793030189),(1223,720660063086346249),(1224,8187994189),(1225,1080943081916432416),(1226,6510215200),(1227,67626274054214),(1228,436899746759057425),(1229,1144039658134143058),(1230,8523620412),(1231,436900847075696657),(1232,1153058409375604889),(1233,47833453879321),(1234,127558718431396),(1235,5839044630),(1236,139646432878613),(1237,35737349365785),(1238,6778667037),(1239,6778232857),(1240,8187772957),(1241,8187715613),(1242,5838708756),(1243,5838905373),(1244,4058752127208035762198),(1245,12617949347),(1246,100059182211093),(1247,5838708761),(1248,572024230469492830),(1249,5503164436),(1250,57181382934548),(1251,129757741350981),(1252,1026926273660190740),(1253,495453140528439334),(1254,8523317277),(1255,99515734925349),(1256,314470321470415540720478142508),(1257,31435576583212616217313287),(1258,62129387135077),(1259,572019281996062758),(1260,292749920375586836),(1261,9187509969790390550692),(1262,32039855025573145724076050),(1263,9445746381770133438626),(1264,9445746394417134698656),(1265,77380144799408473029337248),(1266,67077793423420),(1267,508963939276062756),(1268,972865490711134341),(1269,9445602264932722991264),(1270,67792919959790646135736381902550482992),(1271,56631157776406),(1272,56630687973398),(1273,136349442048082),(1274,56826191909834379527757892),(1275,508963937061052424),(1276,131948912197652),(1277,17046683741),(1278,4685981958661636546598),(1279,26297162090371741957390355),(1280,9445746397715736297553),(1281,2150170654704944627616125928456236),(1282,4685981960860727042096),(1283,1035933473250533440),(1284,544997684566949905),(1285,495453140528414807),(1286,32039965665502439871258630),(1287,103914050412568),(1288,47832917008403),(1289,7121289985950399873177),(1290,6912925718),(1291,5503361053),(1292,106115154362518),(1293,100059920703542),(1294,126450682830909),(1295,12080128061),(1296,1026919679208005684),(1297,6752319063033396625460),(1298,131400163344446),(1299,1071984270166507591),(1300,9999974487),(1301,508963939007627272),(1302,6936790980428728860740),(1303,37387422310420),(1304,14647012062339038109700),(1305,869298093987987519),(1306,123314603042287727034376258),(1307,4169459613798752714829),(1308,62129588469808),(1309,50583038042137),(1310,25994340335139282386731012),(1311,468418346275217413),(1312,34088551653395),(1313,136353871233078),(1314,17614218290707897049534109230584750124),(1315,6510305348),(1316,495453140528439383),(1317,69825498669088),(1318,391851654649405465),(1319,572019282063188035),(1320,391843405828882440),(1321,981897982156210240),(1322,69822679752751),(1323,62129588469840),(1324,10939777126),(1325,4685981960860727042128),(1326,508963939276308548),(1327,125352446664771),(1328,876604),(1329,69826572492860),(1330,53881573171255),(1331,876636),(1333,6174548027),(1334,6174498845),(1335,69827176046639),(1336,753731),(1337,30239858483222),(1338,77378373754334914192621728),(1339,106113677393944),(1340,1026940575633997924),(1341,468430992672219143),(1342,31435871794158843363450912),(1343,6644531220),(1344,32040260876464610472935428),(1345,3837386691975785865248),(1346,3837377684772437008389),(1347,486445941273698372),(1348,119687567288490562035482690),(1349,8523702366),(1350,69825297129531),(1351,9445881516150925017278),(1352,12080816263),(1353,572024229395554336),(1354,105557411438613),(1355,69823350923296),(1356,486445941139210300),(1357,311992929976338370547801489474),(1359,972895727079120967),(1360,14610325770565971460142),(1361,58830852235332),(1362,69826370846779),(1363,508967238012370989),(1364,2271899778577775274351287710793772),(1365,2271899778577775274351287710793789),(1366,15053047628335000698926),(1367,20272877098943706781923050151796162566),(1368,571992890025566240),(1369,981902380337037398),(1370,12684615772),(1371,32040297616812779986280454),(1372,468429891281420293),(1373,14905473675745324285998),(1374,53332488609824),(1375,122408425186410819356295234),(1376,119688342092277903713206338),(1377,12684329028),(1378,57180980633668),(1379,508963939276259396),(1380,62129387118689),(1381,7248511067),(1382,69826572509246),(1383,468427692862636064),(1384,5503164441),(1385,57181383442509),(1386,468430991464718404),(1387,47832447107091),(1388,4706088535477877643381044008779910),(1389,463906499438460975),(1390,463901001544548359),(1391,144296838723706290810476723457673614475268),(1392,468430992672694351),(1393,99513923313756),(1394,6174761020),(1395,1315111018065862660),(1396,55531511422981),(1397,62128917299292),(1398,230277703712709546330472767494),(1399,53332622385169),(1400,53332622712861),(1401,69521425910060841983803542),(1402,1376349),(1403,69826572509278),(1404,508967238012543024),(1405,1148522920823586978),(1406,7969808679346279424133),(1407,118757524643975),(1408,62129319985231),(1409,8187953229),(1410,126455112474729),(1411,972865490711117959),(1412,819754098428919829),(1413,6752080354657738432599),(1414,1085495068914524333),(1415,131952670613609),(1416,720660063085305865),(1417,53331683188761),(1418,6912983127),(1419,1121526065091354820),(1420,69825162911773),(1422,508963939276300336),(1423,557131355101541101143715610652),(1424,2150168177918503742550628370685956),(1425,212945636025596127444004290564),(1426,57181383442468),(1427,6778667028),(1428,508966138433806372),(1429,53332421566496),(1430,62128917159968),(1431,50581897322528),(1432,12818833518),(1433,572019281996030039),(1434,8523358237),(1435,794691),(1436,436884899660742676),(1437,508960090381361181),(1438,548917),(1439,549493036112338997),(1440,67074706038837),(1441,163423802254450952530827460612),(1442,77380661294717441678770326),(1443,1031427680908943508),(1444,35737685082141),(1445,35737819324445),(1446,75323526398020),(1447,8191295734861366821014),(1448,633902376256369086662053855284),(1450,972883632652992660),(1451,1153061708313141438),(1452,30240126771220),(1453,1121524411662123108),(1454,571992890830938160),(1455,17593863929873),(1456,1153027620231151769),(1457,9187491964736656031892),(1458,761192459732680849),(1459,571992890830938144),(1460,1121523865665151129),(1461,1148554809748234456),(1462,4686022496006085025847),(1463,144296838723706290810587421937615168020501),(1464,572019281995767863),(1465,572010484829003831),(1466,1031430430090764457),(1467,292768064666312729),(1468,35738288889881),(1469,720660062952030343),(1470,9445881507354093682848),(1471,57180443762696),(1472,292766964349378577),(1473,6979870728),(1474,1153061706366836926),(1475,508967238012248081),(1476,1153058409979510953),(1477,1062977070777794597),(1478,436884902144081949),(1479,106113677393948),(1480,55529699713049),(1481,13503584177088541343783),(1482,572019281861550133),(1483,1013428673683046548),(1484,1153027619761291424),(1485,1031423831812808851),(1486,824246703007891592),(1487,423386197419933718),(1488,125906699329705),(1489,7969961813278951940243),(1490,2576128490155799620174094440783916),(1491,423386197419933721),(1492,88859885128367218314625030),(1493,1842008535035191302),(1494,6510116924),(1495,67134066166221998127183060491238113284),(1496,131956831363177),(1497,20272877106370138091793196425368715270),(1498,104465886920857),(1499,792726454291046533),(1500,67076383744045),(1501,74961665921310322167300244),(1502,436900847076040773),(1503,130618134431408136),(1504,69825498415133),(1505,125906229338245),(1506,490949539357368390),(1507,6509797393),(1508,139647641436257),(1509,15906414724),(1510,69826371133527),(1511,131956697145449),(1512,869299194304921649),(1513,6510272532),(1514,10000015447),(1515,79171347521552),(1516,544997684097187857),(1517,8264830478786988376160),(1518,1008890439305035872),(1519,4685981958661636661328),(1520,572024229798355023),(1521,6510329936),(1522,215421516141055859897210675204),(1523,279807396018141501457550180358),(1524,508963937866604583),(1525,981897982156111924),(1526,67076383842349),(1527,84023517582450822507331602),(1528,104465886920839),(1529,2474716442742446949265634973196334),(1530,572017629976780822),(1531,2576128491667288936085707345477676),(1532,544991085618315332),(1533,1080990362929848399),(1534,30830043577577798159613956),(1535,262463237744553761983627837444),(1536,1747451633954234372),(1537,122105418783589787358388268),(1538,6494015113553259995281),(1539,14905446643699716423712),(1540,136901412503606),(1541,16711139382),(1542,32038674285319895036256262),(1543,508967238012510256),(1544,57181517684772),(1545,16711139430),(1546,1008926177124515936),(1547,262471398879424004654052384774),(1548,11275534423),(1549,8191327264457878585478),(1550,247607957346947703477347958790),(1551,314468809944152092266396573749),(1552,4686022496006420889679),(1553,4464598510128308133941),(1554,30226798337544528532512789),(1555,88514981232656),(1556,454896551270432813),(1557,163423802254450953630540414980),(1558,77378373754332165749096608),(1560,13503521126143398363185),(1561,391858251249393671),(1562,4026966045),(1563,262470492037444807593115566084),(1564,32039928826069035671633949),(1565,972889682919817369),(1567,391847256133115929),(1568,72846082535908822301819040),(1569,58337644489923968843964578),(1570,69825498636350),(1571,67623992074276),(1572,247715573369307155),(1573,139648178307093),(1574,572010485164728375),(1575,1026904284098871320),(1576,972865490711109768),(1577,12080840725),(1578,884827),(1579,423386199232012307),(1580,4685981958661636661296),(1581,53331682893841),(1582,29138736037896),(1583,12684615709),(1584,2292182188181057955849465059819566),(1585,14905446626656480772140),(1586,77380661164111952570761376),(1587,88859885128367218314625047),(1588,2150170653798360943369593620054020),(1589,12148039828),(1590,58337681351875366213795860),(1591,572008833883758630),(1592,247615815586167654298559856646),(1593,69519950026403262925840521),(1597,2150098843603716468584700197396484),(1598,99513923313761),(1599,35738289086512),(1600,10884056418588134064165),(1601,88255422209552704338296836),(1602,12684615777),(1603,4685981958661636546622),(1604,59379802447925),(1605,6715425550143005925430),(1606,7248535643),(1607,423388948346445849),(1608,83020040822866),(1609,1315079681447600149),(1611,968361891083747464),(1614,15089828501747556081668),(1617,572019281996062768),(1622,2150158270771006118243477641109550),(1626,13221158932),(1630,262474117966272348303336464390),(1631,549501284328996941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722819,get4 s2722819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1072155c40d189d 0xe96206842f06ea 0xa5402381e70e39 0x2b41d28111061e) (w 0x3ac5f2842f0556 0xabc163827f031e 0x9bc38a81590bba 0x103420e8029014e)) (q (w 0x114c1c68c1910a6 0x1b543b240eb8902 0x107419f8853014e 0x1745bf42ab881a) (w 0x25c311438d8232 0x188e1e7842f0903 0x103420e802904de 0xa5236ac10110a6))) (q (q (w 0x18ac023861905c2 0x1a3a315c0c91686 0x137427f86df8cd6 0x284456b85a905c2) (w 0x2f94217862b0132 0x32340dd8bed058e 0x1b5404cca9b08a6 0x140ac8a6b0556)) (q (w 0x1074014826f0e2a 0x18ae0808853081a 0x1a545d740eb81d6 0x2f9424b87230d3a) (w 0xe2401485df058e 0x103420e83b30716 0x10341a0841c8713 0x203c02381e68d3b)))) (q (q (q (w 0x9fc187818f052a 0x6ec1d282af0222 0x254c06e83cf1536 0x1eb43158707015a) (w 0x56434e80eb0efa 0xa40538715000a 0x3ae429840d083a 0xf3c21789530901)) (q (w 0x103420e802902b2 0xdc42c4448190a6 0x1abc10c81e70ab2 0xa540238615155e) (w 0xe94088830f0626 0x114c64681bb17da 0x149c27a41e79536 0x140c29387a2874b))) (q (q (w 0x1e841e783d309e6 0x9dc0bf84e51536 0x17740dd85a10b3a 0x1dfc64582c10a92) (w 0xcfc38a80050eca 0x10340ac80eb083a 0x9dc2728c1c8c57 0x98c64482c107be)) (q (w 0x107420f80b31866 0x3740f3469d881a 0x1bbc24080ad12a6 0x103420f841d0052) (w 0x188a0f3c15914d6 0x40404c8101081a 0x14315869d03ce 0x107c20e80290e2a))))) (q (q (q (q (w 0x5640758a6b081a 0x322c64483888133 0x1c5400280990766 0x564075841d083e) (w 0x7c418a4099881a 0x68a075c277183a 0xaf433441e789fe 0x16dc40743898562)) (q (w 0x188e163870c8903 0x18ae04c85b70ef9 0x18ac3aa875b0901 0x120604c8853014e) (w 0x5ca315c2af0505 0x26420684810b6e 0x1a7662385dc82e7 0x2454d83cf13a5))) (q (q (w 0x322416083b30376 0x12042db87968dab 0x5cc08086d50132 0x1034429841d14e2) (w 0x264144800502b2 0x3841af842e800b 0x56659d87108133 0x4fa0b9c4d709d5)) (q (w 0x16cc18085ef0462 0xc1c5a2448183da 0x1b5607089f0860f 0x1dfc391c0c50e21) (w 0x2dfc120806a8f37 0xc1c240484b80aa 0x274e0b0871a8903 0x482534c15d0d8d)))) (q (q (q (w 0x26a420f4a9d80ea 0x2c6e23680049353 0x2d1638889530dcd 0x112c2068a9b079e) (w 0x11ec00284770e2a 0x1c425a9cb1b000a 0x2ebe0028b7f88f6 0x112c617c4771535)) (q (w 0x30f658d8715000a 0x1c3438d898b0e25 0x163c279498b93a6 0x17dc29784d103a2) (w 0x18940c7884b0e4a 0xd241a386130e3a 0x21ac00e833f00de 0xe3405380cb019a))) (q (q (w 0x38406f870d0e36 0x12144c589a701a6 0xf3c4e9810108ba 0x1c5458d8005187a) (w 0x1423d8baf16a6 0xe960c783a4871b 0xe322c7c33f11c6 0x11b4617438d8b6e)) (q (w 0x268c1e780050896 0x212e23d870e8c4b 0x1c3a1c6c38d000a 0x16ec3e3498b88de) (w 0x3d607a88809637 0x11b4440c47b0e35 0x3742ab4b53800a 0x30be5d58420975f)))))) (q (q (q (q (q (w 0x2a6c24b83b10d4a 0x11ec1d04c3d8896 0x1c4a627c005188f 0x10461e4c7582da) (w 0x30f6562838706fe 0x21e430782cb1801 0x106c1a3834915da 0x1c5454d83cb187a)) (q (w 0x10bc06f84770896 0x12bc2258a9b079e 0x189423b840d1866 0x141c68c4f0e2a) (w 0x79c2d4438d96a6 0xc0c17f81ec83cf 0xc0e26b8ba885ff 0x161c689fb0009))) (q (q (w 0x10721c6c0c71221 0x10ac236840d177a 0x2eea312c005081a 0x29c25d89118286) (w 0x12bc2df842710a6 0x11b44fdc83501a6 0x6c00b801c95db 0x1d543fb4b538022)) (q (w 0x26f43784ba98f12 0x1dfc0b381a0937b 0x16dc3cf87350f32 0x1bba39acc190c4a) (w 0x306439a87d90aea 0x1c4a2bac625000a 0xc1c616473588f6 0x17ec06984a705fa)))) (q (q (q (w 0x1d9c3b1883502da 0x682183c72d0ede 0x214c0538bbb18d6 0x2ef60af85bf084e) (w 0x163e215858f140d 0x2ef4503c40d083a 0x1c2a5dec83501a6 0x22040b681a108f6)) (q (w 0x15d41838bbd0e6a 0x10aa5dec0050c4a 0x1c5420685dd047a 0x1c3c63282af08f6) (w 0x1e0439887890bf6 0x15d41838bbd1116 0x301a11ec625000a 0x29c3788c8f0c56))) (q (q (w 0xa421580450c36 0x25c538840d083a 0x8f42db883510a6 0x1f1a183cc47000a) (w 0x34c2158305035a 0x1034183877f106a 0x115a182cc19000a 0x1f5421043078b92)) (q (w 0x1e40968c388aeb 0x4b6206842b083e 0x4b4315c47b0dcd 0x1418287d90e2a) (w 0xecc2e487d4825b 0x1e416385df0bba 0x1c5420f841d012e 0x103421580450202))))) (q (q (q (q (w 0xd7438f4305906a 0x1f5623d87110b76 0x17dc1c383e116f9 0x34c08c805d0e4a) (w 0x1b6c5cd86ca94e3 0x2df6037807500e6 0x9c53889e713ee 0x40438a841b1856)) (q (w 0x17423d845d008a 0x10342ba80d30232 0x119423b80450e2a 0x15d2538c7d501be) (w 0x103457a8a71014e 0x119423b80450e2a 0x11ec3ea89d301be 0x20d4206842b0e36))) (q (q (w 0x11ec387830508f6 0x189411e812d060a 0x277460b412d800a 0x8f6233840d06b2) (w 0x22ca182c9b70e35 0x175423285a909c2 0x9e420f84210856 0x99c4ee44e190f2)) (q (w 0x6ec20682790842 0x98c5a4871a8aeb 0x11405f838c8bab 0x20d4206842b071b) (w 0x16a2312c12d000a 0x23144ee8c250b92 0xd643eac8cf083a 0x98c61986150856)))) (q (q (q (w 0x1c54002840d0c4a 0x189609680c70166 0xe8631289b50741 0x10341d0826309c1) (w 0x189438a812d000a 0xe86467841c825b 0x1854206835913ba 0x6ec2ba80b3018e)) (q (w 0x138602287150582 0x10aa2bac01711c1 0x2062270c83509c2 0x10342dd842b06ba) (w 0x1c1c3ec86258f5a 0x1ca2459c12d000a 0x29c620688e1942e 0x22cc0028aed1005))) (q (q (w 0x2e6c3eb4bbd825a 0x1bc1fc83870d56 0x2274372805d00e6 0x26d43944c0796ca) (w 0x31044148c07014e 0x2ef40b6883501a6 0x22cc3b080050f2e 0x2ef609687c30efa)) (q (w 0x1f8c06386150fa9 0xd6406f8c3304c6 0x20d420686250856 0x1f560968005177a) (w 0x108420f846513b9 0x189406f842b0faa 0x1441a87e3081a 0x237c3944625825a))))))) (q (q (q (q (q (q (w 0x1bc3558b9b101e 0x1140b0811900e6 0x200c06980970856 0x142068aed106a) (w 0x4b43be88b30fc6 0xe9440c47d5814e 0x10ac19f835d0fae 0x1df4002840d0842)) (q (w 0xc6a3eac7d5025a 0x1e5a459c2e10472 0x4b431287d509c2 0x1c32002c40d000a) (w 0x34c08e814312ae 0x12bc2468441106a 0x4b660c85bf084e 0x2844270c2150345))) (q (q (w 0x30c386462595ae 0x2644f886250c3e 0x5b424286370eca 0x1e4432f840d1832) (w 0xe0a3eac769000a 0x187c02e88df8692 0x34c21480970232 0x29c3b487910faa)) (q (w 0x1431b87650132 0x103460c816d090a 0xa2c506870c8fab 0xd743b985bb0eca) (w 0x1f5441a842b008a 0x29c096876f0b8e 0x14206868d0ed2 0x37c4f88624825b)))) (q (q (q (w 0x19743b280990c3e 0x57c33b83930c6e 0xa2e3b484850922 0x18961ae85bb0ee5) (w 0x1d9406f823d0e19 0x20d421580450c4a 0x107c1d883490516 0x1d9c346812d0842)) (q (w 0x1420687691832 0x32741e48392825b 0x2f425e8a4b107e 0x8f619a848d0206) (w 0x257c03c812f1151 0x20d411e848d08da 0x103400288c3091a 0xd2459086e680f3))) (q (q (w 0x230c19a848d0d1a 0x11bc22f84210762 0x142068079083e 0xa2e06f89dc80f3) (w 0x246c157841b13e9 0x1bec381854b13ca 0x1bac53b87551882 0x1c7a312c0a70df2)) (q (w 0xcd434346378b76 0x2b44c884930922 0x4b42e38625017a 0x1e4232ec00500f2) (w 0x10bc38a87d5993a 0x103431280bd0cba 0x142e38079025a 0x1bcc4df87128c4b))))) (q (q (q (q (w 0x106c4f346258c4a 0x9fc37d817f1236 0x1c0c50780a7168e 0x1be43758a771882) (w 0xa6c168465d8b8e 0x1c744f284d7159a 0x92c3aa89f90c6e 0x171c38d87110e16)) (q (w 0x19dc33d812d171e 0x124c20684210666 0x26d424885c71322 0x8d462c42d1800a) (w 0x19ee5d0894f0e3a 0x28645db80a30039 0xb4c45c8877034a 0x220c4fc86370cf6))) (q (q (w 0x1c6c388870b0496 0x2e3c206812d05a2 0x1431289b500f2 0x28c5d786e68147) (w 0x26d43898625136a 0x26fc38740a38c4a 0x1e7a051c0a30dde 0x6ac5f842d182ce)) (q (w 0x178c17481e68c4b 0x1dda0f3c2910526 0x2f430a867f119e 0x11419a80970cba) (w 0x171c2f383d1106a 0x19ee20680050856 0x1433d87d90cb9 0x1e609680a300f2)))) (q (q (q (w 0x174c2d484fd09b1 0x179c41284ad0542 0xccc3d342a18b8e 0x103421585e707a2) (w 0xf4433b82a10516 0x108421585e70666 0x214c41a847708ca 0x1420685c71066)) (q (w 0x1e605180790517 0x1e43798a950515 0x314c14540798146 0xaaa03cc0a300f2) (w 0x1c2c58f40a396fe 0x176c38d871d0a96 0x1d5414182af139a 0xaae2e3848d02be))) (q (q (w 0x1b2a256cbdd1775 0x3bc35386b917b2 0x9640df889d01d2 0x2d1c6208a13046a) (w 0x57c13f818d0312 0x109c13f818d095a 0x2992256c15f0b7e 0x2e945fb8acd09b2)) (q (w 0x3104392854b0aa6 0x27342ed820d0e36 0x103425682af1172 0x171c4c8867702be) (w 0x28c38a84930922 0x28e002848d0556 0x5ec13f8c5f0e15 0x2022051c0050146)))))) (q (q (q (q (q (w 0x28a155ca0d0c3e 0x21bc21744ad814e 0xd1c30f80df04d6 0x220c21087110692) (w 0x11dc00e87910076 0x28c42980cb019a 0x1c5420685c7136a 0x4b425680050922)) (q (w 0x1cd446240a380f2 0x2dea256cb470f6e 0x273438944d980de 0x1420684ad055e) (w 0x29c4da8712895b 0x2c415544ad895a 0x28c25642ab8186 0x6b409940a3825a))) (q (q (w 0x2ed41928119034a 0x2312099c2f701e2 0x9ac2d488631096 0x10bc39c801f0c3e) (w 0x136438a80d301d2 0x1034099877f0132 0x1084061870e803f 0x1ce404a86150692)) (q (w 0x26400f811900e6 0x1c5420681330efe 0x2734387401f89b2 0x2644348801f055e) (w 0x124438a85c70f22 0x222c09687810926 0x28c002848d00f2 0xcbc12782f0803f)))) (q (q (q (w 0x21dc4ef413396c2 0x174e4da870e895b 0x7e051801f014e 0xc92051c15f00f1) (w 0x2aea32ec27f037e 0xd7433dc67713ee 0x22a436384650836 0x87432e82af139a)) (q (w 0x219c02e807507a2 0x34c4c881190856 0x20cc145883505b6 0x1c54002840d0b8e) (w 0x4b403c801f0146 0x69c03781c68147 0x1976053828a834f 0x1c4a051c01f0146))) (q (q (w 0x5843da89fb08de 0x1dde23789fa8e6b 0x28c00f873500f1 0x1b4c1fc85728e6b) (w 0xd7410e86bb070e 0x219c33b805d00ea 0x106c08c842b0d1a 0x281c069899108ca)) (q (w 0x171c419828b106a 0x1400f8715081a 0x28c39a812d00f2 0x10342c784208d77) (w 0x4b405186bb014e 0x1ddc38740a3803e 0x714285458f9116 0xb6c2b183251086))))) (q (q (q (q (w 0x19ea0e2c83310ce 0x264410e84650836 0x20cc14588671152 0x1434687150b8e) (w 0x7c206842b06ba 0x1f1c36781c5055e 0x10ac02e807506ae 0x103441a80d30232)) (q (w 0x1e400f858f0f02 0x19740518005025a 0x2734386401f803e 0x1e60028283055e) (w 0x1e603c80a70ba1 0x11c0d1865f0f21 0x2fd414a85010432 0xe0a051c40d085e))) (q (q (w 0x4b61a484210042 0x28fa0e2c349186d 0xd3c2b9842107da 0x197c33386130d7a) (w 0x140410c81a30cb2 0x17b463785cd07a2 0x114171887101be 0x1441a840d0856)) (q (w 0x2b405e861e8517 0x163e15586e7069f 0x27741ba86970dcd 0xd7c2c78421136a) (w 0xcd43c884930922 0x163e002840d085e 0x13ac273802715cd 0x139e37d86fd09ae)))) (q (q (q (w 0x10822e8c1f10639 0x36c4de865d838a 0x103438a86f101ae 0x163c00284930922) (w 0xd1c32a84e68cf7 0x1438a86fb0f22 0x2f45c187d489cf 0x1d5400284e7020a)) (q (w 0x1e433d858f0b76 0x1bf43748302820b 0x1d5438e44e78df6 0x139c3ea83510d2f) (w 0x26d419987910cbe 0x1420681050842 0x163c2dd87550852 0x712082c0790cf6))) (q (q (w 0x163e21084e78666 0x1417187150145 0x2b342b8844e8147 0x10340618b44889f) (w 0x1e4430f84290512 0x28c07082e31422 0x1400f81050e2a 0x124c248840d0cba)) (q (w 0x141718a110e2a 0x41400f80a301c2 0x19761d6837e820b 0x155c06b80db0389) (w 0x124c24889b50dce 0x103405384210666 0x17a2082c105000a 0x1c042ac85578ada)))))))) (q (q (q (q (q (q (q (w 0x2fb45f988d7068e 0x264433b86b10836 0x18dc388467b8b8e 0x32239ac9f10d77) (w 0x1cd404b80e30002 0x103433d841d08f6 0x18ec31784930922 0x41408087150f22)) (q (w 0x1a5a000c005003e 0x421089b5068e 0xe0a000c079081a 0x3261af842f007a) (w 0x17a40f78347089d 0x16ec16d82ff0e3e 0x1c44385801d01ea 0xec438a85c7136a))) (q (q (w 0x14429840d0842 0x29c06580cd03df 0x14249801f0002 0x2f92000c10500f2) (w 0x71409684210556 0x141718a11081a 0x28c21480e1003e 0x124c38a80010147)) (q (w 0x6002801f0922 0xb9431a88cf155d 0x2a342e3883301c6 0x10342158045066a) (w 0x20d404b8005106a 0x404002840d0d1a 0x21ba071c01f0002 0xcd420685c708ca)))) (q (q (q (w 0x1cc3aa86a6820b 0x2540b0811909b2 0x2ea408080d310ea 0x12f204ac045066a) (w 0xdc404a84af1222 0x38c2108349068e 0x103421585bf084e 0x1e4000883501a6)) (q (w 0x32c34681ee812b 0x1420680a7019a 0x1e603c801f012a 0x25637885bb0df9) (w 0x107404b87ef0d75 0x20d41ae80450842 0x1034346842b066a 0x1a3c0bb4097800a))) (q (q (w 0xd1c4ee8c9d04da 0x25404b80d70692 0x11419a8a8d06ba 0x441a840d0856) (w 0xa2c03c8005003e 0x1034000842b066a 0xaac3874001803e 0x124c24887830192)) (q (w 0x103400284210002 0x1e0c33d801e80f3 0x400284930922 0x1e600085d300f2) (w 0x1dfc03c8b1b0855 0x28a03cc001081a 0x1e414584910926 0x1400f80010f06))))) (q (q (q (q (w 0xe1c02e8b9c8003 0x31400489d3075a 0x10340648421014e 0x14248848d0002) (w 0x314c21040098202 0x4137801f881a 0x1034391842080f3 0x107403c80090002)) (q (w 0x274c08c4009881a 0xc5203cc0a7018a 0xe1a04ac5e91862 0x7e40c34097931e) (w 0x28e160827d0bb6 0x1c4c17b86031145 0x6b44fe871e8193 0x1c943898a19032e))) (q (q (w 0x171c23d80a30192 0x3c420d8001000a 0x19541a3834902c2 0x124c24883b10726) (w 0x28e0048333000a 0x672064ca6f0629 0x264446b80d789ba 0x9c416582b90b52)) (q (w 0x10342e388a910a6 0x28c1998001000a 0x1424884930012 0x38e50b871a8147) (w 0x123405183050001 0x99c08240a3800a 0x4161a3833313ba 0x40bbca170e21)))) (q (q (q (w 0x16a2051c0a3081a 0x2ee413882b901ae 0x35e454885311ae 0x41421787d50dcd) (w 0x171c4c884910692 0x676199840d142e 0x9f40fc802b0c59 0x161a0f7c2c10bb6)) (q (w 0x28c0ce426d8ada 0x35c00280010012 0x2419984930922 0x400285c71322) (w 0x285c3864009881a 0x260048001081a 0x31c051c615119d 0x35e210841d0166))) (q (q (w 0x19f415081ef05d5 0x233c33386770ca2 0x171c4c8841b08ca 0x219c1e880d7043a) (w 0x103459e842b008a 0x2cc0638bfe833b 0x22a420f8bb9104a 0x219c022821d033a)) (q (w 0x20cc59e88350856 0x4002840d0b8e 0x19f417540098012 0x1194082419d8cc2) (w 0x1a342e3899101ae 0x61a082c005081a 0x308c61441ef83ee 0x198438485a90d1e)))))) (q (q (q (q (q (w 0x197c10a85e305ce 0x79c14982910cb2 0x98c206842906ba 0xe4a0f3c4930e2a) (w 0x37c30f81c50cba 0x30cc0f3842f025a 0x40048715081a 0x4b600284930922)) (q (w 0x1034619810510b9 0x4b400487150002 0x124424981c4820b 0x1c54619841d000a) (w 0x1034082841f0166 0x2172096c0010012 0x107420f812d1042 0x10346198263020a))) (q (q (w 0x2400080050e2a 0x282c2dd88108003 0x1600085410a7e 0x20441a383a5100d) (w 0x1dd42a0853f1416 0x1d52004c33f0002 0x2a8c2108807014e 0x1e3c20687750012)) (q (w 0x143d240098002 0x10342a185a904c6 0x600080090a82 0x1c9a002c1c30241) (w 0x41621f8009966a 0x414096c0f1172d 0x5ec1428730820b 0x9c62d8880083cf)))) (q (q (q (w 0x3ec3f04105820a 0x2e438240fb81fa 0x4142d880fd8e4e 0x41600080a7091a) (w 0xa2e37c80b90e35 0x20aa150c0b90039 0xbfe2d882ab8b6e 0x205a082c1050002)) (q (w 0x420685bb105a 0x10aa082c5b1020a 0x8f62068835047a 0xa0a227c5ab0f29) (w 0xbdc07e8bb51886 0x79c2d880a70f82 0x7ec33c44dd814e 0x2d8a2f1c21d0ba7))) (q (q (w 0x18b6246878901e2 0x10fc0b682291445 0x267c367462f96c6 0x11bc07880a716ca) (w 0x314c316862f0f12 0x13743ca87810e1e 0x408282ff014e 0xbfe236897c820b)) (q (w 0x426ec9b50e4d 0x1c7a082c5b1020a 0x26ea316c40d1386 0x18be0ef81e905ae) (w 0x107a33dc54b150d 0x16b43c6467d88da 0x1a5e4f888168d1f 0x742391c157123d))))) (q (q (q (q (w 0x11ec3ad42498492 0x1dde00087358e4e 0x1c9a3c8c06f0fc1 0x1d523d3c00108f6) (w 0x43d3880d1452 0x52c18c47778eee 0x1e9e07486c08633 0x1f5603780ef10ad)) (q (w 0xa1406580cd003a 0x1fbe21f840d135a 0x202629985fd0b89 0xabc30082f116c1) (w 0x11ec41c85dd0f7e 0x1c92410c5c7166a 0x20241a3882113ce 0x20e44144821887e))) (q (q (w 0x62421f88091042 0x16ac3f7817b02fe 0x14cc12447ef8eee 0x20862368c4c8493) (w 0x208441cc9ad0e35 0x231c41c4843881a 0x1a9a3f7c7ef081a 0x29c4e1483981d2)) (q (w 0x10343d087110eaa 0x2cd4077886090c7 0x1c74353880f00de 0x21d65e584f090df) (w 0x16ac437853109ea 0x1c6a441c4af087e 0x220c33e840d1386 0xa1405380cb019a)))) (q (q (q (w 0x220e3bb87ef081a 0x20e626c88390239 0x58441c80cb10dd 0x20e6257843f0b56) (w 0x2084437c5ab101d 0x63c0c688390fee 0x1ddc08288631106 0x30443d147ef8fde)) (q (w 0x1bec1ae89529073 0x1e8a431c7a1100a 0x220e3cf87a91666 0x29c191840d10c5) (w 0x1ddc08285ad050a 0x304437e43238fde 0x9b6537826c913b 0x285421080b90e3d))) (q (q (w 0x103441c889d01ba 0x4141a385ad02fe 0x218c3bb83230fde 0x1ddc082840d0b5a) (w 0x2e443543238fde 0x13c401b8bca8fdf 0x20e6142803789ea 0x22762988863831e)) (q (w 0x2062191c7770646 0x31823bbc7b90bea 0x2a1c3c649118aa2 0x1c3a48fc90b0f16) (w 0x1e042f98797166a 0x247c2958b690b8a 0x10fc40487930a96 0x1e2c00087950f12))))))) (q (q (q (q (q (q (w 0x1e2c20686ef118e 0x1fbc387491f8646 0x277c101832e8fdf 0x242c3f7420382ce) (w 0x1e4a3f7c323123e 0x1e5c3c0878d16e2 0x16ac5b485ad1012 0x1e5a485c531087e)) (q (w 0x242c3c488210b56 0x1fbc082877f0dde 0x1fbe00083230f2a 0x1dfc3f788890d1d) (w 0xc8c0008795020a 0xc8e1a98560820b 0x2d1a3f7c43f1011 0x9cc2754809806e))) (q (q (w 0x103426b85a90842 0x1eaa139c347020a 0x17dc41585bb11e6 0x11dc617839289d7) (w 0x124c439490b88ca 0x1eac485c0e11216 0x9cc40b84eb0b76 0x1f7c20683470bba)) (q (w 0x17dc000882b0b8e 0x440681050582 0xd1c206890a84e7 0x32617280c889d7) (w 0x152c1a3892713c9 0x414485c2c10fbf 0x22ea48fc001104e 0x25f616089279242)))) (q (q (q (w 0x44068273123d 0x27944d9872484e7 0x20a248fc1050582 0x41448f85c71216) (w 0x263e031810e923f 0x267e2fe85f3123d 0x142a4d6cb950209 0x267c13949bd8ac6)) (q (w 0x4144d9871c933f 0x267c2f9880f0b8e 0x26dc393427384e6 0x1c9a4cfc001020a) (w 0x3aa4c0c2631302 0xb8c47980e101be 0x1c424d9c2630582 0x251c27a49dd936e))) (q (q (w 0x27d64db86e693e3 0x41438a89b313b9 0x38407549dd89b6 0x2cc584826305c6) (w 0x3ae38a82c104de 0x261a4fcc2c10f09 0x9cc08285b113ba 0x1e9a139c99f0be6)) (q (w 0x3a435547a781de 0xd1c5d6498781de 0x16dc4c087aa93bb 0xc2c08280010c12) (w 0x23cc401498184e6 0x22a43d649fb8f3e 0x20844ee880e93fb 0x27f623682c113fa))))) (q (q (q (q (w 0x4142f880f113f6 0x242c3ff49fb81a6 0xb044ee490b8fee 0x31c2503c10513bb) (w 0x25c4059842f06be 0x1c5450387a104c6 0x41416080d308da 0x27ec078890b081a)) (q (w 0x27ee082898104e6 0x203a505ca150ff1 0x137c2ed475b8eb6 0x177226fc5a904ee) (w 0x171c26f44eb89d6 0x1e7c3fb880304c6 0x41226fc2c1081a 0x4142d884df13fa))) (q (q (w 0x4124fec98104e6 0x1c8c36d490b9216 0x281c4b880a716ca 0x242c23681050582) (w 0x9cc4fd89fd0be2 0x2e44082490b9302 0x27f641e879e93f7 0x9cc3fb89fb0df1)) (q (w 0x281c37d49fb9216 0x41448589fb0ed6 0x27ee02e80789217 0x283613983050209) (w 0x6d2507c5b11301 0x6440e682490b5a 0x3bc07486ab00e6 0x926298830b0c16)))) (q (q (q (w 0x7440e682210369 0x9cc2d582488443 0x267450789811216 0x9260828a0d0582) (w 0x98c236836518e1 0x1bf2139c1050166 0x25c421782730b5a 0x260420682490de2)) (q (w 0x1c54160890b09b6 0x28343b5846d141e 0x1eb2124c0d3020a 0x1c8c37242739206) (w 0x25c40538b7316ca 0xd9623682c104e6 0x29c5b289990da1 0x1ea41fa846d10a6))) (q (q (w 0x182e08283650be2 0x31c24ccc7230db9 0x2cc1318a1501c2 0x11b408282c112e2) (w 0x25c40538b651332 0x266623681050582 0xb0426d809918e1 0x16b44cc499d84c6)) (q (w 0x182e38a84db0c16 0x1bc44b880b31339 0x11b43b582490c16 0xb045078715141a) (w 0x242c4c08105081a 0x18044db87128493 0x2732305c99f060a 0x924305490b859a)))))) (q (q (q (q (q (w 0x71406b460b820a 0x124406f80e101af 0x10344e08a150926 0x26062e38715038b) (w 0x2fc20684db1391 0x11dc232887c9333 0x61c0158420933b 0x28ca4e4c6190c9a)) (q (w 0x25fc3934a0d855e 0x25fe3058001020a 0x283e14982150d01 0x2f8a260c4c10ab1) (w 0x7f40824a2387ea 0x121c06b41fd97a6 0x182a06bc40d0916 0x1c92124c24903fa))) (q (q (w 0x16c44bf4a29936e 0x1ea441088289467 0x41420689a8947f 0x38406b49a988da) (w 0x17d424689a881af 0x11b44bf824915d6 0x182c5198a3f0c16 0x25fc12485ff0bea)) (q (w 0xb0427589b281c3 0x267a124c8f30b8e 0x92437944eb8b62 0x92638a81050de2) (w 0x26cc3d088f513e1 0x14cc20682c10992 0x20b2305c0bf0e2a 0xae416582e917ee)))) (q (q (q (w 0x16b441e8c3f0f72 0x23d6082899f081a 0x1e6447a847710a5 0x2fc38a899f0c16) (w 0x267c3f78249020a 0x24043d6424989d6 0x13ac12487070f86 0x9264cf87ef020a)) (q (w 0x5da305ca170dcd 0x5de160840d107a 0x9264cf85ab0491 0x20f4418830f187d) (w 0x2dc45ad483181ba 0x247c405880f0f42 0x38421f85c50a62 0x26b40754853933e))) (q (q (w 0x1c0c38386f111e6 0x214c37889f9020a 0x16ac4cf40eb820a 0x238c33d40eb81d6) (w 0x14ac29888650f72 0x1bcc3df843f0b8a 0x38400084eb01d6 0x412075c249133e)) (q (w 0x3ac4cc817782ee 0x2722124c10509d6 0x245c61f8293042a 0x92441e82b90596) (w 0x5dc3cc826301ba 0x3ac05f840d09d6 0x2d3403c40eb820a 0x28541ae80d30842))))) (q (q (q (q (w 0x103437c87f9068e 0x137a03cca07020a 0x281c26d81050b66 0x26cc401407980f2) (w 0x5de38a879f0b56 0xd92124c5ab04e5 0x2dcc20688191922 0x9ce4cf85ab020a)) (q (w 0x2dcc13985ab0e0d 0x267c03c81770492 0x1e64cf85ad020a 0x1e40bbc76b13f9) (w 0x13ac07581050582 0x1e40fe87b480f3 0x285c38f407981d6 0x108c37340eb881a))) (q (q (w 0xd1c206826f18a6 0x1c6a0fec52b16d2 0x108c38d4249818a 0x16cc40142498492) (w 0x16c40fe879f1086 0x2d3408f40eb81d6 0x7a0fec43f02da 0xd1c13781fd068e)) (q (w 0x3ac50a80d306ba 0x41420683470492 0x1034463899f00f2 0x5ec0be81c8803f) (w 0x41444d801e81d7 0x10343f7860a803f 0x200a071c40d01c6 0x1e8a0fec70716d2)))) (q (q (q (w 0x12342068821105a 0x1ca2124c5b10b5a 0x41420685ab11b6 0x4140718249133e) (w 0x260440540e3933e 0x4142988b5b0f42 0x220c4c087f88493 0x1c0a139cb690ffe)) (q (w 0x9cc37886fd038a 0x38c38a82490b5a 0x267c03c801f0b62 0x21ba0e2c5c7020a) (w 0x16ac0fe42498a62 0x267c03c81c50492 0x16b4441401f803e 0x267c25788210b62))) (q (q (w 0x2852071c01f01c6 0x20b420f80b301ae 0x4142068c0b1826 0x7c2368715133e) (w 0x2e3c194401f81c6 0xa4415782cd05b6 0x35e13180dd107a 0x35c071c90b0e21)) (q (w 0x267c03c80e10b62 0xca206bc105003e 0x211415782db0286 0x98c06e883d0522) (w 0x41406b80bf1816 0x7c4cf807901c2 0x103400f80bf0cfa 0x67c5ff401f820a))))))))) (q (q (q (q (q (q (q (q (w 0x35e1ab89bc80f3 0x300a070c1571279 0xbc453a41c585ba 0x926011827c83fb) (w 0x9ce07480ef0d51 0x162a1b2c43f09a5 0xbc419443138626 0x108e64081a28843)) (q (w 0x1e8a26fc0d313f5 0x1082275c5ad0b62 0x1474413442182ce 0x21dc0e7460b901a) (w 0x146c3fb467b9122 0x29c4a3476b8ffe 0x211628c80009087 0x7be48b81ef1079))) (q (q (w 0x2022429cb3f0f1d 0x147c0004809831e 0x21be28c87b890cb 0x35a441c1470e35) (w 0xc0457d40d7832e 0x2246078811e8603 0x25a244dc6770e01 0x8e41c448c7891a)) (q (w 0x15a62b3856891c7 0x6ca3d3c0f10f4d 0xcdc10241b382ca 0xcde38a8b42840b) (w 0x27fa47ac5151409 0x5ec101490184d6 0x4e00980808407 0x2442040c15f0265)))) (q (q (q (w 0x14fc2b441338a7a 0x23260cd88c88ad3 0x27b2485c2e71549 0x144c52449118666) (w 0x240620a8900923f 0x4a49ec2cd1869 0x28e44884013873e 0x89628d82249223)) (q (w 0x2d7a4a3c53d17cd 0x16ac3be496982a2 0x1c140a3872692ff 0x26660fd85869303) (w 0x267e0a781550dcd 0x41212fc25f0dd9 0x8e433549a98a3a 0x2a2c11e49ad847e))) (q (q (w 0xc3c490423d891a 0x31bc06b85ec9243 0x206bc48d1186 0x144440c48c38fba) (w 0x146440249b3901e 0x272628c87f8937b 0x1e3227dc4fb0855 0x14643d149ed8a32)) (q (w 0x1bec28886fc93e3 0x26f628f89bc93f7 0x1e324fec51f0df5 0x1ea24ffc7930a2a) (w 0x14843c94a058a42 0x285e133827a940f 0x60413e81830e75 0x28ce0a4870c8303))))) (q (q (q (q (w 0x1c0418b88e30635 0x7e40f8858a91c7 0x28fe11181ec8b17 0x19a2524c23f0e01) (w 0xc7253ac2b30586 0x115a524c3171492 0x115e24884130b9a 0x2a5615b82c90cd1)) (q (w 0x60c3ab834b1109 0x22160a487108697 0xe22551c1470e21 0x74e4718a4903a6) (w 0x115622a863d0249 0x293231ec26504f1 0x3745fa8563144e 0x115245bc0dd116e))) (q (q (w 0x240432c842d0256 0xa6c5fe81a3082a 0x1e1410a806300ce 0x30fc1498a51021a) (w 0x68e06e871504c6 0x10b4174841517f9 0x37438a884f173e 0xaf42e8827c88ab)) (q (w 0x123417d80d68ba3 0x238e023843081af 0xc5a513c5210b09 0xd0c3434a4982aa) (w 0x2a821a1c387070a 0x10c443487cf07a2 0x10b410e82fa8d0f 0x1152343c68710d2)))) (q (q (q (w 0x115606e8b9f11c6 0x10b2030c3f900c1 0x315a3e7c4910826 0x118c5444415882a) (w 0x1e4241fc83f097a 0x19ac556479180e6 0x271e2a489c691c7 0x1b32528c1890501)) (q (w 0x5144244a8996be 0x1de428b87729543 0x2abe1738668955b 0x12fa55dc21910f9) (w 0x1c32239c3eb08e6 0x3c450c4ae7829e 0x27042cf882c9433 0x26ee4dd873095d7))) (q (q (w 0x712576c14f11b9 0x2bee18e8317047e 0x15ca584ca8b1045 0x10c22b9c5e7043a) (w 0x20b41ae85a318ce 0x2c6e0a1832c905b 0x29d258fc3eb0725 0x2c8633b8afb1166)) (q (w 0x1c4436380f116c9 0x5f460286ca9687 0x64007801502f6 0x37e06f8256968b) (w 0x95e29e853f0a75 0x25aa29dca7515f5 0x1c7a4b5c099007e 0x147c38e4afb8a32)))))) (q (q (q (q (q (w 0x2d6e2908724969b 0x1bf25b0c5191031 0x2dee0aa8b638a32 0x1d9a124c2490225) (w 0x5942684b7f82ce 0x2e460b584cc9707 0x2ae247ac1f111e9 0x293c3ed4ab980ce)) (q (w 0x26e41468508949f 0x27bc2f289b8972b 0xe0a5cbc0dd149a 0x1a6c309834500ce) (w 0x14fc1e984971536 0x1c544dc84310826 0xd7406e82ef12a6 0xb8c45b42ef917e))) (q (q (w 0x1d444a5861a868b 0x22de0378716892f 0x12343dc8aeb0f7d 0x91430c866c9297) (w 0x53c0ab86c69537 0x173c17385ea95d7 0x2b2628e8ac8973b 0x95e40d83f504ad)) (q (w 0x2ede3d285bd0fd9 0x2ef63c788bb0f75 0x18525e5c47b0e41 0x152445d4bd98176) (w 0x28e38a80a297bb 0x2d3e2528b4f0999 0x272a5f1c3b30ab1 0xb4c1264be58336)))) (q (q (q (w 0xbd449589df049b 0x27ae11389ea97cf 0x2fc61a38513150d 0x2c8a4b7c96f0fe1) (w 0x9e401e806704c6 0x23ba591c10d0226 0xd1c543416582ca 0x2fce1858b7e91df)) (q (w 0x1e12452c8a50e85 0x15ac2f64c03818a 0x10cc1b74c05891e 0x444010810c86df) (w 0xb1415a8bf68867 0x2cbc5358664980f 0x304608287869817 0x434089803d1501))) (q (q (w 0x941024a8195d2 0x44c212841f007a 0x1042834c13821a 0x1ba63748111007e) (w 0x2ffa539ca730635 0x10cc0888269007e 0x29045398291052a 0x305e00087b294e7)) (q (w 0x4ca1f8c3f1146d 0x80251bc5cb0b92 0x2f742794201805e 0x9f413c817f0b42) (w 0x1cc45b4bdd8582 0x308e45c8282916f 0x96c43b8b750a69 0x1d8a612c1c7039a))))) (q (q (q (q (w 0x96c0754c298a56 0x88403a82609857 0x5ec00a81df0392 0x2e1a130c1e302fa) (w 0x9045a24c2d8a3a 0x14c43a54c2f846a 0x30e629886a2986f 0x6461ec5b10d81)) (q (w 0x1a8a620c015001e 0x543a98513003e 0x16bc3a18019001e 0x310e2d6874e803f) (w 0xd4a00fc75d003e 0x13d427883c1001e 0x7c3a5817b0a5a 0x2dc4620401f8eba))) (q (q (w 0x3c00a875d0d52 0x14b600f87590032 0x2c743a385f316ad 0x1d6416d891f0ac6) (w 0x143429886a718fe 0xa243968c2f04c2 0x1ce42d787430d52 0x13e400f87590c5e)) (q (w 0x64375852d0d56 0x30f43ae800f002a 0x6400780150eba 0x1a8a00fc75d1886) (w 0x98600a800f0032 0x4f2296c5b90e9d 0x142c1cf83dd0252 0x12143a3816106d6)))) (q (q (q (w 0x21b441980d70ac6 0x6400a81e902fa 0x1d84360830905c6 0x14b43a185b30b76) (w 0x1d3c35481e903c6 0x4f600c8015001e 0x20f1ca1f1151 0xec432e43098a1a)) (q (w 0x1d0c184813c86d7 0x216c24a413d8a5a 0x14b61718bf48613 0x7c37588450279) (w 0x4f65708ad4803f 0x26ea317c14f16cd 0x77e0f481df05ae 0xc2216bc47b15c5))) (q (q (w 0x31c0a0465d8ade 0x1c2a0a0c2630166 0x229436082631692 0x64354801f03be) (w 0x21f200fc015001e 0x25c37541df879e 0xd84284409787ee 0x104420f474f833e)) (q (w 0x4a409d485b8166 0x7a400c839f0956 0xb6c00f86eb02be 0xb241a0887c8253) (w 0x3142378785084a 0x1d8417382e9003a 0x4a41d385b50892 0x1cf400a800f0032))))))) (q (q (q (q (q (q (w 0x83c43e41298ea6 0x1d4c39e85a3081e 0x9ec14d81f70cfa 0x1c2a0f4c2630f0a) (w 0xea428c81e9018a 0x1afc37588550252 0x4a600a8019001e 0x4fc21b83dd06d9)) (q (w 0x7a600a843b0946 0x1d7421e80d10239 0xb6c0f487470252 0x7c0af826f09f2) (w 0x215400a80190d7e 0xe12094c6eb001e 0x6406841e98a32 0x1862068c26f001e))) (q (q (w 0x61c102864d053e 0x7dc1a48341068e 0x13fc3c2827b012e 0x1d1c28c83f703d2) (w 0x10f421d805d0fc2 0x1b2c0688b550232 0x66c0cf82630ea6 0x215400f815f0d7e)) (q (w 0x6400a800f0dd6 0x21412c8b44812f 0x1cb40cf8141012e 0x1bac39e81291196) (w 0x2ccc3ac4097803e 0x1bac5b48c2b0e8e 0x16ac35540d1803e 0x5400780d10253)))) (q (q (q (w 0x27543ac40d18032 0x143429885330d4e 0x54007801901a2 0x21143ae809704c2) (w 0xf541b64097812e 0x986053812081a3 0x159456683631371 0xbdc3d38296853f)) (q (w 0x3c00c80970d82 0x7c375817d002a 0x7462f8280812f 0x54007873102f6) (w 0xabc49643638032 0x31ac05389bb083e 0xe9e496841e873f 0x1aaa1cfc39f0e61))) (q (q (w 0x1afc1b184ab8b6a 0x640078097108a 0x317c0944363802a 0x26ec00a800f0032) (w 0x25c1b1875d0e16 0x1d642b3885e812f 0x5ec0e3823504b6 0x7a402e86a302fa)) (q (w 0x3c00c85ab0fc2 0x25c1ad83e3002a 0x16745f041e9803e 0x15bc1ad85190a06) (w 0xd8e04b81e90ec2 0x14c461589c10eb1 0x140c396874b0b3a 0x96c4ed44ff90b2))))) (q (q (q (q (w 0x145c3a5872d0d72 0x5400780190a26 0x1d7427f817d02f6 0x1d842b7848f06c6) (w 0x25c00f835b03d2 0x216461b872c82fb 0x215421b41e98a1a 0x6424284930d7e)) (q (w 0x2da21b1c015001e 0x15bc1ad801f03d2 0x1bac04b817d0e8e 0x5400780190252) (w 0x16d4422874283d3 0x6400781e90fc2 0x124c43341e9802a 0x10ec1b1886689ff))) (q (q (w 0x1d842b784ff0d7e 0x5f43a3836d03d2 0x1bac00a800f0032 0x25e04b83c709f2) (w 0x10c20bec17b1349 0x19bc12141e986b2 0x154441b43638cc2 0x148400044ff8682)) (q (w 0x2b2a375c7e10acf 0x9bc1cf473d88c2 0x6400a801d08f6 0x24b44e1439f801e) (w 0x23dc5ae474b88f6 0x1c2a3a9c5c705c6 0x541cf8739127a 0x225a007c019001e)))) (q (q (q (w 0x1b0a1cfc43b01e6 0x1aac385cacd0b72 0xb8c35547598b6a 0x1d862de85b50d82) (w 0x28dc43e84650bb9 0x1d843ac47a78aa6 0x1d8605c8b528eb3 0x13fa41bcc390ac1)) (q (w 0x16f4360489788ee 0x23de580887c914b 0x8542ce82a503ea 0xab442f89c10b0a) (w 0x2152152c5210aca 0x117c15242ad884e 0xfd419886a108d6 0xe7c60a83f50972))) (q (q (w 0x16bc2dc87e10d86 0xe5c1d1839d067a 0x1d32152c485001e 0x270425c859d1602) (w 0x2c441c3445f87ea 0x2afc3a68341084a 0x19a4335845f091e 0x57c607858503ea)) (q (w 0xfd417382e90aca 0x1f845d886c10d86 0x10f42de85b9182a 0xab415284370876) (w 0xcf419886a10afe 0xe8c1ce875914a6 0x90a152c00f072e 0x19ac33787091212)))))) (q (q (q (q (q (w 0x303c2c281f50cc2 0x159419886a107ea 0x123c3f086c30a2a 0xba41738759055b) (w 0xa9437a85bd0d82 0x90a22fc5af0b72 0xf3c337838500d2 0xed40fa8a450cc2)) (q (w 0xba4173858510be 0x11ae22585150aca 0x11ac1f683e50611 0x308c39c446b8896) (w 0xc2422880a7017e 0xfe41f286cb00fe 0x109c19886a107da 0xe8c1ce875914a6))) (q (q (w 0x186a03fc00f072e 0x1252384c0ad017a 0x1c242288a7f1602 0x217c0fa86690d2a) (w 0x1d3c235807f0b0a 0x117c60a8167027e 0x109c19886a1086a 0xe8c1ce875914a6)) (q (w 0xb9c16d800f072e 0x145415286f505d2 0x1b0c2b285af0fc2 0x12142de86c10b72) (w 0x43c1ba850280ff 0xe8c3b0842514fe 0xab42358397073a 0x1d6421383310d42)))) (q (q (q (w 0xa9437a82e905ce 0x15942d787e10a2a 0x16f436085b90d86 0xcf403f843701a6) (w 0x1b0c57b8485001e 0x145c5ef407f8b72 0x1fc38542a587ea 0xe94351407f8956)) (q (w 0x145c28e86c314f2 0xe5c1ce833b0746 0x41455942ad801e 0xe8c1cb839d00fe) (w 0xab6156826f001e 0x15242a58b1714f1 0xab615686a286eb 0x20da21ac9d50d4d))) (q (q (w 0x3c1cb833b0afe 0x2a6221ac517086a 0xd1c59384ed04ea 0xab439c851d08bf) (w 0x10d43618375081a 0xe741cb807f1566 0xdd600783a30676 0xdd453c85250ac1)) (q (w 0xcec2bf84350d86 0x3c1d18397073a 0xb3405b897086eb 0xb3c136887c886b) (w 0x9b623e84690576 0x1fc55983750dd5 0x3c1d1839d072e 0x12940b0801280ff))))) (q (q (q (q (w 0x1542b5886686eb 0x308413689e488d7 0x9b62a585c711ae 0x129606580cd0d7d) (w 0x13b603780730d7d 0x149626b820f14f9 0x14ea0f0c1e10839 0x12fa29dc0d5092e)) (q (w 0x21422b0c3eb08e2 0x10c08846a3941e 0x2ac5ec46eb80c6 0x18c06c81108e17) (w 0x2dc166827c8eb3 0xb3c2a985de8ec3 0xf241e5842a906f 0xd601a82288857))) (q (q (w 0x722484c2c71701 0xb1c5b3491f84b6 0x26e62518c1a934b 0x26ee2ad852f0b35) (w 0x11641eb83b917d5 0x8d4460832e88b3 0x23062e3854b1946 0x1d8a4edc7ef0ec5)) (q (w 0x10045f549e5820a 0x14c44d04401880a 0x2dc43c049a18ec6 0x1e4c2f987970c02) (w 0x1dfa4d0c9a10bfa 0x1a3c4d08a0f8b62 0x26a42dc87868d1f 0x2686347878b0ec6)))) (q (q (q (w 0x26844d4c9db0f25 0x28de21f8b6a9343 0x1cc0e6817f1651 0x143c4e581970ec6) (w 0x17f43c987d30a96 0x10fc51b87970b8a 0x26843c6868f0f16 0x152c28688ee8a1f)) (q (w 0x14ac3c6868f0f16 0x143e4d487630a1e 0x1e5c51b850d13c9 0x14ae3cb84a10f0e) (w 0x1e2c4ed891b0f25 0x212c29585c70d1e 0x212e25187868a57 0x1c3c477c2411211))) (q (q (w 0x12bc445816b0d9e 0x296c614878c9213 0xd941f085ab0f2e 0x10fc2e2850d1212) (w 0x1a3c3c5854b0a56 0x3b439c43658f26 0xd964ed83648e73 0x1e3239cc0f70e71)) (q (w 0x10dc2dc83570e56 0x14744f247398e72 0x17cc3cb87390f0e 0x14ac1b285fd0f26) (w 0x10fc347878b0a1e 0x143e11781ec86cb 0x14ae1ff840317d5 0x1dfa2f9c1671181)))))))) (q (q (q (q (q (q (w 0x1bbc2d887c71346 0xd962d7878706ca 0x143a347c0690ddd 0xaa42cd85990412) (w 0x14240cb829e8413 0x13d41e08200853f 0x19e20c8c19109e2 0x2e22100c2e705d2)) (q (w 0x2084507450f8bfe 0x1ce42d787868e73 0x113e3ca844f0f2e 0x1ce63c9898b036d) (w 0x113c3c485ad06c9 0x18c30a43658f2a 0x1024503444f80ce 0x1f1e00087868f17))) (q (q (w 0x11742d981e30f2d 0x8ec16c41e393da 0xcbc61d832d0552 0x24263c0876304b6) (w 0x3743bf82f70275 0x514034810b01a6 0x1c3c48486ef18a6 0x14843c9852b08b6)) (q (w 0x13141dc84591442 0x1e2c36784c70986 0x78c3c087870732 0x102a085c9ed0b72) (w 0x16e43e3413b872a 0x246425f41e38216 0xe56257839885ef 0x3cc0688a910119)))) (q (q (q (w 0x130c295845b073e 0xe543c484c708b2 0xd6c273408d83c6 0x10941c2841106c2) (w 0x1bbc6298069083e 0x14ac3678449011a 0x1e3c1ca87890812 0x1e34085845d07c2)) (q (w 0xcac3c0408d83c6 0x2b341578a1f05b6 0x8d42da87971152 0x29b441b85690b12) (w 0x1e0c224870f09fe 0x1e4c085845d07c2 0x13140f1878d011a 0x15143c040d1898e))) (q (q (w 0xabc5c3858905b6 0x1e5c45487d3159a 0x34420086cf0b6a 0x11741f084c5098e) (w 0x1e3404687930216 0xb8c10040d183c6 0xee4068813a83c7 0xd9408587c7011a)) (q (w 0x3462b28954811b 0x3032085ca7b15b9 0xd044a6413b808e 0xe562b985ea8403) (w 0xdfc1c3804106cd 0x123c1f184b886cf 0x17642f188668773 0x171c41988a90536))))) (q (q (q (q (w 0x1ee103807a8803 0x133a103c18b05e1 0x1072046c4d3011a 0x2d9a22cc0bd040a) (w 0xb1c5e0445b82aa 0x1e04578870e8987 0x131e0a48400898b 0x2aea269c4bb10e6)) (q (w 0x21b4148829504d2 0x134e2698489174a 0x131a27fc20f0bd1 0xbaa263c4bb02aa) (w 0x874412887d058a 0x1a0c2e385eb10ce 0x52445a45458cee 0x178e0a988488ae7))) (q (q (w 0x3e2341cac1107d 0x2a3a3c5c31d03ea 0x7cc53948258bf2 0x21260af8bba907f) (w 0xce01983c306a5 0xf0e1a3854b11a5 0x28fa469c0f305f1 0x21e20ffc2a903fe)) (q (w 0xaa64b680bb0046 0x1c62484c945021d 0x1e1c48cc6f7016e 0x1ae603f86b8929b) (w 0x1d2a4aac0010ed9 0xb1c1d3496d84be 0x1fc24d1c47b1343 0x1dea4d4c725136e)))) (q (q (q (w 0x1f1c3ca49cb961e 0x103c23283068f8f 0xf4c22588b0860f 0x17ac2f482130b06) (w 0x22ec1da8a61062a 0x84e16088a90b8e 0x177c10883af10f9 0x2cbc535831d062e)) (q (w 0x174e14d85d28b07 0x8542cf85d90bba 0x3744278ba7085a 0xbb41518900909f) (w 0x196c0aa81090cfe 0x22fc1bb84e1097e 0x123456b8a11042a 0x2dc5df42a3882a))) (q (q (w 0xa5465e829085db 0xe1c1b584290082 0x218a1d6c3ad0762 0xed435a44158a52) (w 0x171c45485db012a 0xf4c2e385dd0896 0x296204ac86d1066 0x2e4c42c44298a32)) (q (w 0x1384149467f8d32 0x104459344e18522 0x1934329860f0e12 0x109234cc06300ce) (w 0xeb446b445988b2 0x1d4c15a8c070266 0x1244171856d045a 0x8b62e3887107a6)))))) (q (q (q (q (q (w 0x7066188a550381 0x1e3c1168a1f0129 0x1e1c3bf82e30f06 0xc540fa85da845b) (w 0xebc5e243ad858a 0x219a1b5c36b11ae 0x218e41986b5843a 0x22460b0843f1121)) (q (w 0x29421b7c05706dd 0x57c26c48bf85aa 0x8260ff820889b3 0x238a2e9c53d0ba5) (w 0x3c24048e38a7e 0x240628b8c868903 0x7824edc60317cd 0x2ac50b41e1868e))) (q (q (w 0x9b628d826c93cb 0x502507ca671815 0x144437441418e2a 0x151654585448dd3) (w 0x1eca2c1ca670b05 0x285e3fa879d16ba 0x150c2a088530f49 0x143465a8bdc8a83)) (q (w 0x15245c548538002 0xcfc20d8c890d3a 0xe448f4a378582 0x247e586818f16ea) (w 0xe8251fc53d1779 0x210c27943a18c2a 0x3e2421c18f0eaa 0x2e8442182af0a92)))) (q (q (q (w 0x13ee27d88669087 0x100c1a9802f03a1 0x157411d818b0b36 0x16cc58289bd04a6) (w 0x17ba2cdc5f70a1a 0x17dc2f084290602 0xc06000859b094e 0x27b443c80c515f5)) (q (w 0x26f4582817f031e 0x42d985b713e2 0x16340058ad88853 0x13d42788353005e) (w 0x2c142db850d0852 0x15ec00085b3137a 0x584222400b8602 0x109c2df84d10996))) (q (q (w 0x129c00585f70806 0x27b40628878805f 0x2bec279817f031e 0x2c2ad802f077e) (w 0x16cc58289bd13e2 0x2e000850d0b6e 0xe9450385211351 0x16fc4e58bcf1762)) (q (w 0xbe21380010016 0x103420e847b16b5 0xbc19f80010016 0x281c4b083a48017) (w 0x2f3c2df89cb127a 0xbe5ad847b1762 0xc063fe882f0b51 0xbe206802f0001))))) (q (q (q (q (w 0xe961d2818f10e9 0x1d921dfc5bb0f59 0x2ee42ac44298b76 0x2eac05186b311ae) (w 0x28e2e380c70166 0x177430781fb08fd 0x11ec06180b111ae 0x15fc38e847f8b8e)) (q (w 0x1f742e38991005e 0x428f87cd0016 0xc0404e84e68997 0x107c1b98465134e) (w 0x147c4c8840d10d6 0x12441ca455b8002 0x156a2c6c6bd0726 0x147c40387cd0996))) (q (q (w 0x1f742e3840d0d1a 0x132e00584f90002 0x132c04c85bb0fc9 0x1e6a265c40d0002) (w 0x29c08c8073074a 0xe944da8710874b 0x14342dd86f102c2 0x132c4d380d30002)) (q (w 0x10341af80990852 0x36c1af89a68133 0x16ec3d240998132 0x21ac199855a86bf) (w 0xcce206868d0b8e 0xccc38a834f0b19 0x103434684f906be 0x1eea1d2c5c71322)))) (q (q (q (w 0x117426783930c06 0x43c20e8143069e 0xdcc24284910222 0x3741a287d906f2) (w 0x26441d2871512a6 0x143420685c70d1a 0x264017857f0002 0x16fc2138101088a)) (q (w 0x2f405683a0868b 0x254c5d7835906e6 0x208c3f185bb0f5a 0x2c000840d068a) (w 0x24f439440ad8132 0xdce48f8797068b 0x10ac27084df0701 0x184c467865906b2))) (q (w 0x31c059841d0c2a 0x1e5c1318853146e 0xbc286840d082a 0x43be882309f2) (w 0x16ec3d683730f86 0x143425787070efa 0x132c05687150132 0x2b6000800b005e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024599),(2,70427898747191049426509972),(4,136347965653057),(5,140202833027159),(7,163),(8,119860593524869),(9,999912927468396679),(11,119860593524871),(13,119860593524883),(14,80273342496796),(15,12886237208),(22,32040223829836485148057604),(23,16107118679),(25,1613965),(26,7969754638899999875205),(27,127558718095509),(28,1040433780048076967),(41,126457663250575),(42,508963938873499696),(44,846776242728116316),(45,59848580340445931772117127),(48,508963937195270151),(56,6198795139783477764230),(60,17614360195764928077432756408097587204),(61,112162870763652),(63,80273342496881),(64,9445602263832808669337),(65,554003234286264358),(70,77379554490087313092378676),(74,314470623812604946517932359740),(75,10939588632),(76,1040455217101594631),(77,1270064574820999191),(79,8187813917),(81,21103766325434662821460788539887362054),(82,999887088206897294),(86,1040455217437417559),(100,572024227247915055),(104,4685981958661636407358),(107,70126220505421030774784055),(111,14647106643980540108804),(112,508960088569397265),(113,100064081395765),(117,127555161366691),(122,855784545856987271),(124,8523710524),(125,1116993323036344440),(126,136349643374613),(127,118210453495974),(130,92915712581684),(133,3837386691972967055367),(138,441403896880578610),(141,3691421725),(147,104466222637203),(148,1121476580557750398),(150,1013428675696337044),(152,418870503634346005),(153,34156176199688194714189870),(154,1148524020670759074),(156,69825297244231),(157,32039153918684608174850087),(158,468430992672677956),(160,25994192765706785414881286),(172,6715123802920658149430),(178,633900261816965561004399460497),(184,9408924951217087725728),(185,468430992873914404),(186,468427692728123400),(187,8264961035892215423001),(188,436884902009765913),(190,127558718431395),(192,2150185501824687082370019671310342),(194,4169432579004164341805),(195,1315106069726666756),(200,1080991469287055493),(206,32038895686787773938122796),(208,77077322904560024413290656),(209,3763527634444456501268),(211,6494042136800291659911),(216,2576140873485902440565880637571116),(217,1148550411231920273),(218,1035927981531652230),(219,572019281593335895),(221,745532),(222,38387564205356126589870105),(224,21103766337815877488496731572041818156),(226,14905446628856175190060),(233,122106193763037305243082784),(237,1806001728584532012),(239,2150170653798176453410861072367660),(240,57181383393316),(241,314468808837270880602240155676),(243,10939957300),(244,51682885623830),(245,67076987822125),(246,102266259734690),(247,10773348929249241931780),(254,77378373736312819101745312),(255,105016045478050),(256,6510231629),(257,1153045212618424485),(258,3911083585281550499844),(259,8449478085501760348322),(260,77380144830929270763659426),(263,468430992672546863),(265,4685932398172464201781),(267,30239925592079),(269,9445818439364976648352),(272,70126183859670450447646854),(274,6678387953955746127964),(276,7969754636150751002757),(278,4340886319762105204754550232719412),(280,131957436235919),(281,1153027619626958993),(283,53329871134749),(285,1085493417432424617),(286,572010484828676117),(292,2213847997219260760069),(293,72846082535909922618753184),(294,8892199942172083364002),(298,53331481591825),(299,131948576833633),(303,11275534357),(304,972865490711019541),(310,38387859393795352796086301),(312,123157584216160),(313,864775251229179968),(325,123155503644693),(335,453124441942681558888263376966),(336,657599221733728277),(337,1967621538818196803081840795656198),(338,572019281996062817),(340,247727118711201797),(341,136351723798648),(342,815231805896556657),(360,869294794445946934),(363,99513923313693),(374,238706724847099912),(375,38085000704551694606196761),(376,106115691282594),(377,77380144857964065150337196),(378,9445818439364506919072),(379,6641264766282197532697),(380,972883632652992648),(381,69825297276990),(383,69825498636320),(384,2474706541639984282934696663859250),(385,88859885128368867582066694),(386,123151745474613),(387,6308978714),(388,262472306053458114634320543810),(393,34156139369251541522817057),(396,4169256928723024977937),(401,1080991469287342212),(408,80273342496835),(409,38387859362267955441336326),(411,15717068780756244143063044),(413,887298196832829572),(414,896305396087570564),(417,144297005587169337887797071298041693143044),(418,17046683701),(421,468429890140667909),(423,1842008533156143110),(425,13691822212),(426,15302434948),(431,15503024182),(433,32038895664264827462058000),(434,12080578612),(435,98531291680774055686422596),(436,126458200178887),(437,69825968316486),(438,126457663250566),(439,126458401448087),(442,123708950913159),(452,14905446628856040955950),(454,319785263914213397),(457,15053020595190753755202),(458,110621398517234025747955790),(459,923326993851793540),(460,1835229),(461,53330676457501),(462,932334193106534532),(463,123709488152729),(465,986377388634980484),(467,6174507028),(470,67074571878445),(475,74961665921310322167300232),(476,69825498677327),(477,9445818464106941358256),(479,139653479907382),(481,62129387118612),(493,571992890495352854),(495,50581092057133),(504,4169459613798752854093),(510,2271892347914856037619194541916176),(512,38387305905897049524961308),(522,1085494519158710441),(528,9445746381770938744994),(529,262474118187664802384907116550),(532,15503523894),(537,17593863946245),(538,50581091885081),(551,1787965337627672585),(552,6376087572),(554,38387158331941710465277956),(555,572007736318550042),(556,32039928772019792627572742),(557,4685909879624235933721),(559,486445941139324981),(561,572010485097168925),(565,572019282062991408),(569,53331481591837),(575,314470623591126924040689852422),(576,77380661375799826956157078),(577,53332622417945),(587,122406174350330066272141318),(588,311992929939422362203222278210),(590,1013432524188377234),(594,7896021699202881994838),(597,968354193227153534),(598,77379554359466430687420578),(608,277331515939669825596911108140),(609,69825498456093),(610,864790091011964980),(611,38387305919408949797748761),(612,55529364168729),(613,1040456873348636759),(617,1416241615949024671113285648094330916373209110),(618,77379554481079565961142425),(620,869287647083921543),(622,136347495620628),(624,10847144912743133528070),(627,3911115110478472429574),(629,16710942774),(630,7895967656007152246870),(637,4685945929314257789010),(639,38387896273771601955930159),(647,1121528812863496361),(657,1085497268072390852),(658,3837386693622905561120),(661,8892344073304956895284),(662,572017630178107414),(669,153825243458008318291305909706028520497158),(672,100067638599762),(674,314465183056012789434508877878),(675,572024230267854903),(683,572024230469156911),(684,13429734148748914294828),(687,131957301805245),(688,6510190624),(691,8121098327),(692,279808000370424893023302664236),(697,53331682893849),(698,119860593524904),(702,391858251249369095),(705,227808171048175156737998290976),(709,508963937866588197),(710,67793203953141596699989156689896636482),(711,32039855003058992589193222),(712,69826370871355),(713,8188166221),(744,292763115857379348),(745,32945590051500394952376348),(746,1008859097451651125),(753,53327991848977),(761,77379554359433991134437477),(773,1117024664285020265),(775,1751936540138848260),(776,508960090381066265),(777,1769950938648330244),(778,1787965337157812228),(779,7248510996),(780,1751958533056086060),(781,1823994134176776196),(782,3318039),(783,1842008532686258180),(784,9999974468),(785,11274821693),(786,104465886945415),(787,3350793),(788,4095641094161963606038),(789,10201309208),(790,126450683011092),(791,4685909879624235933725),(792,3186967),(794,3252503),(795,12281757724),(796,4686017992406457778224),(797,3350807),(798,32989308690452),(801,3350811),(804,3318049),(805,3350817),(807,3219749),(808,3252517),(810,3350821),(811,3186983),(813,3252519),(814,21103746043025966528323443807335579714),(815,3350823),(816,1769972931565568044),(817,14352044320389790793794),(818,1783483730447679532),(819,14499618272979467206722),(820,1819512527466643500),(821,1842030525603495980),(824,3285297),(826,3350833),(827,14942340130748496445506),(828,262462633392378466706752110620),(829,8560158547195238596744),(830,6510231572),(831,7423673912400549873440004898406470),(832,38085074315869460290191404),(833,980486898419940576772554489885),(834,3350847),(835,314470623664994976676175855620),(836,3252551),(837,3318087),(838,69824827506767),(839,810731499300200457),(840,14610298737421724516418),(841,745540),(842,3318111),(843,9150620954450769625110),(844,1319610220586147849),(846,50581561843748),(848,80273342496875),(849,2555846072693502838373811556286486),(851,1026900988382969956),(852,864771401797632064),(853,1143994578694602878),(858,69825297113135),(860,131951194325124),(861,6845546524),(863,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,1080947483116970008),(868,544996034964398118),(869,657604719426961424),(874,463918595878346759),(879,32040297805993102333558828),(884,36573806527539157284364295),(885,21442624430087),(890,684627416702812184),(896,14905541226988472623148),(900,1823994134646661126),(901,14647012061239526465542),(906,67),(907,1008886589873487968),(913,53332488495121),(917,572019281996062790),(919,62129185497105),(921,544994935452770340),(922,136347495735383),(923,827469),(924,8855247873139010101300),(925,2150098844208105591415719610859524),(926,7248552027),(927,1117012568181407864),(928,77379812613877415105822880),(930,827483),(932,663629),(933,4026769428),(934,15053020599040051101762),(935,495453140528062471),(936,14942159953224739758086),(937,572019279445590071),(938,125906229469332),(939,454892702778163205),(940,30238717452295),(941,1144039658134143063),(943,8781695141206916644998),(944,29139474292761),(949,8855464099249048592480),(955,9482747976646218530880),(962,32989040254996),(965,571992890830856224),(968,9150346253019401756792),(979,2292182188180615224978998815047726),(984,161085299392611),(990,7248289851),(995,1117010367412502580),(997,1182079702824601934320332160512943456423944196),(999,69825095983126),(1001,8855473082259450224692),(1002,1013428674756812935),(1003,139653278580805),(1006,1144039658134380649),(1007,62129387118652),(1008,1116972980930379896),(1010,1026920778719633462),(1015,1121528813467279513),(1028,1044961020249284777),(1033,8523702364),(1038,123315119627687931564097602),(1040,69825498636343),(1042,9408924972110560370878),(1046,10847153946333620658230),(1048,391848905400557593),(1049,8523595838),(1050,6308945942),(1051,62128581353501),(1052,127558718234788),(1053,32989308690457),(1054,32989040255001),(1055,17613609744134922034277388468646780950),(1056,30225580658762184805892100),(1057,8560320674033044545618),(1058,8121016407),(1059,572024230469492798),(1060,74961665921328464109158548),(1061,1013432523785158708),(1062,1013432525396541492),(1063,2150168178522966589296002363260953),(1064,34088551882774),(1066,84122774044758),(1067,1013428673683046536),(1068,495453140528439366),(1069,6174449683),(1070,6308945990),(1071,4464621033075656753200),(1072,7969682573058013659200),(1073,8523595823),(1074,8121000023),(1075,8523726942),(1076,572017632124526614),(1078,8523726910),(1079,1035933475532513344),(1080,572024229194113079),(1081,69825297129527),(1083,869296994543542434),(1084,30240126828564),(1085,16711139414),(1086,262470492037476332793191841836),(1087,10200981525),(1088,15033172061),(1089,1008859097451470873),(1090,819708462119526425),(1091,572019281996005438),(1092,56630687752217),(1093,6641553030194527731764),(1094,7895931627206777421888),(1095,8892375584755768656008),(1096,1121520014555553928),(1097,571992890495336480),(1098,9408852891972372971662),(1099,925773),(1100,69825498669118),(1101,2576128490155799620174094575067180),(1102,136904567070889),(1103,4563820564),(1104,8560158544446727987336),(1105,9445818439365110866080),(1106,968354193227153462),(1107,69825498357789),(1108,8523579452),(1109,571992890495352870),(1110,8188076092),(1111,47833453633555),(1112,2271904730338006202848682145497134),(1113,508942495712141344),(1114,53331682918429),(1115,8264902537481343279200),(1116,869298644079460514),(1117,67077457584181),(1118,32989040255012),(1119,106115020202153),(1120,77378373619194486019907685),(1121,1144039658134380631),(1122,6778749010),(1123,4685981954812271927321),(1124,468430989786751023),(1125,34088551882790),(1126,62129185620038),(1128,15905800284),(1129,972895729965277320),(1130,486445941139406916),(1131,8523710556),(1132,571992890495377446),(1133,53331817308189),(1134,62128917299232),(1135,57179302330373),(1136,139646433116213),(1137,33854018585804027250196524),(1138,105007051874342),(1139,9445602264932790042685),(1140,1080989267109191734),(1141,62128917282848),(1142,508960090381361177),(1143,62126769283089),(1144,4685909891719534927897),(1145,571992890495377430),(1146,38387859393796452441759781),(1147,18777495630925193877956351306271932460),(1148,37387422310425),(1149,6778748948),(1150,12079800341),(1151,1044961018638188636),(1152,572019281995948094),(1153,69825498456117),(1154,7248551956),(1155,59380137893913),(1156,756683903913345044),(1157,69826370822199),(1158,125356539945014),(1159,67076383940677),(1160,1010193228048634083570570797104),(1161,58337607564899076342235246),(1162,477901680581208801499799199793),(1163,30240126828569),(1164,963853888912793621),(1165,67077793423452),(1166,572024229395554366),(1167,72846340961489029965455529),(1168,4538191810746502094868),(1169,66528037576771),(1170,7584096288),(1171,486424497910882324),(1172,88512363921416),(1173,9445818439364976591008),(1174,6174695484),(1175,6174572604),(1176,139646433239133),(1177,53330877587476),(1178,11275083869),(1179,55531511455769),(1180,53330877587481),(1181,62128917061661),(1182,434205),(1183,29140413874201),(1184,131951596797973),(1185,105559626096665),(1186,92368640614409),(1187,34156176145638401780121606),(1188,69825297104947),(1189,72544035543912610829885504),(1190,963869286505037845),(1191,869298094457880736),(1192,53331817111572),(1194,117659019452520),(1195,53332622442525),(1196,53332152852505),(1197,69825498636358),(1198,69826572492892),(1199,6510329888),(1201,572019281996062807),(1202,117654254493782),(1203,30240126844950),(1204,35735805788177),(1205,391843405627465735),(1206,92369177772061),(1207,72543444770686604279021585),(1208,50581561843732),(1209,29140413816857),(1210,30240126771225),(1211,1143983578276077593),(1212,572010485164728400),(1213,1144031964371361887),(1214,59377990410260),(1215,16711483518),(1216,1116976278525190177),(1217,117653515968562),(1218,5192871331931180512407868379775136),(1219,1143998428126150782),(1220,50582098714653),(1221,98962556821556),(1222,67077793030189),(1223,13745371906055),(1224,8187994189),(1225,1080943081916432416),(1226,6510215200),(1227,67626274054214),(1228,4169459613796068098093),(1229,1144039658134143058),(1230,32039965665502441817620524),(1231,83569393803297),(1232,50581897191444),(1233,4362313748),(1234,571992890495205405),(1237,35737349365785),(1238,15089945617330784911409),(1239,6778232857),(1240,8187772957),(1241,9371981942711529709673),(1242,5838708756),(1243,5838905373),(1244,8302007728900135895174),(1245,77380144817418472820965545),(1246,126459139006569),(1247,5838708761),(1248,572024230469492830),(1249,5503164436),(1250,57181382934548),(1251,125905088127045),(1252,1035951067718557792),(1253,136355549347945),(1254,8523317277),(1255,99515734925349),(1256,314470321470415540720478142508),(1257,88520954478620),(1258,62129387135077),(1259,572019281996062758),(1260,292749920375586836),(1261,8892344059559182352544),(1262,55531847295029),(1263,9445746381770133438626),(1264,9445746394417134698656),(1265,77380144799408473029337248),(1266,29139474259987),(1267,508963939276062756),(1268,972865490711134341),(1269,1153027619224346784),(1270,1035926878462746676),(1271,56631157776406),(1272,1035927977974374454),(1273,136349442048082),(1274,83568722616344),(1275,508963937061052424),(1276,35737819324436),(1277,8486529178192438960152),(1278,1026904286045216792),(1279,8855473082259047522356),(1280,9445746397715736297553),(1281,2150170654704944627616125928456236),(1282,1080963974248079414),(1283,1080962874736451636),(1284,544997684566949905),(1285,1035951066040688662),(1286,869291495843684413),(1287,1783476034336047136),(1288,47832917008403),(1289,7121289985950399873177),(1290,6912925718),(1291,76774685616783690067050544),(1292,106115154362521),(1293,100059920703542),(1294,126450682830909),(1295,12080128061),(1296,1026919679208005684),(1297,7584096350),(1298,131400163344446),(1299,544997684701659216),(1300,131948912238645),(1301,508963939007627272),(1302,6936790980428728860740),(1303,37387422310420),(1304,14647012062339038109700),(1305,92365486563353),(1306,123314603042287727034376258),(1307,8560320612453413462037),(1308,62129588469808),(1309,50583038042137),(1310,25994340335139282386731012),(1311,105565196861547),(1312,34088551653395),(1313,136353871233078),(1314,17614218290707897049534109230584750124),(1315,6510305348),(1316,436884902144081945),(1317,69825498669088),(1318,391851654649405465),(1319,1080933736537448515),(1322,69822679752751),(1323,62129588469840),(1325,4685981960860727042128),(1326,508963939276308548),(1327,125352446664771),(1328,876604),(1329,69826572492860),(1330,53881573171255),(1331,876636),(1332,88520953921552),(1333,6174548027),(1334,6174498845),(1335,69827176046639),(1336,139646433157173),(1338,14905446628856040898589),(1339,106113677393944),(1341,468430992672219143),(1343,6644531220),(1344,32040260876464611278397460),(1345,3837386691975785865248),(1346,3837377684772437008389),(1347,486445941273698372),(1348,756683904383131668),(1350,69825297129531),(1353,572024229395554336),(1354,14905446626656480772125),(1355,69823350923296),(1357,33853833920188962826453008),(1358,7969754636150751002769),(1359,972895727079120967),(1360,15944596504593),(1361,819690869933482009),(1362,69826370846779),(1363,508967238012370989),(1364,2271899778577775274351287710793772),(1365,2271899778577775274351287710793789),(1366,131956831748201),(1367,122106193731488467680346156),(1368,571992890025566240),(1369,981902380337037398),(1370,12684615772),(1371,32040297616812779986280454),(1372,468429891281559557),(1374,53332488609824),(1375,122408425186410819356295234),(1376,119688342092277903713206338),(1377,12684329028),(1378,57180980633668),(1379,508963939276259396),(1380,7584129121),(1382,69826572509246),(1383,468427692862636064),(1384,5503164441),(1385,57181383442509),(1389,463906499438460975),(1391,144296838723706290810476723457673614475268),(1393,99513923313756),(1394,6174761020),(1395,92365486825505),(1396,55531511422981),(1397,79171347292193),(1398,508960090515578909),(1399,53332622385169),(1400,53332622712861),(1401,69521425910060841983803542),(1402,1376349),(1403,69826572509278),(1404,508967238012543024),(1405,126451958226972),(1406,7969808679346279424133),(1407,118757524643975),(1408,62129319985231),(1409,8187953229),(1410,126455112474729),(1411,972865490711117959),(1412,17046528094),(1413,6752080354657738432599),(1417,53331683188761),(1418,6912983127),(1420,69825162911773),(1421,1153027620231053345),(1423,123314344747334449559617602),(1424,18777495598732707710884520402922766365),(1425,25994340362177373765050388),(1426,57181383442468),(1427,6778667028),(1429,53332421566496),(1430,62128917159968),(1431,50581897322528),(1432,12818833518),(1433,572019281996030039),(1434,8523358237),(1435,794691),(1436,436884899660742676),(1437,508960090381361181),(1438,548917),(1439,549493036112338997),(1440,67074706038837),(1441,6235688629024300695568),(1443,1031427680908943508),(1445,35737819324445),(1446,125352446599196),(1447,68010194893606654997430422),(1448,633902376256369086662053855284),(1450,972883632652992660),(1452,30240126771220),(1453,131949516365852),(1454,571992890830938160),(1455,17593863929873),(1456,1144040757646008425),(1457,1035911485299957784),(1458,761192459732680849),(1460,1121523865665151129),(1462,4686022496006085025847),(1463,144296838723706290810587421937615168020501),(1464,572019281995767863),(1465,572010484829003831),(1466,1031430430090764457),(1467,292768064666312729),(1468,35738288889881),(1469,69518842983032871031676961),(1470,6678482547141717557264),(1471,123706333732928),(1473,9445746397716005126289),(1474,1153061706366836926),(1478,436884902144081949),(1479,106113677393948),(1480,68010268698602297355346065),(1482,33249297426088228964261943),(1483,38387232159450402956697625),(1484,1153027619761291424),(1485,1031423831812808851),(1486,69825297080375),(1487,423386197419933718),(1488,125906699329705),(1489,7969961813278951940243),(1490,2576128490155799620174094440783916),(1491,423386197419933721),(1492,8264902534729476866100),(1493,1842008535035191302),(1494,6510116924),(1496,131956831363177),(1497,20272877106370138091793196425368715270),(1498,104465886920857),(1499,7181353014),(1500,67076383744045),(1501,74961665921310322167300244),(1503,130618134431408136),(1505,125906229338245),(1507,6509797393),(1508,139647641436257),(1509,876637),(1510,69826371133527),(1511,131956697145449),(1512,869299194304921649),(1513,6510272532),(1514,10000015447),(1515,79171347521552),(1517,8264830478786988376160),(1518,8560320682272401825812),(1520,572024229798355023),(1521,13429734148748914237484),(1522,4058752127208975163439),(1524,508963937866604583),(1526,67076383842349),(1527,84023517582450822507331602),(1528,7248601189),(1529,123708011511969),(1531,2576128491667288936085707345477676),(1532,544991085618315332),(1533,1080990362929848399),(1534,30830043577577798159613956),(1535,262463237744553761983627837444),(1536,1747451633954234372),(1537,32989040255005),(1538,572019281593229374),(1539,2576128491667288936085707815362606),(1540,136901412503606),(1542,32038674285319895036256262),(1543,508967238012510256),(1544,963869287646036020),(1545,32039928772019790211653652),(1547,963875881494577216),(1548,11275534423),(1550,247607957346947703477347958790),(1551,314468809944152092266396573749),(1552,4686022496006420889679),(1554,5030607092461034819025519951233160),(1555,88514981232656),(1558,508967237810921489),(1561,391858251249393671),(1562,4026966045),(1567,391847256133115929),(1570,69825498636350),(1572,247715573369307155),(1573,139648178307093),(1576,972865490711109768),(1578,884827),(1581,53331682893841),(1582,29138736037896),(1585,14905446626656480772140),(1588,2150170653798360943369593620054020),(1590,58337681351875366213795860),(1593,69519950026403262925840521),(1594,1013398437112578076),(1597,2150098843603716468584700197396484),(1598,99513923313761),(1601,88255422209552704338296836),(1602,12684615777),(1604,59379802447925),(1606,7248535643),(1609,1315079681447600149),(1611,968361891083747464),(1617,572019281996062768),(1622,2150158270771006118243477641109550),(1631,549501284328996941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc23f80a30e1d 0x13e42bf84150a82 0x1034346871509b6 0x2ce14485c71322) (w 0x1dd4199847f0e19 0x136c27c857f0166 0x2ce2e389910e2a 0x10a42dd84150efd)) (q (w 0x2cc1af83330146 0x1c5426d84f90afe 0x171c4c8840d0d1a 0x2b401784cb0132) (w 0x28e40e858c8133 0x210c4f6893d0e3d 0x103428689bd160a 0x428c800b16c2))) (q (q (w 0x7e445e400b8132 0x177204cc2cb01f2 0xd3a056c5c90896 0x2ce089811101b2) (w 0x18c30f834f1891 0x13a2199c0b300ce 0x2c3d941f183e2 0x33411443598f82)) (q (w 0x16041e688e286bf 0x219c25c89d1043a 0x40453b43739066 0xa7414d829086f3) (w 0x10ec3ea89b8853b 0x13c4dc43a181e6 0xe7c21d8161023e 0x16f43d143a581e6)))) (q (q (q (w 0x10a62288308882b 0x219a09cc3cf0271 0x1422215c3cd0796 0x2a72222c215043a) (w 0x21dc0e4447f82d6 0x21a2265c18f16ea 0x17fc49544df8a02 0x150601e896a89d3)) (q (w 0x107c207841109cd 0x1d44624455b884a 0x16362888a868b03 0x109459383b50409) (w 0x11dc1fe459b868e 0x11ec2ad465988ca 0x2e9431d8bee8ea3 0x169c20784110726))) (q (q (w 0x22a409584008c77 0x123423084570976 0x1e6e246886288af 0xd922c9c5550b25) (w 0x1c2433443658b7e 0x1ff622781108fb3 0x1acc1c9855918a9 0x235c2e985dc903b)) (q (w 0x106c20045d38b8e 0x1a642d18c828803 0x106e0898b2700ce 0x8ec0c580330415) (w 0xf8c25e40338aba 0xd942de87c68417 0x16ec1b2879513da 0x15762c184be8477))))) (q (q (q (q (w 0x17622c1c475058e 0x1a6623884b9075e 0x20be554863b1189 0xd04421c12f0849) (w 0x134a429c46d0ac2 0x1dfc3c186911462 0x1e3c26384890476 0x12243c18aa915d2)) (q (w 0x11b43c784c7091e 0x134e1708618898f 0xc1a435c1391161 0xba42e9887d0256) (w 0x219c41984b9079a 0x12ec34c8873173a 0x235c0fd87830f1e 0x1dfc2e388ad08da))) (q (q (w 0xecc421412b8476 0xba42e98ba50ac2 0x7ec3c1878f05c6 0x171c456846d11ae) (w 0x123c244823b0efe 0x131c417412b8256 0xee421387830f1e 0x171c2ee88d703f6)) (q (w 0x1c3a183c23b0efe 0x17742bf830710a6 0x1f4a183c7890b8e 0x226443683070b72) (w 0x262c3c4812b0f12 0x30443b1412b8f12 0x118446843078256 0x2f342b188b10b2a)))) (q (q (q (w 0x35c2bf85c705d2 0x1e3c1f083eb07c6 0x1e0439c825b0f06 0x1e1c28c850d16e6) (w 0x1e2411d877f0256 0x1e5418389ed0ec6 0x262c4bc40d786ca 0x1e24095878701ae)) (q (w 0x4ae2fc88a281af 0x15fc183c5f916a1 0x131e3b180d70f2e 0x1e4c1f3848b0971) (w 0x1e24263898b0f12 0xf9e3c4848b098a 0xf9c37780dd03d1 0x1e2411d877f0916))) (q (q (w 0x187c15188ae83d3 0x37408885410866 0x7a43c1878f163e 0x1dfc3c486ef1656) (w 0x52442742a38476 0x1e3c15184b502aa 0x8ec3bf87890dde 0x262c3c486ef05ee)) (q (w 0x121c2c142a38f12 0x1e0c387814f15e2 0x1d8a0f4c1e90f12 0xa8c06b8797060e) (w 0x7a43c042a38afe 0x53c2c141e98546 0x109c50387c68547 0x7a60f483650f2a)))))) (q (q (q (q (q (w 0x35c17bc5b50f2d 0x23206bc1e90f0e 0x2c3c384a10876 0x35c2fb83650f2a) (w 0x26c20f4c0d702c2 0x7a43cb85c7143e 0x1e1a0f4c7810e1e 0xd943ca843b0016)) (q (w 0x51c20d430781ae 0x106e02681b487cf 0x14bc0c581c903a2 0x27b4177418b84a6) (w 0x1dfc3c680d7095e 0xd943ca823b0f0e 0x17840f486ef0b6a 0x2a5c3ac87d884a7))) (q (q (w 0x171c1d6815112d2 0x1d1440e415185c6 0x1a9424a838b05df 0x91415a8b5c8867) (w 0x54421986750cd6 0x20cc1d685710ade 0x1e0c3c785c710da 0x1e342bf80d7095e)) (q (w 0x7a4377842705c6 0x1e5c11d87810efe 0x18a4526415184a6 0x1dfc3c380dd10da) (w 0x1e5c17181510476 0x1e043bf878d04a6 0x5460f486ef0476 0x169c06c84510b1d)))) (q (q (q (w 0x224c45582950206 0x290447181c10432 0x22c20e0c3d305c6 0x75c535847708ca) (w 0xeb441983d30382 0x1e3c17185c710da 0x1e042bf877f0f06 0x13e40f486ef0476)) (q (w 0x16cc3cb41c182a2 0xe1a0a8c1510382 0xbdc3c341c180ce 0x35c1b287950016) (w 0x180c0b384d083d3 0x35c25180d702a2 0xea4209886a84a7 0x10c443389ef10c6))) (q (q (w 0x1344242884d085a 0x94c3c380dd02ce 0x180c2bf87830f1e 0x8ec3bf80d702a2) (w 0x1254200425383d2 0x28c434d8aa1021e 0xd041a486910cce 0x12bc3c1878f0016)) (q (w 0x8ec3bf806901ae 0xe1409c83650f2a 0x1b3c2248069070e 0x94c1f084090a56) (w 0x7a406b81510616 0x213420189ba84a7 0x180c510876304b6 0xd943ca80d702a2))))) (q (q (q (q (w 0x23f45df425384a6 0x102436780690e1e 0x180c129816709a2 0x263a129c0d702a2) (w 0xabc49542f781b2 0x1cc40b385c70bba 0x7a406b81510c06 0x212a129c25308ba)) (q (w 0x180c183808d0016 0xc2c44583650f2a 0x1bbc06b84af02a2 0x1e54503808d84a6) (w 0xc4c2ed415186ca 0xd8a129c3ed0aa2 0xc1e2c2858903ea 0x16e43c3800b01ad))) (q (q (w 0x174a189c3650f2a 0xba423284510172 0x10060f4823b0efe 0x90c08780870219) (w 0x1984334866f0e12 0x14242a9828d033e 0xc2409c8c2100aa 0x1f1c1cf86ef0802)) (q (w 0xb9c17488670016 0x1f4c4ff886d197e 0x1e0c3c783130f1a 0x35c257823b0efe) (w 0xd943ca808d0f26 0x21b2146c1e90b8e 0xa34171808d0fa6 0x10060f4823b0efe)))) (q (q (q (w 0x54443685b90459 0xa34171840109f2 0x5460f4823b0efe 0x16740fa854706c5) (w 0x242c42f858517d2 0x1e3c04285090a06 0xd5c3c9823b0efe 0x27fc0f487d30f1a)) (q (w 0xd943ca808d0626 0x1a3a042c15107c2 0xf5406b83850742 0x21436783e10ec6) (w 0x16742f48b950f0e 0x1f4c0a883570a06 0x7a418989ff0f1a 0x1dfc1b28795011a))) (q (q (w 0x2c45ff40858476 0x174c53f81fb0186 0x1e0c3c788a911ae 0x14240cd819f1216) (w 0x140c2ce85e90a8e 0x1e343e9815106ae 0x1e54046831313fe 0x7a411d877f06ca)) (q (w 0xdbc1e38af2845b 0x117423284cd0612 0x1e0c3c7836b045a 0x121416d8085095e) (w 0x1e0406b81671382 0x16742f48b950a8e 0x1f4c0a883570a06 0x1e4c18989ff0f1a))))))) (q (q (q (q (q (q (w 0x1dfc1b28795011a 0x14a042c1e90476 0x32c35f405387ba 0xf345d2408d9776) (w 0x1e1417d85e70592 0x10942cf840f0756 0x11bc25c80c511b6 0x2bfc42a808c81af)) (q (w 0x1bdc36b844115fa 0x12ec0a18149029a 0x1f9c38c846f0b7e 0x102c1eb8012811b) (w 0x1b4048808f077a 0x32c141401380fa 0xca4126832c82a3 0x15ac3a841e98bfe))) (q (q (w 0x1d42116c03b0fda 0x1fb411685e700aa 0x33435f803b014e 0x1c6411a85c70196) (w 0x5b43a189da8477 0x93411d87f0849b 0x8b415789128477 0x171c23d816d0bba)) (q (w 0x33435f80a70476 0x132a116c7190196 0x1db43f587e9035e 0x1d0c28685150a36) (w 0x32c06686bf045a 0x6bc12687f0835f 0x8b63a18080835f 0x8bc33d81170659)))) (q (q (q (w 0x171444e82f30456 0xbca08bc25b0a66 0x8ae16a825b130a 0x8ac29782d70fd1) (w 0x1fcc0af832d045e 0x22e416a8719022e 0x96c3a1822d05a6 0x17fc63e87f2822f)) (q (w 0x45e08b86030fce 0x63c29784ed03a1 0x96c08b87e91736 0x8ae0b88084822f) (w 0x1fa2116c8b90109 0x2dd4042422f8a3e 0x9361d8890e8477 0x22e4042894d0f09))) (q (q (w 0xa0e15781010e86 0xa3623d80b9074d 0xa9a189c0d515bd 0xd8e2e7826905ce) (w 0x2aa21b2c24d10f9 0x17a41e9887d0aae 0x3a435c436f9066 0xf1e28088f08743)) (q (w 0xc9a0dac2270369 0x232410f422785fa 0xba410b85710336 0x87e1548a30842f) (w 0x2144149821500f1 0x13641d0407984c6 0x85613f818d1092 0x941d580d918d1))))) (q (q (q (q (w 0x12fc0898411081e 0x254449c8957021a 0x960a4846f0172 0x2a0213fc3cb097d) (w 0x8dc4b94293957a 0xc9e3298c82846f 0x1fd21e6c2cd01f1 0x2c38c43d78016)) (q (w 0x10060058ab287bb 0x12e026804b052d 0x238a026c00b0fd5 0x7e413e44338272) (w 0x2f4a243c2cb01f2 0x1a641b9423d847a 0xb3c15d845711ae 0xdce23a85c71152))) (q (q (w 0x115e4198a0d1151 0x1c420d8c4710361 0x15c09f447188ea 0x131649e871080af) (w 0x131e13c80ab1839 0x1c421ecc3d90815 0x2afc0e9440b8906 0xef61de83d8899b)) (q (w 0x1c321ecc2c50cd5 0x1c42295c085127a 0xe8408e454195e2 0x1bdc5b487e68b07) (w 0x1656163871a8b1f 0x176e2e388810bba 0x50202cc51d00b1 0x236413d81418086)))) (q (q (q (w 0x17de13182e311e6 0x98c1488141051d 0x18a61578bac8283 0x2b1c1e1841908bd) (w 0x160a20cc51d0a96 0x117e0ae8aff15fa 0x160e23686291459 0x1c62311c6230ecd)) (q (w 0x199e3d98653858e 0x273a33ac4771235 0x1f7c1e189e7014e 0x1eca1e1c51d068e) (w 0x4ca261c7190986 0x11bc149467b8ad6 0x51c4d242938292 0x1b3e1a08ba48d1f))) (q (q (w 0x50c0898069184d 0xb3438d46ef8616 0x1cc6519876e8e1f 0x2f720c8c1910645) (w 0x280452d4323867e 0x134e16e84d28e73 0x2c406186d50c3d 0x1ce42a889b50726)) (q (w 0x12442d881610eca 0x171c4e084850926 0x103421f87750ed2 0x2ab43bc870d0ee6) (w 0x15d239cc97f0b5a 0x16bc3b6449b8936 0x16bc410876c8ea3 0x16ac3be85b10eca)))))) (q (q (q (q (q (w 0x1dfe5f987638ede 0xabc2d887850ec9 0x1c3406285ff1256 0x1d8c3bf89db010a) (w 0x1ce460c47638e5a 0x1ce63a886010ec6 0x16223a8c40d1475 0x1844386477f94de)) (q (w 0x1d8c3bc87390ede 0x2ccc3b6843d0dda 0x16b43b987390ede 0x1dbc49a87630ef2) (w 0xa02308c97f0e72 0x1cc20c9c19305aa 0x32c15647318e72 0x1b3422f8aff15fa))) (q (q (w 0x1d8c3bc870d029a 0x50c30887390ede 0xab639886ed0a56 0x1dbc3b189250ef1) (w 0x156a156c2ad0e72 0x1a4222fc5a31602 0x15f430a8c1d0aaa 0x167c2e480af0182)) (q (w 0xf7c2ee87850bbe 0x265a057c263059a 0xb3405785dd0792 0x57c0b889ca8183) (w 0x24f401280850dda 0x1cb43ba87690002 0x2d520b8c2ad0ef6 0x16d43b643c981e6)))) (q (q (q (w 0x1c343be81710a57 0x15f62de876482e3 0x1df40b885b70ec9 0x19c05d810e82e3) (w 0x66c0cf87d88c23 0x1dec005852a8e5b 0x1df40b8876f055a 0x22b455588d682e3)) (q (w 0x12242e3846d06d6 0x1e2c380452b891e 0x1c3431189cc8e03 0x2c1c07680708e63) (w 0x1c60b4811d0242 0x1d9a39cc48b0415 0x25c23b1c2ad15ce 0xab439847658582))) (q (q (w 0x1e0e2da877c8f03 0x131a3bfc56d0efd 0x263415c826514c6 0x14645cb47878b8e) (w 0x2dc2e8478986ba 0x149c404478b828e 0x6260c480848f1b 0x212140c2810109)) (q (w 0xb4c0424285850a 0xb5616a808485a7 0x212143c2870109 0x33404240cb8196) (w 0x6360c68084819b 0x21216cc26f05b1 0x654042418f831e 0x1e3e4508084832b))))) (q (q (q (q (w 0x21217ac2f50109 0x8cc04247558eaa 0x1e4e5a380848467 0x2123cacb9b0109) (w 0x2bf404247979746 0x1f4e57180848f8f 0x2123eccbc30109 0x89404247df98fa)) (q (w 0x20265d08084844b 0x2120d0c1a10109 0x2df4042424b8496 0x20e641c8084905f) (w 0x212421c8bf0109 0x276c042484b984a 0x9be1378a3e909b 0x212427c91f0109))) (q (q (w 0x132c042435f86be 0xb5e16b80848997 0x21210ac2150109 0x23404241af835e) (w 0x7a60f48084811b 0x212252c4a50109 0x5440424117822e 0x16602c808482a3)) (q (w 0x2122c1c5830109 0x64c04243c38786 0x2163c680848327 0x224c52a8a7516ed) (w 0x1d5a3c6c14705c6 0xf5a1a8c351113e 0x2022429c3dd139a 0x25743f4486b956a)))) (q (q (q (w 0x214a435c7f110d6 0xf0c3f48793055e 0x45c1eb87f1035e 0x6be0b387430342) (w 0x175c215856b144d 0x98c4c14793983e 0x21f20d7c79d035e 0xf4c22887e90e6e)) (q (w 0x17a441980330432 0xcac16d82f11196 0x1d0c3f6860304b6 0x2ada019c5c70f8a) (w 0x232c2ab8acd01b2 0x13822abc5c710a2 0x17c04380890c72 0x17e086810f02b6))) (q (q (w 0x28c401587930849 0x1994322865b00be 0x1fc42ab82e90c32 0x1fb418584af0066) (w 0x2fc49e81670f8a 0xb2c15c82af04c6 0x6bc37b8917107a 0x129c24040338f3a)) (q (w 0x96c12786a301a6 0xf5c2fd82fd0656 0x20f415782cb0066 0x59c3f6830b04c6) (w 0xce0d786f70f3a 0x13da02fc0b907b9 0x1fa42a4833f031e 0x11ec13688d7084a)))))))) (q (q (q (q (q (q (q (w 0xc22044c7c50fda 0x17a4419824f87a6 0x2241ee44a78b8e 0xf5c426805f0fe2) (w 0x6bc37b80330342 0xe12019c1670e86 0x1db202fc42b0272 0x24f41ee40338066)) (q (w 0x21ac23d83dc8113 0x59c3a181a107ae 0x686044876d0afe 0x6843f880890495) (w 0xce3a181670066 0x1c620d0c06905d9 0x29bc65641af84da 0x30842c38c8d0536))) (q (q (w 0x32fc433886d01f2 0xcc3f3424b8b8e 0x2be23a80ae85db 0x2bc24580c10971) (w 0x1c5423a85dd0a86 0xad41ec40af859a 0x186c55c85588183 0x18643348c8d0d5a)) (q (w 0x67c134836b13a2 0x15c414a82910a02 0x14644198a4110da 0x20cc234865c87b3) (w 0x22a2245c8a910da 0x122e163848b08fa 0x1c4a0f8c1f503e1 0x24f438944f784da)))) (q (q (q (w 0x5ae0b587c68a03 0x1fc22abc3dd0e4d 0x7222c3c76d022e 0x278231cc1d118e6) (w 0xecc31d43d587aa 0x15621d9c41f084a 0xb042ee88bb076a 0xbb623682ec8c77)) (q (w 0x197625f83f70dad 0x1fc2351c14302d2 0x1cbc36b479394ba 0x145c4ea472f88fe) (w 0x1cbc053892690a7 0x1fc421f82c10a96 0x1fcc3f4876d0fde 0x11fc61686d68e5f))) (q (q (w 0x16b43f58565087e 0x16ac3fa87ef0fe2 0x11fc3ea84a488ff 0x1cbc3b687e9087e) (w 0xd1c3c9447f8fe6 0x16b43f584d70fde 0x404257858f0a1a 0x1fa423f87b30eda)) (q (w 0x2dc43d9447f8fe6 0x1fc43fa858f0f3a 0x1fbc2d585310b62 0x404257847f0eda) (w 0x11fe3f985ad0fd6 0x1f9a2c7c3470b05 0x3002397c47f0986 0x31c0a088bd09a6))))) (q (q (q (q (w 0x1fcc397887a89a7 0x1e4e05388fa8e5f 0x12242478ba51599 0x18e63a0863890d7) (w 0x1fc408b89890e31 0x1f9c23683471592 0x81c3f4872f08fe 0x17fc29988a30c72)) (q (w 0x1cbc2d6874304b6 0x21aa08bc7f30b62 0xea42c28af70aa6 0x145c1fa85310322) (w 0x1f143f688c10fd2 0x1f9c2d8879d0e5e 0x45c3f8856508fe 0x1fcc43d85ad0fd6))) (q (q (w 0xfd462d87188323 0x1cbc17c80750dae 0x45c3f8847f0fce 0x45e3f981910b86) (w 0x3bc27680350441 0x16b408b80e910aa 0x6442e085c30b62 0x1db4397815f0fe6)) (q (w 0xb0451b8bac806b 0x742074c46d0eca 0x31438c41178a1a 0x1d0c157822d0f0a) (w 0x86410e88ca8323 0x1b5c5e38718840f 0xc942fd82590fce 0x1fd417e81910652)))) (q (q (q (w 0xe9c41782608323 0x11b42208bc705ae 0xabc3f382d90e32 0x91c19683250bf6) (w 0x16fc0c881dd03ca 0x1db43fa82fd006a 0x74429787f08323 0x285a0f2c2350482)) (q (w 0x1f9c07a807d112a 0x52c0a782db0dae 0xc2c18e83150286 0x101403d828081eb) (w 0x574048808f0026 0x74436b80510a5e 0x3d411a81e5038e 0x334252871910aa))) (q (q (w 0x1e54276818f0ca6 0x1463b6818f050a 0x2eec252806d076d 0x5a401a80330b7e) (w 0x1f1a07ac0510f66 0xcc2df88550882 0x1ecc07a8169006a 0x2aac2ee40f580a2)) (q (w 0xfec1f985c711ae 0x5342478489097e 0x1fb438c808d08de 0x2363f380350f8a) (w 0x1b5c01a803309b6 0x1443d9819101ea 0x16dc04687f483cb 0x1443d9803309b6)))))) (q (q (q (q (q (w 0x23607a86d7006a 0x2343ce815f03c9 0x1db2028c0510f66 0x1ecc0af82fd0256) (w 0xb2463d408d8fe2 0x9e408686ef056e 0xaa448c814304c6 0x1bdc3e287ed0286)) (q (w 0xa0c19540f58f3a 0x1bdc3ce82fd01ea 0x3d4116822681eb 0x1fc412d85f90e86) (w 0x2343ce86c90336 0x1fac2bd85630f66 0x1c6207ac7f10aee 0x1e7413186f712e6))) (q (q (w 0x8ec0c581ec8257 0x15ec07a87e90256 0x1ecc04687430aee 0x12a455940f58fe2) (w 0x16641dd812b970a 0x101c095418b8bde 0x66e12d8b1a8257 0x19fc0888a310d6d)) (q (w 0xac541837106fa 0x147c26b858d0e66 0x15243ce85e10f8a 0x2bbc36b812b0b2e) (w 0x17bc24284bd0fe2 0x44429787e88223 0x62c29487eb0336 0x3d401987e705fa)))) (q (q (q (w 0x1fc43d985f904b6 0x16dc3b6808d0dee 0x2342d587f2811b 0x3d60b3884c811b) (w 0x2e9c47884df08a9 0x44605d848d01ba 0xa1a095c6990a89 0x1234434418b8abe)) (q (w 0x79624683728337 0xbaa10ec701062d 0x104c342842d01ba 0x2262051c8b10146) (w 0x2aa430c8abf0d6a 0x15641dc86ad0d62 0x81c2f442218bae 0xa8c1e58af0844f))) (q (q (w 0x11d42ee85c9097e 0x91e2048b828483 0x1dd44ce86231151 0x2fb2130c30b0ed2) (w 0xb942e3826115ea 0x20cc433856f05be 0x50c0b78a8884c3 0x127c1ff84d104be)) (q (w 0x180c156877b12aa 0x97c49442838dda 0xa8e376860309a2 0x133c4f184030935) (w 0x180c0b6843b09aa 0xd3c04e8908856f 0x8141c984e70b52 0xd241a0836109fa))))) (q (q (q (q (w 0x25142248387070a 0xf8420184090aea 0x251204ec7690eea 0x180c26882a302de) (w 0x1dec4aa82b70dda 0x2742518205855a 0x15bc15b86ed0506 0x2c144aa85c710ce)) (q (w 0x1dec57b877909f2 0x2761308767055a 0x1a6414d81fb0441 0x20cc456846d11ae) (w 0x9863b782218b8e 0x1da43ba8af7013a 0x188c4b6409d89b6 0x267457242a38e1a))) (q (q (w 0x2743c142d990fa 0x2fc19188f8813b 0x2c543b642eb8582 0x1e9c07c409d813a) (w 0x2c2dc876c85f3 0x2743b985ad0ef6 0x136c3b4877504c2 0x16cc3be42618afe)) (q (w 0x98604e877304c2 0x16b43bd85b912a9 0x1dcc2d682611396 0xfd4513409d813a) (w 0xc564e3842484c3 0xc8e0a384970f19 0x982194c0bf0281 0x15943b4877b0266)))) (q (q (q (w 0x1d8c47541338ee6 0x1da43ba866b0e9a 0xdc411f8c0e86e3 0xab43b385650a2e) (w 0x122424787730266 0x16140fa86608267 0x12541f6869b0b12 0x10ec5c843718612)) (q (w 0x1da43ba837086e7 0xdc62b28517084e 0xfe4366837304bd 0x274228848507c2) (w 0x1d9c5bf832486e7 0x7d416c82af061a 0xdcc2c48585046a 0xe2c22985e905b6))) (q (q (w 0x145c3b4877506e2 0x274099876f0aca 0x13ba099c5b90ee6 0xf9419f85850a92) (w 0x27429c8133158a 0x1dcc2b285170afe 0x15f2099c5af0b72 0x7d63b985651216)) (q (w 0x20e3bf8be90105 0x1dcc2b2851707ea 0x20e2b28082861b 0xf2c1f683730611) (w 0x109c3b487750106 0xc343b787730a2e 0x2742dc81f50266 0x21b4174857c8267))))))) (q (q (q (q (q (q (w 0x7d62dc87730ae2 0xe1c1e783410611 0x15d44a28449070a 0x8141f084030812) (w 0x1dd437682a30506 0x109c04e84850ed2 0x1de42d7877b0a32 0x12bc2dc87730266)) (q (w 0x81415b8730840b 0xcda102c1330ef2 0x84084861b18c6 0x15841c38411025e) (w 0x2aa41a083eb1606 0x235c1b081fb0ab6 0x123c23688ad0a56 0x4262e385190912))) (q (q (w 0x2aa426083d30b21 0x424102876e825f 0x4cc2d7877b03ea 0x27426d87690eea) (w 0x4ce3c185b90ee6 0x7d64aa84f91609 0x25ec0fa85b30ee5 0x1db404e800b0ede)) (q (w 0x16ac3bd409d8266 0x1cc43be4133813a 0x2743bd82ad0266 0x4ce3c0897e813b) (w 0x27422e89a10e19 0x1dcc582820e83eb 0x1dd42bf85230982 0x23da102c54909b6)))) (q (q (q (w 0x16e43b94283841e 0x8143bc89cb0506 0x103c19f834106de 0xaec4e184250b46) (w 0x5c42e385dd059e 0x1dd430b81f50ece 0x27422e84db0ed2 0x1dec386800b0eda)) (q (w 0x65403b41718266 0x5b40388121160e 0x24f41578623050e 0x97c21d80a70e1a) (w 0x1dec005876d02e2 0x22a43c140718266 0x1db404e845d00e2 0x1c6099877b0016))) (q (q (w 0x21b203bc053027d 0x66433c41718ae2 0x66606c829d052a 0x7d6465804310a1) (w 0x1d9413183df09a5 0x8e402a42058582 0x1acc1f185590972 0x193432a86190cc6)) (q (w 0x804644850d030e 0x17242e580e90d3a 0xb0426d88ad0b3e 0xf7a100c765018e) (w 0xb0445682010b42 0x1c41cc809c8403 0xc6c52a8a7480e3 0x10941d58c12813b))))) (q (q (q (q (w 0x97e31082868473 0x5ca063c0c706a1 0x24f43e9417382fe 0x2e41f3428388f6) (w 0x1c41418770853b 0x1c6099877b0e1a 0xa1a099c0330fe5 0x290419142a3831a)) (q (w 0xab617181470eb2 0xb8c48042b78e32 0x4e0ae80128577 0x89a186cb6500e1) (w 0x1d54038422785d2 0x202415788ac8647 0x2c37689fb0df2 0x1c1c2e385bb0002))) (q (q (w 0xdbe297807086a3 0x1c21b8c80900e1 0x10419b41ad835a 0xcde1c3837f0042) (w 0x149c11d80390995 0xdf6171821286e7 0xdfe06a80d90c1d 0x259c62e803f09c1)) (q (w 0x7bc326865706fe 0xba404c8aae807f 0x149c3c7837283df 0x1e7c005879c8733) (w 0xea6131803e874f 0x8a621d816d0451 0x1a0a1d5c07500e1 0x43423980671462)))) (q (q (q (w 0x28942cb43b78226 0xf3e29480708777 0x8740608a6f1561 0x95452586770726) (w 0x22d210ec5c702ae 0x5a438c86d707f6 0x1fd40468143111a 0x16dc3ce42558f66)) (q (w 0xf9e3d985e10322 0xd4176895d0b0d 0xf9a1f6c0510fd2 0xc2c1f687f504aa) (w 0xf9e06683c884ab 0x1c21f6c1d100e1 0xb5c38d43fb8546 0xa1c0ca84058fee))) (q (q (w 0x273438d4195819a 0x200c0ca8407855e 0xf9c21e88010b6a 0x8a4038419584aa) (w 0x65612a80cd032a 0x1b0c038884f0d4d 0x1ae428685190a3e 0xabc4e6801c8453)) (q (w 0x1c435c86030436 0x86e21d816d0f2e 0xbf441280970d85 0x1ae408084a10456) (w 0xbf621d816d0f2e 0x1e5c17e821b0d55 0x1c210dc16d0876 0x54438b42fd9752)))))) (q (q (q (q (q (w 0xf9e12a81950436 0x8ac3ff822505f9 0x1c6c23d88a91006 0x32c3a383e7055e) (w 0x9540ca821b0e2e 0xbf60c48070844b 0x2002112c15f0449 0x65410d82250b5e)) (q (w 0x1bc038419584aa 0x3dc112c11f0437 0x104e298807087cf 0xf9e21e815f07cd) (w 0x1fe403880850fed 0x1c2042c5190a3e 0x114e3fb842d831e 0x186c53688370cd1))) (q (q (w 0x1d2c06180b18162 0x22a4401822b0ffe 0x8b438d820d08f6 0x8363fd8715055e) (w 0x153c2a684670ad1 0x282438d80590b12 0x8ec36c87f707f2 0x21dc12c87ff0532)) (q (w 0xc9411a807104b6 0x16e43fc8519041a 0x200401d80150e2a 0xd1c0b9405987ce) (w 0x5ce11d87f70502 0x540b9884303d9 0x16e43fc417380e2 0xf9c400808502e6)))) (q (q (q (w 0x29c4e2845282e7 0x7b60bf821b0232 0x88c0f681a700e1 0x21402c80f702e6) (w 0x6540af83e71002 0x22a4401408584aa 0xb5438d813508f6 0x57c02c8085055e)) (q (w 0x560ca801504aa 0x540b6843b0449 0x5612a819501ee 0x264a02cc0cb0509) (w 0x952042c1690286 0x24b44cd41358b6a 0xb3c4e841699152 0x103c1a0850514da))) (q (q (w 0x29fc38e880f100a 0x1c543e9841f084a 0xabc14380a708da 0x14a4297819702d2) (w 0x4d412d888f038e 0x5ce00a807108da 0x11b40b482af1425 0x5ec0c4818f02d3)) (q (w 0x1c409a825b02e6 0xb4c5094173802a 0x73c0c789bd0072 0x1434075878f03a2) (w 0xe6038825b02e6 0x96c143818902d1 0x3ae06587550032 0x1d5407582d502d1))))) (q (q (q (q (w 0x2f1c36540eb84b6 0x640754169803a 0x5409a81690196 0xe403a807300de) (w 0xb4c040401980e2 0x16fc302800f10ee 0x2141974039895e 0x22a41198bc880eb)) (q (w 0x16fc2578605001e 0x11b401c8075055e 0x642df84af0c0a 0x6600a8071026a) (w 0x16bc415895d1019 0x1ae201cc2550032 0x234c3cb89e900de 0x209c21e815f01e6))) (q (q (w 0xe600c82550072 0x57c04089eb0459 0x18143c883991096 0xe43ca818f0b5e) (w 0x5400c800f095e 0xe600a846d04aa 0x284c0c48793050d 0xd1c561846f0eba)) (q (w 0x1e440e8406f88de 0x1d63ca818f0a5e 0x1c9c03a806f1019 0x95401c825b0b5e) (w 0x5603880150032 0x1c200cc1c700e1 0x16d400a40398352 0x3341fd401584aa)))) (q (q (q (w 0x158424c84ba80df 0x85412d8a1280eb 0x5ec00a84270312 0x21da040c071050e) (w 0xbc450986b9024e 0x5ec0c482a309b2 0x202042c071050e 0x214143817b09d2)) (q (w 0x5ec04280f502be 0xdcc40b4081850e 0x209c082860b0a2e 0x180c300800f0016) (w 0x1c404082d5002a 0xb543ae84ac810b 0x3ae00a800b05a6 0x2da421f80050509))) (q (q (w 0x3ac040400582da 0x160388085000a 0x1434042c10500e1 0x1c400781fc81d7) (w 0x57c04082d305aa 0x4d66428080824f 0xc845aa835f0741 0x5a626c8081024e)) (q (w 0x4120b9c18d03a1 0x17fc3bb88290a2e 0x5418585ad0bea 0x109c220816882f7) (w 0x45a0b4c005002a 0x261c0828073031a 0x5ec42481690bf2 0xc7c0028015084e))))))))) (q (q (q (q (q (q (q (q (w 0x4d40388081024e 0x45e28b8084820b 0x16b42ff87f90ffe 0x140828127002a) (w 0x1c445b8172826b 0x36286831f001a 0x1c426c8bdb1091 0x4d44008001001a)) (q (w 0x109c0028127020a 0xa7a002c081002a 0x52006c56506ba 0x1fbc03840818016) (w 0x49e2878070820b 0x3ae00a80eb16d1 0x25c07580f5104d 0x27ca075c0810202))) (q (q (w 0x540028081081a 0x4dc169849c8103 0x64c1788421027e 0x1f5408f85370092) (w 0x40404b84f901de 0x3ac03f857f02da 0x2da400280cd0196 0x126040843f0c02)) (q (w 0x52040c5150001 0xbd417840eb822e 0x2f4c3ff815f03d2 0x40404b8005014e) (w 0x25e00a80eb0092 0x25c2ff8bd30ffd 0x12400280a701d6 0x2d840004097802a)))) (q (q (q (w 0x1208bc82b01d7 0x200209ac01517aa 0x12404b8135108a 0x3bc1124049802a) (w 0x2c213844102be 0x32c0668229002a 0x1405384dd000a 0x21600a8085002a)) (q (w 0x12404285ad0c59 0x1600a8005014e 0x16c43884015936e 0x1ca4460871c8093) (w 0x5402440858e3e 0x103441088e0802b 0x5600280150b56 0x16b451489b70109))) (q (q (w 0x541bc80050b56 0x2da429887ef0c02 0x1c400a8005060a 0x542d78034802b) (w 0x73403840158b7e 0x25e43287f6810b 0x238a077c29b1549 0x25242a3813587a6)) (q (w 0x84439d41378b42 0xc7401e83170f16 0x2dc15f8113021a 0x4fe2a88a5a807b) (w 0x205a0b4c5ad0fd5 0x1be20b6c5170a42 0x1b8a0b9c99f1106 0x52c0bdc6d70016))))) (q (q (q (q (w 0xe9403685b10aae 0x16c038406d86ea 0x155c0a5817b00fa 0xe941b4806d1122) (w 0x16e07883750b76 0x16c4252800b0e7d 0xe5c1ce88a50746 0x7c14480cd0196)) (q (w 0xc340bd406d8202 0x10fc21d85570296 0x3c402d806d025a 0x176c401405b8616) (w 0x16e02d85b700db 0x29c2de8bd30e31 0x2d0c038412d829e 0x4b40ab814f0512))) (q (q (w 0xd4437b405b80b6 0x52e0d58070825b 0x1c20c4c5b11301 0x16f41ee418d8c4a) (w 0x63e0a3805b02e6 0x16dc0c785bd0259 0x16e02d818900b6 0x1632096c38b0929)) (q (w 0x43a0c4c555049a 0x1a442ad844f14f6 0x114458084110682 0x148453f841f084a) (w 0xfd444284be831f 0x7d42ad419388e2 0x5f41a941418282 0xd5435c836f0676)))) (q (q (q (w 0x6560e5807082fb 0x56a0d3c36f0d71 0x14cc03841a98c92 0x2eb4157825e8357) (w 0x166c5f841c788da 0x7362a1826e8397 0x2f920e8c53d0981 0x14fc45841e98ae2)) (q (w 0x7f629e8aa883db 0x1962106c56d0cf5 0x171c064421188da 0x85626b86e88193) (w 0x1c2111c25100e1 0x96c038422584b2 0x8ae29380708453 0x1c211dc25d00e1))) (q (q (w 0x1cc03841bf837e 0x6960d2807080e7 0x1c20e1c1c300e1 0x72403841b98372) (w 0x1c60e780708393 0xc5a0e7c0b90525 0x13d2128c31b107e 0x24f400e4255885a)) (q (w 0x69c0be8255003b 0x9662b884fe834f 0x95212dc7df0d4d 0x1f4c353425586de) (w 0x97635c817d04aa 0x97e38b839f0801 0xe5c19e825d08da 0x1400f839d0746)))))) (q (q (q (q (q (w 0x9d447d401f8202 0xd1c23681e1175a 0x69c353851f04bb 0xe8c1ce825f003e) (w 0x7e007833d072e 0x16bc36088210d7d 0x17142f886ab0b62 0x1f8408287170356)) (q (w 0x4a212fc6b9003e 0x10f435f835d12b6 0x1ae4082871704be 0x7c3f085ad0d86) (w 0xabc114832a803f 0x16c444486c08253 0x16b4361801f0dea 0x17f40d585c484bf))) (q (q (w 0x97e12f87e084df 0x1f8412f85af0d7d 0x1bd4150811284bf 0x29bc54d4275803e) (w 0x171c4498a9703d6 0x16f436085b50d56 0x1a403f86a10d52 0x1bd413a82550d4e)) (q (w 0x1ae40be801d003e 0x24c1e2807a8527 0x180c0b784d1065e 0x8ec204805d0526) (w 0x1bd413a80690d96 0x1ee25186b9003e 0x7c07a80cf03cd 0x156a067c01d0d72)))) (q (q (q (w 0x364081842908ee 0x9a410c813683cf 0x79c1ec8291052a 0x21cc43683ad07a6) (w 0x1b0425585c705c6 0xcc406786a900b6 0x7c37a807f0d42 0x12bc213825f003a)) (q (w 0x2b42ae407b80f6 0x96a03fc4bf0796 0x740be86b904aa 0x1ee12f807b0e2e) (w 0x8542928615141d 0x8f42d986aa819f 0x69c35385110d86 0x1bd4000800b0e2e))) (q (q (w 0x1ec35f825f003e 0x2e741e880a2803f 0x1e6c5e688f10d32 0x171c2468b73188a) (w 0xd743088bfc80f7 0xf3c0ca40a3808e 0x92401e4137835a 0x51c01ec0b7057e)) (q (w 0x207c2d6881082fb 0x1bf400a87b8832b 0xc0c341a78b5a 0x187430c80e50c9a) (w 0x9ec1c482b1057a 0xca4148819f04f2 0xa5a072c263051e 0x1fd207dc14b01f6))))) (q (q (q (q (w 0x86c00f419f81f2 0x104022810e83cf 0x85615f8c34808b 0x34203bc077086d) (w 0x20e211ec887153e 0x96e2098249885a 0x543da85ab00d9 0x97e2ed87b480db)) (q (w 0x146403680011001 0x1fe213ac06d1002 0xa4e13a828f8b76 0x2eca14cc1ad1431) (w 0x2e7417382b91422 0x25214dc2630b8e 0x32214fc2e30ea6 0xe4c134866b0b2a))) (q (q (w 0x21c41d684910602 0x1f2400287b505c6 0x264413a84db0ff6 0x1e7c206868d0b8e) (w 0xa6c36f42a18526 0x2641138c33167e 0x136c206868d0542 0x9d42e387fb0f92)) (q (w 0xe5214dc2930f3e 0x171c2aa854b17ee 0x3e2150c66b0d7a 0x1fdc3fd82a10e1e) (w 0x171c11380990536 0xa4c3cf82750f92 0x1d5c0c18a848543 0x168c21880df0a3e)))) (q (q (q (w 0xa8434684930272 0xa6c3fb87fb0cca 0x171c11382630132 0x2004149879f0f92) (w 0x7d45d9406d80da 0xb9c15c84931422 0x1f24131806d173a 0xa4c3cf85c70ff6)) (q (w 0x1d4c2aa81ec80db 0x151c0eb82b50f7a 0x32447140df8b8e 0x171c1d685470ea6) (w 0x124c06f859505c6 0x143da88710922 0x1e7c14d87f700da 0x1f242e382750526))) (q (q (w 0x16cc13a87f880db 0x21e2036c06d1006 0x18f2014c02b0052 0xb940b8402b8572) (w 0x219c10781de81bf 0x135c4e885e910b2 0xd2442041718b8e 0x1ca40d086e48307)) (q (w 0x1bc0a886a883af 0xdbc21684f282a3 0x5c008801e83bf 0x2e62008c3ff0036) (w 0x13c038401782de 0x15e401c875f0a16 0xcb4197822d0412 0x23a00dc229079e))))))) (q (q (q (q (q (q (w 0x217c11a8091077a 0x56201cc5630462 0x1e643d4804f88e2 0x1cc00e408f8f3e) (w 0x64c378401d8436 0x1fa2039c79f0f52 0x423689dd0402 0x7345d8871502b3)) (q (w 0x1f9a0b7cbb1182e 0x5be0b7819380da 0x1e72047c5b7011d 0x1f140ac42098002) (w 0x8c64d6839282b3 0xd1c063813d0395 0x98c56d80e509ae 0x7cc0c240c78652))) (q (q (w 0x2774236820481cb 0x95c213813d8202 0x46c38941859762 0x61604781850397) (w 0x23c0c285d50f69 0x10b429a416f82de 0x6d2038c01900e2 0x88c2f780710026)) (q (w 0x1c7c57583ab0072 0x50c0a780f30902 0xfd451184bf090a 0x268a009c46d0b7e) (w 0x57408c8725014e 0x4c37080f30756 0x16fc236860d0e46 0x8c19340138512)))) (q (q (q (w 0x2c045238a2b0cee 0x2fc41a38b250a9a 0x1fc402887e909ae 0x95c38a80130fd6) (w 0x23c0b78bb10002 0x4c2da8c168027 0x16d43f340139762 0x12fa009c01300da)) (q (w 0xe623683f502e6 0xf2c22c83471039 0x257c5898561165e 0x1c0c0aa83330eb2) (w 0x95c38a846d0072 0xe65d8808f0026 0x1eec37980250e25 0x4c04787150072))) (q (q (w 0xa2c29d89d88073 0x1be43fd87150e36 0x1be43ff87591166 0xe43da81730f6a) (w 0xfb2009c08f0026 0xdbc216823b0756 0x1e8201cc7a10da2 0x1c6238820113ba)) (q (w 0xb04236807f0975 0xdc438e408f8e2a 0x1fc15782c70b1e 0x1c54047846d0976) (w 0xe63ef803882df 0x6160c386510d5d 0x2edc38a85b700e1 0x16dc01c40718002))))) (q (q (q (q (w 0x4c0b7815700e2 0x1c628680e88073 0xe40b7c5b713e1 0xc6c464871e8073) (w 0x1c5440e866b05c2 0xf2c03f82c70fbe 0x12fc25d8a6b14ce 0x23c2368561165e)) (q (w 0xe438a80130afe 0x734000813c80ff 0xcfc31440398072 0xdbc21684f5050e) (w 0x1b6c1d58c96811f 0xcfc0ef413d811e 0x109438e81b58a92 0x11b409e80a7120a))) (q (q (w 0x1f4c3f4413d8fbe 0xe4236813d00a2 0x1fc0a18157029e 0x109201cc0130002) (w 0x23c0538905036a 0x14344de846d01d2 0xc4a01cc0130072 0x16d40ac407f8ba2)) (q (w 0x1e8209ec001039a 0x1d143498c55036a 0x2cdc0008bb70932 0x12fc25d83cb0ac2) (w 0x55e2f085b708da 0x55c0aa805b0de1 0x31540da86fa82af 0x424c87450d26)))) (q (q (q (w 0x1d20acc46d14ce 0x15fc0ac833305de 0x158453387150002 0x12fc25d83cb165e) (w 0x17840ab817308da 0x4f601c8013027a 0x71a038c0711379 0x2dec23684bf06f6)) (q (w 0x4f44de8071085a 0x113408a40398072 0x4560f881c480e3 0xe40e585b70f31) (w 0x10b401b808e827b 0x4f43ef87b706de 0x1c6a01cc0390026 0xcfc12a408f927a))) (q (q (w 0x1c6c163847b125e 0xe43da808f080a 0x16f438840138026 0x16d40444039927a) (w 0x42c05840898026 0x30c2d0859d15b6 0x40c39682948163 0x42e49e86e68187)) (q (w 0xf7209ec1850c75 0x2c02887e905ae 0x155c333828c82af 0x2242da81570dee) (w 0x4e00985bf0016 0x1092044c18f1445 0x1944fb41578052 0x8c010887880cb)))))) (q (q (q (q (q (w 0x222010c0291456 0x22605f87ed05da 0x259435141598dee 0x16dc10481590322) (w 0x43f387f10fd6 0x2cf400985e11762 0x2bc0b741598b6a 0x2be000806d15f6)) (q (w 0x2d8c05f8bd31391 0x15fc0468001015e 0x16d4009830b02b2 0x5660058032815f) (w 0x2be2da8013015e 0x16dc10480250e31 0x1f9c3f687c50dee 0x142da8bb10002))) (q (q (w 0x26f20b7c013015e 0x234000850d0492 0x16d4185816f0afe 0x16d40ac8013015e) (w 0x87c08640138026 0x8fc3e5408d8e2a 0x29240bc878505ba 0x55415488b304c6)) (q (w 0x5be163828c815f 0x27c16380b10e95 0x1524278409f88f6 0x11b4496867c8163) (w 0x1fe404087e682e7 0xac165802c8103 0x4a016c78510f2 0x64c37c41798b66)))) (q (q (q (w 0x1efc2908c16830b 0x6d611582ea8323 0x71e3f385670ffd 0x10620bbc2c102ed) (w 0xa401f41cb868e 0x2fc48284250a96 0x1fc437b826308da 0x1484381403f8e2a)) (q (w 0xdc1e0818a83bf 0x8ac21684f109ea 0x7c60b787248317 0x11bc578827f1641) (w 0xc6a100cb2d0e2a 0x19dc05981c50116 0x55438a83e90726 0x1f94104408b87e6))) (q (q (w 0x11b418a89048167 0x1a4c4e38c54838b 0x8262dd8798840b 0x87e3cc80050de1) (w 0x11b45d68be30bbd 0x17740fd85d88447 0x1edc00286fa83f7 0x2b6c03f8b3884ab)) (q (w 0x29d203fc15504c6 0xf439242759192 0x902145c7db04ff 0xac403f4241858e) (w 0x1fe0aa82a90f0a 0xa4e3cf82370e21 0x15e029805706d9 0x90214dc15316bd))))) (q (q (q (q (w 0xa4c3784241829e 0x8d402e80188527 0xa8e51889668543 0x1c42158c581092d) (w 0x1d6415842bd8482 0x235c5dc81fc85a7 0x1f0c1cd872885ab 0xb7649e872485af)) (q (w 0x5e41a242e1924a 0x171c12e82d485db 0x12c416ac489091e 0x158438a857f132a) (w 0x842177c2e105da 0x12f425d83f707c6 0x5e438a82ef1612 0x1e12108c2e10afe))) (q (q (w 0xca406382070846 0x236417180430bda 0x2a3413183db0bee 0x14fc2a38bb68087) (w 0x2f442c440c78a86 0x21c1a08a2a85c3 0x2a9c2c48307174a 0xd9a043c2e705d2)) (q (w 0x7bc08483410d16 0xba41dc82d504ba 0xb6c2f282e08213 0x1094014861284bb) (w 0x7d45f783290c66 0xb5642d82630e2a 0x216c21288fb0305 0x24842f64183967a)))) (q (q (q (w 0x12cc16a42e18bce 0xb5c39082e30086 0x109c1858155029e 0x10e01c821102f2) (w 0xabc16d82250649 0x53460182d50dca 0x109c394893105ae 0x1b3a16bc14302f2)) (q (w 0x504212840f0592 0xee406288db1806 0x31638a87130f76 0x1c5421380870211) (w 0x1794244848f096a 0xb5c23682d514ce 0x109c10880390086 0x1c941148456810f))) (q (q (w 0x2c2406b84b907ea 0x1c540a18179010e 0x10c16b846d018a 0x10e21382110072) (w 0x11b417b81f70305 0x10c05f883d127e 0x2d8201cc03904c6 0x3fa021c1790b72)) (q (w 0x229c3884087835a 0x10e01c80430b7a 0x2bea062c93d16b5 0x57c50640d7927a) (w 0xb5437387130452 0x240c23688a71152 0x10c062842705da 0x138c40340c58072)))))))) (q (q (q (q (q (q (w 0x1c545a680251272 0xea4236815681ff 0x2fc49f80ff09b6 0x1c5406b84f9018a) (w 0xe601c804304c6 0x39a021c64b0725 0x28c43fe40c594f6 0x2d3c02b843681af)) (q (w 0x3fe1a4813c80af 0x9ba084cc51003d 0x11b43da413d8872 0xe1403483068283) (w 0x55e1a481c080d3 0x720e0c35b0929 0x3b6090811d01da 0x47615c82cb0cc9))) (q (q (w 0x1764207834103f9 0x1c9a090c41f084a 0x3c11641f7927a 0x8b600789de8423) (w 0x8ca0ffc00f03fd 0x3c07a4233801e 0x3e007801a81eb 0x18ba00bc603002d)) (q (w 0x65c150401b857e 0x9be1718328832f 0x7da150c8a70e49 0x147440242bf8b5e) (w 0x28d409f42c98a2e 0xfb209fc489157e 0x672165c1c90836 0xb56248883310c6)))) (q (q (q (w 0xb5e2e3819d108d 0x3fa176c4830e4d 0x28bc264827d03f2 0x46207fc2c112fa) (w 0x145c0de41b98372 0x1f0c00a8706837b 0xb4616888c085df 0x2b3201ac0350ded)) (q (w 0xbc61ae8565172a 0xbd63df80150e05 0x122139c27310c1 0x1b9c2d6871f1112) (w 0x7dc15f8719002a 0x2dc42d58728802b 0x1c4c2d6871f0e4a 0x24f400a81f70092))) (q (q (w 0x1264ac8802802b 0x88a180c5b10de1 0x2eac35989dd07be 0xb0420682630daa) (w 0x3fe2e380fe8447 0x80c11681dd0595 0x6ac2d68289045b 0x40422182290bfe)) (q (w 0x7dc00a87b3024e 0x16c415f879d057e 0x15fc07f430583ee 0xc14186c0bf01ff) (w 0x16ac3fa4305802a 0xc160fb82bf060a 0x12340cd83c7173d 0x6ac2d6822c8337))))) (q (q (q (q (w 0xafc08081270886 0x16c400a822903ee 0x22243dc412783ee 0xc143cc81f70b5a) (w 0x49e0fb85b1024e 0x17f42ff8141083d 0x7dc20680bf024e 0x1c42093c305002a)) (q (w 0x5dc093422d816e 0x2fc07f801482ef 0x2d7c36840ff824e 0x25c20d9c0bf0366) (w 0xb0405f81b308ba 0x20c43d68177002a 0x2a8c07f8305024e 0x16c409383051062))) (q (q (w 0xec00f40ff83ee 0x206411187648077 0x15fc0fb85ad05de 0x20842368715002a) (w 0x16ac15f80ff006a 0x256c177412783ee 0x3fc01a81f70b56 0x7dc0d3835d057e)) (q (w 0x5de15f80ff006a 0x17742e385ab1031 0xb040fb846d0b5a 0x16c43d6417782ee) (w 0xd40bb835d12b6 0x7dc09382bf01fe 0x27d2093c1f70b56 0x540938185020a)))) (q (q (q (w 0xafc07f803503ee 0x3fe0a483b6802b 0x3fa088c1110345 0x2adc15140ff8e2a) (w 0xfa093c7150cca 0xfe00a80390222 0xe401f80490fe9 0x16e43f3403f802a)) (q (w 0x5401f87f9005e 0x401c86f6807f 0x5401f81df0df2 0x48c518863e807f) (w 0xb9c153848910a2 0x9c38a85cf173a 0x9e405580b7117a 0x2243f8404984c6))) (q (q (w 0x1c543c480390322 0x23246074089802a 0x48e00a8519040e 0x290430d8a950e51) (w 0x20f4072868103ea 0x20a41fa80210246 0x146412b87150112 0x116c4144021802a)) (q (w 0x1d6430d8389015e 0x2b6c0aa80bb0156 0x98c12b802100fe 0x8600a85190e2a) (w 0x2ac56f81f911e9 0x98c45e8279004e 0x63a03fc715002a 0x1c5457b824b0bae)))))) (q (q (q (q (q (w 0x85c2b2890b00fe 0x1c2c00a82630a32 0x98c10b87150cca 0x159448585190e9e) (w 0x7cc4cc4089802a 0x85c485807f0112 0x1ffc40187fb0aca 0xfc28c82630042)) (q (w 0x4fc57b4021802a 0x2a9c48586690cd6 0x1c1c1fa85650246 0x8438186ff0df2) (w 0x5438a803f0a32 0xe1402280e68043 0x2524227848d021e 0xfd4491827904ce))) (q (q (w 0x244201fc635002a 0x5d451581530486 0x19dc01f80ab089e 0x6743368899180a) (w 0x1994334866b0c32 0x20ec01fc0151246 0x131c1f8839280ff 0x2ac13b80270c3e)) (q (w 0x171c3bf402784f2 0x1aea03fc3f500fe 0x1fc2c5827d016e 0xd941b3407f87ea) (w 0x6743448899188a 0x15ac2e382b9023a 0x1fc07289230ada 0x672057c01507ea)))) (q (q (q (w 0x3bc2e3886d0efe 0xfd403f80e5015e 0x281203fc0210542 0x1fa057cbb10b76) (w 0x5401080af04ae 0x1a2c1d8836680ff 0x23740e984cd091e 0x248c1fa88ed118e)) (q (w 0x95c1458155002a 0x206c13f40af82aa 0x55405785210fb6 0x1ca203fc01500fe) (w 0x1fe03f80af846e 0x3961b080630709 0x27045f08489004d 0x20c01f85cf04ca))) (q (q (w 0xfd40728565154e 0xb5a013c0150a32 0x20c553802701de 0x5428c83f50aca) (w 0x146452782570542 0xed42664027802a 0x159447688dd04c2 0xf43928155002a)) (q (w 0x95c527802702aa 0x1fc05780150a32 0x16ec3cf40278042 0x9c3fc80270042) (w 0xfe2de87e6807b 0x1ffc00a8521001a 0x9c3cf8803007a 0x16ec37840278042))))) (q (q (q (q (w 0x9c37e8021004e 0x1bdc2de86f0807b 0x1be4383803d1666 0x8601080270e06) (w 0x1842013c54b0e39 0x82001c00301ce 0x1052010c01502f2 0x8243dc403d8b72)) (q (w 0x89c3c3812680ff 0x171c4c687590552 0xa4032815a815f 0xbdc33481270c92) (w 0x2644ba85210056 0x39e00a85c7044e 0x7bc02380610351 0x40c4b3829117fa))) (q (q (w 0x89c07380bb0156 0x25d413185210b8e 0x1541844047802a 0x8340ce886714de) (w 0xac2a88469094e 0x171c05b83cd086a 0x11e1be804680ab 0x18638f80870e21)) (q (w 0x10440c387b10b51 0x19c51e826713ca 0x72c086811300c6 0x2bc2e3898d017e) (w 0xea41df4087967a 0x2fc0e5811300ce 0x21e59e80871032 0x11c290805500c1)))) (q (q (q (w 0x542e3898d167a 0x21c59e804700fe 0xb62023c021095e 0x32418882df08d6) (w 0x11c160821304a6 0x2cf429085c7131a 0x10a023c087002a 0x55c349815b07ca)) (q (w 0x1eb41d4802900ca 0x203c11582eb0b76 0x206444b893d0396 0x14842578087008e) (w 0x10e00a8021167a 0x72c3d981b50fd1 0x8402187eb0066 0x19c41214043802a))) (q (w 0x219c1fc84950d3e 0x208c52b8a391176 0x7540ec83910a7e 0x10c29e8543071e) (w 0x542908021095e 0x87 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024599),(1,84023517546420924298870789),(2,12953264180),(4,136347965653057),(5,15100485719),(6,6752080350259759079511),(7,9445818460256033046580),(8,1085491219885859020),(9,17114644601),(10,983093),(11,8892344059559316684945),(12,96768164659336),(13,4685909879623900373021),(14,84122438541365),(15,9798992004),(16,131956428963893),(18,3911146629077854822425),(19,125351909761052),(20,37936842579973),(21,3959857172),(22,32040223816329534690721796),(23,16107118679),(25,1013427576855535702),(26,117655797940248),(27,127558718095509),(28,118205620953141),(29,9798975495),(30,14429241398),(31,123157584019542),(33,628946081114469218645698846745),(34,39034340671495),(36,38386973711363192876605465),(37,104465886683271),(38,1035951623715627110),(39,819717261098491958),(40,1031441972680376372),(41,15436669071),(42,11601929382714764379196625129541380356352285843481),(43,4665511348961063147531653564596374),(44,90170222338100),(45,100609676443681),(47,69825968332808),(52,18777576767993061740117846516966998041),(54,123155570753623),(55,103364361756724),(56,53882311630898),(57,1080987068086288438),(58,2555846082668284705971203018866720),(59,69521425955105634350530710),(60,17614360195764928077464281604348329988),(61,2576143350272859861498585235775513),(64,8486511197878790004832),(65,4685981958661636489263),(66,127554490237064),(68,314470926044064347726734000153),(69,2150175605558518035345051746508817),(70,14646962521644095184916),(71,15033172021),(74,314470623812604946517932359740),(75,1026943868463743063),(76,69822679785517),(77,1270064574820999191),(78,8194407948684185913638484961394717),(79,279806489250102404181783928861),(81,1764745442952505436582666146332690),(82,999887088206897294),(86,6376087612),(88,127558718095469),(89,1026938374999449654),(96,1842030526073380910),(97,17614360195766137113973367875773341717),(98,688326097714452092432729432082),(99,69826169716801),(100,69823350931503),(101,84122639949876),(102,84122639835188),(103,164713947643017701094407874076626286428164),(104,4685981958661636407358),(107,119988322814685248619692036),(111,69825901109295),(112,508960088569397265),(113,100064081395765),(114,468430991464275975),(116,1044961014141427765),(117,1144040757646008407),(118,7969961801733610045493),(122,132506252222516),(124,8523710524),(125,9150440845103512715384),(126,136349643374613),(127,38387305919387505092927508),(130,136905372737689),(132,7969714099904673005700),(133,10200981528),(136,38387158345452509347618841),(138,8194355954599401345564717844193329),(139,1144050660230021207),(141,3691421725),(144,302091223198345185485289521172),(148,9445818439365110792253),(149,2576168106353267295535843028475958),(150,12913153249393488019533),(151,1416249784719956775523338713564755543114235948),(152,418870503634346005),(153,1117016417008885846),(154,33854018585813373099032620),(155,8892371075659052908680),(156,8523472967),(157,32039153918684608174850087),(158,136905372737751),(160,123158187974720),(165,12282290311),(168,7084396485156046110772),(172,123709421002873),(178,633900261816965561004399460497),(180,136903559790678),(181,8302007694811181654068),(182,136354877808745),(183,4362313753),(184,21103644626026188297274718012517597228),(185,6510051348),(188,2089081),(189,1117016417008484368),(190,3911007016939516305433),(192,2150185501824687082370019671310342),(193,3394439624534547136518),(194,123159664394264),(195,1315106069726666756),(196,549505681905721421),(197,131956899356724),(198,12752183431),(199,2454451368531065294199148469493780),(201,123159664861280),(202,8053940326),(203,90163242131465),(204,17613569171887772042394912835011551239),(205,38387195238940656766492694),(206,32038895686787773938122796),(207,1144031960344739900),(208,29139004497937),(209,3763527634444456501268),(210,12282355879),(211,136896043286552),(213,16712081641),(214,15503646887),(215,529876724673536553009621418050),(216,314470321470447075263718572076),(219,572019281593335895),(220,6161955702528705478804),(221,745532),(222,4685981958110806728729),(223,11879620745),(224,105784809677957034024812615),(225,15637717129),(226,125905088028692),(227,1080987070233518176),(228,127555161342116),(230,12885778485),(231,477437092348272665),(232,33853944789819433645621292),(235,1143993478645456921),(237,1806001728584532012),(239,1080947481573662744),(240,57181383393316),(241,314468808837270880602240155676),(242,314468810091766577252920623133),(243,84122438541444),(244,4685941425715099918383),(245,67076987822125),(246,277332120254960645426268094510),(247,14905541226988338339893),(248,131948912058393),(253,8188035117),(254,277331515718263861816842534956),(255,12819341489),(256,279806488991789439804267298845),(257,1153045212618424485),(258,15369273435),(261,53332622827552),(262,38387564236884622717763642),(263,468430992672546863),(264,106115557081140),(265,4685932398172464201781),(266,4362510365),(267,4685941425712012869679),(269,10268778631),(270,38387305919400151960002577),(271,819690320177823768),(272,38387527320873529829474370),(274,12953460881),(275,572024226576769071),(276,16174817457),(277,15638257893),(278,819684822552354837),(279,1026938370905677910),(280,2292174755704676234238833057022001),(281,140750441553972),(283,53329870954521),(284,32039928785531688605392916),(285,16174686353),(286,534855082268683806469490794558),(288,53330743664669),(291,9445818456959444811921),(292,15571132468),(293,38387564232380474408632386),(294,8187912261),(295,274854728797776962301364633666),(296,262463238002880242657853120534),(298,1026875694917255192),(299,131948576833633),(300,4686022491058282971183),(301,16711983156),(302,3914970567321262461349009656774719),(303,123158188253280),(310,38387859393795352796086301),(311,4685860340027999297557),(312,123157584216160),(313,65289078498039798539485248),(314,8194355954599474983920025418997789),(320,12617809972),(321,8120999965),(322,11007066164),(323,103365100077108),(326,4026769433),(327,123157584068704),(329,1008906382290108469),(332,127006546518169),(333,53327991832593),(334,257522056057358833903202443289),(335,38387305941911552959938615),(338,572019281996062817),(341,136351723798648),(342,38387305779781415947444249),(344,122406174453914507237597190),(347,529876724120012611615747137561),(349,4685981958110806810679),(350,819708462925094966),(356,126459138941033),(357,8560325178182897877156),(360,5192774758400802559740346586890294),(361,14942159967518860746777),(362,314468809870405647268491739180),(366,16107044917),(368,38387453479834795056046100),(374,1116958684795879449),(375,1144051203006005272),(376,4685981958661636546615),(377,77380144857964065150337196),(378,1121528256127303704),(379,30238247649287),(380,2576145826152052893956459526045742),(381,69825297276990),(382,11611185204),(383,69825498636320),(384,136899398647832),(385,88859885128368867582066694),(387,2292184664061653044444680373518352),(388,262472306053458114634320543810),(390,1085437333547163673),(396,4169256928723024977937),(401,15369142324),(404,387343656505745429),(409,1842008535169499161),(411,257515709196742786362407821330),(417,144297005587169337887797071298041693143044),(421,468429890140667909),(423,1842008533156143110),(428,1117016417008877632),(433,571990141984759834),(437,69825968316486),(439,16175145189),(440,15369470004),(446,4685932398172464144437),(447,14351864157159685283844),(454,319785263914213397),(457,15053020595190753755202),(463,123709488152729),(466,123709488218265),(467,963870383936372790),(469,10268844169),(470,67074571878445),(473,172881555277442533867251300913365521727508),(477,633898146602546530435076145214),(481,7584129076),(484,972895729965277332),(486,69826236555293),(487,16175145191),(490,77379554463065167384600736),(491,1144038014772559993),(493,571992890495352854),(494,123709420412956),(502,127555161325704),(510,2271892347914856037619194541916176),(515,123157986926688),(517,819708464804053017),(521,16712016101),(532,262472306053440095837630251028),(533,8523489359),(534,15369281588),(537,314470623997072390003337052204),(546,468430990793498671),(551,1787965337627672585),(552,6376087572),(559,34156065577778245334630406),(561,572010485097168925),(565,572019282062991408),(568,100062068449334),(569,53331481591837),(577,53332622417945),(579,69822545502228),(581,2576128494085472661744289210417181),(594,7895895596213285339188),(595,314468810054886610900305330238),(609,963875881897173078),(610,12214255669),(629,16710942774),(635,475407362944979820914059788352),(637,4685945929314257789010),(640,12885426229),(662,572017630178107414),(672,819708464804143158),(675,572024230267854903),(683,136354543091740),(685,477432143270805510),(691,8121098327),(697,53331682893849),(705,468429893093851188),(712,69826370871355),(713,8188108877),(745,38386789261939053112442908),(753,53327991848977),(761,77379554359433991134437477),(776,29138736037893),(778,1787965337157812228),(781,1823994134176776196),(782,3318039),(787,3350793),(789,10201309208),(791,4685909879624235933725),(792,3186967),(795,12281757724),(801,3350811),(804,3318049),(805,3350817),(807,3219749),(808,3252517),(813,3252519),(814,7895855035226518110240),(815,3350823),(816,1769972931565568044),(818,1783483730447679532),(819,117660629778493),(820,1819512527466643500),(826,67077793423437),(827,14942340130748496445506),(833,980486898419940576772554489885),(835,314470623664994976676175855620),(839,571992890495180825),(840,14610298737421724516418),(842,3318111),(843,9150620954450769625110),(844,67076719624269),(866,1080947483116970008),(885,21442624430087),(900,1823994134646661126),(906,67),(913,53332488495121),(917,572019281996062790),(922,136347495735383),(923,827469),(924,53332153065504),(926,7248552027),(930,827483),(932,663629),(934,15053020599040051101762),(935,495453140528062471),(936,50583373586457),(939,454892702778163205),(941,1144039658134143063),(944,29139474292761),(949,8855464099249048592480),(959,4686022496006152257583),(962,32989040254996),(971,7969961801733610037300),(973,69825498636335),(999,69825095983126),(1003,139653278580805),(1004,125904350126132),(1006,1144039658134380649),(1007,66527232270388),(1010,1026920778719633462),(1033,8523702364),(1038,1010192925890979660409793429548),(1040,69825498636343),(1046,10847153946333620658230),(1049,8523595838),(1050,6308945942),(1051,62128581353501),(1052,127558718095412),(1054,32989040255001),(1058,8121016407),(1059,572024230469492798),(1065,7584145509),(1067,1013428673683046536),(1070,6308945990),(1073,8523595823),(1075,8523726942),(1078,8523726910),(1079,1035933475532513344),(1081,69825297129527),(1086,262470492037476332793191841836),(1087,10200981525),(1091,572019281996005438),(1092,56630687752217),(1097,571992890495336480),(1099,925773),(1100,69825498669118),(1101,2576128490155799620174094575067180),(1107,69825498357789),(1108,8523579452),(1109,571992890495352870),(1110,8188076092),(1117,67077457584181),(1120,77378373619194486019907685),(1121,1144039658134380631),(1126,62129185620038),(1130,486445941139406916),(1131,8523710556),(1135,57179302330373),(1138,105007051874342),(1139,9445602264932790042685),(1140,1080989267109191734),(1141,62128917282848),(1143,62126769283089),(1151,1044961018638188636),(1153,69825498456117),(1155,59380137893913),(1157,69826370822199),(1158,125356539945014),(1162,477901680581208801499799199793),(1163,30240126828569),(1166,572024229395554366),(1176,139646433239133),(1177,53330877587476),(1179,55531511455769),(1181,62128917061661),(1182,434205),(1184,131951596797973),(1185,105559626096665),(1187,34156176145638401780121606),(1189,72544035543912610829885504),(1191,869298094457880736),(1196,53332152852505),(1197,69825498636358),(1199,6510329888),(1201,572019281996062807),(1203,30240126844950),(1207,72543444770686604279021585),(1209,29140413816857),(1210,30240126771225),(1211,1143983578276077593),(1216,1116976278525190177),(1217,117653515968562),(1222,67077793030189),(1230,32039965665502441817620524),(1231,83569393803297),(1234,571992890495205405),(1237,35737349365785),(1239,6778232857),(1241,9371981942711529709673),(1246,126459139006569),(1247,5838708761),(1248,572024230469492830),(1249,5503164436),(1250,57181382934548),(1254,8523317277),(1257,88520954478620),(1259,572019281996062758),(1266,29139474259987),(1268,972865490711134341),(1272,1035927977974374454),(1273,136349442048082),(1276,35737819324436),(1278,1026904286045216792),(1281,2150170654704944627616125928456236),(1282,1080963974248079414),(1284,544997684566949905),(1285,1035951066040688662),(1290,6912925718),(1293,100059920703542),(1294,126450682830909),(1301,508963939007627272),(1304,14647012062339038109700),(1306,123314603042287727034376258),(1312,34088551653395),(1313,136353871233078),(1314,17614218290707897049534109230584750124),(1315,6510305348),(1317,69825498669088),(1319,1080933736537448515),(1322,69822679752751),(1327,125352446664771),(1328,876604),(1329,69826572492860),(1330,53881573171255),(1331,876636),(1332,88520953921552),(1333,6174548027),(1336,139646433157173),(1339,106113677393944),(1343,6644531220),(1353,572024229395554336),(1355,69823350923296),(1363,508967238012370989),(1371,32040297616812779986280454),(1375,122408425186410819356295234),(1376,119688342092277903713206338),(1382,69826572509246),(1383,468427692862636064),(1384,5503164441),(1385,57181383442509),(1391,144296838723706290810476723457673614475268),(1396,55531511422981),(1398,508960090515578909),(1403,69826572509278),(1404,508967238012543024),(1407,118757524643975),(1408,62129319985231),(1409,8187953229),(1413,6752080354657738432599),(1418,6912983127),(1420,69825162911773),(1424,18777495598732707710884520402922766365),(1425,25994340362177373765050388),(1427,6778667028),(1430,62128917159968),(1432,12818833518),(1433,572019281996030039),(1434,8523358237),(1437,508960090381361181),(1440,67074706038837),(1445,35737819324445),(1452,30240126771220),(1456,1144040757646008425),(1462,4686022496006085025847),(1463,144296838723706290810587421937615168020501),(1464,572019281995767863),(1468,35738288889881),(1478,436884902144081949),(1479,106113677393948),(1486,69825297080375),(1490,2576128490155799620174094440783916),(1496,131956831363177),(1498,104465886920857),(1499,7181353014),(1507,6509797393),(1509,876637),(1510,69826371133527),(1511,131956697145449),(1513,6510272532),(1515,79171347521552),(1526,67076383842349),(1527,84023517582450822507331602),(1528,7248601189),(1532,544991085618315332),(1533,1080990362929848399),(1534,30830043577577798159613956),(1538,572019281593229374),(1539,2576128491667288936085707815362606),(1540,136901412503606),(1542,32038674285319895036256262),(1552,4686022496006420889679),(1555,88514981232656),(1567,391847256133115929),(1573,139648178307093),(1590,58337681351875366213795860),(1594,1013398437112578076),(1601,88255422209552704338296836),(1606,7248535643),(1609,1315079681447600149),(1617,572019281996062768),(1631,549501284328996941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x151c06885cd0381 0x1412023c56505c6 0x211a030c5030276 0x16942ce8279061e) (w 0x1484170804700c2 0x542c886690d2a 0x1112023c0bf0aca 0x2240ce808306ee)) (q (w 0xac0898b230582 0x171c4c68acd0a42 0x61a030c0bf002a 0x193c31880038006) (w 0x56c13d86470c8a 0x11141fc85a506c2 0x67402a8083041e 0x171c4c68acd0112))) (q (q (w 0x1842b2824b0a96 0x15600a802b0a42 0x171c4c680df008d 0x2fc02a404780c2) (w 0x542908a4f008e 0x25dc2de87ac808f 0x8425780470fea 0xf3439040218086)) (q (w 0x86010853d1046 0x84021c1790029 0x842b380148043 0x1c440d086d08043) (w 0x1c7c0d086dc808f 0x8601082dc80ab 0x674419813510d9 0x56c1f7838080c3)))) (q (q (q (w 0x1fe3248065849a 0x2062010c0210215 0x5f4394408782f2 0x2be0bc87ac8113) (w 0x1a1a068c17d0e3d 0xbdc0c140e78c22 0x26405f891708da 0x3be14989750e36)) (q (w 0xfc45385bd0e31 0x2adc472403f81de 0xac17b82af0656 0x20f43018229171e) (w 0x12bc010871310fe 0x171c113809912ea 0x1eca077c03f06fa 0x47600a80338066))) (q (q (w 0x13144ba872101dd 0x16ec3dc40ef8e2a 0xfc2de811c8247 0x1141c1403f81de) (w 0x1394227851f0302 0x9f433281d104ce 0xed4064848704f2 0xb0445485c71176)) (q (w 0xc3401f4045802a 0x18c032403f8042 0x28c2498a450c92 0x39c0f7861b0dd6) (w 0x2ec05587cf12ce 0x37461f82270ff6 0x4444ba81a30132 0x842bf82930b8e))))) (q (q (q (q (w 0x2912032c715007e 0x2642e381ef00fe 0x2984301812880ff 0x1bac0a1807f039a) (w 0x2ff4051849300c6 0x1f3c4b380e705b6 0x30fc11380bb0156 0x171c4ba81a301ba)) (q (w 0x182031c4af0afe 0x91a030c4870056 0xb3402388a908ba 0x18443184850e22) (w 0x1e943cc8603045a 0x15fc38a806500c6 0xa3a023c03f0042 0x2f343fd40638f36))) (q (q (w 0x2dc31b40658a7e 0xa242bf806300c2 0x11c010803f00ca 0x6b410181c880c7) (w 0x8a400b8055079e 0xd2c1a140558c06 0x7f41fe805d0a3e 0x5fc23e823b026e)) (q (w 0x22a407c86d304ce 0xb340d089730ec2 0xac16a87af0afe 0x542438289039a) (w 0x18443184930e26 0x1ee40e684af0512 0x1c4a030c57f00aa 0x18c02a8061016e)))) (q (q (q (w 0xc34010803f008e 0x5e43e1403f8042 0x16dc2de87f4808f 0x1844bb80ae80c3) (w 0x18601f801502f2 0x8dc031c1790e51 0x5e4401407f802a 0x208c3f180888147)) (q (w 0x1544bb87ac8113 0x10c3e189591006 0x10e030803f0042 0x10a02ac7d101a1) (w 0x1542d9803f0112 0xfe021830b039a 0x2dba021c2b90091 0x105c0b8404984c6))) (q (q (w 0xb426b8ad30b52 0x2d04024861100f2 0x146410b80990b8e 0x235a016c01504c6) (w 0xe1c1f584b703a2 0x28c408380290eae 0x1994024808d005a 0x2641318519042e)) (q (w 0x5402185c71682 0x10c29e89068087 0x219c27e80708087 0x19dc0e88c8d11ae) (w 0xe0c1c3835b07de 0x41c0ad80290eae 0xb4324808d1462 0x85c01586690cca)))))) (q (q (q (q (q (w 0x25d404c82630a32 0xa600a85c71682 0xb602187fb017e 0xfac2aa80e50005) (w 0x20cc0d88abf11ae 0x67430e865110da 0x2edc28c86690cca 0xe00a84870056)) (q (w 0x187422780c5021d 0x169412c86690cca 0x5428c89e504f6 0xb6c6364043976e) (w 0x15c412c886d0b4a 0x146461380430006 0x15fc01682290b8e 0xac14d82370042))) (q (q (w 0xe00a803f090e 0xce428382591819 0x121c0018335000e 0x171c00a85190056) (w 0x15fc01f802d176e 0x1e7a001c0bf0042 0xb400187e70b7a 0xe010803f0afe)) (q (w 0xabc29f8b310655 0x25d45c787850052 0x12bc114857f017e 0x100c00840298c06) (w 0x112464685490776 0x20cc34a856f092a 0x171c0ce866910da 0x239a008cbb7095e)))) (q (q (q (w 0x16944b98279171e 0x15c443682db041e 0xac30184af0022 0x8a400a8519090e) (w 0x8400180bf0052 0x25da001c501007e 0x75a008c01502f2 0x2bc03f8803002e)) (q (w 0x5e402382290022 0xe0108003002a 0x1c008c65b0605 0x11433281d1066a) (w 0x14644fc802b090e 0x22a407c83b501be 0x31c43f80150582 0x842bf803f0006))) (q (q (w 0x5e0bc8822800f 0x1c00b817d00c5 0x1f8a001c0150006 0x54003800302f2) (w 0xc42280148007 0x82c33b4003807e 0x1e2398463157e 0x5e43834021829e)) (q (w 0xe001810a8053 0x203a015c26f13f1 0x5e4414402d82f2 0x1f9c09987b2807f) (w 0x11620880a08087 0x2fe2024c1790fe9 0x2ed202ac1390856 0x84c3ce82db035a))))) (q (q (q (q (w 0x1fac001871506fa 0x18600a811d0092 0x46c01e40718b72 0x23c03080710e3e) (w 0xc005806c807b 0x1e72030c015007a 0x29c43fa406d8532 0x2172038c01502f2)) (q (w 0x12345e68b9d0866 0x171c113809900c2 0x13e4131898300f3 0x5203fc57f00e2) (w 0x1fc1318983005e 0x5427c80610072 0x143407487dc805f 0x5e43e187f50002))) (q (q (w 0x240c3cc407f802a 0x13e4030802f0b76 0x1fe27c806100fe 0x11c40db84db0441) (w 0x1c542dd80650166 0x123400a84af005e 0x1c627c806100e2 0x12345e9838d1069)) (q (w 0x1c4036408992b6 0xe4017800300fe 0xbe00a84f900c2 0x1a030c2410e31) (w 0x2c0c94007829a 0x15fc27d807880db 0x10340008bb113e2 0x1b40178015091a)))) (q (q (q (w 0x4c00185bf022e 0x3aa038c015005e 0x4e00a802f0026 0x4c03882890111) (w 0x4e00a800300da 0x1b623b8465094d 0x4e009893d0e31 0x18a01cc0150072)) (q (w 0x1c605780471696 0x3cc25182db00ad 0x10ec22e89d3094e 0x22a40dd83b5042a) (w 0xac16088bb0f3e 0x109c01780030e2a 0x10a2015c5c70026 0x21b441983290ade))) (q (q (w 0xd5c03b82db06d6 0x31d41cf80f30946 0x1e643da893d0876 0xf400187150056) (w 0x4c0e684270072 0xae00a8071005e 0x6c38f85190029 0xf200dc02b005e)) (q (w 0x109c00a801b0a32 0x544f8802b0026 0xbc437802b005e 0xac5b0802b002a) (w 0x6e00a8179005e 0x215c02980a50039 0xe7c1e480f30946 0x57c009802f0e36))))))) (q (q (q (q (q (q (w 0x29c076401d8006 0x57c009801d16b2 0x10ec047401d8006 0xe40098003003a) (w 0x38c3d640038036 0x16f400a81790006 0x9d418d40038026 0x8f2009c0210c5e)) (q (w 0x1594171852d01a6 0x19a40038306802b 0x1594041890b154e 0x252c3da400787ea) (w 0xc02886f68037 0xae00181e4803b 0x1b9a017c00301e9 0xe600186ff03ca))) (q (q (w 0x1ea01ec2ad0e35 0x14606e87150336 0x291405682af0501 0x19bc0a2824308d6) (w 0x154c33486610562 0xba417387150496 0xc29085c7197e 0xc5c163872680a7)) (q (w 0xebc0fe40579302 0x15cc23188d703f6 0x1c62e38a9308ea 0x146257806500a1) (w 0x197c0f685191059 0x1e6c032874d08c2 0x2f3434c84bb0e72 0x1962e384af091a)))) (q (q (q (w 0x11d40a488eb00e1 0x2140ff804a80e3 0x235a025c14b0392 0xdbc12440778162) (w 0x80437340798006 0x4a03dc6ff133e 0xb8c40a8725029e 0x1fe49d87268027)) (q (w 0x21c414809f0e51 0x299c03b8083815e 0x21623687151762 0x2144138b3b0e4d) (w 0xc0c5842d08da 0x28745b68012810b 0x1c542e388a91436 0x95c236808304ae))) (q (q (w 0x2dc440b40138e2a 0x4c3d5882b104e 0x1e40c580850a1a 0x1fc41340138006) (w 0x4e03c801302f2 0x1c1a041c7150579 0x11e0018047000a 0x334065803b0ab5)) (q (w 0x1eca01dc003014e 0x21600186f7000a 0x1dfc00385d31599 0x5040c585c70f72) (w 0x14841fa87bb095e 0x87c38a80030f7e 0x5e40238003000a 0x1b9a043c01300f2))))) (q (q (q (q (w 0x77c0c586fd000e 0x5e4023821f0e2a 0x4c03c87030dfe 0x1f02003c003010e) (w 0x4c0038705000a 0x19cc12240078006 0x22c1a78709146a 0x12ec25f848f0472)) (q (w 0x29540f980d908da 0x224c5258251062e 0x4e0aa82e3018e 0x10b41b7846d00ed) (w 0x29c0e240878006 0x226001842d050e 0x22e41180250e51 0x5e40038715010e))) (q (q (w 0x10b41b788fe810f 0x1eb400185c708e2 0x222043c08702f2 0x22c2e388ad055e) (w 0x22638a800702f2 0x21c003810100e5 0xa1a039c089095e 0x1e44134037806e)) (q (w 0x2cb4590408780e6 0x1c2b987268113 0x96c039808707ea 0xc01b40078006) (w 0xde001842d0826 0xa1a039c0030509 0xc06540878006 0x23600182108117)))) (q (q (q (w 0x1f62047c0030f2d 0xc3ef40998006 0x29600188388143 0x320a055c00303c5) (w 0xc25240ad8006 0x2de00185828163 0xf0a05dc0030465 0xc0b540bf8006)) (q (w 0x3260018198818b 0x12065c0030859 0xc19b40058006 0x16e001805a819b) (w 0xa72068c00305f9 0xc02c40d98006 0x38e001837080b3 0x1ba072c0030645))) (q (q (w 0xc007406f8006 0x39e0018150801f 0x62a074c0031925 0xc12a40eb8006) (w 0xe001821e81db 0x30407c81bb025d 0xec03940ef903a 0x2fec1d680ef08ee)) (q (w 0xb8c419886d0ae2 0x16bc413803f0b8e 0x206c27c871509b6 0xee06580050f7e) (w 0x32c052c4130149 0x2c01d801c81eb 0x1c3ff80f5104e 0x4d201dc0790e06)))))) (q (q (q (q (q (w 0x20cc43682b5058a 0x3ac40a4095812a 0x23fa01dc03b00f2 0x32c1b7871b08f6) (w 0x5e440187ff0b8e 0x101c01b4107800e 0x1c2d588030217 0x41e00381071002)) (q (w 0x43e2e6844b0bd5 0x21b429f806d00ed 0x1b617180070e2a 0x19a40e886950259) (w 0x237a03bc3ad0bb2 0x19941ad861b089e 0xd62088c99d0cd2 0x1da08bc7b90b5a))) (q (q (w 0x140a03bc47714d6 0x156c53f813917f6 0x1c944a0847b05ee 0x40407588151762) (w 0xec2d788271036 0x16ac413411b80f2 0x1e408d803f1052 0x16b44448814807f)) (q (w 0xfc3f8800b104e 0xee01d810700f2 0x1d2409084110199 0x3bc23b8b03049a) (w 0x21b441983ad0ade 0x3bc419403f8b8e 0x1ea2066c5c7075a 0x1fe201dc03b00f2)))) (q (q (q (w 0x1ed41718acd01d6 0xec2bf86f9000a 0x8ac3fc40ef800e 0x32c213806d002a) (w 0x111c01d80070a42 0x5607781010b7e 0x27043a780530e35 0x3ac3fc8565159a)) (q (w 0x1fec2bf8521002a 0x32c01d85c701de 0x42c4004015800e 0x2b7a00ac007002a) (w 0x20dc2d384110692 0x14e23d8ad1084a 0xec2bf8015038d 0x3d44004015800e))) (q (q (w 0x7a00ac007002a 0xd5c21b80f70132 0x17a4242859d0a06 0xe92036c565110e) (w 0x181c1cf816107aa 0x542f080050876 0x3be01d857f0b7e 0xc9412e82250d89)) (q (w 0x29dc31588a9055e 0x219c3798acd05b6 0x3bc37e856516e2 0xec2bf80071762) (w 0xb8c0b6806c81df 0x16bc02c87c1102e 0x1c1406580050876 0x542d7803b01de))))) (q (q (q (q (w 0x1b601d857f01d6 0x49406a826b0089 0x11440c780530222 0x1904334874f0e12) (w 0x2454235404583b6 0x92c2a9804480a7 0xba42b288671216 0x2f2c5334045959a)) (q (w 0x15fc5d88715008a 0x1c7a022c06d0076 0x20440368715055a 0x204425340d5808a) (w 0xb3c504815a81df 0xbe40f9864b0666 0x15ac1068ba50726 0x1a207bc2e905ce))) (q (q (w 0x219c18481390856 0x3bc17382e901ee 0x204406a8897040a 0x1c38a8bb1008a) (w 0x32c213803b0afe 0x26c1ed404580da 0x9a415a83630c86 0x270a034c87d0726)) (q (w 0x10a204dc47b08be 0x10942d183411602 0x1c9c07e847b1386 0x109c003871515ee) (w 0x205c080803b103e 0x3ac02285af00da 0x1fca022c03b0afe 0x2c00a406d82d2)))) (q (q (q (w 0x205a06ac045003a 0x1407587c10576 0x15fc00e80d50e0a 0xf7206ac0450076) (w 0x1c543f68033055a 0x2c06a8045002a 0x3ac34b4015802a 0x543f980dd081a)) (q (w 0x11401d857f01aa 0x200200ac0cb014a 0x1243f940338146 0x5e40058802808b) (w 0x206404f80628093 0x15fc38a804701d6 0x540bc80170076 0x18c17b809a808f))) (q (q (w 0x40407588191896 0x5e42908017008e 0x11e00a803b0afe 0x11c41585b50fe5) (w 0x27cc08c4047802a 0x5ec1d5842f01a6 0xd742ab816111de 0x140758359102e)) (q (w 0x1034213803b0afe 0x1c02380491002 0x26fc2ab409b802a 0x1c142138801013f) (w 0x1c00a80490136 0x7a00ac0f5008e 0xa438240478116 0x22e0bc83d68093)))))))) (q (q (q (q (q (q (q (w 0x17c23581970a11 0x8142b283090272 0x3ac3d18af7112e 0x16bc3d580af140a) (w 0xec2bf87150196 0x109c00380150f4a 0x1eb44e687108077 0x1eac01b85ab055e)) (q (w 0x54003803b074e 0x561b7804a800f 0x32c04c8059003d 0xde2de8006803f) (w 0xbfc025801f0091 0x2c00081850a1a 0x1c07180cb0b7e 0x5400f401d803a))) (q (q (w 0x38c0658705104e 0x7c1804015800e 0x7400a84130096 0x38c0658289006e) (w 0x7c200ac00700b6 0x44c02e83ed06de 0xabc065831d046a 0x16c07280a701c6)) (q (w 0x200200ac015000e 0x1c9201dc7f317a6 0x6940e44059966a 0x12202ec229011a) (w 0x61437e87051616 0x12600385bb010a 0x5e402fc2ff0f85 0x7c02487c11286)))) (q (q (q (w 0x1ed401b87b30096 0x32c071836f00ba 0x17a024c015000e 0x12437989430b56) (w 0x7c02e87b30f6a 0x38c065836f0096 0x5601b8015000e 0x543ff8bd30fe1)) (q (w 0x5601b80e5014e 0x1fc400585b1104d 0x1c01b801500f2 0x16ec0b98080802b) (w 0x39405380e3055e 0xec00a8037000e 0xee01b80e5014e 0x219c22e848502c9))) (q (q (w 0x25bc2b288a90dae 0x13404586070202 0x16ec0bc801d0016 0x542bf80e3055e) (w 0xdc003805b0616 0x7fc00c40158076 0x7c10d814b01f6 0x1c07180cb0132)) (q (w 0x27c3824019802a 0xec00a87f30032 0x5600385b1006e 0x1c9a00cc5b7000d) (w 0xd640ac882b139a 0x38c15780190076 0x1c2d88037002a 0x8404e8b8c800f))))) (q (q (q (q (w 0xb8c373899f002b 0xb8c0a780148033 0x2d406b8682802b 0x3fc05480ff08e6) (w 0x6fc0e182f2803b 0x29a4043811901a2 0xabc2b1821d014e 0x21b4304891d0766)) (q (w 0x9045f685d91152 0x31c2f085c708da 0x1c07982e30e2a 0x7c00a8724803f) (w 0x1c5400c80c70e2a 0x151a00cc083018e 0x2c9c2cf82fb049e 0xb8c23c810f0262))) (q (q (w 0x2fbc318864c803f 0x169c20881f901d2 0x107421288d503c2 0x1cdc2534021868e) (w 0x8400f871a806f 0x1fec3fb851f003f 0xda01dc00705c6 0xec3cf40378e8a)) (q (w 0x29a200cc7150032 0x271201dc1430112 0x189c053806b0046 0x28ac3a681190082) (w 0xd1c01088cd0756 0xfd400a871d0d8e 0x15fc079803b179e 0x22640708c05018e)))) (q (q (q (w 0x6438a800705c6 0x64171889900f6 0x7a00ac019009e 0x15fc3b587f7018e) (w 0x543cf800705c6 0x1c4200ac0190e2a 0x1c5400987a1039e 0x1e7a009c007018e)) (q (w 0x31c38a8013007a 0xc40234013802a 0x244049811900fa 0x1b8c11d815d0756) (w 0x11bc25f872307c2 0x5638280f30e4e 0x209c00a814f0e4d 0x56009880100fe))) (q (q (w 0x295443e834d1265 0x18bc15982c30636 0x1c9c07e8483091e 0x5408081551132) (w 0x207c406880105c6 0x1c38a80130f56 0x1ed405087b68027 0x4e00987c1000e)) (q (w 0x2ac56080c90c29 0x171c454873703f6 0x290200acae9004a 0x22a40fd80150156) (w 0x4a00ac0250b8e 0xa0c38d40138b7a 0x7e00380198fee 0x1ecc3f387c500c1)))))) (q (q (q (q (q (w 0x34416540138026 0x760a4801c8043 0x4c18580a101d9 0x2ac4194023800e) (w 0x11b4456801503f6 0x1c7200ac7150b8e 0x1c38a8807004a 0x204c01280148063)) (q (w 0x1c54185846d0062 0x1e8200ac0130046 0x5400385bd0142 0x1c6200ac0070032) (w 0x1f9c3f687c5003a 0x4c1858015010a 0xabc0b1894e8033 0x8a45e388a90dae))) (q (q (w 0x1f1413684750fe2 0x1c6400387ed0fd2 0x4c3f380190f3a 0x11d449b4015802a) (w 0x203400287050e4e 0x4c00a80071002 0x144c1a380b68027 0x662d78012802b)) (q (w 0x197200ec25f0986 0x1c6423a81490176 0xc2c04287f10bfe 0x6400987e7003a) (w 0x1b43f487e7054a 0x1c00985bf0032 0x19200cc8210027 0x109c059401d80b6)))) (q (q (q (w 0x7638a801d000e 0x743cc8b0b0245 0x1eac02d82fe803b 0x64009801d0f82) (w 0x8e58c86e6803b 0x9624685b10a81 0x4c01285b10f31 0xe200cc019003a)) (q (w 0x7638a80050616 0x9600c801300a2 0x1438289fd0001 0x16ec4024031800e) (w 0x2cc58580a1000e 0x1441768007084e 0x64009848d0062 0xbcc0ee80208063))) (q (q (w 0x2f342b182290356 0x1c2ff85ad0512 0x842d880028043 0x102a001c30b05ea) (w 0x1ea2010c48d0b62 0x8400140398b62 0x4c00c8031004a 0x298c39e812a8007)) (q (w 0x123452f851b1842 0x66003854b0b8e 0x1eac010c05b12bd 0x843d040258f82) (w 0x1c410848d0f6e 0x8400c80248043 0xc009848d1042 0xc59980128043))))) (q (q (q (q (w 0x94576871e804b 0xc2d68013091a 0xc2bf80130036 0x69a00dc0210b5a) (w 0x1c438e40219666 0x2ec5eb4025800e 0x152c06e88d70bc6 0x15fc2f08605004a)) (q (w 0x4c001801b003a 0xac38e40258e2a 0x1c18587cd100e 0xac00c82ec8057) (w 0x4c246801d004a 0x1c7a00cc01b0006 0x1234241848d15ee 0x6418580210b5a))) (q (q (w 0xe00d80030026 0x1c00180970025 0x20042d68a0a8033 0x109c0c280dd0032) (w 0x9c2009c0130006 0xc009879f0032 0x15c4245803e8007 0x12bc27c89bd10da)) (q (w 0x203417188070f9a 0x3b400187e90b5e 0x16e44024013800e 0x4e00387e90026) (w 0x37c1e980770199 0x12bc17188730a8e 0xc2e388070f9a 0xbc3db4019800e)))) (q (q (q (w 0x1c001880b0032 0x169c58184288033 0xc6c45582950206 0xc2578a550432) (w 0x151c43983d305c6 0x2de438e401b8b8e 0x4e003801305c6 0x1edc3018167001d)) (q (w 0xc00c88050026 0x1e82007c0071016 0x1c3f4800f0b7a 0x4e0058002801f) (w 0x41437d4019801e 0x201200ec0070006 0x203400e85ad1112 0x1c405800f0032))) (q (q (w 0x3c2d887a0801f 0x3e0038019101a 0x23c08f89e903cd 0x6621d816101e6) (w 0x12bc01b401d8006 0x1fb400780218006 0x1fb4010402585c6 0x2c40dc80728043)) (q (w 0x8416d818d052e 0x3c001816101e2 0x12bc00e8025074e 0x8a010c7150006) (w 0x1c12010c0210c56 0xd400e8703027a 0x212010c0030042 0xa011c021003a))))))) (q (q (q (q (q (q (w 0x11f43734025805e 0x1c0a015c55511ae 0x8c01086f3004a 0x299406180ce8043) (w 0x103c08784d7017a 0x1cdc03480950852 0xc2578b790036 0x21b429f883307a6)) (q (w 0x29042e383ad0e2a 0x147c1718021001e 0x15444d401b801e 0x1c5448680370e8a) (w 0x7ac5db8003095e 0x16f400387370b8e 0xb4a00dc01b001e 0xa0c38940238e2a))) (q (q (w 0x6e012801b001e 0x1f1401082b70f65 0x10a018c01b0fda 0x12bc01880378616) (w 0xc600d85bf0006 0x1c6433384691151 0x16ec3f5818902e2 0x16c54b87ed0f8a)) (q (w 0x8bc2e387b303d6 0x6c018879d001e 0x12bc00d8037000e 0x1c9200dc5bf0006) (w 0x6e00d800f0506 0x15a018c0fd0225 0xb8c010801b0202 0x8401287c08043)))) (q (q (q (w 0x86001813d0036 0x290a012c1010061 0x6c0018021027a 0x4044c089a48043) (w 0x2732018c7ab0e4e 0x1c64001802f0cce 0x16bc3f840218042 0x6e010801b104e)) (q (w 0x2600480218026 0x84004802f0f81 0x18ac2ee40098006 0x7a42c98833180e) (w 0x171c01786f305c6 0x1bf437f86f10a26 0x4142d6801b001e 0x2400185b10e2a))) (q (q (w 0xde50a84ea8043 0x6c4398b1509d5 0x26fc50a871e8077 0xf600d85ad01ba) (w 0x144c34880db0021 0x13ac3d2803706ba 0x124c2488593007a 0x842d887150076)) (q (w 0x3c00d80090b8e 0x45c4448798801f 0x16c4010802f001e 0xc004801b084e) (w 0x1f0400287048013 0xc0058826801f 0x162005c0090036 0x37401c40118012))))) (q (q (q (q (w 0x205400882f5142a 0x6c004800b0b5a 0x152c333819e8013 0xc2c004801d0fd2) (w 0x2672005c0070bc2 0x15b42b582b5058a 0x235c12580f90023 0x2edc3d588e90fca)) (q (w 0x1c38a80090afe 0xad41628a028037 0xac419856d0ad6 0x146c46b824b01f2) (w 0x1bec37f87050a96 0x2400d82e30016 0x92a005c0070e2a 0x146c0cf88d70022))) (q (q (w 0x17843f480350a96 0xa245db87150012 0x2c2de80070016 0x16fc2d780348017) (w 0x2dc4402400b8016 0x4600380090f42 0x323200dc34701b1 0x3043528495004e)) (q (w 0x15b42b5829f058e 0x2dc4419886d0a7e 0x2400184af05c6 0x1c4200ec0070e2a) (w 0x245db87a104da 0x7600e80070e2a 0x16f400e80310015 0x864298008803b)))) (q (q (q (w 0x742d6868f0e3e 0x2fc43d1400b8016 0x24008854b0016 0x742d8801d0b5a) (w 0xc2c33380f88017 0x2c3f480090a96 0x1eec27b400b800e 0x1c54004800b0f6e)) (q (w 0x14c4a3401d800e 0xa3446b82f7055e 0x59c38e847b0172 0x1437d80030012) (w 0x1e8429080070b8e 0x1c00e87150012 0x1405f8008800b 0x1c2d7880c800b))) (q (q (w 0x16f40048005017e 0x1fb43e281ae800b 0x1c00480050fd2 0x1fa430085f2803b) (w 0x743f9806d0012 0x14001800b0f66 0x2e0098005800e 0x2400580bf1019)) (q (w 0x2bfc0844013800e 0x10fc0b083ab018a 0x287418c86dd0dfa 0xc17180210e3e) (w 0x4ea00ec5ad0012 0x275c17282df047e 0x1e8c3958acd1946 0x16b4008801d0f4a)))))) (q (q (q (q (q (w 0x2012008c0090026 0x142d68009037a 0x147457c401d800e 0xad460382310ada) (w 0x2c01081950012 0x1443984910926 0x2400e867514c6 0x258c3d1400b8b8e)) (q (w 0x14004800b0f42 0x4c2d680110e2a 0x29dc460400b800e 0x298c00440118c02) (w 0x141788008803b 0x1bc10d82728043 0x12bc37980e7087e 0x3b400e82af0006))) (q (q (w 0x3b40d38011000e 0x1c0048003095e 0x2416480208023 0x26bc38f401d800e) (w 0x16b4008801d100a 0x18041684011800e 0x443cc87a10f46 0xc25780130b5a)) (q (w 0xe003800b0012 0xc2d682c90019 0x1c00280090026 0xc05f88048007) (w 0x1c00980090b5a 0x1c016880c8007 0xc01440058006 0x2e00d80628013)))) (q (q (q (w 0xc002828300c5 0x4600a8004801b 0x1fcc00880190065 0x36001800d0e0a) (w 0x26ac011811516f1 0x2bc00b8063028e 0x3400284d70a22 0xdfc32640118006)) (q (w 0x3f4033810d015a 0x144c1a38981004a 0x3408080110f56 0x3600284d70e2a) (w 0x3400285110001 0x3439a80048023 0x28400f40058022 0xb400480450032))) (q (q (w 0x2006c0070006 0x13e400681791366 0x18a000c003000e 0x6001800102de) (w 0xc00082ab0009 0x53c56780748003 0x640198a471262 0x18c00487f51046)) (q (w 0x1c543ee87d70006 0x2a002c0070006 0x203c38a80050fba 0x230a002c0070006) (w 0x5e400280070006 0x42d98816800b 0x600280031056 0x24c400380030eb5))))) (q (q (q (w 0xc00081051006 0x42df85af006a 0x177a002c0030e0e 0x152c394847b058e) (w 0xc002880f1052 0x1600085ab000e 0x20642d788890fe9 0x30242d580030b5a)) (q (w 0x400280098006 0x1ca2000c0010b62 0xc415880f0506 0x1e2da8005800e) (w 0x3c00387510fe5 0x140bc872708f6 0x16ac17740058002 0x600180050002))) (w 0x400285b10011 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),Z2046,Z3309⟩,⟨(R u79 Z344 79),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2379 u78 78) u126 126),Z3610⟩,⟨Z565,(R u79 Z1595 79),Z2613,Z3935⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2862,Z4035⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4157,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3328⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),Z2414,Z3755⟩,⟨(R Z617 u92 92),Z1648,(R u36 Z2664 36),(R Z3955 u78 78)⟩,⟨(R Z957 u20 20),(R u101 Z1896 101),(R u57 Z2925 57),Z4057⟩⟩,⟨⟨(R u1 Z92 1),Z1202,(R (R Z2270 u100 100) u106 106),Z3446⟩,⟨Z476,(R u62 Z1513 62),Z2469,Z3866⟩,⟨(R u79 Z776 79),(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2719 21) 37),Z3997⟩,⟨Z1028,(R u101 Z1937 101),(R u123 Z3083 123),Z4076⟩⟩,⟨⟨(R u36 Z148 36),Z1232,(R u62 Z2332 62),Z3517⟩,⟨Z532,Z1558,Z2551,Z3914⟩,⟨(R u79 Z810 79),(R u36 Z1775 36),(R Z2804 u126 126),Z4016⟩,⟨(R u85 Z1064 85),Z2011,Z3211,Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),Z2057,(R Z3313 u126 126)⟩,⟨Z371,Z1341,Z2385,Z3645⟩,⟨Z576,Z1601,(R (R Z2619 u59 59) u179 179),(R Z3941 u78 78)⟩,⟨Z920,(R u37 Z1873 37),(R (R Z2884 u64 64) u184 184),Z4041⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4164,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1167 85),Z2188,Z3372⟩,⟨Z460,(R u85 Z1475 85),(R u79 Z2424 79),Z3773⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1655 u92 92),Z2680,(R Z3960 u78 78)⟩,⟨Z969,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4061⟩⟩,⟨⟨(R u65 Z115 65),Z1215,Z2276,Z3473⟩,⟨Z480,Z1517,Z2478,Z3898⟩,⟨Z790,(R u42 (R u36 Z1727 36) 42),Z2753,Z4001⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62),Z4085⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),(R u62 Z2339 62),Z3524⟩,⟨(R u79 Z539 79),Z1571,(R (R Z2563 u58 58) u178 178),Z3920⟩,⟨Z820,(R Z1812 u100 100),Z2813,(R Z4020 u20 20)⟩,⟨(R u85 Z1069 85),Z2020,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨Z404,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3665⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1614,Z2649,(R Z3945 u78 78)⟩,⟨Z925,(R u37 Z1885 37),Z2903,Z4045⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u42 Z466 42),Z1501,Z2437,Z3816⟩,⟨Z684,Z1659,Z2688,Z3984⟩,⟨Z984,(R u37 Z1910 37),(R u123 (R u121 Z3029 121) 123),Z4066⟩⟩,⟨⟨(R u65 Z126 65),Z1220,(R u37 Z2287 37),Z3491⟩,⟨(R (R Z510 u78 78) u106 106),Z1521,Z2485,Z3902⟩,⟨Z794,(R u42 Z1732 42),(R u62 Z2767 62),Z4006⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),(R u57 Z3124 57),Z4089⟩⟩,⟨⟨Z178,Z1294,(R u62 Z2343 62),Z3548⟩,⟨(R u79 Z544 79),(R u79 Z1582 79),(R (R Z2589 u113 113) u122 122),Z3924⟩,⟨Z830,(R u36 Z1819 36),Z2824,(R Z4026 u20 20)⟩,⟨(R u21 Z1077 21),Z2025,Z3295,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u42 Z2124 42),Z3323⟩,⟨(R u1 Z414 1),Z1447,(R Z2408 u15 15),Z3694⟩,⟨(R Z612 u92 92),(R (R Z1630 u64 64) u160 160),(R u36 Z2655 36),(R Z3951 u78 78)⟩,⟨Z953,(R u101 Z1891 101),Z2910,Z4050⟩⟩,⟨⟨(R u65 Z71 65),Z1191,Z2255,Z3428⟩,⟨(R u42 Z472 42),(R u62 Z1507 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3988⟩,⟨Z1018,(R u101 Z1933 101),(R u123 (R u121 Z3039 121) 123),Z4072⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u101 Z2304 101),Z3500⟩,⟨Z520,(R (R Z1551 u78 78) u126 126),Z2511,Z3909⟩,⟨(R Z798 u15 15),(R u36 Z1770 36),Z2776,Z4010⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4094⟩⟩,⟨⟨(R Z268 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u42 Z2347 42),Z3598⟩,⟨Z548,(R u79 Z1587 79),Z2594,Z3931⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1828 36),Z2839,(R Z4030 u20 20)⟩,⟨(R u21 Z1083 21),(R u36 Z2030 36),Z3299,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),Z2051,Z3310⟩,⟨(R Z349 u69 69),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3611⟩,⟨Z566,(R u79 Z1596 79),(R (R Z2615 u59 59) u179 179),Z3936⟩,⟨Z903,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2863,Z4036⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3351⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),(R u79 Z2415 79),Z3756⟩,⟨(R (R Z640 u5 5) u15 15),Z1652,Z2674,(R Z3956 u78 78)⟩,⟨(R Z959 u20 20),(R u101 Z1898 101),(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R u1 Z102 1),(R Z1203 u20 20),(R (R Z2271 u100 100) u106 106),Z3449⟩,⟨(R u42 Z477 42),Z1514,Z2472,Z3868⟩,⟨Z777,(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3998⟩,⟨Z1031,(R u101 Z1938 101),(R u123 Z3084 123),Z4078⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1239 57),Z2333,Z3519⟩,⟨(R Z533 u15 15),Z1560,Z2557,Z3915⟩,⟨(R u79 Z811 79),Z1782,Z2806,(R Z4017 u20 20)⟩,⟨(R u85 Z1065 85),(R u36 Z2016 36),Z3227,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R Z2058 u100 100),(R Z3314 u126 126)⟩,⟨Z372,Z1353,Z2387,Z3649⟩,⟨(R (R Z587 u44 44) u140 140),Z1606,(R Z2643 u113 113),(R Z3942 u78 78)⟩,⟨Z922,(R u37 Z1875 37),(R (R Z2885 u64 64) u184 184),Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4166,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨Z462,(R u85 Z1487 85),(R u79 Z2426 79),Z3774⟩,⟨Z674,Z1656,Z2682,(R Z3981 u20 20)⟩,⟨Z970,(R u37 Z1906 37),(R u123 (R u121 Z3026 121) 123),Z4062⟩⟩,⟨⟨(R u65 Z116 65),Z1216,(R u37 Z2278 37),Z3475⟩,⟨Z488,(R u62 Z1518 62),Z2482,Z3899⟩,⟨Z791,(R u36 Z1728 36),(R u62 Z2764 62),Z4002⟩,⟨Z1038,(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62),Z4086⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1251 57),(R u42 Z2340 42),Z3525⟩,⟨Z541,(R Z1574 u15 15),(R (R Z2565 u58 58) u178 178),Z3921⟩,⟨Z821,(R Z1813 u100 100),Z2814,(R Z4021 u20 20)⟩,⟨(R u85 Z1073 85),(R u36 Z2022 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),Z3319⟩,⟨Z405,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z3668⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1620,(R u36 Z2650 36),(R Z3946 u78 78)⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2907,Z4046⟩⟩,⟨⟨(R u65 Z68 65),Z1180,Z2205,Z3424⟩,⟨(R u42 Z469 42),Z1503,Z2439,Z3817⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),Z2691,Z3985⟩,⟨Z985,(R u37 Z1911 37),(R u123 (R u121 Z3036 121) 123),Z4069⟩⟩,⟨⟨(R u65 Z127 65),Z1221,(R u37 Z2290 37),Z3495⟩,⟨Z512,Z1527,Z2486,Z3903⟩,⟨Z795,(R (R Z1760 u100 100) u106 106),(R u62 Z2768 62),Z4007⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u62 Z3166 62),Z4090⟩⟩,⟨⟨Z181,Z1296,Z2344,Z3550⟩,⟨(R u79 Z545 79),Z1583,(R Z2590 u113 113),Z3925⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1821 36),Z2829,(R Z4027 u20 20)⟩,⟨(R u21 Z1078 21),Z2026,Z3296,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R u42 Z2135 42),Z3325⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2409,Z3752⟩,⟨Z613,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2658,(R Z3952 u78 78)⟩,⟨Z954,(R u101 Z1892 101),Z2911,Z4052⟩⟩,⟨⟨Z88,Z1192,Z2256,Z3430⟩,⟨Z473,(R u62 Z1510 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1692 65) 101),Z2700,Z3990⟩,⟨Z1021,(R u101 Z1934 101),(R u123 (R u121 Z3040 121) 123),Z4073⟩⟩,⟨⟨Z139,Z1226,(R u101 Z2311 101),Z3501⟩,⟨Z521,Z1553,Z2541,Z3910⟩,⟨(R Z801 u15 15),(R u36 Z1771 36),Z2791,Z4011⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4095⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 (R u42 Z2348 42) 62),Z3603⟩,⟨(R u79 Z550 79),Z1588,Z2600,Z3932⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1830 36),Z2841,(R Z4031 u20 20)⟩,⟨(R u21 Z1085 21),Z2031,Z3300,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),Z2052,(R Z3311 u126 126)⟩,⟨Z353,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2382,Z3612⟩,⟨Z567,(R u79 Z1598 79),(R (R Z2616 u59 59) u179 179),Z3937⟩,⟨(R Z904 u20 20),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4037⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3352⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),(R u79 Z2417 79),Z3757⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1653 u92 92),Z2675,(R Z3957 u78 78)⟩,⟨Z967,(R u101 Z1901 101),(R u57 Z2927 57),Z4059⟩⟩,⟨⟨(R u1 Z103 1),(R Z1205 u20 20),(R (R Z2273 u100 100) u106 106),Z3469⟩,⟨(R u42 Z478 42),(R u62 Z1515 62),Z2475,Z3895⟩,⟨Z788,(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3999⟩,⟨Z1034,(R u101 Z1940 101),(R (R Z3104 u92 92) u122 122),Z4083⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1242 57),(R u62 (R u42 Z2335 42) 62),Z3521⟩,⟨(R Z534 u15 15),Z1562,Z2560,Z3917⟩,⟨(R u79 Z812 79),Z1785,Z2811,(R Z4018 u20 20)⟩,⟨(R u85 Z1066 85),(R u36 Z2017 36),Z3231,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u57 (R u42 Z2067 42) 57),(R Z3316 u126 126)⟩,⟨Z386,Z1358,Z2388,Z3661⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1608,Z2647,(R (R Z3943 u20 20) u78 78)⟩,⟨Z923,(R u37 Z1879 37),Z2889,Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u42 Z463 42),(R (R Z1496 u89 89) u125 125),Z2429,Z3810⟩,⟨Z677,(R Z1657 u92 92),Z2684,(R Z3982 u20 20)⟩,⟨Z971,(R u37 Z1907 37),(R u123 (R u121 Z3027 121) 123),Z4064⟩⟩,⟨⟨(R u65 Z117 65),Z1217,(R u37 Z2281 37),Z3488⟩,⟨Z499,(R u62 Z1519 62),Z2483,(R Z3900 u20 20)⟩,⟨Z792,(R u42 Z1729 42),Z2765,Z4003⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R u57 Z3117 57),Z4087⟩⟩,⟨⟨Z172,Z1256,(R u62 (R u42 Z2341 42) 62),Z3545⟩,⟨Z542,(R Z1577 u15 15),(R (R Z2567 u58 58) u178 178),(R Z3922 u20 20)⟩,⟨Z822,(R Z1814 u100 100),Z2815,(R Z4024 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2023 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R u57 Z2080 57),Z3321⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3670⟩,⟨Z606,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2652,(R Z3947 u78 78)⟩,⟨Z929,(R u101 Z1889 101),Z2908,Z4047⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u123 Z2206 123),Z3425⟩,⟨Z470,(R u62 Z1504 62),Z2444,Z3820⟩,⟨Z690,(R u37 (R u1 Z1672 1) 37),(R Z2694 u100 100),Z3986⟩,⟨Z988,(R u37 Z1913 37),(R u123 (R u121 Z3037 121) 123),Z4070⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u37 Z2291 37),Z3496⟩,⟨Z515,Z1537,Z2487,Z3905⟩,⟨Z796,(R (R Z1762 u100 100) u106 106),(R u62 Z2770 62),Z4008⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),(R u62 Z3168 62),Z4092⟩⟩,⟨⟨Z184,Z1305,(R u62 Z2345 62),Z3551⟩,⟨Z546,Z1584,(R (R Z2591 u113 113) u122 122),Z3927⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2830,(R Z4028 u20 20)⟩,⟨(R u21 Z1080 21),(R u36 Z2028 36),Z3297,Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4155,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3326⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u79 Z2412 79),Z3753⟩,⟨(R Z614 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2659 36),(R Z3953 u78 78)⟩,⟨Z955,(R u101 Z1894 101),(R u57 Z2923 57),Z4055⟩⟩,⟨⟨(R u1 Z90 1),Z1196,Z2259,Z3443⟩,⟨(R u42 Z474 42),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3991⟩,⟨Z1022,(R u101 Z1935 101),(R u123 (R u121 Z3041 121) 123),Z4074⟩⟩,⟨⟨Z141,Z1227,Z2329,Z3505⟩,⟨Z522,Z1554,Z2547,Z3911⟩,⟨(R u79 Z808 79),(R u36 Z1773 36),Z2792,Z4012⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4096⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2349 62),Z3608⟩,⟨(R u79 Z555 79),(R u79 Z1589 79),Z2606,Z3933⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1831 36),Z2855,(R Z4033 u20 20)⟩,⟨(R u85 Z1103 85),Z2035,Z3307,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1110 85),Z2053,(R Z3312 u126 126)⟩,⟨Z370,(R (R Z1339 u89 89) u122 122),Z2383,Z3613⟩,⟨Z570,(R u79 Z1599 79),(R (R Z2618 u59 59) u179 179),Z3939⟩,⟨(R Z906 u20 20),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2881 u64 64) u184 184),Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),Z2170,Z3359⟩,⟨Z459,(R Z1470 u157 157),(R u79 Z2418 79),Z3769⟩,⟨(R u79 Z656 79),(R Z1654 u92 92),Z2677,(R Z3958 u78 78)⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4060⟩⟩,⟨⟨(R u1 Z104 1),Z1213,(R (R Z2275 u100 100) u106 106),Z3470⟩,⟨(R u42 Z479 42),(R u62 Z1516 62),Z2476,(R Z3896 u78 78)⟩,⟨Z789,(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨(R Z1036 u92 92),Z1958,(R u62 (R u57 Z3106 57) 62),Z4084⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1245 57),(R u42 Z2336 42),Z3522⟩,⟨(R Z538 u15 15),Z1566,(R (R Z2562 u58 58) u178 178),(R Z3918 u78 78)⟩,⟨(R u79 Z813 79),Z1791,Z2812,(R Z4019 u20 20)⟩,⟨(R u85 Z1068 85),Z2019,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u57 (R u42 Z2070 42) 57),Z3317⟩,⟨Z400,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2390,Z3663⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1609,Z2648,(R Z3944 u78 78)⟩,⟨Z924,(R u37 Z1880 37),Z2901,Z4044⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420⟩,⟨Z465,Z1500,Z2435,Z3813⟩,⟨Z683,(R Z1658 u92 92),Z2686,Z3983⟩,⟨Z972,(R u37 Z1908 37),(R u123 (R u121 Z3028 121) 123),Z4065⟩⟩,⟨⟨(R u65 Z118 65),Z1219,(R u37 Z2284 37),Z3489⟩,⟨(R (R Z507 u78 78) u106 106),(R u62 Z1520 62),Z2484,Z3901⟩,⟨Z793,(R u42 Z1730 42),Z2766,Z4004⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),(R u57 Z3118 57),Z4088⟩⟩,⟨⟨Z175,Z1288,(R u42 Z2342 42),Z3546⟩,⟨(R u79 Z543 79),Z1580,(R (R Z2588 u113 113) u122 122),Z3923⟩,⟨Z823,(R Z1815 u100 100),Z2823,(R Z4025 u20 20)⟩,⟨Z1076,(R u36 Z2024 36),(R Z3261 u125 125),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),(R u57 Z2083 57),Z3322⟩,⟨(R u1 Z408 1),(R (R Z1388 u89 89) u92 92),(R Z2406 u15 15),Z3689⟩,⟨Z609,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2653 36),(R Z3948 u78 78)⟩,⟨Z936,(R u101 Z1890 101),Z2909,Z4049⟩⟩,⟨⟨(R u65 Z70 65),Z1190,(R Z2218 u105 105),Z3427⟩,⟨Z471,Z1506,Z2450,Z3821⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1677 1) 37),(R Z2696 u100 100),Z3987⟩,⟨Z1016,(R Z1931 u166 166),(R u123 (R u121 Z3038 121) 123),Z4071⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R Z2299 u173 173),Z3498⟩,⟨Z516,(R (R Z1550 u78 78) u126 126),(R u57 Z2490 57),Z3908⟩,⟨Z797,Z1765,(R u62 Z2771 62),Z4009⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R u62 Z3178 62),Z4093⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 (R u42 Z2346 42) 62),Z3560⟩,⟨Z547,(R u79 Z1585 79),(R (R Z2592 u113 113) u122 122),Z3930⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1825 36),Z2837,(R Z4029 u20 20)⟩,⟨(R u21 Z1081 21),(R u36 Z2029 36),Z3298,Z4133⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R Z1154 u151 151),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3327⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),Z2413,Z3754⟩,⟨(R Z616 u92 92),Z1647,(R u36 Z2661 36),(R Z3954 u78 78)⟩,⟨Z956,(R u101 Z1895 101),(R u57 Z2924 57),Z4056⟩⟩,⟨⟨(R u1 Z91 1),Z1197,Z2268,Z3445⟩,⟨(R u42 Z475 42),Z1512,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 Z775 79),Z1712,(R u37 (R u21 Z2716 21) 37),Z3992⟩,⟨Z1027,(R u101 Z1936 101),Z3052,Z4075⟩⟩,⟨⟨Z146,Z1230,(R u42 Z2330 42),Z3506⟩,⟨Z528,Z1557,Z2548,Z3913⟩,⟨(R u79 Z809 79),(R u36 Z1774 36),(R Z2803 u126 126),Z4015⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4097⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1335 u89 89) u92 92),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3609⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),Z2610,Z3934⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2859,Z4034⟩,⟨(R u85 Z1104 85),Z2045,Z3308,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
