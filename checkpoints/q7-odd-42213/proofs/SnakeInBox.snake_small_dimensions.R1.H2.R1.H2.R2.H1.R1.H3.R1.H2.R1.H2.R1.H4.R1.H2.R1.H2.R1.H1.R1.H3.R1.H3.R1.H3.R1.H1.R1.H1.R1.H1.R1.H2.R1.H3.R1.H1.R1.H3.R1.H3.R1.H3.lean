import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472885) (lf 8121032805) (lf 1597608)) (node (lf 1220755) (lf 5839118407) (lf 1720444884832075838) (lf 123159664394326)) (node (lf 1302559) (lf 6510223377) (lf 3162443) (lf 1302559)) (node (lf 10994736881380318609442) (lf 139103053717661) (lf 116557896908816) (lf 10994736881380318609442))) (node (node (lf 11074117765) (lf 12953575583) (lf 1941613) (lf 117659824472116)) (node (lf 86321931657349) (lf 7969930299079227113608) (lf 141304224555201) (lf 16643981419)) (node (lf 53328528777241) (lf 1531274456545771540) (lf 3539287) (lf 53328528777241)) (node (lf 8707709976289488437388) (lf 69825364418639) (lf 117657945423896) (lf 8707709976289488437388))) (node (node (lf 110511187370119) (lf 106115557105825) (lf 1657385143260479536) (lf 136352327729216)) (node (lf 1302675) (lf 1053962173398220994) (lf 3178761) (lf 1302675)) (node (lf 106113677893777) (lf 123709622509769) (lf 3408231) (lf 106113677893777)) (node (lf 106114751783057) (lf 1585320401457348688) (lf 123155772080156) (lf 106114751783057))) (node (node (lf 112709673787525) (lf 55530505183301) (lf 1876149) (lf 116561655005256)) (node (lf 120407060603027) (lf 7449731143) (lf 3211569) (lf 120407060603027)) (node (lf 95119098552453) (lf 6241869851) (lf 3473785) (lf 95119098552453)) (node (lf 8120705077) (lf 59930162520133) (lf 136350046027806) (lf 8120705077)))) (node (node (node (lf 1597575) (lf 103915996946589) (lf 136904835899561) (lf 15033761888)) (node (lf 46730922074131) (lf 118210990497927) (lf 140754603065534) (lf 136353804124246)) (node (lf 10551960982613844549646) (lf 123709085556937) (lf 3293515) (lf 10551960982613844549646)) (node (lf 128655344124076) (lf 1826911) (lf 136349106503696) (lf 128655344124076))) (node (node (lf 7231862348606289805445) (lf 140200686117023) (lf 139104127590573) (lf 15772057652)) (node (lf 99516339626117) (lf 8560262142083443753096) (lf 1157563659344150720) (lf 17046683755)) (node (lf 53328528744465) (lf 121510330671253) (lf 3375457) (lf 53328528744465)) (node (lf 4228243495) (lf 123710025195735) (lf 15771828248) (lf 4228243495))) (node (node (lf 92919001325701) (lf 1153027620231151776) (lf 811091) (lf 14228676692)) (node (lf 1761415) (lf 7315497029) (lf 3473689) (lf 1761415)) (node (lf 123705863905425) (lf 119311441666201) (lf 3309933) (lf 123705863905425)) (node (lf 106114751733905) (lf 1585320401457250336) (lf 16912711708) (lf 106114751733905))) (node (node (lf 918828892453732493) (lf 55531042021381) (lf 17249018089) (lf 15772221512)) (node (lf 981886983952621714) (lf 16040730831) (lf 3350935) (lf 981886983952621714)) (node (lf 1026919682631073957) (lf 53332555817045) (lf 3219847) (lf 1026919682631073957)) (node (lf 12685107355) (lf 13134568226422339960868) (lf 12080021539) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 1564735) (lf 136355080077480) (lf 16644374648)) (node (lf 46731190542357) (lf 12101532530700077023300) (lf 141304359002361) (lf 15033262176)) (node (lf 35736342749213) (lf 1008921229322190992) (lf 3424597) (lf 35736342749213)) (node (lf 7315234829) (lf 53332690001999) (lf 10200834072) (lf 7315234829))) (node (node (lf 1122313) (lf 17114325151) (lf 1957999) (lf 12885450816)) (node (lf 1253523) (lf 1679555) (lf 3252619) (lf 17047715966)) (node (lf 106113677910173) (lf 188022797295698) (lf 3490145) (lf 106113677910173)) (node (lf 16040468655) (lf 140202833862863) (lf 86871887822876) (lf 16040468655))) (node (node (lf 110511187435657) (lf 565315) (lf 2072825) (lf 15301640259)) (node (lf 1261025489527668744) (lf 14832771277) (lf 3440927) (lf 1261025489527668744)) (node (lf 303139) (lf 136903762026649) (lf 3482023) (lf 303139)) (node (lf 1482805) (lf 123709890961569) (lf 105563719991326) (lf 1482805))) (node (node (lf 113810124972175) (lf 8412670172896167502018) (lf 8523833435) (lf 117661971955796)) (node (lf 85837127663781805736280084) (lf 14966972559) (lf 3227973) (lf 85837127663781805736280084)) (node (lf 11745435815) (lf 53332555702301) (lf 3383707) (lf 11745435815)) (node (lf 35738221977629) (lf 1612345847780524070) (lf 14362001443) (lf 35738221977629)))) (node (node (node (lf 10000343173) (lf 12953575611) (lf 876643) (lf 12080144436)) (node (lf 46732801187861) (lf 114912455614661) (lf 141304358969537) (lf 139653010145376)) (node (lf 53328528793617) (lf 6107619411) (lf 3408215) (lf 53328528793617)) (node (lf 15906218149) (lf 53332689936415) (lf 10201096216) (lf 15906218149))) (node (node (lf 40133852209157) (lf 106115691421873) (lf 8523735087) (lf 117660629778496)) (node (lf 14429708441) (lf 1794255) (lf 3416479) (lf 14429708441)) (node (lf 123708011454623) (lf 123709622509781) (lf 3457381) (lf 123708011454623)) (node (lf 4362477585) (lf 140202699579551) (lf 105563585773596) (lf 4362477585))) (node (node (lf 7379454317793767399556) (lf 1614019) (lf 2072805) (lf 16643981379)) (node (lf 17044376608787) (lf 15906480269) (lf 3326247) (lf 17044376608787)) (node (lf 1351717) (lf 136903761928345) (lf 3375481) (lf 1351717)) (node (lf 103366241058964) (lf 9445746397715736690848) (lf 123155906297886) (lf 103366241058964))) (node (node (lf 7674638256168252850316) (lf 5302198343) (lf 16980353213) (lf 15772319828)) (node (lf 8117288054694580748428) (lf 6510223437) (lf 3408201) (lf 8117288054694580748428)) (node (lf 1044928033423917192) (lf 139103053766813) (lf 11275468816) (lf 1044928033423917192)) (node (lf 103916399665309) (lf 7047258185) (lf 2064419) (lf 103916399665309))))) (node (node (node (node (lf 1106053) (lf 106115557073053) (lf 7047258185) (lf 13423149128)) (node (lf 10403094675) (lf 5839052807) (lf 1720444884831944766) (lf 125358687682646)) (node (lf 10551816850933027127310) (lf 123709085573321) (lf 3195211) (lf 10551816850933027127310)) (node (lf 1532077) (lf 139103053652125) (lf 117657408552976) (lf 1532077))) (node (node (lf 13221601413) (lf 17114341567) (lf 7315693645) (lf 123157382692916)) (node (lf 117108525703317) (lf 8560226109437932765320) (lf 141303956119745) (lf 16644923512)) (node (lf 53328528777233) (lf 1531270608053633044) (lf 3277149) (lf 53328528777233)) (node (lf 3288719399) (lf 52232641437727) (lf 123155503644696) (lf 3288719399))) (node (node (lf 84122371432581) (lf 141300197728433) (lf 1657385142991847472) (lf 16913006656)) (node (lf 1761427) (lf 1679437) (lf 3178765) (lf 1761427)) (node (lf 123705863938193) (lf 136904298930391) (lf 3424615) (lf 123705863938193)) (node (lf 106114751766697) (lf 12986944728738600452128) (lf 10469859356) (lf 106114751766697))) (node (node (lf 95118293082253) (lf 55531042054213) (lf 1745077) (lf 117661166649416)) (node (lf 120409073885339) (lf 7449862223) (lf 3309875) (lf 120409073885339)) (node (lf 99517145063557) (lf 8255168603) (lf 3506553) (lf 99517145063557)) (node (lf 8120606745) (lf 13134568226422340206660) (lf 16912728094) (lf 8120606745)))) (node (node (node (lf 1597587) (lf 139100905971869) (lf 128108474212521) (lf 15302197348)) (node (lf 46731190509587) (lf 927851487757353094) (lf 140754602934462) (lf 16913186902)) (node (lf 10805829787) (lf 123709085556881) (lf 3342667) (lf 10805829787)) (node (lf 1417261) (lf 53332690034775) (lf 16912613392) (lf 1417261))) (node (node (lf 4764803079) (lf 17114325179) (lf 139104127393965) (lf 136351522422836)) (node (lf 7822230220957885309074) (lf 745539) (lf 3162371) (lf 17047576702)) (node (lf 53330676293657) (lf 990910679573102740) (lf 3408225) (lf 53330676293657)) (node (lf 7449468967) (lf 140202833862875) (lf 136349643374616) (lf 7449468967))) (node (node (lf 110511187370117) (lf 9445602264933595480224) (lf 811059) (lf 14362001475)) (node (lf 963857191877623942) (lf 7315628109) (lf 3522841) (lf 963857191877623942)) (node (lf 123708011454617) (lf 136903762043033) (lf 3285391) (lf 123708011454617)) (node (lf 797232803100295312) (lf 1585320401323032608) (lf 10603487262) (lf 797232803100295312))) (node (node (lf 17043571204103) (lf 97926681079912863791333380) (lf 16712016089) (lf 136352864600136)) (node (lf 1286173) (lf 16040714439) (lf 3522881) (lf 1286173)) (node (lf 1026919682631049348) (lf 51133398294557) (lf 3309947) (lf 1026919682631049348)) (node (lf 104466222637210) (lf 1062977070777794724) (lf 12885426211) (lf 104466222637210)))) (node (node (node (lf 2483134469) (lf 69823350956063) (lf 1925227) (lf 2064552)) (node (lf 46730922074117) (lf 12101532526851584983048) (lf 141304359002337) (lf 15772418144)) (node (lf 53328528793629) (lf 5839167571) (lf 3473749) (lf 53328528793629)) (node (lf 12685025453) (lf 69825498701911) (lf 11275534360) (lf 12685025453))) (node (node (lf 13745036271623) (lf 140200551768223) (lf 1040495) (lf 13087801408)) (node (lf 14429659283) (lf 1794253) (lf 3293443) (lf 14429659283)) (node (lf 106113677910169) (lf 188022327492678) (lf 3514795) (lf 106113677910169)) (node (lf 16040452263) (lf 140202833862815) (lf 10469269532) (lf 16040452263))) (node (node (lf 110512261177481) (lf 581699) (lf 2040037) (lf 15302418532)) (node (lf 10268876937) (lf 15906513101) (lf 3522847) (lf 10268876937)) (node (lf 319523) (lf 136904298930377) (lf 3359091) (lf 319523)) (node (lf 4094074917) (lf 9445746397716005191888) (lf 109961766567966) (lf 4094074917))) (node (node (lf 927837191354310790) (lf 8412670172895966150788) (lf 8523833403) (lf 123159530176596)) (node (lf 85837127663781805736230924) (lf 1712209) (lf 3211591) (lf 85837127663781805736230924)) (node (lf 11342766215) (lf 51132995575837) (lf 3441023) (lf 11342766215)) (node (lf 106115557187765) (lf 1908841) (lf 15033172003) (lf 106115557187765)))) (node (node (node (lf 11074084997) (lf 106115691405471) (lf 1007723) (lf 13087703092)) (node (lf 46732801122309) (lf 114912455614601) (lf 141304358772929) (lf 15772450916)) (node (lf 53330676293663) (lf 5839151123) (lf 3424599) (lf 53330676293663)) (node (lf 12684992653) (lf 69825498701855) (lf 13087473688) (lf 12684992653))) (node (node (lf 40133852274697) (lf 106115691421857) (lf 131407344681134) (lf 123158187999296)) (node (lf 1253511) (lf 1925327) (lf 3482023) (lf 1253511)) (node (lf 88521223381137) (lf 119311441764553) (lf 3506533) (lf 88521223381137)) (node (lf 11215908654132681342992) (lf 8265145767599913156766) (lf 10469531676) (lf 11215908654132681342992))) (node (node (lf 42333143965709) (lf 1630403) (lf 2072789) (lf 16644595832)) (node (lf 32437673631771) (lf 5436465223) (lf 3195179) (lf 32437673631771)) (node (lf 55528894341157) (lf 9150593986187843240136) (lf 3408249) (lf 55528894341157)) (node (lf 1564839) (lf 9445746396616225063072) (lf 125354929586206) (lf 1564839))) (node (node (lf 7674638256168252833928) (lf 5839069255) (lf 1153060608667254972) (lf 136353669906516)) (node (lf 8117414157133615939732) (lf 6510223433) (lf 3424585) (lf 8117414157133615939732)) (node (lf 1044931881915957384) (lf 139103322218709) (lf 98965710602256) (lf 1044931881915957384)) (node (lf 139100906021021) (lf 991337) (lf 12080971828) (lf 139100906021021))))) (node (node (node (node (lf 1204357) (lf 139101174472877) (lf 66527500738633) (lf 14228455508)) (node (lf 1269907) (lf 98530627489893313900199942) (lf 1720444884026638398) (lf 14362173526)) (node (lf 10551960966121102983182) (lf 114912858284177) (lf 3244363) (lf 10551960966121102983182)) (node (lf 1925293) (lf 9298167940976811278492) (lf 123154966773776) (lf 1925293))) (node (node (lf 11074183301) (lf 106115691307167) (lf 7315693613) (lf 125356405981236)) (node (lf 99516071190661) (lf 8560262138234951729288) (lf 1157564759124410592) (lf 2064491)) (node (lf 53330676293661) (lf 12544200348022960848916) (lf 3211615) (lf 53330676293661)) (node (lf 4228259887) (lf 69825364418591) (lf 125354526933016) (lf 4228259887))) (node (node (lf 92918464454789) (lf 869299194305052832) (lf 1007715) (lf 139650862661696)) (node (lf 1302663) (lf 5436448837) (lf 3522835) (lf 1302663)) (node (lf 123708011454621) (lf 123709622509721) (lf 3457383) (lf 123708011454621)) (node (lf 97318390276241) (lf 1585320401457348640) (lf 15771861020) (lf 97318390276241))) (node (node (lf 95118293049477) (lf 46734143692805) (lf 2039929) (lf 123158724870216)) (node (lf 837756402579759250) (lf 14027448519) (lf 3522869) (lf 837756402579759250)) (node (lf 125906229469349) (lf 122060556427418) (lf 3539321) (lf 125906229469349)) (node (lf 8120705049) (lf 13134568226422340206628) (lf 139648580960286) (lf 8120705049)))) (node (node (node (lf 106662426886276) (lf 139100905906333) (lf 136904835670185) (lf 1376363)) (node (lf 46732801122323) (lf 963883583311200390) (lf 1153061708313116862) (lf 139652339056726)) (node (lf 12819095707) (lf 1008921229322191048) (lf 3375445) (lf 12819095707)) (node (lf 3288703013) (lf 69825498701915) (lf 85772107743256) (lf 3288703013))) (node (node (lf 4765048839) (lf 140200551866527) (lf 1067481769849749676) (lf 16912908340)) (node (lf 7822230218758660702340) (lf 12175328519692063703106) (lf 3187075) (lf 16913465464)) (node (lf 53330676293649) (lf 1761367) (lf 3440993) (lf 53330676293649)) (node (lf 11879702695) (lf 123710025162959) (lf 16912678936) (lf 11879702695))) (node (node (lf 110512261111941) (lf 1153027620231053472) (lf 679987) (lf 14362894422)) (node (lf 1253401) (lf 7315496973) (lf 3440925) (lf 1253401)) (node (lf 123708011454609) (lf 123709622493337) (lf 3375473) (lf 123708011454609)) (node (lf 3557187603) (lf 123710025212065) (lf 11275583518) (lf 3557187603))) (node (node (lf 25840603766799) (lf 117111478853765) (lf 141303956185305) (lf 16913072200)) (node (lf 51129237069845) (lf 13893165199) (lf 3547567) (lf 51129237069845)) (node (lf 1368103) (lf 53332555767885) (lf 3416479) (lf 1368103)) (node (lf 1548349) (lf 1612349146718289990) (lf 13422362659) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 69823216705567) (lf 893035) (lf 17047027838)) (node (lf 46732801155093) (lf 12101532530700077023240) (lf 141304359002305) (lf 136354475212896)) (node (lf 53328528793625) (lf 6107603027) (lf 3539285) (lf 53328528793625)) (node (lf 15906250925) (lf 53332690001951) (lf 98966247473176) (lf 15906250925))) (node (node (lf 40133852209159) (lf 1581121) (lf 909391) (lf 109964048269376)) (node (lf 10671562887) (lf 1925325) (lf 3326211) (lf 10671562887)) (node (lf 123705863954585) (lf 188022797295686) (lf 3375461) (lf 123705863954585)) (node (lf 16040583343) (lf 140202699612375) (lf 11275567132) (lf 16040583343))) (node (node (lf 110512261243017) (lf 680003) (lf 2040021) (lf 1925187)) (node (lf 14563877013) (lf 14832738501) (lf 3227943) (lf 14563877013)) (node (lf 417827) (lf 123709622395033) (lf 3391859) (lf 417827)) (node (lf 3557072917) (lf 9445746397716005191840) (lf 116558836432926) (lf 3557072917))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 13946306040904549089338) (lf 125358553464916)) (node (lf 88521223397525) (lf 53331750412361) (lf 3227975) (lf 88521223397525)) (node (lf 792726454291169416) (lf 12839366271999406604316) (lf 3506559) (lf 792726454291169416)) (node (lf 106115557187741) (lf 860261) (lf 15301640227) (lf 106115557187741)))) (node (node (node (lf 13221568645) (lf 140200686117051) (lf 1941739) (lf 109963242962996)) (node (lf 99516071190675) (lf 128107668971721) (lf 141304224751841) (lf 136354743648356)) (node (lf 18143888220177) (lf 1744981) (lf 3473751) (lf 18143888220177)) (node (lf 15906349229) (lf 69825364451415) (lf 109961363914776) (lf 15906349229))) (node (node (lf 9739988966106397196292) (lf 106115691323553) (lf 7449976913) (lf 125357211287616)) (node (lf 14429659271) (lf 1794243) (lf 3547567) (lf 14429659271)) (node (lf 106113677893785) (lf 136903762043093) (lf 3539301) (lf 106113677893785)) (node (lf 106114751783081) (lf 9371950412022486253726) (lf 116558702215196) (lf 106114751783081))) (node (node (lf 9887797121270329483268) (lf 1613893) (lf 2072757) (lf 2064451)) (node (lf 50029859676187) (lf 7449747535) (lf 3244331) (lf 50029859676187)) (node (lf 55528894275589) (lf 9150593986187843240088) (lf 3424633) (lf 55528894275589)) (node (lf 1556646) (lf 827491) (lf 10604077086) (lf 1556646))) (node (node (lf 3422724115) (lf 47833655336967) (lf 2089087) (lf 16913170516)) (node (lf 8117414157133615939724) (lf 53331750363153) (lf 3457353) (lf 8117414157133615939724)) (node (lf 1044931881915941000) (lf 139103322218701) (lf 13087408144) (lf 1044931881915941000)) (node (lf 106115557138605) (lf 860233) (lf 12886278208) (lf 106115557138605))))) (node (node (node (node (lf 1597573) (lf 139101174472861) (lf 8121032777) (lf 14362673238)) (node (lf 1220629) (lf 118211393167559) (lf 140754603065566) (lf 15772336214)) (node (lf 10551960982613844549658) (lf 123709085573265) (lf 3260747) (lf 10551960982613844549658)) (node (lf 1925307) (lf 9298154428528259072156) (lf 15771762704) (lf 1925307))) (node (node (lf 13221666949) (lf 140200686117039) (lf 13429720636300764741676) (lf 12080472116)) (node (lf 117108257235077) (lf 8560262142083443769480) (lf 1157564758855778496) (lf 2064619)) (node (lf 35736342700049) (lf 1531274456545656852) (lf 3318163) (lf 35736342700049)) (node (lf 7449485359) (lf 105785658228184424664121374) (lf 10201423896) (lf 7449485359))) (node (node (lf 110510650499205) (lf 1153027620231151792) (lf 1007699) (lf 13422362691)) (node (lf 1761439) (lf 6241755205) (lf 3408153) (lf 1761439)) (node (lf 106113677861009) (lf 136903762043081) (lf 3506535) (lf 106113677861009)) (node (lf 106114751766673) (lf 12986944728738600452128) (lf 136349911810076) (lf 106114751766673))) (node (node (lf 112710479093893) (lf 55531042086981) (lf 25233924200) (lf 13422649416)) (node (lf 981871590655615122) (lf 14966989007) (lf 3211577) (lf 981871590655615122)) (node (lf 125905424130181) (lf 1810525) (lf 3187075) (lf 125905424130181)) (node (lf 171531867521048) (lf 13134550210374361710628) (lf 1376291) (lf 171531867521048)))) (node (node (node (lf 1089541) (lf 9298023808194401632412) (lf 136355080077512) (lf 1925288)) (node (lf 29139004497941) (lf 1646665) (lf 140203706269886) (lf 125359358771296)) (node (lf 1318945) (lf 941365585509941392) (lf 3391829) (lf 1318945)) (node (lf 7315267629) (lf 53332690034719) (lf 86871619387416) (lf 7315267629))) (node (node (lf 1630343) (lf 17114325167) (lf 1135037413930401964) (lf 139650057355316)) (node (lf 7822230220957885309060) (lf 1695949) (lf 3227907) (lf 139654620758136)) (node (lf 88521357631641) (lf 1540282755446358086) (lf 3473761) (lf 88521357631641)) (node (lf 11879702671) (lf 140202833862871) (lf 139648178307096) (lf 11879702671))) (node (node (lf 92919001391241) (lf 1153027620096835744) (lf 1666398938913718322) (lf 15033983072)) (node (lf 2214797321) (lf 14027432133) (lf 3522845) (lf 2214797321)) (node (lf 8264866511433774596240) (lf 119311307448473) (lf 3457393) (lf 8264866511433774596240)) (node (lf 11289668610479358230546) (lf 123710025113761) (lf 98966650126366) (lf 11289668610479358230546))) (node (node (lf 43432789811215) (lf 125907571875973) (lf 140754200363224) (lf 139651399532616)) (node (lf 51131384569883) (lf 16040845519) (lf 3178821) (lf 51131384569883)) (node (lf 1324083581831888902) (lf 53332555767837) (lf 3359103) (lf 1324083581831888902)) (node (lf 35738222026781) (lf 1612349146718289958) (lf 14227767331) (lf 35738222026781)))) (node (node (node (lf 9463472261) (lf 69823216607263) (lf 909419) (lf 105565196386356)) (node (lf 46731190509573) (lf 12101532530700077006856) (lf 141304358969569) (lf 16913268832)) (node (lf 35736342749201) (lf 5704933395) (lf 3359063) (lf 35736342749201)) (node (lf 11611185293) (lf 69825498701903) (lf 105563317338136) (lf 11611185293))) (node (node (lf 13745036271621) (lf 11806208975238779502624) (lf 8523735119) (lf 116561118134336)) (node (lf 1302681) (lf 1695939) (lf 3350935) (lf 1302681)) (node (lf 106113677910161) (lf 122060287959238) (lf 3391845) (lf 106113677910161)) (node (lf 1450033) (lf 140202699579599) (lf 98966515908636) (lf 1450033))) (node (node (lf 7379454317793767399558) (lf 811075) (lf 2039989) (lf 1925315)) (node (lf 972865490711117960) (lf 15906480325) (lf 3309863) (lf 972865490711117960)) (node (lf 811043) (lf 136904298930329) (lf 3252619) (lf 811043)) (node (lf 11363464594523139899412) (lf 9445746397716005126304) (lf 117658348077086) (lf 11363464594523139899412))) (node (node (lf 7674566190327676371080) (lf 47834058006599) (lf 141304224522429) (lf 14227955796)) (node (lf 103914654638235) (lf 6510223439) (lf 3375433) (lf 103914654638235)) (node (lf 1044931881915957412) (lf 139103322218715) (lf 83572547584016) (lf 1044931881915957412)) (node (lf 139101174472891) (lf 8121032805) (lf 16643981347) (lf 139101174472891)))) (node (node (node (lf 10000375941) (lf 12953575599) (lf 1958123) (lf 116560312827956)) (node (lf 99516339626131) (lf 8560262142083443769540) (lf 141304224751809) (lf 16913301604)) (node (lf 35736342732825) (lf 1531274456545771588) (lf 3490135) (lf 35736342732825)) (node (lf 15906218125) (lf 52232909938719) (lf 116558433779736) (lf 15906218125))) (node (node (lf 92919001325703) (lf 141300197744817) (lf 1657385143260479568) (lf 15772155968)) (node (lf 1761433) (lf 1925339) (lf 3383707) (lf 1761433)) (node (lf 123705863938201) (lf 119311441764505) (lf 3359079) (lf 123705863938201)) (node (lf 97318524493969) (lf 1843297) (lf 117658213859356) (lf 97318524493969))) (node (node (lf 86321394720901) (lf 46734412161093) (lf 1876181) (lf 2064579)) (node (lf 102815008792731) (lf 6375989319) (lf 3309867) (lf 102815008792731)) (node (lf 99517413531813) (lf 9150593986187708924056) (lf 3449251) (lf 99517413531813)) (node (lf 4362510361) (lf 1876069) (lf 15771877406) (lf 4362510361))) (node (node (lf 10109185075051814354963) (lf 4899528711) (lf 1720444884832075870) (lf 139652204838996)) (node (lf 8117414157133615890572) (lf 5436416017) (lf 3490121) (lf 8117414157133615890572)) (node (lf 483375) (lf 139103322218653) (lf 109960827043856) (lf 483375)) (node (lf 106115557138589) (lf 8121032777) (lf 1376323) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba20dc41b08e9 0xe44197447584f6 0x58c0ec46b38502 0xc4c19846b58152) (w 0x87411381888d6f 0x1ae62238482843b 0xcda29bc56d0a6d 0x15c428b46bb876e)) (q (w 0x39227bc4f70d7b 0x3a2041c0f50106 0x3a607c80ff03d2 0x1ab207ac5710add) (w 0x18ea07cc45708ba 0x190a24ec49f093a 0x127624e86970946 0x86e10d82250311))) (q (q (w 0x1992112c3dd07d9 0x19aa332c35906ae 0x1996332869506aa 0x16ac2ce83530b45) (w 0x15c428646658cca 0x154c22746bf8a2e 0x12443214553897e 0x127c32246c18932)) (q (w 0x1762361c6c10d62 0x1822362c14b0266 0x14a2363c605069a 0x15be2b786c98ae2) (w 0x126c1ea46cb8792 0x1b3e1fd84428d9b 0x1b461dc82290915 0x1ab435784950c81)))) (q (q (q (w 0x154428e46c38d86 0x103423746d38a8a 0x1b5e22483e68dab 0x14ac36cc56d0a1d) (w 0x1b2636485168db7 0x143c25c852b0795 0x14c629985308973 0xc94266855f0a21)) (q (w 0xd5431d432581e6 0xd542ec44cd8c6a 0x4f42d845118ba6 0x1b7e0e181888dbb) (w 0x18b2370c4330909 0x115e22b86e388a2 0x1b96228845b0cf5 0x1174373c45b0c3d))) (q (q (w 0x137c29385088dd3 0x18aa375c181055a 0xa9a376c45d08a2 0x32153c2a5059e) (w 0x154428942cf8cb6 0xf9c191865b8a72 0x8ae11581888ddf 0x18da378c4b9064d)) (q (w 0x18e2379c6730296 0x18ea37ac6810296 0x176237bc13f027a 0x157237cc13f025e) (w 0x1b642ad455d8abe 0x14fe2b8853e8df7 0x60237ec4710905 0x12ec2b044df89be))))) (q (q (q (q (w 0x38607083648977 0x93a37fc6fb08cd 0x35a380c13d040e 0x46c2c747038142) (w 0x1c1e2af851a8e0b 0x13ea384c32f0ae6 0x12ba27dc52d0abe 0xab400085050aae)) (q (w 0x1c362ab85048e17 0x13e2387c393065d 0x622388c50f0ada 0x12d20fdc1fb041a) (w 0x159c28044b5896e 0xf8a25bc2ad0986 0x14cc28f44c38892 0xdbc04c83208a03))) (q (q (w 0x18f413186348a3f 0x1c4e36d83c48acf 0x13fa38ac2fb0795 0x12f426544ff8a66) (w 0x14ce18083c88997 0x16da38bc263063d 0x12bc00047198122 0x1afc38744af8962)) (q (w 0x1892258c3130642 0x139238dc61d04c6 0x13740c044bd897a 0x139628282ac89bb) (w 0x6220f9c1f30311 0x153a0fcc20903f2 0x141629782098aa2 0xf2c38ec4fb0521)))) (q (q (q (w 0xbec13184030e3f 0x98c20182908e43 0x1c962a884fc8e47 0x25438c47278992) (w 0x1ca602f80fe8e33 0x12ae25684ab0001 0xf12256c2210489 0x88c244472b86de)) (q (w 0x12fc28b83328e5b 0xc4c38744bf8a1a 0x1cbe0a080fe8e1f 0x185203cc06300f1) (w 0x12c2398c6070726 0x1da258c09906de 0x12e428f47338086 0x1cca25cc31306de))) (q (q (w 0x15406b473380be 0x7ca39bc3590e6b 0x15c429a41f383fa 0xccc22483ec83fb) (w 0x93c0e3821c8a6b 0x147419947398492 0x11fa27ec4fd0aa2 0x374375473b8866)) (q (w 0x157c2b940db81b6 0x1400180ca8e7b 0x6c40c981ca8e7f 0xa5a3a0c24d0492) (w 0xea419b47118e22 0x98c36b83228e87 0x88c1d7848a8daf 0x1d1e1d286ae8e8b)))))) (q (q (q (q (q (w 0x1afe35b86bf0641 0x7ce10086a703e5 0x7d60fa82030311 0x3422b3c5670645) (w 0x1d2614a87278e4e 0xfba3a5c56d0a81 0x87c0fa474d82da 0xfb23a7c24d049e)) (q (w 0xc241ed4751888a 0x196c1f1437d86fa 0x1cf639e85428cb7 0x143a2a2c5510a89) (w 0x12c381450f8e96 0x1b603680da8e97 0x1a2c35883a50bc5 0x14e62a8853881b7))) (q (q (w 0x86a0d6c1ad0499 0x1546124824f038e 0xcd43a9c6bd0ab1 0xcc23aac27b08ce) (w 0xc4c3abc4670ea6 0x1d6e10c81888eb3 0x7623aec22303b9 0x1d123afc0190036)) (q (w 0x1bec19047458936 0x7f428b46fb88ce 0x9ec131833307ce 0x1d4c23341fd87ba) (w 0x1d861d287588ea7 0x12223b1c2ff052d 0x87412687658362 0x12d625a80008ecf)))) (q (q (q (w 0x6b610f81ad03b9 0x2fc2ef87610d0d 0x1d643454769816e 0x1dae05b80bf01b6) (w 0x41a115c22f0455 0x1344191831f01da 0x146c2b8855f0a1a 0xc4c13183310a2e)) (q (w 0x6ce0d981dc8a2f 0xfba28dc22f0912 0x12ec233457187ba 0x156c23344bb8a9e) (w 0x1db621984408a9f 0x13aa3b7c431091d 0xf741f844eb89da 0x86c12643f184f6))) (q (q (w 0x1cf424247718272 0x150e2af85428e7b 0x157e10281f70311 0xc4c35f47658eca) (w 0x134e27684d28d7f 0x9ac156870d09e1 0x19b4131869e89e3 0xa3612d828c8e1b)) (q (w 0xa2a21dc41f0875 0x964138428b84b6 0x9ce12c827284e3 0x10ba216c41d0859) (w 0x1054213442f883a 0x54e0a9816e884f 0x9aa0aac155039d 0x94c142416f84a2))))) (q (q (q (q (w 0x9ae09d8732839f 0x1542142c3f907e1 0x90c3b243f1826e 0x625980008aa3) (w 0x60203fc4c500fd 0x138c0aa418189b6 0x12ce28182ac82ab 0xab2262c5070559)) (q (w 0x142c15644db8a12 0x113e2aa844e855b 0x113a20dc56b0835 0x13b4267444f8ada) (w 0x1fe276807e899f 0x12ca0c0c5690301 0x155c26a44b38ad2 0x138e2ab84f489ab))) (q (q (w 0x2262c54b0989 0x149c26d40018a4e 0x136627484d889b7 0x32274c6570019) (w 0x96400642b7856e 0x96e12d800c84b3 0x32158c2b10019 0x180400642bd857a)) (q (w 0x13d6329800c89db 0x32281c6490019 0x197c00645078c66 0x142e326800c8a13) (w 0x32293c59b0019 0x186c006454b8c9e 0x362be800c8aab 0xb02005c00b0581)))) (q (q (q (w 0x241604007800e 0xb061ff87548013 0x7f22a8c2390aa1 0x2c428341fd87f2) (w 0x2c16745078176 0x155e35180070012 0x96605d80b104b1 0xb3e05d80b1059d)) (q (w 0x15a61d1839f09b5 0x2ec12c825b0549 0x1b408442598162 0x1b6084806f020e) (w 0x13b605d80b109d9 0x157c2a882270499 0x7040e3875a844f 0x9322a8c24f0492))) (q (q (w 0x157c0e0856b843e 0x89c124456d8aa2 0xc5c18a870a844f 0x71c0e081888afb) (w 0x166e1c686fc838f 0x180617b82f90559 0xf1230dc423087d 0xe24243438f871e)) (q (w 0x109a324c4310c67 0x1782213c4db0a92 0xe341e244db818e 0x88c2f2454986d2) (w 0xda41c7464d8442 0x3d435c8320871f 0xf1429585290db2 0x194e24a86d08c9f))))))) (q (q (q (q (q (q (w 0xfb232bc2870d75 0x1baa32fc3dd0866 0xf0421b847306da 0x1aee2cd84850906) (w 0x1c2e02f804700f5 0xf2a399c4950915 0x854241475585f2 0x105420b843e8eb7)) (q (w 0x1dce06385d08ecb 0x12023bac223091d 0xc7a0d3c1a5034e 0x122a240c25504a2) (w 0x10641f247778462 0xb7c17183ec8ef3 0x8040ff85c885c7 0x1df61ee83e28ef7))) (q (q (w 0xb1e16382cb07d1 0xf8a1f4c4730905 0x118c33e42cb8596 0x1de620a87788eff) (w 0x1c005800909e9 0x1dfe22e877e89eb 0x96a3c0c5450ac1 0x2428547838016)) (q (w 0x1e16343800b000e 0x13ee1e484fb052d 0x1e1e2f1839b0d61 0x1e261cb838d09c9) (w 0x1e2e20f84870d55 0x1e0a35dc4390d75 0xa92144c2870512 0xc9a153c2a704e6)))) (q (q (q (w 0x1b6c19047838db6 0x6d421d46db878a 0x15c23c6c48b090e 0x15bc23f478f8862) (w 0xb8c1e4456f878a 0x73e01681ce85c7 0xb7616e82db07d9 0xa4432342e385c6)) (q (w 0x7723c8c25304a2 0xed419b479382e2 0x9a404983268f2b 0x14b42ae84668127) (w 0xbae175828a84d3 0x12223cbc4890c29 0x114430947998876 0x1d2e3a584ec8f37))) (q (q (w 0x1bea3cec04b09d9 0x2fc303479f8626 0x181404c879f0f43 0xd9c1bf837b0b6a) (w 0x93c0ca840108f6 0x87c10c855f0312 0x182c307845d0bf6 0x17ea3d1c79b0c22)) (q (w 0x1e9e0f087a588ba 0x17f425084590f45 0x184c3cd86110f4e 0xd543ce80d68f47) (w 0xfec3b087968f3b 0x2fc05386070c0a 0x9342af81b109da 0x1e9c2fe84a10492))))) (q (q (q (q (w 0x17343d1879d0c26 0x2dc3cd86110c1e 0x17ec22e86128f2f 0x1e6c30881e10f3b) (w 0x1e5e3cb814b0bfa 0xc3a3d1c3ff08cd 0xb9c1dec3bd0566 0x1afc1b383db07aa)) (q (w 0x181c30a85cd074a 0x72a3d4c5fb0132 0x92423d821f032a 0x15b4380820706fe) (w 0x72e307814b0942 0x1ea2113c223044d 0xef23d4c5b5017e 0xf6c1ea82e7017e))) (q (q (w 0xdee3d4860506f6 0x89c30a84070ec1 0xd1436386070c1e 0x2dc2e6822706f6) (w 0x52c250856d0396 0x114430881e10bfa 0xefc307845d0bf6 0x12120e5c7970c06)) (q (w 0x72c309437b8aea 0xef605b85cc8397 0x1af4363c27b0665 0xc4c3cbc4670ab2) (w 0xd5c251846e8f53 0x153e29b854e8f57 0x126c3d6c2230915 0x1ec635e84748f5f)))) (q (q (q (w 0x184a3d9c2e5066d 0x1af419847b588b6 0xef23dcc5290f6f 0x1ee41e247bb872a) (w 0x1ef613483c88f73 0x1cc4113c495044d 0x18523dfc60f017e 0x4cc2e6839b0e66)) (q (w 0x12223dfc3890f7e 0xc4c3d047c1892a 0x1cac29586d90a3e 0x18243df813d0b6a) (w 0x15743d186028f43 0xf242da852d0e96 0x2fc30383010972 0x182430987bf0f42))) (q (q (w 0x12e63da86050396 0x1e8620382fb0f79 0x21c3e1c36f0d7d 0x1443a580d70b6a) (w 0x181c3df87a10c06 0x15e43098147017e 0x18140e586090972 0x10c06b44b98f6a)) (q (w 0x4642da85790142 0x13b405b85cd0226 0x182425c8043821e 0xc4c3dc44b98396) (w 0x1d2e05f86070e62 0x12e43dfc79b0c21 0x2641b7864e8973 0x193e087813d0b6a)))))) (q (q (q (q (q (w 0x16d403280a101fd 0x10c3a5836706de 0x184c2af864f09da 0x62430a85cd0736) (w 0x87c10c82230442 0x182430784b90422 0x10e3da86050396 0x19628686bd0d6d)) (q (w 0x1efa25cc7b10a51 0x10e02185fd03c2 0x80e101876703e9 0xfb2021c0430f39) (w 0x1caa21ac43504f2 0xe5435b426984d2 0x2d405e85cd0c0e 0x11d432483ec8c9f))) (q (q (w 0x1eec304464984f6 0xd2430381cb0e97 0xfdc3ac47678086 0x18143b384610c16) (w 0x181c1ac8611069e 0xa8a305c0430692 0xf041f9825d05e6 0x1b642948759063e)) (q (w 0x173428c86bd072a 0x10405a802f0c9e 0x13bc0b740418626 0x1d2c30340b58956) (w 0xbb4039416f8692 0x1dc03d82a30382 0xf0402f825d05e6 0x14a42da8579063e)))) (q (q (q (w 0x2641f981190db2 0x1d642e685190d7a 0x2dc19886bf0f72 0xc4c02084ed0096) (w 0xd24303834f0c0a 0x1062fd83590c22 0x16d429586d90a3d 0x104087813d078a)) (q (w 0x181c189860902de 0x17ec1a786050692 0x12e1fd84668083 0x13b20b7c52d0aba) (w 0xa8e09e80d50e52 0x5bc1e481190779 0x81c15185790602 0x4f412484950e62))) (q (q (w 0x11cc375416f840e 0x121424182e10872 0xa8e35e80f5065e 0xa8c176c5590095) (w 0xc4c30685ff0bce 0x62430a87310316 0x84410f82190446 0xda430985b502de)) (q (w 0x1041b3836d06de 0x182c2fd81e10bfa 0xd2430286110c0e 0x1824307834f06b2) (w 0x1212020c0430396 0x158c07a85310d76 0x1e820b7c4670ab2 0x3fc03185790232))))) (q (q (q (q (w 0x101c0b786050146 0xbec30685ff0bce 0x62c1088207027a 0x87c30782190312) (w 0x185411085cd0736 0x114430842a38446 0x2fc1ad42a38546 0x92424f845b09db)) (q (w 0x4f430186090546 0x10cc22142a3840e 0x101c23385610412 0x127c0db86150c22) (w 0xbec1248245092a 0x81c09e86090c06 0xbec203816e89df 0x139c1f4818082df))) (q (q (w 0x121421c816f03ce 0x62c1e0852901ea 0x17340c486150736 0x88410f82190446) (w 0xe0430284ef0422 0x179c30782a306ce 0x10c066860d0bfe 0x10430182fb046a)) (q (w 0x1bb20f3c1cb0c12 0x17fc2f3816f0a3e 0x8640c4818b0c1a 0x14ac36c821f0c1e) (w 0xf2429480f50d72 0x17341cd82fb0226 0x88c30a82110442 0xd443d1861082df)))) (q (q (q (w 0x14b42ae816f0c0a 0x18541cd81130792 0xbec11082230b9a 0x1e8408983bc82df) (w 0xe2439987308547 0xd4419f86110546 0x119427642a382de 0xef630486030546)) (q (w 0xf041c4848b0e61 0x17ec28f86d90a56 0x127c303831308ba 0xdbc1de86110696) (w 0x16d40b782a30c0a 0x180c17d804303ce 0x1060e586090082 0x10e089839b0f41))) (q (q (w 0x1842020c0410c25 0x1042fe84510f4e 0xc8c0ea83e68083 0x10cc280837a82df) (w 0x5ba0f3c4750397 0xf220b7c6d90a6e 0x1812151c11b072a 0x104309437b88b6)) (q (w 0x6d60da81b28083 0x10ea1dec4470f6d 0x78c3d243e985de 0x164c309879b0c22) (w 0x10dc23f40418082 0x127e36983ec880f 0x3d439d44e7866a 0x13be1e4852909db)))))))) (q (q (q (q (q (q (q (w 0x1bba296c22b0915 0x15761ee83f904c6 0x14d22bcc03b0ec5 0xcda29ac6bd0a7e) (w 0x196c1914593805e 0x179e1c486b68b9b 0x12fe18984bf0645 0x110a2b6c14d0ad9)) (q (w 0x130c19145ff8372 0x180e13183268987 0x18161ee83f507c9 0xc9a304c0490e05) (w 0x14ca305c09106de 0x5940ec464f8232 0x19e03380e882cb 0xf1232dc20708f5))) (q (q (w 0x158c23346bb822a 0x52c1ea46ed89fe 0xfdc23346ef8942 0x10be0cf842e8e63) (w 0x1e421b2c3a906c9 0xff41f6854709fe 0x191c12b82530866 0x1b2e36584848c8f)) (q (w 0xbb23a5c6ff063d 0x95412983330d7a 0x19623b3c0bf0c96 0xcca3b3c76708a6) (w 0x114432e47538ea6 0x196420087528f23 0x194412a82530f22 0x1e0423346518ece)))) (q (q (q (w 0x194405f864a8ecf 0x16ee0ff85ba8c97 0x24003800b0a05 0x6f436f45038cf2) (w 0x9c19482728ca3 0x147c08987128653 0x82c2dc46df86de 0x10d61fe84348417)) (q (w 0x12d2382c12b0e09 0x149a3c8c08d0136 0x16a400380090016 0xd961bb83648f37) (w 0x5e010801702e9 0x8617e81190791 0x88c24d82030491 0x7f618981fc8407))) (q (q (w 0x1e4a0c9c19302e9 0x2fc2f8479d843e 0x54413183e68be3 0x11742fc415182ae) (w 0x5cc04280ca82af 0x123c1c487568197 0x172e1ca85ca82e7 0xfba3abc1330491)) (q (w 0x78c2c8473d8e7a 0x1e9e2ad804a8f4b 0x1ec60ab81e30bd1 0x546202854f02a1) (w 0x52c202c1e10bd5 0x16ca2a7c1570bd2 0xd9c1bf83210132 0x17d22d9c1570bd2))))) (q (q (q (q (w 0xf520a8c15108b2 0x5442f683550bce 0x5462fc85910a9e 0x1af40a884a10809) (w 0x16cc3d881570bd2 0x10b20a8c5f90626 0x1cd2202c2d9033e 0x172c35b454f86aa)) (q (w 0x1d522d9c5f3016e 0x1af42d945cb86da 0x17dc0a887b10b22 0x1e9a0a8c5f705da) (w 0x11442fb81510db2 0x116c2f741518bf2 0xf6a0a8c5f902a2 0xbcc1e442ed85ce))) (q (q (w 0x88c3e045918712 0x179e22885f88b67 0x17c22f5c36708f5 0x179c2fb87a502a2) (w 0x1e820a8c1570bd2 0x192c2cc41578712 0xb6616c842e8b33 0x15c2194c2d50651)) (q (w 0xfd432f43f787ee 0x109e20a8426885f 0x80a2b6c4a10ad9 0xc02c4203827a) (w 0x14057405780ae 0xe4c0f340598156 0xa9401382a68157 0x18440298588815f)))) (q (q (q (w 0xda41b682ac83cf 0x150428c8648854f 0x101620280fe8bcf 0x54405a45e988f6) (w 0x17b62498486816b 0x11ea2f7c37f0b71 0x9ec1f642d785ae 0x13d22f9c3dd0be3)) (q (w 0x2dc2f144f58d36 0xe2c18c83308beb 0x12cc29283a68633 0xf8e21183e2874f) (w 0x35a130c44904c2 0x1a32292c34d0296 0x17922fbc39b072a 0x17de2fb85d70726))) (q (q (w 0xc0433481c70afd 0x2c006457f85f6 0x362c38009000e 0x110a176c2ed07a9) (w 0x109a0d1c1a30356 0x6ae21f8443031e 0xf9416484250dd5 0x11fa2fcc15107ce)) (q (w 0x1a1cec471073a 0x1dda183c30b060e 0x544255447f8926 0x15f60a8857c8957) (w 0x12ba25ac1510969 0x54400044af82a2 0x137e0a884de8003 0x1372036c15100d9)))))) (q (q (q (q (q (w 0x5440c044dd82a2 0x19260a886ea8303 0x1a220a8c1510f21 0x168219fc5ab067e) (w 0xcfe19f833d06a2 0xcfc338834b0b3d 0x11442d6433f88ca 0x544156464b83be)) (q (w 0x10cc1fa873c8cbf 0x13540a946eb87ba 0xbec22144dd89ba 0x98c0b785408e6b) (w 0xb3a2a0c3dd0be6 0x242a5473d8c12 0x152e349800b000e 0xab2383c7070d6d))) (q (q (w 0x9dc1484755896a 0xb5416b479185ea 0x5ec00d817685ab 0x6740ca824a8037) (w 0xe441c584e4832b 0x92e115848e833b 0xcaa16bc25f0ea9 0x1e9613680a7069e)) (q (w 0x9b419580190541 0xd9c23d86a68657 0x8a41dd441d883a 0xafc15d86ab0f16) (w 0x1ec622e86a68f4f 0x13a605d80b109d1 0x1a9a3dac08101ad 0x1eee35187b788a2)))) (q (q (q (w 0x5e433c83f30ec2 0x12406b8025014e 0x1aac2ef86870c1e 0x88c11080bf03b6) (w 0x1e9a012c23d09d2 0x152c34383130156 0xd5c1a586790cd2 0xaec15a835106b2)) (q (w 0x1a9a055c211057e 0xa0c32f434b88b6 0x99c3d3870f0b36 0x116418f86b309ea) (w 0x1a9c36c86bd01ea 0x119c3cf855b0ab2 0xcb410886550826 0xaec2a5841d0626))) (q (q (w 0x177a1a8c2bf056a 0x1af419783a50442 0x88c35584670ab2 0xd441aa866904f6) (w 0xcbe1a586790626 0x10cc1e086330d55 0x158429882090e6a 0x15fc20f84670ac6)) (q (w 0xd242a58669083a 0x6dc1978785068a 0xafc15d82b5030e 0x1ec43148239047e) (w 0x8fc0554239804a 0xfec11c4025804a 0x18a2012c0250d46 0x1e6c055c45d03c6))))) (q (q (q (q (w 0xad415d82bf004a 0x10ba012c7bb0d4e 0x29c292423984ea 0x943e086a6847f) (w 0x2ac353432f883e 0xc0425d86ce8157 0xf6a1a5c4a10a96 0x52c1aa824908f2)) (q (w 0xc0417f86930cd2 0x5b40ee42ff85e6 0x153429f857106a3 0x116427a82ff0d9e) (w 0xbfe15f82bb056a 0x19e4053c0a701ad 0x104e27487690092 0xbfa20ec7690cf1))) (q (q (w 0x7240068025036e 0x10cc15a82bf0576 0x1aac30783fb0d4e 0xd2c05585a9065e) (w 0x72400681b707f6 0x10cc15a82bf0576 0x1a9c307832f0d56 0x3422886a2801b)) (q (w 0x114c351400d8d4e 0x961fa83fb0d36 0xad618984630cf1 0x18fa17fc1e10c51) (w 0x36006832f83c2 0x1eec00687b10c51 0x2dc05f83ba801b 0x10721a5c2bf0576)))) (q (q (q (w 0x9ec334447988c6 0x12ee1a283550d0e 0x17c225fc27b097d 0xe4c1e044f58a7e) (w 0x1c2439d452585f6 0x11242a185f08a97 0x10cc39d854b0ae6 0x98c191454384f6)) (q (w 0x1cb22b9c0950a97 0xe5c203457f883e 0x1edc05586a2880f 0x126c2bf40ab8b52) (w 0x1e2c11883ba8aff 0xafc15d841f0912 0x88412642bb8d56 0xeee20f8774857f))) (q (q (w 0x196a20fc0bf0d0d 0x1a8a2d4c4a106fe 0x11e605587b708f2 0x107225dc4bb0155) (w 0x1edc35180ab069a 0x18fc0a580410826 0x1a8c23c862903c2 0x104e34980ab0f6e)) (q (w 0x35c0ec813f041d 0x1d4a107c04902c6 0xad43db86a30976 0x1174052820e856b) (w 0x61402082b509d2 0x15fc34980ab030e 0x61620986ab0d26 0x1a8c0c2832f0c51))))))) (q (q (q (q (q (q (w 0x1aac349857f0f6e 0x2fc05541858826 0x61601281850d0e 0x1cec0c3c44507dd) (w 0x2dc055420f8866 0x44c3958678856b 0x81c23b85c50f4a 0x34122824d094a)) (q (w 0x1edc0c283bf0156 0x51c2998586801b 0xcbe0c280ab021e 0x177c197800d09d1) (w 0x11e4355400d8156 0x11142f88668865f 0xe4c39d8433001a 0x14fc0f0863f056a))) (q (q (w 0x158c298855901ea 0x18a40c286ab08ce 0x363db86a3065e 0x3d400682110dc1) (w 0x1edc35184670ab2 0x360c286ab0726 0xaec3db845d0951 0xefc006847d065a)) (q (w 0x1a8c31f82ff030a 0xd2c1dd42b58f6e 0x6141df80ab056a 0xbcc150400d801a) (w 0x2ac006841e830b 0xecc23f400d804a 0x12d41418332804b 0x99c165831e8157)))) (q (q (q (w 0x13142918374856b 0x806100820a8577 0x2440ac85bb03b1 0x18c419183e7010e) (w 0x14dc36c825104ae 0x95e20d85528417 0x18b431180250c5d 0x40aa42cb8b9e)) (q (w 0xcbe05b85d885ff 0xd2e13282770ea9 0x16b21bac45d0c85 0x104e2ca83bb88ba) (w 0x25c1b583730ea9 0xb6c170843e812f 0xb86239875a85b7 0x18ea115c00d0455))) (q (q (w 0x117434b441b8bde 0x1174317441d8c46 0x9f41a5441f8d62 0x234189833304be) (w 0x4d42d8434b873e 0x11e6111873288ef 0x128434c447f8c7a 0x1a5c10185c8894b)) (q (w 0x3435886430b5a 0x1254249863a8977 0x13142528644898b 0xb7e16f8332894b) (w 0x16641898151055a 0x13a605d8508898b 0x18b4291c4610d3d 0x161e19785a28aff))))) (q (q (q (q (w 0x16ee31787ad0c2d 0x174204bc08b012d 0x12542dd45c5816e 0x8722ddc62f0c2e) (w 0x340c4421d801a 0x86e006821a8313 0x7e20fdc00d03f5 0x340fa41f9801a)) (q (w 0x1766006874e83eb 0x1dc21f8c00d07e1 0x342af45df801a 0x1e00680068abf) (w 0x1ce22a8c00d0aa1 0x340e345ef801a 0x260068008838f 0x89a005c00d0015))) (q (q (w 0x341444227801a 0x14b6006852c8513 0x80a2b6c00d0ad9 0x343284203801a) (w 0xc1e00683068be3 0x17da006c00d0495 0x13c2125c5af016e 0x5600a85990d8e)) (q (w 0x1b142d181390b1d 0x35c36384cc8c1f 0x18ce00385548c53 0x16b22ddc5bb0c59) (w 0x2c284463f8ed6 0x99c05582ac8ca3 0xc8418f84810112 0x1b6435e83130126)))) (q (q (q (w 0x226233855b0ab2 0x2ae2d6838b0722 0x8a40d681f30491 0x163c2c3860f0936) (w 0x7720d6c5970b5e 0xb7c1d342298462 0x82c35e831f04ce 0x119c2ad85590db2)) (q (w 0x5fc0a9420b8626 0xa0c00082ff09ae 0x154c1ee822507de 0x1a5a0bfc3dd0a7e) (w 0x190c326848d0936 0xc8403e817f0862 0x156436c844f0126 0x119c1ee83130ab6))) (q (q (w 0x82c155836303a2 0x2ac0d686b10712 0x1fe06c807e80fb 0x2242cb87af0b45) (w 0xe7c1d183950712 0x18b203ec6b100fa 0x254316408983c6 0x1f404485ac8127)) (q (w 0x185c0f1859680fb 0x18bc0f185ae8113 0x3660de81f48157 0x88c24d824d0492) (w 0x1f20d6c14502ff 0x21c3cf420b8bea 0xb7e37f87168557 0xbfe066832d0495)))))) (q (q (q (q (q (w 0x21c2a782df0cdd 0xb7e3cf86150626 0xe541c487af0d2d 0x52c16f43638416) (w 0xe5403e83630d32 0xf741f3407d8416 0x1f603e86428417 0x16b40b280910ef5)) (q (w 0x1bec02080870d3e 0x16b2048c07d0626 0x2431940938126 0x70c10e41658016) (w 0x24a16fc249049e 0x17d2048c79f0122 0x188a1b1c091072a 0x12ea1c8c3890f5e))) (q (q (w 0xd8c1c88099019a 0x1ac4048807d0a46 0x118404440918f3e 0xd8e03e80910c7a) (w 0x17121c8c3950b89 0x18c42a786350696 0x1bdc2ac86bd0c76 0x118430b80990b72)) (q (w 0x156c18986d9063e 0x17f431e808708ce 0xd8c03e80910722 0xe2423c407d8f3e) (w 0x17c4122409180fa 0x117405543638436 0x17c2055c07d0122 0x17c412643a783ee)))) (q (q (q (w 0xb7c10281f7043a 0xb2421f42df892a 0x4ce09986dc8593 0x8642f843e785be) (w 0x15aa227c24f0492 0x113c0fb855f0be2 0x1a64246c14b0903 0x185417fc2ff094a)) (q (w 0x24603e80ab0122 0x1f4048845d0111 0x2ae11981888113 0x8ce04480910721) (w 0x14b21c8c4590bd1 0x106c37b8391041a 0x117430b80990b72 0x10ea106c389010e))) (q (q (w 0x1e7a1c8c3d705d2 0x12940448645041a 0x1f6048823300fa 0x7ac0ee810b0195) (w 0x2542e740898312 0x8d425440918b1e 0x32e03e83bf08ca 0x784106c0b70b9d)) (q (w 0x1ddc2c74233872a 0x1f41ca838903ca 0x92c1ca85f50196 0x32e03e81e5065a) (w 0x1942125c1e10c5d 0x1f220dc0070012 0x7842ca44a583ca 0x7942ca44a983ca))))) (q (q (q (q (w 0x5618980148977 0x5c428481f90d69 0x8c40ee80c50182 0x6d4157843a83f3) (w 0x7640cd800d00d2 0x2c428481630052 0x153c05d8149027e 0x97438682ab00aa)) (q (w 0x12942d6874b0c26 0x1ac41c4831307be 0x3629180cb0d2e 0x153c2f1834b0cd9) (w 0x16b42e4813f016e 0xc7c04380950132 0x156436c86bd0642 0x34233862d0ab6))) (q (q (w 0x32c309865d0d2e 0x32e22e800d8626 0x66e37c84770b81 0xa8426282f30591) (w 0x9d4141859d009a 0x30419986c70a4e 0x8c42478431018a 0x1041ae80910b2a)) (q (w 0xe24232832d063a 0x1e7c1c58395077e 0x158410485590d7a 0x156c36c831f04ba) (w 0x794119831308ce 0x6d628785f28123 0x7bc2b4815504ad 0x8dc162842707c2)))) (q (q (q (w 0x22c0dc84430882 0x4fc0a485b70af6 0x12a40668599021e 0x159427585590f3e) (w 0x1b6418f85610412 0xe8c18984670ab6 0x17b421882cb073e 0x122c115818b0422)) (q (w 0x1f404886230926 0x360658389001a 0x18741ef825f0029 0xe7c006854f0e36) (w 0x17ec31182cb0746 0x32c04884a9019a 0x156435e879f010e 0x119c2ad86d9063e))) (q (q (w 0x1f40f0831300fa 0x3603e80cb0496 0x11742f181f90b91 0x341b783950082) (w 0x64c0ec4015883a 0x190a03ec15f0092 0x104c22e87af03ca 0x10c43b383f68117)) (q (w 0x2460b681db02e6 0x2c4115807d0a11 0x15fc05d809103ba 0x294274407d8626) (w 0x22c22e807d013a 0x561c480150082 0x16ec0f280b70b29 0x541c483950b9e))))))))) (q (q (q (q (q (q (q (q (w 0x3b4035810280fb 0xbcc2ff406b812e 0xc8c38d835507a6 0x134c36c820900d6) (w 0xc4c2b2855b0ac2 0x16dc087861906ce 0x119c0a4857b027e 0x11641d184930712)) (q (w 0xe442f6406b8c5a 0x22e249848b045e 0x10c410884bb00d6 0xb2c24985ed0916) (w 0x1f4311862d0b76 0x341b38389002a 0x1ae0f185a2802b 0x165a03ec1e10c75))) (q (q (w 0x163c3bb849503c2 0xe541c481e30b5a 0x1ae00a806b002a 0x246099812f0ba1) (w 0x2442fa82270b89 0x17241f385b88123 0xdbc0f080910b6a 0x540358395001a)) (q (w 0xe2423c807c80d7 0x1ae0358697002a 0x7842d684790b2d 0x1f600a838903c6) (w 0x2462da82030bf9 0x25e0a5813f0b71 0xc4c02480a10c51 0x156435e8507077e)))) (q (q (q (w 0x25c048817f08ce 0x2443d785b88123 0x784035807d0712 0xc0c21d4091802a) (w 0x133431a809787a6 0x159a04ec14b077e 0x11fc04e828f036a 0x122c218822f08b2)) (q (w 0xc4c3218493090e 0x5404c83670712 0x1ac0a5800d0122 0x24600a81e100fa) (w 0x11fa04ec7af0c85 0x10c426684590a82 0x124c23c85ed07aa 0xd9c1c48313013a))) (q (q (w 0x5403e806b077e 0x540f08091001a 0x514103844e801b 0x1ae1d382be802b) (w 0x342d781e3083d 0x24617f864480fb 0x92c006845d0d61 0x1ac430a807d0122)) (q (w 0x222006c759001a 0x88c12381bd0386 0x22609e822680fb 0xf3c150802f0519) (w 0x73403f40918762 0x276185841a80ff 0x1d62052c2190311 0xd8a065c00d0726))))) (q (q (q (q (w 0x70c07d80df81be 0x1e740f940ed848a 0x10cc1a883f68207 0x88423385590a7e) (w 0xe9422e85e30d3e 0x4be1ba8461001a 0x128409c806b089d 0x185c31685cf00d7)) (q (w 0x32c020812f0c46 0x32e3ac800d074a 0x52097c16d041d 0xe9410640158942) (w 0x93c0e1821a8267 0x17c42ef41558eae 0x12840aa820503ee 0x29610f80a482e7))) (q (q (w 0xeea0bfc26505ad 0xfda0c9c0cb03ca 0x117431f41b58866 0x64c066800d08fa) (w 0x1b641ee82b48327 0x4cc00641bd8a6e 0x64c06584bb0326 0x4ce22284828197)) (q (w 0x784065c0cb0eb1 0x736031816a8327 0x7be2d6806b0b2d 0x144437781e10ba1) (w 0xd9c05b85e30f52 0xe941c983890196 0x1e5c2e941f3801a 0x21c04c819b0a9e)))) (q (q (q (w 0xc4c0f980b70f3e 0x341d283930196 0x341d28393065e 0x32e0f180ca8337) (w 0x163a0f9c1e30a4d 0x64c06585a303de 0x66c00683a50726 0x32e0fd80fe801b)) (q (w 0x363ac800d0081 0x3fe2d680150b19 0x64e0a984d509c9 0x105c23384f50ab1) (w 0x105c3a6419b8832 0x117435241f98832 0x199a0fdc00d0c4e 0x1a4409f854f0336))) (q (q (w 0x2dc2ee419b8b86 0x2642d3819b072a 0x7ec3068087012a 0x124c1e9419b801a) (w 0x10fc1d282f30d52 0x10541aa80b70bba 0x1772101c389082e 0xe4c1ca86a90452)) (q (w 0x80c0f185a6841b 0x1e7c1b3820d0d22 0x14fc0fc86a50336 0x119c2ac85610412) (w 0x343d4866703f6 0x4fc045400d8eb2 0x3642ec419b86fe 0x7e609e80d9889e)))))) (q (q (q (q (q (w 0x7ee07c84570c55 0x1b4c3634203801a 0x8661a986d4841b 0x86e1f582d90051) (w 0x1422114c5050885 0x2ec058823188a2 0x92e08d87b88467 0xdcc133805b0649)) (q (w 0x93e1c4876e80b7 0xe2429f878f091d 0x99605281dc84af 0x14ca0e5c1cb0d6d) (w 0x92a155c6b70d92 0x10cc3a8424b872a 0xb160a08244857f 0x1102164c43d0521))) (q (q (w 0x11142fc42cb831a 0x16dc103861685af 0xbfe0a280d885b3 0x16aa185c3590da9) (w 0x34356431f83be 0x4fc3048232864b 0xd5c04c85c9065f 0x72e10981ca8667)) (q (w 0xcb405b85e301b6 0xb9414640db8d62 0x139a152c2a50552 0x16b2154c3a10502) (w 0x80c06d834b83be 0x80a06dc325092e 0x2dc2f0435183be 0x2ec13782a486bb)))) (q (q (q (w 0xd8e02a840b059e 0x19b42c5813b0e6d 0x14a41e482fb0602 0x1adc2e486bd0142) (w 0x13a41ca811b0dbe 0xc4c05b80b10bc6 0x9ec27e87228237 0x80a1bac31305f6)) (q (w 0xc9406d86970236 0x1e4427b86b681b7 0x54425782a7033a 0x46e1b6808d0136) (w 0x36e06d83510b59 0x3b6076810d01f5 0x70c12180df01f9 0x7d40b8801a81bf))) (q (q (w 0x7c06f40fb8486 0x7e07d80ed048a 0x36c006849d0d59 0x3b606d864281bf) (w 0x841b387290b15 0xd6407d866d0a4a 0x178c30480a108da 0xe4c05880b709d2)) (q (w 0x14a428f85c9027a 0x1adc28c86bd0db2 0xc9407682030626 0x36c36183930b5a) (w 0x127a07dc0df001a 0x150c13d8475088a 0xc4c219839301fb 0x4c400f8508821b))))) (q (q (q (q (w 0x7e06282210182 0x1ec1ef81cd02f9 0x162c27881c90282 0xc400882f305ee) (w 0x45406883c90a66 0x103400f85e30e7e 0x14a433685c90646 0xdb41b484cb0db2)) (q (w 0x1af4086836706de 0x1adc35f85210a32 0x3340e88313065a 0x1b0c1c9865d012a) (w 0x80c19280ed01f6 0x7e06f800d01b6 0x147c1b781210e25 0x31605b85aa8183))) (q (q (w 0x14fc2f3842f0d61 0xccc191850d0db2 0x19b413d870d0626 0x102434f83dd0432) (w 0x80c2d6835708de 0x17ca06dc325003e 0xb242e640df8866 0x1c941ee827b0be6)) (q (w 0xc8c28685130a7e 0x86434f870d0cda 0x190a076c31308a6 0x80c06d80fb83be) (w 0x114c1ba869e81b7 0xc2c33680db0d2e 0x77c00f83250b5a 0x192206dc2030c86)))) (q (q (q (w 0x5c41f4410d82b6 0x4c63ae87ad0e5a 0x102434f820d01bd 0x37e33683130f56) (w 0x9ec25881f90b91 0x37c34b830b0cda 0x7c10185ad0616 0x3b206fc32501b6)) (q (w 0x37c192801f012a 0xaac2c540ed8406 0x172406c810f0282 0x1a5c1c983130182) (w 0x7c10180df01da 0x4c435840d981b6 0x7e00f80db01b2 0x36614182810ea9))) (q (q (w 0x2dc2f083a50395 0x1284357864101b7 0x31206fc00d0926 0x8d425340c5801a) (w 0x4f439e40ed88fa 0x1b7c2e380ed0c82 0xc4c1c980c50bc2 0x16ac06f835b0d2a)) (q (w 0x31618e832d001a 0x17841ca84b90545 0x31436182fb016e 0x16ac18980df0d2a) (w 0x7c101800d0cd6 0x36e00680da818b 0x7c00684a10c82 0xa0c0d4819281bf))))))) (q (q (q (q (q (q (w 0x1b8410782a9073a 0xf7421981bd085e 0x14742a285190626 0x196435b85010aea) (w 0x1a54006839301db 0xd8a06fc00d01be 0x5e2098c355065a 0x15d41678167025e)) (q (w 0x1adc28e85010a8a 0x1a541c9840b00aa 0x37c34e800d0262 0x17c06540df801a) (w 0x162409d870b037e 0x14a415182f30602 0x92c35b83670d7a 0x171c05083950626))) (q (q (w 0xb3c2f083950dbe 0x80c065c313016e 0x124c34a800d003e 0x7c06f86c30d5e) (w 0x342d580c5001a 0x12841c98694818b 0x7c0ef86410d86 0x37e10180c5001a)) (q (w 0x1284097c1df0c81 0x314006801f0d2a 0xd4406241318406 0x54407686c282a3) (w 0x12b2076c00d01be 0x4542c485e10392 0x13c20a8c10f0252 0xf2400882fb05ee)))) (q (q (q (w 0x14a4191815101a2 0x146435e84cb0db2 0x1adc1b683690a42 0x77c32082070d7e) (w 0x3042e380950cb2 0x37c09880ed0626 0x3400f8203018a 0x3060ea81fc8023)) (q (w 0x1992062c3a506b9 0xdfc09f83d50182 0x7c10180990b8e 0x1a541c485ab0022) (w 0x3406240c1801a 0x171c1bf808a818b 0x1abc05b85e10222 0x3400f810f018a))) (q (q (w 0x199404b408b8712 0xc8413183670cd6 0x122c11785ed0646 0x76c0ba40978d2a) (w 0x37c0b082ce81bf 0x6dc0dc8589009e 0x25c28a84eb046e 0x8ac0cd85c703e2)) (q (w 0x314357848b0422 0x7c10183130116 0x1a541c485ab0022 0x155a045c0c1001a) (w 0xf541ec837705d2 0x1a54335866506fa 0xb7c3a385e0812f 0x16ac320814b02e6))))) (q (q (q (q (w 0x3400f86950116 0xe4c3bb86ae8117 0x441ca85e10183 0x22e045800d0712) (w 0xd8415d81d5058d 0x17841098117020e 0x12ac260803d016e 0xa4414b827d04ee)) (q (w 0x1b6429b87250e2e 0x148428c851d09a6 0x196418986af0d6e 0xbcc04d808d0116) (w 0xf54332826307ae 0x171c09f801f06fe 0x1a542d582030132 0x7c0cd800d0022))) (q (q (w 0x1a5410180990b8e 0x5ba01ec00d0b56 0x15d428c83130266 0x84c13186b70a02) (w 0x153c33580b70bc2 0x171c09f80870d5e 0x3434a82030132 0x2c403382ce811b)) (q (w 0xeac2ab813f06fe 0xf404683b30762 0x80c04380990b8e 0x1a5404585ab003e) (w 0x36c357403d801a 0x145c04b4067801a 0x171c08882110bda 0x122c01285e10336)))) (q (q (q (w 0x1a54033801f0022 0x21e00685ab0116 0x16c036870709a1 0x62c04381490b12) (w 0x84411581f10222 0xc4c0cd848b0b8e 0x178400886590406 0xf4033801f004a)) (q (w 0x3434a85ab0116 0x19ac332837c804b 0x194191405b8d2a 0x1b6189826300cb) (w 0x242032c31300c9 0x16c02a806504ba 0x155c036866b0cca 0xcb401283b10756))) (q (q (w 0xf40338011003e 0x342d5808b0d2a 0x942468640804b 0x1a542d58011003e) (w 0x32c1ad4025801a 0xefc196831d0e7a 0x80c04c85c7003e 0xac148403d801a)) (q (w 0x1c5c17e811b052e 0x19aa015c31304c6 0x1c94015805b8196 0x1adc28c851d0db2) (w 0x4ec2c4801f0cb2 0x3410180990b8e 0x1b402d402b807a 0xac00f8203001a)))))) (q (q (q (q (q (w 0x162432785e08057 0x1c0410381c902aa 0x14a428f85c7027a 0x1adc28c86bd0db2) (w 0x80c01586410626 0x342d58011003e 0x1a72012c0250116 0x7c012802b88b2)) (q (w 0xe240604025801a 0x80c0ef8024807b 0xe9423c86ae80b7 0x10941f240658712) (w 0x137c0ad81d70896 0x41410a821701de 0x4156806f0212 0x3440198037096a))) (q (q (w 0x134c25e807f0a6e 0xdac29085190996 0xc4c35f86b706e6 0x171c10180950cb2) (w 0x43c2b68589002a 0x19401280110902 0x16c320806b0bc2 0x157a000c00d003e)) (q (w 0x4357807d0a36 0x120401280cd065a 0x34008805b0c82 0xec05a4001803e) (w 0x3441918033006e 0x1464265807f0db2 0x1afc35b83730a42 0x80c00080950626)))) (q (q (q (w 0x542e380250cb2 0x1204087856d0b12 0x1ac2f080650022 0x3400f805b0c82) (w 0x1782000c00d0d2a 0x162200ac395007a 0x120408781410556 0x1f0c2e34033802a)) (q (w 0x404a80150066 0x44012805b0c82 0x600f8203001a 0x460008451003d) (w 0xf2200ac43301f9 0x122a00fc43f0a0a 0x71a012c48905de 0x4dc2a8824d03ee))) (q (q (w 0x9440bf40338442 0x10e421b82d6806f 0xf617084850906 0x1a72000c0010c21) (w 0x1a84000405b8806 0x1960d8843a8003 0x114400083f50055 0x14fc07a820e8003)) (q (w 0x19e1fd800c8057 0x5042db40018002 0x1be08f85c080db 0x1e6203ec22d0155) (w 0x284394407f804a 0x22e2018260810f 0x1db2046c2550af9 0xe6c327409187f6))))) (q (q (q (q (w 0x2ae12980d8812f 0x5205ac3fd0a85 0xfd4008401587fa 0x35c19482a08183) (w 0x494095858c818b 0x36611483c88197 0x1632012c2230049 0x9242bb82070246)) (q (w 0xce08782210066 0x16342bb82070aa1 0xcc2c781130232 0x6640b54033821e) (w 0x4ba06dc1770036 0x12a431540df83c6 0x3be0a0855081db 0x1da07ec1e30cf5))) (q (q (w 0x1bca00ec023003a 0x654216410583c2 0x42610082d8820f 0x52088c3bd0e75) (w 0x44200ac0b5088e 0xdc41e040b581ea 0x85c242411185f2 0x119c05a8558822f)) (q (w 0x46e1ff859c816b 0x1d9201ec6fd0079 0x1174313411f85f6 0x169c22886a103c6) (w 0x48e3528685017e 0x39202ec2cd00b9 0x42c04281e901ee 0x664041802881ef)))) (q (q (q (w 0xa6c12d8183033e 0xcdc2c9842d0532 0x42c07b847b08b2 0x4961b28083810a) (w 0x4344810b06c9 0x11441bb83d50dca 0x167c0f28636825f 0x1682098c00108b6)) (q (w 0xf52099c63903ca 0x4ca085c3770216 0x4bc098810b06ca 0xddc1ea8139026a) (w 0xf4c15981248217 0x1882097c37707aa 0x4bc000845d03c2 0xefc09786f48263))) (q (q (w 0x1882097c37707aa 0x42d0845d03c6 0xf4c04183d4826b 0x4c4097813506ca) (w 0x20e1bb80010566 0xc3a097c5930515 0xf4c15982b90292 0x4c6041837707aa)) (q (w 0x4d615c812f066d 0x10b2099c0010265 0x39423d818308b2 0xd9407bc08501ee) (w 0xc3c0a681430266 0xacc15c80830262 0x42c1bb83d507a6 0x4d422886888107)))))))) (q (q (q (q (q (q (q (w 0x1a22085c0830002 0xacc0858451024a 0x41bb83d307aa 0x78c2cf40838106) (w 0x11740f1861e8217 0xf541df81050b3e 0xddc22d86e50dd2 0x1cc03a40838106)) (q (w 0x1c6c261862480eb 0xa406482bc820b 0x1a422c827102d2 0x21415980e50306) (w 0x15b422e805900ae 0xd0419c834506ca 0x128424083a90106 0x87c00180748053))) (q (q (w 0x18c0e380ad0032 0xc3c2028107085a 0x81c2d480e308b2 0xae4063802901c2) (w 0xd141b2845d0566 0xf5c04183410672 0xa61d483770942 0xa409c814501ed)) (q (w 0xddc15984a106ca 0x187c00086208053 0x16840f1868880af 0x4085867a80b3) (w 0x114422d805700b2 0x52c014806988ba 0x8ec3c9855e80eb 0x1a2400086e48107)))) (q (q (q (w 0x2b6000837a810b 0x181a070c3ab0f59 0x1d401484a10902 0xa424080ac8053) (w 0x3f2014c4a100ea 0x167c22e86e708a2 0x7ac2f8407588b6 0x5c0d040ad848e)) (q (w 0x38e19b825b02c2 0x3962ab81e302c9 0x19ac07bc2630ec5 0x4140f1869d0b12) (w 0x132436c85370e4a 0xadc02680d1098e 0x5d41f9803101ca 0x1084215819901b6))) (q (q (w 0x43c2b684510052 0x128417f87190902 0xf4407140d188b2 0x76c068847b079a) (w 0x120405680a5047a 0x128417f80c301ce 0x1ae064802900d6 0x1aa056c2630ef9)) (q (w 0x1284240845d0106 0x9040f5406b80ea 0x1692068c23d0be2 0x134214859d01ee) (w 0x5d41f981a10062 0x1bb40b0801b002e 0x2940ed801b07e6 0x15dc22885ab048e))))) (q (q (q (q (w 0x120407380d10ada 0x30c06485270942 0x3ac11a81ef00ea 0x20c014806b01fe) (w 0x5e03484a10902 0x1204020401b8082 0x6e00d814b0942 0xa63c280010a05)) (q (w 0x102034c40b0081 0x14430e406b82ea 0x3431c40518af6 0x20e17c861a80eb) (w 0x175200ac3930029 0x114433e40d1816e 0x422d867281b7 0xedc1da816481c7))) (q (q (w 0x15e22d805681cb 0xa42075c34507b1 0xa2a07bc2dd04f2 0xebc07540fd85ca) (w 0x13840dd40eb8936 0x1e0c1e040ff8302 0xfbc0e783ec820b 0x4962518218820f)) (q (w 0xa82098c343066d 0x1422099c3370b22 0x2fc0f9413588ba 0x41a09ac1350aaa) (w 0x155a09bc4e509c6 0xadc15e81350462 0x1b5402041358562 0x4fe24c8139868e)))) (q (q (q (w 0x14220a1c45b0a11 0xaf409a81430052 0x164a014c2b70562 0x52c3664143875a) (w 0x188422e868a8293 0x2ec285415183c2 0x7040fa41558162 0x586168831082b7)) (q (w 0xe120b4c0bf0d15 0x1a0b5c2af0572 0x1020b7c289050e 0x1d0424441738092) (w 0x2f4059855482eb 0x2f605c85ce8167 0x12cc3c484710e75 0x4da0bbc4f309c6))) (q (q (w 0x173a09bc5cb05c6 0x6061cd817f818e 0x16520c1c39b0179 0x3f41ec40bd817a) (w 0xd0c1d681430262 0x4c62c982ea81fb 0x18120a1c27f0525 0x62e2128091031a)) (q (w 0x14ac14b80cf0785 0x4c424340cf89f2 0x1941234131866e 0x44c2db40658912) (w 0x41e0bb8106831b 0x56e2ec815b0aa1 0x12ba097c12f0f29 0xfc20bbc039006a)))))) (q (q (q (q (q (w 0x185c2bd85cf0212 0x4ac09481150242 0x4a408c80bc8327 0x173c0638056817b) (w 0x66605f84a8832b 0x66e37183fb0c55 0x1b8c315819900ad 0x6763c6862e8333)) (q (w 0x1020cfc3890736 0x44c13441a180a6 0x6c601684dc8353 0x185a0dcc0a10165) (w 0x4da0ddc1990036 0x1b400e41bd8a92 0x11c30f82a10e56 0x14cc1b3857b0656))) (q (q (w 0x119c2b18531078a 0xcdc01482e705e2 0x66c06480c30302 0x6ec31181990c2e) (w 0x59432b862f02de 0x76371862b00ae 0x740dd81930c45 0x9ac178833680db)) (q (w 0xc14150845b04e6 0x44c2bd80510b6e 0x165405c85cf0232 0x5940b7801d00da) (w 0x188c22c828f00ae 0x21c059401d8376 0x15ec2db810906f2 0x66408780bd0226)))) (q (q (q (w 0x173c02b81bb0c46 0x4f40dc85e880a3 0x15c2db810906f2 0x60c317406d8c2e) (w 0x8e40ce40878f2a 0x189402b8389010e 0xae40dd862308b2 0x2ce05c8056810f)) (q (w 0x8e431780e50f19 0x1b402882688173 0x156429f80870166 0x1ba40cc819b08ce) (w 0x6ec3118459003a 0x3ba028c6e30c56 0x9a42bd85b70212 0x185c08a839b012e))) (q (q (w 0x14c402885950332 0x1e5431784670ac6 0x74374819b00ae 0x1b8c31581bb0c46) (w 0x2e2028c05702fe 0x7415c80510ece 0x66c371862b00ae 0xf1200ec4590c4a)) (q (w 0x11ec1b38383031a 0x8741c482050856 0x194c244878d0b9e 0x8e4112862f0862) (w 0x15642b1853f0a62 0x18940cd827508ce 0xabc0cc861708b2 0x18ac0dd862300ae))))) (q (q (q (q (w 0x45429940518dc6 0x15402985950af6 0xb4c14f82a10822 0x4241c182d508f6) (w 0x6640cf81a90b6e 0x158c2988051055e 0x187c22c819b08ce 0x6ec311801d08b6)) (q (w 0x11ea028c6e30c56 0x10841b3836f0212 0xbdc1cb82db0782 0x18bc2178433020e) (w 0xf7402885cf0ca6 0xa3c19686270c32 0x14fc16181990c2e 0x158c298855901ea))) (q (q (w 0x66c23385610412 0x116c30f84590c4a 0x6ec3118057003a 0x1cba00ec6e30c56) (w 0x187c0d485b70212 0xd9c1368023004e 0x165408a83c50266 0x30c01480bf008e)) (q (w 0x8e404b857b0192 0x15642b1853f0a62 0x18940cd805708ce 0xe6c371862b08b2) (w 0x185c00e84950c5e 0x6540dd86230332 0x68c23980fe803b 0xbdc20381290886)))) (q (q (q (w 0xfbc0418107037a 0x194c31784330316 0xa3c19686270c32 0xcec30f81990c2e) (w 0xf7402b83490b2a 0x3d429f855b0a6e 0x8242b185310ab2 0x6ec31184670ac2)) (q (w 0x18ac22c86250336 0xf12011c01d0dc6 0x394102842b0bd6 0x1f04243821d0712) (w 0x10c4219862f092a 0x173c08a838f026e 0x158c29f85310046 0x18641ee84670ab2))) (q (q (w 0x66c147832d0c4e 0x66430b84590c4a 0xcec30f81bb0c46 0x15c00e83490b2a) (w 0x18b200ec6e30c56 0xe6c2dd402380ae 0x13c02040478712 0x1461cd86ba809f)) (q (w 0x19d2029c1f50489 0x2a401440578e62 0x32409a406d813e 0x5c31640838186) (w 0x21200bc6230082 0x1254012408788a2 0x1760c8805c804b 0x3aa04fc0bf02a9))))))) (q (q (q (q (q (q (w 0xedc3d940b38296 0xf63bc803c8173 0x1ec03b81af00e5 0x1de1ff866c80e7) (w 0x1ef2003c0070051 0x2f61808119072a 0x162c321814d089d 0x75c2bc81df03da)) (q (w 0x14ec22684bd09fe 0x254105855d0a7a 0xec393857881cb 0x162c0a680fa81d7) (w 0x3be04a810f01d6 0xbb41ed83a90139 0xc4c1b3868b07aa 0x50a04ec54b064e))) (q (q (w 0x3dc272808d02ee 0x1ca07bc315062e 0x1d0c183841b00c2 0x1a2c07e828b018e) (w 0x2b421180f70d8e 0x1af429f87250a72 0x11404e850d0a26 0x11a4235865d0d4a)) (q (w 0x3bc04a869f07ba 0x103433684530e1a 0x115c22a867d07e6 0xbfc2e440458006) (w 0x3ac093811d0c86 0x11a41f980450b16 0x115c04a84530e1a 0x115433e840d0cda)))) (q (q (q (w 0x1860618134808b 0x12fc02280830d15 0x1c34072815d012a 0xfcc234840d0cda) (w 0x114c34f84550cfa 0x2fc2d6404588ae 0x1a2a022c045013b 0x1a941f980450022)) (q (w 0xcba022c4550cfa 0x26404985c906ae 0x19f422b846501f2 0x8ca049c61308aa) (w 0xd2c1ab80d70092 0x1274237404988ae 0x12fc34583430092 0x1c343368045077e))) (q (q (w 0x12622a867d08a6 0xd0c04cc4bf0d15 0x19f4229870d0cda 0x26433e40e588aa) (w 0x3bc04e40998cda 0x26422a867d08ae 0x19b438683f90092 0x115433e84530d3e)) (q (w 0x190c0ef84568093 0x3be309809d024a 0x114c34f86a50181 0x3bc34584550cfa) (w 0x12604986130092 0x142401380bf0549 0x34c04080af005e 0x1c3405f8098804f))))) (q (q (q (q (w 0x114c2d68357004e 0x184c02284550cfa 0x1272013c0490126 0x394017c46f03be) (w 0x1260228457077e 0x9c0248353005d 0x184c0228457077e 0x14dc36b40278126)) (q (w 0x114c34f402f8db2 0x19c356404587ea 0x20606a82a48093 0x42049c22302e9) (w 0x12402286130d4a 0x1160b4877f0023 0x1c7a024c0a301ad 0x38204cc2f504f2))) (q (q (w 0x1b8c07640a38936 0x19c31040af817e 0x2be371862b015e 0x2be05786e90c59) (w 0x8a060c0bf0045 0x4543d040d3865a 0x7430e80bf0b2a 0x34c310862d008e)) (q (w 0x5fc371862b015e 0x2bc30b80170046 0x56c04940178182 0x1e3200ec49b035a) (w 0x63c07f40238572 0x19f2023c43f0886 0xafc39d409386de 0x1a2c008867c815f)))) (q (q (q (w 0x8e1da80228183 0x34e0c4822303d5 0x19fa06ac38904d1 0xc6c05540d780ce) (w 0x38623180168157 0x16b2072c4630181 0x31c2c740ed808a 0x38e071868081df)) (q (w 0x1a5a07bc1670081 0x51400e40f9804e 0x16f400085be803b 0x2c004800681fb) (w 0x26045808c800f 0x9a005c309000d 0x9b4152402788a2 0x3fe0ff80168117))) (q (q (w 0xf92083c4470add 0x4ba084c4250596 0x1c7208ec2b9076a 0x69c221412585f6) (w 0x2e405941298872 0x4be0af80168173 0x5a099c1d9002d 0x117400b40a98152)) (q (w 0x4de2308016826b 0x5a0a1c163002d 0x1dfc00b41458ebe 0x40e0818016829b) (w 0x5a036c06d002d 0x3b400b4045808a 0x5e072801681db 0x100401e82b50219)))))) (q (q (q (w 0x1ae42ad85370db2 0x10e421b8483088a 0xf62ac80f5090a 0x1a2a072c01b0181) (w 0x1752086c6810036 0x2a0aac45b0002 0x78c2d6400b8606 0x6000801082bb)) (q (w 0xabc15c838705d9 0x2cc16881488023 0x43431c40b3875e 0x1a2a0afc3bf0293) (w 0x21c345416388a2 0x26413f8008810f 0x2613187210e2e 0xae4159830d00e5))) (w 0x28405b805f01d2 0x27c09d80050006 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,554663635899333946507105730646),(3,14631420108),(4,484618584835430170940648304816073677733892),(5,123709689569481),(6,66527433515093),(8,633901470742758149637293736092),(10,69825498636361),(11,16913186868),(13,16980385985),(14,140202833617053),(15,33249445004549917436936224),(16,12986944728737324982289),(17,140754602909911),(18,140204712779969),(19,2040033),(20,9798992004),(21,1860056472072470566),(23,126034354072502719557697556),(25,77380587377115861690359832),(27,262470492295739760873408970758),(30,34438048591643786614178307740748566665827698778143),(32,168),(33,4686017983608351088669),(34,16912687156),(35,7464199112992829002551229451452432),(36,7969952794534623781000),(37,3080313),(39,10268844169),(40,12987079838376688607257),(41,7121298993149788815517),(43,1693478818444943444),(44,1117010365533306933),(45,1117018059967373385),(46,1207024624592855044),(48,14429503620),(50,9445881496906921132220),(51,8120885333),(52,15638241481),(53,96768164659336),(54,86321663098932),(55,8264843959344669401113),(58,7896071221203576725568),(59,138551887863913),(60,62870636653085369849487502),(62,140200551743647),(63,140754602672302),(64,574468863176239737494884647046),(65,1761412),(66,139104865665144),(67,14362280022),(68,1148557006153687193),(69,574469468118841478306992275589),(70,32039670540121858879045636),(72,1657394489981763632),(73,1135023660840230941),(75,1585336894332592145),(78,16913195032),(79,10268737622),(81,140202833830081),(82,12953575596),(83,7969952794534355206277),(84,86321663090740),(85,32039855025579743263645700),(86,13134568226422340100169),(87,14094924830806664527942),(89,77077323008161509956657305),(90,572023680109625431),(92,77077323008161510090875033),(94,4464580493531110694929),(96,16913187028),(98,4624936624419614004798504805015688),(101,702645111263600673),(103,8437739915967185783375001517850649),(104,116558500888606),(105,9408708775685725192346),(106,67402079024009107466354717),(107,1144030862041358423),(108,33249297399070480161701920),(109,16711843924),(111,136352327180313),(112,1744948),(113,139103255052384),(114,123709421158593),(117,31434764840877488662020113),(118,16911859736),(119,118207700779032),(122,3383679),(123,15369281669),(124,16913473632),(125,138551350435865),(126,1139528367697264668),(127,106115556941876),(129,106115557040180),(130,29319919527918515213860884),(131,38387453493361539474415648),(132,111234309981779505667915821),(133,954846692007116853),(134,117660696969302),(136,1585320401457225757),(139,14093884489946221633567),(141,900803496478842904),(142,1148538315999994056),(143,1657383493724545097),(145,876630),(146,13023869743731403440196),(148,115465993148859566279753775),(151,95119098552372),(152,9445881505704557863112),(153,103365100077108),(154,2072628),(155,1876020),(156,140754200223945),(159,1148554808607187137),(161,92919806599220),(162,103363288014900),(164,117654187327552),(166,688180),(168,117655865049153),(169,161631296610310),(170,139098824826910),(171,1004369243867258912),(173,1153027618217631889),(174,138548666638389),(175,123709420126272),(176,1008927826593300624),(177,16711860310),(181,1135030266232430748),(185,10268778629),(194,7969898772232433369169),(195,1612356293946572838),(208,13490069641),(209,1657381842846081063),(213,7464199112388218563836118896836674),(216,3911029531088892821543),(217,16040575151),(218,1612358493708001318),(222,32705024239315615615452079588599606899447767253024),(243,1117003217701371920),(250,106115557081245),(253,983092),(260,3481969),(261,1603338648727093284),(269,623991905946860888497117528197),(275,140204712665248),(287,8301994206003068993669),(295,140200484135007),(299,124830999570429164743548966),(300,8560262138231931338884),(306,12953419942),(308,36573843403010710727557149),(322,1612344197774909478),(326,117661570228358),(352,66526762426441),(354,7121298999746992775313),(368,1720444882952609823),(396,188022998655063),(399,1116976278525190197),(415,1121515609998917656),(497,13134550210374361784388),(507,1612355194434920486),(521,10200973336),(538,196819158687817),(555,2039860),(572,140204712902849),(603,9924825742699498405954),(615,3547421),(620,3350823),(621,136353871233054),(630,227057674960990),(631,4686022487209388146720),(637,257520848090832965900827885576),(639,3514697),(645,963850593599782998),(664,3514721),(666,1860047126223577158),(667,3416421),(668,3481957),(671,3383655),(696,1612349146718314534),(697,102762421292397422382063641),(716,548888),(717,1720444883154198590),(729,140204713033921),(759,9445881489759759761553),(763,1144031963700273247),(768,15053020599039849799746),(769,12544240884268099248148),(773,12544222866020157857817),(803,109959686258755),(805,136899398737973),(807,1585320401456848913),(809,1148557007630377119),(862,3383639),(864,141304358969408),(865,141295700869184),(869,38387453493361538668937248),(872,1153061706769375391),(876,3416405),(877,29319919527918515347783700),(885,572012684321996838),(888,29319845709414273399390228),(897,7969714102104837128325),(898,711652310518341665),(901,62871559003799854209179781),(902,1135032463845400645),(904,12581147876616525348872),(906,1585320401322975264),(917,12986944728738130296861),(920,25233924197),(925,210015244730462),(930,140202833797313),(932,257515709381291294091886362632),(942,17114341542),(953,118210385412126),(960,3088743),(963,1144052854421200991),(966,140754602934478),(976,544988887534608416),(977,25233924169),(978,990909029500002437),(986,972865490711109768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x15ca02fc5390415 0x78431c4073811a 0x2661cd84da811b 0x102026c04d0081) (w 0xe6c17040a18392 0x4a40d1818681d3 0x156407a853f0866 0x6f2094c5610412)) (q (w 0x15642b1853f0a62 0x50c020413b8866 0xfe402f85128287 0x104a02fc60304c6) (w 0x16aa0b2c59703c2 0x5b4375416788a2 0x166c01e813482d3 0x1cc42ac80f501d2))) (q (q (w 0x16941cd85a70b32 0x167c2d7801b0b46 0x84422c845b02ce 0x16b4110858f0446) (w 0x2b61fc80ac807b 0x5041e5836f0b19 0x24c2e4416f821e 0x41e08386da8127)) (q (w 0x1020bac17d0081 0xfc020412f825e 0x34e07380d2807f 0x1752022c1350089) (w 0x102073c673072a 0x2ec01441038206 0xd5406283da82ef 0x5f622a80da818b)))) (q (q (q (w 0x1020bfc40d0081 0xd1405c417982f2 0x60609a80ec8173 0x1be065806f0b45) (w 0x1612065c1e502c9 0x168a095c5770256 0x49e0958127025a 0x56a059c3450165)) (q (w 0xfec05a412b8282 0x4b60e18040816b 0x1020adc1c50081 0x5c4020405580aa) (w 0x1060bd804082e3 0xa12029c0a500a5 0x5c40fa417b8f02 0x61e0f086428307))) (q (q (w 0x6262ba8547015d 0x62e07b826f0435 0xe001834f0115 0x5da045c173047d) (w 0xfc01441778f6a 0x22e058808b02ee 0x1ec0b8806300a5 0x167a029c0a100d6)) (q (w 0x962031c5ad08b6 0x29c0bb40038006 0x5de0718696814f 0x1aa0c6c1e30269) (w 0x6c31b415982b2 0x4c25b805c831f 0x4e07880f301ba 0x2e401180b3000d))))) (q (q (q (q (w 0xd340a5808a800f 0xfc0b9802880bb 0x22e0f18164807f 0xfec0f080750c6d) (w 0x32a03ac08b017e 0x19c0a880b3817e 0x2e409a86428173 0x4d433e407580ea)) (q (w 0x1d603a863703c2 0x19205cc435006d 0x88c24a8025040e 0x1940b7814e80cb) (w 0xbec0f185ad044e 0x32e08085630a62 0x37634b818d0b45 0x3c62d686530b1d))) (q (q (w 0x194079c0c70bc5 0x11e409080d48203 0x1e8a0a7c5e30b62 0x182c2e440cb8196) (w 0x4d4099870d00da 0x40c04181370286 0x53a0b7c0c90302 0x5bc06580f10202)) (q (w 0xfec3d1855b0db2 0x19b40c6859c8197 0x1d406e80c70196 0x4b406940cb817e) (w 0x103c099817500da 0x30c0a1814502e2 0x40c041875d026e 0x16b2061c0c908ca)))) (q (q (q (w 0x1c0f180d38036 0x31c06141018936 0x126c08080230187 0x42a011c0750196) (w 0x8e01180cb817e 0x1141af811d0185 0x40603a84650046 0x40401180a30185)) (q (w 0x4f4381402380ea 0xdbc08983ca8187 0x2dc2eb80c30b7e 0x2c405d803f0052) (w 0x14c403a846500b2 0x198c17d84670ac6 0x1a0401183fb001a 0x11941ad83fb001a))) (q (q (w 0x44c2de40598046 0x175407380c30f42 0x2c405d80b70052 0xbec14a80310ce6) (w 0x158c27f827b0ce6 0x19c408583ff08ce 0x11941ad80590cc2 0x1d4072802300ea)) (q (w 0x16cc00b40598046 0x1a0c2b880e78862 0x343ae813702da 0xfec23385590a7e) (w 0x40603a80590046 0x5b433a817b00ad 0x1984338875d026e 0x1d402c80230202)))))) (q (q (q (q (q (w 0x16613383e28047 0x4062f181150b59 0xb1208ec0670d01 0x60c02041458142) (w 0x53e05081a1028a 0x3520aec06502b9 0x16b424a84790066 0xce1fd81e30b1a)) (q (w 0x1d405f815d01ba 0x1caa06ac0750e8a 0x3f41138389021e 0x194019808908f2) (w 0x119c2b185310182 0xce03a80d5023a 0x20613780810315 0x35407283fb0065))) (q (q (w 0x95c2ac403380ea 0x1724080873104d2 0x2a434b80450d3e 0x50c0b683fb0266) (w 0x4d404181dd026e 0xcc1118103018e 0x11603a874500ea 0xfda044c033026d)) (q (w 0x88c0ee816d01ce 0x119c34185590a7e 0x11404483fb001a 0x32c019c0750066) (w 0x175405b810a808b 0x16040228671017a 0x19cc01183fb029e 0x11603a82230066)))) (q (q (q (w 0x2fc22c80810051 0x1a402a80b10176 0x20601180330216 0x2f42c080a10e15) (w 0x30c33885d5053a 0x11405f813d016e 0x8c02a867307f6 0xcc05880bb0052)) (q (w 0xc64055404580ea 0xe2408883350662 0x2fc338867d08f2 0x15642b186bd0a62) (w 0x16f41fd867708ce 0x2ec014800f008a 0xcc33980750162 0xa32007c0330216))) (q (q (w 0x52c05d80c50022 0x126c02a800706aa 0x42c051800b003a 0x8d4040800f031e) (w 0x1e01180750066 0xfdc21885b30cf9 0x5b402b85590a7e 0x1c09b86750eba)) (q (w 0x190a003c0750066 0x56c03c400b8446 0x121c03882e900fa 0x5d2007c78d0916) (w 0x46026806901ee 0x78c04e845b000d 0x29200ec00701c2 0x14c0a2807b032e))))) (q (q (q (q (w 0x31c2e940238142 0x11606385e48067 0x5142bb811901dd 0x59a01ec597007a) (w 0x6c2029c1df017e 0x4941e440578346 0x77c04e407185f6 0x114407c405380a6)) (q (w 0x14ac36c807280eb 0xf2413c827f0072 0xff417d807109f6 0x98c01d84fa8073) (w 0x1ce029864280e3 0x40203cc47d0f0d 0x1c3401c407b818e 0x5a201cc69f0cda))) (q (q (w 0x2840a780410422 0x6c40c440418342 0x85c212807d8056 0x7c294853108e6) (w 0xc0404b84ef0d96 0x31c2f180410b16 0xfd403d803902fe 0x19f41b684530d3e)) (q (w 0x48c2d684330126 0x31c03c4039865a 0x1cc22a80f90072 0xfd4075403988a2) (w 0x1ec34f866d0b16 0x4fc33e80950e1a 0x126422980930256 0x16b432184550d62)))) (q (q (q (w 0x1d401c805308a2 0x1060b6802a8073 0x624074810900ad 0xe6c21983dd0056) (w 0x504011405781ea 0xbcc180858903ce 0xbc02081588047 0x14ac29480310142)) (q (w 0x1c41e484fb0b12 0x1a7402d82fb04c6 0xc61fa8056805f 0x11cc21281a500f9) (w 0x36436585290a62 0x10cc1e484ef003e 0xbc335802307ea 0x45434e80950d42))) (q (q (w 0x116404c80c70bc2 0xdbc2e382070b56 0x190434a845b0cf6 0x171a00fc0530072) (w 0x1abc320836f00ca 0x1a5422d867b003e 0xe4356803900a6 0x8e00d86ac803f)) (q (w 0x7c029802f8c82 0x7e05f801f004e 0x7c2198099020d 0x16ac34a808f0242) (w 0x6cc03f40398cf6 0x1abc36185b30446 0x171c11a845b0072 0x111c27640398d5a))))))) (q (q (q (q (q (q (w 0xe6c02886db0a52 0x178408a8095003e 0x1943574041818e 0x16ac22d867b0082) (w 0x37c35680390d2a 0xc7c32080230b56 0x4540834023817e 0x114401140398736)) (q (w 0x97c10481aa8083 0x14bc1cb838d04c6 0xbec38a81070de2 0x1ec029c3fd0866) (w 0xbec32385ad012a 0xca02bc33d0cfa 0x167404a84330072 0x7c19e867d00ae))) (q (q (w 0x114c2d240338046 0xce020803280af 0xd613f80350e91 0x8c1a180330d2d) (w 0xd405c40338082 0xc842248315062e 0x14ac29486d90a7e 0x25435487150de2)) (q (w 0x11202dc2fb07fa 0x19bc33f805b022a 0x7c01985af0d32 0xce0118343067a) (w 0x402022c711064d 0x1722032c4990da2 0xe640e9812b0026 0x17c2c580ad00b2)))) (q (q (q (w 0x133c29c80cf07ba 0x144c36c80f30076 0x98c30180450a2a 0x114c32e869f0806) (w 0xcb409182fb0932 0x77c011801f0c86 0x45403287728027 0xcc06d81df0026)) (q (w 0x4e0208023067a 0xcf4009809501b5 0x98c02b40138046 0xbec011801f0de2) (w 0x163410385ee8077 0x3c408c81130aee 0x3a022c491021e 0x1bc38281270772))) (q (q (w 0x43c24880450b2e 0x8c01d800f8b5a 0x2402b80228077 0xf2c29586d90a6e) (w 0xbec1fe85a7003e 0xcfc01d809b001e 0x8c1a1832d0026 0x10433640098066)) (q (w 0x1a5a004c009001f 0x8c1a1800908a2 0x254029805a8013 0x7c0be865d00f6) (w 0x11442d6802308a2 0x114c01140138046 0xdc08a80348067 0xc5418b85db086a))))) (q (q (q (q (w 0x41419086030892 0x14fc29586d901b6 0x14bc104811f0a52 0x19f201ac2fb0782) (w 0xfcc1c48035012a 0x1154368846f0262 0x24011801f0932 0x3ec01980410026)) (q (w 0x1042d640098082 0x3e2004c00f0012 0x2fc00480230082 0x31c01c85e28013) (w 0x1ac433e80950866 0x1a5c22884550b5a 0x7c011802708a2 0x192c3608138801f))) (q (q (w 0x2fc0118009001e 0x3e35680850013 0xfa009c34f0091 0x58a00fc0a70162) (w 0x5f2004c00f0012 0x26004800f0002 0x3a4023400f83c6 0x169c063858f012e)) (q (w 0x16840f0843301ea 0x14c410480150252 0xbec2ac85630ac2 0x46c2d185af08ce) (w 0x56004828f001e 0x18a011c1e10011 0x1c019c31d001e 0x19f200ac009002a)))) (q (q (q (w 0x34c0454035831e 0x240078015006f 0x1a3c00d869e802b 0xe61cd81168037) (w 0x524033845b0069 0x74337403581c6 0x1c33f403b8cc6 0x3c06385a08083)) (q (w 0x3c01b8008808b 0x167c1fd8268806f 0x168c1cd81130066 0x1634022858f006e) (w 0x3c2d0801d0b5e 0x4ec39840338012 0x81c22d803d0b3e 0x169c2cc83dd0b5a))) (q (q (w 0xf62d0801d0b5e 0x5b4048802b0a99 0xfac0bc81b70842 0x1a413780f70022) (w 0xe6c1fd803d0b4a 0x20c02680370b46 0x1142c781e10116 0x168400e85af0066)) (q (w 0x54007859d0012 0x5600080628023 0x2fc007c00f0022 0x4e09e80128023) (w 0x61a00ec01f001d 0xa00fc00908b6 0x14d2001c055069e 0x156413d82c1049e)))))) (q (q (q (q (q (w 0x19b4005800908ce 0x2422d80770d62 0x612005c01f046a 0xd9c0b583cb051a) (w 0x2c4014826d0f4a 0x5dc02a80130176 0xd3c00e810f00ba 0x119c2b18531001e)) (q (w 0x2400f800b08b6 0xa41f980028053 0x12001c00f0016 0x23400440058702) (w 0x43c0ab400b8006 0xec345822708f2 0x2c086868d0012 0x58415040298006))) (q (q (w 0x940b54033851a 0x1e9400e81470066 0xa41a7801304da 0x174058850b007e) (w 0xc346800b0176 0x2dc0074003801e 0x5dc1c980b48017 0x24007801f00ba)) (q (w 0x10c2df40138006 0x842c1804f000a 0x14c400585d70bee 0x57c0a484670ac6) (w 0x11f433183ff0046 0x24009868b0006 0x8240184005801e 0x14a429785310a6e)))) (q (q (q (w 0x1e941b383c70a56 0x17dc2c18301013e 0x52405b81470bae 0x1a0c08780230c72) (w 0x141a7845f003a 0xc23e80130d0a 0x1c06b4003801e 0x342002c0090006)) (q (w 0x1400180b5074a 0x16004800f00ce 0xb40a984d90c01 0xac01c804708e2) (w 0x10cc327873b015e 0x2c2eb85f701d2 0x14fc07a85310412 0x119c2ac85630ac2))) (q (q (w 0x1a3400780cd0b32 0x8c0a48685000e 0xfec0048003000a 0x4dc001c0110012) (w 0x2600180e0800b 0x115a005c0030265 0xc09a400f8006 0x4e00181fa8023)) (q (w 0x3b200ec0030299 0xc00b401f8006 0x8600180fe802f 0x50a011c00300d9) (w 0xc09740258006 0xe00181028053 0x19ea015c0f90d59 0x5942d5402d8082))))) (q (q (q (q (w 0x5443444031846a 0x4432140338c72 0x1ab201cc0b3006f 0xce01980390022) (w 0xa6096802900d5 0x96064802500c1 0x2a01cc011003d 0x8406480250046)) (q (w 0x14c402885e28043 0x84049804b0ac6 0x31c0088039063a 0x1a5a00ec033003a) (w 0x4400b801d0022 0x7600780110d5a 0x400480b50cf5 0x6007801d0726))) (q (q (w 0x32010c00f0d29 0x2433980210802 0x1400e80010d1e 0xefc01a80168003) (w 0x544043400d865a 0x5c05f8030802f 0x4a00bc001004e 0x18f200bc01703ca)) (q (w 0x1600283bf0036 0x20a00dc017006d 0x6613280290032 0x14fc00c816d0369) (w 0xc00584670ab2 0x14200801b004a 0xba001c001002e 0xefc001802b08a2)))) (q (q (w 0x5c0a48001002e 0x2d2001c001077e 0x5405b8155074a 0x340f28003003e) (w 0xaa001c0030002 0xc00083bf0022 0x4004802c8003 0x400886b08007)) (w 0xc7400380128003 0x780010006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h56 h58 h59 h62 h64 h75 h81 h91 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1539,(R u56 Z2658 56),(R Z4021 u20 20)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u51 Z1782 51),(R (R Z3233 u59 59) u64 64),Z4124⟩,⟨Z724,(R u56 Z2031 56),Z3661,Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2374,Z3907,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1585 91),Z2753,Z4040⟩,⟨Z496,Z1866,Z3306,Z4156⟩,⟨Z790,(R (R Z2140 u44 44) u58 58),Z3724,Z790⟩,⟨Z1128,Z2399,Z3930,Z1128⟩⟩,⟨⟨Z176,Z1646,(R (R u56 Z2881 56) u64 64),Z4076⟩,⟨(R u91 (R u75 Z550 75) 91),(R u101 (R Z1904 u69 69) 101),Z3351,(R u91 (R u75 Z550 75) 91)⟩,⟨Z817,Z2254,Z3786,Z817⟩,⟨Z1216,(R (R Z2456 u44 44) u64 64),Z3952,Z1216⟩⟩,⟨⟨Z286,Z1724,(R u122 (R u121 Z2981 121) 122),Z4103⟩,⟨Z651,(R u37 Z1970 37),Z3546,Z651⟩,⟨Z921,(R u37 Z2285 37),Z3862,Z921⟩,⟨(R u28 Z1407 28),Z2547,Z3978,(R u28 Z1407 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1543,Z2688,(R Z4025 u20 20)⟩,⟨Z463,Z1800,(R (R Z3259 u123 123) u125 125),Z4130⟩,⟨(R Z749 u11 11),Z2048,Z3668,(R Z749 u11 11)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2382,Z3915,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z87,Z1589,Z2797,Z4045⟩,⟨Z502,Z1870,(R Z3316 u120 120),Z4160⟩,⟨Z795,Z2161,Z3758,Z795⟩,⟨(R u21 Z1140 21),Z2409,Z3935,(R u21 Z1140 21)⟩⟩,⟨⟨Z181,(R Z1655 u92 92),(R u57 Z2926 57),Z4082⟩,⟨(R u91 (R u75 Z558 75) 91),(R u37 Z1911 37),Z3436,(R u91 (R u75 Z558 75) 91)⟩,⟨Z821,Z2258,Z3816,Z821⟩,⟨Z1225,(R (R Z2460 u44 44) u64 64),(R Z3959 u62 62),Z1225⟩⟩,⟨⟨(R Z297 u69 69),Z1732,(R u122 Z3089 122),Z4109⟩,⟨(R Z670 u69 69),(R u101 Z1987 101),Z3613,(R Z670 u69 69)⟩,⟨(R Z931 u81 81),Z2330,Z3868,(R Z931 u81 81)⟩,⟨(R u85 Z1481 85),(R Z2567 u58 58),Z3983,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1553,(R (R Z2695 u115 115) u120 120),(R Z4031 u20 20)⟩,⟨Z472,(R Z1839 u44 44),Z3291,Z4135⟩,⟨Z780,(R Z2061 u120 120),Z3710,Z780⟩,⟨(R u21 Z1086 21),Z2387,Z3920,(R u21 Z1086 21)⟩⟩,⟨⟨Z141,(R u91 Z1598 91),Z2806,Z4065⟩,⟨(R u91 (R u75 Z541 75) 91),(R u101 Z1890 101),Z3322,(R Z4167 u62 62)⟩,⟨Z806,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3762,Z806⟩,⟨(R u85 Z1159 85),Z2416,Z3940,(R u85 Z1159 85)⟩⟩,⟨⟨Z185,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2973 121) 122),Z4087⟩,⟨(R (R Z587 u11 11) u44 44),(R u101 Z1933 101),Z3463,(R (R Z587 u11 11) u44 44)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2265,Z3830,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1288,Z2474,Z3966,Z1288⟩⟩,⟨⟨Z335,Z1759,(R u57 Z3117 57),Z4114⟩,⟨Z694,(R u101 Z1999 101),Z3635,Z694⟩,⟨(R u91 Z967 91),Z2344,Z3881,(R u91 Z967 91)⟩,⟨Z1512,(R (R u51 Z2618 51) u59 59),Z3997,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1580 91),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨Z478,Z1845,Z3297,Z4140⟩,⟨Z786,(R u57 Z2076 57),Z3718,Z786⟩,⟨(R u85 Z1109 85),Z2391,Z3926,(R u85 Z1109 85)⟩⟩,⟨⟨Z156,Z1634,(R u56 Z2815 56),Z4069⟩,⟨(R u75 Z545 75),(R u101 Z1895 101),Z3331,(R u75 Z545 75)⟩,⟨Z813,Z2250,Z3780,Z813⟩,⟨(R u56 Z1202 56),Z2427,Z3946,(R u56 Z1202 56)⟩⟩,⟨⟨Z193,(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2977 121) 122),Z4097⟩,⟨Z619,(R u101 Z1941 101),Z3506,Z619⟩,⟨Z883,Z2269,Z3858,Z883⟩,⟨(R (R Z1335 u89 89) u92 92),Z2486,Z3972,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z403,(R u51 Z1771 51),(R u122 Z3203 122),Z4119⟩,⟨Z719,(R u56 Z2025 56),Z3653,Z719⟩,⟨(R Z1039 u92 92),Z2365,(R Z3900 u20 20),(R Z1039 u92 92)⟩,⟨Z1532,(R u51 Z2650 51),(R Z4013 u62 62),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1540,(R u56 Z2659 56),(R Z4022 u20 20)⟩,⟨(R u65 Z437 65),(R u51 Z1785 51),(R (R Z3234 u59 59) u64 64),Z4125⟩,⟨(R Z745 u11 11),Z2042,Z3663,(R Z745 u11 11)⟩,⟨(R u85 Z1062 85),Z2375,Z3908,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1586 91),(R u56 Z2765 56),Z4041⟩,⟨Z498,Z1867,Z3309,Z4157⟩,⟨Z792,(R (R Z2141 u44 44) u58 58),Z3746,Z792⟩,⟨(R u21 Z1130 21),Z2400,Z3931,(R u21 Z1130 21)⟩⟩,⟨⟨Z178,Z1647,(R (R u56 Z2884 56) u64 64),(R Z4077 u62 62)⟩,⟨(R u91 (R u75 Z554 75) 91),Z1905,Z3372,(R u91 (R u75 Z554 75) 91)⟩,⟨Z818,Z2255,Z3787,Z818⟩,⟨Z1219,(R Z2457 u44 44),Z3955,Z1219⟩⟩,⟨⟨Z287,Z1726,(R u122 (R u121 Z2982 121) 122),Z4104⟩,⟨Z654,(R u37 Z1972 37),Z3560,Z654⟩,⟨Z923,(R u37 Z2290 37),Z3863,Z923⟩,⟨(R u28 Z1410 28),(R Z2562 u58 58),(R Z3979 u62 62),(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1545,Z2689,(R Z4026 u20 20)⟩,⟨Z466,(R Z1814 u115 115),(R (R Z3260 u123 123) u125 125),(R Z4131 u62 62)⟩,⟨(R u75 Z751 75),Z2052,Z3670,(R u75 Z751 75)⟩,⟨Z1076,Z2383,(R Z3916 u62 62),Z1076⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1592 91),Z2799,Z4047⟩,⟨Z508,(R u37 Z1882 37),Z3317,Z4161⟩,⟨Z796,(R Z2165 u105 105),Z3759,Z796⟩,⟨(R u21 Z1142 21),Z2411,Z3937,(R u21 Z1142 21)⟩⟩,⟨⟨Z182,Z1656,(R u57 Z2927 57),Z4083⟩,⟨(R u75 Z560 75),(R u37 Z1913 37),Z3439,(R u75 Z560 75)⟩,⟨Z822,Z2259,Z3823,Z822⟩,⟨(R Z1231 u120 120),(R (R Z2461 u44 44) u64 64),Z3961,(R Z1231 u120 120)⟩⟩,⟨⟨Z305,Z1735,(R u122 Z3092 122),Z4111⟩,⟨Z671,(R u101 Z1996 101),Z3619,Z671⟩,⟨(R Z934 u81 81),Z2336,Z3871,(R Z934 u81 81)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2590 u113 113),Z3987,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1563,Z2700,(R (R Z4032 u20 20) u62 62)⟩,⟨Z474,(R Z1842 u44 44),Z3293,Z4136⟩,⟨Z781,(R u57 Z2067 57),Z3712,Z781⟩,⟨(R u85 Z1104 85),Z2388,(R Z3922 u20 20),(R u85 Z1104 85)⟩⟩,⟨⟨Z146,Z1599,(R u56 (R u51 Z2811 51) 56),Z4066⟩,⟨(R u75 Z542 75),(R u101 Z1891 101),Z3325,(R u75 Z542 75)⟩,⟨Z809,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3763,Z809⟩,⟨(R u85 Z1168 85),Z2418,Z3941,(R u85 Z1168 85)⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2974 121) 122),Z4088⟩,⟨(R u75 Z593 75),(R u101 Z1934 101),Z3467,(R u75 Z593 75)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2266,Z3833,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u28 Z1299 28),Z2482,Z3969,(R u28 Z1299 28)⟩⟩,⟨⟨(R Z352 u69 69),Z1763,(R u57 Z3118 57),Z4115⟩,⟨Z697,Z2011,Z3644,Z697⟩,⟨(R u91 Z970 91),Z2347,Z3883,(R u91 Z970 91)⟩,⟨Z1527,Z2647,Z3999,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1582,(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z479,Z1851,Z3300,Z4143⟩,⟨Z787,(R u57 Z2080 57),Z3719,Z787⟩,⟨(R u85 Z1110 85),Z2392,Z3927,(R u85 Z1110 85)⟩⟩,⟨⟨Z159,Z1635,(R (R Z2855 u115 115) u120 120),Z4070⟩,⟨(R u91 (R u75 Z546 75) 91),(R u101 Z1896 101),Z3335,(R u91 (R u75 Z546 75) 91)⟩,⟨Z814,Z2251,Z3782,Z814⟩,⟨(R Z1203 u20 20),Z2430,Z3947,(R Z1203 u20 20)⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2978 121) 122),Z4098⟩,⟨Z621,(R u37 Z1959 37),Z3519,Z621⟩,⟨Z901,Z2270,Z3859,Z901⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2487,Z3973,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z405,(R u51 Z1773 51),(R Z3208 u125 125),Z4121⟩,⟨Z720,(R u56 Z2028 56),Z3654,Z720⟩,⟨(R Z1040 u92 92),Z2367,Z3901,(R Z1040 u92 92)⟩,⟨Z1536,(R u56 (R u51 Z2652 51) 56),(R Z4017 u20 20),Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1541,Z2661,(R Z4023 u20 20)⟩,⟨(R u75 (R u65 Z443 65) 75),Z1787,(R (R Z3236 u59 59) u64 64),Z4127⟩,⟨(R Z746 u11 11),Z2044,Z3665,(R Z746 u11 11)⟩,⟨(R u85 Z1064 85),Z2379,Z3909,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1587,(R u56 Z2766 56),Z4042⟩,⟨Z499,Z1868,(R Z3311 u120 120),(R Z4158 u62 62)⟩,⟨Z793,(R Z2142 u58 58),Z3752,Z793⟩,⟨(R u21 Z1131 21),Z2401,Z3932,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,(R Z1653 u92 92),(R u57 Z2923 57),Z4078⟩,⟨(R u91 (R u75 Z555 75) 91),(R u37 Z1906 37),Z3410,(R u91 (R u75 Z555 75) 91)⟩,⟨Z819,Z2256,Z3789,Z819⟩,⟨Z1220,(R (R Z2458 u44 44) u64 64),Z3956,Z1220⟩⟩,⟨⟨Z290,Z1727,Z3052,Z4105⟩,⟨(R Z665 u69 69),(R u101 Z1985 101),Z3570,(R Z665 u69 69)⟩,⟨Z924,(R (R Z2325 u105 105) u125 125),Z3864,Z924⟩,⟨(R u28 Z1413 28),(R Z2563 u58 58),Z3980,(R u28 Z1413 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1546,Z2693,(R Z4028 u20 20)⟩,⟨Z469,(R Z1817 u115 115),(R Z3262 u123 123),Z4132⟩,⟨(R u75 Z762 75),(R Z2058 u120 120),Z3707,(R u75 Z762 75)⟩,⟨(R u21 Z1077 21),Z2385,Z3918,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1595,(R Z2802 u120 120),(R Z4048 u62 62)⟩,⟨Z509,(R u37 (R Z1888 u5 5) 37),Z3318,(R Z4165 u62 62)⟩,⟨Z797,Z2170,Z3760,Z797⟩,⟨(R u85 Z1156 85),Z2413,(R Z3938 u62 62),(R u85 Z1156 85)⟩⟩,⟨⟨Z183,(R Z1657 u92 92),(R u57 Z2928 57),Z4084⟩,⟨Z565,(R u37 Z1915 37),Z3454,Z565⟩,⟨Z823,Z2262,Z3826,Z823⟩,⟨(R u57 Z1245 57),Z2465,(R Z3963 u20 20),(R u57 Z1245 57)⟩⟩,⟨⟨Z308,Z1753,Z3095,(R Z4112 u62 62)⟩,⟨Z678,(R u101 Z1997 101),Z3620,Z678⟩,⟨Z936,Z2340,Z3875,Z936⟩,⟨Z1500,(R (R u51 Z2615 51) u59 59),Z3993,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1569,(R u37 (R u21 Z2710 21) 37),(R Z4033 u20 20)⟩,⟨Z475,(R Z1843 u44 44),Z3294,Z4138⟩,⟨Z784,(R u57 Z2070 57),Z3715,Z784⟩,⟨(R u85 Z1106 85),Z2389,Z3923,(R u85 Z1106 85)⟩⟩,⟨⟨Z150,Z1606,(R u56 (R u51 Z2812 51) 56),Z4067⟩,⟨(R u75 Z543 75),(R u101 Z1892 101),Z3327,(R u75 Z543 75)⟩,⟨Z810,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3775,Z810⟩,⟨(R u85 Z1170 85),Z2420,(R Z3943 u20 20),(R u85 Z1170 85)⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2975 121) 122),Z4092⟩,⟨(R u75 Z595 75),(R u101 Z1936 101),Z3501,(R u75 Z595 75)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2267,Z3835,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u28 Z1302 28),Z2484,Z3970,(R u28 Z1302 28)⟩⟩,⟨⟨Z400,Z1765,(R Z3129 u62 62),Z4116⟩,⟨Z698,Z2016,Z3645,Z698⟩,⟨(R Z1036 u92 92),(R Z2353 u62 62),Z3885,(R Z1036 u92 92)⟩,⟨Z1529,(R u56 (R u51 Z2648 51) 56),Z4001,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1583,(R u101 (R u85 Z2736 85) 101),Z4038⟩,⟨Z488,Z1861,Z3302,Z4145⟩,⟨Z788,Z2117,Z3721,Z788⟩,⟨(R u85 Z1111 85),Z2394,Z3928,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1640,(R u56 Z2862 56),Z4071⟩,⟨(R u75 Z547 75),(R u101 Z1898 101),Z3339,(R u75 Z547 75)⟩,⟨Z815,Z2252,Z3783,Z815⟩,⟨Z1213,Z2434,Z3950,Z1213⟩⟩,⟨⟨(R Z270 u5 5),Z1712,(R u122 (R u121 Z2979 121) 122),(R Z4099 u62 62)⟩,⟨Z622,(R u37 Z1961 37),Z3521,Z622⟩,⟨Z903,Z2272,Z3860,Z903⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u57 (R u51 Z2490 51) 57),Z3975,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),Z1774,Z3211,(R Z4122 u62 62)⟩,⟨Z721,Z2029,Z3656,Z721⟩,⟨(R Z1041 u92 92),Z2369,Z3905,(R Z1041 u92 92)⟩,⟨Z1537,(R u56 (R u51 Z2653 51) 56),(R Z4019 u20 20),Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1542,(R u56 Z2664 56),(R Z4024 u20 20)⟩,⟨Z459,Z1796,(R (R Z3258 u123 123) u125 125),Z4128⟩,⟨(R Z747 u11 11),Z2046,Z3666,(R Z747 u11 11)⟩,⟨(R u85 Z1073 85),Z2380,Z3913,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1588,(R Z2778 u62 62),Z4044⟩,⟨Z500,Z1869,(R Z3315 u120 120),(R Z4159 u62 62)⟩,⟨Z794,(R (R Z2143 u44 44) u58 58),Z3756,Z794⟩,⟨(R u21 Z1133 21),Z2406,Z3934,(R u21 Z1133 21)⟩⟩,⟨⟨Z180,(R Z1654 u92 92),(R u57 Z2924 57),Z4079⟩,⟨(R u91 (R u75 Z557 75) 91),(R u37 Z1910 37),Z3433,(R u91 (R u75 Z557 75) 91)⟩,⟨Z820,Z2257,Z3791,Z820⟩,⟨Z1222,(R Z2459 u64 64),Z3958,Z1222⟩⟩,⟨⟨Z291,Z1729,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4108⟩,⟨(R Z666 u69 69),(R u101 Z1986 101),Z3582,(R Z666 u69 69)⟩,⟨Z925,Z2329,Z3866,Z925⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R Z2565 u58 58),(R Z3981 u20 20),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩⟩⟩,⟨⟨⟨Z35,Z1550,(R (R Z2694 u115 115) u120 120),(R Z4029 u20 20)⟩,⟨Z471,Z1818,(R (R Z3263 u123 123) u125 125),Z4133⟩,⟨Z777,(R Z2060 u120 120),Z3708,Z777⟩,⟨(R u21 Z1080 21),Z2386,Z3919,(R u21 Z1080 21)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u91 Z1597 91),(R Z2803 u120 120),Z4049⟩,⟨Z511,(R u101 Z1889 101),Z3321,Z4166⟩,⟨Z804,(R (R Z2191 u44 44) u59 59),Z3761,Z804⟩,⟨(R u85 Z1158 85),Z2414,Z3939,(R u85 Z1158 85)⟩⟩,⟨⟨Z184,(R Z1658 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4086⟩,⟨(R u28 Z582 28),(R u101 Z1932 101),Z3458,(R u28 Z582 28)⟩,⟨Z825,Z2264,Z3829,Z825⟩,⟨(R Z1256 u27 27),Z2470,Z3964,(R Z1256 u27 27)⟩⟩,⟨⟨Z309,Z1754,(R (R Z3103 u92 92) u123 123),Z4113⟩,⟨Z681,(R u101 Z1998 101),Z3632,Z681⟩,⟨(R (R Z957 u20 20) u27 27),Z2342,Z3880,(R (R Z957 u20 20) u27 27)⟩,⟨Z1503,(R (R u51 Z2616 51) u59 59),Z3995,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1573,(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨Z477,(R Z1844 u44 44),Z3296,(R Z4139 u62 62)⟩,⟨Z785,(R u57 Z2074 57),Z3716,Z785⟩,⟨(R u85 Z1108 85),Z2390,Z3925,(R u85 Z1108 85)⟩⟩,⟨⟨Z152,(R Z1630 u64 64),(R u56 Z2814 56),Z4068⟩,⟨(R u91 (R u75 Z544 75) 91),(R u101 Z1894 101),Z3328,(R u91 (R u75 Z544 75) 91)⟩,⟨Z811,(R (R Z2217 u105 105) u123 123),Z3776,Z811⟩,⟨Z1182,Z2425,Z3944,Z1182⟩⟩,⟨⟨Z192,(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2976 121) 122),Z4094⟩,⟨(R Z617 u92 92),(R u101 Z1937 101),Z3505,(R Z617 u92 92)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2268,Z3854,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1313 u58 58),Z2485,Z3971,(R Z1313 u58 58)⟩⟩,⟨⟨Z401,Z1770,Z3200,Z4118⟩,⟨Z700,(R u56 Z2019 56),Z3652,Z700⟩,⟨(R Z1037 u92 92),Z2358,Z3895,(R Z1037 u92 92)⟩,⟨Z1530,(R u51 Z2649 51),Z4011,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u91 Z1584 91),(R u101 (R u85 Z2742 85) 101),Z4039⟩,⟨Z491,Z1865,Z3303,(R Z4146 u62 62)⟩,⟨Z789,(R (R Z2138 u44 44) u58 58),Z3722,Z789⟩,⟨(R u85 Z1112 85),Z2395,Z3929,(R u85 Z1112 85)⟩⟩,⟨⟨Z175,Z1641,(R (R u56 Z2880 56) u64 64),Z4074⟩,⟨(R u91 (R u75 Z548 75) 91),(R u101 Z1901 101),Z3341,(R u91 (R u75 Z548 75) 91)⟩,⟨Z816,Z2253,Z3784,Z816⟩,⟨Z1214,Z2435,Z3951,Z1214⟩⟩,⟨⟨Z284,Z1723,(R u122 (R u121 Z2980 121) 122),(R Z4100 u62 62)⟩,⟨Z647,(R u37 Z1969 37),Z3524,Z647⟩,⟨Z920,Z2275,Z3861,Z920⟩,⟨(R u28 Z1406 28),Z2541,Z3976,(R u28 Z1406 28)⟩⟩,⟨⟨(R Z429 u11 11),(R u51 Z1775 51),(R (R Z3232 u59 59) u64 64),Z4123⟩,⟨Z723,(R u56 Z2030 56),Z3658,Z723⟩,⟨(R u21 Z1050 21),Z2371,Z3906,(R u21 Z1050 21)⟩,⟨Z1538,(R u51 Z2655 51),(R Z4020 u20 20),Z1538⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
