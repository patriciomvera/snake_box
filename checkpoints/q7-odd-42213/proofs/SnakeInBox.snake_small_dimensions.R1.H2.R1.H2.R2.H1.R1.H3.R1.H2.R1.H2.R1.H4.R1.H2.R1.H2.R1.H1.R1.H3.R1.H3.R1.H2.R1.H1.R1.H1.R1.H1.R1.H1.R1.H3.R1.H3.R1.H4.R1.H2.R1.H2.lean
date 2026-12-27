import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 5436465225) (lf 68727664902236)) (node (lf 2951695242168969052172) (lf 12953526441) (lf 14832853147) (lf 3260715)) (node (lf 51131384602653) (lf 516155) (lf 495453140528414758) (lf 136349911810076)) (node (lf 1035923583015338118) (lf 98531217785703672605851654) (lf 7449747505) (lf 1835203))) (node (node (lf 4630585349) (lf 4362477609) (lf 14698602707) (lf 69827176546366)) (node (lf 46731190509587) (lf 1548349) (lf 139103053766869) (lf 3195211)) (node (lf 1318945) (lf 35738289045536) (lf 66527500754985) (lf 1925283)) (node (lf 6789194545579406164104) (lf 468418346611163144) (lf 2007219) (lf 138551887888456))) (node (node (lf 4764917767) (lf 417811) (lf 51682885648406) (lf 141304358969537)) (node (lf 99516339626117) (lf 68723570745373) (lf 6376054863) (lf 3178861)) (node (lf 811043) (lf 9445602264933595480224) (lf 893035) (lf 139649252048936)) (node (lf 1532067) (lf 1925339) (lf 16980549845) (lf 139652339056726))) (node (node (lf 9731907717) (lf 9002839869819446395028) (lf 1843413) (lf 3326211)) (node (lf 1220745) (lf 103915996946589) (lf 1892579) (lf 15033565200)) (node (lf 12148056197) (lf 13758963909) (lf 1957999) (lf 109964048269376)) (node (lf 15906218125) (lf 15906480269) (lf 8389615707) (lf 17046683755)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 123709085573265) (lf 68726725247036)) (node (lf 7674638256168252833928) (lf 1116998273120764072) (lf 1810525) (lf 3244349)) (node (lf 6936696433977169445004) (lf 8523341871) (lf 131407143297191) (lf 12080930868)) (node (lf 468400752277372964) (lf 127007083520135) (lf 60480119504944) (lf 1925315))) (node (node (lf 10000343173) (lf 106114751783057) (lf 1744981) (lf 141304358756543)) (node (lf 46732801187861) (lf 33539064504349) (lf 123709890863261) (lf 3342667)) (node (lf 10805813393) (lf 106115691421857) (lf 66527500509225) (lf 98967321215016)) (node (lf 8560118009301034123400) (lf 15638012101) (lf 2023603) (lf 126458065109076))) (node (node (lf 11208417415) (lf 1482805) (lf 14967038103) (lf 141304224555201)) (node (lf 5838659603) (lf 106115557187765) (lf 140202833862871) (lf 3342703)) (node (lf 1859747) (lf 581699) (lf 1941739) (lf 109963242962996)) (node (lf 3288703013) (lf 6241787981) (lf 16443416757) (lf 16644833400))) (node (node (lf 7379454313395251101828) (lf 3422871575) (lf 16711950537) (lf 3227925)) (node (lf 828750302433935496) (lf 7084401006900703232156) (lf 15906414757) (lf 10940022812)) (node (lf 56628003282983) (lf 14295801989) (lf 8523735119) (lf 126456722931776)) (node (lf 7449485359) (lf 7449747535) (lf 8255135803) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 1728595) (lf 9445872513900345000124)) (node (lf 3422740499) (lf 4228341787) (lf 68725718556749) (lf 3227973)) (node (lf 8117414157133615890572) (lf 105565935583406) (lf 9076843046387410583718) (lf 13423108168)) (node (lf 97318121824421) (lf 7896134315035445444742) (lf 1007667) (lf 17047249022))) (node (node (lf 11074183301) (lf 864788446912544936) (lf 50583239802900) (lf 9445881521099733975230)) (node (lf 10537312403) (lf 35738221977629) (lf 139103053652125) (lf 3178845)) (node (lf 123708011454621) (lf 141300197744817) (lf 136904835915945) (lf 116559507521576)) (node (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 1859795) (lf 138552693194836))) (node (node (lf 40133315338247) (lf 32988905898004) (lf 15101255893) (lf 1157563659344150720)) (node (lf 5838659591) (lf 139100906021045) (lf 1008928926708973774) (lf 3277179)) (node (lf 10773096719422698307588) (lf 1630403) (lf 1941613) (lf 126455917625396)) (node (lf 7315234853) (lf 5167947789) (lf 17114783959) (lf 15772467302))) (node (node (lf 918828891648401540) (lf 3355754518) (lf 1117015867253227720) (lf 3227941)) (node (lf 119857237680274) (lf 4362592315) (lf 1099005867595432100) (lf 13087506460)) (node (lf 6912598055) (lf 56630151028807) (lf 110621361574202983892762670) (lf 138551351017536)) (node (lf 4228243471) (lf 14966989007) (lf 16980598971) (lf 4228243471)))) (node (node (node (lf 873787397950718084) (lf 26941055115281) (lf 6107619411) (lf 2089087)) (node (lf 14161240211) (lf 12685107355) (lf 12839352759550854397980) (lf 3211591)) (node (lf 6375612439) (lf 35738221944865) (lf 8121032807) (lf 1835043)) (node (lf 128104984289445) (lf 44535120453641) (lf 67076786634802) (lf 126457259802696))) (node (node (lf 1105927) (lf 434227) (lf 1761367) (lf 141304359002361)) (node (lf 12147990677) (lf 68723839311901) (lf 69825364451415) (lf 3162467)) (node (lf 123708011454609) (lf 106115288670369) (lf 15638012073) (lf 11275165736)) (node (lf 1925293) (lf 1695939) (lf 16980582645) (lf 14362173526))) (node (node (lf 9740061023700435124228) (lf 134702322458773) (lf 1843415) (lf 3227907)) (node (lf 12416376981) (lf 139101174472885) (lf 15101305041) (lf 10939924496)) (node (lf 99517145063557) (lf 46734412161093) (lf 13429788191944845393964) (lf 138550545711156)) (node (lf 15906250925) (lf 14027432077) (lf 17249018089) (lf 16643981419))) (node (node (lf 113261375783055) (lf 12953526453) (lf 8255152219) (lf 3309863)) (node (lf 51129505521691) (lf 532543) (lf 61029808365607) (lf 15033663516)) (node (lf 127005338443943) (lf 56629748359175) (lf 1076488969238724782) (lf 14228676692)) (node (lf 12819243183) (lf 16040845519) (lf 68727732019293) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 5436448841) (lf 68727664902204)) (node (lf 6493974569610265067656) (lf 136902151184553) (lf 14967070875) (lf 3309867)) (node (lf 51131384569877) (lf 8523341883) (lf 468430992672604198) (lf 138548935098396)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 7315529777) (lf 15436636262))) (node (node (lf 2483200005) (lf 3288670225) (lf 14430134419) (lf 69827176415294)) (node (lf 46732801122323) (lf 35738222026805) (lf 139103053766813) (lf 3244363)) (node (lf 4362346525) (lf 35738154827808) (lf 8121032777) (lf 16644333688)) (node (lf 8560118009301034123428) (lf 468418346611146760) (lf 2056439) (lf 139651399532616))) (node (node (lf 4765048839) (lf 12550840499) (lf 47834259308566) (lf 141304358772929)) (node (lf 117110136348821) (lf 95507501207548606221221916) (lf 8523604055) (lf 3244397)) (node (lf 1351843) (lf 9445602264933327044768) (lf 909419) (lf 105565196386356)) (node (lf 1925307) (lf 1053962173398220994) (lf 16980549813) (lf 15436873830))) (node (node (lf 11342520453) (lf 9002857884217955877012) (lf 16711852233) (lf 3350935)) (node (lf 1515669) (lf 139100905971885) (lf 15906709731) (lf 15771762704)) (node (lf 6641602578041397330052) (lf 14295834821) (lf 8523735143) (lf 116561118134336)) (node (lf 1433647) (lf 1695823) (lf 8389615675) (lf 17047576702)))) (node (node (node (lf 1335429) (lf 1450033) (lf 123709085556881) (lf 141304224653501)) (node (lf 1204243) (lf 4228358203) (lf 68725718605909) (lf 3277117)) (node (lf 8117288054694580748428) (lf 1040447) (lf 9076870068535266394310) (lf 12886237248)) (node (lf 468396903785332744) (lf 127008023109831) (lf 59380607877168) (lf 16644595832))) (node (node (lf 11074084997) (lf 106114751766697) (lf 51132995624981) (lf 140203773386943)) (node (lf 46732801122309) (lf 68723570860085) (lf 139103322218653) (lf 3178833)) (node (lf 12953329821) (lf 141300197744829) (lf 16712016103) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 13490495625) (lf 2056419) (lf 14227955796))) (node (node (lf 13356032135) (lf 32988906012708) (lf 16577650887) (lf 141303956119745)) (node (lf 188423) (lf 106115557187741) (lf 140202833862863) (lf 3252619)) (node (lf 1351717) (lf 680003) (lf 1958123) (lf 116560312827956)) (node (lf 4094042157) (lf 7315529805) (lf 17114800375) (lf 16913268860))) (node (node (lf 86321394720901) (lf 4228177943) (lf 1843401) (lf 3326229)) (node (lf 1946378259) (lf 9298023808194401697964) (lf 1099008067021586628) (lf 92369446043676)) (node (lf 2751782919) (lf 7822338331541218279556) (lf 8523735087) (lf 12885778496)) (node (lf 4228243495) (lf 6375989319) (lf 114248139091603012690067514) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 35737416622097) (lf 5839167571) (lf 9445872513899808129212)) (node (lf 3025491222364862709779) (lf 8254906427) (lf 51132995575837) (lf 3260741)) (node (lf 2214813719) (lf 139650796044462) (lf 9076870068535266164902) (lf 14228414548)) (node (lf 101716705222823) (lf 1646665) (lf 811091) (lf 116561655005256))) (node (node (lf 13221666949) (lf 797232803100295312) (lf 46734747664404) (lf 9445881521099197104318)) (node (lf 12147925139) (lf 68723839311925) (lf 9298167940976811344076) (lf 3277149)) (node (lf 12953329809) (lf 106115557171377) (lf 128108608430249) (lf 117659019165736)) (node (lf 1433773) (lf 1679555) (lf 1859763) (lf 139652204838996))) (node (node (lf 40134925950983) (lf 101716973740197) (lf 1761493) (lf 3162371)) (node (lf 14429642899) (lf 139100906021021) (lf 15101321437) (lf 3309947)) (node (lf 10773132750418740527108) (lf 1728707) (lf 8389501005) (lf 12080472116)) (node (lf 7315365933) (lf 7315628109) (lf 16577781975) (lf 136354877866086))) (node (node (lf 918828892453707908) (lf 4161060886) (lf 1794139) (lf 3309861)) (node (lf 119859250954395) (lf 4362592315) (lf 1099008066618687652) (lf 109961632350236)) (node (lf 6912532487) (lf 43435608825863) (lf 140203773452495) (lf 139650862661696)) (node (lf 7449600047) (lf 16040730831) (lf 17114816731) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 5839151123) (lf 69827243663455)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 12839492372788972978204) (lf 3227975)) (node (lf 6375858209) (lf 292768064666468384) (lf 7047274569) (lf 1835171)) (node (lf 128104447385737) (lf 44535120437257) (lf 2023669) (lf 13422649416))) (node (node (lf 1543577607) (lf 3959857203) (lf 52232641470487) (lf 141304359002337)) (node (lf 14295474325) (lf 33538661785629) (lf 6376087639) (lf 3228003)) (node (lf 303139) (lf 7121298999747529801888) (lf 136904835670185) (lf 15771959336)) (node (lf 1433763) (lf 1794255) (lf 2040053) (lf 15772336214))) (node (node (lf 9740205138888510980100) (lf 6936804533563976614036) (lf 1761481) (lf 3252619)) (node (lf 1319063) (lf 106115557073053) (lf 17248821409) (lf 13087408144)) (node (lf 12148088997) (lf 46734143692805) (lf 16980484301) (lf 139650057355316)) (node (lf 11611185293) (lf 15906480325) (lf 9445854497302812360888) (lf 16644923512))) (node (node (lf 113261375774854) (lf 12416622761) (lf 6376087635) (lf 3162411)) (node (lf 51131384569883) (lf 8523358271) (lf 56631493189671) (lf 126454307012636)) (node (lf 127004935774343) (lf 56630687948871) (lf 1144045712696787118) (lf 14362001475)) (node (lf 11879702671) (lf 14966972559) (lf 68727732019261) (lf 11879702671))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226767) (lf 5436416017) (lf 68727664771132)) (node (lf 7674566190327676371080) (lf 16711688377) (lf 14698569883) (lf 3326251)) (node (lf 3394471143134332141580) (lf 8523341883) (lf 495453140528185382) (lf 139648446742556)) (node (lf 26940786663461) (lf 127007486189767) (lf 60480388137040) (lf 1925187))) (node (node (lf 4630683653) (lf 4362477585) (lf 14698569875) (lf 69826371108926)) (node (lf 29139004465157) (lf 35738222026781) (lf 139103322218709) (lf 3260747)) (node (lf 4362346513) (lf 106115691421881) (lf 8121032745) (lf 16912769148)) (node (lf 8560081976655523119240) (lf 13490512069) (lf 2023651) (lf 117661971955796))) (node (node (lf 11208302727) (lf 12148170899) (lf 51682885550102) (lf 141304224751841)) (node (lf 1237015) (lf 95509714830349899919622172) (lf 8523604047) (lf 3285391)) (node (lf 1368227) (lf 9445602263833815416992) (lf 876643) (lf 12080144436)) (node (lf 1053944579064430754) (lf 1679437) (lf 2007253) (lf 1835115))) (node (node (lf 11342585993) (lf 9002857885867424645268) (lf 1745097) (lf 3178761)) (node (lf 1319049) (lf 139100905971869) (lf 15906709701) (lf 136349106503696)) (node (lf 1368103) (lf 13490495621) (lf 7449927759) (lf 117660629778496)) (node (lf 3288719399) (lf 5436465223) (lf 8523833435) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 1008921229322191048) (lf 9445872513900345131228)) (node (lf 1543675923) (lf 4094124083) (lf 51133398294557) (lf 3350935)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 9076870068535266394278) (lf 1335363)) (node (lf 468400752277372936) (lf 127007486173319) (lf 1007715) (lf 16913031292))) (node (node (lf 13221568645) (lf 106114751766673) (lf 51132995510293) (lf 9445881521099734106334)) (node (lf 10182836931262867980292) (lf 68723570860061) (lf 139103053717709) (lf 3211601)) (node (lf 15100813469) (lf 106115691389105) (lf 15638257865) (lf 13087604776)) (node (lf 483373) (lf 647245) (lf 2056403) (lf 15772319828))) (node (node (lf 7305658333200028598407) (lf 32988906012692) (lf 14430036119) (lf 1157564759124410592)) (node (lf 5838659591) (lf 139101174472891) (lf 140202699612375) (lf 3187075)) (node (lf 29140078370853) (lf 811075) (lf 1925347) (lf 117659824472116)) (node (lf 7315267629) (lf 6241755205) (lf 16712130791) (lf 17047486590))) (node (node (lf 95118293082253) (lf 4161159206) (lf 2040033) (lf 3178789)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 1099008067021586596) (lf 98966515908636)) (node (lf 6912548903) (lf 1630279) (lf 69826438291535) (lf 15772155968)) (node (lf 3154436111) (lf 7449862223) (lf 17114833147) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 4362477615) (lf 6107603027) (lf 9335178535360133824700)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 68725718556701) (lf 3293509)) (node (lf 4228128795) (lf 1581121) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 128104984289447) (lf 44535120453701) (lf 811059) (lf 117661166649416))) (node (node (lf 13221798021) (lf 864788446912544912) (lf 50583239688212) (lf 9445881518900173848766)) (node (lf 99516339626131) (lf 35738221912093) (lf 8265136760400524181660) (lf 3342685)) (node (lf 15100813457) (lf 106115557105825) (lf 16712016073) (lf 15033761832)) (node (lf 1417379) (lf 1794253) (lf 1728691) (lf 15034138710))) (node (node (lf 40134925950981) (lf 99517816152213) (lf 15101255881) (lf 3187075)) (node (lf 14429642887) (lf 106115557138605) (lf 17248821471) (lf 3342715)) (node (lf 99517413531813) (lf 1859779) (lf 8389500973) (lf 15772057652)) (node (lf 11879686309) (lf 14832771277) (lf 2039929) (lf 138553901154406))) (node (node (lf 113809185431687) (lf 34088216215574) (lf 6376104027) (lf 3211559)) (node (lf 119859250946194) (lf 69823350956091) (lf 1099008067021340836) (lf 116558702215196)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 140203773452463) (lf 13423370312)) (node (lf 4058562945784431820814) (lf 14966972615) (lf 17114816699) (lf 4058562945784431820814)))) (node (node (node (lf 1409359877) (lf 4362477613) (lf 102157552558725185994768402) (lf 69827243532351)) (node (lf 1220629) (lf 16845889723) (lf 139103322218715) (lf 3342663)) (node (lf 6375858203) (lf 35738289143856) (lf 7047274537) (lf 15436374118)) (node (lf 128105521225897) (lf 468418346611163204) (lf 2056437) (lf 15772221512))) (node (node (lf 4764803079) (lf 3557187603) (lf 47834326425623) (lf 141304359002305)) (node (lf 12147925125) (lf 68723570810925) (lf 8523604059) (lf 3309923)) (node (lf 319523) (lf 9445602264933595545776) (lf 1117020816129196200) (lf 136350717116456)) (node (lf 1532079) (lf 1925327) (lf 16712114357) (lf 136353804124246))) (node (node (lf 9731907719) (lf 9002857885867424759972) (lf 2040023) (lf 3260675)) (node (lf 1515671) (lf 139101174472877) (lf 9445746397716005126304) (lf 116557896908816)) (node (lf 11342749829) (lf 11953832472922519257092) (lf 16980484269) (lf 12885450816)) (node (lf 15906218149) (lf 13758931085) (lf 2056315) (lf 16912449643))) (node (node (lf 1187857) (lf 136901614280873) (lf 8255168603) (lf 3195179)) (node (lf 33537319477269) (lf 4362592303) (lf 61029808136231) (lf 10469859356)) (node (lf 127005338427527) (lf 56630687883271) (lf 7449976913) (lf 14362894422)) (node (lf 16040468655) (lf 16040714383) (lf 68727731888189) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 12396576851988690042896) (lf 563017030879117372)) (node (lf 7674638256168252850312) (lf 16711622825) (lf 9224371956933029675162) (lf 3178813)) (node (lf 121508719730837) (lf 516143) (lf 135805726957799) (lf 11275624488)) (node (lf 22542605918217) (lf 127008023060679) (lf 60480388137008) (lf 1597547))) (node (node (lf 4630814725) (lf 106114751783081) (lf 8043744303020015894674) (lf 141304358887647)) (node (lf 46731190509573) (lf 68723839311931) (lf 139103322218701) (lf 3293515)) (node (lf 35736342732817) (lf 106115691421873) (lf 7047028777) (lf 17046986878)) (node (lf 8560118005452542083208) (lf 15638012103) (lf 2023635) (lf 15034122324))) (node (node (lf 11208351879) (lf 12550824083) (lf 14967038151) (lf 141304224751809)) (node (lf 188435) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3309935)) (node (lf 1466531) (lf 565315) (lf 1007723) (lf 13087703092)) (node (lf 1417261) (lf 5436448837) (lf 2007221) (lf 1925344))) (node (node (lf 13490266249) (lf 4228276247) (lf 2040021) (lf 3178773)) (node (lf 1515657) (lf 139100905906333) (lf 15906709669) (lf 139647641436176)) (node (lf 3154452519) (lf 14295867589) (lf 7449927727) (lf 15033958464)) (node (lf 4228259887) (lf 6376005711) (lf 8523833403) (lf 139654620758136)))) (node (node (node (lf 1204359) (lf 26941189333009) (lf 941365585509941392) (lf 9445872513900345131196)) (node (lf 3422724115) (lf 8254890043) (lf 68725718605853) (lf 3178821)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 8781695141208057757862) (lf 1597603)) (node (lf 468400752277356552) (lf 127008023044231) (lf 1007699) (lf 17046683715))) (node (node (lf 13221601413) (lf 106114751733905) (lf 50583239802948) (lf 9445881521099734106302)) (node (lf 10182981046450943836164) (lf 35738221977645) (lf 139103053717661) (lf 3227987)) (node (lf 106113677893777) (lf 106115691323553) (lf 15638257833) (lf 109962437656616)) (node (lf 483375) (lf 745551) (lf 2056371) (lf 136353669906516))) (node (node (lf 1122313) (lf 29140413874196) (lf 9076798001593970114710) (lf 1157564758855778496)) (node (lf 712727) (lf 103916399665309) (lf 140202699579599) (lf 3219847)) (node (lf 29139809902597) (lf 1614019) (lf 2056427) (lf 15033860148)) (node (lf 4094009381) (lf 7315497029) (lf 17114783975) (lf 15435915366))) (node (node (lf 112710479126669) (lf 4161159190) (lf 2040009) (lf 3195173)) (node (lf 102265051635858) (lf 1564735) (lf 1062977070576468132) (lf 105563585773596)) (node (lf 3154436103) (lf 47834058006599) (lf 69826438291503) (lf 136352327729216)) (node (lf 7449468967) (lf 14027448519) (lf 16980599003) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 5704933395) (lf 9445872510601273245884)) (node (lf 10403111059) (lf 12819341499) (lf 68725718491165) (lf 3342661)) (node (lf 4228128791) (lf 35738356260897) (lf 1908841) (lf 14362632278)) (node (lf 101716705222821) (lf 40136939708425) (lf 679987) (lf 15034024008))) (node (node (lf 7231862348606289805445) (lf 1466419) (lf 9003002017000365523092) (lf 9408965512754617893054)) (node (lf 10537312389) (lf 68723839311917) (lf 1826911) (lf 3318163)) (node (lf 15101075617) (lf 141300197728417) (lf 16712016041) (lf 126455112319016)) (node (lf 1532077) (lf 1925325) (lf 9224480056518695862450) (lf 126458199326806))) (node (node (lf 40134926016521) (lf 103915996881045) (lf 16711950551) (lf 3195139)) (node (lf 117657878806662) (lf 106115557138589) (lf 15101321377) (lf 85771570872336)) (node (lf 11611218085) (lf 1613893) (lf 7315497005) (lf 136351522422836)) (node (lf 12685025453) (lf 15906513101) (lf 17249018101) (lf 139653412798566))) (node (node (lf 113811198713999) (lf 106115288703145) (lf 6241869907) (lf 3227943)) (node (lf 1286173) (lf 4362592303) (lf 1892455) (lf 117658213859356)) (node (lf 96218610196615) (lf 47833655336967) (lf 140203773255855) (lf 14227767363)) (node (lf 11879702695) (lf 16040714439) (lf 2072701) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 14698586323) (lf 69827176546398)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 123709890977949) (lf 3162443)) (node (lf 6375858191) (lf 35738289143840) (lf 66527500755017) (lf 1335403)) (node (lf 128104984289417) (lf 468414498119122952) (lf 2007267) (lf 136352864600136))) (node (node (lf 2617434119) (lf 483379) (lf 51682885648454) (lf 141304358969569)) (node (lf 14295670933) (lf 68723570810909) (lf 69825364418639) (lf 3342691)) (node (lf 417827) (lf 9445602264933595545760) (lf 1925227) (lf 138549740404776)) (node (lf 1925295) (lf 1794243) (lf 2072821) (lf 138552827412566))) (node (node (lf 11342520455) (lf 9002857885867424759956) (lf 16711950549) (lf 3293443)) (node (lf 1319061) (lf 139101174472861) (lf 13060772241828601151522) (lf 117657408552976)) (node (lf 12148121765) (lf 11953868503918561476612) (lf 1135037413930401964) (lf 13087801408)) (node (lf 15906349229) (lf 15906611405) (lf 8523849851) (lf 16913358972))) (node (node (lf 26940249612297) (lf 16711622837) (lf 14967087323) (lf 3244331)) (node (lf 51129505521685) (lf 8523358271) (lf 495453140528414790) (lf 15771861020)) (node (lf 783718705347707014) (lf 98530627489893313900199942) (lf 7449976881) (lf 1835075)) (node (lf 12819226791) (lf 1712209) (lf 68726792364093) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7a2f5c5470bd5 0x1fb609187eb85f2 0x9923f7c375087d 0x188a12dc25b0b42) (w 0x1fce18587f18bbe 0x10ba3fac4130881 0x7123fbc6010b1e 0x188a3fcc30d061e)) (q (w 0x6f407a47fb8b1e 0x1c61ee8070837b 0x184e30b859d0c25 0xb5c30bc27904bd) (w 0x140c2ca82708ffb 0x20061ba84448fff 0x13be277859f09e9 0x6c4184816704d9))) (q (q (w 0x196c336867f02a2 0x1432986590caa 0x200e2b1862089eb 0x9ba402c3110c65) (w 0x165c22048078b22 0x202e11c826e9013 0x17b4306480d819e 0x104c218480f8b82)) (q (w 0x204e2ef86049023 0x104c40ac0cf0885 0x33c2618440902f 0xa1c39548198826) (w 0x19143b3481b8ede 0x192c3b8481d8c8e 0x1caa40ec81d0f96 0x1e5a40fc27b04f2)))) (q (q (q (w 0x1e7a410c46f08da 0x208e41087c908d6 0x20962f6863d0c21 0x1dc2413c2851035) (w 0x1dca414c6410c72 0x20a641487e90c8e 0x206c41382810e79 0x209e23087349037)) (q (w 0x2092415c5ed0c21 0x1cf2416c2d90b86 0x1e9a417c27b04fe 0x20ce3cb883188ca) (w 0x20cc23584610f25 0x20d628c85889067 0x20de3cb845b0f69 0x116441cc46b0f29))) (q (q (w 0x1dba41bc8371077 0x20a43f287e70c7a 0x1cac29b876e907b 0x1cac29c8760907f) (w 0x210e1c385109083 0x21163b0846b0ecd 0x211e3d1846b0f99 0x20bc39482870ead)) (q (w 0x21262f6860e905f 0x20aa425c2fb0c45 0x2fc37a484d8c76 0x16a412f484f8dda) (w 0x214e11581c490a3 0x1c4c3d687f90f65 0x7c40f6826c90ab 0x1bcc23586f883db))))) (q (q (q (q (w 0x215e11c824e83e3 0x21663c980bf0e91 0x216e3ab80bf0f5d 0x207c3a182810e51) (w 0x1a0c35b86a690bb 0x97a42fc1b10762 0x198c3424861848a 0x1fec21f46858362)) (q (w 0xb942e1861090c7 0x219e2f881c490cb 0x213c05c80bb0e95 0x213e0ea81c48177) (w 0x1e2e391878b0031 0x21a62e586390bb5 0x21ae3a781370e85 0x21b6096812b0ecd))) (q (q (w 0x21be0a18145034d 0x10ca438c4130865 0x1a0c0d848738b2e 0x21d62b186248d07) (w 0x183243bc4ab10c9 0x3b424348798b42 0x5540d540ed884a 0x1fec220487b8456)) (q (w 0x4ac16f83448ff7 0x21fe110832290fb 0x9b2440c55109d9 0x7dc19d488385f6) (w 0xf6c2af488583fe 0x22261b184f0910f 0x220c445c5911095 0x223e2f6862c911b)))) (q (q (q (w 0x1962448c0cf04e1 0x1433f88938d96 0x13c40ee855e912b 0x7740d5489789d6) (w 0x71244cc55f03b2 0x15442c5489b85c6 0x226e168889a913b 0x1a8a44fc2ff0fe1)) (q (w 0x224e1d880051126 0x92a450c0270315 0x156c27548a38472 0x229e2ad84ec914b) (w 0x9b2454c2a104bd 0xb9c0e248ab8472 0x56c27642e785a6 0x806100807a915b))) (q (q (w 0x221a330c6630cc1 0x13b40d584f103b2 0x16da331c27d02b6 0x5140bf48878be6) (w 0x1954347835c82ff 0x22c61d8869f115f 0x1802430c0b510c1 0xbec45548b38bbe)) (q (w 0x8e4185826c916b 0x22e6209843e916f 0x180a2fac5f50389 0x15fc30148bb8aaa) (w 0x196c32c8004917b 0x93c2cb84308cb3 0x22fe1e786008cb7 0x1882460c1790389)))))) (q (q (q (q (q (w 0x6c2461c33b05de 0x19fc0d84895912a 0x23162ca826c8cff 0x231e218858f0c01) (w 0x712351c6a30761 0xb3c0e248c98592 0x1db437788cb85c2 0x233e2c78604919b)) (q (w 0x1ac08848d1885e 0x23562ae84ec91a7 0x1246bc5910c45 0x194a32ac6550ca6) (w 0x17d2329c005115e 0xd5c21745f58a9e 0x236617c8272915f 0x9c246dc5ed0c5d))) (q (q (w 0xbfc18f48dd8472 0x23861b484f091bf 0xc82471c5970885 0x164430248e585f2) (w 0x1bc20648e7849a 0x10360948083010e 0x22aa474c0c501d1 0x2a412648eb85f2)) (q (w 0x10c2477c2bf11db 0x122430048f1813a 0x104c1b6881491e7 0x31402780e891eb) (w 0xa6614c82ea91ef 0x232247cc0cf0889 0x11b43e648c985aa 0x23f617c831c91f7)))) (q (q (q (w 0x181247fc4c31095 0x12544084901892a 0x9d2482c0a91207 0x13fa13ac30b019e) (w 0x2322483c4430b26 0x24261a1833f0452 0x242e30784e704b9 0x183c19f855d0ff1)) (q (w 0x1fe2486c5ed05b2 0x243e19f8345045a 0x183c2d781d504b9 0x1254218491183b2) (w 0x24562b1861e9227 0x71248bc06d0221 0x75c11949198aea 0x246e1a1833f03fa))) (q (q (w 0x24761a281d504b5 0x232248fc4c30fcd 0x176a490c2d90fbe 0xb6c0e249238a56) (w 0x173449149258596 0x249e1fb857a9247 0x24a62b6856f10bd 0x1412495c5930a05)) (q (w 0x24be2b1892d82da 0x187a498c4c30fe5 0xdb428a49338bbe 0x1efc26187e8926b) (w 0x24e605c825a926f 0x96a49dc92b0885 0x13ca014c0290056 0x7e4427402b8aa2))))) (q (q (q (q (w 0x2e44898700909f 0x90c427493d813a 0x9961a2825f04ca 0x14f249fc4e10a29) (w 0x16ac31749418a2a 0x9724a1c5cf0a2a 0x14424a2c59f0b66 0x15d44a149478b9e)) (q (w 0x252e20283a29293 0x25362cf85b304c1 0x1ca4a7c1fd0c5d 0x1984002495187c2) (w 0x254e02b83a28cc3 0x104c4aac3750885 0x255e3d987c10f46 0x96a4acc3750a09))) (q (q (w 0x158c2c3495b82c2 0x23fe2ef88fe92bb 0x1b720eec1dd0c25 0x11c041495f8446) (w 0xb340e24083808a 0x16fc307496185ba 0x2596054891292c7 0x183a4b3c5531161)) (q (w 0x97c13285af0a92 0x18d2132c2d9067e 0x35a319c6330b46 0xbc0384635848a) (w 0x11e023820080e3 0xe42100c54b0af1 0xd4c213439186a2 0xdae1a7836a86a7)))) (q (q (q (w 0x15ea0c0c1450301 0x15242af44278a96 0x58e0a181628abf 0x249a2bcc143109d) (w 0x2e43fe457b8a96 0x15662a085588ffb 0x10720bac13d02e9 0xd1c1af441d8696)) (q (w 0xd761a3835c86bf 0xe0a1bfc34906fd 0xd241c043838692 0x15c62a185708703) (w 0x54226fc54509bd 0x4ec0a941518276 0x213e13b887a82a7 0x233243dc5bf114d))) (q (q (w 0x171444448a78e16 0x23362df88d49113 0x236246ac5c511c1 0xb8c48848d9819e) (w 0x22662a4889885c7 0x24a2470c54112cd 0x16f433149118a86 0x24362df890c8cc7)) (q (w 0x13d2493c51d125d 0x197c002413b8276 0x195e32b800489eb 0x6c2002c65d0009) (w 0x19f40d8465d8cf6 0x6c634081b08cbf 0xec233dc69f0761 0x1a941d8467d8d42))))))) (q (q (q (q (q (q (w 0x1a7e35383b08d03 0x10721d8c6a90761 0x1aec26f441d8d5e 0x1a9635f84de8d43) (w 0x137a353c6bd09bd 0x1b442f544df8d72 0x1abe36a85ea8d53 0x19722f5c6d30bd5)) (q (w 0x1b3433d465d8d9a 0x137e36684de8cf7 0x195a337c6cf0cdd 0x1b3c32f46578d9e) (w 0x19f6367867c8cbf 0x19c2334c6cb0cd1 0x1b2c33b46718d96 0x1a4636586908cef))) (q (q (w 0x107234dc6cb0d35 0x1b2c350441d8d96 0x1a4e36286928d43 0x6c2002c6c50009) (w 0x1b1434041b18d8a 0x1a5635b86948d03 0x1a7a27ac6b709e9 0x1a34335469f8d6e)) (q (w 0x1a363c480188cd7 0x621dcc3b90031 0x1e1c00c434f869e 0xd461a880188d6f) (w 0x621aac3550031 0xefc00c43b38766 0x1ae63968018877f 0x6235dc7750031)))) (q (q (q (w 0x1d7c00c46bd8ef2 0x1b163c680188d7f 0x62365c7910031 0x1e0c00c46cd8efa) (w 0x1b463c080188d9f 0x62369c7470031 0x1bc400c46d58db6 0x5e00b83c28033)) (q (w 0xf0a36dc70f0785 0x4c1e1400d801a 0xf0e39086da8027 0x1ada346c7210d19) (w 0x5241aa46b78e3e 0x1a960a086a486ab 0x137a353c1410d4d 0x50435044df8282))) (q (q (w 0x1a8638386b88283 0x1af235cc7110d75 0x1c2c35f46bb8e26 0x1afe39286c48d7b) (w 0x1b32362c7270d95 0x1c7436746cb8e2e 0x1b3e38d86d08d9b 0x1b52368c7090da5)) (q (w 0x1ba400c46d38db2 0xb8e2e182e28033 0x6f236ac34711c1 0x14dc33141bd801e) (w 0x1b6631e890c8cc7 0x203236dc02b0c11 0x8ec44a46f185f2 0x9340a7823d847a))))) (q (q (q (q (w 0x5c3c5470f84a2 0x1cb63ed800d0026 0x1d1e17c80cf04dd 0x1d7e26384cb0025) (w 0x9323bac30b1019 0x91413047798472 0xac4191477d82b6 0x1d241ba87508f03)) (q (w 0x18c410383108f07 0x1a7a3c3c5ed111e 0xc823c4c4c10976 0xae43f64225844a) (w 0x148c202858a8f1b 0x238618783428f23 0x9ba486c357086d 0xc412e4929846e))) (q (q (w 0x105c20a88928063 0x21ce439824c9127 0x184c30881d910cd 0x24be2f6863090cf) (w 0x8b611682290389 0x259e2a085430b0d 0x1c8c3ed822d0dc9 0x25ae20a843092d3)) (q (w 0x18424b6c24104dd 0x6c4345496f8be2 0xf7403941b1858e 0x1a2e1ef8610858f) (w 0x3400980170d79 0x25ce2c8826c92e3 0x24ba4bac16b04e1 0x122421849778c7a)))) (q (q (q (w 0xc16182862292f3 0xb0a087c0f5021d 0xa3c32e82c38d0e 0x1a1e30486010a8e) (w 0xab44bdc5e30c09 0x79c0f48620855b 0x10c42cb826c92fb 0x7944b9897c92ff)) (q (w 0x1654281497383ce 0x79c0f282729303 0x26160f3826c9307 0x25ea4c3c1cb0c11) (w 0x1042814989854e 0x140e1f684fe8083 0x262e16c82d70e05 0x1842020c03f0081))) (q (q (w 0x188a4c6c2630b5e 0x1f824c7c2f50bce 0x26463ee876b105a 0x142a4c6c5c31319) (w 0xd41a74993870e 0x265e011818a932b 0x18c24c3c1cd130d 0x1c9449049998ca2)) (q (w 0x50c4ca492185b2 0x25c63b68970932b 0x18824cdc2fd0641 0xf2c3fb499d8bce) (w 0x85c341499f878e 0x4c3654217841a 0x26863dd8017001a 0x62a445c88b04dd)))))) (q (q (q (q (q (w 0x8fc13749a382da 0x1de03b8086934b 0x2122043c0131329 0x15c42c349958c72) (w 0x153c31687e2934f 0x51c0a1825c9353 0x26a62a589a89357 0x16624d6c5af04c1)) (q (w 0xb5c4d549af84ce 0x90c13149b18dd2 0x222e17d888a9367 0x1444285820302fd) (w 0xc6018825e936b 0x8024dbc16d0311 0x1a2c4ca49b9840e 0x265603781108d17))) (q (q (w 0x266a4ddc3110c6d 0xdc428142138426 0xdfe021837e8a07 0x266e17b817104d9) (w 0x13fa4dec17304e1 0xe724dfc3e907ca 0xacc30149c186da 0x1fe416a891c9387)) (q (w 0x170c132491d8c86 0x16da4e2c64904cb 0x154427749c786a6 0x272e31e88da9393) (w 0x13fa4e6c5c70ff9 0x1fd24e7c56506e2 0x253427849d1819e 0x27562e4825e93a7)))) (q (q (q (w 0x176a495c92b0fdd 0x13a421b49d78b9a 0x16bc2da861513b3 0x139c30749db84be) (w 0x277e416873e93bb 0xc8a4f0c1fd0c65 0x18824f1c2b7130e 0x11ec21849e58bbe)) (q (w 0xa6c2bc447b88ea 0x18824f3c345067e 0x205a45ec31d117a 0x11843bd87770692) (w 0xe1428549e988b2 0x96a1c2c5cf0ae6 0x264a4f5c27b02b6 0x64428649ed8ba6))) (q (q (w 0x27c6265863293df 0x96a3bec5c70ef9 0x9dc12d49e793ce 0x12bc30a49f382b6) (w 0xb7430749f58b82 0x27de2ae85bf0bda 0x18524fcc67102a1 0x9fc12f49fb8ab6)) (q (w 0x27fe2ad861293fb 0x23aa10fc21f0641 0x16f44fe4a0182da 0x280e11c859893fb) (w 0x13c2502c13109b9 0x982503c87b06d6 0x26e43184a0982b6 0x282e2e589b98c5a))))) (q (q (q (q (w 0x932506c09d0499 0xafc1264a0f8562 0x284e13c82649423 0xe24270817b128d) (w 0x251e11c8a108713 0x27ca508c56313c9 0x108c04d4a1585ae 0x26e06980b3048a)) (q (w 0x13c2211c1e10abd 0xbe41124a1789c2 0x286e17d831c9433 0x121e26385f3090d) (w 0xfc61f883f30c65 0x9ba1f9c2b71175 0x287611c88bb85f6 0x162245bc16d116d))) (q (q (w 0x77c2af4a1f880a 0x288e110831c9443 0x8842c44a258542 0x28a6159824a944f) (w 0x28ae16b80b913e5 0x28b609580b90219 0x18524f4c9e90efd 0xffc26e489d913a)) (q (w 0x130c21f4a2f896e 0x2fc2e482609463 0x28d62e382609467 0x171c0ad80b304c1) (w 0x28e609680e8946f 0xc7a51dc4c90c59 0x20241384a3d8566 0x3400b86ba947f)))) (q (q (q (w 0x1aea520c7ad0026 0x2252521c0b3017a 0x266c13882f1011a 0x7f421342f184da) (w 0x56c121825c912b 0x214e1138852948b 0x142a523c4130885 0x11d41d84a498b9e)) (q (w 0xc2442f4a4b87a6 0x2745044a4d8606 0x18041e6839c949f 0x273a528c5530806) (w 0x2ac33049cf8a36 0x20241374a538146 0x77c14b81c494ab 0x292a52bc6110c1a))) (q (q (w 0x93430180230cc2 0x932525c24b0c0a 0x25d40a8423d847a 0x19fc27a867101a2) (w 0x7443044a598d06 0x110a52dc2bd0496 0x297606882710086 0x297e31b84b70881)) (q (w 0x4f609f813d1121 0x264a09fc0bf13e5 0x12dc319499389c2 0xf6c1b54a618ac2) (w 0x299609b834294c7 0x299e2e5863f0bb5 0x9dc2e382c91489 0x14341fb839094d3)))))))) (q (q (q (q (q (q (q (w 0x29ae24488ae87ef 0xdaa536c6990701 0x116438c4035806a 0x1a9a09ec13d0e2a) (w 0xd340a046a7869a 0x1a961a686a48283 0x108a1a6c34d09bd 0x18f44fb43e187c2)) (q (w 0x137e05f8a428847 0x291238ac2d71459 0x9ec51b47198b8e 0x1a2e2f6868a93ef) (w 0x6f2109c1250425 0x173c4cc41bd8776 0x143c2d285129333 0x144e12289f68a1f))) (q (q (w 0x267a31cc6390d15 0x16b44ec468b8922 0x12bc3088613131a 0x21a2d6c0c305ca) (w 0x1a942cc4087802e 0x194e09e8652931b 0x1bba4cfc63b111d 0xa3413649d98956)) (q (w 0x231428049f78516 0x7a60f481e7118b 0x10c2516c37509fd 0x10842274a378b26) (w 0x122c21744218ba2 0x4f433086530762 0x32412082709487 0x124445f842e948b)))) (q (q (q (w 0x29be0f78570917f 0x4f432a86670159 0x22e41f383a094e3 0x7240a94a7386de) (w 0xde1f0803694eb 0x253416c836909e6 0x1724031815904b6 0x143a53bc279017e)) (q (w 0xc2c3fd4a798aea 0x6823fdc0cf0986 0x144c3674a7b82b6 0x29ea53fc05f14fb) (w 0x5dc53e4a7b84f2 0x232453b8a7f14f6 0x1c6c3e382c910a6 0x152c48c413f827e))) (q (q (w 0x1b4a48cc5cf0a2a 0x1b8c009800d002e 0x3240688a708da7 0x10d41ad88928dc7) (w 0x4f42ff85530862 0x29ee255861494ef 0x7960f281ef0b11 0x187a53ec2b70c09)) (q (w 0xe0253fc5e50972 0x12fc42f4a818d3a 0x2442541c13d0972 0x4f43874911827a) (w 0x195609e86548e1f 0x195a002c13d0009 0x4f44494657827a 0x198609e86609127))))) (q (q (q (q (w 0x13d232cc13d0cb1 0x4f434144f5827a 0x1a1609e86848d07 0x197233fc13d0cfd) (w 0x4f432f465d827a 0x1a1e09e86868cbf 0x85a42fc13d10bd 0x4f40d84217827a)) (q (w 0xbc609e82f08363 0x8f2526c13d1499 0x4f4525423d827a 0x294e09e8a529497) (w 0x134209ec13d14b1 0x2dc3c54a5988fe 0x19e40ba4a858162 0x14b44c9467989ea))) (q (q (w 0x2a1e0b281a09327 0x19ca544c6550cc9 0x1f5a545c15109ea 0x1b3a546c5cb0b9a) (w 0x1f1c00b800d0026 0x2a4633083b0951f 0x5b413885950a01 0x2a56177880c9527)) (q (w 0x2a5e0b883091155 0xae2d985a10055 0x4422d0c5af10f1 0x230243cc1e103be) (w 0x1ac424c48c1828a 0x8c54544998cf6 0x22aa54cc24b049a 0x293442f89e503de)))) (q (q (q (w 0xaf415584910916 0x187c1f385849537 0x294c3524a9d8ad2 0x29c254fc37506ee) (w 0x2a44734aa1811a 0xac447648e7892a 0x2a8e1ac8a9091db 0x240c21780a70142)) (q (w 0x2a961bb836f0826 0x1f1a49ac1651269 0x5fc28a4aa788da 0x15242a789629553) (w 0x13ac01a84ec92c7 0xd62a68549076e 0xf041db83bd151d 0x6441d284ee9557))) (q (q (w 0x15242a5850d0a16 0xe942874aad8a9a 0x166c27684eb0322 0x15342a4854b155a) (w 0xe94292873a874b 0x2ab628b85230f3a 0x27b4557ca950f75 0x27b6296854d0a96)) (q (w 0x166c28681651155 0x152c214852f006a 0x2702558c2ef0a9a 0x594275850f06ae) (w 0x152c11c826d0b8a 0x14bc202854d0a92 0x2ab41778ab10f5a 0x8bc3698aa70fb6)))))) (q (q (q (q (q (w 0x1e741db83c1077a 0xcc44b149c193da 0x22e43dd4ab1864e 0xdb44d484b7088e) (w 0x15f447984dc9173 0x177c3f889e5096e 0xdb41d083ff1172 0xbbc2a6854b0a2a)) (q (w 0x8e4474826e8afb 0x13cc1b5802d0066 0x52c0b2857d0b36 0x15241db818f031a) (w 0x1e7421482ef0a9a 0x3a404e88568afb 0x9bc45580c5030e 0x2aac2be804f0472))) (q (q (w 0xcbc19682ef0416 0x1cec4f68331155a 0x1f7c55387db1382 0x114c557457d9562) (w 0x9ba2bec57d0f5a 0x52c11b818f11ee 0x4fc12d825f0e76 0x1724197820b017e)) (q (w 0x1d54177832d08c2 0x1f6c55683270afa 0x6644f748b9954e 0x142a474c54d0a96) (w 0x15342a5850d0096 0x23de0b2826c91e7 0x6240a585c704b9 0x82c0b281950e76)))) (q (q (q (w 0x16da4e0c5170eaa 0x14541c783530b8e 0x153c00788f31382 0x1d542a683c10a96) (w 0x16dc04a868c91e7 0x15342a7803104be 0xc9c19688f30b8e 0xc645c857d0eaa)) (q (w 0x256351869b0701 0x6fc01885cf0625 0x240c37f40318386 0x1a8a479c09d0172) (w 0x186418949c18282 0x14524f6c1c3037e 0x15342a5838f11ee 0x27be4e887ba91ef))) (q (q (w 0x27b44d484b711ee 0x8dc45c87ad05de 0x22e601885a90662 0x3a4474844d1551) (w 0x6fc2a580bd04b6 0xc9c2d480290a9a 0xc412288b90d1a 0xcb4197857d0eaa)) (q (w 0x14541d383908053 0x96c474817f0a1a 0x22e43468029017a 0x1d5401885a9048a) (w 0xef40df854b0afa 0xa6193832d0a9a 0x13aa018c0bd12b5 0x171c279815b0a7a))))) (q (q (q (q (w 0x5fe014854d0a92 0x15242a785c30c1d 0x116c1b5817e865f 0xc41db845d08a6) (w 0x1eea018c327065a 0x1eb424a87ad1022 0x97c37f809d017e 0x1eb20bfc5a90ffa)) (q (w 0x27421d3c0bf11e6 0x13e4136444d896e 0x15f62ef85990c42 0xbbc2be844d1351) (w 0xe9c12f82370826 0xa43e8832d02fe 0xcbc3ef80310f76 0x9b20bfc3270662))) (q (q (w 0x118409f873b02da 0x97c11b817f0f5a 0xc43dd82ef074e 0x1f44193832f0fbe) (w 0x171c19683310052 0xc60b688aa8053 0x26840bfc459151d 0xef41db8a95064f)) (q (w 0xa601487550782 0x15241b185c509d5 0x12f4488444d8a9a 0x6322bec6210fe2) (w 0x11ec33e460f82da 0x290c20380a30d5a 0xf9c01e83990b26 0x1414280861f0aa6)))) (q (q (q (w 0x158c4ae85df0b12 0xedc54786430fc6 0x1e1429f83c1077a 0x6240c6814f0fbe) (w 0x16fc0b687550f5a 0x147410585c70b8a 0x6e4119807d0e76 0xea429e4593837e)) (q (w 0x1f6a1d4c4f70baa 0x13b427983a90bb2 0x15342a481890296 0x164c0b6873b0a3a) (w 0x1de21d4c73b0416 0x1bfc3aa85938152 0x176615082df05b2 0x177c3f184d30c65))) (q (q (w 0xa842a584890c0a 0x27ba269c7df067e 0x18bc31985d1096e 0x187a356c54b0a9e) (w 0x158c2ef8589145e 0x1f7c26986ad0fc6 0x1f1c09c833f0bb2 0x22c2269c7ad0a3a)) (q (w 0x10bc0b4802512b2 0x104c4088a7f1506 0x187c28e87850a7e 0x26820b4c5630bbe) (w 0x1814145816908b2 0x12dc1f384dd0912 0x187c2a9855507fe 0x177c508895d0b12))))))) (q (q (q (q (q (q (w 0xedc35687e30ac6 0x1cec28e83c1077a 0x258c3ef8a8f0f5a 0x82c26983390666) (w 0xa41e083bd076e 0x1cec0df81b90466 0xd8c29e41698752 0x15342a484ed09e6)) (q (w 0x14744db43398b8a 0x82c0b483390296 0x217a0b4c73b09ee 0xdd449343398aaa) (w 0x1eec234879d06c7 0x5a439d87c708ae 0x1f8c2e5862e89a7 0x153c1d4816909a6))) (q (q (w 0xcba0b4c0290a96 0x6fc3ef89210c7a 0x1e7429c844c865f 0x33c3fa88010f5a) (w 0x18cc2e884b70f76 0xea62a7854b0c5e 0xea4226c643151d 0x5a41db83c1077a)) (q (w 0x11ac3ce43a98052 0x134e41a84050f8e 0x17662b1851b143d 0x17643ce8469151d) (w 0x17661e083bd076e 0x82c2ec84d30fb5 0xf041de822f0da6 0x1f8c0b48563076e)))) (q (q (q (w 0x173c31741698752 0x134e3308a808753 0x17663ef89f50dfd 0x1b4e0628a470f59) (w 0xc9a41ac4590f8d 0xf041de83b70ff6 0x173c226862e864f 0x152c2a783270fc6)) (q (w 0xa41e083bd076e 0x1102014c1690fa2 0x173c4e541698192 0x11362ef89008783) (w 0x6fc0dc85330461 0x6e411845338052 0x14bc45cc029037e 0x15342a488ac91d3))) (q (q (w 0x235e46b826c915b 0x1bfc06080b50d19 0xc7415082b904b6 0x267c31b87df05de) (w 0x82c2a5854f0b9e 0x5ec3e380290eda 0x64645c81910326 0x235c190811904e5)) (q (w 0x5940c887e305f6 0x646014876d0416 0x644286859b1159 0x64645c854d0a96) (w 0x1bfc286859b14f5 0xacc15881650fbe 0x153c18e88ab0542 0x82c2a685490a96))))) (q (q (q (q (w 0x18da0c9c0290eda 0xbbc17d87e30b9e 0x1d52479c54b0a9e 0x23cc3e381910326) (w 0x22e429780290eda 0x1f8c17d88628323 0x1eec474850d0b9e 0x15342a5804b071e)) (q (w 0x64425b80290eda 0x111c0c8419386da 0x64e1de81930722 0xef62a588e90a1d) (w 0x654524888d0fc5 0x15342a583bd02ca 0x12dc45c80290eda 0x14cc1d241918322))) (q (q (w 0x64645c81910326 0x74c4df899b10bd 0x16442c685e50796 0x200c4ae8589133a) (w 0x1e1429f85190ac6 0xbec0c887d10416 0x17620c9c0290eda 0x153c15082b10566)) (q (w 0x29ac30a41958a92 0x1eb42df841309d6 0xa8415981950fbe 0x6562a685490a9e) (w 0xdaa1d2c14b1145 0x444038806b08d6 0x27424486ff0f8e 0xbac43888d111ce)))) (q (q (q (w 0x16fc1ab87ad0fbe 0xe9427684ef0b8a 0x6e40ca83230242 0x15342a483b70386) (w 0xa43b682490416 0x1c441a87ba80e3 0x153c264863680e3 0x171c45641958a96)) (q (w 0x1db2038c0710eaa 0x82c18e802905f2 0x28ea175c0290eda 0xe962a5854f0ba2) (w 0xef615182af0d09 0x97413080b905d9 0x14ce0e181b90a1f 0x16a2ecc3751255))) (q (q (w 0x34449d405b9512 0x1c4118483586fa 0x1c601481bf0372 0x1802431c6710cfd) (w 0xdaa446c5e10916 0x3a21dbc3b708c2 0x1c01984590c6a 0x18ec09a8533076e)) (q (w 0x15342a485c709e6 0x118436945338052 0xacc175463581d2 0x67429c85330eaa) (w 0x8c43ef819f0332 0x6fc0dc863b046a 0x1f1c03880290eda 0x14ce159877885d7)))))) (q (q (q (q (q (w 0x13ca369c0290eda 0x15242e380bd076e 0x41c30643b78a9a 0x1f7c4b185bf05d2) (w 0x2741db87550da6 0x70c2a781b90c6a 0x1f441ba80290a92 0xe943dd879d0322)) (q (w 0x67429c8235026a 0x6fc0dc819f0332 0x1f1c17580710052 0x5b44c0826c820f) (w 0x6e408382308323 0x22e2083c029037e 0x972038c0710a6e 0x286a0ccc59b0b52))) (q (q (w 0x41c3f1820b0326 0xa43b680710fb6 0x1c634286c88053 0x11ac3dd83750f39) (w 0x177c301410788b2 0x67617f8a108327 0x92a0cfc2a10499 0xbd44ce42318476)) (q (w 0xbae0b5865885d3 0x174c4c942f58cfe 0x6562e8819485ff 0xede2f084750c01) (w 0x15262f182ab0c05 0x19fa1e5c3cb0ab1 0x72c42f46d38ad6 0x22b62ef89148fb7)))) (q (q (q (w 0x190c0e183110329 0xc720cac1bf074a 0x22e615b83a5843a 0x23a62c481cd0b09) (w 0x1982438c35710e1 0x197c33a48f78086 0x24461e4858a9203 0x154c30083c90b09)) (q (w 0xf9c1f5839c9243 0x24064808174924f 0x222e26180cf1115 0x1ab245fc413117d) (w 0x6fc31d86ad8622 0x24ae23087ad0386 0x2a9c29e85c70069 0xd42e789ba806b))) (q (q (w 0x6fc2a5854f09aa 0xd623584610386 0xd40e181bf0d59 0x1a3201ac4610f5a) (w 0x135602f80630a26 0x153c26d84d71009 0x6fe0e181bf0a96 0x23cc48c816504e5)) (q (w 0x41c3fa87d1096e 0x3a431a80c506da 0x6fc01a827b09aa 0x1eb449587df074e) (w 0x70c39081b908c2 0xd63b687e30a9a 0x1f1a083c16d11b1 0x110a01ac327006a))))) (q (q (q (q (w 0x14fc3fa84bb154a 0x1eb424a84130f0a 0xcbc23584610f3a 0xd1416b86ff019e) (w 0x4dc01482790c86 0xc9c3f187c7006a 0x6e608c831e806b 0xd43aa86f10ed9)) (q (w 0x70e0b68890837f 0x153c54a83a90fa2 0xcbe11c86430a96 0x1cec1408a950685) (w 0x6fc09b8643065e 0x1f1c01480350eaa 0x1eea014c3270fc6 0xc9c3f18029032a))) (q (q (w 0x163428040298f8e 0x6560b58a70806b 0x6fe06788090e8d 0x19fa193c0d10cb1) (w 0x5cc41a432f93f2 0x22ac0c2824a874f 0xd6c21a44d5863a 0x136e0e9858a89af)) (q (w 0x13b229fc5b5089d 0x2ac32c454b8b7e 0xf4021818c8a9b 0xf9c2c4454f8702) (w 0x3f418e463587da 0x154c2c540fd8642 0x11e42cc468d8d16 0x1a04359849a8d5b)))) (q (q (q (w 0xebe1d7849a8d03 0x122c37fc5e10c09 0x1cee021818a8e43 0x18823aac5e30c05) (w 0xb94426476d85f6 0x1d9c3b887730b8e 0x17ac2cc47858dde 0x183c53a818a8bd7)) (q (w 0x13d4269867302da 0x62c53a818c8f3b 0x8444c386868f5b 0xe5c32947bb8b16) (w 0x22fc1d847c78042 0x1f4625c84bf0bbe 0x1f7e1d880c90cc1 0xdd40b688a10ca5))) (q (q (w 0xdbc54847e38f8e 0x19241a2480586b6 0x8844b3480985b2 0x12342498a909143) (w 0x744cb48f3814e 0x74011818e9257 0x151c2a285989277 0x256e270891892b3)) (q (w 0x19fa4aec3590761 0x4dc404420f841e 0x179c182496384f2 0x26060a78856860b) (w 0x4ea040c08100b5 0xd7209dc239029a 0x1acc33d869306de 0x1a4e1e6849b0d62))))))))) (q (q (q (q (q (q (q (q (w 0x1ace1b783751381 0x22c4347837b0699 0x17f42cc86b306ba 0x17aa1bdc3cd0d26) (w 0x17ae1b786b30d3e 0x19fa4c3c6a70b31 0x1a8a4c9c21b0422 0x83a4cbc4910916)) (q (w 0x16fc415420f8432 0x20ae4ec87668433 0x19fa118c2ab0461 0xeba4d4c2f305fa) (w 0x2040c643af875a 0x45c08982948103 0x2064f48080936f 0xf3440286a70d59))) (q (q (w 0x8e44ac84310866 0xe8a4ddc3750826 0x194a4dfc8ab030e 0x272e2188433079a) (w 0x276623c828f0d5d 0x26fa4c0c0ab1301 0x126c35783c90526 0x2a435a842d08f2)) (q (w 0x22ac0f3818c8527 0xec42f4813d02ce 0xa4c217839706b2 0xdbc11c8413029a) (w 0x72c1cb818e8527 0xa3c4ec82c5085e 0x8e420982930496 0x2574217428f8152)))) (q (q (q (w 0x166414789970bc2 0x104c11c8959153e 0x1f2a147c36f0d12 0xa4e3e6874f105a) (w 0x412162c9910ea5 0x8fc4fb826d0522 0x5b402d807f041e 0xeb41e884d30f3a)) (q (w 0x27a432c842d0ca6 0x1fe2c8860080b7 0x2012082c27904b5 0x294a107c35906ee) (w 0x83c1d88443019a 0xa46051841306b2 0x1cea1cbc4c10976 0xeb60668443007a))) (q (q (w 0x22c41e383cf0b15 0x12ec0558635072e 0x1a041e9891088f3 0x110a2f4c63508ea) (w 0x19243e64689819a 0x18f431d87668e77 0x1e7439d87728f3b 0x53415d82508e77)) (q (w 0x110c06486549223 0xf3424d86930d62 0x24e06480928937 0x16641f685050d4d) (w 0x1aa44dd83b102ce 0x272c330813b027a 0x3ec049800509ea 0x29744ac89810552))))) (q (q (q (q (w 0xf3411c824d08f6 0x53420984310866 0x10cc23d849b10ae 0x29744ac89810862) (w 0x134a002c4130472 0x110c138813b82da 0x104c06784c1072e 0x256424dc0a30472)) (q (w 0x1a4e4f484130472 0x110c138828f0275 0x294c11c8413019e 0xebc26180a30cb2) (w 0x2a43788693085e 0x27440028a530d6a 0x104c11c8a5d1302 0x61c1d0400593d2))) (q (q (w 0x1a5c352835d0a0a 0xddc029839e8277 0xc7408d8322851f 0x198409d46938442) (w 0x1f7c06483e707da 0x17f41bd85990886 0x215c23d824d0922 0x26044b284310866)) (q (w 0x104c11c8a5d12b2 0x256426089968277 0x297409d80a30cb2 0x26044f484130472) (w 0xdec24d842e86f7 0x144e889e90276 0x8e452e89591302 0x3ac04940058826)))) (q (q (q (w 0x186c2b1898681d7 0xdee1bb86888277 0x1eb41ae86950ce5 0x110c01d803f0742) (w 0xf9e00083eb07ce 0x14c3d6803f0885 0x1a7c458867306ee 0x153a1f3c00107ce)) (q (w 0x33453a844306fa 0x29c47983ad051e 0x1a0433986990142 0x10b4209869f0cfa) (w 0x13041f38a90819b 0x284479428f8976 0x904402809486fb 0x23643a3844302da))) (q (q (w 0xeb620980cf0982 0x3ae147824101d5 0xeb224dc61d0b31 0x11ec46c816b1142) (w 0x104c2188433079a 0xd6c3f18380875b 0x19f407586990006 0xeb416283e70d02)) (q (w 0x33c26184c10886 0x10cc1e6848908f6 0x267a001c4130862 0x25b2075c5cf0aea) (w 0x90424d82c58192 0xe0413484428937 0x9c1ad80210316 0x1a9c24d85990cc2)))))) (q (q (q (q (q (w 0x62a134c4bf0826 0x291433080270042 0xe4f480028937 0x88449d80fd14e1) (w 0x83c269461b93d2 0x5ac30d44d3804a 0x186e17c88d9058a 0x1bb43a480a1041d)) (q (w 0x184416f861d88d6 0x12ac30e467d8ea6 0x1bb230ec7530cfa 0x334308849305be) (w 0x17b430e842f0912 0x1d4c3ad87430b7e 0x1cec4f484130e9e 0x1dcc09b8a128c3b))) (q (q (w 0x19f639d87270f9a 0x23c16283010bd5 0x1304261828f1162 0x9406784430976) (w 0x4dc48e833e8bd7 0x26ac344c02904f2 0x1cec42282d904f2 0x25da34ac67d0b86)) (q (w 0x9e43fc825f0b52 0x1c6c3b3842305b2 0x1a52354c0290b86 0x1aa44f485eb06b2) (w 0x33c221861d0cfa 0x130425d861b0826 0x12dc001809d0986 0x1dac16c86888d2b)))) (q (q (q (w 0x124c3c246b18e3e 0x10bc24480cd105a 0x19f435486b10d2a 0x27a430d873b0c3a) (w 0x130c001809d096e 0x33c22184bb0982 0x11ac3d0461d8826 0x1f7420985eb06b2)) (q (w 0x262c4d886888bd7 0x17ac21780cd0926 0x186c3b8864304f2 0x1d643e589370b8e) (w 0x130425d861d0fba 0x2744f484130872 0xf43d640cd8006 0x110a30dc16b0bd7))) (q (q (w 0x195c068816b0bd6 0x15740b145eb8cde 0x40c07f831e82c7 0x274400280cc81ff) (w 0x187633e875a8207 0x712337c0290ff1 0xa433141c58052 0xb9e01482e68cc7)) (q (w 0x225a33ec0291195 0xa446446958052 0x1ac601489248d53 0x15e236cc0290db1) (w 0xa44b045798052 0x1eb6014889a8f0b 0x323efc0291211 0xa4487400d8052))))) (q (q (q (q (w 0x201601488668ff3 0x4a116c0290459 0xa400b40138052 0x1d7e014875e802f) (w 0x279a433c0291239 0xa452b48978052 0x214e01488529137 0x2302043c029010d)) (q (w 0x19c44c940298052 0x297430d854f047e 0x17ac269820f0d32 0x1662269c0250826) (w 0x17dc081454f847e 0x291449580ac8bd7 0x23060e881528c37 0x16142b882110b15))) (q (q (w 0x232e10d85889193 0x1a241a181fd0d51 0x23ce3218279026e 0xc04465c8cb0d05) (w 0xb141ca8a6f02ce 0xa3c45886c7148a 0x130c01289e90f12 0x274400284bb0982)) (q (w 0x22c620980cf0886 0x9e411b85c71151 0x1d4c4ac876b0c0e 0x134a303c5410a8e) (w 0x13044f487bb0142 0xf1c06784430976 0x33430388b1079e 0x1404e842d13a2)))) (q (q (q (w 0x86c2c344d38826 0x166418085f90d06 0x153a2fcc08f058a 0x86c49d454f8bc6) (w 0x86c2fc80ac8437 0x29bc0b3854f0d06 0x19a40a086c70c36 0x125424889970f12)) (q (w 0x1426184c1019a 0x104c269842f13d2 0x1ff437e421b93a2 0x17e611b85c7092a) (w 0x1d4c4ac87dd0ed6 0x104c269842f0436 0x1be210dc5eb000a 0x18ca269c12b026e))) (q (q (w 0x19a6433861b91e6 0x2023ddc64309a6 0xf4408d811f00b6 0x9cc4aa8443078e) (w 0x274420980cf051e 0x144f4892b14e2 0x10bc0b68a45106a 0x20d44958a71092a)) (q (w 0x14209816d148a 0x181a02dc21b13d2 0x1d4c4ac876b0bf2 0x274002841300b6) (w 0x16e00289d1019a 0x1a9c1ca854f1195 0x59c0b68a6f0702 0xec4363869b0936))))))) (q (q (q (q (q (q (w 0x13043c48443132e 0x10c424883e7019e 0x10cc3b585eb0ee2 0x2744002805b08f6) (w 0x9a2040c41313d2 0x1a7c24d869b02da 0x12fc2ef87d1132e 0x11ec24883e70102)) (q (w 0x1dac3b884310866 0x27a400289d10826 0xb12040c05b0bd6 0x3361208093023a) (w 0xf9c10787e30129 0x27a400289d10826 0x1bf405c87ba823b 0x33408e87c50fc2))) (q (q (w 0x26c406784c10886 0x20425b82790b8e 0x240c4e8847b0866 0x16c20984310922) (w 0xd6c066828e8103 0x1d3c3a9846b0e92 0x10c421984910102 0x27444f480050826)) (q (w 0x144e8800300b6 0xe4e884c300b6 0x16640c484fb0d4d 0xadc2fe821702a6) (w 0x1a7c3388693054e 0x23c22183eb132e 0x142098a711542 0x274423a800313d2)))) (q (q (q (w 0x88449d405b8922 0x3363c680028103 0xbe446c82c50329 0x14209842f004a) (w 0x16066800313d2 0xc02d816b11b1 0xc0408005019a 0x27a41d680031142)) (q (w 0xe081800313a2 0xb0a002c5810745 0xc0442f405b8cba 0x33614987668103) (w 0x1cd443386430c35 0x8e452e41038e0e 0x40a08fca53023b 0x104c39a813711e2))) (q (q (w 0xb5433741958006 0x9a61a183450437 0x8ac354866f067d 0x1822134c269044e) (w 0xae15082610056 0xa3e4f9815b0b8e 0x1be2149c5c713a5 0xf3c19c42c3942a)) (q (w 0x181430481e30bc6 0x19ba1c0c2a10d62 0xeb619f83450456 0xc25b881f0329) (w 0x14602883a0832b 0x166435381710a09 0x161c32985fb072a 0x1584105868d0b12))))) (q (q (q (q (w 0xa8427a86330682 0x2a641558683152a 0x8e408e8a5b09ea 0x1bac09587350c86) (w 0x65439480a90146 0x1cfc218842f004a 0x12dc00184130e82 0x50c51a419593d2)) (q (w 0x4dc33443cf828e 0xd5c36d43d18c86 0x27cc4a682a1085e 0x104c3e5815b0b8e) (w 0xa0404e83cf07a2 0x296c54c43d1896e 0x21ac05484d287cf 0xe0455286ec8937))) (q (q (w 0x181423e84c1102e 0xeb43a482a111a2 0x1c243a7864308d6 0xe0614089e90eb2) (w 0x18241508a950675 0xa4423c86d50416 0x13040558413085e 0xa4421744798976)) (q (w 0x11e43e5846b0f42 0x27a420984c10976 0xf4424d83810502 0xe5c3ad4291832a) (w 0x1f3423587a3051e 0xa443f4842f06ae 0xa044f48413013a 0x96a0cac811032a)))) (q (q (q (w 0x1da2015c5c70056 0x2104297828f92aa 0x56c01542918e56 0xc1c406402b903e) (w 0x2a64155867f0703 0x8e408e8a5b0cb2 0x9401587430146 0x104c04e842f06ae)) (q (w 0x1dc4001872b0eba 0xd0a015c811032a 0xb340cac66f10a6 0xe5e31e83ad05ba) (w 0xf46140870910d6 0x209223cc137072d 0x1bac2c0c2df0956 0x27447987290152))) (q (q (w 0x108c33786330862 0x104c38387350b7e 0xcf22f5c63d0006 0x26ac21188530cde) (w 0x18f42e182d914d2 0x16fc2c045f98502 0x2c008871b0032 0x126c0548397002a)) (q (w 0x17e421883d10502 0xac25b84130bd6 0x43414d88528033 0xb7c255887d067e) (w 0x27430e80a90e0a 0x4dc39d82810e4e 0x29a4429429b8f9a 0x10c22c0c8090937)))))) (q (q (q (q (q (w 0x104c00c87410536 0x1e1a00cc02b0006 0x170c50485a90486 0xc39584b70bd7) (w 0x173c14745f9813a 0x8641698787019e 0x2a4377882b108a 0x104c2fc8743051f)) (q (w 0x1cec3b98811096e 0x10c2169c0190056 0x1cec169885d051e 0x104c01580190ee6) (w 0x214200cc4b70006 0x104c08f402b8b36 0xa3e4f18682823f 0x474051823907cd))) (q (q (w 0x262414742d38566 0xc8c0f3831e851f 0x14e414941e7851e 0xd72147c7a102b6) (w 0x79c093805914e6 0x195427a86970cca 0x1b8c06882b90cc2 0x19ac16280ac80b3)) (q (w 0x79e1d882f90f1a 0x10c32e82f704e5 0x2b60568a710cce 0xbdc27d86850d49) (w 0x23c1628a450b32 0xae43718443015a 0x79c23e872114fa 0x110a056c4c1011f)))) (q (q (q (w 0x33c46c82c511ee 0x12ec0f3c3b105f2 0x27a400c82938982 0x2044209842f004a) (w 0x22fc2c8874686bb 0xd5c04e828f07cf 0xa3e209842f06b2 0xd7414783e70e7d)) (q (w 0xa3e40880190006 0xfac221808d00b1 0x10bc01280190006 0x27a404788110826) (w 0x104c21780250492 0xf9c00c89891022 0x14bc50b40598032 0x16413d873e811f))) (q (q (w 0x10c202cc003051e 0xc056841305a6 0x10c4217802513d2 0xf9c00c89890826) (w 0x72418e40ad8032 0x5d2147c24b1532 0xabc34142d389f6 0x1bc43ac435d8546)) (q (w 0x16600c8059015a 0x1cba056c2e513d5 0x8742ac43e788d6 0x267c2b085850b12) (w 0x196439b86c30b9e 0x17dc1ca837706ea 0xd6400189e9102e 0x21dc37580a107ce))))) (q (q (q (q (w 0x1d0439a85ed0c76 0x87601284b70006 0x17ac4a6860b09e5 0x9ec2e1815b13d6) (w 0xf9e11b8746872b 0x87413d815b04c2 0x10c4217809d0b86 0x16602c80190826)) (q (w 0x11ac3a483590525 0x10bc01289e90e9e 0x104c00c80590862 0x86200cc0190de2) (w 0x17fc2c3405985ce 0x260c0f78219863a 0x236445c823f10be 0x1caa10ec2f90e8e))) (q (q (w 0x190c44b41038206 0x11f605c871505ae 0x1a0a27dc9df0e55 0x1e2418f8213056e) (w 0x89437042138922 0x484436812905f2 0x1be405c82c28ab3 0x84e09282128587)) (q (w 0x101c1f981e510bd 0x8fc10984710726 0xbe440388d90e8e 0x19ec35582c30ece) (w 0x2e405687cb0922 0x175421c84290df2 0x1cd426089e908ea 0x69a0f2c0cf0006)))) (q (q (q (w 0x1e5c033815b0a72 0x5940538433041e 0x236414982c50886 0x125424980cd05f2) (w 0x1cd413d80cf03ca 0x11d424480030826 0x8720f2c9e90032 0x33c24884c108ea)) (q (w 0x87442e8102843b 0xc37580b9025a 0xc7a081c495096e 0x1b5c17c8213054e) (w 0x4dc09681350dde 0x29e2109c4950242 0xb8445380290522 0xdb405c89eb059e))) (q (q (w 0x56c047421d8886 0x8743b442918b8e 0x1d84001841312aa 0x125413d847d08d6) (w 0x22e442f421d8912 0xb0e021809502e2 0x29bc0ba89830431 0x265c33b800306ea)) (q (w 0x5d652380430032 0x23643a3823f0586 0x11d410e82f9148e 0x1b1c1098103019e) (w 0x79426084910f12 0x9a210cc01913d2 0x5d40f8421d8c86 0x87437782f911b2)))))))) (q (q (q (q (q (q (q (w 0x9ec10982190dd2 0x1e2436380cf0206 0x27a400c84950922 0xfc2081c1e50982) (w 0x1fb437541f183f2 0x18ec42688650542 0x1cfc27d85ed0b86 0x84e00c84890006)) (q (w 0x8663778a190dad 0xb0e31d827b0bd5 0x7c64b881f10341 0x4dc3b880df0585) (w 0x217c15a87ec87e3 0x10cc107809502e2 0x110c021823f014e 0x23643a382c50526))) (q (q (w 0x124c1f8809585f2 0x4dc09681350432 0x11d425b84130242 0x84c06784c10032) (w 0x2b43b8420f93d2 0x2b613d80b908fa 0x2b4381882d0ddd 0xdac1ca87a0815b)) (q (w 0x7400d846b0746 0x110c0218a71013a 0xbe446c82c50866 0xf241e680ad062a) (w 0x104c2148681078a 0x7606789e90912 0x2b641687250439 0x1af4243817703e1)))) (q (q (q (w 0x95c07085a701de 0xb0c3c380b3017a 0x13741eb82d10f5a 0x170c31d860d109a) (w 0x2b43b8870b0bda 0x3dc249809504f6 0x33c109820f003a 0x27a426081e50206)) (q (w 0x11d424484b70826 0xb6c0ca401d8032 0x25632183ad0596 0x1b1c17c817511b1) (w 0x104c22183eb0d3e 0x33c00c849108ea 0x1d142358749015b 0x2543a180ef8e9e))) (q (q (w 0x4b438480030e52 0x643a784950dda 0x3bc42e4103803a 0x3be00e81030006) (w 0x1d0a081c01d0e9d 0x1e0c40b417587a2 0x18ec02c40eb81d6 0xdf41ad843280b3)) (q (w 0x104c1bd847503ce 0x1bb426081958926 0xc39481750e8a 0x3bc3ac846b0e92) (w 0x16400e81030032 0x1d64081846b01d6 0x6424484b701de 0x20200ec01d0e12))))) (q (q (q (q (w 0x20343bc8307057a 0x1b3a02cc3b1023e 0x162075c0b1016e 0x12444f484750982) (w 0x3be00e801900b3 0x1abc33a82d30b31 0x2ac051811f0cae 0xc1c18083cd0866)) (q (w 0x203434082710886 0xc07784c1019e 0x104c08e801908ea 0x3be00e89e90472) (w 0x3ec15d80931515 0x215c1268433004e 0x8e44f480ef0152 0xc209801d023a))) (q (q (w 0x1643ad401d8032 0xc3a087731456 0x7400c84950e0a 0x11ac05687a280b3) (w 0x16400e87cd0f1e 0x1dcc50c86e680b3 0x1f340908137026a 0x2e44f54093803a)) (q (w 0x16043b940ad85ca 0x211a077c7cd0e4e 0x2b4382878f032a 0x24c13d80ef0032) (w 0xc3a080590fd2 0xcfa00cc4c1003a 0x1cec140829b033e 0x20343a382ef0ee6)))) (q (q (q (w 0x24c00c875b0472 0x743a080590fd2 0x134200cc9d10006 0x7649788db07f2) (w 0x168202cc4a312e1 0x85419040938ab6 0x214c0d540ad85ee 0x3be0ad8a690a72)) (q (w 0x3ee2e189ab0b01 0x40e0bb805f0341 0x98a08ec35b1545 0x15ac310411f8cfa) (w 0x1eb40fc81a082eb 0x663fd8018832b 0xe720cfc1d10495 0xa443e741e58792))) (q (q (w 0x1ce42a28543145a 0x79e1ab80030032 0x7c62e38a4f0865 0x79c3cd846b0f89) (w 0x151c2cc823703e2 0x104c00187390a8a 0x1d4c13d80190ea6 0xe00c80030e72)) (q (w 0x15142a384131405 0x1442001c0030032 0x15ec286401987ee 0x16ec29b8a6683cf) (w 0x83e1e6868083e3 0x10ca0cac2570329 0x14c44eb4213823a 0x95e0ab88cc8433)))))) (q (q (q (q (q (w 0xa4e204840b0e59 0x166214dc4c30fe9 0x104c2ef84430d66 0x2462161c48b0922) (w 0x25541b687d302f2 0x1f9c3918413102e 0xb8411b82c305a7 0x9844a6867d059e)) (q (w 0x11ac05c879f04b6 0x1c040ad85c70e46 0x24c43f342c3892a 0x1f244f482c286f7) (w 0x204c16942c38006 0xb3c170879f129a 0x1c8c23580b90cfa 0x2342169c2a102b6))) (q (q (w 0xbb40ef84f306ae 0x171c130894d0486 0x24f415085f702b6 0xb4e18a841305a6) (w 0x104c169893d13d5 0x33c00187c90586 0x4dc10e837a8587 0xb0c3b787c90e46)) (q (w 0xb9449c42c38006 0x1cb4253809285a7 0x9842f584cb098e 0x24e31d815b0b8e) (w 0x1d7c0d0819513c1 0x18343d6855b02ee 0x17b40ad85c7109a 0x122440841958c76)))) (q (q (q (w 0x2f43c5805f032a 0xa6c3f38093013a 0x144c3f28723062a 0x214c4b140938006) (w 0x1c8c049876f14d2 0xc3e480030fca 0x65646681c48127 0x24e16180cf0125)) (q (w 0x1eb438c89450329 0x6560d381ab03ee 0xa6e0ad80670a72 0x157a097c12f0675) (w 0x13c427682c387b6 0x2534170853706fb 0x56c2de80b904b6 0x77c16142e18126))) (q (q (w 0x27ac4a684f109da 0xb0e0ad85370b7a 0x1be21caca6309d9 0x11b41d6c4131226) (w 0x24c17082c3013a 0x2e433e825a8587 0xf2623687ca85c3 0x1e1a161c0930586)) (q (w 0x16a412d82d105b2 0x158428643d184c2 0x21bc0ca43d78c42 0xd54503419582b6) (w 0x144c0ca806300be 0x16f4214853702b6 0x6521f8c2c30126 0xb0c1f8853b00ce))))) (q (q (q (q (w 0xcc53140938126 0x984019c4f109da 0x198a161c5a50b52 0x154c19c43ab8756) (w 0x127c25480168673 0x7c440c875a87e3 0x7c600180930eae 0x1d3a1fbc5b910d1)) (q (w 0x1882049c09303e2 0xfa42c341f183de 0x20bc04943e98b16 0x267a049c1830006) (w 0xca203c5730b9e 0x24a205c9f3128a 0x9c439447d8de2 0x6060fb8180890f))) (q (q (w 0xdea268c1ab034e 0xc3e4876f0c86 0x1516498877289f7 0x1f322bdc64b0c7e) (w 0x15ec3b386411262 0x217a27dc47d09f6 0x1f922bdc4910916 0x11f400184fb103a)) (q (w 0x16064fc89a889f7 0x24c2d0c6f10edd 0x259438045a78006 0x4dc49887e7012a) (w 0x60c40d87230826 0x24c3f285a7062a 0x169e00187c90006 0x169a2f5c5bb0431)))) (q (q (q (w 0xa1c2f545f988da 0x176c2e585448bd7 0xc40d883f0b76 0x11f42d384fb0306) (w 0x17e62fc87ca8a8b 0x4c404a45458a8a 0x4ac3588344812b 0x186e2fe84308c0f)) (q (w 0x16ec2ed85cb11f5 0xa0c27d89310a6e 0x13ee2fc85a70a8a 0x24c40c86f11079) (w 0x151600184fb0bee 0x1f9a1c4c5390711 0x83c21845a79032 0xe5c48f45f98866))) (q (q (w 0x60c3b7881b026e 0xdd440b461d8e46 0x274232bc7d30ca7 0x13ec3e4847d0c3a) (w 0x27a4109447d8006 0x13ee23687c28427 0x1a0230ec2870432 0xc642c546638806)) (q (w 0x16625880588ccb 0x2082334c46d0ecd 0x11b438d466b8ca6 0x1514335861c8ceb) (w 0x11b439a45458b72 0x19ae0fc88048c3b 0x151430e816d04e9 0x248c3e142758472))))))) (q (q (q (q (q (q (w 0x1a062dc846d0cef 0x82c0c7427584ea 0xfd41f784dc8d1b 0x19a4142827487df) (w 0x137654a862e84eb 0x108c33746698bda 0x271a34bc6310d27 0xcfc3378015028e)) (q (w 0x20942f6812b0946 0x19bc23f892e8d4f 0x138c35386e9096a 0x212431c88250846) (w 0xa1423685b90bb6 0x24bc25b843e89c7 0xdd440a46a78cde 0x282a357ca8d0d57))) (q (q (w 0x209425a83bb08fe 0x12d62f685b90c72 0x138a31cc2850d01 0x12d623684b501ee) (w 0x1c6c16e84130d4d 0x13dc25a837508da 0x23ec31c84290872 0x104c41086af1042)) (q (w 0xbbc01844e384ea 0x15cc1fc87690c62 0x1cac2e585ed0cd2 0x2a437780590a8a) (w 0x18bc1fc892e80b3 0x16430843f98bda 0x137202cc5ed0b72 0x1da226ec5ed0aea)))) (q (q (q (w 0x172c26e86398d56 0xb9c209846f0ec2 0x1c2c05486ef00b2 0x104c4bc861080b3) (w 0xa843bc42e78bda 0x138c3b9805905ce 0x277202cc5b904ea 0x16e412d89fd0b5e)) (q (w 0x11b42dc85db0e9e 0xb643a74275850a 0x9d6236827505cf 0xac26ec46d0e9d) (w 0x137213ac275050a 0x28c213ac27505b2 0x90c48544e386ea 0x26ac17181c50be2))) (q (q (w 0xcfc1a281f90e9e 0x37c17385b90bb6 0x1cd2334c28508da 0x255a1b1c67706c6) (w 0x11b41b18a8d019e 0xe4c2dc84390852 0x208413a8669050a 0x12d213ac0590a8a)) (q (w 0xfdc2e584390a56 0x11b41738429050a 0x18e213ac05904ea 0x16e420985db0a56) (w 0x1da2173c76104fe 0x172c2e6877309c6 0x1d0c237876105ce 0x166209805904ea))))) (q (q (q (q (w 0x17dc02c88191051 0x4761a3811c80b3 0x1f1213ac9110e1d 0x176a02cc05908da) (w 0x145c2dc8647050a 0x149c3b042e780b2 0x20a42ed881b08de 0x16e42ea85f71032)) (q (w 0xb9e17380590a2e 0x175427d851b1045 0x16617385cd00b2 0x20941ef847f0e59) (w 0xfe42ba87851092 0x108c337892f0782 0x169c173c5bf0e46 0xd8e02c80030fa6))) (q (q (w 0x17dc1b188191079 0x173c2d343638006 0x16400187d306c6 0xb9e2e782e686c7) (w 0x16fc275816309e1 0x20f417387e682c7 0x1643e985f71032 0x108e292872e85cf)) (q (w 0x1c1a25ac5250e81 0xd3c0b144e38a4a 0x11fc0098017001a 0x138c349892f07f2) (w 0x173c412884907be 0x145c2df84e1096a 0x1e142ba83c087bf 0x12d427183c18d26)))) (q (q (q (w 0x11fc00e43df87be 0x173c3498825125e 0xa041cb81370b7e 0x11fe21c8847003b) (w 0x1516388806710dd 0x173c2e5c5750a19 0x6a403384e10f46 0xb343c288530052)) (q (w 0xa042a2847f05ba 0x11fe124851707be 0xa041cb81370f85 0x1f5c38e85250e6e) (w 0xb9c1b1881908fe 0x214c01481a288ff 0x1384534815b04ae 0x19a614085448c73))) (q (q (w 0x24bc1fc813714b1 0x1a4c2e7882d0db2 0x170c13c89ab096a 0x149439b467787be) (w 0xf7c16c86768d03 0x743ad43df8d02 0xa0428b84390c72 0x1e6414d8750803b)) (q (w 0x19c0d446778502 0xb6442980290e92 0x19dc00e82dd059a 0x20641ef86690502) (w 0xd8c28b843908fe 0xb9c1b1852305ce 0xd940ae808e803b 0x7440c873a811f)))))) (q (q (q (q (q (w 0x8060fe8200803b 0x208c166c5190005 0x194c00e42dd803a 0x79c288401d85ba) (w 0xb762ad884883cf 0x1ae2173c5250005 0xd8e00b800d0026 0x102a1b2c5190ea1)) (q (w 0x172a1efc27702b6 0x102e2e781c50052 0x10944b883611149 0xe1420582470b6e) (w 0x138404786bd04ae 0x1da42df83890b9e 0x20643b985ed0a32 0x149439585230ec2))) (q (q (w 0x1dbc00185170e16 0x213200ec059003a 0x1bc400e40598956 0xd72123c757011f) (w 0x12c4306425789ea 0x8e4476435d8ab6 0x104c35587c28713 0x11fe1ad84f4884b)) (q (w 0x91c2e5c08f09b9 0x19de0a6824a848f 0x3d205bc0b711a5 0x12141a940f58906) (w 0x14c0c640998132 0x1662df805886a7 0x1082163c02f058d 0x171c2d64421899a)))) (q (q (q (w 0x16b629288a0890b 0x224a1aec5bf06b9 0x27a453846a78696 0x183e290860e8d5f) (w 0x1f1a359c9e91541 0x9dc07743498692 0x87613b821c81df 0x3ea134c27704d1)) (q (w 0x9ec14d40fb84ee 0x1a2632186888537 0xb0a107c347041d 0x150419c42c38b36) (w 0xd1e29786388673 0x7a21efc5c707bd 0x259c2f441e982e2 0x170c17288608bd3))) (q (q (w 0x170c25789da8c73 0x30e17280c304b6 0x3ea01ec03d0691 0xafc47340fb85b2) (w 0xd1e13b83468693 0xfda361c54114ed 0x172c47d852b04fe 0x104c35584fa87ef)) (q (w 0xfde40c83f71046 0x13ee20180551521 0xe7a2e5c3f70b4d 0x13ee293839d09f6) (w 0x29b236bc51d0311 0x1c42b846d98cbe 0x101c35587d280e3 0x213424e84a70e5a))))) (q (q (q (w 0xbe4091831b0542 0x21dc38089d1096e 0x1cf411087c90c76 0x170c00e83f70826) (w 0x208c2e585ed048e 0x102c16889b28637 0x56c27088cd0066 0x11f428b851b0fa6)) (q (w 0x10a441183930636 0x170c1fb87230fb2 0x2a1a123c5cb048e 0xf9c4fe42d18416) (w 0xfde08e84fa8637 0x1cd201ac0351005 0x148c211440b8a4a 0x14440b288d88847))) (q (q (w 0xc28b8a4706da 0x12d428dc5cf019e 0x7428c868109c2 0x12d640c82470006) (w 0x170c3d6896f0389 0x6b41518a988ae3 0x206428d875a8b97 0x91c00e84e1011e)) (w 0x11f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,4095645598861505208328),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,609136625549358436973267959942),(14,139094060081216),(20,1040433780048076967),(21,1112492474403037332),(24,56629010014249),(25,73753035303672658330419349),(26,4685968447862754230310),(27,76171071275208273185276037),(30,342312608973602825),(32,468430992672219143),(35,13825794191),(40,3837283095438648549383),(44,1148557008301424797),(45,262462633392378466706752110620),(56,311994441502579288907440308268),(59,62871780364736985262334088),(63,68726725247027),(64,262470492037476332793527386156),(65,6494006103054195196039),(67,981897982156251301),(71,1139537711398051925),(73,6235476935654773530676),(74,77077322904561673680732317),(76,117661972979867),(77,118209647952019),(86,4362461216),(91,8117414157133615865989),(93,81919253839900),(97,1139527816062607517),(102,8265132206217455206452),(117,123155839623302),(118,9224371956933029240979),(119,7416460411876467294344),(122,122608030015634),(125,9335065917328211648672),(126,292768063861006357),(127,418870503634346005),(129,6789194548878142374023),(130,869298094323564692),(131,56630687834153),(135,544759510679549847462585974924),(142,262470492295739760873408970758),(143,604169449632427742867517317268),(151,58337681405931764137042065),(157,14905541229739265114162),(158,17614035677211269466238532514847277060),(159,1008923427472842921),(160,26643054691),(168,1315075283132653572),(169,1315079681447600132),(177,76473118397796776538341508),(180,51682885648403),(186,69827176153135),(191,119861197521100),(192,126455716831366),(200,468430990793490473),(201,69827377856572),(202,9335097437577800917128),(204,1112492474403037348),(206,69827377815617),(207,490925348289396781),(216,307041168527758110209454997532),(220,427877702889340951),(222,113811198795911),(223,6308945985),(225,56630687711273),(226,102266259734690),(238,9445872497403912102053),(242,3837341644433029382212),(243,76775866388575340004229286),(244,57181517258799),(246,3355828239),(248,572024227046481959),(256,131407076245681),(263,37480611536681379444596764),(265,2150158272886847717547753259286534),(267,14905446628855839596585),(268,9445854496202427924649),(269,9408708777335999340706),(270,77077322904560024413290656),(271,292768063391268881),(274,35738288914449),(278,869296994543485073),(280,68723436593188),(286,2150098844208105591415719610859524),(291,139096274690133),(299,2150098845719558045365482201071620),(301,846777897163456660),(306,633901771793477300343650123924),(308,77380661164108104280064160),(314,2150098844208105591414070947512326),(327,1338799984786681399450123550998534),(328,127006747828393),(329,9150598490336890331256),(332,9298023808193998979227),(333,1139521218791415970),(342,68725651234845),(353,74659729605326637284892836),(354,5838979091),(355,108313439338637),(358,66527366406229),(360,6789163017631221293095),(361,1139511872942538909),(366,9445881522748867059900),(368,6789217066326187851933),(369,9445872477612233072813),(371,66526292647977),(372,69826370871355),(373,14647012054643396198404),(376,17614360195767043513140630773060124676),(378,2150098843603384418182525842767876),(383,130857387614409),(386,8523595835),(397,9187325324953037496385),(403,14647106643978392584196),(407,32038674249289998237212676),(412,37782953658532082238308398),(419,9335092938925975871650),(420,68725181423645),(422,26106183779),(423,887298196832829572),(424,896305396087570564),(425,3837251556495415623687),(426,124804368744580),(430,1153060609606656157),(431,1459212463857246212),(433,981897982156275784),(434,1035926878462746676),(437,954875284611965060),(445,1144050653183541335),(446,9298258019017209249956),(447,12027664488512367419431),(448,5838905391),(449,12027736550504854511622),(450,9408884439714182586569),(452,46733606690845),(456,963883583378350214),(458,604184865207686417045010022532),(459,77078355922229801415622816),(466,35738289143853),(467,57181517570055),(468,9445881521099197178046),(469,76171514132194375289446569),(470,8264843975289064824852),(471,1567320846287626268),(472,15053020595190753755202),(473,923326993851793540),(475,68726725271643),(476,932334193106534532),(478,15089914069593136472110),(479,986377388634980484),(480,9408979015304142626978),(481,119860593524899),(484,16913473660),(485,1639378441399312428),(487,101167217795220),(488,5192928284428424274104244937982100),(491,609136625549358410580089585726),(495,70125519857961785946972329),(496,16913375373),(499,12013199425),(500,59380607868976),(503,9445746396615621009568),(504,1013431426018943123),(505,68727664549933),(507,17614096571487847391850653825233993734),(508,9445881522749001294014),(515,9408979015306290381007),(517,123156577591401),(518,554659404659050865896937603208),(526,14647120165776485146642),(528,1148538315932745878),(529,109962438058089),(530,1035951065436692553),(531,139654017433774),(550,572025877857533981),(572,77078356066349938300493986),(573,52232909922324),(574,9150346227178059522133),(575,122406875511274444941312006),(578,1153060607123431581),(579,3136216737647807332357),(588,262471399174598936929398964252),(589,869294245764472994),(602,139099495915605),(616,70126183868677649702387846),(617,12953329692),(618,2398355985748044693545),(619,414377899861377029),(621,468418345805676589),(622,16711581748),(623,99515802632276),(625,92369916469353),(631,129757942939812),(634,1823994134176776196),(637,17614096554155175573891340048665821190),(641,3837386691975651647561),(647,5111771392894694571468327621066916),(649,12148088979),(665,68723839246356),(671,9076798001593164652694),(674,1044936279962443848),(676,68726724976693),(677,1139540463667921060),(678,119989023840511190087385094),(679,68726054076475),(684,15033704605),(687,138554371571884),(696,77380587498728999716487330),(700,105015844151461),(701,2535563671855448907461402672087084),(702,2576175541549621358745259415650348),(704,32038932580268223836233732),(713,46733271146525),(720,1116998268757925941),(723,1144050652847726677),(726,66527634661417),(741,163427732407193452979226296326),(748,3837386689776091471910),(756,37480537758713932323094556),(757,140754200354985),(762,1148555905367113890),(764,2515281261345102890347479655743508),(771,77378373727307819205804189),(775,544992182982221832),(777,1153060608667254972),(779,9002880406064584867988),(781,4612240007916302082068),(782,16711483432),(793,1153061708313116862),(794,57180980633648),(796,1139511872942481555),(809,56630687998025),(810,1751936540138848260),(811,9150620954450769649737),(812,1787965337157812228),(813,414377898519330836),(814,1751958533056086060),(815,1769972931565568044),(816,1842008532686258180),(817,2515281262251981717995589474992156),(818,3984965138267337367585),(820,1044941227764768840),(821,633901773675207330947912835234),(823,1148524020670759074),(824,3252517),(826,2039971),(827,270245118056177705),(828,252559716987521837668862312452),(829,14352044320389790793794),(830,851279847053607069),(831,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(835,309517654212963832241597022236),(836,77077322904563873509294228),(837,68725181653069),(838,797194311400980488),(840,3252549),(841,1148557006153965730),(842,9298258019017209512132),(843,633902378470293669816944828578),(845,3252551),(847,14942340130748496445506),(848,756685010740740136),(849,14610298737421724516418),(850,27381252195),(851,32039670540121858879045636),(852,869298644079460514),(854,441403896880578610),(855,1918587496001439842308),(856,869298643609600157),(857,1918587497101152796676),(859,80273342496875),(860,900800198816596040),(861,954843394345042004),(862,864771401797632064),(863,1134987379439861884),(865,2535571097077574703578763847958534),(866,1143994578694602878),(869,963850593599782998),(870,1035908187637710950),(871,123155101302916),(872,810728206269186100),(873,14610393324560650289196),(874,37782953658532082641051652),(875,463897152650002468),(876,2150187981331801415933833607741446),(888,5839003701),(895,68725651497020),(912,68725584339004),(918,1117012568181407864),(925,141304223744064),(931,5839003698),(938,68726724984891),(950,69827176546369),(954,8523538485),(956,4026966036),(958,828761848581095571),(960,292763116058705949),(962,1139516821281816738),(964,14942340133497879494722),(965,1116972980930379896),(966,8389140509),(968,544994933439070225),(974,141304359002176),(982,1139514621721690274),(1005,2150158270771006118243477641109550),(1007,633883637795502616463772221585),(1013,4362567712),(1014,4362567709),(1015,463922444504809545),(1016,69827377741886),(1017,8523849822),(1018,51682885672982),(1019,563009333223923780),(1020,633902376256405123706014400657),(1021,1040471),(1023,468430990793293846),(1024,463922444504735766),(1025,69827176489022),(1027,8254898198),(1029,4161183766),(1030,5838979125),(1031,9445881522748330311893),(1032,50583374045204),(1033,69827377725500),(1036,8523538517),(1037,101712879157288),(1041,983112),(1042,9408979022452780179644),(1043,14295564328),(1048,15034032212),(1049,688200),(1051,704584),(1052,123709420126280),(1053,15100198984),(1057,74357498236005668642955430),(1060,9445881522748867313852),(1061,69827176415297),(1062,9408979022453115945148),(1063,8560158544446727987336),(1065,869296994543542434),(1066,7822288786995836600404),(1067,3557064724),(1068,900801844728102964),(1069,1116974629257904180),(1071,262470492037476332793191841836),(1073,1319612968828518444),(1078,10805813312),(1080,108307734503444),(1082,69825901346878),(1083,9445872513899069612189),(1084,8744747577974843482260),(1085,1139538264241840292),(1087,35738154770464),(1088,1099005867595169901),(1089,69823350849574),(1090,7121289990348647751840),(1091,77078097897519443577815218),(1092,1044959372659728548),(1093,8523538497),(1094,68726725238869),(1095,9445881522749001547998),(1096,5838880806),(1098,139654017433777),(1100,76171071437359852419358856),(1101,633901773896676362166604251298),(1102,626473226745130336671731679280),(1103,69827377741889),(1105,4026966052),(1109,4161183782),(1110,69827377815646),(1111,108308070047826),(1113,69827377856604),(1114,69823350874150),(1115,69825901010985),(1116,68723839320109),(1117,69823350849558),(1118,4686036011750219300924),(1120,1315111018065862660),(1121,477901681466873214311259390062),(1122,495453140528119846),(1123,563009333223923732),(1124,906210193905181372408134221865),(1127,68725651431484),(1128,563000536661000252),(1130,1044959372659425413),(1131,69825297104934),(1132,5839003686),(1134,3557081110),(1135,69823350931488),(1136,77380661164109754017374368),(1137,47833453846550),(1138,4362469408),(1140,60480119504941),(1141,4362510374),(1142,382841706011574301),(1143,562996686222671901),(1145,631421661655170046654875451540),(1146,13355376725),(1148,6308945990),(1149,17047691390),(1150,4362567728),(1151,69827377684545),(1152,262474118076930293647676858374),(1153,562997787881611284),(1154,562997787881807901),(1155,4058752127208035762198),(1158,9003002017000365129797),(1161,562996688168656916),(1162,69827176489054),(1163,66497856833787026402869393),(1164,631419243840446821342454792354),(1165,633897540553135672388972970128),(1168,563017031013433421),(1169,1153058410180960440),(1171,468426593351049284),(1172,12012994582),(1173,468396903785209861),(1174,495453140528185385),(1175,9445881522749001416894),(1176,8523849815),(1177,69827377872990),(1178,9076870067985173766183),(1181,468400752277233669),(1182,74960079208566763698167890),(1183,1108016365720617126),(1184,5030646720144626139966433471561894),(1185,77380661366797577248817318),(1186,1022420481855627428),(1187,68723033743380),(1188,77380661335254237378371750),(1189,468414497984487432),(1191,77380661420849018577494191),(1192,1067447680156934276),(1193,3837283095438514528273),(1194,463918595878494230),(1196,7181320242),(1197,77077544288009656045191330),(1199,954842291477291049),(1201,1139534413736353968),(1204,9150454357554480742416),(1205,50583642480660),(1209,8523227183),(1210,27490542338055),(1212,121501739794452),(1213,68725651243067),(1214,69827176046639),(1215,414377899123326996),(1216,46732801286149),(1217,3288719382),(1218,27491079413798),(1222,1837535725022232626),(1223,69825297129531),(1225,1783483730447704105),(1226,66498484090639526938181777),(1227,119688268305299409180672066),(1228,5172638446277990141194655717916862),(1229,56629211316271),(1230,69826370846779),(1231,9408979023553500029150),(1232,981902380337037398),(1233,468430988847120392),(1234,4161232918),(1235,906210193905181372407999758382),(1236,1783483730917580844),(1237,1098981675520925859),(1238,9261364504478491115668),(1239,549493036112404503),(1240,9002880403865561489436),(1242,74357498236005667501834374),(1243,4501275802401721557015),(1244,77380661420849021262217422),(1246,56628204453895),(1248,32040297801484556246286402),(1249,563017030878896181),(1250,626465669077027716290032435348),(1252,127556503502957),(1254,106115020243101),(1255,56631426146377),(1258,7859159753297432559764),(1264,9445881505702812721327),(1266,69827377872958),(1268,67),(1269,103366241099924),(1272,9445881514501254799550),(1273,869298094323605652),(1274,9335178530960543547549),(1275,4094124070),(1277,9335178535359059959996),(1279,1153060607593390268),(1280,56629211340841),(1281,67076786634805),(1282,77379554490089513994952861),(1286,81917643235378),(1287,292763116192899092),(1288,69827377815614),(1293,69823350931504),(1294,69823350874134),(1296,138554371571901),(1297,35738289143849),(1298,103908211408937),(1299,495453138984640553),(1300,562985691106394148),(1305,959367887847833764),(1307,54432000286740),(1308,8301863581822464721032),(1310,562985691710398496),(1311,51682885287958),(1312,981901280825409620),(1314,5838782483),(1315,47834460635158),(1316,9408911461862038323398),(1317,170161456337575601869779096912309474443270),(1318,314468809833471633322033012780),(1320,4612235514761699729478),(1321,15089819494550180372486),(1322,51682885484566),(1327,631424986976139899957829845014),(1328,1153061705090981983),(1330,9445746381771073061040),(1332,106115422920873),(1335,13503584176538181550119),(1341,76473782561670216627486877),(1343,69826371084375),(1345,2576128491667288936085707345477676),(1346,1116979029250982008),(1351,123159933731020),(1353,495453140527947798),(1355,69825901010991),(1356,163426221028544491710826299398),(1357,2576175536713549185944262510354485),(1358,572024230133956687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc04786f106c9 0xa4200ec247003a 0x23e25a801d10e2 0xf3c031805f069d) (w 0x274289827b032a 0xc28b8291011e 0x23e00e84b5048e 0xa6c1b2c5190f31)) (q (w 0x23c291827b0a8a 0x12d412380030a2e 0xf04412401d803a 0x12742538a40811f) (w 0x13842968888848f 0xcfc33583448537 0x12d60fc81c4879f 0x146e14186470431))) (q (q (w 0x191e270815d11a9 0x19ae15282b50d05 0x1a0615482bb0d05 0xc6615083191139) (w 0xf5a10cc2830431 0xa0e2d185ab0bba 0xf0c0098017069d 0x4f21b4c36906ce)) (q (w 0x15d452f413d829a 0x27a411c813c87af 0x3b60768016827b 0x2ba028c40500a1) (w 0x2be4f486550cce 0x162c2c485570da5 0x155e35189930806 0x8e05780230495)))) (q (q (q (w 0x22aa0b4c41b02d1 0x1322d1c30902ce 0xe361c6851507fa 0x4ea068c0d112e9) (w 0x1dd43e6413b89ea 0x13d22d5c4610e9e 0x199e340809f014a 0x1ecc00e87750e95)) (q (w 0xfe2355c01d0b56 0x5b451f46d38d26 0x1b8e33487068db7 0x97236dc0cf0db5) (w 0xc4a373c27702aa 0x16da189c1b3036e 0x51c0a483c3083e 0x6cc0db83108787))) (q (q (w 0x185e05f86168dd3 0x128625084ad151d 0x13ea256c30f13e1 0x291404e8565121a) (w 0x5b40688779125a 0x1f143bf83750472 0xa8438d808f0f86 0x20cc2e08767104a)) (q (w 0x2a3c20f8473003a 0x1284066880f0ab6 0x23e39a87cd0bee 0x5b4066c2391121) (w 0x1d3c16c86168dd7 0x1f0c2d485c10dd6 0x23c39a83f90b9e 0x1f3438d86930816))))) (q (q (q (q (w 0x37c21b408f8ece 0x6aa20fc41f0b82 0x107c27284e901ca 0x2a3c1138281072e) (w 0x203c412855b0f0a 0x1f3438d85c10942 0x241a1cbc08f0ece 0x1e5c1ba88f914c2)) (q (w 0x173c3e180cf08ca 0x1d9c38d869307f2 0x15dc256441f8f9a 0xd962918364886f) (w 0x101a250c0570dc1 0x165c4aa44078996 0x11e2256c0cf0e8e 0x291405744798502))) (q (q (w 0x24ac11c80d102da 0x1fba272c16d0ef2 0x1c22274c9150b1e 0xa8419145779356) (w 0x1cd411081230c2f 0x13943e146eb811e 0x161c17785610752 0x1be4242874f063a)) (q (w 0x7440785510dd6 0x8842f682a10816 0x121639a87cd011e 0x121425781230df1) (w 0x1cd404782210c2e 0xb643ba874e890b 0xa8450d44e5890a 0x13943b38221090a)))) (q (q (q (w 0x48c3c044858e6a 0x1be439a808f0442 0x1f342f68611095e 0x54a272c4850b82) (w 0x6243388153803e 0x159c0b6860f0cfe 0xbbc09183208c2f 0xa9430b87c30752)) (q (w 0x161c2b087ed056a 0x23c11085ed0f8a 0x1544205873509ca 0x184425786f91092) (w 0x12142e087cd0bda 0x138429e408f8ff6 0x52c242c4f309de 0x162c0c783570aa2))) (q (q (w 0xe4c111805712a6 0x13962b18a7e895f 0xc9a011c0230ef1 0x841af40c98192) (w 0x8a193c3a1073a 0x11941b240238472 0x14f629187a2873b 0x13a22e0c5230de5)) (q (w 0x1e5c047873b0986 0x11843e18735020e 0x107c1cb410788ca 0x12dc47c43978e76) (w 0x107e2b084fd0c66 0x1bc41cbc461072d 0x9ac282439d873a 0x1fec1ce426b920e)))))) (q (q (q (q (q (w 0xa843f686f8873b 0x9ec12d87670186 0x1d3c0ad813f017e 0x30e2308107073a) (w 0x15c2083c23b0b95 0x1e720eec7ad03ba 0x16ac3a7808f0de2 0x23c3fd873a873b)) (q (w 0x88409188e489fb 0x172e39a84fd0ae3 0x295453787890d8d 0x100406782f911b2) (w 0x15442c585870806 0x88430c85ed13ea 0x172c37c82e50c9e 0x1f143bf84f70baa))) (q (q (w 0x1cd429484fd062a 0x30c0478797073a 0x148c30c8396811f 0x30c3b383470b56) (w 0x1bc43a743478e36 0x65402f86ce872f 0xd1c1cb827b0a26 0x1e5c047852f0c8e)) (q (w 0x23e23284610186 0xf5426c84810965 0x30e04481110212 0x2ba0cac16705e9) (w 0x19643518997091e 0x169434a42f593d2 0xeec20743478b36 0xac446f4397876a)))) (q (q (q (w 0xed62918792873b 0xf56047801d0d75 0x12061b685611281 0x12ce4d0801d1481) (w 0x13662b9838b1491 0x1e227ec5551531 0x18ac21343fb87f6 0x172e15e86768b57)) (q (w 0x11dc0a089af0881 0x15a40f983390cfe 0x24cc3f88915060a 0x9ba30bc5550bbe) (w 0x1a0c11f854f0876 0x1a7c0ba8a110282 0x12fc23a8a4d0d46 0x15541e985df0c2e))) (q (q (w 0xa5407c84988877 0x1fc454184b9097e 0x101425740f98006 0x178c2f083388933) (w 0x18ae159831c8c2f 0x191e09886b1067d 0x1b8233bc02d1131 0x1e9a363c589080a)) (q (w 0x682375c01d011e 0x144224dc2770936 0x174c1c381450292 0x16f428743878e2e) (w 0x7040a18147036a 0x134403282348383 0x50c00881b50346 0x6ee29b81bb028a))))) (q (q (q (q (w 0x17dc2dd852b06f9 0x6d60a48143036a 0x9840e0801d09bd 0x440a385bd04fe) (w 0x70622e87170286 0x13dc0ddc2870375 0xc435042358e46 0x1b4435e82fb046a)) (q (w 0x5400580110382 0x12dc2ec42358e46 0x70401886d084ff 0x4400580150e46) (w 0x158413f86328383 0x1c6a13fc3750a0a 0x11bc35c827f0c7e 0x5b428e81c105de))) (q (q (w 0x8d4362845d0e2e 0x4400580150e46 0x7040dd87068383 0x1aea0ddc72309ee) (w 0x1c9400e81c188ce 0x1c5c0dd871d036a 0x2c00a872308ba 0x116438d41b58022)) (q (w 0x51400880188377 0x222c39340198292 0x6ec38b80190b9e 0x44005871d0d7a) (w 0x17241314019802a 0xacc15c87090176 0x1aec0a181470542 0x2ee00880150016)))) (q (q (q (w 0x177431b82ef0371 0x233c302843f0886 0x14541b683d50e4a 0x4400a86c50b9e) (w 0x5140a4871d0016 0x106423a843e8373 0x7961e681e4846b 0x1a7c10b852f0e0d)) (q (w 0xc9a10bc71f0e1a 0xc7410b87550b06 0x1a8c34880030176 0xdb411a870d03ca) (w 0x1c7436285cf0a2a 0x1c9428b81450292 0x2c00a801107aa 0x45c222427f8e3e))) (q (q (w 0xbcc10b83230236 0x6e411a81e504fe 0x173c28a836d07ea 0x1c740a481450d8a) (w 0x441ea87250176 0x145c001800b002a 0x6435c88ff07c6 0x5435e83d50e4a)) (q (w 0x3e208bc0110016 0x7341e98217047e 0x12fc25c831f12e6 0x212c17d8a1b0c06) (w 0x173c39385df1026 0x2ec08b83910a2a 0x1c5c1ea80030e4a 0x1c7c3868149028a))))))) (q (q (q (q (q (q (w 0x44005871d0d7a 0x2ee00c8517002a 0x5400584530d75 0x6ec05d40f98022) (w 0xd9c2f983c28177 0x161c2a884f306d2 0x14bc2e286a10442 0x50c008800b002a)) (q (w 0x15842b985170292 0x23fc39341178a0e 0xc39286bb022e 0x2ec0dd871707aa) (w 0x5435e80190a2e 0x6638e80110016 0xe1c001829b0d75 0x4400580150a5a))) (q (q (w 0x18ac36840bb8286 0x15140d2827b0416 0x2c00a84e300ce 0xe4c0a281430022) (w 0xbe438e80bb0a2e 0x4400580150d7a 0x14b41c340bb8032 0x5405d872507aa)) (q (w 0x6438e80110016 0xc23286ba8033 0x2c00a85170177 0x50c44441178022) (w 0x1c4a08bc1170292 0x45e00c8117059a 0x1aec08dc4610e35 0x54008851f0006)))) (q (q (q (w 0x6408b86b90016 0x440058015036a 0x147c44487108033 0x45e0a481430a2e) (w 0x2c0a2c4590d95 0x6438d8011002a 0x52605482748033 0x1b2a0dac4b113f5)) (q (w 0x28c2a641b98376 0x73620b84308377 0x11bc38841e58146 0x85e209844306ea) (w 0x145c28f85210dc5 0x85a11ac0190006 0x11743654217819e 0x4400a800b042e))) (q (q (w 0x4400580150382 0xdd42328710842f 0x9c4177841f120e 0x1fec067880d0d8a) (w 0x1aec08b82390e2e 0x114c00880150016 0x4400a800b0d76 0x1b14321871a822f)) (q (w 0x45c07c87170ff6 0x2c10b878b0032 0x6e207cc011002a 0x1e2c07c8117846a) (w 0x4400a800b042e 0x28cc08b871281f3 0x3e4384801904f2 0x5400581470286))))) (q (q (q (q (w 0x170c2bb41178022 0x1c5a0dcc70905b2 0x26c424a845d1022 0x2743928a330e26) (w 0x45c39185bd04c2 0x51c00c82790372 0x3e60a180f90e12 0x1fda08bc3031339)) (q (w 0x13fa10bc3590aa6 0x6e211ac50106fe 0x23920dcc70904f2 0x9e451942758242) (w 0x244a0a3c143028e 0x22f213fc495119e 0xe4214dc5df05f6 0x19a427142cd87de))) (q (q (w 0x1c4c00185170a46 0x19d43c580190236 0x51400a800b0022 0x1c6c00880150016) (w 0xee41df817e802b 0x1a5200cc0150766 0x154c300411b8a2e 0x146428886cc828b)) (q (w 0x541a883550a2e 0x85e248821682ff 0xc8e19f85790689 0x1a5208dc5c70235) (w 0x1cb4193c5350b76 0x118c259832686cf 0xd542fb832686d3 0xdf600a834f0766)))) (q (q (q (w 0xdf435f853502c5 0x60c124834f06aa 0x149405d4163802a 0x644d081630f16) (w 0x541df83b30772 0xecc1dc83bf06c6 0x14e434a40bb802a 0x1714231878b07aa)) (q (w 0x644d0834f06aa 0xecc1dc83bf06c6 0x58e05d86a1002a 0x5fc1bec1650199) (w 0xc9c1a3878b08fa 0xd8c1a786b706aa 0x268435d80bb0d42 0xefc00c81630966))) (q (q (w 0x5fe00a83b90766 0x5fc28b853b08f9 0xd8c00c89a10d6e 0x541d983b9077e) (w 0x58c35d80bb0d42 0xd3c1aa83688177 0xee41df83630032 0x1a520b1c0150766)) (q (w 0x1adc04986bb0b92 0xd3c05d86d10236 0x644d083d506aa 0xee41df81630f16) (w 0xd8c29c80150766 0x541df83b30772 0xefc23283628127 0x1aec00a83b30772)))))) (q (q (q (q (q (w 0xee400c89a10006 0xd9c00a83bf0766 0xefc1b1834f06aa 0x17dc00a83b30772) (w 0x12cc231872c8177 0x268405d86bf07aa 0xee41df83630032 0x26d205dc0150766)) (q (w 0x147439686cd0b9a 0x1a8405d85170a4a 0xd441df83550126 0x24e00a83b30772) (w 0xee400c80cf1341 0x2ee00a83bf0766 0x1a5429589550d99 0x104c1a783550b76))) (q (q (w 0x644d0801d0126 0x541df83b30772 0x2a3a05dc1c10176 0x148c00186bb08c2) (w 0xecc1dc80191342 0x2ec3c58015077e 0x163c22140938126 0x6cc18782ec8177)) (q (w 0x2ac0a8411b852e 0xa8c11d824b049a 0x2cc05e86ca82c7 0x70605f89d482ff) (w 0x1b2a11dc0b91471 0x1b2a126c06100ba 0x1a7a176c05f00c6 0x5b446e432786de)))) (q (q (q (w 0xd3e11086d6868f 0x18aa1a8c16d04e1 0xaac0ca43558442 0xb042aa860886c7) (w 0xd9e11c8a288583 0x4420edc1db058d 0xd7a085c10b0532 0x10043314299878e)) (q (w 0x87e092821e858f 0x18ba03dc20900f5 0x15a42bd435f9236 0x13c41ed867686d3) (w 0xcf20aec15d09da 0x652100c62f0402 0x2384303437f847e 0x16ec49143878256))) (q (q (w 0xece29187488723 0x9c203dc3fd00f5 0xee62cb8417032a 0x26f21dfc9c90c11) (w 0x174436943c38082 0x18f42e88696878f 0xf1e31e83c687a7 0xe7a1eac8070ed9)) (q (w 0x36c22743ef8706 0xe8414c839e81b7 0xff62f989b887eb 0x18c444d8207111d) (w 0x112c31b441f8bda 0x81c213443f888e 0xbc1ee836a884f 0x16341e184fc805f))))) (q (q (q (q (w 0x1de404f86050c12 0xf0e15f82390a32 0x75e14b81d70969 0xa5e1f985910b95) (w 0x2d605a80c10125 0x1bda1eec1250dc1 0x1e943a687bf11de 0x1cf4293879e87e7)) (q (w 0x743de44238846 0x15fc31044478f5e 0xacc2ef89c3063a 0x118e00a866e8897) (w 0x12ac2df863b083d 0xfee10283fa88fb 0x91a25ac5b90a35 0x190c21b4247894a))) (q (q (w 0x12e610385aa886f 0x1b9a05bc129016d 0x50c0ee44d185aa 0x6d62f681b483bb) (w 0x155a1e8c5c307a1 0xd2c1dc44e38a4e 0xee60c184988697 0x3ba24cc527095d)) (q (w 0x5d434144af80ce 0x21e408545018d3e 0x148c3d0450587c2 0x143e3218a048a0f) (w 0xd241d988af0521 0x12541b285d50846 0x147600680928a37 0x171c0ad80b5023d)))) (q (q (q (w 0x108c11b82390766 0x5ec0bc88910baa 0x170447a851102ca 0x13842e785070a36) (w 0x7400a842306ca 0xc28b84130baa 0x24c428340b588d6 0x166208fc003003a)) (q (w 0xe521d9c9591382 0x13842e3829102b6 0xc08f853c872b 0x228a05ac46b016a) (w 0x47e15e819303a2 0x74625582e50221 0x1dbc3b180b50ec9 0x146e4c281888a0f))) (q (q (w 0x34e06980d50d9d 0x14d6146828b04dd 0x174c270852d1085 0x7404787a88a73) (w 0x7422c87b68a77 0x14f422887a88a7b 0x23c22f87d288a3 0x14f43d484510f6e)) (q (w 0x5161e6814488a3 0x56c53488530345 0x2d43f2427784ee 0x220a1e6c7cb08da) (w 0x199c42b445f832a 0x11843e5453d9146 0x15362ce89ac8a8b 0xf343df84590f95)))))))) (q (q (q (q (q (q (q (w 0x4722a2c5450f62 0x10d42188415082e 0x87e17c821e8aaf 0x9ba2bbc4950aad) (w 0x142431b457991c6 0x17b43284509889e 0x84013818e8b57 0x7860f089508043)) (q (w 0x11643a580b50e99 0x1d3c26e875708c2 0xbe4092822489bb 0x154c3328602824b) (w 0xeec1fe42258806 0xff635384328777 0x20da2dcc46d0f69 0x1ee42b485778aee))) (q (q (w 0x15da2dec0390f4a 0x1ee42de861f0c6a 0x2f43658039013a 0x1e9410585df0166) (w 0x15de05c86f7017e 0x18142de82a11185 0x177c3d28495026e 0x1b2c04e82790aee)) (q (w 0x1bdc05f80b3017a 0x5ec13b45778172 0x149428c87330f6e 0x1b2c2bb87170a2e) (w 0x2122bbc0b3017a 0x8cc2048075049a 0x12740fc89a100e6 0x3ec19f82e3094e)))) (q (q (q (w 0xb643248963079e 0x1c5c2bb85450b86 0x2f436580b904f2 0x146a039c1370166) (w 0x1aa426e408582ce 0x8ce1f584fe81f7 0x2682126ca6909b9 0x137227fc49d094e)) (q (w 0x132c4d042d985b2 0x17cc31844cb898e 0xa522bbc5cf0a37 0xa562f3823f0606) (w 0x1402100c6930401 0xc0e3f8862107da 0x1ec21bfc24106fd 0xeea280c7bf079a))) (q (q (w 0x1fec3d243bb899a 0x17063fd87b28b7b 0x15bc0b881e903e9 0x7d20f4c30903da) (w 0x7b42b7817112e6 0xaac3bc456f8612 0x1736155897a8b93 0x71423185f5053d)) (q (w 0x1f0405a87b2853f 0x1bdc05a86f48bb3 0x1edc05a87a88bcf 0x14ee29d87b68c03) (w 0xe52303c6eb0f69 0x14ac27082910756 0xeae26385768523 0x862263c01d0f69))))) (q (q (q (q (w 0x12ac30942198c82 0x187e15b86848a57 0x862318c68b10bd 0x57414842198b76) (w 0x5762eb853109c2 0xa46233846d0f4d 0x1404298c93111f5 0x16e41488429096a)) (q (w 0x1bc426e42198432 0xa1c148842902ba 0x17dc3da87670bd6 0x16e20aec46d0432) (w 0xa440ae83c9003a 0x1904298415d88ba 0xa1422e87b50722 0x131c3d3421988da))) (q (q (w 0xf24233846d08ba 0xdfc13942198432 0x27c2142c9e904de 0xbe43b342918ae6) (w 0x1cd21bfc21908da 0x2e418d43919446 0xacc15c84dd0df2 0x741e483910542)) (q (w 0x117423387b50f4e 0x57410c876706fe 0x86611c84d482bb 0x4c00b80190965) (w 0x3625384a5001a 0xd8a00cc46d02b9 0x1f7a0aec9e9057a 0x57210dc7f90436)))) (q (q (q (w 0x147215cc0a30156 0xfc424f80138026 0x5c009431b8952 0x1d9c22b87648027) (w 0x15cc267888e802f 0xa142aa807e86c7 0x12c4009437f84de 0x67c30143918946)) (q (w 0x9f426e419f857a 0xd3e0b6834e84fb 0xf2600e89030799 0x1cca16bc2d709b9) (w 0x1cf439a80b508b2 0xfc641387310c3a 0x155a1eac2fb07a9 0x2e426e44578af6))) (q (q (w 0x91612284dc8173 0x4a24fc7130d25 0x181c1d5824713fe 0xf042e7849f07f2) (w 0x23c38984390c7a 0xc04785c10006 0x9e613c84dc811f 0xe8a1efc52f07bd)) (q (w 0x7d21fcc1450806 0x55426e41ed83da 0x7d612e84dc82ab 0x137212ec26109b9) (w 0xb2426e425f84be 0xb2616a84dc84c3 0x137205fc0bf09b9 0x96c26e426384c6)))))) (q (q (q (q (q (w 0xb562e384dc84b7 0x1372060c0c109b9 0x2f426e40b38166 0x127e2e184dc817b) (w 0x137212cc25909b9 0x56426e427b84f6 0x94e12984dc82b3 0x137212ac25509b9)) (q (w 0xb3c26e42438486 0x56e0ad84dc859f 0x13720afc15f09b9 0x924144416182c2) (w 0xb9617284dc8513 0x1372251c84f09b9 0xb8c26e44a58cfa 0x129e3d684dc85c7))) (q (q (w 0x1372254c93d09b9 0x251426e44b18fbe 0x99613284dc896b 0x1372263c77d09b9) (w 0x27cc26e44d590ee 0x14c64f584dc8a3b 0x137204dc09b09b9 0x144c26e44df89be)) (q (w 0x4fe09f84dc8a27 0x13720ccc19909b9 0x1a2426e45c392c6 0x175e47984dc8b8f) (w 0x13722f5c9cd09b9 0x87426e40ef81de 0x9a613484dc843b 0x137230ec9c509b9)))) (q (q (q (w 0xb8426e402b8056 0xb0e16184dc85c3 0x13721e8c3d109b9 0x18e426e42d385a6) (w 0x134626884dc8c73 0x137231fc2490d55 0x126c26e41dd83ba 0x51e0a384dc8937)) (q (w 0x1372082c10509b9 0x70426e423b8476 0x42e124810a8383 0xfca1cac39509b9) (w 0x92428243f38492 0x7460e884dc8493 0x137213bc27709b9 0x1cc26e45058a9a))) (q (q (w 0x5fe0bf84dc80e7 0x1372257c4af09b9 0xf7c26e421b8436 0x1ebc00c87a887bf) (w 0x1e943fd885489bb 0x179c22685d88a9b 0x169e2d387bc8cc7 0x215c063814f02b9)) (q (w 0x199640588ab0ef2 0x20dc0c7811d0009 0x314063823b009e 0x8dc2f540058a4a) (w 0x88c0c7411d84de 0x992334c5250477 0x19d604e80a904f2 0x155c132803902fd))))) (q (q (q (q (w 0x1ee433a883704f2 0x12243d286490e2e 0x13fc1f184ab0bce 0x148c108835284cb) (w 0x217c339816f02a2 0x1ee42ab83590d3e 0x105421a80270ef6 0x73c15488390862)) (q (w 0x994054865b0b26 0x12ac27f85e707c6 0xf3a0b7c7a50912 0x192424f82d904f2) (w 0x1024116807684cb 0x71439983b90dbe 0x17c414080e70966 0x18441e785230bde))) (q (q (w 0x1c5c2ea85bf0aba 0x1924309846b0f2a 0x1924309855b02de 0x164c2f3407782de) (w 0x99403b82a105be 0x4dc3d2871702de 0xa8416b866280ef 0x8742ec80730a3a)) (q (w 0x4dc03b85010e2e 0x249c456416f8f4a 0x1e541a6867b0a46 0x124423585990cda) (w 0x10ac21681510916 0x1de445186050156 0x8e40c1877b0f72 0x24ca0a8c11f0bbe)))) (q (q (q (w 0x1ee454d8569098a 0x11ec18142658ef6 0xc2c25e8302869b 0x99445985530fe6) (w 0x177c3bd81510556 0xa0404a85d9023e 0x14040b7823907e6 0x1ee438b87a500ee)) (q (w 0x5461268852812b 0x8e4332842b0765 0x1314248848b0bbe 0x52c002416f8fe2) (w 0x1cc13c81050196 0x28440b782d7023a 0x12542f380950e66 0x1fc426285df0c42))) (q (q (w 0x1e94245877b0616 0x163dc80770a02 0x22ac15582b90699 0x1ce3f881d30bbe) (w 0x27411b827904bd 0x1a9420a847b0b32 0x1dec3dc86850606 0x1fc40e982a10bbe)) (q (w 0x1a9c09d411d85aa 0x2362b4893b011a 0x11ec36180210da9 0x27dc0b5808d086a) (w 0x1cc08e8535051a 0x5d4508857f0ad2 0x154c18586210fe2 0x1430288b30a4a))))))) (q (q (q (q (q (q (w 0x14043bd87b90bbe 0x25439987a500ee 0x8613c833e800b 0x1384279815f08c6) (w 0x4dc1ab864305aa 0x1ce2a880050bb2 0x10d4046c09d0b8d 0x1a1c0b687b700e6)) (q (w 0x6bc15682ab13ee 0x140438b8315035a 0x25439987a500ee 0x47615080050bb2) (w 0x10d420b80a70329 0xc5402d8073085e 0xa843d2877b0f72 0x1edc0b381d3023a))) (q (q (w 0x16e04a873302da 0x16c039c2b90cc9 0x1ccc3d280770a02 0x10c202dc7b9012a) (w 0x22ac1368597011a 0x17643d2871700b6 0x171a02dc2a1000a 0x1fc04e826d0572)) (q (w 0x1c5c3dc805b118e 0x1ccc3d280770a02 0xa8400285d9012a 0x1fe05c85c680b7) (w 0x176438b87b900e6 0x12542f382a1000a 0x1e9403b850100b6 0x1fa039c0950e66)))) (q (q (q (w 0x12542f380731156 0x140438b82a100b6 0x142ec87a500ee 0x179c04e827e80b7) (w 0x1e9438b807f0b8e 0x142ec80770a02 0x7f41d487b680e7 0x9e4136834302da)) (q (w 0x125430285910bba 0xb5c07d85e7061e 0x1dc280871700e6 0x25439987a5026e) (w 0x16c00285d90c86 0x153c215860480e7 0x19840ca86a50bc6 0x2ac05185cb02d6))) (q (q (w 0x8e445580310ef2 0x179c16b807e811b 0x234039407f892a 0x14043bd87b900b6) (w 0x25439987a500ee 0x140438b807e80b7 0x142ec87a500ee 0x1edc2eb83a880e7)) (q (w 0x9c4218816d013a 0x18142c885dd0b1e 0x1dc280871700e6 0x190c04a87330f4a) (w 0x16c17780050bb2 0x1a94215859880e7 0x5b42f18a530c0a 0x172c138819502d6))))) (q (q (q (q (w 0x8e43bc80ab0146 0x14043bd87b900e6 0x25439987a500ee 0xd2c30d8a0280e7) (w 0x19fc42b8141029e 0x9e40b682bd0572 0x1dc28087b903d6 0xa2c04a87330f4a)) (q (w 0xbbc03982a1067e 0x1764321813700b6 0x8e413c407f800a 0xa8419f807f04e2) (w 0x1764321813700e6 0x1ce02d82ef000a 0x4dc02d82ef0041 0x8600285d90c86))) (q (q (w 0x166c29283b9106d 0x9e425886df06be 0x179c24a86050bba 0x175401082a105ae) (w 0x4dc03b85010e2e 0x190c04a87330f4a 0x16c17780050bb2 0xe841b984f4800b)) (q (w 0x178c30b85830d06 0x1a0a010c6050c12 0x1fe27a8301060e 0x1fa046c0c700e5) (w 0x172c065808d1302 0x16c0398267000a 0x1dec3dc80950e66 0x1603b85010f4a)))) (q (q (q (w 0x16e055848704a1 0x167c0b2848109dd 0x52c2a885890742 0x10141dc818d06ae) (w 0x15c4a586690f22 0x148c1c985d50446 0x24d41d040738306 0x25f43ed4077831a)) (q (w 0x2a742c383b70516 0x248449989e50326 0x1184002408d8bbe 0x18dc2d58632812b) (w 0xb3c131411d8b9e 0xa9c30f413b8486 0x6541a984f482df 0x155443188c0835f))) (q (q (w 0x7ae2ef857c83a7 0x13741da83931065 0x13743d487a5011e 0x94600e83cc83fb) (w 0x972132c4270a29 0x1c02133c59b0b52 0x9e410d428b8bce 0xa3654280e88437)) (q (w 0x44e089811504dd 0x4560b580cb04e1 0xae629485d50771 0x41c14782af1201) (w 0xb3e00287b4820f 0xcea181c4610f69 0x1efa114c2290266 0xac415986f70a56)))))) (q (q (q (q (q (w 0x11b43de42b18542 0x40a1a5c7b5061f 0x884472434d82b6 0xbe41aa43538eca) (w 0x7bc0f988aa86ab 0x1494108858903df 0x1414133835e83e7 0x3a409a847084cf)) (q (w 0x9bc36f80c500ba 0x91436582f9043e 0x97c3998161046e 0xe4c16a853104b6) (w 0x4d61a585d50606 0xbe413682d10641 0x56c02f81f5046e 0x1bdc091817f05aa))) (q (q (w 0x1bda0bfc1350172 0x2e40bf87330ae2 0x4d641b82a1026a 0x48c07480b90ded) (w 0xbb409a87eb0242 0x82c47e417f8a26 0x5fc06b80490342 0x4d40ad851305da)) (q (w 0x35e17c8a228093 0x12609a80490e66 0x12409ac2cf0ec9 0x9e4024c34b0606) (w 0x23619c808c82ff 0x87e42f857b0dfd 0x1ae03580c10221 0x1612060c1c91145)))) (q (q (q (w 0x35407441c98802 0x13141d842cf80ba 0x1a6411a42d1897a 0x2674310865f0b1a) (w 0x22ac01f880a846b 0xbb60dd8556807f 0x12006c49d0019 0x741878429003a)) (q (w 0xa0614083f08607 0x1423c87fb0bb1 0xc3e22c83030e26 0xfc21a5c46d088d) (w 0x7f411c830f0386 0xd2c22c83030f4a 0x15320e1c46108b2 0x187419f82e3017e))) (q (q (w 0xc0c0dc82790b86 0xb643248459026e 0x6bc34141b98386 0x91c42641af93d2) (w 0x8e414741c3880e 0xc0440641fd93d2 0xc240f888aa848f 0xd62b1803483e3)) (q (w 0x14bc126802904ed 0x9de17d844a8053 0xc0629784a30051 0x208a181c5750621) (w 0x56c1f8430f89d2 0x17b431d860c8697 0xd7e229817e86b3 0x1b820d5c1ab07e1))))) (q (q (q (q (w 0x1212030c06100e6 0xd5c16a8161006e 0x125415080bd11a2 0x1842a282d70df2) (w 0x11743e4845b07e2 0x112407440378ba2 0x80c3178637066e 0x18c11381a10a0a)) (q (w 0x3ec337803702b2 0x2f400582790592 0x584082400b8ba2 0x2e05e800b006f) (w 0x2c030c2d9006d 0x2f4030400b817a 0xde05e803680c3 0xa8416b844d0df1))) (q (q (w 0x1f340308545006e 0x5fc3d388370016 0x2e0bf845906be 0xde29484c707e1) (w 0x18624f82d904bd 0x914039c2d504bd 0x2c22c86cf0166 0x63a0b0c27902fe)) (q (w 0xfc4160814b0042 0x29c16a84c704ba 0x1be40f1849504fe 0x58415082d701f6) (w 0x3a441b804f006e 0x1f1438d80d313d2 0x91403085450116 0x1e9c13c86cf0166)))) (q (q (q (w 0xd7c0bf800b08b2 0xde2e8851a8043 0xdc0b0c8130f99 0xca419b80f30906) (w 0x125403982a104c2 0xc54010886d09a6 0x1842a2809b0f4e 0x116436780b3048a)) (q (w 0x9e4005817f06be 0x2c22e87c88017 0x642005c17f08b2 0xca428e40218a3e) (w 0xfc402b89a2806f 0x4cc370803700c3 0x9e4194825b0296 0x1e42d8838c806f))) (q (q (w 0x1341fd820501b6 0x62a04dc38f01aa 0x5940bd83f100ae 0xdc3e1809b01b7) (w 0x52c01581330dc2 0xde13c832904b6 0x1f0c04dc3df07e1 0xdc079c51f0a52)) (q (w 0xd7c22e87c90652 0x20dc0bf845b0016 0x18201bc0e501be 0x9e412d814b02b6) (w 0x88c0c640618a3e 0x56e28f805702da 0xcd40ad834d07e1 0x9e43e1806101f6))))))))) (q (q (q (q (q (q (q (q (w 0x1f2409986e10022 0x250c3e6406188ba 0x125402688130412 0x3ec19b854502fa) (w 0x134c00882a105b2 0x167c2d9825e82b7 0x1454104807882f7 0x5ec06d804d071a)) (q (w 0x9e40ad825b0296 0xe3c29181330dc2 0x39401b80610ba6 0x1f2406a883701be) (w 0x2c1af87a708ba 0x256c3e6403782fe 0x151437c84951026 0xb6416b82c904c2))) (q (q (w 0x52c34640618542 0x18412d833b00f3 0x17c02283f10a52 0x4413c80e9009e) (w 0x7d2022c7c90f2e 0x225416a86270a7e 0xe3c2e9838d0a2a 0x8b425040db896a)) (q (w 0x7d40b28243031a 0x82c3cb801101b6 0x3c414f40db87e2 0x14540fd88950842) (w 0x13840b2804d071a 0x52c12a81d50312 0x4400783f101b6 0xf7c105838f0ba6)))) (q (q (q (w 0xcfc19d80e105aa 0x2e43e4879701e6 0x9e422d838f008a 0x11606a87a708ba) (w 0x11407d817d00c1 0x1163d38011071e 0x13d415682c10d05 0x125413f80a70142)) (q (w 0x3ec2a286f903c6 0x27a415082d905ae 0xb540fa40618f8a 0x52c370822d0486) (w 0x5b4307818900ae 0x28628f820b04f2 0xcec050815107e1 0x4402287c300c2))) (q (q (w 0x9e422d87970072 0x1163d3845d0f92 0x12c22786290625 0x13440cc849b0b6a) (w 0xb5412681c502aa 0x4402f8151068a 0xf2025c27901aa 0x155c219818b0926)) (q (w 0x97c0fa809d0296 0x1be201ec7c505aa 0x8dc2cb803d0bd6 0xdc4139826d0122) (w 0x12c1f8816d0042 0x9e422d87970072 0xe622e87c905de 0xf6370804f0475))))) (q (q (q (q (w 0xb8416780e90296 0x35400882790172 0xb3c01e80e88097 0x99201ec0d504f2) (w 0x1b8402e804d00ea 0x63c0c581650446 0x13841c785d301aa 0x440a5815f0cde)) (q (w 0xcc4041851080bb 0x18540ee81e109ce 0x10c448984890a8a 0x15c2db86e10822) (w 0x57c0e2805d053a 0x27412c825509c2 0x1c008814b007a 0x12c37c838f0ba6))) (q (q (w 0x12e2003c45b0f2e 0x5940708515071a 0x8dc2da826d089e 0xbbc06a82d503ea) (w 0x41425a838f0ba6 0x3cc01c87c3000e 0x1f2413c845b0f2e 0x26c3d3804508ba)) (q (w 0x3cc02280390f86 0x11743e4845b0f2e 0x3840bd40078f4e 0x174c1c78515009a) (w 0x268c1f8403981aa 0xd2a01ec04f00be 0xf4026836d0042 0x8dc0fa40218296)))) (q (q (q (w 0xfc40b682d504da 0xe43e180210206 0x2214103820503f2 0x11417780d5000e) (w 0x9e422d879701e6 0x2c01b845d0f92 0x582003c17f06be 0x151437c866f092a)) (q (w 0xa8416c82d70592 0x1e9c01b8045000e 0x2c008835f02fe 0x972003c17f08b2) (w 0x3ba005c0b3048a 0x97a008c067002a 0x1ca010c59d0b5e 0x253c19e403784f2))) (q (q (w 0x19040af866f038a 0xac01b82430f92 0x50c2e382790042 0x11943cb4021820a) (w 0x19a43d380570057 0x1c0a585250006 0x71411480398dc2 0x90c2e3815f08c6)) (q (w 0x4140a18021006e 0x8628e83f104f2 0x1f2201bc6eb000d 0x94401b87a708ce) (w 0x1f0a01bc545000e 0x1f2400c84c3061e 0xf601087cd000e 0x90c19181330071)))))) (q (q (q (q (q (w 0xb5428e825f07e2 0x17dc01e85d50c9a 0x840828279006e 0x10e449885d8806f) (w 0xf62d387ae8073 0x1c01cc4390072 0x1514010846108da 0x9e408281430c3a)) (q (w 0x1f32010c037026e 0x99a01bc0070ff6 0x24c42ec88550c86 0x14944af818f0296) (w 0x1161f88439016a 0x169a025c0b50b4d 0x10e405a87230436 0x1762026c137000e))) (q (q (w 0x1c4c3d787fb0436 0x1c21c8461009a 0x112026c46d026e 0x1b743c987af00ae) (w 0xb642a282c904f2 0xfc423581370042 0x1e2022c00708da 0x99c02b83430846)) (q (w 0x169c37280fb0236 0x11405a87230f3e 0x8416b82d904f2 0x10e423683f1026e) (w 0x11ac0268461000e 0x12e21c804a808b 0x12e02584610b81 0x1c23680450c86)))) (q (q (q (w 0x1c2308038808b 0x11b401082d90a8a 0x13400a821c809b 0x11c4022c137008a) (w 0x13621480070872 0x1e5c00c8425000d 0x1f22026c04d008a 0xc3e4405d8a4a)) (q (w 0x441f8805d00c3 0x114026800708de 0x1360a387128023 0x1f0c0b2836d1291) (w 0x33c36d8a3f088a 0x1f0c0678a9280bb 0x12dc31985610aea 0xfc407d852500ba))) (q (q (w 0x13433787a7027e 0x11401080110592 0x1e9c23387c9000e 0x1812008c011008a) (w 0x1f142ef81930876 0xa8400389e90f9a 0x11400882d90a8a 0x186401b40118042)) (q (w 0x13042204037808a 0x181430488cf0c2e 0x2044d2833880bb 0x155406787c50982) (w 0xdb40b2895a80e7 0x20042228a3f0f86 0x1ce067871b00e6 0xd443e185cf07ad))))) (q (q (q (q (w 0x180c2c885dd0b1e 0x174247849700e6 0x4fc1f884650f2e 0x98416482a113d2) (w 0x33c16b86f90656 0x1c6c07d81e3000e 0x11400880370f9a 0x17601082d90a8a)) (q (w 0x146420580290f85 0x1f2402e87a70006 0x1c6c01b87cd0c82 0x11401082c9000e) (w 0xc2404640118022 0x13945088117097e 0x2d43d589e9122a 0x158c28c85df017e))) (q (q (w 0x4400381b90a8a 0x183c02b88328043 0x86c1f886dd12be 0x842ec864304d2) (w 0x4405f8439016a 0x8609b800701f2 0x12a2014c46d10b5 0x104c128802108da)) (q (w 0x840148011000e 0x1843d340218022 0x2fc3d34029817e 0x1be201bc0210022) (w 0x2e404e80458792 0x440108007006e 0x2e404e83ac8043 0x1c05a82510022)))) (q (q (q (w 0x17602f83f0806f 0x18601b83931045 0x18428b83950845 0x2fc01b80210fa6) (w 0xf2201bc011017a 0x4405c8701013a 0xde00380370006 0xa2030c04d095d)) (q (w 0x1c03083f10a4a 0xdc01080bf09ba 0x86a014c46b0022 0x4dc02680390c86) (w 0x148c04785450f4e 0x137401488590f52 0x4405f80370042 0x12641f84039800e))) (q (q (w 0x17c1804061880a 0xe436e82d500c2 0x1ea4026802910b2 0x2fc01b84df0042) (w 0xf2437d40298022 0x8401480190f52 0x4404e80b9017e 0x14dc1f84007800e)) (q (w 0x860d383f08023 0x100414c843d09f5 0x5740f9868f11ba 0x3440a7813d0caa) (w 0xaac20c841b0472 0xfe4193839e8053 0x2bc3418055004a 0xaac0148857010a))))))) (q (q (q (q (q (q (w 0x163c20d84190046 0x172c068852913d2 0x178434f40238472 0x1a941b784030b32) (w 0x940b6839f0746 0x2322014c0551256 0x17842fd869f0806 0x25541f5898d0bbe)) (q (w 0x196406481690886 0x1a0c34286c90052 0x21445182310cfe 0x172c068852910ae) (w 0x185c4d340298472 0x1b240c285990bbe 0x19fc3428a450282 0xde0a78239027a))) (q (q (w 0x59c10883990319 0xdd4123803703e6 0x8e42e5852913d2 0x6fc3da40398046) (w 0x17e00c87b6809b 0x18626684cf0025 0xeea039c4c90995 0x173c1b140758ba2)) (q (w 0x20e482825080f3 0x1c2042c5ed07a5 0x644cc40718a86 0x23e091839c811b) (w 0x74a048c0190239 0x6b40b1409b8a82 0x29e2e785088143 0x1fa059c14f0279)))) (q (q (q (w 0xa1c1f8407f93d2 0x35611583f08193 0xfc206dc22707e1 0x14bc1f840df845e) (w 0x19603283f081c3 0xfc2033c06707e1 0x5641f8406380c6 0x3be0bb83f081cb)) (q (w 0xfc2078c17907e1 0x65c1f840f382ae 0x3ee0cd83f081f3 0xfc2081c27b07e1) (w 0x68c1f8410584fa 0x4760d083f08237 0xfc209ec1a907e1 0x60c034413f834a))) (q (q (w 0x50e0c1828880d3 0x51e16a834b09e1 0xe1a0a8c2a11145 0x15940e441558502) (w 0x1ef41bd87e482af 0x56632586430c92 0x564325804b0129 0xabc1d2404b8c86)) (q (w 0x1c3c6876682b3 0x283c37c415b8692 0x95a075c09d01d6 0x39412d415d818e) (w 0x60401040bd817a 0x194c3cb40e58356 0x119c3d380190f86 0x58e00885da82c3))))) (q (q (q (q (w 0x1a8a0b0c46f02c1 0xb54131417782ae 0x59c136823702f3 0xa0bec25b0206) (w 0x5ec3d385110a2e 0x1f0c08185cf0382 0x5940b8816706da 0x90c06788d90af2)) (q (w 0xbdc0be815f038a 0x78c3fd87cd0e36 0x3a20afc1610f92 0x1b84062810300ca) (w 0x4840938983041a 0x1e9a093c31f063a 0x27405f80b9008a 0x1be417b8126808b))) (q (q (w 0x1140af82a1094a 0xa3a04ec1e30e36 0x8e410c803f058a 0x1d9c04e82b305ee) (w 0x10e430387cb0efe 0x76a04ec1610f92 0x13b4275833b0d62 0x4cc06f80650112)) (q (w 0x101437084e10b8a 0x161c2c4855107fe 0xa0423287970a46 0x5c445540bf8e36) (w 0x1a093c7c3000e 0x215a04ec09d0702 0x332012c027004a 0xe841bb80250cf2)))) (q (q (q (w 0x148c202894b0116 0x1943cb86cf0dc2 0x13c02e806700c6 0x1c27b809d0efe) (w 0x1e9a013c1610f92 0x15841b680bf148e 0x1434288820b01b6 0x173c07084e1027a)) (q (w 0x5843e487fb0f9a 0x33c13782ef0502 0xdf401380070472 0x8c0144027800e) (w 0x1de415580b28047 0x8c3cb404f90ae 0x1f143bf853d08ca 0x27421c86070f96))) (q (q (w 0xb9c3d3823901a2 0xfd2011c1610f92 0x154c17a879706de 0x152415684650d1e) (w 0x2cc0c38655015e 0x1f143bf8023029e 0x27421c86070f96 0x1e9c11c80d10a4a)) (q (w 0x5843e488dd05ce 0x1f1401c802a8047 0x1e9c21c86070f96 0xae0b087c905ce) (w 0xac11880290db1 0x5a420d844307d6 0x1f143bf8023013e 0x1f2c2e580d1013a)))))) (q (q (q (q (q (w 0x10e40b087c90c0e 0x18d401b40238472 0x61415581690836 0x8c42b8779009e) (w 0x14942e580cf11ba 0x1f143bf8239004e 0x1f2c27b8007013a 0x5843e484390c0e)) (q (w 0x67c52880808047 0x111405d841907da 0x1dfc137895504d6 0x10e430387cb0f8a) (w 0x5843e48239013a 0x8c3e18375000e 0x14643e44027819e 0xa601187c302c2))) (q (q (w 0x1e5c01480031061 0x9a014c1610f92 0x8c3e180290a3e 0x24a011c1610f92) (w 0x17403180fb0016 0xa61ee88e4804f 0xae15382b70329 0xde01186f10ecd)) (q (w 0xd2c08183e704b9 0xb540118767008a 0x89434f4037806e 0x18d425d823f0d06) (w 0x33c45c88070642 0x1dfc17c804d0e8e 0x1494110809d0f8a 0x181c3e580230ece)))) (q (q (q (w 0x1e9c23287970872 0x5843e4803705ce 0xb742668a8e8047 0xf0403c85bf010a) (w 0x215a01bc6070e36 0x172c03f814f1256 0x32c11c816d0062 0x5b44624039818e)) (q (w 0x1360dc8762808b 0x19e14883ab0025 0x1ed203cc28114c9 0x72c26d407f8046) (w 0x105416383a28103 0x215c21a8433003e 0x22e4f480ab004a 0x196433680a10cfd))) (q (q (w 0x202c0ac80c70caa 0x27a447582f902e6 0x8e4476808b1336 0xacc0638a98813b) (w 0x2740b9880b02b2 0x1e5c3b388eb05f2 0x27a43e287a70f86 0x472050c3650472)) (q (w 0xd2c0fa40af8696 0x2bc0b2826d046e 0xc7c19082a10416 0xb3c05e86ce815f) (w 0x1be405c82e50c72 0x127c05781210246 0xbe401187b50206 0x2be09286e100ca))))) (q (q (q (q (w 0x3a412e80c51251 0xb541a585590172 0x2bc2a2878d0df2 0xbe409286e100ca) (w 0x28605087670206 0x7f2057c4770d59 0x2ce47582f902e6 0x18ec23e835d00e5)) (q (w 0x1ee404e40bb8bda 0x28405a836508b2 0x2fe22c8506813b 0x27605085d5013a) (w 0x28404e84510fa9 0x14cc05180b2813b 0x28415984590c02 0x2842ea80bf013a))) (q (q (w 0x55c2ff8a36813b 0x2d441d40b3939e 0x276050809d017f 0x1164066c1030091) (w 0x27604e80a1016a 0x1e4a050c4590141 0x1e943b187a9095a 0x107a04ec09d0142)) (q (w 0x118c19f40a1801a 0x55416f812b01aa 0x46a07dc63d0502 0x54042411b82ca) (w 0x2142678200810b 0x174437c85930542 0x17b431e80070502 0x1f2c04e801501f6)))) (q (q (q (w 0x32c0b987fe810b 0x13f40bb40fb86f2 0x1c843bc80a30376 0xbb433f41338472) (w 0x16242ff81ef0aca 0x37c37084050f22 0x4cc15582bd0416 0x115a09ec2170f8a)) (q (w 0x49c33f81bb0166 0xaac09e833b05de 0x1f1409982a1057a 0x3ec4f48281042e) (w 0x1c1a484d3000e 0x2143cb87c306ca 0x11643d38459013a 0xe00187b4810b))) (q (q (w 0x2ce3d3808506ca 0x35406d84630c8d 0x49e1408643070e 0x125c17a84fd02ad) (w 0xafc1e180a5013e 0x8e4093828b128e 0x1eac00a85d5074e 0x1343d8851f0eee)) (q (w 0x1e4c00280b5062a 0x2cc3008005016a 0x2740038085013a 0x1f0a04ec45b010b) (w 0x280a001c0030a32 0x1bc43d240b3882e 0x4f626680128267 0x22341f486310b15)))))))) (q (q (q (q (q (q (w 0x57e2f684d482af 0xefa0b0c5190a75 0x2120bbc8d106ae 0x27403f408588d6) (w 0x2d422c8004813b 0x1d41ae801282f7 0x5431e85ed078e 0x1d416e801282fb)) (q (w 0x5431e83c70b7e 0x4be06f812e80eb 0x191a0bfc0b50009 0x36e098834301b6) (w 0x1ea042c0850139 0x11c2868511071e 0x3e42df8880808f 0x85407487cb0b0e))) (q (q (w 0x41c20680eb0566 0x1942b0838f1532 0x143428880c5018e 0x564405803f0dc2) (w 0x23ac17c812502ca 0x1f1411c84f7008e 0x13843cb85230ab2 0x1be42e784e109b2)) (q (w 0x21407087670712 0x2a62023c07f13d2 0x11640234065807e 0x276291883680f7) (w 0x42c0e3858100c9 0x122412484ef005e 0x28340bb80a3025a 0xacc299814b00b6)))) (q (q (q (w 0x38405d850106ce 0x27a404285cf002a 0x179c11c80b50f72 0x11c2ea85070712) (w 0x1fc22d804780f6 0xda023c04708d6 0x17d421f40658c7a 0x1ac4140833b01aa)) (q (w 0x173c286850b01e2 0x3cc08d407b8256 0xbbc23188ab01aa 0x4bc10586c68147) (w 0x15842ba86b10676 0x1384095828100f6 0x148c07080a301c2 0x1f2c1a486f90502))) (q (q (w 0x21400a879700ca 0x5ec03f845b008e 0x182c12d4047808e 0x13841a584ed0066) (w 0x288412d4065893e 0x13b4278803307b6 0x1384070834b05aa 0xf42051c10300f7)) (q (w 0x1364019887b027a 0x1384070834b00ca 0x90c0fa4065893e 0x116c03285448177) (w 0x19602380850206 0x6dc26683110aed 0xf6c2af80130366 0xb54276814709b2))))) (q (q (q (q (w 0x21427080e10696 0x1942fb8651008e 0x11c003807f0baa 0x127c20380a080cb) (w 0x28626485cf0c76 0x9c417780c5014d 0x16bc2da816504da 0xb4131813f046e)) (q (w 0x157c0ec81df06d6 0x13b4278803307b6 0x1384070834b05aa 0x132422a80a1010a) (w 0x1940238085002a 0x2d402380cc805b 0x1e9c016c02d00ca 0x13422c8132808f))) (q (q (w 0x11a032c02d008e 0x37c36e40a188b2 0x19e403c804300a2 0x203446e82ef060e) (w 0x20cc2918777019e 0xa2c4a3809f014a 0x4cc3b18643024e 0x542ea80a10f4a)) (q (w 0x1ec4023808509ee 0x1d8a021c02d00ca 0xa843f64051800e 0x127c0af81c30516) (w 0x10c04285d50c76 0x19601680a1008e 0x19402180a30109 0xb4028804708d6)))) (q (q (q (w 0x28043e1402d8086 0xa840a44043805a 0x1d408a83070df2 0x1f143bf87cb02fa) (w 0xc63e180310472 0x1f0c29087c50071 0x1d9c00183470062 0xe01680430f86)) (q (w 0x1544158403188b2 0x158417785871446 0x18ec110899f125e 0xa8402c85008073) (w 0x534178823d0a66 0xd3c2f3803b003e 0xd1c4cd83890c1e 0x1d94110823902da))) (q (q (w 0x5fc300877b0f72 0xb400180b50062 0x289c1e585868007 0x24432e85610d82) (w 0xbbc17e82f3029a 0xc61108a230496 0x8f201dc1291329 0xdcc1d040438376)) (q (w 0x6ba023c40100a6 0x202c0ac82a3018e 0x23ac17c803102ce 0x16b418a82390a4a) (w 0x116c3cb808b0442 0x14941c485ad0006 0xc60168355005a 0x156c17c8a250c29)))))) (q (q (q (q (q (w 0x1be42f683910b7e 0x133c00983890f96 0xc41aa802d099a 0xe3c0494031805a) (w 0x17cc00980ed0842 0x1cec01b40138026 0x153a01bc7670c32 0x294c215867f0d4a)) (q (w 0x1962028c7790086 0x17f433f81410166 0x7b2028c0510556 0x59c0f78211060e) (w 0x173433f40598472 0x1964f481e50cb2 0x27a408a805900a2 0x1f2c11c85cb1302))) (q (q (w 0x13dc01887c5006e 0x862018c02d0006 0xbe40b3880b02ba 0xde11c811511d6) (w 0x1ed4018c4590061 0xd62028c02d05ce 0xe403985bf0ab6 0x1d9400682e70a4a)) (q (w 0x101c01682e702fe 0x11c41c400d8b9e 0x26a40ab83390086 0x18ac39082fd05e6) (w 0x1dec292805b052e 0x140415982210f72 0x5fc3b28003001a 0xc401682e700a2)))) (q (q (q (w 0x27dc2b381b08007 0xd3c0b68045039e 0xc8451187c30246 0x16b4110852505f2) (w 0x4a006c003005a 0x6d41c8806b01a6 0x52c09d4013893e 0x5940ff81c50312)) (q (w 0xe2c04886e9127e 0x1c2e880130ae6 0x6d403080b9093e 0x48409182a10df2) (w 0xa417c83211446 0x1494110849f002a 0x15140068003005a 0x3600180070ece))) (q (q (w 0x7c009c09b02ad 0x1141a7860f0ace 0xc629288b90442 0x2b415b82a70025) (w 0x4e110852510fe 0xc651182a70061 0x4c018831701ad 0x8841a7860f003e)) (q (w 0x1dfc00387670027 0xc018c7c30f8a 0x18b201cc00d005a 0x16bc121808d0606) (w 0xa14063802a8087 0x59429c879700aa 0x1dfc2928189031e 0x11617c82210f8a))))) (q (q (q (w 0x2e415082630296 0x10c37c88b91446 0x17dc2e8878d05f2 0xb4003876705aa) (w 0xc2ea80070ca2 0xe601c800d0bee 0x5e4121824501e9 0xa8408480450296)) (q (w 0x288c05c855900de 0xbe401486f91172 0x1c3b3822102b6 0x3401c803100c2) (w 0x3622c802d0006 0x57a014c4b50065 0xb9c3da40318c76 0x135a01cc02d001a))) (w 0x439276 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1148534461332889653),(2,8301998720050741059670),(3,1581108),(5,1098979475155214388),(6,1148536116707532885),(8,16712015912),(9,2535600813986300496929045868871721),(10,163),(11,136902083264576),(12,2040039),(14,16979255381),(16,8560118003803140194344),(17,1835095),(18,4630945797),(19,9003060547847702609960),(20,4949482411549683983873408609984564),(21,2535563663694461678724768524812292),(22,140201960611880),(23,116561655931021),(24,1148557008301170740),(25,73753035303672658330419349),(26,572014334193418278),(27,3911007016939516403716),(28,1148541064509857877),(29,8117490733720443977873),(30,1144050659156983928),(31,4161183751),(32,468430992672219143),(33,31435465893736024822325253),(36,117660092907572),(37,141302345416897),(38,1139534415010627648),(39,309517049565537041295142453266),(44,3557154857),(46,9195020328),(47,136903559790678),(49,9195003944),(50,2535563671553217339956758638018564),(51,9445881510652964077758),(52,7379346223155702169641),(56,38085258954455229361668140),(59,40878588655868438485289975538365308936),(61,76170849986356776333115432),(63,1835222),(64,57179973853229),(65,47834460495901),(66,1148544363044741160),(67,981897982156251301),(69,307041170114299709283757162501),(71,69823350874141),(73,9798992004),(74,1013427576855535702),(76,117661972979867),(78,8121032790),(86,4362461216),(87,53882311630898),(90,123703179010133),(91,990895282651799685),(92,10537312308),(93,9002857887516893413428),(94,846777893941313576),(95,123703178993736),(96,32988906004525),(97,41874982203579477561631076364007342216),(100,16711622696),(102,117653515960360),(104,47832111587335),(106,106114751766568),(107,4362567721),(109,633893309312767021186458820648),(112,15638257704),(114,70126183868674899044253736),(119,96218475716648),(120,127005338427432),(125,57181517455367),(126,292768063861006357),(127,418870503634346005),(129,12415565864),(130,136901613223976),(135,544759510679549847462585974924),(137,3355713563),(138,3355779079),(139,8523726907),(142,6789194543930004275240),(143,69827377405997),(154,963886876610707520),(157,9002853371271070253108),(160,26643054691),(161,1116998273119723561),(162,68727664648261),(168,12684009508),(169,1315079681447600137),(170,77380661164105355031191592),(171,20771378196851228430582132252265005100),(172,35738289086509),(176,1139537163924217961),(177,9445854497302811967528),(180,6308945939),(183,15089999660526313381934),(186,69827176153135),(191,8301998720050741059669),(206,69827377815617),(213,8560118009300698333224),(215,17614380495505692020844087172137107460),(216,307041168527758110209454997532),(220,16980385985),(221,14647097636781151133702),(222,113811198795911),(226,102266259734690),(230,50583239294995),(232,76472859846120726573711412),(235,105016045478050),(243,76775866388575340004229286),(244,572014334193319983),(245,314474552710721136029979852844),(247,7449518127),(248,69827176079407),(263,37480611536681379444596764),(265,2150158272886847717547753259286534),(267,68725181620297),(268,292768064666509353),(271,20771337580030681127386425495774412844),(281,4058752127208774164559),(282,172881721430971722680908198335741566500908),(290,12013690932),(291,5838954549),(296,8322211925),(297,101716839407668),(299,2150098845719558045365482201071620),(301,846777896022474804),(305,9002857882567748780084),(314,10805059632),(315,69827377504309),(321,9261310487120478986302),(322,3910988990995329368068),(325,9150598488138068492316),(326,614073875976916140493055770744),(328,9445881510652964102334),(329,9150598490336890331256),(330,69823015378970),(333,69827377504316),(348,1098944834431164433),(353,74659729605326637284753460),(355,307041169708493862059672879132),(358,633893310308999296356407574662),(360,15053115179580162408514),(361,1139511871801630772),(362,2007092),(369,9445872477611964604468),(370,139100905775156),(371,66526292647977),(372,69826370871355),(373,14647012054643396198404),(383,130857387614409),(386,8523595835),(396,5132068673496107339699262071480353),(397,123709890871453),(407,32038674249289998237212676),(412,37782953658532082238308398),(419,56628405936150),(421,11073388584),(424,56628204609558),(425,963875879145250848),(436,21104030009140724628202379155176013868),(437,954875284611965060),(447,37782842987066041464700932),(449,12027736550504854511622),(450,9408884439714182586569),(451,77380661164109754017267869),(452,46733606690845),(459,120410550632592),(469,9445881510652964200638),(471,1567320846287626268),(478,15089914069593136472110),(490,69826370871318),(496,16913375373),(499,12013199425),(500,59380607868976),(503,6612323053149397508778612607746054),(507,17614096571487847391850653825233993734),(510,262468980880201815603684622340),(526,14647120165776485146642),(539,1148541613930717359),(547,1139547059529613432),(549,572025876515373109),(559,21103644531931258929699326225044094980),(561,140200686117036),(575,122406875511274444941312006),(595,1139514621251829812),(601,9335034403677772824780),(625,8032148671855894959514784274792489),(634,1823994134176776196),(640,138552828133500),(641,3837386691975651647561),(643,9150598488138068787264),(647,77077323035185856701276317),(666,4094124054),(674,2064508),(677,1139540463667921060),(683,32039928803546089866297350),(695,69825900986415),(696,4362412061),(700,47833453936662),(713,46733271146525),(720,1116998268757925941),(721,69822545518633),(732,16711860310),(734,117661972291668),(740,68723436593172),(741,562979093835259945),(748,9371959417022582866041),(755,8301998720048258031644),(756,37480537758713932323094556),(764,2515281261345102890347479655743508),(768,8486515701484524347494),(793,1153061708313116862),(799,139654955982901),(803,633893309312767021187264168093),(811,9150620954450769649737),(812,1787965337157812228),(816,1842008532686258180),(819,262463237855265752723526688774),(821,14905446628856040898589),(824,3252517),(828,252559716987521837668862312452),(831,1783483730447679532),(832,14905446626656480772125),(833,1819512527466643500),(834,1842030525603495980),(845,3252551),(847,14942340130748496445506),(849,14610298737421724516418),(850,27381252195),(851,32039670540121858879045636),(855,1918587496001439842308),(856,869298643609600157),(857,1918587497101152796676),(888,5839003701),(931,5839003698),(950,69827176546369),(954,8523538485),(964,14942340133497879494722),(966,8389140509),(1017,8523849822),(1018,51682885672982),(1020,633902376256405123706014400657),(1021,1040471),(1025,69827176489022),(1027,8254898198),(1029,4161183766),(1030,5838979125),(1036,8523538517),(1037,101712879157288),(1041,983112),(1051,704584),(1061,69827176415297),(1067,3557064724),(1071,262470492037476332793191841836),(1082,69825901346878),(1085,1139538264241840292),(1089,69823350849574),(1091,77078097897519443577815218),(1094,68726725238869),(1103,69827377741889),(1109,4161183782),(1114,69823350874150),(1115,69825901010985),(1116,68723839320109),(1117,69823350849558),(1131,69825297104934),(1132,5839003686),(1134,3557081110),(1140,60480119504941),(1152,262474118076930293647676858374),(1154,562997787881807901),(1163,66497856833787026402869393),(1164,631419243840446821342454792354),(1176,8523849815),(1177,69827377872990),(1181,468400752277233669),(1199,954842291477291049),(1204,9150454357554480742416),(1205,50583642480660),(1212,121501739794452),(1215,414377899123326996),(1216,46732801286149),(1223,69825297129531),(1227,119688268305299409180672066),(1243,4501275802401721557015),(1264,9445881505702812721327),(1266,69827377872958),(1268,67),(1275,4094124070),(1288,69827377815614),(1293,69823350931504),(1294,69823350874134),(1297,35738289143849),(1299,495453138984640553),(1310,562985691710398496),(1317,170161456337575601869779096912309474443270),(1321,15089819494550180372486),(1322,51682885484566),(1341,76473782561670216627486877),(1355,69825901010991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x11612084170b31 0xb4173817f06a5 0x622023c00d0072 0x59c338818d02a6) (w 0x22341f481570d46 0x1acc015897e80a3 0x10c1bf80cb018e 0x85c028402b8442)) (q (w 0x17fc01540518a4a 0xc5c15b82a700a2 0xb9c3dc877b01ae 0x1d92015c5250442) (w 0xb4173817f01ae 0xd84443808680a3 0x26427684eb04a6 0xc6c088810d07c2))) (q (q (w 0x124270852d070a 0x173c05c803105aa 0xac3ca80510542 0x140402380130f6e) (w 0x1dec00180f70062 0x1d9411082750f72 0x34173803902fe 0x15c43b24003805a)) (q (w 0x34173803902fe 0x3400186f7005a 0x1e9c001c02d05ce 0x1bd2009c459001b) (w 0xbe401883210246 0x88400987a50de2 0xb4001800d009a 0x13a015c0030f62)))) (q (q (q (w 0x1e240b484f51276 0xd1c3d48067078a 0x91c06782ef0d06 0x344292880d00b2) (w 0x172c37887630c86 0x4c3d2802b0472 0xc01687ab0eee 0x6140a84031801a)) (q (w 0x33c17788dd0682 0x4c3d2820b101a 0x1d8c321895f0272 0xc01680310442) (w 0xce42c3400d801a 0x5b41f584bb00e2 0x15e452a823f02ce 0x33c3a388d91172))) (q (q (w 0x1d8c110852505f2 0xac3bb8619000e 0xb400180130f4a 0x8e42e54003801a) (w 0x4e03680c2801b 0x1db2015c4530005 0x1892016c5470a86 0x95a018c30903de)) (q (w 0x168c17d8219007e 0x116c3cf4039805a 0x1262dd8162808f 0xda2027c16d1169) (w 0xaf433f40518ad6 0x540e240598556 0x18600a86b080b7 0x1fe2035c015094d))))) (q (q (q (q (w 0x5448c4071802a 0x1d600a838680e7 0x36a03cc01503ad 0x543234087802a) (w 0x5600a8154811b 0x7c415d82a9065d 0x8e40548593049e 0x32c06386588123)) (q (w 0x117422c87c88133 0x27e3fd87bc8137 0x28e3f380a18136 0x296319857500c1) (w 0x29e2318325122d 0x1f22059c12b0519 0x20c3de40c388c2 0x1c0406187af0136))) (q (q (w 0x21c06a84628107 0x1dbc01e804b002a 0x26c04180c31036 0x1bc43de40158f92) (w 0x1f9200ac09b002a 0x1f243de81b91262 0x15cc03b403d8136 0xc94052404b8b9e)) (q (w 0x143c20783d90222 0x1fd203bc31b0c86 0x12c03b8083896e 0x1f402b8223080a) (w 0xd443e984e10a4e 0x4b40a180e3019e 0x8e405189050e02 0x1ebc128879f0f92)))) (q (q (q (w 0x5404d87bd0186 0x118c196801280ef 0x190c21b829100c2 0xec19980888027) (w 0xeac033829300de 0x1b94009831b014e 0x1f4c321844700ee 0x50c07180cf06a2)) (q (w 0x9444828701025a 0x1ebc3e482390146 0x5404d87bd0186 0x2784046401381ce) (w 0x1e408740678c86 0x103c1ec8067061a 0x20c18d850f072e 0x1f402b84050096))) (q (q (w 0x19e067820b0a4e 0x1b944b482cb00e1 0x3c03480b280df 0x1bc03e80670012) (w 0x33c1a887d309c2 0x4b4051864300ea 0x543cf89050e02 0x30c3d782510472)) (q (w 0x4c3e4809b0f7a 0x2604d87bd0b42 0x2c406c806700e9 0x24143808643026e) (w 0x8e41a887d309c2 0x30c3d7809b0f7a 0x24062803d0fce 0x1f240dc87e50f3e)))))) (q (q (q (q (q (w 0x7dc0394013802a 0x434165806105b6 0x19c0078097059a 0x12c18d80dd00ea) (w 0x15c11184050026 0x190c09b85270dca 0x1c041a887d309c2 0x1ef411c8015120a)) (q (w 0x31406187af0136 0xf43f381b90fca 0x3e3e480090f3e 0x1f406e806f00e9) (w 0x1ebc4828701001e 0xf43f386430186 0x1ef409b81b90fca 0x168400487c90136))) (q (q (w 0x1f22004c09b0f7a 0x93a004c00908d6 0x1fa007c24b0cce 0x26004846d0136) (w 0x1f743b681b90ed5 0x4e2a385430fc2 0x1ec200ac1b90ec9 0x543df403d809a)) (q (w 0x2b408c8030802b 0xa54089831e8063 0xfc01889010546 0x220c17d88bb02b2) (w 0x25ac42f40318472 0xb44499856900a2 0x1efa025c5c90d0a 0x1d92026c7e90056)))) (q (q (q (w 0x1f32028c7730056 0x286a02bc7b50056 0x19e2030c2af0182 0x1ed2033c8ab007e) (w 0xf43d34015802a 0xac0dc87cc807b 0x152a026c04d002a 0x1f12034c0e109c2)) (q (w 0x13402840138026 0x18942c68232809b 0xbec016876d046a 0x1e5401587a2805b) (w 0x1be00187b280a3 0x22002c0050ec9 0x1ee40184071813a 0x2404a87648063))) (q (q (w 0x1f04230800280e7 0x116400480730062 0xb4401f8a528063 0x7c43f9830b0096) (w 0x27a42ef811f042e 0x163c048404b8f8a 0xd5c1b584330036 0x215c0a5887b09e2)) (q (w 0x19a00dc5bf0152 0x59406381e703c6 0x22c18588ab1016 0x1e9c02587cb0036) (w 0x116c270879708a6 0x1f0c01580e10ba6 0xc403f80570f8a 0x6e4f4800900e2))))) (q (q (q (q (w 0xc600d84610045 0xbec31f844b0a01 0x2d401880030f66 0x6c21c80230012) (w 0x12c498803c8097 0x2d401880030f66 0x13dc004801b0046 0x12e230807e8063)) (q (w 0x12c04285d900fd 0x19e3fd80090062 0x87c51e89b71439 0x18144f284910ada) (w 0x2a5c11c89e9023e 0x1ee417d82b30bbe 0xc404287c10f6e 0x19c02587a50012))) (q (q (w 0x240258067026a 0x19fc0dd85f880e3 0x16342c785e50a06 0x200c43a82e9005a) (w 0x1c43dc89e90ac6 0x1edc11c856f00c2 0x2143e082fb007e 0x1e9400483890062)) (q (w 0x14040b0804b00ce 0x24018804b00e2 0xb40388014805b 0x100c474401580ce) (w 0x198432c82d10cfe 0x158c0458875022e 0x1e9c3e281e913d2 0x20dc07d845308b2)))) (q (q (q (w 0x9bc06384390036 0xb600a82390616 0x123424983e50d3d 0x7c21a83a3073e) (w 0x2a434084f5004a 0x31c016800f0b26 0x27a418580fb04de 0x20dc00d823903d2)) (q (w 0x114c22c87a70f8a 0x10d2007c0150872 0x107424881450156 0xaac02c81eb0132) (w 0x13e406385991496 0xfc26284bd0a86 0x1fcc4f288ab04de 0x7a421c89e90616))) (q (q (w 0x5408f85df0472 0x5421c801b001e 0x10e4004801b0a32 0x116402b400f802a) (w 0x2400a8439001e 0xebc057820e801f 0x105c0e686a50866 0x1ad44c081bb0072)) (q (w 0x114c1de867f0f4e 0x23c0b582190546 0x168c02782fb04ee 0x1f1411c8061116a) (w 0x10e44f480570ece 0x5622c8009001e 0x2402b88b70f85 0x6e22c8439001e))))))) (q (q (q (q (q (q (w 0x18942f2856909c5 0x3c4f483050c46 0x12f41c183f6803f 0x198434e801f098a) (w 0x45440580c70132 0x13dc4f488370616 0x260402682390036 0x5418a8453007a)) (q (w 0x10e4015800f0026 0x2644cb40138012 0x1fcc4058065098a 0x168c4c0830b022a) (w 0x27a43e687a70f8a 0x1164007800d0472 0x2401584530026 0x1fa009c04b001b))) (q (q (w 0x53c01b4015801a 0xa8c33f81bb10ae 0x22d417d816b0432 0x1ee400287a500c2) (w 0x542ec85a313d2 0x3c00680130006 0x542ec87750012 0x4c004800d0006)) (q (w 0x2408280488013 0x3e00480cc801b 0x392009c4530095 0x40a00ac09300c6) (w 0x2ec02d401b8012 0x8417180ef00d6 0x7e004805d0356 0x2f401080f100d5)))) (q (q (q (w 0x7c049801500c6 0x96a005c0090016 0x2400982d50052 0xbec0b68034802b) (w 0x860048262803f 0xb52012c0090489 0x2417240298012 0xb600481b08057)) (q (w 0x1aca018c0090d5d 0x2416140378012 0xf600482d28073 0x2e201fc00903a1) (w 0x2409d40498012 0x136004834a8097 0x9a003c009000d 0x2403d40278012))) (q (q (w 0x286c08083208013 0x104109404f85f6 0x16542cb82410a06 0x594139826d11ae) (w 0x3fc027820b023a 0x10d2020c2fb091a 0x3f433581cd08fe 0x5cc08e820b1436)) (q (w 0x16617d816502e2 0x384005860b0029 0xa4026801b00d2 0x4c00d8008802b) (w 0x17640c87b48013 0x1862f284750c45 0x16942d480330041 0xd2019c0130052))))) (q (q (q (q (w 0x1f0c013804100b2 0x1e5c00a800b0a46 0x116c3e4864f0df2 0x13400d845d007a) (w 0x1e9c30c89e90052 0x1d9c17d87c50026 0x10e441b400b800e 0x6e293801e802b)) (q (w 0x9e4c781190a69 0x63c0b381cf0059 0xdc4bc4035831a 0x17742c788070c22) (w 0xc2015c02b01ee 0x4642ab88bb0482 0x1db442585690bd2 0xd402980550056))) (q (q (w 0xc842938545004e 0x3dc17d8a230442 0x6432787c50052 0x186400a801b0f86) (w 0x2c00987a713d2 0x6600387670a8a 0x10c40e6859708bd 0x3f415a82a50086)) (q (w 0x288c00c86f9009e 0x2c11080150a4e 0x4c3d389e90a8a 0x1c3b382fb0f8a) (w 0x5bc10b82d08017 0xbfc14d889f0f2e 0x27943e185610ad6 0x1d9c17d800b1422)))) (q (q (q (w 0x4c3d389e9000e 0x4c3d3805d0f8a 0xb1a00ac4590017 0xe6c353842f00c2) (w 0x15a401680810806 0x15a451340198ad6 0x220a00dc5270802 0xbec0b381750b22)) (q (w 0xae2f48556804f 0x201c139804505d5 0xfba016c1410132 0xb4000805506b6) (w 0x12f42a186a30d36 0xc2c3f989e5098a 0x4c2de4001842e 0xc405a800e8063))) (q (q (w 0x1eba01ac0150016 0xf6009879308d2 0xc201ac0350141 0xc600580bf002a) (w 0x27a020c05f0f79 0x2c23480150062 0x11440c8794808b 0x540058031007a)) (q (w 0x1040ce80168063 0x192c28087fb0baa 0x32401c800d0c8a 0x4c02680350022) (w 0xc41c980150016 0xe6c01b83fc801b 0x13c40a5818f00aa 0x44418c802f0806)))))) (q (q (q (q (q (w 0xa42f380490956 0x88429383930026 0x155a008c2a10242 0x4400bc0fd009e) (w 0xc840b2816b0506 0x6c17d8a230442 0x149c00f860109c2 0x73c0d740118026)) (q (w 0x6244fb80550482 0x62017c18d1106 0x63c02a81af056a 0x90428680330296) (w 0xf5445d85350ac2 0xa841c989e90022 0x2c00f860109c2 0x288c017816b02ca))) (q (q (w 0x149c110802705f6 0x54280800d0062 0x10c01640118026 0x12cc23982c70d46) (w 0xc640498403037a 0x8402d85af004a 0x7c3dc89e90096 0xec05b801b0a4e)) (q (w 0xae436f803f00da 0x1404255810d0052 0x4840248a230542 0xc400682210642) (w 0x179c3d2800505f6 0x9600980150016 0x177401b802b1095 0x139c0c78a7b00aa)))) (q (q (q (w 0xa42f380250296 0x5ac150801b13d2 0x9c17d8a23005e 0x3401885270442) (w 0x2c00280110a02 0x4c00a87a50f72 0x5e17d80168023 0x14d40c780550031)) (q (w 0x94008814b07aa 0xbc0b5801713d2 0x149c01382fb1446 0x1400682210036) (w 0x543d287b90016 0x7c00080310026 0x4c3d287bd000a 0x149c00a800b13d2))) (q (q (w 0x63fd8031001a 0x5400087fb0b71 0x1603787ae8003 0x2e007845b00a1) (w 0x11a006c0570f91 0x2e000800f0016 0x3e00180b50f99 0x1400580119046)) (q (w 0x1f02005c0130002 0x4009800308b2 0x32001c001001a 0x400187bd08b2) (w 0x7400486568007 0xc007800b0726 0x260008013000a 0x1174005c46d00fd))))) (q (q (q (w 0x8c00640098012 0xa2c3c68250801b 0xc0088004802b 0xa12008c0130002) (w 0x9440c780551172 0xbe406785270442 0xa841f38020802f 0xbe41108029063a)) (q (w 0x2400b814b0012 0x1c21c85070092 0x4400787d9001a 0x4c00080050006) (w 0xc21c8507002a 0x4002800d000e 0xe22e80018026 0x1800b0001))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h48 h56 h58 h59 h64 h76 h91 h108 h114 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u56 Z2017 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),(R u76 Z1437 76),(R u101 Z2311 101),Z3522⟩,⟨Z687,(R u27 (R u15 Z1565 15) 27),(R (R Z2616 u59 59) u179 179),Z3958⟩,⟨(R Z988 u91 91),Z1788,(R u56 Z2869 56),(R Z4086 u48 48)⟩⟩,⟨⟨(R u1 Z39 1),(R u56 Z1200 56),(R u121 Z2102 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z466,Z1500,Z2361,Z3663⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2656,Z4008⟩,⟨Z1036,(R (R Z1843 u44 44) u164 164),(R u121 Z2934 121),Z4112⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3297⟩,⟨Z502,Z1520,(R u15 Z2400 15),Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),Z1656,(R u37 (R u21 Z2710 21) 37),Z4033⟩,⟨(R u85 Z1069 85),(R u101 Z1901 101),(R u121 Z2978 121),Z4132⟩⟩,⟨⟨(R u76 Z178 76),Z1338,(R u108 (R u76 Z2262 76) 108),Z3327⟩,⟨(R u108 (R u76 Z606 76) 108),Z1543,(R u121 (R u114 Z2516 114) 121),(R Z3909 u48 48)⟩,⟨(R u114 Z929 114),(R u114 Z1750 114),Z2806,Z4067⟩,⟨(R u85 Z1112 85),(R u101 Z1941 101),(R u57 Z3111 57),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2046,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z405,(R Z1442 u91 91),Z2329,Z3601⟩,⟨Z718,(R u27 Z1571 27),Z2639,Z3984⟩,⟨(R (R Z1011 u28 28) u148 148),Z1801,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z63 65),Z1216,Z2117,Z3247⟩,⟨Z478,Z1506,Z2370,Z3670⟩,⟨(R u76 Z814 76),Z1635,Z2667,Z4017⟩,⟨Z1040,(R u108 Z1858 108),(R u121 Z2938 121),Z4117⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u108 Z2203 108),Z3306⟩,⟨(R u27 Z528 27),Z1527,Z2414,Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z4038⟩,⟨(R u21 Z1077 21),(R u37 Z1907 37),(R u121 Z2982 121),(R Z4138 u48 48)⟩⟩,⟨⟨Z190,(R u27 Z1355 27),(R u108 Z2266 108),Z3415⟩,⟨(R u76 Z612 76),Z1547,(R u114 Z2586 114),Z3942⟩,⟨Z943,(R u114 Z1758 114),(R u56 Z2814 56),Z4072⟩,⟨(R u21 Z1133 21),(R u37 Z1961 37),(R u57 Z3124 57),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1189 56),Z2064,Z3207⟩,⟨(R u1 Z420 1),(R u21 Z1461 21),Z2346,Z3635⟩,⟨Z723,(R (R Z1600 u79 79) u91 91),Z2644,Z3994⟩,⟨Z1016,Z1813,(R u57 Z2925 57),Z4102⟩⟩,⟨⟨(R u65 Z69 65),(R Z1230 u120 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3260⟩,⟨(R u76 Z486 76),Z1512,Z2375,Z3742⟩,⟨Z819,Z1641,Z2682,Z4023⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4122⟩⟩,⟨⟨Z148,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2250 108),(R Z3316 u120 120)⟩,⟨(R u27 Z532 27),Z1533,(R Z2430 u79 79),Z3870⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1698 65) 101),Z2753,Z4043⟩,⟨(R u21 Z1083 21),(R u37 Z1912 37),(R u121 Z3037 121),Z4149⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u108 Z2270 108),Z3491⟩,⟨(R (R Z666 u69 69) u79 79),(R u27 Z1554 27),(R u114 Z2591 114),Z3948⟩,⟨(R u27 Z954 27),Z1771,Z2832,Z4077⟩,⟨(R u21 Z1143 21),(R u101 Z1986 101),(R u121 Z3138 121),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,(R u57 Z2076 57),Z3211⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R Z2351 u48 48),Z3644⟩,⟨(R u15 Z731 15),Z1620,(R u56 Z2652 56),(R Z3999 u48 48)⟩,⟨Z1028,Z1825,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4107⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1239 27) 57),Z2170,Z3291⟩,⟨(R u76 Z497 76),Z1516,Z2394,Z3765⟩,⟨Z823,Z1649,(R u114 Z2689 114),Z4028⟩,⟨(R u85 Z1064 85),(R u101 Z1894 101),(R u121 Z2973 121),Z4127⟩⟩,⟨⟨(R Z162 u12 12),Z1334,(R u108 (R u76 Z2256 76) 108),Z3321⟩,⟨(R u76 Z594 76),Z1539,(R u108 Z2472 108),Z3899⟩,⟨Z923,Z1723,(R Z2778 u50 50),Z4048⟩,⟨(R u85 Z1106 85),(R u101 Z1935 101),(R u108 Z3095 108),Z4156⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u76 Z1432 76),(R u37 Z2284 37),Z3505⟩,⟨Z675,(R u27 (R u15 Z1559 15) 27),Z2607,(R Z3952 u48 48)⟩,⟨Z969,Z1775,(R Z2855 u120 120),Z4082⟩,⟨(R u85 Z1157 85),(R u101 Z1998 101),Z3166,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R u56 Z2023 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z400,Z1438,(R u101 Z2317 101),Z3524⟩,⟨Z690,(R u27 Z1566 27),(R (R Z2618 u59 59) u179 179),Z3959⟩,⟨Z989,Z1791,(R u56 Z2875 56),Z4090⟩⟩,⟨⟨(R u1 Z43 1),(R u56 Z1201 56),(R u121 Z2106 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z469,Z1501,Z2365,Z3665⟩,⟨(R u15 Z780 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2664 56),Z4012⟩,⟨Z1037,(R (R Z1844 u44 44) u164 164),(R u121 Z2935 121),Z4113⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z504,Z1521,(R u15 Z2401 15),Z3813⟩,⟨(R u85 (R u65 Z862 65) 85),Z1657,(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),(R Z4134 u48 48)⟩⟩,⟨⟨(R u76 Z181 76),Z1339,(R u108 Z2263 108),Z3328⟩,⟨(R u108 (R u76 Z607 76) 108),Z1544,(R u114 Z2568 114),Z3913⟩,⟨Z930,(R u114 Z1752 114),(R u56 Z2811 56),Z4068⟩,⟨Z1129,Z1958,(R u57 Z3112 57),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1182,Z2052,Z3199⟩,⟨Z406,(R u21 Z1449 21),Z2335,Z3602⟩,⟨Z719,(R u27 (R u15 Z1572 15) 27),Z2641,Z3988⟩,⟨(R (R Z1013 u28 28) u148 148),Z1808,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4098⟩⟩,⟨⟨(R u65 Z64 65),Z1219,Z2124,Z3257⟩,⟨Z479,Z1507,Z2371,Z3689⟩,⟨(R u76 Z815 76),Z1636,(R u114 Z2675 114),Z4019⟩,⟨Z1041,(R u108 Z1859 108),(R u121 Z2939 121),Z4118⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2204 108),Z3309⟩,⟨(R u27 (R u15 Z529 15) 27),Z1529,Z2416,Z3854⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z4039⟩,⟨(R u21 Z1078 21),(R u37 Z1908 37),(R u121 Z3026 121),(R Z4139 u48 48)⟩⟩,⟨⟨Z284,(R u27 Z1358 27),(R u108 (R u76 Z2267 76) 108),Z3420⟩,⟨(R u15 Z619 15),Z1548,(R u114 Z2588 114),Z3943⟩,⟨(R u27 Z944 27),Z1760,(R u56 Z2815 56),Z4073⟩,⟨(R u21 Z1140 21),(R u37 Z1969 37),Z3129,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1190,(R u57 Z2067 57),Z3208⟩,⟨(R Z429 u137 137),(R u21 Z1462 21),Z2347,Z3637⟩,⟨(R u15 Z725 15),(R (R Z1605 u79 79) u91 91),Z2645,Z3996⟩,⟨Z1020,Z1818,(R u57 Z2926 57),Z4103⟩⟩,⟨⟨(R u65 Z70 65),(R Z1231 u120 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3261⟩,⟨(R u76 Z488 76),Z1513,Z2376,Z3746⟩,⟨(R u76 Z820 76),Z1643,Z2683,Z4024⟩,⟨(R u85 Z1060 85),(R u101 Z1890 101),(R u121 Z2943 121),Z4123⟩⟩,⟨⟨Z151,Z1316,(R u108 (R u76 Z2253 76) 108),Z3317⟩,⟨(R u76 Z542 76),Z1536,(R u108 Z2462 108),Z3871⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1703 65) 101),(R u56 Z2767 56),Z4044⟩,⟨(R u21 Z1085 21),(R u37 Z1913 37),(R u121 Z3039 121),Z4151⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2276,Z3495⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1556 15),(R u114 Z2592 114),Z3949⟩,⟨(R u27 Z956 27),Z1772,Z2849,Z4078⟩,⟨(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z3143 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1195 56),(R u57 Z2080 57),Z3225⟩,⟨Z455,(R u85 Z1487 85),(R Z2353 u48 48),Z3645⟩,⟨(R u15 Z734 15),(R (R Z1627 u28 28) u160 160),(R u56 Z2653 56),(R Z4000 u48 48)⟩,⟨Z1031,Z1831,(R u121 Z2930 121),Z4108⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),Z2183,Z3293⟩,⟨(R u76 Z498 76),Z1517,(R u15 Z2395 15),Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,Z2693,Z4029⟩,⟨(R u85 Z1065 85),(R u101 Z1895 101),(R u121 (R u114 Z2974 114) 121),Z4128⟩⟩,⟨⟨(R Z163 u12 12),Z1335,(R u108 (R u76 Z2258 76) 108),Z3322⟩,⟨(R u108 (R u76 Z598 76) 108),Z1540,(R u108 Z2480 108),Z3905⟩,⟨(R u114 Z924 114),Z1727,(R u114 Z2796 114),Z4049⟩,⟨(R u85 Z1108 85),(R u101 Z1937 101),Z3100,Z4157⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u76 Z1434 76),(R u37 Z2287 37),Z3517⟩,⟨Z681,(R u27 Z1560 27),Z2610,Z3954⟩,⟨Z972,Z1782,(R Z2856 u120 120),Z4083⟩,⟨(R u85 Z1158 85),(R u101 Z1999 101),Z3167,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1169 85),(R u56 Z2030 56),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z401,(R u76 Z1439 76),(R u101 Z2320 101),Z3525⟩,⟨(R Z695 u142 142),(R u15 Z1569 15),(R (R Z2619 u59 59) u179 179),Z3960⟩,⟨Z990,Z1797,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u1 Z44 1),(R u56 Z1202 56),(R u121 Z2109 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z476,Z1503,Z2367,Z3666⟩,⟨(R u15 Z785 15),Z1633,(R u56 Z2665 56),Z4014⟩,⟨Z1038,(R u108 Z1846 108),(R u121 Z2936 121),Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3302⟩,⟨Z512,Z1524,(R u15 Z2402 15),Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),Z1658,(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1905,(R u121 (R u114 Z2980 114) 121),(R Z4135 u48 48)⟩⟩,⟨⟨(R u76 Z184 76),Z1340,(R u108 (R u76 Z2264 76) 108),Z3351⟩,⟨(R u108 (R u76 Z609 76) 108),Z1545,(R u114 Z2579 114),Z3915⟩,⟨Z936,(R u114 Z1754 114),(R u56 Z2812 56),Z4069⟩,⟨(R u21 Z1130 21),(R u37 Z1959 37),(R u57 Z3117 57),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,(R Z2058 u120 120),Z3205⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2336,Z3613⟩,⟨Z720,Z1583,Z2642,Z3991⟩,⟨(R (R Z1014 u28 28) u148 148),Z1810,(R u57 Z2923 57),Z4100⟩⟩,⟨⟨(R u65 Z65 65),Z1222,Z2135,Z3258⟩,⟨(R Z480 u12 12),Z1510,Z2372,Z3690⟩,⟨(R u76 Z816 76),Z1637,(R u114 Z2676 114),Z4021⟩,⟨(R u21 Z1046 21),(R u37 Z1873 37),(R u121 Z2940 121),Z4119⟩⟩,⟨⟨Z139,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2205 108),(R Z3311 u120 120)⟩,⟨(R u15 Z530 15),Z1530,Z2420,Z3866⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨(R u21 Z1080 21),(R u37 Z1910 37),(R u121 Z3027 121),(R Z4140 u48 48)⟩⟩,⟨⟨Z287,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u108 (R u76 Z2268 76) 108),Z3488⟩,⟨Z651,Z1550,(R u114 Z2589 114),Z3944⟩,⟨(R u27 Z945 27),Z1765,Z2823,Z4074⟩,⟨(R u21 Z1141 21),(R u37 Z1972 37),(R u121 Z3132 121),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1191 56),(R u57 Z2070 57),Z3209⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),Z2348,Z3639⟩,⟨(R u15 Z727 15),Z1606,Z2646,Z3997⟩,⟨Z1022,Z1819,(R u57 Z2927 57),Z4104⟩⟩,⟨⟨(R u65 Z71 65),(R Z1232 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3262⟩,⟨Z491,Z1514,Z2377,Z3749⟩,⟨(R u76 Z821 76),Z1646,(R u114 Z2687 114),(R Z4025 u48 48)⟩,⟨(R u85 Z1061 85),(R u101 Z1891 101),(R u121 Z2944 121),(R Z4124 u48 48)⟩⟩,⟨⟨Z157,Z1322,(R u108 Z2254 108),Z3318⟩,⟨(R u76 Z547 76),Z1537,(R u108 Z2467 108),Z3872⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),(R u56 Z2768 56),Z4045⟩,⟨(R u85 Z1103 85),(R u101 Z1933 101),Z3052,Z4152⟩⟩,⟨⟨Z333,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u37 Z2278 37),Z3500⟩,⟨(R (R Z670 u69 69) u79 79),Z1557,(R u114 Z2593 114),Z3950⟩,⟨Z959,Z1773,Z2850,Z4080⟩,⟨(R Z1154 u151 151),(R u101 Z1995 101),(R u121 Z3144 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1197 56),Z2086,Z3227⟩,⟨Z459,(R u85 Z1488 85),Z2358,Z3651⟩,⟨(R u15 Z740 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2654 56),Z4004⟩,⟨Z1033,(R (R Z1839 u44 44) u164 164),(R u121 Z2931 121),Z4109⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2185,Z3294⟩,⟨(R u76 Z499 76),Z1518,(R u15 Z2398 15),Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,(R Z2698 u120 120),Z4031⟩,⟨(R u85 Z1066 85),(R u101 Z1896 101),(R u121 Z2976 121),Z4130⟩⟩,⟨⟨(R u76 Z172 76),Z1336,(R u108 (R u76 Z2259 76) 108),Z3323⟩,⟨(R u108 (R u76 Z601 76) 108),Z1541,Z2485,Z3907⟩,⟨(R u114 Z925 114),(R Z1735 u50 50),(R u114 Z2797 114),Z4065⟩,⟨(R u85 Z1109 85),(R u101 Z1938 101),Z3105,Z4158⟩⟩,⟨⟨Z353,Z1435,(R u37 Z2290 37),Z3519⟩,⟨Z683,(R u15 Z1561 15),Z2613,Z3955⟩,⟨Z981,Z1785,(R u56 Z2862 56),Z4084⟩,⟨(R u85 Z1159 85),(R u101 Z2000 101),Z3168,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R Z2033 u48 48),(R (R Z3183 u58 58) u190 190)⟩,⟨Z404,(R u76 Z1440 76),Z2325,Z3598⟩,⟨Z716,(R u27 (R u15 Z1570 15) 27),Z2625,Z3982⟩,⟨Z992,Z1799,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u1 Z45 1),Z1213,Z2112,Z3245⟩,⟨Z477,Z1504,Z2369,Z3668⟩,⟨Z791,Z1634,(R u56 Z2666 56),Z4016⟩,⟨Z1039,(R u108 Z1852 108),(R u121 Z2937 121),(R Z4115 u48 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),(R u108 Z2201 108),Z3303⟩,⟨(R u27 (R u15 Z524 15) 27),Z1525,Z2411,Z3824⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z1076,(R u37 Z1906 37),(R u121 (R u114 Z2981 114) 121),(R Z4136 u48 48)⟩⟩,⟨⟨(R u76 Z187 76),(R u27 Z1353 27),(R u108 (R u76 Z2265 76) 108),Z3412⟩,⟨(R u108 (R u76 Z611 76) 108),Z1546,(R u114 Z2580 114),Z3917⟩,⟨(R u27 Z941 27),(R u114 Z1755 114),(R u56 Z2813 56),(R Z4070 u48 48)⟩,⟨(R u21 Z1131 21),(R u37 Z1960 37),(R u57 Z3118 57),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1188,(R Z2060 u120 120),Z3206⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),Z2339,Z3632⟩,⟨Z721,Z1588,Z2643,Z3992⟩,⟨(R (R Z1015 u28 28) u148 148),Z1811,(R u57 Z2924 57),Z4101⟩⟩,⟨⟨(R u65 Z68 65),Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3259⟩,⟨(R Z481 u12 12),Z1511,Z2374,Z3701⟩,⟨Z817,Z1640,(R u114 Z2677 114),Z4022⟩,⟨(R u21 Z1050 21),(R u37 Z1879 37),(R u121 Z2941 121),Z4121⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R Z3315 u120 120)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1532,Z2425,Z3868⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z4041 u48 48)⟩,⟨(R u21 Z1081 21),(R u37 Z1911 37),(R u121 Z3036 121),Z4148⟩⟩,⟨⟨Z288,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u108 (R u76 Z2269 76) 108),Z3489⟩,⟨(R (R Z665 u69 69) u79 79),Z1553,(R u114 Z2590 114),Z3946⟩,⟨(R u27 Z953 27),Z1770,Z2824,Z4076⟩,⟨(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z3137 121),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R u57 Z2074 57),Z3210⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2349,Z3641⟩,⟨(R u15 Z730 15),Z1609,Z2647,Z3998⟩,⟨Z1026,Z1822,(R u57 Z2928 57),(R Z4105 u48 48)⟩⟩,⟨⟨Z87,Z1235,Z2168,Z3263⟩,⟨(R u76 Z496 76),Z1515,Z2382,Z3756⟩,⟨(R u76 Z822 76),Z1648,(R u114 Z2688 114),Z4027⟩,⟨(R u85 Z1062 85),(R u101 Z1892 101),(R u121 Z2945 121),Z4126⟩⟩,⟨⟨Z160,Z1331,(R u108 Z2255 108),Z3319⟩,⟨(R (R Z564 u79 79) u91 91),Z1538,(R u108 Z2468 108),Z3896⟩,⟨(R u114 Z922 114),Z1712,(R u56 Z2769 56),Z4047⟩,⟨(R u85 Z1104 85),(R u101 Z1934 101),(R u108 Z3090 108),Z4153⟩⟩,⟨⟨Z336,Z1431,(R u37 Z2281 37),Z3501⟩,⟨Z671,(R u27 Z1558 27),Z2594,Z3951⟩,⟨Z968,Z1774,Z2852,Z4081⟩,⟨(R u85 Z1156 85),(R u101 Z1996 101),Z3158,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z465,Z1496,Z2359,Z3661⟩,⟨(R u15 Z744 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2655,Z4007⟩,⟨Z1034,(R (R Z1842 u44 44) u164 164),(R u121 Z2932 121),Z4111⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3296⟩,⟨(R u76 Z501 76),Z1519,Z2399,Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),Z1655,Z2700,Z4032⟩,⟨(R u85 Z1068 85),(R u101 Z1898 101),(R u121 (R u114 Z2977 114) 121),Z4131⟩⟩,⟨⟨(R u76 Z175 76),Z1337,(R u108 Z2261 108),Z3325⟩,⟨(R u108 (R u76 Z604 76) 108),Z1542,(R Z2511 u50 50),Z3908⟩,⟨(R u114 Z927 114),(R Z1737 u50 50),(R Z2803 u120 120),Z4066⟩,⟨(R u85 Z1111 85),(R u101 Z1939 101),(R u57 Z3106 57),Z4159⟩⟩,⟨⟨Z370,(R u76 Z1436 76),(R u101 Z2304 101),Z3521⟩,⟨Z684,(R u15 Z1563 15),(R (R Z2615 u59 59) u179 179),Z3956⟩,⟨(R Z983 u91 91),Z1787,(R u56 Z2863 56),(R Z4085 u48 48)⟩,⟨(R u85 Z1166 85),Z2011,Z3178,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
