import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2569935 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1657385142991847472) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736881380318609442) (lf 3408183) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 8523341871) (lf 126455112319016) (lf 8523341871) (lf 8523341871)) (lf 6376087635)) (node (node (lf 73735) (lf 8523833403) (lf 73735) (lf 73735)) (node (lf 16040452239) (lf 3391829) (lf 16040452239) (lf 16040452239)) (node (lf 5704884293) (lf 13087801408) (lf 5704884293) (lf 5704884293)) (lf 17114587355)) (node (node (lf 46732801187861) (lf 3227907) (lf 46732801187861) (lf 46732801187861)) (node (lf 170428463464486) (lf 3449251) (lf 170428463464486) (lf 170428463464486)) (node (lf 12175328519692063703106) (lf 1015892) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 860263)) (node (node (lf 303139) (lf 3178789) (lf 303139) (lf 303139)) (node (lf 68723839311917) (lf 92369446043676) (lf 68723839311917) (lf 68723839311917)) (lf 663631) (lf 1957999))) (node (node (node (lf 1335431) (lf 1007667) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 3309885) (lf 4094009381) (lf 4094009381)) (node (lf 140200686117039) (lf 11275305000) (lf 140200686117039) (lf 140200686117039)) (lf 68725718556749)) (node (node (lf 92918464454789) (lf 1711436586065559612) (lf 92918464454789) (lf 92918464454789)) (node (lf 91880723694654925561987088) (lf 3211615) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6912860231) (lf 15772155968) (lf 6912860231) (lf 6912860231)) (lf 129757942939812)) (node (node (lf 2293780) (lf 3350935) (lf 2293780) (lf 2293780)) (node (lf 1515688) (lf 3187075) (lf 1515688) (lf 1515688)) (node (lf 6241787981) (lf 15436054630) (lf 6241787981) (lf 6241787981)) (lf 860201)) (node (node (lf 1351717) (lf 3457321) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 1335348) (lf 68723570745373) (lf 68723570745373)) (lf 14027432081) (lf 8523735119))) (node (node (node (lf 873787397950718084) (lf 25233924200) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 3457353) (lf 4228259887) (lf 4228259887)) (node (lf 175926223011888) (lf 1597492) (lf 175926223011888) (lf 175926223011888)) (lf 14832738461)) (node (node (lf 6493974569610265067656) (lf 1720444884832075838) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 434227) (lf 3285391) (lf 434227) (lf 434227)) (node (lf 5436399685) (lf 15436636262) (lf 5436399685) (lf 5436399685)) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548349) (lf 3441021) (lf 1548349) (lf 1548349)) (node (lf 14027432133) (lf 1925244) (lf 14027432133) (lf 14027432133)) (lf 893035)) (node (node (lf 6912598055) (lf 3326251) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 1335416) (lf 1564735) (lf 1564735)) (lf 51132995510293) (lf 140203773452463))) (node (node (node (lf 4630814725) (lf 25233924200) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 3244363) (lf 12819226791) (lf 12819226791)) (node (lf 680003) (lf 1925172) (lf 680003) (lf 680003)) (lf 1576329145188302926)) (node (node (lf 5704491029) (lf 1153061708313116862) (lf 5704491029) (lf 5704491029)) (node (lf 1387141674136125476) (lf 3252619) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1477237857080344584) (lf 17047249022) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 127558852591782)) (node (node (lf 157234323734542) (lf 3473689) (lf 157234323734542) (lf 157234323734542)) (node (lf 68723570860061) (lf 3539327) (lf 68723570860061) (lf 68723570860061)) (lf 6375989319) (lf 1958123)) (node (node (lf 783718705347707014) (lf 3424565) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8523358271) (lf 105564391079976) (lf 8523358271) (lf 8523358271)) (lf 1531274456545656852) (lf 7449976913)))) (node (node (node (node (lf 1204357) (lf 1657384043480219696) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430754) (lf 3424567) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1040447) (lf 11275165736) (lf 1040447) (lf 1040447)) (lf 122060556427418)) (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 4362477615) (lf 3424597) (lf 4362477615) (lf 4362477615)) (node (lf 5704818693) (lf 12885590080) (lf 5704818693) (lf 5704818693)) (lf 1827025)) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (node (lf 20804255794) (lf 3473785) (lf 20804255794) (lf 20804255794)) (node (lf 1695939) (lf 17046683732) (lf 1695939) (lf 1695939)) (lf 8121032807)) (node (node (lf 319523) (lf 3227941) (lf 319523) (lf 319523)) (node (lf 68723839311901) (lf 10469408796) (lf 68723839311901) (lf 68723839311901)) (lf 663629) (lf 8523735143))) (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 3440961) (lf 7315234853) (lf 7315234853)) (node (lf 1581121) (lf 139649252048936) (lf 1581121) (lf 1581121)) (lf 68725718556701)) (node (node (lf 95118293082253) (lf 1711436585126035516) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783057) (lf 3318163) (lf 106114751783057) (lf 106114751783057)) (node (lf 6912794631) (lf 12885884992) (lf 6912794631) (lf 6912794631)) (lf 1892455)) (node (node (lf 18790645768) (lf 3449251) (lf 18790645768) (lf 18790645768)) (node (lf 4228358203) (lf 3219847) (lf 4228358203) (lf 4228358203)) (node (lf 7315529805) (lf 983147) (lf 7315529805) (lf 7315529805)) (lf 15638257833)) (node (node (lf 10773096719422698307588) (lf 3162411) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 95507501207548606221221916) (lf 12886237248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 114912791199888) (lf 8523735087))) (node (node (node (lf 1409359877) (lf 25233924200) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 3490121) (lf 7449485359) (lf 7449485359)) (node (lf 9445602264933595545760) (lf 688180) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1826911)) (node (node (lf 3556941843) (lf 1720444884831944766) (lf 3556941843) (lf 3556941843)) (node (lf 3959857203) (lf 3457393) (lf 3959857203) (lf 3959857203)) (node (lf 4765294601) (lf 1925187) (lf 4765294601) (lf 4765294601)) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026805) (lf 3359103) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906513101) (lf 17047576702) (lf 15906513101) (lf 15906513101)) (lf 909419)) (node (node (lf 6912532487) (lf 3309873) (lf 6912532487) (lf 6912532487)) (node (lf 4362592303) (lf 1335420) (lf 4362592303) (lf 4362592303)) (lf 1531274456545771588) (lf 140203773255855))) (node (node (node (lf 2617319431) (lf 8523849851) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 3260747) (lf 11745419407) (lf 11745419407)) (node (lf 1614019) (lf 983092) (lf 1614019) (lf 1614019)) (lf 17114587355)) (node (node (lf 3556941829) (lf 140203706269886) (lf 3556941829) (lf 3556941829)) (node (lf 1387141674136125460) (lf 3375481) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1477237857751449608) (lf 15435874388) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 130857387475110)) (node (node (lf 10805813393) (lf 3490073) (lf 10805813393) (lf 10805813393)) (node (lf 35738221977645) (lf 92368640737296) (lf 35738221977645) (lf 35738221977645)) (lf 7449862223) (lf 1941613)) (node (node (lf 1384489) (lf 3506485) (lf 1384489) (lf 1384489)) (node (lf 8523341883) (lf 11274838056) (lf 8523341883) (lf 8523341883)) (lf 1630359) (lf 7315529777)))) (node (node (node (node (lf 1335429) (lf 1007715) (lf 1335429) (lf 1335429)) (node (lf 4094042157) (lf 3522871) (lf 4094042157) (lf 4094042157)) (node (lf 8523341871) (lf 15771959336) (lf 8523341871) (lf 8523341871)) (lf 1810525)) (node (node (lf 139273) (lf 1711436586065690716) (lf 139273) (lf 139273)) (node (lf 4362477613) (lf 3490133) (lf 4362477613) (lf 4362477613)) (node (lf 112163408068740) (lf 126456722931776) (lf 112163408068740) (lf 112163408068740)) (lf 2105553)) (node (node (lf 10000416900) (lf 3293443) (lf 10000416900) (lf 10000416900)) (node (lf 20804157478) (lf 3506553) (lf 20804157478) (lf 20804157478)) (node (lf 1794255) (lf 15435915366) (lf 1794255) (lf 1794255)) (lf 991337)) (node (node (lf 417827) (lf 3162407) (lf 417827) (lf 417827)) (node (lf 68723570810925) (lf 10469965852) (lf 68723570810925) (lf 68723570810925)) (lf 663569) (lf 7449927759))) (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 3522881) (lf 7315365933) (lf 7315365933)) (node (lf 175926223028284) (lf 12885426228) (lf 175926223028284) (lf 175926223028284)) (lf 12839492372788972978204)) (node (node (lf 9961593105863934074886) (lf 2089087) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 106114751766697) (lf 3514795) (lf 106114751766697) (lf 106114751766697)) (node (lf 15503843527) (lf 12885917760) (lf 15503843527) (lf 15503843527)) (lf 13208364209916567371846)) (node (node (lf 2293768) (lf 3514795) (lf 2293768) (lf 2293768)) (node (lf 4094124083) (lf 3391869) (lf 4094124083) (lf 4094124083)) (node (lf 6241755205) (lf 1925240) (lf 6241755205) (lf 6241755205)) (lf 15638249640)) (node (node (lf 11611218085) (lf 3244331) (lf 11611218085) (lf 11611218085)) (node (lf 106115557187741) (lf 15436374118) (lf 106115557187741) (lf 106115557187741)) (lf 6107603027) (lf 7449731119))) (node (node (node (lf 2483101701) (lf 3080313) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 3162443) (lf 4228243495) (lf 4228243495)) (node (lf 9445602263833815416992) (lf 15435874356) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8523604059)) (node (node (lf 5704425491) (lf 140754603065566) (lf 5704425491) (lf 5704425491)) (node (lf 483379) (lf 3482023) (lf 483379) (lf 483379)) (node (lf 5436399625) (lf 983107) (lf 5436399625) (lf 5436399625)) (lf 130857454854342)) (node (node (lf 1286173) (lf 3375385) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 3383707) (lf 68723839311931) (lf 68723839311931)) (node (lf 1695823) (lf 1015928) (lf 1695823) (lf 1695823)) (lf 876643)) (node (node (lf 88859811084653856798556166) (lf 3375413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532543) (lf 17046986878) (lf 532543) (lf 532543)) (lf 1531274456545771540) (lf 1076488969238724782))) (node (node (node (lf 11208351879) (lf 8389615707) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 3293515) (lf 16040452263) (lf 16040452263)) (node (lf 1630403) (lf 1015860) (lf 1630403) (lf 1630403)) (lf 2089183)) (node (node (lf 5704425477) (lf 17249067201) (lf 5704425477) (lf 5704425477)) (node (lf 1387137825643986964) (lf 3408249) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1477237857751433224) (lf 1925204) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 1908841)) (node (node (lf 12953329821) (lf 3522841) (lf 12953329821) (lf 12953329821)) (node (lf 35738221977629) (lf 9664102416) (lf 35738221977629) (lf 35738221977629)) (lf 16040714383) (lf 8389501005)) (node (node (lf 10920940892388331929608) (lf 3522869) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8523341883) (lf 13087604776) (lf 8523341883) (lf 8523341883)) (lf 14899789974) (lf 1657385143260479568)))) (node (node (node (node (lf 1597573) (lf 1007699) (lf 1597573) (lf 1597573)) (node (lf 7315267629) (lf 3178813) (lf 7315267629) (lf 7315267629)) (node (lf 140200686117051) (lf 11275272232) (lf 140200686117051) (lf 140200686117051)) (lf 68725718605909)) (node (node (lf 335881) (lf 1711436586065690684) (lf 335881) (lf 335881)) (node (lf 3288670225) (lf 3277149) (lf 3288670225) (lf 3288670225)) (node (lf 1630279) (lf 12885778496) (lf 1630279) (lf 1630279)) (lf 1153043565163184288)) (node (node (lf 10134634630) (lf 3326211) (lf 10134634630) (lf 10134634630)) (node (lf 20804255782) (lf 3539321) (lf 20804255782) (lf 20804255782)) (node (lf 1053962173398220994) (lf 15436021862) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8121032745)) (node (node (lf 1368227) (lf 3309863) (lf 1368227) (lf 1368227)) (node (lf 68723570810909) (lf 11275624488) (lf 68723570810909) (lf 68723570810909)) (lf 14027448465) (lf 7449927727))) (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 3547567) (lf 3288719399) (lf 3288719399)) (node (lf 175926223028272) (lf 548916) (lf 175926223028272) (lf 175926223028272)) (lf 14832853149)) (node (node (lf 113261375774854) (lf 1720444884832075870) (lf 113261375774854) (lf 113261375774854)) (node (lf 106114751766673) (lf 3359079) (lf 106114751766673) (lf 106114751766673)) (node (lf 15503777927) (lf 688195) (lf 15503777927) (lf 15503777927)) (lf 13208364209916567371814)) (node (node (lf 18790645768) (lf 3547567) (lf 18790645768) (lf 18790645768)) (node (lf 4094124059) (lf 3416479) (lf 4094124059) (lf 4094124059)) (node (lf 7315497029) (lf 1015915) (lf 7315497029) (lf 7315497029)) (lf 1925227)) (node (node (lf 1368103) (lf 3309867) (lf 1368103) (lf 1368103)) (node (lf 106115557073053) (lf 983075) (lf 106115557073053) (lf 106115557073053)) (lf 5704933395) (lf 140203773452495))) (node (node (node (lf 4630683653) (lf 25233924200) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 3195211) (lf 7449468967) (lf 7449468967)) (node (lf 565315) (lf 876596) (lf 565315) (lf 565315)) (lf 8523604047)) (node (node (lf 3557007381) (lf 140754602934462) (lf 3557007381) (lf 3557007381)) (node (lf 417811) (lf 3539313) (lf 417811) (lf 417811)) (node (lf 1477237857751449668) (lf 1597560) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 130857454854310)) (node (node (lf 8117414157133615890572) (lf 3408153) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860085) (lf 3441023) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376005711) (lf 17046683768) (lf 6376005711) (lf 6376005711)) (lf 1007723)) (node (node (lf 127004935774343) (lf 3391797) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523358271) (lf 11274715176) (lf 8523358271) (lf 8523358271)) (lf 1531270608053633044) (lf 1144045712696787118))) (node (node (node (lf 11208417415) (lf 8389615675) (lf 11208417415) (lf 11208417415)) (node (lf 16040583343) (lf 3342667) (lf 16040583343) (lf 16040583343)) (node (lf 1613893) (lf 17046683700) (lf 1613893) (lf 1613893)) (lf 17114587343)) (node (node (lf 5704687637) (lf 3195139) (lf 5704687637) (lf 5704687637)) (node (lf 1387141674136010772) (lf 3424633) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 745551) (lf 983124) (lf 745551) (lf 745551)) (lf 8121032807)) (node (node (lf 12953329809) (lf 3522847) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311925) (lf 9664659472) (lf 68723839311925) (lf 68723839311925)) (lf 1712209) (lf 8389500973)) (node (node (lf 483375) (lf 3359031) (lf 483375) (lf 483375)) (node (lf 516143) (lf 11274977320) (lf 516143) (lf 516143)) (lf 6376104027) (lf 1657385143260479536)))))
set_option maxRecDepth 65536 in
private def p2569935 : Prog := (q (q (q (q (q (q (q (q (w 0x8ca1acc0f50219 0xd76081835b8436 0xd7e112820702e5 0x41e08381090105) (w 0x2c41b0c03f0175 0x6c410680c486c7 0xd9616a827e8363 0x1241b3c0c304aa)) (q (w 0xb3c16643698162 0x8cc10480c2859b 0xdae05880c28467 0xaea1b6c2d505a5) (w 0x854169c2d305aa 0xdc6160827886df 0xa8213ac36504e9 0xb0415142a1859e))) (q (q (w 0xdce05880bc8547 0x50413782ab0539 0x92413843758102 0xb3c15e42718102) (w 0xdcc1bbc21504ee 0xdee167827686f3 0xcde17883370021 0xa2c1bec2c1057d)) (q (w 0xaf21bfc2130517 0x8540bb83818542 0xabe16a82ae8707 0x20216ac20f02ed) (w 0x1440c1426f84de 0xdc61b882d080a3 0x8a21c2c2c105a1 0x3e4087437186e2)))) (q (q (q (w 0xb5c160828281f3 0xa6415c82408507 0x312160c1410002 0x302128c25104fe) (w 0x26c017427f8162 0x91e12482468137 0x5da124c21b0449 0xab414943878416)) (q (w 0x976127825c8527 0xb421c4c03905c5 0x81c0ba42a38546 0x93416882a50452) (w 0x81e13c827b0496 0x904000424b86c6 0x1a40d442418486 0x83c0ba406983b6))) (q (q (w 0x93c1424243817a 0x9e601f8372849b 0x2ea127c24f04f9 0x9b40404207840e) (w 0x9ee14c814084db 0x95a13ec2b50565 0xa4213bc277059e 0xa4612c8285856a)) (q (w 0x13a14cc03f0711 0xfc02542918522 0xace08180c6854b 0x31a134c2b504d1) (w 0x2c406242b581e2 0x39c0208206859f 0x77c0728226840f 0x9d613a80ba85a3))))) (q (q (q (q (w 0x41a103c18b040d 0xe260898115015e 0x8da1c5c18b02e9 0x3bc041438d833a) (w 0x17408a40ed81da 0xa46148813a822b 0xafa1c7c1270375 0xe1611482bf870a)) (q (w 0x8421c8c21b0422 0xe4e1ad82d385a6 0xe06108838102e9 0x7e04c801f00f1) (w 0xa3203cc2470001 0xa3c12f4099851e 0x854145810e848f 0x97e0788236821f))) (q (q (w 0x26a146c2090186 0x19c00f401d803a 0x19e0ec81f4803f 0x7da04dc11b0249) (w 0x18c03a411b83b2 0x186030806a80eb 0x2035c2450001 0x9ac0404001847e)) (q (w 0x49614a81408103 0x5020fac2970281 0xa740a041f78536 0x50614f8140847f) (w 0x992122c2ad04b5 0xb24040425b8592 0x49616481248103 0x7d2000c2cb0001)))) (q (q (q (w 0xae413141f58596 0x7de15881f684c7 0x8fa035c2ab00d5 0x50c008423f8556) (w 0x47608e80108287 0x42132c2fd0021 0xce4008426b8642 0xa561988010851f)) (q (w 0x51a008c3110021 0x1c0a3400f801e 0x2e0058146800f 0x9aa0a3c2e704c9) (w 0xbd4147426585d6 0xa3e176829484d7 0xcda008c2e90021 0xd34003800b001e))) (q (q (w 0xa5e07a80c2852b 0x43214dc10306d5 0xc5214ec2130516 0x2c414b429f83c6) (w 0x2c413a836a852f 0xa2c10a427581ea 0xb02071c0e306b2 0x2ea145c16f02da)) (q (w 0xaae1bd82a105aa 0x20e05780ab0105 0xada055c1030465 0x20c16f40af84ba) (w 0x132041c2f1069a 0x2dc061423384ba 0xac600c8178855b 0xd940ba820f0185)))))) (q (q (q (q (q (w 0x12412b82550542 0x7440e981fc856f 0xa1e14380ea8573 0x87c11442c1824a) (w 0x8c2164c0d9043f 0x8aa048c0910126 0x35410f42cb810a 0x87e013813a81ab)) (q (w 0xb2a16ac027009d 0x8841184087810e 0x7e00f817c8443 0x19a165c16d02e5) (w 0x86c1174067813e 0xbae01c838a813f 0x1c607980710181 0x842060c0df044d))) (q (q (w 0x71410840f38386 0x79409481ac85db 0xbf6131827a85e3 0x44607080870221) (w 0xc4610d836f0461 0x6060bf818102e9 0x45c08c803f0705 0x8541b282ba8643)) (q (w 0x2ea19cc0c30663 0x974024436f8162 0x67e0cf82388707 0x8521cac0410175) (w 0x93414d4397858a 0xe6e02e81a68733 0x132119c0270465 0x19c11b439d804a)))) (q (q (q (w 0x82419c4067846a 0x91612283968673 0xc841874397809a 0xb1a190c335065e) (w 0x60a1c1c2170706 0x67411a41838336 0x3ec08083748337 0xbc60e082f0873f)) (q (w 0x312122c2450091 0xbbc198806500c6 0x1960a7813680c7 0x83c11482a30715) (w 0x82c1c0414f8412 0x23c04b82008417 0xbbe1c282148547 0xd82198c3390461))) (q (q (w 0x18c00040b38166 0xa2e031828a8003 0x90203cc06300f1 0x18c035424180c6) (w 0x9be031826e80d7 0x9b2138c06304e1 0x18c040426d80c6 0xce603183748103)) (q (w 0x1d2031c063073d 0x9ba133c06b04ce 0x1e40a0436180d6 0x456076811486eb) (w 0xce4188809704fd 0x35c0c4818700c6 0x55c0fe438181ca 0xaec1b681e9045e))))) (q (q (q (q (w 0x6e2117c2c304fa 0xe5203bc077025e 0x4841ba40dd81ba 0xe16037838e86eb) (w 0xaf412782a10485 0x77c19c4243858e 0xb1c12e839c871f 0xfc1c143958422)) (q (w 0x7640ce823a873b 0x66e0ec819a8477 0x8920ecc26304d9 0xce21cfc21d030e) (w 0x86c11343a183ce 0x86411982c68747 0xc141a68233838e 0x8740bf8224860b))) (q (q (w 0x2160428338874b 0x6240c381df00c5 0xccc0e78391044e 0x502031c21b069a) (w 0x894138816d03ba 0xfc1c080e502ea 0xccc0e780630632 0xb3415082c7049a)) (q (w 0x86c1a68215057a 0x7f2031c0fb0202 0xb340ee82250292 0x3ee161827d057a) (w 0x55e0ab8159026d 0x98411182b100c1 0x4040318081045e 0x86c182807b039e)))) (q (q (q (w 0x30c15e82a106a2 0x9e401f80e501ae 0xb1c127824d06c6 0x2c41a683510426) (w 0xd32031c33d0632 0xca406f810d06fe 0x66c11d823d01e2 0xd4418c806306a6)) (q (w 0x632031c34d038a 0xbba086c1f7054e 0x304193418d843a 0x41a0cdc1d103ae) (w 0x18c076410780c6 0x1e031800681db 0x2a0e7c0630711 0x18c007400b80c6))) (q (q (w 0x18e0318114801f 0xa1a08ac0070021 0x2c08a41d78102 0x51a0fbc00f022b) (w 0x8aa0a3c007001e 0x82405c422781be 0x2c0a340b98452 0x79e0f38200828f)) (q (w 0x1d211dc0a3021d 0x48c1ba4075812a 0xd401e807884e3 0xa9e0f58230850f) (w 0x4da044c08900c1 0xe6416342b18292 0x59c0b48294860b 0xc6601282de852b))))))) (q (q (q (q (q (q (w 0x3a194c1dd071d 0x8c2199c18f0322 0x6c1334097812e 0x63c199811484cf) (w 0x9416e41158322 0x16e02d833d809a 0xaaa1a6c0210095 0x61c19c42ab8032)) (q (w 0x72c0da43518312 0x9541b2829686a7 0x43214bc03f0092 0x45c138410d82c6) (w 0x58e0e38300822f 0xd8a03dc07b0191 0xc52044c2790112 0x2c406e41c7837e))) (q (q (w 0x9c60f283a081bb 0xa2a13cc1a102f9 0x62c0a741198232 0xa2e0e88328829f) (w 0x952138c1d304e1 0xe4170425184a2 0xc1618282148653 0x9de024827706dd)) (q (w 0x4260f98109033d 0x1e20cfc06f0569 0x84a03cc03b0066 0x3d414e41f3857e) (w 0x7bc09681b4853b 0x1340098048856b 0x44406a826c8027 0x2d400d83608093)))) (q (q (q (w 0x30c0638013009a 0x934156825d0476 0x2ea06ac215058e 0xb4c118411181be) (w 0x534158423b8436 0xac6023817c829b 0xb4e09081dd06bd 0x40c17a823d0719)) (q (w 0xcda17ac0c301e2 0x240068005038a 0xb1c12682f486bf 0xb5217ac0b1042e) (w 0xbd419b42d5807e 0x34002835f0022 0x37c17942f58012 0xcdc17a8265053a))) (q (q (w 0x34002835f0022 0x61c11440058012 0x3605280d48013 0x1aa052c18905a5) (w 0x46a035c035007a 0xa3c0dc81b5013a 0x50c08e81bd037e 0x27619b822d000a)) (q (w 0xb1c126836b0021 0x27419b81030426 0x440ce826a8023 0x46002811d0562) (w 0x2761bd82cd0171 0x8403982510099 0x3a40ef822a8173 0x4360b0810c8237))))) (q (q (q (q (w 0xbe0ae80a1005d 0x8e01180210481 0x6b2050c1030475 0x72c03b411d84e2) (w 0xf408c817280ef 0xde01b833c8233 0x50e10a82bf0491 0x1061038041029d)) (q (w 0x1d606180750189 0x30a08cc11902f1 0x254087414f8196 0x8340a7826d01d6) (w 0x7ec0fc81b3035a 0xb1c12681c5062e 0xe7c0ef82bb055e 0x25617682bd059a))) (q (q (w 0x124087c0a303cd 0x33c01680588093 0x124075807f0196 0x8a404a813b004a) (w 0x4fc1cf821d03be 0x91c04c81c5062e 0xa4c15e82cd058e 0xbb4161827d058a)) (q (w 0x1ac14482410072 0xd4187800104a6 0x1240544001807a 0x6cc01280870546) (w 0x79409d821f0402 0xc5c000814102c2 0xabc1638099038a 0x9f416282930576)))) (q (q (q (w 0xb3415082d30586 0x90414382ed057a 0x1ac139803d006a 0x52c0324001861e) (w 0xaf4166814d0492 0x9610882c50526 0x422016c1bf02c5 0x39c0204035847a)) (q (w 0x8fc153826e8073 0x89c034809c807b 0x37c166811f02e2 0x12607080d48083) (w 0x6da02cc23d0735 0x42032c239033e 0x3407c4007800e 0x3340a7400d81ee))) (q (q (w 0x2340ee82c08023 0x1a611482250022 0xaec12682af0361 0x36c0ec407f858e) (w 0x5b40b78116810f 0x73a046c17902ea 0x54c0d440958192 0x23c04981b2813b)) (q (w 0xb240b6811c8127 0x62c1c5820b0236 0xabc18782e30532 0xa8416680a50576) (w 0x2a618d80f3057a 0xd62064c1c50635 0x29401e40498092 0x65415082cd06da)))))) (q (q (q (q (q (w 0xaec06c80e9032e 0xbb41c88393057a 0xc6c1878317038a 0x336081818b0436) (w 0xdc02f80e30619 0x71402d838305c6 0xc6c10a82c704ba 0x26407a8048806f)) (q (w 0xc6a024c215058e 0x124186405b8466 0x1b411b810700bf 0xc3c18b82e90352) (w 0x33e18f819d0636 0xc093804704f1 0x54404d813703ee 0x7f40ed80cf023e))) (q (q (w 0x72c03282b503c2 0x9f4162829300ee 0x67402d82f70586 0x84c163824d063e) (w 0x6940af831b038a 0xc0e383948007 0x59c03340478636 0xc0d2804705ba)) (q (w 0x19a001c31f033a 0x4cc0bc4047828a 0x97414c80a90096 0x84c15e82a1058e) (w 0x4cc00040678636 0xc5c010808d0232 0x43c07540218636 0x4c4035828904de)))) (q (q (q (w 0x1ae18783170256 0x84c03f80730001 0x1ac08c40018636 0x8402580010256) (w 0x1540c881f702aa 0x89400881df00ce 0x2940d3818505de 0xc18b8313006e)) (q (w 0xb34150825d062a 0xa34161827d057a 0x71c10982c7049a 0xc7c0ce80470636) (w 0xc6c14c83828003 0x8e40e5801e8023 0x7bc09680650376 0x71408a8010803f))) (q (q (w 0xc4c01b81a7003e 0x67410a82c7049a 0x4001831b063e 0x411e805e8003) (w 0xc6c18f830f062e 0xd4c17b4001863a 0x282001c1e100b6 0xc18e80010192)) (q (w 0x71c05040038636 0xc7418d8003053e 0x5c402540038002 0x8c09c804900d2) (w 0x3340ca827b055a 0xc5c1c98313004a 0x86c0018127061e 0xb1c12e824d03d2))))) (q (q (q (q (w 0xb1414982bd059a 0x40c18d80010426 0x28418d81c50002 0xc74064831b0002) (w 0xe1bb83628003 0xd6c118815b0079 0x7e07f82668023 0xdba010c1a1008d)) (q (w 0xa0c1ae402581ae 0x7cc1d140378536 0x11e01f8242807b 0x30202dc0d30165) (w 0x9d202fc0bb0412 0x2c003406581be 0x644199818f000f 0x1e00780068017))) (q (q (w 0xada007c1e90515 0xa84046406781e2 0x80c0a4827080d3 0xb411d406b83fe) (w 0xe5404a82da805b 0x2c01a80ed038a 0xc2c11e82e7034e 0xc2c0ce830700ba)) (q (w 0x7c40768094806b 0x59c0a38021046a 0x7141ca82db02d2 0x68c02e823d05ce) (w 0xd601a830b060e 0x7141948383060d 0xd617f8035060e 0xaf402182ab017d)))) (q (q (q (w 0x4ea039c2c7049e 0x21203bc07d070a 0x7fc1d280cb0122 0xaf4166803d045e) (w 0x27c11d82c304fa 0x84c07d82bb06da 0xb3402f403d8436 0x68411a405f86f6)) (q (w 0x7d4154819880fb 0x21617e806080ff 0x23617d83030091 0xb5c1be80f3060d) (w 0x23604682f88123 0x25619c83510319 0x8b401a808d0611 0x77c04a408d860e))) (q (q (w 0x2ac18540958746 0xdb4163824d011a 0x26e18382ed0576 0xc2a050c12702f9) (w 0x1bc159808d811a 0xc1c17682c7049a 0x2ae0b081fc8153 0xc42054c0a9036d)) (q (w 0x2a40f083070206 0x6ea054c08d0612 0x31c0f0806f02f6 0xb1c12681030662) (w 0x6f410c82bb06da 0x1be183808d0152 0xc1c17d83030019 0x864163809905f2)))))))) (q (q (q (q (q (q (w 0x23418380a9037a 0x12c0b88138801b 0x50c13d80230142 0xc0c0eb81df073e) (w 0xa4c163825d05f6 0xa84052810b058a 0x86c15382bd059a 0xbfc10c82bb06da)) (q (w 0x15405a80b7060e 0x254006806f0326 0x26c188815b016a 0xaec1b6821b054e) (w 0xb3404682a1014a 0x2a40de8219057a 0xc0c17d82ff060e 0x3417582e0801b))) (q (q (w 0x86415e82a1041e 0xbfc18380a9037a 0xb1c12680c30162 0xc1c05481bd0432) (w 0x3604681030612 0x8e17d828b0611 0xc0c011803d0611 0x6540f181c105f6)) (q (w 0x3418083070136 0x882011c09b032e 0x3f418081e30122 0xc1c0168308807b) (w 0x8c082830103c6 0x2011c00d007a 0xd417c82ef01be 0x2016c0230612)))) (q (q (q (w 0x81401681710222 0xa4c0d68157041a 0xaec162824f055e 0xc0407981c3058e) (w 0xc2401a82f9001a 0x5640ad82ff0046 0x104000402d8136 0x5fc16581cd0302)) (q (w 0xb3415080a500fe 0x26c17d8303005a 0x8c184803505f2 0xc0418380f3057a) (w 0x13a006c2ff001a 0x48417e4023815e 0x5e400c806102da 0xa8401f804702ea))) (q (q (w 0x25c13f402d857a 0xd6080836506da 0x1d2004c21d0011 0x96c16782a50036) (w 0x974127808904c2 0x2c410a82c7049a 0x7040e283468037 0x3e0f5800e807b)) (q (w 0x32020c0df00bd 0x72c0064047815a 0xa6014800c80ab 0x42006c06d0019) (w 0x5405e401183a2 0x2aa01dc03b0096 0x65c145404b83ca 0x6400b837280bf))))) (q (q (q (q (w 0x5b4086813c802f 0xde40bc8177002a 0x93c1908043002e 0xa4c15e82a1058e) (w 0x22200ac217058a 0x5402d8003010e 0xb1c12780dd069e 0x93405880710432)) (q (w 0xd240e28219058e 0x28c0f682008007 0x984092808102c2 0x10405f808b00c2) (w 0xc84052803f00b6 0xb3406f80090542 0xc0cd80df00e6 0x9f416682c7049e))) (q (q (w 0x71410c82bd0586 0xb4417880848007 0x2ec05f8209041a 0xb1c12780730012) (w 0x29419082bb055e 0x2615e82cd0542 0xbc402582230415 0x4c41c381ae802b)) (q (w 0x1ac0fe808f0126 0x61c111835104e2 0x240728015005a 0xfc19680a5004a) (w 0xc840018327064a 0xa8416682af04fa 0xaf415d82c3049e 0xe0e28219058e)))) (q (q (q (w 0xae41a281350359 0x12402681d303aa 0xc00040098642 0x9f400483408007) (w 0xaec161825d055e 0xc8c0e28219058e 0xe7400040038006 0x97c1b54009838a)) (q (w 0x67411e82c7049a 0xc19d81c30422 0xba001c0010012 0x740db81b9025e) (w 0x974058803a8013 0x6c10a82c7049e 0x11200ac0030356 0x1c02b802900a2))) (q (q (w 0x2c0b4802b0062 0x2e00a8000800f 0x4c1cb8033003d 0x2c41c1836b018a) (w 0x854163825d049a 0x2c19780030356 0xe1198001038a 0xcfc01f806506a9)) (q (w 0x4e0c5833e8017 0xdbc01280e50671 0x35c07f8338802b 0x50403c827706d2) (w 0x1e40728276802f 0xb9200bc141002e 0x222009c3550026 0xa9c00a401984c6)))))) (q (q (q (q (w 0xa04126837b05b2 0xdc14d8103032e 0xfc19a834b0436 0xd5c19f8189030e) (w 0x4a400b401586aa 0xc6405880b90522 0xd1c010803d052a 0x57c1aa83350696)) (q (w 0x54404e4017847a 0x34004800702d6 0x8dc083804701de 0x67400b8055056a) (w 0xcfc01f823d00ba 0xcfc0c38189000a 0x540ce801300b2 0x2c1958355030a))) (q (q (w 0x5940118200800f 0x1da004c027014e 0x13c12c8269050a 0x29c0b2800903c2) (w 0x18a004c1c9004e 0x14c0f8807b0106 0xb7c14a818300fa 0x140ce8059047a)) (q (w 0x61c0c480170012 0x4c02c833f007e 0x6140038015033a 0x16005832b06aa) (w 0x9b2003c37106dd 0x62004c0d701ca 0xd40bc80090246 0x95c12a837b0542)))) (q (q (q (w 0x1e10d803f000e 0xa6c0cb80690501 0xd2c003834d006e 0x1419f8355007e) (w 0x19c11b400786ae 0xfc003819d047a 0x1e1958005067e 0x4404f810500bd)) (q (w 0x294112816d001e 0xa84166836d02ea 0x39406b825704aa 0xcd410d803f0496) (w 0xd5419f82d5000a 0xb5407883668013 0x8f403d80b10226 0x34402e800906ae))) (q (w 0x1401c824b05ca 0x1c19f803f06aa 0x1619f82970656 0xfc1a14007860a) (w 0x2412280048013 0x40028003000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569935 : (runProg 5 (evenMask 217) (s2569935,get4 s2569935 0) p2569935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R (R u108 (R (R (R Z2273 u76 76) u100 100) u106 106) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2275 u76 76) u100 100) u106 106) 108) u124 124)
  have u48 := (R u112 Z2435 112)
  have u43 := (R u107 Z2170 107)
  have good : Claims4 f s2569935 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u56 Z2884 56) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3574,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u27 Z1571 27),Z4027,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2287 37)⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z3118 57),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u85 Z1171 85),Z3708,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u36 Z1723 36),Z4066,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u107 Z2420 107)⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3861,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z4122 u106 106) u126 126),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3488,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1515,Z3943,Z1515,Z1515⟩,(R u56 (R u36 Z2017 36) 56),Z2806⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2925 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1081 21),Z3603,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1588,(R Z4032 u126 126),Z1588,Z1588⟩,Z2346⟩,⟨⟨Z179,(R (R Z3181 u58 58) u64 64),Z179,Z179⟩,⟨Z1203,Z3752,Z1203,Z1203⟩,⟨(R u36 Z1771 36),Z4074,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z3328,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124),Z3866,(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124)⟩,⟨(R u37 Z1907 37),(R Z4152 u126 126),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z883,Z3512,Z883,Z883⟩,⟨Z1520,(R Z3984 u90 90),Z1520,Z1520⟩,(R u112 Z2052 112),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1131 21),Z3656,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z4037 u90 90),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u112 Z2370 112)⟩,⟨⟨Z400,(R (R Z3233 u59 59) u64 64),Z400,Z400⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3823,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u36 Z1819 36),Z4090,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2618 u59 59)⟩,⟨⟨Z651,Z3341,Z651,Z651⟩,⟨Z1500,Z3876,Z1500,Z1500⟩,⟨(R u101 Z1932 101),(R Z4159 u126 126),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u27 Z954 27),Z3525,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1553,(R Z4012 u124 124),Z1553,Z1553⟩,Z2135,Z2850⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1166 85),Z3665,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4045 u90 90),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2403 u43 43) u48 48)⟩,⟨⟨(R u12 Z472 12),(R Z3261 u125 125),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3854,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u36 Z1842 36) u44 44),Z4102,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R u15 (R Z745 u11 11) 15) u16 16),Z3436,(R (R u15 (R Z745 u11 11) 15) u16 16),(R (R u15 (R Z745 u11 11) 15) u16 16)⟩,⟨Z1510,Z3886,Z1510,Z1510⟩,(R u37 Z1969 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z983 u91 91),Z3566,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u15 Z1563 15),Z4019,(R u15 Z1563 15),(R u15 Z1563 15)⟩,(R (R Z2143 u44 44) u58 58),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u56 Z2885 56) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3575,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z4028,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z3178,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u56 Z1191 56),Z3710,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u36 Z1727 36),(R Z4068 u106 106),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨Z479,Z3322,Z479,Z479⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z3862,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R u101 Z1894 101),(R Z4123 u106 106),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u36 Z2655 36)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3491,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1516,(R Z3944 u90 90),Z1516,Z1516⟩,(R u56 (R u36 Z2023 36) 56),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1083 21),Z3616,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1606,Z4033,Z1606,Z1606⟩,Z2348⟩,⟨⟨Z287,(R (R Z3184 u58 58) u64 64),Z287,Z287⟩,⟨Z1216,Z3756,Z1216,Z1216⟩,⟨(R u36 Z1775 36),(R Z4076 u124 124),(R u36 Z1775 36),(R u36 Z1775 36)⟩,Z2594⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z3333,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R u21 Z1449 21),Z3868,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1908 37),(R Z4156 u124 124),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u114 Z2677 114)⟩,⟨⟨(R Z906 u50 50),Z3517,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1521,Z3988,Z1521,Z1521⟩,(R (R Z2060 u100 100) u120 120),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1133 21),Z3658,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1655,(R (R Z4039 u90 90) u106 106),Z1655,Z1655⟩,Z2382⟩,⟨⟨(R u12 Z462 12),(R (R Z3234 u59 59) u64 64),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u57 Z1242 57),Z3829,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1822 36),Z4092,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2619 u59 59)⟩,⟨⟨Z654,Z3384,Z654,Z654⟩,⟨Z1501,Z3880,Z1501,Z1501⟩,⟨(R u101 Z1934 101),Z4161,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u27 Z956 27),Z3550,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1558 27),(R Z4014 u126 126),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2138 u44 44) u58 58),Z2852⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u57 Z3106 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1167 85),Z3666,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4047 u90 90) u124 124),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u112 Z2411 112)⟩,⟨⟨(R u12 Z473 12),(R (R Z3263 u123 123) u125 125),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3858,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z4117 u106 106),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u112 Z818 112),Z3437,(R u112 Z818 112),(R u112 Z818 112)⟩,⟨Z1511,Z3900,Z1511,Z1511⟩,(R u37 Z1972 37),Z2753⟩,⟨⟨Z989,Z3569,Z989,Z989⟩,⟨(R u27 Z1566 27),Z4020,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 (R u107 Z2205 107) 108),(R u56 Z2875 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2923 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1078 21),Z3579,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u15 Z1573 15),Z4029,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2329⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z3179 u58 58) u64 64),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u56 Z1197 56),Z3713,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1760 u100 100) u106 106),Z4072,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u112 (R u108 Z2478 108) 112)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3325,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z3863,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨(R u101 Z1895 101),Z4148,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3498,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1518,(R Z3958 u124 124),Z1518,Z1518⟩,(R u56 (R u36 Z2030 36) 56),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1085 21),Z3619,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4035 u90 90),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R Z2353 u48 48)⟩,⟨⟨(R Z323 u5 5),Z3211,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1219,Z3763,Z1219,Z1219⟩,⟨(R u107 Z1808 107),(R Z4077 u126 126),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2615 u59 59)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z3337,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1452 21),Z3874,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1910 37),(R Z4157 u124 124),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨⟨(R u114 Z922 114),Z3521,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1529,Z4004,Z1529,Z1529⟩,(R u57 Z2070 57),(R u56 Z2816 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1140 21),Z3661,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1658,(R Z4043 u90 90),Z1658,Z1658⟩,(R u15 Z2398 15)⟩,⟨⟨(R u12 Z463 12),(R (R Z3258 u123 123) u125 125),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3830,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z1825 36),(R Z4097 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z671,Z3432,Z671,Z671⟩,⟨Z1504,Z3881,Z1504,Z1504⟩,⟨Z1958,(R (R Z4165 u124 124) u126 126),Z1958,Z1958⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z959,Z3563,Z959,Z959⟩,⟨(R u27 (R u15 Z1559 15) 27),Z4016,(R u27 (R u15 Z1559 15) 27),(R u27 (R u15 Z1559 15) 27)⟩,(R (R Z2140 u44 44) u58 58),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 Z3111 57),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1168 85),Z3668,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4048 u90 90) u126 126),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u12 Z474 12),(R u112 Z3300 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3859,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z4119 u106 106),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z2647⟩,⟨⟨(R u112 Z819 112),Z3439,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1512,(R Z3901 u90 90),Z1512,Z1512⟩,(R u101 Z2000 101),(R u56 Z2767 56)⟩,⟨⟨(R Z1014 u28 28),Z3570,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u15 Z1569 15),Z4021,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R u56 Z2880 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2924 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1080 21),Z3598,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1583,(R Z4031 u124 124),Z1583,Z1583⟩,Z2335⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z3180 u58 58) u64 64),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u56 Z1201 56),Z3746,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1765,Z4073,Z1765,Z1765⟩,(R u112 Z2485 112)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z3327,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z3864,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4151 u124 124),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u56 Z2665 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3505,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1519,Z3982,Z1519,Z1519⟩,(R u112 Z2046 112),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1130 21),Z3620,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z4036 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u112 Z2359 112)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z3232 u59 59) u64 64),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z1222,Z3784,Z1222,Z1222⟩,⟨(R u107 Z1811 107),(R Z4081 u106 106),(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R Z2616 u59 59)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3339,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1455 21),Z3875,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z1911 37),(R Z4158 u126 126),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2700⟩,⟨⟨Z936,Z3524,Z936,Z936⟩,⟨Z1540,(R Z4011 u124 124),Z1540,Z1540⟩,(R u57 Z2074 57),Z2849⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1142 21),Z3663,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4044 u90 90),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u15 Z2402 15)⟩,⟨⟨(R u12 Z471 12),(R (R Z3260 u123 123) u125 125),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3832,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z4098 u124 124),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z723,Z3433,Z723,Z723⟩,⟨Z1507,Z3883,Z1507,Z1507⟩,⟨(R u37 Z1960 37),(R Z4166 u124 124),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z972,Z3564,Z972,Z972⟩,⟨(R u27 Z1560 27),(R Z4017 u90 90),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2141 u44 44) u58 58),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u57 Z3112 57),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1170 85),Z3670,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1712,(R Z4049 u90 90),Z1712,Z1712⟩,(R u112 Z2416 112)⟩,⟨⟨(R u12 Z475 12),Z3319,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3860,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u37 Z1879 37),(R (R Z4121 u106 106) u124 124),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2652 56)⟩,⟨⟨(R u112 Z823 112),Z3467,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1513,(R Z3915 u124 124),Z1513,Z1513⟩,Z2011,(R u56 Z2768 56)⟩,⟨⟨(R u21 Z1050 21),Z3572,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R Z4023 u106 106),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,(R u37 Z2278 37),(R (R u56 Z2881 56) u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569935 ok2569935)
