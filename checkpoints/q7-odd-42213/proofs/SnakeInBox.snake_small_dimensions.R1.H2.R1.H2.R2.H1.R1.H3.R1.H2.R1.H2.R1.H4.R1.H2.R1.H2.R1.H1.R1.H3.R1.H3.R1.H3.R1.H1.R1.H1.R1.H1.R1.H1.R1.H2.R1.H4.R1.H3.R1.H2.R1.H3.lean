import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 7449731143) (lf 16711983273)) (node (node (lf 9887797121270329483268) (lf 1335363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228177943) (lf 51132995510293) (lf 1974385)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 53332555767885) (lf 68726725247036)) (node (node (lf 2214846493) (lf 17047576702) (lf 2214846493) (lf 2214846493)) (lf 113812943986823) (lf 1144037465621446862) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 44535523123217) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 16912769148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107355) (lf 51682885648454) (lf 811091)) (node (node (lf 14362534034) (lf 139651399532616) (lf 14362534034) (lf 14362534034)) (lf 1597507) (lf 139103322218715) (lf 140203773386943)) (node (lf 6509830161) (lf 43985364631560) (lf 9445746397716005191888) (lf 3309873))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 3288702993) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 14161191059) (lf 17047027838) (lf 14161191059) (lf 14161191059)) (lf 4094009373) (lf 119311441764553) (lf 17114783975)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 8265136760400524181660) (lf 141303956250849)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 59380406698052) (lf 3244363))) (node (node (node (lf 13355901063) (lf 1597470) (lf 13355901063) (lf 13355901063)) (lf 417811) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 5704425477) (lf 13423370312) (lf 5704425477) (lf 5704425477)) (lf 1135011022429913260) (lf 8255168603) (lf 17114833147)) (node (node (lf 121506572230797) (lf 136354743648356) (lf 121506572230797) (lf 121506572230797)) (lf 8412670172895966150788) (lf 52232641437727) (lf 3211529)) (node (lf 1450153) (lf 7315628109) (lf 16040911047) (lf 3211615)))) (node (node (node (node (lf 548871) (lf 3309947) (lf 548871) (lf 548871)) (lf 4094009381) (lf 16040730831) (lf 16174882985)) (node (node (lf 112710479093893) (lf 14227767331) (lf 112710479093893) (lf 112710479093893)) (lf 4161060886) (lf 50583239688212) (lf 62129722499121)) (node (node (lf 2080563207) (lf 17046683715) (lf 2080563207) (lf 2080563207)) (lf 69823216607263) (lf 53332555702301) (lf 1153060609606779068)) (node (node (lf 2214846481) (lf 138555109113976) (lf 2214846481) (lf 2214846481)) (lf 118211393151111) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 62127843418185) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 1597608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845856923) (lf 423386199232135190) (lf 2056439)) (node (node (lf 2214780937) (lf 126458065109076) (lf 2214780937) (lf 2214780937)) (lf 811075) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 10805805200) (lf 13490512069) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 132505178579145) (lf 139104127393965)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 68723570810925) (lf 136903762043081) (lf 17249018103)) (node (node (lf 981886983818403986) (lf 125359358771296) (lf 981886983818403986) (lf 981886983818403986)) (lf 97926681079912863791333380) (lf 69825498701915) (lf 1157564758855909600)) (node (lf 99517145063557) (lf 1925325) (lf 59380406452260) (lf 3178833))) (node (node (node (lf 1140924423) (lf 15033171998) (lf 1140924423) (lf 1140924423)) (lf 1482805) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 1564735) (lf 16846151899) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 15772467302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 43435608825863) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 876591) (lf 15906513101) (lf 15504023753) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 13893165199) (lf 1117019166727536808)) (node (node (lf 96216999387271) (lf 15301640227) (lf 96216999387271) (lf 96216999387271)) (lf 2031784) (lf 990910679573217476) (lf 62129655382064)) (node (node (lf 5838659591) (lf 123158724870216) (lf 5838659591) (lf 5838659591)) (lf 4228259873) (lf 68725718556701) (lf 69826438225983)) (node (lf 53328528793617) (lf 8486466154191170060422) (lf 53332488618016) (lf 3195179))) (node (node (node (lf 4630814725) (lf 10469228572) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 53331750363153) (lf 68727060930637)) (node (node (lf 3422724115) (lf 15033761888) (lf 3422724115) (lf 3422724115)) (lf 4094124061) (lf 135804653068439) (lf 2056403)) (node (node (lf 1476558856) (lf 136353669906516) (lf 1476558856) (lf 1476558856)) (lf 1859779) (lf 139103322218701) (lf 141304359002353)) (node (lf 811043) (lf 647245) (lf 106993846205060452603936802) (lf 3342661))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 132505178579089) (lf 1957999)) (node (node (lf 3556941843) (lf 126455917625396) (lf 3556941843) (lf 3556941843)) (lf 103916399665309) (lf 136904298930377) (lf 17249018073)) (node (node (lf 51131384569877) (lf 131956428636256) (lf 51131384569877) (lf 51131384569877)) (lf 125908377215173) (lf 53332690001951) (lf 3195139)) (node (lf 6912598055) (lf 1794243) (lf 1062975421309026468) (lf 3277139))) (node (node (node (lf 4899086345) (lf 1925150) (lf 4899086345) (lf 4899086345)) (lf 32988906012692) (lf 14430150867) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 516143) (lf 9224371956933029675162) (lf 68727732019293)) (node (node (lf 52229017165847) (lf 139653412798566) (lf 52229017165847) (lf 52229017165847)) (lf 56630687948871) (lf 123710025162959) (lf 3326223)) (node (lf 1417379) (lf 15906611405) (lf 16175128745) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 8781650092566125265038) (lf 893035)) (node (node (lf 26939175854089) (lf 1335403) (lf 26939175854089) (lf 26939175854089)) (lf 8254890043) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 2080563207) (lf 15772221512) (lf 2080563207) (lf 2080563207)) (lf 4161241120) (lf 105181121531399715726917660) (lf 69826371108926)) (node (lf 6509830173) (lf 44535120453641) (lf 123709890961617) (lf 3326251))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 3025491222364862709779) (lf 1925288) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 68723570860061) (lf 9076770979996205891734) (lf 1126035161941164210)) (node (node (lf 10404368998033204142098) (lf 125358687682646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 42336097181701) (lf 121510330736797) (lf 141304358904033)) (node (lf 1859747) (lf 745551) (lf 59930162520133) (lf 3293511))) (node (node (node (lf 10134610055) (lf 1335326) (lf 10134610055) (lf 10134610055)) (lf 434227) (lf 132506252353681) (lf 69826572574799)) (node (node (lf 1946329093) (lf 136351522422836) (lf 1946329093) (lf 1946329093)) (lf 139100905971885) (lf 1794139) (lf 8389615675)) (node (node (lf 103914654638235) (lf 126459138850916) (lf 103914654638235) (lf 103914654638235)) (lf 125908377182341) (lf 69825364451415) (lf 3293443)) (node (lf 783718705347707014) (lf 6241787981) (lf 60480052543558) (lf 3277149))) (node (node (node (lf 110512261111943) (lf 17046683678) (lf 110512261111943) (lf 110512261111943)) (lf 12685058197) (lf 14430134419) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 8523341871) (lf 53332555816989) (lf 68727664902236)) (node (node (lf 3468132018089646800910) (lf 16644923512) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 98531217785703672605851654) (lf 140202699579599) (lf 3293467)) (node (lf 1532079) (lf 5436465223) (lf 16712081637) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 3288703013) (lf 7449862223) (lf 15369576617)) (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 4161159206) (lf 50583239802948) (lf 62129856946257)) (node (node (lf 2080563219) (lf 16644595832) (lf 2080563219) (lf 2080563219)) (lf 4228243487) (lf 68725987057749) (lf 141304224653501)) (node (node (lf 18144022470673) (lf 136355548954736) (lf 18144022470673) (lf 18144022470673)) (lf 127008023060679) (lf 1144036915530088654) (lf 3309861))) (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 3288719375) (lf 62128917192783) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 17046986878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819325083) (lf 51682885648406) (lf 811059)) (node (node (lf 14362534022) (lf 117661971955796) (lf 14362534022) (lf 14362534022)) (lf 565315) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 794657) (lf 43985364615176) (lf 8302034753247350751392) (lf 3326257))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 7583703085) (lf 123709085573265) (lf 139104396091565)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 8389107757) (lf 136903762043093) (lf 17114783959)) (node (node (lf 102265051635858) (lf 136353804124246) (lf 102265051635858) (lf 102265051635858)) (lf 46734412128261) (lf 9298167940976811278492) (lf 1157564759124410608)) (node (lf 10773132750418740527108) (lf 1695949) (lf 59380406698020) (lf 3260747))) (node (node (node (lf 13356032135) (lf 13422362654) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 1728595) (lf 69826438094895)) (node (node (lf 5704687637) (lf 14227767363) (lf 5704687637) (lf 5704687637)) (lf 1135011022429913244) (lf 14967087323) (lf 16980599003)) (node (node (lf 103914654638229) (lf 138553766936676) (lf 103914654638229) (lf 103914654638229)) (lf 1630279) (lf 69825364418591) (lf 3227913)) (node (lf 1384585) (lf 7315496973) (lf 9076870067985174806694) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3342715) (lf 548883) (lf 548883)) (lf 7315234853) (lf 14027448463) (lf 16711753897)) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (lf 16711590057) (lf 121510330785989) (lf 62129789829200)) (node (node (lf 253975) (lf 17047249022) (lf 253975) (lf 253975)) (lf 12819316910) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 270367) (lf 139654620758136) (lf 270367) (lf 270367)) (lf 127007486173319) (lf 53332622934096) (lf 3309863))) (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 1204243) (lf 13423149128) (lf 1204243) (lf 1204243)) (lf 9224227824150620029082) (lf 122610110881991) (lf 2023635)) (node (node (lf 2214764553) (lf 14227955796) (lf 2214764553) (lf 2214764553)) (lf 1614019) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 303139) (lf 110514274869385) (lf 9445746396616225063072) (lf 3178821))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 114912724066449) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810909) (lf 123709622493385) (lf 2040055)) (node (node (lf 119859250946194) (lf 126458870415456) (lf 119859250946194) (lf 119859250946194)) (lf 97926681115943859833552900) (lf 53332690034719) (lf 1157563659344281824)) (node (lf 125906229469349) (lf 1695939) (lf 15906676933) (lf 3211601))) (node (node (node (lf 4899020807) (lf 15301640222) (lf 4899020807) (lf 4899020807)) (lf 29140480991253) (lf 6107619411) (lf 140203907735783)) (node (node (lf 83418980840616371454885892) (lf 15033172035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 516155) (lf 14967070875) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630687899719) (lf 105785658223678075989245982) (lf 3244301)) (node (lf 876603) (lf 14832738501) (lf 15504023721) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 11275468816) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 16040845519) (lf 1117024664419893416)) (node (node (lf 113809185431687) (lf 15302156388) (lf 113809185431687) (lf 113809185431687)) (lf 1531963) (lf 990910679573217428) (lf 17248952559)) (node (node (lf 712727) (lf 125357748158536) (lf 712727) (lf 712727)) (lf 4094042145) (lf 68725718491165) (lf 69827176546398)) (node (lf 6509830175) (lf 1646665) (lf 141302345490649) (lf 3244331))) (node (node (node (lf 9463472261) (lf 10469269532) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 62127843385361) (lf 68727060930605)) (node (node (lf 5570207763) (lf 15302197348) (lf 5570207763) (lf 5570207763)) (lf 8389107771) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 2147663880) (lf 138552693194836) (lf 2147663880) (lf 2147663880)) (lf 1613893) (lf 123709890863261) (lf 141304359002337)) (node (lf 1351843) (lf 630851) (lf 15504023779) (lf 3211591))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 5704425491) (lf 12080472116) (lf 5704425491) (lf 5704425491)) (lf 139100906021045) (lf 1117012018962530504) (lf 2056315)) (node (node (lf 3394471143134332092428) (lf 136354475212896) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 117111478853765) (lf 69825498701903) (lf 3227907)) (node (lf 6912532487) (lf 1053962173398220994) (lf 1892455) (lf 3342675))) (node (node (node (lf 9740205138888510980100) (lf 16107044894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 29140413874196) (lf 14698586323) (lf 140203773452495)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 516127) (lf 1810525) (lf 68727732019261)) (node (node (lf 52231030448159) (lf 16107044971) (lf 52231030448159) (lf 52231030448159)) (lf 56630151012359) (lf 140202833862871) (lf 3227925)) (node (lf 1532077) (lf 15906480269) (lf 16711999689) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 109960827043856) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 1712209) (lf 909419)) (node (node (lf 44532435656713) (lf 1925283) (lf 44532435656713) (lf 44532435656713)) (lf 4228341787) (lf 1761367) (lf 1007715)) (node (node (lf 5838725143) (lf 131954818023496) (lf 5838725143) (lf 5838725143)) (lf 34088887386144) (lf 105181121517887267174711324) (lf 141304358985967)) (node (lf 2214830097) (lf 44535120437257) (lf 141302345474257) (lf 3178801))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 101553901350691461298487312) (lf 110016824881924623630434348)) (node (node (lf 10134659219) (lf 16107503728) (lf 10134659219) (lf 10134659219)) (lf 4094074925) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 10404369013426501156891) (lf 126458199326806) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 55531042054213) (lf 139103053717661) (lf 141304224751857)) (node (lf 1351717) (lf 876623) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 11208351879) (lf 1376286) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 8855446076609906966728) (lf 69826572574767)) (node (node (lf 3557007381) (lf 138550545711156) (lf 3557007381) (lf 3557007381)) (lf 139100905971869) (lf 6376104027) (lf 8523833435)) (node (node (lf 121506840682651) (lf 15301697636) (lf 121506840682651) (lf 121506840682651)) (lf 7822338331541218279556) (lf 52232909938719) (lf 3326211)) (node (lf 1035923583082487970) (lf 7315529805) (lf 60480052543526) (lf 3293533))) (node (node (node (lf 92918464454789) (lf 1376419) (lf 92918464454789) (lf 92918464454789)) (lf 103915996881045) (lf 14698569875) (lf 9372026984762366017710)) (node (node (lf 810733704834072708) (lf 1597547) (lf 810733704834072708) (lf 810733704834072708)) (lf 8523341855) (lf 68725718605909) (lf 68727664902204)) (node (node (lf 3468267126628559306774) (lf 16912449643) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 98531217821735768159698950) (lf 1008928926708973774) (lf 3326235)) (node (lf 1925295) (lf 6376005711) (lf 16175112393) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (lf 4094042157) (lf 14027448519) (lf 16712081609)) (node (node (lf 95118293082253) (lf 13422362659) (lf 95118293082253) (lf 95118293082253)) (lf 4161159190) (lf 50583239802900) (lf 62129856946225)) (node (node (lf 188435) (lf 16912449603) (lf 188435) (lf 188435)) (lf 8523341871) (lf 53332555767837) (lf 1153060609606910172)) (node (node (lf 2214846493) (lf 138554572243056) (lf 2214846493) (lf 2214846493)) (lf 118210990497927) (lf 1843297) (lf 3326245))) (node (node (node (lf 872488965) (lf 126453501706256) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 53331750412305) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 12080971828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845889723) (lf 47834259308566) (lf 679987)) (node (node (lf 2214780949) (lf 123159530176596) (lf 2214780949) (lf 2214780949)) (lf 581699) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 6509830161) (lf 114912455614661) (lf 9445746397716005191840) (lf 3195197))) (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 7583703057) (lf 132505178595473) (lf 132507057627309)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 8389107741) (lf 123709622509769) (lf 16577781975)) (node (node (lf 119857237680274) (lf 138552827412566) (lf 119857237680274) (lf 119857237680274)) (lf 55531042021381) (lf 1826911) (lf 1157564759124410592)) (node (lf 10773348923200854310916) (lf 1679555) (lf 55531914428452) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 14227767326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 1135011022429847708) (lf 16846135515) (lf 16980598971)) (node (node (lf 121506840682645) (lf 139653278580836) (lf 121506840682645) (lf 121506840682645)) (lf 47834058006599) (lf 69825364353055) (lf 3260681)) (node (lf 385069) (lf 14027432133) (lf 16175128805) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14966972615) (lf 1117024664420122792)) (node (node (lf 918828892453707908) (lf 14362632278) (lf 918828892453707908) (lf 918828892453707908)) (lf 1474728) (lf 117112149942421) (lf 62129789829168)) (node (node (lf 5838725143) (lf 116561655005256) (lf 5838725143) (lf 5838725143)) (lf 4228358193) (lf 68725718556749) (lf 1153060608667254972)) (node (node (lf 6509830175) (lf 139654889193596) (lf 6509830175) (lf 6509830175)) (lf 127008023044231) (lf 53332622934048) (lf 3326247))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 53331750395921) (lf 62129722662989)) (node (node (lf 1543675923) (lf 14228455508) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 135804250415255) (lf 2023603)) (node (node (lf 17593662603272) (lf 15772319828) (lf 17593662603272) (lf 17593662603272)) (lf 1630403) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 319523) (lf 13490495625) (lf 1859683) (lf 3227973))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 136904298930389) (lf 16712130777)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 117111747322053) (lf 53332690001999) (lf 3162371)) (node (lf 8412490009117514285188) (lf 1794255) (lf 15369543845) (lf 3293521))) (node (node (node (lf 1140924421) (lf 15435874334) (lf 1140924421) (lf 1140924421)) (lf 33538661720085) (lf 5839151123) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 4228341791) (lf 14698569883) (lf 9372081034554964132026)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 47833655336967) (lf 123710025195735) (lf 3211535)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 16712081639) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 14966972559) (lf 1117024664285675688)) (node (node (lf 113261375774854) (lf 15435874339) (lf 113261375774854) (lf 113261375774854)) (lf 4228358203) (lf 972894631594852500) (lf 16175177937)) (node (node (lf 2080563219) (lf 126457259802696) (lf 2080563219) (lf 2080563219)) (lf 34088887386144) (lf 105180088500219139439820828) (lf 69827176546366)) (node (lf 2214830097) (lf 44535120453701) (lf 123710025113761) (lf 3260715))) (node (node (node (lf 10000343173) (lf 10940022812) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 1812127763) (lf 15436415078) (lf 1812127763) (lf 1812127763)) (lf 33539064504349) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 2147647496) (lf 139652204838996) (lf 2147647496) (lf 2147647496)) (lf 46734412161093) (lf 139103322218653) (lf 141304358969585)) (node (lf 1368227) (lf 745549) (lf 8634112179769926238370) (lf 3227975))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 132503030800529) (lf 123709085524113) (lf 62129856897103)) (node (node (lf 46731190509587) (lf 15772057652) (lf 46731190509587) (lf 46731190509587)) (lf 139100906021021) (lf 1117015867454570696) (lf 8523849851)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 125908377247941) (lf 53332689936415) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1679437) (lf 56631493189671) (lf 3178845))) (node (node (node (lf 92918464454791) (lf 16643981342) (lf 92918464454791) (lf 92918464454791)) (lf 32988905898004) (lf 14295916691) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 1040447) (lf 53332555817045) (lf 68727731888189)) (node (node (lf 52231030431767) (lf 16108052592) (lf 52231030431767) (lf 52231030431767)) (lf 56630687883271) (lf 140202833862863) (lf 3277077)) (node (lf 1925293) (lf 8707854109071898083468) (lf 16711999657) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 116557896908816) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 53331750412361) (lf 876643)) (node (node (lf 44533509398537) (lf 16107462768) (lf 44533509398537) (lf 44533509398537)) (lf 4501284810151336230938) (lf 52232641470535) (lf 1007699)) (node (node (lf 5838659591) (lf 136352864600136) (lf 5838659591) (lf 5838659591)) (lf 4161142816) (lf 105181121531399715324264476) (lf 141304358953199)) (node (lf 6509830173) (lf 43985364631620) (lf 123709890896033) (lf 3211569))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 3288719377) (lf 123709085573321) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 16644374648) (lf 10403094675) (lf 10403094675)) (lf 4094074909) (lf 9076798001593970114710) (lf 16712130791)) (node (node (lf 10404369013426366930962) (lf 14362173526) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 46734143692805) (lf 139103053652125) (lf 141304224751841)) (node (lf 55528894341157) (lf 745539) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 13355835527) (lf 12080021534) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 8265082710607389065360) (lf 62129856700463)) (node (node (lf 5704491029) (lf 139650057355316) (lf 5704491029) (lf 5704491029)) (lf 139100905906333) (lf 8255152219) (lf 8523833403)) (node (node (lf 86322065875085) (lf 15772450916) (lf 86322065875085) (lf 86322065875085)) (lf 8412634141899923931268) (lf 69825364451359) (lf 3350935)) (node (lf 11879653541) (lf 6241755205) (lf 56631426072614) (lf 3342685))) (node (node (node (lf 110510650499205) (lf 12080930868) (lf 110510650499205) (lf 110510650499205)) (lf 846776247694688404) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 954848892909928580) (lf 16107044931) (lf 954848892909928580) (lf 954848892909928580)) (lf 4228341791) (lf 51133398294557) (lf 68727664771132)) (node (node (lf 3468267126628559273998) (lf 16913358972) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 118211393167559) (lf 1144037465621479638) (lf 3178789)) (node (lf 1532067) (lf 7449747535) (lf 16175112361) (lf 3260783))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 7315267629) (lf 14966989007) (lf 16712081577)) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (lf 3355754518) (lf 46734747664404) (lf 62129856716849)) (node (node (lf 5838659603) (lf 16913031292) (lf 5838659603) (lf 5838659603)) (lf 8523341855) (lf 68725987057741) (lf 1153060609606910140)) (node (node (lf 53328528793629) (lf 139654083887216) (lf 53328528793629) (lf 53328528793629)) (lf 127008023109831) (lf 53332690051153) (lf 3211559))) (node (node (node (lf 1409359877) (lf 15771762704) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 53331750395977) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 1376323) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824091) (lf 51682885550102) (lf 67076786634802)) (node (node (lf 1543675913) (lf 125358553464916) (lf 1543675913) (lf 1543675913)) (lf 680003) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 123705863938193) (lf 119310502125765) (lf 9445746397716005126304) (lf 3277117))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 11216124826914795126800) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 12013756563) (lf 109963242962996) (lf 12013756563) (lf 12013756563)) (lf 33538661785629) (lf 136904298930391) (lf 2039929)) (node (node (lf 119859250954395) (lf 139652339056726) (lf 119859250954395) (lf 119859250954395)) (lf 97926090784102505085681668) (lf 53332690034775) (lf 1157564759124345056)) (node (lf 99517413531813) (lf 1794253) (lf 486444291670442020) (lf 3342667))) (node (node (node (lf 1122313) (lf 14362001438) (lf 1122313) (lf 1122313)) (lf 837768498751226002) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 1135011022027194524) (lf 14832853147) (lf 17114816731)) (node (node (lf 103914386137229) (lf 15435915366) (lf 103914386137229) (lf 103914386137229)) (lf 56630151028807) (lf 105784551419033653416149022) (lf 3293449)) (node (lf 876589) (lf 14832771277) (lf 16711999717) (lf 3293535)))) (node (node (node (node (lf 1106053) (lf 9663922192) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 16040714439) (lf 1080990369708572840)) (node (node (lf 9961593105863934074886) (lf 15033720928) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 2031796) (lf 121510330671253) (lf 62129789599792)) (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 4228358177) (lf 51132995575837) (lf 2089087)) (node (lf 2214846481) (lf 8486430125394151096454) (lf 53332622835744) (lf 3162411))) (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 1812111379) (lf 14362673238) (lf 1812111379) (lf 1812111379)) (lf 4094124085) (lf 122609976631495) (lf 2056419)) (node (node (lf 2147663892) (lf 131955623329876) (lf 2147663892) (lf 2147663892)) (lf 1728707) (lf 123709890928797) (lf 141304359002361)) (node (lf 417827) (lf 7969930299079227113608) (lf 6913040483) (lf 3293509))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 123709085556881) (lf 9298226494919463764140)) (node (node (lf 1946329107) (lf 125356405981236) (lf 1946329107) (lf 1946329107)) (lf 95509714816837451367415836) (lf 136903762026697) (lf 2105593)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 125907840344261) (lf 69825498701911) (lf 3187075)) (node (lf 1368103) (lf 1925327) (lf 130307497435301) (lf 3342673))) (node (node (node (lf 4899020805) (lf 876574) (lf 4899020805) (lf 4899020805)) (lf 32988906012708) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 8523341883) (lf 16846119067) (lf 2072701)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 56629748359175) (lf 140202833862875) (lf 3244303)) (node (lf 1433773) (lf 13758931085) (lf 16175128777) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040714383) (lf 1925227)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 4094124083) (lf 990909030104334484) (lf 16175177905)) (node (node (lf 5838659603) (lf 13422649416) (lf 5838659603) (lf 5838659603)) (lf 4161241136) (lf 105181121531399715726983196) (lf 69827176415294)) (node (lf 270365) (lf 40136939708425) (lf 141302345490593) (lf 3309867))) (node (node (node (lf 13221568645) (lf 11275567132) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 5570224147) (lf 1376363) (lf 5570224147) (lf 5570224147)) (lf 68723570860085) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 55530505183301) (lf 139103053717709) (lf 141304358969569)) (node (lf 1466531) (lf 647235) (lf 1876069) (lf 3260743))) (node (node (node (lf 13355786375) (lf 286750) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 132505178546321) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 103915996946589) (lf 1117015867454554312) (lf 8389615707)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (lf 117111747289221) (lf 69825498701855) (lf 3260675)) (node (lf 127005338427527) (lf 5436448837) (lf 61029808136231) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 16912449566) (lf 110510650499207) (lf 110510650499207)) (lf 12148170901) (lf 14698602707) (lf 131407143362735)) (node (node (lf 117110136348821) (lf 876611) (lf 117110136348821) (lf 117110136348821)) (lf 4228243487) (lf 68725987057755) (lf 68726792364093)) (node (node (lf 2287540397372235497486) (lf 16643981419) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 98530627489893313900199942) (lf 140202699612375) (lf 3277083)) (node (lf 1433763) (lf 1695823) (lf 15503794345) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 62127843434569) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819341499) (lf 52232641372183) (lf 1007667)) (node (node (lf 10134634630) (lf 138551887888456) (lf 10134634630) (lf 10134634630)) (lf 4026925088) (lf 123709890978005) (lf 141304358756543)) (node (lf 270353) (lf 40136872591368) (lf 141302345441489) (lf 3244337))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 7583703087) (lf 114912858284177) (lf 139104396091621)) (node (node (lf 12013707411) (lf 16912810108) (lf 12013707411) (lf 12013707411)) (lf 8389107765) (lf 123709622509781) (lf 16712130775)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 55530236715013) (lf 9298167940976811344076) (lf 141304224686305)) (node (lf 55528357404677) (lf 876635) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (lf 483379) (lf 8855378520966094717072) (lf 69826438291535)) (node (node (lf 3556941829) (lf 13422362691) (lf 3556941829) (lf 3556941829)) (lf 851282596235411612) (lf 6376087635) (lf 114248139091603012690067514)) (node (node (lf 103914386186389) (lf 131956697071716) (lf 103914386186389) (lf 103914386186389)) (lf 8412670170696942895236) (lf 69825364418639) (lf 3178761)) (node (lf 1384613) (lf 7315497029) (lf 60480052314150) (lf 3162463))) (node (node (node (lf 110512261177481) (lf 548899) (lf 110512261177481) (lf 110512261177481)) (lf 3422871575) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 954862087049461892) (lf 16107724912) (lf 954862087049461892) (lf 954862087049461892)) (lf 8523341883) (lf 68725718605853) (lf 563017030879117372)) (node (node (lf 1318945) (lf 17046683755) (lf 1318945) (lf 1318945)) (lf 127007486189767) (lf 1144037465621479630) (lf 3195173)) (node (lf 1925307) (lf 6375989319) (lf 16711983305) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc6236fc61f0dbd 0x26460c2898f85e6 0x12824c9c36b0941 0x4ba4cac3710a9a) (w 0x1b5438b499781c6 0x128a4cdc3071333 0x1a74241499d88ca 0x1a7438b499f8df2)) (q (w 0x268e2a884a69343 0x9644d2c0e304e1 0x1b0c2bc84b2934f 0x177435182869353) (w 0x26b62ab899a9357 0x1d343a7877d0389 0x44c09749af801a 0x26ce32987149363))) (q (q (w 0x9f40e581c70c95 0x26d635b848d07da 0xf4c04680930145 0x26e61858728936f) (w 0x26ee35586b10e45 0x124c31f803f06b9 0x11cc37187050922 0x55405e8142937b)) (q (w 0x26fe150814a82ab 0x4ca4e0c16902de 0x1a7c14249c380e2 0x128a4e3c717138b) (w 0x1ac424949c98d4a 0x96414249cb8e0a 0x1c124e7c11b139b 0x119424249d18dc2)))) (q (q (q (w 0x275636184b693a7 0x12924ebc6d50df9 0x158c25149d98236 0x12ea4edc4650236) (w 0xdf425ac4b50d56 0xd4c24a44bb8ae2 0x4344d149dd81f2 0x277e39789d09347)) (q (w 0x278646c88db11ba 0x17624f1c6a90e09 0x18fc4e849e58b5e 0x230445f88b313cf) (w 0x201c3df49e99176 0x27b6370870893d7 0x12e24f7c6a10b89 0x1b5438949f18706))) (q (q (w 0x27d634e871293e7 0x121a4fbc34d0921 0x1b5438a49f988ca 0x27f6370870693f7) (w 0x71c0e5895d0401 0xbd438b49ff8366 0x27b2501c6d51403 0x9641394a058e66)) (q (w 0x28261a68498940f 0x282e27986290e15 0x1f12506c63f0e19 0x7b41e087970fd2) (w 0x28461c28020941f 0x1e660f6875d0f31 0x1712509c4710925 0xb6c3844a158d46))))) (q (q (q (q (w 0x28663298718942f 0x8250dc53b0925 0x1c32481c89f1206 0x287e29e8a1d8c82) (w 0xd3429c80ef0931 0x9f435b84969443 0x28461968a109447 0x13c2512c6db0e2d)) (q (w 0x14c42d04a278dc6 0x28ae35284869453 0x28123cbc79703d9 0x14d450b4a2d8a5a) (w 0x11ec09f84f0945f 0x28c64d084a2827f 0x218642c88610041 0xdfe1c3837f121d))) (q (q (w 0x9c2519c2f50511 0x28de12c8a35857a 0x1c0251cc25904e1 0x36c51b4a3b8c56) (w 0x28fe27286b8947b 0xa0a520c5391411 0xafc4eb4a4385ea 0x291e122831e948b)) (q (w 0x163a375c6eb0d71 0x292e2a78a49885e 0x1fe2526c2bf0df9 0x1994527c3c113d6) (w 0x294e199839c94a3 0x64c52ac2fb0639 0x296612c828294af 0x1d4a52dc6e10e45)))) (q (q (q (w 0x343c98a5d9006 0x298616c820094bf 0x2982531c4f3092d 0x29743e04a6185a6) (w 0x1f0252ec3c1001a 0x1a6c2e14a659006 0x29a62a784a094cf 0x1642535c33b0905)) (q (w 0xbd418e4a6d834a 0x29c6351828294df 0x802539c0870141 0x1c5a16ec2d505ba) (w 0x1d743ad4a758aae 0x32e13280ca8eb7 0x120c3aec6a10b81 0x29e631486f894ef))) (q (q (w 0x1ae253dc6d50df1 0x39c2424a7d8dc6 0x68c2c64a7f8a0a 0x1632541c5031503) (w 0xcec2444a85831a 0x96415f8270950f 0x1642545c0e31513 0x9641434a8d885e)) (q (w 0xafc18c4a8f8216 0x2a4e08982889523 0xc7a54ac6e90401 0x44c2534a97857e) (w 0x1bea54dc54f1533 0x4340994a9d8c66 0x2a8634286fa953f 0x4ca551c55110f1)))))) (q (q (q (q (q (w 0x37441c4aa58202 0x2aa620d8590954f 0x1d4e3aa87530019 0x1be23aac6a50909) (w 0xab437e4aab8c56 0x244c315891a955b 0x2ac608984a4955f 0x11dc3754ab388ca)) (q (w 0x231c19d88ce956b 0x2ae63cc8800956f 0x1be255dc101025d 0x38c5034abd87be) (w 0x297e52f81ec957f 0x68c4558a8d1175 0x2b0e21788ba9583 0x9c2562c4310b21))) (q (q (w 0xafc0718ac78d3e 0x2b262818a4d949a 0x7b2565c42f0739 0x1a7437c47938f26) (w 0x1a7c37c4acd890a 0x2b4634d85c0959f 0x218a3e0c7c10781 0xb441004ad3935a)) (q (w 0x1a7437e4ad585ae 0x2a3256cc48315af 0xcec1ce4adb8346 0x2b7e359827c95bb) (w 0x4d2570c1f30615 0x42c43b4ae380ce 0x2b9e282848895cb 0x216a574c1a30b1d)))) (q (q (q (w 0x38c1394aeb8aae 0x2bbe0d1859095db 0x2a9a578c6d1096d 0x31c1334aa781c6) (w 0x2bd61228a6e95e7 0x2bde2178aeb15d1 0xa2257cc0711025 0x1a7c38b4afb8216)) (q (w 0x1d3c3a6800c95fb 0x2bfe1838afa8e9b 0x1632580c5050909 0x6642c64b038a0a) (w 0x2c1e36a8aaa960b 0x2a52584c5450b19 0x43c0994a958c4e 0x2c363af80729617))) (q (q (w 0xa22587c0cd025d 0x1d3c5864b1185e6 0x22ba3a7c3c10f7a 0x1b843924b0d8516) (w 0x2c5615e89a69627 0x22b258bc4650949 0x1bc09a4b19899e 0x33427984929637)) (q (w 0x2c7e0d18a48963b 0xa1a590ca491175 0x44c591c4a50d4a 0x2c9e14588ac964b) (w 0x163a594c0df0269 0x1a7c37e4b2b8a8a 0xb2c1384b2d84e2 0x216a597c25901b6))))) (q (q (q (q (w 0x3440974b31831a 0x2cd6086885a9667 0x2cde42d89a3115d 0x2ce613880cd092d) (w 0x2cee457854f1181 0x217259ec18d10b9 0x11c425b4b3f9322 0x18cc16486fa9683)) (q (w 0xf044f587e09687 0xb825a2c56b13d7 0x18ac4354b478542 0x2a8e2a78aa29693) (w 0xb8e17181f305cd 0x168a173c2bf0df5 0x11c424a4b4b880a 0xb140cb831e969b))) (q (q (w 0x2d4614588cc969f 0xc625a9c28b1161 0x144437e4b5582fe 0xdac2b184a696af) (w 0x2d6e35085d896b3 0x10cc1d04b5d894a 0x2d86329871296bf 0x8025b1c5110909)) (q (w 0x15c42594b658cea 0x11dc2b684b296cf 0x2dae23c84b896d3 0x2d5a5b6c5af0bb5) (w 0x19845074b578daa 0x1a842ee4b6f8cbe 0x2dce2b1899a96e3 0x121a5bac69b0bb1)))) (q (q (q (w 0x2dde1c98465156e 0x2de622085710b51 0x2dee2b685230b49 0x1c8a5bec62b0df5) (w 0x18ac2e44b7f8ca2 0x2dc65b884a49703 0x17725c1c36b094d 0xccc1d74b8586c6)) (q (w 0x2d0625f8b40970f 0x766119805f03b1 0x8ce49786531251 0x246a5c4c5631331) (w 0xe8a5c5c94106d6 0x1b142f14b8d8866 0x2e461f9808c971f 0x12d23adc75b0019))) (q (q (w 0x15cc25a4b938ada 0x10cc329868e972b 0x2e662b989d4972f 0x1a425cdc6530d19) (w 0x16bc2ee4b9d8866 0x4825d0c36b173f 0x124a090c123002e 0x172c38241238a5a)) (q (w 0x1c9c3378a949747 0xb144244ba58e56 0x29943d64ba792de 0x18c4532c3490782) (w 0x1abc2e84ba98c56 0x1aa43954bab8e0a 0xcec4b147298e52 0x84c0e6472b923e))))))) (q (q (q (q (q (q (w 0x6d40ec40398072 0xe60d9803883b3 0x99a0edc1b503b5 0x189c3764213836e) (w 0x19f6311867c84cf 0xe3a33dc6230cf5 0xcc42da438f865a 0xd8619583608b6b)) (q (w 0xd721adc32b06b5 0xcac1af435d8656 0x12ee26284ba86bf 0x19fa1c8c32d0721) (w 0x1884325467f8c46 0x1936310864c8c97 0x732327c6210c9d 0xa9c57941cd8366))) (q (q (w 0x18f630c863c8ddb 0x18e231dc6190c75 0x6b40ea46398c32 0x11be193846e83ab) (w 0xd221a5c3230695 0xc941bb43498646 0xdee192837a86ef 0x70a1bcc32506f1)) (q (w 0x186c33341c38356 0xd1e19183468ccf 0x1992334c61b0cd1 0x18742d846658c36) (w 0x7160d581c48b63 0x2c42579c10d16b1 0xf444de4b118236 0x26d631089b4937b)))) (q (q (q (w 0x2dba5acc6191751 0x6c4db4b6f8c36 0x26be0d589ae936f 0x323acc7590019) (w 0x1d5c00647518ea2 0x1d5e3c781ec801b 0x7b23c7c79103d9 0x1ef41e041ed8f2a)) (q (w 0x1e563df83c08f23 0xf023dec7c30781 0x1f1c1e047bf8f8a 0x1f0e3e8846e8783) (w 0x16c2237c7d308dd 0x1fb42d847c58fde 0x1f1e40586de8b63 0x1f7a36fc8090dbd))) (q (q (w 0x20143ab47d1900a 0x1e4640287908eaf 0x1e923bfc8070efd 0x201c3a847a5900e) (w 0x1e3e403878e8ea3 0x1d8a3cac8070f29 0x200c3b947639006 0x1e0640187808ee7)) (q (w 0x1eb23c4c8030f11 0x200c3da47ad9006 0x1f4e3ff87fc8f6b 0x1eda3b2c7ff0ec9) (w 0x1ffc00647b78ffe 0x7b63ff81ec801b 0x1d9a3dec7ff0f79 0x1fa43bc47678fd2))))) (q (q (q (q (w 0x1ebe3f487ae8ef3 0x1f323dcc7e90f71 0x1fa43ed47cd8fd2 0x1f7e3f487e68fb7) (w 0x1efa3acc7e90eb1 0x1ea43b847bf8fd2 0x1e163d487848ee3 0x1e323bdc7a90ef5)) (q (w 0x1ea43b4478d8f52 0x1e8e3d487a28ed3 0x821e5c3cb0041 0xcac010432f865e) (w 0x1ea647d80208657 0x82190c3210041 0xcc4010432d865a 0xf161e280208663))) (q (q (w 0x821e8c3d10041 0x23c401047e79152 0x1fb647080208fd3 0x823f7c8e50041) (w 0x242c01047fd920e 0x200e47f80208fff 0x82402c8e90041 0x23b4010480791ea)) (q (w 0x202e46280209013 0x8240cc8190041 0x7c1e94021907a 0x20f644183d2803f) (w 0xf4a00ac01507a5 0x226c41e401b8036 0x16d60dc85b487a7 0x1ea2376c1b70dd9)))) (q (q (q (w 0x220419047a99132 0xcc60dc83308643 0x16c23e2c1b10f89 0x21ec3f345b18362) (w 0x1fa644987e88fcf 0x1fba3f6c8870fd9 0x22843fe47ef9116 0x1ffe45187fe8ffb)) (q (w 0x2012401c89d1005 0x225c4034805911a 0x20264478808900f 0x2062405c87d1015) (w 0x20d401048119022 0x20661e389bc8043 0x26da41ec32316b1 0x18a42e84883801e))) (q (q (w 0x273a462c7011153 0x285413748e185e6 0x11d41a9832e91cb 0x23a629684930932) (w 0x23b612e825b14bd 0x5400d801f1205 0x46c14248f192f2 0x15d400d48f585e6)) (q (w 0x85c38448fb8ade 0x1ac4483c64b11ff 0x272c249849907da 0xbec18c490b8a5a) (w 0x9143158b9c92f3 0x81c1ef8a0e936f 0x26f62e185c50c32 0x2d66463836b11a1)))))) (q (q (q (q (q (w 0x296c39382370615 0xdb43a94b9d8dc2 0x2ea625184a708da 0x2eb62b0855b0f7d) (w 0x2ebe46b865311a1 0x20e25d8c2450639 0x1c125d9c2bf058a 0x11042d04907920e)) (q (w 0xbcc4314bb58aea 0x12441f68906976f 0x2eee16289909773 0x1c525dec333092d) (w 0x1b4c2f18bbf8ca2 0x95c1424bc18d5e 0x170c34d86f89787 0x11a42338a5c978b))) (q (q (w 0x2f1e06e848894bb 0x2f1a5e4c42f0745 0x8543254bcb8a0a 0x2f3e5158270979b) (w 0x2a25e8c6e10e4d 0x4143a94bd380ce 0x2f5e2a48a2497ab 0x2f66211842b0781)) (q (w 0x12e205ac0b50271 0x282c3484bdb8d62 0x152c2c64a0b8b22 0x19442a2872297bb) (w 0xc1c08589c697bf 0x2f8e12f8a5e97c3 0x2f9630c861b0d19 0x9f25f3c1250509)))) (q (q (q (w 0x1fd431e4bc39786 0x2b7c3854be98f7e 0x2fb6130828497d7 0x13d42414bef820a) (w 0x13d42a4858c97e3 0x2fd63618bd097e7 0x4ba5eec4f517b9 0x192a5fbc0d30206)) (q (w 0x15dc4784bf987e2 0x2ff6352828497f7 0x1c225ffc10b025d 0x7b43d34c018dca) (w 0x343ba47a7859e 0x2361f7808c8eeb 0x1c62601c5450e2d 0xc82602c3070aae))) (q (q (w 0x124a603c0f101f2 0x1c22604c53b01ee 0xdf44d44c0b87e2 0x303e29b89f6981b) (w 0x1d62608c0f90925 0x194c2ec4c13819e 0xa0a60bc5af182b 0x6c3ff4c198d3e)) (q (w 0x2a260dc981002a 0x1a2a60ec08300fa 0x10ac2c84c1f8c52 0x308e18087169843) (w 0x309630c861b0d15 0x2f52613c4030d15 0x3345314bd5821e 0x30a6329868a94c7))))) (q (q (q (q (w 0x1702615c10b0509 0x23bc4828c2d8c56 0x1642617c3230652 0x1bec4bd4c318a06) (w 0x2f12619c6190c3e 0x124a61ac62b0a06 0xec1ae4c37819a 0x3dc0b7849707de)) (q (w 0x30ee30f86f89873 0x30f607b84c10925 0x275c37e86d71689 0x310612f86a6987f) (w 0xae4621c6d90df9 0x3116361872c8573 0x311e11082250e29 0x312619383230905))) (q (q (w 0x312e11082250e31 0x18643c887f10c75 0x87c60c8c46989b 0x1d5c3cd4c198442) (w 0x1f263c887c8989f 0xe0c2594c518872 0x81c31d4c538d8a 0xd1c3ad87b098ab)) (q (w 0x215262bc323005e 0x130425b4c599812 0x1cc452d4c5b88e2 0x317e30e85c298bb) (w 0xa22630c73117e9 0x30ea631c221043e 0x8143804c3b8c32 0x18d41a08a7698cb)))) (q (q (q (w 0xcec3e6843898cf 0x119c15984830f2e 0xfec61d8b45187e 0xacc62144399892) (w 0x10e45ee8a0e9887 0x31242c883fb1876 0x2b4437c44399886 0x3aa634c63507ae)) (q (w 0x13c2ee47758eea 0x89410f8b6c98d7 0x31b62d785c296db 0x1214244834114b9) (w 0x100c2ec4c6f9892 0x31aa639c3ff18e3 0x1d4c3cf4c6b809a 0x31d62d785c08f3f))) (q (q (w 0x31de1ee83e10b91 0x1f6406980cf0a35 0x31e63e087bd0ea6 0x31ee13e86b30e11) (w 0x31f617786dd0e2d 0x5f262bc48118ad 0x170263fc2210446 0x16bc6354c8187c2)) (q (w 0x321623884969907 0xba4643c2ad0631 0x163c1fe87129913 0x186462f4c8b8aa6) (w 0x18dc10286fa98bf 0x323e1778318991b 0x2ef261ec4711879 0x17145dec47101ee)))))))) (q (q (q (q (q (q (q (w 0x6ac0d888891066 0x6c62df83a28357 0x1dd2419cad10df5 0x1bdc2e44889815a) (w 0xacc17683189923 0x88411181769927 0x325621883a28447 0x323631b8a671919)) (q (w 0x1fa264bc0cd04f9 0x326600a801f0036 0x120a632c20718c9 0x13044f84c9b87ae) (w 0x3dc24b4c9d88e2 0x151425a4c9f88e2 0x1722651c1011943 0xf6c53b4ca58376))) (q (q (w 0xd8c6504ca787ae 0x32a62a987169943 0x1702655c2f70639 0x1c52656c6190c3a) (w 0x42c1434caf8dba 0x12541f585429963 0x32d63368a5a9967 0xcb265bc73113d9)) (q (w 0xf6c4cf4cb9803e 0x1fd431c4cbb87ae 0x20043324cbd8f7e 0x297e1618a5e997f) (w 0xc72647c2b3191d 0x6c4024cc185f2 0x330e49f801f002a 0x283a075c0ad01d5)))) (q (q (q (w 0xbac18c4cc59886 0x11c425e4cc78566 0x332e63e8a0e9993 0x23a666c4670905) (w 0x1a6c37f4ccf8eda 0x81c10182050b86 0x334619f839e8dff 0x314e260847118a5)) (q (w 0xd72669c10b0265 0x3356249849507d6 0x163266bc01101e2 0x190c3834cd987f6) (w 0x47a66dc20114c2 0x12dc66ec4b300c2 0x33862ab858c99bf 0xfac671c01506b9))) (q (q (w 0x1efa672c493092a 0x1f02673c5530a92 0x15aa674c5530a92 0x119c5f84ceb89b6) (w 0x33b616d8c7a97e3 0x306e4c0801f1835 0x33be23884c30925 0x27f257dc2f315f5)) (q (w 0x13cc53b4cf18e5e 0x1b8467887090c52 0x33d6315869099e7 0x2ffa67bc40508b5) (w 0x140c2c64cf981ba 0x33f6216859099f7 0x260267fc50b0b19 0x340631186270e46))))) (q (q (q (q (w 0x340e08083630979 0x3416281862b14ed 0x341e07b80f90041 0x32e2684c0f71061) (w 0x200a65cc37d070a 0x342e4ba801f0036 0x271a686c0f10659 0x2772687c2f30aae)) (q (w 0x1b5c37c4d1188e2 0x3456161831e9a27 0xf4a683c0f11a0d 0xcc419681b714fa) (w 0x346617a89c69a2f 0x12522dac6250b69 0x8dc33e4d1b81e2 0x347e5fa8a5b1a3b))) (q (q (w 0xeba690cc0b19e1 0x33744ea4d2380aa 0x349636a89b299bb 0xeba693c479065d) (w 0x21c0b74d2986c2 0x190429b89d09a57 0x34be08588669a5b 0x1cb2698c7bb06f5)) (q (w 0x1c464a4d338616 0xe741ff858e992b 0x34de3c281c29a6b 0x8242e083c1067e) (w 0x2f14380869b0dae 0x107469a4d398df2 0xc6411082469a6b 0x34ee31b86f7063e)))) (q (q (q (w 0xe6c09a80eb0265 0x137c66240eb867e 0xc743798b6d0d4e 0x1acc39682e90632) (w 0x18dc2a285af04ae 0x9f43698aac9a7b 0x32ae11e8caa9a7f 0x2d8a37fc6ff1a29)) (q (w 0x152c42d4d4181ba 0x3516631831c9a87 0x2d14662810b05e6 0x33142a5886c998b) (w 0x16441fd88f3112a 0xa1a44acc3b0b1a 0x331408581ad035e 0x342413e4d47968a))) (q (q (w 0x1a9c15682c504ae 0x152c36b84df187e 0x16441fd870f1a8e 0x199a684cc3b0b1a) (w 0x17742ec81d11572 0x16bc684832510fe 0x1c3c37f8c43112a 0x31a461d858d07f6)) (q (w 0xb0c18c4ab98b22 0x2d1466282f31a13 0x1d2c3408ab8998b 0xc7255cc5850e8a) (w 0x21d26a4c2f116da 0xd9c6384d4b85e6 0xcdc31a85c098e3 0x6bc21c88649a9b)))))) (q (q (q (q (q (w 0x152c36b84df0d4e 0xfec6348c3b1a8e 0x10e637f85910b1a 0x10e237fcc4911c5) (w 0x31a444a85af1a92 0x34e431b86ff0b22 0x31a461d82690862 0x1bfc2c8858d07f6)) (q (w 0xab469e8c968873 0x137c61f86f9090a 0x2434662854b0dae 0x1bfc21c8885122a) (w 0x16442c68c6907f6 0x2ae4361870f1876 0x1a0434985f103be 0xa442c287450e96))) (q (q (w 0x42c17982848873 0x33142a5886a8d27 0x16442c68427083a 0x256c44888ef1226) (w 0x16143a2870f0872 0x114114808e8873 0xbcc0be81330512 0x1e543b6886d0216)) (q (w 0x1702022c8f312ce 0x1e743b98d3b01d6 0x142c28187950f82 0x3ae21884f70a0e) (w 0x24ac6568bbd1095 0x1162f8804482fb 0x1123b9c3ed06b9 0x10c42c384f70a0e)))) (q (q (q (w 0x34ec3d18800808b 0xc8c2ec85c10cce 0x16bc6a480eb064a 0x1a041348431008a) (w 0x140c285817d0e1e 0x1ac3ba404589e6 0x4cc0978bef00de 0x3ae5a2810b05e6)) (q (w 0x3ac19283230739 0x1c3c13480450b1e 0x5f40d584f70a0e 0x11627985030a16) (w 0x3ae4248c9f1251 0x17c407585af18e1 0x107469a858f0666 0x13cc281850b008a))) (q (q (w 0xe74035837a808b 0x5f61b3839c81d7 0x16143a280450e95 0xe8a022c4390522) (w 0x31cc2c740eb81d6 0x12401387748357 0x4cc097828917de 0x218c3d1c10b05e6)) (q (w 0x9a4022888511be 0x11621c850b0a06 0x224447787a310d5 0x10e4281850b008a) (w 0x1441bb404584d2 0xd243d787f486ef 0x1b5c37e44398c72 0x1d2c30480448f47))))) (q (q (q (q (w 0x1642022c2910b0a 0x313c123488599b2 0xbc40e882829123 0x2ae60e98286912b) (w 0x1e5c3c9875917aa 0xff41fc85d8977b 0xe720d5c1ab187f 0x68c0224c4f86c6)) (q (w 0x31ce12b86a6808b 0x237a662c7f90ccd 0x33661928323073a 0xce05380330149) (w 0x163a69cc241063d 0x15dc2594d3b8aaa 0x351e10581c29a7b 0x353e1a280e10911))) (q (q (w 0x35462f0840f071d 0x163a6a9c55110b5 0x355e0d08d558862 0x264a6acc19d1605) (w 0xbd418c4d5b8d3a 0x357e21e85a89abb 0x1c126b0c65313e5 0x14b424c4d638e7e)) (q (w 0x359e31f87049acb 0x20ca6b4c5cb120d 0x35443914d6b8c56 0x35be19d839e9adb) (w 0x28ea6b5c2bf1ad5 0x18a42e04d71857e 0x35d621a86909ae7 0x16426bbc5510b19)))) (q (q (q (w 0x15445c14d79886a 0x12dc206838e9af7 0x1afc23c84b91afb 0x19541b385d89aff) (w 0xbec2ab8a189b03 0x1042e681cc9b07 0x1d343d583489b0b 0x36262a8858a9b0f)) (q (w 0x362e0c985510b1d 0x1f9a6c6c4710971 0x13244554d8f81da 0x3e407887e69b23) (w 0x2f1e19d8bc69b27 0x1c4a6cac1130945 0x82c6264d978cb2 0x41c088875a9b33))) (q (q (w 0x366e3e083c11752 0x12422a0c3c30a81 0x1aec5e84d9d88e2 0x368619d85c49b3f) (w 0x368e26583510921 0x2e32509c4bf1425 0x14b43864b8d80e2 0x204c0388b5e9b4b)) (q (w 0x363e0798d8e96bf 0x369e27b85470b19 0x36a61618c65063d 0xa145f781d117c5) (w 0x348c25d4be38512 0x123c295801b087a 0x16a26d5c3850a3e 0x137c2424dad88a6))))))) (q (q (q (q (q (q (w 0x1c440b4daf89b6 0x36c60bf81a70266 0x5dc3cb87790279 0x205c18e80990482) (w 0x21fc0bf81a70266 0xc94558413d9076 0x38c2434779864e 0x24226d9c323064e)) (q (w 0xfc2494db585ea 0xa2c4534db78922 0x4ba6ddc8c31b73 0x16426dec0dd0332) (w 0x140c56d4dbf8332 0x370e2818c489b83 0x4ba6e2c28b1185 0x37260cc8dc781b6))) (q (q (w 0x217a6e5c1a3025d 0x121c4714dcd831a 0x37463bc88e69b9f 0x12a26e9c2f30639) (w 0x181c4534dd58ac6 0x2a8655087149baf 0xc9c6ecc2590d4d 0x37526edc6d50652)) (q (w 0xc9c192885f0236 0x2ffa6eec9091bab 0x12fc6e84ddf8302 0x114c26285a09bc3) (w 0x2f401f80fa9bc7 0x139c27684930922 0x3d41a984989bcb 0xc8c1928aca9bcf)))) (q (q (q (w 0x37a6085885e9597 0x36cc349825f0f4d 0xc7418c8205047e 0x141442f82f30326) (w 0x23dc43f88e30dfe 0x37b655888e69bd7 0xc9456588df0982 0x37c62498def864e)) (q (w 0xc8407a8def1bc9 0x37ac6f880bd180e 0xc626f2c4e709da 0xab43988db59b6a) (w 0x23ba6f5c70b0e0a 0x37ce314863f0b82 0x37d66f583290646 0x23f46e68df31bd5))) (q (q (w 0x13bc19483231bca 0x217a6e6c90509ce 0xab418c8de585e6 0x139c277873f0e12) (w 0xca419185c09bd7 0x23c08581769be7 0xa4c3c7885f0eda 0x2447b887f076e)) (q (w 0x72c13e4293826e 0x230c05e80c70edb 0x37de0a682bd0286 0x1c1415687331b69) (w 0x15a42504db58e16 0x1e645fa87eb11ce 0xbac17982431212 0xc7c17482f105ea))))) (q (q (q (q (w 0xc9415687030632 0x23dc43f8327076e 0x115466c4703877a 0x72c5e14bf58836) (w 0xe7c46180cd024e 0x238c46f8db3090e 0xc9c19284bf098a 0x37dc41d4df98646)) (q (w 0x2fd46fc85a3034e 0xa4c40b877911ce 0x81411f8245114e 0x242417a831d0632) (w 0x37cc4778703140a 0x13ac2778db50c52 0x23ac6f588fd09ce 0x217a149c9051b9a))) (q (q (w 0x11642d344ef8316 0xa4a5fac73f0e07 0x36cc461429389de 0x36d63158df289df) (w 0x333a6e6cdb311c5 0x5dc161878f0132 0xc646498c630266 0x23dc43f83b7063a)) (q (w 0x42c0c582f30012 0xa4c04cc13710be 0xc9c19289d88527 0x37c46fa88fc93b3) (w 0x1b043358722999f 0xc9c1928a689beb 0x37de14c8c4094d3 0x2d2a6fcc329064e)))) (q (q (q (w 0x2244e04b4b8ae2 0x15c421e85a28113 0xc9c19284a89bf7 0x37f62ba87288953) (w 0x541904dff8cda 0x39c51a4e01803e 0x238c2798c48946b 0x27c636289f09c07)) (q (w 0x12522e7c5cf092d 0x14ec3854e0586a2 0xc9c36986a69c0f 0x1e040e24e098652) (w 0x305660a88f29c17 0x383605e80f50641 0x2412707c69310bd 0xc8c2e240998132))) (q (q (w 0x6ec0e588ef0652 0xb6c708c27d0522 0x384e06380bd0d8e 0x12fc47180dd090d) (w 0x305270ac323064e 0xa847084e178d8a 0x31c05e86c7028e 0x31e04c82931c26)) (q (w 0x230c707c2591c1d 0x37b2063c0c71c23 0xc9c1928db7097e 0x38662388dd09c27) (w 0x384e190852d1c26 0x72613e81c90521 0x386e27986410e09 0xb6c0e482630295)))))) (q (q (q (q (q (w 0x121c06680dd1076 0xc8c1938db31186 0xa4c70988e30d8e 0x384e06383210132) (w 0x237c47786030521 0x23f43148acb1be6 0x1b1c3708cb70e16 0xb6c23e86ff09e6)) (q (w 0x230c1918bcb1076 0x8143d34e1d9b66 0x3064710cdf91c3f 0xbd4711c31d0632) (w 0x36cc5e58e1d1212 0x1bbc19188f710fe 0x96470f4e1d8346 0x1a9c18c8c1904be))) (q (q (w 0x14ec66786d3063a 0x21fc193883b1c1a 0x11c4377832911ee 0x389617a8a6911ce) (w 0x230a0e4cc070391 0xa9c15081c9147a 0x1b1c149814d0292 0x384c4758e1d11c6)) (q (w 0x31e04c80c70642 0x24243708e19199d 0x20ec7128e0d0a76 0x68c70e88e3018e) (w 0x31e04c8e1311d6 0x14ec0a4c9bf0e11 0x72639786e1028a 0x11c46db853b0289)))) (q (q (q (w 0xc8453488e70986 0x5220e4c1c91212 0x13342968db70d62 0x23aa0a4c3210e7a) (w 0x4ba0a4c1490392 0x230c07181c99bd2 0x52447181a31b72 0x52614980c71202)) (q (w 0x14d438486e50295 0x4ba153c9bf0e7a 0x26fe089819701ba 0x52447582a70289) (w 0x52606389010526 0x16a2153c73d145d 0x103425c4a698886 0x130c25b4ccf896e))) (q (q (w 0x2a044754e138d7e 0x38762a285711c33 0x387670e8e130dfd 0x38742798cef1b99) (w 0x30c06480bd1b76 0x15fa6e6c8f9003e 0xf0c384873d0e5e 0x30c06486bf096e)) (q (w 0x13cc2988e189c3b 0x1c243688e1c9c33 0x1c1c2a28af09c3b 0x373470e83f11c32) (w 0x374406180c90d7e 0x300e60184b695e3 0x3246ea88e7098e 0x217a6e6c2f50186))))) (q (q (q (q (w 0x3734475890914ea 0x33ba53ac90905ea 0x9646154dcd8a6e 0x217c70cc3071bab) (w 0x1b4c3708a749c3b 0x367a53acaf10d52 0x269c4614af18e5e 0x3734471814705b6)) (q (w 0x12dc25c840d003e 0x30c06480bd11f2 0x103635f82a1055a 0x20ea277c2db09dd) (w 0x23ac47184ef1796 0xc8c20684c70986 0x1334091440d9ba2 0x5242068a7489df))) (q (q (w 0x52606389010526 0x103624983eb0929 0x36ea53accb30925 0x2cbe41d8905165e) (w 0x2a2659c2bf04dd 0x2b6c20d88fd04aa 0x68c56288170b22 0x5846dd8269051a)) (q (w 0x124c279803702b6 0x383424a835311be 0x31c4808149165e 0x37b20adc8eb0642) (w 0xc940ad816188e2 0xe1c4d4415b864e 0x56c2618dec9b3f 0x31c4808327064a)))) (q (q (q (w 0x44c2a884a882b7 0x12a647584c311ce 0x239c6e6c5791c25 0x7c4d689d91212) (w 0x30c42f84a9081a 0x2cbc706815b0192 0x31c480829311f2 0x56e4758149120a)) (q (w 0x56c4718dc311d5 0x17620adc149120a 0x12a647982938ca2 0xaa615482a30e4d) (w 0x5244828ddb1b75 0x2dfa0a4c0c71202 0xc9435385d90da6 0x1aec4d6c329064e))) (q (q (w 0x9643bc88e70ae6 0x17d447987371186 0x56c0a48909114e 0x24046dc80c71202) (w 0x18425b40c7818e 0xfb432541498966 0x5c29a814482b7 0xbcc0c9831c965f)) (q (w 0x11c4261814896ff 0x26b44844db98d7e 0x229c7078dc4935b 0x383617a89b29b8b) (w 0x383202fc05f0971 0x15142d04e0f8daa 0x272c2e58d649c4b 0x18fc320835c9c4f))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c68e87269c53 0x9c2715c6bb1a3b 0x76c0324e2d819a 0x24242ab885e80cb) (w 0x139c2c6801b181a 0x23e4206849309e6 0x76e0d184c108e2 0xc7418c82291c3d)) (q (w 0x1a4c179817704be 0x8a647b887f15f6 0xc7418c8c631c41 0x217a70fc8f710fe) (w 0x370c6de8db30452 0x31c09b81db11c6 0x3340d1877911ce 0x2b2c12341db9b96))) (q (q (w 0x81412f87570f36 0xc7418c828518c6 0x76c46f80711bca 0x68c47b887f0266) (w 0x11c42608c0e83b7 0xe261c484bc8453 0x5120edcde903b5 0x77c13e44eb89d6)) (q (w 0x37763998ddc9b87 0x37961918327090d 0x512273c4e7165d 0x305447e4145802e) (w 0x28146f586c51212 0xc941508e150292 0x65c00b84eb0652 0x51427684e71076)))) (q (q (q (w 0x387a0a2c0170286 0xbd41cf812b024e 0xb6c50284871212 0x238c46f8db31186) (w 0xc9c19284bf098a 0x14d40a686ef0646 0x31c3bc88e7028a 0x388a093c1db11d6)) (q (w 0x4ae17a88f710fe 0x62c0928567138d 0x14643ea87d10256 0x11f46d986ff090e) (w 0xecc1918327076e 0x522095c2f5077a 0x4ac47184711c2e 0x1ccc39f890911fa))) (q (q (w 0x1bbc4758329064a 0x522095c14d11ce 0x1c22273c6a90d62 0x14d42d284eb82b2) (w 0x51409384e70256 0x76c475877911ce 0xbcc0bd40c7818e 0x151442f810b0316)) (q (w 0xc62063c137018e 0x31c04c4127832e 0x31e22385a28133 0x1bfa095ce1d1211) (w 0x134a0a2c4f30a5e 0x13146e841db9c2a 0x1f466f48db089db 0xbcc597c18b0631))))) (q (q (q (q (w 0x5ac156885f1b63 0x13b446f80990fa2 0x33407b8dce8fa3 0x230c19183270fa2) (w 0x5146f088e31b66 0x20ec6f081da828b 0x51627686c7028a 0x4f20edc3510931)) (q (w 0x36c465582f31bf2 0x69c42f88170216 0xc9c24380dd1076 0xef4191800b11ee) (w 0x17f4453400b82fe 0xef62b985a0827b 0x124a276c609114d 0x1c421d47d188ea))) (q (q (w 0xecc1db87830f9a 0xe7c10581c30b0a 0x237c2e285c119b2 0xc9409e88ef09da) (w 0x9a41948323000a 0x314c47943b78d02 0x1f3600d8e0089db 0x1f326f0c19b063d)) (q (w 0x8bc34c47cd91f2 0x37a630188a6845f 0x5aa6f5c2190c99 0x37441d8db1055a) (w 0xc8c193800b090e 0x217e42f8e030132 0x37b42388dab0921 0xc9c47c8325180e)))) (q (q (q (w 0x24146ee890a9b57 0x23f423888e71b6a 0x36d44824ddd91de 0x23bc47e8ddd0246) (w 0x37b62b68a269bbb 0x314c4848c1711e5 0x37b400d8571181a 0x1de46da88e7120a)) (q (w 0x36ac1a6848f091a 0x23e41928ddd180e 0x37a447781450132 0x238a246c3b711fa) (w 0x36ae066848d1bca 0x20ec29a82db02d5 0x374482800b8016 0x238c6d58de51b6a))) (q (q (w 0x2646f488ef091a 0x2a246c3b711fa 0x2e04c8de501ba 0x2c47181610245) (w 0x2e0a28327064a 0x17644d4838711e5 0x1c044eb86831212 0x20ec1628329064a)) (q (w 0x13cc28f852f0f9a 0x2662388493081a 0x336404c885f11c5 0x2c482877911ce) (w 0xedc47e848d028a 0x20ec0cb81c88017 0x3346e780cd01ee 0x2e19183270016)))))) (q (q (q (q (q (w 0x4aa04cc2f5062d 0x3842095c8e70ae6 0x1b9c278400b8016 0x1de409541458ade) (w 0xab4704870a8257 0x1c120b0c2591472 0xf941f484910d62 0x24246ed89048393)) (q (w 0x2a721dbc7370e7a 0x305c4d6448d8586 0x23cc47782590256 0xa2c2fa86011186) (w 0x2c4808325114e 0x1af460a89088257 0xca4192812b0d76 0xa12095c00b1202))) (q (q (w 0x217e12c868385ea 0x10cc34749ad8226 0x375c47e4433848a 0x4ae00589010256) (w 0x240409583b71b75 0x11dc0a4400b8016 0xede27985908257 0x12cc54ec5450e31)) (q (w 0x4041424c1585ea 0x36d616d8a0c9b57 0x21fe47b887f1121 0x11434c85f10951) (w 0x1e143fb863b0dde 0x205c10581c304aa 0x32542e286290836 0xc9447785c119b2)))) (q (q (q (w 0xecc1948323000a 0x1a046e2800b11d6 0x4f446f849b04d2 0x38446e888a70c12) (w 0x2b2c6f488de827b 0x2c475813d11fa 0x12d421a8b2a8767 0x4d43b3810100e6)) (q (w 0xe140cc8783025e 0x30f4603883b0386 0x58447188c31bde 0x1419380cd090e) (w 0x18a456588df0012 0x1de44738df30c5e 0x2c47585c5185e 0x4f447e83230652))) (q (q (w 0x37c2002c3b311de 0x23f43bc88e708e2 0x1400588eb027a 0x20ec16d8bea8013) (w 0x238c6d98bcb1186 0x37cc31480050012 0x23ac2e281bb185e 0x23f419183290016)) (q (w 0x161d988ef027a 0x163460b854509d9 0x20ec60681991212 0x11c4292853b0f9a) (w 0x13cc37f8def0452 0x1de461788e7000a 0x2b2c46f83b311de 0x23ac192813d11fa))))) (q (q (q (q (w 0x67418c40058016 0x2e1c784b28013 0x367209ec1930631 0x11dc25b416186a2) (w 0x12a639f8a0c8767 0x1b8431f87310e09 0x1bfe115866689db 0x27423b3c52d0921)) (q (w 0x205e29687cd8e66 0x1c8a2bfc3c70afd 0x15d465a48918ae6 0x2cae16d827c9597) (w 0xa1a03ec07d075d 0x7c3f74beb9392 0x301e496801b002a 0x12d425b838d1a4d))) (q (q (w 0x21c0b44c2f8d8a 0x1b1464e4cb58a66 0xbfc1828a0e993b 0x35c074875a99b3) (w 0x36762818ad89a4f 0x32e23a80f10195 0x36ee29084771bd9 0x371621e84470035)) (q (w 0x44c6e7c9c90509 0x85c14f82009ba3 0x342a6ebc7090e0a 0x371a685c975002a) (w 0x23b41384ddb8302 0x1b0c23b8d3c91db 0x27de29589f69a7b 0x19f26eece0b0f25)))) (q (q (q (w 0xb8211cc239082e 0x1292170c1ef03f2 0x105e08e828700a2 0x28c62b182fb1461) (w 0xc62688c4c11a21 0x37a60cb8de5858a 0x128a518c10d1461 0x27d42514ded8a8a)) (q (w 0x11c42608e0493eb 0x6b465888569bdf 0x1b0458941ad835e 0xab438541af8cd6) (w 0xc7c279862910af 0x10d40d285910d22 0xf7c1ce4435848a 0x37e6007835c9be3))) (q (q (w 0x380636a854f0e25 0x125a701c6510d15 0x6346bb4e0986a2 0xfcc10c864a9aef) (w 0x38462808c209c17 0x146a70ac4070b55 0x153c5404e1787b2 0x114c26585aa9503)) (q (w 0x11c425f81229c3b 0x69c22a8c1c9c3f 0x16c619485b0983b 0x37aa194c3290f89) (w 0x11c470947c587e6 0x6be39881ae9bd7 0x2ed20b0c4c102c1 0x11c46e64bb58e72))))))) (q (q (q (q (q (q (w 0x7261f381c89b9b 0x32d26fdc4c51bf5 0x149440c4cb5834e 0x23a626588e89033) (w 0x35fa633c50d18cd 0x1b846904d7f802e 0x32ae0c78caa9a43 0x347a5f4c61917d1)) (q (w 0x1aa45e04d1f8d86 0x32361018c8c9783 0x33ca68ac2431a29 0xf342c04cf38e5e) (w 0x11d466b457d8afa 0x335e3978d208b03 0x31a2653c3d9194d 0x143465d4c6987b2))) (q (q (w 0x22f403f882a9977 0x2dae05d8b6a9a43 0x384e27a85010781 0x304e0d680d91825) (w 0x173a6dac5351b69 0x1c243868c7b0d62 0x173e07b82db0a76 0x125c02081df0399)) (q (w 0x31ec38686b1042a 0x14ec07b82db142e 0x382e705816e83bf 0x361a710c1c104e5) (w 0x1ccc52d4d87835a 0x1c0e39c87029c47 0x52a717c1131339 0xe40e6816d0022)))) (q (q (q (w 0x1b8c2948a16839b 0x38ce1f6870c9c63 0x129271ac4550b55 0xdac71bc46d020e) (w 0x74414a8bbc9c73 0x38ee0d68287050a 0x16942d3845309a5 0x91c43f879e9c7b)) (q (w 0xa5c141479f835a 0x29c42ed487f852a 0xd72538c2250442 0x173620680410b9a) (w 0x16bc71fc36b0bb1 0x390e08981309c83 0x1c3264cc95d1931 0x168216cc64305b2))) (q (q (w 0x1212722c4530996 0x41c2514e478d42 0x1e543f085689c93 0x39361b584a49c97) (w 0x1702529ca530931 0x393e35083370c5a 0x124a686c0f91a19 0xe9e6868497074e)) (q (w 0x394608b8261050d 0x394e2868abd0905 0x120c37e802f14bd 0x19a252fc1ad090a) (w 0xd7424b4e558456 0x155c2a889469caf 0x219c2a788789cb3 0x1c6c35c4e599cb2))))) (q (q (q (q (w 0x1544438471b8e3a 0x299e5338b7c8e3b 0x1b042f1862316c9 0x1704105863a96cb) (w 0x169272dc6a10b8a 0x1cbc52d4e159c2a 0x122419e8a5c9cbb 0x6b437b8631090a)) (q (w 0x398629a870a9cbf 0x398e36185730979 0x399622685330b4d 0x399e10f822b0d1d) (w 0x1d9a6cbc69d1b2d 0x137c3e14e69897e 0x39ae16186fc8f87 0x12d2736c19f1a71))) (q (q (w 0x283a737c05500ae 0x17142e183df0c5e 0xe0c5b44e71835a 0xd4c03e4e738d8a) (w 0x3c03b8d2880fb 0x4342b189f49ceb 0x4342ad84a29cef 0x39ee4e287149cf3)) (q (w 0x1d6c73ec7bb06f1 0x4cc097804b01c2 0x121a73fc1ad17ee 0x1d440708e818686) (w 0x1441bc87b30f2a 0x39fc0b9828917de 0x11944ce855b1562 0x283a73fc1ad021a)))) (q (q (q (w 0x3a0e0d685590abe 0x52742c25b1349 0x4ca743c44f0886 0x3a2e0868e898316) (w 0x3a362c783d90b19 0x26f25b7c1ad16dd 0x6b43a649bd835a 0x360d6800c8e9b)) (q (w 0x29723a8c1ad0ea1 0x6b43ad4a5d835a 0x1d4e0d687528eb7 0x1e5a3acc1ad0eb1) (w 0x6b43cc4797835a 0x1e4e0d687928f33 0x1e3a3abc1ad0ead 0x6b40f6478f835a))) (q (q (w 0x2ea60d68ba883db 0x332a637c1ad18dd 0x6b45074ccb835a 0x1e9e0d687a6941f) (w 0x31e262bc1ad18ad 0x6b43ba4c79835a 0x22260d688888eeb 0x2ef25eac1ad17a9)) (q (w 0x6b45f14bbd835a 0x366e0d68d9a97c7 0x23b266cc1ad19b1 0x6b469348ed835a) (w 0x6b60d68ddc9a4f 0x2cba6eec41d141d 0x3bc3f34b2f85f6 0x196432f896a9d1f)))))) (q (q (q (q (q (w 0x1d643c581d49d23 0x3a563de87d89d27 0x1e5a09ec2fb0279 0x1d343af4e978eb2) (w 0x1d643c14e9980e6 0x397635d8e5c9d37 0x1a3a74ec55f0e31 0x6c4044e9f885e)) (q (w 0x3a864a7801f002a 0x33fa751c75b0781 0xfac7194cff833a 0x3a961f383ae9c67) (w 0xd342068db7006a 0x1b5c31a8a0e9d4f 0x3aa637e87010db2 0x3aae07180db1081))) (q (q (w 0x3ab610c821702dd 0x3abe3c887d50a29 0x30be617838f0969 0x196438983fb0d15) (w 0x62c086812e9d63 0x7bc0fc82de9d67 0xa410188ec9d6b 0x4bc09a82750222)) (q (w 0x3ae60de826e9d6f 0x3aee2a685470f81 0x3a8a75ec2250cc9 0xd41d74ebf866a) (w 0xa12760c3530932 0x1c1a761c2590226 0x2dba762c6210c4e 0x3b1e38a89990aba)))) (q (q (q (w 0x4ca764c5050b21 0x11c40054ecb8312 0x283a766c6bf1b72 0x1c441444ecf8c66) (w 0x2e0c30189189da3 0x1f0402887529da7 0x3b5e1b5839c9dab 0x1c9276cc175025d)) (q (w 0x44c5f54edb8d82 0x39f63ad8e7c9dbb 0x3b7e31086270e09 0x22e2059c0b30d4d) (w 0xab413e4ee183c2 0xfc05e832c9dc7 0x153c0898d189dcb 0x3ba60c58a549dcf))) (q (q (w 0x3b6a775c3fb1d45 0x2bf41414edb85d2 0x3bbe5fe8ab09ddb 0x1b043964ef18226) (w 0x189c17482f51302 0x11c47344ef38c46 0x14b42388db69cd3 0x3bde0c5831c9deb)) (q (w 0x2f3a77cc2f310e1 0x9b42444efb81c6 0x189c2b9872c9dfb 0xb40e14eff8c46) (w 0x82410685c29e03 0x189c36188909e07 0xdac55848918c46 0x68c18e4f0588ca))))) (q (q (q (q (w 0xabc15d87989e0f 0x3c2e08588709e13 0x2dc2786c2c3141d 0x1e4a5b8c375023a) (w 0x13ec37c4f0f8f02 0x62c4384f118dae 0x17e031805e9e27 0x283a031c7991001)) (q (w 0x1b5437d4f158cae 0x3c6619d89f89e2f 0x9d278dce0f12d1 0x181c45c4f1d8376) (w 0x3dc5294f1f92ea 0x155c4384a539232 0x18bc3168a0e9e43 0x7fc0fd830a9e47))) (q (q (w 0x1b3c36589810e4a 0x24b2365c6230c4e 0xb7c12c853b134a 0x7fc0fa828b11aa) (w 0xab431386210e0a 0x3c9645c86cf1d8a 0x3c7c36585f51e35 0xe3a365cf2512fa)) (q (w 0x1b2c45c4f1b80ba 0x3c7e19d84868d97 0xdac49f4f2581c6 0x117403888910742) (w 0x106c1e783c9104e 0xba476143c99232 0x11760378bd4879f 0x162a793c0d11779)))) (q (q (q (w 0x185c67487c109ee 0x9840594f2991f2 0xcfc5ea87530262 0x41409740b38746) (w 0x4c405b86a69e57 0xcfc3a980d104ba 0x351c2e040b78746 0x1bc1cb8d478b8a)) (q (w 0xd9c79487810166 0x353436a88f906de 0x96c13740b38b5e 0x154c32f87129e53) (w 0x135461b8eb69e5b 0x1cb435586c3127e 0xc7c18c82e90442 0x185c3118627057e))) (q (q (w 0x3ade365839311f2 0x1bbc3658045127d 0xdac26a8a52808b 0x3cbe017888894a7) (w 0x15143ce8d57048d 0x13cc27b8eb70f2a 0x32346a681ab1d52 0x185c2fe895d0b5e)) (q (w 0x24b42c2897511f2 0xc7c18c82211592 0x3ada6abc1a3057e 0x163c2c8854509e6) (w 0x2b2449681a30b0a 0x355e6ab88b89593 0x199c3fc8da70f29 0x1145d08e410456)))))))) (q (q (q (q (q (q (q (w 0x25742d78d4d0356 0x25d447c86170bfa 0x16143a2870f0346 0x22e446a86cb0dde) (w 0x1bbc2c287451aae 0x17c445c40458d96 0x1164ba804512d2 0x2da3a2cf0b0265)) (q (w 0x91c03881331906 0x311c3c9878f0f3a 0x23e430b8c8f063e 0xafc37d86370b5e) (w 0xcec5e740b78daa 0x2cbc4384d5781c6 0x19846468e969d53 0xbd44fd831d17de))) (q (q (w 0x1ac64788f90c2e 0x3c4c3a2c74500de 0x3ade3c181c2991b 0xcec798c4fb1999) (w 0x25a4646895c9e67 0x1ce44c085f10bfa 0x1fc2646c975129e 0x1f2421d4f358eae)) (q (w 0x11464688b88f93 0x32363048918808b 0x1164ba80451172 0x67c4a78459104d) (w 0x1d144c04f378346 0x246479b84590792 0x25742f889690c12 0x3b8434c88b90bfa)))) (q (q (q (w 0xf264ba86210c46 0x327c19980b30739 0x2dc2a788d5127e 0x140c49684f30b1e) (w 0x2ce2c8850b109a 0x1b0c46a8a53127d 0x2cc4c08d011592 0x142c2a2892d109a)) (q (w 0x16442c784f30a06 0x25a44ae83c9129e 0x18242f885fd1232 0x1a6420d8f371172) (w 0x3b843108623008a 0x1d4a022c6cb12ea 0x1712059cc791e56 0x2b43a9833f005a))) (q (q (w 0x23e409981351906 0x34c24340ad8b5e 0x23e430b8a5d0676 0xf2647c8bd4816f) (w 0x235442682db1c0d 0xf2409780d1019e 0x1ac3a980b7125a 0x189c67480ad00de)) (q (w 0x2de47c86210c2e 0x109c19b8c810b21 0x163426e8a008793 0x1bc03580b28e8b) (w 0x16343a287c1015a 0x16bc0d583c9016e 0x68c4be88f90c2e 0x2ce2fe895c815b))))) (q (q (q (q (w 0x1bc03587510f39 0x17c44b440b7848e 0x260464680b3015a 0x25f439f894f0e62) (w 0x39a449f40ad92ea 0xccc19d836b125a 0x209c03883a30742 0x1c12059c41b08b2)) (q (w 0x2cc4a7859109e6 0x3cdc48c896912ba 0x18242f885fd0836 0x25f445c80ad0d32) (w 0x188c3138975008a 0x32ba022cee10c42 0x8ac3cc40ad85de 0x189c16d8e608167))) (q (q (w 0x143437c47458c42 0xfec32c868e904f 0x294e22a85a292eb 0x2b26426874511a9) (w 0x3bfa646c10d10e1 0x136c37c4d018d86 0x13dc5ec4ee18dae 0x1d6a77fc58d0b1e)) (q (w 0x1ae279bc1070222 0x11c46158f3984ae 0x189c541892d10e2 0x1bea541c6c30c4a) (w 0x213279dc6d9056e 0xb045644f3d8e8a 0x3be46e84f3f8576 0x3b7e2968ede9e83)))) (q (q (q (w 0x3d0e77c8f130639 0x752448c7331121 0x1e1c77689c5009a 0x1c6463e86530f1e) (w 0x8fc12186170e2e 0x22444c08ef9008a 0x3d1e1028a0e9e8b 0x3d0c7a08f45127d)) (q (w 0x1d4a7a1c97d129e 0x393c48c4f45804e 0x17ac2fb879512ba 0x365c4b481d50f0e) (w 0x11447c861716c2 0x38ea7a4c69d1172 0x170c34682050062 0x25743158b7d185a))) (q (q (w 0x2d944b48ed30bae 0x11ac2368f491302 0x1441b1869d0d42 0x128c4e481cf044e) (w 0x7d40898beb094e 0x189430b81ff1136 0x1147a188b911f2 0x266c43841f59ba2)) (q (w 0xba468089811e86 0x226e0fa893f129e 0x2d040808f390509 0x38ee312862708e2) (w 0x3b4e4ae89ff0ba1 0xb0c79cc243062d 0x26041858d009e93 0x7fc0fd89991e97)))))) (q (q (q (q (q (w 0x7d449f8f43129e 0x81c34541f59136 0x215a7a1c68f1137 0x68c2c6831909e6) (w 0x25f40fa86210c4e 0x68c5484f4d9df2 0x266454189809e9f 0x7d47a0893f1df2)) (q (w 0x37456441f59e9a 0x65428c4a8381c6 0x1ef43b187d900e6 0xe5c02583dd0f82) (w 0x27e44e983ff0056 0x2c5c6d789b11c86 0x7d447c86171506 0x2b26089894f12fa))) (q (q (w 0xc6446a81971e79 0xab44c082f51d86 0x14b476f870b0e66 0x18843138ac9125a) (w 0x3bea564c94f12fa 0xf841ee86910626 0x8fc3cb4edf87b2 0x25d465782431e7b)) (q (w 0x1f543ed87910cb2 0x23e430b8edf0a32 0x2a0c0fa8daf008a 0x65c426874511aa) (w 0x26ba4bac94f12fa 0xc479f865918de 0x2bb41388715009a 0x1a7446a8283050a)))) (q (q (q (w 0x121424487450d4a 0x65c5f78975109a 0x11447c861705ea 0x24fc44889811506) (w 0xa0e4a7897d1592 0x2a0c1418f0b025d 0x3aa2141c94f12fa 0x24b4296870b055a)) (q (w 0x24fc44889810506 0x25f431086271592 0x14042c84283929e 0x224611f8a0e8e8b) (w 0x34c070804b0ea5 0x44c4d88ab10266 0x23e430b84651d76 0x1b0c699497583ea))) (q (q (w 0x188c31387070e92 0x1a0431081ff03f6 0xab42c281f50a8a 0x1143658ef90632) (w 0x38444ba893f0346 0xa0c4be80450346 0x12c0248b2292eb 0x1c740fa49af8226)) (q (w 0x316a541c2830e3b 0x1ae448c82571b56 0x1d2427986c315b6 0xc641568ec50e16) (w 0x189431086271df2 0x16140fa85450d02 0x1b2c23881a3008a 0x25d44968a83127e))))) (q (q (q (q (w 0x1d6a141c28312fa 0x3b54144497580a2 0x1b5417a85591ca6 0x119414188f90c2e) (w 0x34c0fa83ff0226 0x185c725497d81c2 0xccc7694a8391f2 0x136c7708ccd0c56)) (q (w 0x189431081ff03f6 0x11414181f51172 0x1d4434f84168c43 0x15a454187e11ca6) (w 0xa0c47c818b12fa 0x7d42328ab107fe 0x189631080e101a6 0x62409dc29b0275))) (q (q (w 0x2fbc130829b8172 0x1dec3b4875b00e6 0x26bc01583970782 0x27e44e98e430a1a) (w 0x2ac41ff862516c6 0x7d447c86170226 0x24fc141862108ca 0x8b463287968c4b)) (q (w 0x1a2c34886d9138a 0x32ec3188e530a1a 0x26bc3ac87530f82 0x44c558813307fe) (w 0x23e430b80d301c2 0x2354310846503ea 0x4ba4bec0450506 0x24fc312897d191a)))) (q (q (q (w 0x1e3c3c3462591aa 0x1440ea825f12fb 0x27ec14482850cb6 0xbd42468ef11a4a) (w 0x11414186170daa 0x3bc4188868e9593 0x2c8e1fd83ff0806 0x1c0462dc3d90d21)) (q (w 0xc46318830f0622 0xab418789ff1785 0x136c77086fd0c56 0x22e40ff81fb0dae) (w 0x27fe022828303ea 0x1bec37c831318b5 0x2a0c3188311138a 0x2c8c42680f713fe))) (q (q (w 0x7d40c581971592 0xc4602282830226 0x17ac48c8e4d12d1 0x3b84315895d0c06) (w 0xa0c0fa88b909be 0x100c5ae484d808a 0x3bcc541896907fe 0x1dd245cc54505e6)) (q (w 0x246618c8bef058a 0x38e41618e6d00e5 0x1f943a8878f0eca 0x25a41d885690fc2) (w 0xbac1788ef31172 0x26bc426891905e6 0x2b240978133004e 0x151447c86170226))))))) (q (q (q (q (q (q (w 0x24b4188828303ea 0xc4649f862511aa 0x18c437c83d90d15 0x1d96134828e8c4b) (w 0xe72188c6cb0622 0x209c507484d87fe 0x188418e823f0d0a 0x11424688f90c2e)) (q (w 0x38ec49646178506 0x19644b486c50c2e 0x323c77c87151a4a 0x1b5402281f50a8a) (w 0xfec42646178506 0x253a413c3330c43 0x3d2c78983110c2e 0xc444a781ff03f6))) (q (q (w 0x12fc4d3892c83f7 0x1d0c4eb84f30b4a 0x7d42a28681057e 0x2354188894f0dde) (w 0x114141870f03f6 0x25f40ea41ff8d96 0x7fe0bf81fe8c2f 0xa0c15f897910e1)) (q (w 0x7fe0ff81fb11aa 0xba415f8f130631 0x23540ff89811a02 0xa0c4a7831103f6) (w 0x7ec79081f483f7 0xc4638e81fa83ff 0x24fc361874b0e45 0x189c0ff89810622)))) (q (q (q (w 0x7d42a286810c46 0xa0c0fd85850dde 0x1e5a022c6cb008a 0x26ca0fac2f905de) (w 0x320c58b41fb96ea 0xa0e2328e5283ff 0x2d02177c6dd1365 0x1a6c2ed43118d8a)) (q (w 0x189e3298b610c47 0x23d2365c3fd141d 0x154438ec11b1392 0x21c62a38a0e909b) (w 0x1d4a45cc50719f9 0x74c5b848d5823a 0x89c11685da91f3 0x24b619d89ee9233))) (q (q (w 0x24fe51a86a514fd 0x1a3a4a7c0e90ea5 0x2ec24aec40307f6 0x1ccc5e84969833e) (w 0x26061ba84a492fb 0x33324e4cf370eb6 0x1cfc51749ef89b6 0xd04640848293ff)) (q (w 0x1cfc29a8cec94ff 0x2b2620089f29507 0x14620ffc37503fd 0x14623ecc7bd0fb2) (w 0x3acc42d45198772 0x2c8e27d87a2962f 0x1eec1e08f3306f1 0x2dd6518885a96e3))))) (q (q (q (q (w 0x14d45e1ca051182 0x1d6c5b84c6585b6 0x323631b86fa96e3 0xd140cf89af0e9d) (w 0x390c6d783dd0676 0x1de424284871362 0x26742328ab107fe 0xbc45f1474f8226)) (q (w 0x22fc52f8e6b19db 0x22c43538c6504be 0xf0475d84db09c2 0xdd44e48a7f0ea6) (w 0x2ac41ff87790b5e 0x384089899d08ca 0x1d3c06e883701a6 0x319445f4cfd916e))) (q (q (w 0x384c1e088b118ce 0x1d6c73e8a6b09b6 0x119455883ff0ef2 0x34c0708113133a) (w 0x22dc3a780dd106e 0x39fc42d474f99fa 0x22dc67e874f06da 0x44c558899d07fe)) (q (w 0x384a3a7c4650ef2 0x16242a6812f1e6e 0xa6a632c465090a 0x1cc5f78261032a) (w 0xf043bd87690eb6 0xf7419d8345135e 0x121c4d88e431b5e 0x119455883ff090a)))) (q (q (q (w 0x36d214dc113133a 0x25944ab89870e7e 0x340636c86fa99fb 0x1a9a699c68b12e5) (w 0xbd438a4dab8baa 0xac1cb8d869b6b 0xac1cb8a649c77 0x2996252813107fe)) (q (w 0x31942c4802b0269 0x31962328487090a 0xf744ce8daf14c9 0x29962328485090e) (w 0x22dc4538e43966a 0x326c2c84ea98e9e 0x39ec2eb82889937 0x1f842b482f51d8b))) (q (q (w 0x3b4e1ff87511cfa 0x22ec76ac2450d21 0xf5c1ef85fb00e6 0x1d4471d88ab0ec2) (w 0x216c745804b072e 0x3843a788b3114e 0x2cd42528ea901a6 0x28cc2b4474f88ca)) (q (w 0x1d6c02580511d16 0x229c3de83c10fca 0x136c25283ff116e 0x22fc16d8bc28f7b) (w 0x120c27987bd0a1a 0x34c07088b10e9e 0x267475480dd106e 0x16423a7c465166a)))))) (q (q (q (q (q (w 0x384c64d47bd87ae 0x4cc025875b0782 0x229c3a781a30a8e 0x3aa406980e1116e) (w 0x267423284a507fe 0xa0c1e0474f966a 0x28ce2ac855f0daa 0x2f0e15d81bd04e9)) (q (w 0x38c45b88a70535 0x229c721874f114a 0x326e45280e3116e 0xb0c646474f8e9e) (w 0x38f639c8e3c991b 0x233c46b873313cd 0x34024f3c8db11ba 0xd947514e438566))) (q (q (w 0x18a46524ea9867a 0x3a8a652c70d18f6 0x39607284fd0a1e 0x329276fc7c90745) (w 0x261c67e82db0e7e 0x1a9a652c95710aa 0x1a2a67ec61f0c3a 0x308a779c3f90802)) (q (w 0x196c38c4c238dba 0x3c2e1f0863c9df3 0x3c4e28684fb0f81 0x3c864a48535108d) (w 0x1e4a15bc2b71e51 0x1462794c2ed05ee 0xf746c345198762 0x25426c3c485090e)))) (q (q (q (w 0x2eaa79fc7330e62 0x18fc50682ad1e3a 0xcd41b68ea8941b 0x1f641f08c5a9d53) (w 0x2e262dc95d09b6 0x158443440b9822e 0x3927a0c54d1e3b 0x19d471140d581aa)) (q (w 0x45c5f640e58d82 0x3d2e01383a297db 0x220a100c0450401 0x11416e4883808a) (w 0x2b560228ad485bb 0x52530c04514c1 0x11400d4015808a 0x7e022801e8037))) (q (q (w 0x336a47dc04511f5 0x1146724cdb808a 0x338e0228ce299cb 0x375a65cc0451971) (w 0x1146e24dd7808a 0x1160228e869b8b 0x225a743cc3b12f5 0x3d36449889d0bca)) (q (w 0x202a620c6d91881 0xbc43cb4f51802a 0x35606a84869ea7 0x1c2c1f98ead0c95) (w 0xb6c370816f196e 0x7c00d880687e7 0x27241e04ead802a 0x120c62480d30682))))) (q (q (q (q (w 0x39fc2328d4f090a 0x276623289d914d6 0x121273fc0e310b9 0x27627aac8dd01c6) (w 0x96420b49d98ab6 0x3d427accd271eaf 0x3d6e00f8f518036 0x23127aec3331189)) (q (w 0x7c3f348c5855a 0x98c5ce4f5f802a 0x11947ac4f618d5a 0x1d4c08e8c629eb3) (w 0x3d8e1788bed063a 0x3d8c6218da90f2d 0x3d9615f87009ec7 0xa0c380830f1389))) (q (q (w 0x1d6c02584a4938b 0x34c79b81331ecf 0x15341e084650346 0x120c0178c490a8e) (w 0xf7c4e24c4988ca 0x9ba4e2c4650906 0xf5c5774f698d3e 0x274c23284831892)) (q (w 0x4347b38e8a95df 0xf04624c46501a6 0x39f27b3c0051c96 0x26bc1cb8a5f19da) (w 0x12947358c430906 0x3c0c3cb4f6b88ca 0x25a412282f1063e 0x1a9c304825f130a)))) (q (q (q (w 0x39f43af85af00e6 0x1d343ac8e3b123e 0x44c09989af072e 0x33b43c9475f9562) (w 0x90c317869099db 0x1d4c21b825f19da 0x16bc0ff87cf0d4e 0x18244b789851392)) (q (w 0x16dc535872b0bee 0x34c3af819f0226 0x119424189d3005e 0x17543cc832883ff) (w 0x394435382f10b72 0x12922dcc0b117da 0x46c5888bed12ea 0x1d7e72583c105e6))) (q (q (w 0x27143f187df1ec5 0x1a7c47a81130ad2 0xed41d8802f0506 0x2ac2141c4650906) (w 0x1f7e23287cf87fe 0x2dc431c83950d1d 0x2f8c3f9822b1cfa 0xa24028875314be)) (q (w 0x3dac099830f0626 0x39ac08984a50b72 0x1d7c2708ee11646 0xbc0028aef0fbe) (w 0x310c4e984650906 0x274c0028aef0506 0xdac2f5896e8507 0x7fc4b18603123e)))))))))) (q (q (q (q (q (w 0xbc0028f6709c2 0xffc4e98aef0906 0x119414188bf1562 0x258c301891e83ff) (w 0x22fc0ff8341066a 0x7fe23284830506 0x1e5a141c5d503a9 0x20da1cac2af0576)) (q (w 0x38c46645b9858a 0x25d67b486fc8bab 0x95c6e149c58b7e 0x297e23285af0d4e) (w 0x297c48885f71295 0x297e3a7884505b6 0x2dc63998a2f1061 0x1d7c4ec84e114be))) (q (q (w 0x7fc3708ab107fe 0x3346a78a6b000a 0x120c1a0848501ba 0x21e23afcaef08ca) (w 0x1d7c55883ff13b2 0x67c406475f88ca 0x27663018910901b 0x180c4234a5f9292)) (q (w 0x297c3998a2f107e 0x1b8423284831d52 0x16c46394ced83fe 0xdb41b5827d0eb2) (w 0x211452f81cb05b6 0x156c2708b711292 0x33b42328ab10dc2 0x2bbc00281ff1562)))) (q (q (q (w 0x34c06e802f019a 0x156e2328483090a 0x1e2c0ea8e4d1241 0xa1c3ac82f10c06) (w 0x9f412b8417050a 0x215408981cb05b6 0x34c2ad800512ca 0x120c066802f01ba)) (q (w 0x7fc232875f090a 0xdb425244178e9e 0x5400f88608ab7 0x16bc2e245b18036) (w 0x297e07188d68ebf 0x28141568db11cfd 0x2bbc2ea8aa70a6a 0x119420b84851eaa))) (q (q (w 0x194439441ff83fe 0x47608e855a882f 0x38409989af18f1 0x136c00281130ab7) (w 0x153428085890a06 0x146324aef83fe 0x1f7c7254aef95de 0x143426d80050fbf)) (q (w 0x26bc3ad4b7183fe 0x26c40998bf701c2 0xa6c5324c738236 0xa24028875301c2) (w 0x2acc639817317da 0xf043e08c738236 0x1434002856119db 0x2dc65b881ff09b6))))) (q (q (q (w 0x258c18a81cb1dc5 0x1a8c5f18a7f0482 0xbcc47a8e7d04ae 0x4cc41689af00e2) (w 0x2acc232817f034e 0x175c72a42418226 0x2c44624868b1002 0x21dc1208e3d130a)) (q (w 0x121c06680e101a6 0x1f641f083d907ba 0x25544298ab307fe 0x119424d847d16e2) (w 0x136c27985450d8e 0x9063a7800503fe 0x4bc1ff81811c95 0x143c06e8ab30226))) (q (q (w 0x140ff84db0482 0x34c4e486688483 0x121c3e9822501c2 0x1f943f5868b18b6) (w 0x1f642b483d907ba 0x3cfc559862907fe 0x53416d8a170e16 0x7fc26d84f308ca)) (w 0x1d3e37086ef15de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,53330475188253),(5,4990042282019735149658621567631494),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(25,7674638256168252850309),(28,125355601207437),(34,1013429776952729733),(47,9076770979996205637767),(49,1652879341253935148),(50,569512266319569475458969960583),(62,65289853509024612403519621),(68,544759511306622050728527675525),(70,887303695062114436),(76,8523317296),(86,8523726907),(89,15089936610131060293671),(90,10404368998033204142103),(91,2271810634803806764752605657825289),(92,3210102791484442050579),(99,68010268698602297154412704),(101,959366236768223379),(106,2150165700527083429826656962060294),(114,9408979015306290380975),(117,98531217821736868141146180),(142,47834259333127),(144,1753239),(145,9335065929974743187604),(147,4161241117),(149,9076798003793396162695),(157,10404369016175280226331),(158,69825498415135),(159,9224371956933029240979),(162,9408852908469007302810),(164,9076798002144061571207),(170,102265387180181),(173,1080994217999245484),(176,1031445275377049801),(190,463914747386470468),(213,463924644199129120),(214,32040223829836485148057604),(215,1148557009375518910),(216,4021845115616411033608),(225,1315079681447600132),(226,1315106069726666756),(228,9445872495206566863053),(230,37887460549781589250162963966414004372),(234,1324114368627269638),(236,105014636109975),(237,8449599696438547783828),(239,9445872501803636400285),(246,1806001728584532012),(250,1819524075560099884),(253,4685981961960171290686),(255,4649056940368285327445),(256,102266259734690),(265,102266662445202),(273,1807992606000289103894),(276,1139528917520589001),(279,77380144857966262831538351),(281,8855473099851636269140),(284,131957436235919),(288,42374253981036693518970705267393224789),(307,1144052860663316666),(321,10847131410740076142598),(329,131398552535110),(333,3911164655023249965076),(339,9335178538108174377117),(340,9445881518899099820187),(347,68723436593188),(348,68725651234845),(364,9445872508950931742893),(366,1139514621251829917),(368,138551150149807),(369,138551150149788),(371,68727664902197),(375,572019281995743291),(392,8523409194030192042134),(400,80273342496835),(404,224307217989731),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(419,11953868503918762827780),(420,11953940561512800755716),(421,11953940565911115702276),(429,954875284611965060),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(443,12027664488512367419431),(444,12027736546106405347334),(445,12027736550504854511622),(447,1040445326731427912),(452,74357129229057803783684231),(455,1035941177416278150),(456,1035945575462789254),(458,1819512527668027438),(467,544758000333999643855835906182),(473,9076798003793396162710),(475,121502545084448),(478,77380661308244735987212496),(480,15053020595190753755202),(482,923326993851793540),(484,3726683708984293662752),(485,932334193106534532),(487,12818505781),(488,986377388634980484),(489,119860593524899),(505,631425893006340754539971584148),(518,972894631594926228),(523,1153061707239112815),(537,62129789542417),(538,1139548152262303761),(540,277331515718200808123054522372),(558,1787969188669874185),(567,15052948535398095282194),(582,68727664943149),(596,9335137994716412084412),(602,999917878962077846),(605,1013428127551529110),(627,1130525566757953671),(629,77380587633858428141805723),(630,1148557009375502556),(631,9335174021313602404500),(652,12839492374438441771036),(672,8265136760400524206236),(685,1382790497486574195974958063940025870278901781),(702,139653010940118),(703,1144037465621381325),(704,8412688192242479177875),(728,119860593524766),(730,15436906723),(732,92369446740029),(742,65289853518031261835501716),(743,9445872502353392214173),(746,1008905279020638229),(779,32040297616812779986280454),(784,52232104517700),(785,67627347927078),(786,563017031214809165),(787,572019281996005414),(796,13429734148748914294828),(797,13429788193594314162220),(798,13429788191944442740780),(805,1080994217999302828),(806,1135039063399170220),(807,1135037413527748780),(818,13503521126143398363182),(819,13503584177088541343790),(820,13503584176538181550126),(829,1144046262788341934),(830,1080995317645164718),(831,1144046262788145326),(833,8523235350),(841,409631),(869,2251609936497483573855380341899308),(879,14905536733288342437946),(885,9076816018191502762162),(886,12081062043),(895,13503584177088541343783),(897,77077913344508114605703313),(909,9482775003198496850098),(910,6308945951),(916,1153061708313116862),(917,9298185943824139460677),(930,436895898468458528),(934,1751936540138848260),(935,347130054766228820215485094113700238344222),(936,1769950938648330244),(937,1787965337157812228),(938,50583239548948),(939,1751958533056086060),(940,1823994134176776196),(941,1842008532686258180),(942,59380406575172),(943,56631627382820),(945,3252489),(946,2031669),(947,9335065929974743187652),(948,3350793),(950,8449455562006669369492),(952,3350799),(953,1067478469435760772),(954,207993875794555023565875363844),(956,712771),(957,3350811),(959,3219749),(960,3252517),(962,3350821),(964,3252519),(966,3350823),(967,1769972931565568044),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,1842030525603495980),(975,2271773491464582780496249394085892),(977,68725651497020),(978,3219773),(979,307041168527758110209454997532),(980,80273342496875),(982,3252549),(983,3318085),(986,3252551),(987,3285319),(988,3318087),(990,436899746557763616),(991,14942340130748496445506),(992,14610298737421724516418),(993,14757823148216879308818),(994,138554573168781),(995,15053110685878018850874),(996,2271892347914856037619194541916176),(998,1148557009039925468),(999,52232641462351),(1000,990910679572709523),(1004,2515281263158786803703400460992540),(1005,3318109),(1007,20937491106743614927114553001228386334),(1011,92368775725188),(1012,1026900988382969956),(1014,900800198816596040),(1015,954843394345042004),(1022,1134987379439861884),(1023,1143994578694602878),(1025,1080944183911415920),(1026,963850593599782998),(1027,1035908187637710950),(1028,1008886589873487968),(1029,810728206269186100),(1030,85771570913308),(1032,657604719426961424),(1035,1148557009039925461),(1036,77380587593325485431103688),(1043,108308271325257),(1049,563009333827764284),(1054,309519165997544756919897989124),(1062,6510272543),(1067,1139548160517701693),(1071,8523259926),(1072,80273342496798),(1080,17614238573116594006839822205619388460),(1087,4094124070),(1089,4422080338314117699579800034803847),(1090,53332488609824),(1092,207993875794555024665588318212),(1096,2292174755704676234238832587186220),(1098,6912622639),(1101,508967236401504301),(1108,1031448572636463213),(1116,563003284902903825),(1122,69219341984068278789578844),(1130,14647106643978392584196),(1136,5838905375),(1138,454900949786730532),(1140,76472860084835697019748486),(1142,2150098844208105591415719610859524),(1144,1117012568181407864),(1146,5838880799),(1148,6912925703),(1149,1148541615004549255),(1151,9445872513899875238061),(1153,1116972980930379896),(1155,77380587633869427754893516),(1157,633901773527669425848832401556),(1164,56631426015279),(1174,454910297179234340),(1183,53332018634781),(1191,119989023840511190087385094),(1198,62128782958640),(1204,7583809553),(1210,563000534983155748),(1212,69823015157791),(1214,9408979023552627589310),(1216,463918595878076423),(1223,4026794015),(1224,4026785821),(1225,463922444504809545),(1226,463924093772251215),(1227,46732801212438),(1228,69827377741886),(1229,69827377741855),(1230,51682885672982),(1231,563009333223923780),(1232,69825297276990),(1233,53332152991775),(1234,46733271146546),(1235,5704745013),(1236,9408812373322977894598),(1237,56629546762262),(1238,8523538485),(1239,5838544903),(1240,5838733332),(1241,572024230469492798),(1242,594282855571058041966338416809),(1243,563012082606874641),(1244,77380661420844622678540462),(1245,1153061708313116883),(1246,2048766033420227578026672261546020),(1247,5839167517),(1248,66498963579883003948712076),(1249,40134322077713),(1250,37782953708079374922121269),(1251,69825297104918),(1252,123616465476733269268643844),(1253,77380587570808037050065044),(1254,4161183766),(1255,47832916992031),(1256,1153061709319864540),(1257,50583374045204),(1258,9408839395470833500310),(1259,69827377725500),(1260,1031447471312339016),(1261,69824827531295),(1262,7969952822025367494789),(1263,1148557009912430812),(1264,71334740735372763992096820),(1265,1153060609405583580),(1266,60480052568134),(1267,557139515239895316574939938868),(1268,77379369779402714337116260),(1269,12950091770787864870978),(1270,1153061709319733436),(1271,52232909922372),(1272,8523368657784919367830),(1273,69827377872990),(1274,572017632124526614),(1275,8302007727800893153481),(1276,47834460618772),(1277,69827377872958),(1278,1153061709319864508),(1279,9335178533710127866013),(1280,8523825246),(1281,8523849822),(1282,1148557008301686972),(1283,3557064724),(1284,8117540287063462060180),(1285,626473224678613065226743316512),(1286,633901773564567414845756317716),(1287,262470492037476332793191841836),(1288,7933005284632488460420),(1289,1013430876867567764),(1290,55529901023268),(1291,9445872513898734067869),(1292,572019281996005438),(1293,9335025395928627650708),(1294,9445872508950931939516),(1295,9445872508949925167261),(1296,7969952819276588228755),(1297,66498779274588898083504276),(1298,69825297342526),(1299,9335052421375286984858),(1300,77380587521269540660576461),(1301,46733808001044),(1302,1148557008301629628),(1303,9445872513899069612189),(1304,8523538463),(1305,1010197460063806521014512951362),(1306,46732801359901),(1307,3557007380),(1308,4026966036),(1309,563012082607030332),(1310,434205),(1311,9076816019291618558130),(1312,7969952819276588228756),(1313,8523235366),(1314,69827377725493),(1315,62126433763345),(1316,508960090515644448),(1317,4685981954812271992864),(1318,68725651447861),(1319,13540387581146570522690),(1320,2271904730338006202848682145497134),(1321,68010268698602296885641361),(1322,69822209851423),(1323,69825498316831),(1324,4161183782),(1325,9445881522749001547998),(1326,262468981064678267941168398340),(1327,1080962874132307989),(1328,1139514621721690274),(1329,959382182504931349),(1330,32040223960462316294815764),(1331,4612194984565687156772),(1332,77379554490087314904318097),(1333,454914145604223049),(1334,53332488618001),(1335,8523218976),(1336,56628137549862),(1337,62871706505693199774892168),(1338,623989487689483388551901184148),(1339,486444291267928132),(1340,130300517498972),(1341,69827377856604),(1342,9335160511064878760114),(1343,454917444139106381),(1344,69825498677335),(1345,76473450434678256271859860),(1346,53332622934047),(1347,454914145604149268),(1348,8389042196),(1349,8389304373),(1350,508960090381426720),(1351,3557081119),(1352,68723637919776),(1353,5838979110),(1354,1148555905367113890),(1355,68723033899040),(1356,6308945990),(1357,69825498636358),(1358,122604070223934),(1359,47830903545864),(1360,38388007008284184792236081),(1361,139644487065687),(1362,10133700616),(1363,98966516178965),(1364,114905475416096),(1365,563017031214735452),(1366,103912238432348),(1367,8855464086055177527368),(1368,5839142982),(1369,5839167558),(1370,9076816018191838306482),(1371,8412616116498780954676),(1372,56628204453895),(1373,10133700628),(1374,563017029805252677),(1375,5704687652),(1376,1080973873006780508),(1377,1080956276055875657),(1378,436899746289025041),(1379,67623992074260),(1380,572025878461669447),(1381,77380661434359820882550991),(1382,563009333223923732),(1383,68726725247027),(1384,67627213692996),(1385,900789752851865672),(1386,851279847053607069),(1387,68725651431484),(1388,563000536661000252),(1389,62128917282889),(1390,454910296977907782),(1391,1130506872711053460),(1392,12819218605),(1393,9194176532),(1394,16912449559),(1395,436895897662758932),(1396,6510329936),(1397,92367500353631),(1398,46732801359908),(1399,4649056941467998281813),(1400,1148557009912316094),(1401,572013783363952671),(1402,69826571927569),(1403,756674563970703433),(1404,92368641007625),(1405,311327),(1406,69825297104947),(1407,8523137055),(1408,436895898602283028),(1409,436900846605959197),(1410,53332622934045),(1411,572025879736918108),(1412,122602056810528),(1413,2147549191),(1414,136903560437846),(1415,9999482902),(1416,5838782495),(1417,9445881522749001547966),(1418,5704687645),(1419,11275001876),(1420,1121515617717125204),(1421,40134322061317),(1422,972894631594008597),(1423,62128917299273),(1424,8855193813450605797408),(1425,68725584339004),(1426,5839044646),(1427,136903426220116),(1428,29139205685253),(1429,9334867750697129189524),(1430,563000534983155732),(1431,8523317279),(1432,11275083809),(1433,29139205799955),(1434,11275001879),(1435,117659019255878),(1436,66498779337643682792120370),(1437,1144031964371361887),(1438,98962556485665),(1439,98960073457693),(1440,9076811516241478590614),(1441,563017031214342189),(1442,2555846082063747991168796903096350),(1443,1135011022027194523),(1444,1026889442101403678),(1445,68010194893611054185111712),(1446,972895731307806868),(1447,8389001245),(1448,1121519463859748916),(1449,136904231526496),(1450,10805035068),(1451,572025877857533981),(1452,8486403092793753395252),(1453,60480052420678),(1454,495452589698629654),(1455,756683909819342918),(1456,572024230469492830),(1457,562996688168656916),(1458,631419243840446821342454792354),(1459,74357239914028594649227462),(1460,9076811514592278274246),(1461,9076770979995400183955),(1462,56631627227183),(1463,314470321470415540720478142508),(1465,69827377684511),(1466,11275329623),(1467,68915412937760300121620500),(1468,77380144799408473029337248),(1469,77379554476576516559077533),(1470,563017031214735420),(1471,6509953055),(1472,563012082606833700),(1473,463922444504735766),(1474,109408319979558),(1475,7969930299079226622021),(1476,572025877991768095),(1477,8855401035659521876039),(1478,62127306473489),(1479,8781690634858913120422),(1480,1067447680156934276),(1481,8302021240249378193558),(1482,9408852906269715513494),(1483,4685981958109867147281),(1484,9408852906269715611798),(1485,572019282331623472),(1486,9445881522749001416890),(1487,56631627399206),(1488,463926292795432998),(1489,9445872513899338367173),(1490,633902378211998707192077582498),(1491,1135033560404377661),(1492,119989355976491107170304004),(1493,77380587570812985120686244),(1494,122407650373614628820762655),(1495,8855473082259450224692),(1496,62126567981073),(1497,98966516506685),(1498,9408924968811891458255),(1499,13422362687),(1500,42540427933789595742189732397735125202),(1501,8388861981),(1502,2150190453584585924434242635448324),(1503,131400163344446),(1504,9261305965378909757502),(1505,55528894341140),(1506,563009333827960868),(1507,454914145604149277),(1508,508960089106317320),(1509,53332018757661),(1510,1080994217999302821),(1511,382843355748802580),(1512,9445881522749001416894),(1513,7674638256168252833801),(1514,218257487486980),(1515,69825498669118),(1516,123314603042287727034376258),(1517,9261373529272213880982),(1518,436899197338517535),(1519,9445881521099733065823),(1520,8523595807),(1522,7584178224),(1523,34088216174613),(1524,307042076661112988414421516332),(1525,51682885287958),(1526,5838979091),(1527,507923),(1528,53332421550148),(1529,572010485097603104),(1530,76473450434700800018350225),(1531,46731391918099),(1532,1080994217999442092),(1533,77078171589914098054824056),(1534,5570543638),(1535,2147737620),(1536,1153060607593251003),(1537,609131789255712075314554159166),(1538,69826371133471),(1539,981901280825409620),(1540,9335025395928627847325),(1541,9445872513899875115196),(1542,9408812373322977894601),(1543,9335025395928628043977),(1544,8117540287063797440645),(1545,1823994134915096582),(1546,74356907868128918664896622),(1547,572019281996062790),(1548,8523227183),(1549,1144034165945630846),(1550,8301940153461960220805),(1551,130299712094288),(1552,508960090381459488),(1553,69825297080351),(1554,7584178256),(1555,508966137896763471),(1556,572019282331623504),(1557,4161159199),(1558,563012082607079492),(1559,4503229787095005882048728666259588),(1560,563003285440167968),(1561,16912310332),(1562,4612194980717128228900),(1563,990910679573217301),(1564,4624934147632914851794182187778205),(1565,8389484636),(1566,8117535783463566090397),(1567,56631426162767),(1568,68726054076475),(1569,8389361723),(1570,9408965508355497582782),(1571,69827176046639),(1572,123615875171906912866443268),(1573,69825296998447),(1574,307042983687519092713074475052),(1575,109406776270916),(1576,2271892346101135253292025345753104),(1577,1040453574143418569),(1578,13429788193594314162225),(1579,28110329535436439895031814),(1580,628950012485016626968080138268),(1581,2515298597341762051054508045631516),(1582,9408979023553701462238),(1583,7181475876),(1584,9408979020803647135934),(1585,3288719382),(1586,32040113316027771843526676),(1587,68726255427661),(1588,68726255394893),(1589,56631425687559),(1590,59380540940324),(1591,262473817100029646078455365636),(1592,463924644064911433),(1593,1012754941934175450238558945311),(1594,59380540940356),(1595,55531578957860),(1596,20605184100368234123130393486312914948),(1597,77380587498732848476881044),(1598,8523595835),(1599,3468208588079807848470),(1600,454917444675936324),(1601,56631627014151),(1602,990910129817288852),(1603,12684083232),(1604,12819341344),(1605,572024229395554336),(1606,68727664844845),(1607,69827377455136),(1608,4612140933121606918180),(1609,68723436421151),(1610,53331213451281),(1611,846776247694688277),(1612,1026940575633997924),(1613,98967321501781),(1614,1040449725718405270),(1615,8117535783463230546077),(1616,972895727079120967),(1617,972895730300346391),(1618,42208120860549129477021776694416539676),(1619,55531042119757),(1620,572024229395554366),(1621,3154370577),(1622,7181475908),(1623,69826370846779),(1624,3355754527),(1625,68723033915428),(1626,8301958157414907936913),(1627,1148557009375428796),(1628,65894390187793823386845316),(1629,68725181653069),(1630,2271899778577775274351287710793772),(1631,15053047628335000698926),(1632,69822209974304),(1633,981902380337037398),(1634,14462814868921438027822),(1635,8389091360),(1636,9076798001594171441302),(1637,2576128491365168170659189658861612),(1638,50583642480708),(1639,9076770979996205965462),(1640,454903699236519941),(1641,2147737608),(1642,68916741670855888258367620),(1643,1148557009912176828),(1644,314468809833471633322033012780),(1645,633901773896662832675353378978),(1646,77078097798434753949089938),(1647,9076798002144061571218),(1648,572010485164277791),(1649,8412697195593711812805),(1650,564566552341255224669725327508),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1653,105785658223679725256687646),(1654,2150170653798582344837475743580191),(1655,1121517267924459668),(1656,1148557009912430780),(1657,77078356174433575007592516),(1658,563012082606932016),(1659,8855446076609772716231),(1660,46731391918109),(1661,563003286044188704),(1662,7181320242),(1663,68725987065885),(1664,68726724984891),(1665,9076798001593969074199),(1666,4612194980717128228932),(1667,959366236432547868),(1668,68723637854240),(1669,1080983771162443888),(1670,7859209291242790887558),(1671,69825498177558),(1672,968391031363379333),(1673,68726725247067),(1674,68727060406304),(1675,5132058759699407531524040141357188),(1676,8523595798),(1677,7969952822025031950483),(1678,633902378359595187678180262094),(1679,633902378470248625024578281678),(1680,1117003217701371920),(1681,65289669010057028514799751),(1682,572025879736934462),(1683,15089819494550180372486),(1684,4624924243810295344893577338617988),(1685,66498484090639526938181777),(1686,9445881522748665798861),(1687,14362001431),(1688,15053002578593220976646),(1689,1080924390957080656),(1690,436892599463739424),(1691,1842000837849948164),(1692,32988368994321),(1693,436893149621911583),(1694,1148538315999994054),(1695,75866773703903567129059420),(1696,68725181661213),(1697,92365487071323),(1698,34088014839830),(1699,10773353456489376153604),(1700,56631627210784),(1701,16643981375),(1702,563005485335814217),(1703,55531511914501),(1704,131405062922374),(1705,92365487071319),(1706,436900845800652817),(1707,454910296508039221),(1708,53332622876701),(1709,553999385324347465),(1710,8523317280),(1711,77379554490087314904653984),(1712,572025879736934494),(1713,9335178533710866424028),(1714,9335065929974743072916),(1715,9445872513900143747292),(1716,633901773896658357115890008261),(1717,563012082606833717),(1718,633902378359595177780562157702),(1719,454910296508121096),(1720,563012082607030325),(1721,130298906689604),(1722,508966138030718993),(1723,53332488675359),(1724,508960090381090833),(1725,3800466176181677580310),(1726,4990042280206309504225034221305990),(1727,75264118746180302954217619),(1728,508963389319012425),(1729,572019281996029983),(1730,108313439436965),(1731,2028451434957481487536541967368196),(1732,436899747228942367),(1733,53332153073695),(1734,9076770979996407218326),(1735,815243902068105350),(1736,1121515618656649288),(1737,959366237707739270),(1738,6308946002),(1739,572019281391935567),(1740,307042983687519092713074475045),(1741,2150168177918503742550628840783876),(1742,563003285440069692),(1743,9408879927867479834831),(1744,454917444139032612),(1745,8449622216635707965641),(1746,9445872506202488479932),(1747,563003285842878496),(1748,68725651120160),(1749,4501469469831491633191),(1750,77380144799411771631280288),(1751,52232909922324),(1752,491551),(1753,5704802357),(1754,8523825262),(1755,990910679573217413),(1756,1121518367436087431),(1757,1139534415481462938),(1758,53332018438166),(1759,53332488618013),(1760,563012082338537545),(1761,846776247694729364),(1762,1013429776953188487),(1763,29139205857302),(1764,53329870954518),(1765,6509740052),(1766,9408960992110882447510),(1767,51682885484566),(1768,6308945982),(1769,3221487647),(1770,4161183775),(1771,77380587633858430155210914),(1772,67076786634805),(1773,29139138748438),(1774,17614238560735380151456110419145769004),(1775,2080612372),(1776,32988570296337),(1777,77380144799411771899830473),(1778,68723637747741),(1779,8117540287063193264261),(1780,8389115933),(1781,1121518367436087446),(1782,122601385639958),(1783,1031442526463664276),(1784,490936345016475718),(1785,7248584771),(1786,9445881521099398504670),(1787,53881573187643),(1788,1026932878649892999),(1789,8302025743298712903840),(1790,9445881514501254799550),(1791,9445881516150522241214),(1792,572025879535558743),(1793,131399223705680),(1794,8449581680390569533588),(1795,9335178530960543547549),(1796,8449599694789079015572),(1797,594282856124500891624589729940),(1798,69827176570983),(1799,69827377897575),(1800,508960089911697440),(1801,123314344747336099095494722),(1802,9445746396616225054880),(1803,105181121517887267174752284),(1804,8523259935),(1805,9445872513900143550557),(1806,77380144799410671918325920),(1807,1139534415213011092),(1808,454892702778163205),(1809,9408979023553500029150),(1810,9445746396616225063007),(1811,633901773121827542679561085076),(1812,9335137999112780685444),(1813,633902378359608698477062373582),(1814,81917643235378),(1815,6308946005),(1816,1153060607526084765),(1817,1153060606586691772),(1818,77379554481080115246923921),(1819,5839044627),(1820,56630687899667),(1821,247610980067397176060280905734),(1822,5172628540036744173257554036162720),(1823,495452590436966473),(1824,495452590638293065),(1825,8389492795),(1826,77380144799411771899814089),(1827,54432000286740),(1828,51682885648403),(1829,2555846082366163931527589801771038),(1830,463918595878494230),(1831,508962288800735305),(1832,5838782483),(1833,563017029335531597),(1835,564567156693471053444235296900),(1836,139652338819167),(1837,110016824881920224040419396),(1838,1148557009912447198),(1839,170159961016954809447304334504568998232070),(1840,9335178530961348853917),(1841,9408852905719624155286),(1842,77380144799411770892746909),(1843,62127776063527),(1844,1139534415213011140),(1846,4026900497),(1847,999917878961578119),(1848,18777495625973433720823837405930176548),(1849,8523409192380991725769),(1850,4624924243810295344893577338691719),(1851,69826371051551),(1852,50033618206751),(1853,69826370846742),(1854,252563344724350999821138575364),(1855,98961750999061),(1856,382851053470777349),(1857,2576128491667288936085707345477676),(1858,46733271195701),(1859,16912310364),(1860,2080555016),(1861,5838725128),(1862,53332622811168),(1863,7859069666459330330756),(1864,1080990362929848399),(1865,30830043577577798159613956),(1866,12876304794493026664514),(1867,262463237744553761983627837444),(1868,21763099804354644795244548),(1869,1319590975911280644),(1870,572017631654699070),(1871,508967237542551600),(1872,1008926177124515936),(1873,262470492037476332790507159556),(1874,66801121450496542247518344),(1875,65289853518034010883276933),(1876,2150158273491421285300415744196626),(1877,116558701961237),(1878,1035947774888738918),(1879,2150173130585465956269840052797468),(1880,572024230469533775),(1881,5838725140),(1882,103915929854108),(1883,1819482839713095684),(1884,454896551270432813),(1885,119687567288493311217205314),(1886,13503521126143398363185),(1887,17614096571487847391846150224063021060),(1888,66498890031625530464845957),(1889,5838979125),(1890,572013782290120726),(1891,21104030036374498170841165133007650847),(1892,436895898468089885),(1893,17043906764808),(1894,616563660990074482535658275016),(1895,20771479616327491572077834781940203566),(1896,572018181947047958),(1897,130684215305685465001102418374960080797700),(1898,62129655382033),(1899,463918595744276548),(1900,427876601364209684),(1901,9445881521099197177919),(1902,6308945958),(1903,152464114598858756501397245106032220438536),(1904,68726725271643),(1905,815249400095998013),(1906,7342691439533838475398),(1907,8523620439),(1908,8523218975),(1909,2150170653798360943369593620054020),(1910,69825297104934),(1911,47833453936662),(1912,5839044670),(1913,62129655373895),(1914,9335065929974877429893),(1915,4161142815),(1916,572019281391763503),(1917,46733808074805),(1918,3394583752918373408805),(1919,1010196855158174857030877593632),(1920,1315079681447600149),(1921,55531914371117),(1922,56630687998025),(1923,6510067760),(1924,1842030525804879918),(1925,13429788191944442880044),(1926,2535563670948496279326199804018734),(1927,1319612968828518444),(1928,68726725238869),(1929,119688268305299409180672066),(1930,18777597050402363529304283675741339692),(1931,69827377856572),(1932,454911396825079828),(1933,1035941177416278159),(1934,1008859099465179215),(1935,454910297112125460),(1936,9335079443514820132892),(1937,2292182188181463838263381710028846),(1938,454910297112125493),(1939,17614360195764928003663795611616059396),(1940,1783483730783207455),(1941,2147647507),(1942,572024229798355023),(1943,207994783005536658841307095046),(1944,68725584339012),(1945,563005484866117705),(1946,1643872141999194156),(1947,1842020080779714564),(1948,62126568210477),(1949,68726724976693),(1950,14905478176593219559468),(1951,1157565308946219104),(1952,123151678365775),(1953,62129789599789),(1954,14647012043646870560774),(1955,2150158270771006118243477641109550),(1956,68727060545581),(1957,360328106927628293),(1958,89617714692196),(1959,68725986803765),(1960,8043708269822869651508),(1961,1819512527802286124),(1963,47834259169287),(1964,15089828512195668254741),(1965,981897982156111924),(1966,69219341839917901509337148),(1967,981897982156013702),(1968,9445881522747390468275),(1970,68726725247029),(1972,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c418850f0fbd 0x90400281ff09b6 0x2004334474f95de 0x2c4462482250bae) (w 0x2acc79f868b18b6 0x121c07083d907c2 0x15843ec83dd08ca 0x1f4e0ff86ef09b6)) (q (w 0x1f7e0c582f3190d 0x1b8457787d30e12 0x33b23e9c1ff09e6 0x1d3c2b087d30a1e) (w 0x2bbc0ff84db0482 0xacc18c4241800a 0xf046398e4a8e9f 0x136c281850d1e26))) (q (q (w 0x1f4e55983ff03fe 0x1624280855b18c9 0x2acc1ff811309b6 0x1a8c53f89e68ab7) (w 0x2054179869312d2 0x2a9c3ec81a710ba 0x11940bf89b101ba 0x2acc1ff84db09e6)) (q (w 0x230c3e9855b119a 0x37462d482d83fe 0x156c0cf82451362 0x235c2698455102a) (w 0x20b471e85a50b4e 0x236c2ad88cd0e66 0x1b1c24d847d0fa6 0x230c0ff84f30a8a)))) (q (q (q (w 0xb744f642418482 0x1a4099482d8e66 0xd14025807293cf 0x129409881890676) (w 0x1d8c086812f14ca 0x140c26d8f131c96 0x3c7423284870a1a 0x23ac12082690baa)) (q (w 0x2e253fc1ff0a06 0xc43a98bed0276 0x9647ac8273090e 0x4ee3bd84651eae) (w 0x154463282691cfd 0x2992577c2411b66 0x1f6214dc29b0226 0x121c1ee84db1e82))) (q (q (w 0x376a532c8eb08ca 0x29944348b11821a 0x9a40ff8aef0baa 0x121a532ca7f0482) (w 0x15a41ee87eb1a4e 0x1f5a53fc4db1c96 0x29fc28c87dd0276 0x4ee2328f5709b6)) (q (w 0x1a9a28cc0050fa5 0x1d443e387870506 0x121c07480d71eb2 0x129418182fd07ba) (w 0x46c4e787d9050e 0x136c28c813b0ac2 0x3d5c532858503fe 0x904002825908ca))))) (q (q (q (q (w 0x1a9c2de81c48277 0x1d6c3a687c70efa 0xad40a782c70172 0x281c13884870062) (w 0x1409d80e70a22 0x11941208f5704b2 0x1e9a05cc1ff09b6 0x21e447a8db104be)) (q (w 0x3294348824318c6 0x1f6446e83e107b2 0x33424080dd01c6 0x2acc08983ff0536) (w 0x7fc26d84f30ab6 0x2e428c898d1212 0x7c00d80208173 0x2db418d413b802a))) (q (q (w 0xd9475480d4829f 0x361a06ac4fd08ca 0xaec75c41ff8062 0x254479f8d668483) (w 0x2e471742838dc2 0xa6e78984828173 0x215215ac01b1ebd 0x8fc18e42c78a0a)) (q (w 0x158c42d42fd85e2 0x156e11381d48a33 0x316a3e3ce5117da 0x199424180d50486) (w 0x2004519834306f2 0x1e543a8878f0f72 0x7543c3878b0f1a 0x175c115825f00a2)))) (q (q (q (w 0x129473d82850512 0xcf475f40d588ca 0x121c2148f4a8fa7 0x20041a183790cca) (w 0x1e343ca87510f72 0x8ac0ea87870f16 0x3bb436d84010bae 0xbd450081170e32)) (q (w 0x267423284a1009e 0x3843ad43438172 0x80c18f47dd81a6 0x15642a780d49467) (w 0xbd45f687790abe 0x1c5205cc1130172 0xc941a140d58cb6 0x2e623280b90942))) (q (q (w 0xc5a1a1c1f513f5 0x169a532c7151d7a 0x1a3253fc73f0882 0x8240e24aef8cb6) (w 0x2f8e1ec839c96e3 0x259c19d85eb12b5 0x22dc30e861b1c7e 0x1db44ad4c498172)) (q (w 0x1db60668481195a 0x31244d7802b1da5 0x1db424381311d66 0x1bec37c82ad0a06) (w 0x44c47b83bf0c32 0x95c45b88d31566 0x119430f86a704c2 0x256a3b6c0b90c3a)))))) (q (q (q (q (q (w 0x31260dd81cb18be 0x37413e82db1095 0x3acc4374c5b819a 0x95c3b6897b18b6) (w 0x1874232861f0d4e 0x2e445b88d31892 0x11946ec476d9c5e 0x1db405c861d0c3e)) (q (w 0x1db606e88508173 0x2172624c55110e9 0x61c42e4c5b96e6 0x318e1ee87d8830f) (w 0x21724f6c72f13d9 0x148c4784c659aee 0x16a42d28e650882 0x44c4e14c738e72))) (q (q (w 0x14cc4784ca58316 0x31cc2d585750ade 0x31ce0d3873908b2 0x2b123e7c7cf1c95) (w 0x1db45b14ac5834a 0x16aa676c85108ca 0x26726c3c73f08b2 0x11945354dd98a9e)) (q (w 0x38f61998ad89bb7 0xc6a6b3c73f1acd 0x2b44555431b848a 0x160e2c185a09cab) (w 0x39ae66b864b19e1 0x2e065c084811789 0x1c524fcc0dd13f1 0x276c4344e7f8d3e)))) (q (q (q (w 0x13ec3e7899c9d53 0x3ae608984650a1a 0x34c23289c91c25 0xdc42534ebf81c2) (w 0x7442ed4ed38a9a 0x18c476746578cae 0x148c299801e9d9f 0x115476a88149e3b)) (q (w 0x39c634d8e709e83 0xa2c4edc9db10e9 0x329443a4f4b8172 0x24742698c731056) (w 0x262c4a9849b08fa 0xa2c30480b919da 0x182419d891c98e7 0x1b844ff885113f2))) (q (q (w 0x254c4b08c731312 0x27fe05c828b1316 0x2eb43c181c31701 0x26745c0c0e10c56) (w 0x44c75c8db10586 0x62c0974bad8a1a 0x2eb471787cf18e7 0x13ec286811308ca)) (q (w 0x1f3e77087ce975b 0x1f3c6d882c31701 0xa123e7c62b08ca 0x352c3158113159e) (w 0x2e41458005175a 0x1a441fe868c9703 0x28bc4df8850975b 0x2e044c486e10e66))))) (q (q (q (q (w 0x3d2c4c589ff1306 0xa2c05c896112a6 0x267405c8c4893ff 0x27fe14589ff0226) (w 0x26c25c0c6031239 0x3acc43a4c4982fe 0x3ae6015848699db 0x2e478285eb12d9)) (q (w 0x62c43a4f058516 0xa2c7828b809e97 0x276c4c54b818172 0xb6c29a8a0513b7) (w 0x2e044ff4f058eda 0xf041b28ab093ff 0x1434232811d0fba 0x62c42e4b8189f6))) (q (q (w 0x235c5b987ce9eab 0x13cc2d0845310ba 0x2e0446384d10a1a 0x151405c88d9119a) (w 0x1cdc62d88dc8f9f 0x2e446c88cd0f9e 0x3a4a3e7c9ff000a 0x1f3c4ce4b818092)) (q (w 0x3d5409747cf8226 0x27fc46781130f9e 0x267630588c68f9f 0x27fc62dc8d91bb6) (w 0x27fc46787cf0172 0x3b5c2fa88d08f9f 0x136c31087d907b2 0x27fc06e88d9000a)))) (q (q (q (w 0x38bc4ce84810172 0x2e44ff88d90f9e 0x1f3c5bb899c8f9f 0x1f3e05c89ff11b2) (w 0x233c3e780b918b5 0xbcc42e47cf93fe 0x1c40cf813296ef 0x376e652885c98b7)) (q (w 0x27fc46c86010f9d 0x3b4c75f47cf8172 0x142fa88d1025e 0x236408987cf0346) (w 0x1f3c63280b913fe 0x1b0471147cf93fe 0x15d447849ff8ce6 0x3c747a84c658ade))) (q (q (w 0x1c41d04ebf8a46 0x1c0c20d88151da7 0x1c440a4f518b4e 0x3d5e0bf81a70266) (w 0x3d6629085311eb5 0x18ac19d8ad116f9 0x3d9424082709ebf 0x96431582bf1ad6)) (q (w 0xafc56382e69ec7 0x2bbe11f8aee958f 0x1f3a7b3c06b0261 0x38c6764f6b9516) (w 0x3dbe47088749edb 0x35e27b8c031179d 0x3acc43b4d79834a 0x19645074f7381c6))))))) (q (q (q (q (q (q (w 0x143427d8a0e9eeb 0x16f62de84869eef 0x18e2754cea912ad 0x1d4c7944f359e6a) (w 0x3de60cf8a469e53 0x3db63e780b91ed9 0x4b27bdc44d0b55 0x13446d6412d80e2)) (q (w 0x3df60c589969b5b 0x3dae3e78f6b1ee5 0x3dce30385f512d5 0xdd61ba83711d45) (w 0x9c413982bb0389 0x93c124820084e7 0x1dfe3bf87609eff 0x3e062438c630909))) (q (q (w 0x23c27c1c1970269 0x35d27c2c5210a62 0x196474e4d75848a 0x3d4e1758f529d3b) (w 0x2862416c5351059 0x7fc13a4f8785f6 0xa413a41ff979e 0x1cf43978ea89f13)) (q (w 0x2a8a754cf6b1eda 0x3dac7b68ea90e5e 0x10c621883a09547 0x1f62551caa31c5d) (w 0x26b43e74ea98852 0x44c7be88789f17 0x1aec1e78bd09f1b 0x3e2c71785451f1a)))) (q (q (q (w 0x2a8c7b68f6b0f9e 0x1c942098bd09547 0x6340974f6b8dc2 0x6b610481ac9edb) (w 0x1f4a28cc5191c5d 0xe456f47d38646 0x196c32c8e708073 0x2b7e61187190e2e)) (q (w 0x7c00a801b0fd9 0x2afc5b889a69c5f 0x39c6321820096e3 0x2c4a7c5c5351409) (w 0x1d641ca4f8d8cfa 0x191c29e87049f1f 0x3e4e1ed8be89f23 0x3e327cac3e9120d))) (q (q (w 0xa7c16f4f8d9ed6 0x3e567ca87049f2f 0xe527ccc7110d1d 0x195478a4f9b847e) (w 0x112c04383f49e2b 0xd3e323834f0a7a 0x2327cec6731375 0x1314739408d8076)) (q (w 0x3bd625f8ef49ce7 0x2b2a62bc3dd18ad 0x1d046d64acb8e66 0x29761938a5c9b5b) (w 0x3b3273cc46b1cf1 0xc9473e4ecd8986 0x38ee1928e3a9cfb 0x3b3a191c32318c5))))) (q (q (q (q (w 0x18647914c638c32 0xdd619283749d9f 0x3c52791c10b1ef9 0x7445384f158c36) (w 0x1f1e00387c694e3 0x38ea0efc5cf03bd 0x186472f45cf8096 0xba42a28dd09c77)) (q (w 0x1cbc37081af1bea 0x3df66bb885a9cbf 0xad27cfc7d3090d 0x3a6c0e14fa18886) (w 0x3e8e79188689d37 0x39c27d2cf2310c5 0xb74384870d0dca 0x3e9e0cb89b09ce3))) (q (q (w 0x2a8c4698f2310dd 0x1c409a4aa3962e 0xa2c5514fa9833e 0x27f2551cced162e) (w 0x65c0974c0b9816 0x3eae031866899db 0x20da7d6c5751abd 0x37644604faf81ba)) (q (w 0x20d26ecc8b10226 0x13cc7be4fb181ba 0x2a8c06e8837142e 0x37643978c9b0dc2) (w 0x7326ecc8b1117a 0x1c3463d86e5042a 0x146446041cd9c62 0x1b841538fae8a33)))) (q (q (q (w 0x37645518c9b0a32 0x3e3414f830a854f 0x73450b45199d6a 0x39820e6c2db0a6a) (w 0x14d4705816f0072 0xe60e6873f05b6 0x1f3a0e6c2a71179 0x2a8c07181cd11a6)) (q (w 0x1b9606e8848854f 0x7360e6828b054d 0x1f3e121823f0f31 0x73464dc84d10e9) (w 0x2a8a6ecc1cd12a6 0xa9c6ec81cd1e0a 0xa9e3638290839b 0x21a2551c56f0569))) (q (q (w 0x2e40e64dd991c2 0x29846008200839b 0x382e3dc83789803 0x1e5a782c10110bd) (w 0x4ba7d9c1f51df2 0xaec7d94107820e 0xbec42d4fb5855e 0x9d40e088ec9f6f)) (q (w 0x4442514bc39786 0x3eee0c5885a9f73 0x3ef629285370569 0x3efe07784751435) (w 0x274201ec03d0931 0x1fba47fc6e111fe 0x4c00c88350a76 0x1cc44ab49d1803a)))))) (q (q (q (q (q (w 0x3e6c18e4fc18e7e 0x3f0e0fa8f9b8632 0x5ba71ac4cb1c69 0x1a427e2c08301ea) (w 0x4ea7e3c20b0406 0x3f2629d85250a6e 0x21027e5c24303e9 0xc727e6c52d0a6a)) (q (w 0x3cf615882c11e7a 0x3f3e15882c10f2d 0x3f2e18c8fcb063d 0x704710833f1429) (w 0x11ac72787c0942b 0xd727e8c4a31752 0xac2e24fd387ca 0x3f2c0f283949fab))) (q (q (w 0x8f47834fc39f86 0x3f2e12d8270847b 0x3a4a7ebc6c7051d 0x3bc4054fd988da) (w 0x3f762fa88749fb7 0x3f627efc443180d 0x37445f584a3060a 0x3f727ecc113000a)) (q (w 0x28cc13a4fdd9d66 0x3f5c7ee4a338576 0x3f766e588cc9faf 0x22aa7ebcfd70519) (w 0x132c0ed4fe18be6 0x3f8e23184a283b7 0x2fd27f2ca3110d1 0x7c1954bf5834e)))) (q (q (q (w 0xd641aa83d30036 0x7c19784969fcf 0xf4c00d801519c6 0x3fae0d183189fd3) (w 0x3fb619283270941 0x2a6a7f7c3d7073d 0x44c5f58fd900a2 0x179c4854fd98a9e)) (q (w 0x3fc62f6873d099a 0x292a7f9c5f3118d 0x3fc44668ff3167a 0x292e06681cd1192) (w 0xa3c52585ed11ad 0x273a525c9ad1fae 0x76c48549cf85d2 0x21a27f9c52d0996))) (q (q (w 0xe5418f4ff58316 0x1d6474c82451956 0x3fe609f801e9fef 0x3fee12c869310d1) (w 0x1a4a7fec5f11181 0x1a4c43a4fff84b2 0x31e2801c2592003 0x163c746804b07f2)) (q (w 0x268c73c8d770266 0x396443c810d031a 0x255c24d897f1212 0x3fc406f8a4b0dde) (w 0x39667eb80cd051e 0x63441f8a49109d 0x6ba802c8310aa2 0x21144189005139e))))) (q (q (q (q (w 0xf0c1e3857a835f 0x40162fa828c939f 0x273c2f385ed120d 0x14ec38482d5173a) (w 0x1b8439785f3035e 0x33424d8ff11cb2 0xa3c35e8fd701b6 0x73447a8864835f)) (q (w 0x6be0d78e5984b2 0x232429687df1409 0x217452588dd039a 0x213446647df835e) (w 0x6be0d7885d0fbe 0x15643efc46b0945 0x39262368e489497 0x2e727ebc509141d))) (q (q (w 0x6742c749cf939e 0x40261228812a00f 0x28dc427500b9176 0x403e15e8318a01b) (w 0x1d9a65fc799197d 0x11cc248501186ba 0x26c280ac5252027 0x118c50d501781b6)) (q (w 0x40660898dc89437 0x371a50dc0cd1435 0x46c253501b821a 0x135280fc36b203b) (w 0x220a810c4930c12 0x11cc35c502380ae 0x40960db81b907a6 0x2b82813c773092d)))) (q (q (q (w 0x3e5c7354ae183de 0x125c05f8212a053 0x1dcc24842138d72 0x1b34815c7051b6e) (w 0x2a62366c6a90d56 0x18144558d5306d6 0x2a6472f88b49533 0x1ac42484a999182)) (q (w 0x125c0668a0c9cbf 0x29fc2098698941b 0x1b04308502d8882 0x14b45da8acb0996) (w 0x14b427688c08c23 0x40c60bf8b0ea05f 0x14b42658e1d0246 0x440789026a067))) (q (q (w 0x15bc0a28e450286 0x205c30882b508e6 0x14b40ef88c11a5a 0x23042968a0505a6) (w 0x1a0437789e88c23 0x26ea4f4c52d0b6e 0x33481084631bda 0x65c089849b025e)) (q (w 0x77c60088450cde 0x408644788ff051e 0x405e0cb90171199 0x97c4de82030f2d) (w 0x1a4c73c83150d46 0x8747e7886905e6 0xfdc0cb894d11d6 0x336c1318dc2862b)))))))) (q (q (q (q (q (q (q (w 0x26bc609831514c2 0x23ac09780cd0266 0x223c08981970dc2 0x149429b8ea0862b) (w 0x272c3208fe8937b 0xf3c3944cdb9032 0x51415082010cde 0x3fa21e7c4730ade)) (q (w 0xab412c83cf1c5a 0xb7c0ac8f509c5b 0x5146fa82a116b2 0x231c7ad84730ade) (w 0x34b450288ff1c5a 0x1d6216fc52d0dc2 0x38b606880df135e 0x129c7fe836b12e1))) (q (q (w 0x3d462a28879021a 0x17c43288e4112e1 0x3c472b4ffd8d32 0x11cc0a281430022) (w 0x409e75988609caf 0x6c00f9035819a 0x34b472b80151fd2 0xb6460081f903be)) (q (w 0x3a4c1434e578a5a 0xccc2e086a30b5e 0x36406789af092e 0x44c0978133019a) (w 0x11cc6b1862901b3 0x242410e852d0dc6 0x3fa64b281df10aa 0x306c320844d1ff9)))) (q (q (q (w 0x248442a81971fd2 0x92c0ef8e5712ca 0x182429682d91802 0x395e1b58ef09837) (w 0x58c1c88df9092d 0x375c11a8f970832 0x1aac360872914fe 0x2b2c33688ff0aea)) (q (w 0xf0c29686e1140a 0x38b43cb4df98882 0x4bc09982f105d6 0x9640898ec30482) (w 0x1c45fa882e9c5b 0x21e45888e8b10aa 0x37e449088dd1ea2 0x26e26fcc52d0936))) (q (q (w 0x228c370866d0aea 0x37e44dcc1f703fa 0x106481183909bf3 0x1ca453f81a9046a) (w 0x11041e683c30aea 0xe4616c8c010ce2 0x3cdc4e484df1751 0x1fe440087fb0f2a)) (q (w 0x279419f83370cce 0x16bc1b585c11c72 0x25fc484892112e2 0x18a42f8839112ca) (w 0x87412586710d32 0xfdc340849b1802 0x77c4dc82d90882 0xe46304852d1bf2))))) (q (q (q (q (w 0x19c62968db72021 0x19dc0eb838b0bc5 0x118c6f68bd08cef 0xba406684970d56) (w 0x26e60898ec31472 0x2e2c2a280e512d5 0x242c55884a30996 0x4bc06c80cd08c6)) (q (w 0x126c4af884f032e 0x44c40b86290a5a 0x366530821d000a 0x3bc45ae82e9082d) (w 0x168253fc113082f 0x3ea5c5c4cb087a 0x65c6e34ba98176 0x40a26e3c11317a3))) (q (q (w 0x371c5a84ded95c2 0x2d4629d88451162 0x19c23b7c76f011d 0x1ac43b34dc78d62) (w 0x369438487730ecf 0x3d4613c80f91bf3 0x28a58bc0cd162d 0x16840d48037082a)) (q (w 0x385434b8773011a 0x336c4e58d650882 0x14b47a8408d8a5a 0x23616c808c882b) (w 0x14b47ca81c91b8d 0x13342968e2685b3 0x1b8c5d190148d2f 0x1c242e587669747)))) (q (q (q (w 0xcba3b3c52d1b4a 0x13343b34cdb87a6 0x27fe2ba89fe9c4f 0x46c47a86a51c99) (w 0x285606f8a148237 0x44c53f8545094d 0x3fa6284859094ff 0x213442d4ffd884e)) (q (w 0x2eac13d8496a023 0x64c0ce883084f7 0x93612682009757 0x2d82811c1991361) (w 0x397c3844b619ab6 0x397e33b801a9ab7 0xc7c18c82431ea5 0x10ae2158fe8a053))) (q (q (w 0xfce29d80f707e5 0x279274ace950a35 0x129281bc65506e2 0x11ac6ca503988da) (w 0x1c4c1168664a077 0x40fe3a687aaa07b 0x41062a384f90b19 0x1efc81482fd1f9d)) (q (w 0x3f461b28fd0a087 0x259a08bc11711a9 0x34ca46ac61b1c82 0x3312699c6190c36) (w 0x39045d087950456 0x3f3c8144cc591aa 0xe74015834a9c83 0x1eb475d434b8742)))))) (q (q (q (q (q (w 0x16441ce83dd0696 0x1d4c08b9038a08b 0xe7419f83371d76 0x410a08bc36b11f2) (w 0xdac53f433f8856 0x1a2c1f08e948857 0x163c1cc84a6a073 0x411e7fe8ebb2087)) (q (w 0x129c1fc84f918f1 0x41262c7858d1d1a 0x412475d842d1fd1 0x1d443b0904700e6) (w 0x3fa601380cf0ea6 0x14ec60489b50931 0x45c82249b581ee 0x385a08bc36b000a))) (q (q (w 0x163c2c684a308d6 0x199c21781169c2f 0x15341b58b5d0c36 0x2d7424e8daa822f) (w 0x45c74c84350cce 0x385c2a685470dbe 0x1d343ac87f90faa 0xbac4d78e930ea2)) (q (w 0xa1c06f80d105e2 0x44c6e58ec30266 0x1c3c00281cd0dde 0x68c80c82590dc2) (w 0x1b7e04e831e822f 0x410c3ba8e9902a2 0x14724858f0b1a 0x21bc7f44151804e)))) (q (q (q (w 0x77a6d5c1330dde 0x217443988310e62 0x26bc42680051b56 0x45c0898dcb0266) (w 0x3a642178c249b57 0x309601380cf1fd2 0x1e3c5ec82431415 0xe4c03987610ed2)) (q (w 0xb6c70389b509aa 0x126c42e886f1062 0x16423b0c6810b0a 0xbac3b04a0ba072) (w 0x1dd47288bef044e 0x151c6d58435184a 0x4cc4d7802702a2 0x73437781131b96))) (q (q (w 0x1b8400290110d8e 0x45e0d18117109a 0x21e20a8c7b90f15 0x45e08b884d1dce) (w 0x1276350849d0bb1 0x1d8659481c11fa9 0x17040dd83331445 0x16bc385862918da)) (q (w 0xa401585c89447 0x36ae00a832e984b 0x1d5a70bc0bd01f5 0x7143be874d11ee) (w 0x88412d825d0222 0x9c40978a3304ea 0xaf406d831f0632 0x23de7c4813484b7))))) (q (q (q (q (w 0x96e15e80db04b6 0x44c53f885f1181 0x229445588b506d6 0x3e2608b88b10e7e) (w 0x3bc27eac1171161 0x22ac7f4c36b05ea 0x1cfc3638611116a 0x40ca7c4cf891faa)) (q (w 0x14b472285451fc6 0x22c47f1c73f0226 0x3d6a7c4cf89022e 0x169c7f3844d141a) (w 0x280411d8545205a 0xbd418c817f0132 0x1b4c39f8da5055a 0x18fc6b186b10dc6))) (q (q (w 0x3f547c4902f0a5a 0x8ec0bf902c941b 0x1cfc17a80990632 0x28344f4827b1fce) (w 0x358c15686b10dc6 0x3f54296873f1b4a 0x216a13dcf890c7e 0x2bcc42d49e9965e)) (q (w 0x22ac1b58a7f1182 0x38fc34d8e0c941b 0x22ec4608e0d8ca6 0x9ec50688ab0e66) (w 0x304c7e74a0d9faa 0x283650688b49c7f 0x9ee13d86c70c19 0x14b413d8b1703b5)))) (q (q (q (w 0x9ee50681171162 0x3932506cb5914fd 0x393c7254bfd97fa 0xa045c18e4d08d6) (w 0x25fc81b8ba105e6 0x2e0e17a89871242 0x127e34d849f0bb1 0x2e8639f83911835)) (q (w 0xc5c10180311d35 0x18a41568c6d18ea 0x306e2968817140a 0x26f44228315202d) (w 0x3f044ab90210a76 0xc5608b89490d8e 0x44c17a8ec51de1 0x3a6e0cb900e9c9f))) (q (q (w 0x3b1608b8fe50629 0x1cfc490888705bd 0x38e450a8bbc85bf 0x96412082df11aa) (w 0x1de439f839104d2 0xb7e13d8ec51fc6 0x221a46aca0d11b9 0x23545d088a30856)) (q (w 0x1cfc7f182eb05be 0x16bc48c827b1d8a 0x23544438ba085bf 0x44c7f18ec317fa) (w 0xb7c13d8ec50e7e 0x233c1e78c9885bf 0x2e846968a0511fe 0xe4416f889312ca))))))) (q (q (q (q (q (q (w 0x9ec762873f0a5a 0xe460378cd085bf 0x1d6216fce4f05bd 0x9c47a980d101be) (w 0x38b412c830f0482 0x253447583cf91f2 0x33b46098e4091ab 0x3dc51148ff832e)) (q (w 0x23fa506c53b05b6 0x211450ac11311f2 0x2354511c8cd141a 0x253447585af1232) (w 0x235608b89570dc2 0x16bc32b8ec31445 0x235408b894d11d6 0x45c4a889570dc2))) (q (q (w 0x1de443783ce91ab 0x283406c43cf85e6 0x261c46b8f3f140a 0x288e2968117113a) (w 0x33f472584e10d4d 0x1d342368e4904c2 0xf5401883470f56 0x241c6368c7506d6)) (q (w 0x205c399862914fe 0x14b42d78117039a 0x29fe81b88f90ef2 0x237450a8a0d10a9) (w 0x1de45118a7f12fe 0x28542658c58941b 0x261c4bf8b8311ba 0xf3c50686b10dc2)))) (q (q (q (w 0x235408b877905e6 0xf3e16f85af1232 0x24246f98629102d 0x24261e78ec28ef3) (w 0x2fbc47c87791835 0x288e0d38a52941b 0x23fc265882f10aa 0x261c4bf892112d2)) (q (w 0x2ff42a281d1141a 0x44c47c8dd10512 0xf3c48487790a5a 0x26e21e7c2df11aa) (w 0x259450282ad0e66 0x1de608b89490a5a 0x3004423821d1429 0xfb43bc88cf03be))) (q (q (w 0x1ccc50282170c96 0x257c4b2852d102e 0x2524477889312b6 0x85e16f8117079e) (w 0x85a12dc19704b5 0xa042ef42179c9e 0x127c50c42df96ba 0x39321e7c6531366)) (q (w 0x21a40868eb31436 0x1b1c24d839309aa 0x45c2db825b108a 0x3fdc2318980893f) (w 0x33406880df092e 0x62c0868eb31d16 0x127c488835110d2 0x14ec4a688eb0506))))) (q (q (q (q (w 0x45c2db825b108a 0x96c7f2895684b7 0x3024422425b822e 0x2ac40e8846311fe) (w 0x23ac08988f9164a 0x13541b58117129a 0x276424d86c70726 0x96c46685fd12a2)) (q (w 0x1bc1cf425b822e 0x180c43142838672 0x1f8414187508673 0x186c20185691c96) (w 0x2d7425382f308d6 0x23e45fe8ab1000a 0xa0e71c836b0226 0x76c490449f822e))) (q (q (w 0x3acc15680cd140a 0x127c19c852d1b62 0x9ec10b8e4f04b6 0xab46d8886c83b7) (w 0x76c4a5852d140a 0x85e0ed8971022e 0x21b212dc99110d9 0x76e0ed82171462)) (q (w 0x76a10bcfd1094d 0x26bc47f427b835e 0x44c4a8813305fa 0x25344758197062a) (w 0x45c7f281171faa 0x1e2c7798e0a862b 0x1dd423687c71562 0x13544d780270726)))) (q (q (q (w 0x18a44da89b10266 0xfcc79f870b02fe 0x126c4ab8fc10dc2 0x76c2e986c7039a) (w 0xb6c29d826911d6 0xc54422811303be 0xce608b8fd504f6 0xce438785f10e91)) (q (w 0x9ec18a884503be 0x3f5408b81db0d8e 0x1c2c5e6827c822f 0x23a472f8a60862b) (w 0x1cfc36386108673 0xfce13d8b75022e 0x185224fcdb110b5 0x1d62308c6c707e6))) (q (q (w 0xc5230acc131636 0x1ad4239834d0672 0x359435586b10d6e 0x21ec265852d0246) (w 0x44c6768830862b 0x2c5c18a43399d66 0x184413d81db07e6 0x17c40ed4315822e)) (q (w 0xab45aa43f3862a 0x28140ef80d88c23 0x14b444e89870e66 0x3661f9827b022e) (w 0x65c33a8edb0631 0x20c4370873314c2 0xb6c156887910b2 0x1dd21f9c2ad1b62)))))) (q (q (q (q (q (w 0x1bc5f782fd11fe 0x3acc179818b135e 0x21e400281131d16 0xfcc502897f1242) (w 0x14b40ed81cd01b2 0x36613d8269022e 0x1e3c40082430cc9 0xab43c3878d0132)) (q (w 0x186c1158dc303aa 0x157c028825704be 0x3bc414482851cf6 0x44c06c82f51a32) (w 0xc5413d81db0ba6 0x33407b833881b3 0xc542fb827b01b2 0x17ac15340d983b6))) (q (q (w 0x22f406cc1db01b2 0x22ec5b088c0822f 0x126c45888b51676 0x91c3ab879a83b7) (w 0xc5639e88bc84f7 0xdac4588a9b1531 0x194424e4339822e 0x129c2a28e5d1c9a)) (q (w 0x45c1b581db0226 0x76e45588b50672 0x133420a808d1215 0x14b414681df022e) (w 0x3640ed831503b6 0x76e08b85ed011b 0x273a18ac4f315b5 0xce6483870905a6)))) (q (q (q (w 0x22ec46086e1062a 0xc560d786bd0936 0x22aa19cc6e10671 0x2340ed8117062a) (w 0x255c5a88338862b 0x1af424d81af062a 0xc560ed808d022e 0x401a19cc1df035d)) (q (w 0x3f8445d8837085e 0x23408b81db0672 0x76e45883150a9e 0x230218aca2515bd) (w 0x44c099433985ea 0x3f6446043f38346 0x174c45583f300de 0x76c458872f011a))) (q (q (w 0x10540d74117822e 0x23439e84cd1fe2 0x1054485408d822e 0x76e719864a822f) (w 0x23606c808d1179 0x12ca1f9c33b1a09 0x169a20ac573098a 0x10bc699449d834e)) (q (w 0x10bc345455f92e6 0x11c425f84b28ccb 0x205e17388d28ef3 0x3b6246ac33b1959) (w 0xbec548417382e6 0x186c2ec48e98316 0x64c4c748ef8c3a 0x2061f180809213))))) (q (q (q (q (w 0x28ea1f1c3df0c71 0xbcc77b49818a16 0x26e63998d1e936b 0x30c15081590285) (w 0x117a4ecc709139f 0x28361e383cd1032 0x28342298da31f29 0x283623985210dc6)) (q (w 0x250250ac33b18e9 0xf1c4834a1b948e 0x36ec50d4a258dc6 0x1b8c38482ad02b2) (w 0x6a422981cd02fe 0x14842d285a108aa 0x294e0fe81429437 0x168422a81a90b49))) (q (q (w 0x56460f870c94ff 0x194c20d85a514fe 0x11544148825105e 0x39cc68f85a108a6) (w 0x115450d881f1b76 0x14842d083cd08a6 0x5c1c74159839a 0xa844e78143096a)) (q (w 0xaf45e7482f8e12 0x38c09a40e781ce 0x207c48788cb00e2 0x16942758dba939f) (w 0x273a275c5210dc6 0x6a450b84eb039a 0x1b8c0ac85a502fe 0x273e29085a108b2)))) (q (q (q (w 0x7344338cf91085 0x1b144ec83b2942f 0x285c6dd882f905e 0x5644e7845f034e) (w 0x168437183c7079a 0x56629085a502fe 0x169437183cd105d 0x13ae2758dbb0a42)) (q (w 0x248c486810d1385 0x20be5068865103a 0x232c27882d302a9 0x1b8c06c84730246) (w 0x263c43242d38a42 0x1c2415682d3139f 0x14842d2817f0dc6 0x2102169c15909d6))) (q (q (w 0x276643289232036 0x48c6db8e1709e1 0xb4c13489d908e6 0x1684371882f034e) (w 0x56429085a502fe 0xa840aa42d389d6 0x1b8c239812309e2 0x180445641558a42)) (q (w 0x1c142d086951f2a 0xb4c38481551262 0x56429085a50dc6 0x20740bf8a4682ab) (w 0x16943718709055a 0x114c22a8a0d125e 0x56429085a102aa 0x4cc68183a082ab))))))))) (q (q (q (q (q (q (q (q (w 0x65c4c7886682b3 0x9740ff42d39086 0x6e435c41ff8d4a 0x62c407425d836e) (w 0x7452944eb833e 0x23240e688ca8d2b 0x276606c88ac905f 0x283606c81cd0fdd)) (q (w 0x740098019111a 0x286e1be84b2942f 0x12fc77a80fb0245 0x7344574a4788e2) (w 0x15c42628a1a94a7 0x2a665e388b29437 0x1c3424386290eb9 0x22aa56fcefb055a))) (q (q (w 0xc2406a4b1795f2 0x13142b88d5e9637 0x342c2f78eac964b 0x294e52988ac96a3) (w 0x2d5666181cd180d 0x1b1425986b50bc5 0x2e0e3618e2296eb 0x2e86202801b071d)) (q (w 0x7c1e9832b1cd1 0x113c0228c070036 0x29a62b88a68978f 0x10525e6c56d02a9) (w 0x1aa45ed4bfd8d86 0x300608f84b497b7 0x1c62603c00f023d 0x4ba604c5530cb2)))) (q (q (q (w 0x170a60dc133004e 0xacc74141bf837e 0x310c3c94c598586 0x15cc4be4c999b52) (w 0x11c637497d8d86 0x33466a7812f026a 0x1c3438586e10e91 0x3f9c29584909a33)) (q (w 0x1ac43698c029abf 0x13dc1e04c038d52 0x11c0158a5c9acb 0x4bc09a8489090a) (w 0x12402585dc9be7 0x3c322eecc830266 0x284a705cad91886 0x12474b4a1381ee))) (q (q (w 0xa2460d813304be 0x385e5f78d45050a 0x38b635686b70965 0x3936196832f0965) (w 0x1ffa727cb2f10c1 0x397e17482f512fa 0x18f63cc87f70c79 0x219209ec2bd0279)) (q (w 0x2f7c2534ec58326 0x3644924b5d96ba 0x6345ff4bdf839a 0x15e42bb8f5a9db3) (w 0x232c06c882e9db7 0x3cfe2fa88a49def 0x16947c4c52307a5 0x201a7e0ce6516f2))))) (q (q (q (q (w 0x6d45c74fd18ca6 0xbcc42c4b8f8372 0x3f662fa87e69fab 0x3e327f0c6010fcd) (w 0x9727f1c6bb0e5e 0x14cc7c44ff188e2 0x3fde5d989d69f13 0xd2a5f1c3dd17c5)) (q (w 0x3aba807c62b0d12 0x1b847f8501787c2 0x27ae4f58566a033 0x39ea5c1c5731705) (w 0x155c42c501b85ea 0x40963739024a043 0x2e3a816c2fb10b1 0x13cc380502f8706))) (q (q (w 0x16fe19985bf0932 0x40620becc3f02f9 0x180c3f350198d86 0x40e623b83d2a067) (w 0x410e2bb857907a5 0x6e40d9863f0ba1 0x411632f89ea8c7f 0x253a063c533018d)) (q (w 0xdbc2ef40d781ae 0xe3c3bc494f83a6 0x4126202838ea08f 0x1212825c3071a49) (w 0x15446e7504d95ae 0x64174811310c2 0x33c26e7c013003a 0x18ac4508fe31912)))) (q (q (q (w 0x1a040d181f70d16 0x4c00e87e9085e 0x19ec1e1864b0032 0x7c430085f50cfa) (w 0x194443d868103ee 0x6e40d988a88c97 0x309e6138a0e9913 0x22043a785070dee)) (q (w 0x136c0d183191132 0x3f8e783823f0486 0x1176097845d0269 0xe5443e827d019a) (w 0x6cc0db87bf0f82 0x413e15688991102 0x40643f48add1115 0x1a2c45183331912))) (q (q (w 0x100c1ff85530c42 0x10bc00c8013003a 0x2e3c7e888a29913 0x282c1b190190ca2) (w 0x14242808be30fde 0x28344028c89209e 0x3c1c11f8fe31142 0xc645248adb09b6)) (q (w 0x220400c8013003a 0x2e3e0d1842f1132 0x178c1c390391a2d 0x6d400c8013003a) (w 0x192c72e41b58372 0x2e3c44f85451146 0x747ec464ba042 0x163a644c0190026)))))) (q (q (q (q (q (w 0x192e0d1842f0c96 0x747e8c28b0fcd 0x22827f1c0190026 0x21f2325c64b1e9e) (w 0x74009864b1fa2 0x3f545c7889f0032 0x21f4683827c8c97 0x341e08f84bc971f)) (q (w 0x3f561e683c72049 0x267e19a8631133d 0x104e817841318a5 0x308c11386db1d9d) (w 0x189c2e087131432 0x12443f483330b5e 0x6342c684f302c2 0x1304440854510c2))) (q (q (w 0x201c32983f708e2 0x7432588870826 0xdf460080190026 0x228c32588870982) (w 0x4c50688052032 0x202a209c019003a 0x1d2448346279472 0xf4c29286e302c2)) (q (w 0x1a0411490190826 0x201432588870b0a 0x740098903141a 0x2cac43e44138032) (w 0x6dc06680e31f62 0x63442c4b2b8366 0x176c1bb85d89803 0x3ec6085886086ef)))) (q (q (q (w 0x4c6008b2b025e 0x104c4458019003a 0x1e643d883468827 0x1c0468085030a0e) (w 0x20cc1108243005e 0x22640d18feb063e 0x104c450862b0c96 0x34060d182fc9803)) (q (w 0x6dc43e8ee31801 0x128a600c0cd0366 0x223479b8ebb9d76 0xd1c26087b10f5a) (w 0x141c19986a10932 0x2f142e485c309e6 0x1fbc44388991102 0x2f1600c801d0026))) (q (q (w 0x22343d681111d75 0x141c62b84c1068e 0x2df438085bf0d3a 0x1fbc5e2826d1066) (w 0x300407180df01a2 0x221c44c88810c56 0x4c20988a10c96 0x2f160668019003a)) (q (w 0xf04600c4f71a25 0x382423189951392 0x18a432683d507e2 0xd4444688070ba2) (w 0x3443f78def0bd2 0x740f880e301be 0x6e40d980190026 0x33445088991102))))) (q (q (q (q (w 0x373c3a58724932b 0x19f470488a30d56 0xf0c1f886d30daa 0x1744314864d0df6) (w 0x7c46f78351111a 0x22842c281f70372 0x6dc13e82ad0bd2 0x3d7456c43f18366)) (q (w 0xab41f8888b0a06 0x224c4ca887d04fa 0x6dc34080cd178a 0x192c44381b90366) (w 0x9c21f8c4131142 0x221a37ac69f0dea 0x4c449864b2066 0x3a624cac019003a))) (q (q (w 0x11c6128d75020a 0x22040d1812f026a 0x22841f889950c56 0x21ea1f8c64b0826) (w 0x192c44383f10c16 0x104e791885887e3 0x201a325c5731681 0x4c00e8c891c1e)) (q (w 0x1a4c42c49958032 0xdac0898b5c9393 0x1fb412e8471111a 0x201c54587ef0c16) (w 0x228c39b86bb1912 0x21ec1f8888f132a 0x265600e80190026 0xafc4ca86d316f9)))) (q (q (q (w 0x744508fe31016 0x2a24cac0190026 0xd6e1ad83ef07ca 0x19343e283e90151) (w 0xd6e0d3835b0ba2 0xab415f82c5171d 0xfa60d98019036e 0x744ca8fe11125)) (q (w 0x389a3e2c0190026 0x1cf408b869704f2 0x58c6fc4117899a 0x242c16c80fb0b56) (w 0x180414649958a5a 0xe4c08b8995171f 0x1cf4009801d0d02 0xfc444784cd0f8a))) (q (q (w 0x36940ed8d5a822f 0x9e431341db8a5a 0x242c06681db055a 0x133408b88870bfe) (w 0x4c00e81f10d02 0x223c3e2873d0032 0x104c445411787e2 0x4c00c880b022e)) (q (w 0x4c00e8fd1003a 0x397c18c41178032 0x223a313c2ad0827 0x283440283f10826) (w 0x7400981171206 0x6401081970032 0x76a209c013003a 0x9f407e84bf0ece))))))) (q (q (q (q (q (q (w 0x7c43408413055a 0xfc444781b3036e 0x45c4818a0d100a 0x76e00c801d0026) (w 0x4143ac8f3d0631 0x4d4023806f1cbe 0x22040b087ed025e 0x240c50688051132)) (q (w 0x6400e8013022e 0xfc4447852d032e 0x2aec8168c028827 0x39a4209815b0e16) (w 0x33407e84bf0a5a 0x6dc0f8868104fa 0x228c50688050366 0x65c08b89030e66))) (q (q (w 0x841f8888f03b6 0x189c009801d0032 0x223c5068805032e 0x8408b890307e2) (w 0x3f6009801d0032 0x3f40f881fd05c9 0x15b428f85a483b7 0xf342b690468827)) (q (w 0x3347d380208c4f 0x76c0d981b704fa 0x1d9e00c801d0026 0x1f160d981b7192d) (w 0x4045cc82f51145 0x12fc238812f1bca 0x3f445083f1111e 0x20140ed87c5032e)))) (q (q (q (w 0x7400c80210ece 0x2b5c5b147678026 0x1d9c4458b638a22 0x22840ed82c50f8a) (w 0x74009802101fa 0x7841ad40fd8032 0x3a620edc29103c6 0x4d408482450056)) (q (w 0x62c5fb812f063e 0xcec24088591102 0xd6e31588330e02 0x21623b3cdb110b1) (w 0x2f1645187c5965e 0x19342798e3d0ba1 0x131422a80c70b46 0x3de440881a703b6))) (q (q (w 0xd6c4498bc50ae6 0x6e40d981f10d02 0x222c07e83f1111e 0x7400981170dde) (w 0x3ea4408435b8032 0xa4430187ed03b6 0x7c4340827d019a 0x223c0dc81b3036e)) (q (w 0x45c37780fd07e2 0xab400c801d0026 0x309474b41db86b6 0x4d417e810f020a) (w 0x7c644c8881025e 0xacc0f8818b10b1 0x30b20f8c62b0586 0x18ac3518acf0902))))) (q (q (q (q (w 0x743f481f11392 0x21820f8c0190026 0x76c0f8464d8316 0x9720edc88b06b6) (w 0xc8a0f8c4770dc6 0x201c1fb89b309ba 0x224c32385eb07a6 0x118c24384851e3e)) (q (w 0xfc444c870b04ba 0x4c3f688a11116 0x2a2191c01d0032 0x78c0f08087089e) (w 0x1c5444b8651036a 0x69c45186d31366 0x2e1a0dac3f1111e 0x1fc24385a3095e))) (q (q (w 0xc8c23184c508aa 0x5340f881b504ba 0x3e2c45185351116 0xfc444781a71142) (w 0x13841fd8f80836b 0x26cc50c868b0d3a 0x1c2c40386290ca6 0x20440da86a90d8a)) (q (w 0x22041488e5f12d2 0x2cac29a814d1132 0x223c4508f8b1146 0x7408b888b07e2) (w 0x228416d80190026 0x284a0dac0fd03b6 0x223c0da81db8a5e 0x1d9a0dac0fd07e2)))) (q (q (q (w 0x1fbc07b827d055a 0x22340d981b70172 0x7408b8903036a 0x3f607e80190026) (w 0x1b5417a8aa10131 0xba432683188133 0x45e00c8013003a 0x1d6423585591f71)) (q (w 0x38c06d80d10a2a 0x21620dac7db01be 0x2c4443041e19462 0x14ac28f83d283e3) (w 0x22847c588348647 0x1d9c15682bf057a 0x7400980fd1016 0xd6e1f8888f0032))) (q (q (w 0x21621f8c4bf1329 0x202c1ad88a31c32 0x6400e801301fa 0x1afc26384b281fb) (w 0x40a41618f5286b7 0x1ea4174897d0ffa 0x384099806b0eb2 0x398c080812f01a6)) (q (w 0x19341978bfd0fda 0xcb42b987790fde 0x11ae19086c301fa 0x1e4c7c582b30ff9) (w 0xc64121823f055a 0x1ac3a9846b063a 0x34c070813b0266 0x1fb43f7812f01ba)))))) (q (q (q (q (q (w 0x398c5fe87790202 0xf4419087a90ae6 0xcbc1e283cb065a 0x4ee361864d01fa) (w 0x3ec419087a91c2d 0x11ae326831d0486 0x11ae23582f310c1 0x39ea257cb0f0931)) (q (w 0x13763298a191946 0x1d62270c50d133d 0x12522acc0d301c2 0x1ed41bb464d8986) (w 0x155c0c68a488ecf 0xd6e2b9835a906b 0x3da24e4c52f0921 0xb265a182c9037a))) (q (q (w 0x70c3be86570ead 0x1242509c0311e06 0x35dc4304aa1899e 0x1bcc1898690959f) (w 0x2c3e2b881488de7 0x1292588c56d0291 0x3cbc09a4b438d3a 0x1ccc0aa4b878266)) (q (w 0x257432c89f2978b 0x318c16686fa97fb 0x1a745354c258f32 0x3443a84c578df2) (w 0x16bc48c814e9913 0x2fb47618774829f 0x1dfc0394919800a 0xe00380030386)))) (q (q (q (w 0x1dfe685801508d5 0x328e2238dc5003e 0x169470a85ab0ade 0x242a685c4d10e6e) (w 0x35a2689c4cd0d2e 0x12644e586b107da 0x24b424149cb8926 0x41430a8e40925b)) (q (w 0x35d628385909ad3 0x173424a4dcf884e 0xf6020803c8b9b 0x106054840b013d) (w 0x1932205c54d094d 0x2924490464d88e2 0x14e429380149bf3 0x1b141c38b669c13))) (q (q (w 0x38661ae849096cf 0x38f6238851f0925 0xc7a72fc52b1ef5 0x2c2a74bc20d040e) (w 0x11d468d4b0b80d6 0xb3431987009a37 0x4444f38246859b 0x1e5c3c787590f3a)) (q (w 0x44618f83190442 0x5a60b48b4702dd 0x26524f3c2c51bc1 0x1cf430385f51afe) (w 0x265677a828f051a 0xeca5a3c41f1d51 0x1d042d04de18ada 0x149c2494ea98882))))) (q (q (q (q (w 0x11d407884929d77 0x2f435484f09e5f 0x11c471e8de10ada 0x3cde1628d5c9c7b) (w 0x3ea79ec26d1f01 0x124c6db8ba91c7a 0x38f623b851f097e 0x3d762818cbb0b21)) (q (w 0x527c0c55710b9 0x3d6a65cccb906fa 0x3e2e271840707ce 0x22927d8c51f1eb5) (w 0x110c7ad4fb98c02 0x14cc0444fd1889e 0x182c4524089878e 0x3e7639b8f9c9fc7))) (q (q (w 0x2d7279fcf3f11a1 0xa34089860b16b2 0x236c39786e10d76 0x6bc46850218ba6) (w 0x37b20d7c8db2042 0x182c303902b0a76 0x236c39786e1051a 0x40867dc84710986)) (q (w 0x3d6c11485372055 0x40845788f6b0aee 0x1aec26184711f72 0x408646d872f0dc2) (w 0x6be81081af1195 0x8dc303882d1bd9 0x20bc43e8b83051a 0x37b65c788db035e)))) (q (q (q (w 0x335a679c2dd19e5 0x7e45ce8edb190e 0x37b446681a305d2 0x1cbc35d81af105e) (w 0x2f2c41c502191b6 0x2adc467887d19e6 0x236c3058b8f1192 0x40846f688cd035e)) (q (w 0x42c6de4ab7914a 0x2adc4be88cd10ba 0x6bc46488db105e 0x3b6c66b82dd1072) (w 0x20bc55b887d15e2 0x231a679c8db035e 0x18a450a8dbd9fc6 0x3ad4468853d13c2))) (q (q (w 0x3b6c66b8cf30cea 0x233c55b8af11626 0x6bc464882f171e 0x1b1c38786bb0e5e) (w 0x1d9c3c941af91b6 0x1d9e0858d0e8a7b 0x2ade46689e190ba 0x2c4e0d789e111b9)) (q (w 0xbd465787a70631 0x33ce749887e971f 0x3352687c00f01f5 0x11347ad4ded9752) (w 0x3bc5d44fe38882 0x3bd44ca8d1307e2 0x2e3a1f8c4c70e7a 0xc74121823f19f2)))))))) (q (q (q (q (q (q (q (w 0xfc4464885d0316 0x181c46b8baf05ea 0x233446d839311a6 0x6bc46e85d31626) (w 0x26564528dbd0b6e 0x235c16c8e2516c1 0x20bc266852d0c0e 0x16dc45289951196)) (q (w 0x36f41c981af11ba 0x2c4c46688db0e7a 0x6bc7dc88ce835f 0x15b47e841af9e7e) (w 0x3d6a417c5a50b56 0x20bc2918a690a66 0x26dc0d7482f834e 0x20e45d98b3e932b))) (q (q (w 0x6bc4ca8815105e 0x16924cacfb9119e 0x2c4e5bc8e651d7e 0x334a59fc6070519) (w 0x2e3e0388b61833e 0x16942d5856d1fc5 0x265459f88d69b7b 0x139c6a8835a932b)) (q (w 0x181c4524b3f8d62 0x2de472f8fb09d7f 0xe7a6dec4bf1b7a 0x5c44f54f3f86de) (w 0x2e6c1018c6c9f63 0x64442e4b9b8c5e 0x3ee63158c748323 0x2952810caab119d)))) (q (q (q (w 0x357c7ad5025831e 0x12dc27486b89abf 0x1ae205fc0bb017e 0x17ac45240c5818a) (w 0x13a625f8ab6896f 0xe3a4eacedb13a9 0x2172815cd3d0256 0x40ce2a2902f9336)) (q (w 0x40e6037806b0ea5 0x233440a8191076d 0x64620d843d087e 0x205408081830259) (w 0x12d44648839154e 0x166429685350886 0x10140c88f8b118e 0x64c2c8412d9dee))) (q (q (w 0x4b446684f30836 0x61c2c8412d90ba 0x14a441c84f30836 0x3d6446683e71eb6) (w 0x13cc554412d825a 0x60e4668b3d119a 0x61e21e8e731eb5 0x6464668d8910b9)) (q (w 0x13cc20d8f5b087a 0x3e2c62988cb07ce 0xedc28f8190876f 0x13cc20d8c531196) (w 0x2cf42c843b79f16 0x61c554c8cd087f 0xedc46480b91196 0x61e1f384f30836))))) (q (q (q (q (w 0x232a1dbcaa50969 0x1c40c483b7153e 0x3e2c2028443102a 0x166442e8187118e) (w 0x2aec1d941878306 0x2e40c088cb0d8a 0x148c4648839154e 0x16640c38f5b0a3e)) (q (w 0xf9c7c5885d0306 0x61e5d989908307 0x13cc1dbc41b087d 0x17642e78134887f) (w 0x1be455586311e2a 0x122434e86a108d2 0xae41668195090a 0x148c4648839154e))) (q (q (w 0x3d6c40a84d90a3e 0x10fc466843d08aa 0xf9c27988c311ae 0x60c468812d11b6) (w 0x205453688cc832b 0x106c0ca845708a6 0xd9c3e9419589e6 0x12241d0846906de)) (q (w 0x23245538071090a 0x36f4589881509b2 0x16642ce84591fc6 0x234c21f88cd0b36) (w 0x23447c584f30836 0x115e0ca88c70306 0xd8c2ec8aa71c8d 0x34f47fb88dc8b9f)))) (q (q (q (w 0xae41668f150b9e 0x148c4648839133e 0x13cc46184d90a3e 0x654463845711ae) (w 0x4b446d818311a2 0xb364dd89a88573 0xb3446e8baf0865 0x3f445d08409102a)) (q (w 0x3e2c2cd82b91eb6 0x231c22b88d707ce 0x237215cc183032a 0x14fc23889a91c1e) (w 0xae422d8cf7079a 0x65422b88d707ce 0x4b446d818311a2 0x4b42cc8aa8825b))) (q (q (w 0x3b4a096c4f30836 0x10f440a88c716b2 0x106c28f8f5b1fa2 0x232c05c88c907ce) (w 0x106c0c88183025a 0x4b609688cb09e6 0x2e5c46885e72041 0x235c40a88c7048a)) (q (w 0x3d6c7f18fd1087a 0x6bc36a83e709e6 0x274a0c1c12d11b2 0x147c29188c9154e) (w 0x60e27981830323 0x13cc2918bb30df9 0x231a0cac1af0daa 0x6547ad843d132a)))))) (q (q (q (q (q (w 0x23641f381831196 0x60e2cc859b025a 0x115446b831b1029 0x6bc5d9859d1b5a) (w 0x1aec272872705d2 0x166c7c5818311ba 0x23642918839032e 0x13cc0c84195825a)) (q (w 0x376c4634191919a 0x3d6c7e8843d102a 0x64646683e70322 0xae620484050599) (w 0x231a18dc3931aa1 0x34f4391831b032a 0xae47ad84e50256 0x237435d81911196))) (q (q (w 0x23342cd85990306 0x4b446c83e71f16 0x11c4259412d887e 0x14fc0c1c6bf0986) (w 0x6461f383cd080a 0x8fc3c987ad0695 0x230c6218f150d1e 0x18cc26c841b11a6)) (q (w 0x23346d188c70c62 0x4b431588cf076e 0x3b320cac8c908e6 0xd0a18dc3cd0ada) (w 0x12fc69e88dd0ca6 0x2d641b388cb0f7e 0x368c463819506c6 0x18c446783b7119a)))) (q (q (q (w 0x234c46186330c56 0x232423984d9025a 0x34f446541958ba6 0x26c21a1c36316b2) (w 0x2d0c023802b1112 0x3b5c1d082c50de6 0x101646187010df2 0x34f44ea80612091)) (q (w 0x11cc1a184051196 0x30a446e85d31192 0xf1c46381950836 0x232c5ac8404887f) (w 0x231c22d843f097e 0xf1c1e688c90836 0x10160ca85d30d02 0x10141db8f411199))) (q (q (w 0xe720cac1950836 0x231c18d88cb16b2 0xede7dc88ce8637 0x116c55083510666) (w 0x11cc1e383cd025a 0x368c1db44058d02 0x174c20d831b025a 0x11cc26690130666)) (q (w 0x3b5218dc405025a 0x115446788150c56 0xede096841b1b46 0xc41e082431a6d) (w 0x31d46a68d810d22 0x233c2d7862b18da 0x136420d88d31186 0x101623983b7118e))))) (q (q (q (q (w 0x38f41a18743105d 0xe7476b88cb097e 0x231c377841b0666 0xf1c34083cd08be) (w 0x174c18d8473076e 0x1ac81f431b9192 0x2f8c1d0834b0056 0x232c5ac8e391dae)) (q (w 0x16dc18d8491097e 0x230c1db88c7080a 0x174c239812d0836 0x217218dc8c9032a) (w 0x3a621a1c41b1b16 0xc41218b870006 0x31b463a86910bba 0x584467862b0b5e))) (q (q (w 0x230c0d183431196 0xe4c464812d0836 0xf1c230809708b6 0x23342858681079a) (w 0x7ea001c1950636 0x2f452341958ca6 0x3e520fdcef71b76 0xf3422d874902c2)) (q (w 0x1c2a18dc6e3078e 0x48c0fd815f183e 0x194c18d84bf1b76 0x11cc096841b11ba) (w 0x236477b86e30d02 0x40541d28d3c82bf 0x3b6c4dc845b0982 0x6bc46c8ef702be)))) (q (q (q (w 0x23242e9800311b6 0xe34083c7079a 0x241c629873308b5 0x4b477b84b71db6) (w 0x1b9c1e383cd1192 0xab47e28bb282bf 0x3d4676883883f7 0x69c0fd431b819a)) (q (w 0x126419988331766 0x40406183d10636 0x117c25f8b411622 0x13c4629862b08b6) (w 0x21f425b8edb119e 0x11cc1e383cd025a 0x7ee37386c10d02 0x25404f80671d15))) (q (q (w 0x3d40b482e10422 0x217400780831f8a 0x1dd4058869282d3 0x434759818b1836) (w 0x5a440580431186 0x53409f81a710ba 0x117c22d86e7025a 0x7ec46583c7079a)) (q (w 0x2344340815f11b6 0x1c6a058c8c90006 0x18ac46785b30dda 0x1c9c39686510d16) (w 0x5a63608de505d2 0x20e40b4818510b9 0x57c46d841b0162 0x13c400188d10d02))))))) (q (q (w 0x4b437388c908e6 0x2c66358ab88007 0x2a120afcedb1be9 0x6342c741698aae) (w 0xa5c34941fb8aae 0x12cc1b185d88423 0xa3a170c4630d42 0xd0e377831b835e)) (q (w 0x15fa1d2c5731371 0x1b0c62e43b78786 0x15145f0885c880b 0x115e72d8486887f) (w 0x101222dcad10e2d 0x1c5a22fc66d0af2 0x10041ce4461a07a 0x12de2a9841d0e26))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,42373645602857115080222735061201092660),(2,67),(4,53330475188253),(5,4990042282019735149658621567631494),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(25,7674638256168252850309),(28,626466576951970530033482834068),(30,990910679572848773),(32,7637744768020833730696),(34,1013429776952729733),(47,9076770979996205637767),(49,1652879341253935148),(50,569512266319569475458969960583),(62,65289853509024612403519621),(64,9887945740058032709636),(68,68009641239055373968752773),(70,9335079439123485098071),(76,69827377897532),(86,8523726907),(88,56631425908743),(89,15089936610131060293671),(90,10404368998033204142103),(91,2271810634803806764752605657825289),(92,8120885333),(95,609134811717862121814629720211),(98,9224480046622016987283),(99,68010268680581851062206621),(101,959366236768223379),(106,572024230469156911),(107,14647097636781151133702),(108,139102516093015),(114,9408979015306290380975),(115,46733808017437),(117,98531217821736868141146180),(126,1335409),(131,47830903455763),(136,18611342091828325623268568281328533508),(139,12819128380),(141,56630687899679),(142,47834259333127),(144,1753239),(145,9335065929974743187604),(147,4161241117),(149,9076798003793396162695),(150,121510062096436),(157,77077323003619972412899441),(158,572010482547023901),(159,9224371956933029240979),(162,9408852908469007302810),(164,9076798002144061571207),(167,463926290983280672),(168,2679079),(170,9445872500154973249752),(172,609133602644441458771784630280),(173,1080994217999245484),(175,5192928283521619269478271419842612),(176,1031445275377049801),(180,69825498677279),(185,52231030431764),(190,463924642991120452),(193,1121518367436087494),(195,810733703222517789),(200,623997043697243934864904429775),(202,572019281995808830),(213,463924644199129120),(214,32040223843353881234153476),(215,136901278269492),(216,4021845115616411033608),(218,8214690355266556165292224770646037),(223,486444291670253573),(225,1315079681447600132),(226,1315106069726666756),(228,9445872495206566863053),(230,16979255381),(234,1324114368627269638),(236,105014636109975),(237,1013428127954018461),(239,1153060607123431581),(240,10939785303),(246,1806001728584532012),(248,5387052824446863056925),(250,1819524075560099884),(253,69825498578975),(255,2028451431934945550567630908325894),(256,102266259734690),(264,4094124063),(265,5071211535724672348083226269925556),(267,2292174759029812583532866251702276),(273,1807992606000289103894),(276,1139528917520589001),(279,77380144857966262831538351),(281,8855473099851636269140),(284,131957436235919),(286,53330475081745),(288,55528894382125),(294,8892168410377017901201),(301,126450682789917),(302,137455463973027),(307,1144052860663316666),(313,10773348928149528936452),(317,33853833920188962826453008),(321,567510184340676681),(329,131398552535110),(333,980486293956976729561779175490),(339,1376377),(340,9445881518899099820187),(346,119860593524904),(347,68723436593188),(348,77380661294731738014687439),(355,9371648620262064889941),(356,563012082606710829),(358,633902377916765230322947842246),(361,117658213859388),(364,5192923328738667936553635034046664),(366,1139514621251829917),(367,495452589698629695),(368,74357129233564145680179283),(369,138551150149788),(371,68727664902197),(375,572019281995743291),(382,7583686688),(392,8523409194030192042134),(394,2576145826152901525248643592126495),(397,12080611380),(400,80273342496835),(401,1013431426489106595),(404,224307217989731),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(412,17047027775),(415,279806488991789446951831076893),(417,16980017204),(419,11953868503918762827780),(420,11953940561512800755716),(421,97926681115946059326627910),(423,9335083938325132976273),(429,9408960997608574828742),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(442,262474421489161483201370275844),(443,98531513046213137300832328),(444,12027736546106405347334),(445,12027736550504854511622),(447,1040445326731427912),(452,74357129229057803783684231),(455,1035941177416278150),(456,55530236723205),(458,1819512527668027438),(466,77078356133924276428005582),(467,544758000333999643855835906182),(473,9076798003793396162710),(475,139653010940109),(478,77380661308244735987212496),(480,15053020595190753755202),(482,923326993851793540),(484,3726683708984293662752),(485,932334193106534532),(487,4685981958110806786071),(488,986377388634980484),(489,119860593524899),(497,13429734148748914237484),(500,117108928127037),(504,5132066196407398642239044331307188),(505,4612194980717128228937),(514,9408979020804720935127),(517,436896997912920086),(518,972894631594926228),(521,77379554476576516559511712),(522,77078097811945002739769542),(523,77380661294669607016644630),(533,1153061699252314185),(536,436889300727111688),(537,62129789542417),(538,1139548152262303761),(540,277331515718200808123054522372),(543,122607627132980),(555,901257829432690476438627319828),(557,4685959439013628117054),(558,1787969188669947924),(559,1148557009375387855),(560,110621398517234025747955790),(565,80273342496881),(567,15052948535398095282194),(582,68727664943149),(590,77379554490089513994657937),(591,1376316),(596,9335137994716412084412),(599,8117540287062856695830),(602,999917878962077846),(603,4686022487208381456452),(605,1013428127551529110),(622,65289927250924223333195838),(624,563012081533165641),(627,1130525566757953671),(628,8006855319019899052084),(629,1179681),(630,1148557009375502556),(631,9335174021313602404500),(652,5192928284428498142170622373298332),(670,18279035132505850278052481566780014636),(672,8265136760400524206236),(684,1824004582758588422),(685,1324114369768120326),(687,131948576776265),(702,139653010940118),(704,8412688192242479177875),(705,5192925800084979504328948749828302),(728,119860593524766),(730,15436906723),(732,92369446740029),(734,3726688205987186515988),(735,534854477731978009061391564837),(742,7969952822025300254868),(746,1008905279020638229),(750,463926293533294599),(776,12684894270),(778,122406432757871135072337926),(779,32040297616812779986280454),(784,52232104517700),(785,67627347927078),(786,563017031214809165),(787,609136020865056176127402901638),(796,13429734148748914294828),(797,13429788193594314162220),(798,307042076882518952194490089516),(799,1139543212245418147),(805,9408947486809692741782),(806,1121514519011033236),(807,1135037413527748780),(811,62129319985199),(818,508967238280945737),(819,13503584177088541343790),(820,13503584176538181550126),(824,626466576952128180762808254664),(827,9076838540037728886919),(829,1144046262788341934),(830,1080995317645164718),(831,1144046262788145326),(833,8523235350),(841,409631),(842,10940022939),(843,77380587629359780612186260),(869,2251609936497483573855380341899308),(870,633901773859796389218060247240),(879,364824557313466377),(882,1035913683047981077),(885,9076816018191502762162),(890,563017579627978772),(895,13503584177088541343783),(897,77077913344508114605703313),(910,6308945951),(916,1153061708313116862),(917,9298185943824139460677),(930,436895898468458528),(934,1751936540138848260),(935,68723637968928),(936,1769950938648330244),(937,1787965337157812228),(938,50583239548948),(939,1751958533056086060),(940,1823994134176776196),(941,1842008532686258180),(942,59380406575172),(943,56631627382820),(944,454917441991213061),(945,3252489),(946,2031669),(947,8523620383),(948,3350793),(950,1116978477548609557),(951,14610172612438741082118),(952,3350799),(953,1067478469435760772),(954,207993875794555023565875363844),(956,9076811516241478590662),(957,3350811),(959,8855419053362740609158),(960,3252517),(962,3350821),(964,3252519),(966,3350823),(967,1769972931565568044),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,1842030525603495980),(975,2271773491464582780496249394085892),(977,68725651497020),(978,3219773),(979,307041168527758110209454997532),(980,80273342496875),(982,3252549),(983,3318085),(986,3252551),(987,3285319),(988,3318087),(990,436899746557763616),(991,14942340130748496445506),(992,14610298737421724516418),(993,14757823148216879308818),(994,10939785276),(995,161635055099923),(996,2271892347914856037619194541916176),(998,1148557009039925468),(999,1842034377115516977),(1000,990910679572709523),(1001,262470492295739760873408970758),(1004,2515281263158786803703400460992540),(1005,3318109),(1006,1842018981268070406),(1007,51683154124822),(1011,92368775725188),(1012,1026900988382969956),(1014,900800198816596040),(1015,954843394345042004),(1022,1134987379439861884),(1023,1143994578694602878),(1025,1080944183911415920),(1026,963850593599782998),(1027,1035908187637710950),(1028,1008886589873487968),(1029,810728206269186100),(1030,85771570913308),(1032,657604719426961424),(1035,810716660591591531),(1036,77380587593325485431103688),(1043,108308271325257),(1046,9408979012004332454045),(1049,563009333827764284),(1050,572019281593180191),(1054,309519165997544756919897989124),(1062,6510272543),(1067,1139548160517701693),(1071,8523259926),(1072,80273342496798),(1080,17614238573116594006839822205619388460),(1087,4094124070),(1089,4422080338314117699579800034803847),(1090,53332488609824),(1096,2292174755704676234238832587186220),(1098,6912622639),(1101,508967236401504301),(1108,1031448572636463213),(1116,563003284902903825),(1122,69219341984068278789578844),(1130,58830650777673),(1136,5838905375),(1138,454900949786730532),(1140,69827377405983),(1142,2150098844208105591415719610859524),(1143,7181492294),(1144,1117012568181407864),(1146,5838880799),(1147,270245116848013317),(1148,6912925703),(1149,1148541615004549255),(1151,34156065411119766730620934),(1153,1116972980930379896),(1156,6510051359),(1157,633901773527669425848832401556),(1164,26297235908861139223625732),(1174,3726656680789191196708),(1183,53332018634781),(1191,60480052338695),(1198,62128782958640),(1204,7583809553),(1210,563000534983155748),(1212,69823015157791),(1214,1148557008301646014),(1216,4612194980717128024093),(1223,4026794015),(1224,4026785821),(1225,463922444504809545),(1226,633900564048393440312867495988),(1227,46732801212438),(1228,69827377741886),(1229,69827377741855),(1230,1121495274603741236),(1232,69825297276990),(1233,53332152991775),(1234,46733271146546),(1235,5704745013),(1236,9408812373322977894598),(1237,56629546762262),(1238,8523538485),(1239,5838544903),(1240,5838733332),(1241,572024230469492798),(1242,393247),(1243,563012082606874641),(1245,1153061708313116883),(1246,9335061429123894853728),(1247,5839167517),(1248,66498963579883003948712076),(1249,40134322077713),(1250,37782953708079374922121269),(1251,69825297104918),(1252,8302007727800893079709),(1253,77380587588822435559547028),(1254,4161183766),(1255,116553870180384),(1256,1139532212699037724),(1259,69827377725500),(1260,1139503072822354004),(1261,1144050652847726677),(1262,7969952822025367494789),(1263,1148557009912430812),(1264,98964570120244),(1265,1153060609405583580),(1266,60480052568134),(1267,68722698199057),(1268,11275329596),(1269,2150173131189928875084353894891550),(1270,1148557009912299708),(1271,52232909922372),(1272,8523368657784919367830),(1273,69827377872990),(1274,572017632124526614),(1275,8302007727800893153481),(1276,47834460618781),(1277,69827377872958),(1278,1153061709319864508),(1279,1148557008704381135),(1280,8523825246),(1281,8523849822),(1282,1148557008301686972),(1283,3557064724),(1284,8117540287063462060180),(1285,1382800028217782016608851859437480785731649564),(1286,9334710100518767632471),(1287,262470492037476332793191841836),(1288,7933005284632488460420),(1289,18777495630926100867437439511335174181),(1290,486445391383535689),(1291,139102583545977),(1292,572019281996005438),(1293,9076811512392852299977),(1294,9445872508950931939516),(1295,9445872508949925167261),(1296,7969952819276588228755),(1297,68010268698602296885616785),(1298,9445872508401713119451),(1299,9335052421375286984858),(1300,77380587521269540660576461),(1301,46733808001044),(1302,1148557008301629628),(1303,9445872513899069612189),(1304,8523538463),(1305,29140078297108),(1306,46732801359901),(1307,3557007380),(1308,4026966036),(1309,563012082607030332),(1310,434205),(1311,9076816019291618558130),(1312,7969952819276588228756),(1313,8523235366),(1314,69827377725493),(1315,76472860093849494552281234),(1316,508960090515644448),(1317,69825095983126),(1318,68725651447861),(1319,13540387581146570522690),(1320,2271904730338006202848682145497134),(1321,139102583947432),(1322,69822209851423),(1323,69825498316831),(1324,4161183782),(1325,9445881522749001547998),(1326,32039670540121858879045636),(1327,1080962874132307989),(1328,1139514621721690274),(1329,959382182504931349),(1330,906210496653181138926179958844),(1331,4612194984565687156772),(1332,77379554463065167384281233),(1333,454914145604223049),(1335,8523218976),(1336,6912614447),(1337,62871706505693199774892168),(1338,623989487689483388551901184148),(1339,486444291267928132),(1340,130300517498972),(1341,69827377856604),(1342,9335160511064878760114),(1343,77379554490089514531889308),(1344,69825498677335),(1345,76473450434678256271859860),(1347,454914145604149268),(1348,8389042196),(1349,8389304373),(1350,508960090381426720),(1351,3557081119),(1352,68723637919776),(1353,5838979110),(1354,1148555905367113890),(1355,68723033899040),(1356,8412471952932193509405),(1357,69825498636358),(1358,122604070223934),(1361,9408852910117402280104),(1362,10133700616),(1363,98966516178965),(1366,103912238432348),(1367,8855464086055177527368),(1368,5839142982),(1369,5839167558),(1370,9076816018191838306482),(1371,123157382946868),(1374,563017029805252677),(1375,5704687652),(1376,1080973873006780508),(1377,1080956276055875657),(1378,53332488560657),(1379,68726724927508),(1380,572025878461669447),(1381,9408979023553701355727),(1382,563009333223923732),(1383,5387052824447534465111),(1384,67627213692996),(1385,900789752851865672),(1386,851279847053607069),(1387,68725651431484),(1388,563000536661000252),(1389,62128917282889),(1390,454910296977907782),(1391,633901772789227628772026916884),(1392,1564845),(1393,9194176532),(1394,16912449559),(1395,436895897662758932),(1396,6510329936),(1397,92367500353631),(1398,46732801359908),(1399,69826572550191),(1400,1148557009912316094),(1401,572013783363952671),(1402,69826571927569),(1403,756674563970703433),(1404,92368641007625),(1405,311327),(1406,69825297104947),(1407,8523137055),(1408,436895898602283028),(1409,436900846605959197),(1410,53332622934045),(1411,572025879736918108),(1412,122602056810528),(1413,4899209223),(1414,136903560437846),(1415,74357239914028594649227399),(1416,74357239927539943622721671),(1418,5704687645),(1419,109962438246409),(1420,1121515617717125204),(1421,572024230469034015),(1422,972894631594008597),(1423,62128917299273),(1424,8855193813450605797408),(1425,68725584339004),(1426,9445746393866841956512),(1427,136903426220116),(1428,29139205685253),(1429,139099160354837),(1430,563000534983155732),(1431,8523317279),(1432,11275083809),(1433,29139205799955),(1434,11275001879),(1435,117659019255878),(1436,66498779337643682792120370),(1437,1144031964371361887),(1439,5172635970095348047114424175747272),(1442,2555846082063747991168796903096350),(1443,20605326109423714648438051064108302364),(1444,1026889442101403678),(1445,68010194893611054185111712),(1446,972895731307806868),(1447,8389001245),(1448,8043708269824278659174),(1449,136904231526496),(1450,9335034403677772824780),(1451,572025877857533981),(1453,60480052420678),(1454,633902378359595112352035946518),(1455,756683909819342918),(1456,2080514056),(1457,562996686692261908),(1458,631419243840446821342454792354),(1459,8523409190731657134287),(1460,9076811514592278274246),(1461,9076770979995400183955),(1462,56631627227183),(1463,314470321470415540720478142508),(1464,1315106072478261252),(1465,69827377684511),(1466,71939609662750368669941926),(1467,12080111668),(1468,77380144799408473029337248),(1469,77379554476576516559077533),(1470,563017031214735420),(1471,6509953055),(1472,30830043577577798159638532),(1473,1148557009174143191),(1474,109408319979558),(1476,572025877991768095),(1477,77379554490089514330611913),(1478,62127306473489),(1479,4899201041),(1480,1067447680156934276),(1481,8302021240249378193558),(1482,9408852906269715513494),(1484,9408852906269715611798),(1485,572019281996062765),(1486,9445881522749001416890),(1487,56631627399206),(1488,8486484173537817460935),(1489,77380587539282839859822805),(1490,633902378211998707192077582498),(1491,1135033560404377661),(1492,810733704968315012),(1493,10469777441),(1494,62129655373872),(1495,8855473082259450224692),(1496,62126567981073),(1498,9408924968811891458255),(1499,13422362687),(1500,42540427933789595742189732397735125202),(1501,8388861981),(1502,2150190453584585924434242635448324),(1503,131400163344446),(1504,9261305965378909757502),(1505,262473816140686350512724017158),(1506,9408979012007554146520),(1507,626465669999504546960073957460),(1508,508960089106317320),(1509,53332018757661),(1510,9445872500154771898583),(1511,382843355748802580),(1512,3557007382),(1513,7674638256168252833801),(1514,218257487486980),(1515,69825498669118),(1516,123314603042287727034376258),(1517,1130522268155822230),(1518,436899197338517535),(1519,1139533859148005463),(1520,8523595807),(1521,51132458672198),(1522,7584178224),(1523,34088216174613),(1524,307042076661112988414421516332),(1525,51682885287958),(1526,5838979091),(1527,507923),(1528,53332421550148),(1529,572010485097603104),(1530,76473450434700800018325649),(1531,46731391918099),(1532,1080994217999442092),(1533,77078171589914098054824056),(1534,572025879736737840),(1535,2147737620),(1536,68726725288027),(1537,9261238420729274294334),(1538,69826371133471),(1539,10134634629),(1540,572019281593229374),(1541,9445881522749269713084),(1542,9408812373322977894601),(1543,9335025395928628043977),(1544,8117540287063797440645),(1545,1823994134915096582),(1546,74356907868128918664896622),(1547,572019281996062790),(1548,8523227183),(1549,2147663877),(1550,8301940153461960220805),(1552,508960090381459488),(1553,69825297080351),(1554,556722723944823243670832252445381093605405),(1555,153825576576377935648053573835921901862956),(1557,4161159199),(1558,563012082607079492),(1559,4503229787095005882048728666259588),(1560,563003285440167968),(1561,16912310332),(1562,4612194980717128228900),(1563,990910679573217301),(1564,4624934147632914851794182187778205),(1565,8389484636),(1566,8117535783463566090397),(1567,56631426162767),(1568,68726054076475),(1569,8389361723),(1570,9408965508355497582782),(1571,69827176046639),(1572,10805239828),(1573,69825296998447),(1574,307042983687519092713074475052),(1575,109406776270916),(1576,2271892346101135253292025345753104),(1577,1040453574143418569),(1578,13429788193594314162225),(1579,4612172462718655832137),(1580,2576175536713622981926657091674158),(1581,4899127313),(1583,7181475876),(1584,9408979020803647135934),(1585,309519165997544756919495245870),(1586,9408956494009484279928),(1587,68726255427661),(1588,68726255394893),(1590,59380540940324),(1591,262473817100029646078455365636),(1592,463924644064911433),(1593,2080555028),(1594,59380540940356),(1595,55531578957860),(1596,20605184100368234123130393486312914948),(1597,77380587498732848476881044),(1598,8523595835),(1599,3468208588079807848470),(1600,454917444675936324),(1601,56631627014151),(1602,990910129817288852),(1603,12684083232),(1604,14499438108649581494276),(1605,572024229395554336),(1606,68727664844845),(1607,69827377455136),(1608,4612140933121606918180),(1609,68723436421151),(1610,53331213451281),(1611,846776247694688277),(1612,14610384314611676856352),(1613,136347495702615),(1614,1040449725718405270),(1615,8117535783463230546077),(1616,972895727079120967),(1617,8855450585157538005193),(1618,47833655009297),(1619,55531042119757),(1620,572024229395554366),(1621,3154370577),(1622,7181475908),(1623,69826370846779),(1624,3355754527),(1625,68723033915428),(1626,8301958157414907936913),(1627,1148557009375428796),(1628,8043748802220925706402),(1629,68725181653069),(1630,2271899778577775274351287710793772),(1631,277332120402588641210264829996),(1632,69822209974304),(1633,981902380337037398),(1634,313080715180081920597080500675855549800514),(1635,8389091360),(1636,9076798001594171441302),(1637,2576128491365168170659189658861612),(1638,50583642480708),(1639,9076770979996205965462),(1640,32040260876468462656159764),(1641,2147737608),(1642,68916741670855888258367620),(1643,1148557009912176828),(1644,314468809833471633322033012780),(1645,65894242622850078675615876),(1646,77078097798434753949089938),(1647,9076798002144061571218),(1648,572010485164277791),(1649,8412697195593711812805),(1650,564566552341255224669725327508),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1653,105785658223679725256687646),(1654,1946337300),(1655,1121517267924459668),(1656,1148557009912430780),(1657,252559717541009732121359597572),(1658,563012082606932016),(1660,46731391918109),(1661,563003286044188704),(1662,7181320242),(1663,68725987065885),(1664,7584096303),(1665,9076798001593969074199),(1666,4612194980717128228932),(1667,74357129229057803179671686),(1668,68723637854240),(1669,77078208559968937636864160),(1670,7859209291242790887558),(1671,810733704834072711),(1672,968391031363379333),(1673,77380587629365827926139028),(1674,68727060406304),(1675,5132058759699407531524040141357188),(1676,76473708756679523212951740),(1677,972894630655205523),(1678,633902378359595187678180262094),(1679,633902378470248625024578281678),(1680,1117003217701371920),(1681,65289669010057028514799751),(1682,572025879736934462),(1683,15089819494550180372486),(1684,4624924243810295344893577338617988),(1685,66498484090639526938181777),(1686,9445881522748665798861),(1687,14362001431),(1688,15053002578593220976646),(1689,16107003984),(1690,436892599463739424),(1691,1842000837849948164),(1692,32988368994321),(1693,436893149621911583),(1694,1148538315999994054),(1695,75866773703903567129059420),(1696,68725181661213),(1697,92365487071323),(1698,34088014839830),(1699,10773353456489376153604),(1700,56631627210784),(1701,16643981375),(1702,563005485335814217),(1703,55531511914501),(1704,131405062922374),(1705,92365487071319),(1706,436900845800652817),(1707,454910296508039221),(1708,53332622876701),(1709,77380587498748243787415740),(1710,8523317280),(1711,4645228938148338070026940874915892),(1712,572025879736934494),(1713,9335178533710866424028),(1714,1010196854899879905402200621122),(1715,9335178533710396661980),(1716,2292174750566298643892207100289030),(1717,563012082606833717),(1718,633902378359595177780562157702),(1719,454910296508121096),(1720,563012082607030325),(1721,130298906689604),(1722,563003285104599072),(1723,53332488675359),(1724,62128917282833),(1725,3800466176181677580310),(1726,4990042280206309504225034221305990),(1727,75264118746180302954217619),(1728,508963389319012425),(1729,572019281996029983),(1730,108313439436965),(1731,76473450434699700238286993),(1734,9076770979996407218326),(1735,815243902068105350),(1736,1121515618656649288),(1737,959366237707739270),(1738,6308946002),(1739,572019281391935567),(1740,307042983687519092713074475045),(1741,2150168177918503742550628840783876),(1742,563003285440069692),(1743,9408879927867479834831),(1744,454917444139032612),(1746,9445872506202488479932),(1747,563003285842878496),(1748,68725651120160),(1749,65894242622850079749456006),(1751,52232909922324),(1752,491551),(1753,5704802357),(1754,8523825262),(1755,990910679573217413),(1756,1121518367436087431),(1757,1139534415481462938),(1759,53332488618013),(1760,563012082338537545),(1761,846776247694729364),(1762,1013429776953188487),(1763,626473528386311963368935227592),(1764,53329870954518),(1765,6509740052),(1766,9408960992110882447510),(1767,563003284903239712),(1768,6308945982),(1769,3221487647),(1770,4161183775),(1771,77380587633858430155210914),(1772,123151745474613),(1774,17614238560735380151456110419145769004),(1775,2080612372),(1776,9076811514592278274198),(1777,77380144799411771899830473),(1778,68723637747741),(1779,8117540287063193264261),(1780,8389115933),(1781,1121518367436087446),(1782,4624924244112600568747583270477956),(1783,1031442526463664276),(1784,490936345016475718),(1785,32039928803546090067722260),(1787,53881573187643),(1788,76774168810674118380470304),(1789,8302025743298712903840),(1790,9445881514501254799550),(1791,9445881516150522241214),(1792,572025879535558743),(1793,131399223705680),(1794,8449581680390569533588),(1795,9335178530960543547549),(1796,995412629462950021),(1797,20771337597365468786936038550950920238),(1798,572019281995948105),(1799,69827377897575),(1800,508960089911697440),(1801,123314344747336099095494722),(1802,9445746396616225054880),(1803,3911007015289644908566),(1804,564567156804165031984178462852),(1805,9445872513900143550557),(1806,77380144799410671918325920),(1807,1139534415213011092),(1808,454892702778163205),(1809,9408979023553500029150),(1810,9445746396616225063007),(1811,77380587629359780612186300),(1812,9335137999112780685444),(1813,633902378359608698477062373582),(1814,999917878962077875),(1815,981897982156275784),(1816,1153060607526084765),(1817,1153060606586691772),(1818,77379554481078465979482257),(1819,5839044627),(1820,56630687899667),(1821,20771479616321144268780476713712910342),(1822,8302021239699488014492),(1823,32038969464750270773895174),(1824,14905478176592414113821),(1825,8389492795),(1826,77380144799411771899814089),(1827,54432000286740),(1828,6308945939),(1829,2555846082366163931527589801771038),(1830,609133602681357510002217107588),(1831,657599221734563900),(1832,5838782483),(1833,563017029335531597),(1834,4612194984565687418948),(1835,56630687899710),(1836,139102448705589),(1837,110016824881920224040419396),(1838,1148557009912447198),(1839,77380144799408472895103136),(1840,9335178530961348853917),(1841,9408852905719624155286),(1842,77380144799411770892746909),(1843,62127776063527),(1844,1139534415213011140),(1845,77078356174462170833584300),(1846,4026900497),(1847,999917878961578119),(1848,77380587593326032367927453),(1849,1040455223679312073),(1850,4624924243810295344893577338691719),(1851,69826371051551),(1852,6107619359),(1853,69826370846742),(1854,30830486416546749686530052),(1855,69826370846771),(1856,382851053470777349),(1857,2576128491667288936085707345477676),(1858,46733271195701),(1859,16912310364),(1860,2080555016),(1862,53332622811168),(1863,7859069666459330330756),(1864,1080990362929848399),(1865,30830043577577798159613956),(1866,2515281262251981731506388558430236),(1867,7315234848),(1868,21763099804354644795244548),(1869,4161183773),(1870,572019280922140734),(1871,508967237542551600),(1872,1008926177124515936),(1873,262470492037476332790507159556),(1874,66801121450496542247518344),(1875,65289853518034010883276933),(1876,75264524615086170844102863),(1877,116558701961237),(1878,1035947774888738918),(1879,2150173130585465956269840052797468),(1880,572024230469533775),(1882,103915929854108),(1883,1819482839713095684),(1884,382851049645481989),(1885,8080646798916378140820),(1886,13503521126143398363185),(1887,136905372368948),(1888,66498890031625530464845957),(1889,5838979125),(1890,116554742792225),(1891,21104030036374498170841165133007650847),(1892,436895898468089885),(1893,17043906764808),(1895,279807395833728110513388732462),(1896,572018181947047958),(1900,6509813780),(1901,9408843898519966613556),(1902,6308945958),(1903,152464114598858756501397245106032220438536),(1904,68726725271643),(1905,815249400095998013),(1906,7342691439533838475398),(1907,8523620439),(1908,8523218975),(1909,2150170653798360943369593620054020),(1910,69825297104934),(1911,47833453936662),(1912,5839044670),(1913,62129655373895),(1914,1139534415213011077),(1916,572019281391763503),(1917,46733808074805),(1918,3394583752918373408805),(1919,1010196855158174857030877593632),(1920,1315079681447600149),(1921,55531914371117),(1922,10134478901),(1923,6510067760),(1924,1842030525804879918),(1925,13429788191944442880044),(1926,2535563670948496279326199804018734),(1927,1319612968828518444),(1928,68726725238869),(1929,119688268305299409180672066),(1930,279808000370424893023302664236),(1931,69827377856572),(1932,454911396825079828),(1933,1035941177416278159),(1934,1013431426018943123),(1935,454910297112125460),(1936,9335079443514820132892),(1937,5704687647),(1938,454910297112125493),(1939,17614360195764928003663795611616059396),(1940,262463237929012188374643032068),(1941,2147647507),(1942,572024229798355023),(1943,990910679572979859),(1944,68725584339012),(1945,563005484866117705),(1946,277331515939669825596911108140),(1947,69827377233949),(1948,62126568210477),(1949,68726724976693),(1950,1382790497985034689441634664727682702763139100),(1951,463910898357043207),(1953,62129789599789),(1954,14647012043646870560774),(1955,2150158270771006118243477641109550),(1956,68727060545581),(1957,16643981345),(1958,89617714692196),(1959,68725986803765),(1960,42540427879315699914566099891750609045),(1961,222108462866476),(1962,12080021537),(1963,68008718906355283084607510),(1965,981897982156111924),(1966,563003285440143392),(1967,4612194980716322824252),(1968,9445881522747390468275),(1969,563012082606972981),(1970,68726725247029),(1971,40133650972679),(1972,67623992074276),(1973,9445881522749001294014),(1974,53328394502164),(1975,136347495620661),(1976,3136216737647807332357),(1977,136900539973734),(1978,21103786620225480697436294949256937516),(1979,2535563671855448907461402672087084),(1980,7583793169),(1981,77380144799410672119685280),(1982,92365487046743),(1983,837766848812695697),(1984,810717758425391156),(1985,1946320904),(1986,9335169517714511872120),(1987,572019281996005407),(1988,1013431426018992285),(1990,633902378470275652120437309614),(1991,262463237855265752722788368388),(1992,9445872513899338244253),(1993,307042076661112990063823175724),(1995,860291444757594268),(1996,4685981953712290521136),(1997,14905478176593488027680),(1998,77078208519436541124829391),(1999,2150158272886847717547753259286534),(2000,8302016732800721682577),(2001,123151745458229),(2002,109956867620917),(2003,5838708756),(2004,4899110929),(2005,311994441502579288907440308268),(2006,77380661308242536359862432),(2007,92369446412309),(2008,17614218290707897344691027106951602199),(2009,122106193763037307189280812),(2010,122106193763037307189305397),(2011,11275329599),(2012,563012082741321796),(2013,1376289),(2014,1139532216055480488),(2015,1139529467276009619),(2016,5192893613644031862410343777304733),(2017,14905541230839514701856),(2019,62127776047141),(2020,1139532216055480348),(2021,32989308690452),(2022,1139534415614607388),(2023,1819512527667970077),(2024,8302016732799110881332),(2025,1026935627428962436),(2026,1148553159608279203),(2027,17614238568165740544017971682778382365),(2028,1121523310607253636),(2029,64381941429492603098791988),(2030,1008905276067332116),(2031,68010121088617062100770900),(2032,1121522211095625860),(2033,8892344073304956895284),(2034,123153825923159),(2035,1031444175731146949),(2036,69825901289545),(2037,6510067772),(2038,6308945987),(2039,364833905914200072),(2040,1126035161202991267),(2041,77380587588825184137191572),(2042,15033172001),(2043,810733703357505628),(2044,75566055071188231870718099),(2045,15033172021),(2046,436891499951816733),(2047,434207),(2048,16643981362),(2049,16643981365),(2050,16711999668),(2051,53332622835741),(2052,92368641335345),(2053,131952670801969),(2054,1080949679992512532),(2055,6571810230749138735093132105924657),(2056,11275083863),(2057,990912329042010308),(2059,2211045119104011747347490360803356),(2060,1148557007630540963),(2061,8523726870),(2062,51682885550111),(2063,463922444504735775),(2065,53332152655892),(2066,69822209843217),(2067,657599221734236180),(2068,1819516378978680864),(2069,5172623584951930333818784113606856),(2070,10939785279),(2071,810717760304431156),(2072,10805747734),(2073,1004401681473970228),(2074,671116617820700759),(2075,508963389520404559),(2076,1787969188669833225),(2077,6308978775),(2080,436899197472735261),(2081,1148540514956050595),(2082,172881887584468717800025651669693069017118),(2084,1035942826683719814),(2085,572025879736934431),(2086,563000536660934676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7a272cfe30b41 0x10742c5453f8346 0x120a2ccc5530aff 0x35722cdc0e114ba) (w 0x40bc46e459d8346 0x12e425a86c30a8a 0x13041c2834311b6 0x182445245b388e2)) (q (w 0x237418389fb175e 0xd0c46d86c30d8a 0x10fc0a4434390ba 0x11c446384c10686) (w 0x63409684ae887f 0x10541a688cd075e 0x52421f88dd1db6 0x40402a885d0686))) (q (q (w 0x231c26083850b66 0x152c507412d88e2 0x10562a28a028687 0x193a21fc0f51fb5) (w 0x2ec19645b38432 0x60e0c18db91bd6 0x13cc29c8b051071 0x82610485c88b9f)) (q (w 0x236a376c2551149 0x14bc23881231fee 0xf42379cab709e6 0x32e41a984f10186) (w 0x1bcc249471b88e2 0x3e042e746f388e2 0x31522e7c52b119a 0x266422d8fcf047e)))) (q (q (q (w 0x234c77482fb12f2 0x1d643fa8181119e 0x60409a806b00de 0x2ac617885d0a8a) (w 0xccc01f80fb002e 0xf0c066887d1186 0x12441c9814d07aa 0x2adc6af85cf0de6)) (q (w 0xfe1e384710786 0x116e23889f7156d 0xfe22d803f118d 0x25e41568c031cc1) (w 0xfb442e82fb0316 0xfc41c8ab71cd2 0x69c81985a288b7 0x3347d488151fa2))) (q (q (w 0x2adc22d88db0b9e 0x20e421f812d078e 0x29ca01fc6f3007e 0x5fc0c488151fa2) (w 0x15402c885d025e 0x4041e380cd087e 0x65c162897888b7 0x291c46d883910ba)) (q (w 0x1bcc01f80bb08b6 0x33401f81011fba 0x5c687403f8de6 0x124477284f088b7) (w 0x15b42b88f5a8b9f 0x21740668dde905f 0x5fc5ff48898de6 0x241e29785a310ba))))) (q (q (q (q (w 0x4bc0808c4f0969 0x217418384dc933f 0xd8c40a845911ae 0x106c1d1839d00e2) (w 0x12444688333120e 0x10fc09681490d8a 0x20bc44488390a5e 0x33401f89e1119a)) (q (w 0xc7201fc4710de6 0x385c2ce84dd840a 0xfa379c1a305ea 0x1b9c68e403f89d2) (w 0x4b421f849289d3 0x20be23883930982 0x4ca1acc3591909 0x2ac08f4889a072))) (q (q (w 0x10fc24c49078eea 0x231c09684c1069a 0x26e61028e16825b 0x234c4618feb1e0e) (w 0x15cc46689d38346 0x237442e82f30216 0xbdc78649d5807e 0x68c6498f07063e)) (q (w 0x29b63988d2c93c3 0x1c9c6eb823714b5 0x5cc42e4a738dc2 0x3fac7f38c85019a) (w 0x1a2c31586f7119e 0xf1c1e187290ca2 0x235c4ea842f1492 0x4b401f88dd0346)))) (q (q (q (w 0xc6c285883909e6 0x1bdc11f8c2682e7 0x3fac18e874f1e92 0x10bc524817305d2) (w 0x142c27b8839025a 0x230c466874b0346 0x1bbc1ea84f311a6 0x4ea0b9c31b11ae)) (q (w 0x5246db84930176 0x1b0c23884bf1732 0x36dc0c18cee8277 0x5ca542c4710986) (w 0xfc46e88d70276 0x21f427989d5150a 0x12fc39c84e482e7 0x2754279803f11ba))) (q (q (w 0x21c02e80a289cb 0x205412a84bd08a2 0x3ea4452810100ce 0x33421f812f026a) (w 0x68c01f88dd0d86 0x23342858839025a 0xc6c23883c709ca 0x28a54fc4f313aa)) (q (w 0x1bb602b805d0dda 0x21744e9c2f313a5 0x1bb425e8aa18202 0xfc46e86c308e2) (w 0x1bb64ea8c95102a 0x40e40998d03073d 0x1f04376880b0156 0xd5c1f783e51a6a)))))) (q (q (q (q (q (w 0x4b454f8c850666 0x68c28584f71072 0x230c0b984e5119a 0x2374361847111a6) (w 0x27541e383d5007e 0x1c8a096c31b09e6 0x23343a5842f1c06 0x69c2d1417391ae)) (q (w 0x235c31581728637 0x107469d41738dde 0x202e3988a728ddb 0x233442e810b13a5) (w 0x1b9c0af862693a7 0x12fc27287390292 0x2374361847113a6 0x2754417812d007e))) (q (q (w 0x3d5c2d1415f89e6 0xc46384bf0216 0x13cc54288d9105e 0x11f40af88d710fa) (w 0xfc46e885d13aa 0x28c11a809489cb 0x3214328803b0e5a 0xd6446781731416)) (q (w 0x234c461843f08d6 0xc26c83cd029a 0x29242aa813f08fa 0x20544528f7f00ce) (w 0x2334217815900e2 0x23640af88d709ca 0x21740c5887d150a 0x231c01f88dd0d86)))) (q (q (q (w 0x27542788141105e 0x29a04ac47109e6 0x12f402e80a302ae 0x22947bf80951542) (w 0x5640338071102a 0x62c27288cd085e 0x13c4001885d0282 0x2374361847108fa)) (q (w 0x235c41788c7007e 0x275454288d902be 0xe22001c87d09e6 0x237436184711542) (w 0x4ba02ec9d5007e 0x11f44618101120e 0x564035806f029a 0x11c40af88d7085e))) (q (q (w 0xfc46e86c30346 0xc7ad88cd00ba 0x275441788c7025a 0x1bbc3a5405d89e6) (w 0x103c5f187231d2a 0x136c02e84bd06c6 0x230c46681a31492 0x1b0c238847d11a6)) (q (w 0x231c0a6803f11ba 0x2a140af88d7105e 0xfdc43e84f313aa 0x17609680031eb6) (w 0x1de45a581011ead 0x3d6c02e84bf1732 0x237436184710006 0x20bc463812d007e))))) (q (q (q (q (w 0x2782001c4f313aa 0x12345a28c931122 0x141c27b81a31492 0x3d6c46d88cd07ee) (w 0x1b4c37386e10276 0x231c0af88d70006 0x126c46988c3105e 0x13cc4ea803f11ba)) (q (w 0x274c71e8003825a 0x33c81c87c080bb 0x4bc099851309fe 0xfdc2078b8311b6) (w 0x234c461805d1eb6 0xc41c8197025a 0x40436189d50ef2 0x11c401f88dd1732))) (q (q (w 0x12ba02ec9d3097e 0x231c65c86e70e36 0x4b443e84f300ba 0x1de40018839032e) (w 0x4044ea86c30292 0x11c401f88dd1732 0x2652001c9d3097e 0x1d7478f403f8e6e)) (q (w 0x322202ec33b0c56 0x11e408f406781be 0x1b0c2b984b3172a 0x37c0148a06812b) (w 0x4c209dcb29025b 0x174c6624157962e 0x40c0848f2882bf 0x40c084875282e7)))) (q (q (q (w 0x69c2978e34846b 0x14741da85168713 0x241406c88e2887f 0x12be23d8a3e88f3) (w 0x200a23dc47b0dd5 0x3f444e44e588d6 0x147623b8a7c8a2f 0x2302313caf90741)) (q (w 0x1c6e42d86eb96e6 0x14443aec2c52099 0x3b407984e49007 0x24c40e6894281db) (w 0x205619d8a7681e7 0x1a1420184db14a1 0xc5c38b8715044a 0xb9c1f086ef1866))) (q (q (w 0x20be15f89d70daa 0x20e628f852b0569 0x1c0411083db141d 0x36a4621831f0632) (w 0xde40a8855a9123 0x233e518886482a3 0x1bec53283e1149d 0x1bf426d86d513ae)) (q (w 0x27ec4cc84030daa 0x225c2f8887a91b3 0x1ce419185a0920f 0x3f444e857308a6) (w 0x26562608471181a 0x223c4e9c3e91fd5 0x265680c88a1132a 0x22844eac3e9022d))))))) (q (q (q (q (q (q (w 0xba44ca888d141a 0x265600c8013003a 0x3e24336837d0599 0x114c2b984c50b42) (w 0x282e07e889d0e72 0x3d741fd8c971be5 0x68c2818cfb1862 0x2e44028a0b111e)) (q (w 0xafc162887d0042 0x4c0db801d055a 0x45c44c81b30032 0x227208bc9951116) (w 0x1212505c0fd0bf6 0x147423183d31c36 0x22740dc81b704ba 0x640e6880501fa))) (q (q (w 0x117c12ec01d0026 0x2cac39888050d86 0x45c45081cd0dc2 0x4c00e89951116) (w 0x45e07e889d0032 0x117c4458b2b04b9 0x1cc440286c32032 0x4c00e86e1141a)) (q (w 0x97607e889d0032 0x241e07e89071139 0x1bfe5cf86ff13c9 0x140c81c843b0745) (w 0x3ea478f848908d2 0x1fe437f836f0fba 0x1f041e087950f96 0x319c79985af02fa)))) (q (q (q (w 0x116424e49958676 0x204401084f3093b 0x15cc7d488030912 0x742448503111e) (w 0x3f444e80190026 0x15cc3818810941b 0x223c0bf819f09e6 0xab46ce831915b2)) (q (w 0x334071887d04fa 0x4c0db801d141a 0x3f444e81b30032 0x21f4462827c941b) (w 0x6dc06680e30902 0x6de19981b90366 0x6e40d988a91599 0x6e60d387028367))) (q (q (w 0x140c44787038ae6 0x204401081b309e6 0xccc0db8fa91006 0x227400c8013003a) (w 0x3f448389951126 0x6ce38788811132 0x120c705822505c1 0x140c69a8bf11eba)) (q (w 0x223c26b8f070346 0x6cc50687390e3e 0xba4363847d120e 0x3f444e88991102) (w 0x1b0c443825d1142 0x15cc7e080208367 0x5fc0cb84bf0e72 0xfa44e98319111e))))) (q (q (q (q (w 0x7417481b31116 0x3f444e80190026 0x222a0d9c25d1142 0x6cc44680b913aa) (w 0x45e08b825d1142 0xa2460d80511231 0x6ce0898ef11362 0x192a0dbc21d0f25)) (q (w 0x13dc6ee464b8d86 0x1c7e746858d0b1e 0x156e142855b050d 0x1d342ac84691e3d) (w 0x1ac037877d0f06 0x21f63998a729007 0x166c24448818a6a 0x34c07087528b37))) (q (q (w 0xa4c39648879e26 0x18a149c6d30d36 0x1bea031cebd1832 0x22361618317040e) (w 0x2f8c53d83db1be1 0x266411689f29127 0x3f607e8f4c9133 0x26f231fc63f0a2d)) (q (w 0x83c040489d8a5a 0x83e2b78bc48103 0x1a5a454c53517e9 0x1cf471346978e7a) (w 0x241e26589f6918b 0x344a48cc4771621 0x15d47ce49958e7a 0xae62bc82b8937b)))) (q (q (q (w 0x2f1a4eac5251745 0x186431e49f78886 0x22600880888c7b 0x642166c5790599) (w 0x1440a84191880e 0x283630d8cbe82a3 0x102a364c6c90d99 0xcec496440b86ca)) (q (w 0x24b61788d448d9b 0xb8a51fc0711d95 0x30ec64c42e38a32 0x85e7f682168a33) (w 0xc52532c0e315bd 0x67419f431598be 0x224661d889094fb 0x385a40bc619102d))) (q (q (w 0x39b254fc18b0586 0x145453d4aa18586 0xf0436a8c63184a 0x1bf228ac7910faa) (w 0x21f23eac6d709b6 0x7344934aa98ae6 0x1f72555c939124f 0x2ade09a8133021e)) (q (w 0x372a3a2c4270e89 0x1bc0358bd518f2 0x68c3e083c1156e 0x2ae628084f50a06) (w 0x1ac3ad87dd1e55 0x170a55dcab700de 0x15943b74acd8406 0x5ec0bb806b2072)))))) (q (q (q (q (q (w 0x2ec40998bf70446 0x5de0c58a5505f6 0x29bc0bdc2431c2d 0xb6c0b7422385ea) (w 0xa54142476f8a6a 0x1ccc2d24297852e 0x15cc0a44adf8ae6 0x1cfc6d24b058d86)) (q (w 0x1f4607787d09623 0x24a2589c44f1d59 0x27da58bc1cd01b2 0x69c29a85ab16f6) (w 0x8ec5e98134967b 0x21c4368ee90316 0x2b7c4b88ead13ee 0x11c424980cd034e))) (q (q (w 0x2c5c49d89290a6a 0x62c4cf891493ef 0x168c436841b08aa 0xccc06689f70ada) (w 0x24a42388e690926 0x14d40d38b171276 0x23cc0858176933f 0x4dc4368455122a)) (q (w 0x25ac2b68dbb0b46 0x14d456f89711b0e 0x4de0d381cd1276 0xfd20bbc4431625) (w 0x120c4ac83330c8e 0x1b6c74887d914d6 0x23cc38b87191342 0xbec1ea86ef12ce)))) (q (q (q (w 0x10dc34843f5922a 0x283c76787cb0486 0x1b6c32d8e910f2a 0x23cc63e87170e32) (w 0x25ac04b858512ce 0xe4c4b8886d05f6 0x21c1fa834f12b2 0x15c4756886d07aa)) (q (w 0x4dc0bb85a30a8a 0x16146c38adf12e2 0x24ec0d38535029a 0xfd44364137839a) (w 0x1a2a1a7c087029a 0x90c05683f58c7a 0x2574748833b047e 0x234221bc621083e))) (q (q (w 0x1dbe06680e30ede 0x27ac3ec818b1be5 0x25c41a784371b5e 0x259c479896b074a) (w 0x14d4377814d0b0a 0xf541e184c5122a 0x4dc0d380870ede 0x25c21a7c1cd1276)) (q (w 0x15cc156886d165e 0xd3c39f88a9143e 0x1e4a1a7c1cd1276 0x1dbe09a8437a072) (w 0x1e9a4fbc0e3055e 0x8fc12189f70422 0x62c7748b2f17ee 0x1bbc0a6896711e6))))) (q (q (q (q (w 0x25c443689f792d6 0x15c445485a70e66 0x14d40bb834f1d5a 0x4dc2628915034e) (w 0x25c21a7c1cd1276 0x22a443683a513ee 0x24541a783cd0ada 0x73449d8137098a)) (q (w 0x110c2b885a2826f 0x2cf439e896d133e 0x24a40d38535097e 0x275416c434f826e) (w 0x16ac1c48d8702ee 0x3644b6873d099a 0x4dc494834f1276 0x25e209bc535034e))) (q (q (w 0x21b40bbc2ad031e 0x1b8c107870912e2 0x209429a8e151d5a 0x25b439e84cd026e) (w 0x24ec0e68929162e 0x26540b188c4831f 0x3ab421e844105b2 0x7240c7859502aa)) (q (w 0x2c5c4b684cd0e7a 0x63e49d81cd1252 0x38cc1ae860b1169 0x3d40b18d5b118a) (w 0x14d439e818f0b56 0x24a458b896d099a 0x2320c7c93b039a 0x1a5c34086051ee6)))) (q (q (q (w 0x24a44b6818f132a 0x63e49d81cd162e 0xd3e4b582451dd1 0xe2609b8825143e) (w 0x139c2598447071d 0x1ac435483c30b42 0x21b40bb83888b2b 0x4dc412857312e2)) (q (w 0x3ba44b84177831e 0x21b44b583a5048a 0xf0c0bb85a1089a 0x63c09b88250a6a) (w 0x21b41a7897082ef 0x15c42d082b90882 0x14d45e681771d5a 0x5de0c78137104a))) (q (q (w 0x914399902512e1 0x20940bb873f12d6 0x3ea20bbc86d026e 0x2d84436434f81c6) (w 0x63c262891500e2 0x4de09b882502ee 0x2b220bbc2ad143d 0xfec4f9418f87fe)) (q (w 0x276445f438987fa 0x89c11685de87fb 0x23167ff88768d2f 0x3cfa4cfc2b90b51) (w 0x5f43e08a5d2072 0x21da4eac46708d2 0x27de49989d99e46 0x236a564c19f15e9)))))))) (q (q (q (q (q (q (q (w 0x231645f828b118a 0x236e46280b91311 0x9cc56fc2bb1e1d 0x119c23487d284e7) (w 0x271a57ac489090a 0x302453e49c7860e 0x1e6c09a806d048e 0x3f3c3ab87591826)) (q (w 0x4145378bd71832 0x1bcc15882c1021e 0x29f617a81a30b3a 0x2c4e002813b1f1d) (w 0x144bd8ae50de5 0x29f60028a7c95cb 0xdfc00f801b1a2d 0x1aa435886e31782))) (q (q (w 0x16442798be30e12 0x3af43408bd90e92 0x1ee440083d506f6 0x1e1c3c5878d0f2a) (w 0x73c74981d50046 0xa6443f80ad1952 0x1b1c2c28ae50f4e 0x2f5c77382ad0e1e)) (q (w 0x1bcc0878b13040a 0x2fbc5378c19000a 0x29f40d1859d05ea 0x141c37c40238ba6) (w 0x32a40318a0f18c6 0x8c36a89fb0566 0x2f5c60c80050ba6 0x68c537820505ea)))) (q (q (q (w 0x42c43640238b3a 0x8c00286f300c7 0xdfe29d8c9e839f 0x297229ec0ad0a79) (w 0xcec2448f1f07c2 0x13ec28687c88de7 0x1e2e3ee8d308f0f 0x353428686a114d5)) (q (w 0xf045ec8d748f1b 0x1f2677f854d0a8e 0x200244cc54f1131 0x3fbc1d040b38166) (w 0x1fe43fd87952072 0xe3c5b446678cce 0x2c4e39c8e449003 0x30c24f3c24513cd))) (q (q (w 0x30045ec4b418346 0xc4644b438c56 0x8fc78340038a06 0x3d243cc87c89193) (w 0x6bc46481a30e9e 0x2a4a464c8d31186 0x2a4e08981330092 0x1e24039836b03a9)) (q (w 0x91411f87930ec6 0x306c099874f063a 0xb0c08988d31526 0xa240898eef035e) (w 0x2a4e7aa83190226 0x2a4a1abc3570931 0x181c46b4a9396ee 0x932549ca931697))))) (q (q (q (q (w 0x2a4c452424d84a6 0x234469288dc84a7 0x6bc2fa82f3007e 0x235c12988cb098e) (w 0x229442e899d1d7e 0x94e2ac8796807f 0x2a3242ec011023d 0x1b3c6b648d18a06)) (q (w 0x233400181ae91bb 0x60c66a4003807e 0xc546418388e2 0xfc46681a3118e) (w 0xe4528b4b0c16 0xbac1788d150f31 0x234c46b87c91192 0xc46581af1186))) (q (q (w 0x181c01f88cd0346 0xb144c04003914a 0x6be20e858e807f 0x18e478848a58a9a) (w 0x3c5a461c7f70782 0x11642d148c79d2e 0x1a603487529193 0x1bc40186a11a8d)) (q (w 0x36fa465c1351e3e 0x4243ee48cd8a16 0x1f0481c81350266 0x1be2084cbf70782) (w 0x18e410f82250c46 0x283c17b8d49063a 0x1efc3fa8c931b52 0x1d14376810891a7)))) (q (q (q (w 0x22442c8410997ba 0x260628582c511af 0x177e10f82250bbd 0x5e234bc697063a) (w 0xdd2047c08f015e 0xf6c37c40af9836 0x2ba0bcc5070b16 0x6344d1810d1c92)) (q (w 0x63408440af8aa2 0x36bc01783488213 0x1be62a48c6286eb 0x2e424cec19d1301) (w 0x65c46542198432 0x36c40858a9e9527 0xe001828e953f 0xe8a147cf331185))) (q (q (w 0x43c7b34b4b80de 0xc6a5b0caf516b3 0x200c0e14b778a5e 0x13a61e684e8970f) (w 0x3b722adc2610ab5 0x88a5c8c1131da2 0x3c6a5cac10b0316 0xf4c65c4b978822)) (q (w 0x2ebe2088b971747 0x3a342c782050d95 0x30146258bd71846 0xbec0c9831d12f2) (w 0x2ec61ff85d88d97 0x2ece29085311985 0x330a55ec3dd1579 0x2ef25e0c56f0aea)))))) (q (q (q (q (q (w 0x2c3c00d4bbd820a 0x12fc2094b0f9232 0x97c17f829c8827 0x1cfc51446dd8dba) (w 0x249e06c89269453 0x2f16507823f1979 0x2f1e4d08d9719b1 0x2e025e9c57917f5)) (q (w 0x14ac1ab43038606 0x251446d893286af 0x2fd62eb8a9a9703 0x31ba5fdc57709d1) (w 0x1392601c5031a9e 0x21ca60fc0f501de 0x4fc5084c25831a 0x21ca09fc6e70aee))) (q (q (w 0xf7c21c4c279db2 0x1b0c2bb83b287bf 0x28262958a089853 0xac1eb810f1dd5) (w 0x164409a846908ce 0x2c045e58b03025e 0x2c060cc850501ba 0x3342581c3fb0b21)) (q (w 0x2bc73e4885910a 0x163c74683f90096 0x4cc2a88da71346 0x1062057c18d1836) (w 0x22b2617c37d0ae2 0x2e449a4c558172 0x2e44204c5d928e 0x15b46f14c5f9086)))) (q (q (q (w 0x28262658a0898d7 0x31be49d80b91251 0x24ea01ac0350795 0x2f7c49b4b17962e) (w 0x322629482b497bf 0x3a12493c9271271 0x11ec00f4c97855e 0x326626388b088f7)) (q (w 0x32fe39e84c71799 0x3f0a62bc62b18ad 0x1f442354cc399ce 0xe1c16647d19bce) (w 0x113c2d54cc58ce6 0x3366161879899a3 0x210a67bc33b14c9 0x3e0a681c841039a))) (q (q (w 0xfc41b4d0f81ba 0x299e3158a66807f 0x344e0e68a8b11b5 0xa68bcf2310f1) (w 0x3c413e4d1d8516 0x17d44604d2d84ca 0x151e2a387de8beb 0x12423efc62b1ca9)) (q (w 0x4ca698c4710986 0xbc41438e930092 0x68c08980051d86 0x174c06f80d104b2) (w 0x1e62024c1131b96 0x68c00287c91a02 0x3472680c1a3198e 0x18c45e240498092))))) (q (q (q (q (w 0x90c3808c430c56 0x35160e68866978b 0xa32008c011180d 0x14b44ca85e71ea2) (w 0x13342f6873d0be6 0x35b63398dfc9abf 0x35d629682d90b55 0x5400d801f08d5)) (q (w 0x3aea6c4c5311b0f 0x16fc5334d8b88e6 0x2a422dfc62b1066 0x4ac46e4a6785e6) (w 0x2d92095cd3d0aee 0xcec45641d783ae 0x1cbc5394a919156 0x365e04688ae96cb))) (q (q (w 0xc72697c1131a5d 0x36aa6d1c2f52016 0x111e223843d1b8a 0x22fa66dc01519b5) (w 0x408c45745b98b72 0x40444574da7906e 0x11c46d6c8b11b57 0x3cbc7ec828b1822)) (q (w 0x22bc59d8d949b73 0xa2c23184711162 0x17c6d388b09677 0x99c0fc867f0bc6) (w 0x1ae41e183c71c66 0x9dc13c80f706ba 0x2cec66a8491019a 0x17b46dc800f0516)))) (q (q (q (w 0x22ea02fc6bd0bce 0xfe45f88b3007e 0xd7466b81f99162 0x3354248827901ee) (w 0x17b46dc800f0516 0x75a133c05f0bce 0x6456a82d705a2 0x36140f9814a83af)) (q (w 0xfbc0eb816d04fa 0x3cbc07b849906ba 0x340445f414b801e 0x5b645b88af1176) (w 0x52c01fcd97007d 0x1adc239847116a6 0x36e4145805f04ce 0x17e36785e70bda))) (q (q (w 0xfb4367870503f1 0x335424880f706ba 0x179c02f86af0d6a 0x36e4007828b0bda) (w 0x2cec2bd89ba80bf 0x11cc1c685e10d9e 0x52e6dc805f0716 0xa2c2f6803f1161)) (q (w 0x3dc6dc805f071a 0xfe2f3814b0926 0xf0c1f286cf0b05 0x76c24c8d8b06ba) (w 0x3c01f85e701ee 0x5fc79b883680bf 0x65c79b414b8b46 0x20dc6af88c50bea))))))) (q (q (q (q (q (q (w 0x17cc01f828b00be 0x5fc6d1405f8006 0x11420386cf0b4a 0x17d400185ed0516) (w 0x35740bf89c0808b 0x10540a541d7855a 0x17d4462828b03ae 0x9f401d8cdb008a)) (q (w 0x1adc239849906ae 0x139460880f9007a 0x357c2f68f2f00be 0xc2f9803f0516) (w 0x26f46db8e18807b 0x1162f3803f0786 0x2c3402fc5730305 0xfc2f685170bce))) (q (q (w 0x3dc22781a88297 0x3f4c80984990036 0x1cdc2f385a10b4a 0x17b479784e5008a) (w 0x1c7442d41d7807e 0x75c2a2814b0516 0x12641ab8ce28297 0x52c60880f908e6)) (q (w 0x179c01f803d008a 0x20da01ec0030be6 0xfe2dc8339024e 0x14b439b852f0516) (w 0x52e339803e808b 0x16a420c80930351 0x1abc33b830a83af 0x23ec6b68723054a)))) (q (q (q (w 0x99e0a586bd007e 0x1c8c2e686b31a7d 0x52c46286bd137a 0x160427280f90516) (w 0xa2c01f85ed0bce 0x15d450185f4807f 0x13cc133803f0a8a 0x2314297852b0516)) (q (w 0x1dfa01fc0450a5a 0x160401f80458036 0x14ac28f85ed0bce 0x52e6768836807f) (w 0x47c0078cd5019a 0x1142388ccf0202 0x2342928537115e 0xfc35e858103f2))) (q (q (w 0x275a0fcc5e70516 0x7e2133c8bf0b72 0xc2f9803d0bda 0x122c6cf8dac83f3) (w 0xa2c2f38581008a 0x149c29c85ed0e8e 0x22c213bc03f0a76 0x9dc5a688af1efa)) (q (w 0x13cc01f80f70516 0x9dc6628daa84ef 0x17b42f38581008a 0x9de14585270a72) (w 0x26ec35985cd04f9 0x9dc45843578e46 0x22c213bc03f0516 0x33521c5c8af1502))))) (q (q (q (q (w 0xe2c2388ccf180e 0x160402282770bea 0x149c29c85ed0bce 0x13cc01f81f901ee) (w 0xc14586bd007a 0xfcc45d403d8be6 0x22ac45688b3117e 0x22ac57b88ba807f)) (q (w 0xc2f9828b1162 0xad416d8cd683f3 0x2f2c662812b106e 0x2a4401f872f0dc2) (w 0x7e42fa88b1115a 0xf42f986bd1166 0xfe2f380030516 0x22ec52983f3117d))) (q (q (w 0x22c445588ad1166 0x17cc001828b007e 0x11201fc5e7007a 0x4ae2998f1d0a46) (w 0x3342022c01f0089 0x29a402241f9834e 0x9de0d381f916f6 0x232a18dc44f0635)) (q (w 0x17cc54888ab000a 0xa2c45685e71166 0x216a1c5c03d0006 0x3ebc1c543e58216) (w 0xa2c01e88ad080f 0x2e3c42d44158006 0xfc20a81a71026 0xc14585f31156)))) (q (q (q (w 0x22ec5c688aa882b 0x22cc2f9803d1522 0x15ee001828b0bce 0x1f7c27986cf04ed) (w 0xe2c0668039118a 0xf454888bb007e 0x10542f388b30be6 0xc145857b1026)) (q (w 0xa2c01e88ad080e 0xc1458fbb0006 0x151436785a48717 0x315c27985f51406) (w 0x20dc4db8813034e 0xa2c2f388b313f2 0x16940fc8aa2880f 0x69c20387371c2a))) (q (q (w 0x315c41b881309e6 0x294c45f89f9136e 0x22ec548838b115e 0xfc45588ad1166) (w 0xa2c01e85f30bce 0xa2c455403d8006 0xe2e0b4885a807f 0x3a2201ec5ed0079)) (q (w 0x347445844078216 0xa2c64c803c882b 0xfc001457b8006 0x29aa01fc03d09a2) (w 0xd942328f19110e 0x2acc01f800506da 0x3340dd8ee28b07 0x3c642e38c3304ae)))))) (q (q (q (q (q (w 0x186419d84650d4e 0xfc2c1861d0c3e 0xc58686ef0006 0x23140e68b0c807f) (w 0x22ca01fc003007e 0x179c20a803f1a3a 0xfe0018b270af6 0x1056339857914b5)) (q (w 0x1a94130811d0ee9 0x13345a9411d800a 0xfe01e8003007e 0x1b440ef457ba022) (w 0x15ee68e857a8b07 0x171e55d87450781 0x68c0028ab91519 0x22b445d82f51812))) (q (q (w 0xc2c1803f116e 0x23444564583807a 0x22bc45f88bb0986 0xf42f685830346) (w 0xad22c1c57b007e 0x105416d8e3119ae 0x22b46e088bf0e5e 0x1af445788bb0986)) (q (w 0x15ec01f803d0006 0x34742f685830bea 0x15ee00d8cda882b 0x1f1c444447b88f6) (w 0xfc0d180050ba6 0x143e087890226 0x102c8208ffd116e 0x10540d18113106e)))) (q (q (q (w 0x2a622c1c8af007e 0x105441b85050bce 0x160c26188ad007e 0x2b6a20acd1d007a) (w 0x22ba2c1cd351572 0x105401e85cd9b22 0x2e04264891e8bc3 0x1242f688ba8bcf)) (q (w 0xc14585e1007e 0x68c68a816c8bdb 0xfc2f686ef0d02 0x5b6001828b0936) (w 0x17b626784c3121d 0x5b60b68d1d0bc1 0x17b448684c91245 0x179c0e685e08bdb))) (q (q (w 0xf420a816d08fa 0x2c620b6c0030516 0x5b42f6803f0092 0x2134431803d082a) (w 0x10540b685ed007e 0x138c022403d807a 0x1b843978cd70e12 0x12630b8a42807f)) (q (w 0x29bc15d8c190c2d 0xbd45218319055e 0x24ba0b6c2590346 0x9a4146428b95b6) (w 0x10567d18924851b 0x185a271ca3d1089 0x1bc59445e1855e 0x1e4c33187188bcf))))) (q (q (q (q (w 0x2f542af8ce90f82 0x1454385e70a02 0xaec1578bd7132e 0x68c07182f504e2) (w 0x9a480245e784b2 0xab46ae403d807a 0x149429b80448bdb 0x17d651e88408be7)) (q (w 0x24da331cc0510c9 0x1c3c2be46779bb2 0x13c405e832a8afb 0x2a2205ec4911b6e) (w 0x357233fccef019a 0x238443246af857e 0x38542b780448d67 0x219a0fcc1f90b4a))) (q (q (w 0x3eb409546bd8d26 0x1b3e26887371a16 0x1aec3938b3f0e51 0x1b462b984c70e6e) (w 0x3c5238ecb2f10e5 0xf66346869107b2 0x347412c869310c5 0x1dfe54588c48e8f)) (q (w 0x552443c60b0e8d 0x65c40641558e7a 0x234601e886c901b 0x129247dc6bf16d1) (w 0x22d41b58465166a 0x173c24949bd807a 0x216a4e0c6e30a4a 0x2be421849f99b06)))) (q (q (q (w 0x2be409944319026 0x2a062bb82b494d3 0x229c54cc10910b5 0x3f9c2484aa3916e) (w 0x286a55cc8391567 0x13a257bc6bf08e2 0x2be601e86bb0ade 0x2892586ca3f1025)) (q (w 0x3f9c6984a258a4a 0x103c52d4b198be6 0x296e36185791352 0x408a593ca3b1165) (w 0x1a43e04b29819a 0x2f745fb855518a2 0x63467d8c310212 0x1a643698a7880d3))) (q (q (w 0x306c0344a798e46 0x63408581331eba 0x2cee0c68cd280d3 0x1f043ad82351665) (w 0x2ba599c5550782 0x392442d80af821a 0x2be72480ae967f 0x16a42d585751071)) (q (w 0x2d4e0c08cf88b57 0x16925bdcc130f2d 0x110441c82b50ade 0x94a2d5ce5f0b56) (w 0x216a129c1d103a6 0x1ef46f94b8d8ece 0x20dc7d78bcb0a0a 0x16f457647bd916e))))))))) (q (q (q (q (q (q (q (q (w 0x16f607186a30d42 0x3f3a576c30910b5 0x177e004831d0bbe 0x1182603caa31155) (w 0x10742c387950ff2 0x1b2e2ab86ca9823 0x8d40978c7f011d 0x23e037806b2072)) (q (w 0x13dc15a8a6d117d 0x2ccc0014c3189b2 0xe44199806b193e 0x161c1a5839d0742) (w 0x2cce23e8be309e6 0x4d4099802f0469 0x1eac599808f073e 0x1e443e089e10ee2))) (q (q (w 0x2f8c0d18e950782 0x2c82047c14d08fa 0x230404784db1862 0x22dc45386ed0d96) (w 0xd8c21880970346 0x1dc646381f4846b 0x8d61c3823510b5 0x3346868a370005)) (q (w 0x22cc51b8d46870f 0x11843f3869b06b2 0x1d6c3fc88c10156 0x1e5463c880b0f0a) (w 0x10bc56185870782 0xe7469a806f00d6 0x124c19984ab073e 0x22dc4538387190a)))) (q (q (q (w 0x13cc2e981a310f6 0xe34362836317c6 0x142c45f84f908e2 0x22b211ac235106e) (w 0x22dc45382351532 0x3a3a11ac363166e 0xc3454f40f581ea 0x101445f89e11122)) (q (w 0x152c45788c10cd6 0x151442d8d7702d2 0x163445d841d084e 0x229c11a8adb0b22) (w 0x234a11ac1a3116e 0x23c56d8591084e 0x8d445a8981106e 0x68c3768431012e))) (q (q (w 0x22b41b189a3115e 0xd6645388b70212 0x14ec56d880b1175 0x10c404b887b011e) (w 0x42445681a30dda 0x22dc36588c10d86 0xd8c4d188af114e 0x283c12188ba811f)) (q (w 0xba4176831f18c2 0x3ff43df85df1f9e 0xd6445f808f106e 0x22d434b85450a96) (w 0x22bc0d186ed046a 0x1b2c46083631346 0x2a02047c8a7116e 0x21ec22f880b14da))))) (q (q (q (q (w 0x13dc1ac42358d86 0x22ec2798235117e 0x22bc0d18a490b1a 0x42445683631346) (w 0x229c45b86cb1182 0x1c442ef408f811e 0xd667fe87bf168a 0x2ba047c08f10b5)) (q (w 0x17e42d940af8aa2 0x93612686990146 0x13442658c551179 0x3a9c5b587e6870f) (w 0x3a921c6c471081a 0xd341c6849100aa 0x303436182b51b1a 0x28621c6c4710982))) (q (q (w 0x34f41c644058a8a 0x16e45ab438d8982 0x31ca218c6ef106e 0x3345ff44618216) (w 0x76e0ed80028957 0x11822c3c2f3153d 0x3dc00145b3819a 0x1bbc2dc82bf01ef)) (q (w 0xad42988f7a8bbf 0x15c4754469796f2 0x6a473a80948e23 0x216c1798eee8f57) (w 0xf445a836b0226 0xad42268a288ff3 0x1c92448c57308be 0x301a117c66f045e)))) (q (q (q (w 0x216a392c8ad0c0a 0x11c420688c78b66 0x2bea392c7250986 0x35024c0cbff04a6) (w 0x324c4c049a395ae 0x22d445b88a710b6 0x68c4c0cd15007a 0x22b445f87251176)) (q (w 0x27862798b2c8e4b 0x11c420685df093d 0x36ac45f87250986 0x22dc45381088bbf) (w 0x1c96455885b115a 0x1c9430289811175 0x1c9659888bf115a 0x1b9c61480c50fcd))) (q (q (w 0xe342da82b5070a 0x11c46f78c0d06a6 0xf342bb902a818b 0x60c2fc8ac09303) (w 0x1c8a0c1c4c310f6 0x29a439a824d0dd2 0x644598887b1582 0x104420781010b0a)) (q (w 0x11c44d48183006e 0x260415a8dcd0af2 0x3144558cef09e6 0x1afc39284c30c9a) (w 0xde01e85df118e 0x1c9467784f30715 0xde01b88c1118e 0x1632062c2650005)))))) (q (q (q (q (q (w 0xdc6d5418389ee 0x196c623868e8323 0x9967cc831c849b 0xe2e4bd80d91255) (w 0x10460cb80db1465 0xc7c17382031ed1 0x3f7a101c2bb1d2e 0x943ac45df889e)) (q (w 0x4d40a9810f020a 0x960cb9029025e 0x92326c6031179 0x14440a94025858a) (w 0xb5e16b800282a7 0xa0e3c1c70005 0x9a407d427d84fa 0x3fe13480fe81f7))) (q (q (w 0xa078c0f10005 0x3e4001427984f2 0x98e131800281f3 0xa168c2d10005) (w 0xb6c00141cb8396 0x1c9656a800285b7 0xa39aca610005 0x30e40014a29993e)) (q (w 0x16062c0800294c3 0xa4eec9dd0005 0x364c0014a6998f6 0x28be51780029503) (w 0xa54fcc3d0005 0x32c0014ac19b1e 0x2b0e68880028197 0xa1d3c3a70005)))) (q (q (q (w 0x343400141df83be 0x2b5e1348eb495ab 0x1752541ca830005 0x3d8400145d584d2) (w 0x2a9e1348aa69643 0xa52fc26914bd 0x9a417140398072 0x84e134821285c7)) (q (w 0xa596c2691f2d 0x9a45d44b339b86 0x291e1348a46966f 0xa5b5cf2f0005) (w 0x9a46f64ba99a36 0xfc613483f0980f 0xa40bc269102d 0x9a422d40ed81da))) (q (q (w 0x61e134818688b7 0xa134c37f0005 0xd5c001437f9a5a 0x30647e781268007) (w 0x49e0cb82f514de 0xd5e1a28a2b1c41 0x28ae498803d1251 0x2d824edc9db1285)) (q (w 0x194c1bb4b6181ba 0x100c4f54c298b5e 0x30c636a87151332 0x30e60748f7104e9) (w 0x3ec261ecdaf13d5 0xc044f54c559b5e 0x14e40224c739eee 0x3a5456d4c7b8a4e))))) (q (q (q (q (w 0x154c2a486650c5a 0x199617a8a3d0e32 0x24dc532c53514c9 0x28f442185e70676) (w 0xb6454e85a08bcf 0x199429d8937099a 0x28f442185e71246 0x1a04473893d0b6e)) (q (w 0x251417a86530726 0x311c7a342d99c1e 0x3ac43468ee1052a 0x18944f989fb1e2e) (w 0x73443245e78daa 0x3514432466581b2 0x26544438a5293e7 0x14d43d54a9d918a))) (q (q (w 0xf0c21e8b25081e 0x15cc1d28b8314e6 0x17fc4628995153a 0xf439b84d10d76) (w 0x2aa2268c5170726 0x2e0c36186731f0a 0x27f417187348f57 0x39bc1d783610b96)) (q (w 0xf0c2b98095001e 0x20b41d2840f087a 0x145c39986c3098a 0x2564be8b83046e) (w 0x3fcc28b80f30f56 0x134626889890e66 0x16fa3d5c5ff0c99 0x1eac4b089830996)))) (q (q (q (w 0x16fe2688851058a 0x14bc5118f791055 0x20b65048c650996 0x27f63398c6d12d9) (w 0x16c2f18b330c19 0xe040dd89fd0832 0x1ad4223801b04fa 0x1f446c586ab0d6e)) (q (w 0xab415f8b6b0926 0x145c2df852f105a 0x18ac5048c650996 0x13444c187ab12c2) (w 0x1ba413186b880b7 0x24c33c80648703 0x51c06584e503ae 0x122c1d483ad0702))) (q (q (w 0x2e2c29781a906a6 0x15d4265843d0b52 0xebc03b84e480cb 0x2ea44dd840f00fa) (w 0xa340d48065092a 0xe4c443803d0242 0x10f42d48af70d76 0x15d45c5852f0996)) (q (w 0x1cdc5048af9008a 0x1eac02d803d0b6a 0x19621e8ca280b7 0x1bbc03bc5b9093d) (w 0x1f62688393110e 0x22ec42d90091ba5 0x1f4367817f034e 0x3ee203ec393110e))))))) (q (q (q (q (q (q (w 0x8b47d58a0f0682 0x48603e88bc8197 0x51e13182d104f9 0x75e25f84711565) (w 0x3932116c6c31991 0x3bd409180bb0292 0x192c2b986c308e2 0xacc66c42d1897e)) (q (w 0x2dd40ec872c875b 0x1ac425a86730bee 0x10661c186c50966 0x111e23884c11819) (w 0x2c4a083c0cf020d 0x3bc1e2448b8ae6 0x2cbc43a449f9bce 0x2d422dfc98b09a3))) (q (q (w 0x5fc35746799b0e 0x114c24585a312e2 0x122e739856d098a 0x3d940e083dd068d) (w 0x1ebc3158cb31ad6 0xb2479d82270f2e 0x25ac31589cd050e 0x40412c896f0916)) (q (w 0x2da41d983a71382 0x11f42628393161e 0x5844ac896708e2 0x89e739856d112e) (w 0x3542e085651d9d 0x1a7c351825f15fa 0xc1c4ac896b050a 0xd1e30482908593)))) (q (q (q (w 0x21b425a81010592 0x25c419980bd070a 0x1aa436184910926 0x15b444b8a85044e) (w 0x11c426284d91ce6 0x406a05ec00502c2 0x201c02c8c2f0ca2 0x40476084930176)) (q (w 0x10f45b3837d12e2 0x11c426284470976 0x89c05e8678844f 0x363205ec471120e) (w 0x11c448342279a46 0x742e7801e8593 0x2cdc07d84bb096a 0x11c426286a91b6e))) (q (q (w 0x1ecc614437d8592 0x31d430c862d0f2a 0x26321eec5650aba 0x194c80d443d9f72) (w 0x136642b83188917 0x47c6f08ba30971 0x173e2628a1b161e 0x1a541e9856d09e1)) (q (w 0x1aa408f832b0976 0x2e4c00d46198b9e 0x19e61c284c50976 0x56c385874314fd) (w 0x50e0a181f30542 0x7bc11888830351 0x1946fd8c2f0cf6 0xd1c0a184f1008a))))) (q (q (q (q (w 0x19e4258805500b2 0x1b0c6db84910c32 0x13142e786a90d7e 0x2f42e9816108e2) (w 0xdf41d940bd8592 0x2ec25d801f0ada 0xb24262801716d6 0x1afc3b240bd817a)) (q (w 0x3bc2e780bd03b6 0x124c1648471017a 0x3b1a05ec471098a 0xd1a077c25f0daa) (w 0x147c00f814395ee 0x1d7a0f7c0bd0a56 0x7ce199837f0376 0x25c44ac8b0712d5))) (q (q (w 0x217c0f9423192de 0x7ce36a86fd055a 0x7cc435904b12bd 0xc1c1ee8a1883e7) (w 0x7cc4b18877130a 0x261a0f9c333000a 0x7cc150c965087a 0x12540f782310666)) (q (w 0x2d9c08080bb1bde 0x126c00f84470976 0x13cc23884c50726 0x2f4295851f0a5a) (w 0xebc73780348177 0x11c41a88e05006b 0xd6247803483df 0x7bc223901b0541)))) (q (q (q (w 0x11c424a83330a2e 0x16461786510462 0xd424a835309ca 0x15c45b3810103de) (w 0x19465c84470976 0x11c42628517008a 0x14ac28f852d09e6 0x50c01ac0bb017a)) (q (w 0x164304883880b3 0x18e201ac0bd006a 0x3b843f887590722 0x224c5b787570f2e) (w 0xa142eb81d304be 0x2fbc4fd86610512 0x13fc82240599332 0x2ee4eb89fb1332))) (q (q (w 0xb1405d851313ad 0x3c5c3ea90168177 0x233c49140bd93ae 0x7be1038acc8287) (w 0x1b0c37385770e45 0x24ac2c3886483e7 0x13cc511423191c6 0x3bd47148e688543)) (q (w 0x236a164c0351622 0x15145f04347839a 0xd4e2b9899e86a3 0xdf625c85930979) (w 0xdfe19d8c910d99 0xc6442f82970f4d 0xf8431c43b385ea 0xb9e15f86fd05ce)))))) (q (q (q (q (q (w 0xed61da84391e21 0x150a1eeca5d1e49 0x13e47eb443987ce 0xb2c06d89e0887b) (w 0x12e659885908963 0x13c623a84730af5 0x23ac27fc58710d1 0x150e4aa8513929a)) (q (w 0x254a2bdc58710cd 0x28c443a45939936 0x139230cc98b0b9f 0x17ec6f78ac301e2) (w 0xdc45ad84a08cf3 0x27d21b8c54d0caa 0xd1c1fe44a18a9e 0x19ee3b8831887fb))) (q (q (w 0x4bc0ab817f1191 0x11c401a8c370d2b 0x216a355c101097e 0x15142b988c1138e) (w 0x2ddc0a546af8202 0x12fc01a815708b2 0x4cc11084368297 0x310c6f28b4f1b52)) (q (w 0x33c24984f3032e 0xd445588a7116e 0x11c40668123117e 0x2c3442d4157897e) (w 0x11040ab883716ee 0xd445581010296 0x20e4355414b897e 0x1a520a5c6af0296)))) (q (q (q (w 0x55e24980cd07ca 0x13cc296852f04cd 0xd425f847102ae 0x55e0a5864b1182) (w 0x48c133c99b117d 0x192c46084bf08e2 0x55c42d85450296 0x814081879e886f)) (q (w 0x3ba4597812f1896 0xe7c038806b1f76 0x216c61186810722 0x2f6c6b182668d2b) (w 0x1dcc199869506c6 0x2ae46db84911166 0x216c41c8437019a 0x55c2a285710ada))) (q (q (w 0x11c40a5864b1182 0x52e01a88ab097e 0x11c441c88c70925 0x1b5c5e24157897e) (w 0x22dc2dc8b4f0dfa 0x14bc41b88bf114e 0x22ec091849309e6 0x12fc0ab83f70296)) (q (w 0xf94676412388e2 0x204c2218b77106e 0x12fc01a88ab1f52 0x48c06681570ae2) (w 0x52e39c8dfe8247 0x229c45b858710b5 0x48c45783fd02af 0xd9428a8a508247))))) (q (q (q (q (w 0x158c1848301203a 0x2e2473c8af31cee 0xf9681d8a5084cf 0x22dc2a688a5167d) (w 0x48c45881a307fa 0x1456025875a886f 0x2cd42538c1b0266 0x163474684f70782)) (q (w 0xff445388b71c92 0x10dc09188b10346 0xff609188b11aa6 0x60a21bc6cb10b5) (w 0x155c611454d8a92 0x1a5629c8d2a8ac7 0x16444ce83fb19fd 0x1aae28586fd0dae))) (q (q (w 0x194439682e91c2d 0xf84348868b0486 0x125c19986211d2a 0x12f4080812f019a) (w 0x2b6c047854509b6 0x22ec0d18a49085e 0x22dc36182350dc2 0x22ac238847d114e)) (q (w 0x14ec0a681231162 0xff44578157117e 0x12f45c688c0897b 0x3ef225ec1231162) (w 0x125a11ac23508be 0x33b40668c79104e 0x564080806f00d6 0x142427c8545045a)))) (q (q (q (w 0x2b6c524808f09e6 0x1b0c11a88bb085e 0x22bc23888a7116e 0x22ac0ab88bf07fa) (w 0x22c425e88370332 0x10dc460408f8246 0x229c45b808f086f 0x22c2047c1231162)) (q (w 0x15dc4e044bd971a 0x21ec1c683851972 0x13040ab88bf181e 0xff44578471011e) (w 0x229c45b86ca811f 0x23c46081231162 0x2174667408f90b6 0x1afc2388ce519aa))) (q (q (w 0x130c39d88190bf2 0x20da091c08f117a 0xff607a8a81027a 0x48c284cf871175) (w 0xf445a855707fa 0x48e42d808f117a 0x2a043f38b371afd 0xf42778ef501ea)) (q (w 0x23c45e84c308e2 0xff652d8b1881eb 0x8d439789810c1e 0x3d445881231182) (w 0x1afc2618471007a 0x289207ac08f117a 0xe343978cb90bfe 0x130c607860510f6)))))))) (q (q (q (q (q (q (w 0x48e238808f117a 0x22c40918d831181 0x48e30280351176 0x22f401e88b501ea) (w 0x22d207ac85b011e 0x22f442d803d0246 0x142445a4123811e 0x3d40a48545007a)) (q (w 0x22f423886bf0986 0x5a21c6c85b011e 0xedc1ae849109e6 0x3d40a4800f0b0a) (w 0x216c38784710d7e 0x23c45e84c30bf2 0x291a0b4c38d0246 0x1a5c277c27902c6))) (q (q (w 0x33540b488b10592 0xe3439d85f91032 0x23c45e84c308e2 0x48c07a800f002e) (w 0x15e458c860e802f 0x5c46082351302 0xf407a81490246 0x22f435f84c308e2)) (q (w 0x16cc0014017811e 0x216c570828d05ca 0x354446e852f054a 0xd6c39b86d1150a) (w 0x21ec4608b050ae6 0xd435f84c308e2 0x22f400b80371162 0x275c45f4003811e)))) (q (q (q (w 0x14bc2dc84f30006 0xdc458887b150a 0xde00b808f117a 0x151407ac99b10b5) (w 0x5c45f80370247 0x279c40940038006 0xde1b58626802f 0x19415a88ab0886)) (q (w 0x5542d0841b0392 0x133401e88b50e7a 0xc457808f117a 0x69c5dd883682ab) (w 0x22d4455836b16be 0x22bc04788bd007a 0x5a645f88bb0006 0x13a40e4c0650b41))) (q (q (w 0x2dcc46086bb0e6e 0xf40aa88bf02d2 0x22f42668003115e 0xda0aac85b011e) (w 0x1684455841b08b2 0x22d40aa87411c8a 0x133400188af007a 0x22fa01bc08f117a)) (q (w 0x169439e87370dd6 0x133400188af006e 0xde42d808f117a 0x110c2d580171175) (w 0x1cdc26688390b52 0xc4578b731182 0x23c45e852f106e 0x216c01b852d117e))))) (q (q (q (q (w 0x5a42ff8b26802f 0x22fc04788bd1176 0x5a63fc88aa82ab 0x16e400b81550c0a) (w 0xdc279852d0a5e 0x22bc04788bd10b6 0xc6d540178006 0x23200bc0171162)) (q (w 0x3f0a01bc6050bf2 0x1aec5b2408d8f7e 0x230419c8a1882ab 0x2654146827913da) (w 0x151401e88b50a5a 0x23c45e8681002e 0x5c001857c846b 0x13cc6bc42a5846a))) (q (q (w 0x4cc60d89cb1d32 0x44c47c81071652 0x229c0ef88370346 0xe4c3408003115e) (w 0x22c401e88b5099e 0xa94460872f046a 0x41e146808f117a 0x5c2a2901f10b5)) (q (w 0x23c45e803d116a 0xc45781071156 0xc01b88ae820f 0x23c45e81071176) (w 0x230419c8998820f 0x41c45f80170a8a 0x16cc5048168846b 0x15d42b7885b056a)))) (q (q (q (w 0x5c00188af046a 0x22f408381911162 0x40247744003811e 0x216a00bc1a710b6) (w 0x82c346408f9f0e 0x41e15d824304de 0xc5a0b4c2af1f95 0x8d6121868d041a)) (q (w 0x27a207ac0f5117d 0x22c4254826f855a 0x22ec07a82a5971a 0x191c15a40f5811e) (w 0x294c4ef85790aee 0xa9c45e819102aa 0x3d4460800310f6 0x1b0c2b98a7285cb))) (q (q (w 0xc43d8a530e66 0x283c7bb87a286b7 0x55e0ab88be871b 0x12a6458835b86b6) (w 0x3d607a88c105ca 0x3be2172d0390269 0x2f8442d44cf85f2 0x22c21adc35b1182)) (q (w 0x229c45b835b1532 0xd6e00188ad1156 0xd6a274c0b9115d 0x3d607a88b50bd2) (w 0x107c345435b95d6 0x15f601e82908a13 0x49a2d2c56510b5 0x3aa093c1970c2a)))))) (q (q (q (q (q (w 0xe4c30945a98f66 0xe3a2d5c57d0d02 0x1afc26388fb1232 0x32fc7d085a08b67) (w 0x283c45f83d50e7a 0x81c42d855d18c6 0x10cc347868b1026 0x131c2a288a7116e)) (q (w 0x16e459745e99162 0x16840d3873d10b6 0x17a4409841b0b46 0x16ac26385a50866) (w 0x3d42a28aeb1162 0x10ce2be88b50ca6 0x216a2d5c2ef1169 0x188a180c5ab0602))) (q (q (w 0x936329824d1cce 0x10a44fd8be915dd 0x79445a8653114e 0x216c18485650aba) (w 0x3d42be83010866 0xc04219824d0b6e 0x359a0f2c57d116a 0x27ec38a88bf0da6)) (q (w 0x19840f288bb15da 0x22c2180c57d116a 0xe72180c30106b6 0xc62184c335084e) (w 0x16545d0435b89ba 0x10ce35884b30b42 0xa960f282a51175 0x11a41d1836f1e89)))) (q (q (q (w 0x12242418cbb1126 0xdbe53d83e30c72 0x143426d8b6f1b69 0xeb43c987f706de) (w 0xdbe36a82b30586 0xf8e36a8fb71119 0x32f479a84030159 0x1f544eb850d07c6)) (q (w 0xa9445f836f1e2e 0x229c45b81e50602 0x3d42db8003115a 0x3dda0f2c57d116a) (w 0x216c2b28cab1542 0x114c2d1817f191e 0x288c40988a7116e 0x20dc28188b10a8a))) (q (q (w 0xa9600188ad0a22 0x31ca180c5a501e9 0x18cc18089eb1636 0x22ec32985e71a4a) (w 0x136c45884c5054a 0x229c45b85030a1a 0x794455849b01ea 0x15f445a8003115a)) (q (w 0x15941e042a58daa 0x1e6442d83018aba 0x1894692829515da 0x83445388b70ca6) (w 0xa5653d86d50dfa 0xa9414a85fb1175 0x22d40f288ab01ea 0x1ecc1bb42958afa))))) (q (q (q (w 0x32bc38a878f0d36 0xfec44d895c854b 0xf8e39f8de286df 0xa941268f9315dd) (w 0x22ec32982fb046a 0x15742b288b107c6 0xa5445f885b0aae 0x15142db88a7116e)) (q (w 0x15f445a849b01ea 0x22f20f2c1e51156 0x2c0a126c2a70bfe 0x22b441b87bd0a0a) (w 0x155442d42958006 0x15960c988d289bb 0x22dc6a18595968a 0x22b445f8503114e))) (q (q (w 0x109c5a045a58006 0x12e621784b88b57 0x22fc28185ab0b4a 0x15f445a849b01ea) (w 0x22b412688ab03ca 0x12e445d45a58006 0x9342d288ab09da 0x2d1225cc1e51182)) (q (w 0x12e427a85010212 0x126c07a88a7116e 0x22b412688ab03ca 0x12a407a84dd0006) (w 0x13a407ac1e51182 0xf2c003115a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1745064),(2,67),(4,53330475188253),(5,4990042282019735149658621567631494),(6,1805979735667294212),(8,1237125),(10,119860593524869),(11,8301791526427919638641),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,1040401341031989345),(18,37783101304549962533806100),(25,7674638256168252850309),(26,123709488275657),(27,9335174030109695082583),(28,626466576951911978840079106100),(30,2040039),(31,77078356174462170498187452),(32,7637744768020833730696),(34,131956026753228),(36,314468810276103404803521347590),(44,21104030011616605075653977983905267734),(45,77077876451015018109108344),(46,4612194980716322824212),(47,42374193250204170676192972030906482820),(49,15435874327),(50,1080987620258488521),(51,1769950940997263366),(52,37783064411064565169143839),(59,16912810140),(62,77078208559968936361361528),(64,1207024624592855044),(68,8301958159064376705157),(70,2576145826152495624826925770776608),(71,756674563970752606),(74,631425893449107672498221777097),(76,69827377897532),(86,8523726907),(87,4612163453320042184735),(88,56631425908743),(89,13540410107939457957927),(90,10404368998033204142103),(91,2271810634803806764752605657825289),(92,8120885333),(93,21104029996760417651668833476456726557),(94,21104029996758301994582019126065594396),(95,609134811717862121814629720211),(98,12013690932),(99,68010268680581851062206621),(101,11510719344381843681691574312194583077189574934572),(106,572024230469156911),(107,14647097636781151133702),(108,139102516093015),(114,9408979015306290380975),(115,46733808017437),(117,98531217821736868141146180),(118,1080950232232017972),(119,2576175535806227546357594484736031),(120,117107988783156),(121,1139547059529613432),(122,125908847091880),(123,117108525670452),(124,117107988668468),(125,702643465285042229),(126,10939580516),(127,954845044417790005),(131,508967234589573165),(132,3911146639524423548959),(136,18611342091828325623268568281328533508),(139,140200551669881),(141,56630687899679),(142,215426956971326925026759974916),(144,77077876451008418824749176),(145,122606821826685),(147,38387305811307161349931014),(149,1080987620459790493),(150,3556843525),(155,1139537164662710374),(157,3557031941),(158,572010482547023901),(159,5172559208745083154613084496306308),(161,117661972291668),(162,9408852908469007302810),(163,842263300809064500),(164,9076798002144061571207),(165,1148550411231813822),(167,463926290983280672),(168,3763487111394867273767),(169,37782068079683264107937804),(170,9408979025201693687970),(171,2064552),(172,609133602644441458771784630280),(173,1080994217999245484),(175,20937612818534210775861838628795260994),(176,1031445275377049801),(180,3959857172),(182,4685950432364330393606),(185,32038969473756370651242500),(187,9445872508949924913213),(188,563017030140936269),(189,34156065411128564165902358),(190,463924642991120452),(193,563003286044237856),(195,702630264903557149),(199,69827377619015),(200,138555176583265),(202,572019281995808830),(213,463924644199129120),(214,32040223843353881234153476),(215,436900846203641888),(216,4021845115616411033608),(217,391859351230611484),(218,8214690355266556165292224770646037),(219,1783521666820161580),(220,77077913344508114605678737),(223,486444291670253573),(225,1315079681447600132),(226,1315106069726666756),(227,95119098552372),(228,633897843965326331746319007945),(229,125905424130100),(230,16979255381),(231,572023680243908705),(234,1324114368627269638),(235,69219305198682468769243342),(236,105014636109975),(237,1013428127953821748),(239,1153060607123234868),(240,10939785303),(242,125908846706809),(246,1806001728584532012),(247,55531914272813),(248,5387052824446863056925),(249,1153061708313092311),(250,1819524075560099884),(252,5192928280498714375092290679185553),(253,69825498578975),(255,2028451431934945550567630908325894),(256,102266259734690),(257,68723033874464),(260,486444289657118765),(263,1148557008301678808),(264,4094124063),(265,5071211535724672348083226269925429),(267,279806489139381418888288976900),(268,130302598029444),(273,4685981959758664695830),(275,4990007617582904262690735348285575),(276,1139528917520589001),(278,9408839394920943370390),(279,633902378359595188228338614447),(280,14228103252),(281,8855473099851636269140),(282,62129789452333),(284,131957436235919),(286,53330475081745),(288,55528894382125),(294,15369576616),(297,262474421304599456974683562005),(301,126450682789917),(302,140204712419449),(305,12550823988),(306,4685981953712290398240),(307,21104029996758301699434112847670951967),(308,9335020892328060756020),(311,12684951679),(313,2150183024433192951147304811921412),(315,633897843965317322347839201425),(316,12684795956),(317,33853833920188962826453008),(318,846774597487591476),(321,567510184340676681),(325,8855391971834075971657),(326,1376309),(327,555361594274298058086255763462234984431660),(329,77078097798420454123036742),(330,756690505815547936),(331,4094124054),(333,980486293956976729561779175490),(336,68010268680579649086038109),(338,21103725760616362507641567295012454444),(339,1376377),(340,9445881518899099820187),(346,119860593524904),(347,68723436593188),(348,9445881502405955821775),(355,9371648620262064889941),(356,9335137992516717682876),(358,77380661366789332052598982),(360,9408979012007084335266),(361,117658213859388),(363,103915459944500),(364,42540346714985341577200997878750322741),(365,139100905775156),(366,1139514621251829917),(367,495452589698629695),(368,74357129233564145680179283),(369,633902378211994207990429483061),(370,14647043593584213393426),(371,110016861820450416187842604),(375,572019281995743291),(382,7583686688),(384,123315119551120690450546719),(385,252559717614706628177313210372),(388,436895898267099206),(392,8523409194030192042134),(394,314470925859556380640910016543),(397,68010268698602297154052241),(400,80273342496835),(401,1013431426489106595),(404,224307217989731),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(412,17047027775),(415,279806488991789446951831076893),(417,17614238573113873849913672600012554271),(419,8322211925),(420,11953940561512800755716),(421,97926681115946059326627910),(423,46734143561745),(424,14966317087),(425,77380661308242536896782496),(427,454910295165534213),(428,83069744649757614948285411497329967515844989002432541),(429,4161118240),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(439,508967237408383021),(440,508963389251969103),(442,802215372107708032169250717765),(443,98531513046213137300832328),(444,12027736546106405347334),(445,12027736550504854511622),(446,77682560721752317327098006),(447,4612140928723895951396),(448,9408947487359112798260),(451,1013429226660233303),(452,69827377635407),(453,558512881428783188),(454,20771337580030681127386425495774412844),(455,1035941177416278150),(456,55530236723205),(458,1819512527668027438),(466,77078356133924276428005582),(467,544758000333999643854560608308),(470,1842040974185308206),(473,314474250589811576729480953878),(474,2535578529251761908807683696590852),(475,139653010940109),(478,77380661308244735987212496),(480,15053020595190753755202),(482,923326993851793540),(484,3726683708984293662752),(485,932334193106534532),(487,4685981958110806786071),(488,986377388634980484),(489,119860593524899),(492,2292179711394395754880083071205420),(494,2150185507567564412954014323359748),(495,33853944789817235360546820),(497,76473450434700800018800841),(498,18611443550928946961350890222418149422),(500,117108928127037),(504,5132066196407398642239044331307061),(505,4612194980717128228937),(506,2515298598550835377058386100469804),(510,348491518001472827187379911062721333469394),(514,1004372543476129854),(515,253960),(517,436896997912944662),(518,972894631594926228),(520,3557138461),(521,9445746396066402181280),(522,123159530176565),(523,77380661294669607016644630),(524,77077544396112542662516937),(533,1153061699252314185),(536,756690507829059669),(537,348490853245451021248658852777521762197704),(538,1139548152262303761),(539,1144006671443173442),(540,9298167940976811319452),(542,2150175606465101724096830399414301),(543,12839492374438441811996),(547,1148536116775346377),(555,901257829432690476438627319828),(557,85771907293237),(558,1787969188669947924),(559,1148557009375387855),(560,253972),(565,80273342496881),(567,15052948535398095282194),(572,558512880086581315),(573,609134811680946110720869097650),(581,69826572509206),(582,68727664943149),(590,77380144799411771899355281),(591,4462664967283202742408972254486662),(592,572017632325853206),(597,9999482911),(599,9076816019291618295955),(600,121504423911453),(602,999917878962077846),(603,4686022487208381456452),(605,1013428127551529110),(606,15033761919),(615,69826572435503),(616,136347965653052),(620,9335178530961012277280),(624,563012081533165641),(625,123155772080181),(626,131951194325124),(627,1130525566757953671),(629,1179681),(630,1148557009375502556),(631,626465669888815064320425762962),(632,117112150016204),(639,1008875043122053186),(644,508967238280798281),(649,15033409632),(650,15089756444153048276996),(651,1966243),(652,1783494178089844768),(654,9335160511064878801074),(670,21103725760616362950399457160266629164),(671,6510051376),(672,8265136760400524206236),(673,16913268832),(675,53332421566486),(678,572025878663094304),(684,1824004582758588422),(685,1324114367016493062),(687,131948576776265),(689,69825498406943),(690,170159794802600683508923542220938448224287),(701,963839046848266306),(702,1892520),(703,436900847076106313),(704,8412688192242478899252),(705,279806488991766926205049651232),(707,68726590816287),(713,136354475212887),(714,11510719343019883385653324066066808443518933631042),(716,572010485164662857),(717,32039928803546090068017158),(718,8523620412),(724,118478493845378249523798084),(728,119860593524766),(729,75264118786714899630899400),(730,15436906723),(732,138549740666941),(734,55531981676597),(735,139654620708924),(739,262472608100423055157999714336),(742,1121515615501860936),(743,136347965653079),(746,1008859098793811989),(750,463926293533294599),(751,8302016734450324480084),(752,262474118187642284387105824774),(755,38388006967750141965844546),(758,12684615712),(761,1139542661952872654),(762,116558702215221),(776,12684894270),(778,122406432757871135072337926),(779,32040297616812779986280454),(780,139654620708951),(784,52232104517700),(785,67627347927078),(797,13429788193594314162220),(798,37480722248663321169739820),(799,139103590449315),(805,1148541614467752086),(806,136354811420792),(807,1135037413527748780),(811,62129319985199),(817,954832947373678676),(818,139096341798942),(819,171520924371703910905134335326793866002450),(820,13503584176538181550126),(824,626466576952128180762808254664),(827,123159664394293),(828,8449577176790337634356),(829,14905541237436584525856),(830,1080995317645164718),(831,9187469458837173411893),(833,8523235350),(841,409631),(842,64382863906313925882445969),(843,5192923329040788679467652812701856),(853,4612122903879153352733),(857,116554071703605),(862,14362001458),(868,76473745681688469708644552),(869,572015433302425631),(870,454914145604149284),(871,77078208559968936361459869),(878,69823015378970),(879,364824557313466377),(882,1035913683047981077),(886,436892599463444511),(889,2211045120614873819911350741155844),(890,563017579627978772),(892,21104030014093391627327606410210394158),(895,110621361578704934185582662),(897,77077913344507014758506641),(904,75264524615085071064031439),(909,139649252040791),(910,131949919076412),(911,20771337609746077662833545067477958688),(914,851275997957562420),(916,1153061708313116862),(917,9298185943824139460677),(922,1139514621251829812),(930,436895898267099168),(931,136902620815432),(934,1751936540138848260),(935,68723637968928),(936,1769950938648330244),(937,1787965337157812228),(938,50583239548948),(939,1751958533056086060),(940,1823994134176776196),(941,1842008532686258180),(942,563000536660680724),(943,56631627382820),(944,454917441991213061),(945,3252489),(946,2031669),(947,8523620383),(948,3350793),(950,1116978477548609557),(951,2150116177182228783602249861595154),(953,1067478469435760772),(954,207993875794555023565875363844),(956,9076811516241478590662),(957,3350811),(959,138555175903285),(960,3252517),(962,3350821),(963,20771459326487225480858085001590751248),(964,3252519),(965,252565763055637102945328340998),(966,563005484463398985),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,1842030525603495980),(975,2271773491464582780496249394085892),(978,3219773),(979,307041168527758110209454997532),(980,80273342496875),(982,3252549),(983,3318085),(986,3252551),(987,3285319),(988,3318087),(991,14942340130748496445506),(992,14610298737421724516418),(993,14757823148216879308818),(994,10939785276),(995,161635055099923),(996,1010196855158174857030407831584),(998,1148557009039925468),(999,1842034377115516977),(1001,262470492295739760873408970758),(1002,68725852823612),(1004,2515281263158786803703400460992540),(1005,3318109),(1006,1842018981268070406),(1007,563012082607030340),(1012,1026900988382969956),(1014,900800198816596040),(1015,954843394345042004),(1022,1134987379439861884),(1023,1143994578694602878),(1024,4990042282926540199340384112410758),(1025,10810246937490305335305),(1026,963850593599782998),(1027,1035908187637710950),(1028,1008886589873487968),(1029,77078356160951921304895650),(1030,10470162465),(1032,657604719426961424),(1034,486444291267928137),(1035,68727664894005),(1036,77380587593325485431103688),(1043,108308271325257),(1047,4686036000755170132021),(1049,563009333827764284),(1050,572019281593180191),(1054,309519165997544756919897989124),(1062,6510272543),(1072,80273342496798),(1080,17614238573116594006839822205619388460),(1086,77078356160943125211873442),(1087,4094124070),(1088,77078356160943125211398301),(1090,32040260898990309553471508),(1091,16711491656),(1092,14647043593584213409810),(1094,68727664525357),(1096,631425893485978638799280464040),(1098,6912622639),(1100,572025878663061551),(1102,1139532216055480416),(1106,436896997912944672),(1108,9335137992517186986129),(1116,563003284902903825),(1121,67793163363561775000773786327532978220),(1122,16913473660),(1123,1376405),(1125,250089580302844542223214968852),(1126,68725986951197),(1128,16710942750),(1130,58830650777673),(1131,309514329667076999896671682592),(1132,314474553042897657137050665020),(1136,5838905375),(1138,454900949786730532),(1140,69827377405983),(1142,2150098844208105591415719610859524),(1143,7181492294),(1144,1117012568181407864),(1146,5838880799),(1147,270245116848013317),(1148,6912925703),(1151,34156065411119766730620934),(1153,1116972980930379896),(1156,6510051359),(1157,633901773527669425848832401556),(1164,9076811514592278274183),(1171,1139536064412590180),(1174,3154378774),(1183,53332018634781),(1191,60480052338695),(1198,62128782958640),(1204,7583809553),(1210,563000534983155748),(1212,69823015157791),(1214,1148557008301646014),(1216,77078097834465200302645448),(1223,4026794015),(1224,4026785821),(1225,463922444504809545),(1226,9335174029560744943764),(1227,46732801212438),(1228,69827377741886),(1232,69825297276990),(1233,563000536660934685),(1234,46733271146546),(1235,5704745013),(1236,9408812373322977894598),(1237,56629546762262),(1238,8523538485),(1239,5838544903),(1240,5838733332),(1241,572024230469492798),(1242,393247),(1243,563012082606874641),(1244,32038969469262118080741398),(1245,1153061708313116883),(1246,1121488672031154249),(1247,5839167517),(1248,5131999341297973902823682334802054),(1249,40134322077713),(1250,37782953708079374922121269),(1251,69825296850966),(1252,8302007727800893079709),(1254,4161183766),(1255,116553870180384),(1256,1139532212699037724),(1257,959356339216982078),(1258,17614360275001251874132284809991962628),(1259,69827377725500),(1260,138546787295285),(1261,1144050659156230229),(1262,7969952822025367101492),(1263,1148557009912430812),(1265,1153060609405583580),(1266,60480052568134),(1269,2150173131189928875084353894891550),(1270,1148557009912299708),(1271,52232909922372),(1272,8523368657784919367830),(1273,139102583947294),(1275,138552693194805),(1276,756674563970752609),(1277,69827377872958),(1279,1148557008704381135),(1280,8523825246),(1281,8523849822),(1282,1148557008301686972),(1283,3557064724),(1284,1013427027905683604),(1285,15369576611),(1286,33854018585804027250196524),(1287,262470492037476332793191841836),(1288,7933005284632488460420),(1289,18777495630926100867437439511335174181),(1290,486445391383535689),(1291,139102583545977),(1292,572019281996005438),(1294,9445872508950931939516),(1295,9445872508949925167261),(1296,7969952819276588228755),(1297,68010268698602296885616785),(1299,9335052421375286984858),(1300,8117535783463230349364),(1301,116556286443604),(1302,1148557008301629628),(1303,9445872513899069415476),(1304,8523538463),(1305,29140078297108),(1306,46732801359901),(1307,3557007380),(1308,4026966036),(1309,563012082607030332),(1310,434205),(1311,40134254968849),(1312,7969952819276588228756),(1313,8523235366),(1314,69827377725493),(1316,508960090515644448),(1317,69825095983126),(1318,68725651447861),(1319,13540387581146570522690),(1320,2271904730338006202848682145497134),(1322,69822209851423),(1323,69825498316831),(1324,4161183782),(1325,77380661434343326463181007),(1326,32039670540121858879045636),(1327,1080925488924762133),(1328,4624934147632914851794180778467380),(1329,959382182504931349),(1330,633901772973947279885489176629),(1331,68723033767967),(1332,77380587498732847335899188),(1333,454914145604223049),(1334,1148557009375371469),(1335,8523218976),(1336,6912614447),(1337,77380661434359819607441570),(1338,623989487689483388551901184148),(1339,486444291267928132),(1340,42540468488705584999568901700238418012),(1341,69827377856604),(1342,69826102698013),(1345,76473450434668909953187892),(1346,9187478468785342161058),(1347,454914145604149268),(1348,8389042196),(1349,8389304373),(1350,508960090381426720),(1351,3557081119),(1352,954873083440439365),(1353,250089580302844542223214944276),(1354,1148555905367113890),(1355,68723033899040),(1357,69825498636358),(1359,8117535783463565893684),(1360,8388976657),(1361,92365486989385),(1362,10133700616),(1363,85767611654165),(1365,1139536064413335652),(1366,103912238432348),(1367,8855464086055177527368),(1368,5839142982),(1370,9076816018191838306482),(1371,1842018981268160520),(1373,1842018981738201120),(1374,68727664648261),(1375,5704687652),(1376,756691059061342260),(1377,968391031362986036),(1378,53332488560657),(1379,68726724927508),(1380,8523751441),(1381,9408979023553701355727),(1383,5387052824447534465111),(1384,67627213692996),(1385,900789752851865672),(1386,7859209280796557885492),(1387,103915594154037),(1388,563000536661000252),(1389,62128917282889),(1390,454910296977907782),(1391,10810269442293295915054),(1392,1564845),(1393,9194176532),(1394,138546988941409),(1395,436895897662758932),(1396,6510329936),(1397,92367500353631),(1400,1148557009912316094),(1402,32039928803546089866297350),(1404,9445881520549575532763),(1405,311327),(1406,69825297104947),(1407,8523137055),(1408,477434892520013853),(1410,9408852906269715611783),(1411,572025879736918108),(1412,122602056810528),(1413,4899209223),(1415,74357239914028594649202823),(1416,9335137998564702724284),(1417,77077913344508114606137545),(1418,5704687645),(1419,1139537163924217958),(1422,972894631594008597),(1423,62128917299273),(1424,9445881522747390451764),(1425,68725584339004),(1429,139099160354837),(1430,860291444220592181),(1431,8523317279),(1435,702644564997996597),(1436,66498779337643682792120370),(1437,6509813768),(1438,633901772974213054940499288148),(1440,68725986992208),(1441,1010196855158174859230102298690),(1442,2555846082063747991168796903096350),(1443,20605326109423714648438051064108302364),(1444,1026889442101403678),(1445,43985364615173),(1446,972895731307806868),(1447,8389001245),(1449,5704507421),(1450,9335034403677772824780),(1451,572025877857533981),(1452,4899110919),(1454,633902378359595112352035946518),(1456,3911124121526622298141),(1457,562996686692261908),(1459,8523409190731657134287),(1462,56631627227183),(1464,1315106072478261252),(1468,77380144799408473029337248),(1469,262463237744553761984366157830),(1470,563017031214735420),(1471,6509953055),(1472,138552828133500),(1473,1148557009174143191),(1474,109408319979558),(1475,2048733841840828639861489692385284),(1479,4899201041),(1480,69826438160422),(1482,572019282197102623),(1483,126457260597391),(1484,9408852906269715611798),(1485,572019281996062765),(1486,9445881522749001416890),(1487,56631627399206),(1490,633902378211998707192077582498),(1491,1135033560404377661),(1492,972894630654926900),(1493,10469777441),(1494,62129655373872),(1495,8486484176836352336015),(1496,495452590437032015),(1497,9335065932723589333078),(1498,9408924968811891458255),(1499,13422362687),(1500,42540427933789595742189732397735125202),(1501,8388861981),(1502,2150190453584585924434242635489284),(1503,131400163344446),(1504,9408852910117939150934),(1505,262473816140686350512724017158),(1507,2576145826152643252826559937527852),(1508,508960089106317320),(1509,53332018757661),(1510,9445872500154771898583),(1511,382843355748802580),(1512,3557007382),(1513,9408956492909435781240),(1514,218257487486980),(1515,69825498669118),(1516,123314603042287727034376258),(1518,436899197338517535),(1519,1139533865389334624),(1521,51132458672198),(1522,7584178224),(1523,34088216174613),(1525,51682885287958),(1526,5838979091),(1527,507923),(1528,53332421550148),(1529,572010485097603104),(1530,4685972950912223338535),(1531,46731391918099),(1532,1080994217999442092),(1533,77380661402831324217827543),(1534,572025879736737840),(1535,2147737620),(1536,68726725288027),(1537,309517050082244055185573969926),(1538,69826371133471),(1539,4624924244112600568734388795244597),(1540,572019281593229374),(1541,9445881522749269713084),(1544,1416263396513094116433585431682831959747797058),(1545,1823994134915096582),(1546,74356907868128918664896622),(1547,572019281996062790),(1548,8523227183),(1549,2147663877),(1550,8301940153461960220805),(1551,1080981019094589574),(1552,508960090381459488),(1554,131948912320545),(1555,131948912320532),(1556,807175293178268790661612945480),(1557,4161159199),(1558,563012082607079492),(1560,21104029996758301810123584488713207838),(1561,16912310332),(1562,4612194980717128228900),(1564,46733271146501),(1565,8389484636),(1566,17614218290706688381977924330357768212),(1567,56631426162767),(1568,68726054076475),(1569,8389361723),(1570,9408965508355497582782),(1571,69827176046639),(1572,10805239828),(1574,307042983687519092713074475052),(1575,109406776270916),(1576,2271892346101135253292025345753104),(1577,1040453574143418569),(1578,144295676237469191225163156114291038543892),(1579,4612194980716792684617),(1580,2576175536713622981926657091674158),(1581,4899127313),(1582,1144031967324389497),(1583,963886878959804444),(1584,9408979020803647135934),(1586,9408956494009484279928),(1587,68726255427661),(1588,68726255394893),(1589,77380144799410672321093833),(1590,59380540940324),(1591,1035945576267456614),(1592,463924644064911433),(1594,59380540940356),(1595,55531578957860),(1596,20605184100368234123130393486312914948),(1597,1080985420899664029),(1598,8523595835),(1600,454917444675936324),(1601,56631627014151),(1602,990910129817288852),(1603,12684083232),(1604,9335047910078071242909),(1605,572024229395554336),(1606,68727664844845),(1607,69827377455136),(1609,68723436421151),(1610,53331213451281),(1611,5704736821),(1613,136347495702615),(1614,1040449725718405270),(1616,972895727079120967),(1618,47833655009297),(1619,55531042119757),(1620,572024229395554366),(1622,7181475908),(1624,3355754527),(1626,8301958157414907936913),(1627,1148557009375428796),(1628,8043748802220925706402),(1631,1139547610023682263),(1632,69822209974304),(1633,2576145826152753955805151369797664),(1635,8389091360),(1637,2576128491365168170659189658861612),(1638,50583642480708),(1639,9076770979996205965462),(1642,68916741670855888258367620),(1646,77078097798434753949089938),(1647,9076798002144061571218),(1648,572010485164277791),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1653,105785658223679725256687646),(1654,1946337300),(1655,1121517267924459668),(1656,1148557009912430780),(1657,252559717541009732121359597572),(1658,563012082606932016),(1659,77380587498685013277876277),(1660,46731391918109),(1661,563003286044188704),(1662,7181320242),(1665,1139528367697264668),(1666,4612194980717128228932),(1667,74357129229057803179671686),(1668,68723637854240),(1671,5704491016),(1673,5839167541),(1674,68727060406304),(1675,139646433140789),(1676,76473708756679523212951740),(1678,16711491636),(1679,633902378470248625024578281678),(1680,1117003217701371920),(1682,572025879736934462),(1683,15089819494550180372486),(1684,4624924243810295344893577338617988),(1687,1753111),(1688,1121517267924459716),(1689,16107003984),(1690,436892599463739424),(1691,1842000837849948164),(1692,32988368994321),(1693,436893149621911583),(1694,1148538315999994054),(1699,10773353456489376153604),(1700,56631627210784),(1701,16643981375),(1702,563005485335814217),(1703,55531511914501),(1706,436900845800652817),(1707,454910296508039221),(1708,53332622876701),(1709,77380587498748243787415740),(1710,8523317280),(1712,572025879736934494),(1714,1010196854899879905402200621122),(1716,2292174750566298643892207100289030),(1719,454910296508121096),(1720,563012082607030325),(1721,130298906689604),(1722,5192923328738667936553635033972896),(1725,3800466176181677580310),(1726,4990042280206309504225034221305990),(1728,508963389319012425),(1729,572019281996029983),(1732,9335065932723857768561),(1733,986407079945412756),(1734,9076770979996407218326),(1740,307042983687519092713074475045),(1741,2150168177918503742550628840783876),(1742,563003285440069692),(1744,454917444139032612),(1746,9445872506202488479932),(1748,68725651120160),(1752,491551),(1753,5704802357),(1754,8523825262),(1755,990910679573217413),(1757,1139534415481462938),(1760,563012082338537545),(1763,626473528386311963368935227592),(1764,53329870954518),(1765,6509740052),(1767,563003284903239712),(1768,6308945982),(1770,4161183775),(1772,123151745474613),(1775,2080612372),(1777,77380144799411771899830473),(1778,68723637747741),(1779,8117540287063193264261),(1780,8389115933),(1785,32039928803546090067722260),(1787,53881573187643),(1788,76774168810674118380470304),(1792,572025879535558743),(1795,9335178530960543547549),(1796,995412629462950021),(1798,572019281995948105),(1799,69827377897575),(1800,508960089911697440),(1801,123314344747336099095494722),(1803,3911007015289644908566),(1806,77380144799410671918325920),(1807,1139534415213011092),(1809,9408979023553500029150),(1810,9445746396616225063007),(1813,633902378359608698477062373582),(1814,999917878962077875),(1815,981897982156275784),(1817,1153060606586691772),(1819,5839044627),(1820,56630687899667),(1821,20771479616321144268780476713712910342),(1823,32038969464750270773895174),(1824,14905478176592414113821),(1825,8389492795),(1827,54432000286740),(1829,2555846082366163931527589801771038),(1830,609133602681357510002217107588),(1831,657599221734563900),(1832,5838782483),(1833,563017029335531597),(1835,56630687899710),(1836,139102448705589),(1837,110016824881920224040419396),(1838,1148557009912447198),(1839,77380144799408472895103136),(1841,9408852905719624155286),(1842,77380144799411770892746909),(1844,1139534415213011140),(1845,77078356174462170833584300),(1848,77380587593326032367927453),(1849,1040455223679312073),(1852,6107619359),(1853,69826370846742),(1855,69826370846771),(1856,382851053470777349),(1857,2576128491667288936085707345477676),(1859,16912310364),(1865,30830043577577798159613956),(1866,2515281262251981731506388558430236),(1867,7315234848),(1868,21763099804354644795244548),(1869,4161183773),(1870,572019280922140734),(1871,508967237542551600),(1872,1008926177124515936),(1873,262470492037476332790507159556),(1876,75264524615086170844102863),(1877,116558701961237),(1879,2150173130585465956269840052797468),(1883,1819482839713095684),(1884,382851049645481989),(1890,116554742792225),(1892,436895898468089885),(1895,279807395833728110513388732462),(1900,6509813780),(1903,152464114598858756501397245106032220438536),(1904,68726725271643),(1907,8523620439),(1908,8523218975),(1910,69825297104934),(1911,47833453936662),(1912,5839044670),(1913,62129655373895),(1914,1139534415213011077),(1917,46733808074805),(1918,3394583752918373408805),(1920,1315079681447600149),(1921,55531914371117),(1922,10134478901),(1923,6510067760),(1924,1842030525804879918),(1925,13429788191944442880044),(1928,68726725238869),(1929,119688268305299409180672066),(1930,279808000370424893023302664236),(1931,69827377856572),(1935,454910297112125460),(1936,9335079443514820132892),(1937,5704687647),(1939,17614360195764928003663795611616059396),(1942,572024229798355023),(1944,68725584339012),(1947,69827377233949),(1948,62126568210477),(1949,68726724976693),(1950,1382790497985034689441634664727682702763139100),(1953,62129789599789),(1956,68727060545581),(1957,16643981345),(1959,68725986803765),(1961,222108462866476),(1966,563003285440143392),(1967,4612194980716322824252),(1969,563012082606972981),(1970,68726725247029),(1973,9445881522749001294014),(1974,53328394502164),(1975,136347495620661),(1978,21103786620225480697436294949256937516),(1979,2535563671855448907461402672087084),(1980,7583793169),(1982,92365487046743),(1983,837766848812695697),(1990,633902378470275652120437309614),(1992,9445872513899338244253),(1997,14905478176593488027680),(1999,2150158272886847717547753259286534),(2001,123151745458229),(2002,109956867620917),(2003,5838708756),(2004,4899110929),(2007,92369446412309),(2009,122106193763037307189280812),(2010,122106193763037307189305397),(2012,563012082741321796),(2013,1376289),(2015,1139529467276009619),(2019,62127776047141),(2020,1139532216055480348),(2022,1139534415614607388),(2023,1819512527667970077),(2025,1026935627428962436),(2026,1148553159608279203),(2032,1121522211095625860),(2034,123153825923159),(2035,1031444175731146949),(2036,69825901289545),(2037,6510067772),(2040,1126035161202991267),(2042,15033172001),(2044,75566055071188231870718099),(2045,15033172021),(2046,436891499951816733),(2047,434207),(2048,16643981362),(2049,16643981365),(2051,53332622835741),(2052,92368641335345),(2054,1080949679992512532),(2055,6571810230749138735093132105924657),(2060,1148557007630540963),(2061,8523726870),(2062,51682885550111),(2067,657599221734236180),(2068,1819516378978680864),(2070,10939785279),(2072,10805747734),(2074,671116617820700759),(2075,508963389520404559),(2076,1787969188669833225),(2081,1148540514956050595),(2084,1035942826683719814),(2086,563000536660934676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc254c9bd1155 0x79445e88ad115e 0x16ca07ac00301ea 0x22b20f2c03d079a) (w 0x12e642d800319f2 0xc456875d106d 0x22b47d780f509e6 0x22dc5b044dd8006)) (q (w 0xad41fb8003115a 0x137445f85310a42 0x20dc07a84f31156 0x3d429a815689bb) (w 0x2b040218af481eb 0xc45688b7019a 0x13a633089fa8087 0x273207ac0f509b9))) (q (q (w 0x1592026ca59009a 0x162a26ec54b0aaa 0xbd4004454b95d6 0x3d455188b08acb) (w 0x3d64558003115a 0xf5e24483d71be5 0x268a07ac24d01e9 0xc45688370b72)) (q (w 0x27146ce424d8dde 0x162e28182bf1eca 0x190450f822f05b9 0x31422d2c2b50892) (w 0x16446538c3f17ba 0xc45688a7116e 0x3d445988b50b5e 0x1cc437085a48b57)))) (q (q (q (w 0x1696361887b08be 0x22d42d588b909b9 0xe4c2818cfb0bde 0xc45681a30d02) (w 0x2e7226ec8b7114e 0x11dc2bb8a270282 0x22fc39885a50a52 0x1b2c46086c309ba)) (q (w 0x137645388b710b6 0xad450f82ad165d 0x15cc2b8885b1182 0x14d41f1873f0ada) (w 0xc021f1c4dd1162 0x319c18c8717075a 0x1b5452a89fb044a 0x229c45b82fb0316))) (q (q (w 0xc45680f51166 0x216c46083e3117e 0x32e433682cc844b 0x14cc29182b5059b) (w 0x8942b987390b42 0x137445884c508a6 0x594090422590f6 0x106430686c70d9e)) (q (w 0x131411280f50256 0x32c34641218ae6 0xc745508f11175a 0x22fc42d862b1926) (w 0x1ccc409900902fe 0x4842d08a230b46 0xc45688a7116e 0x89445d80f51166))))) (q (q (q (q (w 0x32e2b984c50e1e 0x40241078cf5117d 0x32c20d845500ca 0x22ec07a88b3098a) (w 0xa3416d40cb844a 0x6441128579007e 0x9f201fc0cb1162 0xa342428215019a)) (q (w 0x38b42318cf11cd6 0x103c27989a905ba 0x39740aa8d1f046e 0x1734397803f15e2) (w 0x3d443d803d0322 0x22c411283930936 0xfe00188ad0196 0x32e07a84190c19))) (q (q (w 0x2f0a01fc03f0521 0x68c7f5831f0442 0x229c01f84368243 0x2c1c45f4215916e) (w 0x3d445984f30a6a 0x1efc32c85e6851b 0x18ac45388b71f66 0xa4645d80f51166)) (q (w 0xa4452a8bfd13d5 0x288c4099009033e 0x3c44721850d0246 0x229c45b8b07091a) (w 0x131424d8003115a 0x22cc31582151162 0x1b5411288bb01ea 0xa3445f803f1182)))) (q (q (q (w 0xfc46082251176 0x992091c2151162 0x204c804841b033e 0x5c2a28a230b46) (w 0x196436d8f3c802f 0x1c5c18a89a10f4e 0xbec4bc835b0e32 0x31f4267885b1f76)) (q (w 0x48c3778535002e 0x230410a88b1098a 0x22dc11288bb007e 0x22b407a88b3114e) (w 0xe200bc14d0006 0xc45680cd01c6 0x1e542d4403981ea 0x48e2178b46807f))) (q (q (w 0xd5a10ac8031a8d 0xf4307422581d2 0x22f400b80f50d02 0x287c644428d854e) (w 0xab44844291996e 0x117c398829110b6 0x15fa148c28d1176 0x1df43c882a78c42)) (q (w 0x1b34161802d0386 0x162c6ce8c670912 0x2fc414888bf0a06 0x22cc54888a7116e) (w 0x22b400b88ab01ea 0x9b469b42918006 0x2fc424483c1005a 0x166431a86370d9a)))))) (q (q (q (q (q (w 0x22fc2818a7b13ae 0x22cc54888a7116e 0xc45688ab01ea 0xe8c025874c8603) (w 0x70c65383090efa 0xc260168469189a 0x16643668a6b041a 0x172218acbf114ee)) (q (w 0x384c62687851e02 0x35cc38543578a02 0x8221f1c6d30d36 0x1fc422b4209841a) (w 0xf8c25b879106ae 0x2fc437784f30a02 0x1222106c209055a 0x836377820d062a))) (q (q (w 0x12da18acefd0d99 0x17242e28c4d0d36 0x12dc62685c086af 0x9b4243869d0d42) (w 0x83418a850106ae 0x8365f886ef0412 0x1ecc34d8c1101d5 0x31343ca8a150b82)) (q (w 0x35c3f943578a02 0xe742e083690c76 0xd5c25b841d0d36 0x329c2a543698a02) (w 0xda453b8599189a 0x22dc5e788e5037a 0x22cc5f8849b114e 0x6f600188ad01ea)))) (q (q (q (w 0x1664244830914d5 0x12da184cbf114ee 0xc24279835707c6 0xfa184cbf10dde) (w 0x140401fc4b71822 0x28542e088150d36 0x82c184435797e2 0x31dc34d803e8613)) (q (w 0xc242e2875f0d9a 0x8340de82db06ae 0x126c45388b717e2 0xa3407a88b31522) (w 0x1bbc00188ad1156 0x5c14888c10602 0x6f65e68696807f 0x22b41f083151df5))) (q (q (w 0xc00b8a911156 0x3c7a106c0f51166 0x3ac35087bb1a4e 0xe8c50a85c10096) (w 0x229c1068ca7073a 0x2a44455849b115a 0x3d44598003002e 0x6ec541420d8762)) (q (w 0xf8445f80430d9a 0x22ac4568c750c6a 0x22cc00180171522 0x22c414688bb01ea) (w 0x15f445a83b1007e 0x156475b4043841a 0x3ea4641820d81c2 0x119c76f429198b6))))) (q (q (q (q (w 0x83446584870252 0x16bc0be875f1906 0x4c401489d48603 0x1e0414d4131890e) (w 0xe40e189d5117e 0x69c180813101c2 0x229c45b82911026 0x10c01f88b1051a)) (q (w 0x82c45585af02fa 0x2a4463a88ad0ebe 0x3d44598003002e 0x8944ea84868073) (w 0x229c45b803901c6 0xc54888ab115a 0x3d445985af0086 0xdec6b74039802e))) (q (q (w 0x1ecc6a380010052 0x119c1e087950f0a 0x35ba098c6a11b42 0x2e1a112c3a307f2) (w 0x82c09882250052 0x22dc3508da10b82 0x22ac24d88ad114e 0x3d445980031522)) (q (w 0xa4600b80390086 0xb454888a70429 0x22b407a88b31e3e 0x85600b88ab0006) (w 0x85434d8c8d170d 0x2a0c45f802d114e 0x33401f88b10376 0x3d445982911e3e)))) (q (q (q (w 0x5c4558003115a 0x323210ac28d1176 0x1e146a381c30d36 0x3cc410a82250782) (w 0x6ec0168a83117e 0x22ec54888a7116e 0x10c01f88b1051a 0x22cc1488f1f019a)) (q (w 0x22ac00188ad01ea 0x13c62d402d802e 0x3c4c3c387b506f6 0x1cfc16d870c809f) (w 0x26e04d86de842b 0x10ec04d804f1add 0x1e543da87cb01d6 0x398a027cf311e26))) (q (q (w 0x26ec39485e303b2 0x23042b987390cd6 0x26e3628363031e 0xe2440987031181) (w 0x13c04d839d0842 0x18a410a88bf06fe 0xb42e285c90b5a 0x22dc148848309e6)) (q (w 0x22ac24d88ad114e 0x3d445980031522 0xfc458828d1176 0x5c01c88b50086) (w 0x9ac23f86a6805b 0x2f3c56c85bb0de2 0x22b415f883311ca 0x3d445980031522))))))) (q (q (q (q (q (q (w 0x299201cc02d002e 0xb401c88bf0e7e 0x22cc0018a91115a 0x22c414688bb01ea) (w 0x122200bc017007e 0x181445e402d8dee 0x22bc00188ad0172 0x12a445e4039802e)) (q (w 0x22bc00188ad0172 0x2be40e4403f802e 0x1f4367873702ca 0x2e445e85450e36) (w 0xd1c01f8039070e 0xc4568017115e 0x13e6b083468087 0x1f436780cd1891))) (q (q (w 0x22d4021804f1182 0x22b405c88bd007a 0x22ec00b88af0006 0x3df201cc03f0072) (w 0xd1c01c88b10a06 0xc4568017115e 0xc4df88ac802f 0x3f3a01cc017106e)) (q (w 0x357461486570f72 0x16bc2d08d8907ee 0x19420281970726 0x10c445f873d197e) (w 0x22cc45b88c10672 0x22d400188ad01ea 0x22bc26488bb007a 0xfe00b88370072)))) (q (q (q (w 0x1b1c01f88c700f9 0x347c2a08154807f 0x1afc01e872f17f6 0xe4457887b1612) (w 0xc45685050322 0x5c41b88b1033a 0x10c4fc88c08087 0x22c445d803d116a)) (q (w 0x3ebc456403f807e 0x183a021c0170006 0xfe01e80f5007e 0x1bc5ea876b0101) (w 0x343c097815300e2 0x22fc2dc8c75032e 0x5c41b88ad114e 0x2a44455803d116a))) (q (q (w 0x13e07a88b30006 0x13c0de817f0971 0x22bc2638017106e 0x3ebc01f87410072) (w 0x13e00b8003115a 0x22c42828043150d 0xc45688ab009e 0x3d44598017106e)) (q (w 0x1c3201fc03f0c0a 0xad4298864104de 0x40425d8077179a 0x22b47d78197025e) (w 0x131400b88370006 0x2242021c039115e 0x10c4608157179a 0x10e01c88af098a))))) (q (q (q (q (w 0xe0455a853108f5 0x19ac5ce8a730b6a 0x1b0c5658b831642 0x374549404f8ae6) (w 0x22ac54880e700ef 0x22cc453804300fb 0x20dc00188ad01ea 0xa546ac4043802e)) (q (w 0x20dc0ce8003115a 0x10c4588081802e 0x16e45ab88c08087 0x22b439f8739117e) (w 0x10c00b88370006 0x22fa073c4bd0137 0x39c4608731049a 0x10c04d88b10a0a))) (q (q (w 0x5c41b8003115a 0x194c1ff853c8087 0x23c5cd8d49182e 0x3d445988b70b5e) (w 0x23e02188bb0072 0x40423189f11169 0x65c6768485011e 0x20dc00188ad1f5e)) (q (w 0x22c42628393002e 0x26e01c88af0102 0x22cc45f85b91475 0x10c45d801701ea) (w 0xe406588ae81cf 0x168201fc043007e 0x83c01f80651b12 0x23042b980e70e66)))) (q (q (q (w 0x22c426288bb0136 0x10c01c88af0102 0x1ccc10781c8807f 0x22d204dc4c50ae6) (w 0x204c739819b011e 0x23041c9845500ca 0x22b428888bf0136 0x13cc00b88370006)) (q (w 0x10c04088b1007e 0x33b2065c039115e 0xe0c25a81011f5e 0x168c0bf808f116a) (w 0x26c46084c50726 0xc4568511117e 0xfc2798017106e 0x22bc02180811162))) (q (q (w 0x1c62047c0cb0072 0x61417d835b1eea 0x151463e84cf10b6 0x22fc04d88c1011e) (w 0x13cc27e85110a1e 0x22b445388b7007e 0x22bc00b88370006 0x22c402188bb0072)) (q (w 0x22cc453807d0102 0x20dc00188ad01ea 0xfdc0224003802e 0x13cc298852115ea) (w 0xe62988a1c802f 0x22aa01fca3113e5 0x32041ee40438e8e 0x16f40e08315195a)))))) (q (q (q (q (q (w 0x181c001407d8676 0x245c46a895a8103 0x29a40668cec811f 0xa1435185c30376) (w 0x262c17a81df10a2 0x26e06c811312c2 0x65c5858bef024d 0x251c42180cb85ea)) (q (w 0x77c314809b127a 0x142968da5145a 0x1a4c4f9409b9a3a 0x1c3431485c10d46) (w 0xcec03b8c5f0a6a 0x389203bc0051246 0x1b4c3718a010bbe 0x39e5028709126a))) (q (q (w 0x24b471f8db113e5 0x3f340cb8fa71616 0x44c62d881d01ce 0x134c03b81cd0716) (w 0x347404d8aab01e6 0x1de1c986ef000a 0x3cc399803f18b9 0x2e544f9403f8e7a)) (q (w 0xfc4a0893d000a 0x1ccc39f80f318ba 0x219a01fc0770e7a 0x24f44a08947172a) (w 0x36430c409b800a 0x1cf4399803f0136 0x27ca01fc0770e7e 0x347443a40779322)))) (q (q (q (w 0x39e68e88508137 0xb4a07ac1050c29 0x49e01f82db055a 0xfc15689910135) (w 0xab44c886648137 0x26e01f81270136 0x26c68180d901cd 0xfe01f82db024e)) (q (w 0x181c48590311ae9 0xe4c266873d0226 0x58c171409b9ede 0x35d416c8947145a) (w 0x1b243038941132a 0xf439e84cd1276 0x14b404d89391286 0x219a04dc03f0726))) (q (q (w 0x3964073c9231e46 0x1f204dc03f0136 0xcec6ab8abf02fa 0x1f612c85af0162) (w 0xfc093c2590d79 0x36447a89f282a7 0xfc12c809b02a6 0x1c247198dc6807f)) (q (w 0xa04dc52d1ab6 0x2b5c384403f807e 0x1c220a9c6e11f1a 0x240a0abc70717f2) (w 0x1ee001807b00ea 0x59632986231365 0x1bf20c2c5fd0005 0x1314511418f963a))))) (q (q (q (q (w 0x1c7c37683428323 0x6f62f880028337 0xe8c1ce80270a29 0x7060848876804f) (w 0x72648f897b120a 0x251a0ecc5651269 0xa107c935039a 0x49c68e424d9a3a)) (q (w 0x2c4c48741278006 0x13b4536803f1782 0x17bc58b426b8a5a 0x356c314833318ea) (w 0x132c0bf85ed1622 0x24e401f890f1c3a 0x9ac4a3873f0a5a 0x2efc34c426b830a))) (q (q (w 0xa36304800284df 0x19ec1d68c471981 0x22e42a687bf0782 0xa148c6d5034a) (w 0x180400141c7838e 0x72e0e58002852b 0x1632131c2630555 0x24c214dc745168a)) (q (w 0x2ee438242ab93b6 0x63e0c78a38856b 0x32e2169c60b0005 0xe1423882291382) (w 0x4140878e9885b3 0x2832171c12f026a 0x2bf46da83018806 0x88447643098d3e)))) (q (q (q (w 0xc7c02383190822 0x36c15e8135025e 0xce606e8b62862b 0x3fd21a1cced10a5) (w 0x2e440e43578346 0x21421b4c81f1056 0x36462f437b832e 0x316405e437f9086)) (q (w 0x1c544cc86610cbe 0x3ee44b840bd8daa 0xe1e4c6898712ca 0x15b42b88a1f0b61) (w 0x24421c4c8a90e7e 0x12cc72682d91dea 0xe21eec4710292 0x1b8460540398e7e))) (q (q (w 0x15dc2bc804487f3 0xe8681c83a0880b 0x100c11f833b07e9 0x2d14157895d1a6a) (w 0x163c5198a391986 0x38c05c842f0346 0x3dfc00143f58212 0x106630484e48823)) (q (w 0x61427244218006 0xef639c83bc8863 0x1ffc19583e90f89 0x12fc1ae852b077a) (w 0x10842188fd306be 0x13bc72f443789ca 0x228439f809b1c3e 0xd7c1ae84bf086e)))))))) (q (q (q (q (q (q (q (w 0xcac27284210862 0x161413388588843 0xf5419087a908fa 0xd543f6803f0ffa) (w 0xcac2108805069a 0x17c4215880684cf 0x20141a687ed0006 0x99c45187390842)) (q (w 0x2012133c4e50656 0x786195842103c2 0x18140a581171205 0x45e19584e50646) (w 0x2c4c5da856f07a5 0x99c19584e5022e 0x7843ff41178996 0x45e133835d022e))) (q (q (w 0x228c07e87390855 0x16dc50587ed03c2 0x201419584e5022e 0x3f8444f40fd8842) (w 0x201407e87ef0172 0xd7a08bc32b0842 0x2e444f81170c0a 0x108440280fd0fde)) (q (w 0x300a07ec32b09ca 0x6ac2ee8c4d041a 0x45e10585af0346 0x140c0bf81ab1899) (w 0x38c156848902de 0x82c08b8efb01fe 0x2fc43af8c750042 0x17bc40385af1796)))) (q (q (q (w 0xc843d4846b09ca 0xf543f4835f0666 0x20241b083ef07d6 0x1d5a07fc7ef01fa) (w 0x31343f8854918fa 0xf842c841178c76 0x35240d5811707b6 0xc843d4846b0346)) (q (w 0x31d43af820b0b5e 0x1ffc3f48333100e 0x202440280ff2032 0x78619588a101fa) (w 0x1c545eb8c4714a1 0x12dc1ea902d1e0e 0x3fc43f6835d0da6 0x7842e986c50bde))) (q (q (w 0xc843d4846b09ca 0x3fc80c87ff0666 0x228407e8809100a 0x6f427241e18656) (w 0x60e3ea8182841b 0xc7c123879d0f2a 0x99e0d18d4907d2 0xcac19087a908d6)) (q (w 0x18d43af820b01fe 0x32542d7817d18ea 0x1fa440383330fda 0x12ca191c0fd1012) (w 0xea445186c32086 0x68c0d582670522 0x18d4191834d0982 0x16bc3af8c750416))))) (q (q (q (q (w 0x11ac0f0820d100e 0xcac19983210f52 0x11c43f480fd1012 0x13920f0c0ff100a) (w 0x227c133c0030c0e 0x322c2a68cca8647 0x366a1afc6d50a9e 0x4342a88e791836)) (q (w 0x5f40af4361831a 0x182440387ed0b5e 0xd7c08985470be2 0x20cc10382210c6a) (w 0x68c1f489d30a7e 0x11ac27280d90ffa 0xcac19983210f52 0x3f440480ff0fd2))) (q (q (w 0xcac191800303c2 0x18a413740fd8862 0x20442e0845904aa 0x3c7c7d4869d0d42) (w 0x40b43f78b2b0676 0x1fb42728e690e7e 0x1fa420c825d0ffe 0x285207fc0fd0c7e)) (q (w 0x3a5c08b415f8de6 0x15241ac8e94822f 0xe5c2c8858f0bb2 0x57c08b85c10736) (w 0x16bc6a481ab0792 0x11c03785f1100e 0x11ac272812f026a 0x202436581a30936)))) (q (q (q (w 0x1ffc3d487ed01fe 0xc84001841904ba 0x1ff407e863f0fd2 0x321453e89d082bf) (w 0x57c0668b2b1116 0x9743ff80ff1012 0x1ff400180fd0f52 0x3fc303889e81ff)) (q (w 0x3daa07fc00309ca 0x29b47ea83d30616 0x1cec0fe81f70d76 0x202401f888682bf) (w 0x222c0af87ff1dce 0x201450b81cd113e 0x18fc272800301fe 0x218207fc7fd01fa))) (q (q (w 0x347401b415f8ece 0x1ff406c88f109ca 0x3fc1e583d1078a 0x124429d80fa806f) (w 0x84a0fbc49503c3 0x1b8435d8cb705aa 0x37243ff80211f92 0x7dc26688091dce)) (q (w 0x36447880370226 0xcbc07e833109ca 0x3fc1e283d10796 0x2c2425a40378ffa) (w 0x3342798dcb0202 0x68c1968b4d0922 0x39a440480ff065e 0xdc40287fd01fa)))))) (q (q (q (q (q (w 0x8b453e87fe83ef 0x1f020fec32d0f52 0x163c27c841d17aa 0x3ff40fe85450b1a) (w 0x372c09a810100de 0x3fc0d183210f52 0x9a40108e691012 0x13043f687fd01fa)) (q (w 0x81e01b880503ee 0x1ffc39883811739 0x12b4099903919d2 0x16342a281fd0202) (w 0xcc43d48591084e 0x202427281a30642 0x7dc26087ed1cd2 0x20141348021019e))) (q (q (w 0x33424b84f3006e 0x3fc19787fd040e 0x3f2424b41f781fa 0x163a0fec0cd01b6) (w 0xe5463a8ce70736 0x35240d583c9022e 0x32dc3ff816d0b5e 0x48415682bd1f92)) (q (w 0x1fa409a812f008e 0xc843d4846b0862 0x39a440484e50346 0x7dc0fe8037100a) (w 0x1ff407f832f0796 0x7845a6404781fa 0x7dc0238e2f0982 0x1ff407e8037100a)))) (q (q (q (w 0xf141e883cb065e 0x9b4243403781fe 0x3d4c2e48e5b0632 0x34d43df8c4d0fea) (w 0x90419d8bf10e8a 0x3c8c430404784b2 0xdc090c7ef022f 0x7861a3847882db)) (q (w 0x1920fbc3470715 0x7407f406588a6 0x7f62b98bc081ff 0x205a103c73715f1) (w 0x1b0c5fd42138c3e 0x9be361898084db 0x85216ac5330635 0xf471542158a6a))) (q (q (w 0x2fe06080be8637 0x61a060c3250f15 0x69c0fc4187829a 0x13e399804e83f3) (w 0xfc2191c631201d 0xd402f4325806a 0xcae354843280bf 0x2f1a196c5af0bb9)) (q (w 0x93c0014327864e 0x9461288002849f 0xa1acc5eb0005 0x17dc001435f8c06) (w 0x95612a80028717 0xa125c24b0005 0x1fc00142498492 0x1d603a800280ff))))) (q (q (q (q (w 0xa03cc0790005 0x77400141e383c6 0x77630d86668007 0x1ae443082570d25) (w 0x57c3ff86c30dc2 0xf445aa832f0662 0x3fc1e280370796 0x26e4597415f8ffa)) (q (w 0xbd4085818b1dd2 0xc744dc8318865f 0x1ffc1978860872b 0x1ea40af8809009e) (w 0x2d540b684e50642 0x3fc1e283cb07a2 0x13940c280370ffa 0x40e0819038806f))) (q (q (w 0x57e4ba8a6304e9 0x1bec279869f1671 0x6ec2e886290e02 0xb46ab415f82be) (w 0xb6071833b142a 0x235c06885071d45 0xcb40d587611786 0x60c10688070b5e)) (q (w 0x1fa418f8feb0442 0xc840d182bf030a 0x5b601b84e50f52 0x11c45cc89c9180d) (w 0x1ffa0ddc4bf006a 0x3f40af81bb1c9e 0x5b440484710662 0xdc15f81170fde)))) (q (q (q (w 0x842588498822f 0x5b607e803701f6 0x5b429790350931 0x5b608b880501fa) (w 0x6ee08b90271009 0x1a841b28d4d1b35 0x12742a284a3203a 0x43473c8a3f1022)) (q (w 0xdc27287a90642 0x1fa44308117100a 0x264c2f28806841b 0x3f4272815f08c6) (w 0xafc26587ed0662 0x5b408b8805006e 0x1fb42d38545041a 0x36c01080df0996))) (q (q (w 0x2182106c16d0376 0xd960d38811194a 0x44479d81b1056d 0x1c40cf8aa10fd2) (w 0x1164278881102be 0xc8420d8441089a 0x3f4272846b0f52 0x37c26587ed0662)) (q (w 0xdc15f81bb01a2 0x37e0b68117100a 0xf840fa80bd105d 0x2f615f89d71e2e) (w 0x2f464681850fd1 0x275c78b83e1036a 0x83439c87ff0daa 0x8415f836501be))))))) (q (q (q (q (q (q (w 0x1ea419081bb01b6 0x161423e803709ca 0x20140b684cb0fda 0x7c401040bd822e) (w 0x45c40280bd0a5e 0x45c56788048043 0x1bb205ec0211012 0x21840578361031a)) (q (w 0x1ea419080bd0a0e 0x202408b8805006e 0x240a010c1210042 0x311c13d40af84ce) (w 0xc842c38860817b 0xc2201bc0370f52 0xa14144825f0456 0x300453d8b4481bf))) (q (q (w 0x35243a9851881fb 0x10041f24111865a 0x22647008a9b02f2 0x37a08bc6d50a9e) (w 0x1b5417a8db5191a 0xaf447b831481bf 0x25ec090c19701b6 0x1db4012415f920a)) (q (w 0x802012c97710a2 0x920b6c2510496 0x9642889010a22 0x14220bcc4c70e21) (w 0x352c18c419f8caa 0x1ec420f834a8363 0x1ac81c875b0f82 0x14c05241b580de)))) (q (q (q (w 0x147c02240538152 0x6ee15d8f388153 0x20220f8cd3d1d41 0x379a0facac31752) (w 0x362c750420d9c12 0x4fa133c0f71482 0x111c1068d3d0a4e 0x21a41ab8a66827f)) (q (w 0xff215bc953049a 0x35f46c6430988e2 0x124421c83ae862b 0x34f47508229069a) (w 0x12ba190c44708e2 0x31453a83830b6a 0x284456a8679113a 0x27741908385074e))) (q (q (w 0x111c23886c3111e 0xcc648884e30643 0x111c1a683ab03e1 0xd866db8b3683e3) (w 0xc8403c81f103e9 0xc1c73f8c2a83e3 0x2864650819483eb 0xc861158616860f)) (q (w 0x36341b2c363182d 0x11c418a43838d7e 0x1860308c14862b 0x15602a80571b19) (w 0x15e17a809911b1 0xe16018802f140d 0xe6e25283ff0945 0x23b217cc2f909d1))))) (q (q (q (q (w 0x8ba003c00701a2 0xfe4382873507ce 0x29ca1d4c6e10c82 0xeae36185770a52) (w 0x112431d8a151221 0x28e411780d70fe6 0x287c49282ad05ba 0x3a841ea8a6d0c82)) (q (w 0x96405882410756 0x1a0444788eb108a 0x16bc361845f0dc2 0x25545ef81bd1296) (w 0x2c60c28949147a 0x35e009801901fd 0x28543af817d1b31 0xa7c0ab40ff8b5e))) (q (q (w 0xda0abc30b15c2 0x5600a801b003e 0x2a00dc5310a42 0x2e3618573160a) (w 0x2e7c4f280b30dfd 0x24cc03e8962803f 0x103405440b392de 0x82054cad50926)) (q (w 0x8600e80130032 0x520bec9191001 0x12fc5bc84131cbe 0x9062ba8014845f) (w 0x3e6a14fc56f0029 0x42443642dd8eb2 0xf1647989151252 0x239c48781091245)))) (q (q (q (w 0x4346bd890c8793 0x24f41e4410d839a 0x2f8c74a410d821a 0xf262af8916839b) (w 0x247a1e5c7bf1f35 0xf020e0c9050382 0x48c1d143d18f9e 0x1224243802908ce)) (q (w 0x140748385140e 0x34641758c8681d3 0xcec34586290c7a 0x2d1469a840306de) (w 0xbf42c884db09e6 0x1436387451492 0xfd2091c42f0172 0x10bc524859109b6))) (q (q (w 0x1d4a1b7c745000a 0x22545198793020a 0x325c585813b132e 0x141b7896b14be) (w 0xdbe1e4835704b2 0x4ec4cb82bb1779 0x22544d381a3192e 0xf4e12c8005122a)) (q (w 0xf241e98a8b06dd 0x145f782dc86df 0xdbc7ff886485bb 0x1f4074827286df) (w 0x22544d38a8b192e 0x24444a885d5146a 0xdbc4a689251296 0x1f4c627427384b2)))))) (q (q (q (q (q (w 0x74c0808115096a 0x90c3d3887f052e 0x2dfc48486ed078a 0x292426d854505fa) (w 0x45621785910a0a 0x1c3c08a81230381 0xf2413986c709ae 0x2e040868122822b)) (q (w 0xf2438781151276 0x21ca086c3570172 0xf24002810d0212 0x166c19d88c2821b) (w 0x2d043a28da907f6 0x68c55d8b0b19f6 0x1408685031b82 0x42c1ca410d8792))) (q (q (w 0x218c08ac00505e6 0x3cc20e0c3c90346 0x702139c0e10692 0x42c0bd410d821a) (w 0x68c0028b7f05e6 0x283c1ff89e482f7 0x1a2c7a183e10c7a 0xbac178872d0ca2)) (q (w 0x136c2a2800505d2 0x67c5f18b448383 0x1c2c25a862906c6 0xd6c70b82ad0202) (w 0x126c36181c11fd6 0x13cc21780050e1e 0x68c52484db0a8a 0x73214bc6e102f6)))) (q (q (q (w 0xdac1b8892d11fe 0xa5c491811311f2 0x292426d80051266 0x1ebc81441cd8346) (w 0xffc0cf83230dee 0x1d2c2158b4512ba 0x5ec0e686ef0a0e 0x2b6c0d18a4909b6)) (q (w 0x4344868929125e 0x135c002870f0792 0x454434410d8d8e 0x4340e6c357129a) (w 0x3fe5f880fe821b 0x3fa14bcbb70631 0x84c4bd40ff8676 0x211c0bb89a68647))) (q (q (w 0x1a040c2808f008e 0x24fc6d987310dde 0x245c1e940478346 0x9bc023801482ef) (w 0x24e2023c17708be 0x11c49d807d030a 0x1b1c26b810d02ee 0xea400a40478172)) (q (w 0x1cc4361845f04de 0x249a0bbc6ef01ae 0x68c0c2874501fe 0x5dc49d890f11ce) (w 0x43434086ef008e 0x11e05c86c709ae 0xa6a07fca331779 0x1a040348abb051e))))) (q (q (q (q (w 0x3d7461d80050172 0x16442c683fb1b52 0x4441ef428f8a06 0x3cc478880d301c2) (w 0xa3c48a85951be6 0x36a42c8858d07f6 0x1405c86811eba 0x7241ab85031876)) (q (w 0x11e08680470e1e 0xc7c18c81ef1ea5 0x7261e087bf075a 0x2192147c84d10c9) (w 0x11c0d1892b022a 0x255439880b0808f 0xb40c289488163 0x5dc2a140b18162))) (q (q (w 0x2e449b84d70162 0x11c492894b1222 0x7f2023c6c7021a 0x1b8439988811f22) (w 0x14d420485a68163 0x15cc39983a51706 0x57e0af8852821b 0x325c4d38adf16e1)) (q (w 0x2c44c2897b01d2 0x2c5405c85170b6e 0x2c444080b28163 0x225436185730a2e) (w 0x3a40d640b184b2 0x281c51c8c9700fa 0x2c4553884b109e 0x1f658a8259112a)))) (q (q (q (w 0x1f44b781371091 0x7e203ec047162a 0xdfa058c7330a6a 0xd3c1b480b10242) (w 0x1f4269893d1702 0x36cc02380b90d8e 0x1fdc6c082e680fb 0x7143be87850f22)) (q (w 0x9d4286820b0d46 0x293456386f504e2 0x2c8c61c8db301c6 0x1a3a016c02d057e) (w 0x1d5c20f823f0cba 0x82c0e2877d0f22 0x38c64b8ac704ea 0x36cc4b58f5f09c2))) (q (q (w 0x30e401682bf1646 0xb603e8213057e 0x36040cf86f71c8d 0x206c0d3810c80fb) (w 0x246c74d8969107e 0x243c48f897d05d2 0xdcc2ec40b18172 0x20f435181ff1e2a)) (q (w 0x9c413a850d0416 0x325c5268efb158e 0x3d8c46f8c3901c6 0x245415f8b231236) (w 0xb6023802d0162 0x1c1c05280330431 0x1cd40bf880d0476 0x8dc2048319062e))))))))) (q (q (q (q (q (q (q (q (w 0x2e0c51782e90472 0x1ccc37083a512fa 0x2c2c07a40338a2e 0xcc43b40a59c82) (w 0x2c8413e40339b62 0x33406e8f210396 0x253c3148017142a 0x2e0c50286510e0e)) (q (w 0x15cc2c287330dc2 0x2ce0c581148163 0xab405880e990ee 0x101c43740338066) (w 0xcc69988ef0732 0x4d403580168067 0x1ccc372819714e6 0x25bc4b381371092))) (q (q (w 0x145c2b986c30066 0x33b417e80a4802f 0x28bc1bf819701ba 0x239c5c087330dc2) (w 0x2e400b8941127a 0x27a00bc02d008e 0x3b40b3809100ea 0x112019c5170e4a)) (q (w 0x14c05380870126 0x113c22180448127 0x24410040938126 0x167c02980a7010a) (w 0x24c1e6826d02fa 0x27e361851700ea 0x11dc1c78ff91a0d 0x1b0c1e683c70dce)))) (q (q (q (w 0x3241be85a6814b 0x32d422780370186 0x22600a838f0112 0x4bc121806f02e5) (w 0x62c18c831f026a 0x5cc44487928163 0x324c07082f70486 0x2fdc0588319063e)) (q (w 0x2c63778c330316 0x24c374814104c5 0x1d40d38033013e 0x1024050403381da) (w 0x31140ae82390cfa 0x1c941008a9504c6 0x1d4019824f0492 0x3b42b98517034e))) (q (q (w 0x11dc0a24033901e 0x1d404f80930546 0xe8c19e800c80eb 0xa1409c81290eee) (w 0x390c12f829d0d12 0x2fbc0028b230db2 0x1e4c1b383a0801b 0x2094050c00514e2)) (q (w 0x1d400683d1083e 0xc5c5f7817f0476 0xcc1748f490632 0x3b48268b5909e6) (w 0x2cc5918339019a 0x138400286ef1866 0x104404f40339ef2 0x21ac40781cb028e))))) (q (q (q (q (w 0x69c40740758a2e 0xe3420f868e813f 0x2c8c3778c331e2a 0xa1a061c4e1000a) (w 0x1a7c149868d0bae 0xba4061848d0c66 0x282064c2f105d6 0x2cc40740a1883e)) (q (w 0x3b67bc86ef1866 0x41434e819f1f3d 0x12343198125021e 0x30cc18f80c30192) (w 0xbc41758b230dde 0x4ac05280888187 0x21b406183d107ee 0x1459186c30ae6))) (q (q (w 0x27c07682eb09c2 0x1bbc61980b31ef2 0x27c0198f5f00ea 0x1bbc61980b31ef2) (w 0x34342894e8067 0x2841c6400d9c86 0x30cc0598339001a 0x3d2427080050dde)) (q (w 0xc5c11f8bef0632 0x30cc059803310da 0x30cc05988730dde 0x2c4418400d8dde) (w 0xce4006883b109e 0x259c1cc85d8801b 0x101c30d861d1a66 0x1172019c0050b0e)))) (q (q (q (w 0x2f947a987930ab2 0xbc4187830d1616 0x15641724075800a 0x2c2c044c7970f26) (w 0xf6204fc00505fa 0x1f471d8af51e22 0xa2203ec00516b2 0x1f4050c12504a6)) (q (w 0x2fbc04f8313000a 0x1f616182b300ea 0x296019886d10de 0x2c2c18e8a710111) (w 0x21ca044cbef000a 0x11c0068033014a 0x219a006c017005a 0x2e44a088e70162))) (q (q (w 0x2504637893d00fa 0x3605c8017001a 0x245c00bc0b310c5 0x273a006c00d005b) (w 0x36c4432407d82fe 0x8fc72040a5801a 0x253c0cb868d0c2a 0x19447e6862917de)) (q (w 0x2e0c502870705d2 0x24cc39986e112fa 0x2c649788e31256 0xab4058803310c9) (w 0x24a44868047014a 0x1c3c1414033801a 0x248c02389290b0a 0x36006890d0066)))))) (q (q (q (q (q (w 0xeac019c6410029 0x190c00d870c814b 0x36ea058c73908be 0x19bc00a82010546) (w 0x2e0c22f80390162 0x269c15689d912fa 0x86023800d0042 0x243c5c08185007d)) (q (w 0x11c05c800d0042 0x61402740219516 0x13e4bd80e88073 0x3402380d70072) (w 0x22c10d40398042 0x71c37380150c8a 0x1ce40a58ba50e4e 0xc2a045c6c30ae6))) (q (q (w 0x7cc0a2866f0552 0x15cc39c84770a46 0xb5c04540b18d86 0x193c33686988187) (w 0x399422c81850b62 0xc5c0bf84eb0476 0x2e9417480b10632 0x32636185730e72)) (q (w 0x3241288ae10185 0x346d883391062 0xe437780470042 0x1bc035879e8187) (w 0x101c5c789b503d2 0x29e2064c0050b0e 0x6e42d884f30cda 0x13ac732845904aa)))) (q (q (q (w 0x21b2076c73902fe 0x32443780ed0112 0x1a0417480b117de 0x22a044c6c30ae6) (w 0x1ce40448ba504a2 0x161a044c6c30ae6 0x1404488311096 0xab416182c50566)) (q (w 0x84023800d0186 0xda006c02d0072 0x4e00e80130032 0x664b380b310d9) (w 0x219a006c0130019 0x8649e801d8166 0x29ca006c0b9001a 0x2cc432401b8036))) (q (q (w 0x34023c92b0073 0xe140968bc8801b 0x22e2118d3a8113 0x3c9a058c6c70ec9) (w 0x14fc51c82eb0486 0x4ec17e82591fd6 0xe6c2b440c38346 0x3d6162833881db)) (q (w 0x542bb8b210a39 0x1cc42fd83a90b6a 0x1e5a086c6c308be 0x29742ac90291bee) (w 0x31b41a2862f05c6 0xbf42d780050ebe 0xa41714115865a 0x21aa014c005026a))))) (q (q (q (q (w 0x3c0c780412186be 0xa42ac87832052 0x38440d5832d022a 0x4842d7800506ae) (w 0x10d400683930166 0x3faa014c0b10dc2 0x15ac1408d59059e 0x1f743f18461025e)) (q (w 0x1ecc3dd87b50f4a 0x176c1bb81a303a6 0x79c1df861b0c3a 0x1405c83bb03d6) (w 0x45401480e8822b 0x2c400683930e1e 0x45605988688053 0xb8a014c0290399))) (q (q (w 0x48600281351d72 0x3cc2014c0290031 0xfec3d68a0f06ea 0x163468a85910a32) (w 0x3a1c00282fd1c22 0xd5c2818c430dde 0x284c616412d8726 0xbf428c41398b5e)) (q (w 0xb0c0e181a30f02 0x18ac3808d050062 0x734281812d186a 0xa6058800d0052) (w 0x25cc096c0b310e5 0x35c027810d028b 0x3cc401783b481af 0x36a41fd8b4507ae)))) (q (q (q (w 0x2cc5a08cfb1eba 0x2e41c9870f0346 0x1bbc2818e87000a 0x34c088886c805f) (w 0x68c0598d4f110a 0x1bbc2818e87005e 0xa40e6800501ae 0x82014c0b1001a)) (q (w 0xa6014802f8172 0x1c0204ac0950019 0x21ac407862b0542 0x35e26285731ef2) (w 0x21ac315813918d9 0x2cc06b82b30032 0x914240812081af 0x256c65682e10626))) (q (q (w 0x30ec6198be512ce 0x35c41841218c36 0x3d41af81210166 0x15cc3618393009e) (w 0x1a0404a800d098a 0x25206bc0b10052 0x4c058800d021a 0x26142c38872812b)) (q (w 0x52086c8fd12e6 0x4c2998523059a 0x15cc39c8de3098a 0x4042318b988243) (w 0x214c06e8343090a 0x3d42c388308273 0x48400281391876 0x43439c8de309e6))))))) (q (q (q (q (q (q (w 0x15cc26280d7012a 0x28ba006c029001a 0x3401740298dc2 0x15dc00a400d808e) (w 0x1341ad85e0805f 0xbcc5bf8909043e 0x21ca026ca8f0326 0x13443b40959e46)) (q (w 0x35e2268014809b 0x1cc41d481f30029 0x68c09140f588be 0x244c4af8109021b) (w 0x19a2084c08f000a 0x1a2c779823f149e 0x140468c86290d22 0x432091c6c709e6))) (q (q (w 0x2b6c09182ad1212 0x10bc19d8add17e2 0x23c2e98017000a 0x43638783590212) (w 0x68c5f88d350b8d 0x424086891b0676 0xd6404780050e1e 0x4261ac808f022a)) (q (w 0x247c39581a30b05 0x23c0848955130a 0xe2c006800506b2 0x2cc4354109801a) (w 0x3d4c04e831c821b 0x10941e087bf156e 0x27621681a3000a 0x3d742118aaf01f9)))) (q (q (q (w 0x2d0456d858719f6 0x3a1c002849b0346 0x4c207ec6ef0a06 0x1e34535833b054e) (w 0x126c07e891b12be 0x1bbc2818e87000a 0x1eb45a1827281fb 0x14643cc83d7141e)) (q (w 0xbf47ae8da90846 0x310c00281a31682 0x48e37785031d0e 0xe4c091806910e5) (w 0x174c743835901fa 0x1bbc00280b1001a 0x13fa034c1090a06 0x140848069129a))) (q (q (w 0x82034c00d037a 0x243a010c069068e 0x140c05c894115b6 0x48c05c894081fb) (w 0x1a401080fd0726 0x8405c89368043 0x2cc4f9402180d2 0x340de802080d3)) (q (w 0x15cc399801a8043 0x1ccc4ff801a81fb 0x8402785730d82 0x3200dc013001a) (w 0x23c086410986b2 0x2f9c04f41238716 0xacc03a80d30d46 0x3d7c02e8c2d0586))))) (q (q (q (q (w 0xe2c04781230676 0x5c1c5808f025a 0x6c084838b011e 0xab403b401b801a) (w 0x2ecc0148a051086 0x2c4006873313fe 0x15ea010c0210172 0x845c0893d11ce)) (q (w 0x340de801b0172 0x1e243e38752801b 0x4cc06883028037 0x37540858cb11836) (w 0x8612c818d1db2 0x1f32006c00d008d 0x1ccc01440478c8e 0x1d66e7819a8053))) (q (q (w 0xba03bc5071841 0x1cc4630845f0752 0x70416e402f8d86 0x10bc5248adb1616) (w 0x68c439886d0112 0x1b0c05986e10dde 0x225407f8dca8113 0x222047c1a304b2)) (q (w 0x23a044cffb0792 0xaec157813b1e4e 0x245c06188950346 0x96448d8911122a) (w 0x21fa044c0050112 0x3a543d38be30bae 0x18a40cf868b067e 0xc74156823f1a32)))) (q (q (q (w 0x136c0e0831906b6 0x1b1c524859109e6 0x3437086ef08fa 0x2f542ad408f885e) (w 0x3d4c3c987590f12 0xbc439686511e86 0x1e5a04fc2e905d6 0xd6c3ac823f19e6)) (q (w 0x27c5f78feb1e0e 0x23c0ac806b00de 0x3423886c3085e 0x8b2047c1a30dc2) (w 0x27e1b18399154a 0x2da068c3c90259 0x23c06840b780e2 0x1b1c3a58089000a))) (q (q (w 0x5ec43140898792 0xf24044891b01a3 0x4b421780d08113 0x2242a283570b1e) (w 0x28a2044c1cd0792 0x1d6207fcd350666 0x41c1868f53000e 0xba439486511d3e)) (q (w 0x151412c82dd05fa 0x20c2083c1a31492 0x373c2858b4501fe 0x136c279849b10ee) (w 0xd9c2d7834a81ff 0x3d4c5a287af1b02 0x19443458f4307c2 0x136c38782e90e52)))))) (q (q (q (q (q (w 0xec428d41098a8a 0x1e4c7208ceb0566 0x1d6411f87d70fc6 0x3fac783835b2072) (w 0x3423e870f17de 0x1ac0d18a4909b6 0xd2a091c0b300de 0x3d4c31583ff0f5e)) (q (w 0x373c246868b168a 0x1ca44b786d30ca2 0x48c17481090e4e 0x1bc0598107011e) (w 0x136c2a2815900d6 0x1c3c56d842f1492 0x11c4361849b08fa 0xf240448005001a))) (q (q (w 0x5c1e4812d0346 0x12ca00bc1cd0792 0x1b0c114840505b2 0x226260851708e2) (w 0x64061c2bf0185 0x1e41d7410781d2 0x31ec21c8a1109ca 0x11c456184911752)) (q (w 0x1141a684c10a2e 0x2cc0838872808b 0x340448323000a 0x340448323022a) (w 0x2243a5826d008a 0x343638017088e 0x202c2928014802f 0x1163618a6d08be)))) (q (q (q (w 0x8846e782eb141d 0x80c18c8183176e 0x1e615f8005152e 0x2112083c2c50d55) (w 0x1c05b4109830e 0x107469a81590056 0x3412e8044800f 0x45600b804f0057)) (q (w 0x16446d4809f003d 0x6ac0e484f71886 0x343878d490b5e 0x21aa00fc1a31b9e) (w 0x2cc431801f030a 0x7e00c80050d02 0x21bc1798bef0191 0x7c0f581e7122e))) (q (q (w 0x7e00b81150d02 0x27e4a684ff12a9 0x5c0158005003e 0x1b4c15f818e803f) (w 0x4044e682e9188a 0x388c19180e90c96 0x2c3618779081e 0x3400b84bf08e2)) (q (w 0x26ac0e888fe8057 0x144b7897b10a6 0x9f436b8aac8193 0x2ac06281cb036a) (w 0x1f7c008811f19aa 0x10a403580c91876 0x40423e839d073e 0x13cc5a6833303b6))))) (q (q (q (q (w 0x1423884bf0926 0x247c2c388628157 0x1405589170193 0x388c0158ad5028a) (w 0x2c143bc8363081e 0x5c32584bf0016 0x4c00684710d86 0x3401a80168057)) (q (w 0x674083402b8056 0x314c1e4808e8157 0x3400280b10056 0x314c0e683c901a2) (w 0xf24096800d0056 0x340158c53039a 0x29240bd80fe811f 0x14006870f15b6))) (q (q (w 0x32600280c881a3 0xf2406480d10259 0x23fa068c357039a 0x314c06840ff9ad2) (w 0x23c00680b10056 0x41e4138b44811f 0x2c143bc8b670151 0x4c23886c3097e)) (q (w 0x3401580b1011e 0x23e1fb80148057 0x4fc5088a211971 0x4c22384c1041a) (w 0xafc5d5898e8153 0xa4c12d41159062 0x2eac18c82e90dfa 0x45608a850b0596)))) (q (q (q (w 0x57c08a810910d1 0x130425983630152 0x11423886c3003e 0x426009800d0056) (w 0x1a026c97b0099 0xc7c03c820305e2 0x218c0d182bf1e9e 0x1b0c02683230042)) (q (w 0x14022868108e2 0x34629802b0ba6 0x34022809f0026 0x4c0158109000a) (w 0x3142578a74800f 0x284456a80a9074e 0x2b0c0a484b30b6a 0x11c436184c10bf6))) (q (q (w 0x1c00f8013008a 0xaa003c00d0056 0x245a003c007037a 0x2dfc5f781e7016e) (w 0x4cc1798587125a 0x301a00fc18d0216 0x2ed429781850022 0x192c01a84710016)) (q (w 0x28a010c1bd097e 0x6140f1835d0076 0x2b540b68b4d0352 0x1c8c29780210dd2) (w 0x41241e1866d176a 0x8bc0de800b172e 0xd425f8b050ef2 0x1b0c01580070e72)))))))) (q (q (q (q (q (w 0x1e009800d08e2 0x21ca005c01305a1 0xfb426c402b9492 0xbcc09780cd190a) (w 0x5429b86e10216 0x3400385790aee 0xec01588688077 0x29b42b9854506ae)) (q (w 0x1c2bc8577002a 0x1e2015c04f001a 0xe4c1ab81cd035e 0x1c2b985450426) (w 0x15cc068403b8056 0xec01586ef0726 0x1a0400f403b800e 0xec0158393000a))) (q (q (w 0x35242d781c8803f 0x13dc20e81bd0032 0x21ac1ab858d0b1e 0x1514002801f10de) (w 0x61401583d50ae6 0x15e42bb80150076 0xac2b98513000e 0x2a41d7401f800e)) (q (w 0xb2015c07f0896 0xa3400b402d803e 0x3340978101193a 0x15142c684f30932) (w 0x541a684c10ae6 0x3400385790aee 0x112c1134017805a 0x14e40548a41093e)))) (q (q (q (w 0x20c440784c1069a 0x6640d0818d10c6 0x15e42bb80150d86 0x7c00680170026) (w 0x245c0644017800e 0x21a42558a40805b 0x3400f89110982 0x5c2bc8577002a)) (q (w 0x2b8a01dc0070ae6 0xec422833101b6 0x7c00b89110982 0xee00680070ae6) (w 0x624422802b1041 0xec1a684c10302 0x15e42bb8015001a 0x7c00b891110d2))) (q (q (w 0x7c2015c0070ae6 0x2444260802b04ce 0x15cc2bc801f002e 0x2192003c00d000e) (w 0xb1c49a40178a06 0x323c14880bc803f 0x210409e88648057 0x187c30d8db48077)) (q (w 0x4d40818f6c808b 0x6ec0d1823f0f26 0x38c0d18169063a 0xc5c32d8f08809b) (w 0x302470983d10e32 0x1e62c4850109ea 0xc7a03fc1a30795 0x108c5ec83d11e12))))) (q (q (q (w 0x4143b7409f8346 0x3c5474f812f047e 0xaec4f6897f12e2 0x9641388169055a) (w 0x2a6071803d0346 0x2a44bb804d10e9 0x13cc27a8501000a 0x13d427980a91a96)) (q (w 0x232026c0050a02 0x23628084f51812 0x2342c48c7d00f1 0x157c17a800500f3) (w 0x345a026c095009a 0x9644d282ad13da 0x140427a83ca811b 0x155457440a98346))) (q (q (w 0x25dc054842310ea 0x14279808d1a96 0x1e617a8078811b 0x2360468005008a) (w 0x23448d82d31305 0x2944ef404d809a 0x236009873b08be 0xaec50f808f141d)) (q (w 0x1c243718045055a 0x38c4d28169055a 0x4c39d8e71043a 0x140468d1704b2) (w 0x11b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1450149),(2,67),(3,17114521721),(4,53330475188253),(5,1148557008301646037),(6,17114497145),(8,1237125),(9,163),(10,14631420108),(11,954831846989602846),(12,1884262),(13,14647174209520560816132),(14,14362165334),(15,9371900838335818244189),(16,9408924968811555889205),(17,1040401341031989345),(18,9150287690829338124373),(19,123615616863447787264712722),(20,1148557008301170740),(21,172884214058002181004325378918828082561056),(22,16913072200),(23,77078356138419627368923188),(25,1139543212782469326),(26,123709488275657),(27,9798992004),(28,14227947604),(29,7822122118620218294325),(30,2040039),(31,1139536065151549513),(32,7637744768020833730696),(33,16711745608),(34,1040491),(35,9408979014206778736845),(36,314468810276103404803521347590),(38,76473413068265963725168693),(39,2064508),(41,7674638256168252833927),(42,9076770979996406718599),(43,4686036002956609339452),(44,21104030011616605075653977983905267734),(45,77077876451015018109108344),(46,4612194980716322824212),(47,5172631011987813803246212405805188),(48,609131789255712075864846884974),(49,15435874327),(50,123709689569481),(51,1769950940997263366),(52,139102583947370),(58,20771337609739730543990115838153981983),(59,563012082338471968),(60,314470926044037347021838368821),(61,1116972981668618360),(62,116559037759548),(63,2292174757820739149434900022018101),(64,2040049),(68,9408979020253421543625),(69,508960089508675615),(70,42041886283442871534957624573255319605),(73,4868335443787030466444542472159367),(74,131948912222261),(76,69827377897532),(77,633901773084934052332917293244),(78,32040113293508673926430737),(79,18777495616067495222851165422361157678),(80,2150190459327278769558703166464021),(85,68725986836509),(86,8523726907),(87,80273342496888),(88,991285),(89,868383),(90,10404368998033204142103),(91,277320634131324067962964557833),(92,8120885333),(93,21104029996760417651668833476456726557),(94,314473646348532921974772826128),(95,74357276821028091041325203),(96,30830781623002576042762246),(97,37783101304556011928436789),(98,12013690932),(99,68010268680581851062206621),(100,138551887741000),(101,572015431691812893),(106,572024230469156911),(107,1085491219885859022),(108,139102516093015),(111,4686036006255144509462),(114,9408979015306290380975),(115,117661971955765),(116,16912449642),(117,98531217821736868141146180),(118,7099155351185709521707718259490838),(119,2576175535806227546357594484736031),(120,117107988783156),(121,1139547059529613432),(122,631425893670518148125462642740),(123,117108525670452),(124,117107988668468),(125,702643465285042229),(126,77078356160943124741996706),(127,279806488106237627428247937030),(131,32734795242285617118247416556593627166),(134,15301689444),(136,309516143387856815767108599812),(139,314474553042897657139131244610),(141,56630687899679),(142,215426956971326925026759974916),(144,9408924968811555791005),(147,16711860310),(149,1080987620459790493),(150,16107044970),(155,1139537164662710374),(158,572010482547023901),(161,117661972291668),(162,1966192),(164,9076798002144061571207),(167,463926290983280672),(168,3763487111394867273767),(169,42540468506038256780661755525161254965),(170,9408979025201693687970),(171,77380587633869427754655918),(173,1080994217999245484),(176,1031445275377049801),(178,572019281995743270),(188,9187564039927376830671),(189,62129521303583),(194,1974501),(200,68010268698601747129802897),(202,572019281995808830),(213,463924644199129120),(216,136347495399456),(217,391859351230611484),(219,1783521666820161580),(222,1974503),(223,486444291670253573),(225,1315079681447600132),(227,11611185204),(229,15369281588),(230,1835104),(231,572023680243908705),(234,1324114368627269638),(235,69219305198682468769243342),(236,9371900805897406349341),(237,1013428127953821748),(238,20937612838337926415639070234420559890),(239,1153060607123234868),(240,68177841807427),(242,1121520016971981000),(246,1806001728584532012),(247,55531914272813),(250,8523726879),(251,68177841971287),(252,633902377990565719615758114961),(253,69825498578975),(256,102266259734690),(259,1148554810285105371),(260,55529901105197),(263,1144053407936053374),(264,4094124063),(265,8389484597),(266,9335137998564702265396),(267,279806489139381418888288976900),(273,4685981959758664695830),(274,3726625152293264719880),(276,1139528917520589001),(279,9445818456958974992544),(280,14228103252),(281,8855473099851636269140),(282,62129789452333),(286,53330475081745),(288,1148541615004664012),(293,16174686383),(294,2039860),(297,262474421304599456974683562005),(306,4685981953712290398240),(308,9335020892328060756020),(309,76473450434696401501757526),(311,9408875425917187055816),(315,633897843965317322347839201425),(316,12684795956),(317,33853833920188962826453008),(318,846774597487591476),(321,567510184340676681),(325,8855391971834075971657),(326,1974473),(327,116554742816852),(328,38388006936217795735076881),(330,2040037),(331,109955995107360),(335,1148541615004565708),(338,21103725760616362507641567295012454444),(341,1144050659156983928),(346,5192923331761425220960975106777298),(347,123153691902048),(348,9445881502405955821775),(356,9335137992516717682876),(361,2040009),(362,8302034751047588880529),(365,139100905775156),(367,495452589698629695),(375,572019281995743291),(380,69827377815599),(382,7583686688),(384,33854018585813373099032620),(387,65289927034751441219412030),(388,42540468506039163475021961799648600277),(392,8523409194030192042134),(394,609136020532996767301737037958),(397,77380661420850671200747726),(400,33551602663448636805144582),(402,626472924366137529570195841077),(403,314470926044023834573554679852),(404,224307217989731),(405,42540387319448252842171766540045312200),(407,69826102444063),(419,8322211925),(423,46734143561745),(424,14966317087),(425,77380661308242536896782496),(428,1892581),(429,4161118240),(430,1026932878649892996),(431,1876169),(432,544758907139085328025107210293),(434,896286152419237989),(444,12027736546106405347334),(445,136349911810081),(448,9408947487359112798260),(449,5050854846393859012713111079411813),(451,76776087785532471915823172),(452,626470505961037410960546078750),(453,1892553),(456,55530236723205),(458,477417848546000918),(461,47834259382294),(468,633902378470275652668515172404),(470,1842040974185308206),(473,314474250589811576729480953878),(475,139653010940109),(478,77077913344507014826090704),(480,15053020595190753755202),(484,131954817982561),(487,4685981958110806786071),(488,279806488733480985624857493553),(491,32039928803547739469381652),(494,42041825389171130161534528821805187144),(497,9335043396577402855492),(505,4612194980717128228937),(514,1148549861341847756),(517,436896997912944662),(522,123159530176565),(523,77380661294669607016644630),(542,2150175606465101724096830399414301),(543,12839492374438441811996),(547,1148536116775346377),(557,85771907293237),(559,1148557009375387855),(567,15052948535398095282194),(581,69826572509206),(582,68727664943149),(592,572017632325853206),(602,999917878962077846),(615,69826572435503),(616,136347965653052),(627,1130525566757953671),(629,1179681),(632,117112150016204),(652,1783494178089844768),(654,9335160511064878801074),(675,53332421566486),(684,1824004582758588422),(689,69825498406943),(704,8412688192242478899252),(707,68726590816287),(713,136354475212887),(718,8523620412),(730,15436906723),(735,139654620708924),(743,136347965653079),(746,1008859098793811989),(755,38388006967750141965844546),(761,1139542661952872654),(762,116558702215221),(776,12684894270),(779,32040297616812779986280454),(784,52232104517700),(805,1148541614467752086),(806,136354811420792),(811,62129319985199),(817,954832947373678676),(818,139096341798942),(820,13503584176538181550126),(824,626466576952128180762808254664),(827,123159664394293),(831,9187469458837173411893),(833,8523235350),(841,409631),(842,64382863906313925882445969),(857,116554071703605),(878,69823015378970),(892,21104030014093391627327606410210394158),(910,131949919076412),(922,1139514621251829812),(935,68723637968928),(936,1769950938648330244),(937,1787965337157812228),(938,50583239548948),(939,1751958533056086060),(941,1842008532686258180),(945,3252489),(946,2031669),(947,8523620383),(948,3350793),(950,1116978477548609557),(953,1067478469435760772),(954,207993875794555023565875363844),(957,3350811),(959,138555175903285),(964,3252519),(969,1783483730447679532),(972,1842030525603495980),(979,307041168527758110209454997532),(987,3285319),(991,14942340130748496445506),(992,14610298737421724516418),(993,14757823148216879308818),(996,1010196855158174857030407831584),(1002,68725852823612),(1004,2515281263158786803703400460992540),(1005,3318109),(1006,1842018981268070406),(1029,77078356160951921304895650),(1036,77380587593325485431103688),(1049,563009333827764284),(1050,572019281593180191),(1062,6510272543),(1080,17614238573116594006839822205619388460),(1086,77078356160943125211873442),(1087,4094124070),(1094,68727664525357),(1106,436896997912944672),(1116,563003284902903825),(1122,16913473660),(1126,68725986951197),(1128,16710942750),(1132,314474553042897657137050665020),(1136,5838905375),(1140,69827377405983),(1144,1117012568181407864),(1148,6912925703),(1153,1116972980930379896),(1171,1139536064412590180),(1174,3154378774),(1204,7583809553),(1214,1148557008301646014),(1223,4026794015),(1224,4026785821),(1226,9335174029560744943764),(1228,69827377741886),(1238,8523538485),(1239,5838544903),(1240,5838733332),(1241,572024230469492798),(1242,393247),(1243,563012082606874641),(1247,5839167517),(1249,40134322077713),(1251,69825296850966),(1259,69827377725500),(1263,1148557009912430812),(1265,1153060609405583580),(1269,2150173131189928875084353894891550),(1270,1148557009912299708),(1271,52232909922372),(1275,138552693194805),(1277,69827377872958),(1279,1148557008704381135),(1280,8523825246),(1281,8523849822),(1284,1013427027905683604),(1287,262470492037476332793191841836),(1290,486445391383535689),(1292,572019281996005438),(1300,8117535783463230349364),(1301,116556286443604),(1302,1148557008301629628),(1304,8523538463),(1307,3557007380),(1313,8523235366),(1314,69827377725493),(1316,508960090515644448),(1317,69825095983126),(1318,68725651447861),(1322,69822209851423),(1323,69825498316831),(1325,77380661434343326463181007),(1328,4624934147632914851794180778467380),(1331,68723033767967),(1334,1148557009375371469),(1335,8523218976),(1336,6912614447),(1339,486444291267928132),(1341,69827377856604),(1342,69826102698013),(1346,9187478468785342161058),(1347,454914145604149268),(1348,8389042196),(1350,508960090381426720),(1354,1148555905367113890),(1359,8117535783463565893684),(1360,8388976657),(1363,85767611654165),(1368,5839142982),(1371,1842018981268160520),(1374,68727664648261),(1378,53332488560657),(1380,8523751441),(1384,67627213692996),(1385,900789752851865672),(1389,62128917282889),(1394,138546988941409),(1395,436895897662758932),(1405,311327),(1407,8523137055),(1408,477434892520013853),(1410,9408852906269715611783),(1413,4899209223),(1415,74357239914028594649202823),(1417,77077913344508114606137545),(1419,1139537163924217958),(1423,62128917299273),(1424,9445881522747390451764),(1430,860291444220592181),(1431,8523317279),(1435,702644564997996597),(1437,6509813768),(1438,633901772974213054940499288148),(1442,2555846082063747991168796903096350),(1444,1026889442101403678),(1445,43985364615173),(1447,8389001245),(1449,5704507421),(1454,633902378359595112352035946518),(1462,56631627227183),(1469,262463237744553761984366157830),(1470,563017031214735420),(1472,138552828133500),(1473,1148557009174143191),(1474,109408319979558),(1479,4899201041),(1480,69826438160422),(1491,1135033560404377661),(1494,62129655373872),(1495,8486484176836352336015),(1496,495452590437032015),(1498,9408924968811891458255),(1501,8388861981),(1512,3557007382),(1513,9408956492909435781240),(1514,218257487486980),(1515,69825498669118),(1516,123314603042287727034376258),(1518,436899197338517535),(1525,51682885287958),(1526,5838979091),(1527,507923),(1529,572010485097603104),(1530,4685972950912223338535),(1535,2147737620),(1538,69826371133471),(1545,1823994134915096582),(1546,74356907868128918664896622),(1548,8523227183),(1549,2147663877),(1550,8301940153461960220805),(1551,1080981019094589574),(1554,131948912320545),(1555,131948912320532),(1558,563012082607079492),(1560,21104029996758301810123584488713207838),(1561,16912310332),(1566,17614218290706688381977924330357768212),(1568,68726054076475),(1571,69827176046639),(1578,144295676237469191225163156114291038543892),(1579,4612194980716792684617),(1581,4899127313),(1586,9408956494009484279928),(1587,68726255427661),(1588,68726255394893),(1589,77380144799410672321093833),(1590,59380540940324),(1592,463924644064911433),(1594,59380540940356),(1595,55531578957860),(1596,20605184100368234123130393486312914948),(1598,8523595835),(1603,12684083232),(1605,572024229395554336),(1606,68727664844845),(1607,69827377455136),(1609,68723436421151),(1613,136347495702615),(1619,55531042119757),(1620,572024229395554366),(1635,8389091360),(1638,50583642480708),(1639,9076770979996205965462),(1646,77078097798434753949089938),(1647,9076798002144061571218),(1648,572010485164277791),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1654,1946337300),(1655,1121517267924459668),(1659,77380587498685013277876277),(1660,46731391918109),(1662,7181320242),(1668,68723637854240),(1673,5839167541),(1675,139646433140789),(1676,76473708756679523212951740),(1680,1117003217701371920),(1682,572025879736934462),(1684,4624924243810295344893577338617988),(1687,1753111),(1688,1121517267924459716),(1692,32988368994321),(1699,10773353456489376153604),(1700,56631627210784),(1701,16643981375),(1706,436900845800652817),(1712,572025879736934494),(1714,1010196854899879905402200621122),(1719,454910296508121096),(1720,563012082607030325),(1722,5192923328738667936553635033972896),(1729,572019281996029983),(1733,986407079945412756),(1748,68725651120160),(1752,491551),(1754,8523825262),(1755,990910679573217413),(1760,563012082338537545),(1765,6509740052),(1767,563003284903239712),(1768,6308945982),(1772,123151745474613),(1775,2080612372),(1778,68723637747741),(1780,8389115933),(1787,53881573187643),(1788,76774168810674118380470304),(1792,572025879535558743),(1795,9335178530960543547549),(1798,572019281995948105),(1799,69827377897575),(1800,508960089911697440),(1801,123314344747336099095494722),(1803,3911007015289644908566),(1807,1139534415213011092),(1819,5839044627),(1820,56630687899667),(1823,32038969464750270773895174),(1825,8389492795),(1829,2555846082366163931527589801771038),(1832,5838782483),(1833,563017029335531597),(1835,56630687899710),(1844,1139534415213011140),(1853,69826370846742),(1856,382851053470777349),(1857,2576128491667288936085707345477676),(1865,30830043577577798159613956),(1870,572019280922140734),(1876,75264524615086170844102863),(1877,116558701961237),(1879,2150173130585465956269840052797468),(1890,116554742792225),(1892,436895898468089885),(1895,279807395833728110513388732462),(1900,6509813780),(1904,68726725271643),(1907,8523620439),(1910,69825297104934),(1911,47833453936662),(1912,5839044670),(1914,1139534415213011077),(1922,10134478901),(1923,6510067760),(1925,13429788191944442880044),(1931,69827377856572),(1937,5704687647),(1942,572024229798355023),(1947,69827377233949),(1953,62129789599789),(1956,68727060545581),(1957,16643981345),(1979,2535563671855448907461402672087084),(1992,9445872513899338244253),(2001,123151745458229),(2002,109956867620917),(2010,122106193763037307189305397),(2015,1139529467276009619),(2019,62127776047141),(2025,1026935627428962436),(2034,123153825923159),(2035,1031444175731146949),(2036,69825901289545),(2047,434207),(2048,16643981362),(2049,16643981365),(2051,53332622835741),(2054,1080949679992512532),(2061,8523726870),(2068,1819516378978680864),(2075,508963389520404559),(2076,1787969188669833225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x234047cf2310e9 0x13cc27a8501009a 0x202c5368bd2809b 0x20aa046c0130d86) (w 0x21d2052c91d1aaa 0x20480140a9906a 0x24bc524890c81a3 0x1514432819305a6)) (q (w 0x40e009893502aa 0xf408182330cc5 0x13cc026900301a2 0x33bc0668c26809b) (w 0xfb44ef83b68207 0x10146fc41058b0a 0x2a142a28d31020a 0x3ffc43c41058026))) (q (q (w 0x4160d181050112 0x24543298c0510c5 0x151401e8a490213 0x40c08282d30346) (w 0x400c068804d150a 0x21d2026c01309e6 0x2344c580d1827a 0x5d4004408d90a2)) (q (w 0x67415e9007025e 0x214443a80db085e 0x260c4c58089123a 0x24c442880d1011a) (w 0x13427988510a0a 0x14147918830811b 0x5542bb803281a3 0x764009845f13be)))) (q (q (q (w 0x13cc0688841057a 0x54c3248b2c8067 0x5544f6872f080a 0x4c35f803d13be) (w 0x212c03c884e81a3 0x34400f85051076 0x7a03cc4f30066 0x13cc01980d10076)) (q (w 0x7e026808d00f2 0xce00a85b5017d 0xc54667822902c2 0x11c459b845b01f6) (w 0x11c42618cef1b6e 0xf435f801f0077 0x7e279804d011a 0x26240d182bf0361))) (q (q (w 0x13cc33f404d803e 0x247c58f898480f3 0x2a142a282d300f2 0x299a03cc01309e6) (w 0x13403c85031d8a 0x1e400b408d803e 0x5e00f804d011a 0x7c00b807913ed)) (q (w 0x5e0268081009a 0x5543978f910809 0x1cbc15a80130dc2 0x7e26184710dc2) (w 0x1fc17b82ed013d 0xf401d404d8846 0x4dc4a5403b8d7e 0x1fe192894880f3))))) (q (q (q (q (w 0x254432980610705 0xa54192807f12ae 0x130c6778c1f003e 0xf403c86bf08e2) (w 0x186564892e803f 0x18449a857302a9 0x131c39e8b3d103a 0x204009801f124a)) (q (w 0x79200fc01709e6 0x35c030c74118d6 0x23615b88c480ff 0x1c746b08b2f10d9) (w 0x3f9c1c38545057e 0x2342b8856d0ae6 0xf45428d310666 0x2192046c013118a))) (q (q (w 0x2fe15f809f965e 0x19415c832b0635 0x1cdc10385730b42 0x131c05f893500cb) (w 0x20401e808d124a 0x5c279801f118a 0xbd47828306803f 0x5c7d1801e811b)) (q (w 0x244c1a78822817f 0x1cf467b804281a3 0x9dc14a82d301a2 0x20405f84c70e7a) (w 0x21ca05fc01f09e6 0x192068ce0f11d2 0x1dfa032c4c7007a 0x17d200fc01f017e)))) (q (q (q (w 0xca01dc8c50076 0xc546678161069a 0x36dc22d8b3701f6 0x11c469884c319de) (w 0x24d2019c6bf007a 0x5422683bd1e6e 0x186263817900c2 0x184032809f1269)) (q (w 0xafc4928841032e 0x2112019c0330076 0x1fa01dcaa7146e 0x15cc03285a11d52) (w 0x2122030c4c70e6e 0x2a9c8068a37011a 0x259467b892080cb 0x20414a82d300ca))) (q (q (w 0x131c01e88c50e7a 0x196279803b00c2 0x212442a808101a1 0xec03080650a22) (w 0xf400b84f30066 0x58c117401f803e 0xce70f82c90e7e 0xc6201dc8e910e9)) (q (w 0x3d2c2a282f51f6a 0xdc4c187db0292 0x3bd47df8033087e 0x11c40a689770dde) (w 0x7c4a98931097e 0x25b2032c6c5002e 0x262c4c18065011a 0x24c425f800b0066)))))) (q (q (q (q (q (w 0xce00f801712a6 0x7c019803b1311 0x8460f84928067 0x12fc019898b160a) (w 0x254c279893108e2 0x7c047801f002e 0x24c04180ae8043 0x16fa019c1a70082)) (q (w 0xee42882bd0ae6 0x8442882bd09a1 0xd842494041803e 0x4c361887c80cb) (w 0x12fc032864a80ff 0x2624288893108e2 0xec020898b00fe 0x214400b895309e6))) (q (q (w 0x75a00bc01f0042 0x2d2a00fc56d0ae2 0x2ffc43a4021867a 0x106546891c8077) (w 0x21d2032c0171519 0x149c00a407f8216 0x2f7402640838a72 0x1360d18e110b22)) (q (w 0x2a52047c0130401 0x4c39a40938026 0x17e009805e813f 0xf72057c01302a9) (w 0x4c1d440bf8026 0x35e00980f481a3 0xba06dc01301f9 0xdec0d840138026)))) (q (q (q (w 0xad452d85f2805f 0x3ee4c8887481eb 0x21ca07ec675011d 0xa2a081cc2519c2) (w 0x68c032c065012a 0x4163b284c3002e 0x237c00b804d10c5 0x130c486891b122e)) (q (w 0x1052026c1050eca 0x1d9402684c70986 0x41600b8ada809b 0x4144c380170205) (w 0x1b8423880f48207 0x68c14a806501eb 0x1343b280170e5e 0x263c43940658206))) (q (q (w 0x4560d182bf0207 0x1960328105130a 0x422082c72f0611 0x1943b2891b007a) (w 0x2432084c0651242 0x1cbc14a80f51f4a 0xafc0d18296823f 0x134084811f123e)) (q (w 0x3052032c0650eca 0x194c23886bf06ca 0xc944a4894b12ae 0xc92084c03d052a) (w 0x4244a8411f852a 0x41407a4109823e 0xf4084826f0e5e 0x3aac51b884881eb))))) (q (q (q (q (w 0x41601e894b026e 0x24d2084c5d5150d 0x3d4082808d1a2e 0x2363b2804d00ca) (w 0x25607a8095125d 0x25f45c1823702ad 0x1cbc14a84150dc2 0x1d9407a8095011a)) (q (w 0x2592046c065009a 0x231414a8a451ae2 0x2545228986812b 0x4402f4095918a) (w 0x1d9415b864b052a 0x1940468095118a 0x463b28017009a 0x24d202fca4d1251))) (q (q (w 0xf402f8e0f149a 0x1d940468017118a 0x2934497405f8022 0x234462801700be) (w 0x252202fc0110eca 0xd4a04ac9250212 0x38c755812b00fa 0x18439b82bf1512)) (q (w 0x4402f8295012a 0x1d9400b808d118a 0x1d940218065009a 0x1d92008c76505a6) (w 0x4ba008c0110102 0x664020401780c6 0x19c54440438a16 0x23843ea85690fc2)))) (q (q (q (w 0x2c4a026c8f9057e 0x874049405f8a5e 0xfdc3398a0f0e5a 0x3f439640618d82) (w 0x18447886e70282 0x18636089771202 0x1b8439786bb16b9 0x34bc5e8406386d6)) (q (w 0x238441840658022 0x19603280111086 0x19e01e88e110d9 0x19c7738e0d1221) (w 0x2134031887880fb 0x49c033807d0226 0xa5a031d0030022 0x18c49089ed055a))) (q (q (w 0x49c032807d0a76 0x37640d180112006 0x23140089003024e 0xb4c8014063a006) (w 0xd1c147406380c6 0x24940089003024e 0x400c093834700c6 0xab408140638022)) (q (w 0x2614773898713da 0x24bc4c2853b0346 0x49c4a88065068e 0x18e80180630022) (w 0xa5404d81631ae9 0x2654266873d05a6 0x18c80188c500ca 0x2bc023824080cf))))))) (q (q (q (q (q (q (w 0x383401f820f040e 0x14d4169892f121a 0x19401e858500f2 0xd1c0338063118a) (w 0x18e0089003024e 0x19e0d18a6710d9 0x1403382130185 0x19dc0319003007a)) (q (w 0x4544a840678022 0x263a033c06300ce 0x1cdc0fc886709d6 0x4449d8e0f128e) (w 0x14bc80184cd007a 0x18c15f806500ce 0x238414a886a807b 0x1f481b804c80fb))) (q (q (w 0x234470780050b0a 0x44c1b584a711c2 0x238443188e111a2 0x18c8018067007a) (w 0x20a201ed00305a6 0x1cdc0fc84eb1386 0x133408989ad130e 0x444a0891b0a5e)) (q (w 0x400c0328067007a 0x39c01ed00305a6 0xf435940118022 0x460088d130022) (w 0x153c2508bf517d5 0x400c0408010807b 0x13622880148023 0x42031c76710cd)))) (q (q (q (w 0x154c38940118162 0x2c5c4b740658cb2 0x186c6da897e80cf 0x9c3f5407d8c3e) (w 0x27bc4f585670852 0x107c1e840278c42 0x21e2046c68b0d1a 0x38044a640938166)) (q (w 0x1c43c40958c36 0x1c4ab40af90ce 0x1c4bf40b1926e 0x1e442440c3927a) (w 0x2cc057407992de 0x19c01a892881c7 0x7dc49e4067922a 0x3d6006820e81cf))) (q (q (w 0xa9438c869b1761 0x3f617a80451b6a 0x40e48780071241 0x41642a80071085) (w 0x3592084c00d1269 0x18d463a41158a0e 0x2ed414f411f957a 0x132c297887900be)) (q (w 0x17e43988311412 0x381a091cd8b1fcd 0x1e9a095c01105b6 0x29f42ce81cf05de) (w 0x772098c01105ea 0xbc416f8e390a8e 0x44c205836b1de2 0x406c0808306826f))))) (q (q (q (q (w 0x9f209cc65305ea 0x1d9c431413b891e 0xd7c06c81031222 0x1b1409c8914827b) (w 0x12fc078801f017e 0x4f42c28e1f0a5a 0xd7c48d80d90206 0x2fe02781850022)) (q (w 0x4ee008813b0e15 0x29c40ef8131109d 0x73c783874906b6 0xbd436385850346) (w 0x211209ec011008a 0x4fe008874903be 0x4f409f81db1061 0x1b1c02280cb0166))) (q (q (w 0x4f60088005000e 0x4f409fc0c301c5 0x2fc027818501b2 0x364073801c817f) (w 0x93200ec04f017e 0x2fe4c4804f8022 0x6144c14141803a 0x2474054804f028f)) (q (w 0x2a600e835f009e 0x4413485cb0255 0x52e12b90008293 0x4402781cb04fa) (w 0x3346ef887482a7 0x1b840a4885102a6 0x13c0a080a91316 0xb6c01740a9803a)))) (q (q (q (w 0x13c00e80a9055a 0x4ea017c0110282 0xbd435685cb190e 0x262c58784e7032e) (w 0x240c00f885106aa 0x12fc734800b01e2 0x387c77a852d03b6 0x72c027802f12a6)) (q (w 0x440a08471003a 0x7c2e78942803f 0x326c4a1402f803a 0x105a054c01d003e) (w 0x394089896d06d6 0x1ccc023809f18ca 0x2a44a9852d145a 0x193448e802f1316))) (q (q (w 0x744c4801f1286 0x76008824d0022 0x2234148874f0179 0x1417a8f070346) (w 0x2b4c488401f8daa 0xbe00e85fb0206 0xbc023c35f1235 0x179c03286f8805f)) (q (w 0xd7c36a89171222 0x194c6b082ff060a 0x196002801d1a4a 0xd7c48b81cf1221) (w 0x5ea032c02f00ca 0x19405880af0186 0x7c00e402f805e 0x7436a8f2d008a)))))) (q (q (q (q (q (w 0x25cc0e7401f839a 0x254200fc01f030a 0x3c1a00fc01f030a 0x68c4468ca90056) (w 0xae36a800505ea 0x1960028587015d 0x7e00f80c3003a 0xf24054ce0f039d)) (q (w 0x7343408393003a 0x28a2057c01f005e 0x373c27984f7020e 0x161c0d18adb1492) (w 0x233408280c3000a 0x48a05ec011085e 0x135424c8b4507ee 0x29246e784f309ee))) (q (q (w 0x161c0d18adb017a 0x10bc466810501ee 0x7c05780c30162 0x74002802f0726) (w 0xf408b401f8022 0x2544348113000a 0x11a017c01d1462 0x33f43e0403d830a)) (q (w 0x4743ba801b08da 0x22940998c1b00d6 0x68c0558dcb1b9e 0x44c2a38005026e) (w 0x7401780478022 0xf600f803d08fa 0x24442f282831295 0xbc01e89510bf6)))) (q (q (q (w 0xeb4814402f803e 0x33f41cd87c90f7e 0x26bc3ba826108da 0xbf403b81331836) (w 0x140d180ab1b96 0xf600881130a8e 0xbc00f801d08fa 0x6140a2401f839a)) (q (w 0x97c1b68320805f 0x3bbc44682890c36 0x3fa417a8db50d06 0x6ca03bc1130daa) (w 0x2eec04ac18b05e6 0xd6407b8ba68157 0x1f0c353825704fa 0xacc1d681ed0652))) (q (q (w 0x34945f780d5055a 0xbd404c8a03091a 0x11f42db86d5008a 0x4400e81cb0dde) (w 0xd6448a4099827e 0x2be08980770916 0x2f648b86ef0191 0x2f414183590031)) (q (w 0x26400e835f015e 0x7e00f802f0b0a 0x7c0a3407f80fe 0x1dd413090008133) (w 0x4cc0978c1b00d6 0x193448e800508fa 0x7c4a981a300fe 0x142c020407f8022))))) (q (q (q (q (w 0x26400e81a300fe 0x10600f89530c9a 0x7403fc2c501f5 0x250c02081db10a2) (w 0x247200ec011003e 0x352c326801d1cae 0x761ac801f12da 0x20fc48881db121d)) (q (w 0x13c00e401f8022 0x347738934803b 0x1d9c43240418172 0x7400689350133) (w 0x1b43298246815f 0x1d4c3d08ab703aa 0x33a46738e130f12 0x31f4056887f1916))) (q (q (w 0x140c28087a70532 0x91a05ec011040a 0x1f742ac8bd90f42 0x16442a983d7013a) (w 0x81408780bd0b1a 0xc645f78b011832 0x1145378bf3072a 0x38a04ec1a305ea)) (q (w 0x3404e80bd92fe 0x14020801d015e 0x2be0a38041803a 0x9f435b80c519b9) (w 0x191c2028ed9019a 0x135c34084f31a32 0x262c36189890b0a 0x2474217887503f6)))) (q (q (q (w 0xd1c4a180af06be 0x44020801d1262 0x2bc1af891d15b6 0x1044c482db0396) (w 0x3b2442840c58022 0x7449881a3018a 0x1041af891d085e 0x370448e40c5815e)) (q (w 0xd7c062801d1262 0x1060278041015e 0x9f2057c347024d 0x4407b40c58022) (w 0x35600880f08193 0x3e2071c01104f1 0x440e140e58022 0x3de00882da81e3))) (q (q (w 0x298204fc011013d 0x442c040f98022 0x40e00887a681f7 0x2a7a082c0110ee9) (w 0x4459041078022 0x47600881da822f 0x9a2091c0111a8d 0x441c041278022)) (q (w 0x4ee0088214825f 0x3420a0c011038d 0x4400940d18022 0x35e00880d68027) (w 0x23a008c0110051 0xb0c1804029843a 0x23644cc89fb0566 0x1b6c26d8716811f)))))))) (q (q (q (q (q (q (q (w 0xb0c1298afe828f 0x62c4eb8bff1926 0x1db41bd803a8293 0x94c7bb84848077) (w 0x1584684815383a2 0x331c1798dd108ca 0x55617981130512 0x120a0abc04f1305)) (q (w 0xcd43f8868b1e16 0x74450787570852 0x59434e86db06ce 0xbd411a89b3032a) (w 0x5a0acc653015a 0x1e449480dd032e 0x1a4a00bc4c50272 0x21d417a89b30d3e))) (q (q (w 0x7440ac80fc81bb 0x1140b2823510ca 0x142db82f51c1e 0xbc32981f5003a) (w 0x1d443ee8e8081fb 0x27ac2b387e10fd6 0x1a7436d85d907fe 0x2fbc50c810f0d36)) (q (w 0x194c0fa8e7b0e2a 0x6424d80fc82b3 0x1dec05a868281fb 0xf0412f82b30dba) (w 0xcbc43140b5941e 0x3f61ac80fc82bb 0x219a0a1c01d0285 0x50c05c893d065e)))) (q (q (q (w 0x3ca0a1c0fd000a 0xaaa057cb81015e 0x50c00e80fd0e1e 0x42449840fd809e) (w 0x2c605889528213 0x30c00e800d0125 0x1fc428414381fa 0x57e1af891c80ff)) (q (w 0x62c0aa41618286 0x58405c815e82ab 0x57e00e80fd0212 0xee432a86f70119) (w 0x94c0a987550762 0x1a4c3528db10586 0x21d40c58cc715f6 0x54e4bb808d92da))) (q (q (w 0x424017800506b2 0x4405f801d02be 0x50c07e80b11316 0xec08440418082) (w 0x50c020801d01fa 0xd1c002808c8077 0x57c017835912ee 0x7407e81090172)) (q (w 0x13200ec04f0076 0x2ba017c0a3088a 0xaa01dcb8101ea 0xe443ad402b808a) (w 0x41c23785d710c6 0x14ec43f8df7015a 0x16bc53e88310206 0x2f5c60c8bef0032))))) (q (q (q (q (w 0x43c7838319040a 0x21ac17a886f072a 0x21bc011801d0346 0x21d2011c0050ece) (w 0x2b9401180418ece 0x73403180990056 0x91c03681348047 0x43c5ea879b1c7e)) (q (w 0xac470b87930eae 0xc6460c8045040a 0xda015c2f514de 0x73a01bc0d501ca) (w 0x218c17a84c1060e 0x88a026c76710de 0x134080800510de 0x4c2026c7670346))) (q (q (w 0x90c11f80450152 0x1342178a4904ca 0x10602080230346 0x133c12181190c2d) (w 0x271c2b18d831dda 0x13617a855714ae 0x8c020892b10ca 0x24f402688668083)) (q (w 0x8e0e680230082 0x1f9465387b701d5 0x36d420185670fb2 0x13cc0a383e31402) (w 0x272020c33b05ea 0x175c060404d800a 0x4d4112887f015a 0x306405b81031ade)))) (q (q (q (w 0x29bc18c835b1616 0x11406582f517de 0x1340e640458676 0xfbc02940238046) (w 0x74007835d1fa6 0xd043168a76801f 0x16bc37b85c0809b 0x14e17a83190676)) (q (w 0x1434029818b1861 0x8a029c2f509f6 0x18e7738023809e 0x744b0892712c5) (w 0x18c7f2802280db 0xae0cb802a8047 0x18e00e895b0219 0x3152046c58710d5))) (q (q (w 0xa2409286a51ca6 0x3064115831d1486 0x100c17a80230b0a 0x26636a8db51406) (w 0x9ac1648611045d 0x47c507409d8e7e 0x311c201855d011e 0xbec52a89fb1332)) (q (w 0x18c36a8c8d191e 0xa1408f80ee8147 0x3234051817101be 0x18c50182f50daa) (w 0x11c407d8cde8147 0x1f405940a9803a 0xac42940ad8e1e 0xbd4011811d013a)))))) (q (q (q (q (q (w 0xe24275409d800a 0x20c443180f7008a 0xa34015886510ee 0x18c056809d000a) (w 0x284088402b8046 0x51c2d780e11882 0x2d40478c3d08ce 0x16146f4809918ce)) (q (w 0x28c4cc84030046 0x223400289fb0c36 0xbd40318bef0daa 0x12d413f8b84808b) (w 0x16426f81010d4e 0xbe408f801f016a 0x15142c285af0176 0x186c05189990806))) (q (q (w 0x1b54446800513f6 0xd425f806305ea 0x7e01180450462 0x37c5d381010621) (w 0x8c408e801f11b2 0x266430d8545008a 0xbd4031802313f6 0x7e01586ef000a)) (q (w 0x8c135893d00d1 0x219a015c01f128a 0xac49e88e70146 0xba00fc145003e) (w 0x92c04889e300aa 0x1dcc1f780370352 0x8bc3388819013e 0x3bd47348e1f0a5a)))) (q (q (q (w 0x11c425f811d0592 0xae00e828d0e7e 0x18a40de8a1512d9 0x13c146891d0276) (w 0x1db4676402f817e 0xac498802f10a2 0x21d405f804f0216 0x8c00f8063009e)) (q (w 0xbe02789428057 0x522015c01f0056 0x18c011858500a6 0x6f44b64045800a) (w 0x474498804500a7 0xa3448e89770046 0x116015801f10ea 0x3d2c0228de510a1))) (q (q (w 0x20417a802b003e 0x55a015c01f005e 0x3bc200fc02b003e 0xbd45c880df0bae) (w 0x7c08980632036 0xac33288768057 0x2472015c01f1462 0xbe00e803f051a)) (q (w 0x13c01585cf003d 0xd41c58016803f 0x5e00f80230b0a 0x12fc09e813900cd) (w 0x7c340802308fa 0x245406580788057 0x1f4015803902b2 0xbd438780230b0a))))) (q (q (q (q (w 0xd44431402b803e 0x8c25f813d0152 0x116362801f0d02 0xc9a02ac00502b9) (w 0x1342418ccd004e 0xab410480410912 0x8c2c2807d065e 0x9e19d801f0e1e)) (q (w 0x12c0948e930511 0x2fbc010839d0746 0x2b446da40218676 0x8fc01086870d12) (w 0xcec0138319062e 0x11401c80550196 0x3a400b802b0ba6 0x1f400282f517de))) (q (q (w 0x5e00f870f00c6 0x25b2010c0dd003d 0x8600b80210716 0x3c385859709cd) (w 0x12fc01b87730136 0x387c2968ef51cd2 0x42c1d9400f803a 0x7c121818b047e)) (q (w 0xab4007893116a6 0x25dc4da8b2f0476 0x2b244158023017e 0x5c0108875003e) (w 0x159c5a48ee0801f 0x15c1d687eb0b0e 0x27ec30d865b0cb2 0x161417a8e0f1332)))) (q (q (q (w 0x3c002801f0046 0x2ca007c04f003a 0x3c433800f127a 0x1d5c3be80f0801f) (w 0x406c17a83ce802f 0x8600f8653001e 0x8e0078e9d003d 0x185c7498ecf037d)) (q (w 0x14432d86a304be 0x292c80d86830512 0x7dc0f081131de2 0x7c0118bed0042) (w 0x1b1c007849b00da 0x4024402185ea 0x31dc2e080170d46 0x186c32d8e83157a))) (q (q (w 0x27ec4cc82b30586 0x3c3158a7b1e2e 0x8400f8e0f0daa 0xe2c489400185ea) (w 0x3c000895900ee 0x74010801f1c1e 0x2b443a4001800a 0x34a2000c04f0002)) (q (w 0x232007c01d018e 0x1c036801d12b6 0x74002896112ca 0x45c28e401f8002) (w 0x117c0688721002a 0x1b0c06b80130e62 0x56000813e8027 0x5406c81f701d1))))))) (q (q (q (q (q (q (w 0x344bf80928043 0x1ae2010c0010042 0x174c2da84710296 0x250c36189890dc2) (w 0x7400080211316 0x8fc12181028047 0x33e46d889b50422 0x21d47a580131306)) (q (w 0x262c4bb85d30b6a 0x408489431312 0x4e0118021003a 0x21d4426802f12a5) (w 0x326c00940238936 0x38c02d40278042 0x8c0138953145a 0x4c24d80f31316))) (q (q (w 0x8e00080211312 0x8c48e803f0b25 0x844c480130936 0x30c0328013803a) (w 0x20c08340218002 0x214416281b08047 0x2c40d18023004f 0x262c4a18035088e)) (q (w 0x3424129402b8002 0xbcc5ff8cc715f6 0xbc411e402f8346 0x140178874806b) (w 0x84015810912ee 0x2eba017c0010026 0x644053800f0a46 0x30740d3845505aa)))) (q (q (q (w 0x25a411d882b1a42 0x174c01582f3136a 0x4844c184c50ae6 0x250c4c5802f0162) (w 0x21d400080130042 0x944c1400f8042 0xac084800f051a 0x3e00080210026)) (q (w 0x9ea012c0711675 0xb0c012802b96da 0x68c6638db1136a 0x45463880a4804b) (w 0x1e64562891d12ee 0x25dc04b8aa1006a 0xbe0d18cc7123a 0x25dc009802510e9))) (q (q (w 0x84007801f123a 0x5040148792804b 0x95c13080c52072 0xc6434982ad0586) (w 0x68c1798b3b198e 0x11c409788750192 0x16d40128dc10212 0x25dc00980050ba6)) (q (w 0x24744c589430d86 0x74000800f0042 0xbc40f7827a804b 0x245a78cc7005e) (w 0x68c4bb85af000a 0x7c162800f0086 0x4c010802510a2 0x1b0c25f80a88013))))) (q (q (q (q (w 0x240588573001e 0x4010898b1286 0xb0c5c7802a8013 0x7c4bb89b51b62) (w 0x62c663800f123a 0x54c43a80210026 0x3c48e85d30026 0x8400280090212)) (q (w 0xeb469c40098002 0x3e27b8115141e 0x3c2c68da910e1 0x331c6a481ab1172) (w 0x1462007c1a50b5e 0x1cc3b48763022a 0x9842368cfd001e 0x4cc60d8137020a))) (q (q (w 0xf40d58dcb1a92 0x44c05c85af0346 0x732007c00111f2 0x2e404a80c900be) (w 0x4002814d001e 0x1b5c6348eae8043 0xb0c2468fc70e02 0x21bc3158e43002e)) (q (w 0x31b481b86570062 0x16bc010862b185a 0x53400780b9012a 0x3c1418863000a) (w 0x2e4002814d012a 0x7bc5bd400f8002 0x33b4619814f198e 0x16bc1628197169e)))) (q (q (q (w 0x3c05588310dde 0x2e4002811311f2 0x7c00980b90212 0x16a007c0010012) (w 0x262c2c980c9051a 0x1fc0008009001e 0x55200bc00f0026 0x5c0848977000a)) (q (w 0x400780130012 0x22009c00f10ea 0x3c009891d0236 0x2f2004c00f10ea) (w 0xf4023400f8002 0x161c43c40138002 0x2e408480d9131a 0x4002897f001e))) (q (q (w 0x39441cd8150801f 0x26bc082846d1c6e 0x372c0998c1b0366 0x6200bc1130346) (w 0x3d0a00fc0090716 0x1fec3c9842f0cd2 0x4c175801b130a 0x22940d9892d1836)) (q (w 0x68c00b83c91616 0x3a2009c0010226 0xb2003c00701ce 0x3b200bc00d01b2) (w 0x85c23687e31dc2 0x26c460d81050036 0x431581131616 0x10a47708e4a8037)))))) (q (q (q (q (q (w 0xc3c3488bad1ba2 0x3aba010c0010626 0xcdc34e86d70736 0x844198b7d0e02) (w 0x21bc096862b0036 0x7404a811310d6 0x6f40098007002e 0x3423e80d90032)) (q (w 0x7c0078009000a 0x6f44af4007802a 0x48c4ad895901fe 0x2ac41cd8379072e) (w 0x1ecc14386a30d4a 0x304c3a88e930f06 0x24b460d80cf135e 0x1c0cb8ced0266))) (q (q (w 0x5400280090226 0x111c0114007803a 0x240038052801b 0x5040a580c4801f) (w 0x49c09580f702b6 0x262c4a180c90dc2 0x400e8007001e 0x3d2411f80748027)) (q (w 0xbcc0d18cc7136a 0x2474009898910ea 0x1408e800d0162 0x260c4a1898b12ee) (w 0x360008007001e 0x22c27a8c791db1 0x1bc0358a8d0346 0x38441f9810b0266)))) (q (q (q (w 0x7c48e88750346 0x260c4b08977000a 0x1c0068a2b001e 0x40e2009c01d0012) (w 0x1e4c099805d01a6 0x331c4da8f49047e 0x21d47a582f30216 0x441c58989123a)) (q (w 0x3451580130162 0x262c4b08977000a 0x3c4c1800912da 0x36000801d000e) (w 0x2245158cf910e9 0x3c4a1898b0012 0x1c006837b10a2 0x22c21e40118002))) (q (q (w 0xb04158823f151a 0x2c443a8991136a 0x260c4bb80050016 0x3c006837b10a2) (w 0x250c4c48011123a 0x2e00080071316 0x2b9c05889ff01b5 0x2c515876d0676)) (q (w 0x25844c48011123a 0x262c004896d0d82 0x1c00688511286 0x3403f801d0002) (w 0x1c64d800b800e 0x1ec0018032801b 0x11d423984f1018a 0x69c34a80f90d6e))))) (q (q (q (w 0xc6462d82ad1056 0x7c48e800f0226 0x254c29780c90016 0x352c00e8007001a) (w 0xfc4c48027000e 0x2c24d801f123a 0x74003800d12a6 0x2472001c0071e96)) (q (w 0x1c004896d0716 0xc2c81c81b68023 0x319403082a30266 0x5bc0b58085010e) (w 0x69c4d880cd01a6 0x13cc27d850d1056 0xab40088c57136e 0xbcc18c8cc71a12))) (q (q (w 0x25dc00288751e96 0x344a9896d1316 0x2144089849b0076 0x240018a2b137e) (w 0x3c4c1800b12c2 0x13c000801d000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h96 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u116 Z2688 116)⟩,⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u27 Z1358 27),Z2135,Z2859⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1569,Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u12 Z778 12),Z4161,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1798,(R Z2433 u79 79),Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2018,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z4014,Z401,Z401⟩,(R u85 Z1481 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4113,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1659,Z2358,Z3257⟩,⟨(R u12 Z795 12),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2482,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1196 32),Z2045,Z2793⟩,⟨⟨(R u65 Z441 65),(R Z4033 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1514 32),Z2251,(R u121 Z3036 121)⟩,⟨⟨Z654,Z4129,Z654,Z654⟩,Z1729,Z2377,Z3307⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3968 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2061,Z2824⟩,⟨⟨(R u12 Z474 12),Z4080,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1548 u96 96),(R u37 Z2290 37),(R u121 Z3132 121)⟩,⟨⟨Z706,Z4145,Z706,Z706⟩,Z1763,Z2400,Z3352⟩,⟨(R u116 (R u92 Z1033 92) 116),(R u37 Z1913 37),(R u116 Z2626 116),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3871,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u116 Z2692 116)⟩,⟨⟨Z291,Z3995,Z291,Z291⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2875⟩,⟨⟨(R u12 Z517 12),Z4101,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1573,Z2344,(R Z3207 u122 122)⟩,⟨⟨(R u12 Z782 12),Z4165,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1809,Z2439,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),Z2023,Z2753⟩,⟨⟨Z405,(R Z4021 u20 20),Z405,Z405⟩,(R u85 Z1493 85),(R (R Z2196 u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z570 12),Z4117,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u37 (R u1 Z1678 1) 37),Z2365,Z3261⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u116 Z1847 116),Z2486,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,Z2049,Z2799⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1518,Z2257,(R u92 Z3085 92)⟩,⟨⟨(R Z669 u69 69),Z4133,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1735,Z2385,(R Z3315 u96 96)⟩,⟨Z923,(R u101 Z1892 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3972 u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1288,(R u57 Z2074 57),Z2832⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,Z1553,(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨⟨Z719,Z4149,Z719,Z719⟩,Z1772,Z2406,Z3359⟩,⟨(R u21 Z1052 21),(R u101 Z1934 101),(R u116 Z2676 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u116 Z2697 116)⟩,⟨⟨Z332,Z4001,Z332,Z332⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R Z2164 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z521 12),Z4105,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u32 Z1614 32),Z2348,Z3231⟩,⟨Z786,Z1815,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3940 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2029,Z2767⟩,⟨⟨(R u1 Z414 1),(R Z4025 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1503 32),Z2215,(R u121 Z2940 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4121,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u101 (R u65 Z1704 65) 101),Z2369,Z3292⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2511,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,Z2053,Z2806⟩,⟨⟨(R u12 Z462 12),Z4043,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1532,Z2266,(R u92 Z3097 92)⟩,⟨⟨Z690,Z4137,Z690,Z690⟩,Z1752,Z2389,Z3319⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R Z2592 u122 122),Z3703⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3976 u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2093 121),Z2842⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R u32 (R u27 Z1558 27) 32),Z2325,Z3166⟩,⟨⟨Z731,Z4153,Z731,Z731⟩,Z1782,Z2413,Z3390⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),(R u116 Z2680 116),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2009,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z359,Z4007,Z359,Z359⟩,(R u21 Z1456 21),(R Z2169 u122 122),Z2909⟩,⟨⟨(R u27 Z529 27),Z4109,(R u27 Z529 27),(R u27 Z529 27)⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2353,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z790 12),Z1825,Z2472,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),Z2034,Z2776⟩,⟨⟨(R Z429 u137 137),(R Z4029 u20 20),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1510,Z2220,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z640 u5 5),Z4125,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1725,Z2373,Z3298⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),Z2547,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3962 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2057,Z2814⟩,⟨⟨(R u12 Z470 12),Z4047,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1544,Z2276,(R u57 Z3112 57)⟩,⟨⟨Z700,Z4141,Z700,Z700⟩,Z1758,Z2394,Z3325⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z177,(R Z3980 u79 79),Z177,Z177⟩,(R u92 Z1326 92),(R u121 Z2106 121),Z2852⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,(R u32 Z1562 32),Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z746 u143 143),Z4157,(R Z746 u143 143),(R Z746 u143 143)⟩,Z1788,Z2425,Z3447⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),(R u116 Z2684 116),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u116 Z2689 116)⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u12 Z513 12),Z4098,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u27 Z1570 27),Z2341,Z3199⟩,⟨⟨Z779,Z4162,Z779,Z779⟩,Z1799,(R Z2434 u79 79),Z3495⟩⟩,⟨⟨⟨Z35,Z3910,Z35,Z35⟩,(R u21 Z1132 21),Z2019,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,(R u85 Z1487 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4114,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2359,Z3258⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2483,Z3551⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u32 Z1197 32),Z2046,Z2794⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1515 32),Z2252,(R u121 Z3037 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4130,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1730,Z2379,(R Z3312 u96 96)⟩,⟨(R Z904 u20 20),(R u101 Z1889 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3969 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2064,Z2826⟩,⟨⟨(R u12 Z475 12),Z4081,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1549 u96 96),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z709,Z4146,Z709,Z709⟩,Z1765,Z2401,Z3353⟩,⟨(R u116 (R u92 Z1035 92) 116),(R u37 Z1915 37),Z2646,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3872,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u116 Z2693 116)⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,(R u92 Z1435 92),Z2148,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4102,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2345,(R Z3209 u122 122)⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4166,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,Z1810,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2025,Z2764⟩,⟨⟨Z406,(R Z4022 u20 20),Z406,Z406⟩,Z1496,Z2201,(R u121 Z2937 121)⟩,⟨⟨(R u12 Z576 12),Z4118,(R u12 Z576 12),(R u12 Z576 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2366,Z3262⟩,⟨(R u21 (R u1 Z836 1) 21),Z1848,Z2487,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2050,Z2802⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,Z1519,Z2260,(R u116 (R u92 Z3087 92) 116)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4134,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1737,Z2386,(R Z3316 u96 96)⟩,⟨Z924,(R u101 Z1894 101),(R u116 Z2579 116),Z3690⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3973 u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1296,(R u57 Z2076 57),Z2837⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,(R u32 (R u27 Z1554 27) 32),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨⟨Z720,Z4150,Z720,Z720⟩,Z1773,Z2408,Z3375⟩,⟨(R u21 Z1057 21),(R u101 Z1936 101),(R u116 Z2677 116),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3900 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u116 Z2698 116)⟩,⟨⟨Z333,Z4002,Z333,Z333⟩,Z1447,(R Z2166 u122 122),(R u116 Z2890 116)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4106,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u32 Z1620 32),Z2349,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z787 32),Z1818,Z2467,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),Z2030,Z2768⟩,⟨⟨(R u1 Z415 1),(R Z4026 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1504 32),Z2217,(R u121 Z2941 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4122,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1712,Z2370,Z3293⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1874 37),(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,Z2054,Z2811⟩,⟨⟨(R u12 Z463 12),Z4044,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1533,(R Z2273 u76 76),Z3105⟩,⟨⟨(R Z697 u142 142),Z4138,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1753,Z2390,Z3321⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),Z2594,Z3706⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3977 u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2096 121),Z2849⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,(R u32 (R u27 Z1559 27) 32),Z2329,Z3167⟩,⟨⟨Z734,Z4154,Z734,Z734⟩,Z1784,Z2414,Z3415⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R u116 Z2681 116),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2011,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z371,Z4008,Z371,Z371⟩,(R u21 Z1461 21),Z2170,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z531 27),Z4110,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2354,Z3239⟩,⟨(R u32 Z791 32),Z1831,Z2475,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2035,Z2777⟩,⟨⟨(R u65 Z434 65),(R Z4030 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1511 32),Z2221,(R u121 Z3026 121)⟩,⟨⟨(R Z642 u5 5),Z4126,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1726,Z2374,Z3301⟩,⟨Z883,(R u37 Z1880 37),Z2548,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3963 u20 20) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),Z2058,Z2815⟩,⟨⟨(R u12 Z471 12),Z4048,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1545,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z701,Z4142,Z701,Z701⟩,Z1760,Z2395,Z3327⟩,⟨(R Z984 u91 91),(R u37 Z1908 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z179,(R Z3982 u20 20),Z179,Z179⟩,Z1331,(R u121 Z2109 121),Z2854⟩,⟨⟨(R Z506 u76 76),Z4093,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u32 Z1563 32),Z2335,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z747 u143 143),Z4158,(R Z747 u143 143),(R Z747 u143 143)⟩,Z1791,(R Z2430 u79 79),Z3449⟩,⟨(R u85 Z1068 85),(R u37 Z1960 37),(R u116 Z2685 116),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u116 Z2690 116)⟩,⟨⟨Z287,Z3993,Z287,Z287⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4099,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R u27 Z1571 27),Z2342,(R Z3205 u122 122)⟩,⟨⟨(R u32 Z780 32),Z4163,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1800,Z2435,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3911,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),Z2020,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,(R Z4017 u20 20),Z403,Z403⟩,(R u85 Z1488 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z566 12),Z4115,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2361,Z3259⟩,⟨(R u32 Z797 32),Z1845,Z2484,Z3599⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1202 32),Z2047,Z2795⟩,⟨⟨(R u65 Z446 65),Z4037,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1516 32),Z2254,(R u121 Z3039 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4131,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1732,Z2382,(R Z3313 u96 96)⟩,⟨(R Z906 u20 20),(R u101 Z1890 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z139,(R Z3970 u79 79),Z139,Z139⟩,(R u121 Z1271 121),(R u57 Z2067 57),Z2829⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,(R Z1550 u96 96),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z710,Z4147,Z710,Z710⟩,Z1770,Z2402,Z3355⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u116 Z2674 116),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u116 Z2695 116)⟩,⟨⟨(R Z298 u69 69),Z3998,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2152,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z519 12),Z4103,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u32 Z1608 32),Z2346,(R Z3210 u122 122)⟩,⟨⟨(R u12 Z784 12),Z4167,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1811,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),Z2026,Z2765⟩,⟨⟨(R u1 Z408 1),(R Z4023 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1500,Z2206,(R u121 Z2938 121)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4119,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,(R u101 (R u65 Z1698 65) 101),Z2367,Z3263⟩,⟨(R u21 (R u1 Z842 1) 21),(R u116 Z1860 116),Z2488,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2051,Z2803⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1520,Z2261,(R u92 Z3088 92)⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1749,Z2387,Z3317⟩,⟨Z932,(R u101 Z1895 101),(R u116 Z2583 116),Z3694⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3974 u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1305,(R u57 Z2080 57),Z2840⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,(R u32 Z1556 32),(R u101 Z2320 101),Z3155⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,Z1774,Z2409,Z3384⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u116 Z2678 116),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u116 Z2699 116)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4003,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1449 21),(R Z2167 u122 122),(R u116 Z2897 116)⟩,⟨⟨(R u27 Z524 27),Z4107,(R u27 Z524 27),(R u27 Z524 27)⟩,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2351,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z788 12),Z1819,Z2470,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3942,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),Z2031,Z2770⟩,⟨⟨(R u1 Z417 1),(R Z4027 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1506,Z2218,(R u121 Z2942 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4123,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,Z1723,Z2371,Z3295⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),Z2537,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1227,Z2055,Z2812⟩,⟨⟨Z466,Z4045,Z466,Z466⟩,Z1536,(R Z2274 u76 76),(R u57 Z3106 57)⟩,⟨⟨Z698,Z4139,Z698,Z698⟩,Z1755,Z2391,Z3322⟩,⟨(R Z959 u20 20),Z1905,Z2610,Z3742⟩⟩,⟨⟨⟨Z173,(R Z3978 u79 79),Z173,Z173⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z2850⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,(R u32 (R u27 Z1560 27) 32),Z2330,Z3168⟩,⟨⟨Z743,Z4155,Z743,Z743⟩,Z1785,Z2416,Z3417⟩,⟨(R u85 Z1064 85),Z1957,(R u116 Z2682 116),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2016,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,(R Z1470 u157 157),Z2181,(R u57 Z2924 57)⟩,⟨⟨(R u27 Z532 27),Z4111,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2355,Z3242⟩,⟨(R u32 Z793 32),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2476,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1190 32),Z2042,Z2778⟩,⟨⟨(R u65 Z437 65),(R Z4031 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1512 32),Z2222,(R u121 Z3027 121)⟩,⟨⟨(R Z643 u5 5),Z4127,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1727,Z2375,Z3302⟩,⟨Z901,(R u37 Z1882 37),Z2551,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3964 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),Z2059,Z2816⟩,⟨⟨(R u12 Z472 12),Z4049,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1546,(R u37 Z2284 37),(R u57 Z3118 57)⟩,⟨⟨Z702,Z4143,Z702,Z702⟩,Z1761,Z2398,Z3328⟩,⟨(R u92 Z1026 92),(R u37 Z1910 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨Z180,Z3984,Z180,Z180⟩,(R Z1339 u122 122),Z2117,Z2855⟩,⟨⟨(R Z507 u76 76),Z4095,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u27 Z1565 27),Z2336,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z749 u143 143),Z4159,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1796,(R Z2431 u79 79),Z3488⟩,⟨(R u85 Z1069 85),(R u37 Z1961 37),(R u116 Z2686 116),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u116 Z2691 116)⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R u12 Z516 12),Z4100,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u27 Z1572 27),Z2343,(R Z3206 u122 122)⟩,⟨⟨Z781,Z4164,Z781,Z781⟩,Z1808,Z2437,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2022,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,(R Z4020 u20 20),Z404,Z404⟩,(R u85 Z1490 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z567 12),Z4116,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2362,Z3260⟩,⟨Z818,Z1846,Z2485,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1205 u20 20),Z2048,Z2796⟩,⟨⟨(R u65 Z449 65),Z4038,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1517,Z2255,Z3052⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4132,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1734,Z2383,(R Z3314 u96 96)⟩,⟨Z920,(R u101 Z1891 101),(R (R Z2566 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z141,(R Z3971 u79 79),Z141,Z141⟩,(R Z1282 u91 91),(R u57 Z2070 57),Z2830⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,(R Z1552 u96 96),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,Z1771,Z2404,Z3357⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),(R u116 Z2675 116),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3897 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u116 Z2696 116)⟩,⟨⟨(R Z323 u5 5),Z4000,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2161,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4104,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u32 Z1609 32),Z2347,Z3211⟩,⟨(R u32 Z785 32),Z1814,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3917,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),Z2028,Z2766⟩,⟨⟨(R u1 Z411 1),(R Z4024 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1501 32),Z2207,(R u121 Z2939 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4120,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,(R u101 (R u65 Z1703 65) 101),Z2368,Z3291⟩,⟨(R u21 (R u1 Z847 1) 21),Z1866,(R u57 Z2490 57),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2052,Z2804⟩,⟨⟨(R u12 Z460 12),Z4042,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1525,Z2263,(R u116 (R u92 Z3096 92) 116)⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,Z1750,Z2388,Z3318⟩,⟨Z936,(R u101 Z1896 101),Z2586,Z3696⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3975 u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2086,Z2841⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,(R u32 Z1557 32),(R u101 Z2322 101),Z3158⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,Z1775,Z2411,Z3385⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R u116 Z2679 116),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2700⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,(R u21 Z1452 21),(R Z2168 u122 122),(R u116 Z2898 116)⟩,⟨⟨(R u27 Z528 27),Z4108,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2352,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u12 Z789 12) 32),Z1822,Z2471,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3943 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2033,Z2771⟩,⟨⟨(R u1 Z421 1),(R Z4028 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1507,Z2219,(R u121 Z2944 121)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1724,Z2372,Z3296⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1878 37),Z2541,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3961 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2056,Z2813⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1543,(R Z2275 u76 76),(R u57 Z3111 57)⟩,⟨⟨Z699,Z4140,Z699,Z699⟩,Z1756,Z2392,Z3323⟩,⟨Z981,(R u37 Z1906 37),Z2613,Z3745⟩⟩,⟨⟨⟨Z174,(R Z3979 u79 79),Z174,Z174⟩,(R u92 Z1317 92),(R u121 Z2102 121),Z2851⟩,⟨⟨Z504,Z4091,Z504,Z504⟩,(R u32 Z1561 32),Z2332,Z3178⟩,⟨⟨(R Z745 u143 143),Z4156,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1787,Z2420,Z3446⟩,⟨(R u85 Z1065 85),Z1958,(R u116 Z2683 116),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2017,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R u85 Z1475 85),Z2188,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4112,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2356,Z3247⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2478,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3949,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1191 32),Z2044,Z2790⟩,⟨⟨(R u65 Z440 65),(R Z4032 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1513 32),Z2250,(R u121 Z3028 121)⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1728,Z2376,Z3304⟩,⟨Z902,(R u37 Z1885 37),Z2560,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3967 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2060,Z2823⟩,⟨⟨(R u12 Z473 12),Z4079,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1547 u96 96),(R u37 Z2287 37),Z3129⟩,⟨⟨Z703,Z4144,Z703,Z703⟩,Z1762,Z2399,Z3351⟩,⟨(R u116 (R u92 Z1030 92) 116),(R u37 Z1911 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,(R u27 Z1355 27),Z2124,Z2856⟩,⟨⟨(R Z509 u76 76),Z4096,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u27 Z1566 27),Z2339,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1797,(R Z2432 u79 79),Z3489⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),(R u116 Z2687 116),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
