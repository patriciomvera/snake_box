import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644833376) (lf 155655) (lf 155655)) (lf 12819292327) (lf 139103053652125) (lf 3211583)) (node (lf 936845489248256140) (lf 12819292335) (lf 130857454854342) (lf 3539303)) (node (lf 10403111055) (lf 5436448837) (lf 131407143362735) (lf 12080021539)) (node (lf 7315234829) (lf 1531274456545771588) (lf 3162371) (lf 126456051843126))) (node (node (node (lf 4630814725) (lf 16107044971) (lf 4630814725) (lf 4630814725)) (lf 4228358203) (lf 15101321431) (lf 3539273)) (node (lf 5704687637) (lf 680003) (lf 136904835915945) (lf 3506547)) (node (lf 1297089473536032784) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 15436374118)) (node (lf 11879702695) (lf 999917878962077846) (lf 3375385) (lf 131954281152576))) (node (node (lf 13356032135) (lf 68723570810909) (lf 1013431976714764496) (lf 3539285)) (node (lf 47832446984199) (lf 1026932878448541828) (lf 68727060930605) (lf 3441023)) (node (lf 30239724199943) (lf 16040714439) (lf 2072789) (lf 14362673238)) (node (lf 97318524493969) (lf 6376087635) (lf 3309861) (lf 1597547))) (node (node (lf 918828891648401540) (lf 35738356244535) (lf 13134568226422339960868) (lf 3514795)) (node (lf 12550643867) (lf 4765294601) (lf 69826572574823) (lf 98966515908636)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 1711436586065690716) (lf 123157382692916)) (node (lf 3691405331) (lf 68725987057693) (lf 3326257) (lf 16644735060)))) (node (node (node (node (lf 1335429) (lf 15301697636) (lf 1335429) (lf 1335429)) (lf 12282405033) (lf 53332690001999) (lf 3408193)) (node (lf 1812127763) (lf 1581121) (lf 1071984270166769830) (lf 3244399)) (node (lf 12819030159) (lf 7315497029) (lf 9372022478413690945710) (lf 12885426211)) (node (lf 15906218125) (lf 1531274456545656852) (lf 3252619) (lf 16644489270))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819325083) (lf 140202699612375) (lf 3260747)) (node (lf 117108525670547) (lf 1613893) (lf 1117024664621465828) (lf 3187075)) (node (lf 811043) (lf 7449747535) (lf 1007715) (lf 2031651)) (node (lf 16040452263) (lf 123709622509781) (lf 3522841) (lf 14227767363))) (node (node (lf 73735) (lf 103916399665309) (lf 123709823844560) (lf 3473751)) (node (lf 14429642887) (lf 6912925767) (lf 110016824881924623630434348) (lf 11275468816)) (node (lf 10847144907794593103878) (lf 1712209) (lf 1745077) (lf 1376363)) (node (lf 97318390276241) (lf 14832853147) (lf 3326247) (lf 2031811))) (node (node (lf 13892722831) (lf 69823350956079) (lf 61029942616135) (lf 3342691)) (node (lf 14698373275) (lf 1477237857751449608) (lf 69826572574767) (lf 13087506460)) (node (lf 1433773) (lf 132505178579089) (lf 1711436585126035516) (lf 15772057652)) (node (lf 33538661720085) (lf 105180088500219139439820828) (lf 3473717) (lf 125358687682646)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 16711606441) (lf 69825364418639) (lf 3547567)) (node (lf 1220629) (lf 1441187619047702576) (lf 7047274597) (lf 3408241)) (node (lf 122058542629006) (lf 14027432133) (lf 13577312605488510992464) (lf 1597603)) (node (lf 4228259887) (lf 52232641470535) (lf 3416479) (lf 13087801408))) (node (node (node (lf 2617434119) (lf 139654083887216) (lf 2617434119) (lf 2617434119)) (lf 68723839311931) (lf 14967038159) (lf 3359055)) (node (lf 954862087049461892) (lf 5704818693) (lf 876643) (lf 3416479)) (node (lf 55528894341157) (lf 7449862223) (lf 811059) (lf 17046683683)) (node (lf 8781505959783715618958) (lf 136354006221012) (lf 3326235) (lf 15033172035))) (node (node (lf 92918464454789) (lf 139101174472877) (lf 59930162520101) (lf 3178845)) (node (lf 188425) (lf 56630687883271) (lf 139104396091597) (lf 116557896908816)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 8389615707) (lf 16912810108)) (node (lf 106114751733905) (lf 53332555817045) (lf 3260715) (lf 17047249022))) (node (node (lf 927837190414786694) (lf 11732696719620923932718) (lf 61029808136231) (lf 3457381)) (node (lf 6241624093) (lf 1695949) (lf 110621361574202983892762670) (lf 126454307012636)) (node (lf 1053944579064430754) (lf 5839167571) (lf 1720444884832075838) (lf 139650057355316)) (node (lf 11363464594523139899412) (lf 121510733455517) (lf 3408183) (lf 16644751446)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 16711688361) (lf 140202833862875) (lf 3408201)) (node (lf 3557007381) (lf 106115624304816) (lf 136904835916005) (lf 3506545)) (node (lf 794653) (lf 14832738501) (lf 13577312605488242360368) (lf 14362632278)) (node (lf 7449468967) (lf 1540278906820018198) (lf 3547567) (lf 125357211287616))) (node (node (lf 11208351879) (lf 68723839311925) (lf 6510338141) (lf 3391829)) (node (lf 3691175943) (lf 97926681115943859833552900) (lf 1941613) (lf 3539325)) (node (lf 99517413531813) (lf 14966989007) (lf 2040037) (lf 12886278208)) (node (lf 62126769446929) (lf 6376104027) (lf 3293473) (lf 15435874371))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 13134568226422340206660) (lf 3318163)) (node (lf 1270064574820999186) (lf 127008023044231) (lf 9298240007368016167084) (lf 138548129792016)) (node (lf 11342766217) (lf 6510223377) (lf 2072701) (lf 12080144436)) (node (lf 3691421747) (lf 53332555767885) (lf 3178801) (lf 126458065109076))) (node (node (lf 114910844559503) (lf 140200686117039) (lf 13208364209916567142438) (lf 3408231)) (node (lf 990878240020267148) (lf 1794255) (lf 140203907735759) (lf 138548935098396)) (node (lf 7315267629) (lf 5839151123) (lf 17114710206) (lf 116560447045686)) (node (lf 1396149973036711974) (lf 139103322218701) (lf 3522871) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819292311) (lf 1826911) (lf 3277119)) (node (lf 936845489248256136) (lf 17114325175) (lf 130857454854310) (lf 3244397)) (node (lf 12819062935) (lf 6241787981) (lf 9372026984762366017710) (lf 12080930868)) (node (lf 12685025453) (lf 1531274456545771540) (lf 3187075) (lf 12214689846))) (node (node (node (lf 10000375941) (lf 16108052592) (lf 10000375941) (lf 10000375941)) (lf 4228341787) (lf 140202833862863) (lf 3162443)) (node (lf 46732801187861) (lf 811075) (lf 136905372803301) (lf 3539315)) (node (lf 303139) (lf 1695823) (lf 1085498367919390896) (lf 1335403)) (node (lf 12819243183) (lf 122060287959190) (lf 3408153) (lf 16644571200))) (node (node (lf 7305658333200028598407) (lf 95509714830349899919622172) (lf 123709958095064) (lf 3359063)) (node (lf 12282159251) (lf 1630279) (lf 68726792429645) (lf 3473791)) (node (lf 56628540203047) (lf 13893165199) (lf 2072757) (lf 15033761888)) (node (lf 106114751783057) (lf 6376087579) (lf 3211559) (lf 16107044931))) (node (node (lf 9731956871) (lf 69823350956091) (lf 1062977070777794724) (lf 3539297)) (node (lf 14698127515) (lf 1477237857751449668) (lf 62129856897103) (lf 100066027552796)) (node (lf 385069) (lf 132505178595473) (lf 1711436586065690684) (lf 125356405981236)) (node (lf 1482805) (lf 68725718556749) (lf 3375413) (lf 138552693194836)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 16711606453) (lf 69825498701911) (lf 3473729)) (node (lf 82814444134824463330082835) (lf 35738356260913) (lf 130857387475110) (lf 3285391)) (node (lf 104463940632718) (lf 7315628109) (lf 1974385) (lf 12886237248)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 3293443) (lf 138550679928886))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 104466222637210) (lf 14967070935) (lf 3293515)) (node (lf 99516339626117) (lf 5704884293) (lf 1117024664621449384) (lf 3219847)) (node (lf 1368227) (lf 6375989319) (lf 1007699) (lf 2031779)) (node (lf 12819226767) (lf 136903762043093) (lf 3195163) (lf 14228676692))) (node (node (lf 73733) (lf 139100906021021) (lf 6913040483) (lf 3490135)) (node (lf 14429905047) (lf 5839052807) (lf 110016824868412175078228012) (lf 98965710602256)) (node (lf 127005338443943) (lf 6510223439) (lf 2040041) (lf 1925288)) (node (lf 132503030833321) (lf 14967070875) (lf 3162411) (lf 16912449603))) (node (node (lf 11745222791) (lf 69823216705591) (lf 61029942616103) (lf 3375461)) (node (lf 981886983818403986) (lf 1477237857751433224) (lf 69826438291535) (lf 116558702215196)) (node (lf 1532077) (lf 132506252353681) (lf 139104060407996) (lf 131953475846196)) (node (lf 1387141674136125476) (lf 123709890978005) (lf 3506485) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 12953493673) (lf 12913153249393756520526) (lf 3227973)) (node (lf 3556941843) (lf 12953575613) (lf 7584161895) (lf 3441009)) (node (lf 122058542596238) (lf 14832771277) (lf 13577312605488510992432) (lf 14227767331)) (node (lf 7449485359) (lf 52232641372183) (lf 3449251) (lf 116561118134336))) (node (node (node (lf 4764917767) (lf 16913465468) (lf 4764917767) (lf 4764917767)) (lf 68723570860085) (lf 17114587351) (lf 3457359)) (node (lf 1237015) (lf 6778560517) (lf 1007723) (lf 3441021)) (node (lf 55528894275589) (lf 7449731087) (lf 679987) (lf 17046986878)) (node (lf 1450033) (lf 136354476007638) (lf 3490077) (lf 15033983072))) (node (node (lf 9887797121270329483268) (lf 139101174472861) (lf 59930430971941) (lf 3277149)) (node (lf 172041) (lf 127008023109831) (lf 139104396091565) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 7583965261) (lf 8389615675) (lf 17047027838)) (node (lf 132504104607913) (lf 68725987057755) (lf 3309867) (lf 117661971955796))) (node (node (lf 1187857) (lf 12953575611) (lf 13208364209916567371846) (lf 3506533)) (node (lf 85837127663780156267462668) (lf 1679555) (lf 140203907735783) (lf 10469859356)) (node (lf 3288703013) (lf 6107603027) (lf 1720444884831944766) (lf 105565330604086)) (node (lf 1387141674136010772) (lf 139103053766813) (lf 3424567) (lf 138552827412566)))) (node (node (node (node (lf 2483101701) (lf 16644882534) (lf 2483101701) (lf 2483101701)) (lf 105565331554472) (lf 15101321435) (lf 3424585)) (node (lf 5704491029) (lf 1597507) (lf 128108608659625) (lf 3539313)) (node (lf 532497) (lf 13758931085) (lf 13577312604388730732592) (lf 15033172003)) (node (lf 4228243471) (lf 1540282755446259734) (lf 3383707) (lf 126456722931776))) (node (node (lf 13355835527) (lf 68723839311917) (lf 1585320401457348688) (lf 3424597)) (node (lf 5838659591) (lf 117111747289221) (lf 68727060930661) (lf 3359103)) (node (lf 125905692598437) (lf 16040730831) (lf 2040021) (lf 1376323)) (node (lf 11215908654132681342992) (lf 6241869907) (lf 3326241) (lf 15436636262))) (node (node (lf 112710479126669) (lf 9298023808194401697964) (lf 13134568226422340206628) (lf 3375457)) (node (lf 1270064576834273307) (lf 963883583311200390) (lf 8855504637150434525356) (lf 139647641436176)) (node (lf 11342749833) (lf 7583965201) (lf 68727732019293) (lf 13087703092)) (node (lf 3959857203) (lf 68725987057749) (lf 3211569) (lf 14227955796))) (node (node (lf 792713258540826760) (lf 17114341567) (lf 13208364209366475784230) (lf 3424615)) (node (lf 990895282651873428) (lf 1794243) (lf 140203907735727) (lf 139648446742556)) (node (lf 4094009381) (lf 1744981) (lf 17114579134) (lf 117659958689846)) (node (lf 1396149973036711958) (lf 123709890863261) (lf 3359035) (lf 15033262176))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 12282290327) (lf 53332690034775) (lf 3350935)) (node (lf 936845489248239752) (lf 17114325167) (lf 1071984270166769830) (lf 3342701)) (node (lf 12819062927) (lf 7315529805) (lf 8855513644349823500462) (lf 12214255651)) (node (lf 15906250925) (lf 1531270608053633044) (lf 3195139) (lf 15772074038))) (node (node (node (lf 13221601413) (lf 2031723) (lf 13221601413) (lf 13221601413)) (lf 94905178124558541550665754) (lf 15101321423) (lf 3195211)) (node (lf 46732801122309) (lf 1614019) (lf 132506789388457) (lf 3252619)) (node (lf 319523) (lf 5436465223) (lf 1085498367650955440) (lf 1925283)) (node (lf 12819226791) (lf 118761685827734) (lf 3473689) (lf 138551351017536))) (node (node (lf 1122313) (lf 106115557187741) (lf 123709958095056) (lf 3408215)) (node (lf 14429642899) (lf 5839118407) (lf 68726792429613) (lf 3506559)) (node (lf 56628540137479) (lf 16040714383) (lf 1876181) (lf 15302197348)) (node (lf 132503030849681) (lf 104576584825608357357961242) (lf 3227943) (lf 16107724912))) (node (node (lf 113809185431687) (lf 35738356211759) (lf 1892455) (lf 3228003)) (node (lf 120409073885339) (lf 1477224662940811272) (lf 62129856897071) (lf 105563585773596)) (node (lf 483375) (lf 132506252353741) (lf 1711436586065559612) (lf 126455917625396)) (node (lf 33538661834773) (lf 68725718556701) (lf 3391797) (lf 139652204838996)))) (node (node (node (node (lf 1204359) (lf 131956697071716) (lf 1204359) (lf 1204359)) (lf 12953510057) (lf 69825498701903) (lf 3506497)) (node (lf 10403111059) (lf 4362592317) (lf 1908841) (lf 3342703)) (node (lf 122056126677134) (lf 7315496973) (lf 62129856946257) (lf 548899)) (node (lf 1433647) (lf 990910679573102740) (lf 3326211) (lf 139650191573046))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 1548349) (lf 17114587355) (lf 3342667)) (node (lf 117108525670533) (lf 6778626117) (lf 893035) (lf 3375485)) (node (lf 1351717) (lf 7449731143) (lf 1007667) (lf 16912449571)) (node (lf 16040583343) (lf 136904298930391) (lf 3244315) (lf 14362001475))) (node (node (lf 139273) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 963870385950048390) (lf 6912794631) (lf 132507057823949) (lf 100065222246416)) (node (lf 127005875314855) (lf 7583965263) (lf 16712016089) (lf 16107503728)) (node (lf 106114751766673) (lf 122060556427418) (lf 3195179) (lf 16913031292))) (node (node (lf 13892706439) (lf 69823216672815) (lf 57731273252903) (lf 3391845)) (node (lf 1286173) (lf 745551) (lf 69826438291503) (lf 123155772080156)) (node (lf 1433763) (lf 1080987069898670284) (lf 2089087) (lf 16644472884)) (node (lf 1387141674136125460) (lf 139103322218715) (lf 3522869) (lf 15772336214)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 16711688373) (lf 12913288357932669026382) (lf 3342661)) (node (lf 5704425491) (lf 12953575601) (lf 7584161893) (lf 3457393)) (node (lf 237585) (lf 15906513101) (lf 111225344864161882050265136) (lf 14228414548)) (node (lf 4228243495) (lf 1540282755446358086) (lf 3482023) (lf 117660629778496))) (node (node (node (lf 4765048839) (lf 17047683198) (lf 4765048839) (lf 4765048839)) (lf 35738221977645) (lf 17114587343) (lf 3178833)) (node (lf 3691175955) (lf 55531042086981) (lf 1941739) (lf 3473789)) (node (lf 10773132750418740527108) (lf 100949364644900102929432590) (lf 1666398938913718322) (lf 12080971828)) (node (lf 62126769446959) (lf 136354476007636) (lf 3211553) (lf 15301640259))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 57731139018789) (lf 3342685)) (node (lf 153933104447496) (lf 118211393151111) (lf 139104127393965) (lf 123154966773776)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 8523833435) (lf 100067638165556)) (node (lf 132503030800529) (lf 68725718605909) (lf 3326251) (lf 123159530176596))) (node (node (lf 26939175854089) (lf 140200686117051) (lf 13208364209916567371814) (lf 3539301)) (node (lf 103914386186381) (lf 1794253) (lf 132507192058063) (lf 131951865233436)) (node (lf 4094042157) (lf 5704933395) (lf 1720444884026638398) (lf 12214362166)) (node (lf 1499191) (lf 123709890928845) (lf 3473719) (lf 139652339056726)))) (node (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 136351657132200) (lf 123710025162959) (lf 3457353)) (node (lf 3556941829) (lf 565315) (lf 136905372803303) (lf 3359091)) (node (lf 794641) (lf 15906611405) (lf 1085498367919587536) (lf 15033720928)) (node (lf 7449600047) (lf 12617996332616565440534) (lf 3244301) (lf 12885778496))) (node (node (lf 11208417415) (lf 68723839311901) (lf 123709890961617) (lf 3473749)) (node (lf 5838921751) (lf 125907840311429) (lf 62129722662989) (lf 3383707)) (node (lf 125905424130181) (lf 14027448463) (lf 2039989) (lf 1597608)) (node (lf 11216124826914795126800) (lf 8255152219) (lf 3178789) (lf 876611))) (node (node (lf 95118293049477) (lf 9298010295745849426076) (lf 13134550210374361710628) (lf 3408225)) (node (lf 1270064576834265106) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 15637815465) (lf 101553901350691461298487312) (lf 68727732019261) (lf 116560312827956)) (node (lf 3557187603) (lf 53332555767837) (lf 3244337) (lf 15772319828))) (node (node (lf 936828446616682632) (lf 12819325111) (lf 128108608413863) (lf 3457383)) (node (lf 990895282651873420) (lf 1053962173398220994) (lf 140203773452495) (lf 1376291)) (node (lf 7315234853) (lf 51132995624981) (lf 140203706269886) (lf 123157516910646)) (node (lf 1396146124410372118) (lf 139103322218653) (lf 3391803) (lf 15772418144))))) (node (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 104465886920854) (lf 69825498701915) (lf 3375425)) (node (lf 1543675923) (lf 9371810785588751548590) (lf 127558852591782) (lf 3211631)) (node (lf 14966546575) (lf 6241755205) (lf 9372026984762365821102) (lf 12215148598)) (node (lf 15906349229) (lf 12544200348022960848916) (lf 3227907) (lf 131953610063926))) (node (node (node (lf 11074183301) (lf 2031851) (lf 11074183301) (lf 11074183301)) (lf 12685107355) (lf 17114603743) (lf 3244363)) (node (lf 99516339626131) (lf 1630403) (lf 136905372803241) (lf 3449251)) (node (lf 417827) (lf 6376005711) (lf 1085497268139327664) (lf 16107462768)) (node (lf 11745419407) (lf 122060220711062) (lf 3490073) (lf 139650862661696))) (node (node (lf 1140924423) (lf 139101174472891) (lf 123709958062288) (lf 3424599)) (node (lf 12282159239) (lf 6912860231) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 1876149) (lf 15436415078)) (node (lf 106114751766697) (lf 14967087323) (lf 3309863) (lf 2031683))) (node (node (lf 11745239183) (lf 69823350956087) (lf 57731273482279) (lf 3309923)) (node (lf 14698111123) (lf 1477237857080344584) (lf 69826572574799) (lf 10469531676)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 14020088513050138345532) (lf 12080472116)) (node (lf 29140480991253) (lf 68725718491165) (lf 3424565) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 16644866148) (lf 1335431) (lf 1335431)) (lf 16711688375) (lf 69825364451415) (lf 3522881)) (node (lf 84672462880915) (lf 4362592305) (lf 62129454243941) (lf 3375473)) (node (lf 122058542629014) (lf 100344827939109294114897932) (lf 62129856946225) (lf 1335363)) (node (lf 3288719399) (lf 1761367) (lf 3350935) (lf 12885450816))) (node (node (node (lf 1543626759) (lf 16644964464) (lf 1543626759) (lf 1543626759)) (lf 35738222026805) (lf 140202699579599) (lf 3490125)) (node (lf 117110136348821) (lf 6778691653) (lf 909419) (lf 3391869)) (node (lf 29140078338053) (lf 5302181903) (lf 811091) (lf 16912769148)) (node (lf 16040452239) (lf 136904298930389) (lf 3277083) (lf 14362894422))) (node (node (lf 92918464454791) (lf 106115557073053) (lf 1876069) (lf 3359067)) (node (lf 188437) (lf 56630687948871) (lf 132507057823917) (lf 105562780467216)) (node (lf 127004935774343) (lf 62128917192783) (lf 8523849851) (lf 2031784)) (node (lf 132504104607917) (lf 1810525) (lf 3244331) (lf 17046683715))) (node (node (lf 13892968591) (lf 11732417495893935570990) (lf 61029808365607) (lf 3424613)) (node (lf 6241361947) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 125354795368476)) (node (lf 1532079) (lf 1080978823360118928) (lf 1720444884832075870) (lf 138550545711156)) (node (lf 1387137825643986964) (lf 123709890977949) (lf 3359031) (lf 131955757547606)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 16711590057) (lf 123710025195735) (lf 3375433)) (node (lf 46732801122323) (lf 12953559217) (lf 132506789404901) (lf 3482023)) (node (lf 532509) (lf 14027432077) (lf 13577312605488510795824) (lf 14362001443)) (node (lf 3154436111) (lf 1540282755446358038) (lf 3514795) (lf 123158187999296))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 35738221977629) (lf 1843297) (lf 3375445)) (node (lf 5838659603) (lf 55531042021381) (lf 1958123) (lf 3506557)) (node (lf 10773348923200854310916) (lf 14027448519) (lf 2072825) (lf 12215189558)) (node (lf 62126769446957) (lf 1794139) (lf 3277089) (lf 15302418532))) (node (node (lf 95117487743109) (lf 139100905971869) (lf 59930162274341) (lf 3211615)) (node (lf 1270046982634954770) (lf 127007486173319) (lf 9298240007368016167116) (lf 16644177936)) (node (lf 11879653543) (lf 7584096337) (lf 8523833403) (lf 105565196386356)) (node (lf 132504104607889) (lf 68725718605853) (lf 3457327) (lf 125358553464916))) (node (node (lf 114908697059469) (lf 12953575599) (lf 13208337187768711561254) (lf 3359079)) (node (lf 846763051944411276) (lf 1695939) (lf 132507192058031) (lf 16644276252)) (node (lf 3288702989) (lf 6107619411) (lf 17114710238) (lf 13087719478)) (node (lf 34638307680295) (lf 123709890928797) (lf 3506487) (lf 125359358771296)))) (node (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 1531963) (lf 140202833862871) (lf 3490121)) (node (lf 5704425477) (lf 581699) (lf 132506789404841) (lf 3391859)) (node (lf 794689) (lf 15906480269) (lf 1085498367919587504) (lf 15302156388)) (node (lf 91277957943850287122137102) (lf 122060287959238) (lf 3391763) (lf 15772155968))) (node (node (lf 13355901063) (lf 68723570810925) (lf 1013431976714764496) (lf 3490133)) (node (lf 47832446984211) (lf 954875284410613892) (lf 68727060930637) (lf 3408255)) (node (lf 1368103) (lf 14966972615) (lf 2072805) (lf 14228455508)) (node (lf 106114751783081) (lf 6241869851) (lf 3227941) (lf 1925187))) (node (node (lf 112710479093893) (lf 1564735) (lf 13134568224772871192612) (lf 3490145)) (node (lf 10537361555) (lf 5436399685) (lf 1957999) (lf 11275567132)) (node (lf 15637749897) (lf 132506252353743) (lf 68726792364093) (lf 117659824472116)) (node (lf 3959873587) (lf 68725987057741) (lf 3309873) (lf 131955623329876))) (node (node (lf 7674638247921714299016) (lf 17114325179) (lf 131407143297191) (lf 3506535)) (node (lf 990895282651824268) (lf 1679437) (lf 140203773452463) (lf 1376419)) (node (lf 7315365933) (lf 51132995510293) (lf 140203706269886) (lf 125356540198966)) (node (lf 1396149973036613654) (lf 121510330736797) (lf 3277117) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca41cc2c90729 0xdc41cb483b8a9e 0x15842958380907b 0x1654359863d107f) (w 0x118433786710b26 0x165625d82af092a 0x9d613a827902e1 0x19b213cc52b0ae5)) (q (w 0x210e34888418d62 0x764422c0a103d9 0x10be217839e908f 0x185c424c6bd0c85) (w 0x17ba426c39b1097 0x1ac4357484f8d7a 0x214e2b0865d10a3 0x16042c185bd026d))) (q (q (w 0x13842b848558006 0x15cc29681fa90af 0x164c2cb86c10bee 0xe5a42cc6470c96) (w 0x7640fd485b8a66 0x217e1b8838290bb 0x1ab4430c6bd0d75 0x2196428869090c7)) (q (w 0x7b2433c5110ac2 0x150c41948698132 0x5c2436c53d10d7 0x11ca139c27304ee) (w 0x1af431b486f8896 0x14d2439c64310e3 0x182243ac59b0d3a 0x1aac31248778d62)))) (q (q (q (w 0x1aec35e865a90f3 0x21f6439838490f7 0x5c243fc4270885 0x1a9c2f34881850a) (w 0x221613d857a9107 0x221e33e86970c91 0x18e2444c84f0bc5 0x223632e888b8d62)) (q (w 0x179232fc6610cbd 0x153c2b7487790ee 0x2246353863a911f 0x18fc2cb85eb03dd) (w 0x225621083a29127 0xe5444bc52b0add 0x226e2a785709133 0x153c44ec2670ae5))) (q (q (w 0x16ae35585aa913f 0x7e20e3c1c702e1 0x7ba0cbc19b032e 0x1af4347419b83b2) (w 0x14f429b876e9143 0x16ce2cb85b29147 0x229629b85410fc1 0x1a42453c1d30a3d)) (q (w 0x196431548a98d62 0x22ae0b382ef0ba6 0xcbe19783331131 0xcce0b3858f0ba9) (w 0x17922eac27b0225 0x1f2400b48998d62 0x19842f547c98e56 0x224c1c248ad8c7e))))) (q (q (q (q (w 0x19c434b863c9127 0x22c622e8385115f 0x18fa459c0df011d 0x1af433b48b58cc2) (w 0x22de29983848cef 0x1aea2e9c5d302cd 0xf2422148a19142 0x22ee45085709173)) (q (w 0xe5a2eac4270ba9 0x220c35948bd84f2 0x22fe35386b29107 0x1ab2460c8830ac9) (w 0x15940fc88c3909e 0x1ae2462c54f04ce 0x21e434348c78b32 0x191a343c4ef05de))) (q (q (w 0x232e36088c98d4e 0x1a9c30d48cd872a 0x17e44638562919f 0x1b0435385f2918f) (w 0x234635285868be7 0x189a469c0030b9e 0x2346177800311a2 0x7aa429c8530875)) (q (w 0x14a422d48d583b2 0x2366205839491af 0x236e31c86b10c31 0x237607183f30799) (w 0x7e246fc53103f1 0x9640b848e183b2 0x8a4143424b8496 0x1632143c113021a)))) (q (q (q (w 0x14bc22c458d8b1e 0x18e433683810b1f 0x197c21d466d8b22 0x212435648e38d8a) (w 0x239e330864a91cb 0x99c47048e98bee 0x23b62a7856491d7 0x1592477c4330aed)) (q (w 0xabc3cc48f18d5a 0xb6e15382da91e7 0xcfe0208433067e 0x1dcc47ac2190e6d) (w 0x23e610c874091ef 0x1e1a47dc22d0531 0xe5247ec77f0976 0x47c3d048ff86e2))) (q (q (w 0x240e08f87569203 0x15da482c11f0ee5 0x217a19fc47f067e 0x8042bc49078142) (w 0x242608f87928403 0x55e0d0815702a1 0xe6c0d0c8e903f9 0x158a485c0bd03b2)) (q (w 0x47c39c490d8982 0x2446330861e921f 0x1e9a489c50f0ac5 0x8644844915823e) (w 0x16a62cc85a89213 0x242629d89090e7d 0x23f248bc2af0711 0xabc1c048a7914e)))))) (q (q (q (q (q (w 0x246604d86e091fb 0x1aca48dc2191205 0x14ac1c1491d9122 0x1acc31f891f8aca) (w 0x179c2f585930b2e 0x1e9c11c88471243 0x249648b877e9247 0x160c2de82af026d)) (q (w 0x7f405c80030b02 0x8fc0918021124a 0x14cc1ba81ed03de 0x18ec1c48383053a) (w 0x166c2c985ef0bce 0x160605086ad0d66 0x160e1ed80a1122d 0xa2f3c2190f31))) (q (q (w 0xa842c3c5890b0e 0x4cc0b385350b9e 0x2d405c812308a2 0x7e40fe81ef04da) (w 0x165c2f7869d0bd6 0x160c31b863f0b36 0x47c05081d90bce 0x12b42b28233047e)) (q (w 0x4fc0a685810ac2 0x1dca2c1c54f07b6 0x158425c8583114e 0x4fc2a7811f0b02) (w 0x5341ed847f08fa 0x160e11688468b03 0x16043c682191245 0x85c48d80a10a72)))) (q (q (q (w 0xe0a2c0c3db029a 0x1acc29985930c76 0x1626490856503da 0x17be1c488db05c9) (w 0x242419f85810ea5 0xe0c43988d88d3b 0xd2428e48a786e2 0x114c3a682e30a3b)) (q (w 0x1acc2b084b90976 0x18ec2c885930c32 0x1d1415783890c72 0x474364491b8a72) (w 0x1ce428f81d71247 0x15942b082390972 0x1d3431d85930d66 0xf6c15785950712))) (q (q (w 0x14e43a245938142 0x153c48d85930b2b 0x11f416180a10d3a 0x24242c083db08fe) (w 0xc5426e447d867e 0x243a2c9c51f0a4a 0x43a31dc735042a 0x11f431d469d81c2)) (q (w 0xcfe19f89090b02 0x162223ec2af0ec5 0x1a322c0c0a10472 0xabc3bf463b8666) (w 0xc2618485609213 0x5c22fcc5990bf1 0x38407e491b8296 0x66e050819a924b))))) (q (q (q (q (w 0x59a2ccc5990bd9 0x83c39c45ed91a6 0x249e10c874491a7 0x86439a49298f32) (w 0x24b649081ec9257 0x8e4050892f8a5a 0xd5c17145818b02 0x173e2e781669263)) (q (w 0x1584499c91d0705 0x24de2948458926b 0x5c2313c62705dd 0x1a52124c2550492) (w 0x125417142558d2e 0x47c3d24695855e 0x1dc410b87529273 0x24f607183cc9277))) (q (q (w 0x85c3a8442d885a 0x1ac42d1493f8ede 0x210430c49418bca 0x187634b861c9287) (w 0x28448c49458b4a 0x251e02c818a9233 0x1b22115c0e10455 0x4643724949809a)) (q (w 0x222c2d1494b823e 0x1e9410c8750929b 0x43a4a8c11f129f 0x14dc4a8495381be) (w 0xe0a19fc33f12ab 0x178a31cc5910c72 0x6841cc49579092 0x256e05e81d912b3)))) (q (q (q (w 0xe624aec8f90f29 0xe0c31b859b0c86 0x257e0a687528b37 0x23620abc12b02ad) (w 0x165c35b496186e2 0x258e06f80fa8b2f 0x2024b2c11f12b9 0x14b42b2496780b2)) (q (w 0x1794357896983da 0x17407f45918b22 0x1d04205875280bb 0x22ce05488b292d7) (w 0x25a24b6c27f0afd 0xdb24b4c6b70bd6 0x25be041807b062e 0x24b24b8c0e301f5))) (q (q (w 0x1582496c2410146 0x4a431d49738976 0xca40ce853509de 0x5fc286823303ca) (w 0x10ec2b7883b095a 0x1b0435085610aca 0x1a9c33086ad0cb6 0x190c323864b0d7a)) (q (w 0x153c1b88961114e 0x158a0bfc40b07b6 0x195a0f2c4c1047e 0x96a31dc2ef10f2) (w 0x23a41cc4227844e 0x15bc45085128c8f 0x5440d285788c97 0x256a0d2c0410256))))))) (q (q (q (q (q (q (w 0x22240f6487986e2 0x256e2138576914f 0x242c3b0496188fe 0x100c4b0877d0fce) (w 0x85c161813f0aee 0x23bc23f833f034a 0x69623f820108fe 0x7f43fa80b31129)) (q (w 0x17c431f838506e2 0x17942f586b10cc2 0x8643d38239108e 0x1f9415780a10ea6) (w 0x14e429d88371026 0x1f92100c1d90a6e 0xeb41d787f510f2 0x1e3449d82c30402))) (q (q (w 0xcfc0d2813f100a 0x11020d2c1a512be 0x24741c04201866e 0x1796157856908ff) (w 0x1bb243cc3e51259 0x1af433548ef822e 0x257e298845a925b 0x258642f891d0ac9)) (q (w 0x25d612080a307ca 0x25de29283150a3d 0x11ca45dc8bb0a25 0xba24bcc3990a5e) (w 0x19c041497b86b6 0x25fe270856e92fb 0x14624c0c3e50705 0x26162b789839142)))) (q (q (q (w 0x121a4c3c6a70d81 0x16407f49898932 0x158c45f866e9317 0xe7a4c6c461117f) (w 0x105c1cf498f883a 0x20f443983829323 0x2656330867e9327 0x916122824f02e1)) (q (w 0xe124cbc4270af5 0x24cc2b2499991e6 0x266e2a783e51267 0x266a4cac9950c3d) (w 0xd04283499b8136 0x267e2978476933b 0x1a4a4d0c84b05cd 0xb242cd49a38d4e))) (q (q (w 0x14a4239459b86e2 0xe1c48e8566934b 0x19be353866e934f 0x19ea4d4c8af08b1) (w 0x21c435d4987930e 0x21c62a789848d77 0xe1233ec6970cf9 0x111a4c2c37108fa)) (q (w 0x107422349ab8842 0xfec22449ad86be 0x105c1f78442935f 0x26ce25d85629363) (w 0x263615784bb1319 0x19c24dac8ad070d 0x268c30d46718d2e 0x4fc16184868c37))))) (q (q (q (q (w 0x267e4cf83989347 0x1faa4dbc3a90745 0x1fba4dcc7d906e2 0x24b432149bb8592) (w 0xb24157839908ba 0x187c17446438896 0x219428d461f8cc2 0xd6c17548658ac2)) (q (w 0x16362c68002925b 0x11e24dec54f10c9 0x19c08944798592 0x27061f28564937f) (w 0xe8a4e1c44b08e9 0x22a428949c5883e 0x184430746af8d5e 0x18461ad851a8c1f))) (q (q (w 0x19ea454c36b0109 0x100c221467b8d4e 0x94412381708d4f 0x27260518980938f) (w 0x5be0b4816f04b9 0xba212ec3711325 0x165c2b449939096 0x22042bd45978c7e)) (q (w 0x15ea31fc4f312da 0x2042440c17104fe 0x12dc28449cb855e 0x141625b85048a13) (w 0xb72281c4b70a05 0xa9415f42dd854e 0xa9615282c0857f 0x5520a8c12b02a1)))) (q (q (q (w 0x4ac0a941558256 0xb0625b850682a7 0x136a26bc4b509ad 0x12d426c44db896a) (w 0x137625a84dc89b3 0x132a283c4b71339 0x12b426444cb895a 0x131e25684c68993)) (q (w 0x5220a3c125028d 0xa7415c4149824a 0x4d609181348573 0x13ba278c4af09e1) (w 0x12c422644ef895e 0x4de0918136889b 0x2632197c411065d 0x48c42a498d892a))) (q (q (w 0x162e2c5800290ab 0x22a001c5850005 0x172c0b3408b8b3e 0x167e2e681668b0b) (w 0x67a0b3c5d102cd 0x17ec112419f8bae 0x8962fe82248b97 0xbba2e6c62305dd)) (q (w 0x18a417745d18c4a 0x17ee31582ee8baf 0xc3a177c62d05dd 0x18c419a430f8c5e) (w 0xcd631983348bfb 0x11321e2c64f0789 0x19a422646238cca 0x1136333844c8c4b)))))) (q (q (q (q (q (w 0x14d2314c69f0a69 0x1a8429a462b8d46 0x172e35e85ca8a6b 0xf122fec6bd0bf9) (w 0x1ac404543c58d7a 0x89635882248117 0x67a314c6b10c51 0x1a5c19a419f8d2e)) (q (w 0x169e33085a6866b 0x1612187c661061d 0x1aa42e645858d52 0xe35580028b9b) (w 0x17422cfc6ab0b3d 0x1a942df45d18d56 0x171635285c48b7f 0x188a309c6a50c25))) (q (q (w 0x1a2c0b346238d4a 0x175e34585d682cf 0x162a2dcc6590b71 0x19642fd458b8cb2) (w 0x16c630285b08bf7 0x16ea2e4c6050b91 0x18142f045bb8c0a 0xbde17b80168bc3)) (q (w 0x5a302c7c1002d 0xa9c00b429b8536 0xbce1798016854f 0x5a17dc2fb002d) (w 0x1edc00b462d8e7a 0x18c63d580168c5f 0x5a319c791002d 0x1f4400b464f8f9a)))) (q (q (q (w 0x19863e280168cb3 0x5a332c7af002d 0x1eec00b46678eee 0x1a2e3d980168cd3) (w 0x5a34bc75b002d 0x5417e40178dd2 0x1a7e38882fc802b 0xbf2005c00b05f9)) (q (w 0x1c9434f40118022 0x1816391860485fb 0x189214dc70f0535 0x4a422646258252) (w 0x4a60948622889b 0x18ba311c6ff0c59 0x1c54318462d8e3e 0x18c638586328c5f))) (q (q (w 0x1962319c72f0c9d 0x1c9c330464f8e66 0x198638c86648cb3 0x19a2332c7070ccd) (w 0x1c7434546678e42 0x1a2e38186968cd3 0x190a00bc6dd002d 0x8e437c46438922)) (q (w 0x76c2f64237846e 0x543e445ed83ba 0x1a5e413800b0022 0x7ea34fc14d090d) (w 0x1a8e36386a18bf2 0x18460dc84bb0c21 0x161a352c2c90ec9 0xe5c1cd83790596))))) (q (q (q (q (w 0x1aae15788128d53 0x8f611c823d0dc1 0x108c358c35f087d 0x1b7642c883c8d7b) (w 0x1ba6279814d0905 0x214422d85290ac1 0xdcc46846f99082 0x26c1c4470386ea)) (q (w 0x1c661ab82ea8e23 0x226444588b703d9 0x162649785888e43 0x7360e681c302e1) (w 0xbba391c0b50b0d 0x3621a7c34f06aa 0x10ac46e40898112 0x37c062808e86ab))) (q (q (w 0x73436b408f814e 0x7ea392c72b104e 0x1d6e05a873d83c2 0x22123bbc53303f5) (w 0x186c17547918866 0x10c421586968f57 0x112c27084728857 0x4400a86308f5f)) (q (w 0x14b40fc47b38016 0x2c008864e8f6f 0x9ec14c464f905a 0x1f0602c807a8f77) (w 0x2e439147c580c6 0x1f2c25d84588e47 0x1f3614e82a30f6a 0x1f5c3e8c54f1365)))) (q (q (q (w 0x59c30148d18fc6 0xa92138c22104e2 0x159246ec31b004a 0x3243e4492f8aa6) (w 0x64c2b8499d818a 0xa741c049cd8322 0x1edc4e649cf8542 0x17623dbc191031e)) (q (w 0x173431a49d18b0a 0x6440c781fe8c6b 0x2756118892e93a7 0x11da4ebc4330f4d) (w 0x63c4e140338066 0xc401949d98326 0xce2c385dc8063 0x14922eec433106d))) (q (q (w 0x112c22c49db89e6 0x277e185845893bb 0x278626281750ac5 0xba24f1c9370ac5) (w 0xd6417549e58696 0x131446b89e086b3 0x1ece3cf87b293c3 0xc0618083050cd9)) (q (w 0x177641b85dd1109 0x1162344c68909dd 0x15c24f3c4ad0962 0xd8c04049e98aae) (w 0xb4c1a349eb80d2 0x10c4034836309ea 0x27b634684ee8863 0x27be02c84d30315)))))))) (q (q (q (q (q (q (q (w 0x5400580110cc1 0xdcc1c049f18fda 0x10041f9869693e7 0x267421583a087e7) (w 0x73c13a857893eb 0x15e615982e684eb 0x15da4fbc1d70531 0x17e434049f989e6)) (q (w 0x27f6142857a93f7 0x27fe20684070bf5 0x193e41680150c9d 0xe9a500c4330f9d) (w 0x12ec3364a038586 0x213c0fd466d87b6 0x15442b04a058c0e 0x28264468388940f))) (q (q (w 0x15ec2bb81ad0a09 0x283603380809417 0xd62507c06300f5 0x130c22c4359809a) (w 0x273c3d44a11855a 0xa7c14e82e29427 0x27464e881bc942b 0x285e132814303f1)) (q (w 0x162c391814503f9 0x11ca50cc5d30b9e 0xe7a194c329064a 0x127c3744a1b8852) (w 0x12040d284828dd3 0x8e42b141a58ada 0x287e1ab843a943b 0x219e270854f10cd)))) (q (q (q (w 0x43c08681ab00e1 0x6ae31486be80e3 0x192e270854f0c95 0x22ee25d854f1175) (w 0x1442510c4030729 0x1842511c64904aa 0x110a308c35b0f56 0x14bc4d347ab879e)) (q (w 0x14ac2b349a78a52 0x19cc45a8386944b 0x269c2b384590a56 0x239c3628570870f) (w 0x9d62798274934f 0x10ec32d8849072d 0x28a62958396944f 0x11ca085c0670215))) (q (q (w 0x120a515c4e3058e 0x148a19fc481067e 0x1c42516c4b90692 0xb241cd4711855e) (w 0x2dc05d858c945f 0x28c631382ef0d52 0x139c162832f0bf9 0x11ca197c8611092)) (q (w 0x28ce1cd85fd910e 0x1442443c88708ed 0x13844bf88a19142 0x28de026892c946b) (w 0x25e6424867712f1 0x15c251cc61705d1 0x26a41c24987930e 0x163e2c783849477))))) (q (q (q (q (w 0x28f6225848f08b5 0x7b251fc0bd0731 0x45c3734a4183b2 0x86439d4a4381c6) (w 0x290c523c78f148b 0x292610b873a9487 0xf6c4e74a4b8eb2 0x293608f878e939f)) (q (w 0x15c2527c2170eb1 0x1afc35682911226 0x8e431488750c12 0x153c15182a103b2) (w 0xa7c51f491384ce 0x7645254a518542 0x295645681ec94a7 0x111252bc4fb0af9))) (q (q (w 0x290c3e34a5986d6 0x296e03781129487 0x76411c887511e1 0x802478c2a30542) (w 0x108c2be4201883a 0x54005829a94bb 0x7b252fc35f0537 0x94c2b549b5936a)) (q (w 0x297e1b28a5e94c3 0x15f252dc42514b5 0x10d42be4a63884e 0x1a843264a6589f2) (w 0x29a608f87b094cf 0x111a535c5370f8d 0x166433a4a6d86c2 0x22561d6889494df)))) (q (q (q (w 0xa7415080a31369 0x29a65348a46936b 0x29145264a718f8e 0x18dc4248a5094e7) (w 0x297e3df8a5e94eb 0x1102114c2290af5 0x23c43e183cf14be 0x2852478c54f1226)) (q (w 0x2856239867f1222 0x29de2a781ab113d 0xa8420184270f9e 0x1e3c53cc1d90546) (w 0x1cec10b82190eb2 0x1914529862894f7 0xa7c1d687ad147e 0x1f2c2a782a30542))) (q (q (w 0xd241e7844094a7 0x1e3c4788a4a94fb 0x290c5388a53148a 0x1dd43e38a6b0f96) (w 0xe7605e839c91e3 0x1f1c4788a7b0f95 0x23c6535877514e2 0xe76150829f0739)) (q (w 0x239c1ce84210f59 0xa8c15081d90a6a 0x14d2521c4030a9e 0x153c15182a103b2) (w 0x107c081857a948b 0x21f45284a53938a 0x1ea40508a530f5a 0x1dd414e82a10a76)))))) (q (q (q (q (q (w 0x1f1c53888f10f9e 0x2944050887c91e3 0xeb41d787ad0f52 0x23c4529c29d0542) (w 0x1f1c53887750eb2 0xe8a478c7c71492 0xe12535c39f007e 0x29343d84a718142)) (q (w 0x124c3e14a4d8432 0x29fe1d58a6a94f7 0x1e3c540c239108d 0x166410b82190eb2) (w 0x1ec44e7873b0c82 0x14dc3e58a6b075a 0x280253fca7f0f52 0xa8c15081d914ee))) (q (q (w 0x29fc39d8a4f0806 0x14dc3e54a01948e 0x280647887751402 0x121c01e83ad0749) (w 0x13f42bb403d85b2 0x110c1fd8011074b 0x8a400687bf01d6 0x3621388f11172)) (q (w 0x8a622c88430a21 0x8e44e783db0b2d 0x14f429d87590f52 0x14e43da45978976) (w 0x1e3c29b87cb0b2e 0x27e43e1857b04f6 0x273a2cbc00d0f62 0x1ea43e588ff10e6)))) (q (q (q (w 0x100c14f853b0a6e 0x1eb400687b10b2e 0xf3c353400d9402 0x22d4473838111fe) (w 0x1f2c0bf8a450f62 0x14ec29b87590f52 0xa7c00687cf0a7a 0x1eb43ba829d0542)) (q (w 0x292a006c4651402 0x29c20bfc7b114a6 0x29a22cbc29d0542 0x222c2cb87a9075e) (w 0x29243ac8a3f0c8a 0x1a9e3d682a1053e 0x125417189430f99 0x1ed614e829f0f6a))) (q (q (w 0x1dd450086a70019 0x222c2cb8a4a801b 0x42353ca510c8a 0x11241e5833906ca) (w 0x29d450943cb8886 0x29ec17147cd86f6 0x111c1a4835f1087 0xa7c51f86490c3a)) (q (w 0x44212829d0542 0xf243e687a907ea 0x1ec40bf87bf079e 0xf2c1a488428793) (w 0x28fc324861d0892 0xa7415087bf053e 0x1ee40bf87b10792 0x1dd450088f10f5a))))) (q (q (q (q (w 0x7b2006ca73001a 0x343e3417f8482 0xf260ec8628801b 0x3ea0bfc1d902fd) (w 0x109c222424d849a 0x1d6412686e68797 0x165c1e780910136 0xa741508a13070a)) (q (w 0x4452f409b8f52 0x165e20f843e849b 0x93214dc0110535 0xa6a126c35f0f7e) (w 0x105c1e6429b8f7e 0x210e52a83848f9b 0x22e619c833b0af9 0xa6e212841b0535))) (q (q (w 0x1b9e37382411369 0xf3c1fc83fb0f96 0x26d61fc844891e3 0x1914445853b0135) (w 0x1f3c20f87ad073a 0x1f1c00684031486 0x1ea204dc7cb0eea 0x1e3a1cec3f511e2)) (q (w 0xe7421f8a790136 0x1dd40ec89b50f96 0xe7611d890c8137 0x292a3e7c3fb0881) (w 0x7ea04dc7c70136 0x24360ec88f184ce 0xfbc37349b5817a 0x109c22346e7879e)))) (q (q (q (w 0x26c14d8446939f 0x1f2c0ec86e68137 0x14dc3ac83cd0f52 0x106c00682170a76) (w 0x3639d87750f8e 0x1f0c29b85390f69 0x1f1c006824d0537 0x2852006c09b0692)) (q (w 0x1384151829f0926 0xd2414d87c6849b 0x3604d800d06ca 0x1dd41d686a70f59) (w 0x1f1c00683af0f52 0x145a006c73b149a 0x8e40f5409b84aa 0x145e4ca84728537))) (q (q (w 0xda4353c05b0109 0x1dd64a680d48dcf 0x1c363de870d13a1 0x1f1a3d6c2dd073d) (w 0x79c314400d801a 0x81e141820683cf 0x7f23dac0bd0ee5 0x5431747bd90b6)) (q (w 0x1f0e3ee80110016 0x3e23e5c27f0455 0x71a4a6c3fb00b6 0xee417741c7837e) (w 0x13cc24449958616 0x9ac13688aa8913 0x11dc0cc814693a3 0x124c5154a0188e6))))))) (q (q (q (q (q (q (w 0x25c052858c9427 0x1f361f687cc942b 0x213c05e885b03f5 0x17b40f64a2b9092) (w 0x290e0be85688bdb 0x6be0d783450a09 0x226411f8a4303d5 0x102c45e434590a2)) (q (w 0x85c37e48bd84ce 0x48c093829a9487 0x190e1b886428537 0xe5a522c2af08b9) (w 0x225c1cb4a478806 0x292605e81fc912f 0x15c20d0c1a1072d 0x29361338a4b8be6))) (q (q (w 0x2922527c40312fd 0x15ba528c127024a 0x217a529c54f0816 0x290c3944a5f87b6) (w 0x120c1a082da9487 0x290c14d870094d3 0x1bf410c872894e3 0x29c644c8a710e12)) (q (w 0x1ca4539c2110df9 0x29d4524870494eb 0x29c42f88127024a 0x292627981a4824f) (w 0x48c0cd888914a1 0x136a091ca430e02 0x1c12528c31f0312 0x1ca40918a7194e6)))) (q (q (q (w 0x48c2a087128247 0x2362091c1270e5a 0xce422441278586 0x236624e8a488e27) (w 0x80c12f81ff0e09 0x107c4e2857b0166 0x48c38b8125075a 0x48c08f871a8247)) (q (w 0x1c0414d85e3109e 0x48e29b872d1486 0x178c42788eb14e1 0x290c38081250536) (w 0x14dc39681230e62 0x48c10c87088247 0xf6c2c441238dfa 0x48e0918728824b))) (q (q (w 0x147c293833b0a11 0x13441b285268537 0xe342a288dc89a3 0xa8c22646fd81fe) (w 0x4a61518128889b 0x2652151c2a30c49 0x123c3d74625895a 0x1c160b989e08e03)) (q (w 0xcba308c4950c21 0xc0c180432f8822 0xcbe1a6832e8603 0xc6618c831b01f9) (w 0x1c261e883d905dd 0x7ba38bc1e70709 0x22b40f9471b8266 0x213c42487bc8e53))))) (q (q (q (q (w 0xde405b83988e5b 0x7bc537845c8e63 0x1ef61d884428f5f 0x260246ec0bd0b35) (w 0x14b42998565123a 0x6f438680329303 0x237c23a40338246 0x6460c981910e1b)) (q (w 0x112c46fc2c908e5 0x278605b8396932b 0x290e2e886570829 0x28fa524c2c90731) (w 0x12f422c4a719096 0x7f2539c52f055a 0xe0253ac0bf03c2 0x214444583e30612))) (q (q (w 0x29de46b89b28613 0x1112389c7130885 0x146253cc36507f6 0x265a0c7c18f0332) (w 0x8ec2b24a7b84f6 0x764502829094ff 0x260c2ba4a0584ce 0x1554207856e9307)) (q (w 0x103c20888aa9507 0x183c1484a858246 0x2112544c6b9150f 0xd84005484583b6) (w 0x48c0014a8b86ce 0x1c0e09187028007 0x161a2c6c1230b19 0x48c2c545878246)))) (q (q (q (w 0x174e09185d28b17 0x173a199c1230665 0x48c2c245cf8246 0x167e091859e8b0b) (w 0x1aa20b3c12302cd 0x48c45546a98246 0x9c609182709157 0x2862391c1230e45)) (q (w 0x48c5184a198246 0x274609189d09463 0x28522f6c1230bd9 0x171c0a441238246) (w 0x16f409b4a158b16 0x2a3e1ab882e951b 0x51a548c2110f15 0x260a0a3c5cf0b8a))) (q (q (w 0x44334498386ae 0x2a4e3fe80150016 0x238254ac58d05dd 0x50c276826d1496) (w 0x2a5e26188aa9497 0x28454cc0990dd5 0x246e095891a9537 0x17362e6865107d1)) (q (w 0x7ac0f6801f10a9 0x61c0c282988ca3 0x10242028626830b 0x21560c984ee830f) (w 0x7ea54ac2ab1529 0x120a54ec1d9017a 0x153c42b4a9f892e 0x2a8e2d480d49543)))))) (q (q (q (q (q (w 0x237a552c4c11155 0x8644134aa78a62 0x2f43964aa98e96 0x2ab605e839a9557) (w 0x18a2557c5411051 0x4a43144ab186f2 0xfc01d82869567 0x2ade1fb8444956b)) (q (w 0x2aba3bbc777147d 0x47c3fe4aaf8472 0x2aee08f879e9573 0x256c3fe4abd9552) (w 0x256a55ec4b7157a 0x8c07d495b896e 0x21dc148402381fa 0x1da411c884710ef))) (q (q (w 0x6cc29b853d1052 0x2ae255fcaa90f3e 0x2cc05e87ed112a 0x6cc3b48aaf140a) (w 0x85c554879f0f0a 0x1e141338abf0fba 0x2af4416879f0422 0x16023f6caa9104e)) (q (w 0x29ac3d64aa987b6 0xb44060899e8f5b 0x1fb63f6874a933f 0x1a32557c283132d) (w 0x13944554ab98666 0x2afe108874a89cb 0x20a2560c2190e95 0x2b0455d4ac38a6e)))) (q (q (q (w 0x1ae42a785629577 0x211c4ad8599105a 0x8e425d8abb0ffa 0x14ec3b4880b0fba) (w 0x2b043cf853d0a72 0x208c55f87851586 0x12d425b87ed0a3e 0x7ec0438650896b)) (q (w 0x26cc0a281d903da 0x153c11c88eb073a 0x214436385990bf2 0x21e1338aa10d7e) (w 0x12d441184a70e95 0xd5c205843a896f 0x144c14588568fbb 0x214434786c31366))) (q (q (w 0x12ec33c86770cfa 0x1a8a145c54f09c2 0x227c351c85910b6 0x23f23f6c267017a) (w 0x25fa3fec561123a 0x19ec46f480b919a 0x25fc40586c10a5e 0x20b2411c2c909c2)) (q (w 0x2842c4482d957a 0x1e14043876890b3 0x12841088217102e 0x12dc41684b50f7e) (w 0x14dc4148ac10f3e 0x12de54489b2896b 0x1d2a3b4c03b05b9 0xabc1c244b5896a))))) (q (q (q (q (w 0x1e162058aac8e97 0x1e7e20684eb0add 0x1efe05082af0e41 0x205e21083a90881) (w 0x20a615783d513e5 0x22ca1aec63506b9 0x98c4f446358186 0x216e0cc8332905b)) (q (w 0x1632459c3e30ac1 0x158a05bc0b70176 0x25fa466c5530466 0x5e4288495b8a9e) (w 0x167c2e149f38a32 0xc9c19582e29513 0x26de06589b6955b 0x174a544ca890291))) (q (q (w 0x215a55dc26904c6 0xc2255ec4e1134a 0xff4530430986e2 0x2b062948474957f) (w 0x267a561c19d0a31 0x67423a499f828a 0x12d44134ac5832a 0x16341688398896b)) (q (w 0x69c0a940b7816e 0x81c14181130072 0xad44ef83808073 0xe6213803882a7) (w 0x10441ca832d111d 0x81e2138a58834f 0x1d2a413c5e10379 0xa0c2be49df86e2)))) (q (q (q (w 0xbba563c4f3084e 0x158a564c58d1052 0xb2c5644acb898a 0xfbc1fd87b2959b) (w 0x2b461338570959f 0xe141cc82e101a9 0x1632569c37105c3 0x17fa56ac2ef0596)) (q (w 0xbba121c24302ce 0x103c208854f0612 0x8d409881f28bff 0x2b2e11d8aca95af) (w 0x2b6625984b110e9 0xc96192832d0a21 0x15d256dc55505dd 0x2b24151457589d2))) (q (q (w 0x18c0214ac98b1a 0x125c27984808087 0xf8c1ea862695bb 0x2b86129829895bf) (w 0x15da54fc4f3153d 0x2fc39e4ae389fe 0x5c625a81708e7b 0x164a139c4b504e5)) (q (w 0x12d41254593896a 0x92625a82488497 0x18fa122c4b50489 0x12d44e3463f896a) (w 0x220625a8880938f 0x732005c4b50015 0x12d400841cd896a 0x5625a80148023))))))))) (q (q (q (q (q (q (q (q (w 0x71a13ac4b504e9 0x12d454541c7896a 0x12d625a891a9517 0x174a48dc00b0d15) (w 0x27445214ae584ca 0x2c00a866495cf 0x2bae00a863295d3 0x2c00a80110ccd)) (q (w 0x2bbe26f852495db 0x2922244c49f0911 0x4448d4af190e6 0xba2579c0151237) (w 0x543114047808e 0xa1452b4af58016 0x2bde142817094af 0x280257cc0a10ea9))) (q (q (w 0x8e42b440318062 0x2bee29681ea9403 0x2bae005801115d5 0x7ac32881730521) (w 0x2bfe050876095fb 0x2c0606082cb0731 0x1182581c44b08b9 0xf8c5214b058976)) (q (w 0x1ea583c3b907b6 0x3840b84b0980ce 0x92c07f80fb00b2 0xa0413e81709617) (w 0xa061a0857684fb 0x7aa1a0c14911c1 0x147a586c2350262 0x147e24f84f30396)))) (q (q (q (w 0x2ba257ac01115e9 0x6540a44ae98022 0x1cf653a873d161f 0x163254ac2b11529) (w 0x2a52588c095013e 0xc0c171429d853a 0x2c5627485709627 0xa4258bc17d03d5)) (q (w 0x79455d85710a1e 0x2c662a782390ac6 0x5c258dc35f0889 0xa4234ec27d0d3a) (w 0x13a42894b1d939a 0x2c862c38ade963f 0xe141c08097014a 0x2c9615186289647))) (q (q (w 0x2c9e2cf860104dd 0x173a594c17b026d 0x30c3e44b2b84d6 0x29a42434b2d818e) (w 0x141c2414a698942 0xabc0268610965f 0x844104876c8c23 0x2cc602686d68413)) (q (w 0x1a5a599c4f70905 0x29e41af8b3587de 0x1a5a59bc4470886 0x38c59cc36106ce) (w 0x19c1e781110882 0x8b412485e5050a 0x2cdc41784bb0e56 0x1f2c0b84b3b884e))))) (q (q (q (q (w 0xcc45118a3e8f97 0xc9e521832b064e 0x28fa511c1d10dad 0x45c37b4887910e) (w 0x2cfe1b58448967b 0x23f25a0c4250d2d 0x1b5a578c37115e2 0x239c5694b43823a)) (q (w 0x17dc44585a7168b 0x13c3e24b478be2 0xcbc1628a388f8b 0x269627089a49473) (w 0x25ca0d1c1a30225 0x13fc0d24937926e 0x9243e54b498942 0x19c435b89368f97))) (q (q (w 0x23f425d863d116a 0x212405e8a489697 0xdc416482e30c2e 0x7ec12f8996969b) (w 0xb8c26f851c969f 0x2c7a28ec2c9132a 0x14c43504995939a 0x13a450a46a18c82)) (q (w 0x35458085710096 0x18dc2d4884910c2 0x7fc29680bd0c82 0x2f4133875b03f6) (w 0x3524e6c6410bf2 0x6ac4f44b1f808a 0x1f120d5c55703be 0x12fc55247c58392)))) (q (q (q (w 0xfbc1fd8014954b 0x26a64d4838096a3 0xabc5788a7d1699 0x2f41c7837b0762) (w 0xe1400d877494fb 0x2d360cc85708eeb 0xec408b8b370ded 0x1b74201838f06f6)) (q (w 0x2a125a9c0bd04ce 0x275453f81990986 0x1adc0ff85710ac2 0x18dc45a85f910c2) (w 0x27562a782670c82 0x1e241098b530f45 0x1ef253fc2170412 0x2d561c78b5386f6))) (q (q (w 0x27361b889cd0709 0x1b7420183cf16a9 0x84c40087a304ce 0x85c1048789017a) (w 0xdc44ea88fc96af 0x275605e82670dba 0x7fc580818f1429 0x27c2fc884904aa)) (q (w 0x18dc31e8349012a 0x23f422089cd0c82 0xdec1d88a7d055e 0x2f436e8403071e) (w 0x20cc1fe826706e2 0x20bc5ab8b3d13aa 0x84c3d1800d14fe 0x200440782090f12)))))) (q (q (q (q (q (w 0x109c59b49cd842e 0x20041c7837b0762 0x84c3d18b3d106a 0x38c34b49d5842e) (w 0x3ec07f831706c2 0xc5e2138b3b0882 0xc5c41e809110f9 0xabc30886d7064e)) (q (w 0xdc41c7837b0762 0x2cf441a8801017a 0xf541f183cf0976 0xdc41578b4a862f) (w 0x8243c4800d062e 0x21ac10b82130f46 0x203c4e689d5105e 0x21cc5804317842e))) (q (q (w 0x1172193c37111fa 0xc5a22ec3810d42 0x85c10987a3023e 0xb145388aac862f) (w 0x21ae08d86d68d43 0x21ce06a801d0709 0x268218bc547062d 0x28fa4e6cb010596)) (q (w 0x2c4417782c51342 0xf8c0698371139a 0x28521bfc37f07aa 0x341bf402d805a) (w 0xdfe18b82090eaa 0x2c04350804b1641 0x2124515875b01aa 0x190431b85f90b52)))) (q (q (q (w 0x2f41b882af130a 0x1d54006837f0ec6 0x4d21bfc3170412 0x7fc22e814902c6) (w 0x17e433885c10b8e 0xc9c320863d0b16 0xdc41578af111fa 0x3404a809f0293)) (q (w 0xc5c1048755017a 0x3540258148864f 0x19042fc85a90eb6 0xdc41bf83270706) (w 0x8243aa80bd001a 0x1db445183170ec6 0x265c3b84149862e 0x1d540a4825f04ce))) (q (q (w 0x1db410c87570412 0x1b2a0a4c3170ec2 0x1244c943278236 0x11761fe844286ff) (w 0xc5c3b685390291 0x1db410c8757023e 0x27f44404149862e 0x1a861fd8b34862f)) (q (w 0x164a47ec2af1351 0x264e122824f09f6 0x246e1f78b511235 0x12d60b884b51665) (w 0x17e433e8aa703f5 0x265e524864d0c92 0x190c322888b0e2d 0x112c15783711492))))) (q (q (q (q (w 0x239c5808b228c87 0x17c42fb84111116 0x76413381fb0dba 0x227c46588fe8e2f) (w 0x1c5a47fc411058a 0x9a458e471786e2 0x2b5c09985ed04d3 0x1afc320859903e6)) (q (w 0x26863df83850c12 0xc9416580971591 0x9541cc838508b2 0x1ad442488910cde) (w 0x190c09986ad0d66 0xf8c157898d1366 0x26361b884bb0bca 0x1a441cc83251599))) (q (q (w 0x19cc4208849116a 0x116404b80a50cd6 0xf8c4c685291476 0x12ec1b882af0bca) (w 0x179602480d4812f 0x26842d186738176 0x26361b882af0f7e 0x99c42388891539)) (q (w 0x268626f84849113 0x28ca4d4c2c90e01 0x28724e6c411059e 0x2d1c54e49d58a1e) (w 0x28ce13389fd817a 0x239c3138a490251 0xaac208840f0c52 0x1c5c36e85f10bee)))) (q (q (q (w 0x153c0ec837103f6 0x166457e471784ce 0xf5454a4a718c1e 0x190435c8b2311da) (w 0x30405f88ff14e2 0x8e41b882670e2e 0x267c09140bf83b2 0x239c2fd81ed089a)) (q (w 0x17fc31483090cfa 0x17dc208840f1132 0x7ec36e85f10bea 0x8e41b8854f04ce) (w 0x22d4569444d83b2 0x178c2f588490b4e 0x29a236ec8470bff 0x168c06a4717829a))) (q (q (w 0x1b7605e86dc91ff 0x28cc3c5499f8142 0x28ce41b80a10422 0x18a40f584510ac5) (w 0x1a52228c89910a2 0x261c4e146958c32 0x29c61958b06930f 0x7f253ec11f1005)) (q (w 0x27442b84a7f827e 0x1ab418486c503ca 0x19144738411081e 0x292441182c912f2) (w 0x2a562a7837109c2 0x3541998b250b45 0x2a72564c26d047e 0xf542fc832f13a2))))))) (q (q (q (q (q (q (w 0x8fc320863707c6 0xf8c1ea88aa959b 0x24d4566838495a7 0xdc425d82af012e) (w 0x23fa04bc54f0142 0x58415180450c52 0x4fc11f812d0666 0x211c0cd826b04da)) (q (w 0x17fc24d8a9d03fa 0x206c04b880f168e 0x1f1c0508371152a 0x23fe0a481d90a9e) (w 0x16f409b80210ee9 0x8643cb47758b0a 0x9c60ca8270959b 0x1dca57eca9d03fa))) (q (q (w 0x143449a4b078422 0xf6c1b8854f14a6 0x2c862dc85d2963b 0x218432e8b1d0875) (w 0xdc41c186371116 0x14a42fe4b1d87b6 0x17f641182c91072 0x17c258ec40b1639)) (q (w 0xdc422681fb08a2 0x99c0ec854f0472 0x2bc42ad8458889b 0x210422582af0c86) (w 0x11461b88a490c8a 0x106c34b836710d5 0xec422484430e26 0x20042c083cf0c87)))) (q (q (q (w 0x1e8c419838f06f6 0x5243d18aa90292 0x223421d4b239066 0xd94224488d8706) (w 0x109434b86a1164b 0x295259acb370836 0x2cd437b89c90482 0xdc4106878903b2)) (q (w 0xdec1c783b10142 0x10ec26f8a2c966f 0x153c2058a530ac2 0x160e2c18788945b) (w 0x16640e9820d0f76 0x1adc51688350c82 0x2184445865d116a 0xdc405083830c6e))) (q (q (w 0x74c59b880107b6 0x28b659188330292 0x211c0fd804d1591 0x17fc5a3821f0dae) (w 0x25c54a81c703a2 0x1cac3e3837111fe 0x5240ec854f0142 0x20d41068789017a)) (q (w 0x20bc591883314f6 0x160c14c4097945a 0x1b5c13d81d1041a 0x20d43208599023a) (w 0x20041ed8b1d0706 0x284516882f012e 0x20cc0a483711646 0x31e0638716812f))))) (q (q (q (q (w 0x28820e3c211012d 0x29a42438ab50586 0x87e253838f1666 0x2fc2c1c5390efd) (w 0x153c0068239131a 0x2a8a05fc1490142 0x20f4090864d009a 0x9b42cf8a850b6a)) (q (w 0x211c54e8233047e 0xf8c1f285ff168e 0x4fc10f47178142 0x18dc2fc884903fa) (w 0x23741c1879b0c82 0x1dcc3da81d90e2e 0x3421b8371017e 0x71c0a480970142))) (q (q (w 0x87e05e844c817f 0x284226c2390db9 0x71c05f87a70f1a 0x147c31f40bf8292) (w 0x28ec25c851d0f02 0x210c30c86790a62 0xdc43bf89090f7e 0x129c29c87070142)) (q (w 0x25c36e8211084e 0xe0a28ec1490142 0x22d451f883d14e2 0x147e2f185eb1092) (w 0x14760a482390a39 0x267c11f8b4715f9 0x14743b981d9017a 0x25c0a482110142)))) (q (q (q (w 0x25a05fc0bf0ada 0x18e228ec1491466 0x2a7452c85f1079e 0xdc408d828d0db2) (w 0x8443c5899f0142 0x2fc3d2851d084e 0x210a05fc0970292 0x12ec1578a3b0a62)) (q (w 0x14744cf87868a3b 0x52411c80a106e2 0x18e607180f88a3b 0x8e404b899f0b05) (w 0x28fa28ec51d0292 0x160e42481fd1346 0x190431b84a10bf2 0xdc422889990f36))) (q (q (w 0x113c05e81d90142 0x2f41b8851e88a3 0x1dcc22880968a3f 0x5240e380bf0a3a) (w 0x7f40ca877488a3 0x8cc11f819b153a 0x11444cf85ff168e 0x14743b981d9017a)) (q (w 0x28405f8371038e 0xa3454e40bf8292 0x2f4228c99f168e 0x2fc3d282110f16) (w 0x2fe04b81490142 0x1df410f851f108d 0x52411c80a11552 0x87e0e3800d017e)))))) (q (q (q (q (q (w 0x7f428ec23f04e1 0x102c2fc8969153a 0xe0c12e8641116a 0x7641ed80a1017a) (w 0x71c10f87730f2e 0x71e05f814906e2 0x2fc0e389391005 0x268204bc0970432)) (q (w 0x186c28840bf8586 0x87e0338170838f 0x1e8a28fca671079 0xfe434b45ff841a) (w 0xb444ac43f987da 0x2abc400461b828a 0x1b761308ae48c7f 0xdec20183b108b9))) (q (q (w 0xec459a4707871e 0xe3c1bd86428e2f 0x2cf4400809707fa 0x1c1c4004643823e) (w 0x19342cc88468e0f 0x76441e851f051a 0x45c37b8707017a 0x17fe32185fe851b)) (q (w 0x1c1e400840316a9 0x7443bac25f11f5 0x166436b8a9d108e 0x1bdc32081150bf2) (w 0x1c1c1e783fd0706 0x1c1e40080a106e2 0x5ee110817b0485 0x211c0cd819501e2)))) (q (q (q (w 0x19342fc859903fa 0x1c1c41e825d0a3e 0x17fc3c481d9017a 0x52405080970ab2) (w 0x20d2078c6430f46 0x886201840b110a 0x47412f8a230531 0x1bdc12982210a3e)) (q (w 0x1e240ec80bd0232 0x190c3d180f1041a 0x3f2078c0970292 0x1a3c288424381be) (w 0x17fe2fc890c8a3f 0x25a2fec4e10bf9 0x114204bc0f10a6e 0x186a228c0bd0142))) (q (q (w 0x9cc087461b8182 0x210e10787368f6b 0x5c247dc4930f35 0x11541c248ff8456) (w 0x19142cc888b0336 0xdc405e883d0c9a 0x2c1c39c44558142 0x25064a080d49273)) (q (w 0x20ba035c06b02e1 0x1d3a4b4c80f092a 0x197421d498d8426 0x267e59784869333) (w 0x11544d0c53f101d 0x1154110870688ab 0x211a078c82501e2 0x16f4110c19b1652))))) (q (q (q (q (w 0x16f61e4876688ab 0x1d3c10680f10f11 0x1e8c29b898d0eda 0x7144be40f18a6e) (w 0x2fe09f80be838b 0x2272383c27f15ed 0x45c36f489d90c2 0x288629b874e931b)) (q (w 0x92c0b884d50ad5 0x139627184e489ab 0x764133887703d9 0x288e24a8a7290ef) (w 0xa2a381c2a10e05 0xf944c0428b891e 0x28b62568aa49303 0x642272c4af09c9))) (q (q (w 0x124c41141918286 0x6000873c9047 0x28e22fec4930bf9 0x9ac0d5473d869a) (w 0x264e12989928357 0x1b82519c11f1009 0x49c41a4a39822e 0x2d02093c6e90d3e)) (q (w 0x47c400469f8836 0x20bc38b8b3c8dd3 0x190c1c7837b092a 0x1c5e29b882501e2) (w 0x3c429b811f0519 0x49c38b8800851b 0x18dc40d882f1092 0x203c3a58491092a)))) (q (q (q (w 0x123414687890a7e 0xdc40788a210c86 0x3c629b876d104a 0x1a72093c55910d9) (w 0x3c213ec27d137e 0x27ec23b40f1824e 0xa3655c84f0824f 0x256223bc5551155)) (q (w 0x13c605e88870a62 0xa1a2aac3610889 0x1a7c22241a38346 0x6dc0da8332850f) (w 0x3c4050876c8c87 0x17b2078c5430a6e 0x150e56b81f30266 0x11022f6c53b0e7d))) (q (q (w 0x2b407f471786c2 0x2a2c03e488780aa 0x1e8a080c0e30202 0x3c445249bf823e) (w 0x288616d8484914b 0x40251dc53b0ef1 0xd4c187410180aa 0x189a187c4bd055a)) (q (w 0xe5c35483771446 0xa9618882a494cf 0x28520edc1db03d9 0x2fc44b4a7186f2) (w 0x1e163c2872d14e7 0x29c24b1c0a912c5 0x28ac396839704da 0x2f40fa800d1092)))))))) (q (q (q (q (q (q (q (w 0x2124430878494e3 0x15ca3c2c40b017a 0x2002545c5f90d8e 0x14ec3ae4a958232) (w 0x8d40db88769547 0x2ad601a839a954b 0xbac17482ad15a9 0xa7c15083949573)) (q (w 0x1aa41968688853f 0x1d3a150c39b112e 0xcb63c4820d841a 0x225c1cb819d04f1) (w 0x2f445e42a18542 0x1cb455a8a708d13 0xa8245ec849017a 0x1cfa150c84910c2))) (q (q (w 0x2ad63c98a718432 0x1bda564c11b0da1 0x28cc3d34ad58132 0x10d42bb4ae58432) (w 0x2bde53486fe886b 0xe5a023c35b008d 0x27b2583c40f06ee 0x14bc09349ed8666)) (q (w 0x121a093c95903fa 0x14cc0934a7f94fe 0x10644fc412789e2 0x299613d8a6489e3) (w 0x2a72093c0bd024d 0x124c3a348a7914e 0x23ec3d04b1d8e9a 0xd7c212844691f7)))) (q (q (q (w 0xe9621183a49647 0x136a01dc03b0225 0x14ac2fe4185830a 0x67427744db9046) (w 0xb1453344ef8ade 0xb0c1c98a7e8bfb 0x274049858c9047 0x14bc1c884728b1b)) (q (w 0x299e03781b08723 0x27822bcc04b0af1 0xb444bc49e186f2 0x17f41cd4a7f8176) (w 0xe444fd81fa8bfb 0x9ac2b943918a66 0xabc33649fb8aae 0x8443a4466d892a))) (q (q (w 0x107c101857a9653 0x2ca65948824965f 0x1e0a4f3c2af13cd 0x27542b84b299652) (w 0x178c2cc88610d72 0x153c0ec81ed10ee 0x1c5e212871693ab 0x14a599c8510ad1)) (q (w 0x50c4c34053861a 0x1040a8430d84da 0x159a0a8c4830902 0x28c1f281ed1106) (w 0x22d45a245678482 0x29544e449878b4e 0xfb422149c98146 0x2cd653582dc94ab))))) (q (q (q (q (w 0x94626982510ad5 0x1b4259bc8a50fe1 0x83c1064b3b809a 0x2d0642089dc841b) (w 0x1d025a2c2af13b9 0x2bd25a3c73f01e2 0x15043e14b4b86ce 0x10745364b5586ce)) (q (w 0x295620b8a5494db 0x19425abc3f10859 0x49a5acc4c10976 0x2a12168c14505a2) (w 0x15ea5adc23b0462 0x10454f4b5d883e 0xa9c1cf4a9f95ba 0x2d8610c862296bf))) (q (q (w 0x12de133854f096d 0x2d8e3bd80f10ef1 0x132e19986850995 0x136a342c28b1351) (w 0x84439f49a98816 0x154c2a88a2c96cb 0x137c201888e96cf 0x19fc488857896d3)) (q (w 0x76445340318062 0x110c1f782fc8af3 0x188a17eca79135a 0x25c31148a78942) (w 0x1f3e1b387ce9223 0x1732589c3071625 0x18ec2094b6b8616 0x18ee20f85768827)))) (q (q (q (w 0x115c1c683cf0ad1 0xb1c17144578552 0xdd41c143298652 0x2dbe19b82dc96db) (w 0x188a5b8c2110cc9 0x188a5b9c6650422 0x3c0048013042e 0x2dde162839a96eb)) (q (w 0x1c2c5bcc2190dfd 0x2662385c72b023e 0x6ea5bdc3db0cda 0x2dea5bec59f0bb6) (w 0x282421d4b7b86ae 0x2dfe13589e89413 0x20fa5c0c26d1459 0x281a41fc2ab097e))) (q (q (w 0x257c38d4a0787a6 0x257e09988991082 0x16024abc957147d 0x14f438a868b0f56) (w 0x14dc20f872f0a76 0x142c24184870a0e 0x4c318816d0256 0xeb45bc800f0012)) (q (w 0x110a0b6c70b0e3a 0x229c0b645078626 0x2bdc00780090026 0x2d12095c00f0256) (w 0x2dc20b6c6b30cde 0x4ac333870f010e 0x4c5bc86310dfe 0x2d12387c00f0012)))))) (q (q (q (q (q (w 0x8e442385e90ce2 0x3c00480130cce 0x229c5578664914f 0x1c3c399853b0e2a) (w 0x123c25d8b750d16 0x4ac333870b0e3a 0x4c5bc86310e5e 0x1c7a095c00f0012)) (q (w 0x1504095c12b0a72 0x117408b80168d17 0xeb45bc86310842 0x1a2c38a80f10cc2) (w 0x3c095870b0e3a 0x110a095c0130012 0x4ac3e4445d87d6 0x4ae0098009001e))) (q (q (w 0xe7a345c1e91609 0x10843e4870b875a 0x2a4a153c12b054e 0xbdc17d82a7023e) (w 0x1592153c12b05e6 0xb7c22c470f87aa 0x1c761f1883e8e2b 0x162a38fca131155)) (q (w 0xb02399c095013e 0x6a624384810352 0x1a5c1538b610f65 0x4ac17982fb05ee) (w 0xb062958972854f 0x2bea07bc05901ed 0x1ece0f2823f0262 0x19b61ab866d0d29)))) (q (q (q (w 0x1d2c23081e913c5 0xabc445884110a2 0x27c4302891088c3 0xbec17982f7054e) (w 0x14e431684950256 0x181629d862e854f 0x138446f42a7854e 0x1a564ca88aa8c5b)) (q (w 0x122c240814d0955 0xa9e15387c88917 0x29aa255c41d14d5 0x14ac1cc483f882e) (w 0x2aec2ba85d2914f 0x14ac29488fc8aeb 0x1c0a47ec56111bf 0xbac1738301059a))) (q (q (w 0x24c0014301855e 0xdc44ab88469223 0x14b4299893292af 0x193a0f8c92103e2) (w 0x2722327c36106ce 0xcf403d49218482 0x229c2b0433d810a 0x272610c87a69267)) (q (w 0x27243a949f1823e 0x7ac29689b29527 0x19d433885990d6a 0x2a33ac4bb147a) (w 0x263a51ec3ff07e2 0xfd4592498f85a6 0x26412081f2955f 0x3e411380fe95ef))))) (q (q (q (q (w 0x2bee20b83a2844f 0x5ce0ba817303e5 0x27120bac5371341 0xc4c57949a1965e) (w 0xe6a19cc3c70672 0x2f44248aab1346 0xd9c1b08af2878f 0x2c1626f8a629347)) (q (w 0x2b4a46fc8df0ff9 0x10843af4b2589ce 0xa2e1458700965f 0xe8c06480c516bd) (w 0x17e433d870c8e03 0xd7c1b28af28cf7 0x2d865b784468e1b 0xeb420e84ab0e16))) (q (q (w 0x2dc621084428957 0x110c22484171345 0x29b41fd8af2882f 0x1c4220bc41707de) (w 0x24641f28387123a 0x1b2c20b86e1047a 0x14ec3ae847d0c22 0x1d5c45187630976)) (q (w 0x246c22144178a72 0x1dac21089ad14f2 0x8643ab8a39082e 0x125439a81490ebe) (w 0x1dac29c87630ece 0x105e29d875d11b2 0x19dc337871510dd 0x1b8622586ad0d66)))) (q (q (q (w 0x277212ec40b04b9 0x1c5625d8711891e 0x1b02437c92b0ed9 0x19ee2b886c70cf6) (w 0x164a0b6c16d11f9 0x23f6122824f09ee 0x442351c6a31075 0x2f4351491b81c6)) (q (w 0x137c447491d8816 0x120c02081569257 0x2cd450d40418902 0x12c024858682af) (w 0x2b7454f82da8903 0x125425d886493bb 0x1b2c0dc85390ec6 0xd2438689a30ed6))) (q (q (w 0x21bc3ab854f079e 0x25820dcc76d1146 0xfbc3ae823d1232 0x153c1e781b907d6) (w 0x1db4451886f0eae 0x1c361f78a388373 0x1c345798337073d 0xc4c19c81b90ebe)) (q (w 0x6e621e886f0eae 0x212451f82830ea9 0xa0e1b883830c6e 0x1dac24a84bb070d) (w 0x14e446c876308fa 0x22d435b82830d4a 0x8f448c83710706 0xfac1f7857b0eba))))))) (q (q (q (q (q (q (w 0x1d5c4518339079e 0x1d840dc877110de 0x268c193423d8eda 0x1d844378757047a) (w 0xa0e19b842e847b 0x29ac50d841716dd 0x8f43af828315e6 0x1d8421e81b90ee2)) (q (w 0x6e63b683130672 0x6e411ec86f1205 0xe7c16184728373 0x107c50543138a5e) (w 0x17e02f8320864f 0x2984269827311fd 0x13bc2b943398496 0x10341a5843a870f))) (q (q (w 0x111c0dc84428697 0x105e5a086908373 0x24f211ec23d0ec1 0xfc431c44ef87e2) (w 0x18e603180808ae7 0x70c0e682451249 0x210442889e28387 0x123c20b85128e1b)) (q (w 0xc6c15f441789c2 0x12ec2c74025804a 0xafe420888b055e 0x104455d830b0bf5) (w 0x223c2b885630aca 0x166443086b91506 0x244218dc54f0bc6 0x252406a458f813a)))) (q (q (q (w 0x240e06583a291ff 0x1e8a488c52f0f5d 0xa9c32c49258dd2 0x4ae09587268cb3) (w 0x126624d84990e9d 0x1fe034836100fd 0x126e43c80a31301 0x1c9e3f080f10fe1)) (q (w 0x21e61f583f515e9 0x24f60fd8b0f03f9 0x158a4b0c3750e95 0x8ee11d829102f2) (w 0x67641d819d111d 0x1a5a394c7290709 0x7fa1f5c3eb07ea 0xfd61b880bd0c8e))) (q (q (w 0x14a323c537166d 0x10844db40538302 0x26061fe8a588303 0x1352043c913010d) (w 0xd845aa44018802 0x132e25684ca89ab 0x126a316c4930c59 0x12bc4f6449b8482)) (q (w 0x13ae27589cc9227 0x1aa217ec2fd0255 0x124437046a9853e 0xa7e14f85fc8dc3) (w 0x12cc25885bd0f05 0x17f6050876e8b7b 0x19623b7c42713f1 0x38c06f89a38016))))) (q (q (q (q (w 0xbbc2078386936f 0x15924e6cadb0d1a 0x25ca4f6c5510772 0x90443449f98a9e) (w 0xfdc1d7887e90d3 0x28e602c80fc9437 0x2a741cb832b15cd 0x2f44278849147e)) (q (w 0x11ac4d38a3e94c3 0x141c4d5446d88da 0x26c426a45078842 0x144226ac3fd0892) (w 0x10844c044cb8996 0xd1c0d685029303 0x6b606482d50226 0x2dc216ac0df0219))) (q (q (w 0x106c22e49a787fa 0x1efc2f8885c88bb 0x20443f1825f0166 0x14e429d857b138a) (w 0x111a4e2c3ad083e 0x2baa54fc41f066e 0x2a7c22189b107f6 0x1c2c1d689c5046e)) (q (w 0xa0c223470b883e 0x1c2e385893e938b 0x177249fc3ad1341 0x1c2c3d245dd8ada) (w 0x177649f878b0bba 0x28dc385c94501a9 0x21f4524493f809a 0x284451487d86e2)))) (q (q (q (w 0x1eb24a2c53b0fc6 0x1194255c4ab0842 0x272c43e87f3075a 0x268629d87e30a72) (w 0x268254fc2190f49 0x40407e49a1928a 0x1b641e7804500aa 0xe24116823701aa)) (q (w 0x1efc2d3811b0e02 0x10842f885f71116 0x14e4408872f121a 0x228c1d6853b0fc6) (w 0x2a7c54885dd106e 0x14ec3f185391396 0xf1c4118a3e846f 0x190431b85f91092))) (q (q (w 0xdc43c5874b03b2 0x228c11b87f3018e 0x14ec3f185391022 0x25144d0881d0a96) (w 0x18da063c8950ea2 0x261c4ef85f70b06 0x14e4408886d0bfa 0x14ec3f183710a96)) (q (w 0x1e2c3f988a303b2 0x31c4d0881d0422 0x2cc44a40c78ea2 0x1fcc05e8a90846f) (w 0x31e3a880c7046e 0x8de1338391132d 0xf321c8c3f70885 0x20ca1e6c0e307de)))))) (q (q (q (q (q (w 0x20cc54f8a7d018e 0xdd414e454b8ea2 0xa761c4838306e6 0x6260c4831f09b9) (w 0x223a18fc40b0339 0xf8c3fe44dd950a 0xb144f245838986 0x137c2a78ad08bbb)) (q (w 0x122424285fd8ee2 0x191435f83990586 0x1b6643787571146 0x117c326855f150d) (w 0xb1409a85310732 0x58c13289d3127a 0x28542e085c705de 0x27c3998b1107c6))) (q (q (w 0x26141c08829012a 0x1d5c3ac876708fa 0x228c3b180bd10de 0x14944ed85fc813f) (w 0x1b2c3b0836b03aa 0x239c362811b023e 0x1d5443787571146 0x14ec04f875c826b)) (q (w 0x153c56886c70bf2 0x1224242877109be 0x4d41cc8b010586 0x119443787571146) (w 0x4fc36c88411116 0x1fb204fc755017a 0x119435241358816 0x213c424877682c7)))) (q (q (q (w 0x11f615d838c88bf 0x1d8c24a81491545 0x122639a87670a72 0x17e423486c715a1) (w 0xdc423681ff07ea 0x261a236c267017a 0x1b1c4e682cb1622 0x17c42fb85f90612)) (q (w 0x262404f45c78a9e 0xb0c2e381ff027e 0xdc43b584a70eb2 0x1fb42088267017a) (w 0x228c2a7846d0eca 0x1d5c3b381490eaa 0x77c42d409f90de 0x8ec0fd89cd15a2))) (q (q (w 0x1ab42fc83090d8a 0x193432288e70c0e 0x27c1cc845f07ea 0x1fb4133841108da) (w 0x228c24487590a9e 0x14ec3ae814906e2 0x2f443787570ece 0x1dbc3b5409f8eaa)) (q (w 0xc2604f87710912 0x174c2c3873310e5 0x77c0fb823b0b9e 0x50c233862903c2) (w 0x7de428888b028a 0x97c2988b0508f5 0x2d3a11dc1ff03fa 0x1d9411d81f70a5a))))) (q (q (q (q (w 0x17e42d4867d0612 0x193432286490c1e 0xdc44518759147e 0x1d9c29d875d0292) (w 0x1d5405e886f0eae 0x1d920fbc09f0ee2 0x12243b5816311b2 0x84404f877103ee)) (q (w 0x108421f409f8e6a 0x6e404f8b2e82c7 0x27e04f875f075a 0x8f20dcc31508c5) (w 0xca4180409f813e 0x8ee012818a83ef 0xf7c21d83050ac1 0x9961328584847b))) (q (q (w 0x1792180c04b05d5 0xfdc22043058172 0x119e17c8a0a8613 0x144428c817916f9) (w 0x27e04f876c82f3 0x2c6a1a1c3430ed1 0x28c0bf44238846 0x5fe109809e8147)) (q (w 0x155c0ef826b0449 0x2104424829e8427 0x9140e18b0888db 0x12261f8897088f7) (w 0x42e07a810b0489 0x26622e3c2770489 0xe0c49a888b0a1a 0x26944bf450d87b6)))) (q (q (q (w 0xd5c25d85148bcb 0x14563a687450ea2 0x19622fec3db0705 0x492352c0ad0152) (w 0x2b6413841258142 0x2a7411f825d03fa 0xf6c0ec8a41017a 0x19042cc85f906e2)) (q (w 0x9760508a5f0c6e 0x9cc13b84cf0535 0xa5c47e429b852a 0x1cdc12e873e8d97) (w 0xf3236cc7430e82 0x6440cf43cd8836 0x9b40cb84ed0286 0x50c3db819e8323))) (q (q (w 0x65e136819709da 0x2a620cfc1dd1561 0x22aa0eec09f1232 0x94c4fb441b919a) (w 0x1cd610c89048e5f 0x1df23aac2170e6d 0x236c1c44757823e 0x1d7611788448eb3)) (q (w 0x19460f680930ca1 0x294a3afc0a114bd 0xeb452a476190c2 0xaf615e800a8ec7) (w 0x200a3b2c52d1439 0x10642bd4767818e 0x1dae4418a1c8ed3 0xa9e4438963054d)))))))))) (q (q (q (q (q (w 0x1cd610887350ef9 0x1db625d849511bd 0x186438c477186e2 0x12c159809d12be) (w 0xf6c3b84719892a 0x1dec24a80968ee3 0x1cd41d783ad0ef2 0x1e1c29c877f0f06)) (q (w 0x100c1cf47778422 0x19b63368b7b0586 0x1ff657c89090709 0x2ba22a1c6730a85) (w 0x263c22489b106ce 0x25c1e786e30ef6 0x184436685810936 0x14ec29b80c70ef2))) (q (q (w 0x14e43bf84950f06 0x1dcc39a8217013e 0x8443c387770432 0x10be169842e8c23) (w 0x1db2339c3670891 0x184439b473587b6 0x19c435b89e28eef 0x7b2408c63d116a)) (q (w 0x8e4299852b0ed6 0xabc408874a8ed7 0x7b2408c4bb092a 0x166435b87658eca) (w 0x20a611c8641116a 0x8e4050876b1021 0x1d142f688118976 0x14e4308877711a6)))) (q (q (q (w 0x216e105809e908b 0x1ce2422c777108a 0x2d2c224486d822e 0x1d8c08d86c914da) (w 0x1ce45a383fd075a 0x1ddc308820d0dbe 0x18444368845018e 0x31c2a08777041a)) (q (w 0x2116308874d108a 0x243a436c5dd1571 0x1dde3bb820f0c22 0x28431b850d0ec1) (w 0x153c20583710ebe 0x21044288a768a1b 0x1ddc3a1475f8976 0x1d0a308c611108a))) (q (q (w 0xb6a3b0c77d0422 0x121c27a80cb000a 0x184424e82050906 0x8e43d585888197) (w 0xeb421082190ee6 0x14f404f80cd15f2 0x31c06587370ef2 0x14003853b0a6e)) (q (w 0x25c2298728800f 0x1ff410d82391052 0x1dfc3c1809f15f2 0x25e3b9890906e2) (w 0x1dec29c88f50eaa 0x14ec5b180c70ef2 0x31433240cb8ec2 0x127400380cb007a))))) (q (q (q (q (w 0x188a01ec7610c22 0x121c01f82110186 0x814308849d000e 0x1d4a003c761007a) (w 0x7b42968269158e 0x168c35f85990a86 0x277c3df86410c12 0x1d043a4873b0e8a)) (q (w 0x1ce406382390142 0x14ec29c8b65168e 0x18443b0820b013e 0x1c44a8211041e) (w 0x25c063403d8ec2 0x22543bc877b16c6 0x1d84003853b11ea 0xf43aa803d0a72))) (q (q (w 0x1c47a8904800f 0x243a01fc211007b 0x1c01f803d041e 0x152c554825c800f) (w 0x8e44e4403d81e2 0x2844c385eb108e 0x27c078854b017a 0x1d4c3fa8007042e)) (q (w 0x204429c8812807f 0x8643d38537018e 0x2aa44e440978ea6 0x2b92065c753106e) (w 0x1d4a04bc753012e 0xf3c59f420593e2 0x22d408d83890db6 0x28411c88470bd6)))) (q (q (q (w 0x1aac29b80c70f4e 0x201429c83ad0432 0x1d4c04b8831040a 0xfe49d803f000e) (w 0x12ec4208851126d 0x81610a809e812f 0xfe01f853b0fc9 0x97c20184df0afd)) (q (w 0x1a4454e843b0a22 0x82e00385f10cba 0x22c240870b10d9 0x61c17785b101b6) (w 0x14ac51381190812 0x25cc2b481e9055a 0x1be404b88cd140e 0x125438c820b10a2))) (q (q (w 0x7d400683570976 0x61e00381d9017a 0xcfc1e384df0a3d 0x11b434741e9800e) (w 0x2ddc518420b8d22 0x1c144668b7c8437 0x86c322884110a2 0x82c28d85110326)) (w 0xb6e25d84950e32 0x2a740fe851d03d9 0x76405e85f70bd6 0x8a7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440071300866067),(1,1769950938648330244),(3,16711999542),(5,119860593524869),(6,1491011),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,990895282651873413),(18,14228693133),(22,30830043577577798159638532),(24,5963285946135329002508511487385605),(25,2271773491464582780496249394085892),(28,9408875429213506961558),(29,999908531435126919),(30,436896998315450421),(31,139654688727166),(32,1071984270166638769),(33,7305658333200229924999),(35,12101573076290661130247),(41,1207024624592855044),(46,8117414164280441471109),(47,71334740861516989099909253),(53,837764099563708551),(56,8191282194922742087814),(63,8301967175058919096456),(67,38388006967746290789048373),(68,1270064574820999191),(69,126033542186047456325828627),(71,118209647976595),(75,126035128889807458127282244),(77,15680241429891399680048),(79,1474612),(81,11363757346091440709661),(91,1012738319093439253098075930628),(95,1044962114592628775),(99,138555177050236),(101,76776087826007685165916213),(120,16979255381),(123,6936754980772325261457),(128,68007870329103000978653317),(133,477902286114187410320435323021),(145,15089819494550180372486),(146,563003285440004149),(147,3837386685926659776550),(148,218259904036963),(149,1966243),(154,4686035998007800373303),(155,1315106069726666756),(163,32038674285319895036256262),(164,6235476935654773530676),(168,8781695141205104771240),(169,881516070503235683983752314957),(170,1035927981531652230),(171,77077507502626044578029774),(177,1013430876934693072),(179,1806001728584532012),(182,37782916828108075846828117),(183,1135011022027219100),(184,102266259734690),(185,1387137825576951828),(186,2072676),(188,61146779990770191806619569453269368848),(189,307041168638461097597651427356),(191,12953395252),(192,123709488275639),(194,8855504633850288939198),(195,347129391166272175848609012349490093023285),(196,138554371768461),(199,13577312602188096593959),(200,8620910540316525224013882622099503),(203,1052364497245899770231578312751),(205,1387155418165714980),(206,1720444885033271343),(207,15385134050510213914643),(208,28412966863738020437475350),(209,76774980764688875527520398),(210,1148554810150944999),(211,115465033918169381509677135),(212,9372026980913873797318),(213,4685968444562810036279),(214,5152326320067807220812740979441799),(215,131957436235919),(220,8560320689428623818916),(225,66498041319243261519470732),(226,1085481871150817416),(227,12138466567739165966416),(230,869296994543485073),(237,1387141674538803220),(238,116560313417749),(242,14020088513050473570349),(243,126035018141776923609833493),(244,41376927459796008020884298406237495376),(248,37782326446705681499455508),(251,38094378702795274068066930002361793037100629688324),(256,8302025743849005637831),(258,16711688244),(259,1148550411231920273),(260,12282306612),(261,913633905058179415021413646340),(262,1581239),(265,15385156547615750807578),(269,6936846556150277352340245331492868),(271,837764099563724943),(272,93098061459272188503171076),(274,126035017979635242799349786),(275,623988277804270929959699251340),(276,279807698323500494243930701892),(277,104466222637213),(283,2576138397908276694651119149178902),(285,71334445664062866655125668),(286,114860939934234693262360653),(289,990895282651816076),(290,869298643609600157),(292,851279847053607069),(293,1139514621251829917),(294,572019281995890755),(296,1139543211641413805),(298,3481969),(302,37782510923167362483413045),(306,117571946960034927953240108),(308,115464222261428487545389103),(312,38085074315869460290175015),(313,106115691282594),(314,9408924972108614082722),(316,1720444882952806462),(318,67102135271651103778979985),(320,140202632405191),(321,1148536666665394383),(323,1117016417411662028),(325,38388006967746293205090369),(326,311994441502579288907440308268),(333,628946386297930165079093272738),(334,102762605791365006471888902),(335,7221384604042931439805398318759940),(336,8376949636931804880066890956980228),(337,224307217989731),(338,125358352932996),(339,66498779238543056218144881),(348,11953940565911115702276),(350,1031444175261311109),(351,126035128889807458127224852),(352,14020088508101866258515),(360,468430991934283783),(362,999885439006564494),(365,766332336755248512893345355439782457700454926321717526544),(366,126457663250566),(368,846853755896435892690528419860),(375,15053020595190753755202),(377,923326993851793540),(379,932334193106534532),(381,986377388634980484),(382,8302034751048260018333),(384,1477237857751433221),(386,153935319040007),(388,8302034751048126169245),(390,314473646274736963223181254703),(391,15827815377532200001548),(393,886432171481282662989499785299),(395,140202632118434),(396,923346238124040346),(397,51344007512730298545539453113579569196),(399,14093884498192760496175),(402,13577312604388730724423),(403,9408920467961378693326),(404,108210962388052657274740804),(406,16644579382),(407,1860056472676393039),(409,1842030525603495980),(410,128452427041132916653998094),(412,76473450412166855875903645),(414,932341889620869256),(415,1121527164670107745),(416,767611684168092490135570333702),(417,15436669071),(418,15385147558008279416877),(421,1585336894333091919),(423,123314603042287727034376258),(426,139102919516317),(428,1477237858892283921),(430,2271892347914856037619194541916176),(447,1544791852162007047),(451,945896811412547764048678862926),(456,1013431976446304413),(462,14020088513050473668653),(466,140203236532431),(482,124826092304153396034289690),(483,15238055566997541543991),(484,15385134050509878386741),(485,140202833838288),(486,15101288605),(501,1117016417478811854),(505,1139547059999326365),(506,3210116313280856645670),(508,1139547060267884750),(512,9334975841486903722141),(521,262472306053458114634320543810),(523,38387564223370526038982704),(525,517249969098023311461261407400700556984364),(529,1148550411231920335),(533,136354408882380),(534,140202498285725),(535,1148544913069760719),(536,1085494518219399313),(538,17114710223),(550,37782141979267693317365780),(552,391859901187940405),(553,8681183309035657821827841908973588),(554,117277168147375130702946308),(555,7707850503865366739109016880250917),(558,123709756735701),(559,15237402456538739040278),(560,1032479775680835256241130979381),(563,1148549861811667163),(571,2576170584952838601561957374214188),(572,13208364209916567281702),(573,544751954929962656136533475464),(574,8117540287063461625989),(575,1715922041267961924),(576,218257487446025),(580,986405429000249492),(581,74962256325246109626187959),(588,15638257893),(589,68725181423645),(597,1121522766153711831),(602,72846340961465389056073890),(603,314474553079768606944965091376),(611,13429734148748914294828),(612,13429788193594314162220),(613,500916249433740747871159991840370332123180),(616,9335137996365679403184),(618,76472860098354192147685460),(619,1135039063399366860),(620,1135039063399366828),(621,572019281996005463),(622,519972560685200637016364630313066043916332),(626,279808000370424893023302664236),(629,38387232159456451411697686),(631,122060489269405),(632,1148550411634614491),(641,1144046262788341934),(642,1080995317645164718),(643,123709555400909),(644,1144045712428351662),(646,38388006967742993730805813),(650,7464550728467576196511717187657776),(651,12138453053641413378118),(666,1927607717301207090),(677,2064508),(682,1013431976714690705),(691,37783433354946639397535773),(697,986405426919800972),(698,8195039304452853096163089016373292),(700,3210012724991399206932),(704,563000536660975669),(705,4612235513112969232461),(706,1751958533056086060),(707,1787965337157812228),(708,4612100396326377136148),(709,1823994134176776196),(710,1842008535035191302),(711,1769950940997263366),(712,15385147558008749203476),(713,76171219038349435975631020),(714,16711483492),(715,9408852908468806017232),(716,3547445),(717,3800443658184345960468),(719,1769972931565568044),(723,3514649),(724,3547417),(725,3219739),(728,3350811),(729,3514653),(732,3318049),(733,3350817),(734,1878101112252096594),(735,3252517),(738,3252519),(739,869299744127860893),(740,3350823),(741,124826092160020613624643610),(742,2150173130585465956269840052797468),(743,1783483730447679532),(744,14499618272979467206722),(745,1819512527466643500),(746,1148541612990840974),(747,14794766178158820032578),(750,12101532540046865457160),(752,3350833),(754,945894393560867997995703713862),(755,1121521662883037248),(758,16711483476),(759,27808430157955459302195208),(761,3137847),(764,3547447),(765,14942340130748496445506),(766,12544348973407935283220),(767,15975452360722967076886),(770,1121476580557750356),(775,3547457),(777,3252549),(781,3800421137435417001991),(782,3481929),(783,1932101420115869704),(786,15053034108739421585474),(787,14610298737421724516418),(788,1878068121400131634),(789,1945622115810689074),(790,13208440776058034995287),(791,954843394345042004),(792,864771401797632064),(793,1134987379439861884),(794,117110270566547),(796,936845489248239751),(797,140203706294487),(799,140204377038944),(801,15089945617330784911409),(803,2072790),(805,314474553079800153585719427120),(807,9371959419221404950654),(808,762601289780525077914945159174),(812,131951194325124),(815,3514721),(816,963850593599782998),(819,1035908187637710950),(820,1008886589873487968),(822,65289926922153753148399701),(823,3449189),(824,3481957),(825,1013430876934611089),(826,37783101291044111051563044),(827,3383655),(829,314473646274736963220564008998),(830,3481959),(834,38388006967746293205229633),(835,2271904730338006202848682145497134),(836,115465033918153988346748983),(837,7220847338065807797775501864902677),(842,285879952189649323800356369704677015495351146732011564),(843,136354073264332),(846,67102135280663800927461526),(847,136354543165644),(848,1117016417478754461),(849,38388006882169101574660118),(850,1080981019094589574),(851,7674768869354344947848),(852,14648255077280829849604),(853,1144039658134085701),(855,14056927951404959334448),(856,8892344075504718643407),(861,3137877),(862,9408924968811891458255),(869,5111763977345377460464585245212829),(876,554661822953438980568051613749),(878,14905446628856175190060),(880,14056914439506230026321),(883,8892253978219175354504),(884,16644833345),(894,8117540287062320849044),(896,999917878961782916),(897,32039670540121858879045636),(899,140200551743650),(900,123314344747336099095494722),(902,126035128867289459990233148),(903,14020088513048997437500),(904,13134590746619634556996),(905,123709823844559),(906,13134644792563942072388),(907,1013430876934627473),(908,4169450604949961875461),(909,11363649242107861958661),(910,14021056788619625930829),(911,487303126926414804873430394193598350737452),(912,15384967400829514850324),(913,1787965339640979460),(914,1116998822943662096),(915,139104865665236),(918,15237433991081509568534),(919,9335137974922853458065),(920,188022327394323),(921,1824004582758588422),(922,4612194980717128228946),(926,4685981958660562739208),(933,1531279404348096532),(939,123157516656694),(940,1481734860644581396),(941,170428463505427),(942,1387155418836852789),(943,126035128889807458127020068),(944,136904230830134),(945,1139547610023682263),(946,940927521757171778295085572116),(947,138555176222816),(948,140202833830078),(949,4612172452821238980628),(950,4612194980716792684626),(951,140203907670241),(952,4612194980717128245333),(954,106114683756605),(962,124830151204862002941583415),(968,17114521793),(975,14093884496543895789647),(981,123709958062173),(982,1035949974583173326),(983,257522057164172478927826354196),(985,114859316620751259287593005),(986,8191223658023996309654),(987,14094708658021262041135),(989,140200686092464),(990,9150598492536652349652),(991,1878056575655444533),(992,6494033123002691993736),(993,981901280825409620),(994,779215654804922503),(996,136349240836228),(997,9408654724793481052317),(998,1139534415481462938),(999,8302034751047588880529),(1000,14020097521898996146236),(1006,12987079847173117673559),(1014,4686035996358532931639),(1022,102767107202295185338417206),(1029,314473646385412919117069566022),(1032,4612194980716322758709),(1035,1013430876867567824),(1041,767592950577297070781524009010),(1043,15089941082393800966160),(1046,1720444884026400827),(1052,1540287703718486098),(1053,1720444885033271358),(1054,1540282755446382614),(1055,1013430327178879111),(1056,3416421),(1057,136902151045174),(1059,1387155418501275701),(1060,3383639),(1061,2810185),(1062,1481735960290443286),(1063,3383607),(1064,3416445),(1065,37783433354953239219109968),(1066,13503521126143398363185),(1067,14093884496544566927422),(1068,563000536660934709),(1069,16711606324),(1070,1396149973036736534),(1071,1531274456680013844),(1072,3383679),(1073,3137917),(1074,309521886228293921513503588400),(1075,314474553079800153585719410768),(1076,1387177408264028189),(1077,16644177985),(1078,3657466509564609381881813096409088380331163652),(1080,314474553079809160784370073648),(1082,1860053722890649650),(1083,38385793119740276307787796),(1084,1013431426489106600),(1085,3137889),(1086,3800421139085556629524),(1087,140202833838296),(1088,1148539962448511138),(1089,3121461),(1090,17114579137),(1091,8117526762517462917253),(1092,38386604889075008240279605),(1093,3416405),(1094,29319919527918515348176916),(1095,1720444885033402462),(1096,3449173),(1097,25692699239112873404039188),(1099,115465033918161135642271766),(1100,3416373),(1101,1720444885033402430),(1102,15237582629113283747895),(1103,14093884498192558989367),(1104,14130714927699797540944),(1106,2072663),(1107,1540298698364862486),(1108,8892344050210917417096),(1109,262470492037476332793191841836),(1110,2793781),(1111,2924885),(1112,257522057164249056065618214932),(1113,14020088513050138288205),(1114,3514709),(1115,1531270607113969684),(1116,140201759989950),(1117,314474553079809160784839688240),(1118,124826276807624029391740932),(1119,1607853794636169276),(1120,1391681012522254396),(1121,3121463),(1122,314474552304843223513463930918),(1123,1400688211777126460),(1124,3449175),(1125,3137879),(1126,1711436585125765173),(1127,3449161),(1128,940910600596194861120471334972),(1130,1387141674270367780),(1131,13134635782615975370788),(1132,140204444623079),(1134,3800443658184346230804),(1136,1396149973036736550),(1137,1724931989905834064),(1138,3121495),(1139,3514711),(1140,2810167),(1141,11437553318590417379366),(1142,1711437685778513980),(1143,123155772080193),(1144,11437553318590417354774),(1145,1026926273861558336),(1146,136902151159862),(1147,136901411995702),(1148,136903560536150),(1149,1080990367291875392),(1151,1261100264304328724),(1152,131954281152609),(1153,122060287959223),(1155,1531274456680013877),(1157,3468379737511575330854),(1158,11437553318590417379350),(1159,12886278241),(1160,257522056610770156716539805716),(1161,33854018585804027250196524),(1162,139650862661729),(1163,1531279404817883156),(1165,999919526551462030),(1166,4686035998007800348727),(1167,114860497212360430753120276),(1168,4612068869479248314397),(1169,11275468897),(1170,16644833472),(1171,136904500060260),(1172,136904499298368),(1173,1720506457818898526),(1174,12101573076290526912520),(1175,1711436584052031547),(1176,12101573076292473503812),(1177,940937797626638517488289628182),(1178,37783433354950489835978772),(1180,136902083084342),(1182,93702598165046504173256710),(1183,4169432572404477100049),(1184,169876023050248),(1185,2924873),(1187,71333560125763489279221905),(1188,11275468809),(1189,12886179937),(1190,8301958157414907936913),(1191,138555176222784),(1192,138555176222817),(1193,999903581418209427),(1194,16711123041),(1195,3210116313280722427957),(1196,26297162157928486757777430),(1197,14093884498193834369118),(1198,136903559659584),(1200,1531279404347588627),(1201,990909028627619987),(1202,136903559749718),(1203,7674638263315883761806),(1204,136355549839465),(1205,1144031964371361887),(1206,140203706269883),(1207,72543814246061062355009672),(1209,14020088513050473963612),(1210,4612235505416387600413),(1211,1085498367650930864),(1212,124825649627337670324174870),(1213,12101573076290661130248),(1214,936845491261546632),(1215,14093884496544566927454),(1216,9335137992516717224081),(1217,314470926191642827008533577776),(1219,1932092074602184724),(1221,8117414164280441471121),(1222,11275567169),(1223,1040455223477985487),(1224,1013430327178879174),(1225,5172611206156221633643797888123037),(1226,945897415875457571913424764975),(1229,4686035991410395021341),(1230,136353871487108),(1231,9372026980913873535142),(1233,8855419053362740609158),(1235,1139534415280136349),(1236,572019281996030039),(1237,123709555400912),(1238,1085491219751690447),(1239,1013428677374484637),(1240,1013430327178879133),(1241,14020088513050473963580),(1242,11437553330685716389941),(1243,8855365009064546492550),(1244,1035945576267300947),(1245,1080981565830127687),(1246,314474553079800153584981114928),(1247,16644571233),(1248,14020088513048594579485),(1249,13208364209916567396390),(1250,9408852909568317645007),(1251,1139516821281816738),(1254,67798375979969928268801065987965812802),(1255,140202833805520),(1256,2576128490155799620174094440783916),(1257,1396146124343336982),(1258,2576175538828136249009048058765332),(1259,1004420927289540672),(1260,13208337187768912715823),(1261,9408924972660920287408),(1262,9408924972111030304974),(1263,1531279404482338836),(1264,188022797295635),(1267,1603340298196131925),(1268,1720444884026376251),(1269,1085481321462112396),(1270,1711436584253612092),(1271,626470504595802700874704461969),(1273,13577312605488242360365),(1274,9150557956290641444996),(1275,1085473625820594321),(1276,14020097521898996146268),(1277,1720444882952609847),(1278,3210116308882340356116),(1279,122408425186410819356295234),(1280,14020088505352482988085),(1281,122060220317767),(1282,38385793119740276307787798),(1284,29319919527918515213860884),(1285,1148549861811667150),(1286,936845491261546636),(1287,792713258406576263),(1288,13134644787616005505101),(1289,1612350795918622799),(1290,30830043577577798159613956),(1291,11437445232199360462895),(1292,421967749342159459622661963987299036446724),(1293,1148554809278374045),(1294,14020088513050138124341),(1295,1585329197751713884),(1296,71939646596769812619509894),(1297,1603343596529541197),(1298,14020088505352483135548),(1300,1540298698834763798),(1301,1860038328989499447),(1302,309519165997544756919495245870),(1303,1540287703718486038),(1304,6936846556150277352341345514569732),(1305,139653010145345),(1306,314473646385435442613838397520),(1307,1477242807164370961),(1308,8117414164280441520273),(1309,136901412159542),(1310,995412629462950021),(1311,1540278906820018231),(1312,1387141674270367764),(1313,311992929976338370547801489474),(1314,13134550210374361849892),(1315,1540353673946349590),(1316,1540287703248683030),(1317,4686022490505305563183),(1318,11474446838077608960055),(1319,14094316844858177626215),(1320,131957302001805),(1321,14093884498193632993367),(1323,140203907596463),(1324,1085491220154384529),(1325,1013423728363954326),(1326,1148548761964372158),(1328,562164084371668669231604741025379937329196),(1329,140203706294462),(1330,140203907473601),(1331,8781582528674029494438),(1332,9187518997880366219398),(1333,122060287959175),(1334,1013428677844263057),(1335,2924853),(1336,136903426318420),(1337,63477573957288180182837350397078986774),(1338,1396163716931960851),(1340,1085491220154261661),(1341,17114603713),(1343,15237506058024617959431),(1344,11363757346092111814709),(1345,1720444884026613847),(1346,2576128491667288936085707345477676),(1348,32040297616812779986280454),(1349,1400689311288639550),(1350,1747451633954234372),(1351,136355548766289),(1353,139654687866944),(1354,16644833309),(1355,20771398479259925572409333558976823340),(1357,116558701961237),(1358,1396163717401862197),(1360,14093884498193834369086),(1362,38387564029689350561570836),(1363,13208364209916567281715),(1364,563003285440045109),(1365,1860038328989442086),(1366,1477237858758156356),(1367,1085491219751674061),(1369,126045163959114853190877234),(1370,136903425425472),(1371,1013431976244936861),(1374,945894393560867997995703517246),(1375,1139540463197888669),(1376,13208422760010325221414),(1377,111225344837124888371527727),(1378,13208337187768711503919),(1380,116557896908865),(1381,14020088513049668362285),(1382,1121519463859748928),(1383,8302030241949530955840),(1384,14093884496544365289527),(1385,2535563671855448907461402672087084),(1386,136349911261205),(1387,11363649248705133256724),(1388,227056332455986),(1390,1148550411634647238),(1391,119688268305299409180672066),(1392,1139516821348941981),(1393,140203236507823),(1398,1035947774888738918),(1399,1085495067505197167),(1400,3800484193329906098198),(1402,119860593524904),(1403,1387177408263913501),(1405,1013430327178879126),(1406,421971072473048146018559333621012361478166),(1407,1008905279020638229),(1408,1540278906819895303),(1409,13134550211474074664996),(1411,1540300897656692758),(1412,792729751416569992),(1413,76472675441733133644497041),(1414,11363649248705133297709),(1415,1324114369768120326),(1416,1842018981268070406),(1417,1477237858623922246),(1418,14093884496544566591535),(1419,11363685274753373192237),(1420,67133762608537995128238390456628027445),(1421,1085491220154384591),(1422,131956831748201),(1423,153940821983252),(1424,1301598570319036460),(1425,132506252411087),(1426,172884213875458018691234231915361341915180),(1427,32038895686787773938122796),(1428,876598),(1429,119688342092259209330933804),(1430,136351724003460),(1432,16644177929),(1433,1878069771338743868),(1435,16980574422),(1436,1117016417277452433),(1437,116557896908809),(1438,16644276289),(1441,16644178017),(1442,13134568226422474448981),(1443,139102583947432),(1444,1148554809680715945),(1446,14093884496541143916583),(1448,1013431426018943123),(1449,9150598492536652349525),(1451,140202431127709),(1452,51177813418727112107920468847133605894),(1453,21104029996757999467943174895263260718),(1454,140202833797310),(1455,67103352950414751847989380),(1456,8486515705882839933062),(1459,37783470270965980770877486),(1460,1720506464261365885),(1461,2211045119104011747347490360803356),(1462,1531274456545263635),(1463,126457864577158),(1465,1121476580557750326),(1470,32038895664264827462058000),(1471,1720444884026351671),(1472,21104030014093391368996621587340279863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x974236c53b0f25 0x14dc10b87a5013e 0x28f423e4217800e 0x8e4520425d8016) (w 0x85e08f821688fb 0x85a016c1950059 0xb2c1cd42178432 0x137c568451d8182)) (q (w 0x1ab409f88610906 0x120e2a788ed118a 0x1b74060801f0b15 0x29d40f581ed161a) (w 0x17e42cc88e103fa 0x7e0ec81f5001a 0x2752060c1e50835 0xdf4230441b84ce))) (q (q (w 0x125425d8097057e 0x48c56f829c812f 0x222c1e482a30252 0x2972091c1f5001a) (w 0xf0c2e542a389fa 0xafe19889130d0e 0x19bc22c852f0ed9 0x5a42c943c38d66)) (q (w 0x1d7a020c04102a2 0x214425d870d08ae 0x115e46b8a1c82a3 0x44222cc2af0e7d) (w 0x3da230c067050a 0x37c23087cb0492 0x444d140f7814e 0x2d1c3b887508a3f)))) (q (q (q (w 0x1d0c39f87450e9a 0x2d441f7851e8a5b 0x5428f454387f6 0x19cc4d88a6d0a3f) (w 0x12ec1e189f88aff 0xd3419282e28787 0xdba171c6910c32 0x144db80f900aa)) (q (w 0x1d3424a8744864b 0x14f629e809e8b27 0xf8c15a847f12e5 0x99c46c803e856b) (w 0xeb43ca447f800e 0x12541e145cb8f2e 0x188e1ed8611855e 0x10141e9855110a5))) (q (q (w 0xb1442685dc8ccb 0x139c51645dd8812 0x15845c085708dbb 0x7d400686b70d8a) (w 0x218445a8b7f0a9e 0x47c3ea46f98c6e 0x1c2e08d86d48e0b 0x352394c9111125)) (q (w 0x28523aac5f70b4e 0xdd40fd88e10172 0x17c42f588b50e96 0x8bc13087bf108e) (w 0x2840ec81f5001a 0x22d44b0848083f7 0x211c2d185eb01aa 0x2840fa800d0f7e))))) (q (q (q (q (w 0x1d7e08b8792845f 0x178c201852b1139 0x4cc38d87011126 0x1f4a3b8c1d90032) (w 0x293448647779552 0x208c1e348298a9e 0x255c42385e3109e 0x255c3a043c783b2)) (q (w 0x29b43e148238e7e 0x1b441d68afb0a0e 0xd023e1c7d50fa6 0x3cc06e81650446) (w 0x16742d685c300a6 0x159c15887230006 0x24841c4852b06e6 0x2d405c87c307ca))) (q (q (w 0x119408a80d50166 0x90404c81f5001a 0x16cc2d385e3109e 0x1d9c43485eb116a) (w 0x14f40ec85370232 0xb442e4053800e 0xdd400e80d103fa 0x11941f289210712)) (q (w 0x213c04c81f5001a 0x21a42f588b50bc6 0x76003853d03b2 0x7439f82190ebd) (w 0x14dc08c876700a6 0x9b454b401d8a76 0x223c2b88561080e 0x137c01f854f0696)))) (q (q (q (w 0x3419f802d91b2 0xb2029c00703ea 0xb600381f5001a 0x189c4e8872310b9) (w 0x158429a84c306e6 0x7d4006854f0696 0x1adc445865d0bf2 0x4c40ec871b116a)) (q (w 0x245c32085990336 0x14a068c3db0142 0x197431b88610f3a 0x4c445a86b71116) (w 0x166442382330336 0x28455489170c82 0x128429e800707b6 0x1e84160873481bb))) (q (q (w 0x245c45a86b701ba 0x2aa429c87990e72 0x255429e80a107b6 0x1ae422b40dd88da) (w 0x7ac2f485990ce2 0x47c06e40f38472 0x4c4119802c81bb 0x1adc0cd88470082)) (q (w 0x12742cc88610cba 0x190431b888b116a 0xf6c33683890e9a 0x1cfc22c87490142) (w 0x14f400381f50e8a 0x86429d89550a6e 0x1d343118744805b 0x1adc02940418e7e)))))) (q (q (q (q (q (w 0x222c45a88610cba 0x28448b87490c6e 0x494119823f07b6 0x10439f87450a7a) (w 0x255401f82190a9a 0x1452016c02d0a76 0x15f42c981b309be 0x9ec21988d90532)) (q (w 0x290411682190a6e 0x190431e859904aa 0x14f405083db122e 0x249c0168955000e) (w 0x37429c853b14e2 0x141c4c78af4805b 0x1d0c36f83ad1362 0x8643a140418432))) (q (q (w 0x2b2c15f8ad080a7 0x37644f83e304d2 0x11fc01f83890a9e 0x1afc46c88b50d72) (w 0x178c2f585990c12 0xabc42387bf0dea 0x14ec37581dd1022 0x1b9437986ef0472)) (q (w 0x78c0fa800d08ca 0x59629e800703b2 0x76411c87ab0905 0x66c56784428337) (w 0x1c24e8421131e 0x66e0b283ad0a7a 0x174451b85b50241 0x18641f183d503bb)))) (q (q (q (w 0x12ec04b861105c6 0x1e4c3d088f3092a 0x7d4006879d0f32 0x2e40fd8032857f) (w 0x1d6c3db8acb0ee2 0x218435c82af121a 0x166408d880d109e 0x211c43b89d50bc6)) (q (w 0x4ac2a784650142 0x17fa019c2670472 0x275446886b9019e 0x8e413380330fbe) (w 0x1d9c003819b057e 0xeb4020853d0a6e 0x23642a1887e8067 0xeb4019803f085e))) (q (q (w 0x14dc3b3804102ca 0x59611c841a8067 0x1f52019c53b0065 0x1ffc408819b8a76) (w 0x1e5c29b87670a7a 0x1afc35c80dc83f7 0x178c2cc85890c12 0x1f5405088470f7e)) (q (w 0x99c0fd850b0a76 0x34232803f0a9e 0x1fec00381d903ea 0x14f43cb82390fee) (w 0x1ffa06ec5370ece 0x14f43fb881111b2 0x3740cd85370ece 0x14e402080330f2e))))) (q (q (q (q (w 0x23e400ec01d005a 0x137c2b8803e805b 0xdac23f852513b6 0x1fbc29584a103aa) (w 0x1fa4408874b0e82 0x22d408d86d30a72 0x211c2f185eb10c2 0x8e400387d30142)) (q (w 0x1fcc29e802d0f2a 0xb629d8537003a 0xce2b188831481 0x9b427488a11629) (w 0xb44b287e68083 0x8643ce401d803a 0x2982016c53d0472 0x8e456640dd8aa2))) (q (q (w 0x7ee11c85e68337 0xafe04c894110d1 0x26d4414850f118d 0x153c05e8239140a) (w 0x17ac0fd88468583 0x14ec3eb80a1130e 0x14f400380bd0e8a 0x178a0fdc539003a)) (q (w 0x1dac520803301ba 0xa206ec1f5001a 0x37c33482bb00a2 0x24411380f90f8a) (w 0xbfc1ff805b01ba 0x2d5c0d284fd0a3e 0x4b409886d5007e 0x3cc08d82c10dda)))) (q (q (q (w 0x7640f18289022e 0x142c29b80070a7a 0x7ec24a84bb003a 0x14f40cd8acd0ff6) (w 0x37610b801c8053 0xa43ea88111599 0x2982014c1fb0a7a 0x18dc1f183d5047e)) (q (w 0xdc43a5876d078e 0x3ce0fa800d0142 0x4fc288801f0d35 0x1f142228a690692) (w 0x13f444084df0a86 0xfc21381a51692 0x46c16086eb0da2 0x3cc3c98239022e))) (q (q (w 0x741c780070432 0x12ec29e850b0256 0x7e01481fb092a 0x7c01683c70fb5) (w 0x14ec00e853d000e 0x3cc2f6401f81ba 0x7429e8007086e 0xa600f874903f6)) (q (w 0x7a421c818712d5 0x1d24014874306ae 0x741c7853d003e 0x7e0fd84950976) (w 0xca014c3df05b5 0x286c01f402d8482 0xb043a186df0e7e 0x14f408f81171022))))))) (q (q (q (q (q (q (w 0x12840fd801d000e 0x29ec39c40dd803e 0x3ce00f84a101ba 0xe42016c0990059) (w 0x27445e873f0806 0x1f4401986ad0142 0x12ec2a7802d0dbe 0xe34188851e830f)) (q (w 0xfdc22e84490e26 0x66e04880a10e7e 0x24fc2d082b31179 0x147c1b386c911fe) (w 0x117422487130806 0x142c05e83f70722 0x298431b41a5892a 0xdc43a582b507aa))) (q (q (w 0x69422c873f0786 0x1b7c0c3823f0336 0x3cc01f854f005a 0x3423284370a9a) (w 0x142c003853d03ea 0x7ec24a84bb003a 0x3ce00f84a10e92 0x153c205802910a5)) (q (w 0xa625d83570cca 0x146c43284390415 0xcc11682990366 0x1c641ab8495017a) (w 0x291c44241878976 0x1c00e80bd0a56 0x9ec22988e7030e 0x1d0c08e8029007e)))) (q (q (q (w 0x2f40fd874901e6 0x7d4006853d003a 0x128406e8739000e 0x1ecc1384187803e) (w 0x21440a88a9d03fa 0x188430c85f90b32 0x24c069854d10da 0x199401481870122)) (q (w 0x14b41ab8719023a 0x1d2406e80f30e86 0x7d4006801f0942 0x1c05e838f03b2) (w 0x113c00e853d0a16 0x7e0fd84950976 0x1d9a014c2170ea1 0x7e29b801f12a2))) (q (q (w 0x7429b80290ecd 0x1274250874c8053 0x8643a640dd803e 0x23a449e40f38f42) (w 0x2f402580490d52 0x137c1918a2082a3 0x294c4e6813f030f 0xac16586c51216)) (q (w 0x173c354858711ce 0x7d400684650666 0x9b413580bd071e 0x153c356823d123a) (w 0x24c3c2865b0816 0x2c5c2b1419b813a 0x54406a41a5847e 0x102c05e84650336))))) (q (q (q (q (w 0x167c2e185cf0b42 0x1e1435685e3034a 0x9ac13681d90a9e 0x4d43ce8151923a) (w 0x8643a48150826b 0x1c29e80dd026a 0x4d6014801f003a 0x16a432288b505c1)) (q (w 0xdc431586290a6a 0x12c429d87db0142 0x14f400380bd03b2 0x14e40c44151803a) (w 0x7541b58527010a 0x14ec29b873f1676 0x8fc544419b808a 0x7f4423826b04da))) (q (q (w 0x261c2fb85eb153a 0x119406a80490336 0x14f400380bd03b2 0xa42a78151003a) (w 0x6cc1b58aee8337 0x46c50286d11052 0x66c0508ab50472 0xfc00380bd0a7a)) (q (w 0x66e29d801d0052 0x20f458084110245 0x2ad405083710e96 0x222c4278849136a) (w 0x14ec0cd85a30b42 0x1c05e853d08ca 0xa401f854f02a2 0xc2c4764123803a)))) (q (q (q (w 0x64c4288687143a 0x20a42f8840f0822 0x8e450289b50fda 0x2f40fa800d0f2e) (w 0x119409180530a9e 0x54400f80070a7a 0xa401f854f026a 0x6944134053803a)) (q (w 0x46c44c88510d1a 0x17c4208819310aa 0x28144da87ed1052 0x1d3410c87a10472) (w 0x14f40ec846500a6 0x153c00f8007017a 0x37400e803f0052 0x8643d0403f91b2))) (q (q (w 0x1d342f588470472 0x14ec3ef80a1130e 0x1c00e80bd007e 0x1e29e8029003e) (w 0x107c1cf82810f59 0x146c18184e4803b 0x46c366401f8a26 0xfe13082648053)) (q (w 0xe600380b30071 0x191444589df0b29 0xb241b880390732 0x216a01cc0070e8e) (w 0x19ca01cc0390142 0x136c3a0405387f6 0x2af206ec4030842 0x72091c6c70d02)))))) (q (q (q (q (q (w 0x115209ac007075a 0x116415885eb0b0a 0x256443e89870286 0x152c0508233047e) (w 0x1cfc5a3882306e2 0xb2405e81d90e92 0x100c44241518e82 0x1d1c29d81508337)) (q (w 0x1e444218205000e 0x6442ab85ce83d3 0x1c8c2fc867710ea 0x4cc32086370c7a) (w 0x1164458874b0262 0x1d2439d844b0922 0x7ee39f80a103b2 0x19dc30e81f70e95))) (q (q (w 0x168c2d085a51116 0x1c0a0fbc4910896 0xb9c17582c706a2 0xf6c1ec84c88417) (w 0x222c4208917168a 0x1c8c341820b0c32 0x7dc06a81fb0172 0x4cc09887490e76)) (q (w 0x116422581d90f5e 0x2e6248873f0142 0x12e42af856b0ea1 0xe245a2822d079e) (w 0x124444588410f7e 0x27bc13941f78142 0x252409681d713ee 0x76405c80a10e52)))) (q (q (q (w 0x83c10a88f5013e 0x12440f487530dfe 0x1cfc22c80070e8e 0x46436f82530a16) (w 0x16543a887430a76 0xa6c4fb89228173 0x27c0508589045a 0x1c37f83db042a)) (q (w 0x128c05c874303d2 0x27a0fdc7450bda 0x83c10a88f501a2 0x7ec225853b0e7e) (w 0x1d1c3a487430172 0x2e60f48753000e 0xbaa0f4c9ad15e9 0x26ac1a4836b1292))) (q (q (w 0x124415781f70c32 0x5441d685390e8a 0x2e4003874706f6 0x85404f820f0e6e) (w 0x2abc5918af483ef 0x7dc39f83af08ba 0x45436440b98172 0xe4443c83610dbe)) (q (w 0x1d4a0fbc443088e 0xebc0fb842701ba 0x85439b809f02a2 0x1c3a3838f041e) (w 0x12aa06ec0b90e9a 0x1c06e8741075a 0x1c20c846681bb 0x7de471895a82a3))))) (q (q (q (q (w 0x8820fdc5370ea1 0x83e2c5820b8b82 0xdcc35a834f0135 0x26e1ed89350ac2) (w 0xd3c44583730bf9 0x27fc4ad81f70d7e 0x176c0dd809b097e 0x292c19985d30b3e)) (q (w 0x1e443a984e10a9e 0x1d2439d81f50db2 0xdec00387470512 0x8cc11f80a107b6) (w 0x1d0c05c874d024a 0x474102884301ba 0x26e2f680dd0e86 0x2e615b81330f5d))) (q (q (w 0x1a9a04dc09b03f5 0x3144a940dd83ae 0x2b0a099c27b0866 0x26c3a741d793a6) (w 0x12c04e80d483f7 0x8160a181fe8097 0x12242b9824f00c1 0xdc5b7406185ea)) (q (w 0xd0c02c896700f6 0x1d1c003874e842b 0x9962a4809e842f 0x1ac2057c0af013d) (w 0x10cc18b4271883a 0xa6e04d890e8503 0x55e17c842902ad 0xaee32086b9123d)))) (q (q (q (w 0x2c209cc139013d 0x2ac04f40b183c6 0x29e053809e8157 0x872160c547013d) (w 0x78c12d421d83c6 0x95e12b809e84b7 0x5ba124c249013d 0x23c04f416f83c6)) (q (w 0xb6e0f18afe811f 0x89a170c7cb013d 0x78c2de422783c6 0x78e0f187fc862f) (w 0x1c6a04fc0f7013d 0x1f6207bc2b7116e 0x30215bc7e1000e 0xcc4209433f932a))) (q (q (w 0xcc62a785711076 0xd061f883ff0a3d 0x1fca1a1c75503f9 0x262c170434f8a6e) (w 0x4c433a43518492 0xfbc52c4373847e 0x21443b243998832 0x29cc1cd43af9132)) (q (w 0xf0e43088490e5a 0x27021e3c0f10a95 0x107c4e243ef8482 0x106645a838887f7) (w 0x1f0220dc2c70539 0x5ae0b586d70e4a 0x22d435c8a250705 0x131a214c5eb0b32)))))))) (q (q (q (q (q (q (q (w 0x8e42b28a1d0616 0x215c4f48476885f 0x6dc1a6835310c2 0x105c114866b036a) (w 0x124422582af168a 0x19f456041b589c2 0x23ac27085f50cf6 0x12ec0b6444984ce)) (q (w 0xfc546416d8926 0x11563388b02807f 0x115e4248861112d 0x1d0c14dc29b0e9d) (w 0x11fe29d874e88cf 0x166418d86b903c9 0x5f4289431b8a9e 0x6de11a81b703d6))) (q (q (w 0x1ce211ac5390e9d 0x2ac07f41fb83f6 0xd34288448380aa 0x264441f82dc893b) (w 0xb7600382f9075a 0xc4a250cac50e3d 0xc4e270852b149e 0x1d3a07bc0a501ed)) (q (w 0x20443a844a38a7a 0x1d1423f873f0a6e 0x1d3c04d8739046a 0x124410b409b8946) (w 0x7a210bc2350e8a 0x26c3a6842114f2 0xa6c3a183ad05ba 0x157c1c4409b8e9e)))) (q (q (q (w 0x2542408ade83d3 0x277c1c082e70652 0x1924445861d0cfa 0x112c1b883c70c8a) (w 0xc405b40958592 0x10442c182ef0b92 0xe43a9854f081e 0xe5452487310e6e)) (q (w 0x85c1648095147e 0xf1c39d874908b2 0x1c3a3844b06e2 0x1d0423f873f0e9e) (w 0x119c11a87450136 0x6fc018c1fb131a 0x25608a86d68073 0x1fc204dc4250aa9))) (q (q (w 0x86401840b7945e 0x1bda0fdc727037f 0x85e1fe8115822a 0x8d629f81bf101d) (w 0xe9c24a80b3127d 0x74c0e8882f0dae 0x2c6c511882e8537 0xe1418283cf0e06)) (q (w 0x21042d380f70712 0x17c42fb88991116 0xabc05088250646 0xca605983a681ef) (w 0x271c14c825f10ba 0x1cac169829b01ee 0x107405082af0062 0x8d42a087270fc2))))) (q (q (q (q (w 0x52c13b8a668703 0xb4c14d83810a02 0xabc0508727083a 0x8d42a087e10062) (w 0x44406280ea8537 0x91c4e3806f14b6 0x107417c829915c2 0x1b5c10b856a80df)) (q (w 0x74c0e88297030a 0x1c9c22782f100de 0x8d42a080310e56 0xd1c03486d680df) (w 0x1c42062c43d042e 0xd2425c82eb1286 0x11406284450ad6 0x20bc254850302c2))) (q (q (w 0x112c3d7812d089e 0x206c24882af0142 0xc414a82930536 0x7640fc813f04ee) (w 0x97c42e80b30742 0x1f8407b879100de 0x1504393841d046a 0x18dc4308b7e818b)) (q (w 0xf3c291829d09be 0xc8c1af8b1b09a6 0x11428b82e681d7 0x31427081610586) (w 0x2864075882f0952 0x1d6c09f8143028a 0x97c139829503f2 0x2e4096813100de)))) (q (q (q (w 0x206c22584910f5e 0x1e4441a80f70536 0x113c0ec81f5001a 0x1c9c20e88250e56) (w 0x1f8401882af0142 0x1be0df82350a82 0x2bb2062c0e90969 0x206a075c697000e)) (q (w 0x1f34128872b018a 0x124407583ed05ba 0x12340e984d100de 0x2c72062c1750062) (w 0x203a075c0070432 0x3ac417853f092a 0x86459b40c5818a 0x1b5a062c031018a))) (q (q (w 0x9cc52c8ae1022a 0xfe4128872b0842 0x872075c64700de 0x14dc0fa80eb03a6) (w 0x3de4f3880881d7 0xeb43b185070a3d 0xdc02882fa82eb 0x40c08283a700f6)) (q (w 0x3a40e68a51030a 0x2caa01bc0e70256 0x44c059885d045e 0x1efc0c680670be2) (w 0x15ac11689c70526 0xc43948131006e 0x1f3429f880f055e 0x3140ec851f06de)))))) (q (q (q (q (q (w 0xfe422288250256 0x15043f080a10842 0x1bc0758175106a 0x2afc08a40378f22) (w 0xdc1b383150dae 0x10840ba83f9088a 0x15040fd80eb00de 0x1be0bf8030806f)) (q (w 0x45c3754037806e 0x138411b84da818b 0x115431e40e7817a 0x3a648b82af0922) (w 0x213c4308b4d11c1 0x13c3e440eb84da 0xdba081c03100a2 0xc2082c2f905ea))) (q (q (w 0x4ec01841158412 0x5d626b818a8277 0x1c3a0bfc4a50061 0x53401841858aa2) (w 0x107c10183a2829b 0x12445a241cd875a 0x20cc1ed82b683f3 0xc20fdc465000e)) (q (w 0x8263bd82038422 0x211c15484190bd5 0x22842b8421188c6 0x86624f8030842f) (w 0xc209cc1390061 0x52c018414f829e 0x8762a783ee8297 0x277413a83370a49)))) (q (q (q (w 0x8be24b8add09e6 0x2a820e7c1cf0315 0x218446681e50942 0x1a4434788510cee) (w 0x219c28883df07a6 0xd5c2a784bb0896 0x219a11ac49309c2 0x217211bc4bf07be)) (q (w 0x124c40d42479516 0xa4e430833084a3 0x1b5214ac11f11dd 0x5840184297823e) (w 0xa6e29d87c882c3 0x1caa17ac4a70061 0x1a5a17cc6330a6e 0xbcc31982fb0a6e))) (q (q (w 0x18c2179c2f905ee 0x14dc06342f7837e 0xa5e08d8296818f 0x37212ec0ad04b9) (w 0x25d41e340dd86d2 0xbee0038a0a85f3 0xf1a198c25913dd 0x12bc14643378a1a)) (q (w 0xc36276830c851b 0x1a1a1c0c0070915 0x171c0854385895e 0x27e009809e8217) (w 0x1b72052c0a50171 0x8e41d740b989d2 0x9a62a78268875f 0x27f2036c06d0359))))) (q (q (q (q (w 0x156c0f341ad8142 0x5242258af103f2 0x21f422780f70062 0x292432288411606) (w 0xabc1e3849106e2 0x5260e4803081ef 0xc20e4c1cb0061 0x74c01841cb83a2)) (q (w 0x74e0ea803083a3 0xc20e0c1c10061 0x144018415d82ba 0x13e027803080a3) (w 0xc20afc15f0061 0x564018413d827a 0xc60ad803082b3 0xabc0fc81e90f7d))) (q (q (w 0x56e420888b0142 0x7561798aa905ed 0x2d7c08b82fd002d 0xeb40df86310842) (w 0x18143e481d50cd2 0xb244ab40178f92 0x5c33080070cce 0xbcc14d862f0472)) (q (w 0x1f240df863116e6 0x7563e4853d002f 0x1540f3c1d31151 0xb240258a1483d3) (w 0x6c0f7429b806a 0xc9200dc09d01aa 0x18c1b38659015a 0xfdc03d807f010a)))) (q (q (q (w 0x524028808480ff 0x2db42c5405780ae 0x6fc3cd42f38e66 0x1c40a42f7800e) (w 0x19c08842fd904a 0x1b1433f85e487db 0x29ac5b0839e87df 0x1c063889f0806)) (q (w 0xeb413843f9875a 0x7440bf852684e3 0x1b5c598897a8833 0x10f605e832c883b) (w 0x10661b284cd0831 0x12720e1c1c30c71 0x704506445589c6 0x7641e0887488b3))) (q (q (w 0xd40a3832b145a 0x25fc23a8473032a 0x218433b84e11542 0x15742568233047e) (w 0xcae21087b4806b 0x1f441e0c545101d 0x12445378a4488cf 0x7643fb81eb0896)) (q (w 0x4b409c813b0472 0x38403581d483d7 0x1ae087811301be 0x283a087c23303b5) (w 0x52402c81db809e 0x11d631a827d03aa 0x116a23fc94103e5 0x131445f84c50262))))))) (q (q (q (q (q (q (w 0x540ea445b847e 0xe6a005c00b0022 0x147a008c9e10536 0x2a00ac2a30ed2) (w 0x7444ed897706be 0xa8e27984f10432 0xa64291816f0a11 0x11744d6800a8917)) (q (w 0xbba22ec3a90a0e 0x14403e44978c86 0x16fc341407d80aa 0xcec222449d826e) (w 0x107c193863b07fa 0x16c032851e864f 0x147a032c6390106 0x127e032836706c2))) (q (q (w 0x2a217c49d085d 0x77c112449d80d2 0x16ac2cf80d90aa6 0x7a06cc1bd0bb6) (w 0x12ec4d98a010aa2 0x7e1308239007e 0xcf40c5831506d9 0x2a01fc059010a)) (q (w 0x1df20c5c27f0802 0xd9400542259552 0x25e157809684c3 0x9fe02c81490109) (w 0x53c02780c90085 0xb2c023404385b2 0x19c0e081b0808f 0x53e27f814b050a)))) (q (q (q (w 0x21d2142c4e50995 0x251a0f0c1e106ea 0x8cc4974315845a 0x1c1c0a4896686db) (w 0x15ec2bb80690676 0x1962095c12b1416 0x5a19dc04f00a2 0x13c02880f901be)) (q (w 0x74c37383ff00b6 0x2400781d4802f 0x127404140098026 0xd8c005400f8dce) (w 0x3e0e986e7001e 0x3c018833104e5 0x240e583550e5e 0x73c01284628027))) (q (q (w 0x7ba012c4cf0276 0x1ee2041c1ed02f6 0x1c1c035417b849a 0x1ae004805500b2) (w 0x1de20e7c9f30509 0x80c3c342858406 0xdd604382848663 0x133c09d823b08c5)) (q (w 0x1354564423b8392 0x47c29d87d5075a 0x98616e82608803 0xb740058365135d) (w 0x1f5424ec3ad04e2 0xa0c17d44a18a76 0x1f94141c41f087e 0x1f7c3ea83ad06ea))))) (q (q (q (q (w 0x1d9c250853b056e 0xade08f83cf0802 0xcec0ea8027007d 0x2c2c07e81db01be) (w 0x1640a4825902d2 0xac421740278012 0x96614985e282d3 0x80c3be847d04ce)) (q (w 0xb6c3d887fb071e 0x1d9c1f183d50ece 0x11419480d48527 0x1fe410a81eb02c2) (w 0x11f42f585a7000e 0x1640ed815505b6 0x1df40e482f5000e 0xa0452b82030e16))) (q (q (w 0xa4c40280090866 0x28b20aac7670ffe 0x13843258871069a 0x204429c87f682c3) (w 0xadc29b81550ece 0xd9c0054155823e 0x96442341eb86c2 0x8e4410878704ce)) (q (w 0x7ac0144259801a 0xe3c12c808705ba 0xeb42108441093a 0x2840b240298406) (w 0x80c01488190f02 0x193a014c49d000e 0x110408d86db05ba 0x5961d6887f0842)))) (q (q (q (w 0x59212cc3ad0505 0xdf423e40298052 0x1b1c35f85990792 0xf8c014815482cb) (w 0xadc29b876707aa 0x312014c11f079e 0x1ac413040c58a76 0xeb420f8259087e)) (q (w 0x96629b876682ab 0x112c371816507f1 0x1bc429c86ef0406 0xf9437d854f000e) (w 0xa5412c83cf02aa 0xa6014811f018a 0x1b5a062c57f10d5 0x7520b2c11b1302))) (q (q (w 0x1f603e899d05aa 0x5c2036c06900da 0x37c07080b100ae 0x11641258b0b01fa) (w 0x2ce4036800b00b6 0x752036c00906aa 0xcec19e849f00aa 0x21402d800a8163)) (q (w 0x21619d8b390162 0x5c203ec42100f9 0x37c070833b04fe 0x92c005805b01fa) (w 0x2ce403e806700d2 0x21ac00483550086 0x1b5c1e68b3880fb 0x108422280b18236)))))) (q (q (q (q (q (w 0xa408f8801079e 0x108c53c800a8497 0xe94571818a84b3 0xf3420f832716ba) (w 0x6043c4418b8012 0xa41258b3c84c3 0x2c27881568053 0x55e2cb86bd06ca)) (q (w 0x92e014853b1569 0x6fc3cb83db0f49 0x92e01485370496 0xa0e249861f07dd) (w 0x85a149c1c11611 0x2dfc0e7421789c2 0x19dc43082550322 0x13842f185e9109e))) (q (q (w 0x6ec03a82e8839f 0x17641a682c7066a 0x13840b085851156 0x256c36088cf0d86) (w 0x5cc35740758926 0x1d20b0c4c103ca 0x1b1c2cc8161021e 0x124c2a784e112b6)) (q (w 0x1e5a03ac54f1496 0x9dc14c4161837e 0x8601082b882e7 0x260a13bca950ded) (w 0x1c244e885e10376 0xa0a15bc3d907a2 0xc8c163896f008a 0xa0e0e584e1056e)))) (q (q (q (w 0x1a5c19d805b0485 0x52c0d8850112de 0x63403382831036 0x1ca4115813102e2) (w 0x9c4b482af04e6 0x94c3e38825079e 0x20bc1ab81d9101e 0x72c40083dd0dee)) (q (w 0x47400487a30dae 0x1bdc05083550872 0xcb4400802907ba 0x14fc01487a30fc2) (w 0xce20c6c24b0a82 0x744004825302e6 0xf7437b83cf031a 0x1e8c40085410fc2))) (q (q (w 0x20d20c6c0290496 0x1e8c0c6822b8f22 0x1f820c6c24b0052 0x24aa121c3db0a8a) (w 0x52c35681b110c2 0x9142e387d100ce 0x72c02182a7045a 0x8d440d42838012)) (q (w 0x1b5c121880f0506 0xa43d183cf023a 0xf6c3f087c7104a 0x10e441783e10dee) (w 0x92c400818d1066 0xa6402e82728487 0x11ea02ec0090d96 0x24443805500a2))))) (q (q (q (q (w 0x258c08580f88507 0x42e00480a901be 0x3c139842b1235 0x18c027816b01ba) (w 0xa0c4ce810b03aa 0xade004811d0dae 0x1f82127c24f1471 0x1e8c1e78801056e)) (q (w 0xf6c1f086f70052 0x70a15bc8011066 0x70e004836900b6 0x92c0c682b70485) (w 0x1e8c1418b428487 0x1f841f086f70052 0x20040c6883307b6 0xe9a15bc3cf0496))) (q (q (w 0x4cc4ce81d50076 0x7ba01dc43304f6 0x8615c8021013a 0x90c41a82b70075) (w 0x63441983e10dee 0x92c01487a31002 0x11406e8b308077 0xde01b832c8267)) (q (w 0x203c25d802d04c1 0xf943f0854f0a8a 0x1e8c01b88330dee 0x636417803b0052) (w 0x21443d988cd02cd 0x144434d86910b32 0x17341f484e70ca6 0x97438041ef8976)))) (q (q (q (w 0xee451a881b131e 0x90e00483a9076e 0x2b41928201073d 0x1c04056c3a90882) (w 0x10412181ef05fe 0x209421b81810f12 0xdec076854f0f8e 0xf3c1d484410692)) (q (w 0x1e8c01b88330976 0x25a4004882f0052 0x7be2108545101e 0x8062f4861d0839) (w 0x9142e3884707da 0x90e0048023045a 0x1664125c5bf0441 0x8cc11f869b0b9e))) (q (q (w 0x2842a780330a22 0x211c59c820084bb 0x97425c855f00be 0x90c07189b7057a) (w 0x1d42098323058e 0x10dc1e784e11496 0x20bc2a787c7104a 0x20cc1f183d50142)) (q (w 0x1422787a3006e 0x1341a140058032 0x1c8c2dd813f0242 0xb4c56f82ef090e) (w 0xf8c1ea80a10646 0x2c9412e405f83b2 0xcc0208233047e 0x38c15e84630972))))))))) (q (q (q (q (q (q (q (q (w 0x17c0d482c30486 0x4f4002881b0932 0x10dc1e7838f0032 0x20bc2a787c7104a) (w 0x1e8c07680371066 0x113c3f080a10052 0x2ab2002c83503de 0x97434982b1119e)) (q (w 0x1cc0bc42018a22 0x187412a8b7f083a 0x211c2f185e910c2 0x104c16382010abe) (w 0x20942708a4b00ea 0xf54050854f0f8e 0xb4c1d3407587c6 0xcac12780708403))) (q (q (w 0x6a416c81d501be 0x206c24c80718402 0xe3c002899d00ea 0xdc4198437079e) (w 0x1f8401487a3105e 0x2441a81ef089e 0xbbc2dd8120800b 0x10dc002835b069a)) (q (w 0x3b441787c7104a 0x7bc3f083e307aa 0x1e8c01b8833106a 0xa43d1832d0052) (w 0xdbc15e81b8800b 0x11ec07e4075820a 0x2ce402a805101c6 0x1114004813d00ea)))) (q (q (q (w 0x1f1c412843700be 0x7bc3f080ed1066 0xdc128848d106a 0x20bc1e780290f46) (w 0x1c200cc019000a 0x8343c48019133a 0x1e8c41783cf04a2 0x634002848d0052)) (q (w 0x16004803b106a 0x25c30c82e303b9 0x1f1c4128969055e 0x203c25d87e101da) (w 0xf8c1ea8437105e 0x1e8c01b88330fc2 0x6340f780050052 0xec210803b106a))) (q (q (w 0x661588300800b 0xa43d18a7b0009 0x13a459240058076 0xf9422e87e080bf) (w 0xec01b88330dee 0x1c600280290f46 0x29e403ac3cd0d2d 0xf3c038844506be)) (q (w 0xec21080050076 0x31a038c1bf000b 0x14ec372879307ca 0x10dc4d38766818f) (w 0x1403880c7075a 0x302063c0290076 0x8a433c89d90dc2 0x12ec04b841705c6))))) (q (q (q (q (w 0x14e43cc88f30896 0x13843c7879d11f6 0x153c003879b0f42 0xf8c1ea81550f4e) (w 0x31c1e7853b0f26 0xec002802900e2 0x2c1b281628053 0xeb4014827105ba)) (q (w 0x161e7803b000a 0xa602a80510679 0x72c0348113133a 0x25bc070821e8077) (w 0x1c0401d802300a2 0x8e00482730396 0x1664430808304f1 0x14ac331865b01d6))) (q (q (w 0x1c60ec888d0876 0x47436b80270045 0x1c42018253076a 0x1f84050882f06ae) (w 0x9dc07685590a82 0x1441288010512 0x1b5c0e580288047 0x8c38083f3023a)) (q (w 0xd5c0388403076a 0x20bc1448825000a 0x284400855901da 0x2413b85410fc2) (w 0xdb2011c32d0456 0x9e4558aa110c6 0x1304203840d13a2 0x2a3c11b886703ee)))) (q (q (q (w 0x292c3e38825000a 0x20bc128854f105e 0x42c0ea40299036 0x5aa041c283133a) (w 0xe9c139899d00a2 0x10ac16980690076 0x10c04183ff0682 0x30608e80090dae)) (q (w 0x4ec4cf8159007d 0x20bc308880f0932 0xa640b982730ada 0x8b408e86d70396) (w 0xa406087e1024a 0x8c4198277000a 0xcb411580091002 0x20040098b428047))) (q (q (w 0x2902009c2770046 0xfc400540299182 0x27ac0ed808307fe 0x200408e86d700b2) (w 0x4240b5403f83a2 0x10ac4fa83a100a2 0x30600486d704e6 0x30406e815f12ed)) (q (w 0x85402c89eb0a12 0xfc1da811d0dae 0x74414c817304e6 0x20d42a78029045a) (w 0x200401182770f22 0x240098833000a 0xfc40318082807f 0x10ac01d800b1236)))))) (q (q (q (q (q (w 0xffc0e180828077 0x2c1f880828183 0xee060803a8107 0xa62041c0c10105) (w 0x154028807b0212 0x74421587010746 0x1aec48b40558012 0x118c26f880f0ade)) (q (w 0x3f4018831d0a42 0x1c0420181070632 0x37402d808100a2 0x1f841da805506d2) (w 0x1b5c21880430106 0xa411681d1023a 0x9dc3c888350a9e 0x1400988331002))) (q (q (w 0x24011803f0432 0x8cc11f85ce8027 0x1644f586968063 0xec2e382730912) (w 0x1f8408e86d70182 0x200400980910142 0x2413b802303a2 0x982009c925065a)) (q (w 0x1ae404c85991482 0x90441784bb0ad2 0x1400980371066 0x8e37b8545101e) (w 0x11cc50982cd0539 0x1bda01dc6771122 0x4c01b88330936 0x2c3a011c0230fc2)))) (q (q (q (w 0x21740fe88670056 0x171439183490d4a 0x8b401888170dfa 0x76401480eb0e36) (w 0x153c1d487c7104a 0x17e435684bb12d2 0x203c4fc86b90b32 0x20bc00983f70a8a)) (q (w 0xc44056403f800a 0x108440b838d054a 0x8343c4803f0122 0xea401b88330a8a) (w 0xfe011801307ee 0xfc41a841f0721 0xfe01180130752 0xe2401882b10495))) (q (q (w 0x168444c888b01d6 0x153c05080290b46 0xac43ac801880ab 0xe2415882f28033) (w 0x17ac07588b50ba6 0x170203dc0a10bc6 0x6c11081210b72 0x3ac590408383b2)) (q (w 0xac41c486370242 0x1ec04180b5041e 0x17ba041c0a1060a 0x2d410782b11406) (w 0xd6c02680d50166 0x1ec21b84210106 0x8fc3088055060a 0x153c05080290466))))) (q (q (q (q (w 0x4c3d180371066 0x1f8400288250f8e 0x1584297803480ab 0x168444588510706) (w 0x16a415d854f0b46 0x20d402a832c806b 0xfc01180ed105e 0x107c44240238f46)) (q (w 0x8e00987a30046 0x9ca01fc00902e1 0x2412440558012 0x2d60048244815b) (w 0x9d2060c0091101 0x2417040c78012 0x386004869c81bb 0x9f207ec0091325))) (q (q (w 0x2436541058012 0x42e00482808213 0x8ba089c00906a1 0x2423a41258012) (w 0x1c6c2c380308013 0x1664075875b060a 0x190431b85f90b52 0x16240ec82af0712)) (q (w 0x15209ec54f0142 0x4f4407817f004a 0x162411687c7104a 0x8ac12f87e10142) (w 0x2842c4822d0532 0x20cc002845d0fc2 0x8c0e88013006e 0x8e3d1832d0f46)))) (q (q (q (w 0x1b44354025967a 0x941fe842100fa 0x8c2b6837b0026 0x20d202ac5410fc2) (w 0x9400980550316 0x1b62c087e080ab 0x1b41d483f70189 0x1401280551066)) (q (w 0x4a02ac0230026 0x243203ec02302ca 0x6043c4847d019e 0x23b435c85f90b32) (w 0xea41fb8157106a 0x8c11c8013000a 0x9403e883300da 0x4e011800500aa))) (q (q (w 0x8e3cf887b0695 0xe3c0df894b0b95 0x27fc0e7820a804b 0x5e202ac40703b2) (w 0x218412a819116fe 0x18dc31e85f90cee 0x15415583890c82 0x13840ec8071023a)) (q (w 0x24e405083570032 0x1e3c0768559089e 0x156003879b0f3a 0x14642ef818f0375) (w 0x19dc12a89ff1386 0x18f4098811d097a 0x3a450482290c6e 0x1e64479844b122e))))))) (q (q (q (q (q (q (w 0xd5c05084e100aa 0x1e4c47d879b0f42 0x1c0df878f0f3a 0xeb40b080250756) (w 0x1d7450c40259526 0x7642fc85990eb6 0x190420d812280ab 0x2a940a2814300aa)) (q (w 0x80c3be82670892 0x1f5405087fb0f62 0x1c3fc84930756 0x65c23b4055875a) (w 0x1d7456881d9154a 0x17e42cc88610efa 0x190431b863d0406 0x641c48353069a))) (q (q (w 0x1fec3d880550562 0x1fe427084930142 0xeb41d587d5000e 0xeb4002811f0ffe) (w 0x140128a330026 0x9a012c013075a 0x8343bc89d11496 0x7dc01184c1080e)) (q (w 0xd5c2a7823710ce 0x1f6c3ef87e30926 0x8e3ec87930f52 0x284110830500f5) (w 0x15610188f6804f 0x4dc0f88233004e 0x12b426089ff0b82 0x7dc11b8867006a)))) (q (q (q (w 0x644a7816d0a9e 0xd5c05082f70926 0xeac011835702f6 0x4c00280f3000e) (w 0xea011c025023e 0x266c35686b30a5e 0x13840508241043a 0x16fc018403b8926)) (q (w 0x8cc2a780271496 0x200c2c08160804f 0xeac00280230faa 0x8e0128013075a) (w 0x8c40280cb0fc9 0x4c1d683ab004a 0x1b3c095894a8047 0x47408f879113ae))) (q (q (w 0x96009856d000e 0x22bc38a40238046 0x172a038c2af0712 0x14dc40181bf0b02) (w 0x141c780230faa 0x8e00983ad0756 0x1e6a03dc1bf0025 0x4a03ec007023e)) (q (w 0x99c10b40c58a6e 0x12cc594882b0f3a 0x8d43cc40cb895a 0x32c126811f0f4a) (w 0x240448a83570926 0x4c03e80c50a72 0x201a012c02500f6 0x245a03dc493092a))))) (q (q (q (q (w 0x280203ec7d505b6 0x1ae450b8a1316ce 0x166429485f10cf2 0x76423e80290b22) (w 0x1b8443340cb8472 0x1e6c27084bb13f2 0x33e03d87990f4e 0x1f62091c53b0025)) (q (w 0x4ae40f88070c22 0x204c09bc0a100e1 0x16043ec413d8fca 0xd6c00c41458f36) (w 0x8cc11f80270106 0x28401d80350052 0x153c04387930f3a 0x16043d340198926))) (q (q (w 0x16043b940278fca 0x51401380190ef2 0x1c2278203001a 0x240c0f187788033) (w 0x22444ad83130806 0x1ab4359867710c2 0x8e409e88ed010e 0x6403d80cf0256)) (q (w 0x143b38007037e 0x4c01280c50046 0x16043d040198246 0x43c50c4027837e) (w 0x153c0ec81e10322 0x1f7a01ac6770142 0x1d9c0028019004e 0x48c0098025018a)))) (q (q (q (w 0x1fdc16d80708033 0x1e62013c7f90faa 0x150a01dc793026e 0x1c60658a9b07f6) (w 0x1c43bf88110ef1 0x73400681450076 0x55420f857b037e 0x9e0038539004e)) (q (w 0xe243c388ad1501 0x6fc15781cd0f42 0x107c050880d0af6 0x9c3ff87df0a72) (w 0x3143b381230032 0x940118013000a 0x8e29b894e8033 0x1e743d380d108d9))) (q (q (w 0x4c17b844b037e 0x4c29c80231252 0x12e418a86e4804b 0x4c0128054804f) (w 0x16640988034804b 0x17c432086370c7a 0x2940ad83890e52 0x14ec3c980a111e6)) (q (w 0x1e9c3cc844b0922 0x340df879b0f3a 0x14e400381f503b2 0x9402a85370ece) (w 0x842012c013000a 0x8ec267813b045a 0x9c36740358142 0xd64051884703f2)))))) (q (q (q (q (q (w 0x4b430c85990ce2 0x3a40ad86410c7a 0x1e644798491122e 0x28408581c9006a) (w 0x6fc3cd89390f26 0xbd429d80070046 0x172c00e8796804f 0xe3c0128027037e)) (q (w 0x640098007000a 0x1de4112878a8033 0x1f541fc8284803b 0x23b435688610b02) (w 0x166454040258472 0xe2410186410f1a 0x943f280a10d56 0x47c29d85370ece))) (q (q (w 0x6400980050a72 0x1f64554881c804b 0xd608f8018804f 0x19042cc8a810ec1) (w 0x4d43ea87f700fa 0x14e429d85370ece 0x9400c8005006a 0x1ab423340058026)) (q (w 0x19c0d884df08ae 0xa6411680b50296 0x97c08e86d70396 0x1f8420580bd0d46) (w 0x1fc44d4881b066e 0x1bdc196882f000a 0x20d4452883307c2 0x1732009c0050fe2)))) (q (q (q (w 0x178c30b88691626 0x136c4bc83b90822 0x206c12884e10592 0x2f40ec88250f8e) (w 0x274200cc0050fe2 0x15e42f184c1065e 0xf5c1f38869005a 0x9040ec854f0132)) (q (w 0x1ab404e88bc804b 0xa6411687d10066 0x2f42a786a304be 0x1a2c38640338976) (w 0x24b449f86191082 0x1fc405e86d71662 0x2a2201ac4bb000a 0x178c30b81a5008e))) (q (q (w 0x22f40d0826b0d5a 0x173420783bb0d46 0xd6c18382b30082 0x7642a786d7006a) (w 0x143f88025017a 0x6423287c7104a 0x1fc4598873d0976 0xd9c03a4035800a)) (q (w 0x26c0198403088a 0x20bc01b88330fe2 0x25a401a81cb000a 0x642328545101e) (w 0x1bdc1e783b106f6 0x200401b8833004a 0x1fc441788350026 0x663e38825000a))))) (q (q (q (q (w 0x17ac0d2805f09b9 0x9ac4c386b70d8a 0x6b405083e304da 0x20943e385450fc2) (w 0xdc419854f105e 0x2f40ec88351002 0x2532019c0050fe2 0x21434b80a901be)) (q (w 0x72c38b83cd0077 0x1bdc1e7837b006a 0x200401b8833004a 0x209400287f1105e) (w 0x964b4880f0f8e 0x1a4435f86b7067d 0xf5404b898705c6 0x1f8405082af07c6))) (q (q (w 0x203c4b484bb004a 0x1f1c05e80190066 0x20bc00287f1104a 0x200401b88330a9e) (w 0xcb441a87a30026 0x71c58940138f46 0x202a00cc30b0606 0x226a012c2cf0822)) (q (w 0x20ca019ca9d0be6 0xd600287f1114a 0xee408b8b530b99 0x136c40080190806) (w 0x94427089a90592 0xf3c41287c71036 0x173200cc0050fe2 0x2c41434037822e)))) (q (q (q (w 0xdc17f83e70dee 0x1f1c1dc840b1002 0x1fc441a83cf104a 0x47c01b4041800a) (w 0x1e403b807e806f 0x97c59c833b1236 0x218408d883b0dae 0x1ab434f8635050e)) (q (w 0xf9c50e88010dee 0xf3c17f830b07be 0x1fc43f687890a9e 0x5742424055800a) (w 0xb0c26f809b0076 0x46c1ca888f0dae 0x1f44356884910c2 0x20bc0a68545101e))) (q (q (w 0x1bdc41a87ed0f12 0xf4c1eb83bb1002 0x10402a8037076e 0xf3c41287c70fc2) (w 0x6400287f10472 0x20bc41a8013006a 0x1ef4029869e8033 0x46c40086f70dae)) (q (w 0xdec55482f90762 0x20d42a783cf0032 0x4c01a80050fe2 0xbc29986508033) (w 0xd3419a839b072a 0x143f887c7058a 0x2144464839d1366 0x223c35f86c10d86)))))))) (q (q (q (q (q (w 0x6427384110636 0x4c01a82390a9e 0x20d441788250f8e 0x9ba009c0050fe2) (w 0x28c404e8a41021e 0x175c301819d1076 0x4841ad82e48033 0x21a4010829b0902)) (q (w 0x2a7413681fd0002 0x8343c481d9017a 0x16642d485f90f46 0x171435988cf0d72) (w 0x175c2db86270c26 0x1ab419788250f8e 0x143f8882f106a 0xe4c06a400186f6))) (q (q (w 0x134023841d0b1a 0x143f887c700e6 0x1acc46786b90b52 0x1e2401681208043) (w 0x1e8c00c8021041a 0x218442486b90b32 0xbbc35b865f0fba 0x20943e385d70b6e)) (q (w 0x4c2b286ad065e 0x143f888350a9e 0xd441784bb092a 0x1adc32f87dd0002) (w 0x20d401a854f0aca 0x143f8882f0026 0x1e2405e83c28003 0x20d43f88499041a)))) (q (q (q (w 0x1e242c780288033 0x1240dd820d0bb6 0x26f451b82eb02ee 0x1254156830f132a) (w 0x425f83530782 0x1ab443087a30f8e 0x1ad412a86b3119e 0xd42a785650d6e)) (q (w 0x64178013106a 0x224400089070fc1 0x143f885650d66 0x20d401a854f0026) (w 0x274427480328003 0x8fc1198411150a 0x1aa4465888e8043 0x9b402584e70062))) (q (q (w 0x6412385a113a2 0x8343c480bd0042 0x20bc3f888250f8e 0x206c3d188350a9e) (w 0xd4407823f000a 0x95434a40198002 0x1ab435a8861065e 0x6424a84bb12e6)) (q (w 0x4c3f888250f8e 0x1441a854f105e 0xd4000823f0466 0x265451b8b7c8033) (w 0x203c4b482ad137a 0x218446782550a8a 0x158435686b30d6a 0x209400c84bf06a6))))) (q (q (q (w 0x20d42a7882f0026 0xd4000823f0466 0xcbc37c832c8033 0x217c49a86370172) (w 0x643f080a106e2 0x1fc43e380010466 0x153c4178013000a 0x63d18835006a)) (q (w 0xc06b812f15ed 0x9bc59386010b56 0x67411180bd0176 0xf1458389e11076) (w 0x1ab42cc884910c2 0x153c41287c70d72 0x143f88377081e 0x191455980308007))) (q (q (w 0x2f41238b0704da 0xddc207854f03b2 0xc4fc8565065a 0x153c4178013104a) (w 0x441a87a3006a 0x25e2000c0050fe2 0x153c2b286ad087a 0xb24232825109c2)) (w 0x1c0050fe2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9372063014100281065525),(1,5030515464948785389671321981911093),(2,1761333),(3,2040039),(4,67103242125832373004279940),(5,14631420108),(6,1491011),(7,1085487367500996744),(8,6937277359283837889623230068875286),(9,1144050660900839477),(10,9408920468511134417086),(11,72845639868081053252067381),(13,11364455386441161293829),(14,76170591731929840808804405),(15,19084645202558091937032809702182296596117043652447142964142084),(16,1416267480067650649834985084687460047216107573),(17,16711123008),(18,38387896287281850008354895),(19,76170813092814747005886517),(20,37783433282875301598502932),(22,4612235516959246426141),(24,14610384314609596538926),(26,16644014133),(28,12953460911),(29,5030631860934592340789880480309393),(30,436896998315450421),(31,12483674284),(33,127008022601863),(37,153935184838661),(39,9731907719),(40,9731907717),(43,114360820310149),(46,343044673555770017023979370239469800292485),(48,66196547806157397262729348),(50,594277112988789783760586473607),(53,9408839363030877872269),(54,9150539892406591430709),(55,1581108),(67,38388006967746290789048373),(68,1270064574820999191),(69,126033542186047456325828627),(71,118208037281844),(74,16644177949),(77,123709823770769),(79,9408839363030676545588),(83,86321663205428),(85,86321663090740),(86,103915527053364),(87,117108525670452),(90,106115557081245),(91,12618689956779578343446),(95,1044962114592628775),(96,140202632134828),(99,1148550411634352305),(101,2535581006038571652195110644785172),(108,312047864807224770123569977191680805879127891995934736),(110,1148513574035103796),(112,8191178623127905345686),(115,38387564205356126589952055),(117,15237582629110666403887),(120,16979255381),(121,136905304703040),(123,463926292795531286),(126,631422266376491898638158921885),(128,68007870329103000978653317),(129,136349240926345),(130,8191178622027387027601),(132,623994626140793147029368316061),(135,1387177408666705940),(137,77077138351537698848776244),(138,1499188),(146,9408924972111030304961),(147,3837386685926659776550),(148,218259904036963),(153,9150670540783029035017),(156,11611185204),(163,32038674285319895036256262),(164,11879686289),(167,140203236122769),(168,1148554810285105371),(169,881516070503235683983752314957),(172,1368201),(179,1806001728584532012),(180,517249969381991904215428989827118587543589),(183,1135011021691519029),(186,5111761500255376765756093939089548),(194,1711436583985127484),(195,70126220897272134661693519),(196,138554371768461),(205,17114341471),(207,15385134050510213914643),(208,28412966863738020437475350),(209,76774980764688875527520398),(210,114859316620756203868667949),(211,115465033918169381509677135),(213,4685968444562810036279),(215,131957436235919),(218,21103786612797840941451959652892287038),(219,7464689339364227666481515552194605),(223,2040001),(224,11879702673),(226,1085481871150817416),(228,16174686381),(229,12953460881),(232,16174817457),(233,16174686353),(234,9798992004),(235,7464694291124163338986240199745558),(237,96766755176583),(242,14020088513050473570349),(243,1085491214986346632),(244,8892344039765556920453),(245,123709689569425),(253,1135034113918247005),(257,2039991),(258,11437445230550092996630),(259,1148550411231920273),(260,136903559659574),(262,1581239),(265,15385156547615750807578),(267,314473646385435442613838282814),(268,16175145191),(269,6936846556150277352340245331492868),(275,623988277804234892915739033653),(286,114860939934234693262360653),(291,38387896201690914952224790),(296,136354877808745),(298,3481969),(299,139100905775156),(300,77077913344508114606178461),(301,9298023808194401632309),(306,1744948),(308,115464222261430136812830767),(319,936843840786145416),(322,136903425425462),(323,1117016417411662028),(325,38388006967746293205090369),(326,38085258954455229361668140),(329,96216999362696),(330,15033663553),(331,15033565249),(335,7221384604042931439805398318759940),(336,8376949636931804880066890956980228),(337,1148550411634614465),(339,66498779238543056218144881),(346,37783433377473435775156301),(348,11953940565911115702276),(351,4611924736697375571976),(352,1876020),(360,468430991934283783),(375,15053020595190753755202),(378,16712081641),(379,16710942784),(382,876646),(386,153935319040007),(388,8302034751048126169245),(390,38387896246749454301323311),(395,1878101107352944693),(397,420610109544294034534921802653665629536309),(399,14093884498192760496175),(402,594277717488728213050742702213),(406,16644579382),(407,1860056472676393039),(408,136905304703030),(409,1842030525603495980),(413,131951194415241),(417,2029367048981616689160),(418,15385147558008279416877),(423,136903559970902),(426,139102919516317),(430,2271892347914856037619194541916176),(441,4612194981816908029997),(447,1544791852162007047),(448,8855509139100794405047),(450,277332120254960645426268094510),(451,945896811412547764048678862926),(460,9408924968811823866001),(471,15385147566805177770004),(480,16644743268),(481,1022608598670229526448183894038),(483,8322211925),(485,140202833838288),(486,15101288605),(501,1117016417478811854),(506,3210116313280856645670),(524,1085493419378843841),(526,12102181084233475096646),(532,93394131737687874129592340),(534,140202498285725),(538,17114710223),(542,136352394567703),(550,37782141979267693317365780),(552,391859901187940405),(553,8681183309035657821827841908973588),(554,13577312604388730921039),(557,37783433336941040000999469),(559,15237402456538739040278),(560,1148539962515472529),(572,13208364209916567281702),(574,11363757335096324431892),(575,2213847999418082689032),(577,8117414155483543019572),(581,2832537684887026036148549582500617108382253109),(587,2292174755704676234238833057022001),(603,314474553079768606944965091376),(620,1135039063399366828),(621,572019281996005463),(629,38387232159456451411697686),(631,122060489269405),(642,1080995317645164718),(654,1540282755446136839),(670,2039860),(673,1080987620459790493),(677,2064508),(698,8195039304452853096163089016373292),(700,3210012724991399206932),(704,563000536660975669),(707,1787965337157812228),(709,1823994134176776196),(710,1842008535035191302),(711,1769950940997263366),(712,15385147558008749203476),(716,3547445),(717,3800443658184345960468),(723,3514649),(724,3547417),(728,3350811),(742,2150173130585465956269840052797468),(743,1783483730447679532),(745,1819512527466643500),(746,1148541612990840974),(750,3837359664329499262984),(764,3547447),(765,14942340130748496445506),(775,3547457),(776,4686036006804833140821),(781,3800421137435417001991),(782,3481929),(786,15053034108739421585474),(788,1878068121400131634),(790,13208440776058034995287),(794,117110270566547),(799,140204377038944),(803,2072790),(823,3449189),(827,3383655),(830,3481959),(834,38388006967746293205229633),(836,115465033918153988346748983),(843,136354073264332),(847,136354543165644),(848,1117016417478754461),(852,14648255077280829849604),(883,8892253978219175354504),(884,16644833345),(898,123159530078273),(906,13134644792563942072388),(910,14021056788619625930829),(912,15384967400829514850324),(915,139104865665236),(939,123157516656694),(947,138555176222816),(951,140203907670241),(954,106114683756605),(955,64685353331873199203819573),(989,140200686092464),(991,1878056575655444533),(999,8302034751047588880529),(1000,14020097521898996146236),(1014,4686035996358532931639),(1032,4612194980716322758709),(1044,38388006954214600514904086),(1046,1720444884026400827),(1052,1540287703718486098),(1053,1720444885033271358),(1054,1540282755446382614),(1056,3416421),(1059,1387155418501275701),(1060,3383639),(1061,2810185),(1063,3383607),(1064,3416445),(1068,563000536660934709),(1070,1396149973036736534),(1072,3383679),(1075,314474553079800153585719410768),(1077,16644177985),(1086,3800421139085556629524),(1090,17114579137),(1092,38386604889075008240279605),(1095,1720444885033402462),(1100,3416373),(1101,1720444885033402430),(1106,2072663),(1107,1540298698364862486),(1109,262470492037476332793191841836),(1113,14020088513050138288205),(1116,140201759989950),(1117,314474553079809160784839688240),(1121,3121463),(1130,1387141674270367780),(1134,3800443658184346230804),(1138,3121495),(1139,3514711),(1142,1711437685778513980),(1144,11437553318590417354774),(1147,136901411995702),(1157,3468379737511575330854),(1166,4686035998007800348727),(1176,12101573076292473503812),(1177,940937797626638517488289628182),(1195,3210116313280722427957),(1196,26297162157928486757777430),(1198,136903559659584),(1201,990909028627619987),(1203,7674638263315883761806),(1204,136355549839465),(1206,140203706269883),(1212,124825649627337670324174870),(1214,936845491261546632),(1219,1932092074602184724),(1230,136353871487108),(1241,14020088513050473963580),(1242,11437553330685716389941),(1244,1035945576267300947),(1245,1080981565830127687),(1247,16644571233),(1255,140202833805520),(1263,1531279404482338836),(1270,1711436584253612092),(1277,1720444882952609847),(1282,38385793119740276307787798),(1288,13134644787616005505101),(1292,421967749342159459622661963987299036446724),(1295,1585329197751713884),(1300,1540298698834763798),(1301,1860038328989499447),(1302,309519165997544756919495245870),(1304,6936846556150277352341345514569732),(1305,139653010145345),(1309,136901412159542),(1311,1540278906820018231),(1312,1387141674270367764),(1313,311992929976338370547801489474),(1316,1540287703248683030),(1317,4686022490505305563183),(1323,140203907596463),(1324,1085491220154384529),(1329,140203706294462),(1330,140203907473601),(1340,1085491220154261661),(1341,17114603713),(1343,15237506058024617959431),(1344,11363757346092111814709),(1345,1720444884026613847),(1346,2576128491667288936085707345477676),(1348,32040297616812779986280454),(1358,1396163717401862197),(1360,14093884498193834369086),(1363,13208364209916567281715),(1364,563003285440045109),(1365,1860038328989442086),(1371,1013431976244936861),(1381,14020088513049668362285),(1384,14093884496544365289527),(1385,2535563671855448907461402672087084),(1386,136349911261205),(1387,11363649248705133256724),(1388,227056332455986),(1406,421971072473048146018559333621012361478166),(1416,1842018981268070406),(1417,1477237858623922246),(1420,67133762608537995128238390456628027445),(1423,153940821983252),(1430,136351724003460),(1432,16644177929),(1433,1878069771338743868),(1436,1117016417277452433),(1438,16644276289),(1441,16644178017),(1448,1013431426018943123),(1451,140202431127709),(1452,51177813418727112107920468847133605894),(1453,21104029996757999467943174895263260718),(1460,1720506464261365885),(1461,2211045119104011747347490360803356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x84516835310cd 0x1044207854f1496 0x944001832d0466 0x1fc441287c709b6) (w 0x423287a3000a 0x20bc41a80350026 0x2adc27781ea8003 0x200403681170dee)) (q (w 0xe08d86d7023e 0x151404e8ad7101d 0x98c51885fb0aea 0x100c34f883b05fe) (w 0x166441287c70006 0xcbc03688611092 0x1ae408f88010d5a 0x1fc411c882f11da))) (q (q (w 0xe02001c835000a 0xe5426f82c30a8a 0xc20783771506 0x1ab4430884900da) (w 0x1ae42fc89b50f12 0x1fc441a823911da 0x6dc0a34003800a 0x20b453f84790a62)) (q (w 0x94440d84e10c5a 0x166441788250006 0x9a435a82550cee 0x26d430786ad10c2) (w 0x4c47686b90bf2 0x441a80350472 0x42000c0050fe2 0x2aac12a85a703ae)))) (q (q (q (w 0x17a42f5884f1092 0x2f452085790bc6 0x147442589308007 0x34c2ee40118596) (w 0xaa4008858d05de 0x2f40018091071a 0x15144b4401186ae 0x10dc1d980110027)) (q (w 0xf3c41788250f8e 0x4600287f10f12 0x26400183490795 0x143f887890f8e) (w 0xc1bf858c8033 0xb141a686550736 0x1f1c00c85cd07d2 0x1e2405e83cf104a))) (q (q (w 0xe40080050fe2 0x441780110026 0x239c514401186f6 0x2a7435685f70ac6) (w 0x200400a825f1456 0x4417f830b07be 0xd43d180010336 0x1fc43c480bd1036)) (q (w 0x76457e4011800a 0x66c3d14013817a 0x6c10d40198002 0x17dc44c85a711ce) (w 0xbe00980218be2 0x8fc05e81d907be 0x2f40ec802e8067 0xbfc13d8014805f))))) (q (q (q (q (w 0x640198801005e 0x1f1c3c48011047e 0x42b687f1104a 0x206c01a80050f46) (w 0x5610687a28023 0x26cc1e040118022 0x6cc24a8512805f 0xc414c828d0252)) (q (w 0xbc11682330abe 0x2a740f2825f032a 0x17e4428862904aa 0xe5c32686450c92) (w 0x1e240ec80bd0342 0x20bc00287f1104a 0xee41dd820d0ada 0x1e8c00882ed0aa2))) (q (q (w 0x2002008c001006a 0x1e8c00881fb14f6 0x440d80350ab2 0xa43228a288023) (w 0xa7a017c0bd0b22 0x1ab435988490cde 0x151440784bb0ad2 0x2214201802f013a)) (q (w 0x1e8c000882f104a 0x1e2405e8011006a 0x1f82017c0050fe2 0x4401a802f10b2) (w 0x198c2fc8012805f 0x109c0004031847e 0xc450f8801110a 0x15b441788250032)))) (q (q (q (w 0x1e2400887a30002 0xd401780050fe2 0x229a008c7a3041a 0x2f4014845311ce) (w 0x12fc59986188033 0x163406982ef05d2 0xb2441287c70032 0x124c00287f105a2)) (q (w 0x239c499402f86ae 0x28b42f885f710a2 0xbc119823f0026 0x1f1c20284090872) (w 0x49c0a180bd104a 0x124c00287f10592 0x76c07a816e8027 0x2340668299083a))) (q (q (w 0x175408880390c2e 0x137c0d7850512f2 0x9ec1e58a631172 0xb2423280350ab2) (w 0x1e2405e882f0926 0x200400287f10022 0xf3c017c7a30002 0x443c480130806)) (q (w 0x20bc000856d006a 0x641fb8ad48063 0x1fc41648825005e 0x4c4008403000a) (w 0x15b401a80110f12 0x66018882f0002 0x90437b83f7005d 0x100c00988010032)))))) (q (q (q (q (q (w 0x20bc01a80010ada 0x114a009c7890022 0xb241ab82e901a6 0xef400140198926) (w 0x2d642b485631626 0xa641168a410126 0x107412f81cb0032 0x1664428861d153a)) (q (w 0x191432488e70bf2 0x1f1c00980b70c9a 0x1e8c000856d104a 0x2f40ec82c9006a) (w 0x1e2400287f105a2 0xdec41780110926 0x157c22a8ad28007 0x166c34c8233047e))) (q (q (w 0x1f84050898712ae 0x2f409381430006 0xd441287c70f12 0x124c00287f10592) (w 0xe00a882f0022 0xe2c1904011823e 0xec0a4822709b2 0xfdc34b805b0a8a)) (q (w 0x60c4b3401383d6 0xd1c16b82a704b6 0x4c27e806912da 0x46c36b81eb0612) (w 0xfdc213881b105e 0x2cf41448b571002 0xc45280110002 0x191a00ac0050fe2)))) (q (q (q (w 0x23945244019800a 0x2c4a017c37713da 0x163c06583af0c32 0x10545218657097e) (w 0xb4411c80bd005e 0x2c4c15c402f8592 0xd141b982e70c2a 0xa3c00f80d30b1a)) (q (w 0x2a740258a4111aa 0x1664428861d04aa 0x191432485f90b52 0xc8c01780b70c9a) (w 0x1b5c0f584410026 0x20943e382c90236 0xb4405e81d906f6 0xfdc417846504a2))) (q (q (w 0x1e2414488330472 0x2d5c40080050fe2 0x64213856d167a 0x20040008003002a) (w 0x4431f40138022 0x2ce2009c0010026 0x46c22086d7085a 0x421383cf0762)) (q (w 0xc2c083e50dee 0x1fc400987e1078e 0x60088801000a 0xb3c4248a431079) (w 0x8e454089570bc6 0x67c50c4003878e 0x27ec0d2801b08de 0x21442a781d903fa))))) (q (q (q (q (w 0x1b1418f832d111e 0x239c2fc85a90b32 0x102c05b864d0c8a 0x20cc3d188250f8e) (w 0x143f8881b0a82 0xdac04d848a8023 0x12e4598825f079e 0xb415f85790052)) (q (w 0x153c37b80990482 0x7440ec8833106a 0x4e00080050fe2 0x226422f87751481) (w 0x5606a85a30b42 0x6e178835f050d 0x12442fc845b1431 0x203c326826b0896))) (q (q (w 0x100c20c80b7048e 0x20943e38445050e 0x153c52581d90002 0xa6049809d000a) (w 0xd9434f84ef0d2d 0xb2459880150052 0x6c00287f103a2 0x52018c00107ee)) (q (w 0xdac14380290266 0x74400983f70062 0x143f8881b0592 0xcb400088351066) (w 0x15043d180111002 0x1a7c52c4011906a 0x81a009cb310266 0x25408c880107d6)))) (q (q (q (w 0x5c5a140298002 0x5453180911002 0x1a5c05a813309f6 0xa437b8b570f76) (w 0x143f882c903a2 0xcb413d800114ca 0x463d1881b0022 0x7f40d083770041)) (q (w 0x8f418281a51512 0x1ab42d085e30cb6 0x76423282190786 0x9ac136840b0a9e) (w 0x8640c34021923a 0x242c1c3888f027e 0x239c01582cb0d8a 0xccc35485870d1a))) (q (q (w 0x1ab42f181a50b9e 0x8404e80930542 0x102c48e826d04d6 0x764232850b0a9e) (w 0x1eec10c80fc8043 0x8441a8125018e 0x1f1c3c481190dee 0x22944198001104a)) (q (w 0x4410680050fe2 0xdac29340218f46 0xafc0168b310972 0x2a22014c1d90002) (w 0x2144075810f034a 0xb2c2d185a11132 0x4c00a834301aa 0x209401486f707ee))))))) (q (q (q (q (q (q (w 0x1e240ec80050fe2 0x86400081d10a9e 0x1fc4452883308ca 0x172009c0050002) (w 0x5610c81d10a8a 0x29e452c80610d2d 0x3fa00dc3f70036 0xd9408485270312)) (q (w 0x5400d869f0a8a 0x24404c86f707ee 0x74400287f1114a 0x20d200ac0010432) (w 0x400a82a30026 0x440108801041a 0x7443ba40118f46 0x17dc2f58a9d108e))) (q (q (w 0x1e8c0008789130e 0x83400287f10142 0x10f43d180110fc2 0x4600287f10f46) (w 0x42009c103001d 0x2cf400840158dd2 0xfdc5ab82588037 0x71459680e08043)) (q (w 0x69406c402984fe 0x64c44c88510126 0x281441485f10af2 0x76405e89b504ce) (w 0x4a015c54f0472 0x2843f0863509de 0x9a419940138002 0x1834087862502fa)))) (q (q (q (w 0x22642c883af10c2 0x11fc2d185a10b4e 0x1102016c23901aa 0x1a40048b510762) (w 0x9fc4b380570206 0xb40598009820a 0x104401587890026 0x1fc441287c7081e)) (q (w 0x100c01a80050a16 0x541b5801b01da 0x4408d86d703a6 0x2adc1d840138002) (w 0xa2016c36b139e 0xac022878903d2 0xb441a840f0026 0x209408d86d706d6))) (q (q (w 0x428580050fe2 0x100c01a80150022 0x158a009c01b01da 0xa62a788ed16d6) (w 0x7a2016c02d10d5 0xc60618b2d0206 0x1efc0f9817d02d1 0x226442883af0e42)) (q (w 0xe1444740338472 0x1afc1348839034e 0xca01bc6090c8a 0xdc41ea80370122) (w 0x18d407c87e100da 0x1b9c0408103020e 0x1a7c35082ff00b6 0x74c0188009084a))))) (q (q (q (q (w 0x1e2408d86d706d6 0x1fc43e3854f0fda 0x8e400280010a16 0x6c0098011006a) (w 0x109c0164009802a 0x40028009106a 0x600d80150022 0x22c07783bf01b5)) (q (w 0x174c2d7858b06f2 0x230c478400982ce 0x6142fd40118fa2 0x18f43618b190e3a) (w 0x4e11c860b0d6a 0x39a00ac1bf0001 0x144ae401b8926 0x1154455402d8002))) (q (q (w 0x8cc11f81430d32 0x261c1f183d50abe 0x2f446e895712b2 0x124c164837103b2) (w 0x10dc32387668063 0xe60f583ca806b 0x1d9a011c0230001 0x8c0008019023e)) (q (w 0xee29d80008047 0x185c23e80d305d1 0xd3427189790bc6 0xb2404380bd005e) (w 0xd4c15c402f8926 0xba4173861506e6 0xa3c069858d003e 0x2174025847d11aa)))) (q (q (q (w 0x1664428861d04aa 0x191432485f90b52 0x2f4168839b0c9a 0x7e24982c90472) (w 0x1fb4207811b0055 0x1e5c01e87928057 0x410188f7037e 0x1f9a01ec02d0076)) (q (w 0x9c3fc40418eee 0x255c101801c804f 0x8e4164811f0faa 0x40038559004e) (w 0x8c01d803d0082 0x543c9401d800a 0xc5c018403d8076 0x7d451f800d0c8a))) (q (q (w 0xc605082c906e2 0xb400082f711ee 0x41018023007a 0x1fa429c8000808b) (w 0x1f4c01180451022 0x7a023c0050076 0x1ea43ed8437005e 0x414280070fb2)) (q (w 0x8c022801d0076 0x11343c0401f808e 0xbe00382030142 0x124c0f6867d154d) (w 0x943c1831b0026 0x8e4043854f09c2 0x1b32009c00d06e2 0x1e3408d81510072)))))) (q (q (q (q (q (w 0xf3c05080130062 0x7c01782030b02 0x8c022801d0002 0x2b640014013808e) (w 0x2a0405e800d0bc6 0xf8c1b881f503b2 0xcc2001c58107aa 0x1c40c89bb12ae)) (q (w 0xec3ef80f30472 0x4c01180050fde 0xec3e940138002 0x2da4292401d800a) (w 0x1b4c1b581d314b2 0xcc1e786bf0236 0x284285854f0b02 0xdec016804105ea))) (q (q (w 0x4c0008005069e 0x12e4214401f803a 0xdac1038527079e 0x295c06086d30392) (w 0x28454084270236 0xb4020823905ea 0x74009834f06f6 0x400f80050fea)) (q (w 0x1600080050412 0x8cc11f81430011 0x255c4ac86450562 0xb2446e8a4910fa) (w 0x186c05e80a1078e 0x1e6c3c7837103b2 0x1dcc3ce8001000e 0x80c01e8015000a)))) (q (q (q (w 0xec3ea40098002 0x17e447386c70d12 0x1400489b50bee 0x47c2a08766802b) (w 0x2200ec0010012 0x14dc3f1401f823e 0x3a00ec001003a 0xa5c2d38b57163e)) (q (w 0x2f423e85eb052a 0x13e41b185248047 0x2d5c0e980170016 0x26400f86ed052e) (w 0xbd451980230122 0x2400080050026 0x54004801d0e0a 0x2a00ac0090eae))) (q (q (w 0x74c1cc852509f2 0x5e2138a7906d6 0x1bac3f2811b0da2 0xec3ed81170056) (w 0xbd428580190ece 0x10dc00080090026 0x451d8005002a 0xa00ac0010406)) (q (w 0x9c3fd81170056 0xdec009850b0efa 0x241e38aa901e2 0xe0008007000a) (w 0x661e382391111 0x46c2018a590d99 0xf5400c8033006e 0x153c2c083cf07c6))))) (q (q (q (q (w 0x2841b880130a16 0x2400283c70472 0x6600a8003001a 0x46c37180170d99) (w 0x64228878d022e 0x4c17a80050006 0x80c00a80090002 0x7044be40018002)) (q (w 0x1621380208007 0x452004c00100dd 0x429e40138002 0x403789bf002b) (w 0x660008264802f 0xa00ec0010581 0xfdc04f81130676 0x7ac0008427015e))) (q (q (w 0x7e00487a28007 0x2ba010c4f90869 0x412b40238002 0x9e00080ac804b) (w 0x372015c001011d 0x4053402d8002 0xc600080aa805f 0x4e2019c0010905)) (q (w 0x5440040018002 0xc40ea4017802e 0xde00a87a28063 0x7a201cc015105d) (w 0x18c0d1403b80a2 0x16c404488f0807b 0xbbc0ef82310426 0x1d9c41940419156)))) (q (q (q (w 0x1b5c1b08542808b 0x46c20184470886 0xec42858b3d0fda 0x11e3f887270a96) (w 0x1ac13f82930059 0x1182024c33b03d6 0x9fc4ce802d0202 0x107c19d81eb0092)) (q (w 0x142c43583cd0056 0x32401e80648093 0xff40f5803303aa 0xac19d8355004a) (w 0x38c00740258842 0x324031804f021a 0xbe0178030801f 0xc600e8015101d))) (q (q (w 0x3e01d800f03a9 0x3ea019c0150fe1 0x9c01f800b01ca 0x16429084f709ea) (w 0x8640f386e70312 0xee00e81d306d6 0x21ac0158421001d 0x5400f8b3d002e)) (q (w 0xf626188b2801f 0x3e01c800f0065 0x19ac0148a1116b5 0xb24207845f0d5a) (w 0x2cf407687ed09d6 0x5c21b844b061a 0x3c05e87c7104a 0xdec018854f04ce)))))))) (q (q (q (q (q (w 0x258c081803a8067 0xa408d822d0dae 0x1f1c41284370d5a 0xfdc076837b1066) (w 0x226a011c0170046 0x218422f81ff017e 0x8c59e4029909e 0x1fb4208840f0052)) (q (w 0xcc40d82190047 0x191c4198267017a 0x243d1800f071e 0x226a019c0130f12) (w 0x218422f81ff08e2 0x46c0de4039909e 0x2d6c2fd82910bbe 0x18dc3358acb02a6))) (q (q (w 0xc3401c86070d5a 0x99c05e80310896 0x103c20883710a9e 0x79a01dc00f0fda) (w 0x74c0ac85210312 0xb0c36b848506d6 0xe140cc83f50236 0x103c208889b09be)) (q (w 0xa4356803d0fda 0x1f1c01d881b0432 0x1e2405e8267104a 0x1e8c01987e10026) (w 0x191c419854f0012 0xc400b800f071e 0x2c444ef403f803a 0x17e40ff80410282)))) (q (q (q (w 0xbbc01f86c70d7e 0x1ab431b8acb007a 0xec40d82190052 0x45c3f68411081e) (w 0x1f1c41280330fc2 0xc42a78267017a 0x3c1c786471066 0x4c3c480090f46)) (q (w 0xee24880308067 0x2f401d80231035 0xe3c323883304ce 0x1e2400487a3001e) (w 0x8e019848d0026 0xee235846907e9 0x1b1c54285f90409 0xf401d8ad10356))) (q (q (w 0x112c01c86ad1596 0xc42a78267017a 0xe600787ed06e2 0x2c441ae82cb05c9) (w 0xabc4ef811b01a6 0x185c31b803d05de 0xe440d80290d5a 0x1f843f68411081e)) (q (w 0x153c019848d0046 0x2f413386471066 0x4c00487890f46 0xe3c0188017086e) (w 0x543e38825001e 0x1c52007c015105e 0x85c35f82df1082 0x2cf2011c28b1542))))) (q (q (q (q (w 0x15b408d86d7004a 0x10dc02282890a16 0xc92012c00f002e 0x111401781d506ce) (w 0x1084021802b0136 0x6d4308881b079e 0x2094285811b0dae 0x99c007880f0976)) (q (w 0x7400b80190fc2 0x340128789167a 0x1fca012c0150026 0x1fc2014c0250c8e) (w 0x123c011402b804a 0x12ec01580070fd6 0x1fa400780290a9e 0x1dec00e8267004a))) (q (q (w 0x2401b8013004a 0x24342800e8013 0x5c02387888047 0x640078009071e) (w 0xe3c01a8016804b 0x6c40340178012 0x740048007001e 0x13a424a88ba8037)) (q (w 0x3c1188b5b092e 0x104401182fd04ce 0xa600487ed081e 0x12dc00881df092d) (w 0xad4208840f0052 0xbf43ec89b90fda 0xe3c05e801b0046 0x153c003800f0012)))) (q (q (q (w 0x1dfc34287808023 0x34004800f0022 0x640128017000e 0x4c00a801f003a) (w 0x2600e880e800f 0xf3453c80210015 0x1fc4024882f083e 0x1c08f8801106a)) (q (w 0x14001400b967a 0x47c59e880116ae 0x46c36b8007106a 0x2f407b87e10007) (w 0x4c004800b0f12 0x143b7881a800b 0x1c08f8801106a 0x52402c81748013))) (q (w 0xb401387cf0002 0x46c36b814f0762 0x206c41a8009084e 0xe3c393811f1002) (w 0x1400181170dee 0x54003801d0016 0x15003e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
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
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1372 92),Z2375,Z3608⟩,⟨(R Z403 u80 80),(R u79 Z1596 79),(R (R Z2641 u113 113) u123 123),Z3792⟩,⟨(R u79 Z761 79),(R u37 Z1906 37),Z2851,Z3983⟩,⟨(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z3317,Z4058⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1449 21),(R u79 Z2415 79),Z3660⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1677 1) 37),Z2682,Z3840⟩,⟨(R u16 (R Z801 u15 15) 16),Z1957,Z2908,Z4004⟩,⟨(R u85 Z1156 85),(R Z2218 u105 105),Z3432,Z4075⟩⟩,⟨⟨(R u65 Z130 65),Z1519,(R Z2483 u80 80),Z3715⟩,⟨Z532,(R Z1761 u100 100),Z2768,Z3883⟩,⟨Z953,(R u101 Z1996 101),(R u122 (R u121 Z2978 121) 122),(R Z4024 u20 20)⟩,⟨Z1214,(R u37 Z2287 37),Z3495,Z4093⟩⟩,⟨⟨(R Z296 u69 69),Z1554,(R Z2567 u58 58),Z3763⟩,⟨(R u79 Z647 79),(R u36 Z1822 36),Z2811,Z3944⟩,⟨Z1038,Z2046,(R (R Z3179 u58 58) u64 64),Z4041⟩,⟨(R u57 Z1251 57),Z2345,Z3551,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1422 92),Z2387,Z3615⟩,⟨(R u1 Z417 1),Z1606,(R Z2645 u123 123),Z3821⟩,⟨(R u79 Z767 79),(R u37 Z1911 37),Z2858,Z3987⟩,⟨(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),Z3322,(R Z4062 u60 60)⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u85 Z1487 85),Z2420,Z3666⟩,⟨Z492,Z1712,(R Z2694 u100 100),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),(R u57 Z2923 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1168 85),Z2250,Z3439,Z4081⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1532,(R (R Z2487 u80 80) u128 128),Z3721⟩,⟨(R u79 Z556 79),(R u36 Z1773 36),Z2777,(R Z3900 u20 20)⟩,⟨(R Z959 u20 20),Z2011,(R u122 (R u121 Z2982 121) 122),(R Z4028 u20 20)⟩,⟨Z1220,(R u101 Z2311 101),Z3506,(R Z4098 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),Z1562,Z2600,Z3774⟩,⟨(R u79 Z660 79),(R (R u36 Z1843 36) u44 44),Z2815,Z3948⟩,⟨(R u85 Z1060 85),Z2053,(R (R Z3184 u58 58) u64 64),Z4045⟩,⟨Z1305,Z2351,Z3568,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1429 92),Z2399,Z3620⟩,⟨Z459,(R (R Z1628 u28 28) u64 64),(R u36 Z2650 36),Z3827⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1932 101),(R Z2880 u64 64),Z3992⟩,⟨(R u21 Z1131 21),Z2181,Z3331,Z4066⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1504,(R u79 Z2426 79),Z3680⟩,⟨(R Z509 u76 76),(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z901,(R u37 Z1972 37),(R u57 Z2927 57),Z4015⟩,⟨Z1180,(R (R Z2273 u76 76) u100 100),Z3449,Z4085⟩⟩,⟨⟨Z179,Z1541,Z2548,Z3742⟩,⟨(R u16 (R u12 Z570 12) 16),Z1785,Z2793,Z3907⟩,⟨Z983,(R u36 Z2022 36),(R u57 Z3111 57),(R Z4032 u20 20)⟩,⟨Z1225,Z2330,Z3522,Z4102⟩⟩,⟨⟨(R Z349 u69 69),(R Z1577 u15 15),Z2613,Z3780⟩,⟨(R u16 Z687 16),(R u101 Z1889 101),Z2832,Z3954⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64),Z4049⟩,⟨(R Z1313 u58 58),Z2362,Z3574,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,(R u92 Z1438 92),Z2411,Z3653⟩,⟨(R u12 Z471 12),(R (R Z1656 u80 80) u128 128),Z2675,Z3831⟩,⟨(R u16 (R u12 Z790 12) 16),(R u101 Z1936 101),(R Z2884 u64 64),Z3998⟩,⟨(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3339,Z4071⟩⟩,⟨⟨(R u65 Z126 65),Z1513,(R u16 Z2439 16),Z3708⟩,⟨(R u12 Z520 12),Z1737,Z2753,Z3879⟩,⟨Z920,(R u101 Z1986 101),(R u122 (R u121 Z2974 121) 122),(R Z4019 u20 20)⟩,⟨Z1202,(R u37 Z2278 37),Z3473,Z4089⟩⟩,⟨⟨Z287,Z1546,(R Z2562 u58 58),Z3756⟩,⟨(R (R Z640 u5 5) u15 15),Z1811,Z2801,Z3916⟩,⟨(R u92 Z1023 92),(R u36 Z2029 36),Z3158,Z4036⟩,⟨(R u57 Z1239 57),Z2340,Z3545,Z4117⟩⟩,⟨⟨Z389,Z1588,(R Z2619 u59 59),Z3786⟩,⟨(R Z719 u80 80),(R u101 Z1895 101),Z2840,Z3959⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4054⟩,⟨(R (R Z1363 u28 28) u59 59),Z2369,Z3579,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1373 92),Z2382,Z3610⟩,⟨(R Z404 u80 80),(R u79 Z1598 79),(R (R Z2642 u113 113) u123 123),Z3813⟩,⟨(R u79 Z762 79),(R u37 Z1907 37),Z2854,Z3984⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3318,Z4059⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4155,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1461 21),Z2416,Z3661⟩,⟨Z478,(R u37 (R u1 Z1678 1) 37),Z2684,Z3841⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R Z2909 u128 128),Z4007⟩,⟨(R u85 Z1157 85),(R (R Z2219 u105 105) u123 123),Z3433,(R Z4076 u60 60)⟩⟩,⟨⟨Z139,Z1524,(R (R Z2484 u80 80) u128 128),Z3716⟩,⟨(R u79 Z550 79),Z1765,Z2770,Z3884⟩,⟨Z954,(R u101 Z1997 101),(R u122 (R u121 Z2979 121) 122),(R Z4025 u20 20)⟩,⟨Z1216,(R u37 Z2291 37),Z3500,Z4095⟩⟩,⟨⟨(R u79 Z331 79),Z1557,(R Z2590 u113 113),Z3764⟩,⟨(R u79 Z648 79),(R (R u36 Z1839 36) u44 44),Z2812,Z3945⟩,⟨(R u21 Z1044 21),Z2047,(R (R Z3180 u58 58) u64 64),Z4042⟩,⟨Z1288,Z2346,Z3563,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1424 92),Z2388,Z3617⟩,⟨Z429,Z1608,(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1913 37),Z2859,Z3988⟩,⟨Z1128,Z2158,Z3325,Z4063⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R (R Z1496 u89 89) u125 125),(R u79 Z2421 79),Z3668⟩,⟨Z502,(R u36 Z1723 36),(R Z2699 u100 100),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R u57 Z2924 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1169 85),Z2252,Z3443,Z4082⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1536,(R u57 Z2490 57),Z3722⟩,⟨(R u79 Z557 79),(R u36 Z1774 36),Z2778,Z3901⟩,⟨Z969,(R u36 Z2016 36),(R u122 (R u92 Z3093 92) 122),(R Z4029 u20 20)⟩,⟨Z1221,(R u101 Z2317 101),Z3517,Z4099⟩⟩,⟨⟨(R u79 Z343 79),Z1566,Z2601,Z3775⟩,⟨(R Z669 u69 69),(R (R u36 Z1844 36) u44 44),Z2823,Z3950⟩,⟨(R u85 Z1062 85),Z2057,(R (R Z3208 u125 125) u128 128),Z4046⟩,⟨(R (R Z1310 u28 28) u58 58),Z2356,Z3569,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1431 92),(R Z2404 u15 15),Z3635⟩,⟨(R u12 Z462 12),(R u92 Z1633 92),(R u36 Z2653 36),Z3828⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1933 101),(R Z2881 u64 64),Z3995⟩,⟨(R u21 Z1133 21),Z2188,Z3333,Z4068⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1507,(R u79 Z2427 79),Z3684⟩,⟨Z512,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨Z903,(R u37 Z1974 37),(R u57 Z2928 57),Z4016⟩,⟨Z1182,(R (R Z2274 u76 76) u100 100),Z3456,Z4086⟩⟩,⟨⟨(R Z270 u5 5),Z1542,Z2554,Z3746⟩,⟨(R u16 (R u12 Z576 12) 16),Z1808,Z2794,Z3908⟩,⟨Z985,(R u36 Z2023 36),(R u57 Z3112 57),(R Z4033 u20 20)⟩,⟨Z1226,Z2332,Z3524,Z4114⟩⟩,⟨⟨Z353,(R u79 Z1582 79),(R Z2615 u59 59),Z3782⟩,⟨Z696,(R u101 Z1890 101),Z2837,Z3955⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64),Z4050⟩,⟨(R (R Z1314 u28 28) u58 58),Z2365,Z3575,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4151 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R Z1441 u76 76) 92),(R u79 Z2412 79),Z3654⟩,⟨(R u12 Z472 12),Z1659,Z2677,Z3832⟩,⟨(R u16 (R u12 Z794 12) 16),(R u101 Z1938 101),(R Z2885 u64 64),Z3999⟩,⟨(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3341,Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1515,(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨(R u12 Z521 12),Z1756,Z2764,Z3880⟩,⟨Z922,(R u101 Z1987 101),(R u122 (R u121 Z2975 121) 122),(R Z4020 u20 20)⟩,⟨(R Z1203 u20 20),(R u37 Z2281 37),Z3475,Z4090⟩⟩,⟨⟨Z288,Z1548,(R Z2563 u58 58),Z3758⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1813 u100 100),Z2802,Z3917⟩,⟨(R u92 Z1029 92),(R u36 Z2030 36),Z3166,Z4037⟩,⟨(R u57 Z1242 57),Z2341,Z3546,Z4118⟩⟩,⟨⟨(R Z400 u80 80),(R u79 Z1589 79),(R Z2620 u59 59),Z3787⟩,⟨(R Z720 u80 80),(R u101 Z1898 101),Z2841,Z3960⟩,⟨(R u21 Z1081 21),Z2117,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4055⟩,⟨(R (R Z1364 u28 28) u59 59),Z2370,Z3589,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1375 92),Z2383,Z3613⟩,⟨(R Z405 u80 80),(R u79 Z1599 79),(R Z2643 u113 113),Z3817⟩,⟨(R u79 Z764 79),(R u37 Z1908 37),Z2855,Z3985⟩,⟨(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3319,Z4060⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1470,(R u79 Z2417 79),Z3663⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),Z2686,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),(R Z2910 u128 128),Z4008⟩,⟨(R u85 Z1166 85),(R (R Z2220 u105 105) u123 123),Z3436,Z4077⟩⟩,⟨⟨Z141,Z1529,(R (R Z2485 u80 80) u128 128),Z3718⟩,⟨(R u79 Z551 79),(R u36 Z1770 36),Z2771,Z3885⟩,⟨Z956,(R u101 Z2000 101),(R u122 (R u121 Z2980 121) 122),(R Z4026 u20 20)⟩,⟨Z1218,Z2299,Z3501,Z4096⟩⟩,⟨⟨Z333,Z1558,Z2594,Z3769⟩,⟨Z654,(R (R u36 Z1840 36) u44 44),Z2813,Z3946⟩,⟨(R u21 Z1050 21),Z2051,(R (R Z3181 u58 58) u64 64),Z4043⟩,⟨Z1294,Z2348,Z3564,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1425 92),Z2390,Z3618⟩,⟨(R u65 Z443 65),(R u16 Z1609 16),Z2647,Z3825⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1915 37),Z2862,Z3989⟩,⟨Z1129,(R Z2165 u105 105),Z3327,Z4064⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1500,(R u79 Z2424 79),Z3670⟩,⟨Z503,(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z883,(R u37 Z1970 37),(R u57 Z2925 57),Z4013⟩,⟨(R u85 Z1170 85),Z2255,Z3445,Z4083⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1538,Z2511,Z3724⟩,⟨(R Z562 u76 76),(R u36 Z1775 36),Z2791,Z3902⟩,⟨Z971,(R u36 Z2017 36),(R u92 Z3098 92),(R Z4030 u20 20)⟩,⟨Z1222,(R (R Z2325 u105 105) u125 125),Z3519,Z4100⟩⟩,⟨⟨(R u79 Z344 79),Z1571,Z2604,Z3776⟩,⟨Z671,(R u37 Z1879 37),Z2824,Z3952⟩,⟨(R u85 Z1065 85),(R Z2058 u100 100),Z3211,(R Z4047 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2358,Z3570,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1433 92),(R Z2406 u15 15),Z3641⟩,⟨(R u12 Z463 12),(R u92 Z1637 92),(R u36 Z2659 36),Z3829⟩,⟨(R u16 (R u12 Z788 12) 16),(R u101 Z1934 101),Z2882,Z3996⟩,⟨(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),Z3335,Z4069⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1511,(R u79 Z2428 79),Z3689⟩,⟨(R u12 Z515 12),Z1729,(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨(R Z904 u20 20),Z1983,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4017 u20 20)⟩,⟨Z1191,(R (R Z2275 u76 76) u100 100),Z3470,Z4087⟩⟩,⟨⟨Z284,Z1543,Z2557,Z3749⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1809,Z2799,Z3909⟩,⟨Z988,Z2025,(R u57 Z3117 57),Z4034⟩,⟨Z1227,Z2335,Z3525,Z4115⟩⟩,⟨⟨Z359,Z1583,(R Z2616 u59 59),Z3783⟩,⟨Z705,(R u101 Z1891 101),Z2838,Z3957⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64),Z4051⟩,⟨Z1341,Z2366,Z3577,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R Z1444 u76 76) 92),Z2413,Z3656⟩,⟨(R u12 Z473 12),(R u37 (R u1 Z1666 1) 37),Z2678,Z3833⟩,⟨(R u16 (R u12 Z795 12) 16),(R u101 Z1939 101),(R Z2906 u128 128),Z4000⟩,⟨(R u21 Z1144 21),(R Z2196 u59 59),Z3375,Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z1516,Z2472,Z3712⟩,⟨(R u12 Z522 12),Z1757,Z2765,Z3881⟩,⟨Z925,(R u101 Z1988 101),(R u122 (R u121 Z2976 121) 122),(R Z4021 u20 20)⟩,⟨(R Z1205 u20 20),(R u37 Z2284 37),Z3488,Z4091⟩⟩,⟨⟨Z290,Z1551,(R Z2565 u58 58),Z3759⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1814 u100 100),Z2804,Z3942⟩,⟨(R u92 Z1033 92),Z2035,Z3167,Z4039⟩,⟨(R u57 Z1245 57),Z2342,Z3547,Z4119⟩⟩,⟨⟨(R Z401 u80 80),(R u79 Z1591 79),Z2630,Z3789⟩,⟨(R Z721 u80 80),(R u101 (R Z1904 u69 69) 101),Z2849,(R Z3981 u20 20)⟩,⟨(R u21 Z1083 21),Z2124,(R (R Z3261 u125 125) u128 128),Z4056⟩,⟨(R (R Z1365 u28 28) u59 59),Z2371,Z3591,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1393 u89 89) u123 123),Z2385,Z3614⟩,⟨(R u1 Z408 1),Z1601,(R (R Z2644 u113 113) u123 123),Z3820⟩,⟨(R u79 Z765 79),(R u37 Z1910 37),Z2856,Z3986⟩,⟨(R u85 Z1111 85),(R Z2142 u58 58),Z3321,Z4061⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4157 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1481 85),(R u79 Z2418 79),Z3665⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),Z2691,Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),(R Z2911 u128 128),Z4010⟩,⟨(R u85 Z1167 85),(R (R Z2222 u105 105) u123 123),Z3437,Z4078⟩⟩,⟨⟨(R u36 Z148 36),Z1530,(R (R Z2486 u80 80) u128 128),Z3719⟩,⟨(R u79 Z555 79),(R u36 Z1771 36),Z2776,Z3886⟩,⟨(R Z957 u20 20),Z2009,(R u122 (R u121 Z2981 121) 122),(R Z4027 u20 20)⟩,⟨Z1219,(R u101 Z2304 101),Z3505,(R Z4097 u60 60)⟩⟩,⟨⟨(R u79 Z334 79),Z1560,Z2598,Z3773⟩,⟨(R u79 Z657 79),(R (R u36 Z1842 36) u44 44),Z2814,Z3947⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R Z3183 u58 58),Z4044⟩,⟨Z1296,Z2349,Z3566,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4145 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1427 92),Z2394,Z3619⟩,⟨(R (R Z455 u89 89) u105 105),(R u16 Z1614 16),Z2648,Z3826⟩,⟨(R (R u79 Z773 79) u80 80),Z1931,Z2863,Z3991⟩,⟨(R u21 Z1130 21),Z2170,Z3328,Z4065⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4162 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1501,Z2425,Z3677⟩,⟨Z504,(R u36 Z1726 36),(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z900,(R u37 Z1971 37),(R u57 Z2926 57),Z4014⟩,⟨(R u85 Z1171 85),Z2261,Z3446,Z4084⟩⟩,⟨⟨Z173,Z1540,Z2541,Z3733⟩,⟨(R u16 (R u12 Z566 12) 16),Z1782,Z2792,Z3903⟩,⟨Z972,Z2019,(R u57 Z3106 57),(R (R Z4031 u20 20) u60 60)⟩,⟨Z1223,Z2329,Z3521,Z4101⟩⟩,⟨⟨(R u79 Z346 79),(R Z1574 u15 15),Z2607,Z3778⟩,⟨(R u16 Z675 16),(R u37 (R Z1888 u5 5) 37),Z2829,Z3953⟩,⟨(R u85 Z1066 85),(R Z2060 u100 100),(R (R Z3232 u59 59) u64 64),Z4048⟩,⟨(R (R Z1312 u28 28) u58 58),Z2359,Z3572,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1435 92),Z2409,Z3652⟩,⟨Z469,(R u92 Z1643 92),Z2674,Z3830⟩,⟨(R u16 (R u12 Z789 12) 16),(R u101 Z1935 101),(R Z2883 u64 64),Z3997⟩,⟨(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),Z3337,Z4070⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1512,Z2435,Z3707⟩,⟨(R u12 Z516 12),Z1732,(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨(R Z906 u20 20),(R u101 Z1985 101),(R u122 (R u121 Z2973 121) 122),(R Z4018 u20 20)⟩,⟨Z1197,Z2276,Z3472,Z4088⟩⟩,⟨⟨Z285,Z1545,Z2560,Z3752⟩,⟨(R (R Z639 u5 5) u15 15),Z1810,Z2800,(R Z3915 u60 60)⟩,⟨(R u92 Z1020 92),(R u36 Z2028 36),(R u57 Z3118 57),Z4035⟩,⟨Z1228,Z2339,Z3540,Z4116⟩⟩,⟨⟨Z383,(R u79 Z1587 79),(R Z2618 u59 59),Z3784⟩,⟨(R Z718 u80 80),(R u101 Z1894 101),Z2839,(R Z3958 u60 60)⟩,⟨(R u21 Z1079 21),(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4052⟩,⟨Z1352,Z2368,Z3578,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1447,Z2414,Z3658⟩,⟨(R u12 Z474 12),(R u37 (R u1 Z1672 1) 37),Z2680,Z3835⟩,⟨(R u16 (R u12 Z796 12) 16),(R u101 Z1941 101),(R Z2907 u128 128),Z4002⟩,⟨Z1154,(R (R Z2217 u105 105) u123 123),Z3403,Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z1518,(R Z2482 u128 128),Z3713⟩,⟨Z528,(R Z1760 u100 100),Z2767,Z3882⟩,⟨Z936,(R u101 Z1995 101),(R u122 (R u121 Z2977 121) 122),(R Z4023 u20 20)⟩,⟨Z1213,(R u37 Z2285 37),Z3491,Z4092⟩⟩,⟨⟨Z291,Z1553,(R Z2566 u58 58),Z3762⟩,⟨(R u79 Z645 79),(R u36 Z1819 36),Z2806,(R Z3943 u20 20)⟩,⟨(R u92 Z1035 92),Z2045,Z3178,Z4040⟩,⟨(R u57 Z1248 57),Z2343,Z3550,Z4120⟩⟩,⟨⟨Z402,(R u79 Z1595 79),Z2639,Z3791⟩,⟨(R Z723 u80 80),Z1905,Z2850,(R Z3982 u20 20)⟩,⟨(R u21 Z1085 21),Z2135,(R (R Z3263 u123 123) u125 125),Z4057⟩,⟨(R (R Z1366 u28 28) u59 59),Z2373,Z3602,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
