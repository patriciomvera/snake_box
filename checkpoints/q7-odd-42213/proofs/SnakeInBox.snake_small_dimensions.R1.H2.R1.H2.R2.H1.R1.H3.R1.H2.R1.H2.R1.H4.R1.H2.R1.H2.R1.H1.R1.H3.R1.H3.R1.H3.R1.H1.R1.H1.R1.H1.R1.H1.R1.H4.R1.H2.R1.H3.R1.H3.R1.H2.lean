import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925232) (lf 57349) (lf 57349)) (lf 4094124059) (lf 123709890928845) (lf 3227907)) (node (lf 5570207763) (lf 35738356162593) (lf 486445941139210276) (lf 3342663)) (node (lf 55528894275589) (lf 1695949) (lf 140203773452463) (lf 15435874328)) (node (lf 3288719399) (lf 5839167571) (lf 140754200461528) (lf 139650862661696))) (node (node (lf 10000343173) (lf 68723839311917) (lf 69825498701903) (lf 3277077)) (node (lf 116560313360516) (lf 1153027620096835744) (lf 131407143297191) (lf 3293533)) (node (lf 1368103) (lf 7315628109) (lf 508966138500743216) (lf 15435874339)) (node (lf 8781505959783715618958) (lf 119311307415701) (lf 68726792364093) (lf 1597552))) (node (node (lf 1122313) (lf 16980123837) (lf 53332689952801) (lf 3162411)) (node (lf 990879889287708812) (lf 14295867589) (lf 1958123) (lf 3342703)) (node (lf 96768365985928) (lf 7449731143) (lf 2023603) (lf 1376363)) (node (lf 106114751733905) (lf 136354476007636) (lf 69827243532351) (lf 139652204838996))) (node (node (lf 1216014783430656015) (lf 12953575599) (lf 9445746397715736690848) (lf 3326269)) (node (lf 1319057) (lf 126457663250626) (lf 139104127590573) (lf 9664552976)) (node (lf 3288703013) (lf 53331750412305) (lf 16443547829) (lf 12080513076)) (node (lf 32988906012692) (lf 68725987057755) (lf 141304359002305) (lf 138553498501216)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913358972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8254906427) (lf 15101305037) (lf 3326211)) (node (lf 46730922074131) (lf 292768064666468384) (lf 1062975421309026468) (lf 3260747)) (node (lf 95119098552453) (lf 1695939) (lf 1144045712696983726) (lf 16643981336)) (node (lf 4228243495) (lf 102157552558725185994768402) (lf 8389615675) (lf 1597526))) (node (node (lf 11074117765) (lf 11658900734477227950124) (lf 12913288357932669026382) (lf 3293467)) (node (lf 2147688456) (lf 680003) (lf 1108016365720617126) (lf 3277151)) (node (lf 127005338443943) (lf 15906513101) (lf 811091) (lf 16643981347)) (node (lf 35737416605713) (lf 9002984002601856041108) (lf 68726725247036) (lf 16913031292))) (node (node (lf 9731907717) (lf 16980091053) (lf 53332622835744) (lf 3309867)) (node (lf 1319067) (lf 14295801989) (lf 68727060930661) (lf 3277179)) (node (lf 385059) (lf 4058707078566841466894) (lf 1859795) (lf 16912810108)) (node (lf 1466419) (lf 8255152219) (lf 69827176415294) (lf 876630))) (node (node (lf 1187857) (lf 140200686117039) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 15100813457) (lf 14564253833) (lf 1957999) (lf 138548129792016)) (node (lf 7315234853) (lf 62128917192721) (lf 16712130791) (lf 12885450816)) (node (lf 103915996881045) (lf 68725987057741) (lf 141304224751841) (lf 15772450916)))) (node (node (node (node (lf 1409359877) (lf 16912449648) (lf 1409359877) (lf 1409359877)) (lf 16845889723) (lf 16980353237) (lf 3227913)) (node (lf 46732801155093) (lf 141300197744817) (lf 1892455) (lf 3211601)) (node (lf 125905424130181) (lf 1925339) (lf 62129856946257) (lf 12080021539)) (node (lf 4058562945784431820814) (lf 51132995510293) (lf 17114833147) (lf 15302418532))) (node (node (lf 13221798021) (lf 12685107381) (lf 140202833862863) (lf 3309861)) (node (lf 155037179789339) (lf 1728707) (lf 66528037642343) (lf 3228003)) (node (lf 97318121824421) (lf 14832738445) (lf 2023669) (lf 12886278208)) (node (lf 11215908654132681342992) (lf 51682885648454) (lf 139104127525053) (lf 123159530176596))) (node (node (lf 9731940485) (lf 69823350956079) (lf 123710025179297) (lf 3260721)) (node (lf 1269903) (lf 8412670172895966150788) (lf 68727060930605) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 16980582645) (lf 13087703092)) (node (lf 11289668610479358230546) (lf 4501428942933745877018) (lf 9445881521099734106334) (lf 16912449622))) (node (node (lf 97316510998665) (lf 17114325179) (lf 59930162520133) (lf 3195205)) (node (lf 15101075617) (lf 118760544960648) (lf 69826572574799) (lf 12080021528)) (node (lf 15906250925) (lf 14027448465) (lf 2023655) (lf 123158187999296)) (node (lf 1098977826827436180) (lf 12839492374438441861196) (lf 1157564759124410592) (lf 139653278580836)))) (node (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (lf 68723839311931) (lf 53332690034775) (lf 3162383)) (node (lf 12147925125) (lf 1153027620231151792) (lf 495453140528414758) (lf 3227987)) (node (lf 125906229436549) (lf 6241787981) (lf 508967238281003088) (lf 14227767331)) (node (lf 16040468655) (lf 50583239688212) (lf 17114816699) (lf 1925187))) (node (node (lf 4764803079) (lf 12953559221) (lf 17114587343) (lf 3227943)) (node (lf 12684845197) (lf 55530505150469) (lf 909419) (lf 3342701)) (node (lf 96768366002340) (lf 5436465223) (lf 2007219) (lf 1376342)) (node (lf 106114751783057) (lf 15101272277) (lf 9445872513899808129212) (lf 15772319828))) (node (node (lf 11610988677) (lf 1432213954964701230) (lf 9445746397716005191888) (lf 3326259)) (node (lf 35736342700049) (lf 12027736550504854511682) (lf 110016382146554406048989228) (lf 9664380944)) (node (lf 1925295) (lf 16040714383) (lf 16980549861) (lf 125356405981236)) (node (lf 1482805) (lf 14698569883) (lf 9445881518900173848766) (lf 15033262176))) (node (node (lf 7674638256168252850316) (lf 17114325167) (lf 59930162274341) (lf 3162439)) (node (lf 811043) (lf 745549) (lf 110621361578709332567834702) (lf 14227767320)) (node (lf 15906349229) (lf 123709085556881) (lf 140754200477940) (lf 15772155968)) (node (lf 1564839) (lf 15101305051) (lf 1157563659344150720) (lf 136354877866086))))) (node (node (node (node (node (lf 155653) (lf 16643981419) (lf 155653) (lf 155653)) (lf 8254890043) (lf 139103322218709) (lf 3252619)) (node (lf 369322658980069395) (lf 35738221944865) (lf 130307497435301) (lf 3162443)) (node (lf 10773132750418740527108) (lf 1679555) (lf 131407143362735) (lf 876568)) (node (lf 4228259887) (lf 6107603027) (lf 2056315) (lf 14227767363))) (node (node (lf 11074084997) (lf 68723570810925) (lf 69825364451415) (lf 3326229)) (node (lf 18143619751945) (lf 1597507) (lf 1108016365720846534) (lf 3342685)) (node (lf 1324083581831888902) (lf 3984911095072614285324) (lf 1007715) (lf 876579)) (node (lf 1450033) (lf 9003002018649834406084) (lf 68727664902236) (lf 16643981379))) (node (node (lf 13745036271623) (lf 12685058221) (lf 53332555735073) (lf 3195179)) (node (lf 990895282853200020) (lf 15369609413) (lf 1925347) (lf 3252619)) (node (lf 385069) (lf 5302181903) (lf 2056419) (lf 1925288)) (node (lf 864788446912544936) (lf 1794139) (lf 69826438225983) (lf 15033172054))) (node (node (lf 1216014783430647814) (lf 1581247) (lf 9445746396616225063072) (lf 3162431)) (node (lf 1581217) (lf 14564253893) (lf 139104127393965) (lf 15771762704)) (node (lf 4094042157) (lf 62127843434513) (lf 16443416757) (lf 136351522422836)) (node (lf 29140413874196) (lf 68725718605909) (lf 141304358969569) (lf 139653010145376)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 4501284810151336230938) (lf 16980386013) (lf 3350935)) (node (lf 46732801122323) (lf 35738289045536) (lf 1099004218327990436) (lf 3293515)) (node (lf 125905692598437) (lf 1794255) (lf 1076488969238724782) (lf 16912449560)) (node (lf 7449468967) (lf 14698586323) (lf 8523833435) (lf 15033172035))) (node (node (lf 13221601413) (lf 106115557187765) (lf 12913288357382577635406) (lf 3178789)) (node (lf 17593863929864) (lf 811075) (lf 9076870067985174806694) (lf 3318163)) (node (lf 15503532199) (lf 15906480325) (lf 811059) (lf 16912449571)) (node (lf 62126769446957) (lf 9003002017000365523092) (lf 141304224768237) (lf 17046683715))) (node (node (lf 11342520453) (lf 9298023808194401697964) (lf 53332488618016) (lf 3326251)) (node (lf 1319055) (lf 15369543813) (lf 62129722662989) (lf 9663873040)) (node (lf 483375) (lf 14027448519) (lf 1859763) (lf 17047027838)) (node (lf 3959857203) (lf 6376087635) (lf 69826371108926) (lf 1925206))) (node (node (lf 26940249612297) (lf 17114341567) (lf 15504023779) (lf 3326271)) (node (lf 15101075617) (lf 118761216065732) (lf 69826572574823) (lf 139647641436176)) (node (lf 7315365933) (lf 12396644407632502292496) (lf 2040055) (lf 13087801408)) (node (lf 846776247694688404) (lf 68725718556749) (lf 141304224751809) (lf 15301738596)))) (node (node (node (node (lf 2483101701) (lf 17046683760) (lf 2483101701) (lf 2483101701)) (lf 9224227824150620029082) (lf 16980353229) (lf 3293449)) (node (lf 46732801122309) (lf 141300197744801) (lf 61029942616135) (lf 3293521)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 62129856946225) (lf 12885426211)) (node (lf 11879702695) (lf 50583239802948) (lf 16980599003) (lf 15435874371))) (node (node (lf 7231862348606289805445) (lf 139100906021045) (lf 15101321423) (lf 3326245)) (node (lf 1532059) (lf 1859779) (lf 66528037642341) (lf 3178861)) (node (lf 92919941079177) (lf 15906480269) (lf 2056437) (lf 1376323)) (node (lf 11216124826914795126800) (lf 6308946002) (lf 9445872513900345131228) (lf 125358553464916))) (node (node (lf 112709673787525) (lf 1432179870104240174) (lf 123710025113761) (lf 3309873)) (node (lf 1564827) (lf 1630279) (lf 62129722466349) (lf 105562780467216)) (node (lf 1433773) (lf 16040714439) (lf 16712114405) (lf 116560312827956)) (node (lf 1482931) (lf 14967087323) (lf 9445881521099734106302) (lf 17046683734))) (node (node (lf 6493974569610265067656) (lf 1564847) (lf 59930162520101) (lf 3227973)) (node (lf 303139) (lf 118761216065672) (lf 69826572574767) (lf 12885426200)) (node (lf 12684992677) (lf 123709085573265) (lf 2039929) (lf 125357211287616)) (node (lf 9002857884217955877012) (lf 12839492372788973043788) (lf 1157564759124410560) (lf 15435915366)))) (node (node (node (lf 4630683653) (lf 68723570860085) (lf 69825498701915) (lf 3211535)) (node (lf 14295408773) (lf 1153027620231151776) (lf 468430992672604198) (lf 3277139)) (node (lf 810742502202318980) (lf 7315529805) (lf 508967238281003056) (lf 704547)) (node (lf 16040452263) (lf 119311307530389) (lf 2072701) (lf 1597547))) (node (node (lf 4764852231) (lf 139101174472885) (lf 1843297) (lf 3260711)) (node (lf 14832328845) (lf 55531042021381) (lf 876643) (lf 3211631)) (node (lf 792726454291169416) (lf 6376005711) (lf 2056439) (lf 15033761888)) (node (lf 106114751766697) (lf 136904298930389) (lf 9335178535360133824700) (lf 14227996756))) (node (node (lf 13758472325) (lf 12953575611) (lf 8302034753247350751392) (lf 3178813)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 110016824881924623630434348) (lf 123154966773776)) (node (lf 1925307) (lf 8781650092566125265038) (lf 16980549845) (lf 126455917625396)) (node (lf 29140480991253) (lf 9224371956933029675162) (lf 9408965512754617893054) (lf 15772418144))) (node (node (lf 7674638256168252850312) (lf 1581121) (lf 486445941139456068) (lf 3211591)) (node (lf 1351717) (lf 745551) (lf 110620845065368920025317422) (lf 704536)) (node (lf 15906218125) (lf 15101206673) (lf 1153058410315284696) (lf 12885819456)) (node (lf 135252682358950) (lf 139103053766869) (lf 3162371) (lf 138553901154406))))) (node (node (node (node (node (lf 155655) (lf 16644923512) (lf 155655) (lf 155655)) (lf 4228341811) (lf 15101305045) (lf 3260675)) (node (lf 1220629) (lf 35738289143856) (lf 1099008066820260036) (lf 3195211)) (node (lf 10773348923200854310916) (lf 1794253) (lf 140203773255855) (lf 1925144)) (node (lf 3288719375) (lf 6107619411) (lf 8523849851) (lf 14228676692))) (node (node (lf 13221568645) (lf 11658630518499585720364) (lf 69825364418639) (lf 3195163)) (node (lf 2147688468) (lf 565315) (lf 1108016365720846502) (lf 3211615)) (node (lf 1324114368627269666) (lf 14027432133) (lf 1007699) (lf 1925155)) (node (lf 62126769446959) (lf 8117540287063797563540) (lf 68727664902204) (lf 16644595832))) (node (node (lf 1188959098322862084) (lf 139100905971885) (lf 53332622934096) (lf 3244331)) (node (lf 990895282853200012) (lf 13758931077) (lf 2056427) (lf 3187075)) (node (lf 368675) (lf 7449862223) (lf 2056403) (lf 1376368)) (node (lf 797232803100295312) (lf 6376104027) (lf 69827176546398) (lf 15301640278))) (node (node (lf 11745239183) (lf 17114341567) (lf 1859683) (lf 3211583)) (node (lf 1843361) (lf 13356277897) (lf 1067481769849749676) (lf 9664593936)) (node (lf 7315267629) (lf 62128917192781) (lf 9298276040562678857908) (lf 138550545711156)) (node (lf 32988905898004) (lf 53332555767885) (lf 141304358969537) (lf 126459138850916)))) (node (node (node (node (lf 1589380) (lf 17047576702) (lf 1589380) (lf 1589380)) (lf 12819341499) (lf 139103053717709) (lf 3178761)) (node (lf 29138736029701) (lf 35738154827808) (lf 9003074083391570215076) (lf 3342667)) (node (lf 99517145063557) (lf 1925327) (lf 1144045712696787118) (lf 17046683672)) (node (lf 4228243471) (lf 119860996235458) (lf 8523833403) (lf 15033983072))) (node (node (lf 11074183301) (lf 12953559227) (lf 140202833862875) (lf 3195173)) (node (lf 155035032051730) (lf 1614019) (lf 62129454243941) (lf 3342687)) (node (lf 15503581351) (lf 13758931085) (lf 679987) (lf 17046683683)) (node (lf 62125695672337) (lf 9003002018649834291348) (lf 141304224653533) (lf 17047249022))) (node (node (lf 11342585993) (lf 1564735) (lf 141302345490653) (lf 3178801)) (node (lf 1564833) (lf 117111747289221) (lf 62129722662957) (lf 9663963152)) (node (lf 876591) (lf 14966989007) (lf 1728691) (lf 105565196386356)) (node (lf 3557187603) (lf 8255168603) (lf 141304358887647) (lf 917590))) (node (node (lf 44533509529617) (lf 1564859) (lf 1053968771944571074) (lf 3350935)) (node (lf 12953329809) (lf 972891882010476680) (lf 62129856897103) (lf 286744)) (node (lf 11879686309) (lf 12396716465226540220432) (lf 17114783975) (lf 116561118134336)) (node (lf 1098981675319574692) (lf 12839366271999406669900) (lf 141304224555201) (lf 136354743648356)))) (node (node (node (node (lf 4630585349) (lf 138555109113976) (lf 4630585349) (lf 4630585349)) (lf 1548349) (lf 9298167940976811344076) (lf 3326217)) (node (lf 10182981044251920580612) (lf 141300197728433) (lf 61029808136231) (lf 3342673)) (node (lf 125906229502117) (lf 1679437) (lf 62129856716849) (lf 548899)) (node (lf 12819243183) (lf 50583239802900) (lf 16980598971) (lf 15436636262))) (node (node (lf 1006706695) (lf 16980091067) (lf 17114603743) (lf 3162407)) (node (lf 1794203) (lf 1613893) (lf 1925227) (lf 3244397)) (node (lf 97318121824393) (lf 8707854109071898083468) (lf 2007267) (lf 1597608)) (node (lf 106114751783081) (lf 5839142982) (lf 9445872513900345131196) (lf 126458065109076))) (node (node (lf 11611021453) (lf 1432213955031851066) (lf 141302345474265) (lf 3227955)) (node (lf 999903581619568782) (lf 56630687948871) (lf 68726792429645) (lf 13087408144)) (node (lf 1925293) (lf 13893165199) (lf 16712114389) (lf 12080300084)) (node (lf 12550840499) (lf 14832853147) (lf 9445881521099733975230) (lf 125359358771296))) (node (node (lf 7674566190327676371080) (lf 17114325167) (lf 55531981545509) (lf 3293509)) (node (lf 319523) (lf 118761216049288) (lf 69826438291535) (lf 548888)) (node (lf 11611185293) (lf 15101206733) (lf 141303956283609) (lf 126456722931776)) (node (lf 1098981675319459988) (lf 123709890978005) (lf 1157564759124213952) (lf 15772467302)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 53332690001999) (lf 3293455)) (node (lf 14295670933) (lf 9445602264933595480224) (lf 495453140528185382) (lf 3178845)) (node (lf 1026915284316102788) (lf 6241755205) (lf 508967238280806448) (lf 15033172003)) (node (lf 16040583343) (lf 121510599237829) (lf 68727732019293) (lf 1925315))) (node (node (lf 4765048839) (lf 12953559213) (lf 53332690051153) (lf 3309863)) (node (lf 12684894357) (lf 11953868503918561476612) (lf 1007723) (lf 3244399)) (node (lf 92919873962120) (lf 7449747535) (lf 2023651) (lf 15302197348)) (node (lf 97318390276241) (lf 16711885013) (lf 9445872510601273245884) (lf 136353669906516))) (node (node (lf 13758734477) (lf 12953575611) (lf 9445746397716005191840) (lf 3277117)) (node (lf 53330676293657) (lf 12027736546106338197510) (lf 110016824868412175078228012) (lf 125353990062096)) (node (lf 128655344124076) (lf 1712209) (lf 16980549813) (lf 12080472116)) (node (lf 33538661720085) (lf 1810525) (lf 141304359002361) (lf 15033303136))) (node (node (lf 7674638256168252833928) (lf 35738356260913) (lf 486445941139456036) (lf 3227975)) (node (lf 29140078338053) (lf 745539) (lf 110621361578709332567638062) (lf 15033171992)) (node (lf 8707709976289488437388) (lf 1008921229322190992) (lf 136905708437720) (lf 136352327729216)) (node (lf 1531963) (lf 14832853205) (lf 3187075) (lf 139653412798566))))) (node (node (node (node (node (lf 548883) (lf 16912449643) (lf 548883) (lf 548883)) (lf 4228341787) (lf 139103322218701) (lf 3293443)) (node (lf 29138736029715) (lf 35738289143840) (lf 1099008066820260004) (lf 3244363)) (node (lf 99517413531813) (lf 1925325) (lf 1144045712696983758) (lf 917528)) (node (lf 7449485359) (lf 5839151123) (lf 8389615707) (lf 704579))) (node (node (lf 10000375941) (lf 11658900736126696767532) (lf 12913153249393756520526) (lf 3277083)) (node (lf 1677885448) (lf 581699) (lf 1108012517094375590) (lf 3244383)) (node (lf 11745435815) (lf 14832771277) (lf 1007667) (lf 917539)) (node (lf 62125695688721) (lf 9003002018649834406036) (lf 68727664771132) (lf 16912449603))) (node (node (lf 92918464454789) (lf 16980091061) (lf 53332622934048) (lf 3260715)) (node (lf 990895282853150860) (lf 15369674949) (lf 1941613) (lf 3219847)) (node (lf 483373) (lf 7449731087) (lf 2056371) (lf 16644374648)) (node (lf 864788446912544912) (lf 6241869907) (lf 69827176546366) (lf 15435874390))) (node (node (lf 13892722831) (lf 12953575599) (lf 6913040483) (lf 3277119)) (node (lf 12953329809) (lf 14564335815) (lf 1135037413930401964) (lf 136349106503696)) (node (lf 4094009381) (lf 53331750395921) (lf 17114800375) (lf 139650057355316)) (node (lf 99517816152213) (lf 68725987057749) (lf 141304358772929) (lf 15301697636)))) (node (node (node (node (lf 1089541) (lf 16643981424) (lf 1089541) (lf 1089541)) (lf 12685107355) (lf 14832804045) (lf 3211529)) (node (lf 46730922074117) (lf 106115691421857) (lf 1099008066820014244) (lf 3178833)) (node (lf 125906229469349) (lf 1794243) (lf 62129856946281) (lf 1376291)) (node (lf 7449600047) (lf 1744981) (lf 114248139091603012690067514) (lf 15301640259))) (node (node (lf 13221666949) (lf 139101174472891) (lf 15101321435) (lf 3227941)) (node (lf 155037179535378) (lf 1630403) (lf 66527500755045) (lf 3162467)) (node (lf 126455515512999) (lf 15906611405) (lf 67076786634802) (lf 12080971828)) (node (lf 62126769446929) (lf 52232641470535) (lf 141304224653501) (lf 14227783764))) (node (node (lf 1206988890464952324) (lf 69823350956091) (lf 141302345490649) (lf 3211569)) (node (lf 1826977) (lf 125908377182341) (lf 68727060930637) (lf 11275468816)) (node (lf 483363) (lf 16040730831) (lf 9224480056518695862450) (lf 12080144436)) (node (lf 3959840787) (lf 6376087579) (lf 141304358887615) (lf 16643981398))) (node (node (lf 1771031555610981269512) (lf 17114325179) (lf 1876069) (lf 3178821)) (node (lf 15100813457) (lf 114362498449544) (lf 62129856897071) (lf 1376280)) (node (lf 12685025453) (lf 15101206735) (lf 2089207) (lf 12885606464)) (node (lf 1098981675319574676) (lf 12839492374438441861204) (lf 141303956119745) (lf 138553766936676)))) (node (node (node (node (lf 4630618117) (lf 139654620758136) (lf 4630618117) (lf 4630618117)) (lf 35738222026805) (lf 1826911) (lf 3195149)) (node (lf 10182981059645083369476) (lf 869299194305052832) (lf 495453140528414790) (lf 3162451)) (node (lf 125905692565637) (lf 5436448837) (lf 62129722499121) (lf 1597475)) (node (lf 11879702671) (lf 46734747664404) (lf 17114816731) (lf 876611))) (node (node (lf 2617319431) (lf 106115557138605) (lf 17114587355) (lf 3211559)) (node (lf 10403094669) (lf 55531042086981) (lf 893035) (lf 3309933)) (node (lf 792726454291169416) (lf 1695823) (lf 2007251) (lf 14228455508)) (node (lf 97318524493969) (lf 6308945990) (lf 9445872513900345000124) (lf 14227955796))) (node (node (lf 13758505101) (lf 1432213955031851054) (lf 141302345474257) (lf 3309875)) (node (lf 1318945) (lf 56630687883271) (lf 68726792429613) (lf 116557896908816)) (node (lf 1532079) (lf 16040845519) (lf 16712114357) (lf 123157382692916)) (node (lf 1532083) (lf 14967070931) (lf 9445881521099197104318) (lf 126458870415456))) (node (node (lf 7674638247921714299016) (lf 2089151) (lf 57731139018789) (lf 3342661)) (node (lf 417827) (lf 647245) (lf 69826438291503) (lf 1597464)) (node (lf 15906218149) (lf 14027432081) (lf 1153058410315284696) (lf 12885778496)) (node (lf 1466535) (lf 139103322218715) (lf 1157564758855778496) (lf 15435956326)))) (node (node (node (lf 9463472261) (lf 68723839311925) (lf 69825498701911) (lf 3178773)) (node (lf 117110136283269) (lf 1153027620231053472) (lf 127008828350631) (lf 3277149)) (node (lf 1026919682631049348) (lf 7315497029) (lf 508967238012370992) (lf 15301640227)) (node (lf 16040452239) (lf 121510599237781) (lf 68727732019261) (lf 917571))) (node (node (lf 315272865576452103) (lf 139101174472877) (lf 53332690051105) (lf 3326247)) (node (lf 846764701211852940) (lf 11953940561512599404548) (lf 1941739) (lf 3285391)) (node (lf 96768366002312) (lf 6375989319) (lf 2023635) (lf 15436415078)) (node (lf 106114751766673) (lf 16711950553) (lf 2089087) (lf 138552693194836))) (node (node (lf 918828891648401540) (lf 140200686117051) (lf 9445746397716005126304) (lf 3309885)) (node (lf 53330676293649) (lf 15503843527) (lf 139104127590605) (lf 126453501706256)) (node (lf 1417261) (lf 62128917192783) (lf 16443547861) (lf 15772057652)) (node (lf 32988906012708) (lf 53332555817045) (lf 141304359002337) (lf 136354475212896))) (node (node (lf 3422724115) (lf 35738356260897) (lf 468429893160960036) (lf 3293511)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 140203773452495) (lf 15301640216)) (node (lf 1433647) (lf 1728595) (lf 140754200477912) (lf 138551351017536)) (node (lf 4228358203) (lf 16980353243) (lf 3195139) (lf 917611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ea2c7c4bd0b1d 0x14e40fa481b8822 0x44c12181eb83d6 0x4340f5481d8132) (w 0x16142e4481f8132 0x208e1c083b29043 0x20960b98175017d 0x209e2d185250725)) (q (w 0x97e12f826902b9 0x118a134c5250b91 0xcb402f48298bce 0x15842b182d0865b) (w 0x16f429985b89057 0x16f604881e08b73 0x12262448535091d 0x17ec2fe862b0209))) (q (q (w 0x152c252448f8012 0x13ac2e3482d8a82 0x10cc2178312905f 0x20ce29683b29063) (w 0xe961d685370749 0x16cc1d6c545074d 0x16442d948358ab6 0xe041ca48378ab6)) (q (w 0x20ee29881ee9073 0x1dc231dc6bf0c75 0x1dfa41ec5eb0bd2 0x20fe41e87e10bde) (w 0x21063f080eb0efd 0x97612e826702b9 0x1d4a421c467092d 0x1bf2422c763077a)))) (q (q (q (w 0x16da423c709077e 0x1df2424c5910bc2 0x1dfa425c7df01d6 0x1e02426c5e50bba) (w 0x213642688190bd6 0x15fe2c085310afd 0x16da2c0c6c70d09 0xe041d8484f8b22)) (q (w 0x214e2a8857690a3 0x3ac21a85e708b9 0x164412285b690ab 0x12c428f48578bbe) (w 0x216e29483b090b3 0x205440b85e10ef9 0x16142e2485d909a 0x218629285c490bf))) (q (q (w 0xb041d148638762 0x219e1c0839690cb 0x16d2434c5850b8d 0x1fa40ae486b8b22) (w 0x213a436c107021e 0x12bc3ea484f8bbe 0x1896363862490df 0xe92438c1bb02b9)) (q (w 0xccc2dd48738582 0xf7426385ba90eb 0x155c2a8876490ef 0x21ee2b5857c90f3) (w 0x5dc0ae487d90f2 0x15742ad875290ff 0x220e25985209103 0xbfc32486ab0d15))))) (q (q (q (q (w 0x155c397488582a2 0xd0c1a38862910f 0xd1e08381ea8687 0x192e0a8860b0c95) (w 0x218e123855d0b6d 0x172a444c59502b9 0x156c1d3488b89d6 0x5b40ae488d8822)) (q (w 0x1e963d2800c911f 0x224638384b30dfd 0x4ac254c5710951 0x225612381ee9127) (w 0xeaa137c26f02b9 0x22660f988978a9a 0x226e2b385dd0af1 0x172244ec3e70e15))) (q (q (w 0x14b41cb489f8b16 0x192632481509143 0x17522bdc5670af5 0x9a41d948a38a66) (w 0x74c2ae8894914b 0x229e2078872912b 0x1f02454c12b0e71 0x1cda455c76d0bca)) (q (w 0xb1c24548ad8256 0x22c629681e0915f 0x13ec17f85810d75 0x22d62c885d09167) (w 0x2432286c30c01 0x122c0bb84e6916f 0x5dc0a048b9890a 0x57245dc4e702e2)))) (q (q (q (w 0x1112119c233048a 0xb3c45c48bd87d2 0x230609586ee917f 0x11f2461c6c30d0d) (w 0x8542d248c58a46 0x23260e981f0918f 0x1212465c41f0761 0x9240ae48cd89be)) (q (w 0xbc19a4235846a 0x18263058608919f 0x182e1c9852908f5 0x1212468c1d70a9d) (w 0x26444a48d3856a 0x235e2c285a291ab 0x111a46cc5850b4d 0x9dc2e948db81ba))) (q (q (w 0x237e1de857691bb 0x16640ae48e18aaa 0x239610f828c91c7 0x1692473c3bd0e6d) (w 0x8f412e48e989a2 0x23ae07182a1053e 0x15e2476c3690891 0x38c14d48ef8aae)) (q (w 0x180c300800891e3 0x180e2a984848c03 0xe52479c12b0e95 0x214247ac1e30a5a) (w 0x87c2d34851883e 0x23e618f85a291ef 0x57247dc1d303d9 0x13243a248fd8252)))))) (q (q (q (q (q (w 0x240605980c491ff 0x78245bc8b702a1 0x87c04889038a4e 0x1cc4397890591ee) (w 0x19163228150920f 0x24261ca85250b45 0xbfa485c52308f5 0x8ac0ae46878d0e)) (q (w 0x90c118815c921b 0x169a487c7790463 0x244e1c989118a4a 0xf6a48ac4170bb5) (w 0x165c21b8917816a 0x246e01681ee9233 0x78a48ec17303dd 0x2cc109491f8122))) (q (q (w 0x248e27084869243 0x22492c2b5072d 0x1d222fdc5fd0bf6 0x98c14b45fd8256) (w 0x7bc016800c924f 0x74c118892991f6 0x24b613285d29257 0xf9c497c0911071)) (q (w 0x1ce409588871263 0x74c49448878256 0x238e26288e29253 0x153c2ed83d70719) (w 0x23240b981f911c6 0x74c4948395010a 0x160c48a43d7871e 0x4b41eb872e922b)))) (q (q (q (w 0x12842b482af0256 0xf9c1c08887093e 0x1d9c096892a87af 0x221c15783d7101a) (w 0xf5e1c082d31196 0x127e07980f7123d 0x22a41f3892f07ad 0xa5a1ebc8c10bfa)) (q (w 0x177447944a181ce 0x17f616983811196 0x22a2443c1d70425 0x174a2fec3d70bfa) (w 0x15a42bc48a98b22 0xf5c2fe85511183 0x17f62a8857887af 0x15f21ebc3d71159))) (q (q (w 0xb3c24548ad877a 0x24a613b85da91e7 0x169a495c08d0155 0x32499c1e10a4e) (w 0xe841ce80c700a2 0x15542b488ac873b 0x24d616783a48743 0x24de39c841f0e95)) (q (w 0x168a1ebc3a107ad 0x88c2d249398992 0x1604352493b89a2 0x10ae215858185fe) (w 0x24a2107c20f0495 0x155c2be493d882e 0x243611b890c927f 0xe924a0c3bf0e75))))) (q (q (q (q (w 0x131c28d4943856a 0x251e295847c928b 0x153a456c5551159 0xc44261879d071a) (w 0x14a424b4949898a 0x97a4a6c3b51297 0x253e14d82a1037e 0x16d42a3816d03d9)) (q (w 0xb441d495182e2 0x254e29881d311f6 0x17124aac06500f5 0x14e40fd495789d6) (w 0x6640b781c492b3 0x23ea4adc29f0536 0x25760e9891b9236 0x257e11d88091219))) (q (q (w 0x2586116823d02b9 0x12624b1c4350ba9 0x1b1c338496588ce 0x259e1df857c8ce3) (w 0x14324b4c0fb03d5 0x13dc442496b86a6 0x11ac252496d89ea 0x25c6275896492df)) (q (w 0x125a4b9c4eb0931 0xdd423149758a46 0x20c24bcc40712ef 0x1232418c7510ebe) (w 0x102423141e983d2 0x25f626485a492f7 0x25fe27482d30955 0x15f24c0c3dd0749)))) (q (q (q (w 0x26162b489838aa6 0x9724c3c193053d 0x262614d82a1037e 0x7ea4c5c0650341) (w 0x102c2db498d825a 0x15bc13281fa931f 0x8401181ea9323 0x265605980c29327)) (q (w 0x265e3dd84eb0f69 0x7d40ea8195111d 0x12020fac2a103de 0x152c0f6488f92d2) (w 0x266e24389998a6a 0x7ea304c6090011 0x24b24c3c261130e 0x9ba4cec5330a62))) (q (q (w 0x4640f8426f84ea 0x13a42e9499f8ac2 0x268e0cd81fa9343 0x15bc2c882750ba6) (w 0x269e2b8898c934b 0x146a48ec91d03e1 0x8544b449a989d6 0x26ae27485da92d3)) (q (w 0x126a4d6c029018d 0x19c1ad49af88ce 0x74c4d282329363 0x26d620183a69367) (w 0x26de11f822f02b9 0x15fa4dcc5470ba5 0x230c33949bb877e 0x230e15f867385fe))))))) (q (q (q (q (q (q (w 0x16d24dec4c9099e 0x7bc0fa8547097e 0x17620fac23b0536 0x4722ebc5d70a76) (w 0xcb22ecc02902ea 0x1304283432d8056 0xb8615782e08a0f 0x1422285c4c10a15)) (q (w 0xacc23645098982 0xe36158838c88db 0x20aa168c2ad05a1 0x1304286482b855a) (w 0x139625f84e48a1b 0x23ea273c4bf09cd 0x155c46449bf8aae 0x27062b588ee9193))) (q (q (w 0x13724b5c4c112d5 0x12dc26d44dd896e 0x136625b84d889b7 0x48a41dc5411075) (w 0x3d4092412381ea 0x74607b81d0824b 0xafa1c4c2a90711 0xa9c16d42bf854a)) (q (w 0xb6615382d885b7 0x40a16ec2a705b9 0x12e427e410381e6 0xaf615282bc89fb) (w 0x13ea27cc4b909f1 0x12ec23444fb8972 0x416079810488d3 0x22ba42bc55d10ad)))) (q (q (q (w 0x156449148af8abe 0x23ce2af88f29247 0x25624e1c56912cd 0x9144a849598a62) (w 0x22ee25f88ba92a3 0x25c24e2c0e71311 0x10941a14971895a 0x22fe2af88be8687)) (q (w 0x25b24dec4b71379 0xab41ce496d8972 0x123e079848e873b 0x22303c6070011) (w 0x181400445ff8bfe 0x181632081508013 0x542320c64302a1 0x19540e841518c8e))) (q (q (w 0x191e32b81d08c87 0xbfa0e8c65903a1 0x1a1417f46558d06 0x196634482fe8caf) (w 0xbfa341c68b05fd 0x1a641c442ff8d1a 0x1a2634d83888d0b 0x11a21c4c6970711)) (q (w 0x1abc234468b8d62 0x163e364858e88d3 0x1862331c6c50cc5 0x1b1431a46198d8a) (w 0x19e636286788c6b 0x1952302c6c50c09 0x1b141c446558d8a 0x11a636284688713))))) (q (q (q (q (w 0x18b230bc6c70c2d 0x1b1c2ff462d8d8e 0x190636386408bff 0x184232bc6c70cad) (w 0x1b0c31746118d86 0x18e636186388c5f 0x190a33ec6c30cf9 0x1b0c34246438d86)) (q (w 0x1a2e361868a8d0b 0x22328c6bf0ca1 0x1afc0a840098d7e 0x196635f865882a3) (w 0x1872309c6ab0c25 0x1aac314461d8d56 0x19d635586748c53 0x1a4a33fc6ab0cfd))) (q (q (w 0x1aac350468d8d56 0x181e35586068d27 0x19aa341c6ab0d05 0x19b4319466b8cda) (w 0x18fe336863e8c67 0x188a30ac66d0c29 0x19b433046238cda 0x74633681d08cc3)) (q (w 0x32336c79d0019 0xac400643098612 0xab6156800c8563 0x3234bc7170019) (w 0xa8c00646998f36 0xabe157800c8547 0x32159c2b30019 0xc3c00643038606)))) (q (q (q (w 0x1a6e39a800c861f 0x32350c7910019 0x1dac00646ab8f0a 0x1ac63d4800c8d5f) (w 0x3235fc7ad0019 0x1e2400646c38f42 0x1b1e3ca800c8d8b 0x32364c6f70019)) (q (w 0x1d4400646f78f1a 0x3636a800c8e2f 0x2572005c00b0625 0x3e423443138aae) (w 0x1a2e07c868a88d3 0x26f236ac55d12a1 0x3841ce4735854a 0xe9416482b0873b))) (q (q (w 0x1d462ad8403074e 0x1dae0e681cb116d 0x7c448e80230239 0x201400587a48f0b) (w 0x1e362b884a68f13 0x5e42db47918256 0x15143cdc4e50f2b 0x156c1d383a50656)) (q (w 0x1e86201879d906a 0x12dc0b2831f1109 0x1d6a3d4c47d08fe 0xa2a3d6c76109d6) (w 0x4340f84835835e 0x15744a8c1d3116f 0x1d84259875892bb 0x1fc42598812937b)))))) (q (q (q (q (q (w 0x1fbc2598810938f 0x12bc25987f69393 0x1e6e3cd85b29397 0xa7a4e6c12b0949) (w 0x19bc15e49cf84c2 0x17662ec80c693a3 0x148c2d149d383d6 0x5dc27249d588fa)) (q (w 0x16d42db81ed065e 0x7824ebc53b0a82 0x5c444448a19142 0x1752444c5b90b6e) (w 0x6e40ae49d98b22 0x106c44f49db837e 0xd7c1b282fe913f 0x277e2c585c493bb))) (q (q (w 0x132c28c49e193ba 0x277e20d89de93c7 0x21de22588770a41 0x146a4f2c1d51241) (w 0x13724f3c4b70972 0x111a4f4c6830d6e 0x95a4f5c3df0836 0x147a12ac2550296)) (q (w 0x11c4297425789d2 0x27be2ca85b693db 0x19724f8c06700f1 0x1882114c22902a2) (w 0x38436946218012 0x27d619785b693e7 0x119c4fbc4eb092d 0x27ee00586ae93f3)))) (q (q (q (w 0x1afa4fec4790a41 0x1f24ffc80d0016 0x2762500c0510092 0xf741ca4a038bc2) (w 0x281e2638518940b 0x1f2504c26b0539 0x1240058a0b86e2 0xd942254a0d80a2)) (q (w 0x3e423e871e941f 0xd1428c4a1181e6 0x2856264847a9427 0xa94155878f0f4e) (w 0x28661f3844a942f 0x12dc25e85a5100d 0x28762c2897c9437 0x89250fc7bf0f66))) (q (q (w 0x89610186050cb6 0xa8414b82650be1 0x13241f389d49443 0x168c25e82249447) (w 0x12f42d142258b52 0x289e2c485a6944b 0x171a514ca010f49 0xe4a515c183030e)) (q (w 0x7ca516c2a9054a 0x1acc26d4a2f83a6 0x1a3a518c4b70caa 0x28ce1b6868f8caa) (w 0x19da26dc16509b5 0xa9400d82bd0c12 0x28de0e981ee946b 0x27624c5c2731315))))) (q (q (q (q (w 0x12ec23e4a3984ee 0x289625b8a249477 0x182a51ec1630b51 0x289a305c4d5056e) (w 0x242c2d14a3f8432 0x25a520c4d5062e 0x6044b246218c42 0x119c23e4a43830e)) (q (w 0xcfc1a28496948b 0x157411d8a36948f 0x292e18b82bc9493 0x11ea26dc31b09b5) (w 0x8ec47d4a4d88ce 0xc842404a4f8aba 0x2241f94a51863a 0x1a1c32c86010d3e))) (q (q (w 0x7cc2a385b694a7 0x12f425c85c494ab 0x93c2c685c894af 0x296e2f0877a94b3) (w 0x11ea52ec8111026 0x157452a4a5f8642 0x29862b187be94ab 0x1712531c4c70b65)) (q (w 0x29962108449067a 0x169251dc4b71475 0xa1a533c4d702c6 0x11cc2974a69849e) (w 0x1692536c59d14d7 0xc41564a6f9216 0x135c4628a6694e3 0x29ce00586a094cf)))) (q (q (q (w 0xe4a51ec1651479 0x17e42ea4a75862e 0x29862ae8a6094ef 0x28ba53cc09d0755) (w 0x1de44fd45d98bb2 0x18e031806e93f7 0x171a037c239146d 0xc6c4134a7b8b1a)) (q (w 0x1adc26c4a7d862e 0x8645344a7f8d06 0x2a061238a2e94d3 0x1b12541c2510515) (w 0x28a2542c7cb0016 0x199c12c4a2981c2 0x2a262a185da950f 0x16ea545c3830725))) (q (q (w 0x27451b4a8d8b2a 0x2a462b18239151f 0x1da549c4e90b89 0x47203bc07d0196) (w 0x32e2ab88fb0626 0x476210841b0d05 0x2a56210841b0d0d 0x111a54bc5dd10d5)) (q (w 0xd9c2254a9987ce 0x2a7611c81ea9537 0x168a54fc31708f5 0x130c2364aa18b0e) (w 0xbcc01282ea88db 0x2a8e16882ea804b 0x2a5a552c2150b51 0x161441749f593ea)))))))) (q (q (q (q (q (q (q (w 0x32e4d980ca952f 0x7ba4c6c2731319 0x26fa553c09d0462 0x26cc06585b502ee) (w 0x32e2ab85dd0b22 0x112a4d9c34f0a19 0x290c1454aa986ba 0x291e52384489557)) (q (w 0x209a556c03d05b5 0x125a413c4d5056e 0x291c557c33d0672 0x2ac602386ae948f) (w 0x7e03d801f00f1 0x7ea0d4c1a90519 0x23c1cc4ab3824e 0x87c2d24ab58576))) (q (q (w 0x2ae61b78460956f 0x13ac42f4abb8866 0x2afe2f48852957b 0xb82560c5e30af5) (w 0x132428d4ac386a2 0x17b42ae81f4958b 0x2b1e2b788a883eb 0x29ba564c4030749)) (q (w 0x131c2444acb8992 0x2b3e005869a959b 0x2b2a2bdc5e50af5 0x13242d44ad1843e) (w 0x12cc3a24ad3843e 0x17844544ad58e7a 0x2b661b4852095af 0xbba56dc3690895)))) (q (q (q (w 0x19bc15f4add86ba 0x12c43a24adf8bf6 0x7ea571c73f15c3 0xf5c2524ae5905a) (w 0x11ac2434ae78946 0x180e235860295d3 0x2bae032819300e5 0x142a4d1c19d1345)) (q (w 0x26e44c84aed86ae 0x23aa4dcc12d0a02 0x2122577c22d13b6 0x146a578c2410822) (w 0x2441ca4af38346 0x2bde0b8829895eb 0x27121a1c3430691 0x6644b0434995de))) (q (q (w 0x38c135829b0bae 0x159c4ec49c591d6 0x17544d188e295df 0xa5a57cc26f0bae) (w 0xe8a57dc0e713b6 0x2bfe1dc8afd858e 0x147a580c099133d 0x12b423e4b03835e)) (q (w 0x26434d4b0588ce 0xf8420c8446960f 0x88451e828c9613 0xf141e583949617) (w 0x1e3c2598a16961b 0xaa40488396942f 0x16142974b0f854a 0xe8c01783a69623))))) (q (q (q (q (w 0x2c5606e80a49627 0x2c5e04d82c90749 0xaac15284b308f5 0x2c6e1bd845a9633) (w 0x15b427f82df0945 0xea616383a8963b 0x7aa58fc2410b71 0x120c1d54b21821e)) (q (w 0x2c9621a85d69647 0x2a8a40dc55b1035 0x8fc2da4025804a 0x2a8e27085590b22) (w 0x22ba593c62f0209 0xb1c2444b2988d6 0x2cb61dc8b129657 0x2bba4c7c5e9131d))) (q (q (w 0x15a42bb4aef8bba 0x15441dd89b4965f 0x3ec0d1813a9663 0x2cd64ed829c9667) (w 0x117259bc32b09c9 0x10cc22c4b3981ca 0x2cf629f85769677 0xea259fc2c70909)) (q (w 0x36c47643a98abe 0x2d0e263881a9683 0x2c825a2c37508b5 0x2144334b218472) (w 0x2d2616383a4968f 0x122a5a5c17b09cd 0x10cc22d4b4d88d6 0x2d462ad8af0969f)))) (q (q (q (w 0x2d4e1a6834f0bad 0xca41d185450b65 0x312192c55b064a 0x8844744b5580ae) (w 0x2d5e072845a91d3 0xf6a5acc17909cd 0x87c0ef4b5b87f2 0x2d7e07d848896bb)) (q (w 0x11ea5b0c3e70725 0x2d8e15582a5095e 0x14825b2c12b0279 0xed25b3c5bb098e) (w 0x232a5b4c2a9054e 0x13f25b5c2a9054e 0x15bc4944b6d8316 0x13a45b7c5911253))) (q (q (w 0x9dc0fd4b71882e 0x100c2ad83a296e7 0x100c2ef883696eb 0x9340d1828496ef) (w 0x2dee0e481e096f3 0x259a57bcaf710d5 0x15ac4c14b7d8aa6 0x74c2b081f09307)) (q (w 0xaac15389f696ff 0x2dfe0878b7e93ef 0xa1a5c0c04b0279 0x1241764b83843e) (w 0x1ee400586aa970b 0x9c613889e4970f 0x7b24f2c1990a19 0x21c25c4c10f03aa)))))) (q (q (q (q (q (w 0x15c40fd4871836a 0x2e361c083b49717 0x2e3e19083c505fd 0x46a468c57111a1) (w 0x62c0914b918062 0x1e425c9c4970936 0xdc44d84b9588d6 0x57411a8a8c9363)) (q (w 0x22c0498608951b 0x244e1f389128117 0x2e5e382800b0d91 0x151429f85df12c5) (w 0x15140f485ba9733 0x2b1a0f4c5490a6e 0x8340ae4ac784de 0x2e6e2db85b302f2))) (q (q (w 0x2e76400800b0d85 0x860168021026d 0x4ea3b5c76b03c1 0x2e7e0238109037a) (w 0x1912432c40110c9 0x5a42d44ba1964e 0x67c1ac850a9747 0x88c5d181de833f)) (q (w 0x2e8e2a3898686b3 0x2e9607980f716b9 0x1a5a5d3cb950e1d 0xefc5604ba98132) (w 0x2eb61308ab29757 0xeac5d7c3dd11b1 0x158c04f88b69763 0x19ce3398a4a9767)))) (q (q (q (w 0x7aa4c6c5711319 0x65409c4bb58462 0x1cac1c08b10976f 0x3dc2b1855d0e32) (w 0x43434b4bb981f2 0x2ea40e98bb903e2 0x1a5c0868bb49773 0x15bc13b81fb024e)) (q (w 0x74c3928bb90e5a 0xeca5d4c71b1752 0x25ba5dac5db082e 0x2ea4387496f825a) (w 0x218643083b29753 0x16d25dcc00b0d2d 0x248a5ddc40709ca 0x8542dd4115822a))) (q (q (w 0xa341ee8bbd898e 0xda406f844b0a42 0x43c4cd4bbf835e 0x2f0632c86889337) (w 0x255a5e1c1070271 0x107c4ab4bc5882e 0x3d44b94bc78b0a 0x107c2e2497381f2)) (q (w 0x17944774bc98b0a 0x2f2e1de871891df 0x28425e6c3e71071 0x2e225e7c71f0992) (w 0x1c425e8c5610456 0x22b25d2cba9174a 0x36c2234bd38ad6 0x14441d7844497ab))))) (q (q (q (q (w 0x1c8425884990936 0x157c163848508d6 0x1c7426384c90e3e 0x3d41ee84050b46) (w 0xb1c1d54bd781f2 0x12cc5e74bd98abe 0x1c9c5eb8bd90e3e 0x21407c852f06fe)) (q (w 0x1c645e9872903c6 0x2ea438880f301ee 0x11ac20788b8979f 0x1c7c2af82c717b2) (w 0x1c9c25884b30e42 0x1a5a5ebc59b0e4a 0x12cc38f88af0222 0x78a5edc5490e4e))) (q (q (w 0x3dc5ed8bd7010a 0x2f5e5d4871101e6 0x15541de85670af9 0x1cb45eb872917b7) (w 0x1c825ebc70f0b0a 0xb4c2748499174e 0x3e407a83b5176a 0x167c50882650ade)) (q (w 0x1c4407980f703be 0x1cb429285831752 0x2e943898bd70b0a 0x12125d2c719179e) (w 0x75c0fd4ba78652 0x2ea424f8710979f 0xefc2bb449f8dda 0x2e9624f8ba48aef)))) (q (q (q (w 0x13925ebc3e70729 0x283a5eec33302f6 0x3dc0f14a0f87ca 0x2f7e5d4871101e6) (w 0x15e25f0c35d05d5 0x10442db4be38ad6 0x2f9e2a283aa97cb 0x250a5e5c49f1795)) (q (w 0x2f2c43d4943810a 0x1cac24f87190ab6 0x6dc4aa4bcb974a 0x2fae1a6846297d3) (w 0x3dc1c2858b0a5d 0xc641f94bed81f2 0x236e20f88da97df 0x26d61bf83b91369))) (q (q (w 0x1cac24f87190ab6 0x12c44b94bf1974a 0x13943878b950e42 0x206c199817b0e4e) (w 0x14bc1d8858305a6 0x39406380f917e2 0x1cac24f87190822 0x77c10a8085174a)) (q (w 0x1c445ef80f701e6 0x25ce5e587291752 0x1a5e36680510d2d 0x17041458727035e) (w 0x21420880e5018e 0x1c440ef821517be 0x2fc607b80f31752 0x3e45f889b50a5d))))))) (q (q (q (q (q (q (w 0x1cac24f87190ab6 0x2f7c07b8085174a 0x36434b49b592e6 0x1c7407280c7136a) (w 0x10440ef821511b6 0x3cc07b8bdf010a 0x127c38c8ba50e56 0x1a5e3768ba90e22)) (q (w 0x98c1d58b350659 0x16e4059854502f6 0x90406380c30b6e 0x156c3928bdf010a) (w 0x127c38c84030bda 0xcb60758ba50e56 0xecc331825304d1 0x77c32dc2270cb6))) (q (q (w 0x1c4c196871d083e 0x51407980f70d2e 0x1c445d2814f0292 0x51432d46639752) (w 0x107c5d2814f0292 0xce429288ca828b 0x1a7432a814994ca 0x3742248bef0632)) (q (w 0x107c5f681df028a 0x1c8c38a80f301ee 0x2ea4388849f174a 0x25ba0a2c6630dda) (w 0x1c840ae814f8ae2 0x13a402a80b30e3e 0x31c06188830962 0xc8418c85210a3a)))) (q (q (q (w 0x195439382150506 0xfbc366869d03be 0x108c06b80d9010a 0x25cc4da8bdf084a) (w 0x51438e832d0e26 0x1c9407b866307ba 0x2e94391871501e6 0x1bb45d48711093e)) (q (w 0x77a0a2cbcb0e52 0x3dc201884f042a 0x127c38c855b01e6 0x2ea43888ba50e56) (w 0x2842196c1450e5a 0x2ee21f7c71f0966 0x2f645ca838b05be 0x196e39284b10e42))) (q (q (w 0x574331c1d71241 0x11ac09584a50a02 0x1a5e392826f0ade 0xbbc20b835d0891) (w 0xb4c163804d0bb6 0x1c8424c849b09d2 0x196c5df86cd0d2e 0xfbc26f84e104de)) (q (w 0x374393870f0ade 0x2bc420884c70e26 0x77c04282151036 0x1644196871d03c6) (w 0x3d437681450e5a 0x3e4079872501ee 0x1cac24f87190ab6 0x1c445e58729174a))))) (q (q (q (q (w 0x25fc43040f39752 0x15c40fd854b076e 0x155443d40f5883e 0x3ce079871a81ef) (w 0x87c07cc3e71265 0xcb620985b2828b 0xfbe077837b1401 0x11a224fc2ab0d15)) (q (w 0xccc5a544698556 0x136e28b84da8667 0x2a8a32dcb0f0de9 0x159c477468b8bc2) (w 0x1b3625789ae8d2f 0x2b9a376c4af12c9 0x157c57f470f8ad2 0xc9619383248e23))) (q (q (w 0x2e22389c4b7171d 0xee43a847158ac2 0x1c6e25689f88e33 0x209a38ec4af1489) (w 0x16444fa471f87d6 0x1c8e2b0899a8e43 0x27a2392c53113ad 0x158c5534727896e)) (q (w 0x1cae2b889b88e53 0x299a396c4b31429 0x15bc57c475182c2 0x220e2b68a76904f) (w 0x182a390c5dd0e41 0x9d4395460b87d6 0x23be18c8a408e57 0x1b9a4b7c3eb14f9)))) (q (q (q (w 0x293a4b9c747009a 0xf9417f497f820e 0x1514591499b87be 0x10442db85b914aa) (w 0xeaa4d7c09d048e 0x16e42a28177166e 0x274123886314aa 0x31a4dac55b0822)) (q (w 0x275e2dc89b997ba 0x2b7a4f4c10103c5 0x177c45a49f581e6 0x28461bd846293f3) (w 0x29ca50ac56f1471 0xdc0914a398fd2 0x29161c283b29483 0x19bc32a8a558832))) (q (q (w 0x1a942144a67857a 0x1eac4058a738cae 0x2a8e265847a94fb 0x2a9e17f83e30725) (w 0x2b7e1f588f90725 0x176a573c4c91609 0x23144be4af18a02 0x2c00648c58992)) (q (w 0x2fac22e4af98dc6 0x22d62ee88b495ff 0x16ea587c3e70889 0xf2c2224b238816) (w 0x62c28f4b35878e 0x10c422f4b4b8302 0x9ac4b14b8986de 0x2e960958990971f)))))) (q (q (q (q (q (w 0x146428f81650e4d 0x2ea611085a68e4f 0x22120d4c0d90351 0x11fc23e831f099a) (w 0xb245c24bb981e6 0x162c21185c4970b 0x1a0634082dc9797 0x3cc21184251109)) (q (w 0x2f7e0e585bc97bb 0x2fae1bc83730015 0xeaa5f6c5df1429 0x111a5f8c5350a92) (w 0x25b25f9c4490632 0x3cc3d4496d81e6 0x17ee07985fa8f53 0x17fa004c0f30011))) (q (q (w 0x3cc30445ff81e6 0x180607986008c13 0x1922303c0f30c0d 0x3cc325464981e6) (w 0x191607986448c97 0x1902302c0f30c09 0x3cc0a8464181e6 0x896079822482a3)) (q (w 0x8a2442c0f31109 0x3cc529422981e6 0x1886079862094a7 0x1daa51ac0f31469) (w 0x3cc045476b81e6 0x3ce0798ba08117 0x1a7a5d0c21f11b1 0x2fbe5f78bf58cb2)))) (q (q (q (w 0x2fde3e28b290f8d 0x2fe6303863d0245 0x18325fdc46b1399 0x48a306c0450bf6) (w 0x22d25fec6450c72 0x107c22348b58ace 0x1f6c00586f697ff 0x300e30482fe9803)) (q (w 0x301620983ff172d 0x301e09f804b0d91 0x302609f80230271 0x5e60bd8179018d) (w 0x302e32a869d07d9 0x77c0f08019091d 0x171419d8518891f 0x7742404c0d89e2))) (q (q (w 0x107420c8686981f 0x304e13785da9823 0x30562b1809f0755 0x12aa60bc3bf0fb5) (w 0x15c45fd4c198256 0x12fc2af8b3e9837 0x246c3364b3f8986 0x307e0958742983b)) (q (w 0x3086343867d05b9 0x2002611c5510b69 0x2140524c258962 0x2b162758ac4984f) (w 0x308e25f84c51845 0xdaa614c091014d 0x109418d868f8d1e 0x218428f8bcb083e))))) (q (q (q (q (w 0x1e6425a84eb1352 0x30b641187ca9857 0x161440685d7082e 0x1ee426083dd0b4e) (w 0x30be404829b042a 0x2212618cbc90f95 0x21c51a4c3389a2 0x308e2f58c22986b)) (q (w 0x200261bc12f03f5 0x2444334c3992e2 0x30ee15a87b90f96 0x14c42dac2410b69) (w 0x98c25f85e115ae 0x174a61ec4c50982 0x30fe26284c10ade 0x3106052808517b1))) (q (q (w 0x105c621c56f0bb5 0xda45cb80db0892 0x2be461f85e71802 0xc1c188830d0382) (w 0x130413187431002 0x13142da4c3f898a 0x21622dac809097e 0x68c2f68c0106d2)) (q (w 0xc4418681c115f2 0x1d0c40084eb060e 0x7ea622cc3f101a 0x156451c89650242) (w 0x31142da85310a72 0xc1c188830d04c6 0x2004612880909d6 0x308a2dacc3f101a)))) (q (q (q (w 0x20242da88050482 0xefc6188c008b6b 0xc4418683070afe 0x30bc22f4c2389d6) (w 0x1fa43ed8b3f01d6 0x105c264835d06d2 0x13ac4ab89a910b2 0x308c40285850b36)) (q (w 0x20346118805184a 0x70457c8801187e 0x1d0c1838311061a 0x308e2da81a304c6) (w 0x30041f3841f17a9 0x2cfc2f787b90f96 0x12b425887e9100a 0x2f56188830d060e))) (q (q (w 0x17bc60083690a3d 0x13ac188830d060e 0x740f24c2597aa 0x20e443385a11186) (w 0x2c3432b86a5084e 0x1c8c3dc875f0122 0x133c1b187e9167e 0x255c4d488590992)) (q (w 0x309440285f10876 0x1e6425f84b517aa 0x20042c2859b09d6 0x308c14a8b97101a) (w 0x70457c8c3f0b6a 0xc3418381a30e86 0x17bc4dd430d8622 0x15c460f84a486c7))))))))) (q (q (q (q (q (q (q (q (w 0x1fd42dac4c10986 0x1824340430d861a 0x1a9616983b68d03 0x2022391c5710956) (w 0x130c4e64af99036 0x2f562b889cd8982 0x12fc26285510b65 0x121c5c88484983f)) (q (w 0x308e2b68ad69723 0x3096179837b038d 0x24f626084c51279 0x16ca617c40508bd) (w 0x30c625f84c50ab6 0x5643f4886d090d 0x30fe26184bf02b6 0x130c26085711831))) (q (q (w 0x311606c87049833 0x68c40084b11855 0xa2a615c5b50fea 0xc343bc81a3188a) (w 0x30aa622c7cb1856 0x1de43828c4781b2 0x1de40d1828d061a 0xf7446d4c49861a)) (q (w 0x202459185bb0fb6 0x85425f84c5043e 0x1d7c61381ee9897 0x312410a827f1896) (w 0x1de43e58c450e0a 0x31162a08531061a 0x131410a821f15f1 0x15bc4064af9897e)))) (q (q (q (w 0x2443824c45988a 0x14844004c4990ce 0x313606e87049897 0x1ee4627c0910149) (w 0xa32628caf904fe 0x68c3828c51188e 0x176a623c30d0ef2 0x311c4068c51886a)) (q (w 0x314e26084c5049a 0x20340e380691855 0x202420585b90bbe 0x314c1428215043e) (w 0x68c25f815902aa 0xa2a615c30d0ef2 0xc343bc81a3189a 0x1ee2629cc2b0fb6))) (q (q (w 0xc343bc8af91046 0x311c40685db082e 0x13042628c53049a 0xa32623cc450f96) (w 0x30ac3ed8c47189a 0xc343bc81a30f96 0x2de43bc4c2b988a 0x74c0fd4b79861a)) (q (w 0x1d7c6228b79188f 0x158461f4b799856 0x207c3364c3f8fd2 0x3072622c2150ebe) (w 0x2de260ec21503a6 0x11f25bccc2b188a 0x23ea622c16702d6 0x154444d4c53842a))))) (q (q (q (q (w 0x315610f82849137 0x252262bc18f1109 0x25262b5855703a6 0x31665bc83bf1009) (w 0x316e10b821d0c95 0x25264a48c4f0ebd 0xc343bc87db01ba 0x2de44028c590f72)) (q (w 0x2de440283bd0e0a 0x31401380c298b3 0x241433683dd18bb 0x1d7c3dc80cd01a6) (w 0x15540fd88090496 0x21ec29c85510aae 0x1de40ad81550ad6 0x19b660f88088497))) (q (q (w 0x92a562c4ad1589 0xc345bc880518b2 0xf9c482424b8e0a 0x244415875e96f3) (w 0x1ee41688867090e 0xad426184bf060e 0xf741f3866c9057 0x92e12587428cdb)) (q (w 0x191260fc0dd0515 0x168a62cc1030c5e 0x292c62fc58707c6 0xdac34886710cae) (w 0x148400e8317155e 0x1e6425a847d08f6 0x16d43fa84670346 0x9dc4b14c618992)))) (q (q (q (w 0x13041268b2492c7 0x14c42a081ec964b 0x4be09a812e98c7 0x130c25f8131090d) (w 0x15bc2e841358496 0x31962af81348ba3 0xee436682d31849 0x4bc090830d02aa)) (q (w 0x16d43fa824b02b2 0x30963a18c650fd2 0x2be43af856311f5 0x1c1406e828d042a) (w 0xc343bc81310346 0x30943ed824b0e86 0x3096098848895f3 0x1ee415a8c490f95))) (q (q (w 0x3094165882a9893 0x2be412584bf0262 0xc340ac81550386 0x1d7a415c7cb0e0a) (w 0xb44624802f12ba 0xdec63082ef1012 0x20040e381c300d2 0x1fa425786cd05a6)) (q (w 0x48418381551056 0x1fd40ac824b025e 0xc343ed8af90b6a 0x71e61f874282ab) (w 0x312a168c8670f95 0x20ac3f484af0346 0xc1e1ae85b50fea 0x28c4612c4ef1109)))))) (q (q (q (q (q (w 0x552518c799096a 0x31261868779189a 0x7fc1ef83e71461 0xa34145844b188a) (w 0xad4177835d1892 0x68c38e847f063e 0x2be43dc8159025e 0xb4c4b2834108ce)) (q (w 0x1de40aa84af0d9a 0x1fd441587e9061a 0x55612581210b6a 0xad423c830705dd) (w 0x1b341698159025e 0x16d43fa882b0fd2 0x1ee4168824b0242 0x7ac042815515f2))) (q (q (w 0x92c0988c2b0ebe 0x854624828c825f 0xc343bc81a3025e 0xe6c1c6412f8e86) (w 0x21ec0e988c90a9e 0x130c18884c50ad6 0x4bc40285570262 0x2de43ed41318496)) (q (w 0x155440487b9077e 0x201418687790aa2 0x1c14098875f025e 0x4bc402857f17c6) (w 0x4c457a875e82ab 0xb463e583810e0a 0x20242dd82150519 0x131416883dd07ce)))) (q (q (q (w 0x20142ba81a3097e 0x1de406e8155025e 0x1ee2168c705061a 0x4bc40282d1077a) (w 0xc1e61c880c85a3 0x1fa416887db1756 0x16d43fa8575026a 0x92c09788050242)) (q (w 0x154c09a42d182aa 0x201209ac12f100a 0xb46168812f10f6 0x2de43ed85e3060d) (w 0x15442aa88090f72 0x55409a87e905a2 0x1de4098875f0e0a 0x4842da87f5061a))) (q (q (w 0x1d0c09788050496 0x4c62c285a4825f 0x1fa4264866d0b45 0x20342c288010aa6) (w 0x154440484c1133a 0x15ac2bc85550f72 0x1c1209ac57f182e 0x4d43bc8c1716f2)) (q (w 0x1ee44e0875f0afe 0x15e42a888090aaa 0x2f1c3fa41358ad6 0x200426184c10e1e) (w 0x17bc3ed85e5101a 0x55609a85eb1012 0x92e26483e70b45 0x299a0aac1550f95))))) (q (q (q (q (w 0x25243dc42d1803a 0x1c1406e856b115a 0x17a43ed81550ef2 0x28744064307826a) (w 0x1ee41f385a8861b 0xc1c40484c917b6 0x4d42f187db1002 0x1ee20e3cc1d038e)) (q (w 0x71c3af8b79115a 0xc1c40481550ef2 0x4d42f187db0e0a 0x181c31e41c78ace) (w 0x4d421d85f48623 0x305c0e3830702aa 0x20020e3c56b0afa 0x2de43ed85e3061a))) (q (q (w 0x1d7c3f487b9043e 0x71c2ab85530aaa 0x20240aa8779026a 0x25b209ac705060e) (w 0x3ec0f2415587c2 0xc1e1268a96838f 0xc3626684cb1109 0x1304262856f1259)) (q (w 0xf7e131829e8737 0x17122bac1cb03bd 0x1aca336c42109ea 0xb5c36646b38c0a) (w 0x24b604888a09057 0x2c8a4a4c24f14f5 0x12fc262855d048e 0x299e1dc8b1a9463)))) (q (q (q (w 0x314257cca310ebd 0x15bc26084c504ee 0x161c1e285a29647 0x11241f089dc97b7) (w 0x86c2d24c17888e 0x11e40ef4c1d8b12 0x30e65ea87f49857 0xec43fa82d31831)) (q (w 0x312e2588c389893 0x3122592c5df1649 0x20042e5826909d6 0x2c8c4064c498e86) (w 0x30c2624cc49189b 0x312c4024c318806 0x312e3a18801026a 0x30e4630c4eb10c1))) (q (q (w 0x2034632c7431002 0x2c964048c49164a 0x1f2a624c1631109 0x3142592c7db164a) (w 0x93426084c50ade 0x31463ed8c65101a 0x1f6c62888211899 0x179c1cd4b25964a)) (q (w 0x2c9659287ca8737 0x1fa443685610919 0x31464ee844890db 0x219a632cc650f95) (w 0xb4423d4c67856a 0x1e6425a871d08ce 0x2cfc3f48135100a 0x16ec10a828d0a2e))))))) (q (q (q (q (q (q (w 0x1f2c61687b90ab6 0xf745f984bf098a 0x374224835f088e 0xb4659288010e0a) (w 0x2b5c3bc89cd0fea 0x1304632880d0ade 0x2024625824d0e86 0x222c61e880c95af)) (q (w 0x16d43fa82d10ef2 0x312c4008ad71012 0x292c45e82bc85a3 0x119c582872d003a) (w 0x19c459f87e90992 0x2f543fa82550cca 0x17e413d87b9100a 0x20342b7824d0ba6))) (q (q (w 0x200409a84c1098a 0xb442cd8b250876 0x9566328c2d0e86 0x15bc26084c511b9) (w 0x14945da4671901a 0x35c51082150b4a 0x10ec09784c1098a 0x15bc168859b164a)) (q (w 0x19ca45ec265026a 0x11245f98a4707c2 0x19c42fc88bd088e 0x119c582872d003a) (w 0x1ee459f87e90992 0x1f2c2da87f51046 0x166c21d8799096a 0x2c9412a8821101a)))) (q (q (q (w 0x4d440282d11002 0xb4606e8b8284ab 0x2be212acc4b04a9 0x1a7c1f845b58122) (w 0x12d421286718cb2 0x1742339c2550f32 0x174626084c50bbe 0x219c41c831d0ce5)) (q (w 0x203421187050b6a 0x105c40487db0ba2 0xc6428f45b584aa 0x1e6425a82811816) (w 0xc8428c46739002 0xa340d58bdd0632 0x170c128824f0ce6 0x10944008799096a))) (q (q (w 0x116a339c2550846 0x147c1ae869f8772 0x105c40080d70502 0x17b43bc840304aa) (w 0x21438c48bd9862 0x170c45e80a511bb 0x105c2e8880d0e0a 0x20bc61c48bd84aa)) (q (w 0x1d7c46e81e10a4e 0x16ec10a88bd1462 0x16d43dc84030ab6 0x12fc26285d1101a) (w 0x95420b87431002 0x19c22dac7db1012 0x16d43e545d1863a 0x20342b7893c8b6b))))) (q (q (q (q (w 0x9543e588bd883e 0x22f412a45b58b6a 0x121461d875e917b 0x1fa461f8559167e) (w 0x12fc40485b50966 0x1c1409a88050986 0x1fd22dac7431002 0x182416982d71832)) (q (w 0x1e64044808f171a 0x117a404c7430e0a 0x20e41ee893d86f6 0x108c56f82ff1012) (w 0x20342f98585084a 0x9ec06c86e31646 0x95420b8799096a 0x4d42da87050b36))) (q (q (w 0x1b8e06b87cb0702 0x1b8c3bc8239124d 0x21b2404c0d7025e 0x2f6c54584c9056a) (w 0x12fc0ad8159078a 0x16d412a87430986 0x20243ed41599002 0x18cc081848082b7)) (q (w 0x23a42d182ff0722 0x1e6425a8585084a 0x1324382808f04aa 0x56462688010b6a) (w 0x2145bf87e90c16 0x5662da875f0e86 0x1de411c80f1124d 0x2943af812f02b2)))) (q (q (q (w 0x1c143e587db02b6 0x3ec46241598ebe 0x2dfc0f882150fd2 0x16d43a181d3146e) (w 0xc64290415b9002 0x158c04e815a9013 0x9ac2f3829e82b7 0x9540978423101a)) (q (w 0x1d7c0ad87b890db 0x133c605415982b2 0x109421188d90b4a 0x1b8c591880d0b0a) (w 0x1f6c12a8799096a 0x16d410f88010f96 0x1344082415b82b2 0x7944be85a5003a))) (q (q (w 0x18cc1318297042a 0x12d42c2842505fe 0x16d412a812f0f32 0x302c048892d1002) (w 0x8542d288d9099e 0x1094371c263052e 0x21b41cd880d0b0a 0x9540978799096a)) (q (w 0x16d438287cb0fb6 0x1de406b81591002 0xc6428c415b82b6 0x2362436c4cf0b46) (w 0x2032339c5b50ce6 0x93404886731886 0x131410f8287014a 0x1f2c12a84170982)))))) (q (q (q (q (q (w 0x56c0ac85b50e0a 0x108c07586e282b7 0xe6c4068585084a 0x1e6425a815b0ef2) (w 0x1f2c3ed8255025e 0x56440085b50e0a 0x5662648518825f 0x14620adc21516f5)) (q (w 0x4ba12ac9dd099e 0x1922097c7cb117a 0x234a1cdc251049e 0x2444e688670a62) (w 0x1d7c59f87cb0f72 0x12cc3fa87e9187e 0x130c25f812f0962 0x201440087430e0a))) (q (q (w 0x25d4417412f826a 0x12d61c08ade826b 0x12fe2f6840b163d 0x1222260c09b1269) (w 0x18fc09142e585ca 0x131629184988987 0x2a6a2dac4eb12ae 0x63c24c467387d2)) (q (w 0xcec28f46e38312 0x36441a4705868a 0x1d7e21a8bec8e87 0x19223bcc33f0769) (w 0xb5c1da479982ce 0x133c29047b98c12 0xf1454547cb92de 0x1f6e33b82ff057e)))) (q (q (q (w 0x1fa615b8a5f0725 0x1fd633b82bf154d 0x217a1e4c3c90a5d 0x10941d888018682) (w 0x203616b8b8c900b 0x19c245ec0d90089 0x26a416a8bcb0992 0x1482469c71b09d6)) (q (w 0x1324169804115ba 0x2fb43a483b5014e 0x1d14469874b086a 0xe5418e82a5056a) (w 0x1cec1c083970e82 0x29c01c82dc926b 0x1c14343867d076a 0x24d43a28823161a))) (q (q (w 0xe5c1ca831d054a 0x29a49ac7410702 0x280434d496f8082 0x1b3c1bd80e912eb) (w 0x24d40d18745035e 0x28fa49acb150e76 0x2736343864507c6 0x28c61f185870b4d)) (q (w 0x51c0a589cd0e91 0x14bc3a5864717da 0x180430383cd0846 0x105c16a82d705fe) (w 0x1ee43f48823076a 0x1d04399838108ce 0x91c20585d8939b 0x1a3a2ecc0e50aba))))) (q (q (q (q (w 0x1d14264852117b6 0x25d2347c7410e66 0x1b3c1bd868f0346 0xe405480d701b2) (w 0x17643a4860b0d02 0x273441183b5067e 0x11bc0ec83810e76 0x1ccc044808f010a)) (q (w 0xadc1c945d9926a 0x1064304899b05fe 0x208c1da8039083a 0x1d042ec80dd0152) (w 0x24d404780890e66 0x1d7c3c045d98702 0x814323460b8ee2 0x7ec11c883a8d1f))) (q (q (w 0x1a7419f8654926b 0xc7458683f1171a 0x27361c08395072e 0xe041ca843f0149) (w 0x297e212860a9497 0x214545c0fb1539 0xaac3b4839708fe 0x2c1c4e94a9b854a)) (q (w 0x1cc4237823901e2 0x1cec1ca83dd0bb2 0x2a7641183811496 0x274c1ee88ff13a9) (w 0x8e40f580fb01e2 0x288c3a248ff88de 0x7ac07d88ff0e76 0x21452487490472)))) (q (q (q (w 0x17662ec8731153a 0x3c42f6840b13ad 0x274e2c485a491ff 0x27d254ec5190ffd) (w 0x544614aa7802a 0x2b5e1da80a7067e 0x176456fc823161a 0xe5c18e87410e66)) (q (w 0x2b7a57cc381072a 0xe041ca8397063a 0x266c53a844a95bf 0x7f4096887e94eb) (w 0x74425384850916 0x1cfc297857108d6 0x19bc16b83cd08d2 0xafc4fa87db1186))) (q (q (w 0x1cf43a087330702 0x4bc15a833f05a6 0x7f639e856103b2 0x235c08c8a810e91) (w 0xbe42b084290d36 0x46434d47db863e 0x1cfc235848b10ff 0x1ccc3ed86ad0f72)) (q (w 0xad41da833f0ac2 0xed4411873d03fa 0x2142ec83910702 0x7f657c8089011e) (w 0x1f6e1bd85f308bd 0x35c06c85bf0d9e 0xe42cd80a90852 0x1a74354860907e2)))))))) (q (q (q (q (q (q (q (w 0x15cc32a865905fe 0xcfc20b87410e66 0xf7439d8731076a 0x21fc517469d878a) (w 0x1a741f58749048e 0x1cf42b081fd0726 0x22404780850bb2 0x7f61c0882315f2)) (q (w 0x182434eca7505fd 0x37420c80a90072 0x1d04399873103fa 0xcfc57c8089011e) (w 0x1bc4118381076a 0x1cf42b08af9010a 0x1d7c3b3406f8bb2 0x19720fec7650eae))) (q (q (w 0x191a2ecc22702a2 0x90447f465d8c0e 0x161425a82fe8d53 0x17a43fc423084a) (w 0x164c1b7837b0016 0x117c063817b09be 0x12fc12085590b6e 0x4bc07885ed0816)) (q (w 0x23fe06e844a897f 0x27d610e80ff03c9 0x29c05280391179 0xbfa30ac615076a) (w 0xaec30a88bd8ef2 0xe5c18e87410e66 0x208c5868381072a 0x1bc39780910e62)))) (q (q (q (w 0x2443a0873315be 0x2732517c06f0e5e 0xb740e684671622 0xed405380390c12) (w 0x109417f86870cfa 0xaec5868395063a 0xb761c08091072e 0x2e2422f8375159d)) (q (w 0x9942ea859701e2 0xb743a585e70ade 0xe541ee87410e66 0x1bc1c0872f0122) (w 0x28bc41184170e76 0x1d043998adf025e 0x28be037872f0122 0x208a335c66b04a5))) (q (q (w 0x1cbc0488a2f1496 0x8644e9406f80de 0x8ec2f682a0945f 0x12f425d852e94eb) (w 0xce41a085189503 0x2be62c582fe959f 0x172a588c2630535 0x7fc2e44b1f89e6)) (q (w 0x1d7c3f84b238b1a 0x4bc1374b258faa 0xfac1f1868684df 0x2e0e2058770967f) (w 0x1f722bac21b0ae9 0x8540e34b898bbe 0x2f562c989fe838f 0xf1433883211011))))) (q (q (q (q (w 0x99450148098e0a 0x17b43f14a038ade 0x17842ef877097db 0x30645f687809833) (w 0x15bc13285d497db 0xe0404588bc9833 0x293c3ab48bd8dea 0x18c2527c7e10ee2)) (q (w 0x3062616c2bf0cea 0x17843b3874d0b22 0x27e2618c7670e9a 0x46a4fcc56d0a02) (w 0x4bc12f4c3989c2 0x576097815c84bf 0x22fa12ec12f04b9 0x4bc47548bf825e))) (q (q (w 0x8d6097823491d7 0x22e2118c12f0461 0x4bc48648b9825e 0x25860978960921b) (w 0x8ca4dbc12f136d 0x4bc0054233825e 0x262609789888017 0x22224a7c12f129d)) (q (w 0x4bc4ed4889825e 0x28360978a0c93b7 0x32a394c12f0e51 0x4bc41340cb825e) (w 0x2bee0978afa904f 0x27121a4c12f0691 0x4bc5cd49c5825e 0x2b1e0978ac69737)))) (q (q (q (w 0x2a32438c12f10e1 0x4bc5f54a8d825e 0x304e0978c1297d7 0x7aa097c12f11f9) (w 0x14044af48fd921a 0x179c13585d70536 0x30f607586fc9877 0x271261fc1a3052d)) (q (w 0x2c38b49c58bce 0x27544b485a89887 0x235c0e889ec92d3 0x16762ce89ec83a3) (w 0x1f8440c8c3b0ff5 0x30c6618876493db 0x209a61dc75f0e19 0x215e0e985df10ae))) (q (q (w 0x1bba625c00b0d8d 0x43447e406f80de 0x7ec04281270d92 0x98c5e681d30ade) (w 0x23f603786f30e16 0x22415b87b905fd 0x2ad41ca8393145a 0x38c3bd4c4d8702)) (q (w 0x2e960e98ba498cb 0x1dea4f9c0e313e5 0x40a634c7f7174a 0x132451185a902ce) (w 0x1dfc5d287fa98d7 0x1a1c3178c6918d6 0x2ad41c98c4d056e 0x10740ec83811536)))))) (q (q (q (q (q (w 0x23f603788fd0832 0x24d40958c4d0ff9 0x2f340e98263010a 0x23f438688190f02) (w 0x23f620c841d00de 0x15bc4c3890d0535 0x30f42f3826b03a6 0x24d6379870d0dfa)) (q (w 0x27b24c3c2771715 0x1de453949ed9082 0x2a6c1c982b7174b 0x52c0914a9b8702) (w 0xb5c303865d0c7a 0x18f623388430932 0x52c0c5882b0cb9 0x1ee4360863d09fa))) (q (q (w 0x14bc55a839500fe 0x14ba0c5c4670702 0x62a27ec4670c7a 0x24e43f0463d83b2) (w 0x20ae13185d70bce 0x13a441589390efd 0x2ad41ca807f09fa 0x18f423383810a5e)) (q (w 0x27b43bf44fd83b2 0xf3427e8c691272 0x105c54d82fb05fa 0x21454589d485fb) (w 0x1e0440984c91072 0x1bc49a82fd1032 0xb4c1da42fd91fa 0x18f60ee85a889fb)))) (q (q (q (w 0x2f343838a230992 0x1d82415c70b0de2 0x18bc63548fd8122 0x1d945b082b71822) (w 0x24404788fd0e9e 0xbf41c0882b1496 0xa7c2cc88709057 0x1bf461e85e71832)) (q (w 0x2444e28756926b 0x1bc13189351072 0x20ac17e8417126b 0x1d3457a86f29057) (w 0x1d9c57a870c938b 0xbf44e2882b13db 0x13244b442fd8702 0x29cc19d8a129057))) (q (q (w 0x97a4b4c4c917b6 0x8de14f82a1046e 0x6ec486825f0535 0x275211bc237036a) (w 0x2c843f5463d8c7a 0x283c4614a13810a 0x61c1124a8b854a 0x1cd43e58519147a)) (q (w 0x110400d82a51186 0x10740ec82259516 0xe045b0801b0832 0x1fba3e5c06f1426) (w 0x1bc04287cb1642 0x1f2e17e8381072a 0x8da509cb210fa9 0x2140718a130bce))))) (q (q (q (q (w 0x2c843f8423780de 0x1bc17e8237010a 0x198a11bc8390f96 0x6d40dd887111c6) (w 0x1f2e071826b1442 0x5fc2c4831f1865 0x8544b085a70b52 0x1bc2b987ca9427)) (q (w 0x2d843838a130876 0x1f2e1c086f50e16 0x1d945b082250ec1 0x10643e5808f0122) (w 0x27b2112c381083a 0x89420b8381126a 0xbf411b838113da 0xa840dd825e844b))) (q (q (w 0x89441c42378536 0x131c55281f2844b 0xad424584890a96 0x43c3bf80850726) (w 0xe044e285610e62 0x20e417e82250ee6 0xbdc17c8428844b 0x105c501822485fb)) (q (w 0x21435487568853 0x1f2e43882968d53 0x754071893584ba 0x2140f581ef020e) (w 0x27b42ae823b1072 0x1bc11283810852 0x10a6005869a83ab 0x284e12f8871053d)))) (q (q (q (w 0x2eea510c31f0a31 0x21c44448bd10b2a 0x8ec53a81b50daa 0x96c43846d58aba) (w 0x273a51ec2a10536 0x28f411789b710e2 0x273e0428894845f 0x75441c8381138a)) (q (w 0x15644eb41d5844a 0x84a112c5910b6e 0x3260ae81d70192 0x1ee24e2c80d0e01) (w 0xe04378875b0112 0x10ec2b985f894eb 0x412545c1d504f6 0x77c1ac862f08f2))) (q (q (w 0x169c18f85271822 0x1d24397821f0b52 0x2a6e10f85a886b3 0x2a430480390769) (w 0x2a961c080dd0112 0x209c13b88a31239 0x21420b81d30ade 0x77a413ca8b1072)) (q (w 0x23dc38548a38a4e 0x1c2a55acaa514ea 0xbfc18b84b511fe 0x160c0fd812b156a) (w 0x28b413b85d50a8e 0x20e41c083930036 0x105c41383590ade 0x6c5168419083a))))))) (q (q (q (q (q (q (w 0x75441c83810726 0x23dc37843599516 0xc5c17f48278e16 0x6c51688ff154a) (w 0x23de41c83810726 0x106447b83590e19 0xbba1acc1d5083a 0x87432448ff809a)) (q (w 0x20ac3834a8b842e 0x2e9255acb7f0dfe 0x2c861c08a2d06b2 0x304c27485190fd5) (w 0x15bc10a81eb020e 0x12d43f885a90b06 0x2c8415b8317063e 0x21420b806f16fe))) (q (q (w 0x2d861c083931072 0x2a413f82830321 0x13e401e80390076 0x190c35e8645076a) (w 0x62c238852f0cba 0x28fc51680851056 0x7641c083930036 0x20e40448ba90b4e)) (q (w 0x1bc55a810d0d42 0x8540f7856103d6 0x74c41c80850b4e 0x2d8417d83cd17b6) (w 0x2443ab403b83aa 0x87c615418b8dfa 0x209c37885271536 0xd140ac876089f3)))) (q (q (q (w 0x13e40488a730676 0xe4c5168359056e 0xe0401d81d51072 0x13e65af81de82b3) (w 0x2e5453a86ad05f9 0x2a6c3ac83b505a6 0xd640ac8b21063e 0xe041c9801b145a)) (q (w 0x1bc01d81d51072 0x28b44b4876082b3 0x209c04882f906b2 0x75441c8159079a) (w 0x29d43fa42fd8076 0x1d641c082d3172a 0x209c04882fd076a 0x56417d82f9079a))) (q (q (w 0xe4c00d8a2d00de 0xec0ea88390702 0x56645185a68077 0x131c2d3852709f1) (w 0xbf6616810485f7 0x49c3588231103d 0x74c2b7827703f6 0xec40c874906b3)) (q (w 0xe54048870a89f3 0xe0401d84f90eca 0x107420c88f68077 0xe044e7839489f3) (w 0x119c23f46438076 0x1af647e87068cbb 0x1e6c19480e508bd 0x24437f47f58b66))))) (q (q (q (q (w 0x1392415c759104f 0x31c2dd805500ae 0x15b413c8af091ef 0x25a627485d691fb) (w 0x38422583690d95 0x1745cb4a2d81ae 0x30c05980b502ba 0x13fc11a8c05018e)) (q (w 0x288202ec59111fa 0x12c17688bd06ba 0xed436482d305ae 0x13a4516805d0e02) (w 0x1bc413b85db0d7a 0x15cc1c7806f0782 0x10ec2b78591082e 0xad441c80850832))) (q (q (w 0xf0627c83810726 0x13e61c086bd0729 0x1d0c11280ef0da1 0x177c20586f1046a) (w 0x3bc41a86ca9443 0x24411a822501ae 0x276412682751442 0x2140c5840b0bbe)) (q (w 0x8962b784f91072 0x12a41ae81a304ad 0x95e09582ef1812 0x75420b83c10449) (w 0x190c4f686430076 0x23c552403b8702 0x43c18184e483ab 0x235447d85bb020e)))) (q (q (q (w 0x8962ae8591048e 0xf74037835986b2 0x12021e0c03b07ce 0x43c5a644f98992) (w 0x12743eb46438ac2 0xd140fd81210256 0x15bc5398277067e 0xf141f589ed8f16)) (q (w 0xf0439d81d30076 0x288411287e09443 0xf0439d803b07ba 0x29cc19f8b8c844b) (w 0x8c440f82a31443 0xf1413b81fb024e 0xec03783eb0ade 0x8c41a34a2d83a6))) (q (q (w 0x28b21a3c27504de 0x215c3a443c18782 0xf7411283c106b2 0x29ca112c4170076) (w 0xd661e283e707d6 0x8dc116823d1425 0x6dc03942378bce 0x30406380d1046a)) (q (w 0x194039423d80a2 0x215e1e28a728783 0x1bc40eac1d51495 0x10741f3899b1862) (w 0x8943a7803b082e 0x28b602180a89427 0xe043bc88570075 0xec1f58a130e9e)))))) (q (q (q (q (q (w 0x89450981fd044a 0x27b42d08b7a844b 0xd141e287dd0a32 0x7640c583590676) (w 0x1cec3c583eb044a 0x2c0a1acc03b07ce 0x176c2d0c70709d2 0x38c2c886cb0de6)) (q (w 0x244385827701c2 0x168436548578ade 0x164413b80e10bb6 0x38c525870b0de6) (w 0x15bc21e841710ae 0x27122d0c2250076 0x9dc2c885db00ba 0x214048808b0e16))) (q (q (w 0x10744cd856f082e 0x1684112803b0cb6 0x78c0e58bb880bb 0x147c23c8471034a) (w 0x1bcc38387270a32 0x9dc2ed85e109d2 0x292c3858591142a 0x107420b8381072e)) (q (w 0xf9402e856f0cb6 0x89401d83c5087a 0x62c3c589cc80bb 0xd6411281d900ba) (w 0x22e059815c80bb 0x8d406380c300aa 0x8da1f2c8fd06b3 0xf14510423781ca)))) (q (q (q (w 0xec1f5805d0876 0x273221ec2250cb6 0x17421d82250122 0x1c9e61d870a8b43) (w 0x10f4393865b0b41 0x1d2202ec05d044a 0x280c39842258ebe 0x43c47d443d8e92)) (q (w 0x9b40ae45a18ac2 0x1de453e426d84e6 0xf9c1f583c50702 0x1afa393c05d0076) (w 0x15740e9823b1236 0x215e3c088190ece 0x2fb447ec0f1045d 0x215c0488a4b0fc6))) (q (q (w 0x1c9c40c874b0f02 0x266a42bc05d0e1a 0xe5a0eac41d03aa 0x2144cdc671063a) (w 0xf141c088950ef2 0x1c9c40c87ab0076 0x1c3442b81d500ba 0x1de601d805d0f56)) (q (w 0x1eac0ea87271399 0x1d9c048805d0076 0x17438688570ef2 0x17605987ca8077) (w 0x7ac2a3810f11ed 0x7562ae824703de 0x32201dc03b1045 0x99414c81b50376))))) (q (q (q (q (w 0x10dc21c89fa8193 0x1de608388fa8e4f 0x1f406381b70469 0xa223e5c37700ae) (w 0x26436448579486 0x23fe1bd88fe938b 0x273610e80ff03bd 0x1d24f6c4371801)) (q (w 0x26540ae4a1380ca 0x107c4114995846a 0x21d2525c03b1443 0x754083805f0a8e) (w 0x15740f580c703de 0xe4444741d5903e 0x13244be8939042a 0x2145bf86ff0e0e))) (q (q (w 0x223e3c886c690eb 0x8e440f8a370a6a 0x2ad60958b8a954b 0xb4c43f87b91549) (w 0x2240428381054e 0x1bc2c28875011e 0x21d61c083b50076 0x243c552c81f0d5d)) (q (w 0x74c3dc8775131a 0x1bcc43f8089011e 0x1bc1c088750ed2 0x17406148758076) (w 0x2cc438892695e3 0x1bc11c80c30472 0x38c1c0839507ba 0x234c55a86c69607)))) (q (q (q (w 0x249c35081a30d86 0x2642d081d304c6 0x12d4152806f0472 0x2c8601d80e30b0a) (w 0x2c0a469c1a311a5 0xe041cb83951642 0x24d2581c8751496 0x73c3dc49358166)) (q (w 0x167426b8bdd0eea 0x243c2d2817f131a 0x1dcc15d8aa5042a 0xa942c2838116fe) (w 0x26435741cf83a6 0xa9443f8b03039e 0xe0443a8397072a 0xec2c284b500de))) (q (q (w 0x1e442a581fa839f 0x167613185710256 0x167243ac9350185 0x23c53a83b505a6) (w 0x1d3443f806f0702 0x73c01d86f10e9e 0x49c60487168b3b 0x1c5a487c961036a)) (q (w 0x6ec49a80c5004e 0x98c487829715e2 0x3ac2ce839507ba 0xe040e787570e9a) (w 0x17a0e7ca4b00de 0x2fc14b83310382 0x43449a825d10ea 0x8e407181eb020e)))))))))) (q (q (w 0x7522cec0850663 0x1dfc1238b8301ca 0x756042859d0ee2 0x1b522ceca491081) (w 0x29243f046d58bda 0x4340fa86b09083 0x22dc35841f583d6 0x49c0e981fb0a62)) (w 0x7d411d895f04c2 0x1bda0fac59d1082 0x2ceca4f021a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(5,119860593524869),(6,9664757776),(15,7674638256168252850309),(16,792726454291046533),(18,8412688191693260423366),(29,4649124500410815144021),(46,7121298999746523037851),(49,5476443726140886613743508215889926),(55,756671264831758421),(59,936845489248239752),(69,11678351515),(100,77380661420819881385074849),(101,9408979025202096021672),(121,32040223829836485148057604),(122,8523251537251001966679),(123,16711876821),(124,4612122914324513988628),(129,1315079681447600132),(130,1315106069726666756),(138,1139536614974202029),(142,122408425186410819356295234),(145,161631296610310),(146,161635054764071),(151,1040433780048076967),(152,69827377856572),(154,38387564232378275183771710),(162,4612122914324849532948),(164,4685909891720273322016),(167,130857387729071),(168,1806001728584532012),(170,21104030009139818081447655068085469228),(172,563000534983155748),(173,103915861745684),(174,12483674284),(188,1067474069577007252),(197,1008905279020638229),(207,16040902799),(212,292766964148019217),(227,103914922221588),(231,2535600813986337435464735776047156),(232,556723056312691700120379156987992248582162),(234,6678482531196047196181),(244,626468994951359375908892221589),(245,103366241058964),(250,58337349278950249745612864),(254,810717210481524788),(263,9298023808193998979227),(274,140202833412220),(276,37480611392548597437677612),(279,1153060605781156000),(280,12685058222),(281,139100905971886),(282,16980091054),(283,140202833617065),(286,626464157034201377931365777541),(293,4612235519711112863829),(298,67793163366038864226610669230240669762),(299,571988147209801471154430287976),(302,12953575596),(303,140200686117036),(308,69825297276990),(310,1564844),(311,17114325164),(312,1148555356550946997),(337,1081411),(342,1613956),(343,1630340),(344,1728644),(345,1859716),(350,1459212463857246212),(351,1459221259950268420),(360,4612122903329531928601),(364,1468229559387799623),(365,1468220762757849094),(366,21103644618596432220003676026472669209),(368,15436726471),(370,1062975419496824969),(381,69218234859624297375694901),(382,3689691126249694732292),(383,15053020595190753755202),(385,1679492),(387,860257356205662311),(388,1695876),(390,2292182188181463838263381710028846),(391,1794180),(392,1328598175166021636),(393,136901815607429),(402,9445872495206566863053),(406,9445872513900345131213),(408,106115020169364),(409,16913375373),(417,38387453479846891496267846),(419,1148522920488018068),(420,17181450385),(428,9335043388883304874129),(433,16711950529),(452,14351972260597132320786),(454,14631469267),(461,14905541226988472623148),(462,977398230349742225),(464,16711999701),(466,990910679573102740),(468,1031443076219551892),(470,9261364524272049627284),(480,6494042131851214160008),(484,441403896880578610),(491,1121523314164293729),(495,140750441808032),(498,5172640922157441482122099560710289),(503,123706870472837),(532,119860593524904),(533,311992929939422362203222278210),(542,1148539962045464640),(564,213861857525859),(566,15436906723),(580,129757741613220),(583,247607957346947703477347958790),(591,218259904036963),(592,869299194305052817),(596,130857387475110),(602,563017029469773901),(607,9335083949321658835092),(608,1031445275444158597),(609,224853215207430),(610,554003234286264358),(620,13429734148748914294828),(621,1639378441399312433),(622,13429788191944442740780),(626,130307430383788),(627,138554371571884),(636,4612194982366663966756),(637,13503521126143398363182),(638,13355376722),(643,139654017630414),(644,139654017630382),(645,131407076245678),(646,139654017433774),(698,68723436593188),(699,1153058410315284705),(701,1148554810553467073),(703,17181909208),(704,12950091770787864870978),(711,14757962780698666025018),(718,67706524380950429830742068),(720,125906699329705),(730,4685981958661636603942),(732,1153060608667254972),(734,382838957232504857),(744,307041169819187842248950194242),(747,1153061708313116862),(748,37480611406061045989883948),(765,1751936540138848260),(766,140754468937974),(767,1769950938648330244),(768,1787965337157812228),(769,1121526065091354820),(770,1751958533056086060),(771,1823994134176776196),(772,1842008532686258180),(773,1139516267297505344),(774,2435051291319650533380),(776,3252489),(777,3318025),(778,123615875158395563825856516),(779,3219725),(780,3186959),(782,3318031),(784,25389877416323669033009156),(785,3350805),(786,3219739),(788,3318043),(790,3219749),(791,3252517),(793,3350821),(794,3186983),(796,3252519),(797,3285287),(798,37782916828106975730901013),(799,3350823),(800,1769972931565568044),(801,1040457421158785193),(802,1783483730447679532),(803,1819486138784964626),(804,1819512527466643500),(805,1842030525603495980),(808,3285297),(810,14352044320389790793794),(811,14499618272979467206722),(812,14794766178158820032578),(813,5704802357),(814,468430992873914404),(816,3350845),(817,137451705696443),(821,1842007436194955310),(822,572024229798355023),(824,307041169819187842248950251586),(825,563003284902903825),(826,3318085),(828,3187015),(830,3252551),(831,3318087),(832,30830486412040401280090116),(833,14942340130748496445506),(834,14647120165776485146642),(835,14610298737421724516418),(836,14757800630218742456338),(837,1148557008569901229),(838,3318097),(839,1819488887564034066),(841,3318109),(843,140204444229813),(844,1081451),(845,1376388),(846,8275485590897981956027835883208736),(847,8302034753247149424800),(848,15301902436),(850,13355434071),(852,76472970675216597427585045),(853,14228160596),(855,12885983296),(856,16912515196),(857,1643872141999194156),(862,98963563388949),(863,17046732926),(865,1081456),(866,1081430),(867,15436120166),(868,1081368),(870,544992186539229222),(874,9335065917328211648672),(881,468430992672546863),(886,544996034964398118),(891,15033466976),(898,508963938873499696),(903,1121527164602957921),(904,1031448024491663570),(905,15053034108739421585474),(906,1031427681311695017),(907,12080676916),(908,139103322153108),(909,572019281996062790),(910,544994935452770340),(911,68726255427661),(912,9408979025203169960124),(913,8781690634855623934039),(914,9445872512250003554485),(915,1148540514217754688),(916,117110136520878),(917,1153061707843117231),(918,4612231016111485501508),(922,37783101318059662709923844),(929,508942496181723153),(936,563007134804353069),(943,17114833121),(949,2150098844208105591415719610859524),(956,1098981675319533737),(962,73752887527039391577047177),(964,1117012568181407864),(966,127008761233574),(968,127008761233577),(970,77380587633871627382128813),(972,14905446626656816316453),(973,77380587633871626778149068),(974,77380587534779240031101076),(976,77380587534781988810170516),(978,16644079736),(980,17282012711237326575327518455906025508),(982,1035926878865449012),(988,123616465476733269268643844),(997,626464158362407490232370995336),(1005,5152356036069026970201405556785297),(1012,3837377684775725842509),(1018,633901773896676366566932857052),(1024,572025878461669447),(1026,572025877991931983),(1028,2515298597342057203464388349542448),(1030,56630687997959),(1037,1139548160517644476),(1038,12148121733),(1039,103366241099909),(1040,69827377741886),(1041,6308946005),(1042,779213455983067284),(1043,1026875696326549525),(1044,77077323026176458423279776),(1045,1026919677798555669),(1046,130857387319462),(1047,572024230469492798),(1048,1013432525396541492),(1049,6308945971),(1050,508942496181780497),(1051,9445881522748330311893),(1052,50583374045204),(1053,135802303979668),(1054,1157564209166024768),(1055,1157562001754161216),(1057,495453140528439366),(1058,977380083239649332),(1059,119305065463832),(1060,9408979022452780179644),(1061,1116981226327769152),(1062,1157562001888608320),(1063,9408979022453115945148),(1064,572010484829167686),(1065,1153060609539883224),(1066,1148541614803321025),(1067,257522661737749244834262409248),(1068,4464621033075656753200),(1069,54432134520902),(1070,1157494381789249600),(1071,69827377872990),(1072,69826371108951),(1073,1153060609606779061),(1074,9003024536647971258573),(1075,47834460618772),(1076,69827377872958),(1077,9445881522748867313852),(1078,4612235519711716900941),(1079,8412724170455587283040),(1080,106115355779241),(1081,990910679573176468),(1083,42041906573270440252408935167459459104),(1084,136905640345652),(1085,16712106200),(1086,136903694188596),(1087,1010197460063806521014512951362),(1088,139104663273524),(1089,5172638446277990141194655717916862),(1090,262470492037476332793191841836),(1091,1126004373065261210),(1092,77380587606836832189685934),(1093,572019281996005438),(1094,1139529467276443796),(1095,1017922378779361382),(1096,125352446599192),(1097,130857387475113),(1098,16980025492),(1099,9003002016999425859732),(1100,604181237950540163048856125588),(1101,17114833145),(1102,1134960438653132824),(1103,69825498669118),(1104,382843355748802580),(1105,67623992074276),(1106,69825297309758),(1107,118761551667348),(1108,9445881522749001547966),(1109,9482747966750613733440),(1110,16712122581),(1111,125909249728676),(1112,45633759518740),(1113,2271904730338006202848682145497134),(1114,1148557009912447198),(1116,9298258017367942070468),(1117,1135037411916849288),(1118,17614197995917986568899581444951810054),(1119,9298190461723391656069),(1120,140754200461543),(1121,262473514794756239832709087236),(1122,4612194982366663901220),(1123,103912238432364),(1124,136901345706132),(1125,572010484829143110),(1126,9335151505515361181892),(1127,71334740861516985945653381),(1128,9224471042172615540923),(1129,1973788832289851618167935981150041933580173378),(1130,16980025477),(1131,69827377856604),(1132,69827377725500),(1133,4685909894469454929945),(1134,139103322152981),(1135,1153058410315284693),(1136,140754200477909),(1137,140204578291884),(1138,562985691106377760),(1139,136903761657940),(1140,563017031214440493),(1141,17181450416),(1142,508960090515308561),(1143,563007134804615245),(1144,140750441922748),(1145,1031448573777313925),(1146,414377898519330836),(1147,5132068673496403010081378203238545),(1148,563017029805252677),(1149,134153036538020),(1150,1153060607928836265),(1151,1013418780964233361),(1152,990895284665188492),(1153,67623992074260),(1154,4612100396326712680473),(1155,58035080926042198874169369),(1156,563009333223923732),(1157,554002134774620228),(1158,106115557138606),(1160,68725651431484),(1161,563003285440069692),(1162,9408947493954839863391),(1163,1126021967399051474),(1164,140202498285778),(1165,1098981675319574661),(1166,1098977826827509908),(1167,382835108740366361),(1168,1126004373065261234),(1169,1139536614974136484),(1170,108307600261140),(1171,106115489988768),(1172,140204511707358),(1173,238708374114467845),(1174,382843355748802585),(1175,414379000178581529),(1176,4612122915425703338009),(1177,563000534983155732),(1178,7121289983751175274651),(1179,139649251811423),(1180,563017031214735452),(1181,563017031214342189),(1182,9445746397716004733073),(1183,136905708208309),(1184,136903761657952),(1185,990910679572062229),(1186,1067415241476603952),(1187,486445941139071012),(1188,69826370871355),(1189,495453140528291910),(1190,495453140528324678),(1191,9445881489759759761553),(1192,1098977826223325317),(1193,135802303979653),(1194,7674638264415596716168),(1195,572024230469492830),(1196,16443228326),(1197,77380070868302693309612176),(1198,1139510222869659781),(1199,869298644079460476),(1200,12953559214),(1201,1153061709118619873),(1202,495453140528439334),(1203,136905708437729),(1204,1153061707239112815),(1205,139654017376430),(1206,314470321470415540720478142508),(1207,9194119188),(1208,572019281996062758),(1209,136348636741648),(1210,936845490791907473),(1211,9445746396616225038496),(1212,9445872500154570481824),(1213,9445746394416664912032),(1214,563017031214735420),(1215,1139516820744937641),(1216,972894630654935133),(1217,16711983320),(1218,136904701681880),(1219,140203236147366),(1220,1153027620096704657),(1221,1071953480082833553),(1222,15503605935),(1223,9335178538109449806012),(1224,140200686010534),(1225,103366240837765),(1226,9335043388884110278804),(1227,1035944471051493460),(1228,124807187701924),(1229,20605184107796781495969785073182982164),(1230,1153061708783009985),(1231,1031423832416747653),(1232,9445881521099733713007),(1233,135255970693295),(1234,1153061709319389359),(1235,127006345150639),(1236,4685981960860727042096),(1237,9408965512753543889007),(1238,8117414159882596286597),(1239,9445872510600803426485),(1240,1071978770998018193),(1241,139654017458350),(1242,1153060608130326709),(1243,139101174472878),(1244,8744783632612264771732),(1245,17181909217),(1246,1026919679208005684),(1247,136901815607460),(1248,17181909173),(1249,136905574113505),(1250,12147925016),(1251,1144039658134380649),(1252,1135032458745421929),(1253,126451958227045),(1254,454899300049502253),(1255,16980025365),(1256,1747442840008957956),(1257,68726724984891),(1258,4612172464368527310884),(1259,77380587534779238151618708),(1260,9445881522749001416894),(1261,106115355779217),(1262,123314603042287727034376258),(1263,69826371133531),(1264,8275537589216073184804686313168962),(1265,4169459613798752714829),(1266,139654017433777),(1267,62129588469808),(1268,454892702778163205),(1269,572010485097603104),(1270,9408848406517774909536),(1271,9445872510600199241915),(1272,7674777876553801015436),(1273,10805051408),(1274,454899300049461268),(1275,572019282063188035),(1276,9408979015306290380975),(1277,981897982156210240),(1278,34155991781788153232621605),(1279,1144034165945630846),(1280,936845490254913669),(1281,140204712902849),(1282,121501739794452),(1283,1067415241476603984),(1284,9445881489759759892640),(1285,7637744768020833730696),(1286,8043699247229109936261),(1287,508960089911697440),(1288,9445746396616224669841),(1289,7674633752568625463432),(1290,140754603188446),(1291,1135032458544029763),(1292,563003285440167968),(1293,16912310332),(1294,572025879736918076),(1295,76170739305852197136924732),(1296,69825498636373),(1297,37783101295547713162223652),(1298,8389484636),(1299,68725651243067),(1300,1117007068609519736),(1301,69827176046639),(1302,17593863905287),(1303,68726725025851),(1304,68725584339004),(1305,277330608654923736974124138512),(1306,3099395315889445421062),(1307,134153036538004),(1308,1026940575633997924),(1309,58830852235300),(1310,1153027620096778400),(1311,68725651284027),(1312,161631296610313),(1313,468430992873758767),(1314,6308978775),(1315,3837386691975785865248),(1317,4464589504579327680597),(1318,486445941273698372),(1320,468429892825489444),(1321,168797668150216573936684183442075429158916),(1322,6510305367),(1323,8523702366),(1324,69825297129531),(1325,1157565308946219072),(1326,1157494381789184064),(1327,76471642072747396636991552),(1328,134702322122836),(1329,9445872513900345000045),(1330,572024229395554336),(1331,8302034753247149031569),(1332,572025876515348512),(1333,4501496501875354517541),(1334,37782953708079925550268453),(1335,4612172464368527114300),(1336,1613989),(1337,311992929976338370547801489474),(1338,8296075034716476477290273396924420),(1339,5172638446277990208748650128474302),(1340,9003002017000365523125),(1341,69826370846779),(1342,76771438557433324471173196),(1343,2271899778577775274351287710793772),(1344,7181320242),(1345,571992890025566240),(1346,119860593524822),(1347,1801509124409081902),(1348,9408947493957323702462),(1349,14905446628856040955950),(1350,9335151509363248971948),(1351,134154714316981),(1352,14295769269),(1353,131400163344478),(1354,119688342092277903713206338),(1355,572025879736934462),(1356,563003286044188704),(1357,563009333223759925),(1358,495455339820154960),(1359,3984965149814424215629),(1360,68726725247067),(1361,4169432590551519699012),(1363,30225949706249592599814150),(1364,114905475416096),(1365,31435871794158843363450912),(1366,1468220762757849127),(1367,468430992672694351),(1368,864784046919589952),(1369,1107989973884592297),(1370,127006345150633),(1371,563017030878896181),(1372,9445746397715736682656),(1373,1153045214162182304),(1374,572025879736934494),(1375,1139547611433017560),(1376,1148554810553540824),(1377,15436865735),(1378,4686036006804967432240),(1379,1153061709319880876),(1380,9335065929974743072916),(1381,4612194982366663966780),(1382,125907236061293),(1383,508966138500735047),(1384,37783101295547711215902773),(1385,4612194980716792520757),(1386,125355600846953),(1387,144296340851476987808024374821576117526548),(1388,4169450606599229276177),(1389,508960090381090833),(1390,108864805601361),(1391,32040223960462316294840340),(1392,92367097765991),(1393,126455112474729),(1394,1108016365720551590),(1395,563012082741321764),(1396,1099008066954502308),(1397,6457112614906776092808),(1398,131407076384942),(1399,1148557009912316094),(1400,66498041377804351131877524),(1401,797199263834407016),(1402,414377900465627161),(1403,633902378470266619079974944941),(1404,123315119627687931564097602),(1405,869299194305134737),(1406,9003042553245705347282),(1407,9445746396616225054880),(1408,125906229543045),(1410,508966138433806372),(1411,12148080789),(1412,563003285842878496),(1413,563000535318634528),(1414,52232909922324),(1415,563003286044188752),(1416,140750441906336),(1417,9003002018649834406021),(1418,53330676228116),(1419,120960776315013),(1420,544997684567384131),(1421,8302034753247350358161),(1422,140203236540623),(1423,572019281391763503),(1425,69825297096763),(1426,1139536058506838112),(1427,1787984030600568836),(1428,127008962683044),(1429,129757741752484),(1430,9003024538846994514053),(1431,1153058410180960472),(1432,9335174021313602404500),(1433,761199605617926181),(1434,53332421533776),(1435,130307430326444),(1436,1153045214564942040),(1437,9445746396616225063119),(1438,1153058410180837587),(1439,119688268305299409180672066),(1440,508960090515251217),(1441,1139548158973935725),(1442,8302034753247350726816),(1443,81919455436868),(1444,1031445275444158612),(1445,508963937866604583),(1446,1099005318040944804),(1447,8302025743848535875744),(1448,140204712829121),(1449,1153061706366836926),(1450,8117490733720645353617),(1451,1013431976714764496),(1452,138554371571901),(1453,9224385468831423414426),(1454,562985691106394148),(1455,129757741613093),(1457,544994935452770371),(1458,127004935749768),(1459,5132068673496107718019775329861680),(1460,712771),(1461,69825498636355),(1462,13503584177088541343783),(1463,140204713033950),(1464,140204711993439),(1465,140204242780326),(1466,9335065929974743187652),(1467,1148557009039925461),(1468,4612122914324849532953),(1470,136905708314849),(1471,125906229469332),(1472,92919873962117),(1474,7969952820925654245509),(1475,981901280825409620),(1476,1157565308946219104),(1477,127006345150630),(1478,5839167558),(1479,9445881521099733999809),(1480,73753182891143742128226472),(1481,10847153946333888954374),(1482,127008962560169),(1483,119860593524760),(1484,1148557008301613246),(1485,77380587633871626241040558),(1486,119860593524848),(1487,779215655408902277),(1488,572025878327337013),(1489,9445863504498644082848),(1491,9003042556543770403012),(1493,140204444647649),(1494,1107991623152033961),(1495,121504558719036),(1496,604179122219675351011686326332),(1497,959366238378991749),(1498,77078245480485827631571026),(1499,860283747437953188),(1500,153825244228829027910474014717492913881124),(1502,9335178535359059173437),(1503,626473226744648405331644784657),(1504,2150158273189152981948456065581074),(1505,815248301188522150),(1506,1004372544080191591),(1507,4686036006804967399511),(1508,572025879535558743),(1509,69826371084375),(1510,563003285574426644),(1511,135252682432678),(1512,1031430430090764457),(1513,2040021),(1514,9372085538152712339582),(1515,563003285440184340),(1516,1031445275242807444),(1517,68726725271643),(1518,2576128491667288936085707345477676),(1519,382838957635182617),(1520,118760544960593),(1521,17181909236),(1522,9445872513900344942780),(1523,9261364524271848161428),(1524,7674633757517434462344),(1525,1013429776952729733),(1526,1157564200911634496),(1527,2515281262251981731508037960171586),(1528,1022438075987951764),(1529,53332622811168),(1530,12876304794493026664514),(1531,959356887429316694),(1532,2435177404754204606468),(1533,1108016365720871081),(1534,3910970977696532979718),(1535,572010485164728352),(1536,1008926177124515936),(1537,262470492037476332790507159556),(1539,96768366002200),(1540,96768366002309),(1541,262472305979671137239970709570),(1542,4686022496006420889679),(1543,32644834507263269157642261),(1544,119687567288493311217205314),(1546,8117526774614708363397),(1547,1010196855158174857030877593632),(1548,1153061709118423233),(1549,130857387729065),(1550,68726724976693),(1551,436884902143983641),(1552,262474119257666047147430658054),(1553,9408979019154983493822),(1554,18777597050402363529304283675741339692),(1555,9999482905),(1556,46732801155080),(1559,9445746397715535364256),(1560,8191165085937522180148),(1561,20771479616327491572077834781940203566),(1562,25390246427783929545269254),(1563,9076834016644946051240),(1564,76473302878739515617616004),(1567,869299194304921649),(1568,8449599694789077631001),(1569,981897982156111924),(1570,468429893160902701),(1571,135252682383526),(1572,2150158270771006118243477641109550),(1573,1035947774888738918),(1574,2150190464163941404825787998781465),(1575,46732801212441),(1576,1010193228122421062065237540896),(1577,134152566636605),(1578,562985691710398512),(1579,2251609936497372893390938420232236),(1580,32038674276312695781498884),(1581,15089914069593136472110),(1582,990895282853200005),(1583,68726725238869),(1584,572019281996005463),(1585,135802303979684),(1586,10805444672),(1587,108307734503444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c41c81a31011 0x210636a87a71022 0x21c409380210d61 0x1b54420822b12be) (w 0x7540fa80e30b3a 0x7560378a4b039e 0x91c0e9891b0d5d 0x73c0ea877f0aba)) (q (w 0x21425f86a883ab 0x17b447e41f58eae 0x1d5c3a687650457 0x73c525806f03aa) (w 0x21c40a041cf9046 0x5720eac10f17a2 0x131c54644bf8b2a 0x9b42988ab28b3b))) (q (q (w 0x207c40e81f10462 0x1852354c1d3021a 0x1b561c083910576 0x2106044808f0c11) (w 0x20e436ac6d515ad 0xed4153887f0846 0xec2c284b50702 0x230c51f81d090eb)) (q (w 0x21d4044808f0722 0xa9c43f84250846 0x73c25a8381076a 0x191a0e8c03b0b0a) (w 0x235c238852f00fe 0x6c1c888c3147e 0x1b22238c6830b0a 0xacc44746478d52)))) (q (q (q (w 0x23c3dc86a9111f 0xa9c1c086470112 0x74432348b785a6 0x21fc03788b7072e) (w 0xec1c083b5054e 0x1c2c4ae86c883a3 0xe043dc888e8c8f 0x1fba45bc6a90112)) (q (w 0x119c44748fd912a 0x23c45b82ff0fd2 0xe0432386a911fa 0xa9c01d84250846) (w 0xbfa45bcb7f05a6 0xe5c41c831d0daa 0xed415384250846 0x1ba36ac3810076))) (q (q (w 0x74432386d5116e 0x1bc0e78381076a 0xe0443a839683a3 0x107c3388085138a) (w 0x10942118839063a 0xe040428397054a 0x7460e781d10076 0x11c2323c4f30b8d)) (q (w 0x11c62c284b50702 0x23ec43ac10704d9 0x74441148b78466 0x14bc347886883a3) (w 0x1e44254846509d2 0x29d41da812b05a6 0x161425a887f0d06 0x1094211874f0702))))) (q (q (q (q (w 0x1a3e378808f0112 0x280403e8175023d 0xdec5fd88fd8276 0x1b442b8812b009a) (w 0x68c0d784e90f5a 0xc643b088090a32 0x39434786710642 0x73c1c083970726)) (q (w 0x1094211872f0e9e 0x74401d841f0eae 0x2e544b58bfa8d1f 0x1f6c368490f8ae2) (w 0x5407280ab01b2 0x11c441c861507ba 0x15cc1c0859b10fe 0x105c3a7827b0b7e))) (q (q (w 0x1a3c378841f0eae 0xec0e78423084a 0x23fc368447183a2 0x308401c80a901b2) (w 0xad43a782b7189a 0x146230ac2d30de2 0x2e5418b831f0f5a 0xb4c30a87591186)) (q (w 0x109420f87570e9e 0x73c0e8872f0846 0xe443b083b50076 0x74434783810036) (w 0x73c2e88838839f 0x108c212868f08e2 0x7443a7803b083e 0x5a40ef41cf9046)))) (q (q (q (w 0x171c289828483a3 0x87c2d2893b0736 0x185638384718b0a 0x196c21184250d06) (w 0x1a3e01d81cf0122 0x25840da8127180d 0x1a3c379826315e2 0xe5c042809101ca)) (q (w 0xf740e7838107d6 0x1f6e04887068d1f 0x23f6026837b11f9 0x129441584650fd1) (w 0x1c042b8812b1836 0x1f6c28c84e909d6 0x24433883210632 0x7641c0865b072e))) (q (q (w 0x1094211841f039e 0xe5a347c68f0076 0xe4a3f4c1d90316 0x73c1c087e90d1e) (w 0x1a3e037803b083e 0xa1202ec96100b9 0x108c2e847e99456 0xec20f82a5084a)) (q (w 0x73c36a861491ff 0x10942c284b50d06 0x73a30ac03b0846 0x1b5601d841f05ba) (w 0x85438088d3052d 0x12c383897d04ae 0x1b5437986c904c6 0xec2c284b5083e)))))) (q (q (q (q (q (w 0x3c56b86c88dab 0xb4c30a86d5057e 0x19bc15a8381076a 0x10942c284b50caa) (w 0xec1c882a50846 0x1856279851a857f 0xafe07282bf0d1d 0xafc37e82dd15bd)) (q (w 0xec0e7841f0722 0x1c1a15fc68f054a 0x20e446b80930e6a 0x109421182bf15ea) (w 0xe040e7803b0d1e 0xafc47f868e857f 0xb4c0258256857f 0x203438083b50d92))) (q (q (w 0x1a3c15a8423117a 0xe0457a88390fb6 0x95e0e7803b057e 0x13a42758c1b0e01) (w 0xc5c18f882b0a32 0x20e43ed8257056e 0x2bd401d868f03b2 0x1bc1c081cf057e)) (q (w 0x1994129403b9046 0x47c09c406f8c82 0x4140f141cf9812 0x48c31c868684af) (w 0xb761268c3e857f 0x279a18bc42f172d 0x264354468f987e 0xec3ae87410d32)))) (q (q (q (w 0x4ac24c87f28dab 0x1cd625d84b90242 0x171c3ff824d0d1d 0x1f644c880f11016) (w 0x85410f83e70eee 0x12f425b85a50b46 0x244381468f8972 0xc423edc03b0daa)) (q (w 0xb5c0538a41002a 0x2e2c3f984970932 0x1d7c40585c7049a 0x12e40a684bd0e06) (w 0x1d0439a87970976 0x202c2b78b72829b 0x5343ec4311883e 0x7343ed83970622))) (q (q (w 0x1d0439a868f100e 0x12ec25e852f0392 0x208c01d83810daa 0xf7c0da89608077) (w 0x9b4559414d947a 0x155c0f7891d0462 0x1e94188c1d30ad6 0x12c09b468f8d52)) (q (w 0x209402c80bf02de 0x15ac0fd826d01a6 0x25c43b046a98e2e 0x1cd62b58b7c8dab) (w 0x1cd43ac87ad12c9 0x1aa4090812b0eb6 0x1e5e01d876301ca 0x1f6e01d80850d1e))))) (q (q (q (q (w 0x259a406c96b0949 0x1d8c2b587db0a72 0x1f6e01d80850d1e 0x20962b5855712cd) (w 0x1f6c3ef83110ead 0x1f6e20f803b010a 0x9dc2ea853312cd 0x1d8c3b3856b0bc6)) (q (w 0x207c3d248398d1e 0x7ec0938231117b 0x74c40b856f068e 0x209601d8825068f) (w 0x2e6a41cc03b1071 0xc441a348d384ea 0x1d64274896491ff 0x1d8c29985530bb6))) (q (q (w 0x142a4aec75b0076 0x153c2ed838d0616 0x257c2c1893892bf 0x11b61c7846f08da) (w 0x257e24483330065 0x1d64520c2cb0222 0x2574025876108da 0x484093812b0e2e)) (q (w 0x1d941f3856b03f6 0x1d8c3b3827715de 0x11b641c87570076 0x4f40cc816d02b9) (w 0x75c0fb804b1812 0x11b42a385db0e2e 0x1d8c3b3856b04ee 0x11b620b803b11fe)))) (q (q (q (w 0x7ea3edc0850fb6 0x8cc093883984e6 0x2a6406e86f091ff 0x1f6e3ed88229493) (w 0x1c343f180dd1531 0x7ec13a8819104a 0x155c0f78231024e 0xec44a83470ad6)) (q (w 0x8e445e434783a6 0x22f65d6890c904b 0x1794525c0e30299 0x29d61f38bfe949f) (w 0x1de2347c03b0d1d 0x1de6139826d0462 0xec34780990f49 0x49c3bc81fa8d1f))) (q (q (w 0x155c2b581d30462 0xd7420f8b0e8ef3 0x4cc4b382ef0dee 0x9b453882af03f6) (w 0x155c0e981338ad6 0x49c25f4aa5820e 0x1ac415881fb0a9e 0x2a9425fc26d0566)) (q (w 0x2643bc89bf020e 0x155c2b581d30622 0x11b41a34aa58d1e 0x153c09388e2868f) (w 0x1afc15982b103f6 0x1de44df810704da 0x2642ab856b03a6 0x1a3c55283471567))))))) (q (q (q (q (q (q (w 0x1df401d8824868f 0x4cc25f468f8076 0x41c2ab856b03a6 0x2643bc89bf1566) (w 0x4ce1a3868f0622 0x4e2188c1d31179 0x1d5a0b9c17302de 0x11b441143479442)) (q (w 0x33606686a888db 0x1d8c25fc967068d 0x1e5c1a3468f8076 0x1aa60cf80d4868f) (w 0x33629c80cd12b1 0x1a3a3bcc1091701 0x4cc3b1856b019a 0x11b2066c46d0076))) (q (q (w 0x4cc06681f7068e 0x2840168b80819b 0x33609980cd071e 0x12fc2a986d50eb1) (w 0xec3b1875b0ad6 0x208c20b895c868f 0x11b601d87630ad6 0x17743ab8bd70ec9)) (q (w 0x1d9c2368be31756 0x48409581f9068e 0x1d8c3ed8381019a 0x1c5a066c03b0266) (w 0xb8417741338ef2 0xd1e085892283f3 0x1e22236c3f90f11 0x9c225fc37306f2)))) (q (q (q (w 0x19c2138c15d11c6 0xca422f4671856e 0x177c21a879b0b66 0x36c373468f8b22) (w 0x1e5e270815c8dab 0x1c544cc892302b9 0x4f40a081930466 0x1f6e48589388e2b)) (q (w 0x1c52138c23104e1 0x28ac30a4715821e 0x22f60588082904b 0x572485c5690af9) (w 0xb541db495d82fe 0x2e406a4aa5883a 0x1dd42f287fc8173 0x121c1618b589567))) (q (q (w 0x259c29e8c630916 0x30ca577c10f0aae 0x17a44dd4b03899e 0x16602c80329643) (w 0x2ce25b0c5050bb5 0x2dee2f48b738816 0x11b25c0c0f10299 0x101c621446d8812)) (q (w 0x76c23f4b8387ee 0xe042978397174b 0x1fa25d4c4670b0a 0x87c4be47e984a2) (w 0x1c225fdc0cd1777 0x87c5fd85270b7a 0xec407803b019a 0x87c4818ab68b7b))))) (q (q (q (q (w 0x334602c09117ff 0x20542de87ec9827 0x69430a45bd8076 0x228423c81e49857) (w 0x16142d280cd043e 0x178c0ec86bd1026 0x1c32616c0cd043e 0x13245fd85851826)) (q (w 0x20325fdc5e3185a 0x4ac616c791131a 0xbd41a582e09867 0x20ba1a5c2b505e2) (w 0x13a42544c3b849a 0x12c1a58396987b 0x14d429c8c330d62 0x15ac2f1838112ce))) (q (q (w 0x2fec3858091077e 0xb821a5c0cd0b7a 0x12c46182f1066e 0xad43c786a1001e) (w 0x14d429c8c331142 0xfac2b583bf12ce 0x87c37f890507c6 0x1fbc06685e3104e)) (q (w 0x17ca1a5c5bd0696 0xb2c24445bd8b7e 0x209e3d2878f8222 0x1c2401d8c13098e) (w 0x259e01d88150696 0x21ea5fdc01d1141 0x1cd41a54c4d877e 0x14f4245434b92ce)))) (q (q (q (w 0x37c1b647358a62 0x259e1f38ba086db 0xd2c3ee84c91825 0x318e481897c9743) (w 0xd2c3ea8ba10df9 0x2de456987069743 0x2de437f83e7019a 0x3325d0c0cd1742)) (q (w 0x1c2c634c0dd189e 0xd2c5d08c6b8fc2 0x31b602080aa9743 0x131c637c78f0ded) (w 0xd2c5d086fd1826 0x31c601b849a9827 0x22ec180832903f1 0x12c165878f16ca))) (q (q (w 0x304c5bc86c90222 0x313a0fcc0cd1742 0x304e3858ba181ba 0x7e61a581f918d5) (w 0x34e57880d30185 0xa544b081271811 0x168c1ee80d30697 0x203c52087ed0992)) (q (w 0x312635c7a50096 0x31ce0dd8295126a 0x8414b812712c1 0x3541aa82ec8043) (w 0x113422b845508da 0x6ec14a8c73126a 0x31ac01780270042 0x161413187a50096)))))) (q (q (q (q (q (w 0x1df442585e7102e 0xb82010c1f90076 0xad417a82f106de 0x1dcc61987751752) (w 0x2df429a85390096 0x1e042b5887b0d5e 0xf8c44242e1877e 0x178c17042ed87d6)) (q (w 0x7e406680210bde 0xa5c0138c728043 0x38c1ee834b01a6 0xb8637b82630b46) (w 0x131c264878f0fa9 0x1f742c286f705c2 0x1f7c3b885e50fc6 0x860fc803b0042))) (q (q (w 0x2052170c475072d 0x7e401d8021107e 0xd2e0e08a008043 0xe041aacaf50e11) (w 0x8401d881507ce 0x1acc26c444d819a 0x11b60fc86f288ab 0x1dfc1f3892f0199)) (q (w 0x11b60fc846d0042 0xd741b4834b0d95 0x107c2238b0f01ae 0x1c1c1f386c90e1a) (w 0x84226846d0bca 0x36c56d434b8e16 0x24c4510885c889b 0xec0fc80cd0696)))) (q (q (q (w 0xa445e740218042 0xec38441f990e2 0xd2e2c28bba8523 0x1e3c236c4c7156d) (w 0x16143d2834b0fda 0x205c407803b019a 0x14fc4b1434b8076 0xdd43c485971232)) (q (w 0x10d4072845f06de 0x1f7c1a5890507ba 0x1df414888150042 0xa445bc80cd0076) (w 0xec40a80cd0efa 0xd2c0108b808697 0xd2c5eb87de8697 0x3341c082910122))) (q (q (w 0x26ea1a5c03b102a 0x2f8a359c34b0042 0x10d459c483f8aa6 0x280605a80c09377) (w 0x9dc2ea84171045 0x259c3868af58a66 0xec2bf8be3108e 0xd2c2b58021019a)) (q (w 0x21fc41949678de6 0x73437b800f0f72 0xe043f185850a5e 0x119c0668b790f16) (w 0xd2c5f1856b15ea 0x424136487f8042 0x7ec1748b650dee 0x21fc3eb812b0f22))))) (q (q (q (q (w 0x15fc5f185350a72 0x2de41a5856b0042 0x3345bc87d5019a 0xd2e010834b107e) (w 0x2441a58bd70ee1 0x1acc066838112ce 0x20fe2a985788697 0x1c2a43fc5531181)) (q (w 0x31a43f048c18696 0xd2c3bf88c10d66 0x26740938aec8697 0x14e429989911832) (w 0x1e44174813e8d67 0x8452548c18256 0xb5460140218696 0xb4c61e434b85ae))) (q (q (w 0x20d606f883492cf 0x7840f1821d0209 0xe5c338839495db 0x2bd60db815c8ce3) (w 0x21742f6841f0fbd 0x17fa42ec59b0efa 0x1143078625117a 0x166c1c086708c1f)) (q (w 0x1e8c06680910042 0x189621184250522 0x17461cb85d10729 0x2443d1859b0702) (w 0x108c21280cd0522 0x843ef85df102e 0x181c1cd46718076 0x21746348290917b)))) (q (q (q (w 0x19c601d80210ce2 0x2c7a587c4e91251 0x1fe25d4c6490736 0x19c44114c0392ae) (w 0x30ce0e089268ce3 0x1f2a56cc1af15b1 0x9e445447cb8826 0x213a61ec56d0a02)) (q (w 0x1892635c40b046a 0x1d7c40b88230076 0x31a401d87df0042 0x13ac28f46258522) (w 0xb9c0d78b950ff2 0x24f422f86e706ba 0x203c072840b16e6 0x209a634c75f102e))) (q (q (w 0x10cc217878909be 0x18943f6867118d2 0x2e8401d87df0042 0x1762148c0cd0522) (w 0x8ba0b3c1ff02ce 0x1644064462581c6 0x18943be40c9845e 0x8401d86710522)) (q (w 0x1e2c1c0899a8523 0x7640c58423084a 0xa442f485dd0fc6 0xe5406680210b36) (w 0x3340ec818b0702 0x208c14880210bd2 0x107c2ee870c8ce3 0x107c42680cd1742)))))))) (q (q (q (q (q (q (q (w 0x19c4010859b0522 0x15445f146719046 0x19c414880211337 0x2cbe1df8b2e8043) (w 0x2ff2634c2d71299 0x8d42db4c738356 0x28f60718a3c98eb 0x2762345c68b04bd)) (q (w 0x31de2c885d306ae 0x17ac12080e31621 0x31e610a81e49623 0x27ea2fec5eb0bf9) (w 0x57263dc79b0b26 0x21344cd49219242 0x15e2426c59b1442 0x15ac2a8884d107a))) (q (q (w 0x121461c848a907b 0x464245484d8ab2 0x20f43844c398596 0x31fe31286ee98fb) (w 0x308a640c871027d 0x12cc3ea4c238a02 0x14042524c838fba 0x21c40978138990b)) (q (w 0x11ac5e8810f068e 0x4ac0fc8c0697a3 0x4445a64c078ae2 0x301c63f4c878596) (w 0x142a603c7010dde 0x12c43834c7f8332 0x301c63e803b1913 0x31f60cc814e980f)))) (q (q (q (w 0x1d1a406c80d094d 0x12a2645c83d0c4a 0x9745c54c8d85be 0x25fe0e9812b12fe) (w 0x26dc11f825f1845 0x20f442e882284bf 0x8ac3ee485d9916 0x30e434d4c238e8a)) (q (w 0x157439e873f08d6 0x323e06488129917 0x2f464e38bd10ff9 0x308a0fac09103e9) (w 0x2222611c823083e 0x98c14e8c7d140a 0x1cfc39d855901d6 0x8ac3ea4a058e7a))) (q (q (w 0x7d43128a0498fb 0x208c20f84170702 0x308c01d84b30962 0x322c2d08c7c83eb) (w 0x308c25884b303ea 0x7d6411841f0076 0x105c2cd843d0e95 0x301c42e81f51046)) (q (w 0xec2598c8e887b 0x10f4603885d03ea 0xa640da890e940b 0x308e06489c70ffa) (w 0x9843fe890f0fe1 0x323c2588c230192 0x21740fa803b140a 0x2f420fac43d180e))))) (q (q (q (q (w 0x7d221ec8130962 0x288439d41f58482 0x98c09580f4940b 0x12cc4e587dd17a3) (w 0xabc5ca4c238076 0x15643ad8c7d990e 0x1af44158c8f8962 0x1f6456b482b8122)) (q (w 0xc74411841f0846 0xe0432d8867072a 0x26f4647876095af 0x281401d882b15ae) (w 0x21746038a051846 0x2b52415c1f50bda 0xec23789cb12fe 0x322a502c82b10ba))) (q (q (w 0x1f9256bc7450962 0x25fc611c7eb0962 0x20ac5028ad70b42 0x2b7a502c85d0076) (w 0x12cc21e87670122 0x29743a5880b0f56 0x217401d8c070b36 0x28120fac1f50bc2)) (q (w 0x7d60fa882b0476 0x1df401d84b30ef5 0x4bc642443d907a 0x2332097c56d02ba) (w 0x7d421e482b8586 0x21761c08392887b 0x12c43ba8c870d5d 0x1dcc2ac877b0e62)))) (q (q (q (w 0x7d43be803b087a 0xffc2db41f5907a 0x20f6331815c887b 0x17242e2824f12d9) (w 0x25b61b88074919b 0x281656385010469 0x2812563c501158d 0x142c4544a058492)) (q (w 0x301e58a81f495af 0x105c50a4c858dde 0x322e2178428942b 0x3945b9897915fe) (w 0x2cea647c3bf0816 0x323c39d4b3b86de 0x2443774c85990a 0x65c0e14c85990a))) (q (q (w 0x11220cbc07d00ea 0x283405041c386c2 0x5c40bd80c5016a 0x1cea271c0e109c6) (w 0x17a437781f51742 0x16543cb4c85990a 0x1384136883c8f2f 0x63c28e483d8b76)) (q (w 0xcb626f832c8a3b 0x20c622e89791061 0x20c230ac4c70c29 0x1cba418cabb1706) (w 0x8544eb4b83990a 0x281650289d6990b 0x27fc0ae8503029d 0x164c2ca84df09c2)))))) (q (q (q (q (q (w 0x16e2281c5b70b72 0x16e611a85b70f2e 0x147a3cbcc7715ad 0x6945454ad78b86) (w 0x324620585b8991f 0x30920a7c501029d 0x15c19a4c2589da 0x137c161841306ee)) (q (w 0x32563af87de9927 0x31a64bc0df0519 0x248c08b81750142 0xf641c641178492) (w 0x5d60eb88d10426 0x2eca1c6c5510e41 0x15844d743d983a6 0x26be2f38b8e8e43))) (q (q (w 0x15da4c7c551131d 0x158461c45778aa6 0xcb62ac832c971f 0x1a024d4c4b11351) (w 0xa9c5534681854e 0x297e20e8a5e954f 0x2902577cb2115dd 0x15642dc4a418096)) (q (w 0x30e62ac8c908b73 0x3082461c2a51185 0x12dc5814c21854e 0xc3625b830c9607) (w 0x30921a5c2a70695 0x38c49a4c258972 0x176071805c926b 0x3223e5c04d0f95)))) (q (q (q (w 0x38c57840c98bc2 0x23f607788fc95e3 0x20f2069c0e301a5 0x279c404483d8ab2) (w 0x2ee651d8bb89013 0xeac2418177166d 0x7bc2a385bb0a9a 0x2740f5855d0822)) (q (w 0x1c844da4483848e 0x26d601c8aa68e43 0x8f241ec2351079 0x17a4597423d81c2) (w 0x27e45cd4aa78aa2 0x2c5438649d993b2 0x2c840fa889b0fc6 0x16541a3815c93f3))) (q (q (w 0x17421a3c83d0a86 0x17464118423084a 0x1f643c583810b36 0x17a45f14b2f980e) (w 0x2cbe5908b2e966f 0x2884423c84710f5 0x27e64fc8551165e 0xc5a560cac10e95)) (q (w 0x3945b98aff12f2 0x301c3ef43178816 0x1742597c9f90e12 0x10ec40187a30702) (w 0x27e440b859b165e 0x27e4597843b192a 0x27e627e87908ba3 0x9b40ae859502e9))))) (q (q (q (q (w 0x5ac28d4b2f8466 0x1e6630387989737 0x301e21c84ff1361 0x2e0a55cc4311571) (w 0x2e0e3a385d1139e 0x2a4648c04105dd 0x32660a7815c992b 0x5d6137846b02ea)) (q (w 0x2d8621c827916c1 0x301a4b6c06712d9 0x2443b34c0785be 0x17444cd85dd0e1a) (w 0x266e2e8818b1442 0x2441df80e51061 0x20c64cd85e90ba2 0x20c42f483bf062d))) (q (q (w 0x74c47f43179336 0x2142a8856b146e 0xc5e5c183170ba2 0x1c22418c9cf0ba1) (w 0xc5c2e887630122 0x9fc48143179062 0x20c620f83b28ba3 0x13844918a710909)) (q (w 0x156411a817511ff 0xe3c0a7859108d6 0xec570873f15aa 0x10bc22e4175862e) (w 0xdbc5a7492387ee 0x2d3e1698b8c9337 0x11ac2b8812d094e 0x288439d8c391707)))) (q (q (q (w 0x2b8439f81750e96 0x326e18b803b15aa 0x102c2d58b831079 0x1d2c64d8a210e76) (w 0x2b8439f8ad502ea 0x2e422d5c3170076 0xe3c07285ab022e 0x1d2c510873b0816)) (q (w 0x2b8439f846b02ea 0xc5c01d8ad50ab2 0xe3c5c18b2e822f 0x11ac08b81150ab2) (w 0xec56a8ae10e7e 0x12bc3fe4115862e 0x21bc3eb41178fe2 0x124e24983b082eb))) (q (q (w 0x16ae37f84af0e01 0x572437c0d90149 0x27be2ae823313de 0x273e04889cf1379) (w 0xec44881f5162a 0x272c61141f5862e 0x320c3af89c69397 0x271e18b803b03ea)) (q (w 0x2cbe2a185350b6d 0xe5c15287e715bd 0x10943404b838702 0x29c1d98b8d0072) (w 0x11dc15d891f039a 0x272c24889c71706 0xe0401d8891072e 0x26cc64842bb862e))))))) (q (q (q (q (q (q (w 0xb4c25480a7033a 0x74c5c5875f171a 0xe5c15a82bb137a 0x224408a83810256) (w 0xec4e581f51906 0x273c44841f5862e 0x7d618b803b03ea 0x2e2c2a581d7025d)) (q (w 0x243a097c12b04de 0x2d3c5ca42bb833a 0x273e0fa8115138f 0x1d6a5c1c14f068d) (w 0x1f72611c7610962 0x11bc56f4c918962 0x1ffc56fc65b03ea 0xec4e78c230e0e))) (q (q (w 0x1fcc56f4c9b862e 0x1c0418b803b0962 0x273c6118c9b0962 0x1c0256fc3170076) (w 0x2b7c04886bd0962 0xc5c01d89cf1846 0x49c5db81fa862f 0x1cd42d785b113de)) (q (w 0x9140e9810f0912 0xe0449282458b42 0x16be18b81f5022a 0x16bc39ac08516fd) (w 0x45608a81f5062e 0x8745d441f58e6e 0x4043b54317842e 0xeca2d7c9f503ca)))) (q (q (q (w 0x1dae1af8683078e 0x2b22492c5930f35 0x22bc1dc884d005a 0x116a4e7c46b058e) (w 0x103421449ef86e6 0x99463b4ac987f6 0x105c501893695bf 0x107c501870c9753)) (q (w 0xb44d64bb7882e 0x104416388af109a 0xb41d2484d88d6 0x22224d6c2cf11e6) (w 0x20da64dc29d0372 0x1e562ad85910f2a 0x98c20882411935 0x1cdc39886cf0ab6))) (q (q (w 0x36c06e80d7022a 0x5242244c9d814a 0x7fc0098798993f 0x9a40f181e109e6) (w 0x20cc4308039070e 0x1d2c05383b3076e 0x1cc45d485e10e8a 0x327439987410e5e)) (q (w 0x315a3ccc0a501ba 0x21841c282690682 0x29645f983b3076e 0x1e643774ba9883e) (w 0x315e0728a668f33 0x323c1454c9d8dca 0x2842647c39b050e 0x263411a4a118772))))) (q (q (q (q (w 0xeac063854d1943 0x104416480510136 0x328e2ad86db0dee 0x19c05088cf170d) (w 0x31c03a80b509c6 0x9261248055018a 0x138e028809b018d 0x2d40688beb00e9)) (q (w 0x1045f5c0c1119f 0x1a6c05380510136 0x1cec06c84030d9e 0x4543cc87370e62) (w 0x2e1a652c0a501ae 0x1cea203c3f7080e 0x151459647998f32 0x17b4201855b0b6e))) (q (q (w 0x329e01c8680965b 0x73441983b5067e 0x32a610a81e10a5a 0x124434d800f165a) (w 0x7d43cc872f014e 0x8f23ccc6ef194a 0x5445434b2d809a 0x32960ca815c950f)) (q (w 0x792655c0e117d1 0x11c0394b339666 0x2c4c1574cad80a2 0x2c4e2a5854d0f22) (w 0x31c2dd802b17cd 0x100c072809b1372 0x32be04d823c8057 0x16dc59785471859)))) (q (q (q (w 0x2f92616c12b0ae2 0x6ac1cd4be58b22 0x1bdc04d8b2c9963 0x104405280d90db6) (w 0x2cb608a8b150f62 0x11ac479c11111e5 0x2cb659687989967 0x171427486a50951)) (q (w 0x12a620f88310a4a 0x10443578ab1195d 0x29406d86a58da6 0x262a418c1150eda) (w 0x8d4558c501036e 0x2cb44188770996b 0x2cc57a48318f32 0x14401680c50276))) (q (q (w 0x1b5c3558b9f047a 0xacc15787908277 0x8f4659802a847b 0x9b40848b6495eb) (w 0x2bd409d4b2d847a 0x3c654840b0256 0x4540538041047a 0xaec60d413b8922)) (q (w 0x35c06c813a8577 0x32bc368413b814a 0x29c06c87170082 0x4ec3a98403014a) (w 0x297c653413b822a 0x14b40e68833076a 0x32cc015821503c2 0x124405386af001e)))))) (q (q (q (q (q (w 0x2b1a52fc1150eda 0x100c2ef8c6b0f2a 0x4ec52f874c8f2b 0x1b5a09dc8310f32) (w 0x1d7c4f2886f11fa 0x12943c8876d06a6 0x4ec29a855b0ab2 0x4ac2b881151062)) (q (w 0x394467413b8f32 0x2a2c2d7483180a2 0x233e13f85ae90df 0x9fc05248fd84a2) (w 0x32c41464a5f83c2 0x35c0524ac7850e 0x25bc09f4af5845e 0x4ac2b88af503f2))) (q (q (w 0x32612f80c895eb 0x4ee3cc8af50275 0x276212fc01508fd 0x16442b685df086a) (w 0x2b1c0a18a8a93b3 0x26c11e4af5991e 0x4ec08a86f90e32 0x4ac2544b9f8f32)) (q (w 0x8541418b669837 0x31ae0e581e096cf 0x323e20884e30d91 0x35c06f86cb196a) (w 0x323a654c70d0256 0xa32647c21501c2 0x1b2c0268c8f1666 0x156c0958891177e)))) (q (q (q (w 0x1b22599c7070b22 0x1c346548b331966 0x1bf408a86f91836 0x1bc43cc86f3173e) (w 0xa3c0fd4b338276 0xa3e616822f1626 0x934255854b1715 0x218413482d309d2)) (q (w 0x12ae2b883b3076e 0x17b420183b9051d 0xa3e2ad812b0ae2 0x1be414784a90df9) (w 0x324386812b022a 0xa3e3cc813b1666 0x15c414788ad0e11 0x4ee08a813b0df2))) (q (q (w 0x2a340598b5509c9 0xa3e0de81b702ba 0xa323ccc373170d 0x2a3610e81e502c2) (w 0x31d2589c08b01a9 0x1e82599c55b0822 0xee45a44b558772 0x2d562018b551693)) (q (w 0x1e725cfc13b010a 0xb8c1d5479d8822 0x30b62a185450f22 0xeac5f8837f13f1) (w 0x30b43cd82c113f3 0x1e76208855b0f3a 0x2e7c3ce8cb30ded 0x1c8a5cfc13b010a))))) (q (q (q (q (w 0x2a4e2a185831526 0x1c42616c1af0519 0x275a63ac4030a8a 0x151c650840301ca) (w 0x1fd6201855b0fea 0x30e62a3898d1871 0x105c04289cf0fe9 0x4b42554c8f8276)) (q (w 0x11444eb8ca1846a 0x1fd404284030f42 0x32842db4451810a 0x1fd6201855b1872) (w 0x114261cc2cf0559 0x1cec09d8c8f0fea 0x32141464451973e 0xb9c06c81af172a))) (q (q (w 0x24f45b9845f0dae 0x30b23fac7bb01ca 0x1f2c36b8b7381b2 0x2e1c19689d7042a) (w 0x105c219842f1526 0x45407287bb0fea 0x1db420587370256 0x21408a84510f62)) (q (w 0x1dac57a432d8276 0x107c06e8bf314ae 0x3d41398b3288a3 0xab23b5c41f1526) (w 0x2ccc2a283ab0592 0x10442ad876b025a 0x1144224476b810a 0x114606e841f11b6)))) (q (q (q (w 0x4ea3fac0dd050d 0x1eea3b5c32d0ed6 0x1dac3c1876d08a2 0xec2196c115065a) (w 0x17da3b5c2a70552 0xcb409d85bf11ba 0x9245f489949667 0x10c36b824986f6)) (q (w 0x1040518af50c0e 0x102c043808d010a 0x265607287b70f06 0x36436b804d0491) (w 0x102c04289950152 0x4ec08a87bb01ca 0x17dc599876d0e6e 0x92619685bf022a))) (q (q (w 0x328a196c2c913f1 0x329a4cac6db01c2 0x2341db88610682 0x275a1a0c41f010e) (w 0x218607885b718ea 0x1cec1dc89cf0f41 0x92409d80850c4a 0x13a417184a28f43)) (q (w 0x160c1d5888d0b8a 0x104459785b70a8a 0x156c04285710482 0x4ec12487a1083e) (w 0x90451e87368f43 0x1e8612481150f42 0x90420880d30e75 0x4ec04281150f62))))))))) (q (q (q (q (q (q (q (q (w 0x273e12487a10bda 0x206c12e829302f1 0x107c0958a9301ea 0x1b3a07ac4110482) (w 0x36c1d5888d073a 0xd041d980a906fe 0x10442ad841f010a 0x904042849101ea)) (q (w 0x31c02886aa81eb 0x3d45e887368527 0x1e8409d8115139e 0x23743a940f58492) (w 0x92607a813b022a 0x1d5c1a0cc1b0e5d 0x245a07ac0f50492 0x92620885930716))) (q (q (w 0x104412085ed10c1 0x1e861d080f4873b 0x2cdc09584a90f61 0x3d42a881150f42) (w 0x4543d0873681eb 0x10f45c340f581ea 0x12a6422887c887b 0x1f8a133c2671935)) (q (w 0xe762ad8b51073a 0x2ac23d0c8dd0275 0x3644ca48618256 0x63c4a2487d8ee2) (w 0xa3410a8a8b1036 0x181c30681af0e86 0x105c07083e4911b 0xe402183b70db6)))) (q (q (q (w 0x2e0c64143e58b22 0x1f643c58411111a 0x2341f2873b0b22 0x2a43b88411010e) (w 0x1e843ef87e310fa 0xf9609d808501ea 0x204c3ee8b8916a9 0x3d4042839d07ca)) (q (w 0x1564502439d8276 0x177c20589d901ca 0x4541ce87c10f62 0xe7609d80f5010a) (w 0xa3410a85030f39 0x1044409855b035e 0x1e0406e843b0bee 0x105c12489fe87cb))) (q (q (w 0xe45f483b706e2 0x1eac05480410c1a 0xd643e586eb01c2 0x10441f286eb01c2) (w 0x2143a5878101ba 0x3d409d8087011a 0xb2435f43e5873a 0x26e440d85450756)) (q (w 0x156c07180d3109a 0x2141f282410822 0xd621f2c13b01ea 0x8f2281c0e110c2) (w 0x214208855b065a 0xeac164869a8f3b 0x2136208855b010a 0xecc1da841d194d))))) (q (q (q (q (w 0x2a4426837f10c3 0x2343ce80870922 0x2d443ce873101ba 0xf961f2813b073a) (w 0x2a2c20e87130a39 0xa3422486070c12 0xda422688350086 0xd6a28ec0dd035e)) (q (w 0x13fc03382df06e2 0xffc1db8b87082e 0x38428180390f96 0x2a428e86d70c1a) (w 0x37408a87b70f06 0x23404280c90eda 0x1f0439b8115010e 0x4541f287bb022a))) (q (q (w 0x3261ce813b01ea 0x10e445a435b8742 0xe3421e439d89fe 0x154461e839d046a) (w 0xd6c3e085dd0b22 0x32606480f5022a 0x214397832d0e2d 0x4543a988810276)) (q (w 0x10e4494432d8192 0xfec2068c4309fe 0x164408a8753065a 0x3d607a80c90ece) (w 0x266a196c4231489 0x1e8437e435b81ca 0xe3608a80f50df2 0x1bd42fd861f0129)))) (q (q (q (w 0xe3460d86ee812b 0xd621c6c0f50e1a 0xe1c1d9439d81c2 0x1be204ac09507cb) (w 0x4ec37781150f3a 0x6bc36740f581ea 0x140e2b78ade887b 0x156c1fd838b0745)) (q (w 0x8bc0678a028a3b 0x17765a8877a819f 0x7ea0a8c1510b1d 0x234a2c7c53f0a9a) (w 0x164c5ce45fb8b22 0x1e762a283a28c3f 0x1e863b88b510fc5 0x1e6a30fc61f0f35))) (q (q (w 0x16fc30547cb97aa 0xee41b784588c17 0xee41ba8458906b 0x156c59e8b30909b) (w 0x1304158487d8776 0x13062018c3916ea 0x2ff218fc31f0579 0x119c5234881939a)) (q (w 0x22d6390872e911b 0x1cc2469c2c91829 0x35c50449178482 0x1b3c07389f0928b) (w 0x2514225835d06d2 0x2b24272817102f6 0x21ac424832f07ba 0xe320bdc7450ab6)))))) (q (q (q (q (q (w 0x160c4ab873f0e42 0x1d2c3a2855b0b6e 0x1cc4208817b126e 0x30d423d417b922e) (w 0x210c16b84670b5e 0x145437780f50e7e 0x1d043a2872f0a2e 0x60c08a87330e7a)) (q (w 0x11245f98287051a 0x15bc2ea44e595aa 0x1d2c2728591082e 0x8543908287049a) (w 0x37437744e582f6 0x13960bd84e50a2f 0x2b1c28a8bcb0d05 0x5243a28995851a))) (q (q (w 0x295c5b5844917e6 0x8542728517083e 0x156c5f2414982f6 0x5740af8ba889cb) (w 0x13a439f8723025a 0x160c2ca85c512ae 0x111c1ee85b7165e 0x145c096c7410e66)) (q (w 0x1d14272874b126e 0x5260bd81490ab6 0x39c2748af30539 0xda420b86cf0bae) (w 0x25a20bdc44b088e 0x25140d1851b0872 0x15b439f8ae102f6 0x131c1ee8ac918ee)))) (q (q (q (w 0x1d2c345886b1092 0x245c2ad87450e62 0x824129417b8292 0x298a14ec88b12ae) (w 0x4ec39f44e58b06 0x160c5ec8957010a 0x111c1ee85b70a8a 0x22d420f855b03b2)) (q (w 0x245c0bd81490e8a 0x104413385b88277 0x156c3ce85b682f7 0x36c0bd86ce84cf) (w 0x52406b855b0dde 0x4ee398813b122e 0x31dc21483c317dd 0xd7c41b84df0ade))) (q (q (w 0x11245f9824d07ba 0x4542cd8287088e 0x28543a08733042a 0x1d1409d81490e96) (w 0x1ccc228872e8293 0x4ec0a487210dde 0x52609d85170e8a 0x5242ad8be50e95)) (q (w 0x107c2ad812c82f7 0x5243a2817b0a2e 0x13944d4412d8276 0x4b439d413b92ae) (w 0x48c31d8666825b 0x222c16b8189053a 0x526275871b0dda 0x52439f848301e9))))) (q (q (q (q (w 0x17843a589370e8a 0x1cf421d812d0e62 0xf0e070897482f7 0x11461af8a4517dd) (w 0x166c5f984470892 0x1d143a08733022a 0xddc50644e581ba 0xa340d1869b0786)) (q (w 0x1b3c07086ef01ba 0x9ec2fb8591177e 0x156c21d812d0ae6 0x1a6a2cac2490e8a) (w 0x165410a85b989c6 0x1bbc272841701c2 0x1d142c88bbf0d9e 0x9ec20885f715aa))) (q (q (w 0x4b42b9855b02f6 0x2fd41f9417b8876 0x13b416a884287e7 0x18ee52b880a8b2b) (w 0xa72345c41f193d 0xa762da888b0312 0x255c39f8a9101e9 0x111c2248bef0b16)) (q (w 0x1ccc08a859b193e 0x178449b874b0e82 0x1cc421d812d0e8a 0x1cc42f0893717e6) (w 0x13ea376c43b025a 0x310227dc5c5031e 0x6644d8437f86fe 0x104169839d00f6)))) (q (q (q (w 0x29405483b5010a 0x10a20ccc37100ce 0x1b3a391c37706e2 0x1bbc06d82410b72) (w 0x1cc420886ed01ae 0x1bb61698c948b73 0x13962dc84e50ddd 0xdfc64981990851)) (q (w 0x38420b82490822 0x16443a28bbf0d9e 0x5ec2ad86ef126e 0x16e428b84e50b72) (w 0x153c0f38bd886ff 0x12145c785ad0562 0x11ac2b68b2901ea 0x17dc39f82c70b22))) (q (q (w 0x4b42b9855b15c2 0x16e413d817b0876 0x13ac5e5412d86fe 0x12dc25c8a9c82f7) (w 0xdfe5f489b683cf 0xfca272cb510de5 0x182228bc5190642 0xe722a7c08d010e)) (q (w 0x2fa403a80d5016e 0x145e28b844a816f 0x1c1a198c09d0661 0xe342d6c70118c2) (w 0x1c343798bb703b2 0x25fc2d6438d89ca 0x1c343798bb70de2 0xe361c6812d09ca))))))) (q (q (q (q (q (q (w 0x1c1a272c2c705dd 0x1bd408a859b08a2 0x111c2248bf30e06 0x16e61ec86c88b5b) (w 0x1e7629483af092d 0x14645a584c30e25 0x62414544c38896 0x277431f8123034a)) (q (w 0x281c24244c38986 0x119427282c706ba 0x130c4b284990dfe 0x1c0c37a82d305ae) (w 0x1e741da8419083a 0x1c045df86cb009a 0xe34096855b01ea 0x1c1c2c8892909d2))) (q (q (w 0x16b420f870d082e 0x252261c12d0b72 0x2560f081df0032 0xd942638c250a35) (w 0x85c10e8b671036 0xe1404a82150506 0x156c08a83b31066 0x1bc407a87010dea)) (q (w 0x130c20887070b22 0x1c041db82d7071a 0xa0409d409581ea 0x1c3438385f71116) (w 0x156c07a8701012a 0x104413d843b0ae6 0x32b204ac38d0986 0x67c42c86c90346)))) (q (q (q (w 0x1644494870709d2 0x105c20f84410e1a 0x120c07a80950e02 0x130c06b80df0d96) (w 0x183204ac12d071a 0x2a41c3838d811a 0xb5c3b583b3014a 0x17741b484c3876e)) (q (w 0x33a2d6c0950892 0x4b42d6874d0bc2 0xe140468a52819f 0x111c3b583b3014a) (w 0x26c36145ad97e6 0x1dec131824115e2 0x177622383dd025a 0x13ac3328bcb0cad))) (q (q (w 0x90414b429d853a 0x18fe37581c101ce 0xda414e878104c6 0x11245f985dd06be) (w 0x33c096876b0c76 0xa765a88774819f 0x98c073837f052d 0x23b436f81c1009a)) (q (w 0x1dd4224835d0fee 0x33e07a812d019e 0x16b21bfc00b0561 0x2a41db83610072) (w 0x1b0a1b0c4490986 0x1ffc1b045ad8096 0x130a2eec59b012a 0x33c2ad85dd177e))))) (q (q (q (q (w 0x1882261c591012a 0xedc0088039070e 0x1dac05480a50766 0x130e04a81150986) (w 0x97e495810104bd 0x25431d859b06c1 0x17dc13e813a86c3 0x1a2c3b089951116)) (q (w 0x130c31d83610ece 0x9ec21d85730ab6 0xf745f984490ed6 0x1fda067c0cf088e) (w 0x1dac08a859b08a2 0x1fcc223844917e6 0x2852067c0f5019e 0x10741f9413b94b6))) (q (q (w 0x107428b43618832 0x21c3dc44518832 0x1142261c0a5011a 0x1e74261841913ba) (w 0x188650187768bbb 0x177415382ab092d 0x4ec5b784e90c42 0x25420b81150b36)) (q (w 0x38c1208c3e8277 0x112c1b083210a42 0x1eac40581150b36 0x18fa310c41f04c6) (w 0x98c409862106d2 0x166c618813b0f02 0x33c20f8417025a 0x20f452687ea8277)))) (q (q (q (w 0x24a41248b9d0a0a 0xd8418a831d0642 0x105c08a859b07ba 0x126a282c591019e) (w 0x14a41d7879d16da 0x195c17f86bb0986 0x3840cf80b68987 0x9dc4948411009a)) (q (w 0xd7426183670dca 0x3d409685050896 0x106420e841f082e 0x1e7c2c88095019e) (w 0x33c20f88130ffe 0x2dc5b885dc816f 0x166c08a8095019e 0x1a0c545828c86cf))) (q (q (w 0x292261c3650a2a 0xb5c0e680a9071a 0x12ec3ce84971502 0x16445df83670972) (w 0x25409d80cf0ab6 0x49c4c54367816e 0x6bc1a386eb071b 0x293429087f10346)) (q (w 0xf741b0831d0642 0x166c2ee84e90896 0x130c20f81151016 0xd9c40585dd09de) (w 0x107c09681150b36 0x4ec0678419083a 0x26aa05bc0b7012a 0x15bc13b84970b22)))))) (q (q (q (q (q (w 0xd8615382ab0f56 0x1ec11a883d051d 0x13420880e117d2 0x1b44228828f86ba) (w 0x13a40cf8761177e 0x15bc13b85910bb6 0xd8405b87670eba 0x156c08a859b0276)) (q (w 0x107c20b80f5025a 0xa3c28b40b7819e 0x67c3fb8bbf0dbe 0x164414e85db09d2) (w 0x1e4c3fe856f04ee 0x107420c80b70fe6 0x3d40678417083e 0x4b42ad81150b36))) (q (q (w 0xad444c40b78906 0x131c38e847b01f6 0x33e233855b0b76 0x4ee00980150901) (w 0xddc4fd87270491 0x2d442c88be916c2 0x26c357428f809a 0x2d44369828f06b2)) (q (w 0x35c096856f0822 0x25405b80db01ba 0x90461986e4851f 0x4b43bd829d81ae) (w 0x25405b80db01ba 0xd8661986ea86b3 0x1e021b3c24118c2 0xa3c1ac836718c2)))) (q (q (q (w 0x36c06e80d7025a 0x1a92147c095016e 0x9041b043599406 0x105c20f83590f02) (w 0x904619435981ae 0xd6414787750dbe 0x37406b812d01ea 0x120c04a80b701b6)) (q (w 0x2de6448700812b 0xa3e3ba84af0ee5 0xd662238bf307e5 0x2fc42dd808518f1) (w 0xd8620885430ab6 0xd9e3bd84b10ee9 0xa740e084b10dbd 0x29406b80db052e))) (q (q (w 0x104412080d3010a 0x272c05b84e104ba 0xd82069c12d012a 0x156c242848901f6) (w 0x272c16382451846 0x34e096809501a6 0x22bc208809b17e1 0x2544e582c70222)) (q (w 0xac45ec4245825a 0x104412280a5010a 0x272c069836701ba 0x1dca04ac095016e) (w 0x8ca069c77b0966 0x21d447d8139032a 0x156c07a81d31716 0x25609680950256))))) (q (q (q (q (w 0x892096c0eb0e61 0x1c6c3a541958b36 0x1172112c7450e7a 0x1d2c0a48417025a) (w 0x100c3a28b510e7a 0x25439d87310bda 0x25439d83b90982 0x1a443a1836a848b)) (q (w 0x132c34186570736 0xa7628d851f099a 0x116c4cd82c11915 0x10f41bd80e905d6) (w 0x13ac1698bcb053a 0x16540ca874b044a 0x1d143a087330e7a 0x25439d83b90806))) (q (q (w 0x6561228ae10dde 0x8962ef85fb1731 0x12342dd81c70e5d 0x2142a4854503d2) (w 0x10f4074899a838f 0x131c26f89a90852 0x1474112874b038e 0x65416387111692)) (q (w 0x1d1420183b9048a 0x65604a855b0e76 0x24620e3c52b0dc5 0x2d844f641e98716) (w 0x9162b78591107a 0x18940cac1950e7d 0x18dc0e685fe86c3 0x1b8c2e081230a5e)))) (q (q (q (w 0x2141208af086cf 0x2ff40d1861488a3 0x85462282970b76 0x98c3ec845103c2) (w 0x171c29385830822 0x1d5c071836714f6 0xb5c37b800f07b2 0x52438d8965075e)) (q (w 0x119c1b08bed09d6 0x156c3c587d50fba 0xd864e58195012a 0x187c20b81490f95) (w 0x3ac4bc845d15fe 0xee45a884030ab6 0x25e451c44518bda 0x11440758b3b1246))) (q (q (w 0xd8420185ed0772 0x114604a860a86c3 0x105c41a884d18f5 0x156c22887810292) (w 0x2543b884030ef6 0x132c15f44518ee6 0x2d5a15fc5191696 0xb5c1dc82bf06ba)) (q (w 0x1c6c4b28bcb082e 0x11445f684eb0292 0x1dec3b984030b2a 0xd843b887690eee) (w 0x1bf20a4c0951396 0x3943474361812a 0x1e6a228c4030ab6 0x16442ef8435109a)))))))) (q (q (q (q (q (q (w 0xd84201855b0e1a 0x2ee407f86f0891b 0x93c12885b917fa 0x26a225dc7030dea) (w 0x1b2c0d78289177a 0x105c22d80d701d2 0x12ec417888b0b06 0x2f2c16b82bf06ba)) (q (w 0x156c38d859512ca 0x119c38184030dea 0x6ac4d4428989d6 0x2f2c16b8bfd061a) (w 0x13ac38d859512ca 0xa2215fc251049e 0x123437f87070772 0x272c1b08149032a))) (q (q (w 0xb5c29388808513 0x93c4b288430b8a 0x12541db448d84a2 0x2ff404689f4892b) (w 0x210c3ce82d706ce 0x93c23385c312ca 0xf6437b44bb84a2 0xe1c4e688bc8987)) (q (w 0x126c16b83b31066 0x119c52b848d092a 0x97c04688fc891b 0x14161c38bb4892b) (w 0x259442182d717f1 0x824102852e8a2b 0x199c3438259070a 0xeda004c0090c02)))) (q (q (q (w 0xc54004420585ae 0x10e421b85051802 0x9343ec878b0b9a 0x1452282c7e30ade) (w 0x1e2c2828517961e 0x141623386e30fc6 0x16e612f808d119d 0x165410283e50a0a)) (q (w 0x1e2c3ec84670dc6 0x7340438a5e8a0b 0x16ec2dc85148b77 0x119c371884305ae) (w 0x176c20b85048b9b 0x15bc2e684e91152 0x1f8c2c887d90f16 0x2740674505849a))) (q (q (w 0x1d5c067c411048e 0x2543f185910a0a 0x23dc1c682348a0b 0xa1c04281a301ae) (w 0x13a4545886f050a 0x1e2c1f285150c0e 0x1f743a186db0fb2 0x145e3c58516871b)) (q (w 0x78410083cf02a1 0x21c04189cd0a5e 0x105c28b8387039a 0x1f64233859b071a) (w 0x2d9a0a8c7e30b22 0x16bc15c868d06d6 0x97c046847f10de 0x1e2c23381510202))))) (q (q (q (q (w 0x1f8c2c885950fb2 0x2c3a0a8c7dd0e86 0x41028515082e 0x16443c58151000a) (w 0x2d0c28d41518fc6 0x5fc0d284ef046a 0x16442ad841102a2 0x54604a87dd0fc6)) (q (w 0x14140a884c30ead 0x26820a8c0950fba 0x204c2e6856f1712 0x2932100c24d0ffe) (w 0x181c265886f1286 0xee42dd84670012 0x202c2ca84670dc6 0xdc46e80a68013))) (q (q (w 0x2215cc2d70d9a 0x114440582b90b72 0x54423386e30806 0xa240ca81491396) (w 0x204c2c882008013 0xa244e580950012 0x131c5bb40098292 0x7f2100c7ab16c6)) (q (w 0x2542c8859b019e 0x1d9c1ec86be819f 0x5441008009019e 0x52414489cb032a) (w 0x262c27485148013 0x49c0db8087011a 0x33e10a82350b5e 0x7f62ad802b0d7d)))) (q (q (q (w 0x7f411a817f019d 0x1bac40582010572 0x54422888130e86 0x52414489cb032a) (w 0x3bc58d40098012 0x1144241876683fb 0xa240ca81510012 0x2c92004c9cb0292)) (q (w 0x16da004c009012a 0x1b6c2088a43019e 0x1d0c16b829d0b06 0x165438d8bcb0b8e) (w 0x1f742fb84eb057e 0x15cc2ad878b0fb2 0x5462df827b012a 0x12ec24682050929))) (q (q (w 0xd9a100c4670ffe 0x295c16b8101075e 0xafc38d89651476 0x806233820109d6) (w 0x1b921b3c9f70f3d 0x854067828701b2 0x36464e40cf8ffe 0x1b0a1c6ca430516)) (q (w 0xae42ad80cf0056 0x105c0a88403071a 0x33e1b38201114a 0x273414e8a4317f9) (w 0x29ec16b8527097a 0x13ac38d882f12ca 0x22942128423019e 0x33e1b380950402)))))) (q (q (q (q (q (w 0x5463b083d90d85 0xafc3ae83d90d31 0x1d820a8c36702a2 0x290c63942018906) (w 0x29ec16b84bd053a 0x1c6c4178bcb12ca 0x54410084eb0b2a 0x33e1b38095019e)) (q (w 0x14a420b81990a0d 0x1b7424c85b51316 0x68c0d581af17fa 0x272c3f385bf051a) (w 0x94412787eb09d6 0x1e41ab80b882a3 0x262c032835d0a0e 0xa0436e851f036e))) (q (q (w 0x8d4093815101b2 0x13ac4e585bf042a 0x1a8205cc24d0fd6 0x100c2ad80b90056) (w 0x2406787d501ca 0x6540a482891396 0x299c36e402b812a 0xac4458743082e)) (q (w 0x2543ea840301ca 0x33c3f584eb18d2 0x272c0a48009032a 0x134c4d440098512) (w 0x2ff431b81ab0cae 0xd6c5cb402b8246 0x1c4428e85491056 0x100c2ad83b9058e)))) (q (q (q (w 0x1e8205cc00906c2 0x1b436d40cf812a 0xd7427286ed009a 0x31bc26389a90a32) (w 0x13ac163894d05a6 0x1b604a87dd019e 0x137c12282491801 0x15bc41e8c6f16c2)) (q (w 0x33e04a84110b22 0xd7436d804d1955 0x13ac4d48519035e 0xd1c63784c70fba) (w 0x25420880cf0fc6 0x1b604a8c9100da 0x2e403683b90981 0x26a2004c009032a))) (q (q (w 0x1b60d5821d03a2 0x1f5c38c809b0d8d 0x312a004c009012a 0x96c4434095885e) (w 0x33e0e084a08173 0x2624180f50011 0x5260958571188d 0x1ffa0a8c24d1715)) (q (w 0xf9c2d341958966 0x1d7455b87768333 0x806458839483a3 0x216a122c43313dd) (w 0x22e2144caaf0676 0x2ce214ec5310a7a 0x265c28c42b987ee 0x8942d987c1098e))))) (q (q (q (q (w 0xd7407a87bb0a6e 0x2d422f87af07b6 0x164c1fb886301ca 0xafe25887ba844b) (w 0xafc3da80f50f5d 0x164c1fb8863044a 0x4543aa42258492 0x1cda1adc753068f)) (q (w 0xe3608a83618012 0x1aaa1d7c42d1831 0x1ce21e7c009022a 0x8bc3a3438d871a) (w 0x8be117873687b7 0xf6c2b58abf0776 0x17b411743db8bda 0x8bc00483da845f))) (q (q (w 0x8be115873901d6 0x8bc1edc1150e71 0x9c02f422b8456 0x1cda013c0c50186) (w 0x4545c3405f87b6 0x13c42e540c3950a 0xff40f440c58842 0x2a400880a483d3)) (q (w 0x88410c8bdc8023 0x2c2c51f8644845f 0x11461f082fe87ef 0x299420f88db17e6) (w 0x190433282590b0a 0x126a12cc0dd0c96 0x11fe05480370072 0x892246c03b0edd)))) (w 0x263445b4225885e 0x12560a481d30aba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,139102516093015),(5,119860593524869),(6,9664757776),(8,2147688453),(15,7674638256168252850309),(16,761166618121920597),(18,8412688191693260423366),(19,66498447197157976790220944),(21,11602018595223797224461188851084457282010018537478),(29,66527433515093),(44,7231902889799566033029),(46,869299193365471387),(47,16980279464),(49,5476443726140886613743508215889926),(54,314473344153957999514575323181),(55,3910998008641085620268),(59,936845489248239752),(69,11678351515),(74,8486515706431924699238),(91,126451958226968),(92,1126006022332702874),(97,1139530566720929996),(98,572019281593229374),(100,9335092931772841107481),(101,9408979025202096021672),(102,761165517469425716),(103,869299194304995473),(105,1026926276277772352),(121,32040223829836485148057604),(122,139103724535895),(123,16711876821),(124,4612122914324513988628),(129,1315079681447600132),(130,1315106069726666756),(138,16979255381),(139,9371981942711529709673),(142,122408425186410819356295234),(145,161631296610310),(146,161635054764071),(150,123706333732928),(151,140203236098217),(152,69827377856572),(153,810743052025249844),(154,38387564232378275183771710),(157,486445941138726917),(162,4612122914324849532948),(164,127006345175209),(166,140750441750688),(167,140203236565167),(168,127005539745855),(170,21104030009139818081447655068085469228),(172,563000534983155748),(173,103915861745684),(174,12483674284),(179,37480611406062145702838309),(185,103915460042918),(186,8486529217774857560160),(188,1067474069577007252),(189,572019281995980887),(197,1008905279020638229),(202,66527634989157),(203,515041091128496350622567727240),(204,563017030140862524),(207,16040902799),(212,292766964148019217),(225,436900846203306001),(227,468430990323638319),(231,8412526042313049579686),(232,7084360440965059412075),(234,1031430429688012936),(243,7181500496),(244,17114554581),(245,103366241058964),(250,139102449369175),(252,9482734445509794406566),(254,1013431976714764433),(256,414377898989232148),(258,56631157776391),(263,9298023808193998979227),(274,9445872500154771120212),(276,37480611392548597437677612),(277,16980385985),(279,21104029996757999467943174895263260718),(280,12685058222),(281,139100905971886),(282,16980091054),(283,140202833617065),(286,15503532164),(290,8302025743848468381841),(292,139103120875733),(293,4612235519711112863829),(298,67793163366038864226610669230240669762),(299,88255274419400942658158596),(300,170158797699022534937725350579777715929113),(302,12953575596),(303,31435797993665150559920133),(307,77380587498748243787415740),(308,69825297276990),(310,1564844),(311,17114325164),(312,140199880671404),(324,3837386685927398170694),(327,8486529200182671515712),(328,9150346227178059522133),(329,66498742345056558267899988),(334,1135042911152996548),(337,1081411),(342,1613956),(343,1630340),(344,1728644),(345,1859716),(348,9445872500154973249752),(349,1144041314314608809),(350,1459212463857246212),(351,954829648503300180),(360,4612122903329531928601),(364,1468229559387799623),(365,1468220762757849094),(366,869298092913451057),(368,3726688205987186515988),(370,1062975419496824969),(374,2535563671855448907461402672087084),(381,69218234859624297375694901),(382,3689691126249694732292),(383,15053020595190753755202),(385,1679492),(387,860257356205662311),(388,1695876),(390,279807395833728110513388732462),(391,1794180),(392,1107991623890280617),(393,136901815607429),(395,1000293939306801620495058313269),(399,1459226208289464324),(402,9445872495206566863053),(406,8523571287),(408,117110941851817),(409,16913375373),(416,8523206479812238172212),(417,38387453479846891496267846),(419,139100301205556),(420,17181450385),(421,262474421489161483201370275844),(426,9150125543098461863989),(428,2515281263461055152098503842873376),(429,139102449467444),(432,1139503072822354004),(433,16711950529),(435,69825968529475),(438,831929559901757939104627564577),(447,119860929085644),(452,14351972260597132320786),(454,16979918969),(461,14905541226988472623148),(462,1139531663681945745),(464,16711999701),(466,990910679573102740),(468,1031443076219551892),(470,9261364524272049627284),(471,9445881521098324664513),(480,6494042131851214160008),(481,114361021825169),(484,441403896880578610),(487,139097080275031),(491,1121523314164293729),(492,117110136447109),(493,16979918933),(495,140750441808032),(498,6308945939),(503,123706870472837),(505,307041169708493863709275947074),(507,119688268305298858082418720),(515,9335065932723455115348),(532,119860593524904),(533,311992929939422362203222278210),(542,756683909819277361),(550,508960090381033489),(552,1010196854899879905402200621122),(554,277331515939669825596911108140),(564,213861857525859),(566,1067421839351357493),(568,122106193817084351813787701),(575,3837386691971423346695),(577,16980287669),(580,129757741613220),(582,864757655888633920),(583,247607957346947703477347958790),(585,4095650118955552137298),(586,139103724544169),(591,218259904036963),(592,869299194305052817),(596,9187289264818058068020),(597,1040422781911285847),(602,563017029469773901),(607,9150598490336890331256),(610,554003234286264358),(620,13429734148748914294828),(621,1639378441399312433),(622,13429788191944442740780),(625,8117526762517664243845),(626,1031441426616467592),(627,138554371571884),(636,4612194982366663966756),(637,906210496653181138927253831743),(638,13355376722),(641,1153061709319626945),(644,139654017630382),(645,131407076245678),(646,139654017433774),(654,1139531116745236676),(679,15089733919008555704326),(698,68723436593188),(699,1153058410315161825),(701,1148554810553467073),(703,17181909208),(704,12950091770787864870978),(711,14161526950),(714,4169432591651232735311),(718,9335151500564068925549),(720,125906699329705),(725,1035953266741813272),(726,11342520432),(727,2150185501824687082370019671310342),(734,1157563659343888511),(744,4538191810746502094868),(747,1153061708313116862),(748,37480611406061045989883948),(766,139104933036225),(767,1769950938648330244),(768,1787965337157812228),(769,1121526065091354820),(770,1751958533056086060),(771,1823994134176776196),(772,1842008532686258180),(774,2435051291319650533380),(775,14955478273593419461961689672676589572),(776,3252489),(777,3318025),(779,3219725),(780,3186959),(782,3318031),(785,3350805),(788,3318043),(790,3219749),(791,3252517),(793,3350821),(794,3186983),(796,3252519),(798,37782916828106975730901013),(800,1769972931565568044),(801,1040457421158785193),(802,1783483730447679532),(803,572024230469156911),(804,1819512527466643500),(805,1842030525603495980),(808,3285297),(810,14352044320389790793794),(811,14499618272979467206722),(812,14794766178158820032578),(813,5704802357),(814,468430992873914404),(816,3350845),(817,137451705696443),(821,1842007436194955310),(822,572024229798355023),(824,9482387620504831451221),(825,563003284902903825),(826,3318085),(828,3187015),(830,3252551),(831,3318087),(832,3763487110841554223108),(833,14942340130748496445506),(834,14647120165776485146642),(835,14610298737421724516418),(836,14757800630218742456338),(837,572010484829118496),(838,3318097),(841,3318109),(843,140204444229813),(844,1081451),(845,1376388),(846,8275485590897981956027835883208736),(847,8302034753247149424800),(848,15301902436),(852,8818579617206003564698),(853,14228160596),(855,12885983296),(856,16912515196),(857,9445881518349880926377),(862,98963563388949),(863,17046732926),(865,1081456),(866,1081430),(867,15436120166),(868,1081368),(870,544992186539229222),(874,9150233644883486449689),(881,468430992672546863),(891,15033466976),(898,508963938873499696),(903,1121527164602957921),(904,1031448024491663570),(905,15053034108739421585474),(906,1139536611954204808),(907,12080676916),(909,572019281996062790),(910,544994935452770340),(911,68726255427661),(912,140754468642997),(913,119860794556561),(914,9445872512250003554485),(916,117110136520878),(917,1153061707843117231),(918,4612231016111485501508),(922,125906229469205),(929,508942496181723153),(936,563007134804353069),(943,17114833121),(956,95119098560645),(962,73752887527039391577047177),(964,1117012568181407864),(966,127008761233574),(967,129757741392005),(968,127008761233577),(970,9408979022453518639317),(971,77380661434359820144066734),(972,68010121088617062100770900),(973,77380587633871626778149068),(974,4058752127208572772435),(978,16644079736),(980,17282012711237326575327518455906025508),(982,1035926878865449012),(988,123616465476733269268643844),(1005,37783101313563761207640132),(1012,572024227247915055),(1018,436884902144081945),(1024,572025878461669447),(1026,572025877991931983),(1028,307043285734533586578026545200),(1030,9372054001961546399910),(1038,12148121733),(1039,103366241099909),(1040,69827377741886),(1041,6308946005),(1042,4686022496006420889647),(1043,1117022465329275000),(1044,77077323026176458423279776),(1045,1139544861513105613),(1046,130857387319462),(1047,572024230469492798),(1048,1013395138041413765),(1049,6308945971),(1052,135251877028006),(1053,135802303979668),(1054,1139548160047939758),(1055,140754200477925),(1056,15089819494548301324294),(1057,495453140528439366),(1058,977380083239649332),(1059,1121530455687692312),(1061,1116981226327769152),(1063,9408979022453115945148),(1064,572010484829167686),(1065,1153060609539883224),(1066,1148541614803321025),(1067,257522661737749244834262409248),(1070,50583374045252),(1071,69827377872990),(1072,30831187460381592374026244),(1074,9003024536647971258573),(1075,47834460618772),(1076,69827377872958),(1078,4612235519711716900941),(1080,106115355779241),(1081,990910679573176468),(1083,42041906573270440252408935167459459104),(1084,136905640345652),(1085,16712106200),(1086,9445872513349314060436),(1087,140754200355045),(1089,5172638446277990141194655717916862),(1090,262470492037476332793191841836),(1092,77380587606836832189685934),(1093,572019281996005438),(1094,3837386693625053306912),(1095,108862993629286),(1096,125352446599192),(1097,130857387475113),(1098,16980025492),(1099,9003002016999425859732),(1101,17114833145),(1102,1134960438653132824),(1103,69825498669118),(1104,382843355748802580),(1105,67623992074276),(1107,118761551667348),(1109,9482747966750613733440),(1110,16712122581),(1111,125909249728676),(1113,2271904730338006202848682145497134),(1116,9298258017367942070468),(1117,1135037411916849288),(1119,9298190461723391656069),(1120,1040455773300588713),(1121,32040223973969267557703684),(1122,4612194982366663901220),(1123,103912238432364),(1124,136901345706132),(1125,572010484829143110),(1126,2576168108166656024956687278940204),(1128,9224471042172615540923),(1129,990909030104211589),(1130,16980025477),(1131,69827377856604),(1132,69827377725500),(1133,4685909894469454929945),(1135,1153058410315284693),(1136,140754200477909),(1137,140204578291884),(1138,562985691106377760),(1139,136903761657940),(1140,563017031214440493),(1141,17181450416),(1142,508960090515308561),(1143,563007134804615245),(1144,140750441922748),(1145,1031448573777354885),(1146,414377898519330836),(1148,563017029805252677),(1149,134153036538020),(1151,1139544861513105581),(1152,990895284665188492),(1153,67623992074260),(1154,4612100396326712680473),(1155,58035080926042198874169369),(1156,563009333223923732),(1157,136905574113496),(1158,106115557138606),(1159,1144041314314469545),(1160,68725651431484),(1161,563003285440069692),(1162,9408947493954839863391),(1164,140202498285778),(1165,1098981675319574661),(1166,1098977826827509908),(1167,382835108740366361),(1168,9224227824150016016556),(1170,77380587606841232384024780),(1171,106115489988768),(1172,140204511707358),(1174,382843355748802585),(1175,414379000178581529),(1176,4612122915425703338009),(1177,563000534983155732),(1178,869298093719625883),(1179,139649251811423),(1180,563017031214735452),(1181,563017031214342189),(1182,9445746397716004733073),(1183,136905708208309),(1184,136903761657952),(1187,486445941139071012),(1188,69826370871355),(1189,495453140528291910),(1190,495453140528324678),(1191,9445881489759759761553),(1192,1098977826223325317),(1193,135802303979653),(1194,7674638264415596716168),(1195,572024230469492830),(1196,16443228326),(1197,77380070868302693309612176),(1198,12483657775),(1199,76170776127303093832450181),(1200,12953559214),(1201,1153061709118619873),(1202,495453140528439334),(1203,127004733988935),(1205,139654017376430),(1206,932333093527847048),(1207,9194119188),(1208,572019281996062758),(1209,136348636741648),(1211,9445746396616225038496),(1212,9445872500154570481824),(1213,9445746394416664912032),(1214,563017031214735420),(1216,972894630654935133),(1217,16711983320),(1218,136904701681880),(1219,140203236147366),(1220,1153027620096704657),(1221,1071953480082833553),(1222,15503605935),(1223,1139548161390158012),(1224,140200686010534),(1225,103366240837765),(1227,1035944471051493460),(1228,124807187701924),(1229,1013430876934627488),(1230,1153061708783009985),(1231,1031423832416747653),(1233,135255970693295),(1234,1153061709319389359),(1235,127006345150639),(1236,4686017992406793510960),(1238,8449626720235536687237),(1239,1148555360443572417),(1240,1071978770998018193),(1241,139654017458350),(1242,3689691127350883926025),(1245,1153061707440685272),(1246,1026919679208005684),(1247,136901815607460),(1248,17181909173),(1249,136905574113505),(1250,12147925016),(1251,1040457419346075733),(1252,1135032458745421929),(1253,126459139006569),(1254,454899300049502253),(1256,1747442840008957956),(1257,68726724984891),(1258,4612172464368527310884),(1261,106115355779217),(1262,123314603042287727034376258),(1263,69826371133531),(1264,8275537589216073184804686313168962),(1265,4169459613798752714829),(1266,139654017433777),(1267,62129588469808),(1268,454892702778163205),(1269,572010485097603104),(1273,10805051408),(1274,454899300049461268),(1275,572019282063188035),(1277,981897982156210240),(1278,34155991781788153232621605),(1280,990912325283381388),(1285,7637744768020833730696),(1286,8043699247229109936261),(1287,508960089911697440),(1288,9445746396616023343249),(1289,7674633752568625463432),(1291,1135032458544029763),(1292,563003285440167968),(1293,16912310332),(1294,572025879736918076),(1295,76170739305852197136924732),(1296,69825498636373),(1297,37783101295547713162223652),(1298,8389484636),(1299,68725651243067),(1300,1117007068609519736),(1301,69827176046639),(1302,17593863905287),(1303,68726725025851),(1304,68725584339004),(1305,277330608654923736974124138512),(1306,3099395315889445421062),(1307,134153036538004),(1308,1026940575633997924),(1309,58830852235300),(1312,1135033011521355909),(1315,3837386691975785865248),(1316,54406274005577586855911476),(1317,17181450409),(1318,486445941273698372),(1319,140204444229801),(1320,468429892825489444),(1322,6510305367),(1323,8523702366),(1324,69825297129531),(1326,1157494381789184064),(1328,134702322122836),(1330,572024229395554336),(1332,572025876515348512),(1333,4501496501875354517541),(1334,37782953708079925550268453),(1335,4612172464368527114300),(1336,1613989),(1337,311992929976338370547801489474),(1338,4686035998007800537120),(1339,5172638446277990208748650128474302),(1340,9003002017000365523125),(1341,69826370846779),(1342,76771438557433324471173196),(1343,2271899778577775274351287710793772),(1344,7181320242),(1345,571992890025566240),(1346,119860593524822),(1347,4649056922773817245740),(1348,9408947493957323702462),(1349,14905446628856040955950),(1350,292763115857379348),(1351,134154714316981),(1352,14295769269),(1354,119688342092277903713206338),(1355,572025879736934462),(1356,563003286044188704),(1357,563009333223759925),(1359,3984965149814424215629),(1360,68726725247067),(1361,4169432590551519699012),(1362,56631359103055),(1363,139104932913377),(1364,114905475416096),(1365,31435871794158843363450912),(1366,1468220762757849127),(1369,9482747976646218530880),(1370,127006345150633),(1371,563017030878896181),(1372,9445881507353825239200),(1373,1153045214162182304),(1374,572025879736934494),(1376,9187577550725990121598),(1377,15436865735),(1378,4686036006804967432240),(1381,4612194982366663966780),(1382,125907236061293),(1383,508966138500735047),(1384,37783101295547711215902773),(1385,4612194980716792520757),(1386,125355600846953),(1387,38387564205351728073662512),(1388,4169450606599229415441),(1389,508960090381090833),(1390,108864805601361),(1393,126455112474729),(1394,1108016365720551590),(1395,563012082741321764),(1396,1099008066954502308),(1397,6457112614906776092808),(1398,88255274473445787856699396),(1399,1121522216397611177),(1402,122106193763037305243082784),(1403,633902378470266619079974944941),(1404,123315119627687931564097602),(1405,869299194305134737),(1406,9003042553245705347282),(1407,9445746396616225054880),(1408,125906229543045),(1409,309519165997544756919495245870),(1410,508966138433806372),(1411,12148080789),(1412,563003285842878496),(1414,52232909922324),(1415,140204511576175),(1416,16980582593),(1417,8191210148325296963726),(1418,53330676228116),(1419,120960776315013),(1420,544997684567384131),(1422,140203236540623),(1423,572019281391763503),(1424,16980582625),(1425,69825297096763),(1427,1787984030600568836),(1428,127008962683044),(1429,129757741752484),(1430,127006412185736),(1434,53332421533776),(1439,119688268305299409180672066),(1440,508960090515251217),(1442,8302034753247350726816),(1443,81919455436868),(1444,1031448024491663508),(1445,508963937866604583),(1446,1099005318040944804),(1447,13355376725),(1448,140204712829121),(1449,1153061706366836926),(1452,138554371571901),(1453,9224385468831423414426),(1454,562985691106394148),(1455,129757741613093),(1456,1148555360443424943),(1458,127004935749768),(1460,712771),(1461,69825498636355),(1465,508942496047505425),(1468,4612122914324849532953),(1469,1139547610023706840),(1470,136905708314849),(1471,125906229469332),(1472,140752589430953),(1474,7969952820925654245509),(1475,981901280825409620),(1477,127006345150630),(1478,5839167558),(1479,125909249466501),(1480,73753182891143742128226472),(1481,10847153946333888954374),(1482,127008962560169),(1483,119860593524760),(1485,4169459613796068098093),(1486,119860593524848),(1488,436895897461628953),(1489,9445863504498644082848),(1490,31435797993673398306627605),(1491,9003042556543770403012),(1493,140204444647649),(1494,1107991623152033961),(1495,121504558719036),(1496,604179122219675351011686326332),(1497,959366238378991749),(1501,4612235519711112601653),(1503,626473226744648405331644784657),(1504,2150158273189152981948456065581074),(1505,815248301188522150),(1506,1004372544080191591),(1507,4686036006804967399511),(1508,572025879535558743),(1509,69826371084375),(1510,563003285574426644),(1511,135252682432678),(1513,2040021),(1515,563003285440184340),(1516,1031445275242807444),(1517,68726725271643),(1518,2576128491667288936085707345477676),(1519,382838957635182617),(1520,118760544960593),(1521,17181909236),(1523,9261364524271848161428),(1524,7674633757517434462344),(1525,557139514502124644365111459973),(1528,1022438075987951764),(1529,53332622811168),(1531,959356887429316694),(1533,3136216737647807332357),(1534,3910970977696532979718),(1535,563009331411722260),(1536,1008926177124515936),(1537,74961886890405146164863070),(1538,4612172453920750608409),(1539,140203236384913),(1540,96768366002309),(1541,262472305979671137239970709570),(1542,4686022496006420889679),(1543,32644834507263269157642261),(1544,119687567288493311217205314),(1545,9297717512835426689077),(1547,1010196855158174857030877593632),(1548,1153061709118423233),(1549,1040424431178752087),(1550,68726724976693),(1551,436884902143983641),(1552,32040297760945562395926534),(1553,1035926878462746676),(1554,279808000370424893023302664236),(1555,9999482905),(1556,46732801155080),(1557,4685981960860726730799),(1559,9445746397715535364256),(1563,9076834016644946051240),(1565,860257356004335719),(1569,981897982156111924),(1570,468429893160902701),(1572,2150158270771006118243477641109550),(1573,1035947774888738918),(1574,16712106209),(1575,46732801212441),(1576,1010193228122421062065237540896),(1577,134152566636605),(1578,562985691710398512),(1579,1013431976714739857),(1580,32038674276312695781498884),(1581,15089914069593136472110),(1582,990895282853200005),(1583,68726725238869),(1584,572019281996005463),(1585,4612194980714644938772),(1586,10805444672),(1587,108307734503444),(1588,495453140528324615),(1589,32989308690452),(1590,75318694191124),(1592,3837386691973973352455),(1598,134155922612393),(1599,131407076245681),(1600,869296994006646920),(1601,1026943868463816800),(1603,1099005318040723589),(1606,130857387548838),(1609,139103590523025),(1611,436884902009765905),(1612,1148544913941938348),(1618,105015844151468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ee32586b909b9 0x258a260c36513c5 0x1222261c5e30ad6 0x78407d852708da) (w 0x1ec2236c21f03ca 0xd6a269c1150012 0x109a1adc7550012 0x15c425244dd8b02)) (q (w 0xe941ee85a889bf 0x2d12282c2b508f2 0x198411345078812 0x145e20089768a2b) (w 0x1606320864f0361 0x86c2908519030e 0x2ab424b45938992 0xf8455045b38932))) (q (q (w 0x4044a389e88b6b 0x16e61fa845c8b6f 0x29a2ddc3910b51 0x12c444745cd806e) (w 0x128c0cd850c8bbb 0x161412545fb894e 0x182e03289608497 0x28e230ac5630745)) (q (w 0x28e230fc4b31172 0x1886259861f0ac2 0x2602312c5fb0d8d 0x154c45c463b810a) (w 0xef41e787a48c7f 0xacc2af83a31172 0x36c63682ee8cc3 0xb42333c00d06fa)))) (q (q (q (w 0x190432781b104b2 0x14642908751030e 0x1a402682ef06ba 0xab415186990cce) (w 0x3074600869b055e 0xf3c35884c90966 0xc3c1818309150a 0x107444240698f4a)) (q (w 0xf840d381ad0ccf 0x113433985210892 0x199a0d6c0db06d2 0x11240c383e907c2) (w 0x199e28c85210896 0x13415782ad15b9 0x132460e81ad001a 0x2a1425983cf0d62))) (q (q (w 0xc2418786990546 0x199a347c69b0606 0x1a6434785210ea2 0x13242598c1d0546) (w 0xc2454283cf0d62 0x228a333c30f0606 0x1a3e49d822301fe 0x110c295859303bd)) (q (w 0x1a3c26489d508fa 0x149421f83b28887 0xece264897d0b52 0x110c1d981dd00d1) (w 0x30740d6866701ba 0xf3c25986b10992 0xee43d28c010d92 0x2a141518699077a))))) (q (q (q (q (w 0x6b61818309061e 0xa8e15782ad17c1 0xa8c28c84eb0c49 0xc2415989af0d7e) (w 0x87c4fd8069055e 0xc3c18183090992 0x21463187a50966 0xece2f386b28547)) (q (w 0x156c35882a3172d 0xe9429885330aaa 0x198435081ad0746 0xc3c54282b1055a) (w 0x2e5a151c3030612 0x27542d481dd00d2 0x1ac425984c9080a 0x157c2ad87a50d42))) (q (q (w 0xc0c184830f0aaa 0xdf2034c2a307ba 0xdf617582f1009a 0xc0c18482af055a) (w 0xa8e15184050d36 0x1e9451c83cf1171 0x1a415183bd035a 0xc3c54282ad0566)) (q (w 0xa42034c3030612 0x28e431f87a50bba 0xabc15686990566 0x30c54286ab0d36) (w 0xc24181830f00d2 0xa442b2861e835b 0xab434c82b30f4a 0xc3c06186ab150a)))) (q (q (q (w 0x1afa148c3090606 0x168c4fd8585149e 0x300436483e716f2 0x11bc2648291077e) (w 0x1aac34d81d9035a 0xc3c03480c30d62 0xea0d6c3090606 0xc3c54282af0bba)) (q (w 0x1aac34d83030612 0x87c5b9429180d2 0xd8c364800d0d5e 0x1e24178837d009a) (w 0x30c35881ad0522 0xabc156869b00d2 0x1a61818309061e 0x1a8435584ad0041))) (q (q (w 0x115c3638aef0c2a 0x15fc48582eb06fa 0xac415782ad0d32 0xc0c184830f150a) (w 0x6b603487170aae 0x18fc35084ad111d 0xef435580c3019a 0xabc15682b3035a)) (q (w 0xc0c184830f150a 0xf7453c40c380d2 0x3ec62941ad8ac6 0x1a8426489d50b52) (w 0xac40d685631172 0x1c5c31080cd0d56 0x1ac415982ad00d2 0x30c3d28a85079e)))))) (q (q (q (q (q (w 0x1a61818309061e 0x1a6a061c3bd0745 0x84461b406980d2 0x177c15c415782ae) (w 0xbac5d388b8835b 0x46c01182ee8423 0x22e424281770652 0x1c14278885e8237)) (q (w 0xa4604385fe82ef 0xa8e23386e310ad 0x8243d4816118b1 0x1c151828d050e) (w 0x3162003c4670006 0x2aaa151c2030006 0x11f2156c4670dc6 0xab411482a30b3e))) (q (q (w 0xf340038203188a 0x21c03f852f1502 0x26ea003c467014a 0x2c034407f8bc6) (w 0x8a61ba8203973a 0x117457f8463085a 0x92151c3bf0bc6 0x157c574402585be)) (q (w 0xac65e987c0855f 0xfa422542eb902e 0xc0e0768a0a85e3 0x237a187c1b912c1) (w 0x25f2194c5550ad6 0xeec07b437d8a4e 0xff4181800a879b 0xff40054303881e)))) (q (q (q (w 0x594146400b881e 0x43435f416b82d6 0x1e32221c74b079f 0x75c55a445788d6) (w 0x1d2a2b2c12b1902 0x5fc0ae85938212 0x181c05f86490166 0x202c0078029005a)) (q (w 0x73405280d70f56 0xe40f282230396 0x20640f1852d076a 0x1d9c05380fb0012) (w 0x1d2a016c6bf0fa6 0x38c05f8593126a 0xb404286bf0052 0x5fc5818812805b))) (q (q (w 0x16941da833f078a 0x14b40e5883312c2 0x1eac0ac81df0a4e 0x1f4c004881901f6) (w 0x110c01682150ece 0x1d9a016c7c105d6 0x28b40d943cf879e 0x192432086070c9e)) (q (w 0x164e14682870306 0xed419f83c514f9 0x164c2cfc0dd1066 0x72c0f28159011a) (w 0x1d2c1e7821f039a 0x206407d87ab1016 0x14b43c087d30012 0x206426484d709aa))))) (q (q (q (q (w 0xb43e987c10012 0x14b42cf43cf85d6 0xa1c0c18a8689ab 0xc8426a816b051a) (w 0x1d9c10f81cb02b2 0xf3c3f8874b021e 0x2440c80fb1016 0xb43c087d30f82)) (q (w 0x158c547415985d6 0x169455b82150ece 0x2440c852702b2 0xb43c087d30f82) (w 0x110c3b3415985d6 0x206407d815916ba 0x1f4c01687810012 0x31a016c7c105d6))) (q (q (w 0x1c32060c0c1041e 0x154c5a6402d805a 0x566202869e818f 0x83e0b1816103c9) (w 0xbae17a804d0da1 0x921e7c3710da1 0x128c2fd8301069e 0xd341938c42804b)) (q (w 0x2cac3ac434d87a6 0x68c46382a0869f 0xa862c284c9158a 0x174a1e9c31d1815) (w 0x162c4ab444392b6 0x19ec33e8657152a 0x12a41a387648947 0x3ac15043478ae6)))) (q (q (q (w 0x119416382108543 0x48c24e849905a6 0x116c1ae851f1456 0x2af420b87ad0b0a) (w 0x157c3b087650eb6 0x23643ac83dd0772 0x18e401d875312fa 0x1d7455e84250d0e)) (q (w 0x1d6c436874f1796 0x161461187ad0ec2 0x1212091c35b0eca 0x1b8c163855f08ca) (w 0x132458187590423 0xa5c0d1851b098e 0x31a4091821503fe 0x2af4126842501d6))) (q (q (w 0x1d6c3a78bcb0b8e 0x1d841ad87650b0a 0x308c01d87530f5a 0x2c12091c3630ec6) (w 0x12a626689a902c2 0x135626484ad1499 0xa662e98c7f0531 0x1d8c2f2826b11e1)) (q (w 0x23ac0da872e8b27 0x1d8c2f2859312c2 0x1c3c29a857c8b27 0x260c3b1459f8ad2) (w 0x27940a981ce8bbb 0x941eb82df12d6 0x242c1d0859f0a6a 0x1d64256875b0ad2))))))) (q (q (q (q (q (q (w 0x1cbc2c987630bba 0x92c07b8752804b 0xd1c2c987670eb2 0xcbc06141cf8ec6) (w 0x1d4c1638485053a 0x14f429f8755019a 0x940e785530afa 0x1cbc3b183470b36)) (q (w 0x107c41040258ec2 0x107c41188448187 0x943aa85930ece 0x941b18756804b) (w 0xc3c4c440258ec6 0x2cc05f41cf87be 0xa761ee8aa88497 0x182c06a430f8eae))) (q (q (w 0x1d340e08263052e 0x1bc406d86d101ba 0x10541ea830f01ae 0x1d5c1ad834d064e) (w 0xfe4621430f8e5e 0xc3e187832706de 0x22e21a6c36f1885 0x26f4163855f08d6)) (q (w 0xd6c193830f1846 0xf5635485da861f 0x112c37880db079d 0x10141fe87571886) (w 0x1d4c19383dd06ba 0xc3e18787550076 0xc9c1a683f90ead 0x5b409743278eae)))) (q (q (q (w 0xf3e07080d4869b 0x1d3419380dd0539 0xa76378830f004a 0xea416385490c7d) (w 0x13241a7430f877a 0x13ac09a4327898e 0xd3e00d88c2826b 0x1d8a01ec03d17f9)) (q (w 0xea62cd834706b6 0xb141ebc05b0669 0xf7e27d85c8858b 0x117220ac0dd0519) (w 0x2f0214ec461053a 0x1c5a040c3cb0102 0x100462143cb8136 0x2214110825289f7))) (q (q (w 0x172442f818f1646 0x152634186690b0a 0x1c5a2c9c3fd1401 0x2584480459f80a2) (w 0x13ea2eec1b913b6 0x67428644fb87ea 0xa4604682908bf7 0x3292144c3390511)) (q (w 0xaf2106c20d02de 0x14c19a4015802a 0x10145084053859a 0x243c142cd81de) (w 0x17ec25243358f4e 0x2e3c11e869a8673 0x1a436145ff88d6 0x187e04c80328c2b))))) (q (q (q (q (w 0x18860d281ab150d 0x1bea312c0990c29 0x1cda31fc6f9022a 0x1d52330c7390076) (w 0x199e3a987630076 0x19a63de81150f9d 0x144c1a283c51165 0xa142e485c7030e)) (q (w 0x2adc190859b1436 0xa1610f88d90b0a 0x1a3e1fa84010851 0x1a460f5811900d1) (w 0x1a66410818f10bd 0x1f234fc0b301a9 0x178428146a58bba 0x101e20184068a07))) (q (q (w 0xf2a0d6c42d0359 0x1564415409d813a 0x1aa61dc88648797 0x21f21d7c597075d) (w 0x156c3ca46af8bd2 0x12ee25b84ba8d67 0x17720abc1d702ad 0x38414940ed81da)) (q (w 0xfde51283f68527 0x152223fc4af08fd 0x21c45e1454994ae 0x4ac0a4825b04ba) (w 0x177601d825b9396 0x177235cc4b10ff5 0x177630a804b03aa 0x2e040fc8c090c29)))) (q (q (q (w 0x7e64e5812b0ae2 0x22ec1ba8b4f05dd 0xad408a804b0f1e 0x29c4da8b8c8d77) (w 0x219c1c08395063a 0x219c35d80a08d87 0x17741c781f9010a 0xcfc46140a18076)) (q (w 0x2e3436188230006 0x1594084825c8007 0x12c52089cb16ca 0x28401d81150c2a) (w 0xc741f180028143 0x1cbc0488867072a 0x1d24377846f0bfe 0x28456a874115c6))) (q (q (w 0x28601d8381022a 0x2440fccc6708d9 0x17742ff872e8bbb 0x2b5457181150e92) (w 0x2a6a2eec03b0e62 0x87c15a839105f6 0xccc0bc80c085f7 0x2842ee86ee8667)) (q (w 0x177635c88108723 0x27242ee84fd1729 0x13f608a83810076 0xf8c3bb80030de5) (w 0x219c1ca81f9063a 0x1b220fcc46f0702 0x7e404280911482 0x454050839109fa)))))) (q (q (q (q (q (w 0xc7423b800283f3 0x28c450d81e510ce 0x224410f8091120a 0x45401d81f901a6) (w 0x7e6050839109fa 0xbbc610837b0dc1 0x294020803901b2 0xad418e83e3014e)) (q (w 0x13f41c08867072a 0xb4c4e5849101a6 0x22445c68823067e 0x11de050803b0722) (w 0x29ca0cac1950fcd 0x16f61f1893d0b7a 0xbbc15a839307ba 0x1c7c372804d06f6))) (q (q (w 0x105c2b9843b0966 0xf741f585bc8d73 0xdec17782b50726 0x65435c86dd009a) (w 0xe405480d701b2 0xa9c04780890d02 0xb4c20b833f08ee 0x272c2488b8d1046)) (q (w 0xec21d80d31122 0x13f42b981150702 0xe42050c0a10722 0xa0cac0a1138e) (w 0x219c1ca8b0d063a 0x208c0ca8c230e6a 0x7e41c883810076 0x5e2001c0a108de)))) (q (q (q (w 0x139c072808507ba 0xad416188670726 0x15840878643090e 0xe0405b86f108d6) (w 0x7e41c881150076 0xad45a341798142 0x7243f98b4d03e6 0x12c42b0810f042a)) (q (w 0x1ffc3ae8a1b1502 0x7e405081790006 0xe0408a803b0722 0xe54512834e8007) (w 0x12dc0e840a18726 0x656249885e82f3 0x80a0e8c26f179d 0x108c1ef41f9816a))) (q (q (w 0xa9e57c86c105fe 0xb0e2c383c50b4d 0x1dba1a7c1150f65 0xe463be876d0006) (w 0x122a1c9c5851271 0x243da43df8596 0x12ec28c4477822a 0x124e58684dc890f)) (q (w 0x102c57f809508b9 0x11dc3fc85e90776 0x2563e381150f6a 0x114c15c836f1895) (w 0xeec2f48325012a 0x4543da84770ff2 0x14ec47040958f8e 0x25423180bd131e))))) (q (q (q (q (w 0x1fe41dd840b0bd2 0x1f1c08a87b508ee 0x11dc3da87f90d5e 0x200204ac7c7022a) (w 0xcec42f4325867e 0x2fc4245433d867a 0x114e2af8111059e 0x12721b0c3610e91)) (q (w 0x16e20c7c189031e 0x12b44084463885e 0x154c3f788070042 0x1d243e885550f7e) (w 0x12765968ab48917 0x4ac55a85e30671 0x127219cc3bf0afe 0x12c358449d8a72))) (q (q (w 0x1d2424587fb093a 0x4e224ecc4d0917 0x101458b44fd8346 0x16e605a8b5a8ac3) (w 0x16f61c583f50e21 0x1f82321c0db0dd1 0x1efc3e8849d1442 0x293c40c856b115a)) (q (w 0x21ec43888c08d03 0x1abe29c854b03ae 0x1ae624e80031029 0xe043dc88610151) (w 0x208c20e84190d3a 0x201c052808f0112 0x1ae43f083810f4e 0x1d2402685648d3b)))) (q (q (q (w 0x205401d826b0bba 0x3743bf80db0dd2 0x159635c87e10d3a 0x15942f8814d0e91) (w 0x1a7406b80dd0efe 0x1c2c2b2c6b90fc2 0x165c05a83d48d3b 0x110c5d181c4816b)) (q (w 0x99414f829b02de 0x165c21b85d482df 0x1ae460987e0838b 0x1d2434e86810efe) (w 0xd1c04c86b0853f 0x1ac21eac69d053e 0x21e41a383d512a2 0xa7e3a4869d053e))) (q (q (w 0x13240f880fb1609 0x8fe11f8af687ab 0x106417f89dd05e1 0x4c2178cc17083a) (w 0x1a62221c4d7188a 0x19544e844d7883e 0x1a0606e8a188b2f 0x310a34ecacf0761)) (q (w 0x151421886670d52 0xebc4ce85d30bae 0xebe132856f0bce 0x1e4425283530671) (w 0xefc43d85350a72 0x1d6219cc56b0256 0xce43ad84ad16fa 0x15ac3a9872f019a)))))))) (q (q (q (q (q (q (q (w 0x268c61b40cd879a 0x33606687608673 0x1d522e9c0e512f5 0xd7417540cd819a) (w 0x943a68681089a 0xf9c39782b50ae6 0x1d5c1a380f70ea6 0x29d43b340f7819a)) (q (w 0x3de07b876085d7 0x15543a983e710b9 0x3343ab834710f6 0x3de37880f70eaa) (w 0xd1c0128a490e99 0x15cc42280cd0eae 0x374507468181ee 0xbfc4208bd68d53))) (q (q (w 0x1d8420c83810d52 0x1d3c16b82d50d02 0x21143aa86f10eba 0x1d34066875701ee) (w 0xed41a38573004a 0x1d542b988450702 0x4cc097468181ee 0x1d6c397812b0267)) (q (w 0xe0446587670d02 0x1d5c07b8755108a 0xbaa354c573019a 0x152c5f181fb0b9e) (w 0x4ac3c888930a6a 0x1a043ad86a905a6 0x1bc406e872f0ad6 0x1d5c07b88450eaa)))) (q (q (q (w 0xd1c012874d019a 0x5ac09840258ae6 0x9641f08549019b 0x2994410844717e6) (w 0x161406e8a6909ae 0xd043b340f7883e 0x101458b871684b3 0xc175c7530772)) (q (w 0x943b182590eae 0x5c417242598eaa 0x4bc085813916ca 0x962097c12b172a) (w 0x2342099c12b0266 0x17e212cc15d11c6 0x4cc39742e58b22 0xe3c61186668267))) (q (q (w 0xd0601287630266 0x25921a3c7ad1791 0x3940ac468197fa 0x1ae61dc85608d53) (w 0xce2175c34105d5 0x17542eb8a410a8e 0xf9400384170eb2 0x17e43118097070e)) (q (w 0x1d7425882f1154a 0x442b783410e9e 0x1d9406e80a5010a 0x9ec099875b0752) (w 0x1d8401287630eae 0x1c5c07b876704ee 0x1d543a7875d0de2 0x943b1835b0eca))))) (q (q (q (q (w 0x168a003c2eb0eae 0x25e1f484450636 0x3de00380e30e99 0x40c3ac83271609) (w 0x57c39788f30212 0x150c1d4876511c6 0x2eb439742eb801e 0x24a42a3871705d6)) (q (w 0x67c003874d0eb6 0x1c5a175c56f0266 0x8141f28609001e 0x1d9c31982eb082e) (w 0x1d54333834705e2 0xea43b2874f0eba 0x943b187610962 0x1e2175c1330eb6))) (q (q (w 0x1b44621805701da 0xd741b484370872 0x2af422483dd0ece 0x4cc3ad8417088e) (w 0x1d9407b80070e9a 0x1ca193c7610752 0x75c61b433980a2 0xce40dc89db0382)) (q (w 0x1d9c2b787170092 0x1d341318755068e 0xea43b280f7000e 0x256444b43398266) (w 0x1cbc02e8127175a 0x1b4422683dd013a 0xb243b3856f0672 0x1d543338717068e)))) (q (q (q (w 0x98c175832701aa 0x1d9407b80070e9a 0x1d8c3b084b10752 0x176099875b004a) (w 0x2584032859f00e5 0x98c0e0804d019e 0x1b4439780070e9a 0x1bc407b805d01b6)) (q (w 0x8dc0e7816e80bb 0xdd441440cf8bce 0xa742188c4309f6 0x165a06ac3b90bce) (w 0x16143d68bcb10da 0x16541d9801d0ece 0x1cb415a83a3160a 0x1d8c611874f0eba))) (q (q (w 0x119c3aa83b9004a 0x1d9426481330eb6 0x1cbc003874d0456 0xd043a987110eb2) (w 0x5be3b0805d0eae 0xebc091c1230ecd 0x1c3a68bad0a16 0x943b181331846)) (q (w 0x13ec0b7854d0eaa 0xd043a9805d0eae 0x13ec0b7872f0a7e 0xd043a9805d0eae) (w 0x3dc06a8122804b 0x1c3a6805d0eae 0x1d541a087530266 0x1aa2003c0250616)))))) (q (q (q (q (q (w 0x5942c04025886a 0x2bea02ec5190a3e 0x1f0a06ac0bf0166 0x12cc3e240f78456) (w 0x4ce11d80068247 0x2a120b7c31d11f1 0x165a0e7c42d0862 0x241a7401b8036)) (q (w 0x258407683c08477 0xbae02886a0853b 0xd14442864714fd 0x1a7a185c8210b8e) (w 0x6fe4ed81bf04ba 0x4ac5c5812f0575 0x1f4414f87be825f 0x5360a687448577))) (q (q (w 0x1f32193c09b0c29 0x208c3e64339883e 0x15ac45687bb0672 0x1f740a685e51026) (w 0x24407c414d86c6 0x536071814c81f3 0x1eea19cc42f0b71 0x11721a0c009022a)) (q (w 0x10044394345880a 0x9ac4718212868f 0x96c56a421382ba 0xd3e571803a84b7) (w 0x203c1a08bcd0ac9 0x1eec12d803a86b7 0x74c2d68bb303aa 0xd6a0eac80f0e8a)))) (q (q (q (w 0xf021adc7070d7a 0x14406a8961052a 0x70a06ac3490092 0x18040e1c2ff1822) (w 0x2a404380430c12 0x36c3398b09014a 0x1eec04d80d50dca 0x1ffc0ea800706b6)) (q (w 0x3c38382630f3e 0x319440783411022 0x1f7413d87cd0c2a 0x124028829c81ab) (w 0x3560a680d483ab 0x1eea1adc12712b1 0x18543e680030d72 0x3560a680d5101e))) (q (q (w 0x1bea1c3c0030e6d 0x23d21d1c6f90006 0xc3e043a98122 0xad45af43af8fa6) (w 0xc5c343b3898e 0xee41a344fb950a 0x1f1c00187b4868f 0x160660e88848acb)) (q (w 0x4c42cfc16903c9 0xcc43a445ad8446 0x11dc3e343318576 0x188e26987c28b73) (w 0x55211dc23b0f89 0x1794286415587d2 0x1a8610b8bde8ccf 0x22fc167832f0c05))))) (q (q (q (q (w 0x123a167c46b135a 0x1852247c1e1010e 0x139c5c842cf859e 0x20445bc87ba89cf) (w 0x2de437746038e0e 0x321c15d8737000e 0x154c4c18615077a 0x154c63e805f0bfe)) (q (w 0x1aa41de89828d53 0x3d41de82ce8d53 0x24c43b642cf8bfe 0x1c07a877f059e) (w 0x1aa43b786f30bfe 0x3ec48f8736859f 0x139c0e4832b018e 0x15a40a989a31722))) (q (q (w 0x1c43f85eb0aa6 0x11ac38783a10bfe 0x22e41658308818f 0x154c06386670602) (w 0x21fc2f5846b0e1e 0x1abc09740c7859e 0xf7c169811a825f 0x1bec36488510596)) (q (w 0x154c2ff846b0e1a 0x21fc2f5812f0bca 0x4bc1d080c70df2 0x25044c240c7859e) (w 0x39406040c7818e 0x154c63e80c68237 0x27941a68b64818f 0x1294460835305d2)))) (q (q (q (w 0x4be09585690f22 0x9b409587790565 0x21ec097854b156a 0x15fc2e785fa8393) (w 0x1e44252812f06a6 0x15a40e4853512b2 0x138c034412f8256 0xace08e8af48393)) (q (w 0x192a034cb1700d1 0x130c3a542cf8442 0x132455b8a1d0b06 0x1cc2174c73d043e) (w 0x31c09782e906c6 0x33e07880ce85d3 0xba400385571385 0xba4553849c85d3))) (q (q (w 0x269a174c12f0e8a 0x8c40f7430984ea 0x98613089a68657 0x1cda1a6c60905e1) (w 0x99411f43538742 0xc4c130890c847f 0x3d439c426183a6 0x139e49886ee8987)) (q (w 0x130c3a483a10e6e 0x130e09781d90e72 0x17c39b8a990e91 0xcaa1d0c9370742) (w 0xe041f38395010a 0xc243a4835303a6 0x155c06e83a10196 0x32e39c86ef03a6))))))) (q (q (q (q (q (q (w 0x32c39882610d35 0x4bc06384c3000e 0x31e09782e90e76 0xa7a065c0990d55) (w 0x1f6a097c115179a 0x6bc64b42618992 0xc2649d858085d3 0x132453785051189)) (q (w 0x11241e283f28657 0xdd41b7837e86a7 0xf1626689468743 0xfe620483f90405) (w 0x1dba204c58b09b9 0x1eba261c76d022a 0xef415d4505877a 0xffc20982028a6b))) (q (q (w 0xfec206820287ff 0x10365bc87ae87f7 0x178c1518ab907f1 0x260a151c0e5077e) (w 0x104e2b5883f089e 0x1f341c081950041 0x204c2b588ad0f76 0xa8c06387f70ffe)) (q (w 0x1f92010c49d082e 0x31c4ab8413143a 0x12742c28021082e 0x1c2ab887a832b) (w 0x1c0488c62889f 0x22b449f87f10f82 0x840ca856b0826 0x6561df849d0546)))) (q (q (q (w 0x6543808abd0e19 0x127420b82a3018e 0x15cc42341958042 0x65410f844e8827) (w 0x1e020cac3bf093a 0x6541b18775157a 0x127420b82a3018e 0x16ec0f040218042)) (q (w 0xc64612419594de 0x8218cc51b0a42 0x2eec37f40219642 0x104c2ab8553000e) (w 0x18fc24e85850876 0x1c1c1b186f317a6 0xae2209c2a30e1a 0xdf40ca42b98bd2))) (q (q (w 0x656256821f0992 0x122c00388130f82 0x24fc59088ad0fe2 0x1e042b5898310f6) (w 0xd8c15180c70ffa 0x48427e437d877e 0x80a245c971158a 0x39419c85071336)) (q (w 0x14dc10f88d907ba 0x21ec24e83bf0a66 0x2dec1be83bf0042 0x1dba010c3bf0042) (w 0x1dcc256857f0ce2 0x1ddc3bd8c4d0aa6 0xd8c1df80c70eea 0x861df844f0042))))) (q (q (q (q (w 0x127457380fb0915 0x113e06387b51642 0x1eec22789830f65 0x861be8021077e) (w 0x16f438883a105e9 0xf34010437d858e 0x133407f8b048043 0x113e560873a879b)) (q (w 0x1172245c239000d 0x3ac1df8abb07f2 0xdd42e9445d8bde 0x2aec22e842f0852) (w 0xdd62f780eb077e 0x1ce2182c3051249 0x31c39f842f978e 0x1d141ba873b08bb))) (q (q (w 0x1ce41de81f4899b 0x23c20fac4cd0e92 0x1a5c00380f9042a 0x4543a486ef04d6) (w 0x1d2c2f283750e76 0x7d639c88e703ea 0x98c57d81570cc5 0x31c07c82150ad6)) (q (w 0x55e36783750e76 0x155c2bd842f0e95 0x1cfc06d8157000e 0xdd439d81f5018e) (w 0x253a0abc6ef0e8a 0x24dc223442f8bca 0xdd439d83e7085e 0x3e4245442f82ae)))) (q (q (q (w 0x1bbc10a83750e76 0x2b6c36740f9885e 0x1cec1f3815701f2 0x3e6071874506ea) (w 0x3e439b85550af5 0x11743a240f983ea 0x3e41ba873b0e96 0x55e0d183c281f3)) (q (w 0xc121bac09b0d35 0xc162a8851d058e 0x10a4160824104cd 0x7d42f583fb060a) (w 0x99e07c874900be 0x1e6a182c8530e91 0xc1429d853f15fa 0x17ac20887490aa2))) (q (q (w 0x3e43a4805f03ea 0x72207cc2670602 0xe343a341f581c6 0x144352426781f2) (w 0x10c36787230603 0x29402080870c12 0xbc407181e90152 0x3c3a08733087e)) (q (w 0xf9c39b83dd0dde 0x1c8c0248300860b 0x2d0436780e303d2 0x1ce434d86ef060a) (w 0x1cdc54880070e8a 0xf74133874907ce 0x1cf412d8a2284cf 0x2c1c0f5869101f6)))))) (q (q (q (q (q (w 0x1d1c00380d50472 0x246c003423981f2 0xc165a8805e8603 0x1d2439c84e70471) (w 0x182c0fa4239860a 0x15c07680e300f2 0x1a6a03cc377081e 0x10e403381bf141a)) (q (w 0x113436780790852 0x1bbc07181e90e8a 0x1d2c13382390e6e 0x1cec21a874a80f3) (w 0x1d2c2f38c2f00f2 0x1cec39c80030e6e 0x3b607c874700f2 0x3e43a380030e71))) (q (q (w 0x1cea0fac0790e76 0x7d439b80790772 0x2d4c34788548473 0x1e439d85e704d6) (w 0x7d439b823901da 0x1cec13d812d0e96 0x14cc5f3407980f2 0x1d4033800a81db)) (q (w 0x1442c987230d4a 0x27cc34d80490136 0x1bbc49b8b410d9e 0x1e43a285bf04f6) (w 0x2c35c873a8017 0xe8422d400b8d36 0x4b62de83b90e22 0x14ac29482e1123d)))) (q (q (q (w 0x3341cd41f58122 0x8e62ff8006819b 0xefc1dc83870e8d 0xb861ea800684cf) (w 0xc161ba83bd114d 0x23c044834b0769 0x1bbc06e83951612 0xc5407c87310e82)) (q (w 0xf9c1c080c70e7e 0x1ce418287370e92 0x23e10f89328113 0x3e439880dd184d) (w 0x133c2d443058dde 0xe9c29f857c86eb 0x111a1c3c3bd0aaa 0xf741c3438d87c2))) (q (q (w 0x1d2418283e70e6e 0x1a6c580873c870f 0x31c39f81d307aa 0x3e448383a18aae) (w 0xc141c386ef0e8a 0x2b4c39e43a78e92 0x1cc43a28737061e 0xc1404483a701f2)) (q (w 0x1a044c749070e 0xc143a480890742 0xc4c00340898e8a 0x2df4562873c860b) (w 0x712187c73f0ad6 0x28ac28f41c584ee 0x2874247431389e6 0x161449d821b0396))))) (q (q (q (q (w 0xe8656b828a870f 0xe9e40380090f6d 0x16e41dac49501e9 0x32c5bf43d598c2) (w 0x10a6254868087f7 0x12c412883fb0f66 0x101c2ce8b0487f7 0x23ec4d880fb020e)) (q (w 0x1c5411985090f66 0xdec02680e917d2 0x130c3da87430dae 0x166c53080090456) (w 0xfec09a82d3022a 0x105c2df859b074e 0x12c44cb8c691292 0x8ac26181150f6a))) (q (q (w 0x4d6004841f0c46 0x1ecc4f4860f014d 0x2fa41ce883d010a 0x102c1bd804d01d2) (w 0x1d0c29385830dae 0x4542cd8335105e 0x31a44a484230012 0x188c25884eb0f3a)) (q (w 0x13ac2144233883e 0x5a44d443fb8962 0xe8418d89a8880f 0x123c5ee827d04fe) (w 0xac24c852b00da 0x1c119825107f6 0x109421181351292 0x13ac25883d518d2)))) (q (q (q (w 0x1ed42cd8335074e 0xae0048115076a 0xa3455b81611145 0x1cda036c21d02d6) (w 0x1ebc3dd83a30056 0x177c2f6876d0f82 0xae22f85e90f7a 0xa4a09ac3790f31)) (q (w 0x102c00382470c4a 0x102c074802a82c3 0x31843da402b86f6 0x10d43e087af01ea) (w 0x5840ec802b082e 0x90c003402b8f76 0x44e089800682c3 0x1a083c107000d))) (q (q (w 0x7c4003416b83da 0x7c640e800683db 0x1a0f7c1ef000d 0x7ac00341f383e6) (w 0x8ce40f800683d7 0x1a04cc099000d 0x155c003409f813e 0xa4e2ae80068487)) (q (w 0x1a1dac563000d 0x74c003410d821a 0x43e087800683a7 0x47a08cc119000d) (w 0x91c003411f83b2 0xf5644a8006848f 0x1a1fdc8fb000d 0x23540034429937e))))))))) (q (q (q (q (q (q (q (q (w 0x8c61188006885f 0x1a22ec8c9000d 0x2704003449592a6 0x139e4c98006899b) (w 0x1a27ec91d000d 0x26640034507933e 0x147639280068a13 0x1a2aac785000d)) (q (w 0x28dc003455794c2 0x158e39480068abb 0x1a2b4cb01000d 0xf64003457b8e42) (w 0x62e0ec818a87b3 0x1a188c311000d 0x9c40034581938a 0x164e2d0800684e3))) (q (q (w 0x1a2cec83b000d 0x76406444838906 0x5260a480068193 0x30207ac1d901e9) (w 0x7640bc40c183b2 0x168630f800682f3 0xcca2ddc625000d 0x2544003433383b2)) (q (w 0x174e49f80068b9f 0x1a198c331000d 0x234c003425b84b6 0x1e06580068bdb) (w 0x1ed2065c1d90235 0x3da08dc7bd018e 0x209418440f78876 0x16142648c0d18be)))) (q (q (q (w 0x1f2438f87cd03b3 0x3dc15d87af0f0e 0x12cc06a45fb875e 0x1c7c0ec45fb8bf6) (w 0x2fec0f241d98966 0x30a437d40938126 0x6d4093813f0082 0x258439c85ff8f5e)) (q (w 0xa5c0d181768c17 0x21b4586824d09ba 0x12c42758abd152e 0x16143e2890f0f8e) (w 0x8dc2ff83af0bf6 0x1f2421d80910e72 0xaec3d780eb0f0e 0x5de37d860b01ee))) (q (q (w 0xebc27884dd0a91 0x14cc0d189af0a36 0x1f241808495124e 0x10ec07581d30f0e) (w 0x12cc2458c5f0e3e 0x3dc15d81770992 0x4c41d742378f5e 0x1b1414d82370bce)) (q (w 0xaec264848b04c6 0x3de075817701ee 0x3dc3e285690d89 0x3de3e6817703a6) (w 0x5de1fe840f0405 0x2f6c0ff8a2b1891 0x21a40988c0d0a36 0x8de2c2886d10be))))) (q (q (q (q (w 0x15b42ed82e50bad 0x46c08a87c68537 0xc065c287a485cb 0x982114c36f0451) (w 0x317c1768885056e 0x268c28542618992 0xb3e10c82ce85db 0xdd21b7c0ff15cd)) (q (w 0x3543bd437587d2 0x8f40b984e687fb 0x4ac0a4826d165a 0x8f608a829e82e7) (w 0x7b214fc38f0575 0x8fa26ec5310a82 0xc8426c423f8bc2 0x136610f85a7156e))) (q (q (w 0x1222285ca651109 0x3dc3e145d7821e 0x244a2edc38f07ce 0xf9c047821f05f6) (w 0xbee29385a4811f 0x1c2a2d2c4030c45 0x36c36c45fb8c86 0x17fe2fd80090df6)) (q (w 0x2a221bfc38b06fd 0x15221c5c4390a7a 0x324c2f9453d812e 0xb3412280250406) (w 0xee42de84050452 0x37406c87df0dce 0x91606b87090efa 0x1f7c1dc85610f49)))) (q (q (q (w 0x6fc1a88300859b 0xc061b880671452 0x203c180817700d1 0x36c373824501ae) (w 0x722180c709059a 0x35c407861503aa 0xb3406d86e7048a 0x1c427241d58e12)) (q (w 0x8b40598351017e 0x19c51489db037e 0x7540bb839f06e2 0x36c373824501ae) (w 0x1c61808709059a 0x6fe3d2804b0e8d 0x7560f9809f0f49 0x752116c32f16b2))) (q (q (w 0x22bc2a5822d0b62 0xb1c2af810f0bae 0x43c45741d58e8e 0xb1c04e8bf10e8e) (w 0x22ec413410f83aa 0x7562078747037e 0x1d1a116c0e70d49 0x75430a809b08a6)) (q (w 0xb544a583b083ab 0xd32122c41d09da 0xcbe10283018022 0x7521a6c00f0f49) (w 0x163c5ec43518822 0x9dc494809b0336 0x16441a887a5107a 0x107c630419b83aa)))))) (q (q (q (q (q (w 0xd440cd881686a3 0xb343e780c90ff2 0x7540878709101e 0x1c44018c508337) (w 0xd341f28609101e 0x3243fc82050f46 0x1f3c0cd841703aa 0x2954384810f059a)) (q (w 0x2392038c2cd0f9e 0x3263a4873102ae 0x101434d83b9162d 0x55e11e8360821f) (w 0x1d120cdca970e89 0x2c0c11b42cd89d6 0x2f2c212874515c6 0x55c399874110be))) (q (q (w 0xb3412782510922 0xa1a0cdc1570336 0x19ac15340cd819a 0x221447488b2854f) (w 0x236c0cd8a5907c2 0x1d04192800b0e62 0x25c26b8bc90e66 0x1614087873b083e)) (q (w 0x1cec20f83b702ae 0xd7c3a2400b821e 0x1cc406e841d0892 0x43c39d800b00f2) (w 0x2a401c86088337 0xf8417f83b70022 0x1d041f2844717e6 0x1cc406e81570e66)))) (q (q (q (w 0x43c39d800b00f2 0x5b40cb42cd8336 0xf0c16480510b42 0x1c8c07080c90d36) (w 0x1cc406e80430d9e 0x43c39d807903d2 0x104005874b0012 0xbc416788c48087)) (q (w 0x1ccc3a0874515aa 0x46439e80dd02ae 0x9c40bf873101f6 0x1cec00580790e96) (w 0xf742f640c9821e 0x29dc2a285830b4e 0x15cc06481f3042a 0x105c004807902ae))) (q (q (w 0x43c16682770ade 0x74c1da800b0e96 0x58408981f28193 0x1a6c0e983b50192) (w 0x1cc406e80a5010a 0x43c39d800b00f2 0xfdc38989d28193 0x60c3008609150e)) (q (w 0x87c03688e5010e 0x1ccc3a080c905a2 0x294166819b02ae 0x37405480430022) (w 0x1cec00580790e62 0x142a005c6ef021e 0xfa41f0816514d2 0x2adc06e87e9051a))))) (q (q (q (q (w 0x462c2821f11b2 0x1ce2021c41b0719 0x10944ab400b8016 0x23940fe843c8193) (w 0x1d1c1dd80f90e62 0x1b3a087c4050016 0x174c08780d903fa 0xeec20280f90e62)) (q (w 0x15ac377800b0e8e 0x43e3a2800b0e8e 0x100c15c822908b1 0xeec087849d0bd2) (w 0x1a2087c00b0e8e 0x2242088745077a 0x2c3a3810f0e76 0xef42088068821f))) (q (q (w 0x44e3a2800b0e8e 0x22439d8435021d 0x466089800b0e8e 0x4643a58abd0e89) (w 0x43c20b80c70e7e 0x2c3a381130e92 0x43e10b8c6a8017 0x2c39b834f0e71)) (q (w 0x178c2bb41138922 0x94458f41198ace 0x586005805e82af 0xf9c46b850f0b89) (w 0x1ce433080030e76 0x1d140b087490b0a 0x1cdc063874700f2 0x208c39c41618016)))) (q (q (q (w 0x13120b2c00b0e6e 0x5b627583131696 0x60651581810989 0x23c08982390e7d) (w 0x107c03c87310227 0x8f40b280030e76 0x65e00587370e72 0x1d1c04481190e75)) (q (w 0x466005805f032e 0x1d1436781af061d 0x1cc406383bf03fa 0x8f420b819b81f2) (w 0x1d1c044873b0e6e 0x1d2c005805f032e 0x4660b287390232 0x1cdc39c81130479))) (q (q (w 0xf6c04441138016 0x2c39b81130e8e 0x107c0b0834e8227 0x3e403c87470e72) (w 0x2c39b81130e62 0x31c4ab873e80f3 0x154c133844f0b0a 0x1e439d80030e8e)) (q (w 0x3e60058737047a 0x8f41c084b50141 0x161408c83dd08de 0x3e42128423047a) (w 0x1d1c2a98267089e 0x1cec00587370006 0x1e639c874500f2 0x16142d183dd0335))))))) (q (q (q (q (q (q (w 0x1d1c20b82a30e96 0x1cf43a284c90006 0x1cdc39c823d00f2 0x2af411e40a18016) (w 0x3e4151874a81f3 0x1d1c063873f0142 0x1ce400587370006 0x2b5433040a18e8a)) (q (w 0x28439d80890e8e 0x2e005807900be 0x2a02fcb510cd1 0xd6c1184079836a) (w 0x1e9404c82330b9e 0x23a41cd8a968113 0x21b421184250d06 0x286275858518c2))) (q (q (w 0x1bba07cc1490015 0xf64364411382e6 0x10941a141198016 0x6620a4c33d09ea) (w 0x16ac37e8593042a 0x1be401d80030dde 0x1c2c2c281130232 0x2431f41138e1a)) (q (w 0x42c00541138226 0x46608986fa8217 0x1c1c43484eb050a 0x1bcc12686f50b7e) (w 0x161c1e9416184c6 0x125c0d2803c82cb 0x9dc38641738932 0x4ac005416182c2)))) (q (q (q (w 0x65e1f389088257 0x4563e081150fa5 0x18520ccc0210015 0x14120cdc247060a) (w 0x1f0c2a8887b1742 0x66c588876f0042 0x2a0a010c6fb0016 0xbfc06682cf1456)) (q (w 0x37c33980430d06 0x43400540438b0a 0x4360a0800a819b 0x2a0a0c48b03d5) (w 0x4dc0054107820e 0x4a6094800a826f 0x2a0cdc0710fd9 0x12c401d41b58622))) (q (q (w 0x85e26487b283e7 0x1f8a11cca4b0015 0x2a123c5ef0bca 0x7fc53d413d827a) (w 0x99e18d840883ff 0x8c2142c0c70f8d 0xa360e981fb024e 0x15bc14682330c29)) (q (w 0x3e2119c00b04ee 0xc36b40f984ee 0x137215cc6d90dce 0x101404e83ab14e2) (w 0x284a166c53f0a62 0x1b5c09a80510046 0x44c00180d90d56 0xae2089c23301ae))))) (q (q (q (q (w 0x364011802917d6 0x35c08986fb0d8a 0x8541188baf0ae6 0xf542ce84dd0576) (w 0xebc29f853b0672 0x1a014c233059a 0xa404c86c50006 0x20c405f4029859a)) (q (w 0x1eea05fc05109ce 0x1ecc05f821512fa 0x161400386ab0a0e 0x1e0e9802b0576) (w 0x2fc10a897d0f99 0x10bc3e282bb0b0a 0x1b140e980990a0e 0xebc15c80070006))) (q (q (w 0x46406c857301ae 0xa3400540078466 0x2742b181ef04e6 0xa40e98007076a) (w 0x1b2c06e86da800f 0x36406f86fc8053 0x4d6641803a8227 0x1940c9855500e5)) (q (w 0x1ec41da856307b2 0x14413681fb026a 0x1bdc04c850703e2 0x2ec43d8407383a6) (w 0x137409a82150062 0x1bdc04c8507092a 0x1cc29f853103a6 0x1f8c3e186230fc2)))) (q (q (q (w 0x44c014811901ba 0x1e11980d7000e 0x8c40118aeb03f5 0x7bc0f6805104da) (w 0x90c2b5802389fa 0x74c38485810d92 0x15ac04c80228063 0x3743ef86f70486)) (q (w 0x74c08980290062 0x7a011c00701ae 0x64c30a806506f6 0x1442aa8074803f) (w 0x12fc04480990a0e 0x14ec2b583390f4a 0x7c0fd89590b1e 0x7e0e9827300ca))) (q (q (w 0x8c430a8099017d 0x8c00380d7003e 0x1b242e7800a803f 0x1c38482430b02) (w 0x4844b886e48047 0x7c436e826d03f6 0x3436f80990a0e 0x1b9c37580c70ad6)) (q (w 0x74c00f802301b2 0x112a003c0070466 0xb0c1c6400d8642 0x8e60d800a803f) (w 0xe9a014c23d0669 0x31c5594031847a 0x2262dc82e480e7 0x165204cc56f0389)))))) (q (q (q (q (q (w 0x12f40bc40bf895a 0x466498823c8227 0x115209ac3b90a2d 0x15645a64179896e) (w 0x71606388828327 0x22ca040c2a90101 0x12dc53f41f18972 0xa36152859684e7)) (q (w 0x72200dc2a50035 0x14418141c981c2 0x6060c38180854b 0x2d20c3c0c70535) (w 0x16143f440b5886e 0x39e073829c8537 0x11fa0a4c2d50291 0x6ec005429d88ce))) (q (q (w 0x6f60de800a8377 0x2a084c1090015 0x6dc00541c18382 0x136026800a836f) (w 0x2a023c0470015 0x4440054127824e 0x12e025800a8223 0x2a09cc1390015)) (q (w 0x12dc185400b827e 0x15c409584a6827f 0xb0e09389608573 0x70a166c5ad00dd) (w 0x193c1fb81b307d2 0x21c14886010c12 0x87c00f85af011a 0x7e168818301ba)))) (q (q (q (w 0x234053801303c5 0xb9608886148387 0x177415d83039652 0x42412e430b9392) (w 0x30a2084c13d1716 0x4ac09b425d806e 0x9e42808186826f 0xc3e03283ce830f)) (q (w 0x257a188c0c70e01 0x2642189c1110596 0x2740a0431b8256 0x1c2c00486f8813b) (w 0xcd607a84768283 0x41219ec12b0955 0x15d40f083438032 0x18b4320821b0396))) (q (q (w 0xfd42008b96869b 0xe601c80a6869f 0x1f543ee8c831595 0x5740eb810886b7) (w 0x4f40dd8079023e 0x2a084c12b0016 0x86c635411f8256 0x7462b781d086c3)) (q (w 0x18521c6c12b08ad 0x33437b439f819a 0x7ec1068138874f 0x81620f8204841b) (w 0x5721d5c22b0ed9 0x151c4d743af8376 0x80a1d8c56d0636 0xd121ddc4630866))))) (q (q (q (q (w 0x10b410143458772 0xef609a83450862 0x42c02a81bd02f9 0xf0e2ac88fe82fb) (w 0x1ad21e7c48d0ed9 0xf221eac1050c5e 0xecc1cc43c7878e 0xf9c04883a9032e)) (q (w 0xea61ea84d8832f 0x164428182410531 0x9c21d9c2650bc2 0x122c14b81bb00f2) (w 0xbf2135c26b01c6 0x22841f5816908f2 0x24145ff809303ca 0x2ffa0b4c091043e))) (q (q (w 0x15d20bcc36102f2 0x23454385890752 0x193c0d9867302f2 0x10541438183069a) (w 0x5e610f80dd00da 0xec3e18ba10df5 0x1f34047823c8367 0x23c3fd42718fba)) (q (w 0x9c425887d70112 0x1bf20d9c1b31396 0x9c631187e102d2 0x1bec0b4875f0575) (w 0x6ce0d981698006 0xaec0cbc1970de5 0xf3c2618771051e 0x6ce2b981b30722)))) (q (q (q (w 0x112a0bec4e102f9 0xda456c84490e26 0x10e458740df81be 0x2d4247820318d2) (w 0x60c54380e10396 0x1fd420a824d0356 0x1ed43c187b70b7e 0xa3e36b87bb0ade)) (q (w 0x10e40338b611625 0x2d410a820302fa 0x1b5c64980e1051e 0x1ecc2ac87bb177e) (w 0x5f613b856f0b22 0x21c147c60d0151 0xa741568b730b5e 0xbf606e846704be))) (q (q (w 0x37c02280870155 0x2a2c62d86130c0e 0x97c14e82ad05fa 0x1eec06e8467148e) (w 0x1edc3da878302fa 0x144c63440df8f5e 0x72c10f8179091e 0x60c0368a87145e)) (q (w 0x5f616880dd11ca 0x5f4264829d003d 0x60c0368a87145e 0x1efc16880dd11ca) (w 0x16fc3d886f901be 0x1ebc3da87830f6e 0x117a00fc1b30eda 0x10d411280e50452)))))))) (q (q (q (q (q (q (w 0x2a1a06fc5df0816 0x5f61b081e1038e 0x1ec02b806709f5 0x1a7a033c0e900fa) (w 0x238c0ae8929033e 0x2d403381bd036e 0x1b5c1bd804d01d2 0x10d42b7821f16e6)) (q (w 0x1eec06f87bf04ee 0x7c0d9876d0df2 0x7e0d987b5057e 0xc4a033c2b71545) (w 0x24445eb407b8096 0x12c43e640df87ce 0x6ce007828c81d3 0x1f0a00fc01f0465))) (q (q (w 0x25720e3c7d703e6 0x48401e810b03a2 0x131c24c84970912 0xe0c0b785a3184a) (w 0x88c15a85250a52 0x37c1cc8bd70436 0x70425040df87ce 0x894161800a844b)) (q (w 0x2692119c1c1009a 0x140c3cb829902b6 0x9942b785e10b22 0x1bec04880df0576) (w 0x7c06a81c70cb6 0x37e01d87c70f92 0x16a429281dd0729 0x176c49c84c91446)))) (q (q (q (w 0xecc15d415b8076 0xec06f87c502b6 0x7c06a81c70ade 0x1f1c08c80b681bf) (w 0x3540e380df0962 0xc07b40df803e 0x7c135801f01be 0x21c516830081bf)) (q (w 0x1be40adc0db014a 0x8cc3df86d70f5e 0x3543c187b70766 0x9942b780df0f62) (w 0x15bc06740df803e 0x9ac00f80df038f 0x8d4490401f803e 0x10dc0c3826f0a9a))) (q (q (w 0xf2c1ff82031232 0x2c7415d85910786 0x9c400f846b011e 0x1bec01d8891011f) (w 0xec58a87c281bf 0x48c3e641878122 0x320c5bc823d0247 0x23e06f808f030e)) (q (w 0x130c06981970efd 0x23e0478771079e 0x15cc047839102d2 0x152c11f8258811f) (w 0xc6c39589590b1e 0x34e2f082650256 0x2a06fc2e50279 0x185412c804b0376))))) (q (q (q (q (w 0x163c2a5882d0a02 0x994095831b12b2 0x1852005c08f003e 0x6f403e41698096) (w 0x261a02ac0e100aa 0x3e400f407d8256 0xcd2005c00b01f3 0x2c3d7801f0922)) (q (w 0xd842648342830f 0x18cc3258a2f0aea 0x1054178806d034a 0x1be40cbc21f01ba) (w 0x1db43d781870576 0x1eec3d887830f6e 0x37c08441bd8016 0x6f400f812b02d2))) (q (q (w 0x2ffc236821681bf 0x1440608085005e 0x301c02a83f90c2a 0x1b5c077837b009a) (w 0x37c13d821f16e6 0x61c3df801f0f76 0x1db200fc00b0df2 0x37c005801f038e)) (q (w 0x6dc0d0400b81f2 0x1404094827900ca 0xbe23583ca803f 0x25e411481cf08c1) (w 0x2e206fc5df035a 0x276c06889610b32 0x38c03b80750372 0x2e6132877e80ef)))) (q (q (q (w 0x432068c21b144d 0x112a077c04b0222 0x9cc60e40f986a6 0x17442e5410d828e) (w 0x7fc2ec41298b8a 0x7840b381e2828f 0x27d400e88c282cf 0x66a00ec8a103ca)) (q (w 0x1f5a0c3c7f9095a 0xde41014095812a 0x4441ef419b86e6 0x6dc1e041a18aa6) (w 0x6f644e86f88373 0x138c028804701cd 0x22c013404781c6 0x86c1118644804f))) (q (q (w 0x7fe088895e81cf 0x57210bc3390405 0x6e60dc82350496 0x8fe3da8b790ff5) (w 0xc84125c31d08f5 0x5ec40b425f87e6 0x1e8c12f42658f9e 0x119c3e7823d1006)) (q (w 0x9be16a871a84bf 0x205c137826504bd 0x19a403887ed0f9e 0x19a43fc8187102a) (w 0x97e3e7881501ea 0x205c20f85851805 0x8c40b42658f9e 0x99640782650f9e)))))) (q (q (q (q (q (w 0x52c0a181a70631 0xf8c1f585850612 0x1e940598c5c8287 0x258414b81bb02ba) (w 0x3bc3d240b384c6 0x3c41ee80b300f2 0x5763ef877d0167 0x50c3738c3b0449)) (q (w 0x302c184817f12c2 0x92c2c288030f46 0x205c26484ad08ce 0x5743f6826f02f6) (w 0x57640b877d0f9e 0x69e278842510bd 0x2ce13280b30fbd 0x1fe405981bf0211))) (q (q (w 0x97c3be826502ba 0x3bc30a40b3901e 0x4ac235880d00f2 0x28743f6415d8ae2) (w 0x205c10f859b03aa 0x2a5c00e839a837f 0x763418091043e 0x8963848c050f79)) (q (w 0xe6c29781cb027d 0x89426484d1093e 0xf8c59f8683003a 0x6fc3de838107d6) (w 0x205c2c288030f46 0x2cc12f87090f9e 0x203c12f81a7101e 0x1f7a00ec7cf102e)))) (q (q (q (w 0x20543be822b06a2 0x205407a87f90f9e 0x2ce40b880f0f9e 0x107c3ef840318ad) (w 0x2dcc373888b082e 0x200c3d186830736 0x19a403887ed079a 0x8a209fc7cf102e)) (q (w 0x1f7c07281590492 0x4fc18b8417083e 0x9bc40187a30d06 0x205c33480710fda) (w 0xee4034413f8f9e 0x4fc20884c10fbe 0x1c43f68709030e 0x1fe440b84eb0cd2))) (q (q (w 0x203c40a87cf01ea 0x3d43fc817b0166 0x1f3c40b880f102a 0x2ce49787bc80d3) (w 0x108c410869900dd 0x1fb40ea80b2827f 0x1a42cd87090726 0x203c40b87cf003a)) (q (w 0x1a629983ac803b 0x754059c1690211 0x1f3c3fc80f50efa 0x56408c87bc82b3) (w 0x1f7a0acc7cf0e12 0x743fc81590762 0x17c40a41598efa 0x212c1de405f8efa))))) (q (q (q (q (w 0x11120d3c7df0bce 0x3c41de41bf86d2 0x9263ef82258bce 0xa32125c4c91499) (w 0x1324125801b0b6e 0xe3c401841d04bf 0x166c0ea87ed030e 0xfa41f0880f0f9e)) (q (w 0x740ac849100be 0x99602387a483ab 0x7541328b410dcd 0x1c241ee880f0efa) (w 0x294043832e83ab 0x1df40ea81a684df 0x33c3ef41a7803a 0x17c0d387bd07ce))) (q (q (w 0x33e00e856f0efa 0x200c12581b30f49 0x203c3e7841d0832 0x124028822c834f) (w 0x36c37387a506e2 0xc541b287890896 0x1da0d3c80f034e 0x1e941b8804900a2)) (q (w 0x61c1c781a680ef 0x1c43f681e90922 0x113437341a7901e 0x203c0d3817700ee) (w 0x56402f80cf0efa 0x1e9202fc709003a 0x25cc13281c1054a 0x1df440781bf0dce)))) (q (q (q (w 0x1df412480cf00be 0x33c1aa405f803a 0x1f3c02f87bd0702 0xccc1bb805280bf) (w 0x301c07087890c2a 0xba4373832703d2 0x87c13d801d07ba 0x20543848b790f7a)) (q (w 0x203c02f87cf01ea 0x1fb426485a90ff2 0x87c5bc87bd00e2 0x203c3fc80f5102a) (w 0x14e384805f0f9e 0x234043834b1085 0x61c3e78803014a 0x1c43f68491101e))) (q (q (w 0x106449484e90982 0x16443f68187082e 0x3742488071102a 0xfca03bc7cf101e) (w 0x3742238aa514aa 0x200c3d1807717e6 0x1de1c787cf01ba 0x9dc2ea8583156d)) (q (w 0x9bc264856f082e 0x3743e788030f46 0x1fb403b859b0bf2 0x10ec13d880f00e2) (w 0xe3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(3,4362502177),(4,139102516093015),(5,17114497145),(6,490945691066671136),(8,314474552821496176064613228569),(10,1459212463857246217),(13,32039855012066195602448405),(14,139654620708917),(15,140203236122769),(16,16980582486),(17,127002116628567),(18,140202833780944),(19,66498447197159077107204240),(20,68177841807427),(21,1139534415011127380),(22,139649050722388),(23,139103724937421),(24,68177841971287),(28,39034340671495),(29,66527433515093),(30,3911029531088892821543),(33,314474552821496182661750202385),(35,990909028963065989),(37,1122437),(38,1187977),(41,1116958685131448373),(42,114360820310152),(44,7231902889799566033029),(46,2292184664061653044444680373518352),(47,136347495432245),(49,5476443726140886613743508215889926),(51,4169432590551519764557),(52,1130524467246309524),(54,562985691106353184),(55,3910998008641085620268),(56,5172628531570389083703685184659481),(57,1157562001888428096),(60,12953460911),(61,138553834242181),(62,17114652850),(63,1148554809278431448),(64,262472003489934794403223273493),(68,139103657689190),(69,11678351515),(71,9408794346274111004725),(73,46733271146501),(74,139103656788064),(75,563017030140936269),(76,17181958363),(78,117110941712436),(79,117107988668468),(80,2576175538829649071197918239146049),(89,127008895410229),(90,9408947489558740058272),(91,126451958226968),(92,1148556456263385152),(95,508963389520404559),(96,623988277804234894565006475317),(97,572025878663061566),(98,572019281593229374),(99,2040039),(100,4686022496006085206095),(101,623989789994617159568826925109),(102,11074052148),(104,68725651234869),(105,140204712976577),(106,1581168),(111,9408979012007151009878),(115,14610384314609596538926),(116,66527500755030),(118,1130524467044843668),(119,15369371781),(121,32040223829836485148057604),(122,139103723774005),(123,1013426477343907926),(124,2515281263460686172177734709035040),(129,1315079681447600132),(130,1315106069726666756),(131,11611185204),(132,1040456871201275957),(133,15369347237),(134,2535578529251724983796537707946037),(135,35738087759892),(136,15369281669),(137,105561505751093),(138,139654957006974),(139,9371981942711529709673),(140,436896998315434009),(141,116556286443604),(142,122408425186410819356295234),(143,15503589512),(145,125352446599254),(146,161635054764071),(147,1433767),(148,38387453479834795056046100),(149,1892519),(150,8449622217735689380000),(151,53332153114644),(152,69827377856572),(153,139101174472756),(154,1153045213960839328),(155,127005405511816),(156,11812520100),(157,486445941138726917),(158,11141415048),(159,314474552821469166011654029356),(160,558512880086581272),(161,11602063196714526653588316840326817304438693601297),(162,4612122914324849532948),(163,314474250737655756293862178860),(164,572025879065714767),(166,16711688304),(167,140203236565167),(168,127005539745855),(170,2576175538225075449395465035399212),(171,572019281391788079),(173,2535581006945450578922961417478161),(174,139653480751297),(176,105011750051864),(178,2535605765746199420071807027814466),(179,307041168638461093199873425428),(180,137),(181,1098981675118133300),(182,4685981958661636489263),(183,68727664648261),(185,18777576767993062588794175246928584748),(186,8486529217774857560160),(187,14832804046),(188,2555893128923765927852615173316633),(189,572019281995980887),(190,20937876497287605657161592192580812820),(192,572014334193311791),(197,1008859098793811989),(199,468430990793498671),(201,1139537714687279268),(202,37783101291044112729382965),(203,2535581006945450578922962223013913),(204,2040033),(205,123709689569425),(207,16040902799),(208,136904567439493),(212,292766964148019217),(214,1148557008301678808),(218,135252883775540),(219,11879702673),(220,76470904491243965357588616),(221,12953460909),(222,1135023660840230936),(224,12953460881),(225,29140413784069),(226,631425591586592153365460287678),(227,17114603713),(228,990909028627521649),(231,1148541615004549206),(232,140200283308198),(233,1466420),(236,2576175541247758973850308131176501),(243,7181500496),(244,17114554581),(245,103365100077108),(246,1098976176620339252),(247,1098981675118002228),(248,277332120254960645426268094510),(249,544997684231725141),(250,454917993894682649),(252,13826097307),(254,1013431976714764433),(255,9298190445226354606213),(256,414377898989232148),(257,14631420108),(258,572013784035155975),(262,1107989424128704676),(263,29140346839060),(264,71335072925372782429593647),(265,77076142290419659933319322),(267,1126023615995297996),(274,140202833780929),(276,15101280465),(277,16980385985),(279,21104029996757999467943174895263260718),(280,12685000756),(281,12953567377),(282,16980091054),(283,314474553079809162984198832194),(284,2097345),(285,139103522725988),(286,8322211925),(287,623991300856338407472222347289),(289,16712114228),(290,4169432591650964299855),(291,1157562006384918624),(298,67793163366038864226610669230240669762),(299,88255274419400942658158596),(300,77078024051996352979517612),(301,1026926826033586228),(302,382835108002078727),(303,170159960956102634317206996775939984687157),(304,170159960956102633712153737105174216163372),(307,21103989439369757278445521596268003394),(308,69825297276990),(309,17114341428),(310,1564844),(322,16710942806),(324,468430991934496847),(326,32039855012066195602448388),(327,19948456727861986156658692),(328,14499438108649850052614),(329,16980549684),(333,572025876515356719),(334,4464575992126815543303),(335,16912449621),(336,633893309312483261971052683365),(337,17114800353),(338,66801010715975157009154181),(339,1416249784221415115274001181837011625347334190),(342,3837386693622905561120),(343,1062976521022120100),(344,139654687866964),(345,21103786607843360405955800022187941920),(348,15503999174),(349,16913170556),(350,1459212463857246212),(354,1062970472298815621),(358,2576175536712479175697799565393940),(359,15089999660526313381934),(360,4612122903329531928601),(364,1468229559387799623),(365,1468220762757849094),(366,869298092913451057),(368,604168541831037683049815646260),(373,125354057506916),(374,1108016915409387698),(376,1010196855158174857030407831584),(381,68726724984883),(383,15053020595190753755202),(385,15504023765),(386,136901815214132),(387,860257356205662311),(389,138546787590249),(390,279807395833728110513388732462),(391,999903582626201745),(392,16710942744),(399,1459226208289464324),(402,69827377619015),(403,1745045),(404,17181909205),(405,534854477731978015660810477628),(406,8523571287),(407,170159960956100156623481428655716916469778),(408,138551418126388),(409,76171071383310058210361397),(410,1139477233024032821),(412,137454054760658),(414,127002116603991),(416,139096342003799),(418,1153045214564884640),(419,123709353992340),(420,17181450385),(421,262474421489161483201370275844),(423,1013431426489106456),(424,572019281996030039),(428,2515281263461055152098503842873376),(429,68917036422395365155176508),(432,68723436593172),(433,16711950529),(435,69825968529475),(438,831929559901757939104627564577),(439,4612194981816908029997),(442,563012082338471996),(446,8449622216635909316744),(447,117112150016204),(451,314474553079610977659002232838),(452,14351972260597132320786),(453,1148548762098589886),(454,15504023750),(456,1117016416874659904),(457,572025879736918108),(461,14905541226988472623148),(462,1139531663681945745),(463,1351732),(464,314470925970241356379577516064),(465,123709286195224),(466,990910679573102740),(467,123156376059956),(469,1139534415010627648),(471,106115355779246),(472,140203236532417),(474,16443416628),(477,77379554494590914934702240),(478,1153061707440627872),(482,4169432590548365320228),(483,53882311630898),(489,262472305979671137239970652226),(491,8707854109071898083461),(498,6308945939),(503,123706870472837),(505,307041169708493863709275947074),(509,134153036398644),(510,917568),(515,38387859393793699971702821),(518,64077680562490220864774169),(521,16711950360),(522,436884902009765913),(532,136901815468084),(533,311992929939422362203222278210),(535,16979632180),(545,4686036001857030864941),(550,508960090381033489),(552,1010196854899879905402200621122),(555,127008962560166),(558,136900204724276),(564,213861857525859),(568,122106193817084351813787701),(577,16980287540),(579,20605326119329653072569700807524859948),(580,129757741613220),(581,12953559092),(583,247607957346947703477348016134),(585,2150173131189781296628164591108116),(590,138555177050236),(593,6632662411320140293001569326694466),(596,4686017992406457950253),(605,37480722248663321169739820),(608,4169459613798752854093),(614,17181909044),(617,1139533859148005463),(618,563012082741321796),(619,572025878663061551),(621,1639378441399312433),(623,130857387704486),(636,4612194982366663966756),(644,124807187562548),(646,139654017433774),(650,15089995133836673368108),(654,9445872512250003554356),(666,138555176984700),(670,2576175541549400078894363407040573),(676,314474552378742799696000467005),(679,15089733919008555704326),(683,134698496589876),(686,134153036267572),(689,117109935161396),(690,1035951623581409382),(692,125906027847732),(698,68723436593188),(701,140754468642868),(703,17181909208),(711,14161526950),(719,490925348289355796),(722,1139532216054784096),(726,572025875709927444),(729,98531513050719486512644174),(730,68726725288027),(732,139103656943718),(733,1220660),(734,125909182669013),(742,21442154627079),(745,136905708208180),(748,37480611406061045989883948),(750,1135033558257049705),(765,1134986279256858657),(766,139104933036225),(767,7858961561924452229153),(768,1787965337157812228),(769,9298113837849777807413),(770,1751958533056086060),(771,1823994134176776196),(774,2435051291319650533380),(776,3252489),(777,3318025),(778,132),(779,3219725),(780,3186959),(782,3318031),(784,38085332759438776219418673),(785,139103254290528),(788,3318043),(790,3219749),(791,3252517),(793,3350821),(794,3186983),(796,3252519),(797,972894630654484501),(798,37782916828106975730901013),(800,1769972931565568044),(803,572024230469156911),(804,1819512527466643500),(805,1842030525603495980),(808,3285297),(810,14352044320389790793794),(811,14499618272979467206722),(812,14794766178158820032578),(813,5704802357),(814,468430992873914404),(820,139104865648760),(822,572024229798355023),(825,563003284902903825),(826,3318085),(828,3187015),(830,3252551),(831,3318087),(833,14942340130748496445506),(834,14647120165776485146642),(835,14610298737421724516418),(836,14757800630218742456338),(837,572010484829118496),(838,3318097),(841,3318109),(846,34156139369259239580778575),(848,382841706414252057),(856,16912515196),(857,1148557008704381141),(860,15101239429),(863,17046732926),(866,1081430),(870,544992186539229222),(874,9150233644883486449689),(881,468430992672546863),(891,15033466976),(898,508963938873499696),(905,15053034108739421585474),(909,572019281996062790),(910,544994935452770340),(911,68726255427661),(964,1117012568181407864),(974,4058752127208572772435),(978,16644079736),(988,123616465476733269268643844),(1018,436884902144081945),(1026,572025877991931983),(1028,307043285734533586578026545200),(1030,9372054001961546399910),(1040,69827377741886),(1042,4686022496006420889647),(1052,135251877028006),(1063,9408979022453115945148),(1071,69827377872990),(1076,69827377872958),(1078,4612235519711716900941),(1083,42041906573270440252408935167459459104),(1090,262470492037476332793191841836),(1092,77380587606836832189685934),(1094,3837386693625053306912),(1096,125352446599192),(1101,17114833145),(1103,69825498669118),(1104,382843355748802580),(1107,118761551667348),(1109,9482747966750613733440),(1110,16712122581),(1126,2576168108166656024956687278940204),(1131,69827377856604),(1132,69827377725500),(1133,4685909894469454929945),(1137,140204578291884),(1142,508960090515308561),(1143,563007134804615245),(1153,67623992074260),(1154,4612100396326712680473),(1162,9408947493954839863391),(1168,9224227824150016016556),(1172,140204511707358),(1174,382843355748802585),(1177,563000534983155732),(1181,563017031214342189),(1188,69826370871355),(1190,495453140528324678),(1194,7674638264415596716168),(1196,16443228326),(1202,495453140528439334),(1203,127004733988935),(1205,139654017376430),(1206,932333093527847048),(1207,9194119188),(1208,572019281996062758),(1214,563017031214735420),(1217,16711983320),(1221,1071953480082833553),(1222,15503605935),(1229,1013430876934627488),(1230,1153061708783009985),(1241,139654017458350),(1254,454899300049502253),(1262,123314603042287727034376258),(1263,69826371133531),(1264,8275537589216073184804686313168962),(1267,62129588469808),(1268,454892702778163205),(1269,572010485097603104),(1273,10805051408),(1274,454899300049461268),(1275,572019282063188035),(1278,34155991781788153232621605),(1291,1135032458544029763),(1292,563003285440167968),(1293,16912310332),(1294,572025879736918076),(1295,76170739305852197136924732),(1298,8389484636),(1302,17593863905287),(1305,277330608654923736974124138512),(1306,3099395315889445421062),(1309,58830852235300),(1315,3837386691975785865248),(1318,486445941273698372),(1320,468429892825489444),(1322,6510305367),(1323,8523702366),(1326,1157494381789184064),(1330,572024229395554336),(1333,4501496501875354517541),(1334,37782953708079925550268453),(1347,4649056922773817245740),(1349,14905446628856040955950),(1350,292763115857379348),(1355,572025879736934462),(1356,563003286044188704),(1357,563009333223759925),(1359,3984965149814424215629),(1371,563017030878896181),(1374,572025879736934494),(1377,15436865735),(1378,4686036006804967432240),(1382,125907236061293),(1384,37783101295547711215902773),(1385,4612194980716792520757),(1394,1108016365720551590),(1398,88255274473445787856699396),(1409,309519165997544756919495245870),(1414,52232909922324),(1418,53330676228116),(1420,544997684567384131),(1422,140203236540623),(1424,16980582625),(1425,69825297096763),(1427,1787984030600568836),(1428,127008962683044),(1429,129757741752484),(1434,53332421533776),(1440,508960090515251217),(1444,1031448024491663508),(1445,508963937866604583),(1448,140204712829121),(1460,712771),(1461,69825498636355),(1465,508942496047505425),(1468,4612122914324849532953),(1470,136905708314849),(1477,127006345150630),(1478,5839167558),(1481,10847153946333888954374),(1485,4169459613796068098093),(1488,436895897461628953),(1490,31435797993673398306627605),(1493,140204444647649),(1503,626473226744648405331644784657),(1504,2150158273189152981948456065581074),(1506,1004372544080191591),(1507,4686036006804967399511),(1508,572025879535558743),(1510,563003285574426644),(1513,2040021),(1519,382838957635182617),(1528,1022438075987951764),(1531,959356887429316694),(1535,563009331411722260),(1538,4612172453920750608409),(1539,140203236384913),(1541,262472305979671137239970709570),(1542,4686022496006420889679),(1543,32644834507263269157642261),(1548,1153061709118423233),(1550,68726724976693),(1551,436884902143983641),(1555,9999482905),(1557,4685981960860726730799),(1575,46732801212441),(1578,562985691710398512),(1582,990895282853200005),(1584,572019281996005463),(1588,495453140528324615),(1592,3837386691973973352455),(1606,130857387548838),(1612,1148544913941938348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c43de8b790479 0x7438487cf00a6 0x8a4012405380be 0x1f7c00e802583d2) (w 0x4ac252407180a6 0x42c12c407788d6 0x24a40b888e2819f 0x1e240cf8065058a)) (q (w 0x124028896d00ea 0x1b9c11487a507de 0x15bc13b80d9016a 0x10d41ee8091014a) (w 0x1f3c11e890501ca 0x301411e40498fbe 0x122408887a480cb 0x194263838d05c6))) (q (q (w 0x2ffa032c7cf0fda 0x7f403280758992 0x12405280d90dce 0x10d41ee8091101e) (w 0x1f7c3e7823d120a 0x17c3848053003a 0x28b200ec0710f7a 0x1ae430a404981b6)) (q (w 0xa1c0d4839a80a7 0x196042812e80bf 0xef2038c4110739 0x2ffc11e40b58bce) (w 0x4be27f8c8c8217 0x5665e9889b0f7d 0x267460c835705d9 0x5c62bc85330a72)))) (q (q (q (w 0x15ac063876d1156 0xd8c00e418797a6 0x8601087d0833f 0x69e0db82351111) (w 0x720d9c3710405 0xd4408a41bf97a6 0x1efc063808902b2 0x1ec400e8021047a)) (q (w 0x74010823d037e 0x8f45e987ba8113 0x22600e80890042 0x740448b210939) (w 0x5662f282388113 0xa920eac3e101a1 0x7060e08047009a 0x1852023c0470c29))) (q (q (w 0x1cc11c41c18382 0xf2039c0c70eea 0x2a5c4b88251049e 0x1fc2116c36f0e36) (w 0x10343e142359306 0x8fe11f87d68493 0x98c119844d0db1 0x6fc3d7808907ce)) (q (w 0x1ed2125c7c30ede 0x1f0212cc0c70232 0x46412c8bc7030e 0x92c04481bf003a) (w 0x10fc1f2834a830f 0x6ec490425987d2 0x150c2a58079052a 0x3be11c81a101de))))) (q (q (q (q (w 0x1f5426484ad0285 0x1e2c21286f701de 0x98c11986db0fb2 0x1f5c55e80c70fae) (w 0xe040c58395018e 0x1f8c123817081df 0x1dc4063856b01de 0x7412581870f62)) (q (w 0x1bca077c1bf0112 0xc445e3870d02b2 0x1bf400e80890df6 0x12b412f40ef81de) (w 0x107430a807b0f66 0x2c54042821f06ea 0x31c2cd823f0f6e 0x3bc5bc81bf0492))) (q (q (w 0xcbc04483e1003a 0x1e0c58a808701ba 0x31c2cd823f0f6e 0x3bc5bc81bf0492) (w 0x18520b8c01d0112 0x2b4c3d9818780f6 0x166c0b88b15010a 0x2240778b79037e)) (q (w 0x4441658acc82e3 0x6543ea86f70216 0x8fc0b887b10316 0x166c00e80c70492) (w 0x42e04480ef037e 0x514088c1bf0df1 0x22408586fd01de 0x1ec56986fe828b)))) (q (q (q (w 0x2141f3859b0c2a 0x1bf40888089028a 0xff4077c0ef0216 0x2242cd87dd0c06) (w 0x67c077c0ef037e 0xbca085c1bf0eda 0x1b4c02681fd1586 0x3242d1814307ba)) (q (w 0x12b426487770ed2 0x8a42c289830ee6 0x15fc2f187810672 0x31c3ba80890216) (w 0x14dc29983630ede 0x742b583bf0afa 0x8b43d940c981de 0x1edc06387b51306))) (q (q (w 0x42c15187c08217 0x1d43f2410b877e 0x1d61df80c71306 0xce41148bc508b5) (w 0x15ac2be85330a6e 0xefc2c2807501ca 0x1d648283dd0122 0xf74063807f0ff9)) (q (w 0x65411a407f920a 0x1d403f857f0bc6 0x7420983bf0216 0x22406480ef037e) (w 0x1fe1b1877a80eb 0x24cc1f183eb1199 0x105c4fa8585043e 0x1fac19c822908b6)))))) (q (q (q (q (q (w 0x15f45be85330a6e 0x1fdc3cf856b077e 0x24449983dd018e 0x1eec03f821f01ca) (w 0x1d400e8089037e 0xa8c409407f81de 0x3bc00e807500fe 0x111200ec0750e0e)) (q (w 0x2e6a03ac44706da 0x2cd41c4407f82c6 0x41431584690a5e 0x13c421085c48113) (w 0x1dd40e086de8193 0x42e2dc87fa81df 0x4461b0863b01a1 0x50e3e88b510edd))) (q (q (w 0x9a2015c02b0dad 0xe6413f82831012 0x516048892d072e 0x1e0a0b1c22b0edd) (w 0x101c0f241718cb6 0x1efa0c5c01d041e 0x3cc0f241958756 0xf424c40f397be)) (q (w 0x14ac0e5803d892e 0x7ea0cfc14703c2 0x58c3e841a1824e 0x1fe03f818a82c7) (w 0x62e11189031275 0xf203fc4eb00fd 0x5f462a81a50a26 0x1e41d7417d8a56)))) (q (q (q (w 0x98c0fd829703ae 0x6fe10a8a1e80f3 0x2a5c2d6818f00dd 0xc9c06541d786c2) (w 0xbac026819b00aa 0x2c202800903d2 0xbec0f040cb803a 0x3ec15786fe8337)) (q (w 0x2ffc0f284c70992 0x8c08541fd843e 0x2f04536420f803a 0x12e45e487d88457) (w 0x8ce5b5878a845b 0x3441f0822b0219 0x4360e58575183a 0x1f82115c02b0fa1))) (q (q (w 0x167c0cd423589a6 0x1bc44f423f8446 0x2d040d8852113ba 0x192c32484bb023a) (w 0x1132123c6410c9e 0x1742e585190e26 0x15c403b87c48497 0x92c132c4e904bf)) (q (w 0xbdc1b2806f0f8e 0xfa123c64b048e 0xf1c223824b8146 0x18408e812505b2) (w 0x18d433c846913ba 0x18cc1b483650c32 0x414044862b0c62 0x7842478019010e))))) (q (q (q (q (w 0x3240e58bdf03be 0x9943e340198b1a 0x661238019028e 0x1f0a044c0950ff5) (w 0x6600c809582c6 0x97c4b5838d0f89 0x640bf85bf0f8e 0x91e4ee85208033)) (q (w 0xc742264265861a 0xc34132847b0362 0x1904327864b110a 0x94e129889e84d3) (w 0x19940f0852b04d2 0x29a134c6410bb2 0x14bc3448005008a 0x11e42398399000b))) (q (q (w 0x10fc22081b10a42 0x184432680a501b6 0x27a434386550cb2 0x10409b404583c6) (w 0x11d400241378156 0x184c0278323056e 0x193c32986510c2e 0x4dc06d843f0362)) (q (w 0xd9426585210346 0x2c8c07d889f008a 0x7840f181670f8e 0x9a40e5858d13d2) (w 0x6c2002c4f10032 0x193c32582650092 0x181c33282530c82 0x82a022c6490c82)))) (q (q (q (w 0x1444057848103ba 0x196414680f90c4e 0x4ac09c40498396 0x29440d180fb009f) (w 0xd94265844b0a42 0x18401f40498092 0x186c030c12505b2 0x195c31c867d0c02)) (q (w 0x19e403040af8d0e 0xa44030c6190c6a 0x14840d8864f0c9a 0x110405781258996) (w 0x172402480a301b6 0x1143e3858d0122 0x13c4002808d010e 0xd9409240498032))) (q (q (w 0x2d041ac80a3015e 0x21c04880490b86 0x642788005011a 0x119409584de8093) (w 0x18433740af878e 0x14a423d82bd146a 0x11141e880a30a22 0x2d0410380af088e)) (q (w 0x12417c841b113e 0x1140e5858d0f8e 0x14048808d010e 0x1600c84e909e2) (w 0x149c0e580c904d1 0x11cc28d404983c2 0x194c297844d0362 0x106c08e808107e6))))))) (q (q (q (q (q (q (w 0x72c2c681df0b8a 0x23404884c1008a 0x1160a38049010e 0x3245a0820900b9) (w 0x114210835f018a 0x1e2002c019000a 0x77a022c12b0ae2 0x14ac5d2404994d6)) (q (w 0x16002809480bb 0x149c32f822703c1 0x314323889f0d06 0x110405240618296) (w 0x78428a89dc8103 0x2042e285270b16 0x52c03081830a3e 0x642040c4f30982))) (q (q (w 0x136c0548037006a 0x61401f403581f2 0x28c2208b4b0a3e 0x153c33e82d9006a) (w 0xbfc343847b0d6e 0x172c00d85230d06 0x13040628647113e 0xd6201ac09109e6)) (q (w 0xb6402485c10496 0x19f4342805d044e 0x1a1c00d865f0a9e 0x21c048868305fe) (w 0x146c28f835f13be 0xd40c4818d0306 0x13cc0a584c10102 0x132c54f8518806b)))) (q (q (q (w 0x1401a8094806f 0x34c3e940058032 0x1dbc00287d10f8e 0x23b41b483a0800b) (w 0x97c0854019835e 0x162c4ee403589d2 0xacc4f08518807f 0x1264a4864b0976)) (q (w 0x1241b2800d0a31 0x262a006c01d006a 0x156c2088071034e 0x4ac3d787d10db2) (w 0x112201ac4e90216 0x192c15985c5007e 0x3401a89490982 0x6405280850122))) (q (q (w 0x15cc21d80dd0bee 0x3600e85bf04f6 0x1ebc01ac0530f85 0xa044fe81e4807f) (w 0x124c2c585c904fe 0x7d4033868306d6 0x36412f803f028a 0x22427484f1014a)) (q (w 0x17611587b08093 0x1f143e185a50259 0x121a040c7d100ba 0x2c3421382f70676) (w 0x20620b801d0102 0x80202ec03500b9 0x1a0c1f887050506 0x1740fa8067161a))))) (q (q (q (q (w 0x35c06c81290102 0x1a8c3568049014a 0x43c32586490d2a 0x3401f4049801a) (w 0xe72006c0490122 0x2efc20886d9003e 0x12635987c2803f 0xfc1c7808f0229)) (q (w 0xfe3e8827b162a 0x1f0a02ec01d001a 0x16442ad86b3003e 0x7e04287d30016) (w 0x343e387d100ba 0x307c133400d803a 0x94428f87050c8e 0x69461584f302ae))) (q (q (w 0x7c01f801c80bb 0x3402e87c70fa2 0x1dba002c01d000a 0x143e6400d81aa) (w 0x3543b640058f92 0x12cc0ae87c4803f 0x1e1c002876f001a 0xfe00e85bf0f8e)) (q (w 0x2e843d783030245 0x1f1c3c38005007e 0xdf4091403f803a 0x17620583b902d2) (w 0x1b6420b81f9061d 0x313c0ce80d90252 0x1dc40682df09d2 0x16fc235802f08ae)))) (q (q (q (w 0x48c2b8812b0122 0x743e3805d0f5e 0x1401f80950f86 0x80a01fc7d10f0e) (w 0x1f14235802f163a 0x2c0f487cd0966 0x1f4401f801d0fa6 0x163c380050f8e)) (q (w 0xaec10780530469 0x33c594402f803a 0x163c4ac846b029e 0x1dfc05c812b0166) (w 0x42c01788190576 0xfe00e8005066a 0x17658e84ff0715 0x17541698417076d))) (q (q (w 0xb045f880ed0572 0x7a402e81770406 0x2142b682bb04ee 0x9ec2b985f9162a) (w 0x8d2033c43b003a 0x206401f8067004a 0xcd408582bb005e 0xaa002c01d000a)) (q (w 0x3ec5fb403f81b2 0x1dbc0ae80b280cf 0x14404d81b880ef 0x64a028c0e10c2a) (w 0x79415a87c501f6 0x1ebc04888a113ea 0x6a436c804d00a2 0x16fc03b821d02be)))))) (q (q (q (q (q (w 0x1054024407781ea 0x8740d5801d0016 0x1f4c069876f0f9a 0x42c00280f500ee) (w 0x74464c4049803a 0x273203bc12b0166 0x1fbc40880ff078a 0xc2c03b877f0606)) (q (w 0x1f4415d802f1032 0x140af810b0092 0xddc0d94005803a 0x12c403f819e805f) (w 0xb6a024c4eb003a 0x184251818f0072 0x1240b6836506be 0x1f2400e84b100fe))) (q (q (w 0x1860a187d28093 0xda40d180ed10ed 0x1b642ff82970592 0x11c13180e30c2a) (w 0x12404284110482 0x1e1c00e800d0962 0x1843b780050ab6 0x244024800c808f)) (q (w 0x11c00587af022a 0x36002801d0f0e 0x45420f8c61003d 0x3411e80090016) (w 0x1f22006c01d000a 0x2a2c02f401f8062 0x1c40a98050808f 0x7400480190db2)))) (q (q (q (w 0x37458a80850f9a 0x3a400e800902d2 0x1eba00cc01d0012 0x5ec1a040499742) (w 0x8f420f868b06b2 0x640b880dd0092 0x7c002800d003a 0x6dc4aa4019803a)) (q (w 0x7a40708071005e 0x1b6458a8085009a 0x1f4c2c8855b177e 0x1f34258801d0012) (w 0x452024c01d0012 0x6402480518016 0x360068005003a 0x24401c825d0d99))) (q (q (w 0x240ca4019803a 0x12631180950006 0x13d416d405f803a 0x14ac030c03d1726) (w 0x192433f80010386 0x1f2408786410c6e 0xe42e6849a80e3 0x14ac0e6860700ef)) (q (w 0x1814315807115da 0x1c608787c90c92 0x3f403b860d014d 0x7840f2852b039a) (w 0x1c4546821d01b2 0x192433f806080e3 0x11f2030c6410c6e 0x77433a865d063e))))) (q (q (q (q (w 0x1a9a03bc4671516 0xcfc2d984270cfa 0x172c291858b092e 0x1fe27b82510b8e) (w 0x119c00c89f500c1 0x1eba00cc6a100e2 0x18600e862300a6 0x2340438a2d0c0d)) (q (w 0xac01f8047014a 0x7c02f80610012 0xfa015c01d0c46 0x94403f828b0012) (w 0x188c02f802b0302 0x1fc00c402b803a 0x188c01580030122 0x3402f801d003e))) (q (q (w 0xd043e64019800a 0x1400e80190962 0x7401487868033 0x2f41a340198032) (w 0x37c1148459039e 0x1f4c42781ad0bbe 0x242ad85a50772 0x6400e80510c46)) (q (w 0xd441fe400d801a 0x66002800d0fa2 0x1a2c1ac817b1021 0x201c3d3801901ba) (w 0x1400687d1083e 0x1f8200cc00d053e 0x4d41dd401f80a6 0xa62f983b9068a)))) (q (q (q (w 0x7c3df402b81ca 0x3414f800d0032 0xc741908a4c8033 0x17ec1b4844d01f2) (w 0x70412287ef0dd2 0x8e404d8a5d00f6 0x201c3d3877f0c2a 0x206400585dd047a)) (q (w 0x1400c87d10922 0x84200fc00d003a 0x146c60f87ef098e 0xfe27781a5055a) (w 0xa3a023c1870fdd 0x11c14e807716e6 0x37400e823d0f4e 0x21c0468085100e))) (q (q (w 0x7424885dd007e 0x7c58a881101ba 0x643e888190016 0x1600e8005001a) (w 0x2c00280250fc1 0x7400680191032 0x17c411c876e800b 0x10ec2cd800d8ae6)) (q (w 0x66002801d0b7e 0xb32006c00d0039 0x2c9c2ba401f86c2 0x15240378687143a) (w 0x2dac49d80c9065a 0x7c0468585012e 0x8b426b841f1042 0xc941db403f8876)))))))) (q (q (q (q (q (q (q (w 0x7541534047883e 0x25c01f804703e2 0x107c26b8bc91042 0x10ec00c8b6b045a) (w 0x1e1a01fc0050b0a 0x9ec089801116d6 0x19a01fc005007e 0x86c2ba858912fa)) (q (w 0x2c18180b2808f 0x1f1c3b787d300bf 0x1882030c01d007e 0x1f3420a87f5008e) (w 0x1410f843b0492 0x11e01f87c900c2 0x1ed41fe815b01dd 0x18608c87f30f26))) (q (q (w 0x4f2033c0db0149 0x19c369406f805a 0x13240cd82150392 0xff4059877302ee) (w 0x1bc181827700ba 0x19e08c812b02d2 0x2d041eb89f30665 0xae420b861505ce)) (q (w 0x229c0768bf1038a 0x2cc0bb82030582 0xc0c13b812f07fa 0x4ac0b4806f03d2) (w 0x10ec2cd8067010a 0xfc02380610232 0x2c3e04061800a 0x11c08c806100cf)))) (q (q (q (w 0x1fda030c01d007e 0x9ec0898793032e 0x1740f4820280df 0x3ec027806e80bb) (w 0x60c0d18a870aea 0xb44089841500da 0x18413d821f01ba 0xfe002803f008e)) (q (w 0x10aa023c0910f5d 0x2d043e283e1111a 0x1ec06d8673089a 0x70430a86d90136) (w 0x1f4c3e6800b0962 0x643b787870b36 0x7401f80050f92 0x44c3c380108033))) (q (q (w 0x291c086404f84f6 0x1f1425784670992 0xfa407d84c71656 0x3442ba8c1d010e) (w 0x74033878706c2 0x1b40c1804f150e 0x2de41688113082a 0x6413d821f01ba)) (q (w 0x236200cc03f000a 0x180417f80e707c2 0x25c00f808d0a9e 0x107c00883e51042) (w 0x2dac336822d09ae 0x4621d8585040a 0x2b2027c3e908a1 0xe142c383d107ca))))) (q (q (q (q (w 0x2c0c12340618832 0x19340d8804f00c2 0x192c32486050c52 0x29c041860c80c3) (w 0x2d2c24c852b0386 0x31a406d84410f3a 0x1be00e84b109de 0xf94300800f0c29)) (q (w 0x1a1c31380b100de 0x13bc63482450cb2 0x18452a801d0962 0x12c4122836101b6) (w 0x1462007c01d014a 0x13bc00784cf06ca 0xd84258824500c2 0x6405280db003a))) (q (q (w 0x140c58005007e 0xb5c2948c70801f 0xbc42a787b90152 0x21c046801d0962) (w 0x10fc12c83b680df 0x9541a5407194aa 0x12c4634894d0a9e 0x7452a8087011a)) (q (w 0x2c0c11185a880ef 0x34403b84ef00c2 0x1bc06d8a5500e2 0x914002800f011a) (w 0x7401f80190962 0x1122007c01916d2 0x2a2030c41d0512 0x153c3dc852918e2)))) (q (q (q (w 0xfa41f0804f0696 0x13e0308087011a 0x22a007c00f07f9 0xa5c0938c5d0376) (w 0x15bc07180790c2a 0x202c13183dd042a 0x3c0898a251436 0xfc00c80110b36)) (q (w 0x12bc0bc400f800a 0x44c06e8197009e 0x14ba027c01d04f6 0x162402782a90556) (w 0x2a1c0e5836101a2 0x44c20a806d0306 0x9ec10f80dd05a2 0xfc00c8011001e))) (q (q (w 0x8943e9400f800a 0x1f4a008c0670f86 0x441c780198016 0x14c00640118ede) (w 0x7400885bf0b36 0xe62006c005001e 0xbbc24982b507d6 0x25ac28689b3066e)) (q (w 0x21a442f801f02fe 0x7201fc5bf09d2 0xfc12f404f83b2 0x25bc00e80110f0e) (w 0x343e387af009e 0x3c00880050f0e 0x85a006c3fd003a 0xd1c4cd806906fe)))))) (q (q (q (q (q (w 0x39401fc4050772 0x3c3e187af009f 0x34030c0850122 0x18b40e18104801b) (w 0xb6c295867b03c6 0x7c19280390dc6 0x132454b823f03ae 0x12c44fb84eb046e)) (q (w 0xff400e8011003a 0x4401a80468023 0x360068005001e 0x574084804b0ded) (w 0x29a008c7d70ee2 0x1a1c31781050026 0x4c429684cf100a 0x4e11f81e103ca))) (q (q (w 0x6c4052806b014d 0x1814477864d0a42 0xe4c60688251816 0xd8411f84c90966) (w 0x1ed200fc585003a 0x4c0298215008a 0x8fc1b0813f003e 0x4e071801d0006)) (q (w 0x4e009805302e1 0x4c07280290721 0x166c2b985bf0022 0x17c3f14013803a) (w 0x7e00e87d70ee2 0x7c001805300cd 0x4e1fe801d0026 0xfa008c5bf0021)))) (q (q (q (w 0x742b9802b01c6 0x5740df40298b7e 0x1ed43b680e5008a 0x166c2df80110052) (w 0x340098091010a 0x7a008c005001e 0x740088067009e 0x340098091010a)) (q (w 0x461fe8005001e 0x1b8c29581c304ad 0xe1c317854f0c96 0x31a4264868705fe) (w 0x24ec1b3823710da 0x12c454b817b09d6 0xff400e81490b0a 0x9c05d82128027))) (q (q (w 0x1e402d812703ee 0x3ec10a803300b2 0x1f54264871d0336 0x12c164809b00f6) (w 0x15bc07186150382 0x19c2cd87710fc6 0x14c00e801303e6 0x4c00e81f300ce)) (q (w 0xf1c1e9401f87fa 0x135438e863d03b6 0x1f5423380bf0992 0x166c3c5861500f6) (w 0x13c00e84b1010a 0xff400e8067010a 0x44009801f0122 0x360078005001a))))) (q (q (q (q (w 0xd743f384b303cd 0xf7420b845b025a 0x202c5128a5707fa 0xc3db83b9016a) (w 0x1ddc3ec80eb0f92 0x3c002801d001a 0xcac15a8c0e801b 0x462648085074a)) (q (w 0xee42028b490fe2 0x24c0794013810a 0x1a4c19683ed0122 0x4c4238893b099e) (w 0x161414d88d9143a 0x7e13d8113043e 0x2cac36e80cb0fe1 0x79426384c901f6))) (q (q (w 0x9ec027808517fe 0xc033821f16e6 0x15c0604027803a 0x1540bb832701c2) (w 0x134603802f00ba 0x1b6c00582770132 0x9c3eb87e30bf2 0x9ec2cd8573003e)) (q (w 0x7e10f801d16e6 0x9ec08983670141 0x4a013c01d0962 0x5f40f04013804a) (w 0x87c5ff810f047e 0x74258827b0226 0x25f40b28a9a8053 0x1f541ad80bf0992)))) (q (q (q (w 0x214009878b030e 0x7cc01380670052 0x44c2cd801f0962 0x4e10f801d04f6) (w 0xc3dd8085009d 0xfb200fc013003a 0x8fc32586a3065a 0x44c001801f021e)) (q (w 0x4c4190829b04f6 0x1f7400e821f11b2 0x94409401f8026 0x1f7400e800300ce) (w 0x3c0068013003e 0x7e0308013800a 0x79423c829b01e5 0x8fc3e48bff1142))) (q (q (w 0x1eba013c21f0126 0x9ec2cd85730056 0x4c013801d0b7e 0x1f0c002800d003e) (w 0x1f4a002c013001e 0x143e18019004a 0x1600e800f0026 0x1bea006c0f70edd)) (q (w 0x13a4572400f800a 0x1bfc44884c9046e 0xe8c38186f50606 0x3c001814102c2) (w 0x15c40028707003a 0xc0c1d140138256 0x2ffa00fc005003a 0x1bfc44884c90022))))))) (q (q (q (q (q (q (w 0x4bc379834f003e 0x4ac009870d0762 0x5041d183b90e0e 0x3c00e80050006) (w 0x1194371803c8023 0xb1c2af84850222 0x8dc26384c90dfe 0x2a5c2c284eb1276)) (q (w 0xee438387030dea 0x1c0400181410746 0x3c0028011016e 0x2145ff4013803a) (w 0x7e10f84c90656 0x16f4114816905e9 0x1c1c00f86ff058e 0xc0a083a30772))) (q (q (w 0x7e00e800f000a 0x2dc00f81c70de5 0x4c386801d0022 0x4600286fd000a) (w 0x71400d84170d39 0x2b442c1852507d2 0x1bcc0fe8ab71536 0x584011870d0166)) (q (w 0xe3c2cd843b0e06 0x1c1c26485b51122 0xc0c37f801d001e 0x1c32009c011000a) (w 0x14009800b0046 0x4e00e800f0022 0x5bc22284e91229 0xa341f48365006e)))) (q (q (q (w 0x135423e85b50202 0x58438184670992 0x6e2b78005003a 0x1854025809b03fd) (w 0x166c00d86ff058e 0x7cc37c80b7048a 0x4c3808bc70e1a 0x3c3838011003a)) (q (w 0x8f40a04011800a 0x1400780110027 0x17c411c4005803a 0x46002809c801f) (w 0x5aa00dc23d0041 0x140f6401d800a 0x8e00281ee803f 0x27a012c00503d5))) (q (q (w 0x140814027800a 0xae00282428053 0xed2017c0050525 0x140e94033800a) (w 0xde0028132806b 0x10a201cc00507f5 0x14217403f800a 0x12e0028230808f)) (q (w 0xc12026c00508b9 0x14266404f800a 0x156002850880a7 0x155a02bc0050a39) (w 0x142ae4059800a 0x176002848a80b7 0x15a202fc0050ac5 0x142bd4061800a))))) (q (q (q (q (w 0x1ae002848280d3 0xcc2036c00505c1 0x1412d406f800a 0x1de00285ba80e3) (w 0x1a03cc0050199 0x140834007800a 0x1fe002826a80f7 0xe9a040c005073d)) (q (w 0x142e94083800a 0x1600281b4810f 0x1f3a02ec05d0045 0x19c3de4089850a) (w 0x6600c87ce80cf 0x18601a80610c29 0x9c00fc079003d 0x1ebc362808b8066))) (q (q (w 0x11c30a408d806a 0x29940218a32808f 0xf9c38f83931432 0x27ac02382bb0b0a) (w 0x1f143e487c3000e 0x2341c7876f0f0e 0x1e4012408d80c2 0x3a013c615004e)) (q (w 0x172047c5bf0b36 0x3a02ec033064e 0x3e023808d0b7e 0x20e2027c04f0d89) (w 0x15ac027804b024e 0x1c22007c00f006a 0x1d2009c00f0026 0x25c1cd81550d1a)))) (q (q (q (w 0x93c25c84f50886 0x12bc233882110be 0x1bd43f58585083e 0x5840fd404f80c2) (w 0x1c040958571006a 0x4c40786f3009e 0x22c3584013801e 0xaea027c0350012)) (q (w 0x1e92023c04f008e 0x19a4027c0350116 0x11e0078047102a 0x112402183e11465) (w 0x8cc1168a6511b6 0x3c20f80dd012e 0x11c009877b0b0a 0x6c3dd8bd30027))) (q (q (w 0x30c00740438026 0x49c0258022808f 0x11c12681fb00ee 0x10c2b580350056) (w 0x243bf40138026 0x35400940438efa 0x1fb411d87ee8027 0xcf4085404780c2)) (q (w 0x1a440a807598c2 0x16fc00985f7083e 0x1d43de4069801e 0x3c20f823d00d2) (w 0x16d429e40698026 0x2362598c0d143a 0x318402f898d0fc9 0x246030841f006a)))))) (q (q (q (q (q (w 0x166c20f8a170119 0x23603084c90b0a 0x2af441081510ff1 0x23401a805f024e) (w 0x4c007841f0122 0x1c54c409180d2 0x2563be87bd0127 0x107c3b980930f65)) (q (w 0x23404a409380c2 0x107c03480910126 0x15fa034c013001e 0x16fc03585f50a6a) (w 0xca4034409180d2 0x16fc048859b0bea 0x6c1a8811a8123 0x3c00980690ae6))) (q (q (w 0x14c03440918122 0x16fc048859b0bea 0x14c035806e80a7 0x1762a0805c80d3) (w 0x1a6029808f00d1 0x14c034805d1159 0x1a620f807480bb 0x1ef42f580570bf9)) (q (w 0x8f415d803700d2 0x1740298013001e 0x6f41c9403780c2 0x15e030859b0dfe) (w 0x1fb43d980710075 0xd2436a406980c2 0x1a404687bd1532 0x166c20f85bf0be2)))) (q (q (q (w 0x14c02e803700ae 0xda02bc00f0026 0x4e0078013178e 0x2f34002808500b5) (w 0x15cc009811b0ad6 0x17401b80570056 0x1bda002c00f00a6 0x4e00280350116)) (q (w 0x9345c6896710d1 0xec0ba812b1716 0x3c00987b1047a 0x3e0308005006a) (w 0x1f7c04180770099 0xea002c005001e 0x22c30a400f8966 0xc3d98013806a))) (q (q (w 0x68c08f4037800a 0x1c054828b0082 0x15c409581fb049a 0x1bc0214041806a) (w 0xc21d81950092 0x12619380228087 0x1dc01280790f49 0x1e944ac801e80a7)) (q (w 0x14c03b804b024e 0x4c3dd401f806a 0x1f34002880f0006 0x15e1df808680a7) (w 0x14e002819900a5 0xab425489490079 0xf602984eb08ce 0xa1c10a8c270045))))) (q (q (q (q (w 0x1f1c0958b8b049a 0x1f3c01784b3007a 0x1bec02980210fa2 0x1c01a87c90f8a) (w 0xcc024402180c2 0x86411082610f5e 0x4c460684f3042a 0x1f243c384b3046e)) (q (w 0x842648585006a 0x8e03087c500a6 0x2b1410c822102e5 0x4840fd824d050e) (w 0x13ac256846712ca 0x8c3e780890ad6 0x1f243e280530042 0x860308007006a))) (q (q (w 0x8e302862b0051 0xa6002802102c5 0x340988215004d 0x1f142648021000a) (w 0x36030802900a6 0x1f1401485ef0541 0x343e7808900a6 0x18400280210ede)) (q (w 0xc4003803c801b 0x14c2b980470966 0x340028043001a 0x1ec13640218ae6) (w 0x9341438215003a 0x4ac0218b8b000e 0x15cc002800300b2 0x34010810b006a)))) (q (q (q (w 0x18401b800c803b 0xe401986f88043 0x400b80628053 0x14841b582bd002a) (w 0x1a5430e882104fa 0xb3c324822f0cee 0x10ec27c8a3b14a2 0x88410c80050006)) (q (w 0x742648585104a 0x602984b3001a 0x1edc055813b0045 0x940148033010a) (w 0x209400080fb0072 0x303410a82190442 0x12cc46b8b190262 0xc02980210992))) (q (q (w 0x742c2800d000a 0x3ac16e4001800e 0x12e43bb89e70b8e 0x742c28053000a) (w 0x159407880448007 0x8dc27580270722 0x2c6409882150006 0x14c01084c90966)) (q (w 0x400e80050ae6 0x8f402787bc8003 0x7a001c00d0002 0x40298003060e) (w 0x1e410680548007 0x4ac4c687a5101a 0x16fc00187f90ae2 0x12000c0350002))))))))) (q (q (q (q (w 0x6000856b00ae 0x1c2c37d800900a1 0x49c02f40038002 0x584386856f03f6) (w 0x682002c001006a 0x1e2b7803504ea 0x2c08b803b0fa5 0x4248801300ce)) (q (w 0xd402f400980c2 0x12c012400d800e 0x1c30a807900ee 0x260008009102e) (w 0x43fe80050015 0x4ac0b08b8a800b 0xe01a8003000a 0x43fe800d0015))) (q (q (w 0xe00480030082 0xc40b807d0ff1 0xe0008009006a 0x1afc03b80790099) (w 0xfa002c0010006 0x1c001804b0102 0xac032806c8007 0xc0024007806a)) (q (w 0x1e0401680108007 0x403380010006 0x260008812800b 0xe3c004800f0031) (w 0x440b87f1000a 0x34033400580c2 0x1df2004c001000a 0xe3c005800300fe)))) (q (q (w 0x1dba002c0050012 0x343bf876d000e 0x1dd43b987711136 0x143c0877b018e) (w 0x2eac03080010006 0x1401580030f02 0x56415840098002 0x2e00080050012)) (q (w 0x1f4c00580070035 0x1cc0ac87f10fc6 0x240028003029a 0x241b180610002) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4155 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1455 21),Z2366,Z3321⟩,⟨(R u1 Z415 1),Z1614,(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨Z903,(R u101 Z1889 101),Z2850,(R Z3933 u76 76)⟩,⟨(R u21 Z1130 21),(R u57 Z2067 57),(R (R Z3104 u92 92) u116 116),Z4078⟩⟩,⟨⟨(R u65 Z63 65),Z1515,Z2390,Z3417⟩,⟨(R (R Z509 u73 73) u76 76),(R Z1658 u92 92),Z2639,Z3747⟩,⟨Z936,(R u37 Z1913 37),(R (R Z2885 u64 64) u184 184),Z4003⟩,⟨Z1180,Z2158,Z3178,(R Z4096 u120 120)⟩⟩,⟨⟨Z141,(R u78 Z1542 78),Z2444,Z3517⟩,⟨(R u78 Z719 78),(R u100 Z1749 100),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1970 37),(R u121 Z2938 121),(R Z4028 u20 20)⟩,⟨Z1225,(R (R Z2272 u76 76) u107 107),Z3227,Z4123⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u91 Z1584 91),Z2486,Z3604⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1817 u67 67) u107 107),Z2797,Z3912⟩,⟨(R u21 Z1077 21),Z2020,(R u121 Z2981 121),(R Z4046 u120 120)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3294,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4159,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1462 21),(R u78 Z2370 78),Z3327⟩,⟨Z463,(R (R Z1630 u64 64) u160 160),(R Z2590 u116 116),Z3666⟩,⟨Z921,(R u101 Z1894 101),(R Z2854 u120 120),(R Z3937 u76 76)⟩,⟨(R u21 Z1140 21),Z2086,(R u57 Z3112 57),(R Z4084 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1525 u14 14),(R Z2406 u15 15),Z3447⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R Z2645 u116 116),Z3754⟩,⟨Z969,(R u101 Z1934 101),(R u57 Z2926 57),Z4011⟩,⟨Z1196,Z2167,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4100⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1546 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 (R u75 Z751 75) 79),(R u100 Z1753 100),Z2764,Z3870⟩,⟨(R u21 Z1049 21),(R Z1983 u167 167),(R u121 Z2942 121),(R Z4032 u20 20)⟩,⟨Z1235,(R u37 Z2284 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4127 u107 107)⟩⟩,⟨⟨Z353,Z1588,Z2511,Z3611⟩,⟨(R u79 Z812 79),(R u100 Z1853 100),Z2806,Z3916⟩,⟨(R u21 Z1083 21),Z2031,(R u121 Z3027 121),Z4065⟩,⟨Z1331,Z2343,Z3302,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4163 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1488 85),(R u78 Z2374 78),Z3353⟩,⟨Z475,Z1641,Z2594,Z3690⟩,⟨Z925,(R u101 Z1901 101),Z2862,Z3983⟩,⟨(R Z1154 u151 151),Z2135,(R u121 Z3132 121),Z4088⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1532 78),Z2416,Z3495⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2652,Z3769⟩,⟨Z1016,(R u101 Z1940 101),(R u121 Z2930 121),(R Z4019 u20 20)⟩,⟨(R Z1203 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204,Z4115⟩⟩,⟨⟨(R u78 Z284 78),Z1562,Z2468,Z3548⟩,⟨(R u79 (R u75 Z761 75) 79),Z1763,Z2768,Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u121 Z2973 121),Z4037⟩,⟨(R Z1256 u27 27),(R Z2299 u173 173),Z3258,(R Z4131 u107 107)⟩⟩,⟨⟨Z391,(R u79 Z1595 79),Z2547,Z3633⟩,⟨(R u78 Z819 78),(R (R u100 Z1868 100) u116 116),Z2814,(R Z3923 u76 76)⟩,⟨(R u85 Z1106 85),(R u100 Z2044 100),(R u121 (R u91 Z3040 91) 121),Z4070⟩,⟨(R Z1338 u92 92),(R Z2353 u14 14),(R Z3311 u120 120),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4167,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1504,Z2383,Z3382⟩,⟨(R u78 Z502 78),(R Z1654 u92 92),(R (R Z2616 u59 59) u179 179),Z3701⟩,⟨Z929,(R u37 Z1907 37),(R (R Z2880 u64 64) u184 184),Z3995⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121),Z4092⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1538 78),(R u79 Z2428 79),Z3501⟩,⟨(R u78 Z705 78),Z1731,(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1959 37),(R u121 Z2934 121),(R (R Z4024 u20 20) u107 107)⟩,⟨Z1216,(R u100 Z2260 100),Z3208,Z4119⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1579 u15 15) u27 27),Z2482,Z3561⟩,⟨Z794,(R Z1786 u36 36),Z2776,(R Z3908 u107 107)⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R u121 Z2977 121),Z4042⟩,⟨Z1288,(R u101 Z2320 101),Z3262,Z4135⟩⟩,⟨⟨Z403,(R u79 Z1599 79),Z2560,Z3642⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2827,(R Z3929 u76 76)⟩,⟨(R u85 Z1111 85),Z2052,(R (R Z3100 u92 92) u116 116),Z4074⟩,⟨(R u91 (R u75 Z1384 75) 91),(R u78 Z2359 78),(R Z3316 u120 120),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1456 21),Z2367,Z3322⟩,⟨(R (R Z429 u11 11) u137 137),Z1620,Z2586,Z3661⟩,⟨(R Z904 u20 20),(R u101 Z1890 101),Z2851,(R Z3934 u76 76)⟩,⟨(R u21 Z1131 21),(R u57 Z2070 57),Z3105,Z4081⟩⟩,⟨⟨(R u65 Z64 65),Z1518,Z2394,Z3420⟩,⟨Z576,Z1659,(R Z2641 u116 116),Z3749⟩,⟨(R (R Z957 u20 20) u27 27),(R Z1931 u166 166),(R u57 Z2923 57),Z4005⟩,⟨Z1182,Z2164,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4097⟩⟩,⟨⟨Z146,(R u78 Z1543 78),Z2450,Z3519⟩,⟨(R u78 Z720 78),(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u121 Z2939 121),(R Z4029 u20 20)⟩,⟨(R Z1230 u120 120),Z2276,Z3231,(R Z4124 u107 107)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u91 (R u79 Z1585 79) 91),Z2487,Z3606⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1846 100),Z2799,Z3913⟩,⟨(R u21 Z1078 21),Z2021,(R u121 Z2982 121),Z4047⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3296,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1470 u157 157),(R u78 Z2371 78),Z3328⟩,⟨Z469,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u116 116),Z3668⟩,⟨Z922,(R u101 Z1895 101),(R Z2855 u120 120),(R Z3938 u76 76)⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),(R u57 Z3117 57),Z4085⟩⟩,⟨⟨(R u65 Z68 65),Z1527,(R Z2408 u15 15),Z3488⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2646,Z3756⟩,⟨(R u91 Z971 91),(R u101 Z1937 101),(R u57 Z2927 57),Z4013⟩,⟨Z1197,Z2168,Z3186,Z4101⟩⟩,⟨⟨(R u100 Z183 100),Z1548,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 (R u75 Z755 75) 79),(R u100 Z1754 100),Z2765,(R Z3895 u76 76)⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u121 Z2943 121),(R Z4033 u20 20)⟩,⟨(R u57 Z1242 57),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4128 u107 107)⟩⟩,⟨⟨Z370,(R u79 Z1589 79),(R u121 Z2516 121),Z3612⟩,⟨(R u79 Z813 79),(R (R u100 Z1865 100) u116 116),Z2811,Z3917⟩,⟨(R u21 Z1085 21),(R Z2033 u36 36),(R u121 (R u91 Z3029 91) 121),Z4066⟩,⟨(R Z1335 u92 92),Z2346,Z3303,(R Z4144 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4164 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1496,(R u78 Z2375 78),Z3357⟩,⟨Z479,Z1642,Z2600,Z3694⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),Z2863,Z3987⟩,⟨(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121),Z4089⟩⟩,⟨⟨Z87,Z1533,(R u79 Z2417 79),Z3496⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1704 65) 101),Z2658,Z3810⟩,⟨Z1018,(R u101 Z1941 101),(R u121 Z2931 121),(R Z4020 u20 20)⟩,⟨(R Z1205 u20 20),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3205,Z4116⟩⟩,⟨⟨Z286,(R (R Z1574 u15 15) u27 27),Z2470,Z3550⟩,⟨(R u79 (R u75 Z762 75) 79),Z1765,Z2769,Z3903⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z2974 121),Z4039⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),Z3259,(R Z4132 u107 107)⟩⟩,⟨⟨Z400,(R u91 (R u79 Z1596 79) 91),Z2548,Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1869 100) u116 116),Z2815,(R Z3925 u76 76)⟩,⟨(R u85 Z1107 85),Z2046,Z3052,Z4071⟩,⟨Z1339,(R Z2354 u14 14),(R Z3312 u120 120),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1507,Z2385,Z3384⟩,⟨(R u78 Z503 78),(R Z1655 u92 92),(R (R Z2618 u59 59) u179 179),Z3703⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),(R (R Z2881 u64 64) u184 184),(R Z3997 u107 107)⟩,⟨(R u85 Z1168 85),Z2147,Z3158,Z4093⟩⟩,⟨⟨(R u1 Z101 1),Z1539,Z2435,Z3503⟩,⟨(R u78 Z706 78),Z1732,(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨(R Z1038 u116 116),(R u37 Z1960 37),(R u121 Z2935 121),(R Z4025 u20 20)⟩,⟨Z1219,Z2261,Z3209,(R Z4120 u120 120)⟩⟩,⟨⟨(R u78 Z291 78),(R u91 Z1580 91),Z2483,Z3598⟩,⟨Z795,(R Z1787 u36 36),Z2777,Z3909⟩,⟨(R u85 Z1073 85),Z2009,(R u121 Z2978 121),Z4043⟩,⟨Z1296,Z2325,Z3263,Z4136⟩⟩,⟨⟨Z404,Z1606,(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨Z883,(R u37 Z1879 37),Z2829,(R (R Z3930 u76 76) u107 107)⟩,⟨(R u85 Z1112 85),(R u100 Z2055 100),(R Z3101 u92 92),(R Z4075 u120 120)⟩,⟨(R (R u91 Z1389 91) u92 92),Z2361,Z3317,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1458 21),(R u78 Z2368 78),Z3323⟩,⟨Z459,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u116 116),Z3663⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),Z2852,(R Z3935 u76 76)⟩,⟨(R u21 Z1132 21),(R u57 Z2076 57),(R u57 Z3106 57),Z4082⟩⟩,⟨⟨(R u65 Z65 65),(R Z1521 u14 14),Z2399,Z3443⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z3752⟩,⟨(R (R Z958 u20 20) u27 27),(R u101 Z1932 101),(R u57 Z2924 57),Z4006⟩,⟨Z1191,Z2165,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4098⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u78 Z721 78),(R u100 Z1751 100),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨(R u21 Z1045 21),(R u37 Z1972 37),(R u121 Z2940 121),(R (R Z4030 u20 20) u120 120)⟩,⟨(R Z1231 u120 120),(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4125 u107 107)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1586 91),Z2488,Z3608⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1848 100),(R Z2802 u120 120),(R Z3914 u120 120)⟩,⟨(R u21 Z1080 21),Z2025,Z2998,Z4048⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3297,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4161,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,(R u85 Z1475 85),Z2372,Z3351⟩,⟨Z473,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z3670⟩,⟨Z923,(R u101 Z1896 101),(R Z2856 u120 120),(R Z3939 u76 76)⟩,⟨(R u21 Z1143 21),(R (R Z2112 u73 73) u107 107),(R u57 Z3118 57),Z4086⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1529 78),Z2411,Z3489⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),Z2648,Z3757⟩,⟨(R u91 Z980 91),(R u101 Z1938 101),(R u57 Z2928 57),Z4015⟩,⟨Z1198,Z2169,Z3198,Z4102⟩⟩,⟨⟨(R u100 Z186 100),Z1553,Z2464,Z3545⟩,⟨(R u79 (R u75 Z756 75) 79),Z1756,Z2766,Z3898⟩,⟨(R u21 Z1052 21),(R u101 Z1986 101),(R u121 Z2944 121),Z4035⟩,⟨(R u57 Z1245 57),(R u37 Z2290 37),Z3245,(R (R Z4129 u107 107) u120 120)⟩⟩,⟨⟨Z373,(R u91 (R u79 Z1591 79) 91),(R Z2537 u81 81),Z3613⟩,⟨(R u78 Z817 78),(R u100 Z1866 100),Z2812,(R Z3920 u76 76)⟩,⟨(R u85 Z1103 85),(R Z2034 u36 36),(R u121 Z3036 121),Z4068⟩,⟨(R Z1336 u92 92),(R Z2351 u14 14),Z3306,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4165,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1500,Z2376,Z3359⟩,⟨(R Z481 u14 14),Z1647,Z2613,Z3696⟩,⟨Z927,Z1905,Z2869,Z3989⟩,⟨(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121),Z4090⟩⟩,⟨⟨(R u1 Z89 1),(R u78 Z1536 78),(R u79 Z2418 79),Z3498⟩,⟨(R u79 (R u78 Z648 78) 79),Z1712,Z2700,Z3813⟩,⟨Z1021,Z1957,(R u121 Z2932 121),(R Z4021 u20 20)⟩,⟨Z1213,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3206,Z4117⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1576 u15 15) u27 27),Z2473,Z3557⟩,⟨(R u79 Z774 79),Z1782,Z2770,Z3905⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u121 Z2975 121),(R Z4040 u107 107)⟩,⟨(R u121 Z1268 121),(R u101 Z2311 101),Z3260,Z4133⟩⟩,⟨⟨Z401,(R u91 Z1597 91),Z2551,Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1870 100) u116 116),Z2823,(R Z3926 u76 76)⟩,⟨(R u85 Z1108 85),(R u100 Z2048 100),Z3090,Z4072⟩,⟨(R Z1340 u92 92),Z2356,(R Z3314 u120 120),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,Z2387,Z3388⟩,⟨(R u78 Z504 78),Z1656,(R (R Z2619 u59 59) u179 179),Z3742⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),(R (R Z2883 u64 64) u184 184),Z3999⟩,⟨(R u85 Z1170 85),Z2154,Z3166,Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1540 78),Z2437,Z3505⟩,⟨(R u78 Z709 78),(R Z1734 u36 36),(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1961 37),(R u121 Z2936 121),(R Z4026 u20 20)⟩,⟨Z1220,(R u100 Z2263 100),Z3210,Z4121⟩⟩,⟨⟨(R u78 Z293 78),(R u79 Z1582 79),Z2484,Z3602⟩,⟨Z796,(R Z1788 u36 36),Z2778,Z3910⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,(R u121 Z2979 121),Z4044⟩,⟨Z1305,Z2329,Z3291,(R Z4137 u120 120)⟩⟩,⟨⟨Z405,Z1608,(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨Z900,(R u37 Z1882 37),Z2830,(R Z3931 u76 76)⟩,⟨Z1128,(R Z2061 u120 120),(R (R Z3102 u92 92) u116 116),Z4076⟩,⟨Z1447,(R u78 Z2362 78),Z3318,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4158,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1461 21),Z2369,Z3325⟩,⟨Z462,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u116 116),Z3665⟩,⟨Z920,(R u101 Z1892 101),(R Z2853 u120 120),(R (R Z3936 u76 76) u120 120)⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z3111 57),(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1524 u14 14),(R Z2404 u15 15),Z3446⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R Z2644 u116 116),Z3753⟩,⟨(R u91 Z967 91),(R u101 Z1933 101),(R u57 Z2925 57),(R Z4009 u120 120)⟩,⟨Z1192,Z2166,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4099⟩⟩,⟨⟨Z179,(R u78 Z1545 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u78 Z723 78),(R u100 Z1752 100),Z2753,Z3868⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u121 Z2941 121),(R Z4031 u20 20)⟩,⟨(R Z1232 u120 120),(R u37 Z2281 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4126 u107 107)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1587 79),(R u57 Z2490 57),Z3610⟩,⟨(R u79 Z811 79),(R u100 Z1849 100),(R Z2803 u120 120),Z3915⟩,⟨(R u21 Z1081 21),Z2026,(R u121 Z3026 121),Z4049⟩,⟨Z1322,Z2341,Z3300,Z4142⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4162 u120 120),Z35,Z35⟩,(R u85 Z1481 85),(R u78 Z2373 78),Z3352⟩,⟨Z474,Z1635,(R Z2593 u116 116),Z3689⟩,⟨Z924,(R u101 Z1898 101),Z2860,(R Z3981 u20 20)⟩,⟨(R u21 Z1144 21),Z2117,Z3129,Z4087⟩⟩,⟨⟨(R u65 Z70 65),Z1530,(R u79 Z2412 79),Z3491⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2649,Z3765⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4017 u20 20)⟩,⟨Z1202,Z2181,Z3199,(R Z4114 u107 107)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1557,Z2467,Z3546⟩,⟨(R u79 (R u75 Z757 75) 79),Z1758,Z2767,(R Z3900 u20 20)⟩,⟨(R u21 Z1053 21),(R u101 Z1987 101),(R u121 Z2945 121),Z4036⟩,⟨(R u57 Z1254 57),(R u37 Z2291 37),Z3246,(R Z4130 u107 107)⟩⟩,⟨⟨(R Z374 u136 136),(R u91 Z1592 91),Z2541,Z3632⟩,⟨(R u78 Z818 78),(R (R u100 Z1867 100) u116 116),Z2813,(R (R Z3922 u20 20) u76 76)⟩,⟨(R u85 Z1104 85),(R u100 Z2042 100),(R u121 (R u91 Z3038 91) 121),(R Z4069 u107 107)⟩,⟨(R Z1337 u92 92),(R Z2352 u14 14),Z3309,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4166,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1501,Z2382,Z3373⟩,⟨(R Z484 u14 14),(R Z1653 u92 92),(R (R Z2615 u59 59) u179 179),Z3697⟩,⟨Z928,(R u37 Z1906 37),Z2875,Z3990⟩,⟨(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z4091⟩⟩,⟨⟨(R u1 Z91 1),Z1537,(R u79 Z2424 79),Z3500⟩,⟨(R u78 Z702 78),Z1729,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨(R Z1036 u92 92),Z1958,(R u121 Z2933 121),(R Z4023 u20 20)⟩,⟨Z1214,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3207,Z4118⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1578 u15 15) u27 27),Z2475,Z3560⟩,⟨Z777,Z1785,Z2771,Z3907⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z2976 121),Z4041⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 Z2313 101),Z3261,Z4134⟩⟩,⟨⟨Z402,(R u91 (R u79 Z1598 79) 91),Z2557,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),Z2824,(R Z3927 u76 76)⟩,⟨(R u85 Z1109 85),(R u100 Z2050 100),(R Z3099 u116 116),Z4073⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2358,(R Z3315 u120 120),(R Z4150 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1513,Z2388,Z3412⟩,⟨Z505,(R Z1657 u92 92),Z2636,Z3746⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),(R (R Z2884 u64 64) u184 184),Z4001⟩,⟨(R u85 Z1171 85),Z2156,Z3167,(R Z4095 u120 120)⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),Z1541,Z2439,Z3506⟩,⟨(R u78 Z718 78),(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1969 37),(R u121 Z2937 121),(R Z4027 u20 20)⟩,⟨Z1222,(R u100 Z2266 100),Z3211,Z4122⟩⟩,⟨⟨(R Z296 u69 69),Z1583,Z2485,Z3603⟩,⟨Z797,(R u100 Z1797 100),Z2796,Z3911⟩,⟨Z1076,Z2019,(R u121 Z2980 121),Z4045⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3293,Z4138⟩⟩,⟨⟨(R u1 Z414 1),Z1609,(R (R Z2565 u58 58) u178 178),Z3649⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2849,(R Z3932 u76 76)⟩,⟨Z1129,Z2064,(R (R Z3103 u92 92) u116 116),Z4077⟩,⟨(R u21 Z1449 21),(R u78 Z2365 78),Z3319,(R Z4154 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
