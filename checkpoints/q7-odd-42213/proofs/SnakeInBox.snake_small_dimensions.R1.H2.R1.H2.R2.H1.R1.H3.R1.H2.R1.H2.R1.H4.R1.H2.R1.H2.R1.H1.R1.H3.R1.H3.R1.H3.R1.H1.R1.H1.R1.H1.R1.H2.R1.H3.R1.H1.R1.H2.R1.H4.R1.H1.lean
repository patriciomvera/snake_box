import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2722615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (lf 1433647) (lf 1712209) (lf 141303419347121)) (node (node (lf 7379382255801213173892) (lf 139648580960286) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 20938948660) (lf 136903762043081) (lf 141304224653501)) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2105521) (lf 1144036915530088606) (lf 3227941)) (node (lf 55528894341157) (lf 128106595147973) (lf 909419) (lf 3318163))) (node (node (node (lf 2483134469) (lf 138548129792016) (lf 2483134469) (lf 2483134469)) (lf 62125695672337) (lf 132505178579145) (lf 2007251)) (node (node (lf 927837191354310790) (lf 12080971828) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723570860085) (lf 14967087323) (lf 1153061709118554302)) (node (node (lf 119307280490633) (lf 131955623329876) (lf 119307280490633) (lf 119307280490633)) (lf 55530236715013) (lf 13134568226422340206660) (lf 3522869)) (node (lf 1368103) (lf 647245) (lf 110016824881924623630434348) (lf 3359079))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 14698602707) (lf 16443547861)) (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 12684992669) (lf 6241820749) (lf 3195139)) (node (node (lf 10478020865789331144716) (lf 136354743648356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8412634141899923931268) (lf 61029808365639) (lf 3342663)) (node (lf 792726454291169416) (lf 5436448781) (lf 62129856897103) (lf 3375473))) (node (node (node (lf 40133852209157) (lf 15771861020) (lf 40133852209157) (lf 40133852209157)) (lf 99517816152213) (lf 9002984002601856041108) (lf 8523833435)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 1564831) (lf 139103053717661) (lf 3326221)) (node (node (lf 14966579343) (lf 17047576702) (lf 14966579343) (lf 14966579343)) (lf 927851487757353094) (lf 66528037642313) (lf 3375445)) (node (lf 4094042157) (lf 1695823) (lf 62129856946257) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 11275468816) (lf 286739) (lf 286739)) (lf 4228243495) (lf 5436465169) (lf 8892402629997261095088)) (node (node (lf 42333143965709) (lf 1597475) (lf 42333143965709) (lf 42333143965709)) (lf 8254906427) (lf 119311307448473) (lf 9445872513900345131196)) (node (node (lf 17044108140551) (lf 13422608456) (lf 17044108140551) (lf 17044108140551)) (lf 581699) (lf 23623073872) (lf 3309863)) (node (lf 99517413531813) (lf 128107668906183) (lf 1958123) (lf 3473761))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (lf 16174686383) (lf 941365585509941392) (lf 2056371)) (node (node (lf 10035389090457605734408) (lf 14228455508) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 68723570810909) (lf 14967070931) (lf 141304359002361)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3326265)) (node (lf 11342766215) (lf 1794253) (lf 132507057823917) (lf 3506535))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (lf 1532083) (lf 51132995510293) (lf 2039929)) (node (node (lf 29138736029701) (lf 12080431156) (lf 29138736029701) (lf 29138736029701)) (lf 139100905971885) (lf 6241755165) (lf 3293443)) (node (node (lf 14832345243) (lf 1925222) (lf 14832345243) (lf 14832345243)) (lf 47834058006599) (lf 13208364209916567142438) (lf 3457353)) (node (lf 1044931881915941000) (lf 7315628109) (lf 69826438291535) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 139648446742556) (lf 92918464454791) (lf 92918464454791)) (lf 1098981675319574692) (lf 188022327492678) (lf 16980598971)) (node (node (lf 99516339658901) (lf 1597542) (lf 99516339658901) (lf 99516339658901)) (lf 17114325151) (lf 1135028616763703452) (lf 3227925)) (node (node (lf 1302681) (lf 138555109113976) (lf 1302681) (lf 1302681)) (lf 57729259987013) (lf 136904835899593) (lf 3490133)) (node (lf 7315234853) (lf 7449731143) (lf 62129722499121) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 5436448785) (lf 1007715)) (node (node (lf 112710479126669) (lf 15301640227) (lf 112710479126669) (lf 112710479126669)) (lf 16845873339) (lf 977398781112287384) (lf 9445872510601273245884)) (node (node (lf 47830836371463) (lf 136352864600136) (lf 47830836371463) (lf 47830836371463)) (lf 1630403) (lf 23623073872) (lf 3244331)) (node (lf 125906229469349) (lf 128106595131529) (lf 68727060930661) (lf 3309923))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 16174686381) (lf 6107603027) (lf 1126034062429536434)) (node (node (lf 1543675923) (lf 1376363) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 9224371956933029675162) (lf 17249067257)) (node (node (lf 87421711769747) (lf 131955757547606) (lf 87421711769747) (lf 87421711769747)) (lf 112713432342661) (lf 130307497435301) (lf 3309887)) (node (lf 92919941079177) (lf 1925327) (lf 139104127590605) (lf 3260781))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 33538661834789) (lf 1531270608053633044) (lf 140754200461544)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 68725718556701) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 17046683750) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56629748359175) (lf 66527500755045) (lf 3195211)) (node (lf 1433773) (lf 15906513101) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 12819259559) (lf 999917878962176198) (lf 2072701)) (node (node (lf 117110136316053) (lf 1925315) (lf 117110136316053) (lf 117110136316053)) (lf 140200551768223) (lf 122610245099679) (lf 3424537)) (node (lf 1286289) (lf 44535120437257) (lf 136905372803241) (lf 3424599)) (node (lf 12685025453) (lf 14027448519) (lf 13577312605488242360368) (lf 3539325)))) (node (node (node (node (lf 106662426886276) (lf 9664512016) (lf 106662426886276) (lf 106662426886276)) (lf 16040452263) (lf 7583965201) (lf 679987)) (node (node (lf 918828892453707908) (lf 16107044899) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845856923) (lf 1794139) (lf 210015244730430)) (node (node (lf 1677893641) (lf 125358553464916) (lf 1677893641) (lf 1677893641)) (lf 46734412161093) (lf 128658163130562) (lf 3211569)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 68727060930605) (lf 3424613))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 16712114357)) (node (node (lf 945853788618653843) (lf 16912810108) (lf 945853788618653843) (lf 945853788618653843)) (lf 139100906021021) (lf 6241869853) (lf 17249050865)) (node (node (lf 981886983818403986) (lf 15301656676) (lf 981886983818403986) (lf 981886983818403986)) (lf 125908377247941) (lf 9003056068993060733092) (lf 3227973)) (node (lf 128104447402121) (lf 1679437) (lf 9298240007368015970476) (lf 3244399))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 4094074901) (lf 121510330671253) (lf 2056315)) (node (node (lf 83418980840616371454885892) (lf 13423370312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564859) (lf 121510733455517) (lf 3383707)) (node (node (lf 1288046537603203086) (lf 16644923512) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3342667)) (node (lf 1925307) (lf 15906611405) (lf 1080995317913600174) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 10604077086) (lf 110512261111941) (lf 110512261111941)) (lf 1556646) (lf 122060220809414) (lf 1711436586065559612)) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (lf 17248542897) (lf 140202699579551) (lf 3391773)) (node (lf 319523) (lf 12101532526851584983048) (lf 1117024664621449384) (lf 3359067)) (node (lf 12684992653) (lf 16040714439) (lf 132507192107185) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 85771570872336) (lf 155653) (lf 155653)) (lf 3288719399) (lf 5436465225) (lf 132507057660081)) (node (node (lf 7379454313395251101828) (lf 1376291) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 20938948632) (lf 119311441666201) (lf 141304224522429)) (node (node (lf 7822230220957885309060) (lf 116561655005256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 140750240579760) (lf 1144036915530023070) (lf 3309861)) (node (lf 55528894275589) (lf 110514274869385) (lf 876643) (lf 3375457))) (node (node (node (lf 4630618117) (lf 139647641436176) (lf 4630618117) (lf 4630618117)) (lf 1369121227842879504) (lf 114912724066449) (lf 2007219)) (node (node (lf 1187857) (lf 1376323) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 14832853203) (lf 1153061709118423230)) (node (node (lf 14563877001) (lf 136353669906516) (lf 14563877001) (lf 14563877001)) (lf 55531042086981) (lf 13134568226422340206628) (lf 3211577)) (node (lf 1324083581831888902) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 3408231))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 1482931) (lf 14430134419) (lf 16443547829)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 16980091053) (lf 8389369941) (lf 3227907)) (node (node (lf 10478164980977407000588) (lf 138553766936676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8412670170696942895236) (lf 13208364209916567371846) (lf 3375433)) (node (lf 1044931881915957412) (lf 6241755205) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 103915996881045) (lf 9003002017000365523092) (lf 8523833403)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 2089151) (lf 139103053652125) (lf 3293455)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 963883583311200390) (lf 136905372803301) (lf 3391829)) (node (lf 7315267629) (lf 5436465223) (lf 62129856913489) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 5436448841) (lf 9445818464107209818288)) (node (node (lf 9887797121270329483268) (lf 13422362659) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254873627) (lf 136903762026649) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 13422649416) (lf 47830836387863) (lf 47830836387863)) (lf 680003) (lf 2883676) (lf 3326247)) (node (lf 95119098552453) (lf 128106595147913) (lf 1925347) (lf 3490145))) (node (node (node (lf 9463472261) (lf 11275534360) (lf 9463472261) (lf 9463472261)) (lf 11879686313) (lf 1080978823360118928) (lf 1859795)) (node (node (lf 14027202705) (lf 14362673238) (lf 14027202705) (lf 14027202705)) (lf 68723570745373) (lf 16846151899) (lf 141304359002353)) (node (node (lf 32437673631771) (lf 14362132566) (lf 32437673631771) (lf 32437673631771)) (lf 97926681115943859833552900) (lf 130307497681093) (lf 3178813)) (node (lf 11745419399) (lf 1925325) (lf 139104396091597) (lf 3539303))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 1466515) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 46730922074117) (lf 12080472116) (lf 46730922074117) (lf 46730922074117)) (lf 139100905971869) (lf 8389369885) (lf 3326211)) (node (node (lf 14832345237) (lf 16107044966) (lf 14832345237) (lf 14832345237)) (lf 56630151028807) (lf 13208364209366475784230) (lf 3490121)) (node (lf 368675) (lf 7315496973) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 110510650499207) (lf 11275583518) (lf 110510650499207) (lf 110510650499207)) (lf 1098981675319574676) (lf 188022327492630) (lf 17114816731)) (node (node (lf 117108525703317) (lf 876611) (lf 117108525703317) (lf 117108525703317)) (lf 140200551866527) (lf 1135028616763637916) (lf 3277077)) (node (node (lf 1302673) (lf 139654620758136) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 136904835899561) (lf 3539285)) (node (lf 7315365933) (lf 5302181903) (lf 13577312605488510992464) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 7583965257) (lf 1007699)) (node (node (lf 95118293049477) (lf 835619) (lf 95118293049477) (lf 95118293049477)) (lf 12819325083) (lf 1117012018962530456) (lf 2089087)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 1728707) (lf 1859683) (lf 3309867)) (node (lf 125905424130181) (lf 119311039013001) (lf 62129722662989) (lf 3342691))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 5704933395) (lf 16980582645)) (node (node (lf 1812111379) (lf 1925288) (lf 1812111379) (lf 1812111379)) (lf 16980091067) (lf 1810525) (lf 17249067249)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 125908377215173) (lf 9003074085041039229124) (lf 3350935)) (node (lf 128104447402149) (lf 1794243) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 33538661834773) (lf 12544200348022960848916) (lf 140754200461528)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705567) (lf 68725718491165) (lf 3482023)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 56630687948871) (lf 57731273498697) (lf 3244363)) (node (lf 1532077) (lf 14832738501) (lf 140203907735759) (lf 3375481))) (node (node (node (lf 92918464454789) (lf 117658348077086) (lf 92918464454789) (lf 92918464454789)) (lf 12752142502) (lf 122060287959250) (lf 68726792364093)) (node (node (lf 99516339626117) (lf 16107044931) (lf 99516339626117) (lf 99516339626117)) (lf 1564861) (lf 140202699612319) (lf 3473689)) (node (lf 1253521) (lf 57729796874249) (lf 132506789159081) (lf 3473751)) (node (lf 15906250925) (lf 14966989007) (lf 13577312604388730732592) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 101553901283135817486237712) (lf 1666398938913718322)) (node (node (lf 43432789811215) (lf 16643981347) (lf 43432789811215) (lf 43432789811215)) (lf 9224227824150620029082) (lf 6241869907) (lf 210015244632126)) (node (node (lf 1261021641035644936) (lf 14227914836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 55530505183301) (lf 1876069) (lf 3391797)) (node (lf 810742502202318980) (lf 8560262138234951729288) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 13221798021) (lf 10201382936) (lf 13221798021) (lf 13221798021)) (lf 16174686353) (lf 14430150867) (lf 16980549861)) (node (node (lf 1220629) (lf 17047027838) (lf 1220629) (lf 1220629)) (lf 12685058221) (lf 68725718605909) (lf 17249018097)) (node (node (lf 981886983952621714) (lf 15301697636) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747289221) (lf 9003074083391570215076) (lf 3342661)) (node (lf 97318121808009) (lf 5436448837) (lf 9298226494919463764140) (lf 3285391))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 3557072917) (lf 9003002018649834406084) (lf 8523849851)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 12819325087) (lf 139103053766813) (lf 3227913)) (node (node (lf 1288063580369010710) (lf 16912449643) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 118211393167559) (lf 66528037642341) (lf 3359055)) (node (lf 128655344124076) (lf 14832738445) (lf 1144045712696787118) (lf 3473785))) (node (node (node (lf 92919001391241) (lf 131951999451166) (lf 92919001391241) (lf 92919001391241)) (lf 12752142502) (lf 119311441764553) (lf 14020088513050138345532)) (node (node (lf 6641530511650192507012) (lf 16912449603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2105535) (lf 140202699514015) (lf 3522845)) (node (lf 417827) (lf 12101532530700077023240) (lf 1080992018976014504) (lf 3391835)) (node (lf 15906349229) (lf 13893165199) (lf 132507192074449) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 86871082516496) (lf 286725) (lf 286725)) (lf 4228259887) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 1155085) (lf 12080021539) (lf 1155085) (lf 1155085)) (lf 171531867422744) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 17044108140563) (lf 117661166649416) (lf 17044108140563) (lf 17044108140563)) (lf 1597507) (lf 1144036915261587614) (lf 3211559)) (node (lf 10773132750418740527108) (lf 119311039013063) (lf 1007723) (lf 3408225))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (lf 1369155862660497452) (lf 132505178579089) (lf 2056419)) (node (node (lf 44531361898505) (lf 1597608) (lf 44531361898505) (lf 44531361898505)) (lf 33538661785629) (lf 16846135515) (lf 1153061708313116862)) (node (node (lf 118757524668552) (lf 138552693194836) (lf 118757524668552) (lf 118757524668552)) (lf 55531042021381) (lf 13134550210374361710628) (lf 3227961)) (node (lf 11745435815) (lf 1695949) (lf 139104396091621) (lf 3424615))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 14698569875) (lf 16443416757)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 16980091037) (lf 6241820701) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 139653278580836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8412670172895966150788) (lf 13208364209916567371814) (lf 3408201)) (node (lf 1044928033423917192) (lf 7315497029) (lf 69826572574799) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 136349911810076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 134702322458773) (lf 9003002018649834291348) (lf 17114833147)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 12819226783) (lf 1135028616763703500) (lf 3522833)) (node (node (lf 999903581552459918) (lf 138554572243056) (lf 999903581552459918) (lf 999903581552459918)) (lf 1646665) (lf 132506789388489) (lf 3424597)) (node (lf 4094009381) (lf 7449747535) (lf 62129722695761) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 112709673787525) (lf 14227767331) (lf 112709673787525) (lf 112709673787525)) (lf 12819341499) (lf 136903761928345) (lf 9445872513899808129212)) (node (node (lf 47830433718279) (lf 15772221512) (lf 47830433718279) (lf 47830433718279)) (lf 811075) (lf 23623073872) (lf 3162411)) (node (lf 125905692598437) (lf 114912455598217) (lf 2056427) (lf 3514795))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 1728595) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 15302197348) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11658617006051033448476) (lf 14967070875) (lf 17249067261)) (node (node (lf 50029859676187) (lf 14362173526) (lf 50029859676187) (lf 50029859676187)) (lf 117111747322053) (lf 125909316706469) (lf 3211583)) (node (lf 95668787273862) (lf 1695939) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 4764917767) (lf 11275567132) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 46732801155093) (lf 15772057652) (lf 46732801155093) (lf 46732801155093)) (lf 139100905906333) (lf 68725718556749) (lf 3350935)) (node (node (lf 14832345229) (lf 16643981414) (lf 14832345229) (lf 14832345229)) (lf 56630687899719) (lf 1908841) (lf 3539273)) (node (lf 876591) (lf 14027432133) (lf 110620845065368920025317422) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 98966650126366) (lf 92919001325703) (lf 92919001325703)) (lf 1098977826827436180) (lf 1540278906820018198) (lf 17114816699)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 17114325167) (lf 1135028616360984732) (lf 3375385)) (node (node (lf 10537345169) (lf 139654889193596) (lf 10537345169) (lf 10537345169)) (lf 57729796874311) (lf 128108474212521) (lf 3359063)) (node (lf 7315234829) (lf 7449731087) (lf 13577312605488510992432) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 5436416017) (lf 1007667)) (node (node (lf 774704907479523460) (lf 876579) (lf 774704907479523460) (lf 774704907479523460)) (lf 16845889723) (lf 1117012018962432152) (lf 210015244730478)) (node (node (lf 1677910037) (lf 139651399532616) (lf 1677910037) (lf 1677910037)) (lf 1859779) (lf 6913040483) (lf 3326251)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 11879653521) (lf 6107619411) (lf 16712114405)) (node (node (lf 12013707411) (lf 16107503728) (lf 12013707411) (lf 12013707411)) (lf 103916399665309) (lf 6241869909) (lf 141304224751857)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 117111478853765) (lf 9003074085041039229092) (lf 3547567)) (node (lf 97318121824393) (lf 1925339) (lf 139104127393965) (lf 3342701))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 29140480991253) (lf 1531274456545656852) (lf 136905574121688)) (node (node (lf 83417800140907063963435012) (lf 139650057355316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216607263) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 34636696870935) (lf 16108052592) (lf 34636696870935) (lf 34636696870935)) (lf 56630687883271) (lf 66528037642343) (lf 3260747)) (node (lf 1532079) (lf 15906480325) (lf 140203907735727) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 125354929586206) (lf 92919001325701) (lf 92919001325701)) (lf 1556658) (lf 118761685926086) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 16107724912) (lf 117108525670533) (lf 117108525670533)) (lf 17248542909) (lf 140202699579599) (lf 3522841)) (node (lf 86871888822416) (lf 12101532530700077023300) (lf 136904835670185) (lf 3490135)) (node (lf 12684992677) (lf 16040730831) (lf 132507192107241) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 132505178595529) (lf 2056437)) (node (node (lf 9961593105863934074886) (lf 16912449571) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1548349) (lf 8255135771) (lf 141304358756543)) (node (node (lf 10268876937) (lf 14227955796) (lf 10268876937) (lf 10268876937)) (lf 55531042054213) (lf 59930430971973) (lf 3424565)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 68726792429613) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 14698586323) (lf 16980549845)) (node (node (lf 29138736029715) (lf 12080144436) (lf 29138736029715) (lf 29138736029715)) (lf 12685058205) (lf 51133398294557) (lf 3162371)) (node (node (lf 1286173) (lf 15772450916) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 9003074085041038983332) (lf 3211591)) (node (lf 128104984289445) (lf 6241787981) (lf 1957999) (lf 3309935))) (node (node (node (lf 40133852209159) (lf 10469818396) (lf 40133852209159) (lf 40133852209159)) (lf 33538661720085) (lf 8117540287063797563540) (lf 8389615707)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 17114325179) (lf 139103053717709) (lf 3326217)) (node (node (lf 1288063580369010702) (lf 16913358972) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 118210990497927) (lf 62129454227529) (lf 3178833)) (node (lf 1417261) (lf 15906480269) (lf 1974385) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 136350046027806) (lf 110512261177481) (lf 110512261177481)) (lf 8120606745) (lf 136903762043093) (lf 1711436585126035516)) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548465) (lf 1144036915530088654) (lf 3522847)) (node (lf 811043) (lf 12101532530700077006856) (lf 1925227) (lf 3440987)) (node (lf 15906218125) (lf 16040845519) (lf 141303419347177) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 7449485359) (lf 7583965263) (lf 9445818464107210014896)) (node (node (lf 24740957921293) (lf 548899) (lf 24740957921293) (lf 24740957921293)) (lf 4228358203) (lf 136903762026697) (lf 9445872513900345131228)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 565315) (lf 23623073872) (lf 3227943)) (node (lf 10773348923200854310916) (lf 114912455614601) (lf 1941739) (lf 3440993))) (node (node (node (lf 4630683653) (lf 86871619387416) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 132505178546321) (lf 2056403)) (node (node (lf 10035389090457605750796) (lf 13423149128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 68723570810925) (lf 14832853147) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 97926090784102505085681668) (lf 13134568224772871192612) (lf 3309881)) (node (lf 96218610196615) (lf 1679555) (lf 132507057823949) (lf 3457383))) (node (node (node (lf 2617368583) (lf 139648178307096) (lf 2617368583) (lf 2617368583)) (lf 12148170899) (lf 1744981) (lf 9298276040562678857908)) (node (node (lf 46731190542357) (lf 125356405981236) (lf 46731190542357) (lf 46731190542357)) (lf 103915996946589) (lf 8389369933) (lf 3260675)) (node (node (lf 10478164998020038557708) (lf 876646) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1630279) (lf 13208337187768711561254) (lf 3424585)) (node (lf 1044931881915957384) (lf 5167947789) (lf 69826572574767) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 138548935098396) (lf 84122371432583) (lf 84122371432583)) (lf 846776247694688404) (lf 1761367) (lf 16980599003)) (node (node (lf 86321931657349) (lf 835651) (lf 86321931657349) (lf 86321931657349)) (lf 17114325167) (lf 995415378645057692) (lf 3178773)) (node (node (lf 1302685) (lf 139654083887216) (lf 1302685) (lf 1302685)) (lf 44535120453701) (lf 132506789388457) (lf 3473749)) (node (lf 3020201997) (lf 5436465167) (lf 62129722695729) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 7583965261) (lf 9445818463007429755056)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 12685107379) (lf 1117012018962530504) (lf 9335178535360133824700)) (node (node (lf 47830836371475) (lf 131954818023496) (lf 47830836371475) (lf 47830836371475)) (lf 1614019) (lf 2883664) (lf 3195179)) (node (lf 99517145063557) (lf 119310502109321) (lf 1941613) (lf 3539297))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 5839167571) (lf 1728691)) (node (node (lf 1204243) (lf 1376358) (lf 1204243) (lf 1204243)) (lf 12685107381) (lf 16846119067) (lf 141304358969585)) (node (node (lf 10404369013426501148690) (lf 15772336214) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125907840344261) (lf 130307766132901) (lf 3244351)) (node (lf 97318121824421) (lf 1794255) (lf 132507057627309) (lf 3244397))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 4094074931) (lf 1531274456545771540) (lf 1153058410180968664)) (node (node (lf 46731190509573) (lf 131953475846196) (lf 46731190509573) (lf 46731190509573)) (lf 9298010295745849426076) (lf 51132995575837) (lf 3416479)) (node (node (lf 121506572181645) (lf 16912449638) (lf 121506572181645) (lf 121506572181645)) (lf 47833655336967) (lf 62129454243941) (lf 3162443)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 110621361578709332567638062) (lf 3506547))) (node (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675319459988) (lf 188022327394326) (lf 9372081034554964132026)) (node (node (lf 117108257235077) (lf 1597547) (lf 117108257235077) (lf 117108257235077)) (lf 17114325151) (lf 140202699612375) (lf 3408153)) (node (lf 1286297) (lf 57729796874309) (lf 136905372803273) (lf 3408215)) (node (lf 11879686309) (lf 12322920481182758518798) (lf 13577312605488510795824) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 62127843385361) (lf 811091)) (node (node (lf 918820095555379332) (lf 1925155) (lf 918820095555379332) (lf 918820095555379332)) (lf 12550824091) (lf 1117012018828214424) (lf 1720444884832075838)) (node (node (lf 1677910025) (lf 117661971955796) (lf 1677910025) (lf 1677910025)) (lf 1613893) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 68727060930637) (lf 3391845))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 16174686377) (lf 5839151123) (lf 16712114389)) (node (node (lf 14161191059) (lf 16644374648) (lf 14161191059) (lf 14161191059)) (lf 139100906021045) (lf 8389369947) (lf 17249050873)) (node (node (lf 981886983952629915) (lf 139652339056726) (lf 981886983952629915) (lf 981886983952629915)) (lf 125907571875973) (lf 8707908163813707907236) (lf 3178821)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 3211631))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 4094074917) (lf 121510599237781) (lf 140754200363224)) (node (node (lf 83418980732527781374738436) (lf 13422362691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1432179320012783646) (lf 139103053766869) (lf 3547567)) (node (node (lf 34636696870927) (lf 16643981419) (lf 34636696870927) (lf 34636696870927)) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3293515)) (node (lf 1925295) (lf 13758931085) (lf 132507191861423) (lf 3424633))) (node (node (node (lf 110511187370117) (lf 10604036126) (lf 110511187370117) (lf 110511187370117)) (lf 1458342) (lf 122060287959238) (lf 1711436586065690684)) (node (node (lf 117110136348821) (lf 16643981379) (lf 117110136348821) (lf 117110136348821)) (lf 1564849) (lf 122609976598687) (lf 3277083)) (node (lf 303139) (lf 12101424440460528091144) (lf 1117024664621449416) (lf 3539287)) (node (lf 15906218149) (lf 14966972615) (lf 132507192107217) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 132505178595473) (lf 2007267)) (node (node (lf 96216999387271) (lf 17046683683) (lf 96216999387271) (lf 96216999387271)) (lf 33539064504349) (lf 12765696388745191374874) (lf 1153061709118554334)) (node (node (lf 14563877013) (lf 15772319828) (lf 14563877013) (lf 14563877013)) (lf 46734143692805) (lf 59930162274341) (lf 3506485)) (node (lf 1026919682631049348) (lf 8560262142083443753096) (lf 110016382146554406048989228) (lf 3539301))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 14295916691) (lf 16980549813)) (node (node (lf 46730922074131) (lf 13087703092) (lf 46730922074131) (lf 46730922074131)) (lf 16980091061) (lf 68725718605853) (lf 3187075)) (node (node (lf 33537051025429) (lf 131956697071716) (lf 33537051025429) (lf 33537051025429)) (lf 7822338331541218279556) (lf 61029942616135) (lf 3227975)) (node (lf 128104447385737) (lf 7315529805) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 10469859356) (lf 13745036271621) (lf 13745036271621)) (lf 11363464594523139899412) (lf 9003002018649834406036) (lf 8389615675)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 1564847) (lf 121510330736797) (lf 3178765)) (node (node (lf 1288063580368977934) (lf 17046683755) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 118211393151111) (lf 66527500738633) (lf 3277139)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 62129856946281) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 138549069316126) (lf 110512261243017) (lf 110512261243017)) (lf 20938391576) (lf 119311441764505) (lf 141304224653533)) (node (node (lf 7822230220957885309074) (lf 17046683715) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 2105533) (lf 1004422578034032798) (lf 3178789)) (node (lf 1351717) (lf 119310502125765) (lf 893035) (lf 3277149)) (node (lf 8707709976289488437388) (lf 16040714383) (lf 132507057856689) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a24b7c34d08d1 0x1f643c3497186a6 0x188c13746f18de2 0x90c13a426784ce) (w 0x3cc0c7826692e7 0x25de32d869892eb 0x112a4bcc42f08d5 0x1fac3b386750c26)) (q (w 0x1e643cd86d10da6 0x164418e855d0a52 0xb7417381da92f7 0x25f6309869885bb) (w 0x1f0c4bfc7e90f2d 0x1a4430e868c9303 0x1a4615e826a8d1b 0x1db24c1c4f508e1))) (q (q (w 0x261e3a189858fea 0x1e144c4c7e90fcd 0x142c4c6c6751317 0x26462cd84c7131f) (w 0x1a844c9c21904f5 0x187c29e499585da 0x16fc34b45378a6e 0x265e313869e8a7b)) (q (w 0x117c2d280390681 0x18f4333868708b6 0x18642354999887a 0x1194310845c9337) (w 0x18f4332868688bb 0x2676217844e88cb 0x1f944cfc7f50fe5 0x3e419a84609343)))) (q (q (q (w 0x19d44c487c29347 0x92409c49a58bd6 0x42c23749a78496 0x234c2d288c69353) (w 0x169448c49ab919e 0x25a24d6c921124a 0x76a4d7c6390c7e 0x150a172c2db05ca)) (q (w 0x121c46149b18a2a 0x240a4d9c8d11182 0x248a4dac48b091a 0x26de4da89110912) (w 0x210c41984871069 0x1fa437c49b9936e 0x1fd43e946f98f0a 0x1ab434549bb8fe6))) (q (q (w 0x3c422f49bd8cca 0x1db43fa8760937f 0x1b643e5861a9383 0x1ac435b896c8f97) (w 0x27163f187509387 0x26f23d8c7bb0f61 0x1e0a4e3c2bf0c7e 0x272e3f989c98fea)) (q (w 0x270422849cd8a1e 0x193a4e7c42f08d2 0x1aa432749d18c66 0x27563c2850c93a7) (w 0x1e0c28749d78d9e 0x276e2aa85f093b3 0x277636a878b0a1d 0x270c4b486ad12d5))))) (q (q (q (q (w 0x1e9c3e3877293bf 0x278e177827893c3 0x14924f2c5750cad 0xbbc13a49e78c2e) (w 0x27ae3f4876293d3 0x142422689ed8f0a 0x1694299444d885e 0x27c62b6853293df)) (q (w 0x14244e4c9c90ed9 0x275e4eb876293e7 0x1e2a4fac9c908d1 0xa2c097478b8f1a) (w 0x196c34a412f893a 0x12763ec87648517 0x11a43b2c6130d29 0x27e64eb845493ef))) (q (q (w 0x1a224fdc32d08b5 0xd7423b49fd8cca 0x26fe32289be93ff 0x6240c8893d03b5) (w 0x280e0b788489403 0x215a502c18903b5 0x76a503c84f01e2 0x12344684a098456)) (q (w 0xcb422e4a0b9182 0x240c07888c0941b 0x28463fa87c0941f 0x284e31c863311a5) (w 0x284c50ac5750ca9 0x23440788922942f 0x286e2d2868c9433 0x287631186290d11)))) (q (q (q (w 0x287e319863d1245 0x288631f863d1185 0x288e46780f11241 0xe8c38987810ead) (w 0x18cc4684a25839e 0x6a413b4a278c7e 0x394123826a9453 0xfac1f689f69457)) (q (w 0x27de11b830287d7 0x97a516c35d0031 0xafc3454a2f8c2a 0x1b3438a4a318c7e) (w 0x5bc42b4715839e 0x195431084749467 0xb8c13a4a3586ba 0x28e60d48278946f))) (q (q (w 0x92c13a4a3b85c2 0xb2c31f868a947b 0x29062d681da947f 0x230a521c66903b5) (w 0x281e50380e901d6 0x117a522c5bf0d35 0x9aa523c4e10c7a 0xf341ce4a498486)) (q (w 0x7bc0ed4a4b8736 0x1c6e3f4871a949b 0x1a2a47cc8f90031 0x16ac3464a4f8c42) (w 0x12344994a5189c6 0x12144824a538906 0x1d9a529ca531222 0x11d252ac79b0f8e)))))) (q (q (q (q (q (w 0x38c22e4a5786ba 0x20e252cc32d09be 0x140a52dc8410ab6 0xb2c1354a5d895a) (w 0x297e0d282788597 0x1942530c78d0ed1 0x130c4224a638d52 0x28b61888a2c94cb)) (q (w 0x1a32533c2370391 0x1f643eb4a698b1e 0x29b64f587d494d7 0x1e543d0c7f50f41) (w 0x29c6330869894df 0x12c2539c62f04ed 0xbec13a4a758cce 0x1c4e38981ce94ef))) (q (q (w 0x1f6a508ca110fe5 0xfe42ed46d38da6 0x29ee311868694f3 0x12c622281330961) (w 0x72253eca6d0c95 0x183a53fc22b0312 0x11aa540c5ad045e 0x1b643b687f312fa)) (q (w 0x51a541c7830fe7 0x7dc3034a858996 0xb2a543c5730392 0x71a165c2430c7e) (w 0x1faa544c573046e 0x132c33c4a8b8fb2 0x2a3e31b8654951b 0x19e2548c7c30be5)))) (q (q (q (w 0x1ac44934a938966 0x2a5e05d8124952b 0x14e254cc3d50b71 0x121c32a4a9b8666) (w 0x27143db4a9d8c6e 0x1dc24e2c5cd0746 0x11a43fc8a9f8fb2 0x1d1e3ec87469543)) (q (w 0x2a961bd8aa38f0e 0x199434f4aa78a1e 0x2aae3e886c29553 0x14cc29c81f70b71) (w 0x7cc0fb81c8955b 0xb240ed4aaf8b72 0x2aac3a942b7856e 0x141a555c3a30016))) (q (q (w 0x1f9c33c498d931a 0x262c33c4ab18d9e 0x9b255ac5111567 0x1f443a94a05940a) (w 0x2ae63088522956f 0x1d1255dc24304d9 0xdd455ec7630fd2 0x2b062d88532957f)) (q (w 0xae615c82cd03b5 0x1b2a561c9cb0d31 0x91c05c46cb8d9a 0x1b7c3f0874e8d9b) (w 0x180454c46df8746 0x14d40e4853903e6 0x185c29046018322 0x1d8c3cb844b1533))))) (q (q (q (q (w 0x1e2c28347978d9e 0x1dd2563c7fd158b 0x9240ed4ac98f1a 0x2b3607982ca9597) (w 0x113a567c65b0ce9 0x1942568c4c501a2 0x196c33c4ad38c72 0x2b5e4c5851095ab)) (q (w 0x142a56cc6330ca1 0x27b428549f593ea 0x2b76209851095b7 0x1812559cab30a15) (w 0x142a302c60d03e6 0x11f43274adf9392 0x19b40ed464f8c6e 0x181630281da8cdb))) (q (q (w 0x1bd23a5c78d0e95 0x106428746f58dae 0x2b8e18e844a95c3 0x1faa572c0c7109d) (w 0x184c2274ae7893a 0x1fac3b48ae98cf2 0x1c7438f86d10daa 0x1b14361800a8da3)) (q (w 0x113c4e084688d87 0x84418146c5885e 0x18d4328471d842e 0x18341e885ba8e3f) (w 0x10043064aeb8c0e 0x241c2c8890e95db 0x230418e88c695df 0x2bce38a87be95e3)))) (q (q (q (w 0x9a257ac3c50ce9 0xa543184af78486 0x164435d88ce95f3 0x1aec45a4afb918e) (w 0x1a5a57ec8ad0b22 0x1b5c3904aff85a2 0x1c860ca8af68daf 0xdd2580caa30a21)) (q (w 0x1c440e74b038826 0x2c16573844e8e23 0x184c33a4b078cea 0x1d843f2844f1613) (w 0x2c3630885209617 0x76a3a9c7530745 0xaf45244b0f855e 0xb1c15a81da9623))) (q (q (w 0x18a41488a04856b 0x184c33c42918b1a 0x1b3c3b187e70896 0x28163e387c4858f) (w 0x14442f98b138f12 0x2c5e5518374962b 0xc742ae8b198a22 0x25fc3a24b1b8826)) (q (w 0x2c7e01b826a963b 0x1942590c1f504d5 0x1adc3284b238d6a 0x1f1c3a44b258c66) (w 0x2b92379c6f30e93 0x10644084ae5819a 0x16cc29a4b278826 0x2cae260844a9653))))))) (q (q (q (q (q (q (w 0x1af635f86bd0015 0x1afe3678763089d 0x142a596c4c5089d 0xb8c3504b2f898a) (w 0x2cce16889729663 0x11b2336c58d0cd9 0x113c3b086d90eda 0x2cd6124829a8db3)) (q (w 0x11a259bc6650d41 0xcf429c4b39885e 0x1b5636a87ee9677 0x164436787e70ce9) (w 0x1f9e17786a68d9f 0x143a59ec62304e9 0x21ba59fc46f1392 0x132c5804b418216))) (q (q (w 0x38c09880b89687 0x1952098c43f0496 0x13143624b4588fa 0x122c5474b4781a2) (w 0x2d264eb8ad0951f 0x195a5a5c42f098a 0x1b4412f4b4d891a 0x2d461548ab2969f)) (q (w 0x2bca5a9c5910ce9 0x83c30d85cd02fa 0x1784150825307ca 0x1a544bb857f03d6) (w 0x1f3c33a86790a0e 0x1e343f287830ff2 0x1dc43ba87f50fb2 0x10bc59c86c50eda)))) (q (q (q (w 0x11ca3b8c4c30cb6 0xa5c31847758876 0xa9c33b42978532 0x18d432a478d8b32) (w 0x2bce31084728f9f 0x2d4a5aac6390ca9 0xaec5874b578fde 0x1a5450885ec961f)) (q (w 0x18341e8860696b3 0x2d1631b8b4496b7 0x11b45aec6170a85 0x2d86268899c96bf) (w 0xdea5b1c6390ca5 0x16fc34a4b65882e 0x2da6268844e96cf 0x4ae095812d1449))) (q (q (w 0x2dae34a8a110be1 0x9ca5b6c7d90ff1 0x2a2c3cc4b6f8c46 0x2bda5b9c67716e3) (w 0x2dd61218b1f963e 0x11425bbc44308e9 0x113a5bcc31d13ce 0x2c3a5bdc9791382)) (q (w 0x21fa5bec2bf12ba 0x1d842274b7f8216 0x2b943b684d10fea 0x18dc461842f12f2) (w 0xb040ed476d909e 0x2c1433c42b18562 0x9140ce8268960b 0x1bcc08d4b8183a6))))) (q (q (q (q (w 0x1fa43d146f386f6 0x2e1602c82769707 0x28925c3c17f04cd 0x151a5c4c5c90b96) (w 0xec0ce4b8b8c2e 0x2e3e10b81ac971b 0x2e463178a7304ea 0x9dc13a8b85171d)) (q (w 0xd3436c4b8f88ea 0x18442a146d9885e 0x114c573867a9727 0x1e663ec8798972b) (w 0x5125cbca550a41 0x163c3444b99825a 0x2db65b687a49737 0x1e9a5b5c65b16d5))) (q (q (w 0x2e0c3b147a78f8e 0x10bc57884508ec7 0x164433b4b8386ca 0x2e7e4e0844a973b) (w 0x1e6a5d0c1a104ed 0x12cc22e479b8f8e 0x1a2c314826a8f8f 0x114425980bb1747)) (q (w 0x2e6c2944ba58896 0x9bc135817f0c52 0x1f5e54587d684df 0x196c545c64b0cf2) (w 0x2e9e4c287d29737 0x2ea61a6864b08de 0x11aa5d5c9bb0c95 0x10bc5d6c64b174e)))) (q (q (q (w 0x2ec616c81da975f 0x9ca5d9c317072d 0x2eac4bb4bb585c6 0xb40178266976f) (w 0x2eee05d8b869773 0x29b63258a6d089d 0x246a5dec5a50d11 0x24aa5dfc9210b7e)) (q (w 0x243a5e0c91b085e 0x29325e1c931069a 0x2e9c3254a4d8426 0x2f160788460974f) (w 0x2f1e30f862d04d1 0x2625e4c41706f9 0x1b2c0054bcb87ba 0x51c043812a8d97))) (q (q (w 0x1f5c3254bcd828a 0x2cc630e8b308faf 0x15225e7c7a30a89 0x134433c4bd1869a) (w 0x2f562de86a097a7 0x9da4cac6651329 0x2f5e1218973042e 0x15125ecc66903b6)) (q (w 0x29f45b44bdb8a2a 0x1b4c3254bdd885e 0x2c8413646d38f8a 0x2c863ea864a8f8b) (w 0x6845efc2d104f1 0x2e1a5f1c69b17c3 0x14542a34b87853a 0x1a225f3c34d17cb)))))) (q (q (q (q (q (w 0x1a3a5f4c58f0cb2 0x25ca5f5c58f0cb2 0x265415b4bed85c6 0x19b435049958486) (w 0x1184199819c97df 0x2dc3184bf184da 0x2fd65b6869a97e7 0x20023d2c7d90f49)) (q (w 0xacc0ed47d9882e 0x3445b44bf78586 0x7440ea82ce97f3 0x2fee31486a0859f) (w 0x11825bdc42f16f5 0xb8413c4bfd8062 0x1da436a867c97ff 0x1bf639a86fc8dab))) (q (q (w 0x1a9435185d50cd9 0xe8c55b87388ed3 0x27a2600c329156f 0x189429d4c038486) (w 0x76c17586a2980b 0xc744a142eb8cda 0x16343374c079226 0x176e2c485da8cdf)) (q (w 0x17621b1c31106c5 0xc441b045d98b12 0x146618a851886c3 0xcfa1a2c30f0689) (w 0xc3c1a0433f861e 0xd0e18783428683 0x16e22dbc5870b6d 0x161c2dd45b98b0e)))) (q (q (q (w 0x29e62c48a788b77 0x2aea604c63915ed 0x3a43484abb8c72 0x168e2bf85a28d23) (w 0x167a2d0c57f0b41 0x5e40d1459f8afe 0x10e618584388347 0xca2195c3070655)) (q (w 0xc241ab4329860e 0xd66184835886af 0x173a0c2c1770309 0xc1c19345cf8b02) (w 0x17462c085d0864f 0x145a2e6c5810b99 0x5dc0c345178b06 0x2a6e3208a9a830f))) (q (q (w 0x2cea594c63b1651 0x19145e24b3b8c82 0x2f9e2a98be6978b 0x2a1a51ac4811469) (w 0x18741484a87845e 0x2abe2c38aae8523 0x2d424ccc3b31331 0x16045c44b518996)) (q (w 0x180631c86009713 0x2e923b6c6390ed9 0x18fc1374ba58c7e 0x1b26364800a84df) (w 0x2a360c6c10015 0x1c340e7400b8d8e 0x73e38781ce8d8f 0xe8a386c74f0745))))) (q (q (q (q (w 0x1d541d1470f8ea2 0x1d463ab83a28e9f 0xfba1d1c7590745 0x1d7c21c43ef8eb6) (w 0x1d563bc849e8873 0x127a3abc77b093d 0x1e4c28b449f8efa 0x145e3c885168eb3)) (q (w 0xfba30dc7cd0c35 0x1fd43aa43ef8fea 0x1d5e3f487568eab 0x1bea30dc7e90c35) (w 0x1cd437246fb8e6a 0x1b1e3f086c68dcb 0x1b02386c7e10e19 0x1f8c0e746c18fc6))) (q (q (w 0x1c3e3f1870e839f 0x1ba236dc7d10db5 0x1f4438046e98fa2 0x1c1e3e887068e03) (w 0x1ce2392c7d10e49 0x1f4439f47358fa2 0x2e3dd800a8e73 0x1b8a39fc7bb0e9d)) (q (w 0x1e0436446e38f02 0x1d3e3c087508d93 0x1b72385c7330e15 0x1ccc37046dd8e66) (w 0x1ca639987288dc3 0x62399c8f10031 0xc4c00c43ad875a 0xc3e18780188627)))) (q (q (q (w 0x623a8c8890031 0xc1400c475b91de 0xc461888018860b 0x6218ac3150031) (w 0xecc00c43a7874e 0x1d7e45280188767 0x623bcc8e50031 0x237400c477b91b2)) (q (w 0x1e0647e80188efb 0x623c8c9010031 0x238400c479391ea 0x1f3647480188f77) (w 0x623e8c8310031 0x203c00c47e1917e 0x6642980188fc7 0xeda00bc017076d))) (q (q (w 0x541db40118022 0xede31c8b74802b 0x145a3acc17d0eb1 0xea44cc451782fa) (w 0x1fd62ac8ba88fd3 0x284a300c56b0c01 0xbc0ce476d8eda 0x23e2407c26d0f8a)) (q (w 0x25640088015002e 0x214e4bf85229063 0x22262df8be317b5 0x16dc452c1fb0d15) (w 0x644123826c917f 0x237616e827491b3 0x238606f80ef0ebd 0x2396460834d1191)))))))) (q (q (q (q (q (q (q (w 0x11bc21b834f0d85 0x16fc46448e988d6 0xc7448a48ef919e 0x63c13648f1928a) (w 0x157c2a8890891eb 0x15442ad894a91fb 0x29cc0d483129203 0x22fe45f86869333)) (q (w 0x148a5bac45b07aa 0xc5c2314ba98f36 0x91401b826897c7 0x1cdc1934b819702) (w 0x148c30886749817 0x2aaa606c97f1312 0x1152555c4330862 0x104c1be4c0f818e))) (q (q (w 0x131406389f89823 0x3056580837c9827 0x185c133817f0a49 0x25fc22a844b0176) (w 0x7cc5214c1793d6 0x194a521c68d0d16 0x1a8a60cc63708fa 0x7dc0ce4c1b8cca)) (q (w 0x18a4134826b006e 0x9aa60ec68d0d16 0xe8a5c0c2451702 0x1df260fc407081e) (w 0x164c2f54c2181c2 0x309631384749847 0x309e12384430171 0x30a63a787b30b45)))) (q (q (q (w 0x142a615cc1f0a1d 0x12d45388c2d9396 0x30c61708274985f 0x30d643e8c338486) (w 0x142a61bc4b50895 0x12cc5344c39896a 0xb84171888094d3 0x30f61ec85b69877)) (q (w 0x27ac4cf897d089d 0x30fe28587850f06 0xff4620c4ef1061 0x1a2a621cb371836) (w 0x30e46154c458cd2 0x13e41748c1a9857 0x12e42854c478d5a 0x2661eb80989893))) (q (q (w 0xd02625c5bf17b5 0x3dc22f4c4d8076 0x31461ec868a989f 0x27ea4c1c35b1305) (w 0x16fc2a149fb89ba 0x2fac34a4c538a2a 0x543c84beb8bd6 0x306a62ac9610022)) (q (w 0x103c2884c578d5a 0x316e169869898b3 0x31762bf85810bd5 0x5dc0be85231121) (w 0x31860bf8af698bf 0x20160b881671009 0x318e3ff86fd02b5 0x238c47d85910a41))))) (q (q (q (q (w 0x1442632c307061a 0x19dc4ad4c678986 0x2e72634c57f0b0a 0x1cac1564c6b8cb6) (w 0x31be38a8c1e98db 0x31c62c884c31819 0x31ce0bb8891113a 0x19d263ac2e30d4d)) (q (w 0x11ec22f4c778b0a 0x31ee32f867898f3 0x19144d14c7d8546 0x81410386969347) (w 0xc2c183844a98ff 0x814103869a9903 0x321635689fc9907 0x1682643c5ad05b9))) (q (q (w 0x32262bf870d0f5a 0x106e20d870d0eb9 0x9c19386cb0e75 0x11ec239473b860e) (w 0x1aac554475d8876 0x32362c185229917 0x31da647c6ab1835 0x78433e4c778afe)) (q (w 0x324e02685469923 0x3256103820317b5 0x219a64bc79b0fb5 0x292264cc2bf057a) (w 0x324a64dc63f057e 0x14542904c938096 0x327e2018752993b 0x328631f82bf15ed)))) (q (q (q (w 0x31e2651c2e30605 0x160434a4c798876 0x1ae44b34ca58b0a 0x112439d4ca78d5a) (w 0x2594359896c8893 0x3264133473b994e 0x32a61e48520994f 0x118a655c5151925)) (q (w 0x163c3434cad8876 0x143c1f28694995f 0x32362bf8c8c9963 0x7862ce81e10ced) (w 0xc3a586cb0d0ced 0x10ec6274cb38076 0x32d620a837c989f 0x32de2ce8ab903c1))) (q (q (w 0x4400b80150ef1 0x32460f18c909973 0x1f7265dc0f90f01 0xb4434c4cbd8e96) (w 0xeec1df8796997f 0x11841e984ea8777 0x330e3d387da9983 0x18fc16485ad13f9)) (q (w 0x2bfe2de8afe998b 0x167a663c0170621 0x17323d9c74f0f66 0x543dd4cc98f7e) (w 0x332e49780170022 0xc0a666c2df0605 0x2a8c1be4ccf85c2 0x18943534aa38a1e)))))) (q (q (q (q (q (w 0x3943e28bf099a3 0x2fc64d18645048e 0x1442669c43b08f1 0x19a43474aa5954a) (w 0x1acc16e876899ab 0x3366190837899af 0x191415e80f71491 0x265e4cb847099b7)) (q (w 0xc0a66ec4010a11 0x338614e8cdf85a2 0x338e20e84211061 0x339621d847d08e5) (w 0x117c23083d30681 0x33a600780e519cf 0x19d2675c6690d11 0x25da676c44b0a3a))) (q (q (w 0xedc0ce4cef985a 0x1a22678c63915ee 0x33ce0ed82b70b5a 0x32ca67ac65b1565) (w 0xbc43b44cf7802a 0x13140638c3e85e3 0x30de2188c368ed3 0x31564b0801718a9)) (q (w 0x33e621d847d08bd 0x2a8a67dc6a913f9 0x16442f94cfd862e 0x3406261850a99ff) (w 0x340e118822903b5 0x2582682c4151545 0x341e2c4858d0d3e 0xb72684c4151025)))) (q (q (q (w 0x52c07e4cc5998a 0x342e681830281fb 0x343660b829d058d 0x343e26185910f2d) (w 0x344607b80f90031 0x331a689c2bd04cd 0x16ea663c35b06ba 0x543c94d1583ee)) (q (w 0xc4268bc955002e 0x2c4c2864d1981ca 0x347621d89a29a37 0xe6a68fc65d0ce9) (w 0x3442525ca4b068a 0x162c28c4d1181ca 0xe7401883948a33 0x348e07284609a43))) (q (q (w 0x113a692c29d0cf9 0x17624f6c50b13da 0x314467d4d278436 0x34ae3c5850a9a53) (w 0x1a52696c29d1565 0x1192697c50b1396 0xada698c5ab09ba 0x2e046854d3397ae)) (q (w 0x34d6261897a9a17 0x213265ac0631969 0x143a69bc8a9189e 0x31c5b44d398806) (w 0xc6c2cd85209a77 0x34f664088da8b37 0x150a69fc04f06ad 0x143c6a0c3e507c6))))) (q (q (q (q (w 0xc1c1ba88d69a87 0x6941394d458612 0x35262c7867c9a8f 0x11526a5c4ef08e1) (w 0x2a2a192c3250196 0x29ac3254a8b8c26 0x353e2858d4d8f0e 0x13a26a8c4850ca5)) (q (w 0x1f72274c4ed0752 0x3a416544ed8f16 0x3556265898e9aa7 0x15bc6abc6bb0cad) (w 0x356e20a850e9ab3 0x26926aec1a104f1 0x2d626afc5bf0cb6 0x1a825acc5bf0cb6))) (q (q (w 0x2cf43294d618bb2 0x35961fb83629ac7 0x29b26b3c63708c1 0xa3c13a4a6d885e) (w 0x35a62aa88ae851f 0x192a6b5c551115d 0x90c13b4d6d8ab2 0x35c62d286869adf)) (q (w 0x2c826b9ca050bd5 0x22ba6bac31d1a1a 0xd344574d778ab2 0x184430b8b949af3) (w 0x114c309867a972b 0x1e743cd8a610fda 0x29842294d7b8a42 0x19ec29086130f3a)))) (q (q (q (w 0x25fc590467b972a 0x26146bc8468972b 0x35f602983609af3 0x265a6bfc5a70c1d) (w 0x1c424cbc3f107ea 0x1b5c12f4d81854e 0x361635886529b07 0x361e3c1898508d5)) (q (w 0x16c1bc854d151d 0x22bc3a3834d024a 0x12cc18b850b0f0e 0x36266b3863708be) (w 0xe466b38391151d 0x4926c5c65b16a1 0xe466c488a70722 0x196c15484191569))) (q (q (w 0x213440488b9116a 0x5cc35b86bb1176 0x4926c4cd8502de 0x1d7c6c6c27700a2) (w 0xe461c8862f087e 0xc441fb84a1002d 0x49423a847300a6 0x33e421d8d6707a6)) (q (w 0x18dc45983911156 0x359c01881248723 0x345c84d8f8722 0x361e6c3850a9723) (w 0xe426c8c34d13e9 0x22e21c8cd8f1722 0x105459f4ad595aa 0x362431b86529723))))))) (q (q (q (q (q (q (w 0x1adc3294d8f8c6e 0x132c45c86371b27 0xe44075884d1b1e 0x350c0c08c888723) (w 0x1e843c585250a42 0x1f543e987dd12fe 0x22b445785150c96 0x17742a688a30666)) (q (w 0x35342874d8f862e 0x229c6cbc4151b2b 0x132c25c845b1b1e 0x353c2a684b30992) (w 0x21340b988090a9a 0x10646ca4d8f82de 0x363c6cdc8b51b33 0x363e0b988090a9a))) (q (q (w 0x9d445c82f30d15 0x1e2c28584b30996 0x18bc32587dd1b3b 0x21342a68d8f0c4e) (w 0x132c6a74d8f82de 0x153431e88b91b3f 0x22e435c8d9a9b43 0x9d26cdc54d1b3e)) (q (w 0x366c6c74da38c5e 0x20240b7884d1b42 0xbec3454d8f82e6 0x142c259827505e6) (w 0x367c3ee88b90f16 0x156c45a4d9b8c96 0x1a242d985ad115a 0x76c45d89771172)))) (q (q (q (w 0xbcc10b82d905c6 0x22cc13a8a7305a2 0x1ff431786210c4e 0x366c13a82fb1b3a) (w 0x1884313816f109a 0x17e46424d9b8c5e 0x2cdc2ea8bf70606 0x5fc05d825e8bf3)) (q (w 0x22b4199853708c2 0x22bc2ac8551114e 0x1b5c4c4867d0b1e 0x367c3c787850c2a) (w 0x132c154850b1566 0x22cc59e85f91172 0xe6c02c82789b3b 0x3686230811d11c2))) (q (q (w 0x36841998d6b1159 0x36866bb88a69ad7 0x9243024da59ad6 0x9e40d585bd0802) (w 0x238434a850f04ea 0x1f7422f899f0f16 0x353c32584b30fa6 0x367445d88b31b4a)) (q (w 0x5bc4268d8f1b36 0x6ae0d582788c0b 0x117c34588e117ee 0x36946a748e19166) (w 0x181432c88e10966 0x367445d8d8b1172 0x5bc4268d8f1b36 0x18f46c588b88c0b))))) (q (q (q (q (w 0x366c6ce88bb0c0a 0x18160b7884d1b1e 0x23866b58561114d 0x143c3c38a6b0c96) (w 0x132c2ad8d4e9ad7 0x18f432088b9115a 0x181445a84191ad6 0x5cc404816f109a)) (q (w 0x1fda302cd9b1b1e 0xaa44bb865b1562 0x16b43074d9d8996 0x36962008419116a) (w 0x95c12d83c7028d 0x17142908523144a 0x22d4456855b0b8e 0x1a242c785ad0b66))) (q (q (w 0x29c432c86110cc6 0x25fc4cf869b0d32 0x1e3c3c287830df6 0x22c445188830a1a) (w 0x369e6ce88b903ba 0x156c45787a51895 0x22d445681a10ff2 0x16b42d982770d32)) (q (w 0x1a2c34686290cb2 0x18f46d28da70966 0x76c45d8d9d1172 0xbdc16f82d905c6) (w 0x22cc30282d105e6 0x21340b988091b1e 0x18161c888b702de 0x1ae445a84191ad5)))) (q (q (q (w 0xbec0b988090c7a 0x19044708d9e9897 0x262433e8591115a 0x132c20c850d0f0a) (w 0x362c45d48e18552 0x22e447088b50d66 0x366c30282fb1896 0x5cc42688091b1e)) (q (w 0xe461c888b702de 0x21345fc861316a1 0x184c559460582de 0x1e144f58bf90552) (w 0x1812470c4c30a16 0x130c285878513d6 0x6b2302c3911152 0x2cda625c0590432))) (q (q (w 0x2e244574d6b8d5a 0xa740a380870112 0x22d2043c8a31106 0x1a2c35c8d699ad2) (w 0x34bc25082d3010e 0x35ac45d850312fa 0xfdc31486231896 0x11d413a827908e6)) (q (w 0x10bc218864b1156 0x29ac5688613085a 0x1e1c37d89eb133e 0x2cbc3c787850f06) (w 0x213443580d1098a 0x192a043c16f02d2 0x21c45c4c4b8ac2 0x21e1c888a90c0a)))))) (q (q (q (q (q (w 0x18162b084131b29 0x20226c7c4c516f5 0x21e0438d9b82e6 0x130c6b18b3d1b11) (w 0x36263198d929ac7 0x22dc6b18d939172 0x21e1c888a9010e 0x3446b1c4c5187d)) (q (w 0x22ec0b7884d1b4b 0x22a404382d105c6 0x35e43c140878722 0x18cc35a86528723) (w 0x369e2df88ae9af3 0x195a6d4ca7308e9 0x10642f94dab8d5e 0x1b86370808a9b5b))) (q (q (w 0x1f3a6d7c06f0625 0xd3459f4db18ad2 0xfdc1b04db38826 0x11d46dbc4731b6b) (w 0x10bc6c84db98886 0x36ee1a585429b23 0x346c2f84dbd8b82 0x36fe6a68b2e9a37)) (q (w 0x21c6e0cbed1141 0xa7415f8ad49b87 0x3b45dc812495ab 0x22e459989769773) (w 0x374123826b0c7e 0x267c56a8bb90ebe 0x2cbc3c287831312 0x35dc3254ad5898a)))) (q (q (q (w 0x14445dcc78714d6 0x1bc40488a7082a 0x30fa033c12500ce 0x2b5403380bb1666) (w 0x22a46e188bb098a 0x21c450816f109a 0x1c442e38d2e80cf 0x262463e86790556)) (q (w 0x196c2628c2b0f0a 0x22c4451888315ab 0x22bc6c888a69857 0x195c6a8856f1156) (w 0x131461588b50d76 0x22a431c8d851176 0xa1439487251b26 0x5bc4268067116e))) (q (q (w 0x19e04388a10226 0x21c45088b31a65 0x7dc2988b8c850b 0x18a43178689178a) (w 0x3c4142826b04ce 0x21c45080670c8a 0x14c66a68510850b 0x2e3632280f11491)) (q (w 0x30ae04388a100ce 0x10fc1368d8d1965 0x34ce4df845d0c5e 0x3c41428c2b0d06) (w 0x21c45080670c8a 0x1a0e5b8867c850b 0x3c431782ff04d5 0x14b40ce4c2b8c8a))))) (q (q (q (q (w 0x90c13687c50c62 0xec17f82668a5b 0xf4c27584a50a5a 0x5bc6158bc5137e) (w 0x2284033864501e2 0x361a142c285010e 0x14b655984a58c26 0x22bc4dfc5591a9d)) (q (w 0xa143228653116e 0xa1604388a100ce 0x191407884b31a65 0xa1404388a100ce) (w 0x30ae0378124850b 0x3c44d18bf10ebe 0x229c04388a100ce 0xbc09249a3850a))) (q (q (w 0x10fc1368c2b0ebe 0xa1445389a30c5e 0x228403380f10c8a 0xb2c4264067810e) (w 0x22a426184c51172 0xca2043c0670912 0x19f2142c6bd0e6e 0x1f140ce42cb95ae)) (q (w 0x113c01386c08653 0x9fc4f587230896 0x142c08781110f0a 0x220c0b4886b1b0e) (w 0x22a421781131146 0x93424188ab0912 0x22d2043c08700ce 0x47c04349a38832)))) (q (q (q (w 0xb7c13a408780ce 0x30ae1fd80a097e3 0x21343c289eb15a1 0x22ac217816f0a16) (w 0x228424488a90906 0x35de2d9868e9a67 0x21326c9c24904e9 0x34cc2628dc382de)) (q (w 0x19c24488a9010e 0x228408f8c9a810f 0x25f43c289eb15a2 0x104c2878783133e) (w 0x34ce17188bb05a2 0x22a42458c4b116d 0x143c3c38a6b1a66 0x181445b4c4b8826))) (q (q (w 0x15842984d338916 0x22a426284131b8b 0x22826e3c8a71a66 0x22ac21789731692) (w 0x13146e388b7090a 0x21346258d331152 0x229c209806702de 0x275c5fc4b49810e)) (q (w 0x2282625c42f0996 0x12144558c4b12e6 0x22ea625c48b1152 0x1c9462582e315aa) (w 0x122c14188a90e52 0x22c445188830c92 0x229c20980670226 0x1c965a488b9010e))))))))) (q (q (q (q (q (q (q (q (w 0x132c3928dc5116d 0x22e404388a70826 0xe4428347259692 0x370a56ac42f0986) (w 0x2e7c4b747258e4a 0x10546cd4b49863a 0xc742264ad595aa 0x13140688415115a)) (q (w 0x213440485631142 0x5bc0b986511936 0x2b5445c8633023e 0x122c35d88ab1152) (w 0x2ee42874ad5890a 0x22dc0b98809082a 0x229c39288b515aa 0x9aa033c067010e))) (q (q (w 0x2e2c4b740878c8a 0x26143d081a10e4b 0x192c16887d304f2 0x2b561a68559176e) (w 0x9246818d2d0605 0x130c6a74b8b84ea 0x167c1d085cc973f 0x2ee610c82788743)) (q (w 0x157c625c7d30c95 0x34ce2598d4e9a5b 0x19426bac55f1ae9 0x37163578d9b8ac6) (w 0x34de25984cb1a6d 0x11d24c9c21b1325 0x6b413b4dc78876 0x372e35a8d9a9b93)))) (q (q (q (w 0x199435489950d15 0xff42ec4dcd8c72 0x1e0c3d08be69b9f 0x105427c85091156) (w 0x154056880902ea 0x9e40d081ad00a2 0x76c42681f90996 0x17542fd83030562)) (q (w 0x92435086a31a06 0x22b44538a370c52 0x22cc3288dc50ade 0x228413e88b705c6) (w 0x22bc45c80671056 0x17ee10c85d880ab 0x37462c784010c15 0x2e42607c31d181d))) (q (q (w 0x5c443588090216 0x19c415834d02ce 0x9f466d88a09723 0x22ba6e9c0671056) (w 0x22dc60c88ab1722 0x22a4265884d1ba6 0x2fec5da4b918986 0x15602a857a97f7)) (q (w 0x194c2438b91114d 0x374c45b86370d62 0x130c26588a9109a 0x1e1408a86be9723) (w 0x22ac217850b1b0e 0x20ac24384811152 0x28da35fcb9100ce 0x1afc3298b918c46))))) (q (q (q (q (w 0x2e4432846bf8d62 0x19c402a4dd58d62 0x37545c886b10a36 0x370202ac6bf17da) (w 0x15435fc8b704fa 0x353202ac0671056 0x35742a24dc18ab6 0x196430886a10b7a)) (q (w 0x1b0c6c04dd78f42 0x2a40118351020a 0x32d42e18aa70236 0x21ac40485f100c6) (w 0x21340b38171043e 0xa8415482590606 0xb8c6eb8ab3053a 0x20ac45888a31106))) (q (q (w 0x1e0c457854d00ce 0x1d1c3c786e50dea 0x141c3c48a050f0e 0x19442b488a70826) (w 0x18d46e288b50d62 0x2ed2011c055115a 0x9a40f7866d0e3a 0x17c42de86a10c52)) (q (w 0x28142098303043e 0x16f46dd40a98f12 0x197432f86a1144a 0x16642cb86590c22) (w 0x2c3c33e86790402 0x220c45980a9053a 0x22bc2a688b11146 0x1e0c3d087851312)))) (q (q (q (w 0x15a445384130a0e 0x371445a86b10ca2 0x228402a88ad0c6a 0x2a9a011c2e30046) (w 0x22ac1a68b3f022e 0x8c26188a91832 0x22d445788a70826 0x19446e2854d0ad2)) (q (w 0x19c41586b10c6a 0x2132011c055115a 0x130c26588a91ba6 0x20ac01186be80ab) (w 0x13844de402380ce 0x2ee46b540a9858a 0x22cc1618bf705ba 0x16f410f85ec9b03))) (q (q (w 0xb8c3568d6b0606 0x36ee2c7854d116a 0x28146dd8c870bf1 0x26f4259850b0f12) (w 0x18cc3288d8119f6 0x8c45c86ad1166 0x8e033882b0d7e 0x196435fcac30a15)) (q (w 0x321e34484b31587 0xb640ed81f70d1a 0x9d445982d105be 0x18fc65080231176) (w 0x20ac13e88a10486 0x198c6374d8180ce 0x29c434c850f0b8e 0x1f744cf878b0d36)))))) (q (q (q (q (q (w 0x22b42ad864b0fa6 0xb640ed81dd032a 0x22d44b982d105be 0x22cc6508d810d72) (w 0x22ec45888a31106 0x20ac13e88a10046 0xb44677419580ce 0x22e402a8c2c98df)) (q (w 0x15442e64c2d832a 0x177c20884090b3e 0x304c32288a89b03 0x20ac28d851d1702) (w 0x55c0a14dbb80ce 0xf2c52480a70176 0x36ec456859f0c86 0x8ec68188091b02))) (q (q (w 0x20ac13e88a11166 0x177c45a820f00ce 0x157c2ac83a0814f 0x18240ba8427114e) (w 0x4f445a8225014e 0xab42a685df02a6 0x1cac3d6864b05ae 0x29ac38c872d0f6e)) (q (w 0x73c36386fb0dca 0x7ac143878f0f0e 0x263c559850b0b1e 0x25dc34a820f0b7a) (w 0x22e432d8055185a 0x9f44588883032a 0x20ac45b80231176 0x15455940a780ce)))) (q (q (q (w 0xa7415f88b90cb6 0x22dc13e88a1014e 0x8c45d80671056 0x22b435d8d9a80ab) (w 0x29c6d388b4814f 0x73c3918280814f 0x220c6978977041e 0x1e0c4cf86491162)) (q (w 0x2acc4c781eb0a16 0x15401188bb0cb6 0x1e0c4cf8977050e 0x22ec32d8ab30a16) (w 0x1aec5c541578046 0xf1451285c5116a 0x22cc22784550862 0x142c3c289eb1146))) (q (q (w 0x196c559898f03d6 0x46a0cac8831162 0x2024453810b00c6 0x30640b884871156) (w 0x896033882b0ca6 0x89457e851b014d 0x22a4426878f0dea 0x73c39682d7032a)) (q (w 0x220c458898f03d6 0x1e0c4cf8977041e 0x9646978c6f0a16 0x2acc0ab82a90542) (w 0x8c45d80550cb6 0x83c0ca88a90c6e 0x154697897718de 0xa842858783133e))))) (q (q (q (q (w 0x22ec32d8ab304b2 0x22d2053c1570046 0x55e31985bf1b96 0x22a445080cd089d) (w 0x22ac1398c190486 0x150c45381a1069a 0x19442a685690a8a 0x1a5416886110c26)) (q (w 0x19c41581570d36 0x65645786330d6e 0x121c4538d5d17cd 0x25f421782d11152) (w 0x15bc44488b4844b 0x154112896f114e 0x89601188bb0a9a 0xb440668d0b1141))) (q (q (w 0x21344be8455058a 0x15ec6078ae3063a 0x306424088a9114e 0x20ac45982251156) (w 0x22b431986b700ce 0x8c45d8055032a 0xab608c8c14832b 0x36243288195115d)) (q (w 0x29c45c86b70c66 0x27ac4c287a1133e 0x15428587850f06 0x14841e48752814f) (w 0x23a41a486170936 0x1adc60c419588d6 0x131c45488b90743 0x95c45046e58982)))) (q (q (q (w 0x16445ce8d370a52 0x11f435b88b90cb6 0x22ec22386371832 0x1a52395c0550046) (w 0x184c55588898b8a 0x1b9439588a908a2 0x1d1c1ba81951156 0x25fc4c48985133e)) (q (w 0x46402e806113d6 0x1e143c18787022e 0x220c209850f1546 0x19c41588b11146) (w 0x29c02a80231176 0x1b9616f81da832b 0x17fc2d686690606 0x18cc162868d0d16))) (q (q (w 0x130c26288b9109a 0x15435d84b31166 0xb7c520868c8e57 0xc0a520c2d905e6) (w 0x8922ffc68d0bfe 0x8964c287a1133e 0x14945c5c1e91911 0x1e5469c8521185b)) (q (w 0x12e426482250f06 0x29042ff82c5109a 0x12cc45188b30ca6 0x22ac31b88af0a2a) (w 0x29c39588a91832 0x15340ca88b50d76 0x356a2ffc67100aa 0x5c411288090f06))))))) (q (q (q (q (q (q (w 0x15445786bb0ca6 0x22e4265884d1a17 0x18dc60c88ab0bfe 0x22d435d872b1152) (w 0x15340538055032a 0xa04062811a8bff 0x1c3c43587230216 0xdc4201880902d6)) (q (w 0x1bb43c1850f1ab6 0x194c42682250972 0x22c4451857b1a16 0xd9432480671056) (w 0x18dc05383c30a36 0x22a402a8c191156 0x1b2a1b8c5ff063a 0xe8c4748107021a))) (q (q (w 0x7cc181472b8ea6 0xd241f583ee90d7 0xfae4cf89850b8a 0x1caa1b8c371115d) (w 0x22ac3c1898507d6 0x12dc209843b0a1e 0x193445c88b508b6 0x18dc1b886b70d76)) (q (w 0xf0c18e83211152 0x228c44185ff062e 0x22ec033882b1162 0x29c25980550046) (w 0x195c31b849086e3 0x131c39545ff8ca2 0x65425b832107d6 0x22e445a84130aba)))) (q (q (q (w 0x26142ff86b70d76 0x20ac45888a31106 0xd94053805500ce 0x8c45d846706e2) (w 0x342e4f08542832b 0x1aec2ff4d3788de 0x143c20988b51b03 0x19c23381950f06)) (q (w 0x19e1b8836500aa 0x22a42618b251171 0xdc403388ab168a 0x35ca033c0a700aa) (w 0x143c34687890b1e 0x21340ab8413058a 0x131445788b51172 0x22a42a685630986))) (q (q (w 0x18d42598c190ca2 0x267c5b388ae82af 0x656209850f0f06 0x1aec45c88b50cb6) (w 0x55e0ab83718d6e 0x65601181951175 0x196c0ca8d9b1169 0x19c45683710c6a)) (q (w 0xdc601188bb00aa 0xe426b9c6351b95 0x104c0ca850f0c26 0xdc445c8d73116a) (w 0x19c45681571156 0x29c02a80231176 0x15bc4d1880880cf 0x21343c1850f02e2))))) (q (q (q (q (w 0x22b445784c5044a 0x12042b488a91156 0x18cc3298651090e 0x19c45380a700aa) (w 0x18dc243865282af 0x22e426188a9032b 0x229c053805502ae 0x1c043a9415780ce)) (q (w 0x350c0148257030a 0x148c2908b9d03c2 0x25fc4c487a50f16 0x1a543fb87f90ffa) (w 0x22bc28a8b590b7e 0x15342b488ad15fa 0x12dc26388a9153a 0x22e445a865b0986))) (q (q (w 0x229c0ab86b70d76 0x22c445180a700ce 0x8e02a80231176 0x2b241bd811708dd) (w 0x28442f540558e96 0x29e2df8b6700cf 0x19520abc43b08b5 0x8962b481e18902)) (q (w 0xdc660a811913f1 0x1a8a1c8c5911349 0x18c5e448098d62 0x28465eb8b0e9347) (w 0x2bf64c287a116bd 0x11425afc2d912e5 0x366e18e8bc9972e 0x1d241bc811708d9)))) (q (q (q (w 0x11443b08767130a 0xa746304117885e 0x369e18e845498c3 0x36ee28a854f0a45) (w 0x12dc6e9c4351b0d 0x37664c5867c9baf 0x376e263859715ba 0x238c2ad8b9518c9)) (q (w 0x37762a888e6972b 0x2ec61818ccd1761 0x377e22d803908bd 0x15d41b04de18c6e) (w 0x37962618c809bc7 0x379e06384c508a9 0x37a607a833508b9 0xc1c18485611605))) (q (q (w 0x37b60c882669bd7 0xde26f7c07f1145 0x441824cbd997a 0x190c46c4df1802e) (w 0x325e64b85249be7 0x239a60ac4151829 0xb143464df58a86 0x37e603f81249bef)) (q (w 0x214469ec4c51a79 0x1a2a6fdc8db02de 0x325c3254dfd858a 0x37fe1998460992f) (w 0x38062e984fb0d49 0x18ec33282c30d11 0x1c040c34e038b66 0x1c0650a88a2830f)))))) (q (q (q (q (q (w 0x381623983f708e9 0x381e23a83f70a05 0x1aa460d4e0988e6 0x117c1e984609c17) (w 0x3306660845e9c1b 0x3712707c63904d5 0xa4c3514dc58c6a 0x15ac45142938532)) (q (w 0xc1c1848b028533 0x14844c085ea9c23 0x27064e08de49303 0xc1c18580cd08a1) (w 0x27064e088fa9c27 0x38561a083d50d0d 0x349e34f8d270d45 0x154c328863511c5))) (q (q (w 0x15d454e4e178a9a 0x386e2468a149c33 0x15843a587dd0c95 0x1b40e34e1d9bd6) (w 0x37fe3208dfe9c3f 0x11ec710c63d13f5 0x189c5274e238876 0x38962448df8949f)) (q (w 0x35c2713c4151019 0x189c2394d718c76 0x38ae11b860e9c53 0x38b6078833308b9) (w 0x309a717c5671145 0x15443254c2781ba 0x37c600a8df09c63 0x37c2675c5a519d5)))) (q (q (q (w 0x84c3054df191da 0x38d62b688a29c67 0x37fa2dcc1fd0b71 0x32f43254e37887e) (w 0x2ef271cc3070612 0x18f40544bbd8c76 0x38ee03f839c8153 0xf4422d86270d0d)) (q (w 0x314a71ec63d079a 0x11042394e3f8f4e 0x390e06f83049c83 0x150c3d4874b1a89) (w 0x12043294e458aae 0x155c4c38d449c8f 0xc2c46b841312de 0xc242df8e44930f))) (q (q (w 0x1a6a722c8d7061a 0x3bc7214e49939a 0x18dc0758cf89c87 0x393620e860c9c97) (w 0x393e30783f50c0d 0x1594728c3330729 0xe5a729c35b083a 0x11dc0378e5587e6)) (q (w 0x396603783ac9caf 0x396e03680750609 0x236a716c4891c59 0x157c3254d3d9a7a) (w 0x55a72fc7d51cbb 0x39641cd41578666 0x23b46638df116ee 0x398603f8b8e9cb3))))) (q (q (q (q (w 0x398466eccdd073d 0x131422989eb0f0a 0x36c06f885111b6 0xc1412580b90176) (w 0x11042398a57095a 0x3966183830b1cb2 0x58c0c688dd0a05 0xe944768275171e)) (q (w 0x92c22184730752 0xf441ae8537060a 0x37bc72c839f0736 0x396626289f89bdf) (w 0x39c077885111b6 0xe7c20081250176 0x37be1838def00ee 0x14e418281931145))) (q (q (w 0x1884315844306be 0x23ea731c47308ee 0x1f542d289eb1bca 0x156470e864b11e6) (w 0x10ec29988db11ce 0xfdc23a86210c56 0x235c3e788f71cc6 0x5b44064e639bde)) (q (w 0xdd4597841510a2 0x192c3ee874b0f16 0x239a732c3070612 0x190422d4e678ab2) (w 0x11cc2508e6511b6 0x399c7318df10882 0x1f3c47b8def11ae 0x13746cf88fa9cc7)))) (q (q (q (w 0x1184075845b10a2 0x14ca734c43b0c82 0x2a5c2284e6b8c56 0xc2c32587d513d6) (w 0x398c73488db060e 0x235c3e788f71cce 0x396c4514e639bde 0x16c2b08e389cb7)) (q (w 0x14dc0c688a29c73 0xb7c16c81db0b52 0xbc1824e6991da 0x18b412580510a72) (w 0x39a413a82790c46 0x236271cce3911e6 0x9da46cc64301ba 0x38e47314e698496))) (q (q (w 0x1f3c47b8def11ae 0x14cc1ec84ea9bdf 0x18ac21e8c9b08ba 0x90c3488bc501e2) (w 0x1dbc4f58d3d0c86 0x190c348885108d2 0x237c18583090486 0x3444e74d3d9bde)) (q (w 0x37bc46f83070612 0x38e60b78850939f 0x273e69e88bd139e 0xc2422e84b313e9) (w 0x34f66f788df0616 0x236c69e80df1cb5 0xe7c46b49cf939e 0x20342878401082a)))))))) (q (q (q (q (q (q (q (w 0x26143c189cf02e6 0x237c185830908d2 0x37c71b49cf9bde 0x2c065808d449a7b) (w 0x1646f7c2fb04f1 0xa644e74e379b8e 0x38be71788f29cb7 0x235a71ace35139d)) (q (w 0x273c71788f71c3a 0x27ba4e7ce5b1c6a 0x27ac6fd49ef8c76 0x38be32587d51bf7) (w 0x11a271ac4470ab2 0xc2c1848ba7974e 0x11fc46f85591cb7 0x11a271ace3511b6))) (q (q (w 0xc242344e63930a 0x37ec3b74e6d8616 0x120c24488df1cda 0x239c4e78e3511ae) (w 0x155c35d88f29bf7 0x27047364e179c2e 0x23ca4e0c6351b96 0x237c46d89c1130e)) (q (w 0x23dc242848d0916 0x27064e788e71bf6 0x15747088e630e85 0x273e471830b0612) (w 0x37ee31986a90ca5 0x23ec6328a551bc9 0x239c71f87729c6b 0x38d46fd88ff08d2)))) (q (q (q (w 0x38d6471830b0612 0x123471a854f11cd 0x273e47189cf11ae 0x261a71fc6371b09) (w 0x236c24586370e02 0x273e47389c1139e 0x273c47b855b174d 0x2704471830b0612)) (q (w 0x239c2a88e5a939f 0x39be2458652974f 0x12cc6574e718c6e 0x19946408e738a42) (w 0x236c6f288fb0c66 0xc3418386af1ce2 0x186a73ac7950ec2 0x1a1c45e865904aa))) (q (q (w 0x163c0bf8abb0c66 0x149425980bb11f6 0x32042288de50a42 0xc1c1858e7111b6) (w 0x8f413a4c81861a 0x196c1688e778c36 0x320435a88fb12ee 0x11a43b78ac90ffa)) (q (w 0x1d843ca8e7511fe 0x398c186830b0612 0x2792640c30b0612 0x235c451848d0d76) (w 0x2c8a640cc810aa6 0x32044734b238c66 0x273c4798ba711ee 0x39824e7c9c111c6))))) (q (q (q (q (w 0x390c23081250c46 0x237c21d847f14ae 0x137c4284e61939e 0x128447d8df11b3e) (w 0xfdc230845d0c7a 0x11fc21d847308ea 0x235c2af89cf11be 0x398e4e088e31cc2)) (q (w 0x2e143118d3308b5 0x235c2af8e631c86 0x11fc21d84751cc2 0x270447189cf11be) (w 0x398e17182789cc3 0x192a717cddd1c5d 0x39847174e759986 0x21424e0c9c111c6))) (q (q (w 0x378c4514e61898a 0x11cc23a83f700b2 0x9d4311862f0caa 0x140a73cc48504f2) (w 0xe5c0b1869d07e6 0x110403789ff06ba 0x9c450a8b8f035a 0x39ee2428653042e)) (q (w 0x2ec0738e6113f1 0xc1447981250826 0x6a42b881b91b72 0x195473d88d71146) (w 0x23dc73c8485060e 0x6e64e788df1382 0x15d403f878519b9 0x130c1b081ad13d6)))) (q (q (q (w 0x23ec1fb8b851bca 0x1884319847308ea 0x39e410b8271090a 0x273c46f89c111ee) (w 0x39120d6c8db0372 0x239c47981b98826 0x1c0446b88a30ae2 0x194c32a869d11fe)) (q (w 0x9dc539862308e6 0x23dc2428e79035a 0x6b64e788df1382 0x10ec2308e371c85) (w 0x23dc24286371832 0x6b44e788df1382 0x3c4322826c835b 0xc401c81248e03))) (q (q (w 0x273e1d485029383 0x195c0b183450d3a 0xe041ad87cf168a 0x110c5bb827508e6) (w 0x37aa1c0c9c10496 0x5bc42884131686 0x2d0e0d6833311ae 0x361447381b911fd)) (q (w 0x6b419988d70c82 0x6e45a188f68373 0x122c70e88f68373 0x6b419988d70372) (w 0x122c5ca88f68373 0x6842a388e69687 0x33762a6830d0612 0x39b434e847311bd)))))) (q (q (q (q (q (w 0x8f43e5865b11fe 0x3374539827904ee 0x31943ca89850f42 0x23dc5478e710a9a) (w 0xc341858b43172a 0x2a3a0dcc1b90ce2 0x367c4284b438ae2 0x34144064c6581d6)) (q (w 0x16c03f807b11ae 0x11fc6ee8c65024a 0x2d0c47b8ba711be 0x228c0dc88f3060e) (w 0x2e9e2b18a8e9687 0x203426584151601 0x235c0b7817310a2 0x2d0c47181ad0666))) (q (q (w 0x23cc5d388f71cce 0x238c19988d70372 0x326a0dcc1ad1686 0x135c6f8480d81e2) (w 0x11d422f8e0d07ee 0x18f423f843b08e6 0x389a580c1b911f6 0xd7446b8d4502e6)) (q (w 0x10ec23a8b011c86 0x1d2c73688df08fe 0x192c3e987dd130a 0x21ae43589fc9603) (w 0x23dc5a1c48b1b11 0x6e60dc88fb1602 0x235c1998ddd11c5 0x6b454788f71cce)))) (q (q (q (w 0x239a0dcc1b90a9a 0x2c0646b830b12de 0x18cc6e58c8111c5 0x379470888fb11e6) (w 0x1d2447381b911b6 0x2c043b7877313d6 0xa643e74b0191ae 0x237c24289c10686)) (q (w 0xa660dc81ad1602 0x194c1d2869d0a05 0x18842208163068a 0x28d452b89ff0ad2) (w 0x6e41c08e79060a 0x58e0d6848d1382 0x320447943438532 0x6e446d88e31c6a))) (q (q (w 0xd0c46f8299091a 0xe062468db08687 0xa641c0834311cd 0x58c64088de8533) (w 0x153c2a988f311ae 0x15343e788e311ce 0x385c47341638532 0xa640b1848d11ae)) (q (w 0x6e473288da82c7 0x58c47b88d71cce 0x90c321826c8533 0x64406e826c8687) (w 0x2d1c71c49c18c86 0xc1412589c1117a 0x15544798a890352 0x6e446d83091cb6))))) (q (q (q (q (w 0xa6403f81ad066e 0x239c451816311ee 0x36c59788509383 0x23cc54481a9060a) (w 0x1e143ea864b0aaa 0x49405d845113d6 0x1fc4e088df0906 0xc1c1858299066e)) (q (w 0x23dc0dc88db035a 0x6b647388a302c6 0x58c47b81b91c5d 0x2e20b1c1ad11c6) (w 0xa6a099c4450266 0x6441a14135826a 0x34841ea8344835b 0x5c3be41b9872a))) (q (q (w 0xa6648f80150022 0xd0e06e80ed0ef9 0x11160c8824504d1 0xd12451c2271411) (w 0x2b424e0c03908b2 0x263a4ffc4c515b6 0x68a504c4c30cb6 0x28d62a185470416)) (q (w 0x103433a83c306e9 0x196c697440d8b2e 0x36f25d3c4c31603 0x1ae43464c658aae) (w 0xae466a4c81858a 0x34c3654cd583b6 0x130c1634cdd8186 0x5400b87d0858f)))) (q (q (q (w 0x1b32682c83f0022 0x252a366c43f01ca 0x2cda6a2c5590ac2 0xa340ed4db185ba) (w 0xa36345868703f6 0x345e4aa80111a2d 0x36e601b802d0381 0x352a0abc64102ad)) (q (w 0xaa45464d4b8882 0xa9c33c4a8d8cb6 0x8741ff85d89b7b 0xffe1f18358843b) (w 0x11ba6e5cac912f1 0x27861a68be713c2 0x220a6eec56f1539 0xa545f94de58aea))) (q (q (w 0x6a40ed87510a32 0x18e412188970312 0x2fce2098aa4852b 0x28426f5c2df1a8d) (w 0x64414a4a11912e 0xedc13582691106 0x25cc5eb82771422 0x151a14ac6390486)) (q (w 0xede0be8179069a 0x37c63d08a119126 0x164462f8b710ce9 0x15cc4414e119122) (w 0x16fc2a24e179132 0x2264713c8931c3b 0x5f40bc88830ace 0x38be3e987a10a9a))))))) (q (q (q (q (q (q (w 0xc742c88e171115 0x38bc4488c5f0a4a 0x5dc32587d512fe 0x385e44d854d02fa) (w 0x23d632280f911e9 0x3945eb829104d5 0x1d42148c6450486 0x18c447a82911452)) (q (w 0x186c21688830a32 0x191432587d51c5e 0x5ec32d8e17111a 0x226c2a6824302fa) (w 0xb741394291852a 0x225c13687c50366 0x6a45da4e178486 0x90c70b80e50ea2))) (q (q (w 0x220c3228291113e 0x11ec68e4e2f911a 0x3e470b88829a3b 0x227c44686451c5e) (w 0xc742924e178522 0x38d60be81771c5f 0x6cc71bcb0f04d1 0x227c5da8897034a)) (q (w 0x190c44182430522 0x22646398b209c73 0x6dc58783030d66 0x2ed471c8883034a) (w 0xa4444f8e1705c6 0x226c12188970ce2 0x389a148c54d052a 0x5e432587d30f42)))) (q (q (q (w 0x227c2a68c7382fa 0x227465081b3176a 0xa5444d82430522 0x226435c8bb09c2f) (w 0x32840c481bd1c2e 0xa4444e8897057e 0x330c2a241bd9106 0x76c28c8af88523)) (q (w 0x225c13281890322 0x2fb45db889e95f3 0x18fc448889d0aa2 0xa5444d82d10c86) (w 0x2dc57c8e37052b 0x224c4b98bd7112e 0xa5458f4af98486 0x72416c81db03e2))) (q (q (w 0x2be43a8818f005a 0x2f5c4b981a91126 0x6f4121889704ee 0x16fc148864a837b) (w 0xa4616f8a5e83e3 0x70a14ac05b0391 0x2d7c0ed42138426 0x225c58782670312)) (q (w 0x6f61218deb037a 0x220a3dcc7390f71 0x1d9423541bd837a 0x2be673a83b68ecb) (w 0x4400a80170ea1 0x10ec23d8dfe96bf 0x22640f8889a9763 0x5f40bc86b90d6e))))) (q (q (q (q (w 0x17c420c880683e3 0x151270bc21f046a 0x18e46a84bf597ea 0x25ee4bd88909c4f) (w 0x38de2b886af0ca1 0x226271cc3d5067d 0x5dc2b8856b12f6 0x196c5b3497b8986)) (q (w 0x396e5b388929c87 0x38760be81791c39 0x1112730c4c31339 0x212a732c643055e) (w 0x2ec075825f0552 0x6f4442817702f6 0x1c6c2448df91ccf 0x39e6446888b1106))) (q (q (w 0x18dc2458a9308bd 0x2a4e38d8e671312 0x36542b0855f0b3d 0x1bac38687b10806) (w 0xf2426580d70dce 0x2a4c44d86770cf2 0x5dc004800504be 0x223444a88870396)) (q (w 0x44c21a89890e36 0x221430d842d1cf2 0x160bd817d037a 0x2be2004c5591125) (w 0x5bc42540d78ab2 0x221400282a90dd7 0x272c72d4005837a 0x29c44947b18a0e)))) (q (q (q (w 0x2262339c7b10ce6 0x22564488c5f0b22 0x2a4e2a6856b0ae2 0x2ec08c8cfd08c5) (w 0x19cc3d8825f0966 0x186c216871b02ee 0x5ec0be81bd110a 0x224a08cc4130c6e)) (q (w 0x1aec44c81190aae 0x2a4c32886b1113e 0x46631b897f1106 0x15342b785691129) (w 0x25fc08c888b153a 0x190419984628233 0x2be613e889a8ce7 0x6f4442888d0232))) (q (q (w 0x20a2002c0051052 0x6f4442827d1c4a 0x33f62e98e4c8233 0x399c6cac27d1051) (w 0x4660de88850232 0x153408c8a9d1135 0x1ac432841199106 0x226c31b854d1c9b)) (q (w 0x227c08c888b0012 0x2a4c44140098cb6 0x227c31b86b10ca2 0x72208cc97f0cb6) (w 0x399e03a8e5b8316 0x694451875103b6 0x9e412582490352 0x39e6171889704ea)))))) (q (q (q (q (q (w 0x221413e88831052 0x226c32d889f037a 0x39ee44680050232 0x222c2b9856d1129) (w 0x24441889301ae 0x1408c889b12fe 0x1673d871b111a 0xb441718977113d)) (q (w 0x5bc6c5884a8013 0x20a408cc1bd110a 0x22560de888504fa 0x20a444a8e79113d) (w 0x22142a6827d1106 0x145904e7b837a 0x15544494b219cf6 0x3774508888a9cf7))) (q (q (w 0x2c8444d80050f46 0x1e142874e7d911a 0x1454e888b0826 0x22644468b211136) (w 0x37944454e7d9cfa 0x143d18e7d1422 0x1942002cb211136 0x226431b8a118d76)) (q (w 0x2a7444588930aae 0x1534590889b111a 0x29bc71a4005800a 0x2a76124827294df) (w 0x22140b788e11095 0x37960028b21837a 0xaa406884d1169d 0x6f4442817702f6)))) (q (q (q (w 0x1e546f8888a969f 0x2a4e2a68a930aea 0x9d26f8c4c3089d 0x26311899f0012) (w 0x196c0048e4d113d 0x130c22787610f96 0x5f40bd88831526 0x6f444280cd085e)) (q (w 0x2be40028de51052 0x6f44428de51052 0x6f413e8884800b 0x2a4e2608c588013) (w 0x244148ad10dd5 0x226c0de8885085e 0x1bae14e83028013 0x20a40b78b2f1095))) (q (q (w 0x1e140de888504fa 0x2644d800913d6 0x37964458e351121 0xeda375c21f0dd5) (w 0x224c448888b14de 0x19442a6856b0aea 0x227400486331106 0x227400486b7000a)) (q (w 0x18f43284009800a 0x1444e8009111a 0xede002889d0d6e 0x22740048b431119) (w 0x1543d44a6f800a 0x224c209834d17ce 0x15c444588911132 0x20a444185750ad6))))) (q (q (q (w 0xedc2a6817914de 0x29be2ea8bf6876f 0x11a271ac3bd09a9 0x393665883e30c26) (w 0x116a73ec4010a1d 0x3400a899909ae 0xe6c1cf83f106c6 0x1fc1998d3d0ada)) (q (w 0x225c06b888b0912 0x24446863d08ce 0x20a44418005113a 0x22141db889b04fa) (w 0x39ac4fd4e7f837a 0x16c444584890ada 0x224c73f80d70672 0x2274004888d0c7a))) (q (w 0x9f44148883000a 0x6f444283b71136 0x35e1718d6a8013 0x151470e85bd113e) (w 0x224c4fdc17d02f2 0x387632587d30f42 0x227400488910ab6 0x39ae1db889b000a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8389320739),(4,15368642595),(5,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,168),(42,129661131468293463519838233),(51,14130714927699797540944),(67,959370086871089300),(76,887303695062114436),(83,38387896287284599928447056),(84,140204712829085),(107,17114833134),(126,8154415727273508487300),(139,257517825444211009154460098580),(140,84121163374627),(149,17613853160286055090968586459025743899),(151,1270082716897075218),(152,117108659953811),(153,986386185466314899),(154,75564874335441879278280851),(171,8449599696438682099913),(177,1253443),(194,1315079681447600132),(195,1787984030600568836),(202,140754200207561),(209,161631296610310),(213,12752117895),(214,125906229469332),(220,586853704731496090487578239174),(222,1482787),(231,14499618255385133416482),(240,1121530463204860105),(248,9482765934418402795555),(265,8560149533948669903012),(270,16108085391),(274,1121530463003533513),(307,103366241058964),(311,7221171720671603667255883295662148),(322,2028429149014349121198275170451460),(325,210015244755054),(326,633901773896676369865131942062),(327,12752232635),(328,1433769),(329,1153061707239088283),(330,1044931881915940873),(331,1099002567986733211),(332,981901280825409620),(342,31435465871218028027518997),(344,128655545450653),(346,1053946228801650845),(347,1139539361270243502),(348,1139539361270186141),(355,1878069769795043388),(357,563009333223882812),(359,1135011022027219100),(366,140203437580460),(370,128655679651999),(373,77380661348778229326250143),(376,77380661380303426784952479),(386,80273342496835),(391,108311694327940),(392,109411205955716),(393,116008275722372),(394,124804368744580),(402,12544240884268098854917),(403,11953868503918762827780),(404,604183654621506695800311414916),(405,11953940565911115702276),(415,954875284611965060),(416,1026932878649892996),(417,7822234722908043788372),(418,1026937276964839556),(427,12027664488512367419398),(428,12027736546106405347334),(432,113263121064070),(433,117661570228358),(440,31435465893739874790965273),(448,136904567234713),(456,309521886228302928713362407504),(464,139104932782293),(465,15053020595190753755202),(467,112709740839044),(470,113809252466820),(473,120406322233476),(475,16710819875),(477,126034354072506568654069837),(501,124826276857159776532553801),(503,15237506044828867674126),(511,12027736547755672788998),(518,7708127775836839348035373819830342),(525,2271892346101135253292025345753104),(540,14757800630218742456338),(546,9003042535651572883625),(548,230279819554295322767127625734),(550,3394592769464752177172),(558,990910679573102740),(562,9445881522748330311893),(590,3449173),(591,15495814511654205014042),(594,67626139836438),(600,9224371956933029240979),(628,138553297895580),(630,3088737),(651,1819510331262394434),(652,1868003),(662,563000536795152406),(664,66527433556048),(667,1062977070777794724),(670,14093884496544566927422),(717,107599010100150317097787465),(719,13429734148748914294828),(720,13429788193594314162220),(721,13429788191944442740780),(731,1080994217999302828),(732,1135039063399170189),(733,1135037413527748780),(742,13503521126143398363182),(743,13503584177088541343790),(744,13503584176538181550126),(748,131957436039342),(749,139654017433774),(764,77380661434358721370996926),(765,131957436039335),(767,9445854489604217438360),(768,5213203265182545509298726564601992),(770,8121098313),(781,1878068121400131634),(807,1153058409375523029),(822,140204578291884),(823,1144052860663316666),(825,8449599694789079015572),(829,63140865368410444705342629295335899156),(833,1607853793696514108),(838,1153060608667254972),(840,1098977826827378841),(862,14351864145614343290884),(863,69827176398910),(864,14499438098204019703812),(865,14647012050793696116740),(866,414379000178720788),(867,14352044302795457003554),(868,14942159955973048942596),(869,15089733908562725355524),(870,117110136324243),(871,15385147574504980783196),(872,11400650838089163833364),(873,24764162152),(874,1535796199658586172),(875,3547445),(876,31133234447846165530722324),(877,3252489),(878,3350793),(879,9924825742699498405954),(880,15089778950056423038980),(881,3318031),(882,128655679766700),(884,3252501),(885,140750239539249),(888,2892057),(889,257515709381291290243394338824),(890,3547417),(892,2892061),(893,3547421),(894,3547423),(896,959366238378950809),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,14499618272979467206722),(904,14610298719827390726178),(905,14905446625006743552034),(906,15089914065743839068194),(909,3416373),(910,140750106255527),(911,140754200363237),(912,1099004215777730733),(914,886468435123296013549071548454),(916,3350841),(917,465523892044420257625556149116824413478916),(921,129202415255684),(922,3252549),(924,3252551),(925,141295700902000),(927,14794766178158820032578),(931,3449161),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,80273342496803),(937,14610298737421724516418),(938,15237560094622271291418),(939,15385134047211947704346),(940,1837524729771876418),(941,80273342496875),(942,122060220833993),(943,92368775725188),(945,2941269),(946,14094852773213029195798),(948,572003886081220633),(950,75264671878216157921222678),(952,38388006918197900137250869),(954,122060287959253),(956,1026900988382969956),(957,900800198816596040),(958,954843394345042004),(960,1134987379439861884),(965,3514721),(966,14020088513050473570349),(968,1143994578694602878),(969,1080944183911415920),(971,126034501659974905484714052),(972,3449189),(973,3481957),(976,3383655),(978,3449191),(979,3481959),(984,4686022496005346951203),(985,2271899778577775274351287710793772),(988,3006791),(989,963850593599782998),(994,1098977826827509908),(995,972894630654935133),(997,1860053722890649650),(998,80273342496870),(999,136904768790744),(1000,684627416702812184),(1003,25569468520),(1004,5608458778881888428056),(1008,810728206269186100),(1009,657604719426961424),(1011,1148555359906676895),(1012,633901773564526881900697657544),(1017,1860056470931357718),(1018,544992185599729686),(1026,10536337424),(1028,1148555360644874430),(1030,139102516584601),(1031,73752887527039391577047177),(1048,1117012568181407864),(1065,15385071003414905503780),(1077,77380661434358717948068013),(1092,1720444884832100431),(1098,69827377963043),(1105,128655344148649),(1106,77380587633871627382128813),(1119,633901773896676373164203933900),(1132,1031423831812808851),(1134,140203437473964),(1136,68725181423645),(1138,900818887359651892),(1140,983027757560231256948767637508),(1143,1080962875139153972),(1144,9371972920119111884869),(1146,959366238378991749),(1148,1116972980930379896),(1150,109959283810405),(1152,131949516365925),(1207,1540287703248683081),(1208,1540287703248683087),(1209,1556661),(1210,846776247090651269),(1211,210015244755006),(1212,188022327517206),(1213,75264229214926076983713827),(1214,210015244410942),(1215,3416421),(1216,279807698323500494243930701892),(1217,9408812373322977894601),(1218,3383639),(1219,900782054793994307),(1220,3416445),(1221,3121505),(1222,563017030879117392),(1223,68727664902236),(1224,68727664844877),(1225,16040476847),(1226,9445881522748195840181),(1227,77380661294731738014687439),(1228,116009819324548),(1229,188022327238678),(1230,1531274456680013844),(1231,3383679),(1232,3137917),(1233,99136086640974748669124625),(1234,309521886228302930912586989648),(1235,119858781192347),(1236,1540278906014392345),(1237,8744567407048492089396),(1238,8744711522236567945300),(1239,134702322122872),(1240,13208364209916567396422),(1241,8006697641899207491636),(1242,1121515614495211592),(1243,977365239832674376),(1244,977347095474798616),(1245,3137913),(1246,1148557009576755388),(1247,66527366447177),(1248,1026942224767164565),(1249,141303955308668),(1250,2271904730338006202848682145497134),(1251,140204712886453),(1252,2892119),(1253,3137889),(1254,3137616),(1255,1144036914724708510),(1256,1153060609539768536),(1257,9408979025203170181336),(1258,27918041168),(1259,22884876368),(1260,3375184),(1261,111225640025578959729721392),(1262,3514448),(1263,141295700902008),(1264,3800484190580187119638),(1265,17114120351),(1266,1153058408301666473),(1267,13134550210373355077668),(1268,17114218655),(1269,3416405),(1270,50583239802900),(1271,9335137996365948010692),(1272,73753182891143743537709225),(1273,23019094096),(1274,50583374020678),(1275,1153054008510218409),(1276,414377900331532308),(1277,13209008229611150827555),(1278,9445881522748867313852),(1279,46734747541533),(1280,6863004042621361627236),(1281,86871686496284),(1282,3481969),(1283,689132662241525788),(1284,69827377856597),(1285,8006697660043565269044),(1286,8117540287063462060180),(1287,7379386762146062336052),(1288,136905574195432),(1289,136905640345652),(1290,1121530462131003561),(1291,9187451436739129737268),(1292,9150274193224595308596),(1293,9445872508951536042172),(1294,1153060608666992819),(1295,139104663568468),(1296,139104663273524),(1297,8855126288044705611828),(1298,2150158270771006118241827568320546),(1299,139104663568436),(1300,11946762375),(1301,1098995419684708499),(1302,968384434159108228),(1303,11363748325148156264468),(1304,1153060609606779061),(1305,116558500888604),(1306,108209708009455645025157126),(1307,2089138),(1308,12752068743),(1309,11342700679),(1310,1556627),(1311,9445872513898734067869),(1312,9445872508951871586495),(1313,633901773675270397285614624942),(1314,1720444884228038718),(1315,9335025395928627650708),(1316,134153036538004),(1317,574473094970082794893887996036),(1318,1053947328648847525),(1319,1153060607593439420),(1320,9445872508949925167261),(1321,977365239832690760),(1322,2924885),(1323,972895731106521223),(1324,7969952819276588228755),(1325,8855464059666629992472),(1326,1144036914724323483),(1327,12752117929),(1328,3514709),(1329,1148557009912496360),(1330,1134990675222896664),(1331,1085495064887853192),(1332,1153060605445120093),(1333,3449209),(1334,4464580490782332067860),(1335,9408979020804788142269),(1336,210015244476478),(1337,1728678),(1338,9335052421375286984858),(1339,2105522),(1340,139654017376430),(1341,9445872513899808129203),(1342,22885113960),(1343,1044934630963486856),(1344,77380587593332631719485609),(1345,1589840493289127958),(1346,10478313616807741784076),(1347,77380144857947019029061768),(1348,1085478022457639048),(1349,4612231011163079073852),(1350,1711437685778194461),(1351,136904768659609),(1352,15348200035464847687728),(1353,193521630486605),(1354,1157562007659987028),(1355,118757524570133),(1356,13134568226422340083780),(1357,8560320698775009566884),(1358,12752216230),(1359,3449175),(1360,210562315862086),(1361,468418346611146760),(1362,3837337142482669453320),(1363,468418346611163144),(1364,1153061709319880926),(1365,2150145892881844370974053398265860),(1366,5111771407403575510474127448834244),(1367,76171182140357687318487176),(1368,1878069772278267964),(1369,68727664771132),(1370,563017029805277244),(1371,11990861078954968186946),(1372,13134635782615975370788),(1373,136901345706132),(1374,2793801),(1375,12581147876616525365316),(1376,76473561146694288360972484),(1377,137997232865342),(1378,28790456400),(1379,25703448656),(1380,3514711),(1381,128654874362028),(1382,139100368904325),(1383,1711437685778645084),(1384,1531270608053510173),(1385,140754200363189),(1386,4686036011203013828681),(1387,25569230928),(1388,140754468937960),(1389,2793564),(1390,193521630543945),(1391,2809948),(1392,23623245841),(1393,12544240884268099321929),(1394,810733700538114069),(1395,3121493),(1396,114860497212360430753120276),(1397,5192920853161189796119410466226348),(1398,9445818464106941120593),(1399,8855464086055177527368),(1400,8412616116498780954676),(1401,134705074340055),(1402,14020088513049064480837),(1403,134153036538020),(1404,136342998900761),(1405,77682671415708311308050484),(1406,124825649627337670324174870),(1407,1720506462113882234),(1408,69827377872988),(1409,12101573076290862891076),(1410,37783433282889047305846804),(1411,37783433354950489835978772),(1412,1711436585126035539),(1413,15200680126069894455316),(1414,940942028867007175288410374204),(1415,128655545508014),(1416,134152566579348),(1417,3023201),(1418,4169450606598893994032),(1419,13023869734385554604100),(1420,3837337142482669453380),(1421,4169419074803962814534),(1422,2924873),(1423,1098981675319574661),(1424,84121028829219),(1425,139104932995304),(1426,16980582632),(1427,109960827379793),(1428,9335097462319832473764),(1429,1531270608053706820),(1430,1531270608053313556),(1431,23623016477),(1432,140754603122926),(1433,1482815),(1434,1126004373065261210),(1435,1153061709319880894),(1436,188022327517254),(1437,8560320698775009263749),(1438,2007230),(1439,47834125090838),(1440,7379409246058533036055),(1441,139104932765849),(1442,136904768676053),(1443,391859901523468317),(1444,31133566511758590756929609),(1445,391859902194556957),(1446,1153058409375408281),(1447,68725181276189),(1448,68727664451613),(1449,14020088513050473963612),(1450,136904768684213),(1451,15790975944126590918748),(1452,38388006967749042185756720),(1453,9445818464106941358256),(1454,13208364209916567248966),(1455,1053962173398220835),(1456,12544348967910376710164),(1457,140754200232117),(1458,99136086640974748803276808),(1459,1720444884832100455),(1460,12544348966810663755796),(1461,38388006967750141697196080),(1462,3137895),(1463,16443228326),(1464,3121509),(1465,1607853794636169276),(1466,348491185633614272747359012979740235178194),(1467,118761685827731),(1468,881516070503235676836121051156),(1469,414379000178327572),(1470,103915996954748),(1471,9297870650066298150935),(1472,9003038032051945513128),(1473,841868142126996347231526092820),(1474,13356122247),(1475,99515734925349),(1476,2576140873485644109582156943425570),(1477,307042983687519092713074475045),(1478,117110606307481),(1479,972895731106332840),(1480,2089205),(1481,13208422760010325221446),(1482,1135032458544029763),(1483,12581165904211053658180),(1484,85837127803408787481796628),(1485,4686036011203080978492),(1486,14020088513050473963580),(1487,68727597760597),(1488,1458215),(1489,77380587606836832189718676),(1490,841876607301413200737071677508),(1491,69827377872981),(1492,15680218908594258329636),(1493,25703686248),(1494,544992735355617302),(1495,544992735355641878),(1496,1031442526463664276),(1497,7969930299079226622021),(1498,17114218662),(1499,572025880273813566),(1500,16040575151),(1501,103366240018453),(1502,9445872513900143747260),(1503,1080980467325198420),(1504,117661972086867),(1505,8855401035659521876039),(1506,7969952822025031950489),(1507,124807187701924),(1508,267426484283635822124312592404),(1509,1067447680156934276),(1510,25942836127355921462632720756362311845709443399697),(1511,15348186522466875359270),(1512,108202919607636519171989542),(1513,14020088513048594579485),(1514,1153061709118161007),(1515,1482927),(1516,1139548710138978476),(1517,13208364209916567396390),(1518,37783396443445195127889940),(1519,1359935),(1520,516135),(1521,9003002017000365129797),(1522,13208337187768912887846),(1523,13208332683068834390054),(1524,9445872510598051225709),(1525,520012606275053889263090484708921937035344),(1526,2089141),(1527,9445881514498905718956),(1528,1458351),(1529,4169432585602039595016),(1530,38387453524891685070815270),(1531,139103925936302),(1532,12544348966810663952413),(1533,1153061708312854694),(1534,73752444949314401467441285),(1535,1360031),(1536,2150183033198643116711202311913476),(1537,17114243231),(1538,9261364533069014925476),(1539,9298185943824139460677),(1540,136901815607460),(1541,14315051745353585434628),(1542,126035128867289459990429732),(1543,102762421323924269040902169),(1544,12101573076290862874632),(1545,382849953355243545),(1546,3837337138634042777608),(1547,1032498818955718821412696924228),(1548,140754200223957),(1549,1153061709319749822),(1550,633901773675243375687850434728),(1551,15053052129185043718210),(1552,64079746868077093224218708),(1553,111225344864159682825683021),(1554,138003206561990),(1555,968373436022988947),(1556,2515288693821595319438654726225964),(1557,896311993962717318),(1558,3969701444003846685828913103337775464681340994),(1559,69825095966782),(1560,1458335),(1561,1482911),(1562,136351589531678),(1563,186923084324932),(1564,23623065685),(1565,12818825246),(1566,1080994217999442092),(1567,572007735915692052),(1568,77078171589914098054824056),(1569,633902378470284645574051872888),(1570,9445872510600199241915),(1571,140204712845471),(1572,23623065629),(1573,27649843304),(1574,1026932878649893029),(1575,73752592536780543167471773),(1576,77380587633871627382005948),(1577,108203546837467972772864070),(1578,1144034165945630846),(1579,140204712902846),(1580,193521630543949),(1581,1720444884831658015),(1582,1657386792460812368),(1583,1603406818918072355),(1584,134152565792805),(1585,1724912744223948822),(1586,13208377720165357969481),(1587,193522435792976),(1588,208924121587772),(1589,14020097521898996146236),(1590,14314948152665208881180),(1591,105011884302428),(1592,126035128889807458127224868),(1593,572023680713687075),(1594,140204511707358),(1595,208915598762076),(1596,9003002018100078518420),(1597,1711436584052031547),(1598,1711436584052023325),(1599,1720444884831576111),(1600,1139543212715376797),(1601,210015244132399),(1602,1148557009576886460),(1603,633901773675279405034624770110),(1604,307042983687519092713074475052),(1605,1148557009375576286),(1606,1603340298196131876),(1607,1148557009375445182),(1608,1711436584051941421),(1609,13208337187768711176199),(1610,13208337187768912715823),(1611,4464580495730872451108),(1612,103915996545052),(1613,16980025492),(1614,13134568226422474448964),(1615,119687567256960416505995330),(1616,16980025508),(1617,140754602655920),(1618,25636626539),(1619,815241702440665116),(1620,107598235323386772811522116),(1621,13208337187768912502791),(1622,9003002018100078477460),(1623,9445872513900345000045),(1624,1720568580225843279),(1625,108312969494662),(1626,12101532526851450413073),(1627,940942028866989159237143601188),(1628,8634103167071704154212),(1629,76170185763930494244798588),(1630,13909313446075121041416),(1631,210019539738746),(1632,623995532318581461697774715028),(1633,3088743),(1634,77380661434357071633440949),(1635,70730204196258027646017668),(1636,15053047628335000698926),(1637,981902380337037398),(1638,140750106263727),(1639,140750106263711),(1640,1148548762098712766),(1641,122060220833990),(1642,626471413061316077540284399773),(1643,1148550411835916460),(1644,99135754586070623149162501),(1645,14295670941),(1646,123615801299355078483943430),(1647,140750106263615),(1648,140749300031549),(1649,9150670547930928717944),(1650,136904097587413),(1651,604183655912936430039030988932),(1652,604183655912936430039031259283),(1653,77380587606848379813331131),(1654,7708157486397782161131526119137362),(1655,69827377725502),(1656,9187505472788638302376),(1657,5192923331761572853468054506873006),(1658,69827377725500),(1659,70730204155725630730969234),(1660,9187577547977144311956),(1661,9408979025203170214076),(1662,77380661380308926490812592),(1663,111225787599528250737033264),(1664,23623344213),(1665,132506856145073),(1666,981897982155882520),(1667,140753260757118),(1668,954842291477553225),(1669,12654961887705280823366),(1670,1032496701269499159556171407428),(1671,126035128889807458127224900),(1672,959366236432547868),(1673,99516809453716),(1674,1135037413527748773),(1675,1080983771162443888),(1676,7859209291241918349444),(1677,4169459613798148735024),(1678,968391031363379333),(1679,1711436585126035547),(1680,8560262142083443769477),(1681,73752444949314404689027219),(1682,1711471770639106140),(1683,9445881521099331322062),(1684,633902378470293671467688763580),(1685,3514460),(1686,226507516321865),(1687,69827176546396),(1688,9445881522748665798861),(1689,14832050280),(1690,4612194980716322824228),(1691,33249297426094277419122710),(1692,23622967369),(1693,12544348966810663755801),(1694,8449581680389965160595),(1695,12027664488512367419431),(1696,13208337187768711651407),(1697,13209454081026391031887),(1698,131949516365897),(1699,104465551450281),(1700,1711498158918041660),(1701,1148538315999994054),(1702,23690420328),(1703,8121024604),(1704,1153058410180829337),(1705,139100368904345),(1706,68727664902173),(1707,136905372795096),(1708,136905372664009),(1709,23622918161),(1710,1556519),(1711,314474553079800153585719410768),(1712,77380661420845721116459182),(1713,572003886081220628),(1714,122609909424262),(1715,9187451443338951557268),(1716,131952670613609),(1717,140204713033918),(1718,206716307038281),(1719,1482918),(1720,9445872513900143747292),(1721,139104932995301),(1722,54708505568571483967103049),(1723,76473782561666368001245357),(1724,139104932995288),(1725,20771378191898562058808354532296720404),(1726,113263121064073),(1727,77380144830940816776732848),(1728,9187564043775264751768),(1729,15975150612950527803412),(1730,140204444647640),(1731,50583374020630),(1732,16980582616),(1733,69827377405981),(1734,972875386315767943),(1735,391859898771750932),(1736,463921344993206345),(1737,1556667),(1738,83571004317731),(1739,66527433400337),(1740,66528037634065),(1741,267426484283635822124312633364),(1742,572025876313972765),(1743,68727597760541),(1744,109962438058089),(1745,1728702),(1746,572003886081417245),(1747,12544240884268099248148),(1748,118761685827750),(1749,1148554810352271576),(1750,13577312604388730470417),(1751,7785431306752970793092),(1752,9445881522748464644268),(1753,508963388580765718),(1754,122608969900166),(1755,7969961829224555274374),(1756,792726454291046533),(1757,13134590746619634556964),(1758,14020088513049064284205),(1759,66527433498653),(1760,194071923400805),(1761,11275542556),(1762,140204444623077),(1763,118761685950662),(1764,97868213190790),(1765,235851083325462),(1766,9408979025202498994357),(1767,131957436178606),(1768,9445818464103182475345),(1769,50583642497046),(1770,17114800360),(1771,68725584355350),(1772,1589839395187032124),(1773,563012080996261948),(1774,136905372639433),(1775,9003002018649834406021),(1776,9187469459386929922181),(1777,9187528000683587739782),(1778,13135108711154384019491),(1779,1531270607113789465),(1780,8117540287063193264261),(1781,11946811561),(1782,1031427680908943508),(1783,2105510),(1784,1531292598487629844),(1785,1031423831812767891),(1786,13208364209916231598147),(1787,1153060608667254941),(1788,972888031773270164),(1789,140204713124056),(1790,9445872513900345000093),(1791,8449581680390569533588),(1792,9445881516149314142367),(1793,1153061709319807149),(1794,118761685926095),(1795,76775017775289307506557086),(1796,9371927892924904915102),(1797,1148557009912316094),(1798,9002984002601856114836),(1799,1121499673456427156),(1800,68913383953553574272401443),(1801,1531270607046877209),(1802,5192923331761572794913563709317252),(1803,111227706313118444069650467),(1804,136903493492905),(1805,1121530461124108441),(1806,1139477233762369571),(1807,8560081976655523029127),(1808,9335025395928628043977),(1809,1139528917520589001),(1810,959377232891158676),(1811,1153058408234393753),(1812,138003609223383),(1813,9445818463007429755049),(1814,8449599694788474871961),(1815,107598235323386772274618404),(1816,206716307038309),(1817,77380144857966262831538351),(1818,105181121517887267174752284),(1819,1148554810553671849),(1820,1067469673342738564),(1821,70125667467947571359850649),(1822,77380587498748243787522253),(1823,140204444418261),(1824,122060489294039),(1825,1720444885033427047),(1826,7379269648765816537155),(1827,1153058410180829385),(1828,69826370994238),(1829,9187469458837173674137),(1830,115465403821325875096985679),(1831,9445818463007429746864),(1832,70126147119328882568274118),(1833,72846230213462898058584265),(1834,67405584369311056089612424),(1835,534855084371945943980223701127),(1836,382849953355243540),(1837,8560081978854747472005),(1838,206716307021897),(1839,228706539577417),(1840,1531292598621872148),(1841,2089126),(1842,125906632220841),(1843,8560081978854747611269),(1844,1360019),(1845,7584014371),(1846,22951944259),(1847,1153058410180812953),(1848,140754200207513),(1849,59155838735760517916455815964602900548),(1850,24093073512),(1851,1878105506406219858),(1852,1148545459670949923),(1853,66528037642275),(1854,2883793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c1e284b91911 0x1e2c62f85251a86 0x1f4c3ee897f0f42 0x224c2a8864b0faa) (w 0x5bc42580091122 0x226c13e88291cd6 0x5f40bb8005076e 0x6f444288870396)) (q (w 0x183c20089f8800b 0x1d9c3cd85270b1e 0x130c18e80cd1b4e 0x227444888291116) (w 0x223431a84850902 0x193c32886571646 0x5f40bb82370ae2 0x1444781bd110a))) (q (q (w 0x188c5c740098d76 0x2444141cb8c42 0x223c2a68b448013 0x2d1444743b7800a) (w 0x1ac460c4527800a 0x221e002888f0c9f 0xc5c22d84b315b9 0x1ea44bf878b0a4a)) (q (w 0x227c2df85450f46 0x22444458893110e 0xedc293856b0aea 0x5f40bb81791106) (w 0x18dc21d80091132 0x5e6002888f08fa 0x15342b585751bc9 0x35420bec179111a)))) (q (q (q (w 0x25ec44e43b78c66 0x222c44987a113f6 0x220c0be85750f2a 0x223400488990a9a) (w 0x196c3d8417d82f2 0x22640bc888d0986 0x227c44e84130012 0x120435886b71116)) (q (w 0x1444786550ca2 0x149e0be80091132 0x130c708854f1125 0x2264358889f0cb6) (w 0x22440bc888d0012 0x149c319889d0c6a 0x120469a888a8f63 0x224444e87b10cae))) (q (q (w 0x5dc29386350c66 0x2444c8005111e 0x260be8179111a 0x2d7a0bcc41913b9) (w 0x12cc346417d912e 0x385c670869a8a4f 0x1b5c3e087fb04be 0x16fc3d587a10f4e)) (q (w 0x5dc0bd889313f6 0x227c03f81250176 0x6f444288831cf2 0x5de004889b1cf6) (w 0x220c73c8c73113d 0x22640bb888b0ac2 0x176a0bbc0091136 0x5ee303860f07ea))))) (q (q (q (q (w 0xb7c16c81db0b5a 0x6945fb47ab912e 0x1eac3d8c30304f2 0x225c4418e79046e) (w 0x1fee3c58b2e8f57 0xcfa0bbc7ab02ed 0x158470e403b8076 0x223c241888b1132)) (q (w 0x5dc004889b000a 0x2457c41778f56 0x36523d5c1bd110a 0x2214004889b02ee) (w 0x39d44fd4177837a 0x2444d81770a9a 0x2942443c8931132 0x12cc2984891858a))) (q (q (w 0x226c44b8a4112f7 0x221c0bb854d0012 0x5cc40384150f62 0x220c2b982371116) (w 0x20a44438177112e 0x22540bbc89d0f56 0x33023d8c0091136 0x13bc02c875101de)) (q (w 0x11cc23a86230496 0x10ec171827904ea 0x2234002888f08fe 0x19c40b7884b169e) (w 0x36543d8889f02ee 0x6f444280091136 0x1d4602d8aa682ef 0x22642b081f11125)))) (q (q (q (w 0x5dc35686b9113e 0x9f441484831116 0x6f444280091136 0x22723d8c005111e) (w 0x11fc44687b11642 0x9f44148005111e 0x6f444280091136 0x224c2aa81f08f63)) (q (w 0x46444e86b91132 0x466004889b02ee 0x36520f8cb6d16cd 0x2214004889b0232) (w 0x28dc44f4009837a 0x227208cc62f0012 0x212c4468b4f0d5a 0x1d409280e701de))) (q (q (w 0x5f412581a9074e 0x13bc27a827504f2 0x1eac41484730d3a 0x5dc002888f0232) (w 0x220c004889f0f62 0x260b1882e800b 0x1d6208cc30d0a2d 0xf742dc4163861a)) (q (w 0x5f61e989c082ef 0x33e20dec63319f5 0x384c004430d8c6e 0x16e63568e028a2f) (w 0x55a1a1c0f10685 0x122469e415788f6 0x1d6635c88908d3b 0x2f6a3d5c55117c9)))))) (q (q (q (q (q (w 0x9f400447b18aa2 0x20a61e78e3c900f 0x394a417c63b19d5 0x190c222484b88f6) (w 0x1fa626b87e8888b 0x33a2441c54f18a5 0x199469448858c8a 0x222e2bf8c28910f)) (q (w 0x3312446c63f1839 0x18fc679488f8d66 0x224e0ef8cb69123 0x40a2fcc6ad0bf1) (w 0x141207fc0ff001e 0x2212081c501075e 0x1aa44434501887e 0xeee1de83ba8a0b))) (q (q (w 0x207a1f5c40507d5 0x23e2202c8b700fa 0x11d2442c8b700e2 0x3282443cb771332) (w 0x4c07e48958312 0x13041d14897801a 0x5c67b4899896a 0x22763b7896e9137)) (q (w 0x183a142c0050509 0x2c8a119c5ad0466 0x1d8c5f3489f8ae2 0x27ee1ea868c9383) (w 0x16f45764a418682 0x10dc083846c94a3 0x15c43284aed869a 0x104c2c882ca95f3)))) (q (q (q (w 0x203c03683129643 0x150a407c62f005e 0x2d7e28a8b4f869a 0x11a41ba842d17c5) (w 0x1f743a587d3130a 0x2f8e49e8cb896db 0x68a5f2c6650c61 0x300c43f40438086)) (q (w 0x3076083846a9807 0x1cdc38686bd086a 0x1e12614c005064e 0x314e2c88add181a) (w 0x11d423983f714b9 0x4c006810094bb 0x31ce1a6846c98bf 0xc6c65bc5930a41))) (q (q (w 0x3e468c4cb98c2e 0x118c1bf845e998b 0x110423c437f998a 0xe8c25d844a99d3) (w 0xa1600286cb050a 0x27ac2668af50895 0x1b9c06a4ceb9312 0x1c0206ac0050d7a)) (q (w 0xca607886450652 0x14c235ec24311e9 0x1c0626586e7882a 0xecc18784eb08c5) (w 0xd0423148f5874e 0x33de30b846a99e7 0x256267cc5591271 0x2c3c5be88611b3e))))) (q (q (q (q (w 0x7040e481a70a9a 0x18bc47a806d05fa 0x191446c819104da 0xafc24586bd01e2) (w 0xbfc3504cfb857a 0x132c5cd896105e6 0x257443089590abe 0x16342c4893d121a)) (q (w 0xafc14e848b0912 0x69c13c4d19857a 0xafc322899911ea 0x1af468c8b0f057a) (w 0x266607882f319f6 0x4dc1d484a719e5 0x5a44cc843f0d9a 0x122435e80f10c8a))) (q (q (w 0x4de67d82bd055e 0x3c4322880f11e9 0x191409b8a48894f 0x69c0e0413781e2) (w 0x203e55c8b9c8d9b 0x492341c6831b75 0x4dc0788999837e 0x71c70f84a69573)) (q (w 0x64415e82bf0d7a 0x129c03f8500894f 0x4dc17e8191038e 0x129c0d88124894f) (w 0x4dc5c680f11572 0x228c36681da894f 0x330447a83b500da 0x129c136862f048e)))) (q (q (q (w 0xaec15f82af057a 0x1af40788645171a 0x10544874137826e 0x7a42d042af8832) (w 0x129e30b85250a42 0x5400880170fc5 0x1aa455445a19036 0x80c10585f08d9b)) (q (w 0x23d630988889037 0x140255cc9cd16cd 0x28925c6c0e51be6 0x149429183c50b2a) (w 0x198434a4cc1800a 0x33ee085876499e7 0xd6268cc10b08d5 0x18ac23147418e82))) (q (q (w 0xef4285461f8c3e 0x1ad44e84d298a1e 0x4ae002812a93a3 0x2e225e6c0051799) (w 0x140054b89800a 0x1b0600286c08017 0x1b2a555c0051555 0x1436146cb800a)) (q (w 0x1b2600286c88d87 0x1c52389c0050e25 0x143884715800a 0x1b1e00286c68e23) (w 0x23a20e7c005039d 0x1451248e9800a 0x11260028448944b 0x3372395c0050e55))))))) (q (q (q (q (q (q (w 0x10043074005800a 0x34d62018a2499bb 0x34f6421847f1265 0x34f423e848b106d) (w 0x36560d481c69a7b 0x121441a4de580da 0x39c47c4e03922e 0x1cfc3bf40db81b6)) (q (w 0x140a3bfce3501cf 0x1b243894e118942 0x381e26b8e069c27 0x2ce05880b302b5) (w 0x380a70bcb231089 0x252a701c6491a7a 0x38762b885751786 0x387e2ba807f0391))) (q (q (w 0x38d648984151041 0x145429283670a8d 0x1e943fb897f0aa6 0x104c4b143678ff2) (w 0x38f62b685671222 0x1a3c66a86291bd5 0xcc09d815099ab 0x2fd2729c00f006e)) (q (w 0x39ae28a85bf0a9e 0x68a381c6c90e05 0x78273ac7110e0e 0x15ac3e74e798aea) (w 0x39fe25a89ec9cf7 0xf8c740c6cb0745 0x9c19180b1009a 0x112c23489790a0e)))) (q (q (q (w 0x27ac54f878b089e 0x10bc3fb87f90ffa 0x100c1a483749d07 0x12841fe8d049d0b) (w 0xf643568d6b1836 0xafc31f8c85138e 0x110c2394e8785c6 0x3a2e2d2860e9d13)) (q (w 0x139a1e9c3d313f5 0x27ee344868d0cce 0x70a537ca6f1ad5 0x29ea746c1c7005e) (w 0x1f644194a7b8c52 0x31442b47d99082 0x267c4444e8f819a 0xd2423448898fa6))) (q (q (w 0xd3c00281629d23 0x2c406a4005869a 0x58e0d28aca81ab 0x2372565c27904ea) (w 0x1a9a0b1c27902c6 0xc6474048dd85ba 0x3bc244845c9d27 0xb41cb4e95866a)) (q (w 0x22ca74bc33508ba 0x14d274cc955046e 0x161c1d585330076 0x1ce41ac403b8b16) (w 0x2f744304e9b8ea6 0x163431f868897bb 0x28044594e9d8b0e 0x3a7e0ec81d70aa2))))) (q (q (q (q (w 0x3c40748bdd123d 0xba427f4bdd8176 0xed41d889611a0e 0x13442c88d7a9a0f) (w 0x18cc3444d7b8552 0x3a662aa8e989d43 0x14c2751c62108f1 0x196c29e4ea58832)) (q (w 0x3aa613e88cc9d4f 0x161c19986410a65 0x16347504eab8b16 0x306448f4ea18b0e) (w 0x3abe26285309d5b 0xea112c6350449 0x289201dc635168a 0x1ac43504eb18b32))) (q (q (w 0x1cce06f87329d67 0x1a8275ac6b71d41 0xbdc180858d0b12 0x106436989da9d6f) (w 0x168410f8e990da7 0xeac1da83b1046a 0x255475b89610b7e 0x3ad275cc8b3046e)) (q (w 0x257475c895905fa 0x105e20b8b6a9d6b 0x279432b890d0a9a 0xd341ba4b6b8b7e) (w 0x16fc2ab84169d73 0x121c5d3891e882f 0x16fc5b58417121a 0x1b4e2df86d2882f)))) (q (q (q (w 0x162c2c6843b0c61 0x1b4a5b5c6450486 0x258420b89591d32 0x168411b89551d6e) (w 0xeac1da83b1046a 0xc0475a821f1166 0x16863658740882f 0x1a1a20bc4171291)) (q (w 0x1b4e2c3858d0c66 0x25740eb8b7d1d39 0x18fc273868e8e83 0xed41d5858d12ba) (w 0x37c0924e998b0e 0xca612183289d3b 0x75c49e8a010a69 0x7662c5858703b2))) (q (q (w 0x1cca2c5ca7308e5 0x190c0ec473381de 0x7ac29141d9927a 0x3aac4864a0183ca) (w 0x29ce2a88559127a 0x25ba531c63314c5 0x3ad64c2899f12fa 0x1c92369c6d312b9)) (q (w 0x130c3694725869a 0x42c4bc46d38966 0x3aee02c84749d6f 0x3af64c287a10e49) (w 0xd823dfc7150f7d 0x7644594ebf80b2 0x3b0e2e18a249d83 0x3642762c65b0ced)))))) (q (q (q (q (q (w 0x247c497890d0da6 0x122c242848d1292 0x2b644ae4d918cae 0x2434240892e95b3) (w 0x357c5838413085e 0x25242a7865b0da6 0x247c4b08591019a 0x18d431b8b31127a)) (q (w 0x2b645698651119a 0x181c4aa8d91107e 0x195c2c38589082e 0x36462df8ba695b3) (w 0x258435d89551292 0x2b6435b895d0d62 0x3b1c547891e9d8f 0x104c2874ec7907e))) (q (q (w 0x155c1c8893c9d93 0x196c486803b0826 0x1aec4aa89490b7e 0x247c26186b112c2) (w 0x2b6435b895d168a 0xef40148c288077 0x148433a835506a6 0x14546dd8883014e)) (q (w 0x3aac49e85910a9e 0x196c476857d123e 0x1e943fb898912fe 0x1ff43c58ec9121a) (w 0x16fc14587f9153e 0x2aaa014c5bf174e 0x220c5ed8325009e 0x101c58387a1093a)))) (q (q (q (w 0x3343f287eb081e 0x153c4668675134a 0x195449e86390b22 0x247c24082250986) (w 0xa44978b450076 0x196c4a485bf1d8e 0x1adc4b0895512ba 0x23b42be86b10d76)) (q (w 0x1e845a7402995b2 0x143c55c87830c22 0xee2df84130aae 0x1e12192c07f0735) (w 0x1b2438443919a1e 0x2b12476ca350afb 0x341c7594ac58826 0x2b662c4858d12c2))) (q (q (w 0xa44aa85711165 0x24342ba88b29853 0x357a683c0a70826 0x341a755c5910826) (w 0x164432d80290a9a 0x1ac44b086bb12aa 0x25bc30b8b4e9a0f 0xa2c3fc8a9f0f4a)) (q (w 0x3b2e26588609d8f 0x1b4e3698ead125d 0x3064497803b15b1 0x3a8434382c509ce) (w 0xeac2c6895d0c66 0x30a44a48587076a 0x340418e83909d43 0x153456c8c19123e))))) (q (q (q (q (w 0x2434750856b127a 0xe4661480290aea 0x16fc7558ec70da5 0x25242a68ea10722) (w 0x24342b5893d1852 0x45a1c8c0290aea 0xe444594117863a 0x15ac683893c8723)) (q (w 0x1adc4ae80291292 0xdd2014c3911166 0x13aa1c8c521163a 0x1b4e22d8d6701d6) (w 0x2b662ca85931449 0x2b9e33a8ae715c5 0x2d3a550caa116cd 0x2a843fc86170f4a))) (q (q (w 0x2c761a685bf16ce 0x1f1e05d83170f8d 0x3aa202bc05706c1 0x1d0601489590e82) (w 0x334614c31d08a1 0x132c0b888609a0f 0xec41d584290a62 0x1d0401489590802)) (q (w 0x181c2a685730757 0x105c2c385890c16 0x22ca3a0c8b30d66 0x16243038ea18ae6) (w 0x2562756c4170b0e 0xeaa766c02904fa 0x182c303854d1d5a 0x255420b85870b12)))) (q (q (q (w 0x13b473e43ab907e 0x3ab601489590c96 0x256475685511d81 0x162420b86090052) (w 0x25644a48ea90b0e 0x130c6ba4ea98052 0x3aa675489549d5b 0x256456a8b6b125d)) (q (w 0x3b2c5cd4b6b8052 0xa44ac829d057a 0x3ab45b5891e9d83 0x252449e8ecd119a) (w 0x258435c895d0ace 0x22cc01489590e82 0x1a523a0c9551d52 0x3a84486493d8b92))) (q (q (w 0x20fc1d58ea90e82 0x1b1c3d643ab92aa 0x2dae31e8c788e83 0x23d61f188f508d1) (w 0x1b2a63cc4370d85 0x19da750c107021a 0x2522754c65f0542 0x3b2e01489590aaa)) (q (w 0x78c2f543ab8756 0x34cc3474ecd8be2 0x9f4466863f16fa 0x161c0eb858d0756) (w 0x257441f802912b2 0x2df6265850a83af 0x340448f8cdb10c2 0x256432587dd0f16)))))))) (q (q (q (q (q (q (q (w 0xeac13e88cd0052 0x20fc014895903ae 0x16242c68c7483af 0x16362178cea8757) (w 0x75c0148bdd12b1 0xe2c1c18536907f 0x20343488e988707 0x75c338863f057e)) (q (w 0x18442a246918486 0x34ce2df8b6717bb 0x1e8413c81a11292 0x29144a44e99933e) (w 0x3a664cf8e9905a2 0x2572767cb2f123d 0x1f4a768c60b0d72 0x25644b0864b1d32))) (q (q (w 0x1e2c7674e998052 0x5bc3ee864510c2 0x20fc760864b1492 0x25640eb869112ba) (w 0x3b42348c9610052 0x143c4308401151a 0x162474c895502de 0x26240eb84170b0e)) (q (w 0x192c3ee878b0faa 0x25644b08691119a 0x5a427f46918052 0x75c1da83b10756) (w 0x15121d5c69108ce 0x492348c209041e 0x120c6fc483f81de 0x5bc597886092bb)))) (q (q (q (w 0x192c4ac496183ae 0x10041cb4df98052 0xb8c17085029d33 0xed41d8877504f2) (w 0x75a760c1d708fe 0x1e2c4b047338e66 0xd826fccdf90fba 0x11d40d4873312ba)) (q (w 0x11fc21d83b11d82 0x24bc6fc891f03ae 0x279a1d5c8b30756 0xd8423c4733863a) (w 0x37e60b781d693cf 0x2522760c47f0ee9 0xa44ac81d90aa2 0x76645983ab0a9a))) (q (q (w 0x2b444f5878512c1 0x7642178861119a 0x3a220ecc92f1bf2 0x3a7c35981010a06) (w 0x25240b48607006e 0x120c4ae89550392 0xec42c48ecb00fe 0x256420b8587076a)) (q (w 0x22cc1d5854d0052 0x15644a441d783ae 0x7646fc81d7121a 0xa44ac84470756) (w 0x247c539894883af 0x1534014895903ae 0x13406a40298756 0xc8c654844a83af))))) (q (q (q (q (w 0xeae1f4828a83b3 0x167433b43b188d2 0x105e619887e876b 0x254a2c3c65f0ced) (w 0x326c4a145898bd6 0x21b44f488d490c3 0xc7c1a48e809167 0x24366a98868919b)) (q (w 0x20b44228e87108d 0x34cc5f08a44923f 0x25260148bd8925f 0x255632c8cbf04e9) (w 0xa413a82d90dc9 0x12f42678e808dcb 0x243442344cf819e 0xf8c1f485ea921b))) (q (q (w 0x258618c83a292b3 0x29ce2bf8acf12b5 0x1f2a5ecc66318b5 0xc6446680050cc2) (w 0x16061842f063a 0x143a62dcc9b1059 0xa1c34c4ca987c6 0x32a444c4cbf8cc6)) (q (w 0x1d3c08c4899994a 0x36c208cc349069a 0xa416e4d538052 0x133425d875285bb) (w 0x25864b0844a899b 0x112c234802703ad 0x1f543e989eb130a 0x24217864b175e)))) (q (q (q (w 0xd3c46641d79b7e 0xb8c62b48cd8632 0x1a9c3148a369b63 0x3a1e17186a29bf3) (w 0x14ca74fc8d50cca 0x3042674ecb8c4a 0x23543568e9e899f 0x9c46685a09d3f)) (q (w 0x3b3e2d9819a8b43 0xb920edc02903b5 0xa430042e58052 0x2bae0148aea8c03) (w 0xad215cc0290571 0xa455642b58052 0x2c3e0148b0e955b 0x2932158c0290561))) (q (q (w 0xa45fb4a4d8052 0xade01482b697ef 0x2652175c02905d5 0xa400849958052) (w 0x290e0148a428023 0x5a00ac0290029 0xa444840178052 0x335e0148cd69123)) (q (w 0x340a2fcc0290bf1 0xa46e64d038052 0x223e014888e9b9b 0xa32663c029198d) (w 0xa4451428d8052 0x226e014889a9147 0x3352565c0291595 0xa446e4cd58052)))))) (q (q (q (q (q (w 0x29be0148a6e91bb 0x99a014c02902c5 0x130c5364163961e 0x3b4e00887e09da3) (w 0x2e1e6068b870cf9 0x234a636c6c718d9 0x5c3c04ed59d3e 0x2e1e4c48b869daf)) (q (w 0x1f5276cc16710d9 0x2e1e2c8864b170e 0x3b4a76dc1a5161d 0x14d2769c017002a) (w 0x3b762b3818d0b52 0x14da76fc16f10c5 0x3b862b3818d0b52 0x7220d6c0bb0359))) (q (q (w 0x27da771c33f00ea 0x3b9615f86ad111e 0x722501c1691405 0x64c0e24ee7831a) (w 0x324e6498a349dd3 0x3b5e00880151dad 0x14921a7c34f08d9 0x69c0e24eeb8a2a)) (q (w 0x210406688ce9ddb 0x2094068882c9ddf 0x33441c4ef195ca 0x3bd6752880a9de7) (w 0x71a3b1c76316bd 0x14a277bc2390ae6 0xb740144ef98b22 0x351e16e8d469df7)))) (q (q (q (w 0xd3a44ec9eb1139 0x64457b41118222 0x624372434f8c86 0x28d628a8a349dfb) (w 0x2eba55fcabf08a1 0x12cc4e38c030216 0x8dc2ec4c038986 0x35ac18183fd044e)) (q (w 0x213c17186ad058a 0x8c6018ed511a6 0x353c261891f098a 0xc0c11580289807) (w 0xb0c0144ed585c6 0xa617186ad1daa 0x8c5cf827d108a 0x29bc1814c039806))) (q (q (w 0x29b277fc2e3046e 0x3bfc43141d783ae 0xff427f4a6d90ce 0x219a77fcc1b166e) (w 0x10644014f0182de 0x5bc0b9850f14da 0x1f743c58f010d5a 0xe6a536cdc30c96)) (q (w 0x13145364dc38ae6 0x29b66018d4f0986 0x4400b80150031 0x3c0e32e87569807) (w 0x28a2782c40106f9 0x15cc2154f078486 0xe7a784c39b072e 0x2fdc1814f0b8856))))) (q (q (q (q (w 0x42c61d82749e1b 0x3c4616c81da9e1f 0x2ebc0858c3b12e5 0x211c13e884711aa) (w 0x13140eb4f1394da 0x21a20ebc8d5121a 0x75c4b6490d898a 0x29b47898113173e)) (q (w 0x5bc4ff886883af 0x3c4c53681d7085e 0x24541a6895083af 0x3c4e62d884494db) (w 0x34a475083e30745 0xc24065850f1872 0x3c545cf8f129e2b 0x1f743c58baf0176))) (q (q (w 0x192c3e9898508d2 0x326c20b4f17885e 0x148a789cf130216 0x335428a817f0b1e) (w 0x20e431f8ca1112a 0xd3c42288251076 0x6fc1cb4cd59932 0x1ae42db83d10372)) (q (w 0x328444a8a310d1e 0x335408584170c7e 0x3264121834f12aa 0x25fc5d781d7088e) (w 0x192c3e9899f0faa 0x28ec3bd41bf862e 0x42c56680e110de 0x6fc41988551226)))) (q (q (q (w 0x192423384931e26 0x26142348347088e 0x11447688baf0fa6 0x3c5c22784c50966) (w 0x192c3ea89eb085e 0x1cac66a41bf8046 0x25fc0df8e91063e 0x1f4c4c284690612)) (q (w 0x12cc22883c31da2 0x3c5c22784c5096a 0x192c3ea89eb085e 0x42c76c41bf8046) (w 0x2ebc0df882d109e 0x10bc78b844f098a 0x6fe32587d513d6 0x99c0c482430dc9))) (q (q (w 0x2b365998bb6882f 0x2e8a599cc9b10cd 0x25825d1c63f057e 0x1f2a267c4cf0d96) (w 0x228c0e441198232 0x25860c88e650ada 0x30606780c1099d 0x353c5cf84c51665)) (q (w 0x6a454440cf82de 0x2b8442a8863099f 0x200c00c878b1ab6 0x353c32584c50fba) (w 0x3c42599c16f02e6 0x4745994cd585be 0x8c06780dd01da 0x36fc42740cf837e))))))) (q (q (q (q (q (q (w 0x6fc067816f1667 0x6fe18f8e92819f 0x2fe05f80cb0d95 0x10bc32d84bb0231) (w 0x14540ec40cb8612 0x32a08cc97f13d6 0xc7418388cd0482 0x90613e87d08197)) (q (w 0x1332749c5c70bd9 0x112c06180d30d86 0x150473b4ed188a2 0x1334065873906b2) (w 0x196c2c682d10976 0x267c14583e91da2 0x27ac4c28469009a 0x384a065c42f100e))) (q (q (w 0x36f465f80c301a6 0x83c0658b9b089e 0x267c234828b009a 0x1f4c4f58989130a) (w 0x192c4038baf0faa 0x75c217865b176e 0x364c0ed40cb819e 0x134365889886b3)) (q (w 0x114423480c301a6 0x27ac4c2899f0f16 0x2ebc3ea87d30fba 0x75c217864b100e) (w 0x18ec7654541819e 0x16366b885670b4a 0x2266746819f0385 0x1314466810f1405)))) (q (q (q (w 0x11a42a08307096a 0x10bc32587d3130a 0x5bc42e410f975e 0x280e0b78854919b) (w 0x1fc2b98e7d0731 0xd1c18b8a031dbe 0x23325d7c42f15a2 0x43c5d7892f15a2)) (q (w 0x1e844cf878b08d2 0x1f4c3ee89eb130a 0x75c217864b0faa 0x20ea087c541019e) (w 0x3a441a684b50e56 0xc1c18f842f08d2 0x1ae4181431f8786 0x59c437472b846e))) (q (q (w 0x20cc42a810b10df 0x169473e81b8975f 0x20944208c810ae6 0x2ebc259827d108a) (w 0x10bc2348347098a 0x1e2c18f80cb12f2 0x192c3e989850fba 0x111c32484670926)) (q (w 0x32e0678541021e 0x32c4978ca91d35 0x1e841e18307096a 0x1343ee878b133e) (w 0xc7c4bc842f08d2 0x43c32587d3130a 0x1d4a065c1d70a82 0x43e0d180cf8e0e))))) (q (q (q (q (w 0x353a0ebc41d0bb5 0x251a065c0230196 0x160c2c081a10a8a 0x1f4c3d08277063f) (w 0x24ea2a0c0cb0c96 0x2ebe0bf8191191a 0x1502654c27d1079 0x192c3ea861b047a)) (q (w 0x32c2c1842f0b0a 0x219406388428197 0x14dc0bb803c847b 0x150658985f082ef) (w 0x23046c9c03b1191 0x25e478a84689cef 0x39f62178ac90f16 0x3a464728b1b118d))) (q (q (w 0x26144bc810b1165 0x188c5098d010f06 0x3a4674888ce9167 0x234c2b8856b0986) (w 0x23042488dfb0caa 0x58a768c467088e 0x90c3728bd70312 0x1f1437241638176)) (q (w 0x3c4631c87c58486 0x83c636c1eb18d9 0x19e433a82871e27 0x196c26189770516) (w 0x15d450986509e2b 0x234c35b8d890922 0x39f43f787fd1e2a 0x111c09e816f105a)))) (q (q (q (w 0x1e2c6244e7d88ce 0xb444bb87fd1d06 0x18d45098275118e 0x3a0e26288bd0c46) (w 0xd244f58f030181 0x361c3c2813f009a 0x196c2858ab313ea 0x30621784c5117a)) (q (w 0x4fe44f8d93119d 0x386c46080c111a6 0x39f44278ef11d06 0x25aa060c16311a2) (w 0x37ac587416397da 0x90c0b1863904d6 0x15d476841638176 0x5bc41688b30ca2))) (q (q (w 0x3a42459c8d50d62 0x2be470d8a0b0ad6 0x28dc3118d850ca2 0x22cc4278ef1098a) (w 0x58c46888d50d62 0x23e2060c0cb0182 0x69433641639452 0x6fc228466d8c62)) (q (w 0x364e66a82729417 0x58a73ec18919a9 0xaf44ba841701c2 0x30220b1c2430196) (w 0x25cc5eb82b51cfa 0x335452f416382c6 0x105e15d8b0f056b 0xb443b0899f12ed)))))) (q (q (q (q (q (w 0x10bc4d7897316d2 0x2bda5ebcbed12d6 0x219420b8bd71dfa 0x30225ebc2430196) (w 0x2f5c20b86e50312 0x58e060824302c6 0x2b825ebc4c316f5 0x2e0a73ec9791392)) (q (w 0x3c524e0c8c71382 0x1d84530899f0fde 0x39da5c1c4c3089e 0x227c32888cf0aea) (w 0x2e0c50988d30d6e 0x22ce217813d1166 0x15c41818aff0c0d 0x19e4467829d046e))) (q (q (w 0x1fbc2c78afb0b22 0x1d845308b07133e 0x231c2688b690cb6 0x23ba57dc6351426) (w 0xa2c7218e1d1422 0x2da43b0899f0d8a 0x2324217846709a2 0x23043b184509423)) (q (w 0x15ac2ba88c715e2 0x1adc44f865111de 0x10bc4648a1111a6 0x10bc57d80cb11a2) (w 0x27023b1c0cb11a2 0x15d446488c11aba 0x1ac45c886510ad6 0x213c3b188d505c6)))) (q (q (q (w 0x3040b188d11166 0x2d9c46440c18196 0x1d8e0c68b2882c7 0x23e2459c07d1ded) (w 0x16fc5c949c180da 0x16942b385349423 0x2bfe2d981da95f7 0x11145e38b2903b5)) (q (w 0x7140e48211056e 0x64403f856d0423 0x76c4428eec9707 0x2ca41238039061e) (w 0x99c5e382690a72 0x11162b68191088a 0x2e92594c64d0391 0x842137c26f14aa))) (q (q (w 0x16441c842118322 0x3a4a6aec4131727 0x77c2f64e1d98fe 0x14d401c8e388bdb) (w 0x8040ed4e398a72 0x9140c481da9cef 0x2cfa741c26b04ce 0x2542748c40706a6)) (q (w 0x165c7584e938d62 0x2e5e5cb844a9d63 0x2e5c530861116ad 0x33025abc5910896) (w 0x39cc2254cc18c22 0x3b46162884e9ce7 0xbaa776c419103d 0x10bc5a442eb85e2))))) (q (q (q (q (w 0x2d261d385b685e3 0xc5277bc7a11361 0x84457d807500da 0x23660c888d90ace) (w 0x2bee2d3832f0a6d 0x38e277ec4a109cd 0x12425e3cded178e 0xc745cb4e398aea)) (q (w 0x3c5624689e4972f 0xac416085d515d5 0x114412a85249e2f 0x9564f5897f0c36) (w 0xd8a5e4c0bb1791 0x3c661cd839f07e2 0x34da78dc34d1105 0xcdc29b4f1d86a6))) (q (q (w 0x2b2a78fc56d0326 0x5fc6dd4f2185ca 0x3c965c283109e47 0xc74209834d157d) (w 0x3af43c14abf885e 0x3ca65b3894c9e4f 0x21925abc31d16ad 0x96c2914f2b82ce)) (q (w 0x3cbe12b867c9e5b 0x27fc798c16f10c9 0x30421788431e67 0x1e146804f358196) (w 0x3cde066844f13d6 0x3ce621789690986 0x3cde261842f1e6d 0x32c0608f391e69)))) (q (q (q (w 0x167e3a0859e9e73 0x1d0620989f312dd 0x3cee261842f1b0d 0x21044b38d8b1dbd) (w 0x3cf635d86b10182 0x44467a82530009 0x3a4c4ce844b08d2 0x1e0c4f5898510ee)) (q (w 0x104c3a085070f0a 0x2152002c4c3085e 0xbec0b78b3d1c36 0x1784583411181a2) (w 0x130c217865b0516 0x15d42468e3a84a7 0xd1c2008253122a 0x267c3c284690a0e))) (q (q (w 0x113c3b089eb130a 0x10bc0b480050222 0x130c79c86b10182 0x211c6c8883a800b) (w 0x3ce43588f3d000a 0x94c28340058012 0x1d844f5899f0f0a 0x446261842f089e)) (q (w 0xd344b786111a15 0x2cf2129c5bf163a 0x244c70d899d85f6 0x1aec4b2894f04a6) (w 0x10bc00289df108a 0x1442002cf390196 0x1e142854b1d8832 0x10bc26189ec9a17))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c3fe892e9c77 0x21fc75b87731592 0x219c4b28167129e 0x10bc06589df13fe) (w 0x3ce435d80051e6e 0x10544eb40058182 0x5cc432881f15a2 0x362c7984eb782de)) (q (w 0x141c2de8dd09e7b 0x374632d828b0cea 0x207a79fc4210c1d 0x15ac38f4f4182d6) (w 0x2d5e2618b569e87 0x25427a2c1811449 0x2be46e88623146e 0x252a6e8c94b046e))) (q (q (w 0x163c66e4f478ae2 0x3ce40028dd09e93 0x27ac3c28761133e 0x130c5718a610fde) (w 0xbc25abc42f16ae 0x1b525abcb570986 0x130c56886d58552 0x20ec78a89089ba3)) (q (w 0x3d366c58a029e97 0x3d347a7ca371229 0x15c478a86510c46 0x2bbc6e88a029ea3) (w 0x146c2178f151ea2 0x2bac1c98a869ba3 0x2e4471b4aeb8c1a 0x2bac2de8ba7108e)))) (q (q (q (w 0x27942ba851b046e 0x2d5c0608dd11066 0x373a7a8cf39000a 0x2ed47438b31034a) (w 0x19446e7c6230c3a 0x21046c888471ea7 0x374441985751ea2 0x140608b571e96)) (q (w 0x34540e14b579e72 0xe9420e81a10c1e 0x25442ed85150a8a 0x16f411b851b146e) (w 0x113c3b087a11326 0x8dc575842f019a 0x3cdc5ab4d158a36 0x5bc42d4b578182))) (q (q (w 0x1dbc4f58bf91ba3 0x3c54483893912de 0x2fe62178f431072 0x3027a8cf431ba1) (w 0x1479c8b5717f2 0x3c025abc0c11e6e 0x244c4a7834d168e 0x1406088451e2a)) (q (w 0x250a5fccb571e72 0x15ac4b2894f157e 0xd9424886570ae2 0x372a55fc467088e) (w 0x2f6c43f87a90216 0x70c18181a105c2 0x183c2dd81f703f6 0x176c4a783a5083a))))) (q (q (q (q (w 0x8dc57585bd1326 0x42c73e4aeb8a36 0x59c0b8887f1042 0x2bac4b289ff10ce) (w 0x1a4c21786510c46 0x3d0c4a189e50aea 0x44c0668abf1226 0x3ce400280c117f2)) (q (w 0x13141784aeb96ae 0x244c4a7816f10ce 0xac44334bf99e2a 0x34544c98303098a) (w 0xb8c7a98b31046e 0x3d0c4a18bf9108a 0x15d4328862313ca 0x33455f891312da))) (q (q (w 0x3d0c4a18bf9108a 0x140608b5715d6 0xd4c74040059e72 0x29144a64abf86aa) (w 0x2d5e00e837895d7 0x33cc1aa8209021d 0x220c5228d331e3a 0x10bc28a85bf0232)) (q (w 0x1ff43b987a70ede 0x43e4a689791592 0x2fe63d0899f125d 0x1ae44b188f7021d) (w 0x32c002867113be 0x34560b3887c821f 0x21940878dcb8216 0x10bc0608f3513fe)))) (q (q (q (w 0x101c600410f8196 0x46c287801f0826 0x1bd44f5878308a2 0x12d43bb876f130a) (w 0x2dec4b189790982 0x10bc06688f70d72 0x21940878dcb1803 0x3042178f3513fe)) (q (w 0x3a2a087c0cb000a 0x38f420c8963046e 0x27ac3c285090802 0x5cc56884c5103e) (w 0x38f6217816f10ca 0x16c41978ecb0d0d 0x36c44b54e8b8c76 0x6e42eb83629d97))) (q (q (w 0xc0c30685a517ee 0x244411b85730c1e 0x100420c841512c6 0x13144f587850a12) (w 0x59c40f886515a2 0x111c51d82e102d6 0xc0a0dcc42f08ce 0x8dc2d68f1d99aa)) (q (w 0x12cc4b1868d1e73 0x5c440f8b7b1cfa 0x363c4324e7d858a 0x6e443e810b1cfa) (w 0x44c2338493019a 0x43c79a81b9888e 0x43e00280c10196 0x282a249c07d0391)))))) (q (q (q (q (q (w 0x1e0c4f583eb0a2e 0x39fc209850f0f0a 0x1adc00243eb885e 0x3d1c3284005821e) (w 0x282e44f88408a2f 0x39ca73ec5750ca1 0x27ac4bf82550cb2 0x39ce248865284ab)) (q (w 0x21a279ac25b1b75 0x2c4c2874f4781a2 0xc7412a4b138bd6 0x2d1c3b78f510a2a) (w 0x18cc217834d12de 0x104c5a5885c84ab 0x18cc12a851702de 0x119c22383651ce6))) (q (q (w 0x95606080050c66 0x20444f582af13a9 0x21540b984c515a2 0x194c2ba849102de) (w 0x111c12a8af90ca2 0x304319842f08ce 0x38e43294255800a 0x18cc08985178ca2)) (q (w 0x8a71cc44708ce 0x16e416e425584aa 0x26f27aac6a31ce7 0x17d46934f57858a) (w 0x139c1d784a10d3e 0x18cc4fe8505137a 0x18cc328816f0cca 0x1a841fe8c1a9eb3)))) (q (q (q (w 0xc741374c1b8cca 0x3d662238f5884df 0x223444b81d11b91 0xafc1218c9b19e2) (w 0xc1c0df48978d6e 0x25563148954837f 0x25e456487fd1949 0x34436c894699e3)) (q (w 0x217c6c4848d1216 0x3d6236cc25502de 0x1b646e4c8cb057e 0x257c0b7885f098a) (w 0x1b6612a86b719e2 0x33c641e8e391161 0x1b6612a86b70db2 0x34471cc16f10bd))) (q (q (w 0x251c12989529eb3 0x366c49d4d739ae6 0x12344858f591ae6 0x160c2bf842f1b12) (w 0x33c612a86b719e2 0x24ec137831d1791 0x160c2bf842f1ae6 0x12342b4889684df)) (q (w 0x3624137890b0aea 0x33c446582bf15a6 0x9be12a86b7088e 0x24ec44bcf430045) (w 0x242c42f80d11b36 0x10bc6c4848d02de 0x95435b85830afe 0x33c62fc85fa9793))))) (q (q (q (q (w 0x30ec4f186a11836 0x1adc319810b10f2 0x372243cc95f0cca 0x257c43c883d1792) (w 0x95435b86d904de 0x9be2ba88b084ab 0x95612a854d1649 0xb9236cc6670d15)) (q (w 0x21e634483030b5a 0x2cb64278ef11659 0x21920cdc1f50335 0x3adc5e4c16f098a) (w 0x171c2e28cc09ae7 0x33065ec869b0d32 0x32c6cdc10f116d 0x33cc74d4dc984aa))) (q (q (w 0x141c20788f50bc6 0x14cc767853891eb 0x267c3c288f49d6f 0x1d844f5804d130a) (w 0x3445688b4716f6 0x18ec75b48f5885e 0x23d626288f4968f 0x3ade4a0855d12c5)) (q (w 0x183a767c2551299 0x340c197889b083a 0x226e29a85330cce 0x226a7acc8a3038d) (w 0x18ec5de882f0c4a 0x27fc42e489b8b4a 0x3d6e217883b02de 0x30bc5d283e90b41)))) (q (q (q (w 0x2c44f5899f0d36 0x27b43c28783009a 0x10bc6c3850b13ea 0x27b405d8c9a8163) (w 0x16862178863098a 0x27b4430c0bb10c1 0x16842ad885b098a 0x2c22d0c671085e)) (q (w 0x1684262823719be 0xafc42e88af1706 0x20ec48488c902de 0x3d6c7678dc90012) (w 0x3b9448089388163 0x254448488c91706 0x3d6c058891f115e 0x2c67678dc90ce2))) (q (q (w 0x5cc1e783f50851 0x169450d860f0c0e 0x351441d8939046e 0xd942af8da10a9a) (w 0x86410d82788b43 0x8dc5fb85a50c0e 0x36842d08d451272 0x153405883650abe)) (q (w 0x2332058cecf1b92 0x24e44b088c911ea 0x252c480895100fe 0x8c004883b1212) (w 0x1ab435c8ecf1b92 0x2c435c8d450162 0x2c64a38dc91d9e 0x176210dc9571b35))))))) (q (q (q (q (q (q (w 0x3ce466e45a1842a 0x2b444f587850a12 0x5bc43284c5085e 0x29fc66a48f5846e) (w 0x8dc18188f511a2 0x23d6421891100fe 0x25045c18e3d11a1 0x22dc47a89630a9e)) (q (w 0x210c058821b0a9a 0x34ca47ac2551222 0x27b248fc7a1133e 0x3ccc4684a7f898a) (w 0x153c45b89411706 0x23d435c89630436 0x95421788431222 0x226c41c48f58162))) (q (q (w 0x22b25d2c8331082 0x22b645388b51136 0x286c4fd83cf0c1d 0x231a617c63b0b4a) (w 0x13144ff89ed10c2 0x8dc0b78c2f10b6 0x1534338842f088e 0x27fc43148618196)) (q (w 0x24fc5c188cf02de 0x10bc430890f1707 0x32c2a68ba5115a 0x22d45c1884090c3) (w 0x154443086b9121e 0x10bc47a80cb0aaa 0x95410d48618162 0x22b60d28f588437)))) (q (q (q (w 0x86c2a688b700fe 0x2fdc48888430566 0x2d2a10dc25510c2 0x228c2d2860f0802) (w 0x20ac4208839104a 0x181a47ac0cb0a9a 0x16945c1cf590432 0x216c451807f17ee)) (q (w 0xacc42688631406 0x10bc53f4ba5858a 0xacc47a8ba501a2 0x15542a68861058a) (w 0x2c410d80cb0aa2 0x51c0448bcc91eb 0x2fdc4518b828113 0x228446789ab00fe))) (q (q (w 0x19c447a88c1105a 0x153443082bf0566 0x86c06585510aaa 0x22b45fb48f58162) (w 0x22d4420807f115b 0x155447a86b9121e 0xacc10d80cb0a9a 0x35ca10dc0b110c2)) (q (w 0x954421821b085e 0x250446c896290c3 0x22dc06085530aae 0x2c44308a2711a2) (w 0x95442189570436 0x21842ac80ca90c3 0x2502058c0b10436 0x159444d421b8c76))))) (q (q (q (q (w 0x226e44a8cd490c3 0x258c47ac2370606 0x26ae22289410a9e 0x29fe12a81b90161) (w 0x29fc51389ab11a1 0x9544ab88b7021e 0x30046e588649357 0x18ec22288d113fe)) (q (w 0x22dc087854f1282 0x10bc4d586b912c6 0x95448889570162 0xad445b44459d9e) (w 0x9542228bf70586 0x361c79c8526888b 0x33477788a1022a 0x27b24d5c113085e))) (q (q (w 0x22844678f390a4e 0x149e21789ab04fa 0x1dea14dc4ad0535 0x26ae00b8011002a) (w 0x24fa47ac8f50045 0x23d445a834f1202 0x213a293c5270196 0x9f446448f582e2)) (q (w 0x29fe0658555144f 0x29fc457834f1271 0x149c065855b0aaa 0x2262293c0b1088a) (w 0xad40114899834a 0x22be1618bf7056b 0x155446445278a4e 0x2e0e13e8a7f919e)))) (q (q (q (w 0x1ae422280b10196 0x24040654ba58a4e 0x2f3629386b9088a 0x30be49f85551271) (w 0x2e945e68d69069e 0x149c35c84450196 0x2532222cba5057e 0x6e445b45278aa6)) (q (w 0x6e6058825511a2 0x289e0658559144d 0x6e622280b10372 0x3004086810707d5) (w 0x33445b810f0aba 0x9544ab88d112c6 0x6e435c84450162 0xfac6a280ca87d7))) (q (q (w 0x6e622281b90d72 0x2f1a1f5c82f1a05 0x149c4a0482f8322 0x22dc087854d105e) (w 0x18fc2228365088e 0x9544ab81b9057e 0x368441789388a4f 0xafc31f8365088e)) (q (w 0x32c2ac854d0abe 0x6e622281b90a4e 0x29bc4a6855712c5 0x22dc0878ed505c6) (w 0x19c44ef896b12ae 0x9560dc844504aa 0x2c60588445144e 0x20bc4a28ee5127d)))))) (q (q (q (q (q (w 0x3684058863f057e 0x32c2b0855f0a9a 0x11141b281b904aa 0xcbc56040b1888e) (w 0x9562d681da8373 0x11162d685f51aa5 0x2bfa293c5d9166d 0x163c2f745f58cd2)) (q (w 0x16c42718686944f 0x1a2c2fa868c9583 0x306c29345f58572 0x2bfe4cf8ca48a4f) (w 0x3b0a1acc2e506b1 0x2441ef4ba58b82 0x16c419784e30846 0x4ee256813a8123))) (q (q (w 0x141204cc0350131 0x13bc67444ad8c66 0x2bee2b28afa8a0b 0x32e2224c3c30891) (w 0x11fc74e4bc78aba 0x2b0631d8ac0979b 0x3462185c30b1555 0x2406a4aab886a)) (q (w 0x30063588f5281ab 0x17d2222c5fd0889 0x19141bf45f58c76 0x17f61848e9a86ff) (w 0x2b6265cc57f1d61 0xc2455f4ad98afe 0x337635c8f38957f 0x2e92417c643105d)))) (q (q (q (w 0x3446bd4ba58b02 0x33a621a8e7e99bf 0x314a68cc6ad1da9 0x1acc78b4c538aba) (w 0xa1618582849a67 0x23625afc55316bd 0x1a4c78748d98c76 0x35ce0858d869ad3)) (q (w 0x2e1a699c2c51a65 0x13142884b878ab6 0x2d362b78b4c9af7 0x6126cdc1f70d11) (w 0x19a412a47038e06 0xae412ac68b0d1a 0x10742eb860c8573 0x372e314827a9b93))) (q (q (w 0x1742628cc5113f9 0x34446045d18f7e 0x18cc4e947bf90aa 0x38f62ab88c893a7) (w 0x254273fc62d04e9 0x232274dc9450aa2 0x11a274ec8c70aa2 0x154441d453f8a7e)) (q (w 0x31140ed4eb19072 0x241a622c63f056e 0x30ba47ec8fd19f2 0x84c13949019202) (w 0x1a043428c45034a 0xb2412181910a6e 0x1fc4874213869e 0x155448446819082))))) (q (q (q (q (w 0x199c45f4c2f921e 0x33e63338686988b 0x306a2a0c5410a1d 0x1b8c3844ec385c6) (w 0x37de2708df69d9f 0x18f433288a508c9 0x3936726850e914b 0x70c74681f7033d)) (q (w 0x135c26e88309dab 0x199c71088309dcb 0x33743074f0f8c4e 0xa943894f17846e) (w 0x38c3f0429f853e 0x3cce07188f8854b 0xc3a371c6e30139 0xcf419c8015002e))) (q (q (w 0x3d4e39b832a9e73 0x13fa50bca171141 0x3b4a7adc3a50752 0x327a7aec4d709ba) (w 0x327e694850f1892 0x33224e0c0751381 0xb8c2fc4cc98e2a 0x2fdc17981aa8bf3)) (q (w 0x3bfc26b88be8357 0x18f46d882e31eb6 0x10f422d4eff8cca 0x21027afc63d09ae) (w 0x18f42fc4f6184fa 0x15cc20e8f169ec7 0x206420a89089e2f 0x3d9e0c482689ecb)))) (q (q (q (w 0x27dc43c82e50c52 0x2442172c2bf046e 0x29ba43cc81f00c6 0x6f2537c2c305ba) (w 0x3da653782dd0b5a 0x26a27b5cf431141 0x3ec23149c99392 0x5c00880150626)) (q (w 0x3db631e85b11e72 0x37f631e84e11bf9 0x35c42c686671e71 0x3dbe3338d708b1b) (w 0x116a7b8c48713c9 0xff43054f738c4e 0x9565fb82549eeb 0x2e845f34f778522))) (q (q (w 0xba47004ba18f42 0x38862448e209c03 0x2fda617cd45185d 0x122c32b4d45834a) (w 0x3dee2ed860a9ef3 0x14427bec1731045 0x17f27bfc40b0992 0x3a5419445fd9a52)) (q (w 0x3b4615f8ed08653 0x29145b3828905ad 0x32be32c8cae9f03 0x3e0e199848908b5) (w 0x3dce31e8f730d15 0x13527c2c4891bfd 0xd4c4d840e781ce 0x261472644d58b82)))))))) (q (q (q (q (q (q (q (w 0x1f743c587d3133e 0x3e1e652895e9c9b 0x173634a820f0b99 0x11727c4c6ad12bd) (w 0x324c2374f8b81d6 0x3e364b7834d0c2e 0x143c28584b9183d 0x3e462df8cf29f1f)) (q (w 0x3df27c9ceff12cd 0x5a47c984191dfe 0x3e5616a869a9dff 0x1f4c5708bf91031) (w 0x1d4a7cbc7dd0f16 0x184c21a8707127a 0x1e844c2896f1f1a 0x7227c6c99f194a))) (q (q (w 0x1ae47154f998ae6 0x3e6e2b385a51c57 0x122403f856d073d 0x5cc4084f9d8666) (w 0x10047ce8f9b055e 0x208c7c68f649f37 0x44c00485f902e6 0x20722fcc41506ca)) (q (w 0x105431e85f902e6 0x143c694864b0fa6 0x192c30287dd0f16 0xfd44bd858c8bf3) (w 0x8dc71586070802 0x3e7e2d285670d72 0x3af675e8be11d69 0x3dde31e86b91eed)))) (q (q (q (w 0x1cee338873b1f25 0xbec16f89550519 0x49406f87931472 0x1a042448e950e76) (w 0x44c31e8467121e 0x3bfc3568f7c8d03 0x1cec0b98f968e77 0x119c7bb86810832)) (q (w 0x1f4c4cf85f90046 0x1e2c28584b30a1e 0x3e6c0b4864b0fba 0x192c3ee878b0a1e) (w 0x251a2fcc5f90046 0x1622340c58116be 0xcaa2c4c57f0b02 0xcae1bd8375003e))) (q (q (w 0x1b2a39dc62b0371 0xb924aac0c9017a 0xa401142e58d72 0x95454088988053) (w 0x3e7c35c82370ae6 0x2fe44204a818c7a 0x12cc7c688331502 0x143c2858d290802)) (q (w 0x1f4c3ee883b0f16 0x211c004824d0c96 0x3bfe2fc80230052 0x1af40728a390fa1) (w 0x8c4168c5b1136 0xe622fcceff0bf2 0x84262dc56d0666 0x351c15b42118ada))))) (q (q (q (q (w 0x312a6a3c2430592 0x9f42fc4eff97f2 0x3e3454088c09eef 0x142c69484010966) (w 0x1f4c3ee878b0a1e 0x2a0645e80230c96 0x23545408eff119d 0x2322014c0291eee)) (q (w 0x1caa014c0291eee 0xa4395c2bf1136 0x163c4294a818046 0x2524325868f0faa) (w 0xd3c0bf893f0a2a 0x2a0415f88951942 0x8c31e850b0966 0x2d22429cd4d0052))) (q (q (w 0x252413c868f0352 0x225444d834f01ca 0x177431e82bf1936 0x12cc01180290d7a) (w 0x214e6a688530a16 0x252a44ac56d1535 0xa401188530e56 0x2a066a38d189293)) (q (w 0x1e2c2378aab0bf9 0x1f74726810b130a 0x192c30288770fa6 0x3943e6803f1476) (w 0x17e44a389511936 0x214c54089490d7a 0x14ca014c0230052 0x2a0a2fcc3d1079a)))) (q (q (q (w 0x155442045fd85a2 0x1cec71046bd9076 0xe6c1f88363002a 0x122403f8f9d1ebe) (w 0x1af439dc3330c7a 0x214e2a68901185e 0x337478b85db0c0d 0x1ae47b181a517ee)) (q (w 0x23f403f8a89046e 0x252601180290a9a 0xfd42c684dd0851 0x1ae471581730c0e) (w 0x252439d85a5046e 0xa42a6802308ce 0x1cac13e8e9c8b1b 0x163401480231d62))) (q (q (w 0x5418a85329293 0xfd400b8f390022 0x38ac30387e91052 0x169431e82370d72) (w 0xfd62a68649092a 0x33541398d4510c1 0x3b84299862d0d72 0x25242d283f50666)) (q (w 0x8c31e84670b1a 0xc4a1fac0290a9a 0x156448a458d8022 0x156446047e992a2) (w 0x156441948299192 0x84c5c149499076 0x240461788530666 0xa42a6802308ce)))))) (q (q (q (q (q (w 0x12247c5402987ea 0xfd63088b668427 0x214e20e84210021 0x11ba540c06119b1) (w 0x3072541c10d06aa 0x2bb44764b49886e 0xd5457e48ed869a 0xb6459a4aed821a)) (q (w 0x2cd62598d2a95fb 0x1e0c4c287a111d9 0x2a9c287805d00c2 0x29c46604b83869a) (w 0x2f147068c4c983b 0x122c1338e0f0c5e 0xfe42ec4c4d81e2 0x372c23c82191983))) (q (q (w 0x336635186a50c4e 0x343e2ae831d1a1d 0x162268cc2b10605 0x36122c4c9530826) (w 0x22c26a2ca370c46 0x3afc13c4d479cf2 0x20fe03b883e9b97 0x9e2710c27d1195)) (q (w 0xb8c6b58ec319e2 0x3882678c95f1f12 0x3272710c95f17da 0x24ec18e8da714aa) (w 0x15fc26186b11e86 0x10cc2be4e4d819a 0x304461481a300c2 0x1e843a58a610a8a)))) (q (q (q (w 0x32741a887950f3a 0x24ec209831d0722 0x298c44f856b12a6 0x7342bf8e4d12b6) (w 0x33447585830b02 0x3514240890b1162 0x7364af864f123a 0x154c32886351275)) (q (w 0x3514240890b0d62 0x7364af81cd0a9a 0xe4631c8d471259 0x132c48e8c4f10bd) (w 0x1e2c56e84b30986 0x242c2098c5d0f92 0x153435789530722 0x37ec32a865312b6))) (q (q (w 0x26921c8c92d0c72 0x254c26185570826 0x15fc35486af12b6 0x256a475c5810b0a) (w 0x298e25984c31b9a 0x298c2c2857f131d 0x7dc22285b694c7 0x30240de84ad0a5e)) (q (w 0x256a0decad3132a 0x247447581bd14c6 0xe44240847d1216 0x38844ab81cd1196) (w 0x20f44a3895f125a 0x257c5c88cf0837b 0xe462428dfa839b 0x25cc4658b511c71))))) (q (q (q (q (w 0x11164ad858505c6 0x132c48e8e4b10bd 0x11122dbc4b30986 0x6f64af81bd039a) (w 0x38e20e6caff0fc9 0x256c0e68a730996 0x217e3b1893a888b 0x297c4a381db0f62)) (q (w 0x1e9432580230a9a 0x6847c387f914d6 0x9d413c8e7f0492 0x23ae22286930b02) (w 0x1fc44380390735 0x22c4485848312ba 0x15141a3854d0ab2 0xe62c185810a96))) (q (q (w 0x15342a8885f19a9 0x9dc316864b0046 0x1e944a380390342 0xb4434b87f914d6) (w 0x11142c0858511d6 0x1624137890a8073 0xc7c5ef426f8a9a 0x15342c289470a7a)) (q (w 0x9e4168869a863f 0x1e844cf831e888b 0x19544a9826f0f82 0x9be24286331af2) (w 0x3aec1fb8de31161 0x18bc32a847308ea 0xc7e24282750c46 0x160c2a68bf5128d)))) (q (q (q (w 0x130c5a9453d8b02 0x1aec4a945838b0a 0x2d1449d891d0b06 0x1fdc4c4853d0f9e) (w 0x68424285810d36 0x9bc4ad831f05a2 0x3aec1fb8de28a7b 0x18845c7847308ea)) (q (w 0x9c429e8d510cae 0x19d218fc485063e 0x11143fb89890b6e 0x15fc137895b063e) (w 0x255a137c5810b0a 0x8a01cc26f0072 0x15cc011426f8ace 0x192c2a88946863f))) (q (q (w 0x24ec65287f914d6 0x11164588417069e 0x369c458834f1275 0x2ec35a895b0986) (w 0x14f6121863904d6 0x14f44a98557128d 0x194448e84811216 0x18e42a68b450caa)) (q (w 0x14f45d788b08a7b 0x1a5c3fb89eb12fe 0x1614604897305a2 0x111622289570b02) (w 0xa7415f81cd18d1 0x232a0e6c92d088a 0x6f401c81cd1952 0x104c55c4039925a))))))) (q (q (q (q (q (w 0x16142b88953128e 0x2824592895a839b 0x22c40e68b45123a 0x73648589570afe) (w 0x18dc4ad8a091239 0x7346a3857f0c66 0x24b40de803912ae 0x6f62c88a088073)) (q (w 0x1d4c08d80c90d85 0x143c1f38049014a 0x1e2c0af89a91692 0x204c37a86fd153e) (w 0x5c43ff87f90ffa 0x264442b86991bae 0x249c0858d8b0cb6 0x30c416882e310e2))) (q (q (w 0x245c46d891d04ea 0x69411b8d188093 0x22e1e5808a814b 0x36aa0e6c24b1861) (w 0x6045d244458ae2 0x25fc3d38dbb16be 0x1974236876f0ee6 0x164433b85870c26)) (q (w 0x1f943ca859b069a 0x160e3008f428a7b 0x2fda2c2c27d1069 0x9ea2c3c2f314be) (w 0xb0c346427b80b2 0x2c446245b78b5a 0x9f449946019186 0x14bc0cf46b5906e)))) (q (q (q (w 0x287a297c1c70382 0x22a23e7c9330162 0x1df242fc0b10052 0x9ca458c0290162) (w 0xc7464e471d8e3a 0x24ee1fc860a91d7 0xa6666580b10531 0x298e1f8801506c1)) (q (w 0x8a539c56d0045 0x1c40114aff8382 0x11d42548502971f 0x155c75c44a988ee) (w 0x9dc12488a29723 0x2f7e32589b8975f 0x4d633482b30269 0x3046311862f1c19))) (q (q (w 0x2e2627c4b70745 0x11c205cc4430496 0x168a62ec3110626 0x308a2d1c7150f6a) (w 0x6a445447b5881e 0x90c788834304ee 0x31a63498a949847 0x1f125f7c2dd17dd)) (q (w 0x227c4544ca9823e 0x9246814cf1924a 0x351e20a8aa69a33 0x92c1178e670ef9) (w 0x15c451c82751596 0x215c6c589269af3 0x22a46bc816f05c6 0x33c66788c231186))))) (q (q (q (q (w 0x2d9a6bcc5711aad 0x36ae32d8a8d1342 0x35146c48927124a 0x246c61188c31466) (w 0x17ea611ccf11242 0x18a44048eb307fa 0x20261718a3704f2 0x26e4701803b124e)) (q (w 0x246c08986491846 0x2a42611ccf11242 0x2e942f54a91843e 0x154c28a853c99e3) (w 0x145c2228dce8a7b 0x119c1b284911152 0x1952634cc691846 0x1aec3294dcd8ae2))) (q (q (w 0x12446e688a89b9f 0xec490846706ca 0x31a66118c69124e 0x18e449280491185) (w 0x246463486230c66 0x246c611883508ce 0x31a60188aae8093 0x3c6451c82f71bc9)) (q (w 0x373603f856d0666 0x33526f1c57114cd 0x25cc12184171ece 0x38e65878e829c43) (w 0x8dc4518e650aed 0x3b4a725c1c1038a 0x1802726c4f509de 0x1c7a733c8c50052)))) (w 0x5638ac6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9482387620504831451221),(4,548888),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(17,168),(20,139102516093015),(28,876630),(29,572019281995948105),(33,161631296610313),(36,9187505485976468881481),(42,129661131468293463519838233),(43,113263121064079),(51,14130714927699797540944),(67,959370086871089300),(68,386578382959305066761281567924922548912145),(69,9887945740058032709636),(72,9335083938325132976273),(76,108313439338637),(82,9445818437714434121885),(83,38387896287284599928447056),(84,140204712829085),(88,16979255381),(89,1288063580368969747),(92,118207835963539),(95,15089819494548301324294),(96,6235476935654773530676),(101,66527433515093),(103,10884056434532395089986),(106,15717068780757343856017412),(107,17114833134),(109,9150292209824074612856),(115,2515281262251981731506388558430236),(126,8154415727273508487300),(127,954862087519273109),(129,139652943757470),(135,9150346227178059522133),(136,4686036006803893559316),(139,257522056758420681496339882004),(140,126034354081518715711144013),(149,2150128559605231334346751075393563),(151,1270082716897075218),(152,117108659953811),(153,986386185466314899),(154,9334908288042517389459),(155,117110136447129),(157,1004404982089474194),(159,626472922152262474462373945396),(171,1031445275377049801),(177,14094123190074200694836),(187,5111761501465224958596606862622853),(188,28790628369),(189,77380624486822979772481710),(190,125359158239381),(194,1315079681447600132),(195,1787984030600568836),(202,140754200207561),(205,851279296895164548),(209,161631296610310),(213,16980091015),(214,125906229469205),(220,76473561146694288360972489),(222,572025879736918101),(223,262470492295739760873408970758),(229,134704671678632),(230,1302675),(231,1769972931565568044),(235,9372031488360315429038),(236,881516070503235683983752314957),(237,12483674284),(240,1121530463204860105),(248,1616862093402579047),(264,9335083936124767641736),(265,8117526769666905841817),(269,1139547061609234532),(270,16108085391),(274,136904567349449),(281,77380587593332631719485585),(286,9150287705672744869909),(288,5608467797629438206005),(297,38387564205356126590091337),(298,9445872510601608790190),(307,103366241058964),(311,16175145189),(317,109414159106183),(322,3791296842547965798876687812898302277837701124),(325,210015244755054),(326,77380587633871626241040558),(327,12752232635),(328,1433769),(329,1153061707239088283),(330,1044931881915940873),(331,1099002567986733211),(332,9335034403677772824780),(333,75566091960163982495932594),(335,14905446626656480772125),(338,64381941429492603098791988),(342,31435465871218028027518997),(343,131954817769489),(344,12685000861),(346,1433772),(347,139100905971886),(348,77380587606848379209236637),(355,1878069769795043388),(357,563009333223882812),(359,1135011022027219100),(366,17114325164),(370,9335151512109410754719),(373,9445881516150320627871),(376,3800484193329906098249),(386,80273342496835),(389,32039670540121858879045636),(390,1121517267924459668),(391,108311694327940),(392,109411205955716),(393,116008275722372),(394,124804368744580),(399,16175145161),(402,70125667436420724566597785),(403,11953868503918762827780),(404,68916889244803528857551001),(405,6653432566578965862614287772098630),(415,954875284611965060),(416,1026932878649892996),(417,815235655193903188),(418,1026937276964839556),(423,125906699329705),(427,12027664488512367419398),(428,11678351519),(432,113263121064070),(433,117661570228358),(435,115758447712288025130352676),(440,31435465893739874790965273),(447,66498779337646440900370566),(448,136904567234713),(449,8707894637619850805385),(456,1148557009912258713),(464,139104932782293),(465,15053020595190753755202),(467,112709740839044),(469,1720444885033148487),(470,113809252466820),(472,115465033918169381509677135),(473,120406322233476),(474,14020088513049668321325),(475,1153060609539629209),(477,15385052987366054699085),(489,1153060606586691772),(501,9445872508951535780017),(503,15237506044828867674126),(506,1720444884228038755),(511,12027736547755672788998),(514,1117003217701371920),(518,7708127775836839348035373819830342),(523,12685058217),(525,2271892346101135253292025345753104),(540,14757800630218742456338),(546,1148554810352140457),(548,3431418694817707868166),(550,3394592769464752177172),(558,990910679573102740),(562,9445881522748330311893),(585,8560194570494699405457),(590,3449173),(591,15495814511654205014042),(594,67626139836438),(595,7383678546518012172228435154403396),(596,9371918885175290282142),(598,1148557009912176828),(600,9224371956933029240979),(614,119688268305299409180672066),(615,1085478022457393287),(618,108203030288100962368938063),(628,138553297895580),(630,3088737),(640,8412688192242479177875),(642,140202431144134),(651,77380440032880945588936856),(652,1868003),(659,9445881522748598501550),(662,563000536795152406),(663,586837986777181534616590286980),(664,66527433556048),(667,1062977070777794724),(670,560806112165308058487474028812812339814422),(671,12618072903707244814418),(672,508967238012370992),(689,140754200436965),(702,1328598175166021636),(705,76171514145718916993065096),(706,954846692007116853),(707,16980091049),(708,1657456611449176137),(709,122060287959206),(710,8043730788922128744582),(717,107599010100150317097787465),(719,277331515939669825596911108140),(720,131957436039345),(721,307042076882518952194490089516),(731,1153060609002799277),(732,140204712960173),(733,1135037413527748780),(742,945896811412547764048678731839),(743,13503584177088541343790),(744,311994441502579288907440308268),(748,131957436039342),(749,139654017433774),(758,111225344864161882049978405),(762,9445872502353861918877),(764,9003056068993060839629),(765,131957436039335),(766,1589875680345776150),(767,9445854489604217438360),(768,1139528367697461300),(770,8121098313),(781,1878068121400131634),(783,1022438075987951764),(807,140204444410069),(822,631423172849414607684754546855),(823,1144052860663316666),(825,8449599694789079015572),(829,63140865368410444705342629295335899156),(832,1612347497249431625),(833,309519165960709828213360525348),(838,1153060608667254972),(840,13208337187768711503919),(846,1031441426146336915),(858,1117010365533306933),(862,1080947481573662744),(863,69827176398910),(864,1769950938648330244),(865,1787965337157812228),(866,414379000178720788),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,1148557009912447198),(871,15385147574504980783196),(872,11400650838089163833364),(873,41875732791396792860792878730764124313),(874,12581242467603137863709),(875,3547445),(876,9445872510600199495868),(877,3252489),(878,3350793),(879,9924825742699498405954),(880,15089778950056423038980),(881,14942214005765513011206),(882,1458348),(883,544992735691087889),(884,3252501),(885,140750239539249),(888,2892057),(889,257515709381291290243394338824),(890,3547417),(892,2892061),(893,3547421),(894,3547423),(896,4612231011161803563025),(897,19949194683203772953444356),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(909,3416373),(910,1153025970829410479),(912,1099004215777730733),(914,108211478896886720403939366),(916,3350841),(917,139104395632809),(921,107598235323379625314820132),(922,3252549),(924,3252551),(925,626467786025512740781800366233),(927,14794766178158820032578),(928,4169428082003351846985),(931,3449161),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,617050328923709510),(937,14610298737421724516418),(938,15237560094622271291418),(939,15385134047211947704346),(940,139104395829405),(941,80273342496875),(942,122060220833993),(943,92368775725188),(945,9335097462319832473769),(946,14094852773213029195798),(948,572003886081220633),(950,75264671878216157921222678),(952,38388006918197900137250869),(954,122060287959253),(956,1026900988382969956),(957,900800198816596040),(958,954843394345042004),(959,20605184100368234344513846969725632540),(960,1134987379439861884),(965,3514721),(966,14020088513050473570349),(968,1143994578694602878),(969,1080944183911415920),(971,126034501659974905484714052),(972,3449189),(973,3481957),(976,3383655),(978,3449191),(979,3481959),(981,13208413748962578186278),(984,13208413752811003355174),(985,2271899778577775274351287710793772),(986,13577312605488242532429),(988,3006791),(989,963850593599782998),(991,7379508363184359145493),(994,16376045716),(995,972894623742074901),(997,1860053722890649650),(998,80273342496870),(999,1139547061610004600),(1000,684627416702812184),(1003,25569468520),(1004,8855337958878606925848),(1008,810728206269186100),(1009,657604719426961424),(1011,1148555359906676895),(1012,1144024264971591785),(1017,1860056470931357718),(1018,544992185599729686),(1021,28790399005),(1026,10536337424),(1027,8120721461),(1028,17114800368),(1030,139102516584601),(1031,7708197100478707265419444872511524),(1037,13577312602188096593959),(1044,900818889641631796),(1047,70126147101307335890870441),(1048,1117012568181407864),(1055,972894630990520453),(1061,8892362086054467592393),(1065,1085487370991116421),(1071,139099496194135),(1072,9445872508951535886524),(1077,77380661434358717948068013),(1079,109961699459102),(1084,9150485859658302169097),(1089,13208440776058035019846),(1090,9150490364358582894712),(1091,972895730300952708),(1092,1697926886695247951),(1093,307042076661112988414421516332),(1094,77380587534779238151790760),(1095,1148557009375191221),(1096,77380587633869974691815598),(1097,114861087508177387602190381),(1098,8449626716386238996644),(1099,17181909221),(1100,70126110063690805383889065),(1101,139101040189609),(1102,1535784103621312585),(1103,139104932995241),(1105,12483698857),(1106,9445881522747256512685),(1110,9335097440326915530888),(1111,2072765),(1112,9334710100518767632471),(1113,1085478022457639057),(1119,633901773896676373164203933900),(1126,10268491804),(1132,9335137994713458876569),(1134,1148555359906676908),(1136,68725181423645),(1138,900818887359651892),(1140,119998505561551667107905540),(1141,107598382910852910686052425),(1142,487341176037229328882878230847561018687492),(1143,1080962875139153972),(1144,9371972920119111884869),(1146,98965777711132),(1148,1116972980930379896),(1150,125357748330601),(1152,131956697145449),(1158,1144000075715551317),(1167,15237582624166152822822),(1175,14094924830807268589671),(1181,77380144848943670346965168),(1182,1720444884832018511),(1188,900803496478842904),(1194,15089733919008555704326),(1196,13577312604388730724423),(1198,968384432145899668),(1200,1031434827734524040),(1207,1540287703248683081),(1208,1540287703248683087),(1209,1556661),(1210,846776247090651269),(1211,210015244755006),(1212,188022327517206),(1213,121504155893840),(1214,210015244410942),(1215,3416421),(1216,279807698323500494243930701892),(1217,9408812373322977894601),(1218,3383639),(1219,900782054793994307),(1220,3416445),(1221,3121505),(1222,563017030879117392),(1223,68727664902236),(1224,68727664844877),(1225,16040476847),(1226,1153061709319479477),(1227,77380661294731738014687439),(1228,8597155608787969843348),(1229,188022327238678),(1230,2105589),(1231,3383679),(1232,3137917),(1233,99136086640974748669124625),(1234,309521886228302930912586989648),(1235,119858781192347),(1236,1540278906014392345),(1237,981897982156275784),(1238,8744711522236567945300),(1239,134702322122872),(1240,13208364209916567396422),(1241,8006697641899207491636),(1242,1121515614495211592),(1243,977365239832674376),(1244,977347095474798616),(1245,3137913),(1246,1148557009576755388),(1247,66527366447177),(1248,9150346253019401756792),(1249,141303955308668),(1250,2271904730338006202848682145497134),(1251,140204712886453),(1252,1589818501915467801),(1253,3137889),(1254,3137616),(1255,1144036914724708510),(1256,1139547611097530584),(1257,1148557009912398040),(1258,27918041168),(1259,22884876368),(1260,3375184),(1261,111225640025578959729721392),(1262,3514448),(1263,141295700902008),(1264,3800484190580187119638),(1265,17114120351),(1266,1153058408301666473),(1267,8191322758109472555142),(1268,17114218655),(1269,3416405),(1270,50583239802900),(1271,9335137996365948010692),(1272,73753182891143743537709225),(1273,23019094096),(1274,50583374020678),(1275,1153054008510218409),(1276,414377900331532308),(1277,633901773675279400087896686748),(1278,9445881522748867313852),(1279,46734747541533),(1280,13134550210374361653293),(1281,109961431023644),(1282,3481969),(1283,689132662241525788),(1284,69827377856597),(1285,9335173990523182383128),(1286,8117540287063462060180),(1287,7379386762146062336052),(1288,108203546882508916916019270),(1289,136905640345652),(1290,1121530462131003561),(1291,9187451436739867934772),(1292,9150274193224595308596),(1293,9445872508951536042172),(1294,1153060608666992819),(1295,139104663568468),(1296,139104663273524),(1297,8855126288044705611828),(1298,262470492037476332793191841836),(1299,13577871053491706396720),(1300,11946762375),(1301,1098995419684708499),(1302,968384434159108228),(1303,11363748325148156264468),(1304,1153060609606779061),(1305,116558500888604),(1306,108209708009455645226483718),(1307,2089138),(1308,12752068743),(1309,11342700679),(1310,1556627),(1311,9445872513898734067869),(1312,633901773084911525537613578372),(1313,77380587606836832189685934),(1314,1720444884228038718),(1315,9335025395928627650708),(1316,134153036538004),(1317,574473094970082794893887996036),(1318,105015844151461),(1319,1153060607593439420),(1320,9445818460804647608401),(1321,977365239832690760),(1322,2924885),(1323,972895731106521223),(1324,7969952819276588228755),(1325,8855464059666629992472),(1326,9371918885175558389915),(1327,12752117929),(1328,3514709),(1329,981899631423717575),(1330,1134990675222896664),(1331,1085495064887853192),(1332,1153060605445120093),(1333,3449209),(1334,1144024264971313223),(1335,140204713058493),(1336,210015244476478),(1337,15638241481),(1338,9335052421375286984858),(1339,2105522),(1340,139654017376430),(1341,1153060608667254963),(1342,22885113960),(1343,1080962874736451636),(1344,99135754586070623149301765),(1345,1540287703248216071),(1346,10478313616807741784076),(1347,77380144857947019029061768),(1348,1085478022457639048),(1349,4612231011163079073852),(1350,1711437685778194461),(1351,136904768659609),(1352,15348488268590047101008),(1353,193521630486605),(1354,1157562007659987028),(1355,118757524570133),(1356,13134568226422340083780),(1357,8560320698775009566884),(1358,12752216230),(1359,3449175),(1360,38387896287281850008354886),(1361,468418346611146760),(1362,3837337142482669453320),(1363,468418346611163144),(1364,1153061709319880926),(1365,1540281106178498585),(1366,623995533130310267332200071364),(1367,76171182140357687318487176),(1368,1878069772278267964),(1369,68727664771132),(1370,563017029805277244),(1371,11990861078954968186946),(1372,572024230469492816),(1373,136901345706132),(1374,2793801),(1375,262474421489161483201370275844),(1376,9445872513899338244253),(1377,137997232865342),(1378,235852828213321),(1379,25703448656),(1380,3514711),(1381,12752093353),(1382,815221359932022888),(1383,1711437685778645084),(1384,1531270608053510173),(1385,140754200363189),(1386,4686036011203013828681),(1387,25569230928),(1388,279807395833728110513388732462),(1389,2793564),(1390,193521630543945),(1391,2809948),(1392,23623245841),(1393,12544240884268099321929),(1394,810733700538114069),(1395,309521886043794948981476966473),(1396,114860497212360430753120276),(1397,14094429434848727670846),(1398,124825649627337670323806215),(1399,8855464086055177527368),(1400,8412616116498780954676),(1401,134705074340055),(1402,14020088513049064480837),(1403,134153036538020),(1404,1153058410181042345),(1405,1085493418036633764),(1406,137451571470490),(1407,96768164659336),(1408,69827377872988),(1409,12101573076290862891076),(1410,37783433282889047305846804),(1411,37783433354950489835978772),(1412,1711436585126035539),(1413,15200680126069894455316),(1414,940942028867007175288410374204),(1415,12685058222),(1416,134152566579348),(1417,508967238281003088),(1418,4169450606598893994032),(1419,13023869734385554604100),(1420,3837337142482669453380),(1421,4169419074803962814534),(1422,193521630543889),(1423,1098981675319574661),(1424,4612194980716792586300),(1425,139104932995304),(1426,16980582632),(1427,109960827379793),(1428,77682671366166519336960136),(1429,1531270608053706820),(1430,102765336197755125747040308),(1431,23623016477),(1432,140754603122926),(1433,6641530494604741877812),(1434,3514589),(1435,1153061709319880894),(1436,188022327517254),(1437,8560320698775009263749),(1438,2007230),(1439,47834125090838),(1440,7379409246058533036055),(1441,139104932765849),(1442,136904768676053),(1443,626467786025566774630070681732),(1444,188022327025683),(1445,391859902194556957),(1446,1153058409979388057),(1447,108202919607636519910301769),(1448,68727664451613),(1449,14020088513050473963612),(1450,136904768684213),(1451,99135754459968184181366789),(1452,38388006967749042185756720),(1453,9445818464106941358256),(1454,13208364209916567248966),(1455,13208364209366677250121),(1456,12544348967910376710164),(1457,140754200232117),(1458,99136086640974748803276808),(1459,1720444884832100455),(1460,12544348966810663755796),(1461,9335043411426850447508),(1462,62644818754065449564341818817591713862),(1463,16443228326),(1464,3121509),(1465,1607853794636169276),(1466,348491185633614272747359012979740235178194),(1467,118761685827731),(1468,881516070503235676836121051156),(1469,414379000178327572),(1470,23623344157),(1471,9297870650066298150935),(1472,9003038032051945513128),(1473,257522661627167869480284471321),(1474,13356122247),(1475,54709354136824269641654364),(1476,314470321470415540720478142508),(1477,307042983687519092713074475045),(1478,7969952816526467080339),(1479,13490004103),(1480,99136086636478846428848196),(1481,2535581006341135292615530331553860),(1482,1135032458544029763),(1483,267426484283635825972804730953),(1484,85837127803408787481796628),(1485,4686036011203080978492),(1486,14020088513050473963580),(1487,68727597760597),(1488,15237812302249389121609),(1489,1153060607593193620),(1490,279808000370424893023302664236),(1491,69827377872981),(1492,15680218908594258329636),(1493,25703686248),(1494,544992735355617302),(1495,11879653542),(1496,1031442526463664276),(1497,7969930299079226622021),(1498,17114218662),(1499,572025880273813566),(1500,16040575151),(1501,103366240018453),(1502,9445872513900143747260),(1503,1080980467325198420),(1504,117661972086867),(1505,8855401035659521876039),(1506,7969952822025031950489),(1507,13134590742770001485897),(1508,1116976828281233493),(1509,1067447680156934276),(1510,968391028141875336),(1511,15348186522466875359270),(1512,108202919607636519171989542),(1513,14020088513048594579485),(1514,1153061709118161007),(1515,562997787881553940),(1516,210015244214303),(1517,13208364209916567396390),(1518,13208422760010325221414),(1519,13872928881728964591640),(1520,516135),(1521,1026940575633997924),(1522,9408979022453182972082),(1523,13208332683068834390054),(1524,9445872510598051225709),(1525,520012606275053889263090484708921937035344),(1526,2089141),(1527,1153061708312723628),(1528,1458351),(1529,4169432585602039595016),(1530,38387453524891685070815270),(1531,16980091054),(1532,1860056472676532327),(1533,1153061708312854694),(1534,73752444949314401467441285),(1535,1360031),(1536,1148554810285162665),(1537,981897982155915292),(1538,9261364533069014925476),(1539,9298185943824139460677),(1540,136901815607460),(1541,14315051745353585434628),(1542,126035128867289459990429732),(1543,102762421323924269040902169),(1544,972894631259168916),(1545,382849953355243545),(1546,3837337138634042777608),(1547,1032498818955718821412696924228),(1548,140754200223957),(1549,1153061709319626942),(1550,520010609877152227081392856808207543468063),(1551,15053052129185043718210),(1552,64079746868077093224218708),(1553,136903425990740),(1554,138003206561990),(1555,968373436022988947),(1556,12544240880419607224340),(1557,896311993962717318),(1558,3969701444003846685828913103337775464681340994),(1559,131954818097257),(1560,1458335),(1561,1482911),(1562,136351589531678),(1563,186923084324932),(1564,23623065685),(1565,12818825246),(1566,1080994217999442092),(1567,572007735915692052),(1568,77078171589914098054824056),(1569,633902378470284645574051872888),(1570,633901773675297423283573186764),(1571,140204712845471),(1572,23623065629),(1573,27649843304),(1574,616567892451790543575387119769),(1575,123315045764143296235012162),(1576,77380661434362020106969276),(1577,4612194980716792586276),(1578,1144034165945630846),(1579,140204712902846),(1580,193521630543949),(1581,69218862422772157221511304),(1582,8191327264453851922564),(1583,954862087519248519),(1584,134152565792805),(1585,1724912744223948822),(1586,13208377720165357969481),(1587,193522435792976),(1588,623994324093810174514926264453),(1589,14020097521898996146236),(1590,32947139568993738032529436),(1591,105011884302428),(1592,126035128889807458127224868),(1593,12618036865013211799574),(1594,140204511707358),(1595,208915598762076),(1596,14647106653327127003140),(1597,1711436584052031547),(1598,1711436584052023325),(1599,1720444884831576111),(1600,1139543212715376797),(1601,210015244132399),(1602,1148557009576886460),(1603,633901773675279405034624770110),(1604,307042983687519092713074475052),(1605,1148557009375576286),(1606,1603340298196131876),(1607,1148557009375445182),(1608,1711436584051941421),(1609,108209708009455645025157143),(1610,13208337187768912715823),(1611,4464580495730872451108),(1612,103915996545052),(1613,16980025492),(1614,13134568226422474448964),(1615,14611406631725815054365),(1616,16980025508),(1617,140754602655920),(1618,25636626539),(1619,815241702440665116),(1620,134154982695065),(1621,13208337187768912502791),(1622,9003002018100078477460),(1623,9445872510600198709357),(1624,1720568580225843279),(1625,108312969494662),(1626,12101532526851450413073),(1627,107598567378292548068548676),(1628,309519165997544756919495245870),(1629,76170185763930494244798588),(1630,13909313446075121041416),(1631,210015244230715),(1632,131957435981998),(1633,3088743),(1634,959376134184804486),(1635,8043748802220925706372),(1636,277332120402588641210264829996),(1637,981902380337037398),(1638,140750106263727),(1639,140750106263711),(1640,1148548762098712766),(1641,122060220833990),(1642,1564844),(1643,140203907596460),(1644,9445881515600565166270),(1645,14295670941),(1646,1139543212782223529),(1647,2535581006341135292618278774939677),(1648,140749300031549),(1649,9150670547930928717944),(1650,136904097587413),(1651,604183655912936430039030988932),(1652,50033618231316),(1653,15385147574503101579341),(1654,7708157486397782161131526119137362),(1655,69827377725502),(1656,500914421643819640010504582637496452988972),(1657,210015244632155),(1658,69827377725500),(1659,188023132839958),(1660,9445872510601273245915),(1661,115465033918161135172050969),(1662,77380661380308926490812592),(1663,111225787599528250737033264),(1664,23623344213),(1665,16174760113),(1666,981897982155882520),(1667,102762421292397422382063641),(1668,954842291477553225),(1669,3407964),(1670,1032496701269499159556171407428),(1671,15385147569556373020745),(1672,959366236432547868),(1673,99516809453716),(1674,136349978918942),(1675,1080983771162443888),(1676,16174702769),(1677,4169459613798148735024),(1678,968391031363379333),(1679,1711436585126035547),(1680,8560262142083443769477),(1681,73752444949314404689027219),(1682,1711471770639106140),(1683,9445881521099331322062),(1684,2883661),(1685,3514460),(1686,226507516321865),(1687,69827176546396),(1688,9445881522748665798861),(1689,77077913376036608451936413),(1690,2150158271677700514482395692777516),(1691,33249297426094277419122710),(1692,23622967369),(1693,12544348966810663755801),(1694,977398225181523992),(1695,12027664488512367419431),(1696,13208337187768711651407),(1697,13209454081026391031887),(1698,17114800344),(1699,468414498118705160),(1700,1711498158918041660),(1701,1148538315999994054),(1702,23690420328),(1703,8121024604),(1704,1153058410180829337),(1705,1153061709319880876),(1706,68727664902173),(1707,136905372795096),(1708,136905372664009),(1709,23622918161),(1710,309519165813126866773886943300),(1711,314474553079800153585719410768),(1712,77380661420845721116459182),(1713,572003886081220628),(1714,122609909424262),(1715,9187451443338951557268),(1716,1148515767353024535),(1717,140204713033918),(1718,206716307038281),(1719,1482918),(1720,9445872513900143747292),(1721,414378999977074713),(1722,54708505568571483967103049),(1723,76473782561666368001245357),(1724,136905372663977),(1725,193519751397405),(1726,113263121064073),(1727,77380144830940816776732848),(1728,9187564043775264751768),(1729,15975150612950527803412),(1730,140204444647640),(1731,50583374020630),(1732,16980582616),(1733,69827377405981),(1734,972875386315767943),(1735,391859898771750932),(1736,572025879736934485),(1737,11946786982),(1738,1044931881915711623),(1739,66527433400337),(1740,66528037634065),(1741,77380587633871624093409445),(1742,572025876313972765),(1743,68727597760541),(1744,109962438058089),(1745,1728702),(1746,572003886081417245),(1747,12544240884268099248148),(1748,118761685827750),(1749,4686036006804967039005),(1750,13577312604388730470417),(1751,7785431306752970793092),(1752,17114833118),(1753,508963388580765718),(1754,122608969900166),(1755,7969961829224555274374),(1756,792726454291046533),(1757,13134590746619634556964),(1758,14020088513049064284205),(1759,66527433498653),(1760,194071923400805),(1761,72845750530553640209686664),(1762,140204444623077),(1763,118761685950662),(1764,77380144830928721678827695),(1765,113263121064126),(1766,69218973130264794514137241),(1767,136905574195416),(1768,125354594041884),(1769,50583642497046),(1770,17114800360),(1771,68725584355350),(1772,1589839395187032124),(1773,563012080996261948),(1774,136905372639433),(1775,9003002018649834406021),(1776,9187469459386929922181),(1777,1121528809709142152),(1778,1044931881915850887),(1779,1531270607113789465),(1780,8117540287063193264261),(1781,11946811561),(1782,1031427680908943508),(1783,2105510),(1784,1531292598487629844),(1785,1031423831812767891),(1786,13208364209916231598147),(1787,1153060608667197597),(1788,140203706269886),(1789,140204713124056),(1790,1153060609606721693),(1791,8449581680390569533588),(1792,1153061708514320543),(1793,1121515609998917656),(1794,118761685926095),(1795,5152358504393171567393588203110558),(1796,9371927892924904915102),(1797,1148557009912316094),(1798,9002984002601856114836),(1799,1121499673456427156),(1800,1144036915731349662),(1801,262463237744553761983627837444),(1802,5192923331761572794913563709317252),(1803,9187564043771103379480),(1804,136903493492905),(1805,1121530461124108441),(1806,945897415875457571913424764975),(1807,9187383869000824160409),(1808,16376045737),(1809,1139528917520589001),(1810,959377232891158676),(1811,1153058408234393753),(1812,138003609223383),(1813,9335137998565172445353),(1814,8449599694788474871961),(1815,107598235323386772274618404),(1816,206716307038309),(1817,77380144857966262831538351),(1818,1135017066924834897),(1819,1148554810553671849),(1820,1098977826559041684),(1821,68725315903508),(1822,810710062380687412),(1823,140204444418261),(1824,122060489294039),(1825,1720444885033427047),(1826,7379269648765816537155),(1827,1153058410180829385),(1828,69826370994238),(1829,74960780328980945080451208),(1830,9408843898519966613556),(1831,9445818463007429746864),(1832,70126147119328882568274118),(1833,544759510679549850211432243333),(1834,67405584369311056089612424),(1835,534855084371945943980223701127),(1836,382849953355243540),(1837,8560081978854747472005),(1838,206716307021897),(1839,228706539577417),(1840,1531292598621872148),(1841,2089126),(1842,125906632220841),(1843,1139528365549494324),(1844,1360019),(1845,4685981958111746310182),(1846,22951944259),(1847,1153058410180812953),(1848,140754200207513),(1849,140204712960191),(1850,3910970977696532979718),(1851,12483657775),(1852,1121530462063894697),(1853,136904567357609),(1854,1153058410180714665),(1855,1859774),(1856,262470492037476332790507159556),(1858,12101532534548770398276),(1859,140754603163870),(1860,122060287959187),(1861,77380587552798586611278025),(1862,1044931881915957381),(1863,954848886466486293),(1864,508963388580814870),(1865,141303955308646),(1866,990909029500002437),(1867,66498890031625530464845957),(1868,7969898772232433369169),(1869,1144039658134380649),(1870,1026919679208005684),(1871,1139532763596046388),(1872,15089828501747556081668),(1873,134705074331846),(1874,544997684298874897),(1875,14093884498193834369086),(1876,1711436585125765173),(1877,314474553079782138637319897161),(1878,6678284371163511169097),(1879,544992735221383197),(1880,1026904286045216792),(1881,1148555360645005502),(1882,15237582618667453587518),(1883,9150666049822886010953),(1885,972895731106242695),(1886,15237582619218283257929),(1887,113263121064103),(1888,122060220833945),(1889,140754603188431),(1890,1711437685778645052),(1891,38388006954236044213149769),(1892,23623245897),(1893,1139547060065779832),(1894,13577312605488242360365),(1895,2416911),(1896,139100904914972),(1897,981897982156111924),(1898,71637415128336662732808358),(1899,1135026966690889852),(1900,98966583017502),(1901,103915996913831),(1902,9003096601389706879145),(1903,131951663906844),(1904,1085493417432424617),(1905,4706043976286440924873786215661721),(1906,9335169515514951745656),(1907,8560320671284534255752),(1908,8560320667435773526149),(1909,13134550211474074664996),(1910,1116971880479072337),(1911,8855247886883912065045),(1912,810733705034899477),(1913,8412399899736201928725),(1914,54406975089949225511518260),(1915,15237506058024618074182),(1916,107599010140684363212816420),(1917,17114169513),(1918,1004424227167240348),(1919,572023680713687143),(1920,138548733771804),(1921,15385147558010829815834),(1922,12102005421855090442248),(1923,12148088967),(1924,4381510567347579671530073568182408),(1925,4868352774344224554788075328372872),(1926,1153060605579886766),(1927,626473529124141192270933729400),(1928,16711590036),(1929,274855635860932423614562992156),(1930,1153058407294771353),(1933,108203546837467422882717769),(1934,140750106263724),(1935,1062975419631083653),(1936,11544109215),(1937,13134824936549372452965),(1938,109413353537668),(1939,13023869747030877872166),(1940,14094429434848861945969),(1941,136350113136668),(1942,107598382910851810972835861),(1943,14020088505352482889765),(1944,136349710483484),(1945,74961259836229473207877752),(1946,107598567396308046290788373),(1947,562997787881807897),(1948,1031444175731146949),(1949,68725315903510),(1950,9150274181130303242293),(1951,77380144848956864352297136),(1952,136350113136656),(1953,140754200338601),(1954,17614319690372888063741565640496234533),(1955,9371648620261259255829),(1956,9445818460804647592017),(1957,9445854454962083921944),(1958,7379386750054185893941),(1959,109963109187656),(1960,9445854454965506703388),(1961,14315123807345938309124),(1962,9445881522749269909726),(1963,1148557009576755357),(1964,1044937379474096264),(1965,122609909473438),(1966,9335047913926496256052),(1967,1139531116745236676),(1968,1080947481573720117),(1969,140204713058517),(1970,109960827289681),(1971,9002857884217955950761),(1972,1148557009912471743),(1973,1153058409173909556),(1974,42041642864817066882996140408101372056),(1975,9445872508951536042203),(1976,1153058408100339881),(1977,77380587498748243787415740),(1978,77380144848951916751347888),(1980,1153058409375506585),(1981,633902075796053837104043917486),(1983,193519214469149),(1984,115464148474447247454879774),(1985,73752924596187168736092313),(1986,8449568167941815607444),(1991,15054128493345349582877),(1992,1720444884228038747),(1994,1720444884026253343),(1996,8892235963821471334536),(1998,8449568166842304110745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a357c6af1699 0x1aa4293471f8ad6 0x16442f4832a9d07 0x1174259867c8bd3) (w 0x3b046da84749d73 0x3ae26dac47f0876 0xdd228fc3170a3e 0x35066a08eb98696)) (q (w 0x1a9431385d313cd 0x1aec5a64f178d46 0x3dde545844e9e33 0x27525d5cbab0515) (w 0x88a687c4c31a1e 0x81c38cc1cf0e32 0x164415085f30bd6 0x343e2098d0e9efb))) (q (q (w 0x34fe2a28d3f0a85 0x2ea268fc4b71a3d 0x12ec33c4ba98c22 0x12042ba89d29f0f) (w 0x1c7e38f8aac93a7 0x3e26121863f17c9 0x29142ab8be1123d 0x1f325f0c99f0f9a)) (q (w 0xc4423a4f8b948a 0x31945124f8d8626 0x184414481e31f27 0x276c5b385eb0412) (w 0x1e842b085bf123e 0x130425a87cd133e 0x1f6c3c58a050a0e 0x104c32587d30fba)))) (q (q (q (w 0x23e43be877b0ac2 0x1d6c242847f0906 0x23e2104cf8d060a 0x1554325428984fa) (w 0x29ac4d5848111f2 0x2d9c55c87f90826 0x140c3188c5d0cb2 0xc4c18a8c330486)) (q (w 0xe9c1d687cd0d26 0x1b3c3ea49db8766 0x240432584c30cb6 0x23e43be87810ef2) (w 0x18e4322863f0c86 0x902367c5dd13b6 0x276e36787e10412 0x3e5e3a987391a7d))) (q (q (w 0x101c209840f0862 0x2c2c6af8b070f42 0x130c2a785150b22 0x1df43bc865b019a) (w 0x18cc31b86350f02 0xc143ad89db1062 0x119c1d383ad0766 0x1f342df82090fa2)) (q (w 0x2ab2104c6cf0fc2 0x1b3e7a1856b0d6e 0x1dec5f087831d91 0x276c418875f1cf2) (w 0xecc1d383ad0412 0x1da40b38c028413 0x11f428187d10efa 0xc4423a8479090a))))) (q (q (q (q (w 0xeb410486930626 0x2f8a4edc3a70766 0x17742a6855b155a 0x2c2c3218be29617) (w 0x15543e64be18ab6 0x3e7e4ed88f91f37 0x3e7c32589bb1f15 0x82610489db11f2)) (q (w 0x35ac2098c670f01 0x11fc2ec877b0efa 0xb8c52f84750906 0xc4c18885dd0046) (w 0x26ee1d682090f22 0x1d7c4d584830649 0x29ac325854d0ac2 0xc4418789bb0f0e))) (q (q (w 0xc961d983a7075a 0x8c78a8d0f0ef5 0x1e043be86350ef2 0x1ac41c88c191aa2) (w 0xecc1d683251062 0xc961048791074e 0x1f841c8c417069d 0x1d7a4ddc27d0ebe)) (q (w 0x26ec41886350d9e 0xeb418783150bba 0xc943e883a70766 0x1f84319828893b7) (w 0xdc42598a3f0d16 0x300c33286ad058a 0xc746878c130f02 0x1e441d383b3075a)))) (q (q (q (w 0x104c19287d10412 0x28fe4ed87790aba 0x2ed43228f670cd9 0x1d7c3f08243082e) (w 0xc5432788f904fa 0x184c5a9466d8626 0x27ac4c480bb089e 0x192c26187d5170e)) (q (w 0x156c3f08f890f02 0x300e189831504fa 0x1ac424089e50045 0x26ac60188311f13) (w 0x1df44ed8779147e 0x1e4419287d10cda 0xe9c1d983ad0412 0x15a431a8aac8413))) (q (q (w 0x2c1c5d48766864b 0x22c447c466d889e 0x15b422d8aad090e 0x23e24edc3150c82) (w 0x26ac24384890482 0x28fe1d383ad0766 0x60432e84d31749 0x3aa45ce867d0bd6)) (q (w 0x25fc4c48a051b76 0xaa42c887d50fb6 0x6420087cd0c96 0x341403f8213072e) (w 0x23e43c0855b0512 0x28fc22d86370c7a 0xc142ee89db0ef2 0x332c1898311061e)))))) (q (q (q (q (q (w 0xeb41d989ab0412 0x3412109c75f074e 0x18f4275828902de 0xe9c1d683b30c6e) (w 0x1f421549db8426 0x9025d4c3950736 0x23e445884eb01d6 0xc3c2ee8ba90aea)) (q (w 0x26ac1048ccb0622 0x1d7c1d383ad0766 0xc4c18784610426 0x43a109ca3f13b6) (w 0x2f8c19288f91f36 0xc3c3ad83150bba 0x332c3be875f1356 0xecc10482130532))) (q (q (w 0x2c2a4edc3ad074e 0xc5447c810f0c8e 0x1df4665830f0eb6 0xe9c1d982090532) (w 0x30043c84647875a 0x130c0668b070cb6 0x1644323848d0fa2 0x26ac2ee89db0a36)) (q (w 0x332c217875f049a 0x84c14c87810efa 0xeb41d383b30412 0x15342ba810e8c8f) (w 0x824665875b0c8e 0xe9c1d683b31356 0x191e109877d0ebe 0x8246658f9b0195)))) (q (q (q (w 0x1df41d383ad0766 0x15d45d442138426 0x1d7c32382131062 0x26ac188830f0bba) (w 0x84e1d383ad0766 0xc4418785dd1751 0xeb41d989ab0aea 0x153c3e64647874e)) (q (w 0xa6406083250ef2 0x177432384870efa 0x332c187875b062a 0xeb41d989ab0412) (w 0x118a192c213074e 0x191425984cb1a22 0x3034630867c8c8f 0x28fe3bc89db8b22))) (q (q (w 0x262432285dd155a 0x1df418986470faa 0x2f84325875b0182 0xc5418782130fc2) (w 0x82466588b10f02 0xeb41d9832511f2 0x15b451f4b0b874e 0x1f544c486471616)) (q (w 0x1e044d583130c96 0x2f84060877d0c8a 0xc3c19288f91162 0xeb41048ccb062a) (w 0x1f843ad83b3074e 0x26244ed42138426 0x22c62468d84864b 0x1d7a4edc48708b5))))) (q (q (q (q (w 0x155c3e642138426 0x15ac5564a3f8426 0xc942c18be29617 0x2b74552878500b6) (w 0x1e0432384130c72 0xc5401d879117ca 0x1df43e6834d0c72 0x28fc126875b0182)) (q (w 0x332c109830f0626 0xecc1d383ad0412 0x1c7a192c75f0486 0xc3c18a85dd0c6a) (w 0xeb41048ccb0162 0x2e4a2c1c3b3074e 0x160c3bc831d0a2a 0x84c1a685570826))) (q (q (w 0x82466580b10f02 0x1f341d983a7075a 0xa9c5708f7c8b07 0x261450287830a7a) (w 0x15342098c730ee6 0x1b3c32887790f9a 0x1d6c18a85dd0d62 0x824665830f060a)) (q (w 0x84c1d983a7075a 0x1f842c1877d0c6e 0xec3e6453d864a 0x824665853d0f22) (w 0x84c1d983a7075a 0x36ec12886768a7b 0x1e8c4bf89890c36 0x14542c8865b1e36)))) (q (q (q (w 0x297c3148d6084a3 0x1f440858c3b04ea 0x9443c886b11ce2 0xeb41048ccb0f9a) (w 0xc943f082130766 0x18dc3388b0b0ef2 0xc3c1d385830efa 0x94629e85dd062a)) (q (w 0x3d0c45f84b30e81 0x94c3c886650d52 0x1f342ab86370bba 0x82466585830efa) (w 0x84c1d983a7075a 0x2632128c2510f02 0xc4c187845b0966 0x184c2c1877d0c6e))) (q (q (w 0x84c3c085910826 0xc9602e86f284a7 0x14f63e886171705 0x157418282530916) (w 0x1de420982091996 0x177418a86371616 0xc3c2c1877d04a2 0x84c1d983a7075a)) (q (w 0x39c429e42538f9a 0x104c01d87910d52 0x1f342ab8251060a 0x332c2c1877d04a6) (w 0xecc1d383ad0412 0x122c36942098426 0x8243af42518c6e 0xaac70e8a248413))))))) (q (q (q (q (q (q (w 0x94e26984bf0546 0x84a182c4b715b9 0x82610488f90c0a 0x11b2109c6231451) (w 0x2af45c8446d8c26 0xe6225fc42f0896 0x171414544d38846 0x184c3088b968a7b)) (q (w 0x1b3e07784608b07 0x2b3c44482531739 0x1f544c485910cb6 0x1f6c50287d3133e) (w 0x1b4e2c1867484a7 0x1bce06e80ed0f75 0x1eea043c0f1010d 0x2c1238fc06d00ea))) (q (q (w 0x1b4412f86150c32 0x8c7128a6c8c33 0x132c5a8861313ea 0x1d6e261896c8da3) (w 0x1ccc225475f8162 0x2d52399c9eb12fe 0x194a45fc4851332 0x2a3c2ba8c4d05fe)) (q (w 0x18dc24588bb0322 0x23b24ccc8d5124e 0x26143d0874b1502 0xd3428a87950f3a) (w 0x148c2c889c291db 0x23fc21d893711da 0xfc67386530a2a 0x259c48a8b8d0f22)))) (q (q (q (w 0x25142a685710aea 0x18dc32a863712a2 0x19540d9827691db 0x5fc47682610c6e) (w 0x272130c191031e 0x17403181a31d9e 0x68c059857c813b 0x1d24023811b1502)) (q (w 0x57c1f6809d0dea 0x1dcc168820b0dfa 0x9d44f08d370eee 0x3c84440810b1352) (w 0x14542a9834d0486 0x251446a884711fe 0x11f449b8487122a 0x6241308951124e))) (q (q (w 0x211c46a89270322 0x1442023c96b1332 0x5ea04ec40b098e 0x2ce0e881ef03ee) (w 0x158a023c0471175 0x13c4720415f8d76 0x7be1e7842a82f7 0x39bc54781b31bdd)) (q (w 0x9864b588bb0c6e 0x1e421f6c403167d 0x28ec790818b039a 0x18545ce41cd9176) (w 0x3d0c729819e8ac7 0x37dc334866703ee 0x13844ef8dfd058a 0x22ec126896b0ce2))))) (q (q (q (q (w 0x15c46d989668afb 0x3dc448a86370ca2 0x306449b89510216 0x2542476c881108e) (w 0x2666423810b1b66 0x36ec4eec9dd0f39 0x15ac4a889450b22 0x104c4cc8937168a)) (q (w 0x1aec4b38e19122a 0x25b4440817f11da 0x98445d896b0afa 0x24dc2b58b448afb) (w 0x259c6298999128a 0x23b64e186bb0996 0x153428a84131705 0x24dc4a8894512ce))) (q (q (w 0x30647a18af90ca2 0x21a470c891511da 0x211c0e688810afa 0x18dc02388bb04c2) (w 0x5fc49388ff12d6 0x1b9412481da808f 0x98672a8476839b 0x15f646a81911175)) (q (w 0x10ec34e8a570f21 0x15f2476c92708f6 0x23b42bec84704fa 0x249c0238bb1006e) (w 0x26662be804691db 0x12843458d9f12d9 0x37bc281862905e6 0xd7c0b48b8504f2)))) (q (q (q (w 0x19047608dc71d76 0x1e44434843b08fe 0x266406f80eb0fd2 0x23b40238927006e) (w 0xd7c23f812486bf 0x30544114999924e 0x12cc18b88bb00f6 0x10ec23f846108be)) (q (w 0x23b41af89150c82 0x1fa44cc805b124e 0x11c2be88ed008e 0x137c26c801086bf) (w 0x5860b080ac88c3 0x254474d8515192d 0xd7c18b894502fe 0x1914691457d808e))) (q (q (w 0x13747028c5491db 0x10ec31e8f5f08b6 0x27866cf88689333 0x11fc4cc896d02de) (w 0x23543228e209333 0x3a6c4cc884704fa 0x249c1af88bb0afa 0x6a43c8435f808e)) (q (w 0x191420b82731456 0x6240c78cd50486 0x249c13e88bb11aa 0x10fc476457d808e) (w 0xaac2cc867c91db 0x18546c1878e9333 0x1b445a8850b0176 0x5bc43482a90996)))))) (q (q (q (q (q (w 0x23540bf802912da 0x24dc0238927026e 0x22ec2be884706be 0xd7e2428b54808f) (w 0x1b5c3f6856304bd 0x16446dd879f0f36 0x15f611b81c28ac7 0x274230ac3350d9d)) (q (w 0x86a367c4810ade 0x2d4188421b8c66 0x16bc79f4037806e 0x169c2b3860e8da3) (w 0xe941d784ea8f3f 0x231c2b48e5093a3 0x331c1ad80108ad3 0xfcc1e78ed2947f))) (q (q (w 0x3044504a5f8942 0x1fac3cc88ea94db 0x2af603a80229503 0x22822c1c58315cd) (w 0x1fc4504ae78aea 0x2c2e2458e3e960b 0x2d5646986a91831 0x3d744528acb0045)) (q (w 0x2e0e46986a91836 0x21b2452c8a505b9 0x13ee27d850b1392 0x2d7c4678ac50f51) (w 0x13ec36685bd0ba6 0x239445284b31eba 0x121c245882d1192 0x111c35486491366)))) (q (q (q (w 0x231c4698b55118a 0x13ee4698dfb1706 0x13ea366c5710045 0x13ee46986a91ed6) (w 0x229646986a91ed5 0x268c4e4c1711015 0x1e5c1d7874509ce 0x23045788d270aba)) (q (w 0x231c46188a113a6 0x233c1db882d114a 0xb9c14684b31ed2 0x18042568e4d0cca) (w 0xb0c4fe858f09f6 0x284c46986a905ba 0x104c4eb8c0e93a7 0x233c2628e471182))) (q (q (w 0xedc5378ed1105a 0x229446388c31426 0x382c72684ad0d52 0x234c27d860113a6) (w 0x104c4ee88ea89f7 0x39e445048a58a9e 0x111c3008a131182 0x3e44387460191a6)) (q (w 0x350c7cb49d38e7a 0x26cc50b49dd9526 0x180632488c10c02 0x13ec46a813f0045) (w 0x234a09fc8d30c02 0x27f609f88c50742 0x3b4455c8be91149 0x2bc446784131826))))) (q (q (q (q (w 0x3d0c44f882d118e 0x27f446186b71aa2 0x13ec46a8a1311a6 0x4fc462860106ca) (w 0x3407d413f9192 0x4fe09f88a089f7 0x20b41b88a51174d 0x154c17888c5090a)) (q (w 0x4fc261831d0cae 0x18dc46388c31192 0x15c411b86510c6a 0xf5463443718d76) (w 0xf560c985350a72 0x2d1428384c31185 0xec3fe88c50f16 0x104c09f865b16ce))) (q (q (w 0x1e0c4cf81628c03 0x229609f865b02c7 0x29a300c6011191 0x15ac46488c70b22) (w 0x4fc32d86010a9a 0x23441b888cf0826 0x87c3a881c086e3 0x148c2f981a102fe)) (q (w 0x1f243ce87a90a8e 0x239446480550a2a 0x193c58588c5105a 0x38f42c88d0f1186) (w 0x3d0c46383650826 0x2f3a300c13f0d62 0x163c76a87970342 0x154c306860f0b7a)))) (q (q (q (w 0xab46d347518a2a 0x1d4420089d513d6 0x2bc44628485105a 0x230c2a984c30182) (w 0x111471b86371192 0x18044678571046e 0x3d0c46383651196 0x328a156c13f0d62)) (q (w 0xab446a44459a66 0xab645088d106e2 0x132c20c81630a19 0x5bc0b9884f1016) (w 0x3c64467813f0cb6 0x2d4c2b441639182 0x196c45285070802 0x153c64e4371827e))) (q (q (w 0xccc46385698b22 0xdc425989db062e 0x11bc2358347085a 0x1fe44bf8989153e) (w 0x37744678b670fee 0x230c4d986371192 0xab4460813f0cb6 0x234409f8f3b11a2)) (q (w 0x180670c88a086e3 0xdc408a8e3b1186 0x23040b1882d027e 0x231a08ac8d1055a) (w 0x58e09f8225037a 0x230c0b18d59119d 0x45446284810c02 0x45646882ad1182)))))))) (q (q (q (q (q (q (q (w 0x58e1a388831191 0xc0a1b8ce190045 0x22822d0c6a10b42 0x2304358848113ca) (w 0x230c2a78a6c8c03 0x232c31a8637118e 0x2b9c32847519192 0x231446086b10ea2)) (q (w 0xab408a88d50c02 0xa6c27f460191a2 0xc0c2e981671a06 0xa6e17186a10d46) (w 0xa6c15882291a65 0x188c4628d690eda 0x20b432884810c3a 0x1abc2b78dc51ab2))) (q (q (w 0x23543588601119e 0x234415688c1022a 0x10bc2618d72822b 0xab62618ab48537) (w 0x2792300cd190605 0x184c4f646af8902 0x132c7788751931e 0x274c69f476d909e)) (q (w 0x1b4e54086d28f93 0x19ba452c29d19e9 0xa5e14b8631095e 0x2a72257c4211afd) (w 0x2fdc1f5466f85b2 0x12ac31843eb8452 0x11da05ac0b508e6 0x722318c39514be)))) (q (q (q (w 0xecc0c98f1f0c06 0x10841c38ed31d12 0x55c318835d1096 0x3a243f043878666) (w 0xd741c3839f00f2 0xe1e19981570c62 0x2bec0d8803704ed 0x128452f8ed3073e)) (q (w 0x2284318835d070e 0x2ec40ab8a7f1096 0x3a742a688290666 0xe1c23d8828870f) (w 0x3aec5d78de4870f 0xccc23f843b1b6a 0x1c0440546039142 0x18402e86c28c63))) (q (q (w 0x107453f897a9097 0x100429848e58802 0x26ce414897b8966 0x120c23948e591ca) (w 0x11e41c28e4093a7 0x239476984a31366 0x23961e78a5f1cce 0x390423c8385092d)) (q (w 0xf3c27284a314be 0x3b621c2c64911ca 0xe14462842f1ae6 0x239446184e90966) (w 0x13406a4385905a 0x112c2348979004e 0x1e0c4f58985089e 0x35621785070f0a))))) (q (q (q (q (w 0x35446289d31051 0x4f452f84b30802 0x13a425183850226 0x230c47283cf09ca) (w 0x163c73f853281ab 0x335466b88d5159e 0x26244508ee10a9a 0x190419985110f0a)) (q (w 0x12cc2008e9d14fe 0x35447288d314be 0x6fa06ac97b1052 0x4521c2c3510696) (w 0x29f47bb40d581aa 0x13967ce80228947 0x2182472c5731141 0x23424bdc6b917ee))) (q (q (w 0x26ce338813f1d3a 0x372406a8f6f1da5 0xfac4bd84af0c1e 0x26cc2d2854d0d72) (w 0x19c409f88d114fe 0x13c427b8ed29367 0xfae35c83ea93b7 0x372476980d519f1)) (q (w 0x1ae44bd84af0c1e 0x18ec2d2856507d6 0x1a3c17f868692f7 0x28144778bea93fb) (w 0x192c3e987db133e 0x213c7688f5711aa 0x25ec467863b1366 0x284e338813f11a2)))) (q (q (q (w 0x4fc46889b30a61 0x230c50984c50ce2 0x4fc4688e6702ae 0x100406a8a138ce2) (w 0x285e7398c1a81ab 0x294634586590d29 0x294452fcb2f1da1 0x30e4110888a94a3)) (q (w 0x10642f885eb1526 0x23544778a508443 0x1e2c3e9899f142e 0x230c4bd864b0fba) (w 0x234473381571366 0x222e31d8671027e 0x146c4d988bd0441 0x19c44bd88ef119e))) (q (q (w 0x18444ee88c88443 0x232c45e8c390d2a 0x267c3d0836508ce 0x1ab446a88ef0fa6) (w 0x192c3ee878b1116 0x230c4d9897b119e 0x4fc4688e6702ae 0x3d62445ced30ce2)) (q (w 0x151404a81a100fa 0x235416282b30b7e 0x1a3c464819b031a 0x144c29b86ad0066) (w 0xcbc74583df0c4a 0x1f4c3d085b10372 0x26cc4bd88cf0c96 0x18ec338813f11a2)))))) (q (q (q (q (q (w 0x1f743c58a5e8067 0x55c4d988c30c96 0x19c409f88d11cce 0x184469f88c8812b) (w 0x1cf41b284670d2a 0x101c45e88cb0e1e 0x23544778a13081e 0x267c3d08095137a)) (q (w 0x25ec467864b0fa6 0x399c24c863b1366 0x222c338813f11a2 0x3d52019c0d50066) (w 0x36fc46140958d5a 0x26cc26d84d7109e 0x19c409f88d10066 0x267c3e488c88337))) (q (q (w 0x6e43e985130f42 0x22f422384e70c96 0x26cc1b284671196 0x234473388ef0c76) (w 0x101c2078671027e 0xe520dcc97b119e 0x11ec7118333147e 0x4f40dc853087bf)) (q (w 0xf7c46184b31366 0x19c409f88d11cce 0x136e03e80228373 0x3b4c1f082211391) (w 0x1e2c0dc884f09c6 0x192c3ed8a050fba 0x399c1ef89b31186 0x6e6338813f11a2)))) (q (q (q (w 0x25472684e31665 0x230c0dc88d50cca 0x2344733819b07be 0x3544d98671027e) (w 0x15b445040338066 0x1ab450b40338066 0x66e317847881ab 0x1f4a0dcc04f1ce9)) (q (w 0x1dc6d742219dee 0x886110864a80ef 0x213c26281731de9 0x10ec46189b302de) (w 0x19c409f88d11cce 0x26cc53e8b2c87bf 0x399c21d88c3085a 0x1cf6338813f11a2))) (q (q (w 0x1f743c58ae11391 0x26cc1ef873d0c96 0xf7e338813f11a2 0x23d239ecc3913b9) (w 0x202c74b88c3165e 0x1e2c2858ae10966 0x8241f9864b0fba 0x26cc52b8b7708e2)) (q (w 0xf7c7338ed3147e 0x1f26338813f11a2 0x4fc46884751ccd 0x3934693488b8ce2) (w 0x222c2ee816311aa 0x399c32587d30f42 0xebc1ef88c71366 0x234401987c90cce))))) (q (q (q (q (w 0x142a3e4c671027e 0xb0c2da868d0966 0x16f459b82dd0b6b 0x1e2c0b189b111aa) (w 0x192c3e987dd0f42 0x231c4d983471192 0x19c409f88d10066 0x1f4570880a9117)) (q (w 0xf441ca83970af2 0x3b4427183d30d1a 0x222c2ee8dbf109e 0x26cc32587dd0f16) (w 0x1f2471188c30066 0x19c409f88d11cce 0x1e840b1847487a7 0x26cc733864b0fa6))) (q (q (w 0x23441ef8033118e 0x1ab446a8671027e 0x16d4726416387a6 0x1ab46b58aa905ba) (w 0x27742de88ef11aa 0x1f743d0878b1872 0x232428a864b0fa6 0xd9423388cb117a)) (q (w 0x177401988c71366 0x399c0b1847b1186 0x58e338813f11a2 0x33721e9c3a5139d) (w 0x15cc11b86070b0e 0x58c46786b90046 0x231c4d982210b7a 0x234446483470066)))) (q (q (q (w 0x38aa110c671027e 0x58c46788a10ae6 0x3a7c72684210b56 0x4fc4688e6711aa) (w 0xf7e0b188cf0ce2 0xe6418b84a708a1 0x2fe01f8071017e 0x3482271c4f108ed)) (q (w 0x54c25444f191ca 0xf7c34982211cce 0xf7e338813f11a2 0x1d644618b2f109d) (w 0x21b42718ed31c46 0x233c1108e6707be 0x192c3ee878b02c6 0x19c409f88d11366))) (q (q (w 0x320466e88a087bf 0x12cc271c84f1da2 0x11ec461850b165e 0x58c4678e6707be) (w 0x26cc32587dd0f16 0xf7e338813f11a2 0x11ec4618b2f09c5 0x142c2598163119e)) (q (w 0x26cc32587dd0f16 0x19c409f88d11cce 0x295c27887e089c7 0x107411084e316ee) (w 0xf7c7338163119e 0x138e338813f11a2 0xc5c278cc2d1939 0x2fc3f080790732))))))) (q (q (q (q (q (q (w 0x22f438683a30f5a 0x30e445085151196 0x27ac4bf81190f16 0x26cc32587d50fba) (w 0x10b420e83e10442 0x399c21d88c30886 0x2324338813f11a2 0x138c1ef8163119e)) (q (w 0x23944168033118e 0x322a05fc163119e 0x13c22bcc5d309ea 0x1dc1cb8317186e) (w 0x25fc08c80bf0906 0x145432587d513d6 0x110c21d88c31192 0xf8420e84e3085a))) (q (q (w 0x58c467822107be 0x22f44d98033118e 0x19c409f88d11cce 0x23ac08c8b8a8067) (w 0x2caa05fc97f1c5e 0x320442741198632 0x100c28384b3098a 0x23042ee88bd1912)) (q (w 0x58e2c786710066 0xdd401280450e05 0xeec219845506fa 0x7a40b181d90982) (w 0x25fc45e8e2f0a42 0x30dc3ee878b0e96 0x157c32587d513d6 0x4fc46880331182)))) (q (q (q (w 0x173434c40458ce2 0x88638787b702c7 0x100c34a83e906e9 0x185c28a81190442) (w 0x2bc461b80450c22 0x27ac2ee88cb117a 0x1d2c3e9899f0faa 0x231c2af864b0fba)) (q (w 0x4fc46880331182 0x312464440458ce2 0x32746a0852503d2 0xd041dc88c90a2a) (w 0x116c6ef8a07062e 0x10ec23f8f5d08be 0x1e2c02288c31442 0x1f744bf87a10e96))) (q (q (w 0x22f432587d50fa6 0x231c01988c10abe 0x4fc46885dd1cce 0x29bc34640458ce2) (w 0xa4c0ed85ad0233 0x323c146862114ea 0x1aac3328c8b0baa 0x4662d5811883d3)) (q (w 0x7a635581e91da6 0x399c0f481191c99 0x234402288d50d56 0x353a022c671027e) (w 0xcc46081198abe 0x19c409f88d10966 0x141a022c8c7008a 0x3c4c145413f8806))))) (q (q (q (q (w 0xa1c4c4899f0cea 0x2edc5cd87d50fa6 0x1c020f4c65b0c96 0x29fa110c8c11052) (w 0xa4e2a681c7046e 0x4521ddc16f109d 0x6a403683df8526 0x399c38088d289c7)) (q (w 0x14c420c88ce89e3 0x234c46084cb1512 0x4542338e6709e2 0x116c79c8e148b6b) (w 0x10ec27a84ef1eba 0x11cc33284471442 0xd7411088d30d5a 0x494080843b08ea))) (q (q (w 0x1b40068013022a 0x5cc40583bb027a 0x231414985b48443 0x6a403681150442) (w 0x8860b9880b0776 0x263c69785df119d 0x71c265865b046e 0x16d4733854d11a6)) (q (w 0x3d62149c11508ce 0x6342bb45cd8cde 0x70451c8a5719aa 0x19242ee85cd175e) (w 0x4f4080843b022a 0x23140928013001a 0x202c11088d50526 0x1b40d483bb02e6)))) (q (q (q (w 0x2a246cb88c08b9b 0x4041c385cd119e 0x235414988c5024a 0x3400981150442) (w 0xeec09e81a900da 0x1b9a080c1731016 0x120c46188c1098a 0x4542da88c508fe)) (q (w 0x5cc405810109c6 0x40603681a90776 0x4541ef80711051 0x12540388a888443) (w 0xa4e08081150c92 0x182430786b30bb5 0x3ec04c8cac87bf 0x74404f80ad02e2))) (q (q (w 0x142c20084b304aa 0x1ae400680130a1e 0xb445db40998c7a 0x454731827911aa) (w 0x356c460409f8442 0x1a404c44e38066 0xa4c11b84e31016 0x27c4698033092e)) (q (w 0x353408a86490202 0x233a04fc1150442 0x181446042938c0a 0x45404f88cf08f6) (w 0x234c3c58d008b6b 0x125c32580330fba 0x192411085b51186 0x234a080c101022a)))))) (q (q (q (q (q (w 0x131426588c30132 0x202c2858171109e 0x14c08982371ab6 0x26476488ce8133) (w 0x6a404f40999142 0x3404c8023110e 0x27e2878413119e 0x2dbc2628cad1185)) (q (w 0x32cc0b88cd5109e 0x1cc6dc81c10316 0x8862598e690fc2 0x234c35c8a2104a9) (w 0x23d425984c50996 0x8ec0118221034a 0x19cc29288c68443 0x38c22480250b6b))) (q (q (w 0x6c02f87e10236 0x6a44648a83157e 0x11bc46580c11186 0x16d2012c8c10966) (w 0x46c07180d9004e 0x16c038817f0fc2 0x9454481c31d1a 0x23043a985730dd2)) (q (w 0x34a46ad83e30966 0x1e2c237850f0a16 0x10dc37a897f130a 0x1f74461842d0c2e) (w 0x2eb43ef87d50fa6 0x232c45e864b0182 0x42c09e8115046e 0x9e03c8ee8804b)))) (q (q (q (w 0xccc21f80e308c5 0x39a43f040d98c82 0x29fa013c54d004e 0x3a7401380711512) (w 0xf8e12586e4804f 0x6a40c9818d0fc2 0xbec1c6860e8893 0x1b9413a8ee10b52)) (q (w 0x72403c87e10496 0x3a7453f82370892 0x9e2a680270352 0x233a1c6c0231052) (w 0x192c01287dd02f2 0x399c08588d31bae 0x31e43a94025918a 0x295a0bcc5c912de))) (q (q (w 0x1126460843b08f6 0x2302231c0ef17f9 0xd946da45b5960a 0x1ec01145b58b6a) (w 0x17360298dc68b93 0x32f22dac5b508fe 0xc5c23a864b068e 0x18c22efc43b08ba)) (q (w 0x159c301462182e6 0x3d74022845b1142 0x11623f843b0c7a 0x281c18886210891) (w 0x111c5e6812501de 0x11fc23a83870b6a 0x11446985b58876 0xa4c23f843b1c0a))))) (q (q (q (q (w 0x16d446980331182 0x192408a4045822a 0xa9607a82a48b6b 0x16d446883871a9d) (w 0x8e446746038966 0xdd40b088a10826 0x11d42ef834700b6 0xcb44608cb51016)) (q (w 0xc5c1e983cd07ae 0x192c3ee874b08ba 0xe1c21d8045105a 0x19dc0f2852882c3) (w 0x32c425b8a250b3a 0x21b4169850b1322 0xa2c107816113b6 0x25fc4c4899f0f16))) (q (q (w 0x2edc3ea87d30fba 0x234c463865b0c96 0x117431e8641062e 0x232c45e860308be) (w 0x23441c386930876 0xb5a0b0c7750b6a 0x1a64145820f197e 0x7963a787310cb6)) (q (w 0x213c15280990891 0x10ec23a8d4f0996 0x192c3ee878b02c2 0x23441c38045105a) (w 0x27c15240998b6a 0x8e60b08045105a 0x1814110c221119d 0x8e407d80130a16)))) (q (q (q (w 0x1d2c3c58cb51016 0x377c18b864b0fba 0xcc31e88c108b6 0x20b421d809911a6) (w 0x16d44688387008a 0x13ea04cc60302c2 0xe1c6a641618026 0x8e604c847d11a2)) (q (w 0x143c28584130441 0x20b46ad880b013e 0x26423d88c10472 0x29bc1494099808a) (w 0xcc31e89bd1182 0x26446a84cb11a6 0x27e42784b3022a 0x32b2110c66b1a4d))) (q (q (w 0x1a7a11cc641067a 0x32b4467861d0d66 0xde41bd83170826 0x212c32587dd0e96) (w 0x22f41f083f90ea6 0xe1c04c88d51196 0xd1c08a8045105a 0x3b4c33584b0808b)) (q (w 0x1d7446080af008a 0x26446a8479054a 0xebc1b040458876 0x77c0c242938eba) (w 0x104c2c885230be6 0x26c43d5820b0b9e 0x1f6c4bf87a1140a 0x145432587d50fa6))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c46486ff0f7a 0xa4c76983e10e1a 0x1f8400d8239118e 0xa9423c8347008a) (w 0xe1c21d88cb117a 0x26446a80a911a6 0x1163ae88c1022a 0x11e402c81011141)) (q (w 0x10ec022810188e6 0x40621d8100808b 0x40423c83a506c1 0x11621d875d008a) (w 0x1f743c58d5b1391 0x4541c381150c96 0xcb4152845c8203 0x404460844908f6))) (q (q (w 0x131c25b80451c9a 0x235404f80a911a6 0x34c2022c4b30132 0x34f422f40998d56) (w 0x25fc4c48b0c813f 0xd41eb833e8203 0x21540748832806b 0x2a6461441859182)) (q (w 0x25fc4f5831d0b22 0x82e718891883bf 0x381423a838b1af9 0x10d465581788527) (w 0x14944b7846f0642 0x25fc54f87a50b36 0xd3428a87f70ff2 0x2d5a152c5531d8e)))) (q (q (q (w 0x12c21a81790642 0x25bc5af846f0b36 0xd34152855317ce 0x1d1c54f87f712fe) (w 0x5e628a87f90f4a 0x1fe45358d0117bd 0x33b2152c7fd0f16 0x15444dc842f0986)) (q (w 0x26244f5865b054a 0x1a040bc42a58fee 0x1fe43d28009054a 0xa9600f832682f3) (w 0x11bc23486171925 0x1b0a190c7a1130a 0xc3a082c1050212 0x1e4a19fc5391676))) (q (q (w 0xcfc0cc83758412 0x2c3c39041998c86 0xdd219fc64319aa 0x20da1bcc0e101e6) (w 0x2a721c5c8350162 0x3ce429943d785ba 0x2c449944498c82 0x12ec781445f9246)) (q (w 0x3bc1d644bb8862 0x92452644fb81be 0x177e244883e8b9f 0x180e1968421073d) (w 0x13f2310c28718d9 0x34d227ec3a50752 0x34a4285850f096e 0x25dc107828a8c63))))) (q (q (q (q (w 0x1a0631987ce8cdf 0x380234ac6ad1d85 0x1adc1db469f8d66 0x22e0f6808a876f) (w 0x3d9a0f6c6451455 0x19047c146e98576 0x4d616d81348dff 0x265a16dc565095d)) (q (w 0xb7c19f44af89ea 0x1c0e35c8860867f 0xca212ac6b904a9 0x156c32543299c5a) (w 0x168e2bf85a28e1f 0x3322310c57f0c41 0x74444c47218b02 0xd261a483ec8eeb))) (q (q (w 0x23a21f6c31d0e65 0xef43bf47339cda 0x1e4e2448dcc8eff 0x17a2129c55b04a5) (w 0x32940f245e78bce 0x17a66468c1c83cb 0x253a3d5c0e31419 0x250a3d6c9130ab2)) (q (w 0x3a6a3dbc94f0aa2 0x3b823dec2e3067e 0x253a3e4c18d1dc6 0x33446947cf8aaa) (w 0x1f3c4b247df908a 0x4ce12581328f9f 0x217229fc53f0515 0xdd241fc8550ab2)))) (q (q (q (w 0x18e473c484b8022 0x221e35d8ad290c3 0x196c5a9488b8ae2 0x17841f287209133) (w 0xa2c2838b89041e 0x159c41748c7976e 0x1c042098817103a 0x200a417c5311aea)) (q (w 0x612417c82f0dce 0x44c126882f1b7e 0x6160b980e901e2 0x20be35982e313ed) (w 0x246a0c2c185185e 0x20ea46ac0b10052 0xf9414548e584fa 0x92476e81da87cb))) (q (q (w 0x8d424948e98c5a 0x42c618887e8927 0x23d62178c2891df 0x25ee4f5897f16f1) (w 0x64473288a30385 0x26ce35d8af8932f 0x24d24e4c0791cb5 0x154c4bc89130d5e)) (q (w 0x21145bf8934939f 0x244c78c86af1862 0x24944a78553139e 0x26cc4a186230c6e) (w 0x20824e7c6bb02be 0x1e0c4338ae102e2 0x25e45bd8985098a 0x3d624eec8ef13b7)))))) (q (q (q (q (q (w 0xf543c081a900e2 0x2774316824b0492 0x249442287df126a 0xe0411286350722) (w 0x153c48989431c32 0x253c2a689650aae 0x3a34059819e87ab 0x15f611b8bb50afa)) (q (w 0x335408d80b30529 0x131437a8867014a 0x1f7c4e78b7b0eee 0x24d44778637124a) (w 0x244c78c88450902 0x15f44a1894f0aa6 0x26cc31182371aae 0xf5435d815f1116))) (q (q (w 0x363c43342958a9a 0x15f414a82e3014a 0x21143ef893511de 0x154c4898f190902) (w 0x188c31b8925129e 0x222c4d98d571286 0x15341ea86bb02be 0x234c1c887b6852b)) (q (w 0x25a4065827d0046 0x27b40d687b687ab 0x219c26289ff11a6 0x32c21788b902de) (w 0x6b64b483d5108a 0x3c1c07680dd0f01 0x273e0c981c887ab 0x1a8a197c32f09a5)))) (q (q (q (w 0x244a269c66b09e6 0x12fa4eec94f0076 0x3d0c4338c07098a 0x3c54489841302de) (w 0x6b4422895b000a 0x253a25fc94f1172 0x6b24ffc9130aae 0x27fc25f4a0d852a)) (q (w 0x250c2a7894e93ff 0x21144ff8e1b0c6a 0x12fe0d688b9097e 0x1d0c3b78e85017d) (w 0x2e844b78553096a 0x188c4a7851505e2 0x3d0c3288943180e 0x25942b8842f11f6))) (q (q (w 0x2fe48981ad1172 0x1e1459c836d0a11 0x12d63b089eb130a 0xda41b789f31671) (w 0xda621784b50896 0x256c0028b4d017d 0x25940d688b9108a 0x131478040bf897e)) (q (w 0x2fc78c891306d2 0x21140d684bf12ca 0x301c2098b90817f 0x15c42b58965129e) (w 0x12d648988b9035a 0x23d2002c2950009 0x250c489874513d6 0x6b42b58575096a))))) (q (q (q (q (w 0x1ac47a144b59172 0x2fc06689da897f 0x145c31188ee8e87 0x6b422384670e86) (w 0x1405f81131172 0x6b445c896512b6 0x46c02d8a86800b 0x2945ed8cd50b7a)) (q (w 0x1dcc43386f50f4e 0x2dec4bc84c50eee 0x6844778943052a 0x57c12686230afa) (w 0x195c24889b3129e 0x33425a80050d76 0x111c23381ad1172 0x302002c0bf0226))) (q (q (w 0x256c45c8005141a 0x191407887c4800b 0xa5675e8c4a817f 0x257225ac7330e21) (w 0x2494002893507aa 0x3abc4334517817e 0x1eb40b9816f1c6a 0x145e05f89250a2e)) (q (w 0x1c4628b8abb12d1 0x249400288bf1269 0x1c4428b8969017e 0x10cc0df43d587aa) (w 0x145e22a844f0862 0x1a0a1eac3d51171 0x9ac136829d02fe 0xb0c43546838b22)))) (q (q (q (w 0x35b42768d5a8e23 0x15cc4958933120a 0xf742dd44ed8ae2 0x280476243dd83fa) (w 0x1cce4c4897f0b3a 0x1f743c584b70a15 0x3534022850a8e87 0x192a022c115070e)) (q (w 0x2e945a7411594fe 0x19f4308865d0b2e 0x1c3460543878cf2 0x22fe19d845c90d7) (w 0x23be3c286131561 0x23d6201834b1631 0x8a4adc43513e9 0x42c6d949db9c6e))) (q (q (w 0x2b3c310867893e7 0x42c67b49ff8cb6 0x283631188e89403 0x452509c63b1aed) (w 0x28862da88d10bba 0x1d72515c6230d1d 0xefc33a4a4d89f2 0xeea1dfc4c70a0e)) (q (w 0x119c73388d30996 0xeee28585b511a2 0x5c440580270049 0x1fd426588c1109e) (w 0x20b4011810b0a16 0x399c46988c90776 0x962da88d108ce 0x192c2da838d11a1))))))) (q (q (q (q (q (q (w 0x943c38a6b004f 0x234a012c5b511a2 0x29ac6b6438d89c6 0xcc28588c10f0e) (w 0x16d446888c911a6 0xf840d283de8777 0x15343d984271166 0x177411d88c10046)) (q (w 0x192c0f5851d078a 0x19e46f381151ada 0x163c4f5898914d6 0x1e143c386130862) (w 0x232c28589ed0eda 0x16d446888c9117a 0xeec0b9882d15ca 0x230c0b8884f098a))) (q (q (w 0x202c01288c5008a 0x16d401388d0822b 0x1e2c680838c804f 0x230c08a80270fba) (w 0x9601288c5008a 0x213c0198b7d11a5 0x1e2c012886d02ce 0x131446140278fba)) (q (w 0x10542788511008a 0x213c01388c11052 0x23440b581671016 0x1e2c012886d0b6a) (w 0x283413a40278fba 0x1e44e740338522 0x11451e87e0808b 0xb8451088cf046e)))) (q (q (q (w 0x3a742a68d6d1182 0x9c32588a11476 0x21b42da88d11192 0x33540194025804a) (w 0x1161718bfa804f 0xf340ff82f50f3d 0x63477087c9006a 0x168a01ac2370b52)) (q (w 0x7f45e5411583c6 0x8861d782208477 0x17ac2f881e30e31 0x15e1fd805683c7) (w 0x31e43180c71081 0x340a17ac7fb10b1 0xafc31f83eb1702 0x286c446438d846e))) (q (q (w 0x2a2410b8e388777 0x30fc48280bb00fe 0x131444f89330232 0x4dc46c89171252) (w 0xb4444789371156 0xe340b7830310b2 0xf1631f82bf0d72 0x6121f0ccef126d)) (q (w 0x624133811d1f32 0xb4411b83e105ba 0x21641e283d50996 0x61609b891702de) (w 0x27dc0c2888b1265 0x181c3f78d48830b 0x24dc2ea84ed05ea 0x2054265891719ea))))) (q (q (q (q (w 0xa7411b8173026e 0x61458782bd10b2 0x9fa0c2c3c507aa 0x83c13fc1cf0e46) (w 0x2acc35f81eb0546 0x196c4968a09174e 0x216217ac4c3126e 0x93417a83eb82de)) (q (w 0x4dc48b86b30226 0x6160c283c507aa 0x9217acb0f0049 0xf0c57a43fb857e) (w 0x38e40f68cba89c7 0x364a276c645161e 0x13c632282430dd2 0x13c40d281a909d9))) (q (q (w 0x131449244f18052 0x27ac2f089d48a3b 0x168e261844f160e 0x16d648880291209) (w 0x2d9a38cc4f51881 0x184c55a47239422 0x1e144f582a915a2 0x24523b6c4c30a22)) (q (w 0x1efa3cfc9671e32 0x5bc4da80bb1e22 0x18e465447e1891a 0x28dc31189da8feb) (w 0x94546879f0ff7 0x113c53087ef0fea 0x10bc0b788550fc2 0x14261848d121e)))) (q (q (q (w 0x26d43248a530162 0x195c2b888a68fc3 0x1fd63f0890f0d76 0x3c643588f151169) (w 0xbec4b9480b8fea 0x362c4b2482996c6 0x5bc414802510c6 0x1f846c4880b0f3e)) (q (w 0x22d23cfc7f51e32 0x373c32a890f0aea 0x2c4406347e18c72 0x142618b7b0176) (w 0x31e49889210162 0x31c0858c3110f5 0x1449240c79262 0x13bc11047f5926a))) (q (q (w 0x3d407183748443 0x20b667a8f4e9017 0x188c31b890309a2 0x213e35d82a915f2) (w 0x213e427889f1225 0xc0c48a82d1187d 0x3d0c3ba82b11946 0x93448180cd0986)) (q (w 0x2c8c48986bb046e 0x18dc57c486d8ae2 0x1aec427885510da 0x30c4438484f914e) (w 0x32455f486d8216 0x2bc02d89a90236 0x1df46f186f5153e 0x272405987ff0ff2)))))) (q (q (q (q (q (w 0x21c41688cd512ee 0x59c0528dd71322 0x247448d885710da 0x3dc411b8f371232) (w 0x15f40d4865b0d26 0x9342b78af90c46 0xf82436c15f0d76 0x216426180a505a2)) (q (w 0x1abc7b8886d122e 0x2be4311857d0d26 0x57c35d824d0ade 0x183c0eb8606814b) (w 0x17dc54385ba83af 0x5d21f0c4210726 0x2cc181849305c2 0x176c1d285bb03f6))) (q (q (w 0x4f40eb83e10c1a 0x1a4c35d89e5014a 0x93411b87750ce2 0x1fd2052c56f02be) (w 0x3dc43cf80a5113e 0x1aec42780230d5e 0x16c085811a814b 0x2cc1818de31876)) (q (w 0x176c1d285bb03f6 0x1dd40eb83e10c1a 0x1dac37a86510c6a 0x24dc49380cd1cc2) (w 0x1fd44f28237049a 0x1abc7b8856f113e 0x7ec56543e18d76 0x1aec11b8ca305c6)))) (q (q (q (w 0xac426981748afb 0xb740cf830310a6 0x7d465145bb884e 0xe4c2ea8de30b76) (w 0x37142be860f0c0e 0x279405283e10727 0x213c2b78023046e 0x29612686bb0f3e)) (q (w 0x8dc2b7824d0725 0x1afa1c9c6bb13ca 0xf8632d8cf519c2 0x142618393108e) (w 0x1abc41a88370716 0xe4e35d82371ee2 0xa84107804d1c25 0x30c06986bf054e))) (q (q (w 0x196c67a8ba71b0e 0x130c2178e3b13ea 0x20cc1c9882a8adf 0x1afa052c79f014a) (w 0x8a1c9cd870c26 0x9435d863915f2 0x31a052c0a50afb 0x90c3f08481090e)) (q (w 0x294420890f0c72 0x15d460040c78f3e 0x2c471d89648b77 0x386445a45f7819a) (w 0x210448785f71242 0x31c012879f014a 0x1abe2188b888bef 0xa84697899113da))))) (q (q (q (q (w 0x196c4a58cf5054e 0x24844b380cd0986 0x259445a8e190b76 0x12041128d89127e) (w 0x23cc48785f71262 0x943cf80a51082 0x2c449045bb818e 0xf6468b45f78052)) (q (w 0x13bc2588a2c8eeb 0x13bc72044b18cd6 0x285c25087748fc3 0x26f43328095190a) (w 0x3744ae47758d5a 0x21b603f8960909f 0x15b4446cedb132d 0x2592447c8b5069e))) (q (q (w 0xb4444d8967176e 0x258c480897317da 0x16ec4878025111e 0x18ec3ba488f916a) (w 0xc5c1e98f0a8eeb 0x27ac2c384550eea 0x1e144b2854d1202 0x381459788e11b7e)) (q (w 0x34403f817313a6 0x120c0b78863098a 0x30fc4b3458792c6 0x18bc6d18a3705a2) (w 0x131406881530b0e 0x6b22c3c16f10c6 0x161c49885f71c76 0x5bc431896301a2)))) (q (q (q (w 0x25944808d9e835b 0x161e49887930bee 0x2f342ef8a5706e9 0x248424485870876) (w 0x5bc03f8863035a 0x223c45a8f6112c6 0x6b648785bb12c6 0x25922c3c27d12c5)) (q (w 0x9f401245f78bee 0x223e4b980248eeb 0x5a442082e10b0e 0x2404065458790f6) (w 0x16ec0d685869137 0x161e3008274835b 0x9e2300c2310da1 0x16bc7bd405180a2))) (q (q (w 0xb6466a82df1a06 0x9f441945af874a 0x1dd620b87749143 0x1efc32d8c9b07a9) (w 0x245461f86bf0176 0x131418182d105c6 0xf343e448b390aa 0x153447e860f1dc2)) (q (w 0x244c3df80230946 0xa7416182bb03f6 0x131422382311166 0x238401241fb90aa) (w 0x90c41643cd90aa 0xa7442a84c5079a 0xf344578912879b 0x7ee0fd8cd50b0e)))))))) (q (q (q (q (q (w 0xb4401a88fd176d 0xa440e6844704ea 0xf3615484a2806b 0x23a401287bf11fa) (w 0x1f2642a86230486 0xd4168854d176d 0x131414887c904ea 0x244c48a802310aa)) (q (w 0x5bc0fd86b90d66 0x118c0924035835a 0x18f42da847f0876 0x362c48941fb81de) (w 0x381c76041fb83f6 0x16d412a847f0876 0x24546ce89130c7a 0x5a416882e305be))) (q (q (w 0x8a231c16f10aa 0x92c3bd87c99472 0x5bc42a81fb04ea 0x368401988fc83f7) (w 0x3aec731482d9b3e 0x11fc21d8db51167 0x16d44168912916b 0x118c0fd8915116a)) (q (w 0x920fdc16f10aa 0x240c0fd80bf817e 0x118e7548a2483f7 0x6b42dd803503f5) (w 0x7ee66d8024806b 0x922dac8910049 0x9f4453882d8e56 0xafc1dd48919066)))) (q (q (q (w 0x32b21ddc6b90e56 0xd445048bd8c82 0xd3c47e8b9e9143 0x229c66d8903057a) (w 0xe4447e8d9e9183 0x944608855114e 0xd444889131142 0x109c0ba4035835a)) (q (w 0x8c0a982370c12 0x73c2a6872d05ae 0xa8c2c7820f1a9e 0x1afc2de85810556) (w 0x44c6978ab3131e 0xd3a448c13d0cb6 0x22440d6488d911a 0x83c3104891806a))) (q (q (w 0x33d4697898f0d7e 0x30cc01246218cb6 0x188644886209143 0x2b32448c34f1151) (w 0x336c48c891b0aa2 0x224666d82bd1122 0x132c68886450f89 0x213403884ce914f)) (q (w 0x132c4488857114e 0xd40d686210986 0x13c445c44cf804a 0x1eda278c9350fea) (w 0x18862a688b9111a 0x37ac2768dbf1249 0x22e431082431452 0x7340c48ca689db))))) (q (q (q (q (w 0x37ac4ba878101c2 0x219c64c88b91452 0x9412184cf09da 0x13b61ea8844899f) (w 0x20d4261883d03d1 0x7a6012882519b6 0x7a4758834f1055 0x7a60128825057a)) (q (w 0x1e2c56783bf118d 0x1f743a18989133e 0xaac15187d50fa6 0x132c32d8b9b0c96) (w 0x1594446882a8c43 0x3ac43104743804a 0x7a600481e90e86 0x160410781eb04fd))) (q (q (w 0x34bc4c78ab3050e 0x215a13fc65b0d7e 0x49403f816f0652 0x12cc26184cb140e) (w 0xca601281e904fe 0x9fc26184cb1465 0x6b40f483290912 0x132c42b41e9806a)) (q (w 0x7a4276427f8986 0x249a0f4c025099e 0x90c37486451a02 0x1f743c58cd51176) (w 0x25b44b987bd0c96 0x7a601281e917da 0xca617184210b5d 0xe5c03583ad0bb5)))) (q (q (q (w 0x5d479284270c16 0x27ec40681ed08ae 0x67417185ad0652 0x3334667814b02fa) (w 0xeec58f87030606 0xafc6508c9b071a 0x7a435c863f0e56 0xd40d680250486)) (q (w 0x8c2b981d682fb 0xd466a8d030b5a 0xb7c16c81ad0d72 0xd60d686b90b0e) (w 0xc0a0cec8d51255 0x22bc01a41d78452 0x73c39682d683d3 0x8a66118834839f))) (q (w 0x8a15fce7b0045 0x33473041938326 0x133e4cf828a8653 0x11ba024c0491205) (w 0x15742c1446f95be 0x130c21785838b22 0xb5f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,138546787311701),(4,548888),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(17,168),(18,1474612),(19,132506520486057),(20,139102516093015),(25,132506520633513),(26,9372085503512391057480),(27,896314743211597958),(28,876630),(29,572019281995948105),(33,161631296610313),(34,140754603065510),(35,139649050722388),(36,9187505485984052207700),(40,12751806599),(42,129661131468293463519838233),(43,13423403151),(51,14130714927699797540944),(59,950370032562618505),(67,959370086871089305),(68,386578382959305066761281567924922548912145),(69,1207024624592855044),(72,9335083938325132976273),(74,1148557009979482334),(76,1148557009375371469),(78,193522435727433),(79,604181237950603191449312477208),(82,136905371811912),(83,38387896287284599928447056),(84,140204712829085),(88,16979255381),(89,9445877012551364354213),(90,604183051560720600715033223315),(92,118207835963539),(95,14295441460),(96,6235476935654773530676),(99,136901345280072),(101,66527433515093),(103,10884056434532395089986),(106,140204712960207),(107,17114833134),(108,8449599694788474675347),(109,9150292209824074612856),(115,2515281262251981731506388558430236),(126,8154415727273508487300),(127,954862087519273109),(128,126035128867289459990233148),(129,139652943757470),(130,14647012049144898576388),(135,9150346227178059522133),(136,4686036006803893559316),(138,37480722248663321169764398),(139,257522056758420681496339882004),(140,66527232229449),(149,2150128559605231334346751075393563),(151,1270082716897075218),(152,117108659953811),(153,120407060545683),(154,1139513522008613011),(155,117110136447129),(157,1004404982089474194),(159,193520221151305),(171,1031445275377049801),(175,16712081637),(176,810733705035423879),(177,115465919361883271978598478),(187,5111761501465224958596606862622853),(188,948327659004351385512731926552),(189,120411020517535),(190,66527970263092),(194,8892294513365406130262),(195,1787984030600568836),(201,15369281669),(202,140754200207561),(204,594281345004146896828609216646),(205,122060220711091),(206,139102583201894),(209,161631296610310),(213,16980091015),(214,16107044936),(220,3911029531088892821543),(222,572025879736918101),(223,262470492295739760873408970758),(229,134704671678632),(230,1425580),(231,3910993502291873857566),(235,1153054008510218415),(236,881516070503235683983752314957),(237,12483674284),(239,1032479775865302696978226421780),(240,1121530463204860105),(241,7464206541842064429518990009024528),(242,7748194943147169216750660604108830),(244,1144053401694109768),(246,117110606307475),(247,1080985420631228560),(248,1616862093402579047),(253,14295474228),(260,80273342496881),(261,13872978480700976848980),(264,9335083936124767641736),(265,16443056263),(269,139104663568484),(270,16108085391),(272,1153061708447310039),(274,136904567349449),(276,136903425425432),(281,77380587593332631719485585),(284,8449599695888791535749),(285,130302598029444),(286,9150287705672744869909),(288,5608467797629438206005),(296,623997043475842467535691219097),(297,7646782895130054720405976321114141),(298,1139544862318362798),(304,65289927291497307614773384),(307,103366241058964),(311,16175145189),(317,109414159106183),(319,116558702551133),(322,3791296842547965798876687812898302277837701124),(324,9150242659781671559193),(325,210015244755054),(326,77380587633871626241040558),(327,12752232635),(328,1433769),(329,1049457474863251593),(330,4686017987458655510601),(331,76776087803544670194516123),(332,9335034403677772824780),(333,562997787881627673),(335,14905446626656480772125),(338,11953868503918762827785),(342,563017029335515196),(343,131954817769489),(344,12685000861),(346,1433772),(347,139100905971886),(348,77380587606848379209236637),(351,16711983320),(355,1878069769795043388),(357,563009333223882812),(359,1135011022027219100),(365,9445818459157327061168),(366,17114325164),(370,9335151512109410754719),(373,9445881516150320627871),(376,3800484193329906098249),(378,12685000756),(386,1585335795895197769),(389,32039670540121858879045636),(390,1121517267924459668),(391,108311694327940),(392,109411205955716),(393,116008275722372),(394,124804368744580),(399,16175145161),(400,15238334720356054130758),(402,257515709381291290243394338823),(403,11953868503918762827780),(404,12544348967910376906777),(405,6653432566578965862614287772098630),(407,70126147069782688925884552),(415,15369494709),(416,1026932878649892996),(417,815235655193903188),(418,1026937276964839556),(420,47834058006550),(423,125906699329705),(427,12027664488512367419398),(428,11678351519),(431,1121523864993964185),(432,113263121064070),(433,117661570228358),(435,115758447712288025130352676),(436,472928544247947337),(440,16711852233),(442,131951194325124),(444,1080963426908545158),(447,66498779337646440900370566),(448,136904567234713),(449,8707894637619850805385),(450,262474421489152474352848510994),(451,34714655890159442204415185575345021595649076314156),(453,1139528367697231896),(454,139104395632817),(456,15369412777),(457,572007736049909782),(464,139104932782293),(465,15053020595190753755202),(467,112709740839044),(469,1720444885033148487),(470,113809252466820),(472,115465033918169381509677135),(473,120406322233476),(474,14020088513049668321325),(475,139104932782233),(477,139104395952309),(479,1711561380836884557),(482,9335137986467121537110),(486,309521583664725556487421927444),(489,139652943683742),(490,138550613057660),(491,140200283308198),(494,138554371768461),(495,72846488539933675269521582),(496,1153018270153941084),(497,1409171),(498,1720444885033164879),(501,117658012532764),(502,126034354072506568654004260),(503,15237506044828867674126),(506,1720444884228038755),(509,16980090932),(511,12027736547755672788998),(514,1117003217701371920),(518,7708127775836839348035373819830342),(523,12685058217),(525,2271892346101135253292025345753104),(540,14757800630218742456338),(546,77380661380308927899893917),(548,71335183677961896652873934),(550,3394592769464752177172),(558,990910679573102740),(559,1139547059529613432),(560,995412629462950021),(561,517249969098023311461261407400700556984364),(562,9445881522748330311893),(566,1540298698364862486),(567,50583373922326),(585,1044945625811288209),(590,3449173),(591,15495814511654205014042),(593,37783396443447943907213332),(594,67626139836438),(595,7383678546518012172228435154403396),(596,9371918885175290282142),(598,1148557009912176828),(599,9445881502405955821775),(600,631415919036265033522105000068),(602,6936846554034029848095254806446084),(605,1878069770197835802),(607,140204444524713),(614,119688268305299409180672066),(615,227057674985582),(617,1153061707037786271),(618,108203030288100962368938063),(621,13490069641),(625,1711436586065436741),(626,1031441426616492185),(628,138553297895580),(630,138550612819992),(632,1135024765989257337),(637,959380530352267398),(638,139652943757517),(640,8412688192242479177875),(642,140202431144134),(651,841831266642862133021270769670),(652,1868003),(654,1135023662652170269),(655,7707850503865366739109016880250917),(659,9445881522748598501550),(662,563000536795152406),(663,586837986777181534616590286980),(664,66527433556048),(667,1062977070777794724),(670,1720444885033427023),(671,945889557857643583224289091666),(672,508967238012370992),(689,309519165776233357734404456468),(692,13134644792563942072388),(695,38388006936212298646700085),(700,1148557009375387855),(702,16712081460),(705,37783101282031965672456265),(706,954846692007116853),(707,140753663148220),(708,1657456611449176137),(709,122060287959206),(710,8043730788922128744582),(717,107599010100150317097787465),(719,277331515939669825596911108140),(720,77380661420845721116459196),(721,37783433377478933333295124),(727,4612194980716457140297),(730,77380587633869974691758132),(731,1153060609002799277),(732,140204712960173),(733,16711024712),(740,10268844169),(742,972895731307323527),(743,105015374389413),(744,311994441502579288907440308268),(748,131957436039342),(749,139654017433774),(751,117111478493317),(755,54504919637412299927791182603600052273),(756,63477857651019558896096082630403194911),(758,111225344864161882049978405),(762,9445872502353861918877),(763,1080932088410931287),(764,9003056068993060839629),(765,131957436039335),(766,1589875680345776150),(767,9445854489604217438360),(768,9445818460806594502829),(769,72846340893926240267346056),(770,8121098313),(778,73752444949314405024342149),(780,37782326446705681499455508),(781,1878068121400131634),(783,1022438075987951764),(784,4686036011203080765469),(792,871547570499809213377692418092),(803,64383048409795003325325405),(807,140204444410069),(822,2535568626940742411793932958859284),(823,210015244754991),(825,8449599694789079015572),(829,63140865368410444705342629295335899156),(832,139104664338552),(833,4949356131387888663211541839781980),(838,1153060608667254972),(840,13208337187768711503919),(842,17114833103),(846,1031441426146336915),(847,140203907473567),(855,2576140873485459673672115334627372),(858,1117010365533306933),(862,1080947481573662744),(863,69827176398910),(864,1769950938648330244),(865,1787965337157812228),(866,414379000178720788),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,16712081641),(871,1139547611097391305),(872,77380144830927622167199917),(873,309517654655861357337215934537),(874,12581242467603137863709),(875,3547445),(876,9445872510600199495868),(877,3252489),(878,3350793),(879,9924825742699498405954),(880,15089778950056423038980),(881,14942214005765513011206),(882,1458348),(883,544992735691087889),(884,1098977826827509929),(885,140750239539249),(888,2892057),(889,7896021699202881994838),(890,3547417),(892,2892061),(893,3547421),(894,3547423),(895,8449599694789079015577),(896,4612231011161803563025),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,206716307120229),(904,9445881522748866937005),(905,1819512527466643500),(906,1842030525603495980),(908,9408956492909435781240),(909,3416373),(910,1153025970829410479),(911,7895967656007152246870),(912,33854018585804027250196524),(913,115465624213973144286584902),(914,108211478896886720403939366),(916,3350841),(921,126035202730826948493983789),(922,3252549),(924,3252551),(925,626467786025512740781800366233),(926,3992312526887182991684512591045507432825028674),(927,14794766178158820032578),(928,4169428082003351846985),(931,3449161),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,563009333223923732),(937,14610298737421724516418),(938,15237560094622271291418),(939,15385134047211947704346),(940,139104395829405),(941,1144052852273684565),(942,122060220833993),(943,1143983580826493013),(945,9335097462319832473769),(946,14094852773213029195798),(948,572003886081220633),(950,562996688034635805),(952,38388006918197900137250869),(954,103915191214105),(956,1026900988382969956),(957,900800198816596040),(958,954843394345042004),(959,2515281262251981731508037960089628),(960,1134987379439861884),(965,3514721),(966,14020088513050473570349),(968,1143994578694602878),(969,8449572673190710550681),(971,126034501659974905484714052),(972,3449189),(973,3481957),(975,136899466231880),(976,3383655),(978,3449191),(979,3481959),(981,66498890031623881197068435),(982,1135017065582633065),(984,13208413752811003355174),(985,2271899778577775274351287710793772),(986,13577312605488242532429),(987,1135032458745421929),(988,3006791),(989,963850593599782998),(991,7379508363184359145493),(994,16376045716),(995,972894623742074901),(996,1556615),(997,1860053722890649650),(998,80273342496870),(999,1135039055815188585),(1000,684627416702812184),(1003,25569468520),(1004,8855337958878606925848),(1007,9297969744653746610197),(1008,140202431152343),(1009,657604719426961424),(1011,1148555359906676895),(1012,1144024264971591785),(1017,1860056470931357718),(1018,138552828133500),(1021,17114800369),(1026,10536337424),(1027,8120721461),(1028,17114800368),(1029,1080981019094589574),(1031,7708197100478707265419444872511524),(1037,13577312602188096593959),(1044,16711876789),(1046,139104395534388),(1047,140203907317929),(1048,1117012568181407864),(1055,900805695502098460),(1061,8855419053362740609158),(1063,7933005274737353629843),(1065,1085487370991116421),(1071,139099496194135),(1072,1121514518205604009),(1077,2150158272584468679683760567369732),(1078,1031434827734524057),(1079,109961699459102),(1084,9150485859658302169097),(1089,13208440776058035019846),(1090,9150490364358582894712),(1091,136905372795061),(1092,1697926886695247951),(1093,136905372377257),(1095,1556532),(1097,114861087508177387602190381),(1098,8449626716386238996644),(1099,17181909221),(1100,14020097521898996146268),(1101,1080989263015370837),(1102,1535784103621312585),(1103,139104932995241),(1104,1302580),(1105,12483698857),(1106,103912372674652),(1110,9335097440326915530888),(1111,2072765),(1112,1148554810553344153),(1113,1148536666665402503),(1114,1148536116775288985),(1118,8449599695888791928980),(1119,8117540287063461625989),(1126,10268491804),(1132,9335137994713458876569),(1134,1148555359906676908),(1136,68725181423645),(1138,83571004719157),(1141,107598382910852910686052425),(1142,972894630655205523),(1143,1589839394113216572),(1144,9371972920119111884869),(1146,3837386688676042973252),(1148,1116972980930379896),(1150,125357748330601),(1152,131956697145449),(1158,1144000075715551317),(1167,15237582624166152822822),(1175,14094924830807268589671),(1181,77380144848943670346965168),(1182,1720444884832018511),(1188,900803496478842904),(1194,15089733919008555704326),(1196,13577312604388730724423),(1197,50583642497094),(1198,968384432145899668),(1200,1031434827734524040),(1207,1540287703248683081),(1208,1540287703248683087),(1210,846776247090651269),(1211,210015244755006),(1212,188022327517206),(1213,126034354072502719557697556),(1214,210015244410942),(1215,3416421),(1216,279807698323500494243930701892),(1217,9408812373322977894601),(1218,3383639),(1219,900782054793994307),(1220,3416445),(1221,3121505),(1222,563017030879117392),(1223,68727664902236),(1224,68727664844877),(1225,16040476847),(1226,1153061709319479477),(1228,14020088508101261893661),(1229,188022327238678),(1230,2105589),(1231,3383679),(1232,3137917),(1233,99136086640974748669124625),(1234,309521886228302930912586989648),(1235,119858781192347),(1236,1540278906014392345),(1237,981897982156275784),(1238,8744711522236567945300),(1239,134702322122872),(1240,13208364209916567396422),(1241,136905574195369),(1243,977365239832674376),(1244,977347095474798616),(1245,8449266384980709154841),(1246,1148557009576755388),(1247,66527366447177),(1248,9150346253019401756792),(1249,141303955308668),(1250,2271904730338006202848682145497134),(1251,140204712886453),(1253,3137889),(1254,3137616),(1256,138553297854620),(1257,999917328870744217),(1258,27918041168),(1259,22884876368),(1260,3375184),(1262,9298059802902398902359),(1263,141295700902008),(1264,9371648620263944167528),(1265,17114120351),(1266,1153058408301666473),(1267,8191322758109472555142),(1268,17114218655),(1269,3416405),(1270,50583239802900),(1271,9335137996365948010692),(1272,73753182891143743537709225),(1273,4169428079253632835609),(1274,50583374020678),(1276,414377900331532308),(1277,633901773675279400087896686748),(1278,1139548161054703836),(1279,940872817863762157630843633692),(1280,1540285504225009689),(1281,109961431023644),(1282,3481969),(1283,689132662241525788),(1284,69827377856597),(1285,9335173990523182383128),(1287,7379386762146062336052),(1289,9335178527112722612397),(1290,1121530462131003561),(1292,9150274193224595308596),(1294,1153060608666992819),(1295,139104663568468),(1297,8855126288044705611828),(1298,262470492037476332793191841836),(1299,13577871053491706396720),(1300,11946762375),(1301,9335178530961013309619),(1302,968384434159108228),(1303,11363748325148156264468),(1304,1153060609606779061),(1305,116558500888604),(1306,108209708009455645226483718),(1307,2089138),(1308,12752068743),(1309,11342700679),(1310,1556627),(1311,981902929958609095),(1312,633901773084911525537613578372),(1313,77380587606836832189685934),(1314,1720444884228038718),(1315,9335025395928627650708),(1316,134153036538004),(1317,574473094970082794893887996036),(1318,1148536116775297183),(1319,1153060607593439420),(1321,977365239832690760),(1322,2924885),(1323,972895731106521223),(1324,7969952819276588228755),(1325,8855464059666629992472),(1326,9371918885175558389915),(1328,3514709),(1329,981899631423717575),(1330,1134990675222896664),(1331,1085495064887853192),(1332,1153060605445120093),(1333,3449209),(1335,140204713058493),(1336,210015244476478),(1337,15638241481),(1339,2105522),(1340,139654017376430),(1341,1153060608667254963),(1345,1540287703248216071),(1346,10478313616807741784076),(1348,1085478022457639048),(1349,4612231011163079073852),(1350,1711437685778194461),(1351,136904768659609),(1352,15348488268590047101008),(1353,193521630486605),(1354,1157562007659987028),(1355,118757524570133),(1357,8560320698775009566884),(1360,38387896287281850008354886),(1361,468418346611146760),(1362,3837337142482669453320),(1363,468418346611163144),(1365,1540281106178498585),(1366,623995533130310267332200071364),(1367,76171182140357687318487176),(1369,68727664771132),(1370,563017029805277244),(1371,11990861078954968186946),(1372,572024230469492816),(1374,10268778629),(1375,262474421489161483201370275844),(1376,9445872513899338244253),(1377,137997232865342),(1378,235852828213321),(1379,25703448656),(1380,3514711),(1384,1531270608053510173),(1385,140754200363189),(1386,4686036011203013828681),(1387,25569230928),(1388,279807395833728110513388732462),(1389,2793564),(1390,193521630543945),(1392,23623245841),(1393,12544240884268099321929),(1396,114860497212360430753120276),(1397,14094429434848727670846),(1398,124825649627337670323806215),(1399,8855464086055177527368),(1401,134705074340055),(1403,134153036538020),(1406,137451571470490),(1407,96768164659336),(1408,69827377872988),(1409,12101573076290862891076),(1412,1711436585126035539),(1417,508967238281003088),(1418,4169450606598893994032),(1419,13023869734385554604100),(1421,4169419074803962814534),(1422,193521630543889),(1423,1098981675319574661),(1424,4612194980716792586300),(1426,16980582632),(1427,109960827379793),(1428,77682671366166519336960136),(1431,23623016477),(1432,140754603122926),(1434,3514589),(1436,188022327517254),(1438,2007230),(1439,47834125090838),(1440,7379409246058533036055),(1441,139104932765849),(1442,136904768676053),(1443,626467786025566774630070681732),(1444,188022327025683),(1445,391859902194556957),(1448,68727664451613),(1449,14020088513050473963612),(1452,38388006967749042185756720),(1453,9445818464106941358256),(1454,13208364209916567248966),(1455,13208364209366677250121),(1456,12544348967910376710164),(1458,99136086640974748803276808),(1459,1720444884832100455),(1460,12544348966810663755796),(1461,9335043411426850447508),(1462,62644818754065449564341818817591713862),(1463,16443228326),(1464,3121509),(1465,1607853794636169276),(1466,348491185633614272747359012979740235178194),(1467,118761685827731),(1470,23623344157),(1475,54709354136824269641654364),(1476,314470321470415540720478142508),(1479,13490004103),(1480,99136086636478846428848196),(1482,1135032458544029763),(1484,85837127803408787481796628),(1485,4686036011203080978492),(1487,68727597760597),(1489,1153060607593193620),(1490,279808000370424893023302664236),(1493,572025880273862760),(1495,11879653542),(1496,1031442526463664276),(1497,7969930299079226622021),(1498,17114218662),(1499,572025880273813566),(1500,16040575151),(1501,103366240018453),(1502,9445872513900143747260),(1503,1080980467325198420),(1504,117661972086867),(1505,8855401035659521876039),(1506,7969952822025031950489),(1507,13134590742770001485897),(1508,1116976828281233493),(1510,968391028141875336),(1512,108202919607636519171989542),(1513,14020088513048594579485),(1514,1153061709118161007),(1515,562997787881553940),(1516,210015244214303),(1517,13208364209916567396390),(1518,13208422760010325221414),(1523,13208332683068834390054),(1526,2089141),(1527,1153061708312723628),(1528,1458351),(1529,4169432585602039595016),(1530,38387453524891685070815270),(1531,16980091054),(1532,1860056472676532327),(1533,1153061708312854694),(1535,1360031),(1538,9261364533069014925476),(1539,9298185943824139460677),(1540,136901815607460),(1542,126035128867289459990429732),(1543,102762421323924269040902169),(1544,972894631259168916),(1545,382849953355243545),(1547,1032498818955718821412696924228),(1548,140754200223957),(1551,15053052129185043718210),(1552,64079746868077093224218708),(1553,136903425990740),(1554,138003206561990),(1555,968373436022988947),(1556,12544240880419607224340),(1557,896311993962717318),(1559,131954818097257),(1560,1458335),(1562,136351589531678),(1564,23623065685),(1566,1080994217999442092),(1567,572007735915692052),(1569,633902378470284645574051872888),(1570,633901773675297423283573186764),(1571,140204712845471),(1572,23623065629),(1575,123315045764143296235012162),(1576,77380661434362020106969276),(1577,4612194980716792586276),(1579,140204712902846),(1580,193521630543949),(1581,69218862422772157221511304),(1582,8191327264453851922564),(1583,954862087519248519),(1585,1724912744223948822),(1586,13208377720165357969481),(1587,193522435792976),(1589,14020097521898996146236),(1591,105011884302428),(1592,126035128889807458127224868),(1594,140204511707358),(1595,208915598762076),(1597,1711436584052031547),(1598,1711436584052023325),(1599,1720444884831576111),(1601,210015244132399),(1602,1148557009576886460),(1603,633901773675279405034624770110),(1604,307042983687519092713074475052),(1608,1711436584051941421),(1610,13208337187768912715823),(1612,103915996545052),(1613,16980025492),(1614,13134568226422474448964),(1615,14611406631725815054365),(1616,16980025508),(1622,9003002018100078477460),(1623,9445872510600198709357),(1626,12101532526851450413073),(1627,107598567378292548068548676),(1628,309519165997544756919495245870),(1631,210015244230715),(1632,131957435981998),(1633,3088743),(1634,959376134184804486),(1638,140750106263727),(1640,1148548762098712766),(1641,122060220833990),(1642,1564844),(1643,140203907596460),(1644,9445881515600565166270),(1647,2535581006341135292618278774939677),(1649,9150670547930928717944),(1650,136904097587413),(1651,604183655912936430039030988932),(1652,50033618231316),(1653,15385147574503101579341),(1655,69827377725502),(1656,500914421643819640010504582637496452988972),(1657,210015244632155),(1658,69827377725500),(1661,115465033918161135172050969),(1662,77380661380308926490812592),(1663,111225787599528250737033264),(1664,23623344213),(1666,981897982155882520),(1667,102762421292397422382063641),(1668,954842291477553225),(1669,3407964),(1670,1032496701269499159556171407428),(1671,563012082606973001),(1672,959366236432547868),(1673,99516809453716),(1674,136349978918942),(1677,4169459613798148735024),(1678,968391031363379333),(1679,208915598770267),(1682,1711471770639106140),(1683,9445881521099331322062),(1684,2883661),(1685,3514460),(1686,226507516321865),(1687,69827176546396),(1689,77077913376036608451936413),(1691,33249297426094277419122710),(1692,23622967369),(1693,12544348966810663755801),(1694,977398225181523992),(1696,886464203882927368394676707396),(1698,17114800344),(1699,468414498118705160),(1701,1148538315999994054),(1703,8121024604),(1704,1153058410180829337),(1705,1153061709319880876),(1706,68727664902173),(1709,23622918161),(1710,309519165813126866773886943300),(1711,314474553079800153585719410768),(1713,572003886081220628),(1714,122609909424262),(1715,9187451443338951557268),(1716,1148515767353024535),(1718,206716307038281),(1719,1482918),(1720,9445872513900143747292),(1721,414378999977074713),(1724,136905372663977),(1725,193519751397405),(1728,9187564043775264751768),(1730,140204444647640),(1731,50583374020630),(1732,16980582616),(1733,69827377405981),(1734,972875386315767943),(1736,572025879736934485),(1737,11946786982),(1738,1044931881915711623),(1740,66528037634065),(1741,77380587633871624093409445),(1742,572025876313972765),(1743,68727597760541),(1744,109962438058089),(1745,1728702),(1746,572003886081417245),(1747,12544240884268099248148),(1748,118761685827750),(1749,4686036006804967039005),(1750,13577312604388730470417),(1752,17114833118),(1753,508963388580765718),(1754,968391031296041094),(1755,7969961829224555274374),(1756,792726454291046533),(1758,14020088513049064284205),(1759,66527433498653),(1760,194071923400805),(1761,72845750530553640209686664),(1762,140204444623077),(1763,118761685950662),(1765,113263121064126),(1767,136905574195416),(1768,125354594041884),(1769,50583642497046),(1770,17114800360),(1771,68725584355350),(1772,1589839395187032124),(1773,563012080996261948),(1775,9003002018649834406021),(1776,9187469459386929922181),(1779,1531270607113789465),(1780,8117540287063193264261),(1781,11946811561),(1782,1031427680908943508),(1783,2105510),(1784,1531292598487629844),(1785,1031423831812767891),(1786,13208364209916231598147),(1788,140203706269886),(1789,140204713124056),(1790,1153060609606721693),(1791,8449581680390569533588),(1793,1121515609998917656),(1794,118761685926095),(1796,9371927892924904915102),(1798,9002984002601856114836),(1799,1121499673456427156),(1800,1144036915731349662),(1803,9187564043771103379480),(1805,1121530461124108441),(1807,9187383869000824160409),(1808,16376045737),(1809,1139528917520589001),(1811,1153058408234393753),(1812,138003609223383),(1817,77380144857966262831538351),(1818,1135017066924834897),(1821,68725315903508),(1823,140204444418261),(1825,1720444885033427047),(1826,7379269648765816537155),(1827,1153058410180829385),(1828,69826370994238),(1829,74960780328980945080451208),(1831,9445818463007429746864),(1835,534855084371945943980223701127),(1836,382849953355243540),(1838,206716307021897),(1839,228706539577417),(1840,1531292598621872148),(1841,2089126),(1844,1360019),(1845,4685981958111746310182),(1849,140204712960191),(1850,3910970977696532979718),(1851,12483657775),(1853,136904567357609),(1854,1153058410180714665),(1855,1859774),(1856,262470492037476332790507159556),(1857,9408979025202901401774),(1859,140754603163870),(1860,122060287959187),(1863,954848886466486293),(1864,508963388580814870),(1865,141303955308646),(1866,990909029500002437),(1868,7969898772232433369169),(1872,15089828501747556081668),(1873,134705074331846),(1874,544997684298874897),(1875,14093884498193834369086),(1876,1711436585125765173),(1877,314474553079782138637319897161),(1878,6678284371163511169097),(1880,1026904286045216792),(1881,1148555360645005502),(1882,15237582618667453587518),(1883,9150666049822886010953),(1884,99135754595081671299113028),(1885,972895731106242695),(1886,15237582619218283257929),(1887,113263121064103),(1888,122060220833945),(1890,1711437685778645052),(1892,23623245897),(1893,1139547060065779832),(1894,13577312605488242360365),(1899,1135026966690889852),(1903,131951663906844),(1904,1085493417432424617),(1906,9335169515514951745656),(1907,8560320671284534255752),(1909,13134550211474074664996),(1910,1116971880479072337),(1911,8855247886883912065045),(1912,810733705034899477),(1913,8412399899736201928725),(1916,107599010140684363212816420),(1917,17114169513),(1918,1004424227167240348),(1919,572023680713687143),(1922,12102005421855090442248),(1924,4381510567347579671530073568182408),(1926,1153060605579886766),(1927,626473529124141192270933729400),(1930,1153058407294771353),(1931,633902378027445694214442565766),(1932,136905372541081),(1933,108203546837467422882717769),(1934,140750106263724),(1935,1062975419631083653),(1937,13134824936549372452965),(1938,109413353537668),(1939,13023869747030877872166),(1940,14094429434848861945969),(1941,136350113136668),(1942,107598382910851810972835861),(1943,14020088505352482889765),(1944,136349710483484),(1945,74961259836229473207877752),(1946,107598567396308046290788373),(1950,9150274181130303242293),(1952,136350113136656),(1953,140754200338601),(1954,17614319690372888063741565640496234533),(1955,9371648620261259255829),(1956,9445818460804647592017),(1957,9445854454962083921944),(1958,7379386750054185893941),(1960,9445854454965506703388),(1961,14315123807345938309124),(1963,1148557009576755357),(1964,1044937379474096264),(1965,122609909473438),(1969,140204713058517),(1970,109960827289681),(1974,42041642864817066882996140408101372056),(1977,77380587498748243787415740),(1978,77380144848951916751347888),(1980,1153058409375506585),(1983,193519214469149),(1984,115464148474447247454879774),(1986,8449568167941815607444),(1987,14020088513048997437500),(1988,140204444410057),(1990,972895726811005060),(1991,15054128493345349582877),(1992,1720444884228038747),(1993,3991987215781190081523141789265487285484634156),(1994,1720444884026253343),(1998,8449568166842304110745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722615 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0e42b80b110b1 0x2752388c2e30e21 0x168c267472b87da 0x10bc19480cd0ec2) (w 0x262440744cf8cb6 0x245a2d1c59112fe 0x2b4c01240498092 0x215c0798c208e5b)) (q (w 0x2c473080048e87 0x10ec23e845a8f7b 0x3dc689480d8c6e 0x118445f480f804a) (w 0x1e34231484d8022 0x164418e810088c7 0x148430b8582911b 0x168a2c1c7eb0f32))) (q (q (w 0x26242c881010a3e 0x147e70780248203 0x10aa2d1c4c31a19 0xe541cd83cf00d6) (w 0x5c00a884a80d7 0x16442c188989097 0x3be414e8bba8b07 0xc744bf888d03be)) (q (w 0x15742c141df8aba 0x22362618583863a 0x2632448c2af1039 0x1632453c4b70cba) (w 0x12e46e9458d802a 0x1fd424089129173 0x22fe2e28cb89177 0x2306243847d1209)))) (q (q (q (w 0x23044818481122d 0x22ec24389129183 0x1a2c250884a890f 0x19943548633095a) (w 0x22ee5e3830a895b 0x230e26b84dd1095 0x359a462c4cb10b1 0x1c347a948c7862e)) (q (w 0x390c4d08c6a9193 0x233e50a88329197 0x14fe4c2899f0a7d 0x15d432a899d13c9) (w 0x234e10f8e1e91a3 0x112e21784c30895 0x195c32986350af5 0x2c45b080048af7))) (q (q (w 0x23a61a38bb291ab 0x311215ec2bd0049 0x2b1c72143a98752 0x16442cb832a92e7) (w 0x390c4d088988657 0x26762508ce4932f 0x34ba4d0c4d70751 0xd2c1f749b58c26)) (q (w 0x137c23d87aa87df 0x191e32380248f57 0x28924e4cb1f0049 0xd6c72b44bb8976) (w 0x16542f68522939f 0x276e1a683208bdb 0x1a8207bc0f70049 0xbaa4f2c5d51c66))))) (q (q (q (q (w 0x1a0c01242eb89f2 0x256e25b895a8d07 0x2c5a074c0e90049 0x91c01249f78826) (w 0x283630e8c04848f 0x2fe22dbc6b90b6d 0xa4058891b0aaa 0x1dac3f88ae89423)) (q (w 0x286e2b688b6942f 0x134450b86fb028d 0x6260c48024942f 0x92134c2690049) (w 0x9ac012426d84da 0xaee15d802484d7 0x92078c0f10049 0x25d4012426784ce))) (q (q (w 0x3ee12680fa92eb 0x92079c0f30049 0x37401240e181c2 0x396072802481bb) (w 0x92076c0ed0049 0x18e401240f981f2 0x18fe31f80248c73 0x92322c6450049)) (q (w 0x99401246438c86 0x63e0c7802484cb 0x92121c2430049 0x6440124245848a) (w 0x67e126819e8323 0x92131c2630049 0x26bc01242c98592 0x288657b8024935f)))) (q (q (q (w 0x92528cc090049 0x2f140124a5f97da 0xade15b802494db 0xb3a4cac9950049) (w 0x30d401242cf849a 0x29f660b802494eb 0x9253fcdf30049 0x32840124a819936)) (q (w 0x29265248024950f 0x92280c5010049 0x326401249c7938e 0x2a7668880249533) (w 0x9254fcded0049 0x309c0124a319462 0x2ac671380249553 0x921a1c3430049))) (q (q (w 0xdfc0124abb9a3a 0x4de09b802486ff 0x317a563ccc50049 0x93407f4acb849a) (w 0x2b36756802481ff 0x92567cd6f0049 0x1f140124ad3970e 0x105e20b80248f8b)) (q (w 0x3bc24b0c9610049 0x9347774adf849a 0xd3e1a7802495cb 0x92573cba30049) (w 0x9345a348d991b2 0x1efe12687be95e3 0x92043c0870049 0x9347b646e98dd2)))))) (q (q (q (q (q (w 0x846108802495eb 0x92172c2e50049 0x38840124af79c96 0x14be126852e95f3) (w 0x921afc35f0049 0x7b401248ed91da 0xcfe19f802483db 0x923efc24d0fbd)) (q (w 0x222c01243918722 0x6660cc80249117 0x92430c8610049 0x9340b0437986f2) (w 0x9361ea802482c3 0x921eac8290049 0x221c01244ed89da 0xf161e280249053))) (q (q (w 0x92379c6f30049 0x13c40124185830a 0x1d0e3a1802489e3 0x921c6c38d0049) (w 0x213c01243bb8776 0x21b64368024909f 0x92063c0c70049 0x77c01245a38b46)) (q (w 0x17a40ec8f44804b 0x1f544bf89eb0ab6 0x171434c861112fa 0x1f4c4cf869b0b8e) (w 0x77e26883cc83b3 0xf3626c84df1095 0x24aa2e2c6170a89 0x2ab2443c91b0162)))) (q (q (q (w 0x264c2ec497d9436 0x12841e788309327 0x132c56b8a8c95f7 0x2c166f48f3295af) (w 0x207c2c88dd91639 0x1c64671842312c6 0x132c56b896b0fc2 0x2c1443282a90802)) (q (w 0x116c4a08a1f12d2 0x2bec1bf815708ba 0xd6c1ae843b088e 0x19ea211c47b0736) (w 0x260a33dcc9d16e2 0x240a583c43b08f6 0x1fc4744b0b92de 0x1e6445489b10ad2))) (q (q (w 0x1f943f584010f42 0x153c5df8899134a 0x22a649085910cb6 0x284425989c7124d) (w 0x1f4c3ee878b0a16 0xd3c49089190e1e 0x1cb2474c91707f6 0x248a4d2c6b70aea)) (q (w 0x20b641689a511d2 0xe0e1c1838f08e1 0x2f4a002c0b10009 0x614498438f8552) (w 0xda406541859156 0x141a1b4c0050986 0x27ac3c1844b06de 0x10bc4b7876f130a))))) (q (q (q (q (w 0x255c08780050986 0x43e1b488b7129a 0x1d521b4c391116d 0x172c3a7812b0862) (w 0x1c9c5ed8d410b36 0xa043a287a30f36 0x115453e87610ece 0x154c32d831d09a2)) (q (w 0x38447c42818a2a 0x2ec140886512ea 0x6244d7894d04ce 0xe445b8a2915f2) (w 0x6841b4894111ee 0x1b9415d81dd159e 0x297c4b58243021e 0xa0635c8968821f))) (q (q (w 0xb440b78da510c9 0x92c51b827512d6 0x1a244b442bb91f2 0xbcc0e08d8b03ee) (w 0x7345d7896b05f6 0x398c51c82130c52 0x28a414881a91382 0x4c0b78865116e)) (q (w 0xa4445b42138576 0xbec73f42bb839a 0x16cc50686890a76 0xc5c4a0821b032e) (w 0x1e144f584551b4e 0x3446c5850912d2 0x1ab4388421b898a 0xdbe3b6896886d3)))) (q (q (q (w 0x25ac51b862306d2 0x10540b788650436 0xdba10dc173103e 0x207c20a821b0586) (w 0xaec0b7886502e6 0x64429b42138426 0x1acc0eb421b8ada 0x164426186d283af)) (q (w 0x3d0c32989291c06 0x1b4a15dc92b0aae 0xdbe26185570b22 0x2b8c47a83511175) (w 0x1bca225c31d1636 0x105c52482431452 0xb4472444178c72 0x62c594447184f2))) (q (q (w 0x1c7c3dd8303024a 0x6a4115824b04e2 0x15ac0c6853484e3 0x39ac5fa89290a26) (w 0x163c138827505a2 0x68448f87c10bd6 0x73449b85bf08e2 0x155c20982911012)) (q (w 0x386c48289b31262 0xaea138c9331256 0xa445fb893505fe 0x24c470d89050226) (w 0x9c613889331366 0xfaa17fc79b1dd5 0x9d449b82d11b3a 0x24d43118417146e))))))) (q (q (q (q (q (q (w 0x9c420bc9330d02 0x144e08f8d8884e3 0x734494822b1dcd 0x484326888d0522) (w 0xaec35889371c06 0x24c41388513126a 0x105c70d89051366 0x2312090c9330226)) (q (w 0x164448b8d5f01d6 0x48473d892906de 0x24d415d86b1126e 0x24c420985570a26) (w 0x105c70d89b3120a 0x24cc495811304e2 0x9c626189968243 0x369a090c1211155))) (q (q (w 0xcfc13a42bb93d6 0x353c09044178486 0x24c453789350996 0x24a2289c16f10b2) (w 0x144c2a888ab0066 0xb8c2c3892b0242 0x341a019c9310d66 0x1dd4417430b8616)) (q (w 0xcc41b89311156 0x1acc2b885fe8a27 0x24cc05288ab06ca 0xce49880330a26) (w 0xf2052c0eb1f09 0x65e0cb853b03fa 0x20820fec3cf09d5 0x1632289c9651b32)))) (q (q (q (w 0x27c41cd83d107e2 0x122419986410ada 0x1a7403b843d0c56 0x7f203bc02309ca) (w 0x11dc1cb88c30942 0x1bc244835d139e 0x10ac05581c689cb 0xe6c4e883cf00b2)) (q (w 0x8c2b6873b1f3a 0x1a741ba84e500de 0x1bfc32084890c2a 0x2ae1998077014a) (w 0xe7c1ca806f0621 0xe6c1ae879289cb 0x122403780ab0aca 0x2bc229ac0230666))) (q (q (w 0xc541cd84eb00fe 0xf3c29a83110766 0x1854055856509ca 0x1dc53680a50dfe) (w 0xccc320869d0912 0x8c770802680ef 0x64401140278666 0x10fc21e858c814b)) (q (w 0xd3e1a780228157 0x8a21ec0e504d9 0x22146ca44e5846e 0x159606c853591f2) (w 0x1d922b8cc5b116d 0x9aa2c6c985133e 0x18b4296829d04b2 0x1bd408d897d0216))))) (q (q (q (q (w 0x24cc085850b0f1e 0x210c19986411762 0x13844b484b300ee 0x3d4442452d804e) (w 0x137c296464d81c6 0x1c403c88f901b2 0x59c43e805b0046 0x10ac1ca40718c9a)) (q (w 0x8c3ae807d06c6 0x14c035452d8026 0x286c016852d11f2 0x116c27589d10942) (w 0xccc320862b1bfe 0x19044be8071004e 0x3c72035c0270666 0x8c342867f0376))) (q (q (w 0x7dc442843f08b6 0x286c54d8533005e 0x7fa0ddc3330c82 0x2fdc0d881b50b66) (w 0x25c14882770dca 0x37fc016802300fa 0x1ac0dd862d0c56 0x6340e6406b80e2)) (q (w 0x15b429b807d8522 0x10fc22d802307b2 0x8a04bc3330c82 0x25c442807980f2) (w 0x39fc44a406b80d6 0x25e5ff82e10362 0x42c08d86f115c1 0x8c202809710fa)))) (q (q (q (w 0x16c03b8843018a 0x11ec499807110ca 0x1ae013896300d6 0x1ac0728a7f116d) (w 0x3c92035c079110a 0x1c6009800d0486 0x187c21f83890331 0x1c4563837f08ba)) (q (w 0x2aba038c0270666 0xccc10d821107a2 0x286c1cc88b7004e 0x1c6038806b0666) (w 0x86c10883d9155d 0xccc03888b70ada 0x2c02038c06b004e 0x108c3ae40978b7e))) (q (q (w 0x1ac199847b073e 0x37ac2ec40e58ada 0x2bec556862d19a2 0x398a0ccc2e3079e) (w 0x66462d836300b2 0x2744011856d01ca 0x9c1998641027a 0xb8c73f405980d6)) (q (w 0x1904011856d155a 0x137c072c0270666 0x253202cc05910ca 0x12cc4b48963012e) (w 0x166013805912d6 0x11a20ccc2350045 0xd4c4c287a116ba 0xd8c62d41b58b82)))))) (q (q (q (q (q (w 0x9c55783a507a2 0x39fc4f841bb8ada 0x19041708a3b0376 0x1640ab806b0666) (w 0x2c246b9421b916e 0x1921bfc4c70b2e 0x1d4c08d8ae10db6 0x261426386f50f06)) (q (w 0x2f45a48d870eee 0x375c0018007086e 0x262c1bf40038216 0xcbc07240079a52) (w 0x17c1a3896b103e 0x267c08d89a91c86 0x1e3c3c186f5130a 0x9c4b1896900d6))) (q (q (w 0x21f4421810b129a 0x1640ab89330436 0x2f603b80230ada 0x207c43282350ac9) (w 0x6c05e8ae116fa 0x164013896312d2 0xdd205ec0230ada 0x6ec4328f1f01b2)) (q (w 0x1b0c237803f0996 0xc011806b157e 0x1c4003875306ca 0x2534748895711ee) (w 0x86c43e810b1bae 0x210c013896312d2 0x1640ab893300ee 0xc06480bc8007)))) (q (q (q (w 0xe03880771086 0x106440f82350a69 0x25aa01fc01b167e 0x11ac3098f571572) (w 0x10042878783130a 0x190401f834718b6 0x2534013896300d6 0x15b400184e101b2)) (q (w 0x42c51d887c807f 0x23e403b8843007e 0x6c00184e101b2 0xacc456403f916e) (w 0x6940c681da80b3 0x2f64518f590392 0x36628586f90289 0x5045b38021145d))) (q (q (w 0x1e0c36b86fb133e 0x6a461540e58f1e 0x316c0a0c1c7015a 0x207c200823502d6) (w 0x8ec0728ae10a1e 0x12cc4de868f12d6 0x32400d864101b2 0x19a457e812703aa)) (q (w 0x22dc2b68059017a 0x258c4a6803f10ca 0x1c40358003004e 0x50206cc0771086) (w 0x5ac11a8c5b0476 0x12cc40f84010d1e 0x19042858ae10a1e 0x75402c802712c6))))) (q (q (q (q (w 0x1ac2b680bd0cd2 0x4d41ba40e58006 0x4d612482d91472 0x83402f86e3053d) (w 0x5640ad8e910236 0x1bf409a887d0216 0x364072878f0dea 0x2f43348afd024e)) (q (w 0x219445b856d00b2 0x6c0358957007e 0x9c4b180c90002 0x210c0018071129a) (w 0xd6c130400180ee 0xfe0ab847b1dca 0x1ac19980011266 0xccc01f40018006))) (q (q (w 0x124a01fc00300d6 0x207c011856d00fa 0x1e0c013896315c2 0x16fc67d8d1480b3) (w 0x26144b180a912d6 0xf2c0a1407d933e 0x28143a985ef0992 0x1e2464189710df6)) (q (w 0x307c309812f0f1e 0x33cc5b38f8f1f02 0x1bdc6d8896b0b7e 0x1b2400586c30e62) (w 0x434083810b1d42 0x1632005c95711ee 0x3140058ecb0b7e 0x258c000807d10ca)))) (q (q (q (w 0xc038894d004e 0xfc49980771086 0x2e02c899f130a 0x13cc4618af508c9) (w 0x16605486ad0d2a 0xe641f9816b0855 0xb5c1a386910a9a 0x1844309866308d2)) (q (w 0x16fc67d8b670d36 0x24cc4b584fd0206 0x267c3d0898512c6 0x8c6dc852e80fb) (w 0x11943398219042a 0x3d6c46180ab0a4e 0x39cc02c86951aa6 0x1cbc03e86ad0b72))) (q (q (w 0x26145418b490d86 0x403588f70666 0xc038894d004e 0xfc49980771086) (w 0x15b405e40018016 0x19044de82b30046 0x142c259800300d6 0x212a02cc0010f06)) (q (w 0x4f404880e70932 0x1f63388027088e 0x1f405580fb0ce5 0x35941fb8013001a) (w 0x13f42b884b300ee 0x207c200840700b2 0x142c6948ae10a1e 0xfc00580010f06)))))))) (q (q (q (q (q (q (q (w 0x255c03580710006 0x6013896311ee 0x319a005c4131c91 0x206c5ee403f8826) (w 0x31fc1018bdc80b3 0x1c63488f9280d7 0x1f743d0878b0e79 0x8a03ec5bf0fa6)) (q (w 0x2b7c41a4091844e 0xfec13540ab9d1e 0x212a05ec2470c7e 0x3bec01140d98b62) (w 0x40e0f8888281cb 0x1d9a083c18f0045 0x369c18e855305fe 0x1a2461e868a821b))) (q (q (w 0x4d63848a34825f 0x2eda0a0ceb10c95 0x34e41d141439d62 0x56638a8c491efe) (w 0x19cc0adc6051065 0x210435b86271086 0x2fdc12a868d0d1e 0x2ec441941bb8c76)) (q (w 0x7560148605106e 0x20ec701803b1371 0x111c0ea88431b12 0x1ae45618bbc83ab) (w 0x6ec25981d51082 0xb8c42382d117ee 0x6ee66a85b305be 0x7562d982fb0d19)))) (q (q (q (w 0x7fc0f8c18d0045 0x16cc0ea814d05ee 0x75616f8bf719aa 0x7544128adf1ac5) (w 0xb8c42382d1106a 0x20aa0ddc1bb067e 0x29ac325854d0ec6 0x189432c86990ff2)) (q (w 0x7fc0c6882a83ab 0x210c0ea868f029e 0x2fdc16886b705f2 0x18ec171884705be) (w 0x53e0dd8cd50b66 0xb440a78c870be9 0xb8c42382df17ee 0x53e66a85b30c76))) (q (q (w 0x210c42f8e05106d 0x341429d8d89031a 0x199c26e845908ae 0x1a2434686250c4e) (w 0x63607f85b30c76 0x11ec0ab8e051185 0x181441b88330876 0x1ae442188410052)) (q (w 0x53c07f818d0d6e 0x2fdc66a833f0376 0x11ec702414f85be 0x230c3028833031b) (w 0xa441b843b1082 0x20ec0d08e6a8377 0x116c6ef830f1cd2 0x56c21d847b14ae))))) (q (q (q (q (w 0x18f401488370376 0x5fc543415b9082 0x2f6453885e903b2 0x1f543e9897f133e) (w 0x56c41a81bb8e1e 0x1ae4421884114b6 0xb4441e80090d6e 0xb8441382e3108e)) (q (w 0x6ea0eac14f1072 0x20f4004884114b6 0x12cc08c41bb9072 0x17742db803503b3) (w 0x20e441a88470376 0x6ee44f8022806b 0x6ec42085bf0015 0x18cc723883b1066))) (q (q (w 0x211c1c580351086 0x8c01d8a0a8017 0x111c6c4883b1c06 0x1f7459a85b6806b) (w 0xd44218e5d02b6 0x17740ad40359072 0x36220adc84703d2 0xd40ad88431372)) (q (w 0x2c2238839108e 0xb445fb814f03aa 0x209c66a82df05c6 0xb440a1400b85c2) (w 0xb8c423800b108a 0x5e44bb40359086 0x3064329883b106e 0x211c16880350c6e)))) (q (q (q (w 0x20e4005884505c6 0x26e401d8840806b 0x53e32486bb1076 0x53c0a0c1411085) (w 0x233c011415b888e 0x1aec41d88411e36 0x1e940ad81410c6e 0x211c4bb87f914d6)) (q (w 0x233a0a0c839108a 0x164405380230826 0x2d1441d88410a9a 0x196c31b86bb1c06) (w 0x210a053c837088e 0xb440a080a70286 0x2c4228839006a 0x2eda01ac2e3108e))) (q (q (w 0x29e42388450d7a 0x3d0c73d814f1c05 0x111c42380a71086 0x15645db40a78046) (w 0x57c01388431066 0xb4401a883b014e 0x2c42282e3108e 0x20d42618cee806b)) (q (w 0x211c0058845006a 0x2e7a005c2d105c6 0x19747c340359d62 0x5062a988ea814f) (w 0x14440a1c4c51049 0x1474433414f82e2 0x3aa4389415b84fe 0x2484262886282f3)))))) (q (q (q (q (q (w 0x249c058893683ab 0x204c05888148407 0xe941d784e68163 0x86e4da89ec841b) (w 0x1aa401186331cf9 0x1a8410c89e2844f 0x1aa40dd8e830cca 0x13fc4d08490846b)) (q (w 0x4843198d85097e 0x1aa401181bb0c92 0xbcc11a4227844e 0x1a5469384ad044e) (w 0x89e35486650376 0x2412033c0670d2d 0xb4473542359cfa 0x11c411581a10606))) (q (q (w 0x24a42df8291039a 0x89c49b80231e86 0x104c49586b7115e 0x1adc11a81bb1262) (w 0x1a62113c0230c66 0x156c0c2423598c6 0x8ee20b89290242 0x130c4c488990309)) (q (w 0x48411d864b0faa 0x24da0c2c4171252 0x2fc48b426194be 0x20520c2c261030a) (w 0x1f743c5817315c2 0x24c4090823b0c96 0x6160c28935078a 0x8a11dc853072d)))) (q (q (q (w 0x15643e642618392 0xa7e179888e8523 0x8a159c1890045 0x15ac01142d780da) (w 0xf4c77e8a3085b3 0x3c2217cc477184a 0x341088345139e 0x8a037c06f06ba)) (q (w 0x342429842118dd2 0x2c9c44842ff82e6 0x2f606e80bc865f 0x258419fc9011a9d) (w 0xcbc6178530868b 0xd1603f834486ff 0x25840c78a2d1495 0x120c03f857314ce))) (q (q (w 0x130c373418f909e 0x1dec3be87e30522 0x4dc13f8d4e8713 0x64447e438b8046) (w 0x8dc1c5854d0392 0x8c09b8185031e 0xfb440941c982de 0x397429887d5082a)) (q (w 0x23f46df438b8abe 0xf1648c885b074b 0xe2c48183a51405 0x23640b7818f078a) (w 0x5fc1268173026e 0x189c3338e088717 0xe965738a31023e 0x85c31482450b69))))) (q (q (q (q (w 0x12cc1c581c104d2 0x1ae41728303074a 0x724126863f07f6 0x8c11b8a5f030a) (w 0x1ae418882f88383 0x297455441c9817a 0x72412683890886 0x63c0b781690246)) (q (w 0x1ec03a806d026e 0x70452f8023030a 0x1ee0b7815a80eb 0x70648184c510a9) (w 0x4dc03d863f15f1 0x1bc1e984768393 0x5cc0768375145a 0x4dc241816912ba))) (q (q (w 0x5cc1bf406f817a 0x1d40e483450392 0x262c58e40758046 0x1ec40f8899017b) (w 0x25ac0b98941049a 0x1fc4b0806f035a 0x1be09b836510c2 0x245448389971211)) (q (w 0x343c6af891a8393 0x24e210bc4130b22 0x104c09b821712e6 0x251210bc35f0a9a) (w 0x2ac410b8a951a1e 0x160c4a04217826e 0x72410b892312d6 0x61403a806f026e)))) (q (q (q (w 0x15342d18d0a80df 0x248449f835f063a 0x6140378963018e 0x39ea037c13700ea) (w 0xe4403740c7890a 0x1bc4d78af880df 0x2f24491406f80ea 0x1bc03d8137076e)) (q (w 0x1be09b8075030a 0x248c087816910f9 0x63c4458911026e 0x4dc03a818500de) (w 0x294c516847480df 0x1bc01140759222 0x2a7c011406f94be 0x43e4f8802280f7))) (q (q (w 0x5541f4820f0975 0x21f43c281eb05a6 0x361c4fa8cf51322 0x340450486bf1a5e) (w 0x130c47b895702d2 0x4de4b5865b085e 0x2464490815b15a5 0x20bc01141559136)) (q (w 0x63e58e8818830b 0x25020e4ca810499 0x258c4b58923037a 0x292428f80870c86) (w 0x6f60e48a5f0486 0x19c40de80bf02a9 0x5bc03d806f0392 0x248c09b894080f7))))))) (q (q (q (q (q (q (w 0x21c2478124817f 0x4de03784670486 0x363437281890105 0x48c133802f0486) (w 0x1ec2be8173026e 0x21c32180be805f 0x17741218a4902fa 0xbc78c806f06ca)) (q (w 0xbe0e48a5f00f6 0x22c203dc2910ef5 0x44a040838c72 0x32c4ab80c0810f) (w 0x267c1f28b6c817f 0x2fc417a40c18fa6 0x8a017c243005e 0x38ec12641379af2))) (q (q (w 0x119c0be845f1432 0xbc07880bb00de 0x32a0aac3650f3e 0x123446841898aaa) (w 0x2fe03780bf037b 0x2fc2a781bd1281 0x8c436806f0312 0x22a449340bf82aa)) (q (w 0x5542ee8083091a 0x21b448c80e902b6 0x119c05f882d049a 0x8c01780f100de) (w 0x94c52f89268107 0x9340418a190e1e 0x281c48e882d1232 0x8c4368155017e)))) (q (q (q (w 0xbc07884670012 0x932041c06f0226 0x163c4908c850b22 0x98c1328523105e) (w 0x6840368af702fe 0x25fc3d08be70046 0x145472e87d50fa6 0x283c50c855900de)) (q (w 0xbc07883430106 0x87c2098b14817f 0xc0c259858f135a 0x1ab44e38c851ce6) (w 0x283c2ac824d07f6 0x3c448c86430106 0x5cc4094155805e 0x2fc0aa87010393))) (q (q (w 0x28642ac80f1140e 0x2fe0178083141e 0xb446ad8eb50f05 0xe340b983031026) (w 0x188412683fb0d72 0x2fc493803b1446 0x44c0048a190ab2 0x3c40418a0f140e)) (q (w 0x3c4611806f005e 0x47c1ea40bf805e 0x1fa4065411f805e 0x644533415592d6) (w 0x30bc47e8da100da 0x24443bd80cb0a9a 0xbc06e80ed00de 0x1b608f80bf0106))))) (q (q (q (q (w 0xbc05d889d0f79 0x1b403780bf085e 0x1e14268850a80db 0x246c05d88d513d6) (w 0x119c0788887049a 0x1bc01780e910ba 0x5cc7b2402f80da 0x371449c831d089a)) (q (w 0x13441b2803f1296 0x10bc5b489eb0f0a 0xfe466802f01a2 0x44c01f8f4b0045) (w 0x1b54227403f8d62 0x5bc3df885515de 0x1ac40178f431e2a 0x130c011879f0bba))) (q (q (w 0x1ac47a8406d885e 0x20e0af880880df 0x2fe04182f11ba1 0x2fc068889d16d1) (w 0xfc217802f0986 0x57c42d403f80da 0x21a401d886305e2 0xfc0b7885d10aa)) (q (w 0x25c434406d8986 0xd943cf816f10ba 0x1b601f84c300da 0x2a344a8896f0f3d) (w 0x261401f8a610fde 0xbc0368ad10ec2 0x155c1c340bf885e 0x16444a28381122a)))) (q (q (q (w 0x2fc4cc867d18fa 0x1e843f78a8d12a2 0x1344568876114c2 0x44c004806d0552) (w 0xfe01f842f005e 0x158a036c65b071d 0x245205fc2a901a2 0x21541978d4515ae)) (q (w 0x1e7c2ee8485005e 0x106448f881881bb 0x1b60368ad70fca 0x1b442e810310b5) (w 0x368c0d08475068e 0x195417d854d04f2 0x196c46881cb0ca6 0x8943cf8485005e))) (q (q (w 0x4840b7817301ba 0x36b2036c649007e 0x5fc502802311a6 0xaa433e80bf0fda) (w 0x21a42c8854f0986 0x1b44a889451046 0x1e7c242802f1a8a 0x5bc0b980dd044a)) (q (w 0x1b6324803f0242 0x21a205fc76d10b5 0x2fc31a8d850eda 0x3760638022817f) (w 0x19240908d0f128a 0x1ac4037857a81d3 0x104c05f813d01d2 0x121401785dd1a1e)))))) (q (q (q (q (q (w 0xd94324803f0242 0x4dc4b3406f80da 0xfc0908485017f 0x121409b40e98c92) (w 0x3b6324803f0242 0x218c3c280d10575 0x3b449f816f0a12 0x10540748d850c6a)) (q (w 0xfc0908485005e 0x1bc261806d0c92 0x3a409b881c81d3 0xfc090848500de) (w 0x1b2037c1730c92 0x97415640e99a1e 0x130c19789f90e56 0x5cc18e865b06ca))) (q (q (w 0xbc074894b0aa6 0x3a6076806f00da 0x48407480dd127d 0xfe0768649007e) (w 0x104c6c589731199 0x1bc036802f0986 0x34410d403f807e 0x16fc0b7886702b6)) (q (w 0xedc4a7802f088e 0xfc32480050242 0x1be4eb8da680db 0x106401185751226) (w 0x219c0ad882101a2 0x111c017816f02e6 0x18d44a189c30cae 0x1214036896d1b0a)))) (q (q (q (w 0x19240028121076e 0x4dc4b2406d807e 0x12141db806d01bb 0x192401f80050242) (w 0x1b621d8292807f 0x10ec6da8ebb1bdd 0xedc01f89251832 0xedc4928371090a)) (q (w 0x285401140e9807e 0x259401d891301db 0x36144b6894f0d76 0x4843fa848b0c6e) (w 0x1fd40ca864901d2 0xec06e411f81d2 0x36144b6811f1226 0x1fd44a786370916))) (q (q (w 0x37632480e90242 0x372074cb750d0d 0x37601f8c231686 0x241a08fc03f1845) (w 0x47c245803b1cf6 0x4f606e8591037a 0x1fdc4c48a8d1ba1 0x4f409080c71c86)) (q (w 0x3742c88649005e 0x4f620985ea818f 0x2a3c73d854d120e 0x37422e83170ad2) (w 0x4f20c8c11f0916 0x64407588550aae 0x19dc33a82a90966 0x3743f287950f82))))) (q (q (q (q (w 0x390a09ec11f005e 0x31c09e8191933e 0x16fc06e865b037a 0x2b143f740c78046) (w 0x217409eca8d0996 0x242406e802f02de 0x15d401140c7818e 0x47c54780c7032b)) (q (w 0x47c2458136818f 0x196c5a8802e837b 0x31c0de8edf01ba 0x122c6c280bf018f) (w 0x3b2405fc11f0c6e 0xaa4265867c837b 0x6f450a89148397 0x47c31b848b1b0a))) (q (q (w 0x6f60118789018e 0x229c40d80cf0085 0x135418d834d06f6 0x104c2c8856917ce) (w 0x28542a68945122a 0x44c0048a8f1cf6 0x31c4a8895f01ba 0x47c31b848b1b0a)) (q (w 0x1e9c3cd8749017e 0x10e01181bd140a 0x1e4475d830115fd 0x354421d803f008e) (w 0x31c5a2806d179a 0x48431b848b1b0a 0xfe08f86490086 0x38340b7899d09d5)))) (q (q (q (w 0x37433880ef1bbe 0x192402181210876 0xfc08f86370916 0x259c2db896c807f) (w 0x3844302870119aa 0x381448a87e904f2 0x208c7608a571d76 0x5bc01f896b10d2)) (q (w 0x22cc7c6404382e6 0x2fe2d4860a80db 0x2edc489860512c9 0xa3453c80bf185e) (w 0xb4466a82df05ee 0x25a205fcdef04f2 0x9e456b82df051a 0x1d440f84151bde))) (q (q (w 0x116c1a080bf10ca 0x140c70884290956 0x371c70283d3145a 0xfc01784731d76) (w 0x5cc036804308ce 0x5a45e68f8d02de 0x188c7928dc68087 0x200a021cbcd0086)) (q (w 0x714011406d9ab6 0x2fe544802280eb 0x10a063c31f0735 0xc446e140dd8906) (w 0x7fa08fc375061e 0x1ca414141bd8462 0x1bec0a2812d0746 0x2b5c3f884110812))))))))) (q (q (q (q (q (q (q (q (w 0x5bc4328a8d0552 0x242618173103e 0x2ec01f89570226 0x33542c341c5805e) (w 0x2ad210bc5b703d7 0x1c475342318996 0x1e844cf8ea90f1a 0x12dc3e187c11312)) (q (w 0x14546af85eb098e 0x16fc209865b0b22 0x15844a640718aae 0x28a401142378aae) (w 0x8a129c243049b 0xacc51041a98352 0x25142b4895084c7 0x1b62132c96d12ce))) (q (q (w 0x3142134c5031c22 0x13d442542838cca 0x2834347428d89de 0xa4e2b389ee8523) (w 0x47e03f8483023d 0xab623e86371b9d 0xaee3c08f6306e9 0x3172169c2e50045)) (q (w 0x140c54083bb08ae 0xeb41ba827d05a6 0x1eec15d863d0766 0x8a15dc7810052) (w 0x20c431e83751366 0xe9c1d683b30576 0x11fc7c642bb8f02 0xfc47c80290f76)))) (q (q (q (w 0xecc1d682bb1a0a 0x8a15dc781074e 0xecc15d8299023e 0x9043c083ad074e) (w 0xdd44d586cf11f2 0xe9c3c083b30532 0x1de208fc2bb075a 0xdd42af80230526)) (q (w 0x62149c30f062a 0xaec3be816f1b7e 0x34143c0811f0526 0xeb41d383b304fa) (w 0x47c0dd8830823f 0xe9c3c083b306ea 0x2a743a1411f875a 0xa661f98afa8527))) (q (q (w 0x2132169c3290009 0x122430a42e581ea 0x75e17381d685ef 0x12173c7710009) (w 0x199404a42f99c76 0xa6e14d8004812b 0x174218dc4cf0009 0x15fc2cf43298b02)) (q (w 0x2d605b80b48687 0x1eca05bc5811389 0xc1c43543458afe 0x1ae103806a860f) (w 0x35721a3c5c7117d 0x15bc002435f8aba 0x3a631e80e886ff 0x179a1c0c5551dfd))))) (q (q (q (q (w 0x8ac01143878b2e 0x8b611680228457 0x8a117c22f0045 0x6bc011418b8316) (w 0x6de0db8022835f 0x8a03fc07f0045 0x1a4011407380e6 0x6960d2802280d3)) (q (w 0x8a0d3c1a70045 0x6cc01141b18362 0x70e0e180228367 0xba011c1c70045) (w 0x3f41dd41c7823e 0x1e041ba81c71502 0x14e207ec11f0576 0x8a052c643014a))) (q (q (w 0x26ec3e8411f89ca 0xdd40af88f8838f 0x130c4df87cc8577 0x120c23f877b0efa) (w 0xaec0e380fd1f1a 0x120c03f839a838f 0xe2613e817c8577 0xaec3e8838b8412)) (q (w 0xdd4187877b063e 0x1fc06342bb8622 0x9bc3208538818f 0x47608e8260871b) (w 0x1db41c8c16f0031 0x29403f83990802 0x15442ac87790ef6 0xc5418780fd0a9a)))) (q (q (q (w 0x10a21ccc77d0622 0xeb41d3848902e6 0x2f9c3d08d2c874b 0x31c7c6877b0f76) (w 0x7440fb83df074a 0xc443bc830f06ea 0x6bc0d981a1075a 0xe966618be6835f)) (q (w 0x67e0d7819f005d 0x1f320d7c4890735 0x2fba1cdc1f1033e 0x152402385bd0d66) (w 0x1f4c4c487a11d8a 0x64154864b0faa 0x2941a6858f02de 0x67c2ac87bb0892))) (q (q (w 0xe6c0d287cd1b6a 0xecc18a837501fa 0x1dec0d08447075a 0xc440d881b3035e) (w 0x94447c4019861e 0x3f4338830f0032 0x661d983a70626 0xdd436686370ca1)) (q (w 0x67e47c86bb11f2 0x34146a7855f0715 0xeb41d983a7005e 0x1ec6a741af91f2) (w 0xdd40d78779004e 0x3f4189864711f2 0x1224063407b861e 0xaec06587ba818f)))))) (q (q (q (q (q (w 0x32a0d7c7790aa2 0x6bc0e387bb0732 0xc44063877d06ca 0x6be3e68375061e) (w 0x1120d8c2e30b0d 0x2f9c2de81a10d66 0xdd46da87bb16be 0x156432587d30f42)) (q (w 0xb2a022c1af0ef6 0x10541c882a90996 0x139401185c90fc6 0x1dec29980190b1e) (w 0x9c320826f071a 0x3f418a830f06ea 0x2b546da87ba8033 0x3f43e680450f22))) (q (q (w 0x1dec00c877906ca 0xc3c1ba8311018e 0x9bc0524019805e 0xb1c12e8da6808b) (w 0xc7426189eb07da 0x1de42af8e5f014b 0x31e07e82bb038e 0x1eec06583990f99)) (q (w 0xbc00c877d018e 0x6401f88f88033 0xf7a063c2410033 0x16c2c783ad1e0a) (w 0x98433d8749034a 0x5fc12b87670386 0xc74261810d1b4e 0x82427285bb0aa6)))) (q (q (q (w 0x643e880cd01fa 0xdd436681c70ef2 0x6be06388f90f9a 0x16c0a08f4906f9) (w 0x1df202dc2610f36 0xa241ba81af055a 0x67a0d7c0190fa2 0x643e8837504fa)) (q (w 0x1de42a98116833f 0x1df4066837502be 0xd3400c87d1033e 0x1eec3e682090b76) (w 0x31e06388f9035e 0x45e47c83750afa 0x31c08b864900f5 0x2b343bc407b8efa))) (q (q (w 0xdd407e838b008a 0x643e88315061e 0x11603d8117018e 0x11203dcabd1cd2) (w 0x9bc30440fd8352 0x6be01f883a833f 0x153c130822f12c5 0x1ea439141c78a9a)) (q (w 0x6a46d442098ffa 0x120c09280db06ba 0x101c28640db80fe 0x64c19b8176845f) (w 0x1fc18f839c82ef 0x24cc1a689a88483 0x295c58242519222 0x10ec270847b148e))))) (q (q (q (q (w 0x207c43c8b648513 0x2d0441942ad9222 0x211401488348577 0x10e16b8042858f) (w 0x10ec6e38e051b95 0xc462ee8c2e861f 0x37a2189c0df0089 0x1364258431588c2)) (q (w 0xd7658383151a96 0x1ec21bec07f0249 0x28dc0d0862917aa 0x398a1c5c2e31cc6) (w 0x36dc6e343918352 0x10ec00680428733 0xe6e1fb8ebe8087 0xe621cec63901d9))) (q (q (w 0x173c01143998876 0x45a1d3c27904ee 0x27a44f1824b0352 0xece0d4811e875b) (w 0x1141dbc24b146d 0xe9c03a43c5957a 0xf2e0d48b8f00eb 0x148a1eacb890515)) (q (w 0x2dcc1ecc59d0302 0x24ea1efc2a70b3a 0x3dd423c43e587e2 0x33521f2c3e5083e) (w 0x6cc05943e98566 0x3bf41b08ea28367 0x6a46da820d13f6 0x6f450e83db04ee)))) (q (q (q (w 0xc0c66a85b70b5a 0xf3c4f241bd89ca 0x16ac1418687056e 0x3962141c63f0cca) (w 0x125c23b42b781a2 0x14121e7c36119a6 0x13bc22089d306c2 0x2e3c18f83b287db)) (q (w 0x174c257860c8767 0x9f454c830287e3 0x5043ce8a611bce 0x169c4a18c0705c6) (w 0xfde48984e50b1e 0x9f41fdc2f50361 0xfc476b8b5b0baa 0x1fd427284970fc2))) (q (q (w 0xfc63248113088e 0x101627286d10399 0x1fd4277866b1d0d 0x17542024409888e) (w 0x33f42048ed716b6 0x8421f8c3f109ca 0x31d466b8af30c52 0x6c2108c5d309ea)) (q (w 0x1d144f58de71532 0x182c2ea83fa880b 0x101465a8821084a 0x13941088ed707ee) (w 0x1fd43f08913129e 0x301c24b827d088e 0xfc42a6826f063e 0x8460898649088e))))))) (q (q (q (q (q (q (w 0xfc62ea81a517f5 0xfde3db80270f59 0xc0a0ebc2cf03ad 0x75c17181db051e) (w 0x3b5a147c4e502de 0xc7c67e86d107da 0x301c15b42cf89ca 0x5cc1308e3504de)) (q (w 0x219c171830303ea 0xf14272816f059e 0x2ddc1cd8e88856f 0x2af4091807b008a) (w 0x6cc0de407b85ae 0x5bc0d28bf7039a 0x33541798d9a8247 0x9e457f86290c46))) (q (q (w 0xd9403d812304ee 0x119203dc4e503d2 0x25446184ef01b2 0xda4072409581aa) (w 0x502091c63d01b3 0x22a0d9c74512fe 0x51c09680210dbe 0x44022408b828a)) (q (w 0x2882008c017002a 0x139414f830307d2 0x5e0288afe802b 0x7c4047822d03fd) (w 0xb5c55e80c680a3 0x7cc0fb8260811f 0xe9c0c580fc837b 0xfe413d83ce81fb)))) (q (q (q (w 0x11cc3f384770c5e 0x242a0f9c4f905de 0xb2413141f78b12 0xd3c097422d8c7e) (w 0x199431f8995045a 0x13e41778cd8825f 0x9ee2e083ee84c7 0x42164ce290d45)) (q (w 0x1aac2bc87e10506 0xa4e14982668507 0x35c1718bb90bb1 0x356c41042cf8d2a) (w 0x1f743c582cf02e6 0x244a16bcc2f0c96 0x6fa16bc2d7059e 0x130c58e41bf98ca))) (q (q (w 0xda6431880305df 0xda20efc0d103bd 0xbc0ef816f02e6 0x30bc32587dd0f16) (w 0xb142d042d785ae 0xb8c35686650d2a 0xda40a7817486d3 0x1e2c209827d108a)) (q (w 0x9f442081530fba 0x54e0b3887e829f 0x36fc424439b86d2 0x30c431481f2874f) (w 0x53e0a78d6c83e7 0x297c0a7839b074d 0x9f4097414f985e 0x253c41d812f8d5a))))) (q (q (q (q (w 0x244c09788328737 0x125c0f9839b029e 0x2002097c64905ae 0x209458e814f82e2) (w 0x1e2c261827d1082 0x297c32581df0fba 0x4be09782d7185e 0xa3a0f9ca6f0361)) (q (w 0x6145378391056e 0x61609786b3005e 0xa3e07280fd04c1 0x216c1db826f011e) (w 0x15643ea81df014a 0x13940b7802f1ada 0xbc470885c856f 0x238450142d782de))) (q (q (w 0x4bc01782d7056e 0x7cc4224185830a 0xa0c10842b78d66 0x84615b827d0d66) (w 0xa0e17484f90591 0xb8c0d883f10561 0xb5e35988250593 0x23942ac81df04fa)) (q (w 0x192424b821114be 0x20ca108c12f030a 0x6142ee82110712 0x77c16b412f825e) (w 0x56c2854185856e 0x1f743c582cf02de 0x240c48d85590c96 0x8460978585025e)))) (q (q (q (w 0x56c13e82ff1069 0x6c41f88a6f0562 0x1acc48d855905c6 0x297c09789030422) (w 0x5bc6bd8858825f 0x1f743c586490d6a 0x241449884130c96 0x8460978c2f0196)) (q (w 0xedc0bf808f04c1 0x20fc06882a90c32 0x14272816f0986 0x252215bc0cb0a9a) (w 0xcc06582b704fa 0x84609782110bba 0xc846948435019d 0x236c48e8d391616))) (q (q (w 0x26144818559069a 0x192c3e987dd0f16 0x240c48d89170ab2 0x13c2067c12f0422) (w 0x2f6c01285bd01ae 0x2ed41a781a11252 0x1f540658243053e 0x241432587d30f42)) (q (w 0x30bc06589311256 0x52012c0cf025e 0xcc06588fd0c86 0x4bc01285dd0d66) (w 0xe941054015819e 0x2ed41a781a11232 0x246c48b8243053e 0x33c09780151206)))))) (q (q (q (q (q (w 0x9612c87bc802b 0x32da028c5b300a1 0x165c33e40cf8646 0x29e26680a70ea6) (w 0x130c4f5898915d1 0x82e0ad8d4e825f 0x1a8404882190045 0x1ab43328e730a4e)) (q (w 0x211417788008423 0x8845608010856f 0x356356866501aa 0x39407e822b0239) (w 0x1fc1db848306fa 0x7c41eb8e76823b 0x150c29b81a10372 0x19d45d2858f0a8a))) (q (q (w 0x184c30b843109c6 0x37c415082a7062e 0x27ac261812f08aa 0x1f4c3d087d51312) (w 0x5c415b42218c96 0x6b432587dd0f16 0x4741b280d504fa 0x136c0ba40d594e6)) (q (w 0x29cc08e8c470422 0x20940ef8844856f 0x47406a82b704fa 0x1af206ac01514e6) (w 0x47406a82b784fa 0x82a06ac01514e6 0x38140d285d901ae 0x5bc2418da304f2)))) (q (q (q (w 0x3cba08ec2e3002a 0x16443ea8c0d1312 0x20e4422870f0986 0x82e1b4890104fa) (w 0x240413e8dbf1049 0x240408e820b059f 0x541b281ad01aa 0x5dc05d822081ab)) (q (w 0xe4410880c70fea 0x6b4403807f076e 0x32c495892d06ca 0x1ad400a8a7301aa) (w 0x47606a80cb0c92 0x5de0b78b2f0e05 0x19f4309825d089d 0x130c5a9859118e2))) (q (q (w 0xb3a105c98913d6 0x82c3fa836902ee 0x1f743c5811d1252 0x354065864b0faa) (w 0x35600a8365035a 0x64c130822b01c9 0xedc1c887cd023b 0x155448082b700fe)) (q (w 0xd940d680d50a9a 0x136c13040d5802a 0x35452f41778332 0xe4408e80c681ab) (w 0x476539807f076e 0x66600a80d50b0a 0x72a105c6ad0715 0x1e8410589250b22))))) (q (q (q (q (w 0x192c3ea87d31312 0x6b40b788570aaa 0x246448d801506ca 0x3542c280d50332) (w 0xe0c29b40d594be 0x335c0f885a904c2 0xb6c00884ef0882 0x1acc18f84e519fa)) (q (w 0x134c36880108333 0x1acc67e82e905d6 0x1fc1db828e8417 0x84475881848423) (w 0x616272831f0332 0x1fc13081f501c9 0xbe2110c4e5063e 0x614019822115be))) (q (q (w 0xfc415880150bba 0x35435982e30362 0x2b41ee860e830b 0x2840ba842709b6) (w 0x139467e820b0332 0x6120ccc6b3063e 0x88441a418584fa 0x540c281b104fa)) (q (w 0x5f20c2c0d50d66 0x3540c283650bba 0x343c41c4015802a 0x20ca06ac8331082) (w 0x23720c2c8410ac2 0x7460e882ed1772 0x9d43538cc10335 0x20e20cdc62903a2)))) (q (q (q (w 0xa8463d41d1805e 0x8865e68a2c8417 0x1a6034807306e9 0x11d2147c47f061d) (w 0x10ec03f85df0442 0x10ec4f3422188f6 0x37e2158c0150722 0x10ec158847907f2)) (q (w 0x9d2158c01505c6 0x1d74158419b8336 0x64c13042b1802a 0xb6e03c8a73059f) (w 0xd745168a59147d 0xba6583847b062a 0xd840b280130271 0x9f4758401380ae))) (q (q (w 0x3d607a82388273 0x4a039c0730159 0x335c0e9847902ce 0x1a942e98e870cd6) (w 0x3a2009c6b305c6 0x26426e86ad012a 0x6204ac43b0cca 0x48c00a401981de)) (q (w 0x26445a88448133 0x297c1b2801504fa 0xa3c30288408133 0x3a61b2801505c6) (w 0x11fc11cc0431b69 0xbae59e8cac851f 0xbaa176ca3d018d 0x3a2175c3cd1016)))))))) (q (q (q (q (q (q (w 0x25246cf40e984fa 0xe446da827d05ae 0x2641b2801501d2 0x11fc0788e0c8133) (w 0x297a074c6450876 0x388c41940998132 0x1fc30140f1908a 0x177c06e42d7863e)) (q (w 0x11fc04a891300fe 0x4400a843b01e2 0x26415884f509de 0x3761478014812b) (w 0x1fc5e685df018d 0x5423f804301ba 0x29cc0fe839e818f 0xc1a06ec47b02ae))) (q (q (w 0x148c117825b1732 0x1bec3cc878b0ad2 0x72c3f887eb0fde 0x37441c85910a2a) (w 0x1e415484cb1076 0xbac17688250036 0xee4223839105c6 0x209c41e81ad0ce2)) (q (w 0x31c419832d09f2 0x13bc0088099012a 0x1af400a82b109ea 0xb5c6da4095818e) (w 0x4400a847f0086 0x31e15884f509de 0xe5426d82e902e9 0x11ec19684210c06)))) (q (q (q (w 0x2540638833063e 0x13bc00884f9002a 0x25604c82b109ea 0xcb44768a2d1b8d) (w 0x3a4419847b1576 0x13bc0088015012a 0x9f404c82b109ea 0x2434493409594be)) (q (w 0x31e0b388268133 0x1e2c287816d065d 0x1814420864b0fba 0x3a60a1883481bb) (w 0x18144908b2f10c5 0x37432587dd0f16 0x267c1fa807c81bb 0x242c23389090fa6))) (q (q (w 0x25448a864b121e 0x9f400480dd1206 0x37617087c880fb 0x143c20a816f029d) (w 0x9f432587dd0f16 0x9f40b7883281e3 0x1ae403d40f181e2 0x20940b9880280f7)) (q (w 0x1e2c2878b2f082a 0x9f4078864b0fba 0x143c20a81c88287 0x161432587dd0f16) (w 0x7a448941438286 0x50c481885503be 0x25403e85dd01e2 0x3c60f8826080fb))))) (q (q (q (q (w 0x1fa20a1c1a517ed 0x5bc4a4414f812a 0x1ea0b6c27d00fa 0x362c3d6407b812a) (w 0x30bc188883f00f6 0x1f40b6814f1292 0x64c29b407b84fa 0x2e247ca8a2480fb)) (q (w 0x5b610781ce829f 0x7265ec853d1449 0x7820e7ce4511cd 0x6e20f0c1950c66) (w 0x18a451541fd9036 0x175c2fc801084b7 0xac630786070c4a 0xb5e20989f70a1d))) (q (q (w 0x153c48a81571289 0x2442174c9510aae 0x253411b854f010e 0x4428c80b4810f) (w 0x381471181570023 0x10ec0b080fb0732 0xbbe16c8650816b 0x42028c2cd00a1)) (q (w 0xe647028157065a 0x378431b816101f6 0x10ec406847d061a 0x3c09d81508023) (w 0x984040802d0056 0x74c16080b30352 0x59c0b886e504ee 0x139434984b302b6)))) (q (q (q (w 0x1aec36686510c46 0x4dc23e84810376 0x35c42d282b08057 0x267c5ec83d48103) (w 0x5c44098d5b0f06 0x14541ef816710e2 0x154c0ad84c7096e 0x246c46d89190cb6)) (q (w 0x57c2ee85bb124a 0x4143d784a681f7 0x25ec08d84510306 0x1d1437a89eb12fe) (w 0x20840318cb50e9a 0x301c43f855302e2 0x211447d894f1286 0x130426181670fbe))) (q (q (w 0x3ec2ee85bb02b6 0x4dc24081bb02be 0xc2a015c02b19ca 0xd44030878513d6) (w 0xb5c551850f0696 0x45207dc5570826 0x2c4c2a0866305aa 0x4162df8ab91c92)) (q (w 0xbba08ac2df0e39 0x2c4a09dc6b70c66 0x104c0a8cab9195e 0x246c4908bbf1182) (w 0x15346c484b308ce 0x58631986b70ca2 0x20742c781b31969 0xc7416281710d1a)))))) (q (q (q (q (q (w 0x6b44a58863127e 0x19e2df806683a7 0xc74158c0631545 0x19c49c88191212) (w 0x454521830305a2 0x2c9c31486590b1e 0xb140b8868b0d1a 0x18cc35b86510a9a)) (q (w 0x104c2df815080cf 0x74c03381c110ba 0x19442a68e470966 0x58426286330d6e) (w 0x19e01583a10276 0x1f64419831d1301 0x14542a78e4702e2 0x1a342c7813b1072))) (q (q (w 0x16fc2628825058a 0x19c41d88351082 0xe8435b86330966 0xac440e40678056) (w 0x1c441c4115835a 0xd0406e83d280e3 0x4440580ed057e 0x11f41868de10c6e)) (q (w 0x12cc21d8ce5101a 0x248209dc02b0d26 0x246a0a8c9650986 0x20d20b0c94f0986) (w 0x4140a941c194ca 0xafc24384130aae 0x301c07d41538a36 0x82207dc9431226)))) (q (q (q (w 0xac648f81d38372 0x1e2c33182d50b2a 0x2ae47248b130f06 0x5c4410841915c2) (w 0x3b43118c3110fe 0x250c2a780fb0902 0x56c49284c102a6 0xe40e081610b7e)) (q (w 0x5c440940fb88ce 0x390c3fe878b15c2 0x56c07d84c302a7 0x19c09d815102c2) (w 0x440ea402b8056 0x18cc25989671eae 0x3ee31980d880cf 0x208c2c781b31345))) (q (q (w 0x251416281710d1a 0x249c04c891511e2 0x306425980fb12a2 0x194416c854d1c8e) (w 0x277c0dd80670c66 0x4407440678ce2 0x18cc03388471eae 0x1d6c49340678966)) (q (w 0x18a42fd86a081d3 0x2a4209dc27504f2 0x2bfc2c8897f0826 0x99448a85cd1d76) (w 0xba4023896d128a 0x4dc15f880b12ce 0x443278371062e 0x10ec406847d061a))))) (q (q (q (w 0x57c2224137888e 0x1ac40ad86cd09ca 0x13d409d41b381d2 0x6cc17180e90336) (w 0x12cc09b80e90d62 0x2d2015c02b00ce 0x10ec23d8b6b1bbe 0x24466640678c7a)) (q (w 0x4de55c894c816b 0xa2410b82af12c6 0x37f432c8171103e 0x2baa0d9c2c50966) (w 0x7564b187c905a2 0x22f418b80871545 0x1e0c4cf81d51016 0x104c0b888790a1e))) (q (q (w 0x258c25980011222 0x25320eac1b30d72 0x1e844cf8963125e 0x104c75b850f0f06) (w 0x258c0ea82891222 0x2020d9c1b30d72 0x13946b8826f0cce 0x284a040c6b904aa)) (w 0x9240d281db17ee 0xb8461882790c52 0x10bc4b303ab 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117018615965098104),(1,9298276031765579112568),(2,8322211925),(3,4612194973019204214809),(4,548888),(5,12819038232),(8,75263749806794126671413301),(9,77077913330993466762133663),(10,17114497145),(11,855780697365053575),(12,959350843269857414),(17,127555161342088),(18,1531271707766530101),(19,132506520821961),(20,139102516093015),(21,9187446906198178897973),(23,1253428),(25,140202094755926),(26,8412399913482513457176),(27,896314743211597958),(28,876630),(29,572019281995948105),(31,2039961),(33,972895731307454599),(34,9798992004),(35,139649050722388),(36,9187505487084370067540),(40,1139536611417235601),(42,129661131468293463519838233),(43,13423403151),(44,7464813136390581461053062255345711),(45,38824794912303859213349429914801790344666483859524),(51,626464158731540552630691627061),(52,131951194415241),(53,115465624213968196416708655),(54,1585352840405655580),(55,3726656680789660999700),(56,310362776539991330909831880989742463361048),(57,7674638247921714299013),(58,15570616456),(59,125908377215129),(60,13490004101),(61,968390481539964981),(62,1062977070777794693),(63,13490135177),(64,1139544862318436572),(65,17114800357),(67,1117009813630230633),(68,386578382959305066761281567924922548912145),(69,25942869597531857995722190438660580716985209487376),(71,84122438541365),(72,1450159),(74,17114521721),(75,572025879736934492),(76,1144030864054665309),(78,193522435727433),(79,604181237950603191449312477208),(82,126035128849273411139608629),(83,8032775075259019681438149892390972),(84,140204712829085),(85,954848893110493205),(88,1139528367697166352),(89,9445877012551364354213),(90,17181409455),(91,277332120254960645426268094510),(92,118207835963539),(94,209464549146641),(95,132504641388680),(96,4204022622071227701919227094065830941015220294),(99,86321863573528),(101,66527433515093),(103,107598567378292548068614221),(106,72543961792978858785021976),(107,17114833134),(108,17114833140),(109,9150553444991278194808),(110,1302663),(112,86321663205428),(114,2089132),(115,2515281262251981731506388558430236),(116,1144052858045317213),(118,136905573990601),(120,1044961019443912840),(121,86321663090740),(122,8449599695888791609477),(123,117108525670452),(124,117107988668468),(125,17114833145),(126,1044930232379916424),(127,954848893111279669),(128,8458299659200478544801664596746300),(129,4686022496006085320774),(130,2576173062949496708955824238198815),(131,11074052148),(134,31133566511757490439618580),(135,9003074083391570256068),(136,4686036006803893559316),(138,72540862343631317072642073),(139,80273342496888),(140,66527232229449),(142,1148543812550991925),(143,132506721763464),(144,117658012811350),(145,17114833109),(149,2150128559605231334346751075393563),(151,1878069769794977812),(152,117108659953811),(153,120407060545683),(154,122114716118265315558211590),(155,9150157084790876938320),(156,1026904286045216821),(157,1153061708447203518),(158,4686036006802953773085),(159,193520221151305),(160,13134568225872584286281),(161,16980091047),(167,519972560299817518550397577082376210972703),(168,1135039061720694877),(169,64078861289240370795569236),(170,9372062992111659311189),(171,1031445275377049801),(172,871541826884649405428038729757),(173,138552693456989),(175,16712081637),(176,138552693014621),(177,115465919361883271978598478),(182,4095654600562530680862),(187,127556839047313),(188,1000370404307623117354906796076),(189,120411020517535),(190,66527970263092),(194,8855337958877063618584),(195,1787984030600568836),(196,544997684231725141),(197,11611185285),(198,968391031967572169),(199,1585346241255751772),(200,1860056473481912423),(201,15369281669),(202,16712016073),(203,604183958513249633632395526277),(204,5172638443556689426817394203099270),(205,1148549861274738878),(206,139102583201894),(207,8892402629997059768496),(209,161631296610310),(210,1433767),(211,11745419399),(212,1368199),(213,16980091015),(214,16107044936),(215,16710942744),(216,140754603090108),(217,5132063712970979990271691489779737),(218,15237519568823500070991),(219,15637815463),(220,3911029531088892821543),(221,16980582641),(222,130307698565256),(223,487303126926414804873430434729844025737222),(224,1135023664531218456),(225,127555161342116),(226,46246910302019411585441823),(227,614070551578391560765571915877),(228,519972560685208064656711023059156890648607),(229,1711436585125715997),(230,1425580),(231,900789752046420035),(232,125351036878872),(233,71116273920319152212599918808374018087),(234,139103590645919),(235,9408974517200865165365),(236,121504155869257),(237,12483674284),(239,4612231011162609066013),(240,139104932782281),(241,7464206541842064429518990009024528),(242,7748194943147169216750660604108830),(244,1144053401694109768),(245,140753663131820),(246,117110606028852),(247,1080985420631228560),(248,15369347237),(249,140754603188465),(251,1657456617690325096),(253,14295474228),(254,7464206540633064714836727136878631),(257,1144053407936053374),(260,15790984946377439371334),(261,1711436584052023349),(262,121510263644316),(264,1148545461818622105),(265,9150274177279327805493),(267,139103590146141),(269,572017631990292500),(270,16108085391),(272,118211795820697),(274,136904567349449),(275,139104932773974),(276,136903425425432),(277,1450157),(278,16979959860),(279,193521630543951),(280,563017028999807005),(281,77380587593332631719485585),(282,4686022467963706359830),(283,136347026006089),(284,972895731307839641),(285,596752993362621062023832731781),(286,9150287705672744869909),(288,8892303535410215698585),(289,1466420),(290,12550823988),(291,12013690932),(294,1458311),(296,846825948168123464490605076505),(297,1105972),(298,1139544862318362798),(301,1139540462862303411),(304,127555161325704),(305,1153061708447277215),(307,103365100077108),(308,633902076238811731916429426846),(309,1098981675118002228),(310,1098976176620339252),(311,16175145189),(312,4686036006804967432277),(317,124825760303285868033548302),(319,116558702551133),(320,1157561459850313848),(321,1153061706836664479),(322,3791296842547965798876687812898302277837701124),(324,76473708644076886600949880),(325,210015244755054),(326,1148549861341847756),(327,118211795812505),(328,626471413061293559543624073380),(329,6936714435726596800540),(330,4686017987458655510601),(331,76776087803544670194516123),(332,1117015317967151224),(333,47834460315673),(335,1548340),(338,11953868503918762827785),(342,6653244428708837631189820144926745),(344,71122074724130233384307645654755557420),(345,11611185204),(346,1433772),(347,1080947481573662773),(348,77380587606848379209236637),(349,7379409281793667956759),(350,12684861492),(351,16711983320),(355,5608368711287790272536),(356,140754603090077),(357,563009333223882812),(359,1044961019443609733),(361,1531271707766464537),(365,125907571703941),(366,17114325164),(370,8043753310768690602117),(371,4685932409718678536245),(373,594276206479027642958118887558),(374,104462598307893),(376,3800484193329906098249),(378,12685000756),(379,9002970490153102155909),(380,5839167508),(386,1585335795895197769),(387,262470492258846274375459053572),(391,972895731307839678),(393,959350843269759108),(394,7969952819826344042629),(397,4685981949314579472409),(399,16175145161),(402,257515709381291290243394338823),(403,11953868503918762827780),(404,38085258954455229361668140),(405,54504919637412299927881258994663759942),(407,131954818285649),(415,131956697145436),(417,33853944789819433645621292),(418,277331515718263861816842534956),(419,314474553079813667132507963450),(420,47834058006550),(427,12027664488512367419398),(428,11678351519),(430,77077101647232625978974365),(431,37783101282035263401934916),(433,117661570228358),(435,115758447712288025130352676),(436,140204713050269),(439,4612194981816908292169),(440,16711852233),(444,1080950232232017972),(447,4685950424117187985461),(448,69827109462119),(450,262474421489152474352848510994),(451,6653432572926306143529196893814833),(453,13209021818476499361893),(454,8892362092101781455012),(455,14020088513048594522141),(456,2089095),(457,572007736049909782),(460,972895731307839622),(462,136903694819380),(465,15053020595190753755202),(468,77380587606847829990670555),(469,1720444885033148487),(470,140198403932280),(472,115465033918169381509677135),(473,16174882951),(474,14020088513049668321325),(475,2089107),(477,139104395952180),(479,1711561380836884557),(485,15570903175),(489,139652943683742),(490,7748194943147648886139772580872236),(492,107599010100150317097590829),(495,37783433336941040000999469),(496,1153018270153941084),(497,1409171),(498,633898146602578074329534562449),(501,117658012532764),(507,9298244497766121152617),(511,12027736547755672788998),(518,7708127775836839348035373819830342),(523,1876020),(525,2271892346101135253292025345753104),(540,14757800630218742456338),(542,9002970472558433034292),(546,77380661380308927899893917),(549,484618584977411990833282905480906171555844),(558,990910679573102740),(559,1139547059529613432),(561,4237311749177297981555786200275051154778791982),(562,9445881522748330311893),(566,1540298698364862486),(567,50583373922326),(579,1135044009858662472),(590,3449173),(591,15495814511654205014042),(593,37783396443447943907213332),(594,67626139836438),(596,9371918885175290282142),(602,6936846554034029848095254806446084),(617,1153061707037786271),(621,13490069641),(626,1974449),(628,138553297895580),(630,138546787024920),(632,1135024762164027444),(637,959380530352267398),(640,8412688192242478899252),(649,9298239956233342623848),(651,841831266642862133021270769670),(659,9445881522748598501550),(667,1062977070777794724),(671,124826276911212869209219154),(672,508967238012370992),(689,309519165776233357734404456468),(692,13134644792563942072388),(705,38388006967745193089605705),(707,140753663148220),(708,1657456611449176137),(709,122060287959206),(717,107599010100150317097787465),(721,126035128849273411139567668),(727,4612194980716457140297),(731,139104395952301),(733,16711024712),(738,13208364209916567248934),(748,131957436039342),(749,139654017433774),(751,117111478493317),(758,911231467481445198121057140781),(763,1080932088410931287),(766,1589875680345776150),(767,9445854489604217438360),(768,9445818460806594502829),(769,72846340893926240267346056),(770,8121098313),(780,37782326446705681499455508),(781,1878068121400131634),(784,4686036011203080765469),(792,871547570499809213377692418092),(796,16712114228),(802,16443416628),(807,140204444410069),(822,2535568626940742411793932958859284),(823,210015244754991),(829,20771378191899166632398626289141383188),(833,4949348694679860699544089774489652),(838,1153060608667254972),(842,17114833103),(847,140203907473567),(855,2576140873485459673672115334627372),(862,1080947481573662744),(863,69827176398910),(864,1769950938648330244),(866,414379000178720788),(867,1751958533056086060),(869,1842008532686258180),(870,16712081641),(877,3252489),(878,3350793),(880,15089778950056423038980),(882,1458348),(885,140750239539249),(890,3547417),(893,3547421),(894,3547423),(896,4612231011161803563025),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,206716307120229),(908,9408956492909435781240),(909,3416373),(912,33854018585804027250196524),(913,115465624213973144286584902),(914,108211478896886720403939366),(918,140754200363060),(921,126035202730826948493983789),(922,3252549),(924,3252551),(927,14794766178158820032578),(928,4169428082003351846985),(931,3449161),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,563009333223923732),(937,14610298737421724516418),(939,15385134047211947704346),(940,139104395829405),(943,1143983580826493013),(948,572003886081220633),(950,562996688034635805),(959,2515281262251981731508037960089628),(965,3514721),(966,14020088513050473570349),(971,126034501659974905484714052),(972,3449189),(973,3481957),(976,3383655),(978,3449191),(979,3481959),(981,7933059331129169125523),(982,1135017065582633065),(986,13577312605488242532429),(988,3006791),(989,963850593599782998),(990,186922815889428),(994,16375775284),(995,972894623742074901),(996,1556615),(997,1860053722890649650),(999,1135039055815188585),(1003,25569468520),(1012,1144024264971591785),(1017,1860056470931357718),(1018,138552828133500),(1021,17114800369),(1026,10536337424),(1028,17114800368),(1029,1080981019094589574),(1031,117108995498036),(1037,13577312602188096593959),(1044,136905372794932),(1048,1117012568181407864),(1055,900805695502098460),(1079,109961699459102),(1084,9150485859658302169097),(1091,139102583947366),(1092,1697926886695247951),(1097,114861087508177387602190381),(1099,17181909221),(1100,14020097521898996146268),(1102,1535784103621312585),(1104,1302580),(1106,103912372674652),(1111,2072765),(1116,50033617772566),(1118,8449599695888791928980),(1120,1121515609998917704),(1121,1139542661952872654),(1123,9187451443338951163973),(1124,2150183033198864486649485104529412),(1125,4686036006804967432252),(1136,68725181423645),(1143,1589839394113216572),(1144,9371972920119111884869),(1148,1116972980930379896),(1150,125357748330601),(1152,131956697145449),(1167,15237582624166152822822),(1182,1720444884832018511),(1194,15089733919008555704326),(1196,13577312604388730724423),(1197,68725584355398),(1207,1540287703248683081),(1208,1540287703248683087),(1209,4686036006804967358544),(1211,210015244755006),(1212,188022327517206),(1215,3416421),(1216,279807698323500494243930701892),(1217,9408812373322977894601),(1218,3383639),(1219,900782054793994307),(1220,3416445),(1222,563017030879117392),(1223,68727664902236),(1224,68727664844877),(1225,131957436039346),(1227,4686036006804967432284),(1228,14020088508101261893661),(1229,188022327238678),(1231,3383679),(1235,119858781192347),(1236,1540278906014392345),(1243,977365239832674376),(1244,977347095474798616),(1249,141303955308668),(1252,1098981675117879348),(1253,3137889),(1254,3137616),(1256,138553297854620),(1258,27918041168),(1259,22884876368),(1260,3375184),(1261,15238334720356054130761),(1262,9298059802902398902359),(1263,141295700902008),(1264,9371648620263944167528),(1269,3416405),(1270,50583239802900),(1273,4169428079253632835609),(1276,414377900331532308),(1277,633901773675279400087896686748),(1278,1139548161054703836),(1279,940872817863762157630843633692),(1280,1540285504225009689),(1282,3481969),(1284,69827377856597),(1291,4612068857383009550348),(1294,1153060608666992819),(1295,139104663568468),(1296,134153036398644),(1298,262470492037476332793191841836),(1299,13577871053491706396720),(1305,116558500888604),(1306,108209708009455645226483718),(1307,2089138),(1311,981902929958609095),(1312,633901773084911525537613578372),(1313,77380587606836832189685934),(1314,1720444884228038718),(1316,134153036267572),(1318,1148536116775297183),(1319,1153060607593439420),(1320,136901815468084),(1322,2924885),(1323,972895731106521223),(1327,2089012),(1328,3514709),(1329,981899631423717575),(1332,1153060605445120093),(1337,15638241481),(1338,136347495333918),(1339,2105522),(1340,139654017376430),(1341,1153060608667254963),(1346,10478313616807741784076),(1347,16979886132),(1349,4612231011163079073852),(1350,1711437685778194461),(1351,136904768659609),(1353,193521630486605),(1354,1157562007659987028),(1355,118757524570133),(1360,38387896287281850008354886),(1362,3837337142482669453320),(1363,468418346611163144),(1365,1540281106178498585),(1369,68727664771132),(1370,563017029805277244),(1371,11990861078954968186946),(1372,572024230469492816),(1375,262474421489161483201370275844),(1380,3514711),(1381,954848892909838389),(1382,4612231009513341788212),(1383,1359924),(1384,1531270608053510173),(1386,4686036011203013828681),(1387,572025877521932317),(1388,279807395833728110513388732462),(1389,2793564),(1390,193521630543945),(1392,23623245841),(1394,8855121764102300934165),(1398,124825649627337670323806215),(1399,8855464086055177527368),(1401,134705074340055),(1409,12101573076290862891076),(1411,1148536116775346377),(1417,508967238281003088),(1418,4169450606598893994032),(1422,193521630543889),(1424,4612194980716792586300),(1426,16980582632),(1427,109960827379793),(1432,140754603122926),(1436,188022327517254),(1439,47834125090838),(1442,136904768676053),(1444,188022327025683),(1445,391859902194556957),(1448,68727664451613),(1449,14020088513050473963612),(1452,38388006967749042185756720),(1459,1720444884832100455),(1463,16443228326),(1467,118761685827731),(1470,23623344157),(1476,314470321470415540720478142508),(1479,13490004103),(1480,99136086636478846428848196),(1482,1135032458544029763),(1485,4686036011203080978492),(1487,68727597760597),(1490,279808000370424893023302664236),(1493,572025880273862760),(1499,572025880273813566),(1503,1080980467325198420),(1504,117661972086867),(1505,8855401035659521876039),(1508,1116976828281233493),(1510,968391028141875336),(1512,108202919607636519171989542),(1515,562997787881553940),(1516,210015244214303),(1518,13208422760010325221414),(1529,4169432585602039595016),(1531,16980091054),(1532,1860056472676532327),(1535,1360031),(1539,9298185943824139460677),(1543,102762421323924269040902169),(1544,972894631259168916),(1545,382849953355243545),(1551,15053052129185043718210),(1556,12544240880419607224340),(1559,131954818097257),(1560,1458335),(1564,23623065685),(1567,572007735915692052),(1569,633902378470284645574051872888),(1571,140204712845471),(1575,123315045764143296235012162),(1577,4612194980716792586276),(1579,140204712902846),(1580,193521630543949),(1586,13208377720165357969481),(1587,193522435792976),(1589,14020097521898996146236),(1591,105011884302428),(1595,208915598762076),(1598,1711436584052023325),(1604,307042983687519092713074475052),(1608,1711436584051941421),(1610,13208337187768912715823),(1615,14611406631725815054365),(1622,9003002018100078477460),(1626,12101532526851450413073),(1631,210015244230715),(1642,1564844),(1643,140203907596460),(1647,2535581006341135292618278774939677),(1649,9150670547930928717944),(1650,136904097587413),(1651,604183655912936430039030988932),(1652,50033618231316),(1653,15385147574503101579341),(1655,69827377725502),(1656,500914421643819640010504582637496452988972),(1658,69827377725500),(1663,111225787599528250737033264),(1664,23623344213),(1669,3407964),(1677,4169459613798148735024),(1679,208915598770267),(1682,1711471770639106140),(1683,9445881521099331322062),(1684,2883661),(1685,3514460),(1687,69827176546396),(1689,77077913376036608451936413),(1691,33249297426094277419122710),(1692,23622967369),(1693,12544348966810663755801),(1694,977398225181523992),(1696,886464203882927368394676707396),(1699,468414498118705160),(1703,8121024604),(1706,68727664902173),(1709,23622918161),(1715,9187451443338951557268),(1716,1148515767353024535),(1728,9187564043775264751768),(1730,140204444647640),(1732,16980582616),(1733,69827377405981),(1736,572025879736934485),(1737,11946786982),(1740,66528037634065),(1742,572025876313972765),(1745,1728702),(1747,12544240884268099248148),(1748,118761685827750),(1749,4686036006804967039005),(1752,17114833118),(1753,508963388580765718),(1758,14020088513049064284205),(1759,66527433498653),(1760,194071923400805),(1762,140204444623077),(1763,118761685950662),(1770,17114800360),(1771,68725584355350),(1773,563012080996261948),(1775,9003002018649834406021),(1779,1531270607113789465),(1780,8117540287063193264261),(1783,2105510),(1786,13208364209916231598147),(1789,140204713124056),(1793,1121515609998917656),(1794,118761685926095),(1800,1144036915731349662),(1803,9187564043771103379480),(1823,140204444418261),(1828,69826370994238),(1831,9445818463007429746864),(1838,206716307021897),(1841,2089126),(1844,1360019),(1850,3910970977696532979718),(1855,1859774),(1856,262470492037476332790507159556),(1859,140754603163870),(1863,954848886466486293),(1864,508963388580814870),(1865,141303955308646),(1866,990909029500002437),(1868,7969898772232433369169),(1872,15089828501747556081668),(1874,544997684298874897),(1876,1711436585125765173),(1877,314474553079782138637319897161),(1880,1026904286045216792),(1881,1148555360645005502),(1882,15237582618667453587518),(1883,9150666049822886010953),(1884,99135754595081671299113028),(1886,15237582619218283257929),(1890,1711437685778645052),(1894,13577312605488242360365),(1906,9335169515514951745656),(1909,13134550211474074664996),(1910,1116971880479072337),(1913,8412399899736201928725),(1918,1004424227167240348),(1919,572023680713687143),(1926,1153060605579886766),(1927,626473529124141192270933729400),(1931,633902378027445694214442565766),(1937,13134824936549372452965),(1939,13023869747030877872166),(1940,14094429434848861945969),(1941,136350113136668),(1942,107598382910851810972835861),(1944,136349710483484),(1946,107598567396308046290788373),(1950,9150274181130303242293),(1952,136350113136656),(1955,9371648620261259255829),(1956,9445818460804647592017),(1958,7379386750054185893941),(1977,77380587498748243787415740),(1980,1153058409375506585),(1983,193519214469149),(1988,140204444410057),(1991,15054128493345349582877),(1992,1720444884228038747),(1994,1720444884026253343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722615 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f44a680870209 0x2044b18413042e 0x12cc28d80011222 0x2194264863d0ce2) (w 0xc465642178366 0xd6412d81bd005a 0xbb40d2857717ee 0xb8461880dd04f2)) (q (w 0x17b40fe41bd8c7a 0x145448f820917b2 0x25340fec99f0b7e 0x1e243c5897f140a) (w 0x21f428787850f06 0x244475b8413037a 0x255c259896300ce 0x210c10b89410366))) (q (q (w 0xad412a41b38056 0x18f425981b30b6e 0x6cc091896a8367 0x281451341b38056) (w 0x64c3c4821f0522 0x106457082db066e 0x5c43e4881f05da 0x25342df863b058a)) (q (w 0x144776421792c6 0x85c1688cd51c92 0x8dc08240519222 0x25342df80510826) (w 0x12cc28d81d510fa 0x131443284c10ce2 0xac4b181b31246 0x4160b8881e80a3)))) (q (q (q (w 0x153c0fe42178832 0x165410282b083fb 0x39243c1878b0cc6 0x143c55c8b130a82) (w 0x85c102c54f0b7e 0x25044b18957129a 0x248c262886500a2 0x7aa028c02b0366)) (q (w 0x14435c85b7058a 0x248c26288650966 0x2192028c02b0366 0x335a0f5c4c506d2) (w 0x7ac2db87590e32 0x1314432805112d6 0xac25981b31246 0x207c20c813680a3))) (q (q (w 0x196c265886502e2 0xac028896912c6 0x100c4e6893c826f 0x6a4029811e8367) (w 0x29e4531819e80a7 0x69429581330672 0x39a405c88bd052e 0x14c08b80e30496)) (q (w 0x9bc32084e50876 0x7c466a405381ea 0x70e0d487c90386 0x14ac1fe83f3033d) (w 0x4cc45e82971062 0x45c071824b0172 0x14c23c83d30386 0x1904000826f01ea))))) (q (q (q (q (w 0x14e27281670876 0x244440f88791a8d 0x2f641ef83d4833f 0x267c32d85150aa6) (w 0x207c6ad8783129a 0x67a0e1c8f702e2 0x70c48841eb82e2 0x70e4a0816710fa)) (q (w 0x11ec6f483b30089 0x2e242a541c38386 0x186c1b3823f06ae 0x1b2c21c87390306) (w 0xf9c1d1873f0ea6 0x1e943c5815d0a1e 0x1fe43fe81090dfa 0x25dc11a87ff0fee))) (q (q (w 0x774168894d0a2a 0x1b9413a81a1024e 0x38c1258e690172 0x14c4a081c3015e) (w 0x255c233816710fa 0x196c349892311ee 0x12dc26384b312d2 0x25a426184cb10ca)) (q (w 0x2be23d8de880a7 0x1444218053026d 0x28c0cf40538056 0x289438b89590446) (w 0x33fc10388930d8e 0x25fc4c48a051d52 0x2c4c28787850f12 0x131c42188f712ae)))) (q (q (q (w 0x104c4a08591096e 0x2bc4888eb712c6 0x248c265886501ea 0xac02889690986) (w 0xb8c17640af8966 0x25ac05780f58722 0xb22057c02b00a6 0x219405781278d66)) (q (w 0x25ac02889690996 0xc4a015c02b00a6 0x34f404f8ddf0086 0x119c4918a1f0876) (w 0x12cc5e480518226 0x3cc2029c9690056 0xac029809f8996 0x2502015c02b007e))) (q (q (w 0x7540de405382ae 0x2f740dc8722815f 0x2bc43e8ab917b2 0x267c502806b1d9a) (w 0x346c3c187890f42 0x25ac2098add0b7e 0x19c04381231222 0x25344b189570056)) (q (w 0x4de03c826080cf 0xac0aec5bf0435 0x248c42180c512c6 0x1a41e880ac833f) (w 0x9cc0ba808d14f6 0x3c10e8219042a 0x35c1718c430a4e 0x25ac4ef8c4701ea)))))) (q (q (q (q (q (w 0x21943388067033e 0x265c0294067929a 0x1fbc3c58add1222 0x2892029c02b151a) (w 0x28146328ba500b2 0x197432f85990f42 0xb2c3c187890c22 0x104c56e8ddb156a)) (q (w 0x16647b89571222 0x8bc1dc812d060d 0x1e2c38c81450ad2 0x1fbc35386fb0f32) (w 0x72c2ec87f10fd6 0x18745b78591034a 0x2c1c6ef894110fa 0xd9423d8157149a))) (q (q (w 0x3d4171801b00b2 0x10ec043805312d6 0x3144ab802b1246 0x23844b182a9129a) (w 0x210c432806712d2 0x2f640e98bdc80a7 0x592033c5bf1572 0x13dc23c89a700ae)) (q (w 0x19c43e82e11862 0x267c502806b1d9a 0x1e0c3c4878b0f42 0x24442098add1a36) (w 0x6344a685bf12ae 0x135c461812312d6 0x258c015843b010e 0xf6c03480ac80af)))) (q (q (q (w 0x8742ec821502ea 0x35c14c8efd001e 0x25ac6238db101ea 0x253402b820d033e) (w 0x1c3202bc05310ca 0x1cdc43e822f025a 0x15a41e38327149a 0x1e643c58a85028a)) (q (w 0x1fc43f587ef0df6 0x158c4b581cb0306 0x44a089970b22 0x2534043805906ca) (w 0x31447b89570056 0x13a44b482a9088e 0x210c432805300ae 0x206c73a405392c6))) (q (q (w 0x247c5ec8ecd06a2 0x253404385bf0412 0x28144cf841312ae 0x142c3c187890f16) (w 0xa2448880af10fa 0xac05484e112d6 0x267c794405792c6 0x142c4f687830c26)) (q (w 0x19e06689630056 0x248c033836912d5 0x15e029884300ae 0xbaa033cd1f19e1) (w 0x32d418b819b09ea 0x1e1c0b88747103e 0xe44043891115ba 0x253404b896b05c6))))) (q (q (q (q (w 0xb92035c02b12c6 0x1ac23d8b0706ba 0xac04b896b01ea 0xe12035c94d12c6) (w 0x113c15684330862 0x1e1c4f5874702e2 0x8dc56e89f90f0a 0x25344ab89110826)) (q (w 0x25ac171819a811b 0xac4b1894d012e 0x163c539807c815b 0x26245a986751282) (w 0x27b419887850c26 0x23405687191a02 0x33404b896b01ea 0xac4a6806b1246))) (q (q (w 0x95c629406b92c6 0x1ac4b4407d9642 0x14e421805300ae 0x9bc2d28e4f1dc9) (w 0x18f435c84e50102 0x9e40a1830280af 0x3b92040c2e100d7 0x33542db85ad07ca)) (q (w 0x10ec35c84e500d6 0x182c21289fa811b 0x8342ed8e1115e6 0xb7c17985b70b5a) (w 0x23424b806b19aa 0x139435c808102ea 0x69466a8f0c811b 0x109c26d811f0466)))) (q (q (q (w 0x232056c4e5063e 0x2040ba80ad03e6 0x4a046c4e50d72 0x4e6c5896b09f2) (w 0x62c009831f026d 0x9240d2811703b6 0x30c413c862f0496 0x4e27280dd05c2)) (q (w 0x45c21280a100e5 0x92c0fc871909ea 0x5d413a80e51e2e 0xe4417181d70332) (w 0x362c4b586b30362 0x2344b484e50026 0x106a009c05310ca 0x24f409683c10112))) (q (q (w 0x267c16a8145028e 0x1f9456b8d9d0df6 0xaa4546865b0fe2 0x62c126804480e7) (w 0x52450e81ff0172 0x16dc2d6814b029a 0xb1435c830319aa 0x226009805309ca)) (q (w 0x114049818b03fd 0x9d40d2824b039a 0x31bc046c7c904f2 0x33d44c6829d0b1e) (w 0x207c20a84e50cb6 0x24e488812712d6 0x16f424c8ce30c11 0x253449e8d2f029e))))))) (q (q (q (q (q (q (w 0x23dc4ab89411322 0x33d415382a109ca 0xac32d898f0b1e 0xb4404640a1863e) (w 0x2840138923187e 0x1e0c4cf84e50126 0x263c2c781710a16 0x25ac67a829d0cb6)) (q (w 0xac0b3887d024e 0x25ac0158cf504b2 0xd6c11d4093824e 0xc5403c8335075e) (w 0x22404989688143 0xd12009c0530026 0x115433a84310632 0x14e4f58989089e))) (q (q (w 0x44c69e843b1c09 0x248c02888c308ce 0x84c00940518026 0x14648880510113) (w 0x119c0898d3d0731 0x44c2338d3d0086 0x248a057c0130127 0x244420980af0eda)) (q (w 0x258c028896910ca 0x2f3417b804480a3 0x248c50f843b0086 0x14e2057c07f0906) (w 0x11d40928e7f006e 0x1f242298275062e 0x2d9c16886131b46 0x29cc31d894d148a)))) (q (q (q (w 0x27ac241807f015e 0x2e63c1899f0f0a 0x2e44a081fd1299 0x1e243c5897f140a) (w 0xac28687850f06 0x4c0b4887d12ae 0x10640b9881e8173 0x260c1618a4e822f)) (q (w 0x315c69382dd041a 0xb8c09d41238cca 0x25ac4ef812309ea 0x111c06881170172) (w 0x120c4b18865015e 0x2be338801300a2 0x2504077810113a9 0x40438bcd008a))) (q (q (w 0x45c03f84830086 0x2e608e80128087 0x17ac11782070255 0x28143c5814519fe) (w 0x1fb43f783230df6 0x72c33d81810fe2 0x25042c8854f0ac6 0x10c49180d10172)) (q (w 0x5a443e8ad712d6 0x23dc4ab802b022e 0x25344b182a90026 0x144057896910ca) (w 0x14653980f08087 0x244404980891245 0x100c75c40898026 0x71414080b28127))))) (q (q (q (q (w 0x6940928923039a 0x8c130896b0442 0x21f4021831f09ca 0x224241807f02d2) (w 0xc7c27282110026 0x8e00980890086 0xd6c179862304d1 0x36a413c82770b16)) (q (w 0x26c13d40438906 0x272c09f409b8826 0x36c00940af927a 0x902009c0890046) (w 0x8e241841d06b6 0x9e2044c41300dd 0x19441708081036e 0x36e31980b98d6e))) (q (q (w 0x240c48c84130409 0x24fa077c91b1242 0x2422078c93902ba 0x127a044c08902ba) (w 0x32243308431025a 0x350429085090816 0x1e843a4879b0f0a 0x1d9c4f5849d0302)) (q (w 0x1454086831d0ec2 0x6b4431887b181e 0x224420894b11e6 0x11f405580ef01e2) (w 0x19442a688970ce2 0x119c01c86330d6e 0xd2c12b808a8113 0x2c0c65a8521019e)))) (q (q (q (w 0x1d9c37d87490f36 0x1454086831d0ed6 0x249c4348881181e 0x251447f8967122a) (w 0xe4044884712a2 0x225c328854d01b6 0x2ac31984670d6e 0x2474077408988fa)) (q (w 0x36e77980f0819f 0x104c18e80cd13f1 0x3bc102883a81df 0x3be23380390826) (w 0x2424078c0cd02b9 0x3be07781019066 0x5c46d3832f13ad 0x36c07781ad15ca))) (q (q (w 0x11f435b8897019e 0x5c441140cf8112 0x369c3b38749196a 0x155c44b894511e2) (w 0x259c48a8927019a 0x33c42389511386 0xac338847d0112 0xaa411840898026)) (q (w 0x3be32d8ab8819f 0x248448189250826 0x25c48941179236 0xd1c10d411d9212) (w 0x262422786750862 0x2ad43c282a113d6 0x196c066841315ba 0x3340ae8123929e)))))) (q (q (q (q (q (w 0x20ec4b98844824f 0x45c20981cf024e 0x11f408b810108fa 0xc7415380528203) (w 0x319c4fc8ab50f0a 0xa8415386ae80a7 0x102c67a821b13da 0x259432d80af00a6)) (q (w 0x252c47981ad15ca 0x11f401581170202 0x225c41c41018026 0x4060448100824f) (w 0x4261a881090649 0x10c4219812b837e 0x59c22788810c2e 0x1e143c189eb0f42))) (q (q (w 0x3344af8add13f2 0x104c3b688690aae 0x2454493813792da 0x404423895112ce) (w 0x4c23e802b0112 0x225c03e89188113 0x248407d8925152a 0x3ec00941018d26)) (q (w 0x26c28b413b8112 0x5c44f58109102e 0x216c3c2878310ea 0x155c3b68add04c6) (w 0xe420989391286 0x1ac444b806f08ce 0x404009802b0826 0xac009847d0112)))) (q (q (q (w 0x5c4431406f8276 0x24c12b808b8116 0x166c40e816b10f6 0x1d243cd8cb50282) (w 0x4343b587670df6 0xc742a98da70a2a 0x25943588897127e 0x1bc4a588f312a6)) (q (w 0x11f401581010276 0x2c82037c0890026 0x246204dcc5304ba 0x2494066809b0106) (w 0x33449080fb0137 0x4c23e802b00de 0xc74093406f8112 0x4c01586a913f2))) (q (q (w 0x20e207dc8410826 0x426422836f0106 0x2104009883b01f6 0x4c354812681f7) (w 0x1e144f5897f0896 0x155c41e802b0a22 0x42442084131076 0x34c42080131076)) (q (w 0x119c0378e0301f6 0xf2037c0890026 0x2c9c042817f00d2 0x1db450b8619062e) (w 0x3fc42a82a919be 0x243c4198903019a 0x1bac58a400f801e 0x3c0b8832f0596))))) (q (q (q (q (w 0x153c48982e301ea 0x241c5778515121e 0x244c007c6b10106 0xac03789090276) (w 0xf6044801308fa 0x104c32d85911319 0x252c4a8894f1272 0x1be170830e80d3)) (q (w 0x2164b682051285 0x444e88e1119c9 0x1f404b89448023 0x119c2098039010a) (w 0x45201cc2bf1b12 0x5c4405832f118e 0x4467782d10f92 0x2d142a6843b00de))) (q (q (w 0x362401c896512ce 0xe608b89268023 0xe415f801100d1 0x48c4a840119b12) (w 0x446c488e71296 0xe60158013007a 0x1a6066815d026d 0x24fc2a980a51a15)) (q (w 0x4401c806912ca 0xf415f8d890056 0x1c442240118026 0x20f441d8841108e) (w 0x362415f80110012 0xafa008c03d0026 0x4a01cc013007a 0x1a6008803d1bf6)))) (q (q (q (w 0x10cc49c812b10e9 0x113c6d386170862 0x1e144f5810113f2 0x28142c487830f42) (w 0x1be20985070f12 0x153403780cd0135 0x1ac432782830cae 0x4401e80130056)) (q (w 0x19a037c03900d2 0x25fc4c48a050b36 0x1e143c482a1054e 0x14542098add1642) (w 0x22c40e40678b22 0x24c65a814104ae 0xee437d87490f36 0xc74146876b0ece))) (q (q (w 0x21ec0668da7021a 0x3614141892115e6 0x254c47986b10c9e 0xafc49f894b0aa6) (w 0xf4008802b00de 0x193c41a406f8026 0x1a4422803901aa 0x46009801100de)) (q (w 0xe6009803d1b11 0x244c4cb82bf120d 0xf401589150072 0x4448780131212) (w 0x244c327800e8073 0xf401580391bf6 0x3e00880131212 0x254449c85831235)))))))) (q (q (q (q (q (q (q (w 0x3c01f80128023 0x120431b80ec801f 0x249c4cb89188073 0x226469587ee807b) (w 0x1a64a8894f1272 0x21144b680f11249 0x1c613880da80df 0x251406685910ea1)) (q (w 0x1bc01e8071108e 0x78401c822500d2 0x6b400780130056 0x3c7c4800f06ca) (w 0x3e009803f0026 0xa9c2e5840b0685 0x6ec4a740398542 0x5047a48508807b))) (q (q (w 0x1d9c4f5879b0f0a 0x250c49280cd1b4e 0x1aec0dd8e17168a 0x16ec01e86cd09ca) (w 0x2b6c6d3403d8bba 0x24e45a2891b019a 0x1a636681af1212 0x14c67a80390ea1)) (q (w 0x196c066821b015e 0x20e447189451232 0x5fc3a4805a8073 0xc746d3810d0ece) (w 0xf844238927019a 0x1aec5a280390aa6 0x1b342ee84e50b76 0x3c0af803d00d2)))) (q (q (q (w 0x4c3fd802b0026 0xd942dd402b801e 0x4c00785dd0056 0x2532007c013007e) (w 0x25ac009c9630076 0xae00789111266 0x1dfc1e483c31301 0x2b244b8403981ce)) (q (w 0xd4c08182090c26 0x1940c18524807b 0x34dc08d8355054a 0x1cd40b5887d0216) (w 0xe43a980c50db6 0x1454002895711ee 0x1ed43ca86ed007a 0x2b8440f85bf0f82))) (q (q (w 0x3c4998bf90f06 0xf60b888648073 0x2b8440f80390972 0x25041b28bf90f06) (w 0x3c4b4845f0002 0x117c4a6808712d6 0xe6007884312d2 0x1e8457681a30a89)) (q (w 0x1d4c38384630fca 0x16e1a98aa080a7 0x1a61e183bd1301 0x1be32d83530205) (w 0x1c6001831b1245 0x1f6338800f1266 0x2d643fc87a51929 0x16fc32d828b00a6))))) (q (q (q (q (w 0x1bc28a854f0b22 0x24cc421895711ee 0x153c28a8069001e 0x14e4b585bf0b22) (w 0x232c3fb824f0c35 0x1454029849b1f22 0x25ac32d807d1282 0xac01c894d1086)) (q (w 0x5ac43e402b92c6 0x2fe43c1850a8073 0x253422f80870056 0x25ac4b1800f12d2) (w 0x24cc01d891080a7 0x6443f24069801e 0x2264038894080df 0x1a4338884300de))) (q (q (w 0x24cc0158053129a 0xae4b1896b001e 0x163c06b85bd1625 0x3c22f84b308ca) (w 0xe2029c9110826 0x1e0c43c89851352 0x104c0298add154a 0x117c4a68087069a)) (q (w 0x258c499896913be 0x3c488802b0d26 0x132c02c40399086 0x14e15489110aae) (w 0xd344b1855703d5 0x210c00789111266 0xe44b1805310ca 0x10647a04039929a)))) (q (q (q (w 0x16615482cb00a7 0x2c4a034c4a5131d 0x16f42c784ff00a6 0x119400080870752) (w 0x287c6d880d70d2a 0x25a400289df08be 0x14e34989631266 0x12cc02984cb1e55)) (q (w 0x1be007802b0072 0x25fc08d82a50ad1 0x1c63c787850dea 0x3cd203ecae10209) (w 0x1f43c2807112fe 0x42c74887530e6a 0x132c432806f10fa 0x255c47b84b7098e))) (q (q (w 0x164422383651266 0x258c33880031282 0xe44a684b300a6 0xe00788430056) (w 0x14c00184c31245 0xac00780390966 0x14c34a8ee48007 0x164795405392d2)) (q (w 0x1644034405990fa 0x3c49980011282 0x42c02c406992c6 0x2504029859100d2) (w 0x258c00789330002 0xe4421802b0006 0x842c881868057 0x72c4cc8619014e)))))) (q (q (q (q (q (w 0x1bec00282a9150a 0x113c53087ef0ed6 0x207c01e842f019a 0x255c47b8971163a) (w 0x1d844c2894d12c6 0x33422789eb0f0a 0x248c21780031086 0xe00789330056)) (q (w 0xae0da840713b1 0x3d0201cc35500c9 0x24cc4888b3f082a 0x24cc4a6834d001e) (w 0x1aa029c911001e 0x152202cc4e50d72 0x25040e380550f52 0xe3401684150b7a))) (q (q (w 0x62c608881f0d42 0x20c40b586290676 0x134c6b483ad01ca 0x33d44b586b30d3e) (w 0x59c43282a90996 0x39fc0d0805912d2 0x14c170800304f2 0x25341a684951086)) (q (w 0xb6488800f1266 0x10bc421889d05a5 0x24444a6800f1266 0x162016c02d1246) (w 0x1804072405385c2 0x25ac34f84d31062 0x14c4b484cb19ea 0xc7c1708303053a)))) (q (q (q (w 0x25a202ac86509ca 0x1acc35c896b1b16 0xb4001886500aa 0xdcc09a402d82ce) (w 0x2cfc45c89410e9e 0x23dc02b8f7f0692 0x3a0202ac34d12ae 0x4b409483c10806)) (q (w 0x132c0a281470a12 0x18402a89690552 0x23dc062811b00ba 0x210c085800312ae) (w 0x3c499802d10fa 0x138405a82b880ab 0x15e50f86b9058a 0x46c28487c706ed))) (q (q (w 0x244440f8879082a 0x248c02a803c80c3 0x1e0c169892300c2 0x1bec4f587490f4e) (w 0x1dbc3b989850dea 0x25341a682510eee 0xb443e88430216 0x3c24a89111266)) (q (w 0x1560568174807b 0x1422f86b900ae 0x25aa02bc93312d2 0xa2c14e830305c6) (w 0x18340c185bd04be 0x143c6948401157e 0x186007893312ae 0x97c5ec82a7029d))))) (q (q (q (q (w 0x23dc03086b312d6 0x34a455f818306a6 0x324007893312ae 0x2aac5a48d29157e) (w 0x267c3c789a91336 0x1bb437a871b130a 0x210c08589570dde 0x2534272831f10fa)) (q (w 0xb401e80571266 0x1864a0800f0006 0xb402b8b5110c9 0x196001803d001e) (w 0x32408d805f0209 0x184c0328991157e 0x26a45558b4908d6 0x21f4421810b12ae))) (q (q (w 0xb402b8933129a 0x9c0308941001e 0x219202fc003007a 0xb401e805716fa) (w 0xed2030c00f0006 0xa2c5ec8b89054e 0x1acc22240658cb6 0x375c694806512d6)) (q (w 0x26243c187fd00c2 0x17c3b789851592 0x42c47b80271282 0x139418f887d1086) (w 0xf402b8933129a 0x17e0078003005a 0x17c49180cd17ad 0x210c085800300ae)))) (q (q (q (w 0x3c499802d10fa 0x60c25a4003807a 0xbf4521402d8302 0x13ea01ec3010122) (w 0x4943148f0f049a 0x17ac259858f13fa 0x5cc40f8419163a 0x1f043c1807f0912)) (q (w 0xcac2e08ab680af 0x72a02fc5f30be2 0x219440f84cb017a 0x1644001816f02e6) (w 0x2502000c0011282 0x207c2c8817714e6 0x5fc3f78b1d0396 0x4bc30c8a610f0a))) (q (q (w 0x24cc21780d115a2 0x449184c3001e 0x362c43240019e62 0x287c06c406192d6) (w 0x2442034c00512d2 0x24cc034896b0026 0x3ad44a64013801e 0x356c02c878305a2)) (q (w 0x25ac0098173103e 0x2444001896900d2 0x1d02009c00f1266 0x1be209850711de) (w 0x3c4998003013e 0x1f64888963129a 0x3c9a042cf3d0005 0x105413085090a9a))))))) (q (q (q (q (q (q (w 0x68440f81f50996 0x5cc2c38865011e 0xb8c1db8e6301ca 0x2144b586b302de) (w 0x3c4998003129a 0x2444009807d09ca 0x29144cf805680fb 0x253404382d10b7e)) (q (w 0x6a41d9827912c6 0x177c09280df11f2 0x117c50f89b712d6 0x24cc4b4800500d2) (w 0xc03f8365001e 0x15c000800280af 0xedc07e80e48003 0xc7c130816f00c2))) (q (q (w 0x15c000896309ca 0x6001807d00fe 0x3cc2030c78315c1 0x5bc00140698552) (w 0x400982a910ca 0xc000806900ae 0xe06f80188003 0x1f22009c1250796)) (q (w 0xec4b6401985a2 0x24d44b28487129e 0x218c55c885c80af 0xcbc02b865b019e) (w 0x2152034c001001e 0x218c42e88690076 0x208c01d881080fb 0x21640a881d1032)))) (q (q (q (w 0x21e00086370171 0xd342ab84cb17e5 0x245449b886900c6 0x1a4423895112ce) (w 0x4007808700ae 0x3c04281750922 0x210401d883280c7 0x216409e890480d3)) (q (w 0x14a2042c931126e 0x24e41b5802d15b2 0x225c08d8bd905aa 0x25fc4c2899f0fe6) (w 0x1e3c3c287830dea 0x143c45c8b3f0692 0x252c43b84130216 0xb606288e7128e))) (q (q (w 0x1743838a35127d 0x1e0c08d8c9f112e 0x1dcc4c286f50f4e 0x21ec4d4810b0eee) (w 0xec1a688f312a6 0xe2016c0c5005a 0x14547758d37003a 0x225c39b8907054a)) (q (w 0x34a47c7870d0dba 0x1bb43c187950236 0x16fc5fc802b1172 0x242c484890f0576) (w 0x76062802d11ae 0x7600e80691075 0x2454015c9f31101 0x74423895112ce))))) (q (q (q (q (w 0x5ac35b86510a9a 0x400782270146 0x124431b844700fa 0x4007822700c6) (w 0x259c0378914803b 0xaa42658d8b12a2 0xb6007808500fa 0x74000800f00ae)) (q (w 0xe60008d89003b 0x259202ec0851269 0x3c02e802d13ba 0x19c15f8944805b) (w 0x24544b685570996 0xb44a888ff12ce 0x4007805d00fa 0x401f801d0072))) (q (q (w 0xb601f8824803b 0x7600088090039 0x24ac4988dab126d 0x40078227126a) (w 0x245c4608e3e8073 0x89c49a803911c2 0x741b28001001e 0x17601f883c8073)) (q (w 0x2112031c03f108d 0xfc41c4069807e 0xdc4592892480df 0x40028085832a) (w 0x195a043c039003a 0x1b82044c9b9152a 0x103c60f802103ce 0x33a450b86190832)))) (q (q (q (w 0x132c15480d11696 0x6541b880888043 0x249a044c02106ca 0x257c010808b86e2) (w 0xaa42658cf511fe 0x3a1c1fe89928127 0x194430e86231662 0x37d204dca95012f)) (q (w 0x18442f285e10612 0x31dc1c781cb0042 0x4bc53087a30fde 0x132c15482d31696) (w 0xdc404d4021818a 0x24c010809b832a 0x132c67a8365035a 0x36ac04440218552))) (q (q (w 0xd940d681af00ba 0x7400080210012 0xbe2010c0870072 0xb41b888571d1e) (w 0x3c42c801d0002 0x48441b401d8042 0xb601f88408043 0xc0a01cc2271269)) (q (w 0xf4085850f0bfa 0x1adc4a8816710ee 0x104c16284e10152 0xe4484894f035e) (w 0xec01c403d8c6e 0x19641978ab8810f 0x138435b868b02e2 0x18dc0438913058a)))))) (q (q (q (q (q (w 0x24540b3802a810f 0xf401c808700c6 0x244c4f9887e8057 0xac054816700d2) (w 0x401c801d007a 0xe40028085001e 0x240a015c00f0002 0x21c40858db3010a)) (q (w 0x2494443822902ce 0xe4002801d0056 0x2cfa015c00f0002 0x5c443d832f0216) (w 0xb41b2834d02ce 0x74015894b035a 0xae00780010072 0x2e4421b801f0d81))) (q (q (w 0x276c3a3896f0e0a 0x1043c18787130a 0x155c1a68aa70a1e 0xafc024403d8826) (w 0x3bc01540418922 0x126209800f1256 0x2624759865908c5 0x1e142de85c10b86)) (q (w 0x131c25b8d5b1626 0x24a440a859100ce 0x24dc04182e302e2 0x24142ab84130092) (w 0x24ac49688df003a 0xdc4000800f0056 0x37402240498002 0x19bc0e440678262)))) (q (q (q (w 0x1e0c4c4899f0f1a 0x1c2878dd70f0a 0x21da034c65b0216 0x2424209806902ce) (w 0x12400e88e7128e 0x5c440840698056 0xa2c3fe878b15c2 0x7403485bf0076)) (q (w 0x41b8802b0092 0x81c449832880d3 0x26245028ea90be6 0xd243c2878912fe) (w 0x42c209850f1626 0x21dc2a689090b22 0x59c32883711272 0x18dc4a88e930106))) (q (q (w 0x261c01e8db2810b 0xac0248069010a 0x1c201ec001003a 0x1d4c1aa89550e6a) (w 0x2cfc7488dd70746 0x42c00389070a1e 0x2454485886f0106 0x2144c38447007a)) (q (w 0x74015804900d2 0x5c419740078002 0x1e00e8007007b 0x12603c8b8f0089) (w 0x1e0008371000d 0x19a01ec03d167d 0x42c750887b0036 0x196c0d983a3007a))))) (q (q (q (q (w 0x23cc4a9890f12b6 0xa9c0b6401b898e 0x1afc697810b0542 0x196c00d846f1566) (w 0x252c4a9880912ce 0x252c015801d1786 0x1c00789310002 0x6c1b281ac8037)) (q (w 0x20244234007800e 0x26e400dc83b0076 0x8422380010916 0x1d0201ec00f000e) (w 0x11746b384b3085a 0x1bc28a835f062e 0xd3400d80eb057e 0xfc419401b835e))) (q (q (w 0x74000801b007f 0x3c003802b0042 0x6e0008371007a 0x1c00d802d0001) (w 0xdbc15f8928800f 0x44958917120a 0x3c08984910056 0x59c43a401b800e)) (q (w 0x402082bf0536 0x3c0898491003a 0x242201ec01b000e 0x30a2033c91b0b5e) (w 0x10bc066814114aa 0x1644089800f0082 0x1c00d803d00ce 0x21ba01ec0010056)))) (q (q (q (w 0x6c01e89030536 0x1d0200dc007003a 0x8a40d784c3085e 0x3c00d8021007e) (w 0x6e003802b0002 0x25a01ec4c302b9 0xf449b803f8d62 0x334495802b032a)) (q (w 0x40078007122e 0x1e140c7403d8036 0x246c16989eb02e2 0x26c493404182c2) (w 0x106338804102a6 0x27ac3c28b1d1009 0x10416984c30536 0x6c003801d0002))) (q (q (w 0xa1200ec03d0056 0xd544f589891132 0x25cc55087f7081e 0x16c14580c301a6) (w 0x10bc32d85bf0222 0x65401f403d8986 0x1740d7803d00c6 0x3c01080070452)) (q (w 0x401583650012 0x1b1200dc01b003a 0x6b4016834d019a 0x3c49880011296) (w 0xac33881511242 0x17fa003c01b000e 0x1b34089800f06ca 0x16ec00080070d76))))))))) (q (q (q (q (q (q (q (q (w 0x6e00080070bba 0x1b3435d8f790bfd 0x8a40078001000e 0x7600083650036) (w 0xae41980271071 0x6c54783711065 0x7400080070d9a 0x7600d80010452)) (q (w 0x36f433a866f0685 0x262467587fd0416 0x2ce432d876f1592 0x40378dc500c6) (w 0x130c21780070bba 0x3c00d8021000a 0x6bc1a682f1003a 0x8400284c30002))) (q (q (w 0x16ec00e800f0036 0x600080070bba 0x3e41d800784fa 0x211c32587d317f2) (w 0xd9400381851082 0x6744a7401b8002 0xe1c4498178803b 0x17c4648735192a)) (q (w 0xdec00f87530e9e 0x151c0258e74803f 0x184423685c31922 0x103410585eb0be6) (w 0x2e4400f84c70b2e 0xc1400781b5069a 0x1e843a5878b140a 0x1f6c4bf8989130a)))) (q (q (q (w 0x192c3ea87d30fba 0x20f441b8413058e 0x1c00481851082 0x6c00a8095088e) (w 0x24da00dc3650002 0x25449540218066 0x1604145402d92a2 0xf666a806a8067)) (q (w 0x2f64412820102b1 0xc0c41382c517ee 0x267c3c5800b0102 0x1ae432587d30fba) (w 0x156441e8009108a 0x20dc04a8847001e 0x6c00384e50002 0x2edc16a8630807f))) (q (q (w 0x20940b3882717b2 0x211c41e8009151a 0x1f544c48007012a 0x1f743c587d3133e) (w 0x400785590c96 0xfe0038837007e 0x77442286b90079 0x6c00384e5007e)) (q (w 0x10628a83de807b 0x14dc2c787d71d89 0x9bc0c982610062 0xf8c02280411072) (w 0x196c153800b0f92 0x156400d84e5007a 0x20dc04a8847001e 0xfc0ee80070002))))) (q (q (q (q (w 0x3c2ac82950063 0x16f45e8403d8002 0x9e431481a10d42 0x211c359800b04ea) (w 0x1f4c3d0801b007a 0x3c2ac80310c96 0x259a007c0070002 0x240a00dc931012a)) (q (w 0x80a018c905000a 0xfdc3e7403d802a 0x241404a8914807f 0x12e00a89268083) (w 0x16e5bb8133147d 0x28fa02ec4c7189d 0x371c0bd80490c06 0xc7c23d8c310496))) (q (q (w 0x17e00780071066 0x30c4130824b0091 0x20d4055861902fe 0xc7c41284cb00be) (w 0x1394003800f1066 0x126003884102ce 0x1454039858f1e59 0x16f441d8eb10c12)) (q (w 0x10044cf87990516 0x132c56b87e50fd6 0xc7c41e8009151a 0x211c024882709ca) (w 0x9c0158001012a 0x1c420800f1066 0x38c3d5805a8093 0x28452b805b808a)))) (q (q (q (w 0x11ec21d8049104a 0x1c420800f1066 0x1240e08ab28093 0x254423865b0ce2) (w 0x16a024c0070002 0x20cc23d80a10766 0xaa44128837001e 0x163c046405b800e)) (q (w 0x16c41a800b1412 0xa74154882509ca 0x20dc04a88470092 0x12600388410002) (w 0x3c000809503d1 0x1c41b8049108a 0x20ec35e8efe8093 0x1c41b8095108e))) (q (q (w 0x12602485dd0002 0x2094307858f0395 0x6c42878d330802 0xc1c2638c5880b7) (w 0x15a42918d1f0306 0x20f400785150b22 0x1e2c3ea898912fe 0x200202fc0070fba)) (q (w 0xb1a031c1711b32 0x4e40004067800a 0x20d41bf884680d3 0x240348027002a) (w 0x1240078833107a 0x31a034c001000e 0xefc41284b700ca 0x2432d8a8d1736)))))) (q (q (q (q (q (w 0x32c41a802b00ce 0x267c3ea8989001e 0x192c3ee878b0fa6 0x20ec024800100d2) (w 0x1acc02d4065800e 0x9c03384e5063e 0x1c41980cb106a 0x1e2c3ea8989001e)) (q (w 0x4034864b0fba 0x10d41ea40278092 0xefc12782a10f96 0x9c423865b00ca) (w 0x1e2c41d851507b2 0xac4bf8989133e 0x20d43ea87d30fba 0x3c03480cb0c96))) (q (q (w 0x400380670012 0xadc00040278092 0x39fc087402b804e 0x2c41281cb0b1e) (w 0x20cc19987d51312 0x17c41c8641001e 0x19c41d87d3036a 0x20d401388410c96)) (q (w 0x124000802b0196 0x18c420400b800e 0x1c000802b004e 0x5cc03640078016) (w 0x19e2005c00702de 0x1f943b0800f804a 0x27ac4c4800e804b 0x5bc003400f8986)))) (q (q (q (w 0xae0018124804f 0x4e03f84890025 0x242442e87011031 0x98413789068093) (w 0xe2c0d081f50e4a 0x1e844c28e63039a 0x1394000864b0fa6 0xb8c2c383b7011e)) (q (w 0x12402dc6b3000e 0x1c0b781d702e6 0x2a2c4b740498002 0x261443484cb0552) (w 0x2454000864b0fa6 0xa4024816f12a2 0x65a024c001000e 0x62c1308577067a))) (q (q (w 0x39473f86230456 0xc0478045146e 0x19241c883b705c6 0x7a02fc0070002) (w 0x104c0da8b03013a 0x24544b3834d060a 0x1240fb805f12a2 0x1e843a5878b140a)) (q (w 0x1f743ed897f1312 0x2432587d50fa6 0x400384470226 0x23c1678044803f) (w 0x1fa42728391076e 0x7c2a688fd185e 0x144a00fc0070002 0x398c0d2817300b6))))) (q (q (q (q (w 0x7c3d6801d12da 0x7e00380010052 0x274428883631d31 0x11419a8e950966) (w 0x1fc0b78391076e 0x1e2c4f080070912 0x5bc014864b0fba 0x1260008007003e)) (q (w 0x7c024854d0025 0xc7c2894049800e 0x12401f81730026 0x40038029003e) (w 0x430280408027 0xe5a00fc0130042 0x2742020c36303de 0x3a540b980410d2a))) (q (q (w 0x7c244816f066a 0x843dd808f0bba 0x4c49b8391076e 0x2a340054013800e) (w 0x1f543ee89890f16 0x2e48480010c96 0x20fa00fc169000d 0x1c0058d8b02de)) (q (w 0x2b547a6400b8002 0x2e00080070016 0x6b4010c3b30055 0x5bc6c5885d0702) (w 0x2c1b2848900fe 0x2e00380130002 0x244c244807f0041 0xe043e989651d7a)))) (q (q (q (w 0x2c00e803f0c96 0x4c00080070052 0x262454683ea8017 0x24142ac864b0faa) (w 0x1c49580130002 0x2a5c03940218016 0x21644398dab0996 0x122403f816f02d2)) (q (w 0x44c004802106ca 0x24ac4968013000e 0x5cc40a40218016 0x192c3ee878b1ab6) (w 0x2c49589050ab2 0x29a2015c0070002 0x6ac58e85eb1bde 0xc3c187c10352))) (q (q (w 0x16fc003812517f2 0x7a40b988150832 0x1dc03f89290aa2 0x24d401583650912) (w 0x1a4c005892b0042 0xe00080070026 0x92005c155124d 0xaa430c40138a7e)) (q (w 0x5fc7a388690043 0x3a4272826102de 0x62403f854d12ce 0x254400580cb000a) (w 0x543248927007a 0x2e00380010006 0xffc2f187b902c5 0xa2c1d8804d06da))))))) (q (q (q (q (q (q (w 0x1e143fb89790a0e 0xb9c065800f0ede 0x448d8bc102c2 0x2c32d86710006) (w 0x26245468a32801f 0x1c001864b0faa 0x732012c00b0002 0x942a8891900a2)) (q (w 0x1fc18f811f034a 0x6b427280031206 0x40038ad50702 0x4a012c00f0016) (w 0x9421780cb0986 0x3c005865b0002 0x7a42ac8294801f 0x3c3fa801d0702))) (q (q (w 0x400180150016 0x9c0ef88588017 0x24ac48b89050ab2 0x3e00080030016) (w 0x82009cb9f0001 0x5fc0b7885901a2 0x155449884e504c2 0x3c03f80130a9a)) (q (w 0x245c00080070986 0x3e005892b0006 0x7a40b98d5b0161 0x307a009c001000e) (w 0x198402781a30e16 0x1c8c48f8f9503c6 0x4c2df8ae116ce 0x281400f887317b2)))) (q (q (q (w 0x1f6c3d0899f0f16 0x2432587d30fba 0x5449b80070226 0x2c3fa892b125a) (w 0x4e000800f0006 0x4c2ac855503d1 0x2c495800f0fea 0xe0008003002a)) (q (w 0x73413a82fb0165 0x98425481a5006e 0x139418f8023023e 0x2e03f812502d2) (w 0x21744018bf900c1 0x4e6f78042801f 0x2fdc12d8a770d19 0x163c2598013034a))) (q (q (w 0x1f0449285eb0a1a 0x2fe46d584190f06 0x36fc48d8813177e 0x6b40b48173001e) (w 0x1fc0928acb0016 0x404a80270442 0x3e1b280070006 0x3c009c23900f5)) (q (w 0x3e00180070002 0x6a005c3b30015 0x2c04c88231d4a 0x9c003822102e6) (w 0xc04a800f08ce 0xc00380130002 0x120c03d400f8002 0xc007800108fe))))) (q (q (q (q (w 0x8ac028400f800e 0x1d448081a5039a 0x254241807f0016 0x153400180070002) (w 0xa3c03d400b801e 0xc00380010016 0x267c1d580c08003 0x12cc25b80b70fa6)) (q (w 0xefc41289ff01ee 0x2edc310866f0516 0x267c3ea89890cb6 0x43ee878b0fa6) (w 0x1e123843c8007 0x1a005c001101d 0x15644ed40078002 0x17425b870b016e))) (q (q (w 0x142c69c866f0066 0x1f544c4828b077e 0x1f743c587d3133e 0xaf4149400f8cb6) (w 0x4e000827f0996 0xe200ac0011051 0x3a4c396401b800a 0x4136401f8002)) (q (w 0x8e000826a8043 0x3da012c00104cd 0x407c40278002 0xce00086388057) (w 0x90a01bc0010c89 0x4122403d8002 0x1060008a20807f 0xbd2021c00114a1)))) (q (q (q (w 0x452f40498002 0x13e0008a74809b 0x2922028c001150d 0x4280405b8002) (w 0x17e00089c880bb 0x2b3a030c0011599 0x43e240638002 0x1a600081ec80cb)) (q (w 0x13b2035c0010d05 0x4278406d8002 0x1c6000817c80df 0x7ea039c0010775) (w 0x407040758002 0x1e600085a280ef 0xaf203dc0011141 0x41bc407f8002))) (q (q (w 0x20e00080f28103 0x41a017c001005d 0x415940858002 0x2260008416810f) (w 0xe72046c0010459 0x4129408f8002 0x256000829e8127 0x112000c00103a1)) (q (w 0x1fc01140838106 0x1e842e28d3a8047 0x25e3ea87d313d6 0x12f4218812d0ead) (w 0x12c49140998cc2 0x1a402f80448097 0x214010405f806e 0x92010c0370056)))))) (q (q (q (q (q (w 0x276022809b810a 0x27e5c781a7017d 0xf4049809500bd 0x114015809a80bf) (w 0xf404686e48057 0x28602f89250137 0x11204ec0690139 0x24c043808507c6)) (q (w 0x2962af80708147 0x4c2858d4f1b82 0x22448c80930146 0x8a009c0a100be) (w 0xaa011c037004e 0xd4036402b80d2 0x22401780a300a2 0x942ee8080806b))) (q (q (w 0x1fc04980a300e2 0x1c42ee833e80d3 0x224223806902b6 0x1de03b808280d3) (w 0x1fc04980a3004a 0x21d4030887e8103 0xaac1a140838112 0x19e430282d50632)) (q (w 0x379c63e865b0cea 0x250c4f589890ed2 0x142c08c878510b6 0x1a4040815b0106) (w 0x26c0448035088e 0x1e5a009c01300f6 0x76a01ac3230b26 0x274043803f013e)))) (q (q (q (w 0x9c005807f0046 0xa8c1ea894c807f 0x16744328099133e 0x1dc3c2878319ea) (w 0x264468084c31412 0x28c04a8923004a 0x23dc027809300be 0x2244b489410cb6)) (q (w 0x192009c09b0026 0x4c019809300ee 0x196240808e809f 0x342a00ac6cd0029) (w 0x24840a8831d00f2 0x24fc4a5855300be 0x22400a85bb12ca 0x1b406a822880d3))) (q (q (w 0x219a036c089005e 0x2244928c071826 0x44209897280f3 0x474209806d00f2) (w 0x1a4c027805f02b6 0x4c034801500ca 0x3602008c09b0112 0x16ec49883650d9a)) (q (w 0x13e0088013005e 0x9c448b83711209 0x224494892b0072 0x25fc791800a80d3) (w 0x17ac26587c310b2 0x245c03484131d56 0x153c2df859104e2 0xe44958929009e))))) (q (q (q (q (w 0x4604480130022 0x397201cc0891271 0x2fdc015400f801e 0x210a027c1a50352) (w 0x1bc4b4406780ce 0x1ae4029805480d3 0xbc233803f00d2 0x1561b281ad0022)) (q (w 0xe4c2598a411ee5 0x14c168887d0216 0x258c00686b900b2 0x1a445780290056) (w 0x224017806708ce 0xa62fb8962801b 0x119c02a84950019 0x339a006c011005e))) (q (q (w 0xc72e40538c5e 0x40388ad50abe 0xdc01780091086 0xd9403840038112) (w 0x132c452802a80ab 0xfc02a88650766 0x14a015c365035a 0x2c0138023010a)) (q (w 0x3a005c089006e 0x3e044885b10a2 0x21dc39083ab1351 0xa1c1558985133e) (w 0x33d46978783041e 0x3c2658b7d19de 0x1c40088ad50cb6 0x8402281a917fe)))) (q (q (q (w 0x64022400f807a 0xf4265802119de 0x174005800f10ca 0x119c001802b092a) (w 0x2240068011005e 0x7a40ec80728007 0x1fd401489231232 0x442338693000a)) (q (w 0x32a005c0890006 0x210c0008835014a 0x246a006c089005e 0x1c456a803900c2) (w 0x59c11e82f8801f 0x3c491829b10fa 0x44001800b001a 0x21c66a4003805e))) (q (q (w 0xf404a82750086 0xe0400e40038006 0x2804399400b88ce 0x32fc1df8a2503ca) (w 0x83c2c08c6b1a3e 0x26244c2899f0f16 0x1f744448bb71756 0x1c3c2ad87d50fa6)) (q (w 0x164432d8671172a 0xec483400d8112 0x3e044893906e2 0xf4027808d1b25) (w 0x4423380690033 0x15c0478912803b 0x644a740238032 0x1a4c00e80230076)))))))) (q (q (q (q (w 0xc2ee801108ce 0x188403a88248033 0x2442180010ab6 0x216a000c089005e) (w 0x250448080750c42 0x2192004c08911c6 0x164400680751aaa 0x177400880010012)) (q (w 0x600c865b0006 0x355403a837100f9 0x1774349800f0b22 0x4400c80010cb6) (w 0x65459240018006 0x248c48d803b0062 0x119c00287f50016 0x1600080030022))) (q (q (w 0x22448c8d911271 0x36440a988568013 0x196c00485911aaa 0x260018001000a) (w 0x44404a80bb00b5 0x4c01980091236 0x440018001000a 0xe2ad80ca8003)) (q (w 0x130454980350f09 0x1fbc6928042800b 0x1ef43368a6102fe 0xcc2a7806b0176) (w 0x262c8842f007a 0x2e000805f124d 0x6a404882df002d 0x10400380450092)))) (w 0x12c02380370042 0x3c001007a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,544997684097507413),(2,508963939276202061),(3,17047683156),(4,616531922665410421012963188821),(5,2080852),(10,2040049),(13,136903559970901),(15,136904767946854),(18,12617810068),(22,69277353558102),(23,153),(38,255),(40,2072740),(48,563016480653484105),(49,166),(50,16711868617),(56,8121090120),(59,10537312390),(68,229),(69,1144051208039678036),(73,135),(74,189),(75,7646777938835798520983965820755993),(77,253),(81,165),(116,1144052858045317213),(202,16712016073),(439,4612194981816908292169),(593,37783396443447943907213332),(733,16711024712),(903,206716307120229),(943,1143983580826493013),(1490,279808000370424893023302664236),(1564,23623065685),(1760,194071923400805),(1770,17114800360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2722615 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1c3c0168ba5012d 0x21a461c82ab0546 0x146e084a30342 0x3a405d806300ee) (w 0x254028802512da 0x156c00180930146 0x1c223894511fe 0x4017884712d6)) (q (w 0x1844b640038112 0xc03880a300a2 0x4003894512d6 0x22a001c04d0112) (w 0x400181951baa 0x6c3af8008800b 0x37544a28937000a 0x1940ca85bb003e))) (q (q (w 0x224000800306ca 0xe00a8002800b 0x259c1b7809b12d9 0x254448a800b0006) (w 0x2240008005128a 0x9a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h44 h47 h48 h58 h59 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3895,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2011,Z2900⟩,⟨⟨Z189,Z3980,Z189,Z189⟩,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),Z2257,Z3199⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,(R u96 (R u80 Z1652 80) 96),(R Z2431 u112 112),Z3491⟩,⟨Z901,Z1847,(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3916,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1198,Z2049,(R u121 Z2933 121)⟩,⟨⟨(R Z352 u69 69),(R Z4017 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1507,(R u101 Z2304 101),(R Z3259 u123 123)⟩,⟨⟨Z606,Z4120,Z606,Z606⟩,Z1728,(R Z2562 u58 58),Z3570⟩,⟨Z936,(R u37 Z1873 37),Z2777,Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,(R u96 Z1540 96),(R u48 Z2340 48),Z3319⟩,⟨⟨(R Z692 u16 16),Z4145,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1761,Z2606,Z3651⟩,⟨(R Z1036 u92 92),(R u37 Z1909 37),Z2812,Z3826⟩⟩,⟨⟨⟨Z156,Z3956,Z156,Z156⟩,Z1322,Z2167,(R u57 Z3117 57)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R u96 (R u91 Z1585 91) 96),Z2374,Z3380⟩,⟨⟨(R u80 Z759 80),Z4161,(R u80 Z759 80),(R u80 Z759 80)⟩,(R Z1814 u115 115),Z2664,Z3707⟩,⟨(R u21 Z1078 21),Z1958,Z2862,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3900 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1140 21),(R u48 Z2020 48),Z2908⟩,⟨⟨Z262,Z3990,Z262,Z262⟩,(R u21 Z1462 21),Z2264,Z3206⟩,⟨⟨Z517,(R Z4107 u115 115),Z517,Z517⟩,(R u37 (R u1 Z1672 1) 37),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3505⟩,⟨Z920,Z1852,(R u101 (R u85 Z2742 85) 101),Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1217 96),(R Z2059 u112 112),(R u121 Z2941 121)⟩,⟨⟨(R Z379 u16 16),(R Z4023 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1519,(R u101 Z2313 101),Z3291⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1735,(R Z2567 u58 58),Z3587⟩,⟨(R u91 Z970 91),(R u101 Z1891 101),Z2792,Z3791⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3940,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2135,Z3052⟩,⟨⟨Z473,(R Z4043 u115 115),Z473,Z473⟩,Z1544,(R u48 Z2344 48),Z3325⟩,⟨⟨(R u80 Z701 80),(R Z4149 u115 115),(R u80 Z701 80),(R u80 Z701 80)⟩,Z1770,(R Z2619 u59 59),Z3656⟩,⟨(R Z1041 u92 92),(R u37 Z1913 37),Z2823,Z3831⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R Z1336 u92 92),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z497,(R Z4090 u115 115),Z497,Z497⟩,(R u96 Z1589 96),(R Z2378 u112 112),Z3415⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4165,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,Z1821,Z2687,Z3713⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),Z2875,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R u48 Z2026 48),(R u57 Z2923 57)⟩,⟨⟨Z288,Z4001,Z288,Z288⟩,(R u85 Z1482 85),(R Z2271 u112 112),Z3210⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,(R u101 (R u65 Z1698 65) 101),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3521⟩,⟨Z924,Z1860,Z2764,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1223 96),(R u57 Z2070 57),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u1 Z408 1),(R Z4028 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1529 96),Z2325,(R u96 Z3297 96)⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,Z1751,Z2586,Z3611⟩,⟨Z1018,(R u101 Z1896 101),Z2796,Z3814⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1293,(R (R Z2141 u44 44) u58 58),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,Z1553,Z2348,Z3333⟩,⟨⟨Z722,(R Z4153 u115 115),Z722,Z722⟩,Z1775,Z2649,Z3663⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2832,Z3854⟩⟩,⟨⟨⟨Z177,Z3970,Z177,Z177⟩,(R u91 Z1378 91),(R Z2217 u123 123),Z3158⟩,⟨⟨Z501,Z4094,Z501,Z501⟩,Z1599,Z2421,Z3434⟩,⟨(R u96 (R u80 Z817 80) 96),Z1831,Z2691,Z3719⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R Z2884 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3911 u115 115),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1168 85),(R u48 Z2031 48),(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4009,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1493 85),Z2276,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u28 Z579 28),Z4116,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1723,(R (R Z2537 u81 81) u115 115),Z3546⟩,⟨Z929,Z1867,Z2768,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2086,(R u121 Z2976 121)⟩,⟨⟨(R Z455 u75 75),(R Z4032 u20 20),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1536,(R u48 Z2333 48),(R u96 Z3305 96)⟩,⟨⟨(R Z669 u69 69),(R Z4141 u115 115),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1755,Z2591,Z3635⟩,⟨Z1025,Z1905,Z2803,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1300 28),Z2161,Z3105⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,(R u96 (R u91 Z1580 91) 96),Z2362,Z3341⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4157,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1788,Z2655,Z3670⟩,⟨(R u85 Z1073 85),(R u101 Z1939 101),(R Z2855 u115 115),Z3861⟩⟩,⟨⟨⟨Z183,Z3975,Z183,Z183⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R Z2222 u75 75) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z505,Z4098,Z505,Z505⟩,(R u96 Z1641 96),Z2427,Z3452⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),(R Z2695 u115 115),Z3733⟩,⟨(R u85 Z1110 85),(R u101 Z1996 101),Z2889,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3896,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R u48 Z2016 48),Z2901⟩,⟨⟨Z190,(R Z3981 u20 20),Z190,Z190⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2258,Z3200⟩,⟨⟨Z511,Z4103,Z511,Z511⟩,(R u96 (R Z1654 u92 92) 96),(R Z2432 u112 112),Z3495⟩,⟨Z903,Z1848,(R u37 (R u21 Z2719 21) 37),Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3917,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1203 u20 20) u32 32),Z2050,(R u121 Z2934 121)⟩,⟨⟨Z353,(R Z4020 u20 20),Z353,Z353⟩,Z1510,(R u101 Z2307 101),(R Z3260 u123 123)⟩,⟨⟨(R u80 Z609 80),Z4121,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1729,(R Z2563 u58 58),Z3582⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 (R Z1888 u5 5) 37),Z2778,Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,(R u96 Z1541 96),(R u48 Z2341 48),Z3321⟩,⟨⟨(R Z693 u16 16),Z4146,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1762,(R Z2615 u59 59),Z3652⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z2813,Z3827⟩⟩,⟨⟨⟨Z159,Z3957,Z159,Z159⟩,Z1331,Z2168,(R u57 Z3118 57)⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,(R u96 (R u91 Z1586 91) 96),Z2375,Z3388⟩,⟨⟨(R u80 Z760 80),Z4162,(R u80 Z760 80),(R u80 Z760 80)⟩,(R Z1817 u115 115),Z2684,Z3708⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),Z2865,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R u48 Z2022 48),Z2909⟩,⟨⟨(R Z270 u5 5),Z3993,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1467 21),Z2265,Z3207⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u37 (R u1 Z1677 1) 37),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z3506⟩,⟨Z921,Z1854,(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3922 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1219 96),(R Z2061 u112 112),(R u121 Z2942 121)⟩,⟨⟨(R u80 Z399 80),(R Z4024 u20 20),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1520,(R u101 Z2316 101),Z3292⟩,⟨⟨Z621,(R Z4126 u115 115),Z621,Z621⟩,Z1737,Z2573,Z3598⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),Z2793,Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,Z1545,(R u48 Z2345 48),Z3327⟩,⟨⟨(R u80 Z710 80),(R Z4150 u115 115),(R u80 Z710 80),(R u80 Z710 80)⟩,Z1771,(R Z2620 u59 59),Z3658⟩,⟨(R u21 Z1045 21),(R u37 Z1915 37),Z2824,Z3833⟩⟩,⟨⟨⟨Z174,(R Z3963 u20 20),Z174,Z174⟩,(R Z1337 u92 92),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,Z1595,(R Z2379 u112 112),Z3417⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4166,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,Z1822,Z2688,Z3715⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),(R Z2880 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),(R u48 Z2028 48),(R u57 Z2924 57)⟩,⟨⟨Z290,(R Z4003 u115 115),Z290,Z290⟩,(R u85 Z1487 85),(R Z2272 u112 112),Z3211⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3524⟩,⟨Z925,Z1862,Z2765,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,(R u57 Z2074 57),(R u121 Z2973 121)⟩,⟨⟨(R u1 Z411 1),(R Z4029 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1530 96),Z2329,(R u96 Z3299 96)⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1752,Z2588,Z3613⟩,⟨Z1019,(R u101 Z1898 101),Z2797,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1294,(R Z2142 u58 58),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,Z1569,Z2349,Z3335⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1782,Z2650,Z3665⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),Z2840,Z3858⟩⟩,⟨⟨⟨Z179,Z3971,Z179,Z179⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2219 u75 75) u123 123),Z3178⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,(R u96 (R u80 Z1635 80) 96),Z2424,Z3436⟩,⟨(R u96 (R u80 Z820 80) 96),Z1837,Z2692,Z3721⟩,⟨(R u85 Z1106 85),(R u101 Z1986 101),(R Z2885 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,(R u85 Z1170 85),Z2034,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z309,Z4011,Z309,Z309⟩,Z1496,(R u37 Z2281 37),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4117 u115 115),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1724,Z2541,Z3564⟩,⟨(R Z930 u81 81),Z1868,Z2770,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3933 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1228 96),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨⟨Z459,(R Z4033 u20 20),Z459,Z459⟩,(R u96 Z1537 96),Z2335,(R u96 Z3308 96)⟩,⟨⟨(R Z670 u69 69),Z4142,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1756,Z2592,Z3641⟩,⟨Z1027,(R u37 Z1906 37),Z2804,Z3823⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u28 Z1302 28),Z2164,(R u57 Z3106 57)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,(R u96 Z1582 96),Z2365,Z3353⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4158,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1796,Z2658,Z3680⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1940 101),(R Z2858 u115 115),Z3862⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2251,(R Z3183 u58 58)⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,(R u96 (R u80 Z1642 80) 96),Z2428,Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1843 u44 44),(R Z2696 u115 115),Z3735⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),Z2891,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3897,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1131 21),Z2017,Z2906⟩,⟨⟨Z247,Z3983,Z247,Z247⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2259,Z3204⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,Z1659,(R Z2433 u112 112),Z3500⟩,⟨(R Z904 u20 20),Z1849,(R u37 (R u21 Z2720 21) 37),Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3918,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1204 u20 20) u32 32),Z2053,(R u121 Z2939 121)⟩,⟨⟨Z360,(R Z4021 u20 20),Z360,Z360⟩,Z1517,(R u101 Z2310 101),(R Z3262 u123 123)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4122,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1732,(R Z2565 u58 58),Z3583⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),Z2790,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨Z471,Z4040,Z471,Z471⟩,(R u96 Z1542 96),(R u48 Z2342 48),Z3322⟩,⟨⟨(R Z694 u16 16),Z4147,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1763,(R Z2616 u59 59),Z3653⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),Z2814,Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3958,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1334,Z2169,(R u121 Z3132 121)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R u96 Z1587 96),(R Z2376 u112 112),Z3399⟩,⟨⟨(R Z776 u75 75),Z4163,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1818,Z2685,Z3710⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),Z2871,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),Z2023,Z2910⟩,⟨⟨Z286,Z3995,Z286,Z286⟩,(R u85 Z1475 85),Z2269,Z3208⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,(R u37 (R u1 Z1678 1) 37),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3517⟩,⟨Z922,Z1857,(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z402,(R Z4026 u20 20),Z402,Z402⟩,(R Z1521 u32 32),(R u101 Z2317 101),(R u96 Z3294 96)⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1749,Z2577,Z3608⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1894 101),Z2794,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3943 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1288,(R Z2139 u44 44),Z3095⟩,⟨⟨Z475,Z4045,Z475,Z475⟩,Z1546,Z2346,Z3328⟩,⟨⟨(R u80 Z712 80),(R Z4151 u115 115),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1773,Z2647,Z3660⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),Z2829,Z3835⟩⟩,⟨⟨⟨Z175,Z3964,Z175,Z175⟩,(R Z1338 u92 92),(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R u91 Z1597 91),(R Z2381 u112 112),Z3432⟩,⟨⟨(R u80 Z814 80),Z4167,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1824,Z2689,Z3716⟩,⟨(R u21 Z1086 21),(R u37 Z1974 37),(R Z2881 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u48 Z2029 48),(R u57 Z2925 57)⟩,⟨⟨(R Z294 u69 69),Z4005,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1488 85),(R Z2274 u112 112),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u28 Z568 28),Z4113,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3525⟩,⟨Z927,Z1865,Z2766,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1225 96),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z440 65),(R Z4030 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1532,(R u48 Z2330 48),Z3301⟩,⟨⟨Z656,Z4131,Z656,Z656⟩,Z1753,Z2589,Z3620⟩,⟨Z1021,(R u101 Z1901 101),Z2799,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1296,(R (R Z2143 u44 44) u58 58),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,Z1573,Z2354,Z3337⟩,⟨⟨Z736,Z4155,Z736,Z736⟩,Z1785,Z2652,Z3666⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),Z2841,Z3859⟩⟩,⟨⟨⟨Z181,Z3973,Z181,Z181⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2220 u75 75) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,(R u96 Z1636 96),Z2425,Z3439⟩,⟨(R (R u80 Z825 80) u112 112),(R Z1839 u44 44),Z2693,Z3722⟩,⟨(R u85 Z1107 85),(R u101 Z1987 101),Z2886,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),Z2043,(R u121 Z2931 121)⟩,⟨⟨(R Z323 u5 5),Z4013,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1500,(R u37 Z2296 37),Z3247⟩,⟨⟨(R u80 Z602 80),Z4118,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1726,Z2553,Z3566⟩,⟨(R Z932 u81 81),Z1869,Z2771,Z3782⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,Z1235,(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨⟨Z462,Z4036,Z462,Z462⟩,(R u96 Z1538 96),Z2336,Z3317⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,Z1758,Z2593,Z3644⟩,⟨Z1028,(R u37 Z1907 37),Z2806,Z3824⟩⟩,⟨⟨⟨Z150,(R Z3954 u115 115),Z150,Z150⟩,Z1305,Z2165,(R u57 Z3111 57)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,(R u96 Z1583 96),Z2372,Z3359⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4159,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1800,Z2659,Z3689⟩,⟨Z1076,(R u101 Z1941 101),Z2859,Z3863⟩⟩,⟨⟨⟨Z186,Z3978,Z186,Z186⟩,(R u28 Z1410 28),Z2252,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z507,Z4100,Z507,Z507⟩,(R u96 (R u80 Z1646 80) 96),(R Z2429 u112 112),Z3467⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1844 u44 44),Z2700,Z3737⟩,⟨(R u85 Z1112 85),(R u101 Z1998 101),Z2896,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),(R u48 Z2019 48),Z2907⟩,⟨⟨Z261,Z3989,Z261,Z261⟩,(R u21 Z1449 21),Z2263,Z3205⟩,⟨⟨Z516,Z4106,Z516,Z516⟩,(R u37 (R u1 Z1666 1) 37),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3501⟩,⟨(R Z906 u20 20),Z1851,(R u101 (R u85 Z2736 85) 101),Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1213 96),Z2056,(R u121 Z2940 121)⟩,⟨⟨(R Z377 u16 16),(R Z4022 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1518,(R u101 Z2311 101),(R Z3263 u123 123)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1734,(R Z2566 u58 58),Z3586⟩,⟨Z968,(R u101 Z1890 101),Z2791,Z3789⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 Z1271 121),Z2117,Z2998⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,Z1543,(R u48 Z2343 48),Z3323⟩,⟨⟨(R Z697 u16 16),(R Z4148 u115 115),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1765,(R Z2618 u59 59),Z3654⟩,⟨(R Z1040 u92 92),(R u37 Z1912 37),Z2815,Z3830⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R Z1335 u92 92),Z2170,(R u121 Z3137 121)⟩,⟨⟨Z496,(R Z4089 u115 115),Z496,Z496⟩,(R u96 Z1588 96),(R Z2377 u112 112),Z3412⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4164,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1819,Z2686,Z3712⟩,⟨(R u21 Z1082 21),(R u37 Z1962 37),Z2872,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u48 Z2025 48),Z2911⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,(R u85 Z1478 85),(R Z2270 u112 112),Z3209⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,(R u101 (R u65 Z1692 65) 101),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z3519⟩,⟨Z923,Z1859,Z2753,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z406,(R (R Z4027 u20 20) u115 115),Z406,Z406⟩,(R u96 Z1527 96),(R u101 Z2322 101),Z3295⟩,⟨⟨(R Z644 u5 5),Z4128,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1750,Z2580,Z3609⟩,⟨Z1016,(R u101 Z1895 101),Z2795,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1289 28),(R (R Z2140 u44 44) u58 58),(R Z3099 u123 123)⟩,⟨⟨Z477,Z4046,Z477,Z477⟩,Z1551,Z2347,Z3331⟩,⟨⟨Z715,(R Z4152 u115 115),Z715,Z715⟩,Z1774,Z2648,Z3661⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2830,Z3840⟩⟩,⟨⟨⟨Z176,Z3969,Z176,Z176⟩,(R Z1340 u92 92),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3155⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,(R u91 Z1598 91),Z2420,Z3433⟩,⟨(R u96 (R u80 Z815 80) 96),Z1830,Z2690,Z3718⟩,⟨(R u85 Z1103 85),(R Z1983 u47 47),(R Z2883 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),Z2030,(R u57 Z2926 57)⟩,⟨⟨(R Z295 u69 69),Z4006,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1490 85),(R Z2275 u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u28 Z573 28),Z4114,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1712,Z2511,Z3545⟩,⟨Z928,Z1866,Z2767,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1226 96),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨⟨(R u65 Z441 65),(R Z4031 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1533,(R u48 Z2332 48),(R u96 Z3303 96)⟩,⟨⟨(R Z668 u69 69),Z4132,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1754,Z2590,Z3632⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),Z2802,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1299 28),Z2156,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z481,Z4079,Z481,Z481⟩,(R (R Z1574 u27 27) u32 32),Z2361,Z3339⟩,⟨⟨Z738,Z4156,Z738,Z738⟩,Z1787,Z2653,Z3668⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),Z2842,Z3860⟩⟩,⟨⟨⟨Z182,(R Z3974 u115 115),Z182,Z182⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2221 u75 75) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z504,Z4097,Z504,Z504⟩,(R u96 (R u80 Z1640 80) 96),Z2426,Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),(R Z2694 u115 115),Z3724⟩,⟨(R u85 Z1109 85),(R u101 Z1995 101),Z2888,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2047,(R u121 Z2932 121)⟩,⟨⟨Z332,Z4015,Z332,Z332⟩,Z1506,(R Z2299 u47 47),(R Z3258 u123 123)⟩,⟨⟨(R u80 Z604 80),Z4119,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1727,Z2560,Z3569⟩,⟨(R Z934 u81 81),Z1870,Z2776,Z3783⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨⟨Z463,Z4037,Z463,Z463⟩,(R u96 Z1539 96),Z2339,Z3318⟩,⟨⟨Z677,Z4144,Z677,Z677⟩,Z1760,Z2600,Z3645⟩,⟨Z1031,(R u37 Z1908 37),Z2811,Z3825⟩⟩,⟨⟨⟨Z152,Z3955,Z152,Z152⟩,(R Z1313 u58 58),Z2166,(R u57 Z3112 57)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R u96 (R u91 Z1584 91) 96),Z2373,Z3372⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4160,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1809,Z2661,Z3703⟩,⟨(R u21 Z1077 21),Z1957,Z2860,Z3864⟩⟩,⟨⟨⟨Z187,Z3979,Z187,Z187⟩,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z2253,Z3198⟩,⟨⟨Z508,Z4101,Z508,Z508⟩,(R u96 (R u80 Z1648 80) 96),(R Z2430 u112 112),Z3488⟩,⟨Z883,Z1846,(R u37 (R u21 Z2710 21) 37),Z3746⟩,⟨Z1128,(R u101 Z2000 101),Z2898,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
