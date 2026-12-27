import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2626583 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686383) (lf 129757943210180) (lf 1335363)) (node (lf 918828891648401540) (lf 69823216672815) (lf 141303419314385) (lf 1597547)) (node (lf 972861642219094152) (lf 6241755149) (lf 3195163) (lf 972861642219094152)) (node (lf 26940786663461) (lf 15101272217) (lf 3162451) (lf 26940786663461))) (node (node (lf 1409359877) (lf 92484965266054652776169490) (lf 1925227) (lf 16912449571)) (node (lf 936845489248239752) (lf 1630403) (lf 2072701) (lf 15033221216)) (node (lf 120958896734348) (lf 14027448519) (lf 3309863) (lf 120958896734348)) (node (lf 876589) (lf 15101305051) (lf 3309933) (lf 876589))) (node (node (lf 2617319431) (lf 34088551858214) (lf 110016382146554406048989228) (lf 12080037940)) (node (lf 99516071190675) (lf 13893165191) (lf 69827176546366) (lf 1032294)) (node (lf 811043) (lf 53331750395921) (lf 3195197) (lf 811043)) (node (lf 4094009381) (lf 15101321435) (lf 9664118800) (lf 4094009381))) (node (node (lf 40134925950983) (lf 68723570810925) (lf 69826438291503) (lf 15301640246)) (node (lf 1252030384766599174) (lf 1695949) (lf 3350935) (lf 1252030384766599174)) (node (lf 125906229502117) (lf 1080978823360118928) (lf 3162439) (lf 125906229502117)) (node (lf 7449600047) (lf 9445746397716005191888) (lf 123155503644696) (lf 7449600047)))) (node (node (node (lf 286727) (lf 11879686289) (lf 1062977070777794724) (lf 15033172003)) (node (lf 11745239183) (lf 1564847) (lf 1007715) (lf 16912449603)) (node (lf 1269787) (lf 14027432077) (lf 3244321) (lf 1269787)) (node (lf 26391030841380) (lf 6241869851) (lf 3178845) (lf 26391030841380))) (node (node (lf 4630683653) (lf 32988906012708) (lf 1007723) (lf 98967321215016)) (node (lf 5570207763) (lf 11953832472922519257092) (lf 68727664902236) (lf 138553498501216)) (node (lf 104463940632718) (lf 13893165199) (lf 3260715) (lf 104463940632718)) (node (lf 483363) (lf 16980353243) (lf 3244399) (lf 483363))) (node (node (lf 4764917767) (lf 1531963) (lf 132507057823949) (lf 123157382692916)) (node (lf 12147925139) (lf 44535120453641) (lf 17249050849) (lf 16913358972)) (node (lf 29140078370853) (lf 62128917192721) (lf 3326269) (lf 29140078370853)) (node (lf 12685025453) (lf 15101321423) (lf 15771762704) (lf 12685025453))) (node (node (lf 22541666230281) (lf 1548475) (lf 110621361574202983892762670) (lf 16107044918)) (node (lf 1237139) (lf 1695939) (lf 3162383) (lf 1237139)) (node (lf 30239724216359) (lf 14832836757) (lf 3342663) (lf 30239724216359)) (node (lf 16040583343) (lf 1153045214430691536) (lf 15771828248) (lf 16040583343)))) (node (node (node (lf 1335429) (lf 16174686377) (lf 61029808136231) (lf 835619)) (node (lf 1187857) (lf 17181425840) (lf 811059) (lf 15033172040)) (node (lf 1794203) (lf 1695823) (lf 3178789) (lf 1794203)) (node (lf 792726454291169416) (lf 14832853147) (lf 3293535) (lf 792726454291169416))) (node (node (lf 10000343173) (lf 12617949348) (lf 68727060930661) (lf 11274879016)) (node (lf 10403094675) (lf 15369543813) (lf 140754468831452) (lf 15772450916)) (node (lf 122058542596238) (lf 53331750412361) (lf 3211569) (lf 122058542596238)) (node (lf 1433763) (lf 1810637) (lf 3252619) (lf 1433763))) (node (node (lf 13355835527) (lf 8254890043) (lf 139104127590573) (lf 15772057652)) (node (lf 12147957909) (lf 43985364615176) (lf 3187075) (lf 16107159664)) (node (lf 55528088969221) (lf 123709085573265) (lf 3309887) (lf 55528088969221)) (node (lf 3288719399) (lf 53332690051153) (lf 10200834072) (lf 3288719399))) (node (node (lf 92918464454791) (lf 16980091061) (lf 62129856946257) (lf 1597512)) (node (lf 13745439023113) (lf 1053962173398220994) (lf 3227925) (lf 13745439023113)) (node (lf 56627600613383) (lf 14497120404) (lf 3260747) (lf 56627600613383)) (node (lf 62125695688745) (lf 59930162520133) (lf 11274616867) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 60480052314150) (lf 1335403)) (node (lf 792713258540826760) (lf 581699) (lf 8389615675) (lf 1925192)) (node (lf 103364428988556) (lf 6375989319) (lf 3326245) (lf 103364428988556)) (node (lf 1044931881915941000) (lf 68725987057755) (lf 3309923) (lf 1044931881915941000))) (node (node (lf 11074183301) (lf 103366241058964) (lf 68727060930605) (lf 15771959336)) (node (lf 29138736029715) (lf 56629748359175) (lf 1153060608667254972) (lf 876646)) (node (lf 1335331) (lf 53331750395977) (lf 3326257) (lf 1335331)) (node (lf 1417261) (lf 69825498701915) (lf 9663963152) (lf 1417261))) (node (node (lf 13745036271623) (lf 12819341499) (lf 62129856897071) (lf 548918)) (node (lf 1237015) (lf 745551) (lf 3260675) (lf 1237015)) (node (lf 88255274378863047984037892) (lf 132505178579089) (lf 3227973) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 53332622934096) (lf 10200989720) (lf 4228243495))) (node (node (lf 1207006484530044932) (lf 16980091061) (lf 62129789829200) (lf 15302418532)) (node (lf 13745371906056) (lf 7315529805) (lf 3227927) (lf 13745371906056)) (node (lf 88859811084653856798556166) (lf 1777815) (lf 3211601) (lf 88859811084653856798556166)) (node (lf 11215841098488869093392) (lf 59380406698052) (lf 442403) (lf 11215841098488869093392))))) (node (node (node (node (lf 155653) (lf 132503030849681) (lf 129757943210148) (lf 1597603)) (node (lf 1215997189231337478) (lf 1432179320012849198) (lf 9445818464107210014896) (lf 1925315)) (node (lf 118757524684948) (lf 14027432133) (lf 3244315) (lf 118757524684948)) (node (lf 22542605918217) (lf 6376104027) (lf 3227987) (lf 22542605918217))) (node (node (lf 2483101701) (lf 1482805) (lf 893035) (lf 16912769148)) (node (lf 1204243) (lf 1613893) (lf 68727732019293) (lf 15033262176)) (node (lf 10403111055) (lf 14966989007) (lf 3162411) (lf 10403111055)) (node (lf 385059) (lf 139103322218715) (lf 3342701) (lf 385059))) (node (node (lf 4764803079) (lf 34088551858198) (lf 110016824881924623630434348) (lf 12080144436)) (node (lf 10268876947) (lf 113263053914246) (lf 69827176415294) (lf 16107044971)) (node (lf 1351843) (lf 62128917192777) (lf 3244349) (lf 1351843)) (node (lf 3020201997) (lf 15101321435) (lf 9664225296) (lf 3020201997))) (node (node (lf 40133315338245) (lf 1423171021246464044) (lf 110621361578709332567834670) (lf 835638)) (node (lf 10268893331) (lf 1679555) (lf 3178765) (lf 10268893331)) (node (lf 8412490009117514285188) (lf 6107586579) (lf 3211591) (lf 8412490009117514285188)) (node (lf 4058562945784431820814) (lf 1013431976714764496) (lf 125354526933016) (lf 4058562945784431820814)))) (node (node (node (lf 548871) (lf 16174686381) (lf 61029808365639) (lf 15033720928)) (node (lf 13892722831) (lf 12752224432) (lf 1007699) (lf 16913031292)) (node (lf 155037179535378) (lf 14832738501) (lf 3277089) (lf 155037179535378)) (node (lf 22542538801160) (lf 6376087635) (lf 3277149) (lf 22542538801160))) (node (node (lf 4630814725) (lf 32988906012692) (lf 1941739) (lf 11274731560)) (node (lf 5570224147) (lf 11953940561512599404548) (lf 68727664902204) (lf 15033417824)) (node (lf 122056126677134) (lf 16040845519) (lf 3309867) (lf 122056126677134)) (node (lf 876603) (lf 15101305037) (lf 3285391) (lf 876603))) (node (node (lf 4765048839) (lf 4228358203) (lf 132507057823917) (lf 125356405981236)) (node (lf 1253525) (lf 43985364631620) (lf 17248952545) (lf 1032299)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 3211583) (lf 55528357437477)) (node (lf 11611185293) (lf 1827035) (lf 131951059927056) (lf 11611185293))) (node (node (lf 40133852274697) (lf 16980091067) (lf 131957436268718) (lf 16912449590)) (node (lf 1237127) (lf 1925327) (lf 3211535) (lf 1237127)) (node (lf 56628003282983) (lf 14564237461) (lf 3162443) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 6913040483) (lf 131951596797976) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 132503030800529) (lf 60480052543558) (lf 1335398)) (node (lf 44533509529617) (lf 17181409456) (lf 67076786634802) (lf 15301640264)) (node (lf 12684845197) (lf 5436465223) (lf 3195173) (lf 12684845197)) (node (lf 1044931881915957412) (lf 14967070875) (lf 3318163) (lf 1044931881915957412))) (node (node (lf 13221568645) (lf 12617949332) (lf 62129722662989) (lf 123156577386536)) (node (lf 10403111059) (lf 1026932878448541828) (lf 140754468831420) (lf 131956697071716)) (node (lf 53328528744465) (lf 62127843434569) (lf 3244337) (lf 53328528744465)) (node (lf 1925295) (lf 2072797) (lf 3187075) (lf 1925295))) (node (node (lf 13355901063) (lf 4228341811) (lf 1957999) (lf 131953475846196)) (node (lf 1220741) (lf 630851) (lf 3195139) (lf 16912466044)) (node (lf 55528894341157) (lf 132505178595473) (lf 3350935) (lf 55528894341157)) (node (lf 4228259887) (lf 53332690051105) (lf 10939990040) (lf 4228259887))) (node (node (lf 92918464454789) (lf 1548461) (lf 62129856946225) (lf 15033172035)) (node (lf 18143619768329) (lf 1679437) (lf 3277077) (lf 18143619768329)) (node (lf 56628540203047) (lf 14765555860) (lf 3293515) (lf 56628540203047)) (node (lf 26941055115281) (lf 59930162520101) (lf 11275624488) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 132506789388457) (lf 1925283)) (node (lf 936828446616682632) (lf 680003) (lf 8523833435) (lf 16107044936)) (node (lf 120956615032972) (lf 7449731143) (lf 3162407) (lf 120956615032972)) (node (lf 385069) (lf 68725987057741) (lf 3178861) (lf 385069))) (node (node (lf 13221666949) (lf 34638307680279) (lf 62129722466349) (lf 131952670539816)) (node (lf 29138736029701) (lf 12027628456416746422278) (lf 69827243532351) (lf 1925222)) (node (lf 303139) (lf 62127843418185) (lf 3162419) (lf 303139)) (node (lf 3288703013) (lf 69825498701903) (lf 10939924496) (lf 3288703013))) (node (node (lf 40133315338247) (lf 104466222637210) (lf 69826572574799) (lf 1597494)) (node (lf 30238247673875) (lf 745539) (lf 3293443) (lf 30238247673875)) (node (lf 99517413531813) (lf 132506252353681) (lf 3260741) (lf 99517413531813)) (node (lf 3154436111) (lf 53332622934048) (lf 10201096216) (lf 3154436111))) (node (node (lf 9731940485) (lf 16980091053) (lf 62129789829168) (lf 1597542)) (node (lf 17593863946248) (lf 6241755205) (lf 3277079) (lf 17593863946248)) (node (lf 88859811120685952352403462) (lf 122060287819926) (lf 3244369) (lf 88859811120685952352403462)) (node (lf 11216124826914795126800) (lf 59380406698020) (lf 1335350) (lf 11216124826914795126800))))) (node (node (node (node (lf 286725) (lf 11879686313) (lf 127558718357668) (lf 589859)) (node (lf 1216014783430647814) (lf 1432213954964701230) (lf 8892402629997261095088) (lf 16107044931)) (node (lf 118757524684936) (lf 14832771277) (lf 3178785) (lf 118757524684936)) (node (lf 26940786663433) (lf 6241869907) (lf 3277139) (lf 26940786663433))) (node (node (lf 4630585349) (lf 33538661834789) (lf 909419) (lf 1032227)) (node (lf 1543675923) (lf 55530505183301) (lf 68727732019261) (lf 15772418144)) (node (lf 12819062927) (lf 14027448463) (lf 3195179) (lf 12819062927)) (node (lf 483375) (lf 15101305051) (lf 3162479) (lf 483375))) (node (node (lf 1543626759) (lf 30239925518358) (lf 110016824868412175078228012) (lf 13087703092)) (node (lf 12147925139) (lf 44535120453701) (lf 69826371108926) (lf 16108052592)) (node (lf 1368227) (lf 53331750363153) (lf 3277117) (lf 1368227)) (node (lf 7315234853) (lf 15101321423) (lf 13087408144) (lf 7315234853))) (node (node (lf 22541666164741) (lf 1423205656064114732) (lf 110620845065368920025317422) (lf 876598)) (node (lf 1253527) (lf 1794253) (lf 3195149) (lf 1253527)) (node (lf 8412526037914533249156) (lf 1522266157645053970) (lf 3227975) (lf 8412526037914533249156)) (node (lf 11879702695) (lf 1153045214564942040) (lf 10201382936) (lf 11879702695)))) (node (node (node (lf 286739) (lf 132503030833297) (lf 61029808365607) (lf 15301640227)) (node (lf 11745222791) (lf 17181425852) (lf 1007667) (lf 1032259)) (node (lf 1269907) (lf 15906480325) (lf 3293473) (lf 1269907)) (node (lf 26391030841352) (lf 4501428942933745877018) (lf 3162463) (lf 26391030841352))) (node (node (lf 2508919334607006007301) (lf 29140413874196) (lf 1958123) (lf 11274838056)) (node (lf 3025491222364862709779) (lf 15369609413) (lf 68727664771132) (lf 15301656676)) (node (lf 122058542629014) (lf 8781650092566125265038) (lf 3326251) (lf 122058542629014)) (node (lf 10994736881380318609442) (lf 16980386013) (lf 3309935) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 4094124083) (lf 139104396091597) (lf 12080431156)) (node (lf 99516071190661) (lf 40136872591368) (lf 141304157569248) (lf 1925246)) (node (lf 29139809902597) (lf 101553901283135817486237712) (lf 3244351) (lf 29139809902597)) (node (lf 8707709976289488437388) (lf 1827023) (lf 138548129792016) (lf 8707709976289488437388))) (node (node (lf 40134926016521) (lf 12685058221) (lf 131407344681134) (lf 1032246)) (node (lf 1253401) (lf 1794243) (lf 3178773) (lf 1253401)) (node (lf 30239321546759) (lf 14765719748) (lf 3195211) (lf 30239321546759)) (node (lf 1450033) (lf 106993846205060452603936802) (lf 138548666662936) (lf 1450033)))) (node (node (node (lf 1335431) (lf 16174686353) (lf 60480052543526) (lf 876579)) (node (lf 2951623176328392572936) (lf 1597507) (lf 8523849851) (lf 835656)) (node (lf 14832328845) (lf 6376005711) (lf 3227941) (lf 14832328845)) (node (lf 8560081976655523119240) (lf 122060556427418) (lf 3162467) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 12148048020) (lf 62129722662957) (lf 11275124776)) (node (lf 84672462880915) (lf 1630279) (lf 140754468700348) (lf 138553766936676)) (node (lf 158331889188880) (lf 62128917192783) (lf 3260721) (lf 158331889188880)) (node (lf 1925307) (lf 16980353229) (lf 3219847) (lf 1925307))) (node (node (lf 7305658333200028598407) (lf 8254906427) (lf 69826572574823) (lf 138550545711156)) (node (lf 1482901) (lf 745549) (lf 3227907) (lf 1482901)) (node (lf 55528894275589) (lf 132506252353741) (lf 3178821) (lf 55528894275589)) (node (lf 3288719375) (lf 53332689952801) (lf 92369177608216) (lf 3288719375))) (node (node (lf 756688309476966532) (lf 2072765) (lf 62129856716849) (lf 15033983072)) (node (lf 18143619751945) (lf 5436448837) (lf 3162391) (lf 18143619751945)) (node (lf 56628540137479) (lf 120960776175764) (lf 3342667) (lf 56628540137479)) (node (lf 62125695672361) (lf 55531981545509) (lf 12080021539) (lf 62125695672361)))) (node (node (node (lf 873787397950718084) (lf 3959873587) (lf 15638233256) (lf 16107044899)) (node (lf 936845489248256140) (lf 811075) (lf 8523833403) (lf 16912449608)) (node (lf 120958896783508) (lf 7449862223) (lf 3211559) (lf 120958896783508)) (node (lf 368675) (lf 1567305453124927564) (lf 3195245) (lf 368675))) (node (node (lf 13221798021) (lf 30239992635415) (lf 68726792429645) (lf 138549740404776)) (node (lf 1243006692703223812) (lf 12027736542807803314182) (lf 69826438225983) (lf 16107044966)) (node (lf 319523) (lf 44535388905489) (lf 3195187) (lf 319523)) (node (lf 4094042157) (lf 1576312652513886286) (lf 92368640737296) (lf 4094042157))) (node (node (lf 22541666164743) (lf 1548349) (lf 69826572574767) (lf 589878)) (node (lf 30238247673863) (lf 876635) (lf 3318163) (lf 30238247673863)) (node (lf 99517145063557) (lf 1080987069898670284) (lf 3293509) (lf 99517145063557)) (node (lf 7449468967) (lf 53332622835744) (lf 13087473688) (lf 7449468967))) (node (node (lf 11611021453) (lf 1564735) (lf 62129789599792) (lf 876611)) (node (lf 17593863929864) (lf 7315497029) (lf 3293463) (lf 17593863929864)) (node (lf 96218610196615) (lf 1843417) (lf 3293521) (lf 96218610196615)) (node (lf 11879702697) (lf 55531914428452) (lf 548899) (lf 11879702697))))) (node (node (node (node (lf 155655) (lf 97318390276241) (lf 129757741613220) (lf 1335368)) (node (lf 9731956871) (lf 1564859) (lf 9445818464107209818288) (lf 16107724912)) (node (lf 118757524668552) (lf 15906513101) (lf 3211553) (lf 118757524668552)) (node (lf 26940786647049) (lf 8255152219) (lf 3342675) (lf 26940786647049))) (node (node (lf 2483200005) (lf 33538661720085) (lf 876643) (lf 1335422)) (node (lf 1812111379) (lf 55530236715013) (lf 68726792364093) (lf 131956428636256)) (node (lf 14966841499) (lf 16040714439) (lf 3244331) (lf 14966841499)) (node (lf 876591) (lf 1810651) (lf 3211631) (lf 876591))) (node (node (lf 2617434119) (lf 34088551759894) (lf 139104396091621) (lf 12080185396)) (node (lf 1220755) (lf 40136939708425) (lf 17249050865) (lf 16912449643)) (node (lf 1351717) (lf 62127843385361) (lf 3309885) (lf 1351717)) (node (lf 7315365933) (lf 1843423) (lf 9664266256) (lf 7315365933))) (node (node (lf 40133852209157) (lf 12685107381) (lf 110621361578709332567638062) (lf 1925174)) (node (lf 10268893319) (lf 1925325) (lf 3260685) (lf 10268893319)) (node (lf 1368103) (lf 14832836805) (lf 3293511) (lf 1368103)) (node (lf 12819243183) (lf 1153045214564909264) (lf 10201423896) (lf 12819243183)))) (node (node (node (lf 9518817198302440767492) (lf 11879653521) (lf 56631493189671) (lf 15302156388)) (node (lf 13892706439) (lf 140750240579760) (lf 811091) (lf 1597566)) (node (lf 1532059) (lf 13758931085) (lf 3326241) (lf 1532059)) (node (lf 26391030824968) (lf 14967087323) (lf 3211615) (lf 26391030824968))) (node (node (lf 9463472261) (lf 32988905898004) (lf 1941613) (lf 13087604776)) (node (lf 10134659219) (lf 13758931077) (lf 68726725247036) (lf 15301697636)) (node (lf 122058542629006) (lf 1712209) (lf 3178801) (lf 122058542629006)) (node (lf 1433773) (lf 1843421) (lf 3342703) (lf 1433773))) (node (node (lf 13355786375) (lf 4094124059) (lf 139104396091565) (lf 12080472116)) (node (lf 10268876933) (lf 43985364631560) (lf 3162371) (lf 138554572243056)) (node (lf 55528894308389) (lf 132506252353743) (lf 3277119) (lf 55528894308389)) (node (lf 1433647) (lf 1843297) (lf 9664708624) (lf 1433647))) (node (node (lf 40134926082057) (lf 1548469) (lf 1974385) (lf 589891)) (node (lf 18143619768341) (lf 1925339) (lf 3195157) (lf 18143619768341)) (node (lf 56628540153895) (lf 14765719700) (lf 3244363) (lf 56628540153895)) (node (lf 26941189333009) (lf 1876069) (lf 10201579544) (lf 26941189333009)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 56631426072614) (lf 1925155)) (node (lf 2951695242168969035784) (lf 565315) (lf 8389615707) (lf 876616)) (node (lf 14832279693) (lf 7449747535) (lf 3309861) (lf 14832279693)) (node (lf 1044931881915957384) (lf 1810525) (lf 3228003) (lf 1044931881915957384))) (node (node (lf 13221601413) (lf 103366241058964) (lf 68727060930637) (lf 11275165736)) (node (lf 1220629) (lf 56630151028807) (lf 139104060407996) (lf 15301853284)) (node (lf 158336117121040) (lf 53331750412305) (lf 3309873) (lf 158336117121040)) (node (lf 1053944579064430754) (lf 1826911) (lf 83572547584016) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 62129856897103) (lf 12080627764)) (node (lf 12147925125) (lf 647235) (lf 3252619) (lf 12147925125)) (node (lf 88253503491431971867082756) (lf 123709085556881) (lf 3195205) (lf 88253503491431971867082756)) (node (lf 7449485359) (lf 53332555735073) (lf 98966247473176) (lf 7449485359))) (node (node (lf 1207006484530069517) (lf 12685058221) (lf 62129722499121) (lf 15301640259)) (node (lf 17593863946260) (lf 6241787981) (lf 3211543) (lf 17593863946260)) (node (lf 88858040197222780681601030) (lf 14564253847) (lf 3178833) (lf 88858040197222780681601030)) (node (lf 62125695639569) (lf 59930162274341) (lf 12080930868) (lf 62125695639569)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 16108036264) (lf 16107462768)) (node (lf 936845489248256136) (lf 1614019) (lf 8255135803) (lf 1032264)) (node (lf 120958896783500) (lf 4058707078566841466894) (lf 3227943) (lf 120958896783500)) (node (lf 483373) (lf 1567320846287716428) (lf 3244397) (lf 483373))) (node (node (lf 1105927) (lf 34638307581975) (lf 68726792429613) (lf 11275321384)) (node (lf 1243022085866012676) (lf 12027736546106338197510) (lf 69827176546398) (lf 16912449638)) (node (lf 417827) (lf 62128917192781) (lf 3178813) (lf 417827)) (node (lf 7315267629) (lf 1576329145188302926) (lf 98965710602256) (lf 7315267629))) (node (node (lf 40133852209159) (lf 68723570860085) (lf 69826438291535) (lf 15033172022)) (node (lf 1252013892092182534) (lf 12175328519692063703106) (lf 3326211) (lf 1252013892092182534)) (node (lf 125906229469349) (lf 1008921229322190992) (lf 3342661) (lf 125906229469349)) (node (lf 4228243471) (lf 53332488618016) (lf 10201137176) (lf 4228243471))) (node (node (lf 13758505101) (lf 69823216705591) (lf 62129655382064) (lf 1925187)) (node (lf 84122707067016) (lf 7315628109) (lf 3326231) (lf 84122707067016)) (node (lf 1384489) (lf 1777817) (lf 3342673) (lf 1384489)) (node (lf 11879702673) (lf 59380406452260) (lf 1597475) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a36ac3b3096d 0x122c26146d7892a 0x20618780808db3 0x1b6e20b84910489) (w 0x6b414081690481 0x135c288852702b2 0x3c26784d509a2 0x1b7e22a84c08dbb)) (q (w 0x90a370c06b01f5 0xf0c17846e3891a 0x85c12146e58792 0xa1c14481b68dcf) (w 0x1bae1f584128dd3 0x6da376c5b50ad9 0x50c0ad815f0d62 0x14062da85008ddf))) (q (q (w 0x6da378c4f701bd 0x76c1204205840a 0x85c11641db83be 0x1bce22384b883bf) (w 0x15ca26ec4dd09f9 0x6b416f852b0b26 0x6b4270852c89fb 0x1bd606581008a5b)) (q (w 0x13e237bc49107f9 0xecc1b744f98b62 0x13fe27084fe8df3 0xed61da844d0971) (w 0x12e2226c10d0039 0xf1c1bd46fb885e 0x1bfe24d84c28dfb 0x1312295c52b0359)))) (q (q (q (w 0x444095470188aa 0x1c1613a82928e07 0x12b2383c2170455 0x53c1144709892a) (w 0x1c3624684ac8e17 0xdb2387c34307b9 0x85c1204711872e 0x1c5606c81308e27)) (q (w 0x13522dbc06d0b6d 0x3c29387178b62 0x1c6e1cb83728e33 0xb7c00787170add) (w 0x1c76015818a8e2f 0xfea38fc2170451 0xea41ca47218912 0x9ec0db43a98222))) (q (q (w 0x53c1fe426b84d6 0x137e27084de8e47 0xb3a270c34307bd 0x1c9e03787258686) (w 0x912394c06f059d 0x10e4255472b842e 0xa4413986e88e5b 0xd241ee472f8526)) (q (w 0x135c26a800e8e63 0x1a4c218869a89ab 0x1cce03782cc89af 0x12a239ac52d0b5d) (w 0x43c08f473785fa 0x1c6638c81ac8e73 0x6b239dc3430595 0x124412045278a4e))))) (q (q (q (q (w 0x1cfe24483f88e7b 0x6da2b7c56f05bd 0xe5213bc27704ce 0x1ac2de47418222) (w 0x133c007474380de 0x97414544cf89a2 0x1d1606e80fa89a3 0x3f23a3c11105e1)) (q (w 0xe5c1b747498176 0x9bc145474b816e 0x1d3e03780fa8e9b 0x4723a8c14f0315) (w 0x1f404e4753821a 0x1c36386822a8eab 0x48408e807b0899 0xf721b3c36b06ce))) (q (q (w 0xac41ba436b868a 0x1d5e03780fc889b 0x1d423acc0b706e5 0x44408e475180de) (w 0x1d7621884a88eb7 0x1d7e21c82610955 0x1d8606c805701fd 0xefc16f86ed0b1d)) (q (w 0x4b419487468ddb 0x1b9615086e50262 0xfea3a3c06f0319 0x1d9611687638922) (w 0xa4414681ff04ed 0x1da622a84be8ecf 0x1dae03780690b8d 0x1db61348273036d)))) (q (q (q (w 0x10523b7c2a3080d 0x16d42ab477187d6 0x13f23b9c5790aaf 0x10523bac45f08c2) (w 0x1224209477788aa 0x1dee24a84be8ef3 0xf9a3bec3c707cd 0xf921f3c34f078a)) (q (w 0x10c4255477f874a 0x41401881028f03 0x1e1601983708f07 0xa423c3c34705a1) (w 0x9b413b86e903ca 0xa4c10486e883cb 0x2240f54789851a 0x9dc0f286e903fe))) (q (q (w 0x96a0f2c78904da 0x3441b841eb821e 0x9b622a877a84b7 0x3a3c5c2a305a1) (w 0x125425444df89be 0x1e3e03682d08f1b 0x11ea3c8c087013d 0xfac20b479388aa)) (q (w 0x12de21784b68f2b 0x13023cbc3ad06dd 0x72c0b14799892a 0xdc0404163806a) (w 0x58e0a181628103 0x11aa0e5c42d08d9 0xa84161446b885a 0xace14f82b28587)))))) (q (q (q (q (q (w 0x96a0b2c14302c9 0x108c222425b86fe 0x110e2118442888b 0x5da220c4230881) (w 0x4f40bd4177827a 0x5e609e817882f7 0xd92110c13f0441 0xa5c15543658536)) (q (w 0xaee14c82ba8557 0xafa15ec2990579 0x4ec0ab42bf8532 0x119e212846682af) (w 0x11a2154c2970551 0x10942314469884a 0x1196212846488c7 0x5621f6c42707d9))) (q (q (w 0x10943ba41598276 0xd9e14f836688db 0x3a36ec13b0db9 0x134c00744db89b6) (w 0x3e26c800e89a7 0x6b226cc5230359 0x14a40d645238a4a 0x149629e8220835b)) (q (w 0xb7a110c53b0441 0x15b416f45298ad6 0x14f62b882de8a77 0xb7a2b5c57305bd) (w 0x160c1b242df8aea 0x15c62c283648adb 0xd922b9c58706c9 0x165c1f643658b02)))) (q (q (q (w 0x16062cc83ec8aeb 0x13a21f6c59507d9 0x16cc27a44e98b66 0x146e2d9851a89eb) (w 0x16322b0c5b30ac1 0x16cc2d245838b66 0x13662d984d88b0b 0x14a2110c5b30441)) (q (w 0x16cc1b245298b66 0xfb62d983ec86cb 0x13ba272c5b509c9 0x16d428944ef8b6a) (w 0x15062da85408a27 0x134a2c3c5b50b39 0x16d429144d38b6a 0x14962da85248a47))) (q (q (w 0x13c229dc5b50a75 0x16c428a44f18b62 0x147e2d8851e8a2b 0x15922acc5b10ab1) (w 0x16c42b645658b62 0x15d62d885748adb 0x139a2adc5ab0ab5 0x16ac29a44e78b56)) (q (w 0x3e2d5800e8a6b 0x14f20d6c5ab0359 0x164c286453d8b56 0x15762c9855c8a1b) (w 0x15f22b3c5930acd 0x164c2c8457d8b26 0x136e2c984da8b1b 0x14622b5c5930ad5))))) (q (q (q (q (w 0x154c2a445198aa6 0x143e2a9850e8a93 0x7229cc5530a71 0xba400e45538d06) (w 0xa7e14f801c85d3 0x722c8c5ff0039 0xa5400e45938d02 0xa86150801c852b)) (q (w 0x72171c2e30039 0x18bc00e42ed85da 0x165e33c801c8b2b 0x722ccc6710039) (w 0x1a3c00e459d8d16 0x16ae343801c8b4b 0x722d8c65b0039 0x177400e45b38cf6))) (q (q (w 0x177633a801c8b6b 0x722ffc6450039 0x6c178401d8b8a 0x171630182f08037) (w 0xbc2009c01305e1 0x186c2e24017802e 0x154e30d855285e3 0x164a2c8c1390b21)) (q (w 0x180414a45938c32 0x16060a08580852b 0x15d21f6c14107d9 0x17cc2ca45758282) (w 0x165e30785968b2b 0x16722e2c6070b31 0x189c2d2459d8c46 0x16ae30f85aa8b4b)))) (q (q (q (w 0x16ca2d8c5fb0b61 0x174c2da45b38c26 0x177630585dc8b6b 0x722ffc5f70bfd) (w 0x53c3b2401d8b76 0x180e21784068b77 0x1c6230dc14f07fd 0x8ac0a6821b0432)) (q (w 0xa8c1b8462f845e 0x30c06785948c8b 0x6fc17e84fc8cb7 0x19c61fd83fd0846) (w 0x19d632984550c99 0xdca33cc15d0469 0x1234385467b8546 0x155415446818f02))) (q (q (w 0xfec1fc852902a2 0x8e40b181208d07 0xfec24484a882c7 0x1a2e3b182428d0f) (w 0xff2347c34305a1 0x5c438c4763828e 0x7fc0db476582d6 0x36c26a42098412)) (q (w 0x1e6e13e828a8eeb 0x10523cec32f0139 0x1e7e1f5845502de 0x9fc0c4814b0a55) (w 0x1bfa3d0c281047e 0xcfc16f46ff8772 0x10cc23c47a3866a 0x1e9e0b787708f4b))))))) (q (q (q (q (q (q (w 0x1ea607d823f0319 0x12d23d5c0db0e2d 0x11ea3d6c3d9072e 0x6223d7c423084a) (w 0xea23d8c13d0276 0x3a405a43a98796 0x316062810d0f67 0x17406d84db0f41)) (q (w 0x1e863d480f700ca 0x1ed6070800f09f5 0x11162b585a10889 0x1ede032805d09bd) (w 0x137c10e80db0485 0x52c0b681690a5a 0x1ee60c7818d02a2 0x1eee06d821f0485))) (q (q (w 0x1ede3dd87b70f71 0x58a3dcc3f50925 0x1ef61d9816381aa 0x54415447bf82fe) (w 0xe7a3e0c3f907f6 0xe0c3e1c5290b12 0x1f1e1d984b48f8b 0x32606480d70529)) (q (w 0x63c06bc3f708fd 0x1f26037834305a2 0x11e23dfc2790f7d 0x123412044b7896e) (w 0x914079818a8f97 0x1f3609e813f0276 0x1b3400980170b49 0x21c03e80988f9f)))) (q (q (q (w 0x108c21284788fa3 0x5041fd860c8fa7 0x3743ba47d58276 0x3e23ebc2450eeb) (w 0x1f5c11d821f017e 0x8ee278818b02a2 0xf7c15180b70e35 0x1bc1a182d101fa)) (q (w 0x1f6622a84788faf 0x1a243edc43107f1 0x1f7614b829d0cee 0x108c21484ab0d8d) (w 0x1f8624a87808fbf 0x13643f1c53f04c5 0x14b43d147e584a2 0x12a41ef849704a2))) (q (q (w 0x8ec12047e7895e 0xfec0c381810a4e 0x1fa624684890932 0x92c14281ad0a9d) (w 0x11f418e83dc8a9f 0x1fae3d787a305be 0x1a0e24484970d05 0x1ad4369879f0d7d)) (q (w 0x2dc1b7479f8cd6 0x12a421487e48fdb 0xb4432e47e5895e 0xdcc15183ff030e) (w 0xa3a3f7c43101aa 0xdc15947f184fa 0x1fce0908373061e 0x1fde12e87f581aa))))) (q (q (q (q (w 0x10943f487f98f02 0xe5c1eb87ef08f2 0x7d421887d50fca 0x1e7c11187dd03e2) (w 0x1fee21484a88fdf 0x1a0c3fc47e78fce 0x1ff619a84310ff3 0x1fde3fe87f70fbd)) (q (w 0x11e4212831d0ff1 0x1f9c1cb839b07ba 0x7c40fa84310faa 0x1f9c1cb839b0fee) (w 0x10c43ea87ef0fae 0x1e7c0fa81f10fba 0x12b424b86ec8faf 0x92c26047e78e12))) (q (q (w 0x1fbe2b586ed0a56 0x12943f783b90d6d 0x135c39383190fce 0x10dc23b847307b2) (w 0x7c423782230fca 0x135e30686af03ea 0x9bc26b83970fe9 0x1efc3ee879f0fae)) (q (w 0x1ad43e4869c89af 0xffc03282a88f3f 0x92c36b47d7831e 0x98a234c4690a5a) (w 0x1f5c0a58469034a 0x15542d387c107d6 0x1fac294853b0a92 0x12a41cc83d707a2)))) (q (q (q (w 0xcd419f86830f02 0x10c43e4847f08f6 0x124a19ac7af0f62 0x14ac2b88469843a) (w 0x14f42b587bb0b02 0x115422e83b9097a 0xc743f384a50d6e 0x11f41ec84370872)) (q (w 0x129633087af08fe 0x12922a4c3cd06f5 0x1a4c3fa8343072e 0x126425644a584de) (w 0x1e7c19a84a48b03 0x1f7411184d70f62 0x75c26043358f7e 0x1f342fc44a583a6))) (q (q (w 0x74c0eb84c489af 0x6840d381fa8d07 0x3ec023818a8343 0x161c298479f80ba) (w 0xbe43dfc1fb0886 0x166c22147c9837e 0x6fc17c87d78a52 0x1940c547dd8846)) (q (w 0x1f5e21187d68fd7 0xa3a3fbc4c70f8d 0x1ef23fcc44f0dd2 0xad416747bd84e2) (w 0xecc13c87f48ffb 0x20060df87d68fff 0x74c0e887cb0949 0xfac02582be8f97)))))) (q (q (q (q (q (w 0x67c0dd86710316 0x14c42b187cb03f6 0x200e18c83b90a76 0xf5416882cf054a) (w 0x201e23284be900b 0x19c4404c48907d6 0x169c0fd819f0376 0x14ba338c53b0a62)) (q (w 0xffa405c1fb09b2 0x29c269880d8052 0x119407c838d0b4e 0x5bc0b6823f091e) (w 0x202c0dd818b07f6 0x126c37f84bf04fe 0xce419887c90ce2 0x1b4c3e5880507b2))) (q (q (w 0x1a2434e806f0cd6 0x4cc3ff86c70c42 0x113c25940a7866a 0x19a4263828f0dd2) (w 0x15da1c6c6670bf6 0x1b0c342834d0a52 0x1ffe13f82408ce3 0x12440dd81811016)) (q (w 0x201617a83f907fe 0x1f02338c6c30ce2 0x15e42ab853b053a 0x604120480f869a) (w 0x20461fc83ff0922 0x203c2bf85390341 0x9f440882f5069a 0x1f5433884c7051e)))) (q (q (q (w 0x7b41c687cb0f92 0x2016402880e8ce3 0x110a338c2710ce1 0x8743ff4811837e) (w 0xff426c81810fff 0x17f414b829d0b36 0x1f5e21187d70886 0xa415484df0abd)) (q (w 0x54438b4813852e 0xfe41ff8427053a 0x3743eb87d51026 0x2fa38bc3b9014a) (w 0x1f023ebc4cf09da 0x161c408880f084e 0x203e1a685790aae 0x205607d81850489))) (q (q (w 0xffc40bc02901f9 0x374269815100ca 0x1f04248881501b6 0x155c2c388110faa) (w 0xd34407857905b6 0x134c2c783be85b7 0xe36138838c9033 0x6ec267852f03f5)) (q (w 0xfe41fd8297054e 0x137c15387329037 0x109c14e82df1006 0x3ec05280dd1036) (w 0xc54407806f01fa 0x200e3e587c90772 0x1f5440183390ce1 0x7b41c687cb0f92))))) (q (q (q (q (w 0x1972338c3b9062a 0xd0407e80fb0e2e 0x1a41a281f303de 0x137a0f7c3150ce2) (w 0x168c346818b02a2 0x1f2422181a303a2 0xa5c3994671837e 0x51c11b480f8532)) (q (w 0x1f5a40ec3fb1037 0x137c2b4481f854e 0xffc3998151057e 0x203c40e83eb103e) (w 0x29406e86710faa 0x1bc07e80fb016e 0x9c418a822305b6 0xb6c19c869e85b7))) (q (q (w 0xd1434f42db8cda 0xf7c0f782db0ce3 0x109c1fd41ef87b6 0x207615384d285b7) (w 0x7be053833503dd 0xd0407e871701f5 0xc54402806903e6 0xce440143418772)) (q (w 0x19ac3e58341068a 0xee43ee86210d8e 0x13021a0c689062a 0xd04369471788ca) (w 0x29c1ef83db03de 0x14e416f40a7866a 0x108c21e81fb03df 0xeec25484a5037a)))) (q (q (q (w 0xd0624a87090772 0x1f760e981d1048d 0xa74405824d0925 0x6f414d85fd0cfa) (w 0x12543848341094a 0x37401684d48683 0xfc41f980f301de 0x1394249824300ee)) (q (w 0x1eec2988533049a 0x6fc2a781fb1016 0x3c0a8818a8cfb 0x91c2a280f301ba) (w 0x74c0e882630f76 0x125c1c5867d034a 0x6fc21e86ed0fce 0x74c12048038f9a))) (q (q (w 0x12343f48181100b 0x12bc2548687037a 0x153c3dd83648fd3 0x14bc24c84ad0cfa) (w 0x10f40df81fb1016 0x98c26a8542903f 0x12340c584ad02a2 0x91c12080f301ba)) (q (w 0x74c0e887bb1043 0x200c16c881f034a 0x1fa63e687e9037e 0x1fa23fdc4230ff5) (w 0x4cc1a0866d0d1a 0x2fa3f4c7fb0446 0x13b427d80e10002 0x196405285290a7a)))))))) (q (q (q (q (q (q (q (w 0xd0403480fd01f6 0xf7c18a87fb0446 0x1254254843d0772 0x11941f584929007) (w 0x16b427e87ef043a 0x4ec0c547ef8ad6 0x15c43f74823827a 0x206c1fe47ef8a7a)) (q (w 0x208c40987ef053a 0x3ec05b80a501ba 0xd04034834501fa 0x9740de843d1006) (w 0x1c241dc84a9094a 0xc543fd8335092a 0x6f4257434187be 0x1e9c15f47ef887e))) (q (q (w 0x415380e10e66 0x3f407d80a5017e 0x119c21e834d00de 0x15842c2857d0952) (w 0x14dc24c84ef09ea 0x7ec40585310a5e 0xf7c18a87ef0ff6 0x15e4292849288cf)) (q (w 0x1ed40248733069a 0x2940a883f707e6 0x88c07e80fb0316 0x14962a0826289df) (w 0x200e037834d0af2 0x15a41a682bf0e65 0x1e9c26a84df0af6 0x36c0a883f701ba)))) (q (q (q (w 0x200c07d818b09de 0x1f9c24b838b0952 0xc543fd82230dda 0x12a2277c3df0d1a) (w 0x15ee21e82f50e7e 0x6940eb81d109dd 0x15ec3f7822308ce 0x14da233c7e907be)) (q (w 0x1bc15484ef8aba 0x68c41183fd03f6 0x119c002813b0282 0x1fa41ef857b0fde) (w 0x1bb63b9834c88cf 0x119a3b9c3f30925 0x1fa41ef83410ce2 0x202a1a0c0a7066a))) (q (q (w 0x1b5c341824b09ae 0xb6440f44678e12 0x14dc2be834d05ae 0x1fbc3fd81fb0fca) (w 0x1eec346882085af 0x1fbc0d281d303a2 0x5b440e83fc89af 0x123c1b182410302)) (q (w 0x12b433e853b0a9e 0x126410e8331101e 0x1f9440582d70a62 0x1fbc3fd84d703f6) (w 0x19b43e6857b0266 0xf6c1ec813308ce 0x29c3fd87ef0682 0x105a053c3350446))))) (q (q (q (q (w 0x7443b842d78092 0xfac1fd434183ae 0xc6418e841289af 0x3f403782a8863b) (w 0x15f626f87d70abe 0x137a338c065102d 0x54407e80fb014a 0x11c16b467d830e)) (q (w 0x9bc3e386d285af 0x6ec142868a8f4f 0x14cc0fd819f037e 0xfea2a6c7dd0a9a) (w 0x1f740c384910f92 0xaa2345c0fb102a 0xbe440847e785ea 0x157c3f383ff0fd3))) (q (q (w 0x1fbe26a84df0b3e 0x68e0d187c90fa9 0x2032401c3eb07f1 0x19f43f5480d82a2) (w 0x1fae2cd85a3099e 0x204633584c70cd1 0x205e17d82ff07fd 0x1a1240dc2830981)) (q (w 0xd9240ec689098e 0x1efa40fc3850152 0x155c15447bf837e 0x209619a88109043) (w 0x209e06e80db09a5 0x5440fd80fb0a62 0x20a609d81bb030e 0x109c33887ab1029)))) (q (q (q (w 0x1f541fd83ff0922 0x1eae3cf88171002 0x21404a830100f1 0x134c26784eb09c6) (w 0x20a407d80dd01b6 0x4ec0dd818702a2 0xf441c183bb0f56 0x8ec123408587a6)) (q (w 0x7ec2998181030e 0x7ec29888270376 0xb3a11dc1bb02a2 0x155c2b382a9057e) (w 0xc0623285a70b5a 0xb3c2c5855b0551 0xc0416c831b073e 0x6140b680f9101a))) (q (q (w 0x8fc0c54301848a 0x130c25f830101e6 0xfec1ff84910912 0x8ec40b87bf09ae) (w 0x1f2c09983d70f9a 0x16a418b84648477 0x122433884d5097e 0xfec1ff879f01b6)) (q (w 0x68c414868b09ae 0x1f020d1c7cb0f92 0x157c2d787e91012 0xbdc0c0867d0fd6) (w 0x1eac11f86fe8603 0x36c180c3010316 0xcdc07d882301ba 0xf740d18069068a)))))) (q (q (q (q (q (w 0x20943e580850476 0x29c19a8223103a 0xa3613e828c873f 0x8ec33582710f59) (w 0xf5c1cf83350446 0xfe211dc0a707a6 0xa5c14e82d30f7e 0x4cc1e986830476)) (q (w 0x12e211dc0a7066a 0x17ec33482710ff2 0xe5c0f6866b0cce 0x138c3e5808489c7) (w 0x138e13884b4810b 0xf741cb81a30cd6 0x19ac13882368347 0x13ae03480fd016e))) (q (q (w 0x3822abc80d0fdd 0x155c3f4859b09ea 0xd1427581470f3e 0x3ec07e80a51046) (w 0x37418044eb80d2 0x3f441180a509d6 0x1a41a2833701f6 0x21434183dd0346)) (q (w 0x8ec1cf80a7066a 0xfe413886fa810b 0x21414b829d0d12 0x2160538397073e) (w 0x68e2148425097d 0x91211dc4c70da1 0x7ec10e8531104e 0x8ec36943019016)))) (q (q (q (w 0x9140c280f88477 0x21411d87a6873f 0xbfc1fc4085866a 0x1bc40983fc89d7) (w 0x3ec07b8491043e 0x155e40b879f102a 0x3e22c5c3eb05ad 0x124c1b2881f0156)) (q (w 0x94c12584ab07e6 0x1b5c0d1852f1016 0xe6409983d303f6 0x94e0dd8495094a) (w 0x2541e88337100d 0x139c29a807903f6 0x162c27684f30b0a 0x2943eb80bf008a))) (q (q (w 0x54412980fb01fa 0x12941cd81bb030e 0x9f43a64253892a 0x19f60f683d30dae) (w 0x5ec29084dd01c1 0x1f5c33883fd07d6 0x62c07d80fd014a 0x1a2e3cf8495094a)) (q (w 0x7ec154843f07fd 0x12fa37dc52f0aaa 0x1e9e1dd83dd062e 0x12aa16dc42305b5) (w 0x1c5a3d5c43f037a 0x3ec345816f047e 0x169c0fd80690316 0x1e9c294853b0a5e))))) (q (q (q (q (w 0x88c12982db0cfa 0x1eac25283990736 0x203c3374253892a 0xff406a867a8cfb) (w 0x1f7a345c13b0282 0xc0429881ab0a4a 0xfdc16841ab83f6 0x98c18f84ab057a)) (q (w 0x12342a2856905be 0x90406e800f09be 0x7543ee83410f76 0x6940d381d303ae) (w 0xf5c1e9866d0356 0xe6c25082230266 0x19f434582530732 0x6040c381bb072e))) (q (q (w 0x1b2c29441a782a2 0x1dca04ac095066e 0x1cfc25541ab8946 0xb3a0eac2a90356) (w 0x88413181d50662 0x7ec0d081a50a52 0x14d42a18079012a 0x1141b2855b09ce)) (q (w 0x13cc27880dd0092 0x29405f87d709da 0x88c0d380fb01fa 0x1a2c12983990736) (w 0x61c0dd83970cfa 0x2943eb404582a2 0xf601e829e80f3 0x61424888050df5)))) (q (q (q (w 0x133c07e83fd00de 0x25606d80790afa 0x95c29885010215 0x6fc253880b03f6) (w 0x74411e823f0912 0x19c40c583fd07fe 0x36c16d809500ca 0x6161a282d0812b)) (q (w 0x3f403c86710d3e 0x1e7c2ab809500d2 0x19f41cc839b0446 0x1eaa04ac3970d16) (w 0x1a7a0c3c43f0e42 0x134c03b802d054e 0x7440fd853109ca 0x3bc06d80dd0316))) (q (q (w 0xb4415e402d81e6 0x124c255831f07e2 0x5bc2a7808308c6 0x161440f80f502da) (w 0x914121853b09d2 0x874298852f073e 0x202c0fd85650932 0x61c01687dd0a9a)) (q (w 0x25409983d707a6 0x94c02282db0cda 0xe6c1cc867d0d16 0xcd40538397010a) (w 0x62c0b780e0805b 0x13ec2b28027057e 0x15bc02480a500f2 0xcc407d80fd0a7a))))))) (q (q (q (q (q (q (w 0x1bc16882cd07ae 0x3541b982a30d26 0x1abc111839b0732 0xe5c01686770c1a) (w 0x1de13887f6808b 0x1ad2041c05d0e89 0xb4359804500ee 0x9c0c54045866a)) (q (w 0x2160b786ac80ef 0x19407e80270316 0x20c33b860d09be 0x12f4120409581b6) (w 0xaec20b84190922 0xee40b782df0672 0x2542b486b70d5a 0xc5404186770d5e))) (q (q (w 0x87c03287d6812b 0x25440a80fb01ee 0x88c04183db07be 0x20e33086770c1a) (w 0x4c00d80170b2d 0xb4417e82de812b 0xf541dd83b90a72 0x12a40de846703f6)) (q (w 0x1bc35a84950e12 0x1adc34987bd0f96 0x5fc04181330cc2 0xcd402286770d5e) (w 0x1104254402d805a 0x544032818e808b 0x3f402380788107 0x29e3d8818d01f6)))) (q (q (q (w 0xe5c0a8c26f0fe9 0x69e06a83728343 0x197201ec1430079 0x12b20eac4d301b6) (w 0x148c3db849f0a9e 0xafc2b185690a76 0x10f416682d10662 0x5a40b687e507ee)) (q (w 0x52c0c687b102de 0x19b43fd806f031e 0x92c39a42218446 0x130c0f0841108ca) (w 0xb441ea8331097e 0x125425483f7059a 0x1ec43fd82210e12 0x1bc0c7814b031a))) (q (q (w 0x1f9c17a86ec8443 0x1bc40780a6847b 0x12b424b83be84a7 0x1eec0bd42a98e12) (w 0x98c26981a50496 0xff421f829d07d6 0x20c3d881890d0e 0x91c33642bd8a82)) (q (w 0x75629d81d50772 0xfcc0ea829b0925 0x93424c824b0fca 0x52c0c18263034a) (w 0x20c3d88223057a 0xaa42a0805d0ff6 0x15e42bb851b0b06 0x20c034823d069a))))) (q (q (q (q (w 0xf7c2bd83db062a 0x88c33780a683ab 0x75604181d5014f 0x15e429d83b90d3d) (w 0x1f1a154c315069a 0x206215ec66b1022 0x90407880db0f42 0xffc2488183048a)) (q (w 0xaa416a82f907f2 0x1a411e805d0f62 0xfe2154c083062a 0xe3216dc423084e) (w 0x19ac33485c1042a 0x1a411e82db0552 0x110a154c083062a 0xd340a585790b0e))) (q (q (w 0xa7416983f907fa 0x20c034823d0552 0x1274260414b862a 0x52c04180a6847b) (w 0x94c1ef83db03aa 0xb419a82230106 0x45404e40a78342 0x5c1e683530256)) (q (w 0x2720a5c0eb010e 0x4c0eac08b06a6 0x1a640a585c500f6 0x3141d883a7042a) (w 0x52e09985c70d36 0xaf40b783b30d7d 0x1bc407818d0442 0x544053826f0296)))) (q (q (q (w 0x29e01683350342 0x52e2b585a10881 0x1a4c03780850319 0xb601680a70cc2) (w 0x2161c183bb0f85 0xdea053c06f05a1 0xfac1fe41a181d6 0x94e0b7818a8443)) (q (w 0x15aa154c0130565 0x15ba15ec3bb0772 0x15ba169c3bb0772 0x6c3e742db8dfe) (w 0x7a413b43018d9a 0x7963c481e50ece 0x82e1058201036d 0x8e218fc563057d))) (q (q (w 0x125c254423984de 0xcde03f8120866b 0xd0610180890139 0x6121a6c0870131) (w 0xc641ee418580d6 0xe7e19882cb071b 0xefe152843d07f1 0xb2a1f8c30d0565)) (q (w 0xb2a1f9c299052e 0xadc16543ff8632 0xf72231c3310887 0x5d4122431d863a) (w 0x149c26d877508cf 0xc4c209449f8a56 0xc7618e8313862e 0xa6414b82cb0cdd)))))) (q (q (q (q (q (w 0x27c017809c8947 0x55e0e28156805f 0x26a1b5c13306d5 0x111c2584117822e) (w 0x139e21783f889cb 0xf7a274c0890251 0xadc20943498692 0x1cba22bc45709f7)) (q (w 0x9a63c482690412 0x1e1a280c2090515 0x4fc120451b80d6 0x12543444525827a) (w 0x14d61f284c90d1a 0xee1b6803b06dd 0x124a2a0c0b10529 0x150e14e829b042e))) (q (q (w 0x124a2a0c0cf0a81 0x14d614e829b0a6a 0x151614b82990e75 0x20742a6c2750969) (w 0x125434645578d12 0x15de2a2866e8ab7 0x15e605880d30529 0x19da2bec5770d09)) (q (w 0x944234458387fa 0x161e19783e28b0b 0xa5c14c80570599 0x15c166866e8b83) (w 0x2cc14b829901fe 0xdfc07287828167 0x2ce2a080b3052a 0x18b207fc2750971)))) (q (q (q (w 0x2cc2ed815f0cfa 0xa7414b81470b06 0x155a059c0c90472 0xdbc1be86730aee) (w 0x8e625083b30af2 0xa7414d855b0925 0x85c11c86890537 0x2ce32c80b30c86)) (q (w 0x8e61b7830b06e1 0x1cc22a0c4470805 0x1c43c845798266 0xfcc19783450b86) (w 0x151431686850422 0x176c2c1c66f101e 0x32c37c45c78166 0x15dc40e466186fe))) (q (q (w 0x34408145778942 0x1ba4145467186fe 0x150c33886428cfb 0x39c2bb8689092a) (w 0x196405985c70d1a 0x170c1a283f28aef 0x19bc33f860103ca 0x15141d9855683cb)) (q (w 0x150c2ad86890cde 0xfcc0f2864287e7 0x161a0f2c6590aee 0xb0400b84a30756) (w 0xf1c33f837d06f6 0x170437a43f381d6 0xebc1b744a381ce 0x2cc08883f28aaf))))) (q (q (q (q (w 0x2d2059c1e50ce6 0x155a05ac0e30182 0x128c14a40c186fa 0x79606a80c081c7) (w 0xebc10b83c70a69 0x794321865906fa 0xfce181836c83cb 0x115414e82990825)) (q (w 0xfce18283f28947 0x14d61ac807f0141 0x1bcc25c84e70ced 0x9d414e82970766) (w 0x139e2378689103a 0x156e0f285830ce5 0x19bc40786790c59 0x156c06487b3052a))) (q (q (w 0x1a3424a85430c86 0x15f432c80b309ce 0x19ba064c1e50ce6 0x2d41bf82b101c6) (w 0x3242ed825b0166 0x176c07281008167 0xcc15940b58192 0x96c11c80b3016a)) (q (w 0x3242ed80d106fe 0x190c10b829a8167 0x2ce34486590166 0x2cc06486610bb5) (w 0x2d606583708167 0xdb2064c0cb0205 0x57c11840e3875a 0x7f60fe820483cb)))) (q (q (q (w 0x81617f838305bd 0xa6e13f828109f9 0x12e2273c0d50469 0x16d22adc275098e) (w 0x17a400980170036 0x30e06183708aef 0x12ba2bec2610959 0x12be1308229038a)) (q (w 0x1dda2c1c06f1045 0x1f522e0c141027a 0x1c222e1c60d0862 0x1a407e45c7872e) (w 0x12c61d684b08bb7 0x196609f813d0489 0x4c00b801b0b21 0x19c613e85248b23))) (q (q (w 0x15c2339c2fd0595 0x7ac0fe453d8a7a 0x9c430b81390516 0x19e60f6828a8cef) (w 0x19dc2f886898f62 0x17e4138852504fa 0x19dc2e186208cef 0xf2c1e685908b87)) (q (w 0x1d8441145918c2e 0x17e409f813d048a 0x99c0f2468b81a2 0x99e16283d883cb) (w 0x7f42fc86710e99 0x79630b813903ca 0x26404f83090b21 0x1a42dc80890262))))))))) (q (q (q (q (q (q (q (q (w 0x1ec441181ed00ae 0x196434480d904ee 0x17c42fc86170272 0x1a2c2f8413983ca) (w 0x19c409c41e583ca 0x4e62fc81e50ba2 0x1c2424983850a79 0xa2c12e8625092a)) (q (w 0x9f42f8831b0422 0x14942c18415082e 0x4fc09e84d7087a 0x17f40a0813b001a) (w 0x183433b86210c2a 0x17e42e1861d0c22 0x20842b141e58272 0x105c21e831b0576))) (q (q (w 0x4f43ea83fd082a 0x50409d8009000a 0x4e430686770c42 0x1742002c1e50c22) (w 0xff4151800504b6 0x4e430681410276 0x4ec09f822c800b 0xfa209cc0050bea)) (q (w 0xdf43cb41e58646 0x9de13a83b483fb 0x9742fc828d0a49 0x17d409d813f0452) (w 0xc26263828d800a 0x341dc856d05a5 0x99a1dac6150bfa 0x135c1fe83b5094e)))) (q (q (q (w 0x99e0a0813b077e 0xed407a82fd05a1 0x121419783d907be 0x149624a84a9085e) (w 0x14941cd83990a79 0x114c133860d0836 0x184420b84150636 0x188424a82110926)) (q (w 0x17f40a0800d027a 0x4fc11682290c2a 0x17c41be86090276 0x189400285f50b06) (w 0xe7c15f400d8612 0xb2c168856101ea 0xdcc13282a30a7e 0x13342e084a10766))) (q (q (w 0x3430e83430c4a 0x8b405b837d0c12 0x4ec004813f0452 0x142fa81a9033a) (w 0xdfc2e84005851a 0x1842002c605000a 0x132c004c61d0b82 0xce41da400d851a)) (q (w 0xdbc1cb83db07be 0x188424a84930c0a 0x174400480ef098e 0x4f412280d90206) (w 0x141468141027e 0x2dc00686090bf2 0x15d2002c6250272 0xa741f64009853a))))) (q (q (q (q (w 0x4e62638276801b 0x111209dc4230409 0x6ec0c3413d8846 0x50617b857a827f) (w 0x1c8a0c3c14f03bd 0xecc271419d87d6 0x1dac2db85de8353 0x29416b8718840b)) (q (w 0x8b411481d30496 0x85c38982450312 0x8a2133c00502de 0x85c1338189037a) (w 0x84116426782de 0x62c059821704ce 0x9de0a783eb02de 0x62a146c1550459))) (q (q (w 0x12e2184c17100ba 0x92c24f430d861a 0x14122824302e6 0x92c1268240873f) (w 0x74c39e8414876b 0x1ac404a43ed83ae 0xa9421983f8812b 0x6c00e4445891e)) (q (w 0x123e2e480170026 0xf620f2c1e507c9 0x11f225cc3850716 0x38a271c1d103ba) (w 0x6fc09e452586fa 0x15c22bac47908fa 0x13c1bd457b8716 0x1b8c2604583809a)))) (q (q (q (w 0x11b6002846c8b23 0x1d922dbc0050c5d 0x1426745b9800a 0x3e002800e899f) (w 0x137a269c00509a5 0x1426a44df800a 0x136e00284da89ab 0x14b2295c0050a55)) (q (w 0x14293452d800a 0x136600284d88a4f 0x6b2291c0050a45 0x143da41ad800a) (w 0x13f600284fc8b83 0x1f5a2e1c0051015 0x1403c45d1800a 0x153e002854e80f3))) (q (q (w 0x127a2f8c0050ee9 0x1414d449f800a 0x136c2908178800b 0x148626d852a8537) (w 0x145e0ac84db0a2d 0x5de293851f02ed 0x177228fc34308f9 0x1a9400d8013002e)) (q (w 0x17e626f82de8beb 0x17f612284910829 0x18160b982810e25 0x8b2185c30b0619) (w 0x16241ce430d829e 0xe261c4839d8a52 0x8a411580270a2d 0x12fc18a84788a2f)))))) (q (q (q (q (q (w 0x54c114458988b6 0x183624a86de8c13 0x1a62259c42b0965 0x5bc120461180de) (w 0x2bc0834615842e 0x5bc0c640af820a 0x18763a386988c2f 0x63c16881470edd)) (q (w 0x5bc33346218856 0x1b4317c18d0c4b 0x123c31c81ed0d32 0xb9c17782eb042a) (w 0x41407385528cb3 0x107c20140af815e 0x10ac0c4814701cf 0x19640f686250c72))) (q (q (w 0x39a0c4c6390d62 0x9d425940e78856 0x189621c84fc8967 0x1a6232cc16f0e55) (w 0x15c31746718a3e 0x3940f681050c72 0x99c333467786fe 0xb4328814f0106)) (q (w 0x10840f686770aee 0x18e41f583ef0cfe 0x62417382eb05de 0x99e30886388107) (w 0x33433381870ca1 0xe0408380af016e 0x18e402b82670bd2 0x20c352862f0312)))) (q (q (q (w 0x1a62041c63903da 0x1c1a057c47d068e 0x7b405740cd84be 0xbbc175820f091e) (w 0x844362845505ce 0x1882041c6cd0106 0x20c35d40af80de 0x41e0a786508107)) (q (w 0x124a0c4c42b0801 0x15ec24942678152 0x123e1d783e285df 0x6cc35886ef0805) (w 0xea308c42b036a 0x71c1fd4621875a 0x86c2dc462f8382 0x134c37846778432))) (q (q (w 0x1a2e28a85268d13 0x135a356c06f031d 0x12aa357c431029e 0xe6423646e3892a) (w 0xa4e13782928ddb 0x13f2378c24b09f9 0xb0a379c4350866 0x20c14946f980a2)) (q (w 0xf1c1be837a8527 0x19c2f846fb81b2 0x90c20882d3059e 0x108438987990db2) (w 0x127a38bc2170cfe 0x182438cc0bb0172 0x9fc147825d0456 0x1814249871704fa))))) (q (q (q (q (w 0x12cc3648495077e 0xfac1498651042e 0x19fc210841b0d62 0x1a943668699065e) (w 0x10b424384830d76 0x134a259c0830856 0x170c298827f0f76 0x6ec1f681fb0056)) (q (w 0x6340c582d10572 0x18e40b7806f0e52 0x1a641af80910966 0x19fc21082eb05ce) (w 0x20c35d8487065e 0x1b14366842b085a 0x15ec25f44b38cce 0x2e42088493001e))) (q (q (w 0x1b2407c8245092a 0xfac15385250df6 0xa8c15c82b50cfe 0x17c429346fb842e) (w 0x7cc13f814d0e43 0x18540c5824507da 0x106c31c816f0c2e 0x194410b86fb0d62)) (q (w 0x108416782d10526 0xcbc24186cd0cfe 0xd6c2e4806b0d76 0x10ac21684870d32) (w 0x1b1425986670106 0x70429341f38bd2 0x3c42f881df0456 0x85c33f842100ce)))) (q (q (q (w 0x15bc1cc83d88527 0x120e33f842105a6 0x135407c821f04cd 0x99e16882a70be2) (w 0x15c16387630331 0xae415b848304ce 0xefc24a80830cfe 0x15c0cb419987d6)) (q (w 0x6643ca82cf02ce 0x121419786110d32 0x1b34215842d0106 0x98430441978d76) (w 0x13f423684fa8333 0x12e438b827f0332 0x10841f58493077e 0x125430282170cfe))) (q (q (w 0x3c406682928967 0x2e4130839e819b 0x6540a381df0452 0x19c066824502ce) (w 0x62415182d100ae 0x181434c84b30d62 0x10840cb8651042e 0x20c242832f0cfe)) (q (w 0x1aec366842b085a 0x1ac40168106819b 0x62c15181470812 0x5bc34c806f05a2) (w 0xcbc35d80cd0c72 0x10ac2168083090a 0x1b2426586a50cce 0x8aa066c6c5098e))))))) (q (q (q (q (q (q (w 0x137c2b9410789a2 0x1c2405c83990313 0x1eea0cbc67f0e0e 0x97c145849f04fa) (w 0xff40aa819704ba 0x19fc21082b9058a 0x66430284b30106 0xfac24a82170926)) (q (w 0x1c1c05d81968527 0x13f413e86fe832f 0x65c12e825f0516 0x1084149879502ea) (w 0x18141df80830cfe 0x124c0cc84b30662 0x199c1f58495042e 0xfe20cbc6bb0d9a))) (q (q (w 0x19c16383fd02ae 0xadc241851504ce 0xefc24a867f0572 0x21c2a9415787d6) (w 0x135404f80a38146 0x6442e4848302ba 0x15c033806b08be 0xb3c209816702ea)) (q (w 0x20c33f81570f2a 0x199c1f583bf02fe 0x18bc27e41578ca2 0xf4424984ad043a) (w 0x1b5c230856f0ada 0x9f43dd87990dfe 0x55c198826f0516 0xefc0cb86510cce)))) (q (q (q (w 0x106c35d86b107d6 0x1254041867f0842 0x1b3426386c90902 0x17e20abc4cb0d4a) (w 0x864114415d8172 0x65e10e82408323 0xa8c0c287ff0b85 0x62c0a381bb080e)) (q (w 0x199c0b7861707da 0x1b342158421083a 0x55c35d863900de 0x1b1426586a5019a) (w 0xeec22f84be819b 0x7cc066869882af 0xa403c40cd8bd2 0xf1c1be83e28333))) (q (q (w 0x166a133c3af03e7 0x28c26f429389b2 0x15c032805d013e 0xf7a02ec0830cfe) (w 0x19619c82d105f6 0xce415284eb07bd 0x10ac26484b08147 0x20c3cd86d6858b)) (q (w 0x12543c082c784ba 0x33435282c50d92 0xfe61c1839c873f 0x108423f8141073e) (w 0x10c425485890cfe 0x1a9416286c9092a 0x143409b439f819a 0x1b5c125852b07fb))))) (q (q (q (q (w 0x1b2424a87810842 0x7c40fb86a5058a 0x33431c839f03ea 0x19fc210839c883b) (w 0x12441208666873b 0xbec40b87db0302 0x162423c84bd073a 0x125421884a90706)) (q (w 0x33435282c50d92 0x13f41258798885b 0xe0c216814108ea 0xe7c0f881f5083a) (w 0x16243c0867f0842 0x1b2424a84310952 0x18e406686a5058a 0x2be05786988283))) (q (q (w 0x2842bf803500b9 0x1bc03485c90696 0x39c0a3818f00ae 0x11f421b832f062a) (w 0x1aec22a87930ed2 0x1b2424a846f0106 0x18e406686a5058a 0xd60a086b10bd2)) (q (w 0x17618c87290d31 0x19fc21083f90e11 0x62c03782ba873f 0x152c141816f0832) (w 0x92c29685230ad2 0x51c1848421073e 0x10dc073805d0c72 0x11543b4860d08f2)))) (q (q (q (w 0x1b2424a846f0d76 0x1ac42f486a5058a 0xd40fa81f10282 0xfe2073c0cd0c72) (w 0x1624254814185ee 0x39c23a8477097e 0x125433f8421006a 0x33435282c50d92)) (q (w 0x1a6034834a806b 0x39e18a845b08f9 0x10c423880af0d61 0x1e2057c0cd0bd2) (w 0x63c0238027044e 0x1d1c03780fb01fa 0x12fc05784ab0d32 0xb1436484950cfe))) (q (q (w 0x1a203cc5e90c72 0x10841fc406980de 0x1a43d4434b8cfe 0x148c2bf854b0506) (w 0x1872034c4210a5a 0x1c24125806903b2 0x2bc3cc847d0696 0xb143648439086e)) (q (w 0x1a9401a807901ce 0x1a606686390bd2 0x1a4254814108fd 0x19fc210807901ce) (w 0x1a9416286c9092a 0xef201ac035019a 0xe7a034c53b0b1e 0xd423984bf086e)))))) (q (q (q (q (q (w 0x1a9416286c9092a 0x9f404184d1019a 0x1b2401a84730f32 0x17406686a5058a) (w 0x12542398477097e 0x33435282c50d92 0xd631c80350bd2 0x1b2424a82c70955)) (q (w 0x29c34c405d858a 0xe0c1ce82fb05ee 0xd42c484a900ba 0x18e416286c9092a) (w 0xd635280cd0bd2 0x135202ec1d90319 0x1b5203cc52702da 0x1b2421580e784ea))) (q (q (w 0x11e422a86ba8283 0x11cc05742c7819a 0xd2e24a80cd097e 0x2be06680af0ce1) (w 0x13f43cc827f0ccd 0xeec05781f108e6 0x10e421b834b0772 0x2be066867f0842)) (q (w 0x133404187f10dad 0x97423783cf0942 0x125406680af0956 0xd2c1e882c68697) (w 0x50424a80af0952 0x12a201ac639006a 0x1b32057c4970706 0x97c2554035806a)))) (q (q (q (w 0xd2e27e82c78932 0xb1636482c50d49 0x1aea1cec1bd09f9 0xb1406684950ed2) (w 0x1b5c36642c58d9a 0x11f40df8478873f 0x1412e872c87a3 0xf641cc839b051e)) (q (w 0x12fc22d86990686 0x19fc2108495099a 0x12841e7846f0106 0x9f406682c50282) (w 0x5041cf86cd0cce 0xe7e15282ca858b 0x11e220ec5230a39 0x10b621b84a905ee))) (q (q (w 0xffa238c60d0d75 0x13f434c82a3062a 0x1bbc21c8383080e 0x1e0425584ad0d62) (w 0x12f4216828b04ba 0x6cc13e828104fe 0x19fc2158421036a 0x125406682c50106)) (q (w 0x199c23880350282 0x6ce36680cd0282 0x8aa0dac41d02f1 0xffe0a084ad0e96) (w 0x14bc0fc809106c1 0xa0425e84d908fa 0x11bc21082eb05ce 0x334162803502fe))))) (q (q (q (q (w 0xebc1f18471065e 0x199c10b83ff04be 0xedc24a837d0ebe 0x1a940668141058a) (w 0xd636681b30ca2 0x11bc04184cd0521 0xf3c06681410942 0x504238803504fa)) (q (w 0x32c01ac6cd019a 0x246069844c8107 0x482066c0e50069 0x122420a4141806e) (w 0xa4622a87690367 0xb1626c853f04c9 0xb9e26784ed0179 0xbae0ec81e10829))) (q (q (w 0xf621b0c1c708fd 0x20c08143ff8686 0xd6066803506fe 0x1dea041c3870925) (w 0x7440bd40cd8636 0xa120bdc18b031e 0x126425542858a96 0x10762068492870f)) (q (w 0x4a2210c4790d85 0x944249442b821e 0x1de0108076889b 0x10a621484270925) (w 0x63a0bdc51d02f5 0x52436e4471837e 0x130a239c14f042e 0x64223ac49d0496)))) (q (q (q (w 0xbf423f419184be 0x4f223bc7a305be 0xd40db448185fa 0x120e01a86e8836f) (w 0x1db2135c03504d5 0xd437244b1806a 0x4e01a80128967 0x5a104c0350411)) (q (w 0xd400d4017806a 0xaa601a82a88037 0x1402105c0350415 0xd413444eb806a) (w 0xd601a867c84d3 0x17fa234c49908d1 0x13643f144ed8026 0x6c00b84ec89f7))) (q (q (w 0x16e02d82ce89db 0x1406009801b0b29 0x3ea2a9c3f70a2d 0x43c0db405980b2) (w 0x48408e807d0aff 0x23402a411d84d6 0x5c280405582fa 0x5f622c847c811b)) (q (w 0x8a2280c45d0981 0xbdc165458f838a 0x10a610b842885ef 0x17260f081c709f5) (w 0x1de22f4c0710fa1 0x81c2f445f988aa 0x11640b984148bd3 0x182621b862488b3)))))))) (q (q (q (q (q (q (q (w 0x3e2308c4e30535 0x9743cd461d80be 0x18e60ec854e8c4b 0xa4c2204651848a) (w 0xd2609983488527 0x46a333c35507d1 0x5d429046718222 0x19f6045809e8a43)) (q (w 0xb1233fc68b02b1 0x1a66125868b8382 0x1012352c345059d 0x53423946b1828e) (w 0x176e09985da88e7 0x1712227c44f0905 0x1aee00d8013002e 0x1c9225ac26b0969))) (q (q (w 0x52411446c580c2 0x186030818c8d93 0x1822310c37d0c41 0x108c37946098846) (w 0xfb60b983ec8d9b 0x8ca14bc29708ed 0xa5a13cc27901aa 0x1ac07e42978f5e)) (q (w 0x1b760e3847a88ef 0x8b2372c14d0459 0xecc07f46e98436 0x12d4100828e81ff) (w 0x34c090420184ea 0x22c09844b580f6 0xc8c04f43c98792 0x11fa377c08b0262)))) (q (q (q (w 0x1532379c1c50376 0x79c0db46fb8992 0x1c5e039809883cf 0x55414682a70ded) (w 0x1bde18182b2854f 0xecc07f844f0401 0x8aa227c4c70403 0x31c2ff47238432)) (q (w 0x1cb606387528e4b 0xbc400b801b053d 0x1cc615882ad0e5f 0x5ea154c2a906e5) (w 0x3d4168417b89a6 0x1cee2aa82aa8e6b 0x1bea39ec16d0ba1 0xd1c02d46fb8766))) (q (q (w 0x29405982e680b7 0xa040b4871285cf 0x1d1e043809a8e7f 0xe7a071c2b301c5) (w 0x7442e1439f8672 0x15361d9854c8e97 0x186a3a6c06b0d49 0x182c100461b8546)) (q (w 0x50c13882308403 0xeb401d80e28463 0x38c1f983e881c7 0x72c24340e3875a) (w 0x9c613f852a8397 0xe4e09483930261 0x17f2101c203036d 0x16ea1f9c45502de))))) (q (q (q (q (w 0x1192243c42f016e 0x1b642fec4bf03c2 0x51c203448b8916 0x11fc0c782a3085e) (w 0x1b60fb806d0f1e 0x1c120fbc4d50a11 0x1082284c4c70422 0xaaa210c423084a)) (q (w 0x9616782cb004a 0x1b6605d80b909bd 0x802382c0cb06dd 0x8c42fb4201898e) (w 0x1d4e0dd87928463 0x14ba342c4a30d09 0x9fc261476189b2 0xd0c34b4763893a))) (q (q (w 0x1052210c6c30842 0xdca3b2c427084a 0x2ec26a47678766 0x1e60b480788ed7) (w 0x9120b4c20d036d 0x2e405d80790be2 0xe8c1f2476d842e 0x38e1be80e28747)) (q (w 0x1dbe3a182050c61 0x1dce19080170585 0x13121d1c3c10745 0x145a262c3bb08b6) (w 0xdb23bac4390862 0x1b223bbc7310756 0x10c20b46c984c2 0x162e2c580fb0082)))) (q (q (q (w 0x1e923c0c397034d 0xebc1b6433f867e 0xbde17d82f68f07 0x110a3c4c1430805) (w 0x111c20343138626 0xc6427e44438286 0x5d415c84188f1f 0x3261bf80c88f23)) (q (w 0x174e2e980e50ba6 0xb0a3cac60908f1 0x50c30147978642 0x4400c85b08c07) (w 0xe5c382479f802a 0x1e861a1837f07b2 0x7642a7827f09b1 0x56412282430a22))) (q (q (w 0x29c347806701e6 0x5623d2c1c10686 0x136428c83b50302 0x11e42aa855f03ae) (w 0xac30182ab08fe 0x7043d282a305f6 0xd0c30c870703be 0x6063cf821707de)) (q (w 0x2dc07a878b06e5 0x60427385f68c07 0x1c3c1ec83970c06 0xd0c0a187a10b6a) (w 0x60600a80190022 0x75c273c76103f1 0x10c412f847f08f2 0x12dc22e82c48ec3)))))) (q (q (q (q (q (w 0x1d8431186270ec6 0x1c1c0ef825d02a6 0x17da25bc619030e 0x4cc30184b702a2) (w 0xf641cb87a10b6a 0xd0c0c085970e1e 0x5400c80110f3e 0x60622a861282a3)) (q (w 0x1e6413f82810f29 0x4400c85b308aa 0x189c3118601002a 0xd0c31383b90776) (w 0x148a25bc1510f3e 0x1c1c2c885310496 0x3d407981f90462 0x13841a482d1014e))) (q (q (w 0xfb417f843b05fa 0x180423e857508f2 0x12843cf83430c32 0xeec1dc83ef096e) (w 0x16cc22a85d302a2 0x189c00a80110032 0x10ee13f823c8463 0x115422c84790d9a)) (q (w 0xd0c30085b307d6 0x189c1dd83b90f3e 0x640a882310b2e 0x1b320a8c0150022) (w 0x130423c827f0502 0x5460a886068463 0x1cc21f2c30507c9 0x146c00e83510e82)))) (q (q (q (w 0xf1c1b685c50546 0x4413383af06fa 0x54430580150032 0x10c40c08478896f) (w 0x99c19784b70b2e 0x189c2e981510c16 0x60600a80190022 0x183a071c3ef01c5)) (q (w 0x188c26480e3096e 0x174c0a8860b0302 0xe0407286fc81c7 0x6061be85f482a3) (w 0x9540df845709f9 0x1da423c81d90912 0x95622a829108fa 0xf64071829f0e21))) (q (q (w 0x5442fa86bb0686 0xb8c17682e90542 0x5461db837f01c6 0x544148c37f06f5) (w 0x54607182a101ca 0x4ec0bf834903f1 0x148c296841f0a62 0x25421781bf0802)) (q (w 0xd0c28f823108f2 0xa542c9846f0b8a 0xb8c174829f05da 0xee42d9845501c6) (w 0xa0413f80958776 0x5442da85b10976 0xb8c17682e90302 0x1e0c2fa417f81c6))))) (q (q (q (q (w 0xbb4174829f012a 0x16d4140827f05c6 0x5fc25d85b102a2 0x38c2cc409581c6) (w 0xbb429285f482a3 0x167417182e9053e 0x95417f83d882ff 0x126c0bf834308f2)) (q (w 0x2540a8826d0ed2 0xa542c985b308aa 0xeec09d409581c6 0x17c209dc36b0692) (w 0x5bc03780a70e3a 0x14c409d81f907e6 0x6fc29385230a5a 0x11541a1851f08f2))) (q (q (w 0x54604484b08277 0x17d42da813b0b89 0xa542c9837d06fe 0xdec2448459047a) (w 0x1304246824301b2 0x1c041db82a10b62 0xbb417482e308aa 0x169404a85b301c6)) (q (w 0x3ec0cc80fc812b 0x132c1ad83e882ff 0x66605c84d28303 0x8c61a883570601) (w 0x95619c839b07bd 0xa8605083250131 0xdea180c37f0aad 0x94a192c3270656)))) (q (q (q (w 0x2e43b5425380de 0xec41d38012864f 0xe061d586668657 0xf7a1f4c05f0e89) (w 0x97c03c43f38e36 0x1b2405c80bb00f3 0x85c12281df0e3e 0x12de3288242883f)) (q (w 0x8ba25dc2f50555 0x13b22abc1bd0376 0xc8e1c78323060a 0xd561a7835509d9) (w 0x135a1c7c2b90599 0x10d621a87930376 0x13ee13f828109f5 0x11e20fac1f508fd))) (q (q (w 0x3a417445918686 0x17d6088812e8b33 0x13b2300c11109d9 0x3a42ff46078eee) (w 0x1dc10f85d08c17 0x3e4320816f048a 0xae41bd864301b2 0x1bc15182cd056a)) (q (w 0x19c02f84d480ef 0xa2c0a8812e8ba3 0xd561d0835482a3 0x4aa307c3a709d9) (w 0x184e3cb8053010e 0x4cc2df83530c1d 0xe5c19783df060a 0x394309837a8c1f))))))) (q (q (q (q (q (w 0x13b41c8832306fe 0x183c2eb830506a6 0xc8407282908723 0x183c2eb839106be) (w 0xa461828323079e 0xa4614883550c91 0x183432081c709f5 0x193c32b87090fb2)) (q (w 0xa443298397065e 0xa461d986550c9a 0x13b2182c2d708cd 0xdec191c3cb079a) (w 0x17f4261435581ca 0x12fc18d82ca86bf 0xafa1c8c3bb0662 0x119e16582d10086))) (q (q (w 0x17f61dd833107b1 0x92c25485c90ef5 0x172624a86d70e12 0x183e1c580a90a79) (w 0x116419f843b09f9 0x116622a83eb086a 0x1c40f686170c51 0x21c3a3809d00ae)) (q (w 0xdb42df830f0606 0xdec1db832306d6 0x1c0a309c64101d6 0x27c1ac84ed0646) (w 0x120a30cc36b0b7e 0x17dc04c813100fa 0x19443a685be8ca3 0x13c02882b5076e)))) (q (q (q (w 0xb04108861900a6 0x1866029804f00a2 0x106421d84e30275 0x194c33a83430c82) (w 0xad432786430c32 0x85404f413b8c9a 0xcbc1a286530b7e 0x18a403782cf0e4e)) (q (w 0x13c02882b50276 0x33e06787848277 0x33c15180c30bfd 0xd542c182b5059a) (w 0xec402b837f0646 0x1bd41bf86470e0a 0x1c92061c37f01ca 0xec419140cf81a6))) (q (q (w 0x182e075860a86ab 0x19521aac35506dd 0x4ec16146198766 0x1214305832506f6) (w 0x191c32482130836 0xee40e986f08277 0x9b428f860d086e 0x71c09d86530cea)) (q (w 0x1864384878d085e 0x6142fe86290b7e 0xac4326864700ee 0x30c2eb864f0c86) (w 0x192414883970546 0xdc10a80a080ef 0x61415985bf0066 0x12543ae86530546))))) (q (q (q (q (w 0x1dc32386190c96 0x175c32483970522 0xdc41b783550186 0x1de17584c08067) (w 0x8e41b783af0065 0x78423a82828067 0x154424a84c30ef6 0x13c3a3413b8ad6)) (q (w 0x175c067864d0c26 0x6142df80330186 0xdb41518303061e 0x30c2eb86490c8e) (w 0xc0c13342398762 0xe02181c2390a4a 0x115c1fc43258996 0xc94329826d0eba))) (q (q (w 0xf3c179864f0c86 0x1254325864d07d6 0x8e430383030caa 0x8e632382e505c2) (w 0x13b4172c3a70e81 0x3ac1bd82c10607 0x8e401980cf0646 0xb2c15a81a08067)) (q (w 0x1542bf812a8343 0x15607580870bd2 0x12c404482890261 0xcc2fb837306ce) (w 0x48c04c4239819e 0x182c03d811b041e 0x17dc02a80cf0472 0x13b4107867c80ab)))) (q (q (q (w 0x16fc02a8291074e 0xad41688057030a 0x192405386290596 0x191c06185d706fa) (w 0xe9c33841238066 0xa441908054864b 0xc94276808b0136 0x191c03585bf00ae)) (q (w 0x15204dc0c30bae 0x43408a85ff0582 0x182c02b808b0256 0x191c03585bf00f6) (w 0xdca08ac0c30bae 0x26c08a84ed074e 0x4aa04dc1230546 0x3ac04382c10c02))) (q (q (w 0x26c1b480cf00aa 0x191c02b806b0b7e 0x26e01980c30bae 0x17a403e87170bfd) (w 0x4ac098810d0906 0x83c17284ed0116 0x3e409980d90b7e 0x175c2fb809b01fa)) (w 0xcc1be86490186 0x137 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576128490155799620174094440783916),(4,218259904036963),(6,213861857525859),(7,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,11953940563712092479558),(22,1026920227352682521),(23,936845489248256133),(25,118759336435764),(26,103365905580194),(29,14765719685),(30,108312969494662),(34,901258132033129809413424119852),(42,4503239685476426061415985733165108),(44,144128933447737351),(45,508946894765039623),(46,283753167957860360),(48,328789163828887559),(50,436891499951816712),(52,32040076422541273222185026),(54,8449117736502231900177),(59,4686022494356817854511),(60,170158797070203461017491916287379673071620),(64,108313439240333),(65,441403896880578610),(66,314474250590041288352117391426),(70,981897982156013608),(72,125908847100037),(74,80273342496881),(77,549707039301098232839942864916),(81,3726683708984293662752),(83,360328106927792153),(87,68726725271643),(89,67),(90,14497120409),(96,1843348),(97,12080848948),(98,1482899),(100,1253526),(102,572025878461669447),(103,98966046818356),(107,4169419068205819101221),(113,1335409),(115,2072812),(127,17181941996),(131,855780689780817940),(139,8154397711225463095432),(142,9335043388883439091857),(145,67102910070911749977571380),(156,16980517069),(157,21104029996757697347177748377106882614),(158,307042076661112988414421516332),(159,68726255132717),(160,990900232534524037),(165,2271899778577775274351287710793772),(168,8191210149424137453713),(171,572024229798355023),(172,10773348923201055662084),(174,17614096554156082120614521895129235460),(177,1026941673937477800),(178,1026919682362613892),(180,8892168410377152118929),(187,262460819745340580137078677510),(188,10847144907794660253702),(189,2068969203979667413389927084244996),(190,508963388110798895),(191,20856405592774857411592198),(192,1085491220020134033),(194,436889300592959505),(195,454893802491289620),(196,3320787768321882767364),(200,68723436593188),(203,34088820334630),(204,118779396986059571631013892),(206,463926291520200745),(208,8191327220468957126724),(209,8523702366),(211,14765555893),(212,17181941941),(213,37782953708079925550268453),(214,1806001728584532012),(217,67627347927078),(218,262474118076930293647676858374),(219,102266259734690),(229,77380144848943670279667886),(234,1085481321462112396),(237,30239925592079),(239,30240126828564),(242,1153045214430691535),(243,860289795288826018),(245,12752224443),(247,11252991316006586122306),(249,15101296848),(250,508966136889843753),(251,1301576577401798660),(254,16980385940),(256,139104395984992),(257,8892168410377017901201),(258,83572547723273),(260,102266460979345),(261,132503634845858),(272,56631627382820),(280,1013429776952729726),(284,549711875004291132862950793268),(285,141295700902000),(286,69826370846779),(297,3800358072196287201305),(298,563003284903239712),(301,13154820249),(307,1843408),(308,17181196433),(309,139100905914530),(310,572025879736934494),(312,122106193731488467680346156),(315,3911173669917072728105),(316,2072757),(322,1765480327390117934),(326,454892702778163205),(328,121510062096436),(329,277331515939669825596911108140),(330,80273342496835),(331,123314603001751481291939888),(333,252559716987521837668862312452),(335,887298196832829572),(336,932341889620869256),(339,454903698095767557),(340,8412706209390170570900),(341,1459221259950268420),(345,125358017388676),(349,1468216364308684806),(350,122408425186410819356295234),(351,1468229558850871302),(353,13826056326),(354,4575269945379467411500),(355,68726724976693),(361,119688342092277903713206338),(363,56631425687559),(365,980486898419940577872737484862),(367,15053020595190753755202),(369,923326993851793540),(370,1818843),(371,108099036849946628),(372,932334193106534532),(373,56631426015279),(374,986377388634980484),(375,14757944752004626006034),(376,119860593524899),(379,51132458672198),(384,15100747924),(385,999912380665593908),(386,463924641380319239),(388,463893304023654407),(389,1153060606586691772),(390,454892702778335252),(393,463924642991120452),(398,463924644199129120),(399,1765467134257324038),(401,122609238179892),(402,14698053772),(403,14647012061239526465542),(405,14832746629),(410,68726725247067),(411,990904630581035153),(415,508967237811183693),(416,1085481871150817420),(420,508960090381033489),(421,20771378196846996932004104412875571244),(422,792713258406576263),(431,110621398517234025747955790),(432,508950742452011053),(434,213861052080146),(437,436900845800595473),(451,68726724984891),(452,32040076413527476763377691),(454,436893149622231072),(455,463910898357043207),(456,4686022487208381456452),(457,120409275154574),(462,2150158270771006118243477641109550),(463,454916893846347846),(465,1153060607929049304),(468,2072795),(474,33539064520742),(479,563005485335814217),(484,1013423728363749521),(488,62129789599789),(498,9445746397715736699085),(499,1153054010859258063),(500,328793011515498503),(502,56628540219439),(504,130307430326404),(505,882786897335287840),(510,222657547345936),(511,508960090515800137),(526,4501505510174120886311),(527,2535563663694092707814497113546774),(528,16107004001),(532,58829375463477),(533,104466155225230),(534,563017031214809165),(538,572019281996062765),(541,69826370822199),(544,13429734148748914294828),(545,1139543212245418147),(546,508962288800735305),(550,441397847553171506),(551,16980517026),(556,21103786607845174016140739637651456055),(561,463924093235306564),(562,13503521126143398363182),(563,12027736547206319644740),(564,563003834994483255),(565,16108085422),(566,314470321470415540720478142508),(568,490917101146767368),(569,21103644531929143198848045331077283846),(570,69825297096763),(571,328780366661976081),(576,307042076661112988413951754284),(577,12819202210),(579,1067435032081506345),(581,110621398472192531379150926),(583,123709958062288),(591,144296838723706290810476723457673614475268),(593,69826572509251),(594,69827176046639),(599,563000534513369133),(600,12685000866),(601,1013422079700615318),(602,120958896709765),(603,38085074302354262623354902),(604,53332421533776),(605,1459221260285812740),(610,572019281593229374),(615,1751936540138848260),(616,12752126013),(617,1769950938648330244),(618,1787965337157812228),(619,59380540940324),(620,1751958533056086060),(621,1823994134176776196),(622,3318039),(623,1842008532686258180),(624,508960090381426720),(625,62127776063527),(626,1153060609002873052),(627,32038674262801896899411984),(628,855780146803818641),(629,855787295776981137),(630,981897982156111924),(631,2662705),(632,3252501),(634,3186967),(636,3252503),(637,38387305766268418042265644),(638,262470492037476332793191841836),(639,3350807),(640,572024230469156911),(644,16980517033),(646,3318049),(647,3350817),(649,3219749),(650,3252517),(651,2028404386586195586886435954900998),(652,3350821),(653,508946894630887441),(655,508967237542551600),(656,17614360195764928077432756408097587204),(657,1769972931565568044),(658,16980385988),(659,1783483730447679532),(660,14352044320389790793794),(661,1819512527466643500),(662,1842030525603495980),(666,1085480221950484616),(668,3350833),(669,14499618272979467206722),(670,32039855007562595975053330),(672,1139543212447015076),(673,67074706038837),(674,62128917127235),(676,118761148956822),(678,2097405),(679,4649056922774018572332),(681,148374577907780417635271600271236178001926),(683,29140346839060),(684,3252549),(685,139104396083420),(686,3318085),(688,3187015),(690,3252551),(691,3318087),(693,14942340130748496445506),(694,218259098591250),(695,14610298737421724516418),(696,219908366032914),(697,224306412544018),(698,2515298598550835422096582739853378),(699,981897982155882520),(700,508960090515251217),(701,219908701577234),(702,563017029805056045),(704,68725651243067),(705,122060287320199),(706,441397847553171511),(707,1013431976714764369),(708,572024230469533775),(709,3800484196624749502471),(710,3318111),(711,490925348289396781),(712,508967238280945737),(713,80273342496875),(714,756685010740740136),(715,1026900988382969956),(716,932334193442078852),(718,1134987379439861884),(722,80273342496894),(725,1080944183911415920),(728,80273342496822),(729,80273342496870),(730,684627416702812184),(731,2150098844208105591415721020260358),(732,2150190453584585897409895756611588),(733,486444288650321940),(736,2435213424755130548228),(737,33853833920188962826453008),(738,80273342496840),(739,121504558719036),(740,4686036002956072681524),(744,14647043593583743614985),(745,1335320),(749,436871705521192977),(750,1008886589873487968),(760,14647012062339038109700),(762,122060489080974),(764,572024780225306694),(766,572010485164662857),(768,927853685505220660),(769,8116927720536781561877),(770,572013781216305199),(772,309519165997544756919495245870),(773,98966181019700),(774,572025879736934462),(775,32040039475003333070569493),(776,2292164849161604518157858751168516),(778,463904850171043881),(779,463901001410486280),(781,887268506998317097),(782,328776518169952263),(784,16980385925),(786,11811676221),(791,55531914371117),(796,4649056922774018555943),(802,14496727109),(812,463901001746030614),(813,756688860038086696),(816,2072729),(825,490936345016475718),(826,1080962875139153972),(827,2150190453584401461496005454520324),(828,12752224305),(829,14765162565),(831,262473513614020486333089488900),(832,4612194980714644938793),(833,69825296998447),(834,131949919002691),(835,563009333827960868),(836,2435078316766309433348),(837,4575269945379467411493),(839,508960089106317320),(844,4575269946479180365861),(850,436889300727111688),(854,328789163828871193),(855,4612194981816908029993),(856,127558718357541),(866,4169401049959085973511),(868,562979093835259945),(874,16980476092),(875,69827377741886),(876,15089733919008555704326),(877,463909248217432086),(878,508967235126427693),(879,572024230469492798),(880,328780366661992465),(881,69827377856572),(882,238718270792957957),(883,34088551882774),(884,29139474219027),(885,60480052568134),(886,21104030009139818081447655068085469228),(887,7637807827212045525128),(889,62127776047141),(891,125358352932996),(892,13826056335),(893,2072801),(895,69825498669118),(896,572019281996005438),(899,32989040254996),(900,69827377725500),(901,454896551270432809),(902,563000534983155732),(903,508960090515644448),(905,34088551882790),(906,122058542530583),(908,144296838723706290810587421937615168020501),(911,32989040255012),(912,2150098843603716468584700197396484),(913,32989308690452),(915,4169401049959085973529),(916,360328107062009881),(917,30240126844950),(918,14765490323),(919,981897982156251268),(920,125908712800453),(921,328801260268757017),(922,2951807851951936446485),(923,563017029805252677),(924,120958897053836),(925,1747451636101980164),(926,163424709834335950130238341124),(927,571987392802971689),(929,756683907134595081),(931,936828446482432135),(932,238708374114467845),(933,33853833920188962692194320),(935,328785314934104086),(936,3726571094801937383449),(937,4685981960860659458085),(938,936845491127328910),(939,328785314934104084),(940,14765555733),(941,120960977436820),(943,563017031214342189),(945,69825297080375),(946,7181492262),(947,16980148372),(948,572024230469492830),(950,65965089389670053909351535265074847765),(951,756688309945835529),(952,60480052568102),(953,119860794851527),(954,20771479616315401206964439781539463174),(956,67627347927110),(957,69827377872990),(958,140752589619408),(959,1153045214564933848),(960,13154820189),(961,15101264068),(963,508946894630821896),(964,129757943210147),(966,69827377856604),(967,2150170653798176453410861072367660),(968,495452588758982663),(969,572019282331623472),(971,14027382918),(972,69827377872958),(973,12617908287),(974,792713258540826705),(977,123314603042287727034376258),(979,572024229395554336),(983,7584178224),(988,4501460462632102674469),(989,34088551653395),(993,37480611536681379444654146),(994,37480611545690227966836802),(997,69822679752751),(1001,7584178256),(1004,572019282331623504),(1007,16912310332),(1008,572025879736918076),(1014,14765719573),(1017,125359091056788),(1021,8389484636),(1022,109406776270856),(1025,59380540940356),(1037,96114288681857373186736174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2626583,get4 s2626583 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2626583 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c413e81970a4d 0xac0dd83ed0262 0x5bc12986170116 0x1904172864d09da) (w 0x176c07c85bf01b2 0x48c04d862900de 0x30c2eb864f0c86 0xcc1be86490c8e)) (q (w 0x120c03e81d48137 0x4ac098810f0416 0x5a208ac08b06f2 0x17dc08a41238682) (w 0xd0c32983030066 0x192404d83450b7e 0x26e019864706fa 0x1ec19282a109d9))) (q (q (w 0x182c03980b7041e 0x4cc37041698136 0x91c3dd873c832f 0x75413a84cc848f) (w 0x4bc087820909d6 0x13b4045824704fa 0x18a403d832504d2 0x7c0cb85bf02d2)) (q (w 0x190c06c860b0c82 0x191c06185d70bee 0xdf4324809b016e 0x22c300401f8066) (w 0x272096c131025a 0x46409081250522 0x120c104807d04e6 0x16fc2fb812d050e)))) (q (q (q (w 0x2dc00f8647032e 0x175c019837d0c92 0x5fa08cc09b0186 0xd140c282cf0092) (w 0xcc413e82da824b 0x2fc16784f1025a 0x193c32180010092 0xc0a05fc0a501e2)) (q (w 0x5fc3478653022a 0x19409285bf017e 0x7c08c80f101de 0x175c2fb86430136) (w 0xdf432486470186 0xc6c304401f8066 0x1d8c3bd82cf0ca6 0xf4c1eb839906b2))) (q (q (w 0x1c24255809d0c82 0x19540e78089092a 0x97413a84b10412 0x3ec08d8121021e) (w 0x26e03f85f70c86 0x2fe06180fd0bad 0x264095810f0411 0xddc1618051009e)) (q (w 0x1fc17080330bee 0x11642ba4051803e 0x19d41a1860d098a 0x193432786430ca6) (w 0x48c04e41158dfe 0x43c13e811506b2 0x3ac043812b0262 0x45603f82f30bee))))) (q (q (q (q (w 0x15c03780550c51 0x33c11c80d90136 0x30c2eb8641022a 0xcc1be86490c8e) (w 0x7e028801f0762 0xf7c1cb867b0309 0x1ac1a280bf016e 0x175c00f85bf0266)) (q (w 0xdf432486470186 0xd04258401f8066 0x17dc067807f0242 0x144043809c80a3) (w 0xe5c10a807f00a3 0xedc2eb836b0b7e 0xcbc00f83230186 0xdf432483430ca6))) (q (q (w 0x195202ac0330c8e 0x194c02a85c90272 0x1924323864f0686 0xc8c1db803306fa) (w 0x8540284055803e 0x1ce2028c07f06b2 0x26e0ff82090962 0x26c08f81270515)) (q (w 0x193205fc5f70137 0x2fc13a865504da 0xe5c03f80510ca6 0x16fc191805507b2) (w 0x192400f83b706d6 0x175c019837d0c8e 0xdca00fc6570186 0x2ec0cc40338562)))) (q (q (q (w 0x9640e481e680a3 0x2ec01181de80ab 0xa1c21540bf8e92 0x1dbc07c40c38412) (w 0x45604a85aa819f 0x232071c0e30c3d 0x19ca08cc3a10756 0x46e17b878d05f2)) (q (w 0x38a091c1e10ef5 0x2e437440e38886 0x33e07680ce824b 0x452093c1a30275) (w 0x71438f412b8026 0x12b2096c2610dc6 0x90a097c4970706 0x47a09cc24d0496))) (q (q (w 0xa2424184b100fa 0x5a6063836e8277 0x5fe1e383e50ef9 0x4c419681e908d5) (w 0xf8a0ccc0eb0582 0x3320e4c351078a 0xc543bd40cd8632 0x9ac36a41d5862e)) (q (w 0x7640f0841883cf 0xb3c25d82cc83d3 0x8261e1877e83ff 0x8e608883a50729) (w 0x1f12123c1330b99 0x1da12cc0650632 0x80a139c3eb08da 0xd6c1f14203841a)))))) (q (q (q (q (q (w 0xa1e15e877a841b 0x18220fac43903e9 0x37430e42918772 0x11f40df84e68583) (w 0xca437c41bf88f2 0xb6e17d87368587 0x127410e827f04ad 0xb961d3875a843b)) (q (w 0x44e08984e90961 0x12c2179c2db09f9 0x17e43b442fb8512 0x34c06381148607) (w 0x77c078818a862b 0x9fc06d80dd08e6 0xc660b787130cb2 0x78a11cc3c30471))) (q (q (w 0x76c230817307da 0x2fc2f841db8502 0xc6e12f858083c7 0x1a2a190c14f083d) (w 0x914121813903b2 0x129c30d83748647 0x7642904329872e 0xd5610b86e7048a)) (q (w 0xa0a1adc4cb0ef9 0x71411743678a96 0xdd613086e306d3 0xdde36b86250e11) (w 0xd9a1bcc39b0dd9 0xe0636b83678a46 0x145a0aec0bb02b9 0xca21d0c22b0172)))) (q (q (q (w 0x53c34385bb016e 0x7a194c4310d02 0x9e400f402d805a 0xd2e3af834a84f3) (w 0x7a18fc4d3063d 0x98403c40d581aa 0x152203cc2290166 0x34400f43a581ca)) (q (w 0xeae3e283dc81a3 0x4ae00d80170255 0x18221e1c49b00d1 0xb4c3b143e588b6) (w 0xe54058829e87f3 0x91201dc36d0076 0x1b9a03cc21700f2 0x1cea058c0050be2))) (q (q (w 0x163c25543958a52 0x1db4293441f84c2 0x85c05986c90e0e 0x5a61d781688857) (w 0x10e62de87430d49 0xdb2137c26f003d 0x10dc01244438e62 0x39408144578862)) (q (w 0x11663c0801e8207 0x11ae03380bb01f1 0x98c36b82bd0a8d 0x14093426389f6) (w 0x183431a41278dae 0x11f2242c63b0c7e 0x1d2273c45d0d06 0x1e5a017c09f005e))))) (q (q (q (q (w 0x1f43aa8099009e 0x1e5c01740758586 0x120c1c9402f8586 0x14c04f83590ee6) (w 0x85403a802f009e 0x17cc31882c30872 0xba027c2b501da 0xb0c0f6813100a6)) (q (w 0xedc07684390a3e 0x1224260827d0606 0x18ec22a82b50826 0x18c431f8635009e) (w 0x12d43968594805f 0xabc19282a8809f 0xcac03d83730066 0x1d632d830080a7))) (q (q (w 0x23203dc3cb0119 0xe641ed4099879a 0x17cc258812081db 0x15409442a980fe) (w 0x134101810f023e 0x16540438747013a 0xd0415480d3018e 0x11f2026c07f0be6)) (q (w 0xe8202ac45d094a 0x1d7c12f82190fc2 0x7143c940c7892a 0xb6c19d82d0821f) (w 0x56e0ad801e8253 0x7a101c235003d 0x8dc00f42338466 0x57e0af801e846b)))) (q (q (q (w 0x5920b0c161003d 0x96c00f41658446 0x316062801e8447 0x7a0d3c1a7003d) (w 0x58c00f41a98352 0x58e2f880f8803f 0x1c8211bc149045d 0x96e10b82450e7e)) (q (w 0x127a154c27f08e5 0xaa413f822d0176 0x5bc10b87130e7e 0x1b92157c0dd01b6) (w 0x9fc12d43018176 0x96e0a681490e26 0xe72181c43b093d 0x11ec057824b094a))) (q (q (w 0x1dec3cc86e30b12 0x110a192c495085a 0x143cc432b86fa 0x794185872e8683) (w 0x188413584c90746 0x17ec1be8525075a 0x73c140866b0cbe 0x9ae0a4847083cb)) (q (w 0xa42185c2ff0881 0x1e342fe83d900aa 0x12541a1870904be 0x7740f087128523) (w 0xb1c0a7830a83bb 0x12aa185c19f0322 0x7c40be4393891a 0xe760ef866a82fb))))))) (q (q (q (q (q (q (w 0x2c2123c2470bd9 0xeec16983d3017e 0x160c08240b18166 0xdf41e380e500ea) (w 0x1fb410680ce80eb 0x99a082c0d906fa 0x464082420d869e 0x1d42ea83c7041a)) (q (w 0xa8c2c382ca820b 0xebc318820d86da 0x4141be837b056a 0xa8c0d04105878e) (w 0xd5c095836d0076 0x17cc06781f3065e 0x2dc08c863106fa 0xad4106403b878e))) (q (q (w 0xf1c01d80d906f6 0x175408c863106fa 0x4641b7810500ea 0x6642cc403b86fa) (w 0x121413e83c90116 0x4661a883c50be6 0x33c06c84b306f5 0x22c0188116819f)) (q (w 0x33c0e483510232 0xf14170848504fa 0x41403a85d5016e 0xc6060803b06fa) (w 0xa8c28d81c90b79 0xc431e8525075a 0x1754082863b0076 0xc61be863100ea)))) (q (q (q (w 0x13201dc1610469 0x18aa026c3b106b2 0xe6c3168637000a 0x2c431540758732) (w 0xe6c03ac0750dae 0x18dc1cc84950f4e 0x2c4096862a8163 0xc43198495095a)) (q (w 0x18dc03a40b18c7e 0x1d613084950f4e 0x1e3422082730c69 0x13f42cd807509c2) (w 0x18c431686370a52 0xc431984950f4e 0xee4076407584c2 0x33c12a8074819f))) (q (q (w 0x18cc31f86310162 0x1e6c37340758062 0x85416880f30c56 0xce416d82910c76) (w 0x18fc31884950736 0x18cc09985bd0c5a 0x48c37f40b18062 0x16840a584d9057a)) (q (w 0x129c22085fd0b36 0xc4403d8130820b 0x49c075808704fa 0xe641e9804f0dae) (w 0x18cc3168637072e 0xdda027c25d0062 0x18cc09985bd042a 0x774260407b8062))))) (q (q (q (q (w 0x13f43158005022f 0x13c2fe807b0772 0x12543168637009a 0x98409985bd0c62) (w 0x13f2002c0310c66 0x1541cc84a70b12 0x1431d82910686 0xc4319862d0c6e)) (q (w 0x2c41308631092a 0x1603a863f04ba 0xcb2027c3cb0131 0x2340458353005e) (w 0xbe02780310c66 0x13c017811102a1 0xf9431d804d042a 0x1b5c229827d03c2))) (q (q (w 0x12b41cc83d30ef6 0x4cc2de80050dc6 0x18fc24a85f300ea 0x1631680310c66) (w 0x18aa03ac13b02a1 0x13c03a8109043a 0x17cc124820b009a 0x1c3c1a18602809b)) (q (w 0xdac2de804d0c76 0x97c10c822b0c62 0x13601886330c7e 0x183c28a81ab02b1) (w 0x2ec02683bb05a6 0x12b411583970736 0x97c1c382190322 0x18b431b8005033e)))) (q (q (q (w 0x18fc24a80310c66 0x15c32282cc800b 0x3941d28101056a 0xdbc1d883a7011a) (w 0x17541bf80cb0c62 0x3440814005800a 0x1192026c00506fe 0x6941da8469081a)) (q (w 0xaf4131856d0b5a 0x13841ef82f905a6 0x1e643dd85fd0c5a 0x71c27d86d70dfe) (w 0x1d624a84ad0c6e 0x121203dc3b1066d 0x4cc2de807b005e 0x13ec3cc845300ea))) (q (q (w 0x18dc3c684ad038e 0x18fc31582e5092a 0x175431880d504de 0x140188633009a) (w 0x4c401d8482805f 0x165402780eb011e 0x7c01b830f0e62 0xbc1cb8121034e)) (q (w 0x35413780c505ca 0x12d2002c0050be6 0x6142de83b304ea 0x18c406983730546) (w 0x17541d980310c66 0x7e002863d0cc2 0xbe00282790c79 0x120c144845103cd)))))) (q (q (q (q (q (w 0x1fc04d403b8262 0x17cc043803b009e 0x1431e82750766 0x194042403b81d6) (w 0x1d0c099836b0692 0x13631686370b7a 0x73431a842f0fb1 0x30c098848300fa)) (q (w 0xc1c04e40758be6 0x1d4027807f01ce 0x21c01d80c302ca 0x1cb42ca80eb009a) (w 0xc431985f30686 0x7c33085d50766 0x18fc002863d04ea 0x18ea00fc02f0c62))) (q (q (w 0x18f42f9801f089e 0x158c2334005800a 0x15427181b2803f 0x7440d9402f88aa) (w 0x11c3734031894a 0x14ec00f403b8e26 0x1361c8856e803f 0x45a027c04b00b5)) (q (w 0x34c02940758502 0x36c06e84ce80a7 0xa04096827080f7 0x21e02485c0810b) (w 0x8f2046c15f0009 0x794280408f8496 0x26e21b87d88133 0x27601d802705cd)))) (q (q (q (w 0x2c621e82db1005 0x30e1e083c505e1 0xd6a062c19d0059 0x1ac16840cb86fa) (w 0x6041f0801d065e 0x10bc25483970996 0xa8c061837d0f12 0x45424a85c5053e)) (q (w 0x15042ce85a5055a 0xa7c2e9803d022a 0x29c19780ca8187 0x174c20d80050546) (w 0x171408a829f0186 0x30c37b82668187 0x32e10881148187 0xacc37b82e10395))) (q (q (w 0x10bc0d881150196 0xa8c14f85b31006 0x188c08a84c70b2e 0x16cc0628005053e) (w 0x30c2ee85970546 0x34609780ec8197 0xb7c06d802709bd 0x33e06780fb01fa)) (q (w 0x33c1eb83d506ed 0x15c16682d10572 0x164c2d885a50142 0x200c21e8221052a) (w 0xc3c1f583130dee 0x61400e82130566 0x165c2d982a30b8a 0x45400280c30bba))))) (q (q (q (q (w 0xa8c06585b3018a 0x174c2cb80c30bba 0xe3c26f40c5853e 0x8d405c80bb0ba2) (w 0xe6412e82df0ade 0x55c3c686e30736 0x10bc31380b7092a 0x17742e285d30b66)) (q (w 0xa54151803d0186 0x80a065c29f0b26 0x15f402240cf807a 0x168c16f8399092e) (w 0x33c05c80bb09be 0x29c15b82b90672 0x1e2420d80050e66 0x2dc2e985b30196))) (q (q (w 0xa542c98095022a 0x30c2ee85c50546 0x11614f80c507de 0xbe420d80a70009) (w 0x1e3421781050f12 0x1c34130825f0b4a 0xa542c98095022a 0x31414f85c507de)) (q (w 0x32e06185dd0546 0x29e05383d70ead 0x15c07e83d705a1 0x1420d8213032a) (w 0xf408a80cb014e 0x17140c2801d028a 0x177415180c5053e 0x354067401d8186)))) (q (q (q (w 0xa7c02285d3003a 0x111c1d9855a803b 0xa7c08a801d0c46 0x142408a401d818a) (w 0x121c1b9403d8b3a 0x165c1d981a901fe 0x454263801d01c6 0x113c2ce803d000a)) (q (w 0xa4a01ec59d022a 0x7422c40458846 0x30e211814a814f 0xc2062c2fb0225) (w 0x2cc344403183ae 0x33e1f5858a8197 0x12071c2070009 0x83c00240ed82b6))) (q (q (w 0x40e10880048203 0x12082c41b0009 0x1cc00241098426 0x1c6038800480e7) (w 0x1e0a002c1930009 0x9ac371411186fa 0xdfc05a411384c2 0x1b242d282af0b6a)) (q (w 0x7414a85930e56 0x2d610b816f007a 0x45408285b30b62 0x1694053878c822f) (w 0x94c0a38407085e 0x16c408b82230b6a 0x7408285c50b66 0x94a053c03d022a)))))))) (q (q (q (q (q (q (q (w 0x16d42d8801d0d62 0x2d41114117814e 0x171400e81170b62 0x23420240b58b66) (w 0x10bc3c685a4811b 0x45e00e803d0802 0x2dc08cc1df0b61 0x51c08b839706e6)) (q (w 0x29c00e808d080a 0x118403b408d816a 0xd8c24f828280ef 0x4d429184930a96) (w 0x1c241ed825f044a 0xaf42b586d70732 0x29e24a80770a1a 0x1c24081825d0069))) (q (q (w 0x3b401e81150b4a 0x2341118577005a 0xbb4171801d08b2 0xb62ee814305d2) (w 0x16c201ac0e50191 0x164c14a856f0be2 0xb3a05ac0350b6a 0x34405a8331071a)) (q (w 0x3f407d8065044e 0xd42da803d0b8a 0xcc41f940c982aa 0x89c2e880d10ade) (w 0x164c14a80b70172 0xf401a85b5003a 0xeec2d240d18b8a 0x3962e2833107ba)))) (q (q (q (w 0xd42da80db0b61 0x174416985a481db 0x16d42c9829501da 0xe6405a40ed806a) (w 0xf407b80ed07b6 0x394076c0350b6a 0x3240aa85c501a2 0x124425383fa8193)) (q (w 0x1d64068c22d045e 0x32400e83df072e 0x39601e85c504aa 0x2e42e880b501f5) (w 0x3442b780b58176 0x3242c982950732 0xf401a85b504aa 0x3262e280e50662))) (q (q (w 0x16d2068c3b90b49 0xa542b78035016a 0xa9c07640b58b26 0xf6c06880b501fa) (w 0x95407283310192 0x171401a85b5007a 0x2360468596816b 0x3bc19040b5816a)) (q (w 0x4fc3a540c9830e 0x1712068c18f0316 0x53c0c880d100de 0x4cc01e80950b26) (w 0x23401a85b5016a 0xfac0ab80a6812b 0x14ac24a81b50162 0x76431c804104be))))) (q (q (q (q (w 0x16c4373872b0e0e 0x4cc2c9829501e6 0xf408c815302aa 0xd42da80b5012a) (w 0x2143cc4041811a 0x97c29381dd0b4a 0x36c38385f109b6 0x5542c9829501ba)) (q (w 0x10407c811902a6 0xd42da803d011a 0xe142b840418b62 0x1264234800f095a) (w 0x16cc1f5835502ea 0x164c14a871f02a6 0x16c439580b90176 0x23405a804101de))) (q (q (w 0x23601a85b5007a 0x98412f83550b65 0x2e407785b1011a 0xa5405a80410176) (w 0xd42da803d0b26 0x7600e8110807b 0xd9a01ec03d0bba 0xb411a404186ea)) (q (w 0xf400e80d504de 0x3e4011822c803b 0xab4204402d8176 0xccc012403d8892) (w 0x174426f856f0abe 0x562046c06700be 0x8640c8822b004e 0x256289852304be)))) (q (q (q (w 0x86c33b804702f5 0x53c18682a701f2 0x3e2023c75100de 0xdc2021c0430092) (w 0xb0c09840a78562 0xa40ef40b186f6 0x148c14240298056 0x34612f8722816b)) (q (w 0xd32072c5590555 0xbac3c740ed80e2 0x11b426086eb0ef6 0xfc2088c49507d6) (w 0xecc3b384470282 0x3fe05b827501fe 0x6c00b80130039 0x5fc10483e70027))) (q (q (w 0x6f41b0401786fa 0x20e1c280828037 0x1208bc08b0025 0x5d436d411982ce) (w 0x18e03187868247 0x1a3c011802103bd 0x78c07b41278052 0x98433f412b8166)) (q (w 0x4c638381df01a2 0xa840e6830706b9 0x1842050c07d0142 0x4d605981270686) (w 0x1b12030c17100c1 0x49c065413b8572 0x153a065c6590276 0x294122413b8036)))))) (q (q (q (q (q (w 0x85c36440a5843e 0x5060b18526827f 0x1c603880730229 0x4c00e807f01d9) (w 0x5400e405380a6 0x1072008c0190022 0x4cc23b40158af6 0x1c4c01d81348033)) (q (w 0x174416640738f76 0x4561d583de80ff 0xb1a09ac5f10e55 0x1c1a061c19f0186) (w 0x27a0a1c1df0d16 0x4a04fc535022e 0x42429a809f06a6 0x12f433c847c813f))) (q (q (w 0x1154039410984fa 0x51621d827f022f 0x6fa08bc4bd022d 0x51408b847d0f96) (w 0x52e008844e822f 0x1de20a7c08f0589 0x5460ab845f056e 0x55622e81f10a3d)) (q (w 0x56e11586990459 0x2820afc2d701c1 0x434038801d0072 0x6bc08e811f01da) (w 0x4403e80e304f6 0x34413084fc8073 0x98411b407d8e0e 0xadc15c815c8143)))) (q (q (q (w 0xc54019801c81c7 0x120c37780528067 0xea408080710072 0xe600882750e5a) (w 0x8b2029c02b0555 0x14e15580530176 0x1c61e083c50655 0x149a00bc4cb002d)) (q (w 0x632076c25f04c2 0x12c167410d8b86 0x47e00881b6823b 0x12c20aec0110905) (w 0x4413441618022 0x4600880c482c7 0x632062c25f0c11 0x29a0b2c16b0062))) (q (q (w 0x1e8c04d40a781a6 0x1b7a069c3b9057a 0x1620b5c49506ce 0x6c16240598266) (w 0xd2c062870682e3 0xd0c04d83b90776 0x31613684950c0a 0x38c3ec855908ad)) (q (w 0xd0c04d83b905a6 0x16da062c0c504da 0x12541dc875f01c6 0x5d615c834302fa) (w 0x15c035809f0b99 0x27e2a686be80af 0xd0c08b86030e1d 0x1ae435e86c1030a))))) (q (q (q (q (w 0x45e05b83730546 0x179435084cd0766 0x45a0bdc2170456 0x85c11586c10b8e) (w 0xa0433f41178d42 0x27c08b85e482ff 0x474122409f82f6 0x149c2f885d109aa)) (q (w 0x5141a180730502 0x1fca08bc0b3042e 0x47605b83b304ea 0x6ac1fb856d0099) (w 0x1b8c24a839b0732 0x1c7c05982170e12 0x5ee1d987f2809b 0x1cc093814502fd))) (q (q (w 0x8b40e084210d7a 0x6c08b417f842e 0x45e05c80bb0686 0x5fe0bf86bd0842) (w 0x1b020c0c04b03fd 0x404147417f82fe 0x5fe0bf86a0830f 0x14740d281790769)) (q (w 0x36c29f84d304ca 0x704059832300f6 0x4d60da813482f3 0x125412f807501da) (w 0x8b414681c102f2 0x5e605982170582 0x16413e81870b95 0x3b426a85f10076)))) (q (q (q (w 0x1334367849500ea 0x2ec05c8117023a 0x10841f7825d02f2 0x147a02cc0b302fe) (w 0x1cc09d81dd03a6 0x108402c86d10686 0x2cc09a852680b3 0x914027813680e7)) (q (w 0x1cc2f8850b07d2 0x97c03a80ed035a 0x5ec354812d092a 0x1a8c0bc80b70176) (w 0xfbc02c86a70d56 0x974059821702fe 0x127a027c09f0bca 0xd0c0a2845507a2))) (q (q (w 0x1c7c01381db0166 0x16610b822b0172 0x1b9c08585f10a05 0x1d8c13f82570772) (w 0x1c7c01380b3093a 0x27e10b822b0172 0x20401980eb0071 0x9d409083730e5a)) (q (w 0x1b3c35983b30067 0x127c0dc812d02a6 0x2dc05c8059013e 0x2cc38f822b004e) (w 0x16610b81db0842 0x3141a1814502e1 0x20610b81db0166 0x1044062c11b0579))))))) (q (q (q (q (q (q (w 0x9f438986d70f32 0x13342e58101051e 0x1a2c09584a10266 0x76c05985270a56) (w 0x8b4210805904ba 0x642e54101842e 0x1b3c06c83b30072 0x204080825f0272)) (q (w 0xb4a080c42100b2 0x3bc085c5f100ca 0x127c09c847501e2 0x2cc08080bb0172) (w 0x16410b81db0842 0x2dc01986b281e3 0x1b3c0a184d70766 0x67c09681c1038e))) (q (q (w 0x76c04080f10372 0xce2108059042e 0xfa415983ef0a2d 0xdcc301830f006e) (w 0x2cc13a83b30242 0x85c11580b9016e 0x38c06e8122806f 0xc6c21b87750732)) (q (w 0x127c01b86d3058e 0x2e409383430166 0x147a01bc2170456 0xda02cc1dd07da) (w 0x1641a1871f0de6 0xe0c0718476806f 0x4cc1a48065059e 0xe42e7806b0af2)))) (q (q (q (w 0x17c407686d30766 0xdc00d84b701b2 0x1b441a1812700b2 0x108405982170066) (w 0x127c0e287528067 0x1c7c11580270172 0x50a01bc0b3042e 0x115421d821703b6)) (q (w 0x10c4029851a8073 0x12541928137085a 0x1564059812b0072 0x10ec295850d0a4e) (w 0xc9c10b81db08aa 0x85c0ed80b30a4e 0xe622a843b0f22 0xe4040c1bd0db9))) (q (q (w 0x11540ed843b006e 0xcc35386ab0d46 0x17b2019c04f042e 0x1c7c0ac87e101ce) (w 0x34c13640dd885e 0x49c16280dc81a7 0xf44293851508f2 0x34c2f3843b0686)) (q (w 0xf4421d852b0a5a 0x17bc1a1845500b2 0xcc2f585e70bc2 0x382019c0b3009e) (w 0x174407c82cf0086 0xd0c2a2822b0436 0x7e414b404f89f2 0x194347813300b3))))) (q (q (q (q (w 0x15ac02780b90ba2 0xd9c29786ff098a 0x149c295852d09b2 0x7e423f404f8a8a) (w 0x119c2e083f7032e 0x134c2b185310686 0x9c2a283a101bb 0x39e11580b90452)) (q (w 0x3424984b906c9 0x7ba006c1590a22 0x11fc24981f90972 0x65c15283f707ea) (w 0x17c34782cf0092 0x2e4006854501ce 0x864114822b004e 0x39e1a1804f093a))) (q (q (w 0x39c22d83bb097d 0xb7a073c04f093a 0x9c26f83a1067e 0x9e11580b90452) (w 0x17c34783f70901 0x123424a8229004e 0x1542c883b90776 0x1514073845d09ce)) (q (w 0xbdc27040e78686 0x1bfc16782df01ea 0x152c2b18283057e 0x3c61a184d309be) (w 0x19ac080c3b30c05 0xb3c02480fb022f 0x2ec3af80f100be 0x494114822f091a)))) (q (q (q (w 0x66c1e8845b0de6 0xd0c2a280e7033e 0xafc2b085108093 0x45403382f702b2) (w 0xd0c2a280fd09c2 0x19c015868e81cf 0x4cc02c84668057 0x145407385610a66)) (q (w 0x56400385110a32 0x116c22e8343001a 0x15a2003c22d0056 0x11fc15f81f90a72) (w 0x11dc08a8433073e 0x116c22e83430a8a 0x1a3c05587b880b3 0x35c23340e781f2))) (q (q (w 0x15bc29b856503f2 0x3cc05684450ad6 0x37402c813301ce 0x116c22e83430a8a) (w 0xb3a02cc22d0056 0x1a056c05f0086 0x93412786ff00b2 0x6c162849d0496)) (q (w 0x11741a180ad0092 0x1bfc1798466800f 0x97c07683670aca 0x117422d8007092a) (w 0xd0c024801b0a8a 0x14442b08466800f 0x16609e815905fa 0x16419f83f7003d)))))) (q (q (q (q (q (w 0xeec246822d0056 0xb1427380550772 0x16441a1801b0a8a 0x1541b3401f811e) (w 0x7c015c4950f32 0x12400d8007011e 0x14cc0fc40078686 0xbfc03585d108fe)) (q (w 0x1514270811500ca 0xd0c00d81170686 0x117402480070172 0x4a427e401f88b6) (w 0x3b41b385d10dfe 0x116c00f849504be 0x12400d854508ba 0x1e00380b90686))) (q (q (w 0xaf42b082fd08cd 0x139c29f85470776 0x6c2a282c504ca 0x1644047802b0686) (w 0xd0c024801b000e 0x1e21080330d7a 0x1e00380330cd9 0x6e15c805f059d)) (q (w 0x1da40ab83b9004d 0xbc027849d0432 0xd0c00d845507a2 0x23c0b582c4803f) (w 0x115401783d1003e 0x1a1421086690686 0x197c01980070cda 0x1e01985d90066)))) (q (q (q (w 0x2cc3a7810b0e1d 0x4040a1401f80de 0x1eec18f40278ec6 0x9c1dd81090076) (w 0x5541a1872704ea 0x1084093801f0166 0x13340b18246804f 0x1084093801f004e)) (q (w 0x27c2154027800e 0xac07280ec8057 0x9c24a81290192 0x10840598127003e) (w 0x1c0aa806f0d1e 0x964270401f8cc6 0x1c9c03780b30e1e 0x1af400f86c0804f))) (q (q (w 0xffc24d87c2803f 0x2cc39382b70ed2 0x1a3c22a859105fa 0x23c385403380de) (w 0xee427e813d0432 0x16441e882fd0066 0x5f434780b308aa 0x1c9c15b806f0686)) (q (w 0x85c0ad86148067 0xcc36981010cda 0xd0c0be8421004e 0xd9c1258174804f) (w 0xc64306826d0136 0xd0c0fa817d0e4e 0x58c2e740338166 0x133401986b700da))))) (q (q (q (q (w 0xd0c01384a10d5e 0x9e003801f0842 0x2cc21083190cd1 0x1c00f80270da2) (w 0x197a013c6a1003f 0x9c05986a30632 0x7e003801f0d56 0x157426d81810315)) (q (w 0xc6c256852b044e 0x17428040278166 0x7c2f2403383e2 0x29426887068077) (w 0x18540b780cb04fa 0x115428f81ed0bb2 0x1c2f085ef0076 0x11aa003c01f0bd6))) (q (q (w 0x4da00fc00301c2 0x1bec35f403b83ee 0x13e19782668093 0x1ca024c049000d) (w 0xfa405f8075018e 0x1b0433184950ebe 0x18c09b40598166 0x14ac039850d0052)) (q (w 0x1d409680d10582 0x16c1fe405d892a 0x90c14d80850096 0x2ec05c80ef0e56) (w 0x85c24a807500ba 0x16433183cf0d82 0xb04130807280b3 0x2cc02c405b8e0e)))) (q (q (q (w 0x30202cc049000e 0x17e3ab805d816e 0xaa2031c0d10281 0x1cac121807902da) (w 0xc0403180b901de 0x1d7c331806d842e 0x1bc05984950066 0x12402c800700be)) (q (w 0x7b43cd40598d82 0x1f7c3d7879904ba 0x128402c84250d96 0xe433540498092) (w 0xf0c380405983fa 0x79404c83330676 0x43c117405f805e 0x1c424740798aae))) (q (q (w 0x2dc0fe86b5075e 0x10d4040832f00f2 0x1e61be845507a2 0x123410c83670981) (w 0x115401c814f0456 0x16202fc3cf00be 0x1e402f80b7079e 0x1660248685000e)) (q (w 0x1b4a02fc23104cd 0x16600380590df6 0xd9c01782c903d1 0x183406880fd0072) (w 0xb3a03cc4950ebe 0x1a407181d5011a 0x10c424a842d04da 0x23605c8455064a))))))))) (q (q (q (q (q (q (q (w 0xae416485c101f5 0x97c1b3802f03d2 0x2e401c808d025e 0x9b430680790176) (w 0x56203cc4950ebe 0x144c27a801f803e 0x4dc11685070a0a 0x7a41a384910572)) (q (w 0xe41b3802f05d6 0x10c424a875f0c1a 0x34403c8455064a 0xd1c15c803a811f) (w 0x97c1b3802f03d2 0x2ec05c808d025e 0x1d7c03c8039011e 0x1a14306826d092a))) (q (q (w 0x173c11c805e805f 0xf3c017805d08ee 0xdec19787fc8073 0xee1e3837d04ce) (w 0x98425b80d901e6 0x17e33682170e0e 0x164017803900ba 0xbe0248007079e)) (q (w 0x9a01cc0d106cd 0x2ec05c808d0706 0x12543af80330072 0x2cc306826d0632) (w 0x1d5a013c6af00de 0x164013805d00be 0x12400383cf005e 0x9c02787d2804f)))) (q (q (q (w 0x7a41b34027800e 0xbe068860d06ea 0x1af2019c3930455 0x1cfc0364039804e) (w 0x3e406c803a8093 0x4ac286813700d6 0x85c0ed85270a56 0xdd406886c3079e)) (q (w 0x19a436886fb0d9e 0xe4013800700ba 0xe637d85ec804f 0x1a01dc0270bc9) (w 0x7201cc0270072 0x2c407580e9014e 0x9b41db800706fa 0x10c42f1860d04fa))) (q (q (w 0x11542f380b3064a 0xe401385eb0bde 0x52c35f40078076 0x21c1664027800e) (w 0x52c363403981f6 0x13e11d80fe8077 0xd7c23283b90681 0x16624a82550f4e)) (q (w 0x2ec05c83d70019 0x1254383871f0e12 0x122a006c12d042e 0x1762b6857b05b2) (w 0x17400180b900b5 0x3b40d680090926 0x169c02c800d04be 0x1d40968217012a))))) (q (q (q (q (w 0x1440954009892a 0x1641f485a70b52 0x3624a8075025a 0x36c07781790099) (w 0xaf40ea835e809b 0x3d4025811b059e 0x14b402d80730b5e 0x1b9c395827f010a)) (q (w 0x24006804d08d6 0x1a84331812d00ea 0x2605984950d72 0x1b8a025c53d0355) (w 0x22026c261087e 0x26013800708de 0x1ae433180490019 0x11bc03781130166))) (q (q (w 0x1a840048027000e 0x3600b80068013 0x5c35540098012 0x2600486c0804f) (w 0xfe2024c3b309c9 0x16605981430256 0xb7c169808307b5 0x16405c86d909aa)) (q (w 0x76c05f831d0146 0x85c1f583050166 0x1bfc0c4858480b3 0x56c11582a70f76) (w 0x16e05982170286 0x56c0a381190481 0x2410b81db073a 0x1c082814b0206)))) (q (q (q (w 0x1ac1a2809680bb 0x443ce83dc80bf 0x3ec03280d905a6 0x17d2008c1610112) (w 0x22400880570796 0xfa426a805f0b9a 0x460b081030166 0x3ec04583cd0e29)) (q (w 0xb942e680570026 0xf40ae801100be 0x51c0dc81bb0386 0x52c059871f0742) (w 0x85c1f4810507de 0x20c20584be8023 0xb4c07183db0936 0xb9402b806503fe))) (q (q (w 0x13542af801104ba 0x2cc10b83e90db2 0x2ec05b83ef0296 0x134438f40118172) (w 0x9f40b38005028e 0x4407786e70e56 0x40c004810500ba 0x18bc38f4005800e)) (q (w 0x1b9c13f849f02a6 0x16c05d80b901de 0x76c1f58059060a 0x1ad2008c0b3042e) (w 0x44003814b000a 0x80435440058012 0x19aa002c007000a 0xec00280070296)))))) (q (q (q (q (q (w 0x1b4a002c00d000e 0x1600380050296 0x1c62008c25f013d 0xd8c0884013842e) (w 0xfac1df84930077 0x4c23583550262 0x76c09684950a86 0x1143c6403d842e)) (q (w 0xa34168833907ae 0xf42f880f30052 0x76c29380130256 0x12542a1812d042e) (w 0x1b642b940578022 0xf4c11f80f70172 0x10a43cc8791082a 0x109421387fb0346))) (q (q (w 0x12542a1805705ba 0x1dec205808280af 0x15ac02280af0f1a 0xb3416882b7067a) (w 0x3cc09b8029051a 0xf4286812b0be2 0x76c068852b0a4e 0x12542a1812d042e)) (q (w 0xbfc22f8388807b 0xb1c18d843b043a 0x1a8c01e801304be 0x76c096854300ae) (w 0x7a01ec495042e 0x1e3419c843d0036 0x1e6436b8379057a 0x149c1b384dd0a2a)))) (q (q (q (w 0xdd406886650a56 0x17440af80f8803f 0x1dc295852709ba 0x1994092822d0922) (w 0x124413e810680af 0x7c23080770f32 0xf4081849500ae 0xdd4068800708de)) (q (w 0x5da00fc0050012 0x2c14e841700ee 0x3441ba801f0532 0x1401e8665092a) (w 0x2e003846f0012 0x136c36b82b90189 0x1cd200fc52b06ce 0x15e19c825505b6))) (q (q (w 0x1dec0f483b901c5 0x125402b84610f32 0xe6402580c280b3 0x8640c882c70636) (w 0x15bc1ca807e8097 0x1342be839901c6 0x15c05c80bb02ae 0x164025801f092a)) (q (w 0x2e405d81570cca 0x2cc00fc49500ae 0x24002803d0016 0xf432f800708de) (w 0x1c002800908de 0xcd2005c007002e 0xce41eb807d0882 0xa342d1846305a2))))) (q (q (q (q (w 0x14b405f802900ce 0x70410b80d1093e 0x47a01ec70703be 0x414201844b03d6) (w 0x1c4c3b8827d0d6e 0xf40e7817303ba 0x1b2c34684b701b6 0x7040a3846f042e)) (q (w 0x9c383825d03be 0xe6425440278cda 0x9542cf80e30882 0x17c40d984190ee2) (w 0xd540b981dd01de 0x85c05c80bb093e 0x118c00d8552807b 0xc6c17f804b0662))) (q (q (w 0xf412f8191058e 0x9200dc2170172 0x104c2af82df062e 0x54c18280e30db2) (w 0x1c7c24484970736 0x6c130841f095e 0x5c355866d042e 0x2c34686cb004e)) (q (w 0x24003846f000a 0xae406781fe800b 0x149c2ae84db0ba2 0x6e15c81fe8017) (w 0x14aa012c55d09b6 0xda4019400b8016 0x1d9418c402784c2 0x155c162403382de)))) (q (q (q (w 0x1ab411782190062 0x1132018c14d0602 0x5240a782c50816 0x86c09280ab0456) (w 0x199407c80310b82 0x1bc0b280b30066 0x10443cc40318572 0x2842e18367031a)) (q (w 0xcc332803101a2 0x6403781650166 0x124423a822a807b 0x12e03082d70b86) (w 0x12c2db84750589 0x5242ab86ac8097 0x12c0688380809b 0x6401e872907aa))) (q (q (w 0x199402680f90eae 0x1bc0b280b30066 0x8ac24882d68033 0x24c0c6403d8b6e) (w 0x124c287840d026e 0x1a425d838b0abe 0x86412884750602 0x1d5c0a782c508be)) (q (w 0x59401e8019008e 0x3e402680330cca 0x1ca417a80b300de 0x2ba018c0310e66) (w 0x117c1de82d5008a 0xd9c26184c10b1a 0xc412f84950a56 0x5940238019007a))))))) (q (q (q (q (q (q (w 0x3e405980330cca 0x2d200cc04d00de 0x19b430a861707da 0x344365804d00de) (w 0x11bc00c814b0da6 0x660028009000e 0x33c02984ef03f5 0x170401c834500c2)) (q (w 0x2c0328219022a 0x199403781650e9e 0x2e0a880b30066 0x12fa018c5b90219) (w 0x634208840f05de 0x144007853103f6 0xc424e82190572 0x2e40b280330cca))) (q (q (w 0x3e059806f0176 0x133c29c81fb00c1 0x1c2c0ff85550abe 0x3c39483d508ea) (w 0x2c09980310432 0x59405c80bb003e 0x2cc019866500de 0x14ac3a880248017)) (q (w 0x2ec03780b30b72 0x7f4100400f8172 0x11bc00580b70cd6 0x6a005c0b30066) (w 0x166c2d084cf0aba 0x97c18d870b0616 0x11bc00782190016 0x1bc0b280b90176)))) (q (q (q (w 0x2e05980330cca 0x12340ff84111035 0x144114855f0a96 0x62c26b81bd0db2) (w 0x52413586ad0612 0xcc05d800b033e 0x2e03781650166 0x1940fd82ab0309)) (q (w 0x3bc1f6852f0aaa 0x196413b861700f6 0x3e05d806f0166 0x6e237804f0da5) (w 0x5c355800f0cd9 0x3e00586cb08de 0x6f400d83930451 0x3c0a4826b0d5a))) (q (q (w 0x2400380190016 0x17b2002c00500de 0x2600380050296 0x1792005c0170bc1) (w 0xce4143400f800a 0xb34168872b0822 0xa4011801981be 0x6e05980030002)) (q (w 0xefc249803b09b5 0x6c09883eb060a 0x344291852b09ee 0x181410b80b303be) (w 0x8400c401b892a 0x6605980030052 0x103420780c50ef5 0x125405280a90926))))) (q (q (q (q (w 0x400c401f842e 0x14ac279801f017a 0x6630280b3035a 0x9fc0c8809d0485) (w 0x13dc00c401f842e 0x179c00d801f0a46 0x3c00285ef0c0a 0x6c00685e08037)) (q (w 0x1762006c009000a 0x178a006c00d000a 0x131c00281530092 0x135c2f1401b800e) (w 0x1c38f81c70092 0x17640068005001e 0x342f684c70036 0x176200dc007000a))) (q (q (w 0x142f7801b025a 0x81430b400d801a 0x97414581ed042a 0x21426e80190e0e) (w 0x1c30a827d04fe 0x34004800f0bce 0x142ec80050bde 0x1e00280070016)) (q (w 0x1c004813f0bb1 0xb2002c00d000a 0x1a6a001c00301c2 0x1434a40078296) (w 0xdc040814e8013 0x85c0ed84550876 0x1a7c32e8697000e 0x1434e80050012)))) (q (q (q (w 0x2e0688040800f 0x1c4a006c1030515 0x1e6436b87bb002a 0x34c34d800d04fa) (w 0x14b4295870704ba 0x2cc34b8013035a 0x4b410b81db092a 0x2432e869f0022)) (q (w 0xaea006c005000e 0x159c11f8419019a 0x4c40428001005a 0x562000c21703b6) (w 0x8b428984ff0006 0xaec24885630ad2 0x2c066804305d6 0x18340138001005e))) (q (q (w 0x128c22a83250862 0x5c34840018d3e 0x600080038d36 0x197410b86050605) (w 0x125422a84a30ebe 0x3400080b90176 0xc0048005000e 0x1a5c00680050d3e)) (q (w 0x4241364001800a 0x16dc34a825d0c1a 0x2dc197803f00aa 0xdbc1f1875f003a) (w 0x1a4c048807102d2 0x5c1d7869b0652 0x14337869706fa 0xe00384950002)))))) (q (q (w 0x96a004c76d01d9 0x22005c0630306 0x77a004c02b0022 0x1cfc24a85430016) (w 0x2410b8301025a 0x1a4432e873f025a 0x1400186970cde 0x1434f8001000e)) (q (w 0x400285de8003 0xe1198001806a 0x9ba002c00101a9 0x280030002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2626583 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1217 96),(R (R Z2588 u113 113) u122 122),Z3991⟩,⟨(R Z296 u69 69),Z1571,Z2902,Z4093⟩,⟨(R Z613 u80 80),(R u37 Z1914 37),Z3443,(R Z613 u80 80)⟩,⟨Z990,(R u107 Z2256 107),Z3697,Z990⟩⟩,⟨⟨(R u1 Z37 1),Z1256,Z2700,Z4013⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1698 65) 101),Z3158,(R Z4134 u115 115)⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1985 101),Z3505,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1048 21),(R u106 Z2356 106),Z3816,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2776,(R Z4034 u91 91)⟩,⟨Z488,(R u107 Z1809 107),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z4153 u115 115) u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2026,Z3599,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1081 21),(R u107 Z2409 107),(R Z3902 u91 91),(R u21 Z1081 21)⟩⟩,⟨⟨Z151,Z1518,Z2824,(R Z4057 u91 91)⟩,⟨(R (R Z538 u15 15) u43 43),(R u101 Z1889 101),Z3328,(R (R Z538 u15 15) u43 43)⟩,⟨Z927,(R Z2060 u100 100),Z3642,Z927⟩,⟨(R u21 Z1144 21),Z2482,Z3931,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u96 Z1222 96),(R Z2593 u122 122),Z3999⟩,⟨(R u79 Z334 79),(R u96 (R u79 Z1587 79) 96),(R u57 Z2923 57),Z4099⟩,⟨Z618,(R u101 Z1935 101),Z3471,Z618⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z2285 37),Z3742,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨(R u1 Z415 1),(R Z1734 u42 42),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4139⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1997 101),Z3522,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1053 21),(R u78 Z2365 78),Z3821,(R u21 Z1053 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1447,Z2791,Z4041⟩,⟨(R u106 Z495 106),Z1825,(R u96 Z3306 96),Z4159⟩,⟨Z894,Z2031,Z3604,Z894⟩,⟨(R u85 Z1104 85),(R u79 Z2417 79),Z3913,(R u85 Z1104 85)⟩⟩,⟨⟨Z158,(R u96 (R u78 Z1529 78) 96),Z2832,(R Z4061 u91 91)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u101 Z1894 101),Z3382,(R u107 (R u79 Z551 79) 107)⟩,⟨Z941,(R u106 Z2156 106),Z3651,Z941⟩,⟨(R u85 Z1170 85),(R Z2487 u80 80),Z3935,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1226 96),Z2613,(R Z4003 u115 115)⟩,⟨Z353,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u57 Z2927 57),(R Z4105 u100 100)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1958,Z3488,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1036 u92 92),(R u101 Z2311 101),Z3755,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2764,(R Z4022 u100 100)⟩,⟨(R u65 Z437 65),(R u106 Z1758 106),(R (R Z3205 u122 122) u125 125),Z4143⟩,⟨(R (R u79 Z775 79) u80 80),Z2016,Z3546,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1065 85),(R u106 (R u78 Z2373 78) 106),Z3854,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),Z2797,Z4045⟩,⟨(R u106 Z501 106),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3318,(R Z4164 u127 127)⟩,⟨Z899,Z2046,Z3611,Z899⟩,⟨(R u21 Z1130 21),Z2437,Z3920,(R u21 Z1130 21)⟩⟩,⟨⟨Z173,(R u96 Z1539 96),Z2862,(R Z4080 u100 100)⟩,⟨Z567,(R u101 (R Z1904 u69 69) 101),Z3415,Z567⟩,⟨Z946,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3666,Z946⟩,⟨Z1189,Z2547,Z3981,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4007⟩,⟨(R Z400 u80 80),(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),(R Z4109 u100 100)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1969 37),Z3496,(R (R u78 Z718 78) u80 80)⟩,⟨(R Z1041 u92 92),Z2332,Z3773,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1340 u92 92) u122 122),Z2768,Z4029⟩,⟨Z462,Z1775,(R Z3210 u122 122),(R Z4148 u115 115)⟩,⟨Z830,Z2022,Z3551,Z830⟩,⟨Z1076,Z2385,Z3898,Z1076⟩⟩,⟨⟨Z146,(R u85 Z1475 85),Z2813,(R Z4051 u91 91)⟩,⟨Z512,(R u37 Z1879 37),Z3323,Z512⟩,⟨Z906,Z2053,Z3635,Z906⟩,⟨(R u21 Z1140 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3924 u91 91),(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u78 Z1545 78),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4088⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3425,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z959,(R u123 (R u107 Z2206 107) 123),Z3690,Z959⟩,⟨(R Z1203 u32 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3985 u91 91),(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1218,(R (R Z2589 u113 113) u122 122),Z3992⟩,⟨(R (R Z321 u5 5) u15 15),(R (R Z1574 u15 15) u32 32),Z2907,Z4094⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1932 101),Z3445,(R (R Z614 u80 80) u92 92)⟩,⟨Z992,(R u37 Z2278 37),Z3701,Z992⟩⟩,⟨⟨(R u1 Z38 1),Z1288,(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨Z406,Z1712,Z3166,Z4135⟩,⟨(R u79 Z761 79),(R u101 Z1986 101),Z3517,(R u79 Z761 79)⟩,⟨(R u21 Z1049 21),Z2358,Z3817,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2777,Z4036⟩,⟨(R u106 Z489 106),(R (R Z1814 u100 100) u115 115),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4154⟩,⟨(R u85 (R u65 Z862 65) 85),Z2028,Z3601,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1082 21),(R u79 Z2412 79),Z3904,(R u21 Z1082 21)⟩⟩,⟨⟨Z154,(R (R Z1521 u14 14) u32 32),Z2828,(R (R Z4058 u91 91) u115 115)⟩,⟨(R u107 Z542 107),(R u101 Z1890 101),Z3372,(R u107 Z542 107)⟩,⟨Z932,(R u57 Z2083 57),Z3644,Z932⟩,⟨(R Z1154 u151 151),(R Z2483 u80 80),Z3932,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u96 Z1223 96),Z2606,Z4000⟩,⟨(R u79 Z335 79),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u57 Z2924 57),Z4100⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1936 101),Z3472,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z2287 37),Z3746,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4018 u91 91)⟩,⟨(R u1 Z421 1),(R Z1737 u42 42),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4140 u127 127)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1998 101),Z3524,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1057 21),(R u106 Z2366 106),Z3823,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),Z2792,Z4042⟩,⟨(R u106 (R u78 Z498 78) 106),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u96 Z3310 96),(R Z4160 u127 127)⟩,⟨Z896,Z2033,Z3608,Z896⟩,⟨(R u85 Z1108 85),(R u107 (R u79 Z2421 79) 107),Z3914,(R u85 Z1108 85)⟩⟩,⟨⟨Z159,(R u78 Z1536 78),(R (R Z2854 u115 115) u127 127),(R Z4063 u91 91)⟩,⟨(R u107 (R u79 Z556 79) 107),(R u101 Z1896 101),Z3384,(R u107 (R u79 Z556 79) 107)⟩,⟨Z943,(R u106 Z2158 106),Z3661,Z943⟩,⟨Z1180,(R u57 Z2490 57),Z3936,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1227,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4004 u115 115)⟩,⟨Z373,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4106 u100 100)⟩,⟨(R u78 Z705 78),(R u37 Z1959 37),Z3489,(R u78 Z705 78)⟩,⟨(R Z1037 u92 92),(R u101 Z2317 101),Z3756,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2765,Z4025⟩,⟨(R u65 Z443 65),(R Z1761 u100 100),(R (R Z3206 u122 122) u125 125),Z4144⟩,⟨Z795,Z2017,Z3547,Z795⟩,⟨(R u85 Z1068 85),(R u106 (R u78 Z2374 78) 106),Z3866,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1458 21),Z2806,Z4046⟩,⟨(R u106 (R u78 Z503 78) 106),(R u37 Z1874 37),Z3319,(R Z4167 u127 127)⟩,⟨Z901,Z2047,Z3613,Z901⟩,⟨(R u21 Z1131 21),Z2439,Z3921,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,(R u96 (R u78 Z1540 78) 96),Z2863,Z4085⟩,⟨Z570,Z1905,Z3417,Z570⟩,⟨Z954,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3668,Z954⟩,⟨Z1194,Z2548,Z3982,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2686,Z4008⟩,⟨(R Z401 u80 80),(R u37 (R u1 Z1677 1) 37),(R u57 Z3117 57),(R Z4110 u100 100)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1970 37),Z3498,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1044 21),Z2343,Z3810,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1353,Z2769,Z4030⟩,⟨Z473,(R Z1787 u43 43),Z3227,(R Z4149 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2023,Z3553,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),Z2390,Z3899,(R u21 Z1077 21)⟩⟩,⟨⟨Z148,(R (R Z1496 u89 89) u125 125),Z2814,(R Z4052 u91 91)⟩,⟨Z515,(R u37 Z1882 37),Z3325,Z515⟩,⟨Z920,Z2057,Z3637,Z920⟩,⟨(R u21 Z1141 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926,(R u21 Z1141 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1546 78),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4090 u115 115)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1910 37),Z3427,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z962,(R u107 (R Z2218 u105 105) 107),Z3691,Z962⟩,⟨(R Z1206 u32 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3986 u91 91),(R Z1206 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z1219 96),(R (R Z2591 u113 113) u122 122),(R Z3993 u100 100)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1577 u15 15) u32 32),Z2908,Z4095⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1933 101),Z3469,(R (R Z616 u80 80) u92 92)⟩,⟨Z995,(R u37 Z2281 37),Z3703,Z995⟩⟩,⟨⟨(R u1 Z39 1),Z1293,(R u37 (R u21 Z2716 21) 37),(R Z4015 u127 127)⟩,⟨(R u1 Z408 1),Z1724,Z3167,Z4136⟩,⟨(R u79 Z764 79),(R u101 Z1988 101),Z3519,(R u79 Z764 79)⟩,⟨(R u21 Z1050 21),(R u78 Z2359 78),Z3818,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2778,Z4037⟩,⟨(R u78 Z491 78),Z1819,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4155⟩,⟨(R u85 (R u65 Z868 65) 85),Z2029,Z3602,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1083 21),(R u107 Z2413 107),Z3905,(R u21 Z1083 21)⟩⟩,⟨⟨Z155,(R (R Z1524 u14 14) u32 32),Z2829,(R Z4059 u91 91)⟩,⟨(R u107 (R u79 Z545 79) 107),(R u101 Z1891 101),Z3373,(R u107 (R u79 Z545 79) 107)⟩,⟨Z933,(R (R Z2086 u42 42) u43 43),Z3645,Z933⟩,⟨(R u85 Z1156 85),(R Z2484 u80 80),(R Z3933 u115 115),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1224,Z2607,Z4001⟩,⟨(R u79 Z343 79),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u57 Z2925 57),(R Z4101 u127 127)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1937 101),Z3473,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2299 u173 173),Z3750,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z61 u130 130),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),Z4020⟩,⟨(R Z429 u137 137),(R u106 Z1755 106),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4141 u115 115)⟩,⟨(R (R u79 Z773 79) u80 80),Z2009,Z3525,(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2367 106),Z3824,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1452 21),Z2793,(R Z4043 u115 115)⟩,⟨Z499,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z3311 u124 124) u127 127),(R Z4161 u127 127)⟩,⟨Z897,Z2034,Z3609,Z897⟩,⟨Z1128,(R u107 (R u79 Z2426 79) 107),Z3916,Z1128⟩⟩,⟨⟨Z160,(R u96 Z1537 96),(R (R Z2858 u115 115) u127 127),(R (R Z4064 u91 91) u127 127)⟩,⟨Z565,(R u101 Z1898 101),Z3412,Z565⟩,⟨Z944,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3663,Z944⟩,⟨Z1182,Z2511,Z3938,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1228 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4005⟩,⟨(R Z375 u136 136),Z1659,(R u57 Z3106 57),(R (R Z4107 u100 100) u115 115)⟩,⟨(R u78 Z706 78),(R u37 Z1960 37),Z3491,(R u78 Z706 78)⟩,⟨Z1038,(R (R Z2325 u105 105) u125 125),Z3765,Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2766,(R Z4027 u115 115)⟩,⟨(R (R Z455 u89 89) u105 105),Z1765,(R (R Z3207 u122 122) u125 125),Z4146⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2019,Z3548,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1073 85),(R u78 Z2375 78),Z3868,(R u85 Z1073 85)⟩⟩,⟨⟨Z139,(R u21 Z1462 21),Z2811,Z4048⟩,⟨(R u106 (R u78 Z504 78) 106),(R u37 Z1875 37),Z3321,(R u106 (R u78 Z504 78) 106)⟩,⟨Z903,Z2051,Z3632,Z903⟩,⟨(R u21 Z1132 21),Z2444,Z3922,(R u21 Z1132 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u96 (R u78 Z1542 78) 96),Z2869,Z4086⟩,⟨Z576,(R u37 Z1906 37),Z3422,Z576⟩,⟨Z956,(R (R u106 Z2169 106) u122 122),Z3670,Z956⟩,⟨Z1195,Z2551,Z3983,Z1195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1248 57),(R (R (R Z2697 u100 100) u115 115) u124 124),Z4009⟩,⟨(R Z403 u80 80),(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),(R Z4112 u100 100)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1972 37),Z3500,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1045 21),(R (R Z2351 u14 14) u42 42),Z3811,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1355,Z2770,Z4032⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1789 u43 43),Z3231,(R Z4150 u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2024,Z3555,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),(R (R Z2404 u15 15) u43 43),Z3900,(R u21 Z1078 21)⟩⟩,⟨⟨Z149,Z1500,Z2815,(R (R Z4053 u91 91) u100 100)⟩,⟨Z520,(R u37 Z1885 37),Z3326,Z520⟩,⟨Z923,(R Z2058 u100 100),Z3639,Z923⟩,⟨(R u21 Z1142 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3927,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1553,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4091⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3428,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z968,(R u107 (R u106 Z2250 106) 107),Z3694,Z968⟩,⟨(R u96 Z1213 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3989,(R u96 Z1213 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1220,(R (R Z2592 u113 113) u122 122),(R Z3994 u100 100)⟩,⟨(R u79 Z331 79),(R u96 (R u79 Z1582 79) 96),Z2909,Z4096⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1934 101),Z3470,(R (R Z617 u80 80) u92 92)⟩,⟨Z1001,(R u37 Z2284 37),Z3706,Z1001⟩⟩,⟨⟨(R u1 Z43 1),Z1305,(R u37 (R u21 Z2719 21) 37),(R Z4016 u127 127)⟩,⟨(R u1 Z411 1),Z1728,Z3178,Z4137⟩,⟨(R u79 Z766 79),(R u101 Z1996 101),Z3521,(R u79 Z766 79)⟩,⟨(R u21 Z1052 21),(R u106 (R u78 Z2362 78) 106),Z3820,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2790,(R Z4038 u100 100)⟩,⟨(R u106 (R u78 Z492 78) 106),Z1822,(R u96 Z3305 96),Z4158⟩,⟨Z883,Z2030,Z3603,Z883⟩,⟨(R u21 Z1085 21),(R u107 (R u79 Z2415 79) 107),(R Z3906 u100 100),(R u21 Z1085 21)⟩⟩,⟨⟨Z156,(R u96 Z1527 96),Z2830,(R Z4060 u91 91)⟩,⟨(R u107 Z547 107),(R u101 Z1892 101),Z3376,(R u107 Z547 107)⟩,⟨Z936,(R u106 Z2154 106),Z3649,Z936⟩,⟨(R u85 Z1157 85),(R Z2486 u80 80),Z3934,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1225 96),Z2610,Z4002⟩,⟨(R u79 Z344 79),(R u96 (R Z1656 u80 80) 96),(R u57 Z2926 57),(R Z4102 u127 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1938 101),Z3475,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3752,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2753,Z4021⟩,⟨(R u65 Z434 65),(R u106 Z1756 106),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩,⟨(R (R u79 Z774 79) u80 80),Z2011,Z3545,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1060 85),(R u106 (R u78 Z2368 78) 106),Z3825,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1455 21),Z2794,Z4044⟩,⟨(R u106 Z500 106),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3317,Z4163⟩,⟨Z898,Z2045,Z3610,Z898⟩,⟨Z1129,Z2435,(R Z3917 u127 127),Z1129⟩⟩,⟨⟨Z161,(R u96 (R u78 Z1538 78) 96),Z2859,(R Z4079 u100 100)⟩,⟨Z566,(R u101 Z1901 101),Z3413,Z566⟩,⟨Z945,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3665,Z945⟩,⟨Z1188,Z2541,(R Z3939 u127 127),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1239 57),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4006⟩,⟨(R Z379 u136 136),(R u37 (R u1 Z1666 1) 37),(R u57 Z3111 57),(R Z4108 u100 100)⟩,⟨(R u78 Z715 78),(R u37 Z1961 37),Z3495,(R u78 Z715 78)⟩,⟨(R Z1040 u92 92),Z2329,Z3769,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1339 u89 89) u122 122),Z2767,Z4028⟩,⟨Z459,Z1771,(R (R Z3209 u122 122) u125 125),(R Z4147 u127 127)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2020,Z3550,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2382,Z3895,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R Z1470 u157 157),Z2812,(R Z4049 u127 127)⟩,⟨(R u106 Z505 106),(R u37 Z1878 37),Z3322,(R u106 Z505 106)⟩,⟨Z904,Z2052,Z3633,Z904⟩,⟨(R u21 Z1133 21),Z2450,Z3923,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u78 Z1543 78),Z2875,Z4087⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z3424,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z957,(R u107 Z2205 107),Z3689,Z957⟩,⟨Z1201,Z2560,Z3984,Z1201⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1251 57),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4010⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),(R (R Z4113 u100 100) u127 127)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1983 u167 167),Z3501,(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1046 21),(R (R Z2354 u14 14) u42 42),Z3813,(R u21 Z1046 21)⟩⟩,⟨⟨Z88,Z1358,Z2771,(R Z4033 u127 127)⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1791 u43 43),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4152 u115 115)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2025,Z3598,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1080 21),(R (R Z2408 u15 15) u43 43),Z3901,(R u21 Z1080 21)⟩⟩,⟨⟨Z150,Z1507,Z2823,(R Z4056 u91 91)⟩,⟨(R (R Z534 u15 15) u43 43),(R u37 (R Z1888 u5 5) 37),Z3327,(R (R Z534 u15 15) u43 43)⟩,⟨Z924,(R Z2059 u100 100),Z3641,Z924⟩,⟨(R u21 Z1143 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3928 u100 100),(R u21 Z1143 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1566,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4092⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1913 37),Z3430,(R (R Z612 u80 80) u92 92)⟩,⟨Z989,(R u107 (R u106 Z2253 106) 107),Z3696,Z989⟩,⟨(R u96 Z1216 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3990,(R u96 Z1216 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
