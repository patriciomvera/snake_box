import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2544077 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123428) (lf 1761367) (lf 3244331)) (node (lf 9887797121270329483268) (lf 12550840499) (lf 193520556802128) (lf 3441009)) (node (lf 47830433718291) (lf 139100906021045) (lf 15906480301) (lf 139648446742556)) (node (lf 10551960982613777399822) (lf 745551) (lf 1720444884026638398) (lf 1597547))) (node (node (lf 4630814725) (lf 3288703013) (lf 6241869851) (lf 3178821)) (node (lf 113811198697607) (lf 846777897163456660) (lf 129757943185572) (lf 3359103)) (node (lf 118208171532435) (lf 12819325087) (lf 1144045712696787118) (lf 12080021539)) (node (lf 123705863938193) (lf 15906513101) (lf 141304358969569) (lf 15033262176))) (node (node (lf 4764917767) (lf 3288719399) (lf 53332690001951) (lf 3359055)) (node (lf 10403094675) (lf 12416524441) (lf 1071984270166999206) (lf 136349106503696)) (node (lf 6789122479188201341064) (lf 1614019) (lf 1024053) (lf 16912449571)) (node (lf 11611218085) (lf 16040714439) (lf 3514795) (lf 138555109113976))) (node (node (lf 22541666164741) (lf 16040452239) (lf 140202833862863) (lf 3490145)) (node (lf 99516339626131) (lf 16845856923) (lf 15638257833) (lf 136349643374616)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 68726792364093) (lf 13087703092)) (node (lf 15503532199) (lf 6510223377) (lf 3522841) (lf 15503532199)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 188022327394326) (lf 3473717)) (node (lf 112710479126669) (lf 1482805) (lf 123709957996704) (lf 3539313)) (node (lf 10256524826167014998022) (lf 139100905971869) (lf 8523735143) (lf 98966650126366)) (node (lf 8191075032088930599054) (lf 1794253) (lf 141304358887647) (lf 16912449603))) (node (node (lf 11074117765) (lf 7315234853) (lf 68725987057755) (lf 3293511)) (node (lf 10035389090457605750792) (lf 12819308695) (lf 1892455) (lf 3506559)) (node (lf 14429708439) (lf 17114325167) (lf 1657385143260282928) (lf 1597603)) (node (lf 303139) (lf 5436465223) (lf 141304291852512) (lf 139653010145376))) (node (node (lf 11208302727) (lf 4228243495) (lf 69825364451415) (lf 3490135)) (node (lf 14161207443) (lf 136901614280873) (lf 1908841) (lf 86871619387416)) (node (lf 828750302635278472) (lf 1459208065340948484) (lf 17181909224) (lf 98967321215016)) (node (lf 12148121765) (lf 16040714383) (lf 3293453) (lf 12148121765))) (node (node (lf 2751602697) (lf 3288719401) (lf 122610245099679) (lf 3424615)) (node (lf 99516339658901) (lf 4094124061) (lf 893035) (lf 10469269532)) (node (lf 10478164998020038606860) (lf 127008023044231) (lf 139105067180221) (lf 12080472116)) (node (lf 127005338427527) (lf 114912791199888) (lf 3309861) (lf 127005338427527)))) (node (node (node (lf 1597587) (lf 1417379) (lf 118211661586583) (lf 3350935)) (node (lf 1171471) (lf 103916265447589) (lf 140752589553824) (lf 3449251)) (node (lf 118207768879251) (lf 1135011022429847708) (lf 8523735087) (lf 126454441230366)) (node (lf 88521357631641) (lf 1679437) (lf 140204578824383) (lf 123159664394326))) (node (node (lf 13221798021) (lf 15906250925) (lf 68725987057693) (lf 3490121)) (node (lf 7674638256168252850316) (lf 104465954128038) (lf 13208364209916567142438) (lf 9663963152)) (node (lf 13745439023113) (lf 175926021685296) (lf 2056403) (lf 15033720928)) (node (lf 1466531) (lf 5302181903) (lf 3195139) (lf 138553901154406))) (node (node (lf 11208417415) (lf 12819243183) (lf 69825364418591) (lf 3293533)) (node (lf 29138736029715) (lf 4228358203) (lf 8121032807) (lf 98966247473176)) (node (lf 87421711769747) (lf 1630279) (lf 17114833147) (lf 123156577386536)) (node (lf 56628003282983) (lf 663631) (lf 3277077) (lf 56628003282983))) (node (node (lf 92919001325703) (lf 3288670225) (lf 140202699579551) (lf 3309933)) (node (lf 12147957909) (lf 8389107765) (lf 1925347) (lf 10469531676)) (node (lf 720662262378037388) (lf 5436399685) (lf 140754468946108) (lf 139650057355316)) (node (lf 10920940892388331929636) (lf 14698602707) (lf 3309863) (lf 10920940892388331929636)))) (node (node (node (lf 1409359877) (lf 1925295) (lf 122060220711062) (lf 3473729)) (node (lf 113809185431687) (lf 846777897163571364) (lf 15906709669) (lf 3187075)) (node (lf 10268893319) (lf 4228243487) (lf 140203773452463) (lf 138549069316126)) (node (lf 123705863954585) (lf 6241755205) (lf 1153061708313116862) (lf 136353804124246))) (node (node (lf 2617319431) (lf 12684992653) (lf 69825498701915) (lf 3244363)) (node (lf 1543675923) (lf 104465551376534) (lf 128108608413863) (lf 117657408552976)) (node (lf 153933305774088) (lf 21475328048) (lf 1728691) (lf 1335403)) (node (lf 29139809902597) (lf 14966989007) (lf 3293443) (lf 16912449643))) (node (node (lf 1122313) (lf 11745419407) (lf 123710025195679) (lf 3375457)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 8121032745) (lf 123155503644696)) (node (lf 837756402579759250) (lf 5839052807) (lf 17114816699) (lf 136350717116456)) (node (lf 11745435815) (lf 6510223437) (lf 3408153) (lf 11745435815))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 53332690051153) (lf 3285391)) (node (lf 12147925125) (lf 33538661785629) (lf 8389500973) (lf 10469859356)) (node (lf 1302559) (lf 1477237857080344584) (lf 69826438225983) (lf 15033983072)) (node (lf 128104447402149) (lf 1720468) (lf 3457321) (lf 128104447402149))))) (node (node (node (node (lf 1106053) (lf 8560081976655523119240) (lf 52232641372183) (lf 3309867)) (node (lf 86321394720901) (lf 12148170899) (lf 141302345490641) (lf 3457393)) (node (lf 17044108140551) (lf 139100906021021) (lf 139104127393965) (lf 10603487262)) (node (lf 10551960982613777367054) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 1925315))) (node (node (lf 10000343173) (lf 4094042157) (lf 16846151899) (lf 3227973)) (node (lf 113811198828687) (lf 12819308723) (lf 127558517031076) (lf 3383707)) (node (lf 14429642899) (lf 17114325179) (lf 7449747505) (lf 12080930868)) (node (lf 123705863905425) (lf 14027432077) (lf 141304224751841) (lf 15772418144))) (node (node (lf 4765048839) (lf 4228259887) (lf 69825498701903) (lf 3359063)) (node (lf 12013707411) (lf 16711622825) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 720660063086346376) (lf 1630403) (lf 2039929) (lf 16912769148)) (node (lf 99517145063557) (lf 13893165199) (lf 3547567) (lf 139654620758136))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 123710025097375) (lf 3514795)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 136904835915945) (lf 138548666662936)) (node (lf 51131384569877) (lf 127008023109831) (lf 1711436585126035516) (lf 117659824472116)) (node (lf 127004935774343) (lf 123709085573265) (lf 3522845) (lf 127004935774343)))) (node (node (node (lf 1335431) (lf 385069) (lf 1540282755446259734) (lf 3506485)) (node (lf 95118293049477) (lf 33538661720085) (lf 140752589668512) (lf 3252619)) (node (lf 10256777031044682629126) (lf 139100905906333) (lf 7449927759) (lf 10603749406)) (node (lf 8191210140627843104918) (lf 1794255) (lf 141304358887615) (lf 16913031292))) (node (node (lf 13221601413) (lf 7315365933) (lf 53332555816989) (lf 3375433)) (node (lf 6493974569610265067656) (lf 12416508055) (lf 61029808136231) (lf 3539327)) (node (lf 14429642887) (lf 17114325151) (lf 1657385142991847472) (lf 14362001443)) (node (lf 319523) (lf 6376005711) (lf 141304157634784) (lf 15435915366))) (node (node (lf 13355786375) (lf 7449468967) (lf 52232909938719) (lf 3539287)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 8121032807) (lf 10200834072)) (node (lf 828750302635262088) (lf 1679557) (lf 140754200363192) (lf 11274838056)) (node (lf 12148056197) (lf 8781650092566125265038) (lf 3293455) (lf 12148056197))) (node (node (lf 2751668233) (lf 401455) (lf 140202699612319) (lf 3457383)) (node (lf 10537345173) (lf 8389107771) (lf 909419) (lf 10940022812)) (node (lf 88521223397525) (lf 1035945575865442498) (lf 141304224653501) (lf 15772057652)) (node (lf 15503515783) (lf 1761491) (lf 3326245) (lf 15503515783)))) (node (node (node (lf 873787397950718084) (lf 1532077) (lf 122060220809414) (lf 3375425)) (node (lf 9961593105863934074886) (lf 103916265447573) (lf 1892579) (lf 3473785)) (node (lf 87421443301511) (lf 1564735) (lf 69826438291535) (lf 10604077086)) (node (lf 88521357631633) (lf 5436448837) (lf 1153061709118554334) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 12839492372788972978204) (lf 3539273)) (node (lf 7674638256168252850312) (lf 104465954128022) (lf 1612345848116068390) (lf 92368640737296)) (node (lf 153933305790484) (lf 21475344444) (lf 2056371) (lf 15435874339)) (node (lf 1859747) (lf 7449862223) (lf 3227907) (lf 139653412798566))) (node (node (lf 13355901063) (lf 11879702671) (lf 105785658223678075989245982) (lf 3342685)) (node (lf 15944596496389) (lf 4228341787) (lf 66527500754985) (lf 10201096216)) (node (lf 102815008792731) (lf 5839118407) (lf 16980599003) (lf 126455112319016)) (node (lf 56627600613383) (lf 6510223439) (lf 3211543) (lf 56627600613383))) (node (node (lf 84122371432581) (lf 401449) (lf 140202699514015) (lf 3342701)) (node (lf 99516339626117) (lf 4094009373) (lf 2056427) (lf 117658213859356)) (node (lf 846764701413228692) (lf 5436399625) (lf 139105000063164) (lf 14362001475)) (node (lf 10920940888539839889416) (lf 14430134419) (lf 3326247) (lf 10920940888539839889416)))) (node (node (node (lf 4630585349) (lf 1532067) (lf 999917328870719638) (lf 3506497)) (node (lf 96217938927759) (lf 846777897163571348) (lf 15637979301) (lf 3219847)) (node (lf 118207768879239) (lf 8523341871) (lf 131407143362735) (lf 139648580960286)) (node (lf 123705863954577) (lf 7315497029) (lf 1148555359906676926) (lf 138552827412566))) (node (node (lf 4764803079) (lf 15906349229) (lf 53332690034719) (lf 3260747)) (node (lf 1812111379) (lf 12416622761) (lf 127008828350631) (lf 123154966773776)) (node (lf 101715631349911) (lf 1597507) (lf 137454121795762) (lf 1925283)) (node (lf 10773132750418740527108) (lf 16040730831) (lf 3326211) (lf 16913358972))) (node (node (lf 22541666164743) (lf 16040452263) (lf 123710025162959) (lf 3408225)) (node (lf 86321931657363) (lf 16845873339) (lf 860201) (lf 126454038577176)) (node (lf 981871590655615122) (lf 6912794631) (lf 16846119099) (lf 138549740404776)) (node (lf 96218610196615) (lf 794705) (lf 3424537) (lf 96218610196615))) (node (node (lf 756688309476966532) (lf 97318390276241) (lf 193520556818524) (lf 3309935)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 13429788191944845393964) (lf 15771861020)) (node (lf 52231030431767) (lf 1477237857751449608) (lf 210015244632158) (lf 15435874371)) (node (lf 128104447402121) (lf 14094467220) (lf 3506473) (lf 128104447402121))))) (node (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 188022797295686) (lf 3326251)) (node (lf 95117487743109) (lf 1532083) (lf 141302345490593) (lf 3482023)) (node (lf 47830836387863) (lf 103915996946589) (lf 1135037413930401964) (lf 10940039198)) (node (lf 122608365609119) (lf 1695949) (lf 141304358985967) (lf 16643981379))) (node (node (lf 11074084997) (lf 7315267629) (lf 16846119067) (lf 3293509)) (node (lf 1187857) (lf 12416606375) (lf 129757540286628) (lf 3441023)) (node (lf 10671546503) (lf 140200551866527) (lf 1657385143260479568) (lf 1597475)) (node (lf 1008894837821505680) (lf 15906480325) (lf 141304291885304) (lf 136354475212896))) (node (node (lf 9597689991) (lf 3288719375) (lf 53332689936415) (lf 3424599)) (node (lf 14161191059) (lf 16711622809) (lf 1071984270166769830) (lf 139647641436176)) (node (lf 828750302635278484) (lf 1728707) (lf 25233924200) (lf 17046683683)) (node (lf 12148088997) (lf 16040845519) (lf 3383707) (lf 139654889193596))) (node (node (lf 2751537157) (lf 1450033) (lf 140202833862815) (lf 3539297)) (node (lf 12147925139) (lf 1548349) (lf 16712016041) (lf 139648178307096)) (node (lf 10478020865789331144716) (lf 118211393151111) (lf 141304224768237) (lf 123157382692916)) (node (lf 11745419399) (lf 123709085556881) (lf 3522847) (lf 11745419399)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3522869)) (node (lf 112711552835717) (lf 1387141674136010772) (lf 1153045214564843680) (lf 3375481)) (node (lf 87421443301523) (lf 851282596235411612) (lf 7449927727) (lf 117658348077086)) (node (lf 8191210140627843072142) (lf 1925327) (lf 141304358756543) (lf 17046683715))) (node (node (lf 11074183301) (lf 11879686309) (lf 68725987057741) (lf 3424585)) (node (lf 7674566190327676371080) (lf 12819259559) (lf 1612349146718330950) (lf 85771570872336)) (node (lf 7895918115861830975622) (lf 140200551768223) (lf 1657384043480219696) (lf 14362632278)) (node (lf 1351843) (lf 7449747535) (lf 3162371) (lf 15772467302))) (node (node (lf 11208351879) (lf 7449600047) (lf 69825364418639) (lf 3178845)) (node (lf 1220629) (lf 136901614182553) (lf 860263) (lf 10939990040)) (node (lf 32437673631771) (lf 13758931077) (lf 17181909176) (lf 13087604776)) (node (lf 6641602578041397330052) (lf 1712209) (lf 3326223) (lf 6641602578041397330052))) (node (node (lf 84122371432583) (lf 3288703017) (lf 140202699579599) (lf 3506535)) (node (lf 99516071190661) (lf 4094074925) (lf 1941739) (lf 92369446043676)) (node (lf 103914386186389) (lf 963883583311200390) (lf 140754468946156) (lf 136351522422836)) (node (lf 8486285992611741450374) (lf 1794259) (lf 3211559) (lf 8486285992611741450374)))) (node (node (node (lf 1089541) (lf 1433763) (lf 122060220809366) (lf 3408193)) (node (lf 87420906365063) (lf 101716973625493) (lf 15235326117) (lf 3506553)) (node (lf 10671562903) (lf 4228341791) (lf 110621361574202983892762670) (lf 15771877406)) (node (lf 123705863954589) (lf 6241787981) (lf 1153061709118554302) (lf 14362173526))) (node (node (lf 1105927) (lf 11611185293) (lf 1826911) (lf 3162443)) (node (lf 7674638256168252833928) (lf 101167016493206) (lf 13208364209916567142438) (lf 98965710602256)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 1859795) (lf 15436374118)) (node (lf 1351717) (lf 100949364644900102929432590) (lf 3252619) (lf 16643981419))) (node (node (lf 13356032135) (lf 16040468655) (lf 123710025195735) (lf 3211615)) (node (lf 29139004497941) (lf 12819341499) (lf 7047274537) (lf 13087473688)) (node (lf 120407194837147) (lf 6912860231) (lf 16980598971) (lf 11275165736)) (node (lf 10846892702916925472774) (lf 6510223437) (lf 3277079) (lf 10846892702916925472774))) (node (node (lf 92918464454789) (lf 3288670225) (lf 9371954918371161129118) (lf 3162479)) (node (lf 10537312389) (lf 8389107757) (lf 1941613) (lf 123155772080156)) (node (lf 846764701413228684) (lf 5436383241) (lf 140754468831420) (lf 14362894422)) (node (lf 10920940892388331929608) (lf 14161584277) (lf 3375401) (lf 10920940892388331929608)))) (node (node (node (lf 2483200005) (lf 1053944579064430754) (lf 1794139) (lf 3522881)) (node (lf 96217938911367) (lf 828761849185206420) (lf 15906414757) (lf 3391869)) (node (lf 14429659287) (lf 8523341855) (lf 140203773255855) (lf 11274616867)) (node (lf 88521223381137) (lf 7315628109) (lf 141304359002361) (lf 139652339056726))) (node (node (lf 1543626759) (lf 8707709976289488437388) (lf 53332690001999) (lf 3293515)) (node (lf 1812127763) (lf 12416622745) (lf 131407143297191) (lf 126453501706256)) (node (lf 101715631349909) (lf 565315) (lf 1024121) (lf 16643981347)) (node (lf 99517413531813) (lf 14027448463) (lf 3350935) (lf 17046683755))) (node (node (lf 1677795335) (lf 12819226767) (lf 140202833862871) (lf 3440993)) (node (lf 99516071190675) (lf 12819325083) (lf 8121032745) (lf 10201423896)) (node (lf 981886983818403986) (lf 56630687948871) (lf 9372081034554964132026) (lf 139649252048936)) (node (lf 127005338443943) (lf 6510223377) (lf 3473689) (lf 127005338443943))) (node (node (lf 756688309946753158) (lf 97318457409704) (lf 1585320401457348688) (lf 3342703)) (node (lf 1237015) (lf 68723570745373) (lf 16980484301) (lf 136349911810076)) (node (lf 10551960965571011592206) (lf 1477237857751433224) (lf 210015244632126) (lf 15436636262)) (node (lf 128105521160357) (lf 14094467220) (lf 3522857) (lf 128105521160357))))) (node (node (node (node (lf 1597573) (lf 8560118009301034123400) (lf 188022797295638) (lf 3391797)) (node (lf 95118293082253) (lf 1466515) (lf 140752589668560) (lf 3506545)) (node (lf 47830433718279) (lf 139100905971885) (lf 1957999) (lf 92369580261406)) (node (lf 7010483411371519295630) (lf 1679555) (lf 141304358985919) (lf 16644595832))) (node (node (lf 13221568645) (lf 4094009381) (lf 1126021967331868826) (lf 3342661)) (node (lf 44533509398537) (lf 12819308711) (lf 129757942939812) (lf 3473791)) (node (lf 118208171532423) (lf 12819226783) (lf 1657385143260479536) (lf 1335363)) (node (lf 1335331) (lf 1695823) (lf 141304291885280) (lf 138553498501216))) (node (node (lf 10134560903) (lf 7449485359) (lf 69825498701855) (lf 3473751)) (node (lf 12013723795) (lf 101716973658265) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 828746454143238280) (lf 1613893) (lf 141303956185273) (lf 17046986878)) (node (lf 11342749829) (lf 14966972559) (lf 3178765) (lf 11342749829))) (node (node (lf 1677860873) (lf 3288719401) (lf 140202699612375) (lf 3359079)) (node (lf 86321931657349) (lf 4094124085) (lf 136355080093864) (lf 86871887822876)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 141304224768189) (lf 126455917625396)) (node (lf 15503581351) (lf 123159329751244) (lf 3178789) (lf 15503581351)))) (node (node (node (lf 1335443) (lf 1433773) (lf 122609976631495) (lf 3326271)) (node (lf 918828892453707908) (lf 103915996995733) (lf 1153045214564843680) (lf 3424633)) (node (lf 10268893331) (lf 1135011022429913260) (lf 8523735119) (lf 123155906297886)) (node (lf 8191210140077751713934) (lf 1053962173398220994) (lf 140204578824415) (lf 17047249022))) (node (node (lf 13221666949) (lf 12685025453) (lf 53332555702301) (lf 3457353)) (node (lf 7674638247921714299016) (lf 12819161239) (lf 1612349146718330918) (lf 86871082516496)) (node (lf 1253401) (lf 1144019321196232862) (lf 2056419) (lf 15033172003)) (node (lf 1368227) (lf 6375989319) (lf 3187075) (lf 136354877866086))) (node (node (lf 13355835527) (lf 11879702695) (lf 52232641437727) (lf 3277149)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 7047274537) (lf 92369177608216)) (node (lf 50029859676187) (lf 1613957) (lf 16712007864) (lf 117659019165736)) (node (lf 1368103) (lf 6510223439) (lf 3522833) (lf 1368103))) (node (node (lf 92918464454791) (lf 401453) (lf 122609976598687) (lf 3539303)) (node (lf 10268876933) (lf 4094074909) (lf 1958123) (lf 98966515908636)) (node (lf 103914654638229) (lf 1035941177349128326) (lf 1153060609606910140) (lf 138550545711156)) (node (lf 1384489) (lf 1728659) (lf 3227943) (lf 1384489)))) (node (node (node (lf 872488965) (lf 1532079) (lf 118211594469526) (lf 3440961)) (node (lf 96216999387271) (lf 103915996881045) (lf 15906709701) (lf 3539321)) (node (lf 118208171548823) (lf 8523341883) (lf 140203773452495) (lf 136350046027806)) (node (lf 88521357598865) (lf 7315529805) (lf 1153061709118423230) (lf 15772336214))) (node (node (lf 1543577607) (lf 15906218149) (lf 53332690034775) (lf 3195211)) (node (lf 1204243) (lf 104465954029718) (lf 131407277777095) (lf 9664225296)) (node (lf 153933305790472) (lf 21475344432) (lf 1859763) (lf 1925155)) (node (lf 29140078370853) (lf 14027448519) (lf 3260675) (lf 16644923512))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 140202833862875) (lf 3318163)) (node (lf 29138736029701) (lf 12685107379) (lf 991337) (lf 117657945423896)) (node (lf 120409073885339) (lf 6912925767) (lf 17114816731) (lf 15771959336)) (node (lf 10847144907794593103878) (lf 663629) (lf 3375385) (lf 10847144907794593103878))) (node (node (lf 92919001325701) (lf 401425) (lf 1843297) (lf 3211631)) (node (lf 12147990677) (lf 8389107741) (lf 8389501005) (lf 126454307012636)) (node (lf 846764701413179532) (lf 1477237857751449668) (lf 2089087) (lf 15033172035)) (node (lf 10920940892388331913224) (lf 1720516) (lf 3424553) (lf 10920940892388331913224)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 6376104027) (lf 3547567)) (node (lf 113810124955783) (lf 846776247694688404) (lf 129757943185604) (lf 3416479)) (node (lf 10671546515) (lf 11732696719070832476190) (lf 1076488969238724782) (lf 11275624488)) (node (lf 123705863938201) (lf 14027432133) (lf 141304359002337) (lf 126458870415456))) (node (node (lf 2617434119) (lf 1433647) (lf 69825498701911) (lf 3342667)) (node (lf 10134659219) (lf 16711622837) (lf 1071984270166999238) (lf 15771762704)) (node (lf 101715094446217) (lf 581699) (lf 991285) (lf 16644333688)) (node (lf 95119098552453) (lf 14966972615) (lf 3416479) (lf 17047576702))) (node (node (lf 2751537159) (lf 16040583343) (lf 123710025162911) (lf 3473761)) (node (lf 10268876947) (lf 12550824091) (lf 16712016103) (lf 15771828248)) (node (lf 981886983952621714) (lf 56630687883271) (lf 2072701) (lf 12080144436)) (node (lf 11342766215) (lf 663569) (lf 3490073) (lf 11342766215))) (node (node (lf 756688309946753156) (lf 1482931) (lf 193520556818512) (lf 3375473)) (node (lf 17044108140563) (lf 103916399665309) (lf 16980484269) (lf 138548935098396)) (node (lf 10551960982613777399830) (lf 647245) (lf 210015244501054) (lf 1925187)) (node (lf 6789194545579406164104) (lf 1605780) (lf 3162411) (lf 6789194545579406164104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca3e3c3570809 0x1a4432e47c985ca 0x9fc15947cb8bb6 0x63402983ca8f9b) (w 0x94412a815f08c6 0x190c20543cb842e 0x1f3e09b85d70b8a 0x110420547d18882)) (q (w 0x1f5623684128fa7 0x18ac3ebc6a30c85 0x1a7634f869c8fb3 0x15f23edc5370981) (w 0x71414f47dd8a12 0x1f8629c83f50fbf 0x5623f1c5310b25 0x57a060c16b0182))) (q (q (w 0x5660b8817705b2 0x101c0afc7d70bad 0x118c22c838e82d7 0xbc07180128fcb) (w 0xfe23f3c3f707f2 0x1fae2b687e98a62 0x1a823f6c5510ad9 0xa140ae47ef8d46)) (q (w 0x4143e947f1850e 0x1fce2ce87ec8fa7 0x1fd63b6876f0ee2 0x5223fbc2c90a9d) (w 0x3c41fc47f98332 0x1ff634d86368ff7 0x19623ffc5510ae1 0x200e35088018d46)))) (q (q (q (w 0xb2c3ac480588fe 0xc1c2b84807858e 0x1522404c59f0aa2 0x11c420a480b8b3a) (w 0x1d8c384877107d6 0x19ac3428646901b 0x204619582b6901f 0x190a409c32b0565)) (q (w 0x205620288019002 0x198240bc1e10985 0x206e30d88198cc6 0x207e19a881d88fe) (w 0x2086354881908f9 0x1aa2411c45f0829 0xb343b645c18b82 0x15ba403c8070e92))) (q (q (w 0x9fc40948258aa2 0x20a63518612904f 0x422415c59f0ffd 0x3c437741098ba6) (w 0x20b60c881888ba7 0x1d22417c4f50ae5 0x1a8c33f483181e2 0x1dc241ac6671067)) (q (w 0x196423f483781e2 0x180c32b863c9073 0x4a41dc20d0706 0xec4202483d81ca) (w 0x8342de86048763 0x20fe1f583f88c0b 0x872420c3090ae1 0xc4c19b48438aaa))))) (q (q (q (q (w 0x174e07585d2908b 0x1d22423c27f0535 0x872424c2bd0582 0x1a7c303484b845a) (w 0x1cfc3c38012909b 0x213e0ec82b68f0f 0x1a82428c3230439 0x214e19b88299052)) (q (w 0x105a42ac59d0a95 0x6bc10248578a72 0x1a443474859835a 0x50a42dc6170d1f) (w 0x1a8c333485d833e 0x218629c82b490bf 0x832431c553084d 0x20cc35046038c06))) (q (q (w 0x20ce41487dc8d43 0x21962e28643080d 0x21a623f88678cb2 0xad2074c0e90295) (w 0x4a435c1af0362 0x21b63c78119021e 0xffa41ec0f91079 0xd3c1fd486f805a)) (q (w 0x21ce1f5841490e3 0x21d616282bf0da1 0xfda43bc5410dc5 0x78436748798696) (w 0x21f6073814a90f7 0x21fe2fb86910c2d 0x184c440c2730671 0x10fc20286430b8a)))) (q (q (q (w 0xa9c367859b0dca 0x220e2a783510586 0x16fc0da86070519 0xf6c23f865b0942) (w 0x159437280cd087e 0x1524177859d07f2 0xefc44188770a62 0x1541a1840106da)) (q (w 0x2fc00945bf85de 0xfdc1fc8415005e 0x14ea441c3eb0846 0xfac1c78883054a) (w 0xd0c2df86d706c6 0x12ec25e8055035e 0x1b4425c854f0dbe 0x220e1f588788b7f))) (q (q (w 0xd0c2df838506da 0x14c43f345bf80aa 0x1b1c02a81af0686 0xfac3f348858b7e) (w 0x1540d7834306da 0x221e1a383768fcf 0x136c2e283ff0c56 0x4c32180f507b6)) (q (w 0x1b941f7843f080a 0xa9c152859b0a76 0x1540d783510686 0x12e42a784bb097a) (w 0xd8c36b83bf110a 0x21ec2df86c70fce 0x16fe17b8338854f 0x1a94322c6910c89)))))) (q (q (q (q (q (w 0x21d243dc4050fcf 0x12e42a782a70512 0x221618e8336854f 0x18b2321c6430809) (w 0x222e32e88898d22 0x223e23f888d86f6 0x16ca448c5510b25 0x224e00086010d16)) (q (w 0x872321c43f0c85 0x1a442fb4895860e 0x225244cc681112f 0x226e14d88958602) (w 0xaca44ec81908fd 0x161e143853b0b0e 0x101244fc27f0539 0x55421348a1887e))) (q (q (w 0x229627e84a09147 0xc0e181830b0439 0x111c23f88030afd 0x16f42dd48a7863a) (w 0x16f614180ca8b77 0xa6c19082330439 0x22a613f87cd053a 0x14ea070c0e10025)) (q (w 0xfc42ad88ab850a 0x22b633186488ab7 0x872457c3130afd 0x154c29d48b1850a) (w 0x11ec40d83329167 0x205640a847a916b 0x152245bc3db0901 0x156410e48b98972)))) (q (q (q (w 0x1f4608287d09177 0x22f635b81930de1 0x17ec45fc6630c61 0xf6c0fa837b1183) (w 0x1782461c27309b6 0x231609c85e18b86 0x2463c3e108fd 0x230a2d9c5b50b66)) (q (w 0x54c0c545b580d6 0x232e07e81329193 0x6bc0f388b10565 0x233e13f8298919b) (w 0x8722fec5c30bf9 0xc4c2be48d183ba 0xf6c26d837a91a7 0x183246bc06b11ab))) (q (q (w 0x224c10645c38b86 0x224e0e488ce8c1b 0x120246cc2bf113d 0xf6c1bb48db9116) (w 0x1806300820c91bb 0xe0a46fc06b06f1 0xbfc10e46398c72 0x1a1434142ff860a)) (q (w 0x2352470c65f0d07 0xdda46dc3db11b6 0x11ac45148e39116 0x1a7c2ec48e58aae) (w 0xb414d46078c0e 0x96012807a8d3f 0x18ba03dc2330535 0x239e2ee862f8d0a))))) (q (q (q (q (w 0x222c23f48e98272 0x23b615f88ce91d7 0x23be03580670d65 0x23a603588e911a9) (w 0x23c609c87cb0901 0x1282479c2bf0f99 0x16b400048f589fe 0xb407045ad8b5e)) (q (w 0xafc17f88ed0536 0x1a142fc40e184fe 0x15ea47bc5dd0b5f 0x102a2e0c6490b82) (w 0x2fc2c3464981fa 0xa6c0168013018a 0x161e13f82bf11da 0x38245dc4f31175))) (q (q (w 0xe3a070c1af03ce 0x1a442ed48f982aa 0x4ca47dc6170bb7 0x165247ec0fd019a) (w 0x18c09c48ff8aa2 0x2352481c0d71203 0x1d3a475c3db11d6 0x73c1a889058b6a)) (q (w 0x12e42a782ab10e6 0x10d421f890783c2 0x19642e286429213 0x16d22e2c3db08fe) (w 0xd442e2464386a2 0x23ae03588ea8b8b 0x13cc2a98879071d 0x24141df840f0a76)))) (q (q (q (w 0xd441a185c5120e 0xa9c48484bb039e 0x12e42a782a503c2 0x7842da875c881f) (w 0xa9c0e78351081e 0x226a207c8b90b3a 0x153a2e2c1af04fe 0x12e43fb489b857e)) (q (w 0x24161a784a28fef 0xfbc14f80310025 0x20f41fc83ff0a72 0x242647d8136920f) (w 0x4da485c06b0672 0x12e444d490d80d6 0x2446195859a921f 0x1541b6c34306d9))) (q (q (w 0x24560a881729227 0x11fa48bc0870161 0x4da400c40b1002 0xd3c1ff48e791ce) (w 0xa9c0e786429233 0x150420781e10eb6 0x190e223857e881f 0x246e3a7843f0eb9)) (q (w 0x24761f782870a75 0x32e07181510195 0x73c20785b50e91 0x78448782a706a2) (w 0x103e4628664854f 0x1984331861b1101 0x1986162854e8b6b 0xf9a153c2a70972))))))) (q (q (q (q (q (q (w 0xe8e05980ab0746 0xfe2462c6a30be9 0x5540b9490f87de 0xb8416f853a923f) (w 0xe0c3fe865485c3 0xb64187445388a6 0x1564191859a861f 0x195607e84088647)) (q (w 0x153a3fec2770669 0x8cc18849218596 0x23642c383231247 0x1541a181af01c2) (w 0x1d92070c4bd0976 0x15043d343238a82 0x23e22c3c7650977 0x1f940c6818b0786))) (q (q (w 0x15043e247e58686 0x1ea4492c5a311f3 0x1282493c8b9054e 0xffa494c4a3074a) (w 0xb94483492b868e 0x17dc34886170672 0x73c03584db03ea 0x1b9402a8343035e)) (q (w 0xb243ae82731242 0x249c3b884b90a9e 0x249e27a8526920f 0x161a44cc89903e9) (w 0xa9c2ce84b91242 0x161e45c89070b42 0x4d406680e10645 0xefc2ce87a70f46)))) (q (q (q (w 0x7d42fc86850bba 0x1b6426d827300d6 0x168415381cf0b0e 0xce2070c8b9120e) (w 0xcac479876505e2 0x38407e81050e1e 0x7d42fb86910c2e 0xd8c3c8806b09b6)) (q (w 0x9cc2ce87a7039e 0x241c2d085870db2 0x12ea070c2a71172 0x22e448385a10b3a) (w 0x38448944bb854e 0x17de1f583fa81c3 0x18c41bc8347107a 0x136c0fa85fb0cc6))) (q (q (w 0xd0c1a880e100d6 0x73c2c386d904e6 0x12ec3b28055035e 0xa9c45c89070b42) (w 0x1e9c3fb832281c3 0x168407087510b3a 0x38615388b9120e 0xc8e228831d0afd)) (q (w 0x12ee16281150565 0x136c0fa88f70271 0x1ac0fa458780d6 0x4b22fdc4db0bf3) (w 0xdea318c00f0016 0x26c05947f787be 0x241e284857a9173 0x15ec350c6a10a55))))) (q (q (q (q (w 0x24b634886a49227 0x24be1078213065d 0x137c498c4930985 0x24d628c821c9267) (w 0x23b249bc45b0825 0x105a34fc27f0d3e 0x105a49cc12307e6 0x48c3c3493b87d6)) (q (w 0x24fe2328596927b 0xad24a0c3df0d69 0x14824a1c05300aa 0xd0c41e49458782) (w 0x149c41a84ac907b 0x252624984c0928f 0x7b24a5c6910d01 0x14e443082b304ae))) (q (q (w 0x253e33f852a929b 0x160a4a8c0490291 0x160e33486910d4a 0x12ba4a9c0f10539) (w 0x24b433445838b06 0x19ae342866a925b 0x131a333c8c50ccd 0x114438c468586a2)) (q (w 0xad2462c79b0f8a 0x5124aac4170972 0x153a4abc1490046 0xb54491495989be) (w 0xa6a491c29d0536 0x252c316495b81e2 0xac24a5c52d0c5b 0x1f5c346495d83ce)))) (q (q (q (w 0x54c171495f880e 0x258e0a9817292c3 0x212a4a8c05112a1 0x12c261484b84a2) (w 0x259e29b829892cb 0xdf24b4c34706f9 0x14dc14e496b87be 0x16ee2dd800092db)) (q (w 0x6324b7c1eb0569 0xb5419749718136 0x2146194885092e7 0xa724bac2170621) (w 0x96c15849778396 0x1544194859512f3 0x1f3412b82b492f7 0x20a42c0497d84fe))) (q (q (w 0x2606284833512ff 0x1424295862d06f5 0x25f44b9498387be 0x1ec14e49738f9a) (w 0x261622e841480f7 0x26024c3c2731301 0xada4c0c451063a 0x149a4c4c1cf0626)) (q (w 0x12140a4498b8a12 0x2636283859a890b 0xcd430ec61f0c39 0xc7419a498f8d56) (w 0x264e18982b09323 0xc9c15b82590319 0x265e42887cc932b 0x12ca014c02902ed)))))) (q (q (q (q (q (w 0x1f9c203499986ae 0x25ca3f3c4510646 0x9fc14d897d1152 0x9fc4bd889492e7) (w 0x266e02882b092f7 0x1792334c6910cd1 0x4540a245e58c3e 0x267624b856c8d23)) (q (w 0x214a4cfc61d066d 0x204a429c323063a 0x165a4d0c27f022a 0x268e45d821d064a) (w 0x15724d2c4510afd 0x13bc28f455d89e6 0xdae1a1836a8a3f 0x7b21b7c34306dd))) (q (q (w 0x13bc29041ed835e 0x141627685048a43 0x26820e6c1ad0399 0x6b442549a1857a) (w 0x251627789449097 0x75227dc4e909f5 0x6ac0eb41d58356 0xd2619e834883af)) (q (w 0x14521b0c33f06c1 0x6a40dd451589d6 0x21b63a3886c8377 0x1f9234fc2bf0d3d) (w 0x11341d847e5832a 0x94e12983ca8763 0x260a1e5c97d1151 0x16e400048a9899a)))) (q (q (q (w 0x16c62d880008b73 0x832000c5b70001 0x18d41c1420d8bfe 0x17fe31b83828b6f) (w 0xe0a31ac63b0705 0x18fc1c146378c7a 0x1a8c32083b48707 0x177e33185de876b)) (q (w 0x173a2f1c61f0bc5 0x1a6433a45cf8c3e 0x83634c820c8c3f 0x16c22dbc6990b6d) (w 0x1a6c2ff45b18d36 0x17be34585ee8bff 0x2311c68b0c45 0x19e431a40018cf2))) (q (q (w 0x172632b85c88c6b 0x18922e5c6570b95 0x195c31446258cae 0x18ee32b86508c53) (w 0x18da2dcc6570b71 0x184430746378cae 0x173630885cc8c1f 0x17ca2f5c6110bd5)) (q (w 0x1e0c00945f38c22 0xd161a280128c23 0x4a1a0c3410025 0x1e04009463d8e4a) (w 0xcee19d80128c7f 0x4a1a1c3430025 0x1d340094387870e 0x19463c580128c83))))) (q (q (q (q (w 0x4a32bc78f0025 0x1df400946638eea 0x19e636a80128ceb 0x4a345c7790025) (w 0x441c740138ec2 0x1a66394838e8023 0xe3a003c007071d 0x1cec34c400d801a)) (q (w 0x184639d8610871f 0x18fa31ec1a70c79 0x1c9c19d463f8e72 0x190638f86408677) (w 0x195a328c7430ca1 0x1cb433146578e8e 0x19d639a86748cc7 0x1a2a33cc6cd0cf1))) (q (q (w 0x1c8c009468b8e62 0x1a6646682b68027 0x1bfa129c00904a5 0x1e1a34dc2ef05e2) (w 0x1edc003800d0022 0x46408783408d47 0x46408787868dab 0x1ca611d85708e4b)) (q (w 0x156403d83110535 0xa0c14e473b8a66 0x2144159474d838a 0x1dd642d83328ec3) (w 0x1de606f80ef0c81 0x18da3bec3570ecd 0x1d9a227c44f0896 0x70c14e47818a12)))) (q (q (q (w 0x1bba3c5c27f0f07 0xd123c7c2f105ee 0xd02466c86103be 0x260e1ff87fb07de) (w 0x1f224d3c1e10981 0x141c2be49a989ea 0x105a4d5c52f098e 0xb9419c49ad81fa)) (q (w 0x26c60168298935f 0x210a4d9c3db06f9 0x210e2ba85710462 0x18360e881d30c19) (w 0x149a4dac5510b2d 0xf641c149b78a0e 0x14cc2b949b987a6 0x26f629884169377))) (q (q (w 0x4e2291c5230b01 0x20bc29649bf81a6 0x14ac2bc847e9383 0x13a427585269387) (w 0x6ac0d481f0938b 0x11a41f888a2938f 0x1a244e149c98aa6 0x42ea49c38cca)) (q (w 0x19c427d410b8216 0x16bc34945d58c6e 0x272e21c847a8ce3 0x15c24e6c4670d45) (w 0x2540c649cf8aaa 0x600085d093a3 0xfac2e8c0f707f1 0x272e21589ca93a7)))))))) (q (q (q (q (q (q (q (w 0x1a8a4eac509095d 0x16e24ebc46f08d2 0x3432b49d9819e 0x14924edc7bf000e) (w 0x14924eec4e909d6 0x1fbc2bf49df8766 0x484093878693c3 0x24f6095893c93c7)) (q (w 0x279612182470af9 0xa7a4f3c0cd0271 0xcac4da49e984fe 0x27b6094887293d7) (w 0x19424f7c0fd10e5 0x7ca4f8c12b0246 0x3624f9c1ab0352 0x6d44f440018002))) (q (q (w 0xebc1d984ac81b3 0x27d62f086968767 0x10ca4fbc3cf0c71 0x18d42d9864f019e) (w 0x14cc2b849f98c72 0x13ac2bd49fb853e 0x27fe18b857e93fb 0x60e12182450305)) (q (w 0x1c62122c9f50a89 0x13d42b649f58656 0x280e035837a9403 0x110c23f83ad0af5) (w 0x605c8000940b 0x4e2503c0310681 0xc541994a0980d6 0x3e43284a0b85d6)))) (q (q (q (w 0x283e1228132941b 0x284609c88f703ed 0xae2509c8bf0d29 0x6b45034a1583d6) (w 0xce442d8544940f 0x286609482b8942f 0x27a250dc7cb026d 0x198a50ec0f70612)) (q (w 0x1e5c0088007001a 0x11fc445837c943f 0x28864f086129117 0x288e19b887f03e9) (w 0xcca49ec93d0829 0xfac20d4a258c3a 0x1202514c351144f 0x2884199488d911a))) (q (q (w 0x279e4f385f69457 0x222c33283470bc2 0x27fc41d4a2d88fe 0x176c30b833293ff) (w 0x23ee47d8138945f 0x15ca4bfc97f066d 0x18bc1be4a318aaa 0x14c41fb4a338bba)) (q (w 0x28de2d781f6946b 0xde251cc5070af5 0x10e431b4a3b868e 0x444ed4a3d8886) (w 0x33441f49db8f7e 0x26b61a889ac947f 0x4da520c59d1049 0xedc1f34a4391ee))))) (q (q (q (q (w 0x291e218847a948b 0x29260d881ad0531 0x3f4525c3510835 0x293e3e5847e949b) (w 0xda420b4a518272 0x2956309833694a7 0x253252bca21066d 0xa6a52cc41110d6)) (q (w 0x97c28f49b19362 0x2976419833694b7 0x15ea52fc3f30689 0x2240bb48039006) (w 0x2576193895c94c3 0x2aa531c97d1129 0xc744bf4a65812a 0x11fa534c44714cf))) (q (q (w 0x16410143b38766 0xeb41d484ac94d7 0xcf41bb43a98766 0xe7c35143ad867e) (w 0x29b6222847e8767 0x14ea537c1d90561 0x119c2094a7187d6 0x12fc07084c094e7)) (q (w 0xf041b740e18aee 0x206434a44b7896e 0x29de24e83fc94eb 0x52a53cc0fd056d) (w 0x168c2a64a7b81de 0x29fe2d0854c94fb 0x208a540c3571151 0x13d42534823822e)))) (q (q (q (w 0x25960248964894f 0x2a0e15a8049028d 0x2ba542c86708f5 0xe240478251148a) (w 0x11d449781a5065e 0xa1415b858d030a 0x250c1b28055009e 0x6161f58417082a)) (q (w 0x105a522c11d0829 0xdba543c11d10c2 0x105c20a8a89877e 0x522546c3f31517) (w 0x2a3e03681970226 0x1202548c5090b01 0x52a549c52b11c2 0x15ca54ac145008e))) (q (q (w 0x14fc3a44a9789fe 0x12fc15384c09533 0x2a76220847e9537 0x2a7e26f8493093d) (w 0x19024bcc25f12f1 0x1902550c11f024a 0x24ca551c0f901ca 0x266c4794aa583d6)) (q (w 0x25ec2b8499b84fe 0xada553c5510b3a 0x9942934aa9839e 0x2fc02886409557) (w 0x2a6a556c2b30562 0xed2557c4df0926 0x1f5c28783530762 0x102c40784ac8763)))))) (q (q (q (q (q (w 0x203e1f583f6876b 0x16642cb89791175 0x19c5404ab190a2 0x2ad63eb84089567) (w 0xdea55bc24f03d9 0x24b42be4ab98c56 0x224e18288929577 0x2a1255ec12b1275)) (q (w 0x14ea542c429086e 0xbc1fc4abf8926 0x1dc43e4ac187ee 0x2b0e06a813290fb) (w 0x632562c507155d 0x14fc3c24ac784c2 0x2b2e26b85449593 0x632566c5510b35))) (q (q (w 0x284c1bc4acf8146 0xcfc26e837895a3 0x8dc0e64ad3867a 0x2b4c509854495ab) (w 0x2b3a509c06b09ba 0xfac5604acf88c6 0x2b5e077891895a7 0x105a0afc15f0265)) (q (w 0x102256cc415077e 0x57c2064adb82be 0x10362ce89b482bf 0x152256ec5410ebd) (w 0x24b42564adf8b42 0x2b864ac877a925b 0xcfc284892d120d 0x2b8e26f8548925b)))) (q (q (q (w 0x153a572c273066d 0x66c2474ae78992 0x2ba61f58412891f 0x2bae20980530829) (w 0x14420b4aed87d6 0x2bc60ca848a95df 0x2bce1e68435090d 0x1fac1ff84970a91)) (q (w 0x2bde033813695eb 0x165a496c4511259 0x153a52dc59314b6 0x2bee1668af989ca) (w 0x63257ec0f107fd 0xd9420d40918122 0x1554212815c95ff 0x2c0e07583f89603))) (q (q (w 0x14c42b84b0587d6 0x2c263468544960f 0x128a585c53115d5 0x155c2134b0d8926) (w 0xeec2cc4b0f88ae 0x2bac1a14b118772 0xfdc298856c9627 0xe7e1cf83a1162b)) (q (w 0x14aa58bc1950911 0x141258cc27707be 0xfc45754b1b8476 0x2c7e06f833a963b) (w 0x153a590c4e50a91 0x222430b4b2389c6 0x2c9e139852a964b 0x1f1c26687d90759))))) (q (q (q (q (w 0x187419c43ad87b6 0x2ca640285808fb3 0x151258fc0ef163d 0xbbc50b4b2b8992) (w 0x1c403b833a965b 0x2cc6220847a965f 0x20fa599c36f0825 0x73c0fa4b3581e2)) (q (w 0x2ce61f88414966f 0x212a59dc11d10e5 0x81c15a82b7050a 0x1d2c0f082c1040a) (w 0x1dfc26884dd0ef6 0x2cfe14382b4967b 0x1dec3a581e1165e 0x127a597c4d109ba))) (q (q (w 0x2b5629a84a315aa 0xaf41628ac90ebd 0x14fc57e875e9593 0x2bf42a7878495fb) (w 0x10fc1d64afd9592 0x29f42ce87770f1a 0x2a0e08c8a829683 0x29fc3bb84410759)) (q (w 0x454385892d0f1a 0xfac3b98a83129a 0x1dec39383fb0a72 0x18741398334875b) (w 0x12cc3c4866f05f6 0x1dcc0e783131682 0x14e41f588610566 0x1f62496c119067e)))) (q (q (q (w 0x24b41fb4b4384e6 0x3ac19d875f0de2 0xeb406f80ef01e2 0x1dec3a5854d0992) (w 0xeb657e84e512b2 0x9fc0788a630535 0x14f429f87890ebe 0x24b63c2877f0e4e)) (q (w 0x51c43080491299 0x24b61d6892c929b 0x1d7c077827f12ed 0x464087833b0a7e) (w 0xeb61d68785125a 0xeb2422c8450571 0xf3424643ad9592 0x2cbc59e448d886a))) (q (q (w 0x298e2ce854c925b 0x1fb2564c055163d 0xbc0a34afd8b3e 0x12c543402f804e) (w 0x2c7c4874a878092 0x2c7e1d6834f0676 0x18cc1398313133d 0x1241bc874b056e)) (q (w 0xcfc0a3805900e2 0x3c456e499f867a 0x2b724cfcb1f133e 0x1e124cfc99f057a) (w 0x267c26484d70cc2 0x2b7620a8772933f 0x25ca496c4c91259 0xaf4078807b132e))))))) (q (q (q (q (q (q (w 0x1c9c29f875f04fe 0x2d043b94b1f8efe 0x1540f584170ef6 0xbc143833b0a9a) (w 0x1e241628539075a 0x10fc56e4b2f933e 0x9dc1f0881f086a 0xc4c4978a8f0d6e)) (q (w 0x1bc41778b2f056e 0xa1c581875f0676 0xeb4017853904fe 0x298c3c68a7d0eee) (w 0x2b764cf8789058a 0x191c33584b315c1 0x73c162833f1142 0x105c564883e8c8f))) (q (q (w 0x1ddc323877307d6 0x1e24531878d14fa 0x2c7c3c282c5133e 0x2a1c0c281488c8f) (w 0xcd42918a9c830b 0x22b430e86590d52 0x1dcc450864b0fae 0xc9c3858447030a)) (q (w 0x1d7c19d821d05de 0xa141438add0de2 0xad4581831304fe 0x1e343238861056e) (w 0x298c2a6802f0eee 0x2c7c3c282c514fa 0xeb43bf8727067e 0x1e12017c99f0f12)))) (q (q (q (w 0xbc264854f125a 0x1e1426e874a830b 0xbc0c282c50582 0xbc1a786d4805f) (w 0xa72017c3ad0e4e 0x164a0c2c1c501ba 0x17bc0eb433588ba 0xeb619582b88677)) (q (w 0x148e15d81c5113d 0x17be0178a130da5 0x297a323c2f10665 0x192e20c841506d2) (w 0xa62354c2550a41 0xe0a3bfc1c50502 0x732456c39d083e 0x92c0ea492d8062))) (q (q (w 0x205a4cfc4ad0966 0x3dc14e4a138926 0x28c252fc27f057e 0x16f2518c21d0606) (w 0x872564c3ef01ca 0xc9c1908895152e 0xb7616e815c95bb 0x872570c85111fd)) (q (w 0x15b411d8b1f85aa 0x8c0ff4b2f8ae2 0xfc45394b3d805a 0xb7616e818894e7) (w 0x12925a0c0ed00f5 0x13845094b458a02 0x9841e4851e9427 0x2d2621f8406968f))))) (q (q (q (q (w 0x9cc2598667138d 0x132426f873306ae 0x15043904b4b8356 0x2d3e1ed847e969b) (w 0x271a5a8c2770b7d 0x21fe139833710fe 0x184c5a9c7ef0645 0x2d5e291871c96ab)) (q (w 0x4ac09189770c79 0x2d6615f827f0e56 0x1a7c14d80bf0c79 0x266c15881d9112a) (w 0x9fc39b81a711e6 0x2cf43c5469f857e 0x11c2728206967b 0x18f405f874c96b7))) (q (q (w 0x1d3615f8b3d16b6 0x132426789490e65 0xcdc30b8897138e 0x9443a6871d04e6) (w 0x9fc4be897904ae 0x271a3a6c313057e 0xcdc30b889715ce 0xa640e2871d04e6)) (q (w 0x69c189874d112a 0x1d3615f827f0e6e 0x2fc59ec0f90c79 0xafc3a688f31336) (w 0x2d644c0870296b7 0x18f41398733023e 0x17144bb82e503ce 0x266c39b8b5b0536)))) (q (q (q (w 0x1a7c38e827f0562 0x171615f874d11e6 0x69c2e28aa70e89 0x4ca2e2c2bf0e6e) (w 0x33407e869f945e 0x1d0407b86e905ee 0xafc4cd83130b8a 0x1532374c0bf167a)) (q (w 0x137c399474d857e 0x32416d88aa9303 0x124c0f3863d043a 0x1ccc4cd82b10396) (w 0x7cc19984d50626 0x17742ef85af0c36 0x69c0d5806b026e 0xb9403d81a90e6e))) (q (q (w 0xafc46c827f0536 0x1ba45ab80fd0dd2 0x23de47b89f28dd3 0x1f4603583570fa1) (w 0x248a4f9c3db1119 0x1cdc47982ff01ca 0x1ba42e281a712fa 0x77c59e82bf04fe)) (q (w 0x9fc17f8923056a 0x25f40d388f30b8a 0x28be39b82bf0dd2 0x132403588f70271) (w 0x334517871d0a9e 0x1cdc0d382ff1246 0xafc13f897d0b8a 0x21fa2e2c6e911e6)))))) (q (q (q (q (q (w 0x153c0fc871d0992 0x9fc2e28299056a 0x1ba447982bf0626 0x26040d5899883f3) (w 0x132454e865910be 0x233452c45c587b6 0x105432580dd1286 0x163403d8b410832)) (q (w 0x69c08e88f3132e 0x1b2c15f827f0e6e 0x1caa06ec74d03f2 0xafc2a780dd0b8a) (w 0x7e436589a10e06 0x37453f872e81bb 0xc4c25d40dd857e 0x1a9c191857d0e06))) (q (q (w 0x6ac28484af0cd6 0x1a9c46988f28b8b 0x12bc395866b023a 0x137c39985090b8a) (w 0x9fc0d589210992 0x3743a281f90d96 0x7e626f889a81bb 0x1cf22e2c0f90f05)) (q (w 0x1ac2365c0dd0a7a 0x99413b81ff00de 0x225431e8a1703b6 0x148c14c80e505ca) (w 0x1cdc0d385c5038a 0x132406e873d04fe 0x76e15d86cb0e82 0x17f414cc273138d)))) (q (q (q (w 0x1324358c5450d2e 0x37439e81db0e3a 0x1b2e2e2863c83b7 0x9fc15a81df01ca) (w 0x8c10246e98576 0x1f9c3a240238386 0x81438181bd10a2 0x4ac02381250e56)) (q (w 0x69c15780230c7a 0x3f415d81db0e6e 0x1443654023817e 0x1ba405f80230562) (w 0x1f9a011c2bb04fe 0x8c29141a7820a 0xaec13f85c48047 0xabe0f3894883b7))) (q (q (w 0x37439e84d90d61 0x2752011c0230e3a 0x14e414e40dd8356 0x18f60e488f48357) (w 0x285a358c4d90a89 0x9dc1f0852d1352 0x1ba61ed852a8d97 0x1c0e2cd85310835)) (q (w 0x15ec4838ac50e65 0x1e0e0118b4c8e6f 0x21fe26083c106d9 0x14fc39e48cd902e) (w 0x19561a886548e7b 0x3763a280dd0e65 0x153a399c2850561 0xb1453e48d38586))))) (q (q (q (q (w 0x24862d1854891ef 0x15c2491c7830e82 0x1fbc39b494985ca 0x16743a2843f0cb2) (w 0x1cbc3c187410a92 0x1d1421f8b4f1246 0x1e0c3a085490b3a 0x139439bc9230e5e)) (q (w 0x1c745a587369247 0x9e445c47379246 0x248e58383f89173 0xcca1dcc3b90921) (w 0xa144b04981863a 0x1c8439b873c92c3 0x3f420347378046 0x1cdc51f872a9333))) (q (q (w 0x1cde4e183368e57 0x168c3a2872f07b6 0x137c06e472f8b3a 0x1cac14689490aa2) (w 0x1e0c3a081a90a92 0x1c844e385f510be 0x186439782730046 0x9cc4e385af0bfa)) (q (w 0x37626d87830e82 0x37430485af0531 0x234c38e40dd89b6 0x37438e84e501ba) (w 0x8e01187210e7a 0x266a017c02f0da5 0xaec3c540dd857e 0xa6627488ac8353)))) (q (q (q (w 0x1cea0c2c2c70309 0x2454646098aa2 0x94e1c582528da7 0x175238ec0f11305) (w 0xafc55345d589d2 0xec622683b08e43 0x1f603e800300fd 0x1ffa03fc2830309)) (q (w 0xf441d841858b3a 0x8c06989d88763 0x27ec2988a768e57 0x2102397c5710aea) (w 0x224239dc0f70fd2 0xb0c2a5473d8b3e 0x1d161d285748e83 0x1e0e1ab81010811))) (q (q (w 0x14ea3c5c3570959 0x40420347e98aa2 0x22b61ab84089083 0x5724c1c83d07f1) (w 0x63e0c6818f0322 0x6ea4cdc24b0a29 0x11043ce49a98442 0x10fc38d49c7888e)) (q (w 0x14ea4e3c9c70e1a 0x14642cd49d58b0a 0x27ee29e87a693b3 0x24d626384ef1269) (w 0x22421dcc3b90915 0x92c2954a2f8b3a 0x8942ea4a598482 0x241a112c5250a56))))))))) (q (q (q (q (q (q (q (q (w 0x9fc3ef4805900a 0x97411c8b1e8fbf 0x62c416817102e6 0x14402a84188473) (w 0x1a86350858084bb 0x622416c4490af5 0x112c20341898336 0x113441d444b820a)) (q (w 0x27aa546c0230892 0x14d41fe4aa78b3e 0x2c1e0828136958b 0x2c7e23f839508f5) (w 0x16b2306c0230c19 0x8c2d845ad8046 0x16ee01185ba8b63 0x16e22d9c0230b65))) (q (q (w 0x8c30145b98046 0x181601186048c07 0x832300c0230c01 0x8c085420d8046) (w 0x27fe01189fe8217 0x27e241dc0231075 0x8c00049f98046 0x8e07186408003)) (q (w 0x190a59ec4e511a5 0x18d43274643863a 0x5fc01e81808c6b 0x5fe27188d2807b) (w 0x124c0f084e10981 0x289651286aa8c9f 0x1a82321c31d0c86 0x1c40a446a187b6)))) (q (q (q (w 0x21f643e87250f0e 0x44003800d0d15 0x16ec1c14b418f46 0xfcc09184149697) (w 0x2d5e299856c969b 0x422468c1af11a1 0x85c18641098b62 0xaec4674b59841e)) (q (w 0x10f421b863896b7 0xacc0ec88b096bb 0x25da458c2c3056e 0x166a076c0ed057a) (w 0xaec2e24b5f90a2 0x2d8607c83fc8b8b 0x131a5b1c1e1098d 0x14fc3db4b65839e))) (q (q (w 0x2da6025836c96cf 0x1eea5b5c4e10941 0x250c2634b6d8a7a 0x2dc629f876a96df) (w 0x2dce0a480bf0295 0x2cce57683eb1665 0x20ea514ca290969 0x199c2fd4b7589f2)) (q (w 0x199e28484cf096a 0x2dde27984ed0ad9 0x37413f81ed0561 0x2dee075814096f3) (w 0x29c25bec35706ed 0x29c613f84f109e6 0x19224b4c06b12d1 0x192626382b906a2))))) (q (q (q (q (w 0x24b6250892d093d 0x63a5bfc34f0949 0x1460048051009a 0x11042cd832b0e29) (w 0x2e0627784f3086a 0x2e0e27684f30ae5 0x2e1613f82bd12a5 0x12825c3c3130b29)) (q (w 0x2e2627884ed038a 0x269e27884ef134d 0x2e2629f8b890ed5 0x2d8a5c5c8610829) (w 0xada5b1c4f109de 0x18425c6c2c1022a 0x13cc19a4b8f824a 0x4a415b433589de))) (q (q (w 0xb9c17686049723 0x2e563eb87c69727 0x1ac5114b978c26 0x2e6e17a883a9733) (w 0x2e7618980fd0571 0x24fa5cfc2c50a99 0x13cc5c3493f8656 0x4143e74b8789de)) (q (w 0xc745c887149743 0x1ac0fb4b918626 0x29e61898a789747 0x19f2577c05515dd) (w 0x1541b7467d8c0a 0x2e9e286883a974b 0x1daa5d4c28b0671 0xf6c4024bab8a82)))) (q (q (q (w 0x1eb45d7c43f175b 0x1efc27884ef1536 0x15242d187a30b3a 0x167440287be9763) (w 0x2ccc21a83db0f5a 0x1e8c54d8bb10f2e 0x13c427785490b46 0x1f5c4564bb1871a)) (q (w 0x267c2dc85f09767 0x20e61ed8838933f 0x2ec43dd889b1755 0x2cce21a8b329763) (w 0x2ed62188b050df5 0x1e2a5dbc4471009 0x13943ab4bb9906a 0x250c1b74bbb9762))) (q (q (w 0x45c20a84190a72 0xe3421a84470e2a 0x6d40fb4bbd8f7e 0xd1c33284a50bfa) (w 0x13c4276888b08fe 0x280c25586e8977f 0x185c30c88890d06 0x166c1898b99066e)) (q (w 0x137c3d68bbf086a 0x2ec426484ef09e6 0x2eec03583db04e6 0x17f430c87369733) (w 0x18b437447378b5e 0x1eb41a3850906fa 0x7dc0da84df094a 0x1ac5cc87bf0e6e)))))) (q (q (q (q (q (w 0x2ec426484f109da 0x1cde1ed8bbb04e6 0xc4c21a82e5103d 0x167447f8a2f104a) (w 0x2eec13984ed09de 0x674074481f87b6 0xbdc35f876b0df6 0xce402c806905e2)) (q (w 0x9cc5d884c9177e 0x1eec39b86df1776 0x11fc332861d103e 0x221c1ff40e987b6) (w 0x1e5c37d835701d6 0x20642408bb50862 0x132430b861b1112 0x166c18983371762))) (q (q (w 0x207c3dd80e9086a 0x2eec13984ef09e6 0x1eb439b86df07b6 0x2272074cbb109be) (w 0x1e5c3748687177a 0x13243d68baf0a12 0xf6c5dd82731762 0x3a43df87370dbe)) (q (w 0x19fa074cbb109be 0x29fc3d146fb972a 0x20a4483473781d2 0x1dac3dd82f10672) (w 0x25fc1898b7914fa 0x86453f87bf0a12 0x7bc07487a304e6 0x2ec426f87ad1776)))) (q (q (q (w 0x13cc2d08a5a903f 0x209607487a3071a 0x3f409b8ab50bad 0x73c52e8313056e) (w 0x1ac13983570cce 0x1eb441287bf1776 0x2ec440f843509be 0x2e4412e81ec8ccf)) (q (w 0x864333879714ba 0x1eb45dd81ef04e6 0x2ec426f88250f7e 0xce2333c81f086a) (w 0x21ec483482591f6 0x2cfc308487b86ae 0x2a0435f8a8f03da 0x4543fc895700b2))) (q (q (w 0x21ec22887150332 0x8663d681ef0432 0x137c1c68b33103d 0x9cc10c438d9762) (w 0xe343cb8bb109be 0x3a43d186670dbe 0x3a65dd87370f7e 0x2dda10cc40f116d)) (q (w 0xe365d880e90a8e 0xce452e861d1385 0x263c3ee440f87b6 0x1eec15f8baa8a8f) (w 0xdba074c0e9071a 0x3a45b3404f809e 0x110c289857a871b 0x184600f80008a27))))) (q (q (q (q (w 0x199e2dd86270691 0xfbc143811f0195 0xdf41cc84808197 0xb945c146bf87aa) (w 0x151434b861d0672 0x9cc07487b709b2 0x3a43db8b6d0eae 0x1cde035837c8dbf)) (q (w 0x1d5e3df84ed15f9 0x207e08081070b75 0x10143d6835116c5 0x1fbc3eb86df120e) (w 0x3a43db85450d1a 0x132c4d387ac910f 0x1edc44387ad8992 0x2e1a443c6df01d2))) (q (q (w 0x1eb43db489d8b3e 0x2e223d6c6df01d2 0x2e3c3e648fb9656 0x255e27884f3123a) (w 0x1d5a4d3c3510809 0x21ca3abc7bb110e 0x1c54443c12908be 0x227644e87bf063a)) (q (w 0x1a3219ac59f0669 0x1edc36f88fb13c2 0xcd43df889d01d2 0x1eec3d187570f2e) (w 0xcd607487b70a7a 0x2d3a3abc26f0661 0x23ee34a889d9032 0x3a43db83350a8a)))) (q (q (q (w 0x167c2c943358f5a 0x255a277c4ef09e6 0x1dac15d827f0b8a 0x1c5436f8313071a) (w 0x10d427787bf08a2 0x15cc1728333066a 0x1e8c3dd84ed09e6 0x1edc2a286970c3a)) (q (w 0x9ac301438d81d2 0x1dac147853a89df 0xfac2b983f90a7e 0x13b4279838d0f2e) (w 0x1eec07487b709e2 0x10fc5c087be871b 0x1e5a19ac38d066a 0x1edc5b8833514e2))) (q (q (w 0x3a43db84d701d2 0x3a607487b70a7a 0xd1c1d583af06ed 0xc6c18b8602866b) (w 0xeae42f8b08871b 0x24621d7c7c90661 0x73c25a44ed81ea 0x1fbc48344f1856e)) (q (w 0x164e2a284f38d1a 0x2a9a2e2c7750a89 0x167c4da46df88ca 0x7dc12081d68e2b) (w 0x9fc1d6476b83e6 0x75a3bac7190f8a 0x9dc29647978416 0x1d9436f87708f47))))))) (q (q (q (q (q (q (w 0x27123d6c7090ede 0xcec30047b784e6 0x1efe0f584c28f77 0x255e00c801d03ed) (w 0xa324e2c2bd0dc5 0x15a4f0c1b705da 0xc643004a5b812a 0x17cc0eb4a71862a)) (q (w 0x17ce1a983570706 0x1c624edc55313b5 0x6bc1584aa78882 0xbe41464b338362) (w 0x17c1bc42f9836e 0x2040b24b6386b2 0x2db617289c096cf 0x1cf25b8c1190ca1))) (q (q (w 0x13fc0e6473d8a32 0x876074821c96ef 0xf2a34cc0e90d31 0x3a418143cb81d2) (w 0xbfe07482fe8607 0x212a3f2c0e90fc9 0x3a4428484b81d2 0x2256074889490a3)) (q (w 0x25ca4d1c0e91345 0x3a44bd497381d2 0x265e074899692f7 0x1a3b0c0e90ec1) (w 0x3a4421400781d2 0x36074800c9087 0x1c82008c0e90021 0x3a4558472181d2)))) (q (q (q (w 0x2b760748adc9563 0x2b82597c0e9165d 0x3a45184ae181d2 0x8e607482389463) (w 0x2d7a458c0e91161 0x3a44684b5f81d2 0x14b4123851481d3 0x8a40dd48d18a4a)) (q (w 0xbc05c810896f3 0x1454134852c8213 0x3f44564b818a4a 0x7ce55481f29707) (w 0xada5c3c0070025 0xaf414d4b89824a 0x9cc2964b8f84fe 0x2e664bc8b5e9723))) (q (q (w 0x19d25d5c0110ca1 0x2ec60038011001a 0x2e1a5dac3510811 0x19025c3c011001a) (w 0x14925ddc0070022 0xcb410e4bbd8736 0x27c16e818c977f 0x138458641138226)) (q (w 0x1c0068baa85bb 0xb9c1768602961b 0x2f0617b86ec9757 0x2f0e0d881ad0539) (w 0x2e625e2cb470319 0xcb44ec4b998aa2 0x6440cb86ac93b3 0x1b9c0ce86ae8d5b))))) (q (q (q (q (w 0x77c15846ad8d5a 0x2f1e17585c48d5f 0x29ba5e4c1c505b9 0x26c0554a6f90a2) (w 0x25064a0837c9797 0x8725e6c1051585 0x5dc0b9808702a6 0xe2c0c74bcf8606)) (q (w 0x1c1a0c7cb470a3e 0x2d6a5e8c75b0dbe 0xc8410e4bd3838a 0x8cc2ba4bd5864e) (w 0x2f66291876497af 0x2eea11cc1510471 0x14342954bbb801a 0xc0c4b1821c8a1b))) (q (q (w 0x2f6e05f801292c7 0x8e25c4c1df1711 0x4943454239821a 0x47c33c4bdd823e) (w 0x22545ea8b89109e 0x1b8c0d487df00f6 0x6a6364827f0d9a 0xde211cc00f0471)) (q (w 0x1f5c1ac8409006e 0x2f7e34a88bf0d1a 0x2f865ad81bd17a9 0x2f825f1c327109d) (w 0x213c44a4be1912a 0x284c4a2864e97cb 0x2f54464821c97cf 0x13c618984f097d3)))) (q (q (q (w 0x2b1a5f5c5110a4d 0x205c2608945064e 0x2fb61ca8376958f 0x73c0f084af0f55) (w 0x5125f7c2b509d6 0x1e1a5f8c1150332 0x130a5f9c125023e 0x2514260487f90fe)) (q (w 0x2fde470852a97eb 0x46408788f70ca1 0x2fee08385b897f3 0x23d25fec725132d) (w 0xf943514bff8382 0x118c3514c0187c6 0x301623586a29807 0x301e1d883531571))) (q (q (w 0x872604c4ff0439 0x22543bf896711ea 0x8261028209049e 0x1302127c61d0d11) (w 0x8223bfc57d0a0e 0x872104c1c510b2 0xa6c1508281037a 0x13de27b8b748543)) (q (w 0x1ad25bac24f066d 0x5543514c0b84ee 0x303e28e859a981b 0xdea519ca33026d) (w 0x2ecc2eb4c118c5e 0x305628b86a29827 0x305e22b84610d45 0x2faa602c4731809)))))) (q (q (q (q (q (w 0x26dc2604beb84d6 0x129e1a384a69833 0x22c260dc51706d9 0x206c19c48b197aa) (w 0x250c1a14c1d8902 0x47c0928650983f 0xd5c55a8ab89843 0x232619288c89573)) (q (w 0x2092611c5b314e1 0xae2612c06704ee 0x43c15a4c27864e 0x2bc62328af09853) (w 0xd761af835d1695 0xe321afc62d0a49 0x9bc19c4b4b8b72 0x146419688fe9857))) (q (q (w 0x30be181882a985b 0x1f0a618c31d1521 0x1c5c21a843f13d6 0xf741bd4c338882) (w 0x30de47b879e986b 0x4ca61cc2771501 0xc0c2b84c3b820a 0x1494470847e987b)) (q (w 0x25ae034896a91c3 0x26d261fc06911a9 0x15442ca8c41878a 0x310e34186e88b2b) (w 0x872622c2330399 0x2ddc2514c47813a 0x13643764b77893e 0x312e26c875c9893)))) (q (q (q (w 0x1d22626c5190981 0x2fd42614c4f89b2 0x61c22c87f097eb 0x181c14647f1831a) (w 0x8740748c4c8c0f 0x25864b0821c989b 0x2aa2628cc0513d5 0x1282554c1f117aa)) (q (w 0x2efa116c92d045a 0x4540a14325864a 0x314e28c8ae0977f 0x1a6262ac51f11fd) (w 0xb143484c5797aa 0x30262aa8c088d23 0x15cc27f8bd512c1 0x316627e856c92c3))) (q (q (w 0x1b6a62dc46b1775 0x31762838509155e 0x317e2b6852f1259 0x4da630c3970ba9) (w 0x1ac5284c6380b6 0x15c4604857498cb 0x165462a4c098606 0x319e16a830c98ab)) (q (w 0x2092613c1e7184d 0x2f5c47a482580d6 0x15e429548f589fe 0xec4287894e97af) (w 0xd1c5bb4c6987a2 0x31ae1358baa96ef 0x206e442881b1539 0x644ab88c11365))))) (q (q (q (q (w 0x31b628c82ae9183 0xcee18c833b14e1 0x24425d3c50b174d 0x2f161958115178a) (w 0x7d2637c81d0671 0x1b43c34c7180be 0x3b613f80ec98e7 0x262a3dbc4d90f6d)) (q (w 0x136c4b54c758996 0xa8652482a092d7 0x44a1e5cbc30795 0xaec0d441138012) (w 0x2e661078b988353 0xd7227bc4e909ed 0x13ac5d3435d867e 0x31de5e18972974f))) (q (q (w 0x301a43ec2c110f9 0xd642f94c0787a2 0x44e1c581128be7 0x2e6211cc0db0471) (w 0xcfc2f94b99842a 0x258618189608be7 0x2cba207c4cd081d 0x12ba4dac9b50e7a)) (q (w 0x20d60e78b27106a 0x225263cc19d0295 0x31842954c7b835e 0x31fe1f18bba98fb) (w 0x14bc2aa8bff0439 0x19c09c4c8192c2 0x2b1e0f08ac69907 0x300a642c5330571)))) (q (q (q (w 0x28c6064c0388b2 0x13f4601818d0316 0x7641938c850ae6 0xbbc37e81951902) (w 0x1d62051c73f05ca 0x25c45f44a099412 0x73c422497197aa 0x2c9c1eb8a8c97d3)) (q (w 0xc5c18d8579044e 0x1a0c30d83370672 0x136c2ee85df1422 0x1d64504827300d6) (w 0x2252606c7850f6a 0x2026415880918a6 0x62a33ec67d0a29 0xcb4607415582aa))) (q (q (w 0x1ec5fe4c0f88e6 0x1cfc15e827f01da 0x137c28b80e097fb 0x14444bf4c818926) (w 0xa8644a82a0990f 0x1c7a644c4d90ea1 0x11642454c8b89b2 0x323e29b82b2991b)) (q (w 0x141c15c83130b01 0x3f426184c50a6e 0x1fbc450840706a2 0x323a262c43f0fae) (w 0x195a450c1150582 0x273c10e4c91824a 0x14bc2b849cf912a 0x32561428c4c9927)))))))) (q (q (q (q (q (q (q (w 0x5aa64bc25f17cd 0x4ca64ccc3b020a 0x321c3014c9b82d6 0x40464d4c87871a) (w 0xb9c1768c86993b 0xb944154c9f98d6 0x1d6449087509943 0x30b418181849947)) (q (w 0x1674398870f0dea 0xe601c81d6994b 0x128c0ebc3511475 0x73c0da862f1266) (w 0x4e42c38a110bba 0x136c03584df0926 0xfb44554a3b84e6 0x296420f85f2994f))) (q (q (w 0x161c45b86bf18ca 0x9cc26d88e907b6 0x178431786830cca 0x1ed403581390bba) (w 0xadc60689988be7 0xcdc65083130f86 0x73c3eb861b0672 0x28242c385d70bbe)) (q (w 0x14e44ae4a0984e6 0xd3c07a83fd12c6 0x296639f8c5717e6 0xb3c2f98a090f49) (w 0x200c23f45f39476 0x200e200875d1236 0x13f410e8ca71775 0x32042ce856d11ea)))) (q (q (q (w 0xf6c401855118da 0x137c6518a9b0a0e 0x124c2f987590e3e 0x10fc20686e48be7) (w 0xcdc23f8313086a 0x1a24343861d1032 0x136c1ed85070a56 0x248436c8aaf04e6)) (q (w 0x17cc37086cf09be 0x200e5fb847e8be7 0x4ca504c0e3121d 0x41423f8a3b8f96) (w 0xf6c5284bf78882 0x21bc4824c0d80d6 0x91409c4ca1869e 0x328e03584dd048b))) (q (q (w 0xacc29984ff0add 0x4cc18980fd0d32 0xb9430e85e1066e 0x9cc2a28a170d2e) (w 0x1ca43f6456f89b2 0x15bc54c46998aa2 0x15be2f98543059e 0x1c22394c4411931)) (q (w 0xb944404ca78a7e 0x14cc27f85731953 0xcac2d44cab8566 0x15bc23b8c571956) (w 0x4cc07e886b0c3a 0xb3c35886970bc2 0x1ca465385f30a86 0x15be2f98a990be6))))) (q (q (q (q (w 0x872653c53f0ee1 0x14fc3684cab83ce 0x15be2f9856f195b 0x31ae1998c6b066d) (w 0x14fc2f94caf871a 0x16e41c68ae49963 0x18742f0813900c2 0x1ac462b8697043e)) (q (w 0x1da43af87090f5a 0x41c4358cb10e92 0x157c07e81050202 0x17cc2a182cf0ade) (w 0x32c63588a988adf 0x1a5c2f0856f0265 0x315a2b7c5f31962 0x3d40bb4c5790d6))) (q (q (w 0xd2c2524cb38106 0x3ec1fc4cb589fa 0xfb448e8cb79582 0x14fc3b24cb98aa6) (w 0x17cc2b78cac9977 0x17ce27187408adf 0x239460a47419866 0x140c2d48c050b36)) (q (w 0x10142e087c2982b 0x193c1a885070ffe 0x17063a085f31426 0x2f5415c8c950b51) (w 0x78407e81050e2e 0x2ffc1a88adb0e7e 0x5fc24984e11426 0x80a56dc56f0b82)))) (q (q (q (w 0xf045b48c510d52 0x1384509864f196a 0x17cc64c87170926 0x6d40f084010e82) (w 0x94410e46a9851a 0x15ac2498b6a84a3 0xb9414681b50d52 0x22e2354c56f15b6)) (q (w 0x8ec10e830d0326 0x1b0415c828516ae 0xce419980a70626 0x3f41e685c105ca) (w 0x4cc23f871700b2 0x17cc39f8c3b0272 0x1a8a053c1e10e82 0x170660a85031972))) (q (q (w 0x17042b9830b196d 0xa14143821d0a2e 0x27642cd85370a72 0x1f0c2a8832b075a) (w 0x3f45a78435087e 0x1cfc61d81330e2e 0x206430a80a702fe 0x1aa4305884d0bbe)) (q (w 0x1e92053c56f03c2 0x29e2b780a702fe 0x15bc053817f0ed9 0x17062d185f2814f) (w 0x130440b8c271289 0x7842b88c930a66 0x32d46018ac68d53 0x3f414681b50926)))))) (q (q (q (q (q (w 0x170408287170dbe 0x18c1378b4a8e83 0x185409c83390666 0x2b6e305884d0bbe) (w 0x66c36f8493158d 0x1ed456d87409697 0x1f0c08381010f0a 0x3094360819b0dbe)) (q (w 0x1d062e081050e2e 0x3f43b686a905ca 0x170408287170dbe 0x10d464d4adb89c2) (w 0x30943608b4b16d7 0x170436f86a905ca 0x23360f088cc9697 0x2d2c60ac1250926))) (q (q (w 0x1f0a5a5cadb0802 0x165a619c82b0646 0x1f0c189855116d6 0x30cc17289810d3e) (w 0x175c2ef87ef0c36 0x13845a54b6b9876 0x170456d8b6b0e2e 0x2d2e5aa898095b7)) (q (w 0x28e2e080a30ed9 0x17043b680fd0e82 0x28e60a80a28e83 0x10d415c8537158d) (w 0x78434f8c9b0626 0x3094360819b0b3e 0x14d4560469f8b82 0x1a7c0928bf3119a)))) (q (q (q (w 0x170420087410146 0x1a7e5ac8be68147 0xf7c3a0cc110bb9 0x28a5b5cc8300ce) (w 0x114464c40a389c2 0x167c3e180a30e2e 0x15bc05385c115b6 0x29e26286588147)) (q (w 0x17060998b9d0665 0xce409c826514d5 0x2b6e137838c94d7 0x29e21f80a7169d) (w 0x11ac5c384fd0fd9 0x29c3b889eb08e6 0x14fc3b287290e12 0x71c48240a783c2))) (q (q (w 0x47c00987ed8926 0x2ffc6264b9d824a 0x2e741d68537050a 0x1c8c3b287290e12) (w 0x7842a185a90a7e 0x29e2b780a3014e 0xff2394cc970c9d 0x1f940c383a502da)) (q (w 0x1f6c5ab881704c2 0x2f5461385370a72 0x7840ca830b0606 0xa14119821c82db) (w 0x5b45ac85c114d6 0x1c8c0f086a905ca 0x120c56341878dbe 0x18740cd88b9030e))))) (q (q (q (q (w 0x2b2c64186970d6a 0x1b7c5ce8be716d2 0x193c50983c10926 0x177c34a8aca830f) (w 0x61e29f8401030e 0x175c3eb8bb51425 0x61c38481051876 0x1a6462941878a7e)) (q (w 0x28a130c59f185e 0x28e053856f030e 0xba417984ef066d 0x187415c85c10626) (w 0x29e2f0813301fa 0x61e17482f30c05 0x120e1998adb0671 0x28a277c7d71691))) (q (q (w 0x2192051c56f09c2 0x11944da46a988a2 0x2eaa45cc5510b3e 0x26d665784830416) (w 0x4946134a6b8b72 0x214414282b895b7 0x141c34284049693 0x32b25b4c5810d0b)) (q (w 0x5fc3704b9d8146 0x28e2b780a3173a 0x24522b7c0e30025 0x88419c491581c6) (w 0x2dda110c2ed051a 0xdb426d83790006 0x24cc26083510782 0x2e425bbc49309be)))) (q (q (q (w 0x14fc3704b9d87b6 0x168c5714bb58da2 0x1b241968b2e9823 0x1b3421a8441081a) (w 0x1dfa60ac59d0aa2 0x341b6477f8a5e 0x1fb45f9816c985f 0x5b638b873f09c2)) (q (w 0x284c4668053158d 0x5b2563c4e10926 0xf04617416d8a7e 0x3a41a584c30982) (w 0x14c42aa855307fa 0x2b1a617c4e10926 0x14fc3d24c33832a 0x14cc51c864898a3))) (q (q (w 0x1f5c3f788af0a5e 0x192629c82b88a5f 0x23d434f8c2f0ae1 0x284a34fc4e10926) (w 0x5b42b848af934e 0x138424988f5185e 0x28c06685770d3e 0xfb453b416d8802)) (q (w 0x9544b2800d0406 0x193c5f388cd0782 0x193e27084931426 0x1bf20b6c1a702d9) (w 0x5b4628469f8a7e 0x23d606a869e82db 0x30240ca820f14b1 0x23d429f873f0e2e))))))) (q (q (q (q (q (q (w 0x269e16780a308a2 0x1ac51ccba903ed 0x9cc34b861d0bfa 0x1bb437e8c491962) (w 0x441a04a7781aa 0xd3c1a5838f001a 0x29660ca8a589753 0x1c5c082816b160d)) (q (w 0x3024035820f14b2 0x29dc29f873f0eb2 0x5ae05182cf134e 0x13b40e78bdd10c1) (w 0x269e13985f907f2 0x34406b805b14d5 0x33464489a680b7 0x35437a87510f4a))) (q (q (w 0x69c34b870f0bfa 0xb3c0b587a51962 0x13120b5c0a302da 0x10fc41c81e109c2) (w 0x6bc4b0416d82d6 0x14e424b895d098a 0xfe41ff87eb0a62 0x3f41858c56898b)) (q (w 0x14be29788650ae2 0x16c4da8bfb026d 0x34406b86130bae 0x1314191871680b7) (w 0x1e143ac805b0fde 0x33434f853f0f6a 0x28c0b682cf01aa 0x2b1440b416b82d6)))) (q (q (q (w 0xdf41bd834706a2 0xde41a38ac482db 0x16ec01a8359119a 0x10040b683d70706) (w 0x35c0838a6a82db 0xec20544c581a2 0x269e19f8404902f 0x10d42288c330e2d)) (q (w 0x35437e85770802 0x29ae5d483fe94b3 0x23341b38a7788b2 0x124c2708a13158e) (w 0x1bf42bb8401032a 0x1f3a509c0cd01aa 0x26d25f3c05d06b2 0x4145f385b916aa))) (q (q (w 0x1e1452c8a130e2e 0x34406b853f0f6a 0x5ac2bb85a90146 0x7ac09280569427) (w 0xd0403e8367013e 0xff404580871752 0x14c42a98177122a 0x22e4b0830312c6)) (q (w 0x4941fe834f0681 0x25744ca8539050e 0x29da045c1950116 0x16a04fc08b08c6) (w 0x1c5c082845110ca 0x1e143da80cd013e 0x1d6406a86fd0e7e 0x16a450982cf0a7e))))) (q (q (q (q (w 0x16e051816b0aee 0x26ca0b5c6210691 0x118e03584db1256 0x19c35a819b158d) (w 0x13840b6495d8aee 0x100421a844912ba 0x33c3af8769019a 0xec445788bf01a6)) (q (w 0x135c34686950fae 0x5b60d387091596 0x3f44c4495d8dde 0x17f409b83370bf2) (w 0x1a5c035861d0bc2 0x1d246588c4f04e6 0x1db4051895d059e 0x10d4457495d80b6))) (q (q (w 0x2b2c34687d71866 0x17e2457c5770802 0x10d42fe852f039e 0x22c13986970d1a) (w 0xb3c3a48cb1189e 0x1c8c05180cd115e 0x16c3b681a70e12 0x23ec565408b92ba)) (q (w 0x1db447dc43f0a5f 0x22e02d808b0eca 0x1cac4aec10718c5 0xce419b82f3071a) (w 0x9cc34b861d0bc2 0x1da40b687491962 0x22bc384416d8ebe 0x22be0b686ef034e)))) (q (q (q (w 0x1bbc45782cf013d 0x28c06685a902da 0x69c38487230aee 0x16e045805b0eda) (w 0x186a045c10717cd 0x5fc02d409f913a 0x16bc30d8a3882db 0x136c09b85dd0bbe)) (q (w 0x2dda44ec27300d6 0x225c3a885fb039e 0x4c426286171112 0x1ddc02d80a30802) (w 0x22743a882730f42 0x16c0518c110ea2 0x27c26248af82da 0x131204fc43f0e96))) (q (q (w 0x11fc19e86650c3a 0x4c421f83db1116 0x10fc3f789fd09b6 0x10fc3f789fd013e) (w 0x10fc41c409f89de 0x22bc0b680a3013e 0x10fc1ed8868813f 0x131626d873682db)) (q (w 0x5fc0008749003e 0x1974444816d020e 0x10fc3af83db08fe 0x321a0b6cc110eca) (w 0x120c13982f305d2 0x41c0bf872b0e92 0x199432c861d09de 0x1d7c3b483db08fe)))))) (q (q (q (q (q (w 0x30443b2816d087e 0x16e04f80a300b6 0x1c0437a86df0dcd 0x2c130864e813f) (w 0x30bc62c88cd0ada 0x13840f0849317fe 0x9843e1416d8802 0x9843ae44ef8e7e)) (q (w 0x4dc035816d0e3e 0x13bc56586970bc2 0xffc1f68ba882db 0x21442ca83f90c9f) (w 0x5b439887a90d32 0x13be29f84ee82db 0x14642928303105d 0x1d440f084c70a0e))) (q (q (w 0x4dc1a8837300d6 0x17843eb86830812 0x1a5c34686930a6a 0x154456584d707f2) (w 0x13bc2d487a50e62 0x16c066869f02da 0x27a0b6c0a301aa 0x784167437389de)) (q (w 0x14e41d6c2b3075a 0x1ea438783f90656 0x41405180cd06e6 0x35402d816d01fa) (w 0x14fc3e1416d8146 0x934493437380b6 0x1a646298c3c89df 0xa64468482f8aa2)))) (q (q (q (w 0x2f7c2d885bb0cee 0x14bc21e83ff068e 0x206426b83db116e 0xa6634986830d2a) (w 0xcac1d684ed17e5 0x11044338a9c875b 0xf6c1d68717020a 0x3341fc85390a7e)) (q (w 0x28c0b6837311ea 0x26c196826282db 0x2f3c28c81dd04f2 0xa2c0fb409b8326) (w 0x18742fe8a3884c7 0x235c201847e8517 0x227414586330cca 0x136c03583db04e6))) (q (q (w 0x1ea40bf875d06e7 0x16c051816d1822 0x3541b986ec875b 0x20bc1b9871e9073) (w 0x5e4652883910cf 0x16742f98c1101aa 0x1bd4398882e9073 0x21a65278136905f)) (q (w 0x414220806b07b6 0x35443386e70dda 0x3542f98839105e 0x28ba417c59d1822) (w 0xeb241cc51708e6 0x5b60b680a3105e 0x244214cc2991595 0x12a414c43ad8a0e))))) (q (q (q (q (w 0x34c067875f019a 0x1c8c45c87650146 0x5b43b6805b0ee2 0x2b2c53a88b68533) (w 0x1d2404d86b4905f 0x22fc34184630d96 0x135c56586950d26 0x1c8c45c87650aa2)) (q (w 0x33414c86ef0eda 0x5b402d87710146 0x10d440b872a8137 0x9842cb86030dde) (w 0xc4c18a831904de 0x1f5c1998339160e 0x1a5c346861d0bc2 0x15443af87691596))) (q (q (w 0x20ac172859f020a 0x16c3b880a30e46 0x5b404d87090eda 0x1104297876c84c3) (w 0x26c38482610eca 0x13f45c3409b82da 0x1fd434c89a308d6 0x30b43b887230abe)) (q (w 0x1dc42ce85431072 0x17cc486874884c3 0x11fc33285e10b3a 0x1104082877107b6) (w 0x1d9402d82610e12 0x16e0b6809b1822 0x175204dc2d90619 0x64c5e742298452)))) (q (q (q (w 0x11fc4e589f684c3 0x16c5da4299963e 0x102c01f88c288c7 0x101a40bc35900be) (w 0x7c46041098212 0x205c084440789b6 0xf6c40d843f0fae 0x2c9a084c273080e)) (q (w 0xf6c084867f18ba 0x1b640bf86cf09b6 0x28c23186e51822 0x9cc63740a380b6) (w 0x1b3c4a4810987b6 0x30542ce85510be6 0x118c0518c110db2 0xf345c8405b80b6))) (q (q (w 0x28e2b6849109ea 0xada231c0950fe1 0xb0429f87250e52 0xfb455f45f383c2) (w 0x6346008b010546 0x1e1c04a84890312 0x44c24483e9151e 0x10d422887170332)) (q (w 0x37c3c3872501d6 0x1a142bd411381de 0xa340da8cb50226 0x1f5c3f7884d0926) (w 0x9cc19c86130c2a 0x1f0c3c3875903d6 0x3bc17785f30a7e 0x3ac34f80cd01be)))))))))) (q (q (q (q (q (w 0x21f2089c05b18a2 0x12222bdc19f0a7e 0x131c1e68ba9078a 0x50c02c804b06fa) (w 0xffc1a3811903d6 0x9c5df81588be7 0x1a1c59340278056 0x131c45f83df0a0e)) (q (w 0x1b402585f30d82 0x1d640a181eb09b6 0x14d429f87250f0e 0x1a7c0cf80270af6) (w 0xffc1fc83ef07da 0x1c5c3548612804f 0x13242e283330f86 0x2a0c07e8313119a))) (q (q (w 0xb0415a82b117e2 0x1aca015c40103c2 0x2cb40a1c27304ee 0x68c36041598346) (w 0x185c444896b0be6 0x7ac15c83130662 0xffc1a387250f0e 0xd3c3ac827309b6)) (q (w 0x9c177802b0a7e 0x14e429a83ef07da 0x16c62883f907fe 0xf2402b40278226) (w 0x26ac1b38ba88057 0xc4c55f81138aa6 0x131a2bdc1eb0572 0x1ad2015c3670056)))) (q (q (q (w 0x15ec4b582a308c6 0x1a343f783f7068e 0x1db45658695117e 0x2f5428183ae88c7) (w 0xae40158b870626 0x14c429c853507da 0x9cc429870908c6 0x1c8c424813f027a)) (q (w 0x3bc00981eb01d6 0x1a5c30e805b01be 0x2502015c76d1596 0x214a09ec05900da) (w 0x52438481a31816 0xfdc1a3813d0ff2 0x1a5445f802b10c2 0x7ac3b684d71596))) (q (q (w 0x16c06f80ef0026 0xd3c009402b8ee2 0x4f61ff83f907de 0xae4424831315c9) (w 0x187409e81eb1506 0xfe456585390d2e 0x1d9402d876d0056 0x11444af402b804e)) (q (w 0x3f408a87091596 0x9c3b8876d0056 0xd041fb402780b6 0x4f61c7802b868a) (w 0x4fe00680070022 0x19821d7cc270439 0x16c013846389be 0x14cc2aa83ae804f))))) (q (q (w 0xebe2ba857109fe 0xfda2bdc3ed07f1 0x35464d45f387da 0x1a7e5ca86588d0b) (w 0x1b020adc15b05c5 0xfb429d42e380ce 0xd1407d83fc8d53 0xe3c0088007001a)) (q (w 0x4e23f8c4fd1752 0x181c09c47418e82 0xdea303c2ef01aa 0x1ac58347f991ce) (w 0x1fec581809a902f 0x26e41583ed161e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611138482535448580),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,810728206269186100),(17,6198813155830516449320),(18,756695457309204614),(19,9372085527155850346583),(20,6936718953624775065733),(21,89070240841860),(23,548888),(28,1324114368627269641),(30,10551960982613777399815),(39,126457663250575),(40,549711270910478348705445650567),(45,1139537711398584407),(61,828761849185280148),(62,92369178460297),(63,99517144965267),(69,51682885181447),(72,8191210140627843072015),(77,9408979012007352434841),(79,9334755132114578161692),(81,911201249501673743502608760873),(83,1072178182096708941664093413396),(96,837758051981418645),(101,10671595667),(108,103366240927781),(110,136901949825159),(112,9408961004756541432034),(116,1040433780048076967),(118,12147957893),(132,53332622671913),(133,25994340227052891329839108),(137,7748506942123434968247378591604798),(158,8043708269820587851908),(159,14631420108),(161,11275468849),(170,67103463518288104782012566),(172,557123798503385647134840102941),(173,5071142200200959281524266887250066),(175,3468379737509561810964),(181,213310356627460),(182,76473081297118850762317849),(191,16711999657),(193,10551960975468025602070),(194,140204713124028),(195,1819512527667970077),(196,68010268423848631332905102),(199,39715351877986009869311789911239737490),(211,69824827088921),(212,54710129021687399526416408),(213,950360688592978068),(221,1315079681447600132),(230,810742502202318980),(234,1324083581899038726),(235,1477290092405784584),(237,12148088965),(246,1035923583082487942),(249,732917934022454233872657055752),(252,16711999669),(260,9335097437577800917128),(262,1751958533056086060),(268,436899743067701256),(270,102266259734690),(272,1441321209106374676),(274,7464233776522854857858349510787138),(276,37480722203628425615786021),(278,8707908162161353302184),(284,8191075032089131950227),(290,544992731194359816),(295,3023169),(296,860289795288826018),(297,557135889458790364289495687303),(302,122060220457095),(304,76470978287233507569860753),(305,732891937578996597262670536712),(325,130870057134768111030018056),(332,980554901272097694702830632989),(336,76471347307691621823561876),(339,1121523314164293729),(343,130857454854319),(366,127006747730084),(368,124258908332187),(369,1116971880478351369),(380,11363433064927097757716),(383,851279847053607069),(385,1139514621251829917),(391,1135011022027194523),(401,210015244443679),(402,1148522919883980959),(410,1477288986652958799),(413,32040297639329678275895302),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(420,178125984538628),(430,262474421489161483201370275844),(431,1481744757793030224),(432,12027736550504854511622),(437,126458200178887),(438,117661570228358),(439,126457663250566),(441,3579060192607044050965),(449,15053020595190753755202),(451,923326993851793540),(454,1819524075560099884),(455,119860593524899),(463,140754468610253),(465,67707446749699107198189704),(468,13209454081026391023695),(469,24093073512),(470,1148555358832418927),(471,77380587548272443102847126),(472,227057674674255),(473,9150566960191495512184),(474,33249297426092078395867158),(476,140752589545632),(485,828761847910023316),(515,436875554885640197),(518,1148557009912316094),(519,572013784034934832),(549,1540281106178498585),(551,122407650373614628820762655),(553,2555846082063747991168796903096350),(561,16711999641),(577,1819630179841818684),(578,77681785949476976015360136),(582,1153045210403168337),(583,9445746397715199418513),(595,127554355568709),(603,131407277514886),(605,1121500772766572697),(610,1477224662806372377),(630,1286277),(631,13577871048540749692975),(632,886420684250553225023203098687),(633,207266465505374),(635,37782953658532082238308398),(637,1639378441399271468),(642,138554371571884),(646,13577272069241694453807),(649,1720444883556900943),(650,13503584176538181550126),(655,131407076245678),(656,139654017433774),(657,12148088980),(663,8120967262),(675,572013781686124592),(685,124259512541371),(686,1144052860663316666),(695,6641535013599545688116),(701,1794196),(705,38387453524891684802379814),(707,216195324652494868),(713,572023680109699166),(714,1153061709319626942),(726,1751936540138848260),(727,3481897),(728,1769950938648330244),(729,1787965337157812228),(730,23689920553),(731,14352044320389790793794),(732,1823994134176776196),(733,1842008532686258180),(734,7748447747163028619411),(735,175930249445405),(736,96724396547583608489189396),(737,3547445),(738,66527433310268),(740,3318029),(741,3318031),(742,3350799),(743,3547409),(744,14094344349),(745,84122639171612),(746,37480722203628425615786028),(749,3449113),(751,3514649),(752,3547417),(753,3547421),(754,3547423),(757,3350821),(759,8120721449),(761,1794244),(763,14430011540),(764,10920940892388331929625),(765,1333091880732508185),(766,3547433),(767,14499618272979467206722),(768,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(771,238710573406298120),(772,9408969982265559056532),(774,2150190453584585897409895756611588),(775,3350847),(776,20856405592772658254225414),(782,3547457),(783,3187055),(785,3252549),(786,3318085),(788,3318087),(790,3023177),(791,3481929),(792,963859941059395735),(794,12876304794493026664514),(795,14942340130748496445506),(796,14610298737421724516418),(797,3318109),(798,1139538264241643693),(799,80273342496875),(800,756685010740740136),(801,69825498415135),(802,3449175),(803,175930249560117),(804,116011228774550),(805,8523395679379461947524),(807,14161658004),(808,1134987379439861884),(810,188029844250711),(811,1143994578694602878),(816,16712007833),(817,963850593599782998),(819,2804215883863232135172),(820,3449191),(821,3481959),(824,3088681),(826,1035908187637710950),(828,684627416702812184),(830,311994441502579288907440308268),(833,3481969),(834,3468379728163981434902),(837,1008886589873487968),(839,3449209),(840,1121484278817038484),(844,140754603188397),(845,138548934582325),(846,3416445),(847,194070715285591),(848,38387453524888386267496496),(849,1117012568181407864),(852,137454121869490),(854,725163654659670032),(855,855785096216912007),(856,25233924137),(863,12987985065750416695304),(869,111230510583013615382306833),(873,126458266828947),(874,887298197302730884),(879,140204712927391),(884,1657385142991986736),(893,202866808307799),(897,77077802650529023699435670),(906,1148557008301703358),(910,815240603264663684),(912,1148557009911980194),(914,1116976830361927800),(916,139653480439977),(917,14942159953224739758086),(919,1153060605445709972),(921,104466155503782),(923,12101532530699741241369),(925,140754468380829),(926,9408979015306290380975),(928,3837283093786361233416),(930,1153060606586691772),(934,17181909173),(939,175926021685293),(944,9408668237791386419350),(949,732949363142068955020605325318),(954,76169005104756330836492318),(956,756688860038086696),(958,1035926876180766772),(959,115461677083684206663426110),(960,1035926878865449012),(961,1540287703248216083),(963,1116972980930379896),(965,1612349146718330967),(967,98966516506685),(971,1324114368560160774),(977,1657384043480219665),(982,6641395388264651063326),(987,202318260559913),(989,32040297616812779986280454),(991,1044962122311188615),(995,188023401332823),(996,139105000063037),(997,2892057),(998,104465954152598),(999,3468379737509561810952),(1000,3800466176179530096665),(1001,12618009843414641926169),(1002,1148536116574019782),(1003,3383639),(1004,29058629680),(1005,1071984270166614182),(1006,210015244574782),(1007,103366241099924),(1008,950367835888459945),(1009,1153061708313116883),(1010,68009604521225754697244822),(1011,69824827088918),(1012,1148557008368713906),(1013,140754468831380),(1014,127558852354181),(1015,3383679),(1016,76473302829214214172934296),(1017,140204713124076),(1018,8707673920001390084148),(1019,1477237857079926792),(1020,3837283093786361249800),(1021,14094344345),(1022,175926021685265),(1023,140754603188412),(1024,3579091736498750930966),(1025,4058752123909970722864),(1026,572013784035213392),(1027,833250051756556328),(1028,77380661434351573471240354),(1029,140204713124072),(1030,6641503475754548494366),(1031,1761476),(1032,1148519071190605974),(1033,1148519071995912342),(1034,436900847076171846),(1035,1261055727171264537),(1036,3514721),(1038,176478126587984),(1039,15089828501747556081668),(1040,1724931989905834064),(1041,1013428127752511641),(1042,270242368672964628),(1043,1148519072197238934),(1044,3137857),(1045,140204712927420),(1046,1720444884026613847),(1047,8120967260),(1048,756688860037414952),(1049,176480139927614),(1050,6161707973759518507049),(1051,1143998427991883828),(1053,262470492037476332793191841836),(1054,896315842521899142),(1055,1761428),(1056,1540282755445891091),(1057,9445872479810987868322),(1058,1441249748434731056),(1059,103366442524820),(1060,101715093651496),(1061,105015844151461),(1062,3416373),(1063,855785096015585430),(1064,140200551743650),(1065,69824827228191),(1066,1148557009912398008),(1067,118210789007510),(1068,1044936279962443912),(1069,3088705),(1070,8301741982433502462088),(1071,3383655),(1072,116010826121366),(1073,1139532766213980314),(1074,227055460081686),(1076,3579091732646768853000),(1077,12349366422),(1078,1143998428126150782),(1079,13154689157),(1080,14094073989),(1081,14899929238),(1082,136901613223960),(1083,138548666081304),(1084,1720525),(1085,69825901346903),(1087,8560329705974331129990),(1088,21475328041),(1089,1761485),(1090,175930383663135),(1091,15101255839),(1092,3449161),(1094,3837359667078345834504),(1095,3837359668177857462280),(1096,1153061709319880926),(1097,101167217877149),(1098,1139514621721690274),(1099,3449129),(1100,13614165527149926465544),(1101,16712007861),(1103,101167217803412),(1104,1022421580360442009),(1105,9224371956382669463709),(1106,1139538264241840292),(1107,69825498578975),(1108,4685936903969973608456),(1109,137454121795771),(1110,188023401275414),(1112,9187253260762869915798),(1113,1139534965237235890),(1114,436900847075967036),(1115,23623114844),(1116,9408979015306289889439),(1117,1148555905367113890),(1118,725166955677581328),(1119,3514697),(1121,436887649513685000),(1122,9372081014208897974367),(1123,193520556818449),(1124,77077212197062438848536726),(1125,153941761531924),(1126,8560329705974331154566),(1127,103366442524836),(1129,16712007849),(1130,1477234008789426184),(1131,1477234008789426201),(1132,136901345706132),(1133,436899746087772168),(1134,1477237858892300356),(1135,12101532525202183102489),(1136,4058770142156972343376),(1137,1589827848435712068),(1138,1148538315596882077),(1140,436887649513578516),(1141,436900845599399961),(1142,136901815607460),(1143,92368640614409),(1144,3579082725447514095624),(1145,136901949825174),(1147,139104932864153),(1148,139654889193525),(1149,69827109331031),(1150,153941762547737),(1151,1153061709319880894),(1152,153933305774085),(1153,153935184863237),(1154,127558516768901),(1155,210015244574814),(1156,176473294159880),(1157,270242368672964630),(1159,1212563),(1160,1148555359906676895),(1161,4685968447862150398000),(1162,846764701547470995),(1163,62870636653085369849487502),(1164,1212549),(1165,9371909852130196578344),(1166,16779067539),(1167,8080520668986331078804),(1168,139104932921569),(1169,140754468438164),(1170,9482770505096359821365),(1172,127558517104804),(1173,1212485),(1174,8707908162161353261224),(1175,139650795937950),(1176,127558852591782),(1177,136904701427878),(1178,631419243840446821342454792354),(1179,1013428127752904902),(1180,14430027923),(1181,14430027926),(1182,9150584977888807780472),(1183,1153061709118447775),(1185,109413756452999),(1186,139654017376430),(1187,4058770142157374799920),(1188,140754468945981),(1189,1481743658012770352),(1190,569516195697418111075786866836),(1191,1855543526596149296),(1192,828754151395762311),(1193,828761849185206425),(1194,70428452356703584194543766),(1195,10920940892388331790341),(1196,16711999672),(1197,846777897163571353),(1198,1261055727171215367),(1201,626450254497965287935378170004),(1202,1044962122310688903),(1203,1022420481855627428),(1204,12101951378660031537177),(1205,180324470693905),(1206,1022418282630906004),(1207,1040432680938946695),(1208,549697367230418014353709252753),(1209,9371774751292563570836),(1210,1135011021691650204),(1211,828761849185075333),(1212,131403989008559),(1213,77380661434328480975593634),(1214,101167217893526),(1215,572017632124321840),(1216,175930383761439),(1217,945865335302799494),(1218,1148541614467727510),(1219,4685936917165053018153),(1221,13577375654783514107952),(1222,1148555358832672879),(1223,210560637960240),(1224,1441221703773847583),(1225,101167016493119),(1226,8191183127276483240086),(1227,9408668239440653861014),(1228,188026622558295),(1229,13503584176538181550119),(1230,1153060609606885573),(1231,7261360160767892067376882411159556),(1232,140199880548505),(1234,1720444882482872351),(1235,188022797295683),(1236,1315079681783144452),(1238,118211593429015),(1239,21476384816),(1240,846777897163571333),(1242,1819630179841818677),(1243,1657456061760471088),(1244,15053020599039849799746),(1245,139104060145843),(1246,138003139313814),(1247,1261023840260128773),(1248,111230510583050449021698096),(1249,130568674459802366024081456),(1250,1135008823070654488),(1251,1144031963700273247),(1252,1139531116677685405),(1253,1585336894333083677),(1254,77078171589914098054824056),(1255,9445872475962495828130),(1256,67102393472023290447011975),(1257,14429888669),(1258,9482775003198496850098),(1259,9150589481488032718968),(1260,9408965504507206557855),(1261,9372085538152712339582),(1262,202317321011280),(1263,13577290084190966644815),(1264,1387137825308483604),(1265,9150553421901131186296),(1266,210015244132399),(1267,1261126106317266952),(1268,103366241058964),(1269,1153061709319749791),(1270,14899929247),(1271,14899929111),(1272,1135025313731870844),(1273,468427693735067656),(1274,1148556456263385118),(1276,168797668150216573936684183442075429158916),(1277,138553498476640),(1278,210015244607582),(1279,63473212927221098099327446318045315116),(1280,140754468946029),(1281,12101532530699875459097),(1282,1720568580225638479),(1283,108312969494662),(1284,1286291),(1285,175930249535519),(1286,9297974246605583335548),(1287,544992731194376212),(1288,31433842382078812268691464),(1290,1040435979473830023),(1291,66527433293872),(1292,968378385436033183),(1293,194065480204296),(1294,139100368961693),(1295,981902380337037398),(1296,176480139853886),(1297,3837202016899514548232),(1298,25703202876),(1299,122060220711062),(1300,886432171444096440866301599782),(1301,69825297104956),(1302,64983600163954495997550600),(1303,1148557009912447198),(1304,9335115446478148223133),(1305,3837283092686849622024),(1306,2056388),(1307,15680200863405396230152),(1309,194065480204308),(1310,122408425186410819356295234),(1311,1761301),(1312,1148557009912430780),(1313,163279154626568),(1314,122060220809369),(1315,1585335794821480477),(1316,103366442524835),(1317,999917328870326343),(1318,999917328869679127),(1320,3579091732646768836616),(1321,1040449725516660871),(1322,27649359920),(1323,69825297104944),(1325,59847953106111429574983815),(1326,69825901084720),(1327,136901345706141),(1328,7564011834922329342097),(1329,140204713124024),(1330,53198639737299335484866695),(1331,572017632124207135),(1332,572017632325533727),(1333,14631420052),(1334,1585320400517718047),(1335,77075810203988687486001314),(1336,1783483730783207455),(1337,140202431144134),(1340,101166210342935),(1341,828750302635163781),(1342,139104932864184),(1343,140204444491960),(1344,4685936913315822444552),(1345,828760198239912071),(1346,563003285842878486),(1347,968375085223190663),(1348,126458804101254),(1349,1035946125889290374),(1350,2576128491667288936085707345477676),(1352,1720444883556876350),(1353,4058752123909836505136),(1354,828750302635262087),(1355,139104999669933),(1356,98967321780264),(1357,9187550532977523703905),(1358,1585320400987488287),(1359,136905037242564),(1360,756692158707171368),(1361,815243901531111464),(1362,136904701427847),(1363,9297870650066969813079),(1364,49185168233309300081404287133052903460),(1365,1657421977034260584),(1366,57430765635247113562521640),(1367,136905171460193),(1368,77380661294714143345311906),(1369,4685936913315822510097),(1370,227054990180374),(1371,1035925232349929606),(1372,3837386685927330594824),(1373,197370860912702),(1374,14430027911),(1375,137454457340082),(1376,1720453),(1377,1261037034668236822),(1378,15235317908),(1380,99516138307731),(1381,3080313),(1382,1148557009174118590),(1383,68009715161149554038136982),(1384,1697914238821498888),(1385,1761413),(1386,8560239617486827618436),(1387,1253509),(1388,118211594543254),(1389,1040429382202810503),(1390,9335178506219384225951),(1391,140204444549345),(1392,9445881522748464136354),(1393,17181909223),(1395,16711614569),(1396,14899929286),(1397,122060220809351),(1398,14899929223),(1399,118211594215559),(1400,1153061707440185501),(1401,140752588628049),(1402,140754468937876),(1403,153933305790481),(1404,16711614633),(1405,16711491737),(1406,140204713017569),(1407,8191322758109539254407),(1409,14094147737),(1410,14429692057),(1411,1261055726500126728),(1412,27649843304),(1413,138003609215111),(1414,1135026966690889852),(1416,1153061706366836926),(1417,67103316034428948330987652),(1418,140754468831428),(1419,1013431975908991133),(1420,202317522337809),(1421,138554371571901),(1422,122060489285767),(1423,193520556818509),(1424,17181909161),(1425,136904701313193),(1426,2695489),(1427,1657385142991847465),(1428,4685968444013859700798),(1429,25234841721),(1431,9445872513896787853474),(1432,1585320401323089951),(1433,12752191651),(1434,14429888665),(1435,10921224649951651635208),(1436,122060489285782),(1437,14899929241),(1438,2039977),(1439,101166211055763),(1440,1008926177124515936),(1441,29058629673),(1442,1017926228882333860),(1443,16040902799),(1444,9408681745291330994326),(1445,69824827326495),(1446,14899929235),(1447,23623114846),(1448,175930249289745),(1449,227057674674207),(1451,140754468831411),(1452,103915929854108),(1453,103366241099940),(1454,119687567288493311217205314),(1455,9408965508355497230498),(1456,115461875736709),(1457,12101532534548031938567),(1458,1071983720075411495),(1459,47193029724323313617874886896212115460),(1460,7748727289405614060789395989651518),(1461,468412845831389201),(1462,111230510583004267922563120),(1463,71939609680747172510089351),(1464,9297848146915528573052),(1465,828750302635253896),(1466,24763678768),(1468,1315111018065862660),(1469,6789122481387425939592),(1470,12101532543345400348740),(1471,129757540024453),(1472,7464832944337719897384996607475753),(1473,188026622632023),(1474,12148048025),(1475,981897982156111924),(1476,855785095612850311),(1477,999917327125627030),(1478,855776849074315417),(1479,103366240968852),(1480,1657384043480219689),(1481,1842030525804879918),(1482,227056064118871),(1483,176478529241175),(1484,9408979010355736232111),(1485,2535563670948496279326199804018734),(1486,1657384043480358953),(1487,17181909145),(1488,3468379737509964488712),(1489,10920940892388331913241),(1490,126457663250599),(1491,33551491928950896100589612),(1492,14631420101),(1493,1819512527668027438),(1494,69825901371486),(1495,69825901371479),(1496,1035947774888738918),(1497,227056064061462),(1499,572013784035098655),(1500,1661888742619406423),(1501,981897982156013608),(1502,13577299091389214728261),(1504,756690507694317608),(1505,101167217795220),(1506,77078245408419435487944857),(1507,563016480854622267),(1508,127006747828393),(1509,53199193144132843315757192),(1510,10330568523584068886553),(1512,9408852879875328245790),(1513,12617949353),(1514,105014904504479),(1515,111225861345967199717154864),(1516,1008899235196436532),(1517,6641507992001781465140),(1518,1008893737839919200),(1520,76471605562108653757284511),(1521,828758550046302358),(1522,626455090828532135695547121814),(1524,1441249747360153639),(1525,1657394489109315631),(1526,12101532537847171039300),(1527,108205650059062088722899048),(1528,1013411081899679892),(1529,1116980128896811128),(1530,9371990951566763212966),(1531,3579060207449779937300),(1532,9187491942746289111164),(1534,9408956469815530389624),(1535,1139538264241578153),(1536,9150598490336890331256),(1537,9150598493085333971064),(1538,9408956492908697215096),(1539,572014333119815688),(1540,1153060604506030237),(1542,436900843653111828),(1543,1148555357825917087),(1545,154488296628246),(1547,9408956494009484279928),(1548,911193995134991197654200680496),(1549,9408915964910768808070),(1550,436899746759016496),(1551,7342632901535245418628),(1552,1134994527406293116),(1553,262463237929012188374643032068),(1554,32987026718737),(1555,1040429382202810518),(1556,828760199112368275),(1557,21475328045),(1560,1720444883556876319),(1562,12101532540045724098568),(1563,9335174024058354057312),(1564,572013783363493896),(1565,1261055726500126740),(1567,1477234008789426193),(1568,9445881522748531531966),(1569,1914090321752105008),(1570,851279296895164548),(1571,6862963503626974257287),(1573,1144006672785547369),(1574,631419546256495266526410383522),(1578,9445881522747927412910),(1580,140754468946125),(1581,77077249176143169047486504),(1583,77380587570814631703576744),(1584,37480722203630075017445420),(1586,3579091732647842619412),(1587,860291444757594268),(1588,572014333119815728),(1589,1819630178432172085),(1590,140203303690415),(1591,436900846270644272),(1592,10920940892388331929607),(1593,74959046177398833338679416),(1594,13577375661930608123952),(1595,1144015472569794708),(1596,6789108968389184987272),(1597,1139514621721690279),(1598,61147003097276738669403987538306531372),(1599,68010121075103512023670824),(1600,140204444541135),(1602,138001461330070),(1604,1008898683628757088),(1605,92369916469353),(1606,1153045214363123871),(1607,124807321944214),(1608,9371662144808131002494),(1609,140754468757692),(1610,631419546256495262678119686306),(1614,423386195406520339),(1615,14905541226990418763829),(1616,15571107973),(1617,66523205148692),(1619,139650057355385),(1620,21476384809),(1621,1040433780048060578),(1622,98966248038424),(1625,846764701413154949),(1626,139103389196452),(1629,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c443f187fb18cd 0xee4243819f0776 0xd9c26347e388c2 0x25ea0f4c51b03d2) (w 0x2fc07d481b8576 0x154c4ce85f29073 0x15c424b8a3490cf 0x1fc458a487d8aea)) (q (w 0xe3c1a247f19752 0x14c462c800d071f 0x1fc41fb8a0909da 0x21f449047f19752) (w 0x136c26687529117 0x22be2288ba0913b 0x12363e7848d0ff1 0x23061ea842f0901))) (q (q (w 0x99e18d8267066d 0x20ec468c24d0a4d 0x110429748e78baa 0x2436524872291eb) (w 0x10d422089eb0e0d 0x285a493c75d0a5e 0x249a4a0c27309b2 0x249e172894111f6)) (q (w 0x2e724afc7ff0eb9 0x1a0c2ba896189ea 0x249c4af85450d26 0x257c3ff8c4a92bf) (w 0x285a47dc8fb124e 0x32243a8827305ca 0x139c62f492791f6 0x150c2548c7509ea)))) (q (q (q (w 0x249c3ff87a892bf 0x1a0c63a498991f6 0x7a42a2879f0d26 0x3e44e78b410d16) (w 0x13fc27e855301ca 0x15c4649872f09ea 0x1cbe3b287310aea 0x3c415e811512e5)) (q (w 0x268e0788b8e933b 0x249c644853f0e5d 0x23ec3a882731312 0x61c27785728e5f) (w 0x13be50b833705ca 0x34c09c801702c9 0x20400bc5e30bc2 0x10ca040c2d302d2))) (q (q (w 0x1844df41658c6a 0x18d63f78a0482d3 0xce247dc9fd0f79 0xd22493c2f304da) (w 0xf6c46a837700ca 0x145410585d49313 0x19dc4c483571702 0x13ac2db85ff0c42)) (q (w 0x22fc2f783db044a 0x151434986830d2a 0x262607583fe8cef 0x15ca4d5c5ad0c41) (w 0x14fc3b34497892e 0x26fe1d682249367 0x1a0c2af870707b6 0x4bc01785450d26))))) (q (q (q (q (w 0x23042af86770aa2 0x10d42a286951032 0x14bc21b843d087e 0x11dc39785430b52) (w 0x10ac23d48f591ea 0x175446849cf886e 0xbcc174860511a3 0x25044dc83d3066e)) (q (w 0x1a0c34b861d04e6 0x206458f847f0d26 0x61a4fbc5450d2a 0xbce19b82f311a2) (w 0x3ac13089d90ea5 0x1bb4359870706ae 0xe645c883770e3e 0x892468c551073a))) (q (q (w 0x1204468816509d6 0x4bc017855f07b6 0x10d421e84370882 0x16a42a886cb0a5e) (w 0x22fc23b872f0a86 0x1a4c34186951032 0x27e2468c8f50a8a 0x4cc09b840b0076)) (q (w 0x17141698017103e 0x9ac13781871076 0x1b3c4dc863709de 0x178430e855f0eaa) (w 0x273c34986830d2e 0x1a343eb89a71182 0x206423f83d308f6 0x27da00bc5450d2a)))) (q (q (q (w 0x157c4d380170f6e 0x1a4c341868d0fae 0x151434a8819139e 0x1a0c2af89be802f) (w 0x23043a585510d26 0xf4e2a286951032 0x61c41d80810b89 0x1a5c2f1826b04de)) (q (w 0x23042db85c70c6e 0x2062a286951032 0x11e404082f3142d 0x1b3c383863707a6) (w 0x18742af874b0eaa 0x154436588c10d2e 0x1a4c34186951032 0x110433b84350a8a))) (q (q (w 0x15dc2a88017087a 0x157c4e788c10b52 0x206423b872f0a86 0x5e46885450d2a) (w 0x21c06689d912c5 0xd5c05581330ea6 0x14b41bb82650806 0x1afc1ce839900b2)) (q (w 0xf6c3208165012a 0x64c50484ed105e 0x1c1c2a886cb0d66 0x1d54367891b0dda) (w 0x10042af874b0e3e 0x206445f86970bc2 0x151434986830d2a 0x10f421a801711a2)))))) (q (q (q (q (q (w 0x2062978441086e 0x26e4105860f063d 0xbce1ec82d111ce 0x15cc07e84ff12e1) (w 0x1c2c35b88bd0812 0xbcc19f87270de2 0xb942a889c10d96 0x1edc4a085a9066e)) (q (w 0x10dc220808104e6 0x14bc21a843f087a 0x1cbc2a1855f002e 0x1f5c34b861d08ee) (w 0x151434986830d1a 0x10bc4fc401789ae 0x11ec21589b88103 0x142441642f388fe))) (q (q (w 0x3c416382a0863f 0xd221e9c7090e0a 0x6e1bd83770036 0x1c241e9827f1731) (w 0x5c29f81ef1092 0xf4e2978441086a 0x78448e8285031d 0x2e3445082b3109e)) (q (w 0x212419581151222 0x7bc2a883d30a7e 0xf4e2978435002e 0x14fc3b888370a45) (w 0x14bc21f801707a6 0x14941ce816487a7 0x10264c6852487b3 0x1202277c3db13b9)))) (q (q (q (w 0x1a0c34a881907b2 0x29bc44a43d98d26 0x171e13f82bb060e 0x5c366860f97a6) (w 0x39433c467787a6 0x78439482b08d6f 0x19dc372887b0db6 0x14fc36882bb04fe)) (q (w 0x32b233bc3d3002e 0x2e2435b46bf87a6 0x1afc15d81db0352 0x110437286c90656) (w 0x5c2af8677087e 0x15444c641a987a6 0x1e34385832b095a 0x2304112433f867e))) (q (q (w 0x206421b843d07b2 0x151434986830d2a 0x15442cd850707b6 0x1dc43b487090656) (w 0x1a3442f833f0a7e 0x10fc21a855f0a8a 0x16c4d9852f0882 0x31ec15b433f87a6)) (q (w 0xb942e28313109e 0x2cca1e9cbd30576 0xb942e385c50626 0x232c3b046778576) (w 0x233c52480cd037a 0xaec13f86770fbe 0xcfc2a286970bc2 0x32420d4c1a9002e))))) (q (q (q (q (w 0x2f545c44677823e 0x76c33b83d28d6f 0x14bc21f81a9138e 0x5e19f80170802) (w 0x5a0d4c05b0db5 0x1f8429d401789ae 0x154462683010502 0xfbc07283f8867f)) (q (w 0x1afe1ab88de87a7 0x328a365c0171975 0x217c3c54729819a 0x1b644d789a28fbf) (w 0x1a5c30e8273002e 0x24ac35f47e18a8a 0x22fc36587e10e52 0x1e7c3a885450d2a))) (q (q (w 0x1e2a3f0c4d7002e 0x21263ae878b8a12 0x1a343efc5090fbd 0x26c5dd48a18a8a) (w 0x20ac34c84fd0fc6 0x26bc41548bd95fa 0x276a46fc27311a3 0xee424880a3073e)) (q (w 0x67c0ac87008147 0x3182051c7710146 0x31d4593882d043e 0x28c28483b112be) (w 0x18742af827311be 0x1a0c34687ef0d2e 0x2a6465685450d26 0x2ad2051c4d7005e)))) (q (q (q (w 0x1a342af8bd1020a 0xd5c346885f1092 0x74c0dc866682b3 0x22842fd81f70f5a) (w 0x280c583839304e6 0x5642f7806b0d7e 0x5c2af83570f06 0x1f5c34b85fd0bc2)) (q (w 0x151434a88bf0d1a 0x28e26b87e10146 0x3f438381890285 0x2d4c63a80a1086a) (w 0x1f1c456815d1752 0x225427a834f0682 0xfbc1f6875d0602 0x22f449187eb07fe))) (q (q (w 0x1c7c36780f10ff6 0x248a050c7d70e76 0x1a5c30e80f1135e 0x2344372415d84e6) (w 0x9cc34b861d02ba 0x1754115833882bb 0x31d4593882d072e 0x5740c4c5090762)) (q (w 0x157c01780a104e6 0x1a343f786970c3a 0x2862a286930d06 0xd241cbc81f0c4d) (w 0x8a21d8c169026e 0x142463a81f7105a 0xec404f827307a2 0x1afc5018b070726))))))) (q (q (q (q (q (q (w 0x2840ac85ef00d6 0x17f43f788bf0d06 0x1a3434a86930bc2 0x157c1ab85450d2e) (w 0x135c051873b002e 0x217c424409f8fc2 0x127c29a83f68143 0x2e441bb84f5068e)) (q (w 0x74c01086668147 0x280c2fd81f707ae 0x1e0c03586bf02b3 0x68c244422986ae) (w 0xf7c3e386c5086a 0x8a437280a3079a 0x1a5c2fe835704e6 0x1a5445f868d0fae))) (q (q (w 0x17bc2a286930d06 0x28c13981888147 0x1fbc34180a10bde 0x1a5c34686930c3a) (w 0x167c26b855f0a8a 0x1f842a184e7013e 0x5ca050c9b3013f 0x23c13e830904a6)) (q (w 0x68c1f180ad0166 0x1c7435e809900da 0xd3c31e8ba912d6 0x14d41f683470696) (w 0x28407887fb07fe 0x1d4c2a184e70db6 0x151434a88bf0e6a 0x23e26b87e1013e)))) (q (q (q (w 0x2665c884a70e6d 0xc6c15b8a8d1331 0x6dc19b8313062e 0x1eac3bd82cf0ece) (w 0x2863a9812f04e6 0x2d8c051c72b030d 0xec4651833904ce 0xf5c0508a1d0dee)) (q (w 0x7dc0e781b50132 0x1ecc047806b0bf6 0x1f5c45f868311be 0x1a4c30e85e10bfa) (w 0x151434b868d0d2a 0x1d4c3bd87ab04e6 0x135c27387e1013e 0xfb4472408f8a86))) (q (q (w 0x13cc579852a8133 0x151428486930d06 0x2865a18696813f 0x15ca056c8370dc9) (w 0xae2059ccb5188a 0x2ad45844189824a 0x94e17783328453 0xa8213ec0f90cf1)) (q (w 0x2f74345884f01ca 0x1cc415d81db1712 0x129c1938be0894f 0x1b7c31844a78e62) (w 0x6c40d787470572 0xd5c3c1899e89cf 0x1f8c04d8a6a89e7 0x2bf427f882b0b3e))))) (q (q (q (q (w 0x3bc006813c8c63 0x18c43f1809b01be 0x13fc27e882b0b3e 0x3c45ec409b95fa) (w 0x23c29f86d90eca 0xb1c0d5413d802e 0x2b43b883f9038a 0x135c29f809b1142)) (q (w 0x1b22056c08f027a 0x1b9443d84510d6e 0x39418385c70cf2 0x148c0ed8bd30576) (w 0x14fc05686cd0da2 0x1cc430740ad811e 0x4f600b853f0eca 0x1ea40d384a70e1d))) (q (q (w 0x14fc3b2813d094f 0x31f45f5413d802e 0x22b2105c20b04d6 0x1cac48045c7820a) (w 0x183e2f685f10b62 0xccc18984e717c9 0x10045e982bb05ca 0x171c3d68bb301fa)) (q (w 0x4f409780170abe 0x1a343eb86970c3a 0x1a3429f87df0a8a 0x132c056808f0a8a) (w 0xb1c29c8952815b 0x14fc3b381c50ff6 0x4f6056808f0db6 0x3940de86b70ce9)))) (q (q (q (w 0x2f8c44a82a116b6 0x1cd407e81db0576 0x14fc40d876683b7 0x1cd43d9859f1056) (w 0x2b404780170f3e 0x4cc06685228543 0x1c4429f876703b6 0x1a5c2f082a1034e)) (q (w 0x2b4047813d0a8a 0x2a84613408f89ae 0x11401240ad8e0e 0x1d72022c0b50162) (w 0x2e8a058c7071172 0x167c0ae413d84e6 0x167c404415d8dca 0x16e20edc71f0eba))) (q (q (w 0x1b3a150c72b1202 0x1c7c058415d82ba 0x23c0ae8c3b1946 0x2c62a286970bc2) (w 0xa8413f81eb014d 0x1bb401a81330202 0x3342f087551546 0x7ac0c440a781ee)) (q (w 0x2c0d988cc8313 0x41c08082a089cf 0x18c624e829e8b8f 0x4641a2463d8ae6) (w 0x225429d891d12fa 0x3b413f82bd0ace 0x1b2c39884931346 0x199e00b808f0e5e)))))) (q (q (q (q (q (w 0x309c3b5889501b1 0x33c07e81070c1e 0x17842548ca3026e 0x13742a286970bfa) (w 0xffa06cc27f00d6 0xc2450e8573093a 0xfe429880d90dea 0x1b640358b070e1e)) (q (w 0x1cc43bb808f0cce 0x151434b85e10d96 0x36600b875109ba 0x36407887290db1) (w 0x36600b87510d96 0x1fc10480710d15 0xcfc253407f858e 0x1b2c5e4807f0db2))) (q (q (w 0x36427087ed17fe 0x23c24980170e62 0x44c2b284a480ff 0x9a06cc31315ba) (w 0x23c00b805b0136 0xd040f48894802f 0x26c15e8bc28137 0xfb41a78ba90c7a)) (q (w 0xffc298853907de 0x26e24980f10ff6 0x41c02e83590919 0x17040a1872b0336) (w 0x79c19c84830e0e 0x1bb40ed81a704fe 0x18743aa874b0d9e 0x2842a286970bc2)))) (q (q (q (w 0x135c2a280170136 0xc24172808f00fe 0x28603f8017112a 0x2b2089c1cb16fd) (w 0x1b3c0ed81a704fe 0x7a656d86c8815b 0x18740898ca90159 0x15ac26b85450d2e)) (q (w 0x26c24988950142 0x286047807f002e 0x2a8448e8a150689 0x1c1c2aa83211156) (w 0x2b40d3827f043a 0x23c24986cf03b6 0x19e45a981e8815b 0xe42f685b1016e))) (q (q (w 0x306201cc4a9047e 0x15542b984f50932 0x17c0e78039043a 0x9fc0fb81f100ca) (w 0x23c249815d04e6 0x1a5c2fe868d036a 0x17bc2a286930d06 0x5c0e481cb015a)) (q (w 0x17f4056813d0073 0x7240e585450d2e 0x2844f484d7036a 0x23c03f80170136) (w 0x79c4bc8b6e80bf 0x22540568ca30cf2 0x124c183828f0526 0x3e407280cd011e))))) (q (q (q (q (w 0x36415c4065802e 0x214c3648125075e 0x19e413f81eb04e6 0x39424986cf0072) (w 0x1fbc06680b101f2 0x19426b85450d1a 0x23c00b809b00be 0x1d2c053403980fe)) (q (w 0x328c26b85450d2e 0x5c02f80cd0072 0xce201cc08f00fe 0xb943b585e91352) (w 0x41c14f860f0542 0x5a409b80cd019e 0x18742f085fd1946 0x151403586eb0d2e))) (q (q (w 0x322c38f86cd143a 0xe40d881ad0e4e 0x5c04d82890952 0x1fa01cc08f00fe) (w 0x9541014017802e 0x3a410e89650fb6 0x17e14182810682 0x19601c8523002d)) (q (w 0x17c25085690a75 0x13845ff81c51792 0x1941fa8bd30926 0x5c2708bc90fda) (w 0x1004273808f0072 0x5e047803909c2 0x13ca01cc87b0eb9 0x196402fc7d710be)))) (q (q (q (w 0x223c23f805d00c6 0xdcc474406586ae 0x23e18b883a80ff 0x16bc30d8be90bf5) (w 0x26e13985dd0bbe 0x96c25e83c10a3d 0x16642988c850836 0x117443940a18b2e)) (q (w 0xadc2c5854a814f 0x15043dc40ad8fb6 0x18fa06cc59d0163 0x3a6091812b01f2) (w 0x2b8a09eca630161 0x1da20aec7bd01b2 0x233a0aec15d03f2 0x14f40e487b9060e))) (q (q (w 0x1ef439c80e90ec2 0x1d52074c27f0f2a 0xaf415d86dd1946 0x1eda074c0cd01d2) (w 0x76e2a286930d06 0x135c07485230eaa 0x7a607c897681d3 0x3a40fcc53f0ed1)) (q (w 0x3a63d5815d0f6a 0x2c20aecba5056d 0x11744c282a9081a 0x7a2058c2bf0ed2) (w 0x14fc3b4820984fe 0x1e54091812b0c7e 0x14ec1838966847f 0xfac13f89970392)))))))) (q (q (q (q (q (q (q (w 0x14fc3dc87690aa2 0x1ef4147c7390a7a 0x1ef211fc795047e 0x274c37c413d827a) (w 0x1a1c40c88b70862 0x1ee426483db13ba 0x1da43ca8a630a9e 0x1ed453f87a1027a)) (q (w 0x4e209ec7bd047e 0x277434485e10516 0x132403583db04e6 0x1d543b480d90a92) (w 0x76a06cc2c3057e 0x1da415d875509a6 0x4f406c87b50a7e 0x3663de86dd01d2))) (q (q (w 0x1e82074c1f90f69 0x14f43da41db814e 0x117457484110162 0x2c438a87b88163) (w 0x1e8422e81db0552 0x1ef43ca813d01b2 0xb1415e80e88163 0x3a608e828e81b3)) (q (w 0x298c3da87bd01b2 0x1f3209ec7bd01b2 0x15042a687690b1a 0x3a43da8b3b023a) (w 0x2c406c813d0f72 0x1da2058c7950f7a 0x1f340fc40d98a82 0x1a3c56540e9823a)))) (q (q (q (w 0x3a4189857d0d4a 0xaf40fc40e989d6 0x132427740e981d2 0xc4c21a8580827b) (w 0x10620edc2b71716 0x1f7421a87ab0972 0x2e9211fc4eb0b02 0x105420b846f054e)) (q (w 0xc7415987130a72 0x1fbc0ed823f0626 0x1e84330813d0cfe 0xb1408e84eb11ee) (w 0xefc25c836e827b 0x198420a841715de 0xb1408e82b30a72 0x1eac1f58954847f))) (q (q (w 0x153c27584c90b06 0xc4c0e782c5023a 0x12c2147c23f055a 0x132425c87ab1576) (w 0x10d420c83510cc2 0x73c08e84eb051e 0x36211fc23f0626 0x1ee411f82b504fe)) (q (w 0x36608e82c5027a 0x1ed209ec8290af9 0x18fa06cc0d901d2 0x2bb4074c3f7069e) (w 0x8fe3ca8b4d07d6 0xfda147cba9101d 0x115414742a79752 0x1e5411f82ad88b6))))) (q (q (q (q (w 0x1c4c09482b2847f 0x23ec2be84470626 0x217c0948bee858f 0x13bc5db867f0e26) (w 0x2c8c3d584cd07b6 0xb1a19fc2bf04fe 0x25ca163c57709d6 0x4e409b80cd01fa)) (q (w 0x1ac16386ab0bc2 0x1ce415f833f0eaa 0xb1e13f85770f2a 0x1514349868309dd) (w 0x1e8416387b509ae 0x36411f81f90dba 0x3a20fcc7950162 0x3a61f58939157a))) (q (q (w 0x10d422389ed0e25 0x2cf44758754858f 0x1ed407482c706a2 0x9cc267894681d3) (w 0x1e840fc80e8858f 0x2c406c86dd047e 0x206445b40b18f2a 0x136c37440d98c36)) (q (w 0x105c237836e81d3 0xe2c1f441f9882a 0x122c0cd84870712 0xcfe1278528847f) (w 0xfe421382d90181 0x154c2b8855307da 0xdea060c23f0916 0x178445f8137149a)))) (q (q (q (w 0x14ea11fc6970d2a 0xae216cc1b10366 0x1154060405580aa 0x2ba45a68b1286b3) (w 0xfac56987f108b6 0x128411a892c875f 0x131c0d78caa846b 0xd0440744118926)) (q (w 0x129e0358a1a891b 0x109a258c4cd16f9 0xb5c16f87ff0b12 0x80c1188505189a) (w 0x12c1a5873f093a 0x2ea41f685570a76 0x124c27081e30982 0x12840e08c9485af))) (q (q (w 0x14ec270873f05ae 0x2ea41f684930aae 0x31c233864a85af 0x14ec16b878706da) (w 0x1cfc5d483ed0aae 0x31e27087ed0926 0xb5e28b8363097d 0xb7e09581230681)) (q (w 0x6609b80190265 0x15d42b985510b51 0x124c26f84be884f 0x72c4b68904893b) (w 0x139e2148382897b 0xd161a183450825 0x13be302867309f5 0x128a279c2ef0c85)))))) (q (q (q (q (q (w 0x110434f44fb89be 0x304c09b4523953a 0x4b605f812c8a53 0xf2a294c0fd0a51) (w 0x4dc09c80fd019a 0x35460981328797 0x6bc0d984c28a97 0x11b42338b868aab)) (q (w 0x15ae00b87628ad3 0x131a2c1c5090ce9 0x1d0a2c4c1b3035e 0xfac16c458b8a82) (w 0x254a2d8c55105b3 0x17060d681b10596 0x2ccc4358115065d 0x15dc10d8215058a))) (q (q (w 0x167462a432f8e7e 0x298a307c58b0bdf 0x9cc320463d858a 0xd5c1ed88008c7f) (w 0x195c31e858a8ccf 0x1cfc2e08013065e 0x1b3400780050016 0x6bc005887e865f)) (q (w 0xe645f6458b8366 0x18f629e87428b83 0xbdc2e24673802e 0x6cc0d684a08cf3) (w 0x19ce339832e8d17 0x47459d8a89082d 0x2cd439146b787d6 0x1400786630a7e)))) (q (q (q (w 0xf2438146cb8016 0x1b2a1e4c18d0786 0xcbe366832f0ce6 0xdba339c36f0835) (w 0x14fc00946cb876e 0xe9c29e82248d9b 0x1c7c1ce84e10a3e 0x1a4c3418b270a4a)) (q (w 0x20bc2978acb083e 0x13242838727042a 0x10c085422587b6 0x235c0bd80b90806) (w 0x4dc09c85f912ae 0x17842fe8889066e 0x200c34486810c3a 0x19040358273164e))) (q (q (w 0x3c112873f09ca 0x141c393800b000a 0x10e1ed832f0992 0x21620bdcb750dd1) (w 0x3f43fc805909ca 0x89619782c310d6 0x9cc46b8b25066d 0x166456685aa8807)) (q (w 0x141c2bc87470dbb 0x1d1a37cc313086a 0x1c4e33187038b62 0x2c0078005002e) (w 0x1c7651e838c8e2b 0x1a2a394c7390e4e 0x1c542d585990086 0x13d41ce87290e8e))))) (q (q (q (q (w 0x1be4374852504de 0x10d41ed84770626 0x1a4c341882f0a5e 0x143c384d70a8a) (w 0x20ea021c00b001e 0x2f1c216856113be 0x107c2e287390e4e 0x9ac13786930d06)) (q (w 0x151434b861d066e 0x2eac5ad872284df 0x1ce439381ad0c6e 0x110c381468b85ca) (w 0x16242c187468dd3 0xf641a885b10a0e 0x1ba4345842f0b82 0x9bc3a180170cc6))) (q (q (w 0xcdc139826b0e3e 0x1a5420f861d117e 0x1514297882f0d2e 0x1400784d70b8a) (w 0xf6c39c87270016 0xf6631f817a84df 0x1334094886b0586 0x160e0058005001e)) (q (w 0x1d1c382859d13d5 0x162621a843f0882 0x3c137873f0e26 0x1c12345c00b000a) (w 0x1a2c28484470b06 0x1cfc2c486630cea 0x2c007800504de 0xd4420186408b07)))) (q (q (q (w 0x3c26084c709c6 0x6cc0d7800b000a 0x138c1ec4589865e 0x2c002800f0992) (w 0x1554405894487b3 0x160c2c4850707b2 0x138e137873f042a 0xf642c0880b0e8d)) (q (w 0x198a2c0c5890a0e 0x2a443a387c70b62 0x1f5c3f785810cea 0x3c271847f0cb2) (w 0x1cfc1ed800b000a 0x18fc19b44e384de 0x2c002800f0592 0xa7407b83108b03))) (q (q (w 0x1c8c2c08311921a 0x844332861d0c8e 0x1cfc10d81ad0362 0x1606271874304de) (w 0xd5c03f82250e3d 0x1334137873f07b6 0x23f441f4225865e 0x176c112866310e6)) (q (w 0x11fc21a86470c2e 0x1d0c197858107b6 0x2c007800509c6 0x89452f8722844b) (w 0x22dc21886eb035a 0x1cfc27187430b02 0x27544a2422584de 0x162c2aa854907d6))))))) (q (q (q (q (q (q (w 0x1cd42c4850707b2 0x6c4137873f044a 0x1522112c2150366 0x6cc0d88a9b13aa) (w 0x2a6c2aa894507d6 0x1cd426f82150366 0xc7450c870484df 0xf6618981af0362)) (q (w 0x9be112826f0085 0x1cd413784df0b15 0xc42137c2250086 0x6c41088723057e) (w 0x1d0c2a0821b035a 0x2ebc3a385ef0623 0x12a411283130086 0x1d1a271c21504de))) (q (q (w 0x138c33183d90c1e 0x10c005800f000a 0x9bc25482250626 0xafc5994215842a) (w 0xc4c02182150e46 0x14245344043844a 0x8961398a10842b 0x24cc2608adf1289)) (q (w 0x5bc248426f89be 0x35441244e38e8a 0x112427b82c68aab 0xc340b783b88b03) (w 0x21f44338af50fe2 0x160e2d182bf1242 0x160a2c4c5a31641 0xcbc097821b0422)))) (q (q (q (w 0x10c398831114fa 0x16c404f87468423 0x5c33180430e62 0x1410887870996) (w 0x2d6a04fc00b001e 0xf642e2421b835a 0x5c33185b10e8e 0x2c00780050f0e)) (q (w 0x9cc38f821b05ca 0x8443c384cb013e 0x27e002800f0016 0x1fbc3478b2b0efd) (w 0xf6419986130c2e 0x6bc2d882d90e8e 0x8443c380170cc6 0x86e005800f000a))) (q (q (w 0x21f45d483630985 0x86c172880f06b2 0x6cc0d7809f0e6a 0x5c33180430e62) (w 0x3c00282110f0e 0xaec38f40438016 0x1410887871946 0xa7c066800b001e)) (q (w 0xa240d681b1121a 0xb64331409f865e 0x2c0078005002e 0x1e1c021809f0ace) (w 0x14007800b0422 0x1410887870c7a 0xce2021c00b001e 0x10c366409f84ee))))) (q (q (q (q (w 0x1400582110f0e 0x4a44b84005801e 0x10e002848c8017 0x14820d6c0050055) (w 0x6be26184bf04b6 0x2baa0d8c45d0825 0x115457541b388b6 0x14ec21280108423)) (q (w 0x4e2008c49306c6 0x27a210dc1370c22 0x124c0e581131636 0x17741398a3685b3) (w 0xc46264881700d6 0x128a1ecc5570d51 0x99442987c3018e 0x78402583670406))) (q (q (w 0x31e3cc8493119a 0x177431784db06f1 0x128c40b834700d6 0x1e6424980c70eb2) (w 0x2de429340c786a2 0x17a433d80211336 0x1a0c22785f906f2 0x22bc1e885af0c5e)) (q (w 0x177413983d70f9e 0xc44144806b0ff2 0x13843ac82cf102e 0x1e143da80c70992) (w 0x1e64082812f0952 0x167c06040c786a2 0x17c43cb81ba8407 0x4042d685b90bce)))) (q (q (q (w 0x4e409b803f003a 0x136c03585f903ee 0x14f4371401d84e6 0x4643314367802e) (w 0x1b43314425821e 0x1684578406d80e6 0x123624d83fa889f 0xffc2abc49b0a9d)) (q (w 0x1dc441b82cb0acf 0x18c02e805e8b07 0x1d1c33b88b080bf 0x16b60e287708b17) (w 0x159a24dc49b07fd 0xa5e3e182970522 0x21a20fbca4303ed 0xafc3b8456780d6))) (q (q (w 0x1d7403582248b63 0x153c14d80cd0992 0x16c437281b504fe 0x1dc42c185ad052e) (w 0x2bd447c42978f86 0x8cc2ba88f88b07 0x160c01681cd0932 0x8ce14489250a92)) (q (w 0x89224cc0cd0449 0x136c03581b506e6 0x1b943ae82330f52 0x1e7424c883e844b) (w 0x6d403584db044a 0x8963e186e50eba 0x2aa119c03110dd 0x12321b9c0b5077a)))))) (q (q (q (q (q (w 0x1d1c4368661129a 0x22021dec23312b2 0xbbc146884d0c2a 0x1d7406680eb0e02) (w 0x2ce21dec1b5077a 0x136c0bd449988d2 0xb141de458384e6 0x199a112c7c3044a)) (q (w 0x2bec11243bd8882 0x7f42a645ad8f86 0xf3c40041fd8a92 0xb41fd45b1887a) (w 0xa9a018c3eb0062 0x21cc2f3c46f08d2 0x7042c545e987d6 0xa5c11287c3038e))) (q (q (w 0x16c1de87b28b17 0x1ea43728289020a 0x26b41bb45ef8b46 0x19742f088890266) (w 0x13341ed847f0cca 0xfdc1a3883f019a 0xda449945f187d6 0x2bbc21a85f10f66)) (q (w 0xc4504865715da 0x1ea42f7879d07d6 0x1f0c0fe86e50b46 0x23e438d85ad044a) (w 0x15042c487c483fb 0x10d417945898f52 0x18c3ce88730b76 0x2f3407e80ff0206)))) (q (q (q (w 0x177c40c8ac30c0e 0x1ef4177828d0c16 0x1c6c06a81b50f1a 0x7f438086e50b12) (w 0xa5c11285ad0b16 0x1d7465181fd8f86 0x1b9465380cd038a 0x14fc41b422583fa)) (q (w 0x104a112c1fd044a 0x1f12146c4bf078a 0xf1420c42978a7a 0x89441f45898782) (w 0x17401f8136844b 0x16b6035823e8b17 0x158a2ddc363126d 0x2e8a17ec2fd09f2))) (q (q (w 0x5c14b44f989ba 0x7f60fe82250f3a 0x5da112c1910471 0xd220b8c171061e) (w 0x115459c41778726 0xa5e24984fa8473 0x1c02187c4691751 0xb140a2434981d6)) (q (w 0x298c53f87a68727 0x1ea453e87c489f7 0x19a43c5456389f6 0x1ec454885ef8d4a) (w 0xc7433084c912b2 0x17c653e856308a2 0x12164398a870909 0x9bc30987df0f61))))) (q (q (q (q (w 0x1d6c1398327066e 0x1c429b83130e32 0x52415a82b70be2 0x1984264856312a2) (w 0x2fe4242879b08ee 0x3bc06f8651173e 0x17c438c460794fa 0x12143cd86070332)) (q (w 0x194423b8b9f17f2 0x181e53e80ef01be 0xfe451181cf10c1 0x1984264814700b2) (w 0x4742f8879a8c17 0xc743ad82730c16 0x2fc438c84770ac6 0x1ada2b1ca7d0c0e))) (q (q (w 0x17c43cd811d090a 0x2fc438c85631646 0x29f423b8b9f0c0e 0x14e424d8952890b) (w 0x166224dc54f07f2 0x26140d882a9096e 0x11742d085311616 0xaa443941b194fe)) (q (w 0x168453f81b10b2e 0xfe20d8cadf08ba 0xffa25bc4310ba6 0xf8c5c345638696) (w 0xedc20c459987ca 0x116c1dc84870276 0xede2f787dc8277 0xc7415b81150e11)))) (q (q (q (w 0xede0e783b70626 0xf4418d831709ed 0x2c9c29387dd105a 0x217c335867f0d4e) (w 0x1d7c3be83b7096a 0xede13985090952 0xacc38485391045 0x297408e8313063a)) (q (w 0x1d2413983b70ec6 0x21d433084c909ca 0x1dbc2d08771025e 0x21d21dbcb9f0b46) (w 0x118c3b344f7825e 0x44400943b7876e 0x119c15344638236 0x167420685950bdf))) (q (q (w 0x100a2f8c3eb0ede 0xaa43b2841706a2 0xc4c3a486d10362 0xfac27285f1058a) (w 0x1dbc2ce854d0a92 0x100e08286668553 0x115c23587650e12 0x10342ca8435170e)) (q (w 0x1fd434c84fd10a2 0x2b8c3b38b9f0da2 0x1c8c2a182a90ec6 0xaa63b7859d0aee) (w 0xae208bc1170e11 0x12b40e7835110ae 0x4f419b440d895e 0x12be5608012827b))))))))) (q (q (q (q (q (q (q (q (w 0x1dc45d789590ecd 0x2ebc3b845958552 0x9cc35045f18552 0x1d9c27b805a8c0f) (w 0x16562ca876f0be2 0x1c240908ac10685 0x111c57588730826 0x1dc43918b29086a)) (q (w 0x16543b183eb0552 0x45c43945f187b6 0x17c208bc435088e 0x12a415487710f02) (w 0x4a45c481f88be3 0xc4c18e87090586 0xaa43b883eb0be2 0x7e625485950ec6))) (q (q (w 0x7e60fc817f0ecd 0x192c09381210689 0x3f41a887f88243 0xd161f588730826) (w 0x10d42b389ad111d 0x136c1ed85f1868a 0x1d24305c3eb00d6 0x183e2ca876303f2)) (q (w 0x118a308c00301f5 0x18fe1f5863d9582 0x16543b1860f0da2 0xc743c086068c8f) (w 0x135415487710e12 0xc3c0fc87490ece 0x2b0406f801306d2 0x105c56c883f07ee)))) (q (q (q (w 0xfac08b864710e6 0x183c36882a90ee2 0x86a08bc5950ec6 0x1ac39b85f90b16) (w 0xf6c26d875f0da2 0x17f42f0874904e6 0x7e634088890d12 0x1ad410dc2771565)) (q (w 0x10d406084870b32 0xaa43b8876310f6 0xedc368876f0b46 0xeba154c1170eca) (w 0x168c39182a906b2 0x45c3b283b70ede 0xebe57187668553 0x45c3b285a30552))) (q (q (w 0x11542cc41178ede 0xaa60d0848b0922 0x117c1e6848f0d69 0x1a0c3848b271632) (w 0x16fc2a38619063a 0x117e13986ef0f1e 0x2a409481950121 0xc7421a85cf0e12)) (q (w 0x297448986890626 0xaa435a83df1632 0x6c43b8878108be 0x13943a4806b04e6) (w 0x45c57185490ece 0x2c5a048c3b70da2 0x1a9c341852b079a 0x9cc3b384cf0f02))))) (q (q (q (q (w 0xae2054c7090e92 0x63429c83c3174a 0xc4c09484150832 0x2a43ee41b1832a) (w 0x2a638487670362 0xc4c42f81290819 0x1e3c2df85470c26 0x45c38480a90dde)) (q (w 0x9cc3b384cf0f02 0xc7452e40a98e92 0x1d243b382730152 0x6c629e876e8153) (w 0xd12154c1050e11 0x136c0358567086a 0xc3e237830e868b 0x6c21a2c3db0689))) (q (q (w 0x263c2bf440d8ad6 0x123e0b085d288bf 0x30c20a84230a75 0x124c1f583f9017e) (w 0x108e51d84808187 0x8441fc8ac117b5 0xfac2dd82a70472 0x12bc1b48abc8ad7)) (q (w 0x105a061c3eb0186 0x4c07d836908c6 0xfac06182a68027 0x1d242b386d08187) (w 0x10d427083db0c7a 0xd8c07e8413051a 0x15ac3b280c315b2 0x1052061c49307d6)))) (q (q (q (w 0x2c741b744138ad2 0x4a420d436f94e6 0x18c02e85b288c7 0x2462648090895f) (w 0x22322bfc4e50e91 0x1656240865900be 0x2e1a2ccc7ef0fb9 0x11fa2ddc46908de)) (q (w 0xec1b045cf888e 0x2a01dc37706fa 0x16cc14c400b8326 0xdf61ed85ce86c3) (w 0x181e14381230569 0x17ba307c34f0bed 0x18fc1f5841515b2 0x115429787648bdf))) (q (q (w 0xfac1fb8ba9086a 0x135c3c084ac8c7b 0xd441d580c30ece 0x135c31f863d0832) (w 0xfac56c85ef0ee2 0x3ac42e40c38c7e 0x17be57d87488757 0x53c0a68ba7164e)) (q (w 0x1a74341816705fa 0x199432d865f0bc6 0x1d9c26683db08fa 0x3ac06f801305ee) (w 0xfe406680ef0ba6 0x1dc440684130722 0x21cc21a84010ebe 0x1d941f584b70c7e)))))) (q (q (q (q (q (w 0x30c3b68117076e 0x157c2d38b9e8027 0x45c0098577076e 0x1522009c0c30eda) (w 0xd142bf40918122 0x3f400986d10a92 0x30e048876510e6 0x30c21a8bad075d)) (q (w 0x169a061c0910eca 0x15dc2af80c30ad6 0x2cf4054414d822e 0x45c2af80c30b4e) (w 0xa9a054c14d0aee 0x2a40a6c45508b6 0x157c2bb83eb0b4e 0x15ba054c0c3022e))) (q (q (w 0x2fc1a140c381ea 0x53e5748aed10e6 0x2c2c1b288a3170d 0x1c242dd81270832) (w 0x20fc1f580c306fa 0x151434a88191106 0xbf6054876d09ae 0x283a1a2c0090c21)) (q (w 0x33426b86d113de 0x4c41f80a90eda 0x3fc031836086cb 0xd9421a85bb0e12) (w 0x1bbc5078139006e 0x1a542f0881905fa 0x1da43af85450d2e 0x1db426b80130da2)))) (q (q (q (w 0x220c41f80cd0152 0x115422d8b868027 0x220c009876506ca 0x2a611183368027) (w 0x1dc41f588790ad1 0xc645cd42238026 0xbf650583370672 0x165c597825f1121)) (q (w 0x53c41f43618aa2 0x88c1b2c3eb1582 0xf3c53642238e46 0xebe257863886fb) (w 0x2ffa209c25f0a41 0x1b8a20cc49309c2 0x94223ec75b059a 0x2d92117c2d5045e))) (q (q (w 0x9cc59381f50a0e 0x1b5c1b386e084a3 0x3fc0818c2286cf 0x3fc08185b2896f) (w 0xc6418a820c8ad3 0xa6c15585bc841b 0x97c15c429b84fe 0xabe0f382af04bf)) (q (w 0xfbc29d88bb17e9 0x85c007849304fe 0x39414d43158426 0x14ec17082db062a) (w 0xa6e13f849307de 0x128411d80e5053d 0x124c0f3821d0392 0xb6e14d800f04fe))))) (q (q (q (q (w 0xae429d85910825 0xf0413f80bf018a 0x124c16d84c10986 0x128411d829e817f) (w 0x3244c140c58392 0x2fc062821d055e 0x3c14d82db0986 0x3e13f84930012)) (q (w 0x2fe25189050681 0x12fc0f583430396 0x1400784930982 0x2fc0e581ac8193) (w 0x3141fa84a2817f 0x1644428853b0392 0x14c15782b9128a 0x124c05f81eb0986))) (q (q (w 0x324002800f04fe 0x137456886b0801f 0xda43df40bf80d6 0x3261f888b2818b) (w 0x307a14dc9091101 0x9fc07682bd1852 0x1d64188871685b7 0x138426f87990dc2)) (q (w 0x1b5c05f879885c3 0x31c38b43118e9e 0x47c1a140c78dc2 0x7245ea82b900a6) (w 0x22ba18ac27f0396 0x1d6438b87c300d6 0x26943ae43418dc2 0x1fbc19882730e0e)))) (q (q (q (w 0x151434b868d0c3a 0xc4c42883270682 0x8a40634341841e 0xb6c1a884df0992) (w 0xae407e82b1000a 0x8a613f800f0972 0x8a408f89190685 0xae4149829100a6)) (q (w 0x132413f83410562 0xb6c1a884e109be 0xb9400780050972 0xd0c08f82288683) (w 0x14c1b6838505b2 0xac415c82930522 0xd0444a84b904fe 0xcc2114c00f000a))) (q (q (w 0xde2148c54510b6 0x1d640358331164a 0x1bb2148c2910dc2 0x9cc3ac875b0cf2) (w 0x8ec25283470522 0xc4c16a821d0392 0xd0417f88950452 0x137c264849305ca)) (q (w 0x12e416d835109c2 0x1d6a114c00f000a 0x1d6411dc0170a7a 0x3c27084df04e6) (w 0x1a343eb86548523 0x211400784c90a8a 0x9fc2a286970c3a 0xa4400784b90992))))))) (q (q (q (q (q (q (w 0x6d418a82e08523 0x3c00284b905b6 0x2fcc04d813885ab 0xa7c06380cd01f2) (w 0x1d6403582d5119e 0x9fc11482910dc2 0x12e416d84e109be 0x120a04dc00f000a)) (q (w 0x6ec1258515044e 0x13d430f85eb0a4e 0x129431086270c4a 0x6d401083d102ee) (w 0x1a0c2fd8ba31406 0x1a4c30e85fd117e 0xd1c2a286970d2a 0x1e543cc831104e6))) (q (q (w 0x12a404d874f0dae 0x137c26482890926 0x12e416d835109c2 0x307a04dc00f000a) (w 0x31e13f860712ee 0x2b24008834b07f9 0x20f430783430246 0x9fc04d836907d6)) (q (w 0x26e49c8011800a 0xae41e2858f0825 0x4ac0f5841b098e 0x8a607c860e8377) (w 0x6ec114809b0085 0x9fc24983eb0a76 0xc1c14f40438022 0x79c12f409b8392)))) (q (q (q (w 0x1413f821d0822 0xe2c29041bb8022 0x69c37141e78aba 0x193a114c53d0f36) (w 0x14208821d0a36 0x1c6212fc3f90022 0xa4638680170a7a 0x2d1216ac23b0e9d)) (q (w 0xa4c0ad42db8392 0x156442882b10312 0x1413f82170a42 0x8a4372415b83d6) (w 0x1f0a10bca0f0d92 0x1e643708717034e 0x25e414a8cb5042e 0x6ec10e80fd024a))) (q (q (w 0x7ac263815b126a 0x3e407880f7070e 0x132413f8563019a 0x44007800509be) (w 0xe241c283d30086 0x56e249834b05b6 0x69e00683d90825 0x1e743ae878d0039)) (q (w 0x151434b85fd0bc2 0x1a343f7857d0377 0x9cc09e42178a8a 0x145c10b87590f86) (w 0xa242548313034e 0x56c27084c904fe 0x124c0f584c70a0e 0x3c26f80430022))))) (q (q (q (q (w 0xc74228897e827b 0x1f0c38b8273034f 0xa42114c7990eb2 0xa240dd8217063a) (w 0x132425485070452 0x4424984c709c2 0x62400784df0086 0x4f613f81eb027a)) (q (w 0x62628b83d90019 0x3c26f813d06cd 0x7ac26381890086 0x124c13f815b0022) (w 0xaf408c896e801f 0x97a007c27f001e 0xb6414f84ff0602 0x6b407c81cb0226))) (q (q (w 0x9fc249815b001e 0x1d8463b400f87a6 0x2212008c27f00f6 0x106405940439212) (w 0x3c24982b910a2 0x2ce27e855103d6 0x1db4089c5410f81 0x56e5d4849e827b)) (q (w 0x31b40e08b490439 0x1d220c4c4e105ba 0x2b44a141bb89b6 0x14c0f582c509be) (w 0x4f429f81b0815b 0x2b4002800f0166 0xfda056c1ad00a6 0xd2c05680b38a72)))) (q (q (q (w 0x2a7a056c1ad001a 0x307c42882cf0a02 0x3c5d480b30572 0x14c00681eb000a) (w 0x622056c0ad035a 0x1402980ad1752 0x1d32056c1ad03d6 0xa1442540b38b42)) (q (w 0x626072827c827b 0x16ca0d8c9a11339 0x109210bc16912ba 0x115c1014229823a) (w 0x30e07b80c28407 0x2bd20c4c0f10311 0x168c445425f8b46 0xa4607c84bc84fb))) (q (q (w 0xf22108c3f10421 0x13a4277429388e6 0xa361b1828c852b 0x1e2a167c4d50d7d) (w 0x64c4b842d9899a 0xb7626687de85b7 0x16c2137c49304dd 0x2f0c00842e186a6)) (q (w 0xc062668ab88023 0xec202fc06b00bd 0x132c3d84311867a 0xcf64288732862b) (w 0x25d21a0c00510a1 0x15043d84343841e 0x24091867286cf 0xb2c078849a870f)))))) (q (q (q (q (q (w 0xec622e8aea8713 0x5c3c989d31365 0xf262578600878b 0x2d2a1e2c3c50f5d) (w 0x15c43d9871105ca 0x2ec42a9820308b2 0x1ebc2d183b90916 0x9f21e8c793002e)) (q (w 0xf4412f83d382de 0x5c3d785a3073e 0xf4c24843d18f26 0x5c3d785a307a2) (w 0x5c3d7825f0f26 0xe7c27143d18f26 0xd9441f845b1762 0x168c1ac8735101e))) (q (q (w 0x28844c043d187a2 0xf441e243d3863a 0xf461818572878b 0x1d6a1ecc4a7116d) (w 0x5dc1bc4411802e 0x6440aa417786f6 0x10661a680328827 0x115422d88831619)) (q (w 0x11563a18364884b 0x115222ccaf90eb5 0xb0c22c4425884a 0xb1424244558eb6) (w 0x2ba40a780c688b3 0x25fc5118435039e 0x1d0c4438719063a 0x136c22c86e300d6)))) (q (q (q (w 0xafc0f4845504e6 0x3c3d8850904fe 0x17ea063c0b30f8a 0xad40e782dd0bea) (w 0x21ec4628c2108b7 0x7a43d880c70f36 0xafc13f800f0f8a 0x9cc22c86e30166)) (q (w 0x9cc22d40c788aa 0xb9c1cd829488b7 0xcc416785270416 0xb74309862b0cfe) (w 0x25410f818d0626 0xa1c1428651043a 0x11240cd899508b6 0x142443d86c3086a))) (q (q (w 0x1f143d88a81180e 0x1d0c3c48a7f12b2 0x115413984db00d6 0x116437180c70ede) (w 0x66c4e840959842 0x21ec45484350d86 0x24a4282420b86ae 0x9bc107892d039a)) (q (w 0x194410587b109be 0x14dc14382a3054a 0x1154139806b03de 0x308422c86e3018e) (w 0x1a6c2aa4095812a 0x7ac137420b8dfe 0x253a137c4df055e 0x10d424482dd079a))))) (q (q (q (q (w 0x9bc3d8850910f6 0x82c06581950ca2 0x115413984db012a 0x116437180c70ede) (w 0x73c2c340959842 0xcac37f8c8501aa 0x1f142d0844f127e 0x11541398c21012a)) (q (w 0x116437180c70ede 0x254276820a812b 0x31c3b7845504e6 0x5da04ac4590dc6) (w 0xd5c3c181d31356 0x1f142d08ae30f62 0x16bc31785f90086 0x175c2ee81b90fae))) (q (q (w 0x1c640828b0703ee 0x1b8c0358789012a 0x115413984db08b2 0x1e6a04ac0c70ede) (w 0x4204ac095084a 0x133c4c540c7857e 0x82e14384ba8373 0x175c2f086650c69)) (q (w 0xa565d787b084df 0xbca151c10f16e1 0x271400842af96ba 0xa8a198c0f1025e) (w 0xad2151c33101da 0x4c3b8433184fe 0x225c2ed801c8027 0x9cc19b8a5d0c2e)))) (q (q (q (w 0xe6e3af8b3d0e92 0x841eb83110001 0x257450181370272 0x176c167806b1746) (w 0x1d9c3be8889112e 0x9cc19b8ae30c2e 0x168459081bb0e92 0x863af839b0ee2)) (q (w 0x6d449981d7052d 0x225c0fa8ba3039e 0x1b420ddc06b1112 0x112010c3b70042) (w 0x128411682350342 0x14ac27a86b5079a 0x136c13985271632 0x160443d40458e92))) (q (q (w 0x9cc3af835718d2 0x45c59e8749099e 0x1e0401083170636 0xf7c3fc41d78ece) (w 0x1c2435a810503eb 0x1f3a116c1950342 0x8d621a84650552 0x22241fd8347059d)) (q (w 0x16fc4128617019a 0x14c411686ef0f1e 0x1ac11a85970916 0x75c3b885a10efa) (w 0x841898767099e 0xedc368811704e6 0x1f920ebcb3d0e92 0x7ac155836d070a)))))))) (q (q (q (q (q (q (w 0x114283849d0982 0x185c34085bf0dde 0xedc36884db0376 0x137c2498273022e) (w 0x256418984010e92 0x2b7c3b8831d0e12 0x8459e81d709be 0x8404887628043)) (q (w 0x1142d08012808b 0x1d92009c0210ec6 0x86035801311b6 0x19942f085fd0039) (w 0x841ab83710902 0x1d9411187630ebe 0x23a43b2401d8026 0xdc412840218026))) (q (q (w 0x132401083510efa 0x1a0c2d783f70a6a 0xffc06681390bba 0x88c3b1806b068e) (w 0xffc37780f515aa 0xd1c00e843107ee 0x4c3b2811703de 0x30c19586ae803b)) (q (w 0xffc37787090a72 0x194218844107ee 0x169c26483db0b2a 0xb0c46987670efa) (w 0x743a4817f1642 0x45c2af875f068e 0x4c3b282230ec6 0x18cc2b087d8803b)))) (q (q (q (w 0x9cc26d87371722 0x10c459e874903f2 0xf6c00e812f022e 0x1d22010c0130eca) (w 0x12c43b384c502fe 0x8445b865d1112 0xf6c00e82230ec6 0x1b4200ec0130eca)) (q (w 0x31e2010c01d0bde 0x1202022c6ef0ba6 0x11417b84310b6a 0x1d941ed8059022e) (w 0x8403486b50026 0x3072010c01d0da2 0x82022c2f70862 0x21d2010c01d10ea))) (q (q (w 0x2e0c0a24065803a 0x197c54e87090322 0xdec315862f0fae 0x1bbc01083db099a) (w 0x1df43b380130eca 0x88c3b1806512b2 0x7600e86d10ba6 0x10c40108ae71119)) (q (w 0x4c3b28117003a 0x1d941ed89590efa 0x19411187630026 0x2c9c0dd86808027) (w 0x9cc1ed8aaf0a0e 0xd4c447401d89b6 0x10dc40a4021879e 0x223402f865880cb))))) (q (q (q (q (w 0x246203800080bf 0x1032061c47906ed 0x4e009876d0446 0x45e12082470969) (w 0x2ee04980bb02f9 0x102c00cc01906b9 0x414420801882fb 0x13a00cc4410fa6)) (q (w 0x1504009404f8786 0x115c2308a1e82ff 0x7e60728a0c83af 0x84610881b30019) (w 0x42111c4410acd 0x20c057422d857a 0x90623689cc846b 0x294a123ca530359))) (q (q (w 0x38c0d642518236 0x150404a42a981ea 0xc462338b388557 0x2f2a18bc53f0025) (w 0x6b218dc1ed156e 0xada1a9c12b0246 0x1b8a023c049008e 0x5c3c940498546)) (q (w 0xd7600b87908547 0xce21b8c3db1005 0x3c0bf433f867e 0x7600e874e8737) (w 0xede26f8493018a 0xf0e26f84931941 0xd4403f43fb835a 0x3c0098aa5076e)))) (q (q (q (w 0x24741fd43b78eb6 0xe6c1db83fb8926 0x124c54d8585167a 0x11dc57185a709be) (w 0x2a6c2c283fa8737 0x11dc57185a70926 0x22241bb43b789be 0x3a42f98681068e)) (q (w 0xd4405683db09b6 0xedc0048003154a 0x32041cd86cf04e6 0x2cf43308ae30b4e) (w 0x124c54d850708ee 0x1414496400389be 0xcfe4a4833e815b 0x6b200ecb3d0039))) (q (q (w 0x24b42b2891d1942 0xfac1468521041e 0x3c59e8549018a 0x1b5a146c49309be) (w 0x3c001805b003a 0x74405828c803b 0x137c2498a9b0cc2 0xfcc55f40038006)) (q (w 0x124c0628a07050e 0x11ac0aa401d89be 0x5562d18358818b 0xa5c11b80310399) (w 0xd4a146c00f153e 0x169a1acc28d069e 0xa945d480c90472 0xd641468ae312b2)))))) (q (q (q (w 0x12fc1b180e10982 0x2512064c49309be 0x7410789bd0b0a 0x137c24984a1125a) (w 0x1c3a00ecae3001e 0x1ea421a82a594ce 0x2d041888b390932 0x25121bbc75104e6)) (q (w 0x2b7c05681af041e 0x741d283770b46 0x3242838ae30b12 0x137c249828d06b2) (w 0xfea00ec003001e 0x84c4a281e7154a 0x168c05680c9841e 0x2b8c00784df0926))) (q (q (w 0x1e4402d85a6835f 0x6be1d281ae83cf 0x168c0d780c91259 0x1984571849303ce) (w 0xce2064c00f09be 0xbc426d81bb0c2e 0x1e9c3a886d904e6 0x1984064880b0b42)) (w 0x2b8c007801309be 0x8dc1e181cc8193 0x6be14b800f153e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611138482535448580),(1,16711999585),(2,163),(3,119860593524869),(5,67103315863271821324558481),(6,119860593524871),(7,1892533),(8,101167217688724),(9,1474612),(11,16979533911),(12,56830176156968597781785874137180528665),(13,12102523335812707876934),(14,136904701567144),(16,3837359668178327298056),(17,6198813155830516449320),(18,756695457309204614),(19,9372085527155850346583),(20,6936718953624775065733),(21,89070240841860),(23,548888),(24,14429757573),(28,9371702650813008240680),(29,812187197062890234389511913540),(30,10551960982613777399815),(33,4685689184548448026632),(34,563003285104361501),(35,104465953792135),(36,138550612819992),(39,15436669071),(40,549711270910478348705445650567),(42,896320791397974151),(45,1139537711398584407),(47,58654294939653160604111335151012167705),(50,436899747497435206),(54,7895895594564756512854),(61,828761849185280148),(62,92369178460297),(63,3579060201953698324505),(64,1382790498151249048521751127997607798269591556),(69,51682885181447),(71,2576128490155799620174094440710188),(72,1967557155357204428403404875931654),(74,138555177050236),(76,140202430685341),(77,1139510223473844372),(79,21475328017),(80,9445881505704490549398),(81,262463237855234218180017823750),(83,140202833797270),(84,175926021693485),(86,76170886942897517291208872),(88,876630),(89,140204444491957),(93,389327891109150978405987316355696630562822),(95,544974042382540825),(96,1153060607929073883),(97,99135754568068320811597892),(98,77077101530108795473338518),(99,136901345591444),(100,75264450855127074179711072),(101,10671595667),(108,21542740060),(110,136901949825159),(112,9408961004756541432034),(116,1657385142521823273),(118,12147957893),(132,53332622671913),(133,25994340227052891329839108),(137,138555109081141),(139,13208337187766832341039),(144,8523395679379462021252),(150,7895918115861831000198),(157,9445746393866841825433),(158,105015374389413),(159,14631420108),(161,11275468849),(166,123710025162962),(167,999917325649092740),(170,1139547610023682263),(172,3657725124163509793078142807580692743651999752),(173,1062977070576648398),(174,8486430124843791220886),(175,3468379737509561810964),(178,307041169708493860410606764060),(180,1261030437598470149),(181,213310356627460),(182,76473081297118850762317849),(184,76168968238295280820322444),(187,12102523335812036231172),(189,495453140125466672),(190,465552803077886752121695516220810607116306),(191,1474685),(193,10551960975468025602070),(194,140204713124028),(195,1819512527667970077),(196,99515802632216),(199,39715351877986009869311789911239737490),(211,572017631654445087),(212,9334863232799689334808),(213,950360688592978068),(214,9798992004),(215,136904701411496),(216,99516675252377),(217,1013428127752904839),(220,13577375654783446548521),(234,1324083581899038726),(235,9408852910117939150934),(237,115460348701902382260281454),(244,101167217918085),(246,1035923583082487942),(249,732917934022454233872657055752),(250,3837238033050874552328),(251,31433842382078812268707848),(252,1135006621899997308),(254,17047003262),(257,140204712927451),(260,12349513861),(261,1121500771491455123),(262,1751958533391613983),(264,1013428127752880263),(266,572013784034836511),(267,983009019209995691254937231378),(268,436899743067701256),(269,572013783363559441),(270,102266259734690),(272,1441321209106374676),(273,29319661219434095207194646),(274,999886538988003475),(276,84122774044758),(278,99516071198868),(279,105016045478050),(281,1351813),(282,62870636581019528467644549),(284,123709756727446),(285,92367097618472),(287,933473892937211103989964414984),(288,9408956492909435781240),(290,544992731194359816),(291,8523364151432485945476),(295,3023169),(296,1040449725516685447),(297,175926021627933),(302,122060220457095),(303,139104932864148),(304,76470978287233507569860753),(305,732891937578996597262670536712),(307,175930383654953),(311,154489907322959),(318,139104932864188),(325,130870057134768111030018056),(327,14631493838),(328,127555698335877),(329,77076954032733892203765910),(330,9298194910891219886167),(332,980554901272097694702830632989),(333,270238519308501000),(336,122414069709916001290829830),(337,1139537163924217958),(338,67705675641564158260658224),(339,14631452878),(340,10537312390),(341,138555177050165),(342,15101321431),(343,8276203673190378826876190141726749),(355,495455339551440937),(359,12101528030948404568089),(362,117659019452456),(363,9408884439714182652111),(364,196821105041495),(365,67101729398243836627697809),(366,227057674805335),(367,968382232652865668),(368,53332153065494),(369,1116971880478351369),(377,123323420585954960468361245),(380,11363433064927097757716),(382,6490680590218210865775342847918111),(383,851279847053607069),(384,463918595743858696),(385,1139514621251829917),(391,122609976516767),(392,140202431144086),(394,1135033558257049705),(395,1474681),(397,4665370207171640728446653743300742),(399,1720444883556851799),(401,210015244443679),(402,1148522919883980959),(407,1335320),(408,101167217819798),(410,1477288986652958799),(413,32040297639329678275895302),(414,9408681751888803446946),(415,77380587633797951444877360),(416,17114325164),(417,138551150108828),(418,810733705035423879),(420,1143998427991883804),(425,14429642884),(430,1139533865389334624),(431,1481744757793030224),(432,1153061709319749794),(434,14899929250),(435,138553900974133),(437,126458200178887),(438,117661570228358),(439,9408875427566655824078),(440,495453140125728816),(441,7637744768020833730696),(446,193520556695583),(449,15053020595190753755202),(451,8486502191235264528531),(452,16711590041),(454,1819524075560099884),(455,65894242622850078675615876),(457,1121484278414360724),(459,11990775497364351410180),(463,140754468610253),(465,67707446749699107198189704),(468,13209454081026391023695),(469,1013396238090027144),(470,1148555358832418927),(471,262470492037476332790977019913),(472,1148541614467727495),(473,9150566960191495512184),(474,33249297426092078395867158),(476,140752589545632),(478,463924093771833366),(482,1139537164662710374),(484,262463237744553761984097697801),(485,10331005443125257904136),(488,9335178530957926088861),(489,69825297088543),(492,436899744141484054),(509,137455665471622),(513,3800466180030907801625),(515,436875554885640197),(516,911200947159412255368548253776),(519,572013784034934832),(520,756672915240050728),(521,67103463518287554891948182),(524,7563903741933061734533),(529,3579082725447514112020),(531,1139547061006106812),(549,1540281106178498585),(551,1148554809277931677),(553,2555846082063747991168796903096350),(559,572008833883799600),(561,999917328870719647),(574,9298280511169976664088),(582,128107198849172),(583,86321931657268),(587,1139548160316186812),(588,120410952949910),(589,1121497474432966804),(599,1787965337627672585),(600,1477237308465479748),(603,262463237929012188375112933380),(610,1477224662806372377),(627,1010196854899879905402200621122),(632,886420684250553225023203098687),(633,572010482547023901),(635,136901614051380),(636,10921017453581997211673),(637,1148554806526181472),(646,13577272069241694453807),(649,1720444883556900943),(655,131407076245678),(657,463924093772234783),(660,680100174420451336),(663,8120967262),(675,572013781686124592),(677,3800421121490753363990),(683,136902419611813),(685,124259512541371),(686,1144052860663316666),(689,1679508),(691,3579091732647842619414),(692,14647012049144898576388),(701,1794196),(705,60479649595433),(707,216195324652494868),(709,153934245339143),(713,572023680109699166),(716,227057674805310),(726,933473892937211103989964546073),(727,3481897),(729,1787965337157812228),(731,14352044320389790793794),(732,1823994134176776196),(735,175930249445405),(736,1477237858623922246),(737,3547445),(738,66527433310268),(739,122414069804511934699216919),(740,3318029),(741,3318031),(742,3350799),(743,1585336894332993567),(744,14094344349),(746,37480722203628425615786028),(749,3449113),(751,3514649),(752,3547417),(753,3547421),(754,3547423),(755,122609976623263),(756,14429708438),(760,532377689335602946716953944072),(761,1794244),(763,14430011540),(764,10920940892388331929625),(765,1333091880732508185),(766,3547433),(767,14499618272979467206722),(768,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(771,118209849376915),(772,9408969982265559056532),(773,118204009881625),(774,2150190453584585897409895756611588),(775,14429618309),(782,3547457),(785,3252549),(786,3318085),(788,3318087),(790,3023177),(792,8744644003431160627348),(795,14942340130748496445506),(796,14610298737421724516418),(797,3318109),(800,756685010740740136),(801,69825498415135),(802,3449175),(804,116011228774550),(816,16712007833),(817,963850593599782998),(819,463924094242054166),(824,3088681),(830,311994441502579288907440308268),(833,3481969),(834,3468379728163981434902),(840,1121484278817038484),(844,140754603188397),(847,194070715285591),(849,1117012568181407864),(854,725163654659670032),(856,25233924137),(859,126458266853510),(869,126457864577158),(873,126458266828947),(874,887298197302730884),(878,9408956501156377116862),(879,140204712927391),(893,202866808307799),(910,314468810091802611547632033836),(912,1148557009911980194),(914,1116976830361927800),(923,12101532530699741241369),(925,140754468380829),(926,9408979015306290380975),(928,3837283093786361233416),(934,17181909173),(939,175926021685293),(944,9408668237791386419350),(954,76169005104756330836492318),(956,756688860038086696),(961,1540287703248216083),(963,1116972980930379896),(977,1657384043480219665),(989,32040297616812779986280454),(995,188023401332823),(996,139105000063037),(997,2892057),(998,104465954152598),(1000,3800466176179530096665),(1002,1148536116574019782),(1003,3383639),(1006,210015244574782),(1011,69824827088918),(1012,1148557008368713906),(1015,3383679),(1016,9445872496305608491160),(1017,140204713124076),(1019,1477237857079926792),(1020,3837283093786361249800),(1022,175926021685265),(1025,4058752123909970722864),(1026,572013784035213392),(1027,833250051756556328),(1031,1761476),(1032,1148519071190605974),(1033,1148519071995912342),(1036,3514721),(1038,176478126587984),(1039,15089828501747556081668),(1040,1724931989905834064),(1042,270242368672964628),(1043,1148519072197238934),(1045,140204712927420),(1047,8120967260),(1048,756688860037414952),(1049,176480139927614),(1050,6161707973759518507049),(1052,6641530511650326749316),(1054,896315842521899142),(1055,1761428),(1056,1540282755445891091),(1057,9445872479810987868322),(1059,103366442524820),(1062,3416373),(1064,140200551743650),(1065,69824827228191),(1066,1148557009912398008),(1071,3383655),(1073,1139532766213980314),(1074,227055460081686),(1075,140754468806875),(1080,14094073989),(1081,14899929238),(1083,138548666081304),(1085,69825901346903),(1086,140754468806844),(1088,21475328041),(1090,175930383663135),(1091,15101255839),(1092,3449161),(1094,3837359667078345834504),(1095,3837359668177857462280),(1096,1153061709319880926),(1097,101167217877149),(1098,1139514621721690274),(1099,3449129),(1100,13614165527149926465544),(1101,16712007861),(1102,15436415081),(1103,101167217803412),(1106,1139538264241840292),(1107,69825498578975),(1114,436900847075967036),(1115,23623114844),(1119,3514697),(1120,193520556679197),(1121,436887649513685000),(1123,193520556818449),(1124,77077212197062438848536726),(1125,153941761531924),(1127,103366442524836),(1130,1477234008789426184),(1131,1477234008789426201),(1132,136901345706132),(1134,1477237858892300356),(1136,4058770142156972343376),(1137,1589827848435712068),(1140,436887649513578516),(1142,136901815607460),(1143,92368640614409),(1144,3579082725447514095624),(1145,136901949825174),(1147,139104932864153),(1148,139654889193525),(1151,1153061709319880894),(1153,153935184863237),(1154,127558516768901),(1155,210015244574814),(1157,270242368672964630),(1159,1212563),(1160,1148555359906676895),(1162,846764701547470995),(1163,62870636653085369849487502),(1165,9371909852130196578344),(1167,8080520668986331078804),(1168,139104932921569),(1171,175924880678941),(1175,139650795937950),(1176,127558852591782),(1180,14430027923),(1181,14430027926),(1182,9150584977888807780472),(1184,8120664105),(1185,109413756452999),(1189,1481743658012770352),(1192,828754151395762311),(1195,10920940892388331790341),(1197,846777897163571353),(1200,1657454961980350505),(1204,12101951378660031537177),(1211,828761849185075333),(1213,77380661434328480975593634),(1214,101167217893526),(1215,572017632124321840),(1216,175930383761439),(1219,4685936917165053018153),(1220,13154623641),(1224,1441221703773847583),(1225,101167016493119),(1226,8191183127276483240086),(1240,846777897163571333),(1242,1819630179841818677),(1243,1657456061760471088),(1245,139104060145843),(1249,130568674459802366024081456),(1251,1144031963700273247),(1252,1139531116677685405),(1253,1585336894333083677),(1257,14429888669),(1259,9150589481488032718968),(1260,9408965504507206557855),(1264,1387137825308483604),(1265,9150553421901131186296),(1266,210015244132399),(1267,1261126106317266952),(1271,14899929111),(1272,1135025313731870844),(1273,468427693735067656),(1274,1148556456263385118),(1276,168797668150216573936684183442075429158916),(1277,138553498476640),(1279,63473212927221098099327446318045315116),(1280,140754468946029),(1284,1286291),(1287,544992731194376212),(1298,25703202876),(1299,122060220711062),(1300,886432171444096440866301599782),(1301,69825297104956),(1302,64983600163954495997550600),(1303,1148557009912447198),(1304,9335115446478148223133),(1305,3837283092686849622024),(1310,122408425186410819356295234),(1311,1761301),(1312,1148557009912430780),(1314,122060220809369),(1315,1585335794821480477),(1317,999917328870326343),(1320,3579091732646768836616),(1322,27649359920),(1323,69825297104944),(1325,59847953106111429574983815),(1326,69825901084720),(1327,136901345706141),(1328,7564011834922329342097),(1329,140204713124024),(1330,53198639737299335484866695),(1332,572017632325533727),(1336,1783483730783207455),(1340,101166210342935),(1341,828750302635163781),(1342,139104932864184),(1344,4685936913315822444552),(1345,828760198239912071),(1346,563003285842878486),(1349,1035946125889290374),(1353,4058752123909836505136),(1354,828750302635262087),(1355,139104999669933),(1358,1585320400987488287),(1360,756692158707171368),(1361,815243901531111464),(1363,9297870650066969813079),(1364,49185168233309300081404287133052903460),(1365,1657421977034260584),(1366,57430765635247113562521640),(1368,77380661294714143345311906),(1369,4685936913315822510097),(1370,227054990180374),(1374,14430027911),(1376,1720453),(1377,1261037034668236822),(1378,15235317908),(1381,3080313),(1383,68009715161149554038136982),(1385,1761413),(1387,1253509),(1388,118211594543254),(1391,140204444549345),(1392,9445881522748464136354),(1393,17181909223),(1396,14899929286),(1397,122060220809351),(1402,140754468937876),(1403,153933305790481),(1405,16711491737),(1406,140204713017569),(1407,8191322758109539254407),(1409,14094147737),(1410,14429692057),(1420,202317522337809),(1423,193520556818509),(1426,2695489),(1427,1657385142991847465),(1428,4685968444013859700798),(1432,1585320401323089951),(1434,14429888665),(1435,10921224649951651635208),(1437,14899929241),(1438,2039977),(1439,101166211055763),(1441,29058629673),(1443,16040902799),(1445,69824827326495),(1447,23623114846),(1448,175930249289745),(1451,140754468831411),(1452,103915929854108),(1454,119687567288493311217205314),(1455,9408965508355497230498),(1456,115461875736709),(1459,47193029724323313617874886896212115460),(1460,7748727289405614060789395989651518),(1461,468412845831389201),(1462,111230510583004267922563120),(1465,828750302635253896),(1469,6789122481387425939592),(1474,12148048025),(1481,1842030525804879918),(1482,227056064118871),(1483,176478529241175),(1487,17181909145),(1490,126457663250599),(1492,14631420101),(1493,1819512527668027438),(1495,69825901371479),(1500,1661888742619406423),(1501,981897982156013608),(1502,13577299091389214728261),(1504,756690507694317608),(1506,77078245408419435487944857),(1513,12617949353),(1514,105014904504479),(1515,111225861345967199717154864),(1518,1008893737839919200),(1528,1013411081899679892),(1529,1116980128896811128),(1531,3579060207449779937300),(1534,9408956469815530389624),(1536,9150598490336890331256),(1537,9150598493085333971064),(1538,9408956492908697215096),(1539,572014333119815688),(1540,1153060604506030237),(1542,436900843653111828),(1543,1148555357825917087),(1547,9408956494009484279928),(1549,9408915964910768808070),(1551,7342632901535245418628),(1552,1134994527406293116),(1554,32987026718737),(1557,21475328045),(1560,1720444883556876319),(1562,12101532540045724098568),(1563,9335174024058354057312),(1564,572013783363493896),(1565,1261055726500126740),(1567,1477234008789426193),(1568,9445881522748531531966),(1569,1914090321752105008),(1571,6862963503626974257287),(1578,9445881522747927412910),(1580,140754468946125),(1581,77077249176143169047486504),(1586,3579091732647842619412),(1587,860291444757594268),(1588,572014333119815728),(1589,1819630178432172085),(1590,140203303690415),(1591,436900846270644272),(1592,10920940892388331929607),(1593,74959046177398833338679416),(1595,1144015472569794708),(1598,61147003097276738669403987538306531372),(1599,68010121075103512023670824),(1602,138001461330070),(1606,1153045214363123871),(1607,124807321944214),(1614,423386195406520339),(1615,14905541226990418763829),(1617,66523205148692),(1625,846764701413154949),(1626,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ee02d85a30f21 0x2b4109855d07f5 0x124c1b683850716 0x3840f584df001e) (w 0x6bc06484c1097e 0x124c3308ae30376 0x1e9a056c00f09be 0x7405640c9812a)) (q (w 0x150406440038006 0xe59e8002803b 0x2b665989150359 0x232a070ca3d1369) (w 0x210410b41af8bc2 0x73617a86048377 0x91a0f3c2731049 0x1ac2f8421386a6))) (q (q (w 0x2074442423787b6 0x4141114247888e 0xa362a0879a8447 0x2a5408780730359) (w 0x3ac0ce83930296 0x9cc1ed8044833b 0xbd633086d6852f 0xa6e17b806b0535)) (q (w 0x1bd21acc27718dd 0x4a1b6c2ef160a 0xb2c0bf43778712 0x3c607880128597) (w 0xd820adc4fd02b5 0x1c1c743898b3a 0xe3e5e0875a800f 0xe6e29c83f50c61)))) (q (q (q (w 0x1bca1d2c2730b7d 0x3dc00942f785ee 0x1e0068006876f 0x1fcc1b084fd03ad) (w 0x5aa006c5a30e5a 0xb24009416b8b6e 0xb2613b899083af 0x2602060c5a30181)) (q (w 0x1d721e1c31d1066 0xac21fac75115be 0x2f5401280830636 0x4403d81251542) (w 0x9fc001871f11b2 0x23bc61a40258326 0x2ebc3ae431b8d66 0x1f541e0889087f7))) (q (q (w 0xd342fb440b88da 0x11cc62d440d81ea 0x11564d88012884b 0x116603180d70269) (w 0x61a22dcb35062d 0x45e1998337022e 0x245c055804b0d95 0x2ea027c04f010e)) (q (w 0x12bc2b481330306 0x6a055c06300ba 0x1a5445f85c108f2 0x4dc00f85688037) (w 0x6c05583790272 0x18e417e85cd0c42 0x18740b283830b6e 0x170434b85e50bc2))))) (q (q (q (q (w 0x6e0b08695117e 0xfe4055c83d062d 0xda400187590e3e 0x30c20240bb87d6) (w 0x4c07b83ff068e 0x104421886ed0a7e 0x1a343eb80bb0e9e 0x1d642a28695117e)) (q (w 0x8a05dc3510006 0x2ec417402381ea 0x20ba05dc0030eb2 0x22fc18d80a50036) (w 0x1d5434a881906fa 0x6e2a283510e96 0x1bb42f688c10bfd 0x162c125801b03aa))) (q (q (w 0x14bc21d84b3095a 0xd443aa874b06fa 0x1a5c2f080bb0ea6 0x1a5440c868d10be) (w 0x15e408b401b8a8a 0x30e460863708a6 0xfac06185d10dd9 0xea400984110e9e)) (q (w 0x1d543a5853f095a 0x217c34b861d06a2 0x151434a88190d1a 0x1d4c1ba8481083e) (w 0x1a5440c801b0176 0x1d3c1a389e70a8a 0x151434b85e10822 0x151434a88bf11ba)))) (q (q (q (w 0x6e29e852f06a2 0x4a05dc57b18fd 0xbc41db40c393a6 0x2eea08bc55f071e) (w 0x1d4a0c1c31115b2 0x1d742d285090006 0xccc18980dc830f 0x1bb421880d903ab)) (q (w 0x150400980f71546 0x1d6c1f583f9022e 0x246c15f882681b3 0x4cc523870701fa) (w 0x186c2ed88191876 0x1bb40ea874f0c2e 0x20c407b8aa30d9e 0x3de00980cd022e))) (q (q (w 0x5f2063c0fd018d 0x19642f087d71082 0x2a143aa8b4f0cca 0x4c1c880f7018e) (w 0x5f63a780030ea6 0x75600183570ea5 0x166c28f8343108d 0xe3c30483330626)) (q (w 0x94477424b8006 0x1d4c1ed84cd0ff2 0xe14125812f0006 0x7542208707018e) (w 0x3dc0be84351236 0x3643a780130eb6 0x126a012c013057e 0x756367817d900e)))))) (q (q (q (q (q (w 0x3dc0098543004a 0x752012c75b01b2 0x36407b80130a86 0x1e0c1d741d58eb6) (w 0x31c542813705c2 0x185c3eb85db03aa 0x4c07b80250c26 0xe443ad87550e96)) (q (w 0xc3a980d90e9e 0x1962148064804b 0x963ad85410049 0x2eec23483d30e0d) (w 0xfac4398ad9086a 0x190c0948706818f 0x5fa063c117018e 0x60c3ad812b1546))) (q (q (w 0x1d6c1f580c70eba 0x23cc0094025804a 0x942a080f6818f 0x119c1b740258eb6) (w 0xf6c47140f78716 0x60e141801282ff 0x5f6009854302f9 0xfe41ff85570355)) (q (w 0x7561628a828357 0x92e00982bf0355 0x963ad80250a82 0x112125c2f10495) (w 0x2f5c19b428387c2 0x1a4c34186970c3a 0xc5e00b87b885fb 0x4a18dc0d50441)))) (q (q (q (w 0x6f40094305860a 0xa7614e8012837b 0x4a1a1c7cd0025 0xa7c00942bf857e) (w 0x3ee14480fa853f 0x4a079c0f30025 0x3e400940e581ca 0x70e0e1801281f3)) (q (w 0x4a15dc2bb0025 0x9fc00942bd857a 0xc36144830c84ff 0x4a140c2810025) (w 0x72400941c5838a 0x72e0e580128393 0x4a184c3090025 0x233c0094307860e))) (q (q (w 0xdd6476801286df 0x4a17fc2ff0025 0x1ec009437991b2 0xe2e44a801280f7) (w 0x4a1d7c97b0025 0x25dc00943d392fa 0x10465518012880b 0x4a06ec0dd0025)) (q (w 0x224c00944538e42 0x11ae59a801288d3 0x4a239c89f0025 0x1cec009448394be) (w 0x126e41e8012890b 0x4a24ecb610025 0xa245ac40ed81da 0x128e3ba8012893f))))) (q (q (q (q (w 0x4a252cc770025 0x2ff400944a797a6 0x5b6144816c8967 0x9a25ac28918cd) (w 0xa240d440278512 0x12e614487f08353 0x4a1e5c3cb0025 0x1d3400942918522)) (q (w 0x16e144805a8977 0x4a25ec2891071 0xa240b844bf92b6 0x3e007801282e3) (w 0x4a059c0b30025 0x6c400940118022 0x26e04d80128363 0xd120c4c1890025))) (q (q (w 0x7a400942898512 0xcc6198801283d3 0x4a1a2cb850025 0x12400944c79136) (w 0x8b611680128093 0x4a0fcc1f90025 0x824009439b8736 0x4e0d580128413)) (q (w 0x6ae092811f0cc5 0x38210cc06b0431 0x254433140e18c3a 0x137e2838b5e8997) (w 0xa062ac82810a75 0x117e18e827708bd 0xd0a0e6c2eb0399 0xcdc1778313057a)))) (q (q (q (w 0x6ea175c2731102 0x184c30b87d70bb6 0x272c58f89fe8377 0x178413787ef0cca) (w 0x9be13389270bae 0x1eba271c0cf1939 0x149c26784e9801e 0x15cc30284f5049a)) (q (w 0xcdc17282ef05d2 0x249c139888105e6 0x1f0c52387c10aa2 0x178413786830cca) (w 0x1ed40dd82170bba 0x7e20ddc4e30f0a 0x13442a242178a7a 0x1c64443879a849b))) (q (q (w 0x8e45d4426f8f4e 0x8e61f5880f15b2 0xb9417885750f35 0x13dc13f840489db) (w 0x3bc12f879b0a82 0xbdc24784a4880b 0x66426542f185e2 0xacc15b870d050e)) (q (w 0xbc42a38313063a 0x1e741398229058a 0x2e7c2d185a10f36 0x101400187930e9e) (w 0xbc63cc8afb0f32 0x5ea17bcafb0f31 0x9cc4bf427784ee 0xbdc3a78447063a))))))) (q (q (q (q (q (q (w 0x1e6400187930a12 0x2902202c2f10f22 0x10d427f810905ca 0x123e2ce8a2f15c2) (w 0x123c2838a01067d 0x16742a8872d07b6 0x1e443cc879d067f 0xbdc3a7827305e2)) (q (w 0x1504247c79b080a 0x4407682288997 0x1e6416584cb01e2 0x9c41414229891e) (w 0x65c35c81910de6 0x8a438682f70e9e 0x1e62141c2f10f22 0x298c3ce42cb858a))) (q (q (w 0xf842848834891f 0x9fc17a82b50992 0xbc43c8812f022a 0x65c35c82f70e9e) (w 0x298c3ce82290e1a 0x1e4c141879b0596 0x2c9a265c7990006 0x13241f084ef8a12)) (q (w 0xce430c82f50d06 0x298c3ce84cb05de 0x9c4141879b0596 0x6440cb86f30d72) (w 0x1e4c09782290e1a 0xbc43c887990006 0xada114c2f70e9e 0x1a2418985fd166e)))) (q (q (q (w 0x1c345938277022a 0xc3c984050a12 0x1d3c0348799058a 0xbc43c883dd05ee) (w 0x104c028866284e3 0x1bcc21a814101ce 0xbac483828500da 0x1fbc159820b056e)) (q (w 0x1a2433f83130c3a 0x1c34593817b022a 0x1ae420283db0a12 0x1e44001879304e2) (w 0xbdc114874f05e2 0x1d3c1398799058a 0x1e64162848f05ee 0xc3c984cf051a))) (q (q (w 0x14617b874f0f32 0xccc1338927011d 0x1e64028837680db 0x23e1a7849c80a3) (w 0x2942073c2690a19 0xfb4003420b887e 0xd744fd400787de 0x15602980548453)) (q (w 0x62138c0e50359 0x2b0c37640198896 0x104432080fd01ea 0xa0e55e89391276) (w 0x241c3a983690155 0x1a5c2f0871f0506 0x135c2a2868d0fde 0x4ca055c45b0d9e))))) (q (q (q (q (w 0x1784055843513de 0x1b3c26b85450d2e 0x29a055c0cd08b6 0x334055875d1196) (w 0x135c2a286970bc2 0xfac1fc845b0d9e 0x72414f40ab85aa 0x8ec061874e8507)) (q (w 0xcd41fe42cb8a7e 0x17409980cd13f2 0x289c11f80fd00c6 0x10ac21a85e1117e) (w 0x6c34b8695085e 0xf6c565882f0a5e 0xfac3a5875509ae 0x1bb429e823b0e9e))) (q (q (w 0x6e05587510596 0x1d3c00d846b0d9d 0x179a00dc53f0476 0x2ae38f836507d6) (w 0x1b4a11dc8211861 0x10443bc8641097a 0xc1fc8ad30046 0x8e00d875907d6)) (q (w 0x2ca211fc40b051d 0x142418e82cb87b6 0x2bac21a80030ea6 0x6c3ac83eb0046) (w 0xa9a055c0ab0e0e 0x2ac3a881550366 0x8c00d875907d6 0x3dc236828e8157)))) (q (q (q (w 0x8c57580ab0eba 0x6c3ac83eb0006 0x53438f83648047 0x8c06c875107d6) (w 0x5f2011c01b0eb2 0x28943ee40ab81e2 0x4c1048aad0626 0x1d6415f80030ea6)) (q (w 0x4e2a0827f0036 0x1d6400981170495 0x2c941bd40138036 0x1acc5a8835700ce) (w 0x6640cd83cd0d9e 0xc3a9848b090e 0x13242d080230e9e 0x113c376847707ea))) (q (q (w 0x6c3ac80130eba 0xeec517875c8027 0x1b3c3598bbb1566 0x6640cd839f0286) (w 0x168c060848b090e 0xc3a98013012a 0x6c3ac80230e9e 0xd5c47787f88027)) (q (w 0xe7c5dd889d07c6 0x168c0608487079a 0x6c3ac80030ea6 0x1c1c011874f020a) (w 0x23bc0fa40c18026 0x2cc3ae40d98d66 0x1bb41c7854b0786 0x22741ab80d90342)))))) (q (q (q (q (q (w 0x6c3ac80030ea6 0x304011874f020a 0x117a060c0130e0e 0x2e7c2d0875d08a2) (w 0x67c35986ed05de 0x30436781a30156 0x6c3ac80230e9e 0x2ea055c0130e0e)) (q (w 0xccc0a1811707ca 0x1aac30e831d034e 0x1d6c011874f0646 0x168c2d081870eba) (w 0x1d6405584890916 0x4e00987070036 0xfea055c59d07f5 0x4c3a880250712))) (q (q (w 0x1d6400187530e3e 0x4e011874f0036 0x57c3a880cd04bd 0x10d438381050cce) (w 0xc3a983570026 0x8c3a7801b0eb2 0x2ec62c84248177 0x21ec3ae85510b3a)) (q (w 0x6c3ac80030ea6 0x8c3a78013086a 0x2e7c05587508177 0x1d4c05d86cf11ee) (w 0x1d3c00d87590006 0x21ec3a940ab8046 0x10d4011874f0006 0x1d7400d87590026)))) (q (q (q (w 0x1b3c082815e8177 0xffc1ab80cd173e 0x118422b87071752 0xc3a980bb08ca) (w 0x4c21a80230e9e 0x1d6405580250ea2 0x168401c40bb8036 0x2ac01287510176)) (q (w 0x8c3a78013086a 0x6c3ac80030ea6 0x8740e483748027 0x6e15f83d30716) (w 0x8e1f8815710c5 0x106a012c0a90b89 0x31c201cc3f30246 0x1b5411640a989ba))) (q (q (w 0xd14078823307fe 0x9c16e87ae8157 0x315424f85708177 0x214462040c18aa2) (w 0x3d430740d995c2 0x50e2538012822f 0x5362608c1b0985 0x1e643e1887b0f5d)) (q (w 0x4c139833e82af 0x4e413183ca82bf 0x18742f085fd1102 0xf6c03585831386) (w 0x384344417d84e6 0x3861398b271006 0x1424534817d0e19 0x1e4c267815f0f3a))))) (q (q (q (q (w 0x1b5c00982730006 0x2a4a0bec54300a2 0x4c13984cf07b6 0x61e00187930a12) (w 0x142413984cf06e1 0xc3c980130343 0xe6444484c4834f 0x11e459380e10d02)) (q (w 0x1dcc3ca8187034e 0x14436b8013099e 0xc3c985090a86 0x3840af879c81c3) (w 0x1772070c17d057e 0x161c09c84ab1886 0x9cc267806b11d2 0x6e4127888082bf))) (q (q (w 0x3413e879d05ca 0x4c13980030f26 0xae2006c0e10f22 0x5bc18981cf097a) (w 0x225c1dc857d0bf2 0x142456084b90fde 0x14c42a986130c2e 0x15b45ab88810f3a)) (q (w 0x13d427685750fe6 0x1e4c267825f001a 0x14436b82730006 0x1e442d180130a86) (w 0xafc53e400d81c2 0x34070879102fb 0x38627a88e0801b 0x31c0d6811f0259)))) (q (q (q (w 0x2cf4006412d81ba 0x61e1ef87a2801b 0x1e1a0d3c1c50025 0x2a02088c1110236) (w 0x1ea43cf86bb04ea 0x1c603880128367 0x1f0a0e2c2050025 0x135c3d741c98596)) (q (w 0xd8c09f41f5899a 0x6d45ea81f2840b 0x7ce13f847300f6 0x1bca104c2bd0949) (w 0x3c3cf422d802e 0x119c236813e8467 0x5b6097816c8497 0x30da0d5c1290355))) (q (q (w 0xfcc1c3424f8006 0x676162819c84c7 0x39a13ac4eb0cf9 0x64c05640e7899e) (w 0x8621e8020815b 0xd62153c0030db9 0xb3400942d587c2 0x9ee13d8012859b)) (q (w 0x4a0dfc1bf0025 0x139400941bd837a 0xbc6270801285d7 0x4a161c2c30025) (w 0x1e4009427984f2 0x1de03b801280f3 0x4a03ac0750025 0x70c009406f80de)))))))) (q (q (q (q (q (q (q (w 0xb0616080128387 0x4a15dc2bb0025 0x76400941fb83f6 0x7760ee801283b3) (w 0x4a0f1c1e30025 0x70400941e183c2 0x71e0e380128383 0x4a0efc1df0025)) (q (w 0x80400941d783ae 0x7fe0ff80128403 0x7b2009c2070025 0x7bc03e41ed83de) (w 0x7be166854e80fb 0x81e13f82bd097d 0xae097832f0055 0x21413d80750169))) (q (q (w 0xbde0ef81ac85eb 0xc8e1968519054d 0xcb63d28961084d 0x1c40fd8b3f0359) (w 0x1fda0fdc2c100ee 0x562197c6c105c6 0xd5c32288970f06 0x56644482cf00d6)) (q (w 0x27a19ac4f5030d 0x27e360832f164a 0x44a19fc1df0561 0x6b20b6c6e102da) (w 0x4665b981490232 0xad4189853716d1 0x78443280fd056e 0x5721a2c7ef0fae)))) (q (q (q (w 0x5761f5893b15b2 0x28c2176c2ed0ead 0xd6627e88a50382 0x2e9415b858d0a99) (w 0x47452282c5082e 0x7b21aecad90006 0xbac194858d04ba 0x2e7c33082b50566)) (q (w 0x976001811d058a 0x5720f7c2eb03dd 0x7540d6415d823a 0x8fa0eac53907de) (w 0x71c482423f87d6 0x28a2194c2f10926 0x241c0ed8435039e 0x76e284885f0fde))) (q (q (w 0x6b208cca7b0231 0xde21b1cc1f157a 0x2952018c0f90062 0x4a406381db0626) (w 0x76e26384c9057e 0x7b21b8c3eb1515 0x48c30382b304ae 0x4f40094123850e)) (q (w 0x872009c2b7056a 0xa1415b813d83b2 0xbda1c3c76110a2 0xbde4098811050e) (w 0x5440a98c470359 0x13ea0c5c18b031a 0xe3e16283770a82 0x82438780fd0fcd))))) (q (q (q (q (w 0x1ea439880f10362 0x9b455441b1871e 0x6c20dbc21f036e 0x31f40dc426d8a82) (w 0xf0e28484d50373 0x142442f84f10b31 0x19fc0db83c287bf 0x1c3c08a83df0bea)) (q (w 0x21ec63484510892 0x6c4162826d04e6 0x13541ab838f0f52 0x1ddc001879f03de) (w 0x69c23941b18e62 0x1e942008228836f 0x2f541a141b18362 0x1cc40e181bd17ba))) (q (q (w 0xdd41e9838a8453 0x9b6398822917ba 0x8a413680f906f1 0x1ea443d84510e1e) (w 0xc3cf873108a6 0xf7c30989b48453 0x9b427d87a884db 0x3f408381010b72)) (q (w 0x1ddc07a86f50a96 0x157c0d886d90f42 0xc3cf8357099a 0x2b1200ac0150452) (w 0x71c1758905069e 0x26541304015802a 0x171c13641c78326 0x1aec0e386f50a96)))) (q (q (q (w 0xf7c2eb867f1632 0x10d4228870f17ba 0x1cc43bb850910f6 0x13340d886d90f42) (w 0xbac42a41c786ae 0xd3e0378a648687 0xb6c0d6827b010e 0xa821bac1930196)) (q (w 0x152c13680b7020e 0x175c1ba86f501f6 0x2dac5ee86bb07be 0x10d422880cd0e1e) (w 0xd0c3d4887b038e 0x13341ab8229002a 0x1b643d087310eee 0x56001879f0362))) (q (q (w 0x802009c0130389 0x5207dc2b1045e 0x2ea42fb40158586 0x13fc0e084a0838f) (w 0x1c403b81ac8383 0xb040fd814880e3 0x6f60de836e8453 0x7fa136c1c30539)) (q (w 0x31aa1a1c1df00de 0xcc21b7c4b70b72 0xcc615d81df0256 0x6f615d83070379) (w 0x1e42183c31318d5 0xebc0a143798362 0xcac09480a0871f 0x141c740a188e2)))))) (q (q (q (q (q (w 0x31409f438f8576 0xe5400c40c58526 0x1a5c2f08a9d1662 0x1a5440c868d0fae) (w 0x11540ec838a8033 0x1d841a083530562 0x6f613f82bb037a 0xdcc11e83a107cd)) (q (w 0x1b6205ac087016a 0x434038423d86f2 0x49c52d410d8296 0x78e1b481e300de) (w 0x53402580530025 0x78424982f11262 0x12e0e980a88027 0x13d427f84df0a49))) (q (q (w 0x96c0f640538aa2 0x15602a859b0572 0x2bf2054c25903d9 0xa414f414d89fa) (w 0xc14141402981e6 0x321402680a881e7 0x13608a818d178a 0x2bfa054c4d30465)) (q (w 0x303c18180ad024e 0x6b2056c55107d6 0x170203ac06f00ea 0x3d40b283531496) (w 0x100405883eb02c2 0x1429f81bc8163 0x13d45558234824f 0x106c1e8807506a6)))) (q (q (q (w 0xfac1e0851d0072 0xe62838551000a 0x1d40448255015d 0xe4131813f0a3e) (w 0x85c03d4039968e 0x9fc15d83311562 0x150c09385ab0a7e 0x10d4297407b800a)) (q (w 0x3fc1b7407b80f6 0x1ec09389fa815f 0x6b4044834e80f7 0x9b2044c117027e) (w 0x126c1a9827f0576 0x29c1d88ae90a7e 0x1ee00283eb00f6 0x17da053c15b027d))) (q (q (w 0x23740d6834701c6 0xd4c20d835106d2 0xca40d640e387d6 0xa740e189f0824f) (w 0xaec13f81f90022 0xf6c2d6415b8662 0x64c0278462831b 0x1a0c5b6404f8016)) (q (w 0xf6c13986931282 0x137402485510d62 0x1240c686b08093 0x14fc03d84dd07d6) (w 0xcec08540498a7a 0xb44113860d0b16 0x13e419b89570172 0x328c44081370bf2))))) (q (q (q (q (w 0x18743bb87a104e6 0x151434b85fd0bc2 0x2cec36c806b0152 0x124200807b0a7e) (w 0x1ee2a086fe8093 0xec429f849b107d 0x1402483eb15d2 0xae077802a8093)) (q (w 0x71a054c52f0db1 0x140de40b9819a 0x63629e853f02b6 0x11ac05480b91945) (w 0x119c22e84350a7e 0x1260c6804908da 0x89c124860d0f75 0x13e419b895705a2))) (q (q (w 0x137413988810bf2 0x18a401d40a99946 0x63609486c88173 0x4f20dec3db09dd) (w 0xacc15b821f050a 0x110c28782ca827b 0x63608e818c8387 0x74e30e85c30441)) (q (w 0x7b6332866f0751 0x27244ec83590d45 0x124c16b855108e2 0x156c09f4217800a) (w 0x7046368359043a 0x886002849305ae 0x90416b8023027d 0x30241ac821d0b52)))) (q (q (q (w 0x8e00284930382 0x1b0417183dd1459 0x19643f78512844f 0x8ce1e7844308fe) (w 0xc641068b931855 0xdf4332861d18d6 0xcbc3168b18841b 0x141c1a883750d82)) (q (w 0xfac488812908c6 0x4fc20684710aa2 0x18ec10687170132 0x2c14370864d0ca6) (w 0x26600283a70f6a 0x264264821703e9 0x194c31d820d0e2e 0x157c0b284330c9a))) (q (q (w 0x2663c287b502c2 0x17dc30782df144d 0xdfc2e080b106a2 0x14c3e440b1800a) (w 0x22fc30e86870666 0x1e142af80b10c66 0x141c882410aa2 0xc4c343840880a7)) (q (w 0x157c0588053117e 0x9041ce85510f0a 0x1f0c1ed80990722 0x132411081f480a7) (w 0xe8a029c7c300a6 0x5bc13c809700de 0x71c21383d10552 0x154423b838509fa))))))) (q (q (q (q (q (q (w 0xeec01c4097800a 0x172c13580928073 0x31ac19b803d0302 0x1c5c01c859b0626) (w 0x25c120813f015a 0x179430e85510f6a 0x11fc32f86830cca 0x1b8411380a507b6)) (q (w 0x38201cc005160a 0xb9c3e4826b04ea 0x1544199833705da 0x11fc332861d0f86) (w 0xae41438212807b 0xa9a049c1e106a6 0x1034120813f0a2e 0x12a401e83130126))) (q (q (w 0xf6c1f584770072 0xb5c05340398f86 0xe426481f50926 0xe0420e841f0842) (w 0x1c5a01cc7c300a6 0x111c13286c1009e 0xb2c0bd8277086a 0xf600287af0a12)) (q (w 0x18ec027c61d1369 0x14e0b2843303da 0x1a041a888890b81 0xe744eb852508c6) (w 0xc7438b80530722 0x5843d78509007a 0xf6c1f587850f6a 0x222405c8baa807b)))) (q (q (q (w 0x1c5c32e85110c86 0x10d44eb8b1f0392 0xf6c2bb87b50802 0x222401d40538722) (w 0x173c64f865d0c52 0x24e1ed84470c86 0x272404bc20508c5 0xe6402980930e2e)) (q (w 0x10040e181650722 0xfac3c287b502c2 0x14e2af803d0952 0x6b422181e3044d) (w 0x157c1c8840d02ca 0x1b843c287b502c2 0x275c04b4093960a 0x1c5c4e480cb0126))) (q (q (w 0x157c01e8053063a 0x11d201ec03907d6 0x1bc0718057078e 0x3d4095836903c6) (w 0x7841a385f70552 0x22244da86290076 0x199432e87af0c3a 0x10e423f8227100a)) (q (w 0xf6c01e8381083a 0x1b843da84770802 0xe601c8577160a 0x130c1b482a907f1) (w 0x7d4249802303ba 0x11dc1f580390992 0xe662c824a8047 0xee17582c30a9d))))) (q (q (q (q (w 0xf61ed817f08fd 0xd4433281af1275 0xf61ed803d08fe 0x1b6a011c03b0045) (w 0xd2c4eb4053899a 0x24e56c8ba880df 0x2b041fb89e30932 0x25e279871707d6)) (q (w 0x74c12984b70265 0x1994031861d0bc2 0x11c423f8a510e2e 0x3543c287b5086a) (w 0x44418880928133 0x24e1f583f71582 0x1b8425e80990829 0xf6c56083f90126))) (q (q (w 0x2661f586fd0f86 0xa842e480bd16cd 0x178c0e989b50266 0x174031861d0bc2) (w 0x309423f8a510cca 0x2961ed82ef01aa 0x13cc38b806f1675 0x29421a893c80df)) (q (w 0x1bc37087850f6a 0x1bf404c8ac107ee 0x9440d6406f87d6 0x1ba04cc3eb01be) (w 0x1be01186fd085e 0x92c06085030969 0x1fcc1c481850b3a 0xdc2053c0050006)))) (q (q (q (w 0x7bc056c4bd0512 0xc1f5883f1582 0x44c011c02300de 0xf40f786e280df) (w 0x3342a087b1099a 0x203c41f8435068e 0x8c002800306ca 0x4f41c6402380de)) (q (w 0xaca01ec0050626 0x145ea821d050a 0x1bdc07586da80df 0x2e61a486e48163) (w 0x11fc070c28b0cc9 0x9cc1ed806b181a 0x8c21a80e389b6 0xe744a587368223))) (q (q (w 0x136c13981650732 0x38c23c843b088a 0x15043c287b50046 0x9cc1ed82468257) (w 0x1408b81208267 0x1ebc088812b0e2e 0x18cc4b441118dfa 0x57c066828b0bee)) (q (w 0x1ac071847904e6 0x38e088802309aa 0x38c06a82ef03cd 0x142c2ea40e38046) (w 0x1a0c17c852d164e 0x220430a8619109a 0x1354177827307b6 0x2c1437e87850223)))))) (q (q (q (q (q (w 0x264217842b0f5e 0xfe456086fd019a 0x150401183eb160a 0xcb204cc0e30dc2) (w 0x11fc172865f0d06 0xf6c26d84770212 0xc0c54b821c81c7 0x142a883231192)) (q (w 0x13cc1878710822f 0x2c458280a70f66 0x10d40668c650db6 0xc1b2880f107e) (w 0xe2090c00507b6 0x142a883890b3a 0x1ec409080228073 0x48604c80030a82))) (q (q (w 0x20fc075815f0dc5 0xe40af80b88257 0x1b2209ec161107e 0x9cc10a830f02be) (w 0x4f41b2880f160a 0x442095c0050256 0x1bfc09ec42f0856 0x4f20bdc12b0f12)) (q (w 0x44209ec7010f1a 0x2ea4373841d085e 0xd941398215061e 0x2b64097802f101e) (w 0x20fc06f81ad0236 0x2b400283eb1582 0xc1f5883f1582 0x4ac0bd80a7027a)))) (q (q (q (w 0x2642a08023147e 0x14e41ae40238242 0x2b204cc11d04ba 0xc1f5883f1582) (w 0x2b61e2879e814f 0x219c14783bf1579 0x142415241118a92 0x10d42d1830f04e6)) (q (w 0x4442d187a90237 0x203c41f82a90072 0x1400180ad06ca 0x8c00e80230076) (w 0x6b401680b4815b 0x5d41a7815100ea 0xc2c107819304c2 0xb6002808704f6))) (q (q (w 0x2600180090245 0xadc0e081d900dd 0x2b4053406f991e 0x1ea418e898680eb) (w 0xd2c187824b0e1e 0x10d41b680030f3e 0x141b2880f03de 0x4ec0aa828e810f)) (q (w 0x74053ca7d0b46 0x1d60118075010e 0x21e56983530471 0x8e03a80230f4a) (w 0x248203ac92f0969 0xf7447840ad85d6 0xf2205ac6c105c6 0x4e412182d3017a))))) (q (q (q (q (w 0xc6c0b383390846 0x2f617780d50666 0x22413c83031085 0x2724016800b08de) (w 0x1c5c08980050326 0x16a42dc80b701fe 0x1e143da8577136a 0x1e9445b86650c3a)) (q (w 0x10341ba400b8046 0xcac2388193018a 0x2bc38b402d800a 0x18c00587c3005a) (w 0x74c09c80fd006e 0x2f437e80b50846 0x18742f085c30bc6 0x1e941ed88b70cca))) (q (q (w 0x2e01187b50f0a 0x27cc065812703e9 0x4dc08180410e2e 0x1b0201ac03500ba) (w 0x4a4085802d15ee 0xb63c2840102f2 0xc645388bab1855 0x31ac3e1802d0e2e)) (q (w 0xd42dc85b3136a 0x1bf400580d701a2 0x17842e185e3017a 0xf6c45b86650c3a) (w 0x8c3da87850f4a 0x230438e400b8dc2 0x199418d833308f6 0x177c2f0884d0c36)))) (q (q (q (w 0x382016c2ef0bb2 0x86403588b709b6 0x1b843d2800b04e6 0x1410e400b8046) (w 0xde00282fe806b 0x2b82020c0050715 0x145ea405d800a 0x2be00282da8113)) (q (w 0x114a05ac00504c1 0x140a740b7800a 0x3860028324818b 0x8ba07fc00506c1) (w 0x141c4410b800a 0x6e002801a8243 0x2aa06cc00501b1 0x140f940ab800a))) (q (q (w 0x49e002818a8247 0xd8a095c00506e9 0x1407d413b800a 0x4f6002838681f7) (w 0x8e2002c0050679 0x2c41f8ad3097a 0xab457582a8829f 0x53c00583eb107e)) (q (w 0x53e06f80708017 0x25c3e180930015 0x2c1404387a50dfa 0x111c11d400b8016) (w 0x51406d80708127 0x178c05e40978292 0x74444c40bd8b86 0xd9a06dc0e704d2))))))))) (q (q (q (q (q (q (q (q (w 0xec00540e78006 0x3dc2ce823e828b 0x5261f5823681ef 0x24c364818d0bd1) (w 0x1b92049c0030db6 0xf6c001809301ee 0x51430588770c16 0x2a011c00b0046)) (q (w 0x10c3874093803a 0xfda021c0fd0252 0x21cc1b881110236 0x1e7c3d482730086) (w 0x312021c3eb0006 0x10c1fc8ad3055a 0x2c011801d07d6 0x1b62021c14500d6))) (q (q (w 0x8c02180c5810e 0x10c01c80928087 0x17ca011c00b0046 0xa3c2998075092e) (w 0x169c4a18b030bd2 0x2e7c0ae893b15b2 0x47416286b70cc2 0xaaa021c00307d6)) (q (w 0x2c0118043014e 0x2e00580230132 0x8e38884f30ded 0xe741ca835f0b81) (w 0xb64027866e8087 0x18dc00587990f6a 0x16c3d7887b089a 0x1f0c00587990f82)))) (q (q (q (w 0x12c2027c7850f6a 0x217c45f867f177a 0x13c25683d70cda 0x1ebc0fa83570a12) (w 0x1e643e187c100b6 0x112443d404f8016 0x1f0402d87af009e 0x150400587990f86)) (q (w 0x2c0b68798809f 0x1a7c17940758f5e 0x18c257881f16ba 0x152c21781010e82) (w 0x18e1ab83db01aa 0x24440b285070085 0x1c5c21a84370087 0x1e1417083bd0cce))) (q (q (w 0xd5c25481f50f6a 0x10a049c7c10aa2 0x10e21a8437087a 0x10c04cc69f08fd) (w 0x18c04981050e2e 0x12a40fa87b50f0a 0x2c3cc835707b6 0x22da021c7c10aa2)) (q (w 0x7d43c2804300be 0x1e641ab83db0952 0x1b8403a85410016 0xd5c1da4043809e) (w 0x41421a800b0f32 0x17438b80ff0a0e 0x1b7c3d781f50d32 0x2c3cc805b0b3e))))) (q (q (q (q (w 0x13c02187a50dc2 0x3f40fb40438226 0x16e1938ace809f 0x223a02fc11516f5) (w 0xd1203ac35709aa 0x196408480938582 0xf6c21f82ef08fe 0x1c5c03c805e814f)) (q (w 0x231c54e86c10d5a 0x10fc16080930cb2 0x1e645d787af07b6 0x10fc071405f8dfa) (w 0x295a03cc7990f86 0x1e43e0409384e6 0x1ebc053805f0a82 0x1e643e18043175e))) (q (q (w 0x2e5c199405f8016 0x37c0154079887e 0x1a41ee80748057 0x1ce0398c72814f) (w 0xdcc019834d07cd 0x9ec17a8085037e 0x14cc0c789108067 0xcac1598287050a)) (q (w 0xb0440881d903c2 0x3bc20c4085822a 0x6fc0428c05011a 0xb0417b813d00ee) (w 0x15441d64077822a 0x11434187c101d2 0xf6c44082730c32 0x10c02f82ef00ee)))) (q (q (q (w 0x23621a8108810b 0x17c0218077010a 0x4c0fa408585de 0x1e6422087c681d3) (w 0x4c3d740ef8fae 0x4e54e865901de 0x1c5c160805f07b6 0x10c0058799010a)) (q (w 0x21438b84410212 0x216005879905de 0xb0403b80130e2d 0x2c3cc805f0086) (w 0x45c5e2401387b6 0x110438b8191022a 0x38c2a88477086a 0x2c3cc805f0086))) (q (q (w 0x44c00980850dfa 0xe7c60083e88027 0xeca02fc4910772 0x1de64684910772) (w 0x6645f8814f0231 0x2ec3e140858582 0x2ee00587990026 0x2ec074833515f9)) (q (w 0xb0430986190d06 0x10c00987a50016 0xc340f080048177 0x167c41580c10d32) (w 0x1ff416483130f86 0x1bf417782c10176 0x1e9402180850e2e 0x68c36081130026)))))) (q (q (q (q (q (w 0x1e9402182c10232 0x37c48740058026 0x16021800500e2 0x25c08c810f00e1) (w 0x4c3d28005033e 0x1c5a002c0430582 0x2c3cc81991696 0x1f0c00987a50086)) (q (w 0xf345dc8b26810b 0x55c28484350912 0x136c3cc80270f5e 0x21400987a5000a) (w 0x2ee3e1800b05de 0xfdc0f583130c91 0xffc0ab80930056 0x16942458077086a))) (q (q (w 0x4c3d280050176 0x2c17780850086 0x114404940858f86 0x1e643e18005063a) (w 0x45404240938016 0x21602180930e2e 0x1b0461c80270f5d 0x32c03b80730b4a)) (q (w 0x26240cf87c30f32 0x2c02180130f4a 0x1c5c08a83ab00b2 0x10c04286fd0126) (w 0x44a013c0130f4a 0x136c0c384f515fa 0x1e9444086190d06 0x1617780050026)))) (q (q (q (w 0x44c2cf820300bd 0x1436081a300bf 0x1e9402180270dfa 0x67c02f40058026) (w 0x1e940218027000a 0x2ebc38040058026 0x2ebc35d40138dee 0x9e35c86bd0d8a)) (q (w 0x1c6a021cbaf0db5 0xa8401e405f8806 0xb0c217802d116a 0x1dec3d58109014a) (w 0x3f45d782ef0006 0x10fc34281070202 0x2f2016c0030086 0x1204332861d0bc2))) (q (q (w 0xf6c266803d80c6 0x1b943d9878d0f7a 0x79c00a402d805a 0xb4009406385de) (w 0x14005800d0006 0x1bd406a8062805b 0x340168063847a 0xa52016c0050016)) (q (w 0xa3400280030a82 0x74039c8f90016 0x9a016c005005a 0x2ebc011819705aa) (w 0xc00982ef087e 0xb400580510362 0x8c44dd4077800a 0xadc0ff80890216))))) (q (q (q (q (w 0x51c01581df056a 0x2202015c11503f6 0xac03488d5164a 0x1ecc1ab81a5004e) (w 0x7f433082c505de 0xc02881b10026 0x14016800b00ee 0x65c291871a8057)) (q (w 0x1dc3d983db0056 0x14400280030362 0x6c4039800b005a 0xae005802d00a2) (w 0x8a202fc9c700bd 0x8c33081150212 0x10fc0028003175e 0x8e177800b00a2))) (q (q (w 0x45430e88810451 0x223c1bd89c70c66 0xb14330811900b2 0xd5c1ed84cd05de) (w 0xc00980230f66 0x6c40058051000a 0x2c015802d00a2 0x48421a80988027)) (q (w 0xae19580c08047 0x6a406a8bf70e22 0x1674005800d0006 0x10d4090402d800a) (w 0xf6c011802c80d3 0x4c0058005001a 0xb603486668047 0xb4082802b0dcd)))) (q (q (q (w 0xc37b86c70b3a 0x8c002800b001a 0x4c2ce8b9f0026 0x2c0068063000a) (w 0x2c1464023800a 0x1e243dc803c8057 0x21dc2a084cd07b6 0x8c015800501ce)) (q (w 0x19845a182ea807b 0xbec21884810cca 0x18e1ed80030f62 0x1b0a034c1ef0009) (w 0x22240268c3f032e 0x110430b89f50e32 0x1a40848881086a 0x18c17783570006))) (q (q (w 0xf4011802b0026 0x8c03d8541000a 0x14011801c8027 0x16cc15740138026) (w 0x23040838101103e 0x8e02886d6803b 0x9cc284831f0371 0xf634c80d88057)) (q (w 0x11dc06481e70159 0x150400280d505de 0x93c36d404d8026 0x14600284770006) (w 0x2784015803d0dc9 0x18643f7884d0d06 0xe9c44086130c2a 0x152406688670972))))))) (q (q (q (q (q (q (w 0x144056805304be 0xc06485a311ee 0x8c01782ef08ee 0x4c2a080050016) (w 0x2b40644023809a 0x185c440402b88ee 0x248443e82e502b2 0x133c13985a30de2)) (q (w 0x23dc36380030dee 0x1bcc23b80c90056 0x8c00980050016 0x343cd40138a82) (w 0x210448185b8801b 0x18742f087d7136a 0x22c23f86650cb2 0x2152011c3db087e))) (q (q (w 0x141c47084c90586 0x1874199831311fe 0x10d427a847f0cca 0x61409087f305ca) (w 0xf6c01187b30b3a 0xae00187ab0ef6 0x6441ed88a70e21 0x298c03887b30296)) (q (w 0x1b6c05882cd1412 0xc3cf87b10056 0x2ebc00a402b82c2 0xaa405a402f8056) (w 0x71401381d903be 0xc1a013c05900ce 0x18cc2dc806f0c3a 0x35c06880fd020e)))) (q (q (q (w 0x9c3a087f906f6 0x1e343de81fd05d6 0xb0c017800300be 0x3401584cd06ae) (w 0xf6c00280130016 0xb407e813c804f 0xac013859d0d32 0xb0c005800d0026)) (q (w 0x140068015000a 0x308409540158016 0x20c0198170804f 0x1b0c0c9802701ea) (w 0x1c6421a805900ce 0xd5c1de86670ff2 0x2c006802b099a 0x5406483db0026))) (q (q (w 0x14e44384027800a 0x1c6417b881301ea 0xb0c01380fd020a 0x340158baf0f8a) (w 0x1406480130016 0x1c40a54015802a 0x1c6c16682250322 0x58409086e50172)) (q (w 0x262013c4350882 0x2ebc013802d87b6 0x14009800d0056 0x9e0058015047a) (w 0xbe0c8810d012d 0xbc38c84410059 0x9c371847d01d6 0x4c0158015047a))))) (q (q (q (q (w 0x560058005001a 0x61409082e50119 0x1eac3bd80230f66 0xd5c03f40238006) (w 0x2c0068023004f 0x1ec2011c015000a 0x2c0068003004e 0x8e00a8023000a)) (q (w 0x18e422c862302ed 0x11241eb85d70c56 0x21ec6348301156a 0x9e0358357099e) (w 0x13d402e867f136d 0x16743f98699156a 0x1ddc1ab80270f52 0xc3cf84cf0f42))) (q (q (w 0x324005800d04e6 0x19fc1e14027800a 0x1124057821f05ba 0x21ec63481b3086a) (w 0x133c3bb82730aee 0xb1a015c06b0f3e 0xcac27a88ff0a0e 0xac3d4859d0fe6)) (q (w 0x324001879f06ae 0x9c07e81050e1e 0x2c00680130046 0x1a42011c015000a) (w 0x4cc38880278322 0x2bd42ce87b30006 0x1400186db0162 0x4c005823d02c2)))) (q (q (q (w 0x2c0c56b81d48057 0x58400286e50172 0x13d437d852c805f 0xbc09087f3086a) (w 0xac2678baf07b6 0x9cc002800d0026 0x2c011823d002a 0xef401387188057)) (q (w 0x9e00187b101d6 0x1b0c0c88aa7014d 0x9c07e819d0726 0x1b8c07580030f62) (w 0x54011823d0056 0x2c002800d0026 0x5bc1dc84b88017 0x24842d1827d10ce))) (q (q (w 0x2c04a825f01d6 0x6b2002c013000a 0x2232005c2f7024a 0x12009c42d07aa) (w 0x47c0d640058a82 0x8e15187b0802b 0x24ea013c22d0dfd 0x4d405f80fd06a2)) (q (w 0x20fc40780cd068e 0xe5c0bb402b80d6 0x1243cd402f8262 0xd6c0bb40338f8a) (w 0x180431285b9095e 0x1a5445f84d10c06 0xc5c3ca403d849a 0x14621684e6809b)))))) (q (q (q (q (q (w 0x4fa002c53f0009 0x822029c91f14c2 0xc242b9405d823a 0x164091405f800a) (w 0x65c5ca81410bea 0xaf403c831d0e2e 0x1b0426a80ed0e4a 0x10fc00787af014e)) (q (w 0x141bb4059800a 0xa0428b800680c7 0x13f40708035054e 0xc8c0208427152e) (w 0x154423b80e3086a 0x19e3d780050926 0x56a034c0050155 0xf6c29782fd04e6))) (q (q (w 0x1e6c01984d70a8a 0xc542c9406f800a 0x100421f800f0046 0x3082038c00500de) (w 0x1413f881303d2 0x30840e784a280e7 0x1c640da81cb03e2 0x18400e4077800a)) (q (w 0xedc5078245004e 0xb9403b829f019a 0x1cc15d894104e6 0x642fe88190e32) (w 0xc542a286970d2a 0x1f14007827f0046 0x1b8c037840100e2 0x1403487b90f12)))) (q (q (q (w 0x328c067803c8033 0x56c4f282e902d2 0x22144c080250f62 0x17843f7800f063a) (w 0x1a5c346826f0c3a 0x30c37f84d70a8a 0x1e24371879b0066 0x1400c80690f72)) (q (w 0x283c0ef8a788033 0xb9406681f90666 0x187415d8143036e 0x3c18a85450d2e) (w 0x7600280690dc6 0xd5c09b801f005d 0x178403582cf1946 0x151434a88bf0d2e))) (q (q (w 0x3c0118315003a 0x1a437180190802 0x6da00cc0050f12 0x1b5c15d83310312) (w 0x1400c801700d2 0x6dc0f48270803b 0x1413f82bb0662 0x171453c8a0e803f)) (q (w 0x10406681d909a2 0x50c0db802305ca 0x7400f800f0576 0x1b6a00ec0050032) (w 0x1a4c341800f037a 0x1b9400e84dd0a8a 0x31400280690092 0x1784015402580d2))))) (q (q (q (q (w 0x9426e85450d2e 0x19c427c4025803a 0xc2414f81b50a8a 0x9e00284d9076e) (w 0x18742fe804b0151 0x15146518697019e 0x1bcc26c82730ee6 0x3c13f8023004e)) (q (w 0x9436b804d04e6 0x6400b8069003a 0x5243714017800a 0x1ec426a80c900d2) (w 0x5c3e0803b0006 0x26004813a8033 0x7613f82bf0062 0x3943c3834b0421))) (q (q (w 0x1e9441f8ad3101e 0x8540ed86c88047 0x1413980030db6 0x1b8401c86e5018a) (w 0x7c00c801700d2 0x58c30e806c804b 0x10e45498689085e 0x68428481bd0886)) (q (w 0xf6c26d827302be 0x16a424286fd09d2 0x11dc3c287b50aee 0x12541fe4027800a) (w 0x3f402a841a8057 0xb94084890b086a 0x26c1a0802b053e 0x57c066827f0fd2)))) (q (q (q (w 0x154413983eb0f5e 0x9c3e1800f000a 0x9400f80170032 0xfac00b8023000a) (w 0x1400f801d000a 0x145d784e88033 0x1045f98994803b 0xaec0a1819b03d2)) (q (w 0x10d4228871704fe 0x1ebc10d887b0d82 0x743d2800f000a 0x643cc80690dc2) (w 0x7600280170f82 0x32d43518c0f0081 0x14e429a83ed053e 0x8e002855107f2))) (q (q (w 0x39407c82bb0015 0xb422087170046 0x1e642748005034e 0x743e187c10032) (w 0xe3a005c005002e 0x1f0c00587a50b3e 0x1400b87c1003a 0x28c1c68a2a8017)) (q (w 0x249c13381390542 0xa64332861d0bc2 0x10fc04581bb09c6 0x7603587850f6a) (w 0x82c04580910acd 0x1ac3c2843f003a 0x7600283db04e6 0xfe402f839b07fd)))))))) (q (q (q (q (q (q (w 0x8e00283b70612 0x10dc069803f0101 0x57c46189f30ff2 0x841ed835700ea) (w 0x1bf4033806b09b6 0x743e185510046 0x1ed41ed82230e2e 0x1e6403486e10f0a)) (q (w 0x2c00b87c10032 0xf0c1158880803b 0x112430b86810a4e 0x1ebc43d81590a12) (w 0x301c1398785001e 0x1e6400284db00d6 0x2c03486e10032 0x5643d74023802e))) (q (q (w 0x305c440873d0c2e 0x20ac0a682e50082 0x9cc26d80230f86 0x1e14005801d0f4a) (w 0x643cc80690dc2 0x2e00280170f82 0x1cc38c40178076 0x6400687d1057e)) (q (w 0x1ec406480690dc6 0x1400b800b0006 0x745d787c4803b 0x3400180c90f62) (w 0x10a00ec0190016 0x140be40238006 0x1a4011800c804b 0x740058025047a)))) (q (q (q (w 0x2dc37240238032 0x7400580690046 0x95c07d4023800a 0x50c0db812d0082) (w 0xbac0eb81a704fe 0x75c1758291000a 0x11fc3e583ca804f 0xf6c1118711057e)) (q (w 0x1ac001843f175e 0xc8400d402b800a 0xafc0f48bdd018e 0x21ec228870f04fe) (w 0xc00b802b0f3e 0x9400c800d0046 0x5e002801d0016 0xf2a00dc005004d))) (q (q (w 0x235c15f86330bc2 0x2dc002806b0e36 0xd5c034801b0fa2 0x3400e8023002e) (w 0x36002800b0032 0x9400680b70f51 0x14005801d002e 0x3405b87b2801b)) (q (w 0x2c001801d002e 0x3629e800b800a 0xa7200bc1cd00a1 0x66002818301ca) (w 0x6e00280f100b9 0x8040e2810b008d 0x7600281df0576 0xdac029807d00ad))))) (q (q (q (q (w 0xd402d81e5013a 0x6541db817302a6 0x6da011c005024a 0xb943e182bd00b2) (w 0x12cc00d8799040e 0x96002800d01e2 0x1c5c0128bf10479 0x81c17282bd1696)) (q (w 0x12cc00d87990f86 0x1400686e101e2 0xcfc08583428037 0xd5c00e84c9013e) (w 0x7a43cc82e50f0e 0xaec00f81430032 0x3c3d7827f034e 0x66002801b001a))) (q (q (w 0x103c11980171525 0x200bc3db0a12 0x5aa000c0050206 0x28cc216842906aa) (w 0x1c5c00083d90ff2 0x36c00b87c30142 0xf6c2d58407008a 0x2c2af827302be)) (q (w 0x135403587850f6a 0x1e9400787af0032 0x3400d8799010e 0x207c3fc4001800a) (w 0x9cc0af83db080e 0x19401080130706 0x1ac3c287b50016 0xd5c00d801909aa)))) (q (q (q (w 0x3400787af0002 0xa43c34013800a 0x654065827f0046 0x1c0474017800a) (w 0x158c0ca8acf024e 0xdc2948005076e 0x158c0448c03002e 0x1ebc13f83b701e6)) (q (w 0x64035812f001e 0x1e9400d80010802 0x1e002800d0026 0x1c5c0da810503ed) (w 0x1bf41db8007053e 0x185c44083a505ca 0x1e14005827302b2 0x6426a806b04fe))) (q (q (w 0x34000800f0f5e 0x1b1a000c0050036 0x6ac3864007852e 0x3e01d8000801b) (w 0xfbc009c0dd0359 0xedc234848d0682 0xafc13f81e90906 0x5e0028001098e)) (q (w 0x1415f827f0011 0x2414b86f28013 0x157c25d85a7002e 0x7a400784770016) (w 0x1400082bf04fe 0x440da804e8033 0x204c08f80128023 0x1415f827f0656)))))) (q (q (q (q (w 0x88c02286e68027 0x1c009827307b6 0x157c25d85a7002e 0x11dc007827f03d2) (w 0x403182bf0032 0x42003c0050016 0x1415f8483076e 0xc7400680c68023)) (q (w 0x1e4c3ce8a5d0626 0x2cc13980050006 0x3c00480070f22 0x415f827f03d2) (w 0x54063400d800a 0x214c18986c901ba 0xc36d86e514ba 0xa6c3804015800a))) (q (q (w 0x5e139810510a6 0x1b9c0ac86170749 0x6613987110e16 0x17ec19b81cf1325) (w 0x17742ef85af0c36 0x4400b80190796 0xc26d801500d6 0x9fc0f4800d04e6)) (q (w 0x2c0008063057e 0x1bd2001c005001e 0x1ac08280110536 0x2cc009823d0e1e) (w 0x1c00582730006 0x7a4007800909b6 0x3400082bf04fe 0xa)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h56 h58 h59 h64 h91 h96 h106 h108 h110 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1037,Z2170,Z3521⟩,⟨(R Z270 u5 5),(R u121 Z1268 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3828⟩,⟨Z516,Z1533,(R u114 Z2798 114),Z3960⟩,⟨(R Z748 u16 16),(R u37 Z1879 37),(R (R Z3236 u59 59) u64 64),Z4093⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),(R u37 Z2285 37),Z3632⟩,⟨Z345,(R Z1340 u122 122),(R (R u114 Z2589 114) u122 122),Z3880⟩,⟨Z551,(R u91 Z1591 91),(R Z2856 u120 120),Z3983⟩,⟨Z818,(R u101 Z1934 101),Z3296,Z4135⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2389,Z3680⟩,⟨(R u65 Z437 65),(R u91 Z1428 91),(R Z2642 u123 123),Z3915⟩,⟨Z612,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2953 57) 58),Z4013⟩,⟨(R u114 Z922 114),(R u101 Z1996 101),Z3337,Z4165⟩⟩,⟨⟨Z155,(R u85 Z1171 85),Z2416,Z3762⟩,⟨Z491,(R u85 Z1493 85),(R u114 Z2677 114),Z3937⟩,⟨Z671,Z1791,Z3178,Z4037⟩,⟨(R u91 Z971 91),(R u56 Z2031 56),Z3439,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3568⟩,⟨Z288,Z1288,(R (R Z2483 u108 108) u110 110),Z3832⟩,⟨(R Z533 u27 27),Z1545,(R u56 Z2811 56),Z3964⟩,⟨Z772,(R u101 Z1891 101),Z3245,Z4099⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),Z2332,Z3649⟩,⟨(R Z378 u16 16),(R u91 Z1373 91),Z2594,Z3885⟩,⟨(R u91 Z557 91),(R u91 Z1597 91),(R (R u56 Z2883 56) u64 64),Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R (R Z3315 u96 96) u120 120),Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),Z2394,Z3722⟩,⟨(R u65 Z447 65),Z1435,Z2647,Z3919⟩,⟨(R Z616 u108 108),(R (R Z1737 u42 42) u50 50),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4017⟩,⟨(R u114 Z927 114),(R u101 Z2000 101),Z3378,(R u114 Z927 114)⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1189 56),Z2421,Z3787⟩,⟨Z497,(R u32 Z1503 32),(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨(R Z695 u16 16),Z1811,Z3193,Z4044⟩,⟨Z981,(R (R Z2060 u100 100) u120 120),Z3495,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1061 85),Z2211,Z3613⟩,⟨Z300,Z1325,(R (R Z2487 u108 108) u110 110),Z3861⟩,⟨Z542,(R Z1550 u96 96),(R u56 Z2815 56),Z3974⟩,⟨Z804,Z1905,Z3252,Z4124⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),Z2345,Z3658⟩,⟨Z403,(R (R u91 Z1389 91) u123 123),(R Z2617 u49 49),Z3898⟩,⟨Z567,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2940 121),Z4000⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3319,Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2401,Z3747⟩,⟨Z462,(R u21 Z1449 21),(R u36 Z2655 36),Z3923⟩,⟨Z645,Z1765,(R u121 Z3132 121),Z4025⟩,⟨Z943,(R u56 (R u36 Z2017 36) 56),Z3417,Z943⟩⟩,⟨⟨Z175,(R u32 Z1199 32),Z2427,Z3816⟩,⟨(R u106 Z501 106),(R u32 Z1513 32),(R u101 (R u85 Z2745 85) 101),Z3947⟩,⟨(R Z719 u110 110),(R u36 Z1819 36),(R (R Z3207 u110 110) u122 122),Z4049⟩,⟨(R Z1011 u28 28),(R u121 Z2102 121),Z3505,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R (R Z2221 u108 108) u123 123),Z3617⟩,⟨Z333,(R Z1336 u122 122),(R u114 Z2580 114),Z3866⟩,⟨(R u91 Z546 91),(R u32 Z1561 32),Z2850,Z3979⟩,⟨Z810,(R u37 Z1910 37),(R Z3262 u123 123),Z4130⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),Z2385,Z3665⟩,⟨(R u1 Z408 1),(R (R u91 Z1393 91) u123 123),Z2630,Z3908⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z2944 121),Z4007⟩,⟨Z897,(R u101 Z1986 101),Z3325,Z4158⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2412,Z3758⟩,⟨(R Z484 u42 42),(R u85 Z1481 85),(R u56 Z2665 56),Z3931⟩,⟨(R Z665 u69 69),(R u36 Z1774 36),(R u121 Z3144 121),Z4031⟩,⟨(R u91 Z967 91),(R u56 Z2025 56),Z3433,(R u91 Z967 91)⟩⟩,⟨⟨Z184,Z1214,Z2437,Z3823⟩,⟨(R u106 Z505 106),Z1517,(R u56 Z2768 56),Z3955⟩,⟨Z724,(R (R u36 Z1842 36) u44 44),Z3231,Z4086⟩,⟨Z1019,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3512,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1038,Z2188,Z3524⟩,⟨Z284,(R u121 Z1271 121),Z2469,Z3829⟩,⟨Z517,Z1536,Z2799,Z3961⟩,⟨(R Z749 u16 16),(R u37 (R Z1888 u5 5) 37),(R (R Z3237 u59 59) u61 61),Z4094⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1078 21),(R u101 Z2316 101),Z3635⟩,⟨Z346,(R u91 Z1368 91),(R (R u114 Z2591 114) u122 122),Z3881⟩,⟨(R u91 Z554 91),(R u91 Z1592 91),(R u56 Z2869 56),Z3984⟩,⟨Z821,(R u101 Z1935 101),Z3302,Z4136⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2390,Z3716⟩,⟨(R u65 Z440 65),(R u91 Z1429 91),(R Z2644 u123 123),Z3916⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1698 65) 101),Z3052,Z4014⟩,⟨Z923,(R u101 Z1997 101),Z3339,Z4166⟩⟩,⟨⟨(R u36 Z156 36),Z1180,Z2417,Z3763⟩,⟨(R u106 Z492 106),Z1496,Z2682,Z3938⟩,⟨Z690,Z1808,(R (R Z3182 u61 61) u64 64),Z4040⟩,⟨Z972,Z2046,Z3458,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1044 21),(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨Z290,Z1305,(R (R Z2484 u108 108) u110 110),Z3854⟩,⟨(R Z538 u27 27),Z1546,(R u56 Z2812 56),Z3967⟩,⟨Z773,(R u101 Z1895 101),Z3246,Z4100⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1085 21),Z2333,Z3652⟩,⟨Z400,(R u91 Z1375 91),Z2613,Z3886⟩,⟨(R u91 Z558 91),(R u91 Z1598 91),(R (R u56 Z2884 56) u64 64),Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R (R Z3316 u96 96) u120 120),Z4148⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),Z2395,Z3724⟩,⟨Z455,Z1436,(R u56 Z2652 56),Z3920⟩,⟨(R Z617 u108 108),(R u114 (R u106 Z1755 106) 114),(R (R Z3100 u122 122) u123 123),Z4020⟩,⟨(R u114 Z929 114),Z2009,Z3388,(R u114 Z929 114)⟩⟩,⟨⟨(R u36 Z161 36),(R u56 (R u32 Z1191 32) 56),Z2424,Z3789⟩,⟨(R u106 Z498 106),(R u32 Z1504 32),(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨Z698,(R Z1812 u100 100),Z3199,Z4045⟩,⟨(R u91 Z982 91),(R u121 (R u106 Z2093 106) 121),Z3496,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1062 85),(R (R Z2217 u108 108) u123 123),Z3614⟩,⟨(R Z323 u5 5),Z1326,(R u121 (R u114 Z2516 114) 121),Z3862⟩,⟨Z543,Z1553,Z2823,Z3975⟩,⟨Z805,(R u37 Z1906 37),(R Z3258 u123 123),Z4126⟩⟩,⟨⟨Z87,(R u85 Z1107 85),(R Z2354 u42 42),Z3660⟩,⟨Z404,(R (R u91 Z1390 91) u123 123),(R (R Z2618 u49 49) u59 59),Z3900⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2941 121),Z4003⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z3321,Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),Z2408,Z3749⟩,⟨Z470,(R u21 Z1461 21),Z2656,Z3926⟩,⟨Z647,(R u36 Z1770 36),(R u121 Z3137 121),Z4027⟩,⟨Z946,(R u56 Z2019 56),Z3424,Z946⟩⟩,⟨⟨Z178,(R u56 (R u32 Z1200 32) 56),Z2428,Z3817⟩,⟨Z502,(R u32 Z1514 32),(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨(R Z720 u110 110),(R u36 Z1825 36),(R (R Z3209 u110 110) u122 122),Z4083⟩,⟨(R Z1013 u28 28),(R u121 Z2106 121),Z3506,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1069 85),(R Z2222 u123 123),Z3618⟩,⟨Z334,(R Z1337 u122 122),(R u114 Z2583 114),Z3868⟩,⟨Z547,(R u32 Z1562 32),Z2851,Z3980⟩,⟨Z812,(R u37 Z1911 37),(R Z3263 u123 123),Z4131⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2386,Z3666⟩,⟨(R u1 Z411 1),(R u91 Z1422 91),Z2636,Z3909⟩,⟨Z597,Z1659,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4008⟩,⟨(R Z908 u50 50),(R u101 Z1987 101),Z3327,Z4159⟩⟩,⟨⟨Z149,(R u85 Z1168 85),Z2413,Z3759⟩,⟨Z486,(R u85 Z1482 85),(R u56 (R u36 Z2666 36) 56),Z3933⟩,⟨(R Z666 u69 69),(R u36 Z1775 36),(R u121 Z3150 121),Z4032⟩,⟨Z968,(R u56 (R u36 Z2028 36) 56),Z3434,Z968⟩⟩,⟨⟨(R Z191 u100 100),Z1220,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3824⟩,⟨Z506,Z1519,(R Z2778 u50 50),Z3956⟩,⟨Z743,(R (R u36 Z1843 36) u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4089⟩,⟨Z1025,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3514,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1039,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3525⟩,⟨Z285,(R u121 (R u91 Z1274 91) 121),Z2471,Z3830⟩,⟨Z519,Z1543,(R Z2803 u120 120),Z3962⟩,⟨Z760,(R u101 Z1889 101),Z3239,Z4097⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1080 21),(R u101 Z2322 101),Z3639⟩,⟨Z353,(R u91 Z1369 91),(R (R u114 Z2592 114) u122 122),Z3883⟩,⟨(R u91 Z555 91),Z1595,(R (R u56 Z2880 56) u64 64),Z3990⟩,⟨(R Z827 u96 96),(R u101 Z1937 101),(R (R Z3312 u96 96) u120 120),Z4138⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1132 21),Z2391,Z3719⟩,⟨(R u65 Z441 65),(R u91 Z1430 91),(R Z2645 u123 123),Z3917⟩,⟨(R Z614 u108 108),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4015⟩,⟨(R u114 Z924 114),(R u101 Z1998 101),Z3341,Z4167⟩⟩,⟨⟨(R u36 Z157 36),Z1182,Z2418,Z3764⟩,⟨(R u106 Z495 106),Z1500,(R u114 Z2688 114),Z3939⟩,⟨(R Z692 u16 16),Z1809,Z3186,Z4041⟩,⟨(R u91 Z979 91),Z2052,Z3467,(R u91 Z979 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2196 u41 41) u59 59),Z3570⟩,⟨Z292,(R (R Z1309 u25 25) u28 28),(R Z2485 u110 110),Z3858⟩,⟨Z539,(R Z1547 u96 96),(R u56 Z2813 56),Z3971⟩,⟨Z775,(R u101 Z1896 101),Z3247,Z4101⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),Z2343,Z3654⟩,⟨Z401,(R u91 Z1378 91),(R (R Z2615 u49 49) u59 59),Z3896⟩,⟨Z560,Z1599,(R (R u56 Z2885 56) u64 64),Z3998⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),Z3317,Z4149⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2399,Z3742⟩,⟨Z459,Z1440,(R u56 (R u36 Z2653 36) 56),Z3921⟩,⟨Z621,(R u106 Z1756 106),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4021⟩,⟨Z930,Z2011,Z3390,Z930⟩⟩,⟨⟨Z172,(R u32 Z1193 32),Z2425,Z3791⟩,⟨Z499,(R u32 Z1511 32),(R u101 (R u85 Z2736 85) 101),Z3943⟩,⟨Z703,(R Z1813 u100 100),(R (R Z3205 u110 110) u122 122),Z4047⟩,⟨Z985,(R u121 (R u106 Z2096 106) 121),Z3500,Z985⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1065 85),(R (R Z2219 u108 108) u123 123),Z3615⟩,⟨Z331,Z1328,(R u114 Z2577 114),Z3863⟩,⟨(R u91 Z544 91),(R u32 Z1556 32),Z2832,Z3976⟩,⟨Z807,(R u37 Z1907 37),(R Z3259 u123 123),Z4127⟩⟩,⟨⟨Z88,(R u85 Z1108 85),Z2382,Z3661⟩,⟨Z405,(R (R u91 Z1391 91) u123 123),(R Z2619 u59 59),Z3901⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z2942 121),Z4004⟩,⟨Z883,Z1983,Z3322,Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),Z2409,Z3752⟩,⟨Z471,(R u85 Z1475 85),(R u36 Z2657 36),Z3927⟩,⟨Z648,(R u36 Z1771 36),(R u121 Z3138 121),Z4028⟩,⟨(R Z957 u27 27),(R u36 Z2022 36),Z3427,(R Z957 u27 27)⟩⟩,⟨⟨Z179,(R u56 Z1201 56),Z2432,Z3818⟩,⟨(R u106 Z503 106),(R u32 Z1515 32),Z2753,Z3952⟩,⟨(R Z721 u110 110),(R u36 Z1831 36),(R (R Z3210 u110 110) u122 122),Z4084⟩,⟨(R Z1014 u28 28),(R u106 Z2152 106),Z3508,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),Z2276,Z3619⟩,⟨Z343,(R Z1338 u122 122),(R u114 Z2586 114),Z3874⟩,⟨(R u91 Z548 91),(R u32 Z1563 32),Z2852,Z3981⟩,⟨Z814,(R u37 Z1913 37),Z3291,Z4132⟩⟩,⟨⟨(R u1 Z99 1),Z1128,Z2387,Z3668⟩,⟨(R u1 Z417 1),(R u91 Z1423 91),Z2639,Z3911⟩,⟨Z603,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2947 57) 58),Z4011⟩,⟨Z920,(R u101 Z1988 101),Z3328,Z4160⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1169 85),Z2414,Z3760⟩,⟨Z488,(R u85 Z1487 85),(R u36 Z2667 36),Z3934⟩,⟨(R Z669 u69 69),Z1782,Z3155,Z4033⟩,⟨Z969,(R u36 Z2029 36),Z3436,Z969⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z1230 u96 96) u120 120),(R (R Z2459 u16 16) u64 64),Z3825⟩,⟨Z512,Z1520,(R u114 Z2796 114),Z3958⟩,⟨(R Z746 u16 16),(R (R u36 Z1844 36) u44 44),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4090⟩,⟨Z1030,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3515,Z1030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1040,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3564⟩,⟨Z287,(R u121 (R u91 Z1277 91) 121),(R (R Z2482 u108 108) u110 110),Z3831⟩,⟨Z521,Z1544,Z2806,Z3963⟩,⟨Z771,(R u101 Z1890 101),Z3241,Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1081 21),(R Z2325 u110 110),Z3641⟩,⟨Z372,(R u91 Z1372 91),(R (R u114 Z2593 114) u122 122),Z3884⟩,⟨Z556,(R u91 Z1596 91),(R (R u56 Z2881 56) u64 64),Z3991⟩,⟨Z830,Z1958,(R (R Z3314 u96 96) u120 120),Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),Z2392,Z3721⟩,⟨(R u65 Z446 65),Z1434,(R Z2646 u123 123),Z3918⟩,⟨(R Z615 u108 108),Z1712,Z3096,Z4016⟩,⟨(R u114 Z925 114),(R u101 Z1999 101),Z3372,(R u114 Z925 114)⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1187 32),Z2420,Z3784⟩,⟨Z496,(R u32 Z1501 32),(R (R Z2698 u100 100) u120 120),Z3940⟩,⟨(R Z694 u16 16),Z1810,Z3188,Z4043⟩,⟨(R u91 Z980 91),(R (R Z2058 u100 100) u120 120),Z3488,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1060 85),Z2207,Z3612⟩,⟨(R Z298 u69 69),Z1320,(R Z2486 u108 108),Z3860⟩,⟨(R u91 Z541 91),(R Z1548 u96 96),(R u56 Z2814 56),Z3972⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),Z3251,Z4102⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),Z2344,Z3656⟩,⟨Z402,(R u91 Z1384 91),(R (R Z2616 u49 49) u59 59),Z3897⟩,⟨Z565,(R Z1603 u96 96),(R u121 Z2939 121),Z3999⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),Z3318,Z4151⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),Z2400,Z3746⟩,⟨Z460,(R Z1446 u96 96),(R u56 Z2654 56),Z3922⟩,⟨Z622,(R u114 (R u106 Z1758 106) 114),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4024⟩,⟨Z936,(R u36 Z2016 36),Z3399,Z936⟩⟩,⟨⟨Z173,(R u56 (R u32 Z1197 32) 56),Z2426,Z3792⟩,⟨(R u106 Z500 106),(R u32 Z1512 32),(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨Z709,(R Z1814 u100 100),(R Z3206 u122 122),Z4048⟩,⟨Z989,(R u121 (R u106 Z2100 106) 121),Z3501,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1066 85),(R (R Z2220 u108 108) u123 123),Z3616⟩,⟨Z332,Z1331,(R u114 Z2579 114),Z3864⟩,⟨Z545,(R u32 Z1557 32),Z2849,Z3978⟩,⟨Z808,(R u37 Z1908 37),(R Z3260 u123 123),Z4128⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),Z2383,Z3663⟩,⟨Z406,(R (R u91 Z1392 91) u123 123),Z2626,Z3904⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2943 121),Z4006⟩,⟨Z894,(R u101 Z1985 101),Z3323,Z4157⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2411,Z3756⟩,⟨Z473,(R u85 Z1478 85),(R u56 (R u36 Z2664 36) 56),Z3930⟩,⟨Z654,(R u36 Z1773 36),(R u121 Z3143 121),Z4029⟩,⟨(R Z962 u27 27),(R u56 (R u36 Z2023 36) 56),Z3432,(R Z962 u27 27)⟩⟩,⟨⟨Z181,(R u56 (R u32 Z1202 32) 56),Z2435,Z3820⟩,⟨(R u106 Z504 106),(R u32 Z1516 32),(R u56 Z2767 56),Z3954⟩,⟨(R Z723 u110 110),(R (R u36 Z1839 36) u44 44),Z3211,Z4085⟩,⟨(R Z1015 u28 28),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3510,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,(R u37 Z2278 37),Z3620⟩,⟨Z344,(R Z1339 u122 122),(R (R u114 Z2588 114) u122 122),Z3875⟩,⟨(R u91 Z550 91),(R Z1579 u27 27),(R Z2855 u120 120),Z3982⟩,⟨Z816,(R u101 Z1932 101),Z3293,Z4134⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2388,Z3670⟩,⟨(R u65 Z434 65),(R u91 Z1424 91),(R Z2641 u123 123),Z3913⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2950 57) 58),Z4012⟩,⟨Z921,(R u101 Z1995 101),Z3331,Z4161⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),Z2415,Z3761⟩,⟨(R u106 Z489 106),(R u85 Z1490 85),(R u114 Z2675 114),Z3935⟩,⟨(R Z670 u69 69),Z1785,Z3158,Z4036⟩,⟨(R u91 Z970 91),(R u56 (R u36 Z2030 36) 56),Z3437,(R u91 Z970 91)⟩⟩,⟨⟨(R Z193 u100 100),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3826⟩,⟨Z513,Z1532,(R u114 Z2797 114),Z3959⟩,⟨(R Z747 u16 16),(R u37 Z1873 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4092⟩,⟨Z1036,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3517,Z1036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
