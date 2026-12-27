import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 1106053) (lf 12550840499) (lf 192422991355990) (lf 3350935)) (node (lf 46732801187861) (lf 12550824091) (lf 1071983720075411622) (lf 3375481)) (node (lf 14966546575) (lf 22012362760) (lf 1085498367919587536) (lf 123157382692916)) (node (lf 8560118009301034123400) (lf 1761367) (lf 1720444884831944766) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 103916265447589) (lf 17114587343) (lf 3391829)) (node (lf 14429642887) (lf 103916399665309) (lf 68726792429613) (lf 3359103)) (node (lf 1315106070263595045) (lf 16040730831) (lf 3080313) (lf 139650191573046)) (node (lf 15906250925) (lf 999917878962077846) (lf 3383707) (lf 15906250925))) (node (node (lf 86321394720901) (lf 1396149973036613654) (lf 1013431976446263456) (lf 3440993)) (node (lf 12550627475) (lf 8523341879) (lf 69826572574823) (lf 131951059927056)) (node (lf 1324087980348211239) (lf 132505178595473) (lf 17114833147) (lf 138552693194836)) (node (lf 11745419407) (lf 14967070875) (lf 3309863) (lf 11745419407))) (node (node (lf 7674638247921714299016) (lf 136901614297257) (lf 1062977070777794724) (lf 3539303)) (node (lf 121508719763613) (lf 125908377247941) (lf 1144045712428351662) (lf 98967321215016)) (node (lf 22542605918217) (lf 22817767509) (lf 1711436585126035516) (lf 131956697071716)) (node (lf 132503030849705) (lf 139103053766813) (lf 3227955) (lf 132503030849705)))) (node (node (node (lf 10000343173) (lf 837769598330101906) (lf 123710025162959) (lf 3473729)) (node (lf 99516339626117) (lf 4094124085) (lf 136905372803303) (lf 3473785)) (node (lf 999903581619568782) (lf 1794255) (lf 1085498367650955440) (lf 136351522422836)) (node (lf 1433773) (lf 188022797295638) (lf 140203773386943) (lf 1433773))) (node (node (lf 11208417415) (lf 846777897163571348) (lf 193520556818512) (lf 3539285)) (node (lf 1543675913) (lf 139100905971885) (lf 132507057823917) (lf 3473791)) (node (lf 125906229469349) (lf 13893165199) (lf 3080313) (lf 1867876)) (node (lf 15906349229) (lf 136904298930391) (lf 3424537) (lf 15906349229))) (node (node (lf 95118293049477) (lf 105015777091751) (lf 1876069) (lf 3539297)) (node (lf 51131384569877) (lf 140200551866551) (lf 140203907735783) (lf 98966515908636)) (node (lf 127005338443943) (lf 132506252353681) (lf 17114816699) (lf 126458199326806)) (node (lf 16040452239) (lf 1810525) (lf 3424553) (lf 16040452239))) (node (node (lf 10134659219) (lf 136351858458792) (lf 24025817126) (lf 3375473)) (node (lf 8117414157133615939724) (lf 116561924366468) (lf 62129856716849) (lf 117659019165736)) (node (lf 1333091880732508168) (lf 186923151433748) (lf 139104127525053) (lf 131956831289446)) (node (lf 132503030833297) (lf 139103322218701) (lf 3424565) (lf 132503030833297)))) (node (node (node (lf 11074117765) (lf 29140480991253) (lf 15101321423) (lf 3375433)) (node (lf 810733704834072708) (lf 4094074925) (lf 132506789388457) (lf 3219847)) (node (lf 15100813469) (lf 15906513101) (lf 2056419) (lf 116560447045686)) (node (lf 1417261) (lf 122610110881991) (lf 140203706269886) (lf 1417261))) (node (node (lf 1122313) (lf 1499191) (lf 123710025179345) (lf 3473751)) (node (lf 18790645768) (lf 1135011022429913260) (lf 139104127590605) (lf 98965710602256)) (node (lf 125906229436549) (lf 1712209) (lf 16711876792) (lf 2064508)) (node (lf 7449485359) (lf 136354476007638) (lf 3277083) (lf 7449485359))) (node (node (lf 11745239183) (lf 105015642742935) (lf 195720318328868) (lf 3457381)) (node (lf 103914654638235) (lf 17114325175) (lf 140203907735727) (lf 117658213859356)) (node (lf 100617059360903) (lf 14430150867) (lf 68727732019293) (lf 139652339056726)) (node (lf 7583703087) (lf 68725718556701) (lf 3162411) (lf 7583703087))) (node (node (lf 14161207443) (lf 4228341811) (lf 131407277777063) (lf 3482023)) (node (lf 12819112091) (lf 127007486173319) (lf 13577312605488510795824) (lf 131952670539816)) (node (lf 101716168335497) (lf 121510599237829) (lf 1139548160517701820) (lf 136355548954736)) (node (lf 1080961229026295952) (lf 121510330736797) (lf 3359031) (lf 1080961229026295952)))) (node (node (node (lf 13221798021) (lf 1387137825643986964) (lf 17114587355) (lf 3490121)) (node (lf 12282159251) (lf 8389107741) (lf 1117024664621449384) (lf 3416479)) (node (lf 1351717) (lf 15906611405) (lf 1859763) (lf 126456051843126)) (node (lf 7315234853) (lf 122609976533143) (lf 3449251) (lf 7315234853))) (node (node (lf 335881) (lf 34638307581975) (lf 1013431976714764496) (lf 3211615)) (node (lf 12550643867) (lf 1564735) (lf 1080994217999302828) (lf 117657408552976)) (node (lf 1368103) (lf 62128917192721) (lf 8523849851) (lf 125358553464916)) (node (lf 11879702695) (lf 16846135515) (lf 3227941) (lf 11879702695))) (node (node (lf 44533509398541) (lf 855785096552431766) (lf 1062977070778040516) (lf 3408231)) (node (lf 103914386186381) (lf 21475344444) (lf 131407143362735) (lf 131951865233436)) (node (lf 1035923583082487942) (lf 14430134419) (lf 1711436586065690716) (lf 136354475212896)) (node (lf 62125695639569) (lf 139103322218715) (lf 3309867) (lf 62125695639569))) (node (node (lf 1220629) (lf 12685107355) (lf 1071984270166999238) (lf 3391859)) (node (lf 10403111055) (lf 2687056) (lf 132507192107217) (lf 100067638165556)) (node (lf 6789194545579406164104) (lf 990910679573217428) (lf 69827243663423) (lf 139654620758136)) (node (lf 3959857203) (lf 9298167940976811278492) (lf 3522871) (lf 3959857203))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 123710025195735) (lf 3375425)) (node (lf 99516339626131) (lf 16845856923) (lf 132506789404901) (lf 3408249)) (node (lf 855771900466610318) (lf 22012362760) (lf 1085498367919587504) (lf 125356405981236)) (node (lf 8560118009301034107016) (lf 22952001623) (lf 140204578824415) (lf 8560118009301034107016))) (node (node (lf 10134610055) (lf 103916265447573) (lf 9371954918371161194702) (lf 3424597)) (node (lf 14429905047) (lf 139100906021045) (lf 1639378441600868396) (lf 3383707)) (node (lf 99517413531813) (lf 14027448463) (lf 3080313) (lf 1736788)) (node (lf 12684992677) (lf 999917328870719638) (lf 3178765) (lf 12684992677))) (node (node (lf 95117487743109) (lf 105015777091763) (lf 1013430876934635680) (lf 3473761)) (node (lf 14698111123) (lf 8523341871) (lf 69826438291503) (lf 136349106503696)) (node (lf 1324114368627277863) (lf 132506252353741) (lf 16980599003) (lf 139652204838996)) (node (lf 16040452263) (lf 14698569883) (lf 3326247) (lf 16040452263))) (node (node (lf 7674638256168252850316) (lf 136901614280873) (lf 1892455) (lf 3342701)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 1974385) (lf 100066832859176)) (node (lf 10920688686960707141640) (lf 186923151433748) (lf 139105067180253) (lf 136354743648356)) (node (lf 132503030849681) (lf 123709890928845) (lf 3277107) (lf 132503030849681)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 140202833862871) (lf 3506497)) (node (lf 117108525670533) (lf 4094124061) (lf 132506789404841) (lf 3506553)) (node (lf 999903581619536014) (lf 14631420108) (lf 1085497268139327664) (lf 138550545711156)) (node (lf 1532077) (lf 188022797295638) (lf 140204511707358) (lf 1532077))) (node (node (lf 13355901063) (lf 828761849185206420) (lf 193520556802128) (lf 3359063)) (node (lf 18790662164) (lf 139100905971869) (lf 139104396091597) (lf 3506559)) (node (lf 125905424130181) (lf 16040845519) (lf 136904835801273) (lf 1884262)) (node (lf 15906218125) (lf 136904298930389) (lf 3473689) (lf 15906218125))) (node (node (lf 918828892453707908) (lf 105015777091735) (lf 23891640421) (lf 3375461)) (node (lf 10478164998020038606868) (lf 17114325179) (lf 132507192058063) (lf 100066027552796)) (node (lf 100616656707719) (lf 1080987069898670284) (lf 16846119099) (lf 131955757547606)) (node (lf 8781505959783715618958) (lf 68725987057749) (lf 3457321) (lf 8781505959783715618958))) (node (node (lf 10403094675) (lf 1531963) (lf 196819964190758) (lf 3408241)) (node (lf 8117414155484147122316) (lf 125358017388676) (lf 62129722499121) (lf 123156577386536)) (node (lf 1333091880732491784) (lf 121510599237843) (lf 139105000063196) (lf 136354877866086)) (node (lf 132503030800529) (lf 123709890863261) (lf 3473717) (lf 132503030800529)))) (node (node (node (lf 13221601413) (lf 33538661720085) (lf 17114603743) (lf 3408201)) (node (lf 954848892909928580) (lf 4094074909) (lf 136904835899561) (lf 3277179)) (node (lf 15100813457) (lf 14832738501) (lf 2056403) (lf 117659958689846)) (node (lf 3288703013) (lf 122610110881943) (lf 1148555359906676926) (lf 3288703013))) (node (node (lf 2751602697) (lf 34638307680295) (lf 123709890961617) (lf 3490135)) (node (lf 1269787) (lf 1135011022429913244) (lf 139104127590573) (lf 100065222246416)) (node (lf 810742502202318980) (lf 7584096337) (lf 136904768684216) (lf 2080894)) (node (lf 4228243495) (lf 136354476007636) (lf 3440925) (lf 4228243495))) (node (node (lf 13892722831) (lf 855785096552530086) (lf 130307497681061) (lf 3506533)) (node (lf 121506840682651) (lf 17114325167) (lf 132507191861423) (lf 123155772080156)) (node (lf 127005875364007) (lf 14698586323) (lf 68727732019261) (lf 125359358771296)) (node (lf 3288703017) (lf 1567305453124878364) (lf 3195179) (lf 3288703017))) (node (node (lf 12013756563) (lf 8254906427) (lf 128108608413863) (lf 3506545)) (node (lf 12819112087) (lf 127008023044231) (lf 1657386792661942320) (lf 136350717116456)) (node (lf 128105521160357) (lf 121510599237781) (lf 139104060407996) (lf 138554572243056)) (node (lf 1080961228892078224) (lf 139103053717661) (lf 3408183) (lf 1080961228892078224)))) (node (node (node (lf 7231862348606289805445) (lf 1387141674136010772) (lf 140202699579599) (lf 3539273)) (node (lf 14429642899) (lf 68723570810925) (lf 1941613) (lf 3441021)) (node (lf 55528894308389) (lf 15906480269) (lf 1728691) (lf 131953610063926)) (node (lf 7315365933) (lf 999917878962176198) (lf 3482023) (lf 7315365933))) (node (node (lf 92918464454791) (lf 1396149973036711974) (lf 8302034753247350751392) (lf 3318163)) (node (lf 14698127515) (lf 4228341815) (lf 1135039063399170220) (lf 123154966773776)) (node (lf 30239724216359) (lf 1513271053890756624) (lf 8389615675) (lf 126458065109076)) (node (lf 12819243183) (lf 14832853147) (lf 3211559) (lf 12819243183))) (node (node (lf 44533509398537) (lf 855784546461073558) (lf 1062977070778040484) (lf 3424615)) (node (lf 121506572230797) (lf 175926021685296) (lf 140203773255855) (lf 136349911810076)) (node (lf 1035927981531652230) (lf 14698569875) (lf 1711436586065690684) (lf 138553498501216)) (node (lf 7583703057) (lf 123709890977949) (lf 3326251) (lf 7583703057))) (node (node (lf 3557007381) (lf 16845873339) (lf 1071984270166999206) (lf 3473779)) (node (lf 12819062935) (lf 22012362760) (lf 132507192107185) (lf 1474612)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 69826438225983) (lf 139654889193596)) (node (lf 3959873587) (lf 9298154428528259072156) (lf 3277117) (lf 3959873587))))) (node (node (node (node (lf 1204359) (lf 12550856883) (lf 140202833862875) (lf 3408193)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 136904835916005) (lf 3424633)) (node (lf 999887088542466190) (lf 1695949) (lf 8892402629997261095088) (lf 126455917625396)) (node (lf 483373) (lf 188022797295638) (lf 140204578824383) (lf 483373))) (node (node (lf 11208351879) (lf 101716973625493) (lf 1843297) (lf 3473749)) (node (lf 118209782145159) (lf 139100906021021) (lf 139104396091621) (lf 3408255)) (node (lf 125905692598437) (lf 14966972615) (lf 3080313) (lf 1753174)) (node (lf 11611185293) (lf 123709622509781) (lf 3375385) (lf 11611185293))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 15504023779) (lf 3490145)) (node (lf 981886983818403986) (lf 11732696719070832541742) (lf 1648379043718676526) (lf 139647641436176)) (node (lf 1324114369164197927) (lf 123709085556881) (lf 16980598971) (lf 123159664394326)) (node (lf 12819226767) (lf 16846119067) (lf 3375401) (lf 12819226767))) (node (node (lf 7674638256168252850312) (lf 101717040857256) (lf 24025874535) (lf 3285391)) (node (lf 8117288054694580748428) (lf 125907840311429) (lf 62129856946257) (lf 1376296)) (node (lf 1333091880732508196) (lf 22817710100) (lf 139105067180221) (lf 138553766936676)) (node (lf 97318390276241) (lf 139103322218709) (lf 3375413) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 33538661834789) (lf 15101321431) (lf 3522881)) (node (lf 117110136348821) (lf 8389107771) (lf 136904835915945) (lf 3539321)) (node (lf 999903581216882830) (lf 14027432133) (lf 1007667) (lf 139650057355316)) (node (lf 1532079) (lf 122610110882003) (lf 140204511707326) (lf 1532079))) (node (node (lf 13356032135) (lf 846776247694688404) (lf 123710025212121) (lf 3408215)) (node (lf 153933104447496) (lf 139100905906333) (lf 139104396091565) (lf 3539327)) (node (lf 99517413499013) (lf 14966972559) (lf 16712007896) (lf 1966192)) (node (lf 3288719399) (lf 123159866687700) (lf 3490073) (lf 3288719399))) (node (node (lf 9731956871) (lf 101717107859607) (lf 195720318328868) (lf 3391845)) (node (lf 10478164998020038606860) (lf 12819292335) (lf 132507192058031) (lf 1277980)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 1144052860663316666) (lf 136353804124246)) (node (lf 1450033) (lf 53332555767837) (lf 3506473) (lf 1450033))) (node (node (lf 14161191059) (lf 4094124083) (lf 196819964190758) (lf 3441009)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 1657386792662171728) (lf 125355600674856)) (node (lf 101716168335525) (lf 119311307530437) (lf 139105000063164) (lf 138553901154406)) (node (lf 797232803100295312) (lf 139103322218653) (lf 3506485) (lf 797232803100295312)))) (node (node (node (lf 11074183301) (lf 1387141674136125476) (lf 140202699612375) (lf 3424585)) (node (lf 1237015) (lf 8389107765) (lf 136905372803241) (lf 3375485)) (node (lf 123705863938193) (lf 15906480325) (lf 2056371) (lf 123157516910646)) (node (lf 4094042157) (lf 119311441649815) (lf 3350935) (lf 4094042157))) (node (node (lf 139273) (lf 34638307680279) (lf 123709890961569) (lf 3539287)) (node (lf 18925174811) (lf 1135011022429847708) (lf 130307497500845) (lf 1179664)) (node (lf 1026919682631073957) (lf 6510223377) (lf 136904768684216) (lf 117661971955796)) (node (lf 7449468967) (lf 14967087323) (lf 3522845) (lf 7449468967))) (node (node (lf 13892706439) (lf 855785096552530070) (lf 130307766132933) (lf 3539301)) (node (lf 103914386186389) (lf 4228358193) (lf 140203773452495) (lf 125354795368476)) (node (lf 127005875298439) (lf 14295916691) (lf 68727731888189) (lf 126458870415456)) (node (lf 3288670225) (lf 1567320846287667228) (lf 3244331) (lf 3288670225))) (node (node (lf 14161240211) (lf 8254873627) (lf 127008828350631) (lf 3539313)) (node (lf 14966595735) (lf 117661570228358) (lf 1657386792527724592) (lf 138549740404776)) (node (lf 128105521225897) (lf 119311307415701) (lf 2089087) (lf 139654083887216)) (node (lf 1466419) (lf 139103053652125) (lf 3473719) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 103916265447603) (lf 14967038159) (lf 3293521)) (node (lf 118209782145171) (lf 68723570810909) (lf 68727060930661) (lf 3506557)) (node (lf 55528894341157) (lf 14027448519) (lf 137454121795762) (lf 136351656640566)) (node (lf 11879686309) (lf 999917878962176150) (lf 3514795) (lf 11879686309))) (node (node (lf 92918464454789) (lf 1396149973036711958) (lf 1013431976714764448) (lf 3375457)) (node (lf 102814874558611) (lf 8523341883) (lf 1135037413527748780) (lf 125353990062096)) (node (lf 56628003282983) (lf 132506252353743) (lf 8523833403) (lf 131955623329876)) (node (lf 16040468655) (lf 14967070931) (lf 3227943) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 101717107974313) (lf 1044961022799544484) (lf 3457383)) (node (lf 121508719730843) (lf 21475344432) (lf 1080995317645164718) (lf 138548935098396)) (node (lf 1384489) (lf 981902380739747986) (lf 1711436586065559612) (lf 139653010145376)) (node (lf 91882494582086001678942224) (lf 139103053766869) (lf 3178801) (lf 91882494582086001678942224))) (node (node (lf 5704491029) (lf 12819325083) (lf 1044962122311188646) (lf 3506547)) (node (lf 14966546583) (lf 22012362760) (lf 132507057856721) (lf 116560312827956)) (node (lf 8560081976655523119240) (lf 990909030104334484) (lf 1720444884832075870) (lf 8560081976655523119240)) (node (lf 1378133375436881971) (lf 1826911) (lf 3211583) (lf 1378133375436881971))))) (node (node (node (node (lf 9798992004) (lf 12282388627) (lf 15101321435) (lf 3440961)) (node (lf 117110136283283) (lf 1548349) (lf 128108608659625) (lf 3449251)) (node (lf 999903581619568790) (lf 1794253) (lf 1085498367919390896) (lf 131953475846196)) (node (lf 163831125229612) (lf 22951944214) (lf 140204578693311) (lf 163831125229612))) (node (node (lf 13355835527) (lf 846777897163571364) (lf 193520556818524) (lf 3490133)) (node (lf 963870385950048390) (lf 103915996946589) (lf 132507057823949) (lf 3441023)) (node (lf 99517145063557) (lf 16040714439) (lf 3080313) (lf 1835104)) (node (lf 15906218149) (lf 136903762043093) (lf 3408153) (lf 15906218149))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 15436906723) (lf 3514795)) (node (lf 1286173) (lf 12819325111) (lf 1648386740367253550) (lf 92369446043676)) (node (lf 100617059377319) (lf 132505178579089) (lf 17114816731) (lf 125358687682646)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3408169) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 136351858475176) (lf 196819964190758) (lf 3342703)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 62129856946225) (lf 116559507521576)) (node (lf 1333088032240467976) (lf 186923151433748) (lf 139105067049149) (lf 139653278580836)) (node (lf 132503030833321) (lf 123709890928797) (lf 3391797) (lf 132503030833321)))) (node (node (node (lf 10000375941) (lf 33538661834773) (lf 140202833862863) (lf 3547567)) (node (lf 117110136283269) (lf 68723570860085) (lf 136905372803301) (lf 3187075)) (node (lf 10805813393) (lf 14832771277) (lf 24831279154) (lf 1490998)) (node (lf 12483674284) (lf 119311441748167) (lf 140204511576254) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 846777897163456660) (lf 123710025212065) (lf 3424599)) (node (lf 18790662152) (lf 851282596235411612) (lf 132507057627309) (lf 92368640737296)) (node (lf 125906229502117) (lf 16040714383) (lf 16712007864) (lf 2031736)) (node (lf 4228259887) (lf 136354006221012) (lf 3522841) (lf 4228259887))) (node (node (lf 113809185431687) (lf 100617327796375) (lf 23891583012) (lf 3424613)) (node (lf 88521223397525) (lf 140200551833775) (lf 140203907735759) (lf 116558702215196)) (node (lf 127004935774343) (lf 1080978823360118928) (lf 2072701) (lf 138552827412566)) (node (lf 3288719401) (lf 68725987057693) (lf 3522857) (lf 3288719401))) (node (node (lf 10403111059) (lf 8254890043) (lf 131407277777095) (lf 3457393)) (node (lf 10805797015) (lf 118211393151111) (lf 1657386792662171696) (lf 126455112319016)) (node (lf 101716705222823) (lf 117112149942421) (lf 139104999932092) (lf 139653412798566)) (node (lf 1080961229026328744) (lf 139103053717709) (lf 3522869) (lf 1080961229026328744)))) (node (node (node (lf 13221666949) (lf 1387141674136125460) (lf 14967070935) (lf 3457353)) (node (lf 5838921751) (lf 8389107757) (lf 1080992019110461608) (lf 3391869)) (node (lf 123156108116112) (lf 13758931085) (lf 1859795) (lf 125356540198966)) (node (lf 7315267629) (lf 118211661586583) (lf 3416479) (lf 7315267629))) (node (node (lf 2751602697) (lf 30239992635415) (lf 123709622460577) (lf 3293533)) (node (lf 10537361555) (lf 1135011022027194524) (lf 139104127393965) (lf 116557896908816)) (node (lf 1026915284316102788) (lf 7583965201) (lf 2056315) (lf 123159530176596)) (node (lf 7449600047) (lf 14832853203) (lf 3178789) (lf 7449600047))) (node (node (lf 13892968591) (lf 828762948696850582) (lf 130307766132901) (lf 3359079)) (node (lf 121506572230805) (lf 175926021685296) (lf 140203773452463) (lf 126454307012636)) (node (lf 819750800968704134) (lf 14698602707) (lf 68726792364093) (lf 131956428636256)) (node (lf 7583703081) (lf 123709890978005) (lf 3260715) (lf 7583703081))) (node (node (lf 7748434236364146507923) (lf 12819341499) (lf 131407143297191) (lf 3359091)) (node (lf 14966595727) (lf 126457663250566) (lf 132507192107241) (lf 139649252048936)) (node (lf 128105521160329) (lf 990910679573217476) (lf 69827243663455) (lf 138555109113976)) (node (lf 3691421747) (lf 8265136760400524181660) (lf 3506487) (lf 3691421747)))) (node (node (node (lf 11208302727) (lf 101716973740197) (lf 17114587351) (lf 3375445)) (node (lf 12282159239) (lf 95509714816837451367415836) (lf 68727060930605) (lf 3539325)) (node (lf 1315106069726691365) (lf 14966989007) (lf 2039929) (lf 138550679928886)) (node (lf 12685025453) (lf 972895731106496662) (lf 3547567) (lf 12685025453))) (node (node (lf 147337511043085) (lf 1396146124410372118) (lf 1013431976714698912) (lf 3408225)) (node (lf 120407060603027) (lf 4228309039) (lf 1957999) (lf 126453501706256)) (node (lf 56628540153895) (lf 123709085573265) (lf 1702429936701104186) (lf 136353669906516)) (node (lf 12819226791) (lf 16846151899) (lf 3260711) (lf 12819226791))) (node (node (lf 7674566190327676371080) (lf 136901614297269) (lf 1062975421309026468) (lf 3506535)) (node (lf 103914654638229) (lf 21475328048) (lf 1144046262788145326) (lf 139648446742556)) (node (lf 26940786663461) (lf 1744981) (lf 14020088513050138345532) (lf 126459138850916)) (node (lf 97318524493969) (lf 121510733455517) (lf 3195187) (lf 97318524493969))) (node (node (lf 5704687637) (lf 16845889723) (lf 1071984270166769830) (lf 3252619)) (node (lf 12819062927) (lf 2686984) (lf 132507057856689) (lf 117659824472116)) (node (lf 8560118005452542083208) (lf 990910679573102740) (lf 1720444884832075838) (lf 8560118005452542083208)) (node (lf 12282405043) (lf 69825498701911) (lf 3277119) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19023bec3f30db5 0x1e062d4877f8d0e 0x22409682a7045d 0x1e160ff82548f07) (w 0x2243c3c127045d 0x1e2e29c85808f13 0x1e360d181a501c5 0x19442cd862506c1)) (q (w 0x19323c7c49d08a2 0x1e4e33587918d32 0xe223cac4f508a2 0x1e5e2d285a10c56) (w 0x1fc10b4799815e 0x106c1cd479b83ee 0x1e7e351862a8f3b 0x197423447a18c22))) (q (q (w 0xe243d1c6310b36 0x17c23d3c13f0f4b 0x1eae2d287a98d46 0x1fc0fb80ab047a) (w 0x1ebe34c86968f5b 0x109c2ac87b18c7e 0x1ed628c847a8f67 0x15fa3dbc0970155)) (q (w 0x13c03047b98982 0x162a025c30b0096 0x5c17547bb8a26 0x15ac1bb8379094a) (w 0x16923dec3530a86 0x143411e47bf8f3e 0x1a9c2fb87c18b02 0x18bc31985990b3a)))) (q (q (q (w 0x1f16203830a8f87 0x21400347c78822 0x15ac28983788f93 0x1f362a0856a8f97) (w 0x1a543e7c6a30d41 0xa4c03d82168fa3 0x16fe33285be8fa7 0x1cf43a084a50e71)) (q (w 0x1a8435186808fab 0x1a8c30f47d78a4a 0x1a1c2d947d98c56 0x1a6430245b38bd2) (w 0x1f762a0856e8fb7 0x1a843efc6a30c79 0x1f8e3ec83648fc3 0x19de2d086770a1d))) (q (q (w 0x17a23f2c2d3031d 0x1a442e945e98d0e 0x197433886308fcf 0x1fae16882588fd3) (w 0x18823f6c2d104a9 0x1fc631f87ef8d32 0x19123efc7df0c55 0x1fd630587f38c8e)) (q (w 0x1f6c2f347f78852 0x2d613a80b48ff3 0xe7213ac6870c45 0x15042b647fb881a) (w 0x1ffe16085808ffb 0x1a52400c6a30c05 0x1ea430148038d46 0x201e16e823b100b))))) (q (q (q (q (w 0x8ea404c123031d 0x7dc10c480b8be2 0xf2424d8570901b 0x20462528572901f) (w 0x1914292859d0d15 0x205610182289027 0x21c0034817810e 0x206e091822e9033)) (q (w 0x16560c385950bb5 0x176e2f386990d05 0xb7240ec2ab0add 0xfcc1bc481f8572) (w 0xf7c1f8830a9043 0x209634c85e69047 0xfd4413c4ab0ae5 0x20ae32385ec9053))) (q (q (w 0x19c4312482d8c4e 0x113c1b2882f8ca2 0x1fc63f8842a9063 0x962419c2ab0451) (w 0xb240c74835828e 0x200640086a08593 0x1fe416f483785ba 0x1fc63f883689073)) (q (w 0xd9241dc6470c4d 0x98c297483d905a 0x210624d8572907f 0x210e30386870d09) (w 0x211e16e88458a46 0xd94424c7ef0d05 0x1a8c32b484b8a4a 0x95a427c64b109b)))) (q (q (q (w 0x150c1e348518a36 0x21561f4843890a7 0x61a42bc3e10615 0xfb440e45d98bb2) (w 0x216e046822890b3 0xf1a42ec3130615 0x148242fc35b017e 0x79c28548499092)) (q (w 0x20043dc4861895a 0x21962cb85f290c7 0xb62419c1ff1065 0x17a434d4805900a) (w 0x1574433c2170bd3 0x21a603d83cf053a 0x1572435c6870d35 0x23c40c486d8bd2))) (q (q (w 0x75c41c821a9033 0x116c3a348398236 0x21c60e682de90df 0x1ce2335c66b09e9) (w 0xff43ff487388b6 0x8ec04a850d073a 0x16842f886a10482 0x21d616082dd0c06)) (q (w 0xb6243bc2c10475 0x201411d48798c06 0x1f6c34b487b8582 0x171a43fc2d910fb) (w 0x220e2f388818d32 0x22162e486870c0d 0xf04211488785be 0x108e0858103064a)))))) (q (q (q (q (q (w 0x61c2d1868f0ba1 0x152c28e403f807e 0xf3c43682148b47 0x924086486d853a) (w 0x222e03480069113 0xe0a446c24504c9 0x8ec2fb859d0c66 0x18ba447c2c107fe)) (q (w 0xe0c353862f8d0e 0x223c28687ff1123 0x1a1c30a488f87fe 0x225618086411127) (w 0x15042c548978852 0x11740d384ba9133 0xaa40c7489b88b2 0x16843158382913b))) (q (q (w 0x46c0b285c5113f 0x228e34385c89143 0x8a444ec2a31139 0x229e3d8855c914b) (w 0x226a404c8090455 0x26400348a985ce 0x22b60fb82149157 0xe0a457c1ff0455)) (q (w 0x1a6430948b187fe 0x168440548b38c42 0xb04403480b8c22 0x2ec1f083c6900f) (w 0x22de100818e916b 0x8ea45cc4b108b5 0xab40c748bb83ee 0xfd442b42a5854a)))) (q (q (q (w 0x22f608d844e90af 0xd8245fc20300ed 0x230e2cb88c18c42 0xb1c462c1a3031d) (w 0x7fc3c2822b0452 0x23260418006918f 0x152c465c2050a39 0x233e3238632919b)) (q (w 0x87c44645f78bee 0x20560418814911b 0x109a468c205031d 0x234e31585a10c7a) (w 0x235e1e588d58706 0x63a46cc5430a39 0x150c2a2830b096e 0x215c15285730ade))) (q (q (w 0x23761d6852c91b7 0x10aa46fc3330851 0x238e2ac88e18f62 0xb62472c6950ab9) (w 0x1e6a3fac4270fea 0x127438d48e7852a 0xe441d648e98e2e 0x11cc21288eb8a5a)) (q (w 0x21fc2ae48ed86be 0x1c1c478c29511df 0x1fe416c48f38796 0x7dc14a88f5842e) (w 0x10aa47bc70300fe 0x23ee31f88f98666 0x23da47ec6970b2e 0x156424d849d08b6))))) (q (q (q (q (w 0x1be247bc3cb11fa 0x23c61e588f711e2 0x140c18e84af0615 0x23c447948fd8a12) (w 0x98c0b6816f11fa 0x6fc2978157031e 0x14dc2a385490572 0xb4476858b0b22)) (q (w 0x23b623a847708e6 0x1642453c8a7084d 0xd7c212824911d6 0x14240d0850091d7) (w 0x23b4475852e91e3 0x162a475c47708e6 0xe4429648ed8722 0x14b247fc59111e7))) (q (q (w 0x12744394901874e 0x14dc34b855b0936 0x107c302858b0b2e 0x240437e829505b2) (w 0x9240ab826302da 0x14bc47f82b9037e 0x12744374903805a 0x165c34b855b0936)) (q (w 0x1bfc14a82d90c0a 0x9240ab826302da 0x164429b82b9037e 0x14bc17a83250b16) (w 0x23a2437c02d1206 0x156c24d845b1176 0x16842cb85f10d2e 0xa5416c86030c0a)))) (q (q (q (w 0x1b2402280609207 0xb6401a82990d62 0x16842d28603015e 0x1be404b82410be2) (w 0x5bc0b889059206 0x63c0ab826302da 0x152415c81bf0492 0xc942c585910a6e)) (q (w 0x4e417a8329063a 0x21bc1c084e3005a 0x43c032486f8a5e 0x11dc23a886e920f) (w 0x23c425e486f88e6 0x240c38349098a02 0x98c0b6816f11fa 0x14dc2a3818f0a5e))) (q (q (w 0x240e01681570272 0xbd2485c8fd031d 0x240c2c5890d864a 0xb415c81bf0596) (w 0x5bc0ab49038702 0x24342c8490f8372 0xe0401689031223 0x2444124852e9207)) (q (w 0x11cc01683811206 0x23ac437847508ee 0x15240b7890a9207 0x1cf42c581570a8e) (w 0x24041c881bf0492 0x63a485c02d11fe 0x162c0dc89138a92 0xc74192850911e2))))))) (q (q (q (q (q (q (w 0x14b4485874b05ea 0x23ac43789030a5e 0x21be23b8473005a 0xb7c475c87d0ab5) (w 0x97c37f8903852a 0x7340b7849b02ae 0x21ea485c5090a02 0x1bfc48ac1f7052a)) (q (w 0x4e4389815704c6 0xa544438168922f 0x1ba437f803903ae 0x1d2c48b814d04be) (w 0x221e29c81391216 0x1734485c1d702d1 0xccc18086190b3a 0x1d2c48cc039122f))) (q (q (w 0x52448dc5090dd2 0xbd418e88870372 0x11dc01681390ea2 0xe444b488788e6) (w 0x17dc11f491d8666 0x25c0fb83890bef 0x247648e86e2923f 0xc74284888f0e35)) (q (w 0x223c48e492185ea 0x4e40ab81b91242 0x10a248ec3ff005a 0x19142be855b09ca) (w 0x165c2ce86a10d2e 0x180c302860b0b42 0x127c2ad49238a72 0x227c31e449f852a)))) (q (q (q (w 0x249e19989258852 0x43c366492987fe 0x23c40c7492b8d6a 0x24b608780b90d82) (w 0x1b6414a88710a11 0xcd41e7892d0d92 0x180c31e8429084e 0xc74192810d113e)) (q (w 0xca4212842305ea 0x93412f892905ea 0xffc48e81530492 0x11cc23b8887005a) (w 0x15843d785a6925f 0x1ec1e782990162 0x2e412f86df0e1a 0x6e40c7849b02ae))) (q (q (w 0x24c628488f10a02 0x2222499c6470c31 0x24c40dc8157049a 0xe448b87750a12) (w 0xbd4194831d064a 0xb409c892f0dee 0x1dd2444c47308ee 0xc7428489219242)) (q (w 0x139c2ad492f85ea 0x1a8434b857d1263 0x18f431f85a10b2e 0xccc491842905be) (w 0x14e444786f9052a 0x241c36f488f87fe 0x2ac01a807b0d8a 0x17c42d085a5015e))))) (q (q (q (q (w 0xbd411f8329063a 0x1c84386809703ee 0x5bc0b8892f111e 0x221c444814d04c6) (w 0x11cc23b802d0272 0x1c4448a86fc910f 0x222609c814d04c6 0x147414c81f510f5)) (q (w 0x43408783c50d9e 0xc44185834d0216 0x6fc0dc85090a06 0x10940ab87110382) (w 0x43c083488f8272 0xc44185834d078a 0x245621285090a06 0x85408c811b10e5))) (q (q (w 0x126c30285970bce 0x21ce14a890305be 0x6a4058807901d5 0x165c0c785a7008a) (w 0x1a5c2a583c50772 0x126c188855b0616 0x75428485030d6e 0x21a43678873039a)) (q (w 0x167c2d74869852a 0x1a7c439c0b10b5f 0x126c367855b00f6 0xa5429c8503122a) (w 0x2c41088162922b 0x181c2cc85a90b92 0x21a448a81cd05be 0x97c28e86fd052a)))) (q (q (q (w 0x223c0a98249048a 0xb409c89170e7a 0x14e423a847708e6 0x1d0c44486e70072) (w 0x24041c78391072a 0x11cc296888705da 0x221e20b839c90d3 0xc02434c86f10d1)) (q (w 0x25405748898072 0x11cc434852e911f 0x1274281870690d3 0x1f436449158936) (w 0x18fc198842a9247 0x1a5c38385970a12 0xb0447bc55911ee 0x1be438689150a72))) (q (q (w 0x14bc131816d02de 0xf2c23a847708e6 0x126c47b4915829a 0x5b40b7845b0582) (w 0x1c3438185390a5e 0x11d423b84730df2 0x23de48a814d0796 0xda413ac2750d35)) (q (w 0x116c24d8559122b 0x16743138362925f 0xa543cd86278bda 0x20fc47b807f0796) (w 0x24542ae493588e6 0x14e449bc295122b 0x5341e589350e42 0x11cc41f88f700fe)))))) (q (q (q (q (q (w 0x46c497876691ef 0x85c10d850d0232 0x24d61e582950c4e 0x22ce1b488b305f5) (w 0x165c49cc5a70161 0x11cc49a86f69277 0x1fc43788f708ea 0x1f64458493590d2)) (q (w 0x2204310493d86c6 0x63a440c36902ce 0xc44254830b0a96 0xd8a49fc5090a06) (w 0xf2c49b49418c42 0x24d429c886900fe 0xbe41988500926b 0x156424d849d0de2))) (q (q (w 0x165c2cc86130d36 0x1bb41b486210c46 0x1da311c119125e 0x25162a68943878a) (w 0x55c28e8007031a 0x97c10f82250262 0x251400349478dc2 0x87c11281310a3a)) (q (w 0x153c0ab8265031a 0x172c0b1421f8a5e 0x16ac49f859b039a 0x147448b80b10e0e) (w 0x87c0a9824504be 0xe5417689470072 0x14b429783ad071e 0xb409c8425125e)))) (q (q (q (w 0x153c23a847708e6 0x21a447b83cb06be 0x24be29c893510de 0x1b8449fc0391101) (w 0xc4425e494584be 0x1d8225ec5030a12 0x1bc24a3c6ed1232 0x12f44a3878f127e)) (q (w 0x25140ab81890372 0xb409c892f0a5e 0xf2c2a7847708e6 0x24d4437886911ee) (w 0x142419888b28f1f 0x55c0dc89170eea 0x1c3401c852f04be 0xb409c878f0dee))) (q (q (w 0x23dc1e5847708e6 0x1e3e49a886f10d2 0x1bdc497c0390161 0x251601c8938927f) (w 0x251c0c481b90979 0x4e4381825f02ae 0x24fc29c86228e07 0x18842cb85a7128a)) (q (w 0x11dc239878f06d2 0x21a447b83cb08ea 0x1274471462390de 0x6e425e86f10666) (w 0x97c29c81570312 0x1e3e2a786e10dee 0xbfc471c8c30c25 0x153c381878f0072))))) (q (q (q (q (w 0x62c2a647038796 0x23061e588c08f1f 0x12ec49fc3310a11 0x116c22e831505f6) (w 0x55c10f81890372 0x41a10fc54f005a 0x63c08789498172 0xcc419a88f10d62)) (q (w 0x1b2448b842b0e0e 0x87c0a9825f0492 0x1f41e581390072 0x165c31f86130c46) (w 0xe3c1c883951182 0x10941af852d075a 0x21a447b89350e06 0x11cc23b847510de))) (q (q (w 0x2a4120494b805a 0x97c371821f0582 0x184c4a586e10dee 0xe5446085970be6) (w 0x109429683ad071e 0x188c1af84750272 0x21a447b89350e06 0xb4239847710de)) (q (w 0x235a10fc4730a5e 0xc3417445f387fe 0xd5c2d146238032 0x21be00c81328e07) (w 0x24da460c03905fd 0x165433348f780fe 0x24de1e58360926b 0xb724a5c0950155)))) (q (q (q (w 0x234412a494d839a 0x185417c48d182a6 0x10ac2ccc6410b32 0x253e03c83688c83) (w 0x17224a8c1ff044d 0x173a2e4c42b0efe 0x167c2fc45cf8b3e 0x225644a842a8eff)) (q (w 0x1e244a9c203000d 0x5240c749558452 0x2566199830092af 0x1fc406495b8072) (w 0x17be2cf85ee901b 0xba24aec12f12a1 0x97c457495f862a 0xcd42e4816292c3))) (q (q (w 0xe448b86c103aa 0x245e19a88948b93 0x1fc49d807f1281 0x189e313821692c7) (w 0x23dc14a807f0a1a 0x18fa4b2c3cb11ef 0xccc21589679186 0x25ae19982f892d3)) (q (w 0x1fc22eac5d5030d 0xa840c7496d8666 0x98c4aa896f854e 0x8a4093895292ab) (w 0x9ec4044953845e 0xe437848098a2a 0x19c433749718666 0x19024b9c6430cdf)))))))) (q (q (q (q (q (q (q (w 0x1fc3f849758666 0x23b429649778e16 0x24fc3b948ed8a82 0x5bc476897512ee) (w 0x9240df8157107e 0x24fe016852f11fe 0x63c0ab85451195 0x142447881b902de)) (q (w 0x19043ba833112ef 0x14b4297838f12ea 0x1906016893f0ef6 0xaac40e85150459) (w 0x1fc08c870d127f 0x1734058816700f2 0x18642cd859d0b56 0x1bdc01c82ff0c2e))) (q (q (w 0x1dec36f88db0292 0x16761e683c90272 0x151c20c80bb078d 0x12f447e83570c33) (w 0x12f44b58772897b 0x5bc38581f71016 0x1c7c36e8157107e 0x23b415c81bf0492)) (q (w 0x4e42ce852f11fe 0xbb423b8473005a 0x11cc32083cd0792 0x116a25ec47508ee) (w 0x5b4185818f096a 0x162c0ab85470a92 0x23fc1c881bf0492 0x1676016852d0a5e)))) (q (q (q (w 0x11d423b84730ef6 0xf343f8464185da 0xf344b687749017 0x116c36f807f094a) (w 0x20fc0b688db0e1a 0x1dd24bcc52f0292 0x4e422d84a51232 0x179c34c85a692f7)) (q (w 0x1294311845892fb 0x25ec48c877512ee 0x23b41c789790dee 0x12f4320852d0a5e) (w 0x11dc239802d0272 0x12f6176835f08ea 0x15cc11081a30265 0x116400c82e90626))) (q (q (w 0x19060b6888c8c47 0xf2418780610b91 0x184a2e4c5730a06 0x2304228888d8f22) (w 0x172424d84ab0ec2 0x46409b800b0022 0x12c431145c99232 0x76c19c87948c47)) (q (w 0x1842e486af0de2 0x251c0e081b90016 0xc6c188818f026e 0x126c25b84ab0aca) (w 0xce62a281190272 0x1b6401c807d1101 0xc3c28089750de2 0x4d2280c3c910ae))))) (q (q (q (q (w 0x14042b982210346 0x150c18586230672 0xd7c09c86410a3a 0xe3c297816d0232) (w 0x11d423b84730a5a 0x1664214413585da 0x186c2e781668673 0x18841b245019182)) (q (w 0x169c2e4c5970b33 0x190603f86238162 0x171a3cac93305f1 0x8a2440c4510f22) (w 0xf344ba4979802a 0x184a4bfc6c712f7 0x260617c807f0b92 0x14024c1c1a30451))) (q (q (w 0x21942cc45018072 0x1666160807f1176 0x219621583c90add 0x187c1b249858a2a) (w 0xf3419887f0930f 0x14bc365838f12ee 0x166438d88db0a5a 0x524016813900fe)) (q (w 0xbb410f84bd029a 0x2626239847708ea 0xcc41e6807d0fe1 0x236c1c789770d92) (w 0x2624383852d0a5e 0x11d423b8473005a 0x11cc41f814905da 0x262e4bd86ca9313)))) (q (q (q (w 0x16ac4c6c6710c2d 0x166c30b8958931f 0x248a4c8c5ab12b3 0x2644058492380fe) (w 0x82603982089323 0xce24c7c98f0161 0x14343ff43398666 0x17c4350899390ee)) (q (w 0x17c6214863d0b42 0xc2a19cc3fd0671 0x202c3644995882e 0x262c19989230b32) (w 0x5244c4883f11b6 0xbb42398139029a 0x1aba2ccc21f097a 0x2540ed810b021e))) (q (q (w 0xb040fb87ad100e 0x76c0fa88068d93 0x43c06786af045a 0x3b2067c10b021a) (w 0x224357810f0082 0x26c43a800703b6 0xaac0678395072e 0x33e48c86c90dc2)) (q (w 0x33a364c9190dc5 0x165c4a040cf90ae 0x24644bf47ad8c7e 0x21d612f89509017) (w 0x202c0a982ed11b5 0x2e414249418272 0x33a4c4c18f12ff 0x7040df85f107fa)))))) (q (q (q (q (q (w 0x202c4a081570d92 0xccc176802d0272 0x166409a821f097a 0x17c601c8990819f) (w 0x116a364c25f0f09 0x167c324480b8966 0x21dc14385f9130a 0x14742cfc1f510f6)) (q (w 0x15ca2fcc30b0a86 0x25dc18788fd033e 0x14024a0c4b7005a 0x1bc438389470236) (w 0xc2c0c788b91282 0x91428e85430a8a 0x11cc297813904be 0x54c176847508ee))) (q (q (w 0x26161c7852c8a03 0x22ca280c4730a02 0x167c36588b380fa 0xe42cf86e29317) (w 0x15bc1e488571316 0x150c28e8265043a 0x140c19884ab0616 0x11dc09c872d12ee)) (q (w 0xb40ab81b905da 0x166406785010a5e 0x11d410f84bd026a 0x14342c040cf88e6) (w 0x2ba10ec877026b 0x33a25ec2410f56 0x169a067c473130a 0x185c46045018fde)))) (q (q (q (w 0x246437a45998b36 0x87c06787308b37 0x16842d280ae819f 0x172a2cfc3870c56) (w 0x1eae2d586178ce2 0x25c3db87bf070d 0x18842cb8944930b 0xf34213498b86ca)) (q (w 0x17de2fb83869323 0x164a4cbc09703ee 0x187c1b0499985a2 0x266e1c3862b0b42) (w 0x1404055499d812e 0x25540ab499f86c6 0x268648c86f692ab 0xc2a4d1c7e31161))) (q (q (w 0x1a1c2d449a58176 0x2ac4d3c6070b53 0xffc46988b09353 0x26ae2a0858c91a7) (w 0x23723edc7db0c41 0x10941af80cf08e6 0xc74176891a819f 0x12ac19885f891bb)) (q (w 0x246439e85090a06 0xe3c3a186e70e22 0x4e446e82f51202 0x33c23a8477005a) (w 0x26822fcc4730a5a 0x246e1c08139123a 0xbd418e85091242 0x54c4d585f90702))))) (q (q (q (q (w 0x4e40df81b90292 0x17e62398477005a 0x9e448ec1a9055d 0xdac2b7856b054a) (w 0xaf449a49218a3a 0x15f42c081b7098a 0xcd449686d8926b 0x18f4058842900f6)) (q (w 0x24d435085a10b4a 0x14dc2a2818f0322 0xe4085810d1242 0x1dd438386f107fe) (w 0xca418e83250a12 0x109423183ad05ea 0x97c1c0852d08ea 0x9244d58245049a))) (q (q (w 0x14bc01685f902ae 0x2682496c47708e6 0x4e449689a19252 0x17e40ab82491356) (w 0x11dc239852f005a 0x26ac09c89a0925b 0xb42fc81570492 0x268623b84730a5e)) (q (w 0x202c4a383ff1141 0x7bc3ba8707033a 0x248408648a1839a 0x2284490c9770a26) (w 0x26ac122824d0272 0xb7a450c1570492 0x18ac14385a10c06 0x144c1b588b10ade)))) (q (q (q (w 0x228437b86f112ee 0xbd4194831d064a 0x26ac1c08425075a 0x73401681570492) (w 0x55c12f852d08ea 0x11cc297802d0bf2 0x22864d0892d08ee 0x1424496c31d05e9)) (q (w 0x22641ff8774928f 0x1c1c17a8325123e 0x25de1c089470e36 0x24a439089970e19) (w 0xe0417a83251132 0x534131816f12ee 0x11dc01681391142 0x1b3a450c4730a5e))) (q (q (w 0x236c3a1887b0526 0xbb447688db83ee 0x109438883ad0dfa 0x14b42fc84770272) (w 0x14bc131814d019e 0x241c368492988e6 0x21ec0ed82930d72 0x7dc44c8751100e)) (q (w 0x1bfc194831d064a 0x24a41d382f50e26 0x228423b802d0272 0x5bc131814d0a5a) (w 0x201e239852f02e2 0x1bf243dc9470e95 0x2404476871111b6 0x5bc403887b05da))))))) (q (q (q (q (q (q (w 0xb409c814d04c6 0x11cc29780cf08ee 0x63a403c8a10bf2 0x150c2a2830b1282) (w 0xe3c48c851d0e7a 0x109437383ad05da 0x11d423b84730272 0xe3e0168157048a)) (q (w 0xc9448c89210e95 0x1ba417a8329063a 0x924122838f074e 0x201c0ab825f049a) (w 0xb409c85f91142 0x14b4067847508ee 0x1c8a1c7c4730a5e 0x18ac45845f9819e))) (q (q (w 0xfbc1ee830a900f 0x22861a8839c90f7 0x18d2403c5a1100d 0x236e458807b10e6) (w 0x234a483c9970ea1 0x184446049198792 0x22c431585a11243 0x55c0ff88a49253)) (q (w 0xdf40068006914b 0x8ac0c1851b0406 0x20644a98123033e 0x49c1aa80069283) (w 0x22dc40c822b0a3a 0xc244aa83f91282 0x20241d382f5060a 0x52413189530a66)))) (q (q (q (w 0x206423a8473029a 0x16442a648b7805a 0x254e173845c9283 0xe1a48dc91b0ee5) (w 0xe405749558c56 0x25542d085a512ef 0x11cc48045a1812e 0x23744a3891a9343)) (q (w 0x11cc09c88690b22 0xc941c780cf08ee 0x1a434c02d05ea 0x22dc43448dd8032) (w 0x6e40df8425071e 0x2ba434c9a102a6 0x22140b1491b934e 0x251e12f852e82c7))) (q (q (w 0x109445b886902ae 0x21a61c78473005a 0x22de0d4827b0569 0x268629c82c111dd) (w 0x33e06788690e45 0x59a434c2950ab5 0x201445d49ad8236 0x61c3f38638900b)) (q (w 0x26be02280628fcf 0x85c4d8c50d0ab9 0x165e2cb85e70d2e 0x179e1e7842b0c7e) (w 0x85a34bc2951009 0x201605585ad1056 0x10a2415c9970e9d 0xdfa4d9c3890fbe))))) (q (q (q (q (w 0x201c2d249b585ce 0x1ba41ff86f6936f 0xd54103851c9373 0x21405b80769377) (w 0x166e130859a937b 0x1d3c09c89970e3d 0x43c46d86dc937f 0x142447881ed0216)) (q (w 0x16443b980390ef6 0x924126859b0dea 0x1d3c4df826102a6 0xbb410f852f0e16) (w 0x4e4192831d0652 0x33c1c7847708e6 0x87e48082f4819f 0x109c03c88730c91))) (q (q (w 0x17e4067821e871f 0x26ca067c02d08e6 0x1a8c308459b8666 0x21ce35185c48bf3) (w 0x189e14e80810c4d 0x143a46dc49d0ab1 0x1a5433e855d041e 0x18ac31986a30c8e)) (q (w 0xf2c29c88b1127a 0xa0c140851c841f 0xe661cc890c8c67 0x191c19a86450855) (w 0x19160ea82df0c16 0xe1a158c2790561 0x75416f490d812a 0x26fe0d182b4927b)))) (q (q (q (w 0xace159818b056d 0x244215bc5390ffd 0x55c0df88ff91fe 0x1a5c37f4911805a) (w 0x24143894697920a 0xca42c882b90d2e 0x1a5e17a8325063a 0x1a5c385882b0e3d)) (q (w 0x151c2a0891311fa 0x1a5e01681390a6e 0x5b434b84130b15 0x244441f814902e2) (w 0x11dc2398475121e 0x247c38046ff805a 0xff437f87150e8a 0x243c09c86970b16))) (q (q (w 0x5c40a4883f005a 0x11dc067891102da 0x156a0b6c47308ea 0x7dc03f829510ce) (w 0x1cdc3ad8753093a 0xea43ab87150e02 0x244c2ce852d11fa 0x107c2c585370a8e)) (q (w 0x5b417688ed1202 0x243c488883f0292 0x11dc23a8473005a 0x92447f416d819e) (w 0x11dc239802d02da 0x241a0b6c4730a5e 0x242a0b8c52d0752 0x142435187750b8a)))))) (q (q (q (q (q (w 0xbd404b831d12aa 0x6e401c83a90ea2 0x20fc0ab86f70a5a 0x1d7439081710e1a) (w 0x33c0b68139005a 0x18820abc47308ee 0x19043a141719276 0x2c223ac6f70072)) (q (w 0x5a42e586710b56 0x14b41d584748b3b 0x55c0a689470e1a 0x33c239816d0eba) (w 0x41c19489a482af 0xd920b6c7c70216 0x1934225447580fe 0x1f44c245cb8d32))) (q (q (w 0x19364d482de8c83 0xdea34bc0390159 0xa6416f46ff86a2 0x219e1e886269057) (w 0x2452351c6a30c95 0xa7404088ed87a2 0x1424188850291fb 0x24161d3853291ff)) (q (w 0x5a22cec0390b39 0x1f436549078072 0x243e1e883629217 0xea4298491180fa) (w 0x247e19b8300922b 0x15f249dc05100c9 0x1a8c35049558982 0x26a634386a68d43)))) (q (q (q (w 0x14ba4e0c3ab0a61 0x111423e49c38912 0x11407649c5890a 0x272626b818e938f) (w 0x156c4e5c86b0c9d 0x9dc15a445188a2 0x273600a808912a2 0x25e60ff897910e9)) (q (w 0x273e1ab84030735 0x274604e8359073d 0x163a4e9c09d000d 0x200c32b49d58826) (w 0x11ac3f483869007 0x276634c865893af 0x95a401c80308c9 0x1a4edc02b005a))) (q (q (w 0x8a44a88069002a 0xc9c26f49dd83fe 0x278644682fe93bf 0x11ea4f1c7a105fd) (w 0x1a1c33649e5888a 0x119c32d84ef13cf 0xd8c3ec838693d3 0x1e8e3d1838686c7)) (q (w 0x193a13ac2750abd 0x20bc225455f8d0e 0x1f664d4865a8c9f 0x1972417c6310705) (w 0x2764310465d8ce2 0x26a620684408c43 0x276619e84090881 0x195a4f5c3eb0885))))) (q (q (q (q (w 0x12742ad487390e6 0x27be25f858a93db 0x95a228c49d08a1 0x95a4f8c39f08e6) (w 0x19424f9c139012a 0x121429946518ce2 0x8a413b89be8ce3 0x279c30a49bf8456)) (q (w 0xcdc18184f50c2b 0x1440e549e7806e 0x15bc28a822893eb 0xd841b283c900f2) (w 0x27e60a9825293ef 0x1574342c86b0d09 0x27ee29c886b8a42 0x22824fec79f0d01))) (q (q (w 0x12942b648a1874a 0x1cf4260873a93ff 0x18ae351862a9403 0x11f2351c387089e) (w 0x14442c64a038042 0x281e1888442940b 0x11f2504c40b0741 0x95a505c4450906)) (q (w 0x1440854a0d82aa 0xb2616782c8941f 0x8aa508c18d0569 0x70c1294a138262) (w 0x1504167858d142b 0x1e140df8256942f 0x15140c781bf83fe 0x286e30a83009433)))) (q (q (q (w 0x21244874a1d89e6 0x260e4c1822a943f 0x164a510c40b0739 0x7543604a23897e) (w 0x9ec28e4a2583ae 0x1836307860c944f 0x94a514c6ad05b6 0x7040854a2b8572)) (q (w 0x13d2516c2cd04b2 0xb243c24a2f866e 0x28ce00880ec9463 0x231a51ac19d03dd) (w 0x14e42ae48c7837e 0x28e626089d6946f 0x28ee0ff8a171139 0xbfa51ec06d0a39))) (q (q (w 0x24a2fcc6570bf2 0x28fe00286578002 0x196a520c02904a5 0xf941bc465b8d0e) (w 0x290e040890e8d0f 0x1142522c44508f1 0x11542b544518a72 0x292629c857e948f)) (q (w 0x292e38f82990d95 0x16442c784d11225 0x293e15c858e949b 0x29462868537047a) (w 0x163a529c7e51499 0x2956489818f0596 0x295e00881a5026d 0x22da104c2810411))))))))) (q (q (q (q (q (q (q (q (w 0x97c4bc48b78aca 0x5b6088816c92f3 0x61a4f3c1d913cd 0x174c0c345d18ba2) (w 0x61e2eb81868ba7 0x7f22ebc5e103f9 0x177c0fe45e18bc6 0x177e33c850e83fb)) (q (w 0x143a2f1c67d0a1d 0x1a4c29f450f8cf6 0x177e34c85de8a7f 0x16d22d6c6470b59) (w 0x1a3c2e845b58c1e 0x174e34885d28ba3 0x16e20fec69103f9 0x19fc2de45b98cfe))) (q (q (w 0x175e33f85d68b7b 0x18720c3c665030d 0x18ec31b460f8c76 0x170e30085c28c3b) (w 0x1ef2300c8d104b1 0x40254637860e 0x18ee08d844c8097 0x4da323c84505bd)) (q (w 0x199611589830016 0x113233cc7911179 0xb7c302867b8f22 0x11f233ec11b093a) (w 0x1dfc11e467f829a 0x1a460d4856e8d1f 0xc5428986938972 0x1f2c1bc837f0d33)))) (q (q (q (w 0xad411447bd87ca 0x234628a85491306 0x148c2edc5db042d 0x4a4101822a94b3) (w 0x2976164825494b7 0x210e292884305b1 0x28ba52fc2930c8d 0x211a517c1db093a)) (q (w 0x49c1154a6183b6 0x1a4c2b54a6383fe 0x299619e84388d27 0x299e1bb83150d25) (w 0x29a62f586510899 0x19f2535c3c9084d 0x15fa33ec1d7052a 0x7d411e4a6d897e))) (q (q (w 0x29c614382de94df 0x7160dd81c500b9 0x3b2539c015044d 0xda253ac22f14ae) (w 0x1f453bc0b10a02 0x225253dc3cd14f3 0x14c244ac3330072 0x15042c74a7d874e)) (q (w 0x126c25f84ee94ff 0x540d381369503 0x15bc28a82270452 0xcc40314a838ae6) (w 0x2a1e09f8466950b 0x13d2544c513073d 0x25fa407c42b101e 0x8e40b4497f8402))))) (q (q (q (q (w 0xff42c54a8b815e 0x15ec2144a8d897e 0x75c16f4a8f89e6 0x22d2549c2871523) (w 0x22d62a1841706ae 0xd6454ac09b00ed 0x2a5e04180b70406 0x2a2e2e785af1515)) (q (w 0x2a3e3248675151d 0x1a22537ca6f0459 0x2a6e2948a998c2e 0x2a763f7807906c9) (w 0x1ff254fc41f14fd 0x1ca4399844b0936 0x2a8e18c84b89543 0xc2a3d6c7ad084d))) (q (q (w 0x4641164aa5882a 0x113c0ff8079154f 0x2aa6394870f06ca 0x17ea555c5450add) (w 0x226214fc29f030e 0x4fc23445fb87fa 0x2abe0468378955b 0xc642b74ab187e6)) (q (w 0x2ad604783789567 0x11924cac41d1329 0x183416f4ab78982 0x181c449895a9573) (w 0x2af602080669577 0x1f0211dc50d0475 0x127422547c18f9e 0x2b063948731157f)))) (q (q (q (w 0x2b02561c53913d9 0x2b1629486830f22 0x1572563c1fb0bbd 0xa6436d4ac98a76) (w 0x274e05289d29597 0x2b360d781b10afd 0x99a567c0790161 0x2b46117822d03fe)) (q (w 0x230e29488c30d05 0x6bc0d6823b1599 0x17762e885dc8477 0x27d2251c1970945) (w 0xb4453f49f5859a 0x2b4e49988c0959b 0x175256ac5290d16 0x9c613885d78bae))) (q (q (w 0x9060d781ad0481 0x2b2256bc1950ac1 0x6b42334ac9851a 0x194434441ad8362) (w 0x2b6e2d7868c95b3 0x163a56ec527015e 0x2b7e2a082d1083e 0x1422570c41f0ef5)) (q (w 0x14542b74ae38992 0x16543314ae5845a 0x14f42c044a38946 0x2b6c2944663857a) (w 0x2ba62d7897695cf 0x1a32575c35106f9 0xb62574c52915d2 0x126c2b54aed850e)))))) (q (q (q (q (q (w 0x2bc615e82d895df 0x1c82579c5510ced 0xcd41814af5883e 0x2be604a897695ef) (w 0x2b5a57dc07d0da9 0x1e44974ad7832e 0x2c43d5816a95fb 0x2c06499868a95ff)) (q (w 0x5aa581c4c908fd 0x28c12d4a9b9536 0xdec18983f8960b 0x2c262678898960f) (w 0x2c2e293865d0d11 0x2c3615484ad0ff9 0xd0408280db00c5 0x284026830b083a))) (q (q (w 0x131633384c4961f 0x2bc2588c49b0a15 0x74c2ec4af1851a 0x54c23d4b13839e) (w 0x17fc1624b15899a 0xb7444281688bff 0x2c5e56a872e910b 0x163a58cc0a10741)) (q (w 0x2c6e2a08b0d0592 0x59a58ec3510745 0x181c16c4b1f8272 0x1e44c74b218b52) (w 0x269e4d380b0931f 0x5a23e0c7a90f81 0x26341814b2390e6 0x150c18543038b56)))) (q (q (q (w 0x272e4e5844a964b 0x11f423c81c3031d 0x15bc25685110a8a 0xc4c1754b278ae6) (w 0x21c594c37906f6 0x43c02f4b2b8006 0xc24029834107f2 0x21fe43f8a36965b)) (q (w 0x29fc44c81c714a9 0x181c5764b2f961a 0x2bc00385a912f2 0x2bb604a80a5013a) (w 0x97c4a88979026d 0x2cce266847e9663 0xb6408c828710e9 0x16a430b860702ce))) (q (q (w 0x231c03c80b10b56 0x95c09c86c90572 0x15b259ac1ff04be 0x2cde0c7889d095a) (w 0xbfa59ac0a31669 0x2bc59cc5ab131a 0xe9c1ce80951677 0x2cd43874b3d86a2)) (q (w 0x229a59acb170072 0xf241c74b3f8a72 0xdea1c7c37706f6 0x113a42ec37910ba) (w 0x2d0e16e8b4182be 0x13242c5851108f5 0x144423c4b458912 0x2d1426480cf0b16))))) (q (q (q (q (w 0xb4c5264b458912 0x23ba5a3c2a712de 0xb62477c3cf0532 0x2cf439148eb91d6) (w 0x1eb25a4c039162e 0x24fc39847ad80fa 0x1e408c83c90796 0x1fbc058816706c2)) (q (w 0x186c30985af0b9e 0x2d2e53d88c10d9a 0x189211cc2391675 0x1e445a145998b32) (w 0x230430d86130c1a 0x1ca45a582391677 0x8e659a80391692 0xe3e1a883a7071d))) (q (q (w 0x2c25a1c41f0e85 0x217459cc0791672 0xd441d38417083a 0x21725a4c2c11686) (w 0xc9420b88c1131e 0x2d0c1a883a7073e 0x1ea43e7821c931f 0xd441d38378843b)) (q (w 0x263c10e89209687 0xff45a484bd012a 0x23cc581421d962e 0x12f63a1873b0912) (w 0x1074003808f10b9 0x2cac4c780a1082e 0x12f625e8351074e 0x18443e7878b0e61)))) (q (q (q (w 0x14f4064829e91e7 0x2c42c0842703a6 0x190c2a782dd05b2 0x23cc30685af0f9e) (w 0x230430d8611131a 0x4ec25e83fd0416 0x87409f8b490272 0x8e459a8039162e)) (q (w 0x4ee20f87328193 0x2d2c39482c11675 0xaac414421d8276 0x8e410e80c8897b) (w 0x11a2064c039166a 0x1fb210ec13f1646 0x23ce0ff82398146 0x2540b487ab015d))) (q (q (w 0x7fc12987850272 0x221409c82568f57 0x97c3d582b915da 0x1cf438881d703fe) (w 0x95a490cb3d0f57 0x181c09c85a9111e 0x2aa22d4c2dd110a 0x1fbc3c882df050e)) (q (w 0x222430d86130c1a 0x223e39681d70666 0x2c5c06480391242 0x263e19988969243) (w 0x1c46e808f12c1 0x125c1c789f1014a 0x1c6c0ff825f120a 0xd441d38b2b131e))))))) (q (q (q (q (q (q (w 0x223c01c815d0f56 0x32458b892107fa 0x186c54582dc871f 0xccc0eb88891576) (w 0x3241c780390e5a 0xe3e19385928193 0x95a3d5c335112d 0x1e04214488f963e)) (q (w 0xf2c38f47818162 0x27c63d4823c9243 0x8a2545c87d05bd 0x71c26e4a7394e6) (w 0x2aee53f88991553 0x109a559cab30ff9 0x218c16e4aed8fe6 0x207436548638a72))) (q (q (w 0x198258bc3c9079a 0x1f842be4b1f8b5e 0xb2c2c647e1884e 0x7a40f18913031e) (w 0x24262678908966b 0x2cee25583ef0f99 0x18a59ec5b50195 0x16325a4c1e300a2)) (q (w 0x2cc25a5c4d105a6 0x27e25a6c25f1476 0x25bc1144b4f859a 0x1c925a9c08d16a3) (w 0x1f43684b558192 0x15b40d3887496af 0x97c2a08a3b169a 0x196e32d8606969b)))) (q (q (q (w 0x142242dc28710b5 0x29c43fe4b35966a 0x27a4330849b0c1a 0x27a609f81d7150e) (w 0x109a538c03515ed 0x204c2154a879026 0xafc0d682dc95ef 0x2d6e294872e96b3)) (q (w 0x1caa5aec3610e45 0x12fc2648b5f88ca 0x2d8e18a82ea96c3 0x7725b2c11902f9) (w 0xc40be41dd8bba 0x10045ac87e68bbb 0x13242824b598e56 0x51c12945058916))) (q (q (w 0x2da620a839a96cf 0x11ea5b5c09b000d 0x55e2ba847902ae 0xc2a5b6c32705ed) (w 0xac1cc4b6f87ae 0x2dc6038835c8733 0x10a25b9c7f30d15 0x177c3524b75866a)) (q (w 0x2de6217856e96ef 0x15aa5bdc3e506fd 0x286c5174b7d894a 0x7c5014a1b866e) (w 0x12744e58560803f 0x1f7c1c24a03852a 0x2dcc21447df884e 0x11dc0ac4a2f8a42))))) (q (q (q (q (w 0x28ba5b9c02d0386 0xc9417b4a2f8666 0x2a342324b7f873a 0x23842b04a8d8706) (w 0x8ac4c1813691c3 0x12a4097845a9703 0x11e4067847a9707 0x2e1e3408520970b)) (q (w 0x14ba5c4c44508b5 0x111422c4b8b891e 0x71c50a4b8d890a 0x2e3e04f8006942b) (w 0xd441cf4b918132 0x2e560aa89c49727 0x29060ff8a410d91 0x2e5e2a08a3b0add))) (q (q (w 0x5625ccc84d08d1 0x11145c24b9b8052 0x12142974b9d890a 0x2e863f48464973f) (w 0x244a5d1c30507ed 0xb242c8858f142a 0x2e9e01a891e974b 0x15ca5d4c79f070d)) (q (w 0x193c1b24bab87ca 0x2576153895c975b 0x2e4a5d7c0891425 0x27c12b4bb1814a) (w 0x232604488c89767 0x3d607a80fd01c9 0x2b5e14b8ad705bd 0x2ed629c87d70afd)))) (q (q (q (w 0x1ad25dbc097070d 0xd2417d8bb9806a 0x2ee40574bbb8662 0x14925dfc115177b) (w 0x2f065db89fd93fa 0x2f0e25f82b91491 0x14725e2c07f1095 0x1ec4024bc7888a)) (q (w 0x7dc05d86cd0526 0xf041ce80950e1e 0x15bc39848058786 0x17bc3cd8287052a) (w 0x1c8c03f83650c52 0xf143878805074e 0x5c1bc48058776 0x10f43934bc986ee))) (q (q (w 0x1c8c01c8a7b1797 0x3bc05d86cd156a 0xeec1e083c3073a 0x98c37280c3000e) (w 0x1b325e6c8050df6 0xe453d8bcf8176 0xea41d387270e46 0x98c3728bcd17a3)) (q (w 0x267a402c8050df6 0x2f2c5e6c07d079a 0x25407780bb0d9a 0x1bc0038bc90e46) (w 0xf0c1dd83c1073a 0x2f3a5e8cbd11797 0x25325e9c095179a 0xc431481810c1a)))))) (q (q (q (q (q (w 0x1f41e68a7b06d2 0xbdc24680cf179e 0xe9c3918bd30746 0xf041e183091796) (w 0xb045e886e5100a 0xea45e548058e1e 0xbda402c8050e4e 0x260437d494d891a)) (q (w 0x1cc41e589689303 0xccc41f898092d3 0x253417b8b450e5a 0x2f4437283c10612) (w 0xea439388050e66 0x20165e583a70e46 0x1c8c4028bd30745 0x2f2c1d483a70e4e))) (q (q (w 0x1e1a402c3c10786 0x1b9400382ab04c6 0x1fc01c80bf0df6 0x1edc05786cd00f2) (w 0x25c49b8731179a 0x18b43f786350b5e 0x237205fc725176e 0x1e1e11782290406)) (q (w 0x25360018a5b05d5 0x14424a834b00c1 0x1c46e80130306 0x1e1c44e81df129a) (w 0x2f3a3c3c3070612 0x98c3c3498180f6 0x1ad41be89810df6 0xe401a80790dca)))) (q (q (q (w 0xf0c05780ab0062 0x18d42d780970776 0x2aa3c3c425176e 0x18d42d780971302) (w 0xe43724981976e 0x98c5e5c0af14b7 0x14e42c78732979b 0x7d411e85df0572)) (q (w 0x1b944a688dd0456 0x1dfc31680af0072 0x18d42d78bcd1032 0x20641be8097176e) (w 0x1e1c39889810df6 0xf1418380bf0e46 0x1c941dd83c10786 0xeac40c8378817f))) (q (q (w 0x2ac03e8bce8f0f 0xf0c1dd87870e46 0x2edc31a85af012e 0xeac1bc494d8e4e) (w 0x260603c807f0e46 0x2aa5e7c3650e45 0x1c9c4a686fb1302 0x2edc31a85af017e)) (q (w 0x1c9404b83bb0786 0x1f41e68368817f 0x26060358006929b 0x1cac5e8caad0dc9) (w 0xccc3968489092a 0x2f4e32e898d05f2 0x1a5416b89310afd 0x177c33b86050d4a))))) (q (q (q (q (w 0xb0429c81f7052a 0x1c3c40280be9263 0x20161ff8990817f 0x85a4c8c6410d99) (w 0x13442c84bd5905a 0x1c09884b897af 0x8a41178203034e 0x2126424893697b3)) (q (w 0x14e43998b610b15 0x1a0439685df109a 0x153c2928ac50d06 0x2f6e33b8b8696c3) (w 0xddc03580170121 0x2f761dd83c306f2 0x1c925efcbb70e49 0x2f8e1d28be19782))) (q (q (w 0x25aa5eec0bb17b9 0x2f9e3458be59266 0xa4c3664be98a4a 0x64c0c3853e97d7) (w 0xb7c15f82c10576 0x183414982d9042a 0x1ca229fc1f70bde 0x2fb624d84a50896)) (q (w 0x15ac29286830f22 0x2fc65f4872d17df 0x2fce39883bb078a 0x172e29285cb0d05) (w 0xf145f74bf58e52 0x29fc3994bef8776 0xa1c16c82b90582 0x2fe619882f897ef)))) (q (q (q (w 0x1e4054812914dd 0x2f141b282ff0df6 0x1a343bf83a50e46 0x1a2c49986830fde) (w 0x44c21d4a6f8a4a 0x2f043928bf914de 0x75c0ed86e50d6a 0x1f7439982c1108e)) (q (w 0x126c2e5872917ee 0x1a2c30689330ad6 0xf041e285250d1a 0x1c9c5f7872d0776) (w 0x1cbc387873117e6 0x12742e54a6f817e 0x2f8c55a8bdc8b97 0x1a0c3f789110e46))) (q (q (w 0x1c3c1dd83c30a4a 0x1b3405f872f14de 0x30e06180070176 0xb6420082bf0fcd) (w 0x109c51b8ac915ae 0x2ec36683cf0532 0x1a2c30687af0fe6 0x2f04292868d0d06)) (q (w 0xfe02c803e8fcf 0x2b5c16c82df057e 0xa6421580cd1592 0x2ec02cc6cd079e) (w 0x18342da87af0fe6 0x149434686830d16 0x1cbc53780c30e4e 0x2fe059870f017e)))))))) (q (q (q (q (q (q (q (w 0x33456b803f05bd 0xfe1e782990856 0xe1a061cbe90e59 0x4c411640cd93fa) (w 0x15045eb8b3693fb 0x2ad65f3872c94df 0x1ca256bc54117e1 0x13242c54bdd889e)) (q (w 0x9be1378ac697df 0x7dc14a867711c9 0x2b1e205873291cb 0xbfa5f9cb010a49) (w 0xcf41854bf78062 0x149458082fe97f7 0x133c207859097fb 0x30061878bfa97ff))) (q (q (w 0x113a191c3230215 0x2f6a56cc52715b2 0x69c0994c038a72 0x301e05b86cc980b) (w 0x16425fdc34317f5 0x302e2678c098842 0x1cc4606c3f30ae1 0x126c29b82870aa6)) (q (w 0x303e3cf8bb68aa7 0x1ac608c08b000d 0x7dc03d8a589827 0x1c8a60ac6cd0532) (w 0x1b3403c8819143e 0x1bc1738006982f 0x1c9c5f18a2106f6 0x1c8c399803f06a2)))) (q (q (q (w 0x244415f82c10576 0x1fbc3d787f305b2 0x1a0c345860d0b6a 0x1bec60b85250d1a) (w 0x2cc3668299182a 0x254a510cbc10e4a 0x2b4439685190922 0x37439388f9045a)) (q (w 0xdec57583a50792 0x3056098835105ce 0x1cac23284e905bd 0x124424382f90e5a) (w 0x14642ef845d0aaa 0x2fdc00d44e983ea 0x1a0c274822d01b2 0x1a04426868d0c1a))) (q (q (w 0x4c4292868b1266 0x1ad2274cad50dca 0xbfc198803500be 0xc2c4b7805705f2) (w 0x3400982e501da 0x1494345893309d2 0x212439381110792 0x1c60a872316ba)) (q (w 0x1a2c05b87ef0fe6 0x1c9428f85250d06 0x1a02bca211782 0x15c03584e98112) (w 0x124423040579442 0x2b54396849b0dca 0xf2439388f90ac2 0x4641bd8aeb074a))))) (q (q (q (q (w 0x1fcc003821505ce 0x1a2c05b85ef0f5e 0x304c292868d0d06 0xa545e2872306a2) (w 0x288402b86fb03ee 0x2d6202bcbc10e4a 0xcc421381cd0a0a 0xe9439382f90c8e)) (q (w 0x2942282c7330e4a 0x4ec282839d012a 0x47424d8af30e66 0x112c29c853b0dca) (w 0x213449987f3042a 0x17bc3c885df0cf2 0x1a04345860d0efe 0xd44291868d0d06))) (q (q (w 0x7dc14a8bc50e46 0x1cb45e087250df6 0x2fc02b87290b96 0x2cb45dc45058e1e) (w 0xfc406d800d05fe 0xde41bd885d07ce 0x1cb45e0872506a2 0x2fc02b87290b96)) (q (w 0x1cc4292868b1266 0x2eec21d453b8e1e 0xf24393840d0222 0x14ec3918b5d1092) (w 0x172c3968bc10e4a 0x1fbc05f80570e52 0x149434589330d06 0x10fa29dc70f0e62)))) (q (q (q (w 0x4445dd8b5d0792 0x2f043928be3081a 0x1a0c3f785cb0e5a 0x2176292868b1266) (w 0x24ac01881eb1579 0xcc419a82ff0d6a 0x1c9c5aa86e505f2 0x2f04063853b10ba)) (q (w 0x15c39485cb0e5a 0x14943458933017e 0x15e38787310a0a 0xfc39989d50e4d) (w 0x9f416c82bf0582 0x31414c826b0506 0x1ebc3f980570d9a 0x1a0c345860d0b6a))) (q (q (w 0x2cc00185250d1a 0xfe398870f017e 0x24443918be30739 0x2dc20687ef0d9a) (w 0x2f0439285250d06 0x16202bc06f00ea 0x18342da87af0fe6 0x1a34341868b016e)) (q (w 0x1c02b87270a4a 0x1cc438780b3007e 0x1ac2748c16807f 0xfe3988505007e) (w 0x15e0948ad90e51 0x150459b82d314dd 0x1c8c03e884a80b3 0x10341ce826b874a)))))) (q (q (q (q (q (w 0x18d2274cbc10e4a 0x1d427445058d1e 0x2dc366870f00de 0x99c08c80568a77) (w 0xb641438229045a 0x29bc55a40578a3e 0xae416087330276 0x1c94346860d00ae)) (q (w 0x15e3878bc10a4a 0xfc29d87270182 0x301a060c07300d6 0x1a3434185df0a7e) (w 0x30437d81f70a4a 0x30601f854f0e1e 0x2f8229dcbe31791 0x1c1f2853b06a2))) (q (q (w 0x8b409382668a77 0x1b34155868f8452 0x1a0c3f7836500fa 0x147c5e285250df6) (w 0x2a74341485d8a36 0x2176391852510ba 0x224372812715c9 0x1b3456a82ab07da)) (q (w 0x2f0437d872504d6 0x2543fd4a21978a 0xb0434781f5047a 0x1b3415587dd0e66) (w 0x2d7403c807d0792 0x1a0c3bf87ef06ca 0x149437d87250d1a 0x217428f8bc51782)))) (q (q (q (w 0x14ec38787231442 0x304003803f0e1e 0x2d741e487dc8a77 0x253436682ab06be) (w 0x1bec29286830fde 0x65414f485d978a 0x8ec137c26f053f 0xb044238a2185b2)) (q (w 0x1f3c4a6885d0e66 0x1a04306877f0fde 0x2f14292868d0d06 0x7dc14f485d8a9e) (w 0x1f3c16c823b03f6 0x1a04306877f0bbe 0x1494423868d0d06 0x1b341f98bf10a6e))) (q (q (w 0x1a3a14fc2c10a9e 0x1ec2ed468f9032 0x1bec0fb85250526 0x31414082790d1e) (w 0x1c8c28f80bf018e 0x1c29d872710ba 0x30601f870f0182 0xa7c1f98ad70e65)) (q (w 0x217439180c10d9a 0x1c3c01f853b0e4e 0x12fc26b8b5e807f 0x18c44d5865d0183) (w 0x1c941528bb705a6 0x304c1f98b430ade 0x1084185453b8a82 0x9e452a8ab30bb7))))) (q (q (q (q (w 0x1504062818b031a 0x1f0a29dc53b10bb 0x294604b88b107fe 0x1bec2d281f713e1) (w 0xdec03c88190156 0x254176844705ce 0x18cc20e839d0736 0xfcc1f780c50616)) (q (w 0x1c941d383511792 0x1ccc160800714a2 0xc44185453b8a76 0x27c621e84430822) (w 0x15ac13c80c50222 0xf945e485130ade 0x1c9a537c0070756 0xb6229dca6f0a76))) (q (q (w 0x20414983670fb6 0x1b9401c8a7a8fb7 0x1f6c37d8a7304c6 0xf3413c87330582) (w 0x29be36680c510ba 0x1b94528813116a9 0x29cc0448263045a 0x50a528c2c10556)) (q (w 0x203453b816108ca 0x15dc2e985bb00fe 0x14f421382910476 0x18fc16c82dd1176) (w 0x17bc42687cf0cee 0x187c3f7860d0efe 0x7dc16083610c52 0x29bc52886fb0a7b)))) (q (q (q (w 0x133c2fd88d4953b 0xc2c25c86e516aa 0x2acc1318131025a 0x29cc044822d0ffa) (w 0x1cb22fdc5410556 0x63c25685d303a2 0xb4c3fe863905ba 0xa4414484010572)) (q (w 0x109c05c8a7f050e 0x17bc31f813b0f36 0x18a43f787250c1a 0x1bec03f8361130a) (w 0x29bc54e87330bf6 0x18b424d867a83a3 0x1ca45aa8bb70ae6 0x98c08c81310dca))) (q (q (w 0xaac5398089045a 0x17ee29b86768803 0x17bc3cd82870ade 0x1fc1b286290c3e) (w 0x2ae430d463983ee 0x2ad62a08b4a953b 0x100455cc6390df5 0x1c53781d10792)) (q (w 0xfc397853b0e46 0x27520e8c70f017e 0x1e6a200c54105a6 0xaac37d807f107a) (w 0x20f61438279018a 0x1bec03c8a330459 0x1fbc11e81f706ca 0x2edc31a862d0efe))))))) (q (q (q (q (q (w 0x27c41d48725012e 0x15cc39982c10222 0x27c641e83ed0fba 0x1c9404b807d133d) (w 0x279c3724a338752 0x1f6c37d8a7304c6 0x300419f872d0d6a 0x28cc20882c10882)) (q (w 0xd453b47db8792 0x1f6c08986b500fa 0xf241f4849b0616 0xa0c399856f0ada) (w 0x27c436680c510ba 0x1c8c0e88727107a 0x1cbc05f870f0a76 0x245a0e8c007007e))) (q (q (w 0x734542453b806a 0x183432182dd0856 0x2cda3edc61b131a 0xccc031872d03c6) (w 0x14c3ed82f90662 0x1f6e160853b0d6a 0x1cac13189e90dc9 0x12fc26a872d17b2)) (q (w 0x1ccc210858b00b2 0x34c185856d0fb6 0x20741e483f501b6 0x216439380890556) (w 0xa0406285150502 0x2fc38781d10412 0x166003803f0e5e 0x19520e8c33f0881)))) (q (q (q (w 0x1bea140c2190bde 0xe9c1ce47db8452 0x226429e8732907b 0xea419387230e4e) (w 0x10741ce83a3107a 0x2d0c31c87228a7b 0x14f629e83c910bb 0x15b4393845316a9)) (q (w 0x1b9420e839d0752 0x14f437d822d04c6 0xfda229c51d0702 0xe7441e83a9016e) (w 0xc2c0378075083a 0x114c11486fb10ba 0x1cc037807500d6 0x1eb436644538616))) (q (q (w 0xfbc1fa87270e46 0x15b21fac3c907d2 0x114e229856f0632 0x1c9c3fe88d30e65) (w 0x15bc1e483e90632 0x1ccc210858e8a7b 0x32a3d6c2b90582 0x1c8a2d9c2170b66)) (q (w 0x2f34114485d8c82 0x1dfc11e81f70df6 0x2edc31a80970b5e 0x1cc29e830b0f5a) (w 0x114e229872500d6 0x85a29ec3ab10b9 0xa4c04086770bca 0x1a1c391408183ee))))) (q (q (q (q (w 0x1d4603853d0c82 0x1a84225453d80d6 0x126c25887290b02 0x102418583e90ae6) (w 0x1c941d4839d07fa 0xb0403780750a7a 0x123c1a3850a8a7b 0x32435a872d0962)) (q (w 0x98c37281d503ae 0xa4c0e686fb0452 0x1ab430682d905ba 0xff420e85810616) (w 0x98c37246418e4a 0x29ec37d80390452 0x190441e87230102 0x1602040c2c10e4a))) (q (q (w 0x1b3404083ff1122 0xb0429e8727016e 0x1cc037807500d6 0xea43fd40738e66) (w 0x14f61f78b428103 0x114c29b854100e5 0xdc54e82fa80e7 0x19062e3816a88a7)) (q (w 0xb6430287ef1299 0x20409d87270582 0x14f439180b70d9a 0xe741cf83250616) (w 0xa1c037807500d6 0xaac06e8ab880d7 0xf3459e86288103 0x204366807d129a)))) (q (q (w 0xea41d387270e46 0x1ae14380b300d6 0x1e6c37d82ab1321 0xa1c5db86350bde) (w 0x1ccc06089aa8103 0x197416c82b90582 0x227437d40c18c62 0x2ac03d80c10a7b)) (q (w 0x25c143860d0b5e 0x1b345db8635176e 0x1cc0358725016e 0x1cbc05f870f00b2) (w 0x1ec2d94059807e 0xdea035c1f7053a 0xe9c58340738626 0x60c3511686))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(15,1044962122310688903),(31,100065961099385),(37,4422080338314117699579800034803847),(43,626453881644444591584879517793),(44,139100435996806),(53,4612100379833232760858),(57,8154433775211216740500),(64,1139514615412727863),(90,18925707291),(95,120408738324614),(96,623997043697225917167725412500),(97,16107118689),(100,1026938924687958057),(102,8120885270),(103,1121523314164293729),(122,8228238735114278961292),(154,1720444882952634419),(157,14967038078),(171,9408961004756541432034),(177,11843025890646184722440),(182,8301953676907440742550),(184,22884286472),(195,220455974060076),(214,196819493986351),(223,828762948898250902),(226,7047444454062500708488),(232,8302034751047723122833),(238,33852062992223840661471248),(254,1769946543018115123),(260,100067639189659),(263,4686035998007800537141),(270,463901001410486280),(271,9187523500932721074310),(284,1148536114828992690),(285,14094708658021262041135),(288,1396146124343336982),(309,1013429227599372317),(311,1032479471715165706332947202076),(312,2324532976258006761516),(314,12581242475300793319484),(320,1607814207385141268),(335,76472416975624375208697884),(338,139100905914525),(344,1135011022027194523),(345,138551150149788),(347,1720444885033271351),(356,140200551833772),(385,18858246152),(401,8191295734861366821014),(412,14966202465),(433,414379000178327572),(455,9408965499558397796542),(460,14966907031),(506,139103053652062),(512,140204712927407),(529,628941247698974383220416757902),(552,4686036006804832878628),(553,360320958760034321),(570,22817710133),(591,14020088513050473570349),(593,37480832969650263864754220),(606,1139543210634682525),(610,1837530228068237358),(628,8301980671562538737693),(640,2793753),(642,1544768760739938326),(647,28455157810),(669,6510313489),(670,139100905914420),(671,15975438881809922170909),(681,959353040547979325),(687,3449189),(714,224854020571180),(715,15385147558008749203476),(716,2793513),(717,508960090515759126),(718,26391030841364),(719,5838651400),(720,5838921769),(721,1017933926403367090),(724,55617340012278741486346248),(726,3514649),(727,3547417),(730,3547421),(732,3252517),(734,3252519),(735,3285287),(737,3350823),(740,27985092628),(741,68727597834341),(743,3547433),(744,213858904293420),(745,216057927548972),(746,217707194990636),(747,2140065535520911245356),(748,222105241501740),(749,140202699604172),(750,8560081976655523119113),(751,27985395762),(752,1801471740409708595),(753,28723593266),(755,37782510891628420458061844),(756,3121461),(759,3547445),(760,62128916865044),(761,572025878663061589),(763,391843407506751510),(764,2940936),(765,27718017074),(767,14757962747159199006766),(768,8523251547150365327510),(774,3547457),(775,3318097),(778,3023177),(779,3481897),(780,1148538865957093533),(782,3318109),(784,2941269),(785,5704417288),(787,4612100396325907349533),(789,2924887),(791,3449175),(793,124258908332187),(795,9335137989768207073493),(796,1139531657708494901),(797,1603340847750225961),(800,1873523836016951304),(802,436899745416683537),(803,8120664112),(806,32988570238996),(807,22885007461),(808,3481957),(811,954848892909928583),(813,2941249),(814,3481959),(817,210015244501051),(818,68915560935102388437680265),(821,1873559574641508400),(823,3481969),(824,1121523316177961144),(827,27716960306),(828,229254952820777),(829,229255422976036),(830,563012082606710825),(831,8560329705973257527465),(834,3121529),(835,9335065929974743187604),(839,614082641722238621718240346245),(840,1139548160584810669),(841,9335178533160573698252),(843,153934379532308),(844,76473413595259146662994117),(849,55531175968790),(868,1121500773102297238),(895,972895731307806868),(897,1017933926738911410),(958,9335169515514951041052),(959,3547447),(960,436900846270316552),(961,828761848849604741),(962,855785096552554646),(963,75263934296752865527898246),(964,6936804533563372576901),(965,1720444885033271358),(966,6383316631413488566420),(967,1144052860663316653),(968,3416421),(969,3023205),(970,3514448),(971,154487692648470),(972,51682885156872),(973,1387155418501275701),(974,9408812373322977894598),(975,3383639),(976,2810185),(977,56630687612950),(978,463922444504449046),(979,3800452665381587591190),(980,3383607),(981,53332622319624),(983,3416445),(984,3121505),(985,4612235516962065334364),(986,1071984270166614182),(987,153937466810388),(988,14093884496544566927422),(989,140203706269907),(990,76473413554725100480798868),(991,2810137),(992,15237582613717973393430),(993,12655038443398636167190),(994,123710025089228),(995,15101321420),(996,959353042293014660),(997,9335115471769868869780),(998,140204713017564),(999,3383679),(1000,3137917),(1001,169328347856925),(1002,8744711522236567945300),(1003,3137657),(1004,3137895),(1005,846777896961998900),(1006,140204712886460),(1007,436900847076171798),(1008,4686022494356415168604),(1009,23019036692),(1010,140200551858348),(1011,8080372030954623737911),(1012,2941271),(1013,1148519072331514006),(1014,1148519072331612310),(1015,3416405),(1016,436899747094724628),(1017,3514721),(1018,436900847075967036),(1019,176478126587984),(1020,2629941),(1021,1013428677844287638),(1022,140204713017532),(1023,1720444884831944759),(1024,3137857),(1025,25569378407),(1026,12987079838376353505309),(1027,227057674756183),(1028,75867068878839691840135316),(1029,9335097462319832473764),(1030,1387155418165714980),(1031,7464798320405253933127126395519024),(1032,1139543212245614780),(1033,2891897),(1034,846777897163399315),(1035,959370087072440467),(1036,117110136283270),(1037,6936804533563641110676),(1038,1139548159443640477),(1039,21476401200),(1040,9335025395928627650708),(1041,121510330744989),(1042,3416373),(1043,1139543211641512124),(1044,1139543210634739869),(1045,175930249445405),(1046,2793781),(1047,28454928471),(1048,55531041751060),(1049,9334881264245931221140),(1050,7010591510958125162646),(1051,25703202864),(1052,4169419057209629024276),(1053,3514709),(1054,9187478466036428849302),(1055,136904768397481),(1056,139102986403949),(1057,8120680508),(1058,2629753),(1059,8120680496),(1060,68727597703253),(1061,8120868884),(1062,3383655),(1063,2941285),(1064,950360688727212182),(1065,9335052421375286984858),(1066,9335065933273479381197),(1067,139103053660317),(1068,1139548159779184797),(1069,7859141737249454137405),(1071,9224371956933029240979),(1072,9335137996364538290345),(1073,4686036006804967112752),(1074,12987647376048819806288),(1075,562996686222671901),(1076,1711436586065690677),(1077,563017031751532604),(1078,37783433305389451108974621),(1079,887308094182588581),(1080,21476286524),(1081,2941225),(1082,1121499673590669476),(1083,1396185707164614694),(1084,27649359932),(1085,139103053717710),(1086,3121473),(1087,572025878327312444),(1088,163284725309476),(1089,2531625),(1090,279249567927812104),(1091,986407080080064662),(1092,22012362793),(1093,83023128215684),(1094,2924873),(1095,732916120596957449859809705992),(1096,25703465047),(1097,3449161),(1098,62128917282857),(1099,53332622835720),(1100,140204713033950),(1101,76171182117838041390874820),(1102,139100905971886),(1103,27716730967),(1104,1013431976379195542),(1105,3449129),(1106,626453277144609765429198618758),(1107,4612235510914550038588),(1108,623994323909329235074650570885),(1109,100615448477828),(1110,1387141674270367780),(1111,828762948898160788),(1112,188025011970135),(1113,414377900331212808),(1114,139102919516317),(1115,138004615635100),(1116,9335097462319832735908),(1117,1396149973036736550),(1118,195719848173609),(1119,7748447747163028619411),(1120,2687017),(1121,8120926293),(1122,103916332499109),(1123,828762948898046100),(1124,99516339626118),(1125,1126024165750956215),(1126,1017933926403367095),(1127,3514711),(1128,77078319289950433189265556),(1130,53332622934103),(1131,563003286044205141),(1132,1139534965237235890),(1133,14020088513050473963612),(1134,108312969494662),(1135,193521630584926),(1136,4612172460519632535612),(1137,22079570005),(1138,563017029805072437),(1139,1387177410411552821),(1140,8855464076159572877366),(1141,563017030878871612),(1142,4612235504315198054420),(1143,563017030140674077),(1144,1085498367650955437),(1145,1148536114828992693),(1146,279256165802983444),(1147,68725651447861),(1148,193521630584924),(1149,228706002673756),(1150,563017029335293981),(1151,1085498367650930864),(1152,136904768676053),(1153,563017030878797872),(1154,1121523864994226360),(1155,162730942472230),(1156,631425591254555265836399583436),(1157,819740899793092629),(1158,22952468567),(1159,1531292598487195668),(1160,186925366026269),(1161,140204578291884),(1162,136904298913976),(1164,121504558489687),(1165,21542125576),(1166,1067457028019355804),(1167,180327490396168),(1168,9297978721614351212598),(1169,98966516178965),(1170,53332622893136),(1171,62128917299287),(1172,69825498636329),(1173,10804756496),(1174,117661771554950),(1175,18790817812),(1176,572025879736541237),(1177,3514697),(1178,115457101795692542446780460),(1179,186925366124629),(1180,27917451272),(1181,7674638264415596716168),(1182,175925887311889),(1183,9335043392731864080532),(1184,76171587973225411937550522),(1185,75868175800576053846638739),(1186,27917623316),(1187,136904768413877),(1188,8191210155471317213334),(1189,18791718932),(1190,186923486978077),(1191,186926976696405),(1192,846777897297813668),(1193,8560320698775009263749),(1194,14093884496544566927454),(1195,1040433780048076967),(1196,233653804998664),(1197,180327491051561),(1198,8449437548707872874653),(1199,130306356584580),(1200,1121496924677243028),(1201,50583239565320),(1202,68725986992181),(1203,23690182741),(1204,138546049196117),(1205,22012633185),(1206,508960090381525012),(1207,103915996954781),(1208,1080956276055875593),(1209,3023201),(1210,7584096348),(1211,18790817814),(1212,1121499673590669445),(1213,62128917225501),(1214,2531609),(1215,9224227824150620053661),(1216,85222151471236),(1217,828761849185280148),(1218,5838921748),(1219,27649548308),(1220,75564874335436931207626909),(1221,5704589332),(1222,3481929),(1223,62128917299208),(1225,14094708658023879335974),(1226,14967038156),(1227,47832447229990),(1228,1148555359906676919),(1229,50583374045206),(1230,50583374045239),(1231,50583239311380),(1232,572025878327296055),(1233,572010484829167636),(1234,113263389155483),(1235,21542109192),(1236,1013428677844271264),(1237,140204713033918),(1238,10920927384338228887560),(1239,62870636653085369849487502),(1240,1711436584052031539),(1241,436900846740570134),(1242,8449599696438547349637),(1243,154489907322967),(1244,9371909852130196578344),(1245,1126024165952250003),(1246,7859258829189088985235),(1247,76169374120719644240347284),(1248,136904298897592),(1249,136905372786872),(1250,1121523316177813670),(1251,66497856833787026402869393),(1252,1148549312122667180),(1253,25569362021),(1254,623979512796944334466520883333),(1255,1013430327178879174),(1256,972895730301067411),(1257,118209782145156),(1258,140204511600830),(1259,495452589698367510),(1260,8892344072205848141984),(1261,896317493198864519),(1262,6936804534663689461894),(1263,1144046262788087982),(1264,2924552),(1265,2809864),(1266,1071984270167023782),(1269,8302007725051778171037),(1270,14020088513050473963580),(1271,140204511576175),(1273,828762948695810071),(1274,8781474434586324025489),(1275,12544925484194662359125),(1276,8523251547150365376687),(1277,572025880273715260),(1278,8449455562006669197445),(1279,1139548160853319868),(1280,8855473099851636269140),(1281,563012082607030325),(1282,140203706310846),(1283,8744770121815262077088),(1284,9408852906269715513494),(1285,1085494519158849702),(1286,8523224525002509566087),(1287,8191210148874247389329),(1288,1135011021691650204),(1289,8449437547608159715461),(1290,1076461478293684399),(1291,9408978989464948195503),(1292,76473819184913246393303190),(1293,563012082606415880),(1294,508967236401496072),(1295,563016479579283476),(1296,567654465152062721170701317965048854224924),(1297,1148555358832672879),(1298,131951059410985),(1299,1017928977191755954),(1300,210560637960240),(1301,828762948696850495),(1302,8191183131675536392342),(1303,66528037576798),(1304,9408668240540769550486),(1306,1080961229026295973),(1307,1711437685778513980),(1308,4685981958110806589462),(1309,9408978992213794414773),(1310,1126024163603161235),(1311,116558702747783),(1312,9187334333803909259399),(1313,1531292598487392285),(1314,1071984270167023814),(1315,9335178529312350109893),(1316,1720444885033402430),(1317,1135007172124975158),(1318,1148550411030347948),(1319,140204511576127),(1320,5132066178573897822226032639090743),(1321,1148550411030315180),(1322,140202632134828),(1323,125355601207437),(1324,544968543817842708),(1325,1376265),(1326,9408668240540568223894),(1327,66524010643485),(1328,66528037290001),(1329,6789226077374068719749),(1330,8892344075504718643407),(1331,5132068672287809267906468764098770),(1332,169881795076132),(1333,193528878342238),(1334,1720506457818873918),(1336,22012502033),(1337,846777897163571333),(1338,4624934140076169162931527503552660),(1339,50583239294984),(1340,50583239368712),(1341,53332018438152),(1342,136903627808952),(1343,140204712902846),(1344,1657456070417588272),(1345,76472970796818191319736488),(1347,66526963810396),(1348,1130522268155822230),(1349,25568968752),(1350,13209409128053110267991),(1351,130568674500334762670415920),(1352,175929444237353),(1353,175934544945193),(1354,7933045805483725848723),(1355,118209647976595),(1356,3088681),(1357,544961945942654984),(1359,140204712845502),(1360,1603420570867171454),(1361,1080994217999442092),(1362,1148540514956067020),(1363,846776247694557221),(1364,1080995317645164735),(1365,139102986404027),(1366,196819494035497),(1367,8117540287063797440669),(1368,9335025395928627847325),(1369,1148557009979285692),(1370,140204713058479),(1371,196821105123431),(1373,9408979020254428250318),(1375,195721459277925),(1376,195729983045745),(1377,14020097521898996146236),(1378,138553766912113),(1379,123710025162878),(1380,208915598639163),(1381,1116978477884440637),(1382,140204712902839),(1383,18791702536),(1384,9150431836806961201300),(1385,3514409),(1386,991273),(1389,3088665),(1390,8120352776),(1391,140204712845495),(1392,1135029716073300092),(1393,9408924972660920287408),(1395,2302073),(1396,8120508438),(1397,990910129817288852),(1398,235851754487900),(1399,139104999932013),(1400,175930384293947),(1401,1860055372896378930),(1402,1004420926618452022),(1403,66526963794000),(1404,18791718953),(1405,1026906483659022357),(1406,18791702569),(1407,216195324518236168),(1408,3088713),(1409,9408924972660920205478),(1410,968378385771675814),(1412,1148557009375445199),(1413,2941049),(1414,1148557009375109293),(1415,40047476325349842108685269787019976839),(1416,1085495067505197165),(1417,222105241526313),(1418,8892375605650314944687),(1419,626473224457558381117762609206),(1420,999917878962077831),(1421,9408979020803646873781),(1422,999917329072046230),(1423,2941209),(1424,18858098748),(1425,1616818657256849416),(1426,139105066926284),(1427,76473450466230945212580028),(1428,8412688192243149996164),(1429,8412688192243150266515),(1430,5111763974927156791784304890970248),(1431,1148557009375445173),(1432,75264044833085625088704680),(1433,8892375605648435830950),(1434,9408924975959522279569),(1436,1220616),(1437,1148557009375371469),(1439,4686035998008270356540),(1440,1603336995969769511),(1441,1121517267924459668),(1442,9408961006405741690977),(1443,9408924967160543355037),(1444,8892267488468502978700),(1445,140204511731887),(1446,77078356174455570743861416),(1447,1040432681274720431),(1448,6789217068525882155156),(1449,7859141737249454276765),(1450,1026920227353051177),(1451,963856087936311317),(1453,3080440),(1454,22818750556),(1455,24026857582),(1456,9224398979623996563506),(1457,130307430326404),(1458,8560081976655522889765),(1459,7010591510958326538409),(1460,9408825884671951388870),(1461,118207634522244),(1462,131407076188294),(1463,1013431426489106636),(1464,981902380739747991),(1465,131404995559591),(1466,193520556818449),(1467,25703694386),(1468,9335178524913900683425),(1469,9335065929974743072916),(1470,1139548160853319900),(1471,69521204589670402033369222),(1472,68915560935102388437680260),(1473,8892375604550803300525),(1474,9187550532977523703905),(1475,3375225),(1476,1062977070912282788),(1477,136905372770488),(1478,1121526065091354820),(1479,100615448576132),(1480,12282159236),(1481,972895731307823254),(1482,9187519006128649724039),(1483,9408979009256224645301),(1484,27716804646),(1485,1035923583082487959),(1486,1121527164602982497),(1487,136904701681848),(1488,23019241575),(1489,8265136760400524206236),(1490,9408839377876499710124),(1491,22012633105),(1492,27716673558),(1493,1139540463198052540),(1494,59380406591508),(1495,8449437547608159789189),(1496,7969961830873688367239),(1497,828762948696850567),(1498,572025880273862718),(1499,22951944247),(1501,180336082034897),(1502,18791661590),(1503,1261131601527676950),(1504,8120885303),(1505,1720506462113882237),(1506,8120868917),(1507,1126026915805282482),(1508,990910679573217413),(1509,18791858198),(1510,1261144797278019606),(1511,22818750484),(1512,196823856504887),(1513,1914166746467278903),(1514,1535760461839351828),(1515,1148550411030347951),(1517,8188272690),(1518,23892623396),(1519,22952984631),(1520,14362288183),(1521,1013429227465154615),(1522,28790628449),(1523,25300967521),(1524,8121098337),(1525,10469482549),(1526,195730050261229),(1527,1148555360108077278),(1528,1139548159443148897),(1529,2695289),(1530,15301812332),(1532,2687185),(1533,132506252427473),(1534,991240),(1535,1148550411231813822),(1537,69827377963058),(1538,1067452079008948356),(1540,140203706147006),(1541,140203907473598),(1542,9335178530960543547549),(1543,27716673591),(1544,959353042293112966),(1545,959353042695790726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x602039c07306f1 0x2f3401c86e510e2 0x4e4057803117a6 0x25c2d7860d0c62) (w 0x3043928bb70c6a 0x2cc03586fb1032 0x1b343938731079e 0x16cc4d885f68b67)) (q (w 0x2edc31687af012e 0x1bec40c80c10e4a 0x1b3439383cf00d6 0x1cc414c80b30e62) (w 0x2f4c287406b8d9a 0x17ac328844e8167 0x19a060c295042a 0x23e4198872d03d6))) (q (q (w 0x16ce29d86b50856 0x2b2415f849d03b9 0x1ebc16c82df0ac2 0x16cc324863f0c1a) (w 0x9940ae80c1023a 0x1c3c10581f7052a 0x2cb439645f78a76 0x1bec13186e5112a)) (q (w 0x3406980db0bee 0xb9c39480730616 0xde41e4853b0d6a 0x1ac609837b0e62) (w 0x1cbc38780bf00b2 0x17de3938007007e 0xb7c0e68bd30305 0x16cc32486430c1a)))) (q (q (q (w 0xa54060811b0dca 0x17dc11786fb03ee 0xb9c00688dd0e52 0xf2406e80db01a6) (w 0x1c609837906f6 0x1cbc02c806b0e62 0x1c9c38780bf007e 0x4640e6817c8183)) (q (w 0x265c10a82df0272 0x1bec2d9c1f7052a 0xe429986e5179a 0x17bc306863117a6) (w 0x18d42d780af0062 0xd443928097176e 0x1cbc02c87310182 0x306393870f007e))) (q (q (w 0xc42f7860d0b65 0x2edc31a85af015e 0x6e44b745b3812e 0x49c3c4817f0306) (w 0x16cc37d45f7979a 0xc401c86e50bee 0x18c42d78bd3015e 0x1c9404b8bb70c6a)) (q (w 0x1cc400380c1074e 0x1cbc02c806b0e4e 0x2dc38780bf007e 0x1cbc05f870f00d6) (w 0x1cb2035c059007e 0x7dc33b40c191f2 0x20fc2c586fb0a6e 0x21345e98aad0dca))))) (q (q (q (q (w 0x24dc395861f0c4a 0x106c1d1832705da 0x8a453989808b67 0x1cac55686e504c6) (w 0xa1c20e83a305da 0x7d40fb855d0df6 0x20ec42686770d3a 0x14e41e589370c3e)) (q (w 0xe6a2d9c5b30e66 0x2f3453945f781fa 0x7d40fb82870df6 0x1a8629c86770aba) (w 0x164425f84d516bd 0xe4c07d86a10e66 0x1bc00380950796 0x187c42686290b5e))) (q (q (w 0x16cc49b883b0d3a 0x1c9c387803f0e5e 0x1ac39180590e62 0x1e2607d85908d5b) (w 0xc9c3c486a10e65 0x1a7435685f70732 0x18a430f883b0b5e 0x2540378007126e)) (q (w 0x1c9c1e5870f0b66 0x164398806b0e46 0x302037c03f0e5e 0x1fbc31f87bb099e) (w 0x16ce1e5841b126e 0x1b345aa808913f9 0x29cc13182990dca 0x157437d82870bef)))) (q (q (q (w 0x20ec33b869d03ee 0x1ccc29c89370c3e 0x146c1ac80070b66 0xfc397870f00de) (w 0x1ac39187270796 0x1be39280590e62 0x16ce14385f70e61 0x1c05b82990d99)) (q (w 0x7d40fb86fb0b66 0x1cc429c86770aba 0x16ce41d869d0c3e 0xe8c17b8b450181) (w 0x63452a45f780ea 0x23fa350c0c50316 0x119437284bf03ce 0x12545e846ad955a))) (q (q (w 0x2d143958a530d5a 0x1a8405c89690e5a 0x1c9c49b861f109a 0x17dc18587230e62) (w 0x24dc3f7863f0796 0x17de39187310e4e 0x1a8639584bf08c9 0x3ec0608b450b22)) (q (w 0xf2c2d987330bee 0x18fc30f884d0e4a 0x1cc439389370fde 0x2b0439640c18e46) (w 0x3042d9813a8bef 0x1c8c39383cb126e 0x1cca060c7250e62 0x1bc06045b38b26)))))) (q (q (q (q (q (w 0xfc39780bf0e1e 0x2cd2037c05900d6 0x1cb435a8b450d42 0xbe41988333066a) (w 0x22c41fe873317a6 0x1e7c426898d0706 0x1bc49b861f0c4a 0x1c3c393806b0e46)) (q (w 0x164398803f0e5e 0xa0c13e858e80d7 0x233c35582b680df 0x10e2060c7250706) (w 0x239439683c917f6 0xada356c5391262 0x1ccc3c4c53916ee 0x1eb60fb83fd0826))) (q (q (w 0x13043dc87d908c9 0x1cac3388ac090bb 0x19c6398853910ba 0x197a438c7ad0df5) (w 0x234e556889595a6 0x245e24a88e58dca 0x25a632e86a9056d 0x2ab4372826310e1)) (q (w 0x302438c3fd12d2 0x245c43885350752 0x2f3437d40c187fa 0x18b42d785df03ee) (w 0x1c941c180970c6a 0x270c29685390752 0xff4060872b0912 0xf245df843e8183)))) (q (q (q (w 0x1fbc4888b5d0d9a 0x2edc31a862d0b5e 0xeac3928723012e 0x122429648718752) (w 0x1b3414c89a0922f 0x110421c80d30792 0x3065fd80c110e2 0x2dc5e68a13000d)) (q (w 0x7dc03c86cd0df6 0xd944888ac103ea 0x16bc3f787910bbe 0x25c5db86350c5a) (w 0xea41d587250e46 0x1b92069c7310a72 0x123449988719182 0x2174338872b0ca6))) (q (q (w 0x1cc429c85330582 0x2e841c3467181a6 0x2606242852c92d3 0x2b0432a860d05b9) (w 0x75c4c8c52d090a 0x1bec39582630dca 0x19c416086ad10ba 0x1ac060872d01a6)) (q (w 0x1643988539017e 0x2fe387803f0e5e 0x1c94060c0970715 0xadc353862f081a) (w 0x2f7a069c3fd0e62 0x34c05f438b8752 0x2fe02c870f00d6 0x178a069c40d0e49))))) (q (q (q (q (w 0x2f322f1c53903ee 0x18be1d48725012e 0xfc338c52d0e5d 0x2edc03f87e28d4f) (w 0xea41d587250e46 0x17de24285f68d5b 0x12fc232872b0992 0x8f429b82b90b1a)) (q (w 0x1dfc3c885df0cba 0x2edc31a862d0c62 0x14dc4f749a1812e 0x26c6426867708ca) (w 0x2b0424982650a61 0x102c35689b10c96 0x1bec0fb89a10e4a 0xf9c5a149e78e1e))) (q (q (w 0x1fc03d87230d9a 0x279c39549e980f2 0x123c24289ef8e5a 0x22f408d828093e3) (w 0x123424a89ee8503 0x27c439482810dca 0x1a9c4d0872513d2 0x1c3c37d81f70d5a)) (q (w 0x1ac05f873300b2 0x278205fc03f0e5e 0x1cb456086a78072 0x1caa4d0c4490912) (w 0x98c37289a111a6 0x233c5db49ef922a 0x303c32549f18cbe 0x1124244872d1582)))) (q (q (q (w 0x2b04315838a93fb 0x1254131872d0a62 0x27f43958aad0dca 0x11244f7872513e2) (w 0x1b942d087248717 0x18ae296883f0752 0x27c4556438b8716 0x1214372872b13df)) (q (w 0x2c8a315c62b0926 0x75c556813f0072 0x1214372872d0e56 0x14b413189f1891e) (w 0x18ac39283a9122a 0x1ac05f838b0e52 0x1c3c01f872f00b2 0x1660898440807f))) (q (q (w 0x125c0ea86b50692 0x1ae0ae8463043a 0x2fe1cd802b0739 0x2ab439584890bed) (w 0x184c3088791109a 0x876387803905fe 0xd441d3841f017d 0xea420584408717)) (q (w 0x1b340548727177e 0xd9417f89370662 0xe2c39182f91222 0x24cc41d8ab70e66) (w 0x192c32985af109a 0x1cac3968ac10caa 0x1b94249848d092a 0x876398803f043a))))))) (q (q (q (q (q (q (w 0x7dc28e85370165 0x103437d82090e4e 0x111c31980c51562 0x2fc1e080050e1e) (w 0xfc10e83a706a2 0x2cc24989f08167 0x3f41cf40b38e1e 0xe9c05f80b305e6)) (q (w 0x24fa059c03f06a2 0x113c36686fb0232 0x1e41e483cd117a 0x184c1b283610f22) (w 0xccc5e982f90c4a 0x874387840d0e4e 0x123437284890e5a 0x2cc39184850e52))) (q (q (w 0xea406487268413 0x7dc03f82808193 0x32639480c90df6 0xfc17982091631) (w 0x121424686e50192 0x82638780b30e46 0x15c21c5c2790ad9 0x314155822d01ae)) (q (w 0x144c28d83570716 0x2fc37d81190936 0x32445e844f0896 0x35e37280050e52) (w 0xc2c05082ef0741 0x2fe421c438b87d2 0xea405f83570716 0x1cb42fbc96b0e4e)))) (q (q (q (w 0x4ea06bc0d7091e 0x35c09f83fd1326 0x1dfc3c889330d52 0x198432c865f0cba) (w 0x27da06bc6e5155a 0x1bec36682630556 0x18941b2807f00fa 0x2adc5638726927f)) (q (w 0x24fc4c6865d12d6 0x2a8249fc4950e5a 0x119415686590f22 0xc2425f818f018a) (w 0x1bc55d858b038e 0x1cac399854114fe 0x197c49985f69327 0x1cb449f8993156e))) (q (q (w 0x1cac06b8493092a 0x87405987230412 0x2ce01f80050e1e 0x35e41f84750df5) (w 0x8261a883a7017d 0x87641f88e70df5 0x17de08c812917b9 0x1b9431485ef0439)) (q (w 0x24dc30f884d155a 0x239e4d88732843b 0x4ea49fc84d1559 0x1e261fe81f70f12) (w 0x1cb401881eb02f9 0x46437281390d6a 0x11a4538896b05fe 0x21344c6880d155a))))) (q (q (q (q (w 0x18a430f86250bde 0x1c9c391807f06ca 0x1bec29683a9074e 0x20fc47249938e1e) (w 0x2396059870f1326 0x2fa4c9c3a90a59 0x3f628b839f01fa 0x1ad24f8c83f0df5)) (q (w 0xbc018803b0f56 0x2841d183fd0202 0x1c8c06486e5029e 0x145c17980fd074e) (w 0x3f64c98727088a 0x1cc4080c4a508b5 0x1fbc0b389370232 0xbfc30d86130b9e))) (q (q (w 0xe9c39180c90072 0x1eae23e81390a5a 0x1cc445c82e908b9 0x1fbc0b389370232) (w 0x184c06480390b9e 0xe9c17c87230c36 0x1eac39683330a5a 0x53c37289930e4e)) (q (w 0xbcc07e847d0272 0x1c3c05988e50e56 0xe7a059c03f0002 0x32439140fd8052) (w 0x76c4c840c9874e 0x1cb42c886b50572 0xc2c19e84d5067e 0x10f422083ed07d6)))) (q (q (q (w 0x1bc00280c50222 0x163c078843c80df 0xfc03783c50776 0x3c64fe852c80df) (w 0x1ca2037c41300dd 0x3ec4e28a7f01e2 0x13b2078c02b0052 0x1274199844b0f26)) (q (w 0x12fc29684850e52 0x1cb453f85910e62 0xccc3354793968a 0x112c372879103ae) (w 0x19ae296849d091a 0xc40eb83331439 0x11bc246802f0dca 0x226429684bf08e2))) (q (q (w 0x1ca23d5cb450e5a 0x1eac398866b1302 0x1cb4078879301fe 0x1c9401f870f168a) (w 0x3c603787270166 0x14b4335cbd3105d 0x1bc39380f107fa 0x1be05987250e1e)) (q (w 0x1f0a078c5e30df5 0x22c41ff82c1012e 0x98c2d086e48bc7 0x3141f98b5c8b43) (w 0xeec18c84b90316 0xa1c2b7856d0792 0x17bc2fd883b042a 0x22f432a864b0ca6)))))) (q (q (q (q (q (w 0x121437287290236 0x1e4e0fb852d091a 0x1bec3c989310e61 0x1e4e29884e30b42) (w 0x1cb23d5c1110879 0x1bc3998793122e 0x1c9401f80050e1e 0x1ab4393406f8166)) (q (w 0x121409b420f841e 0x14bc1158983091a 0xd940fa80790c5e 0x18b42d787ef0bbe) (w 0x1bec29c8bb70c6a 0x1c8c39283ad041e 0x18be21283ac841f 0x1b3415585a113ed))) (q (q (w 0x1ab437d836500fa 0x2edc31687ef0e62 0xb0411e46ad8e4e 0x83c31786ac8f27) (w 0x1e4a107c7250e46 0x16bc5e686fb03ee 0x19ac31a852f0efe 0x1c9c1ff88b1012e)) (q (w 0x4392820f0756 0x18be1e48b5c841f 0x14bc335c48d10e1 0x2edc318898d0b42) (w 0x2b02417c7250f87 0x64452a48718ca2 0xaec4d985d307fa 0xccc4ad81430b76)))) (q (q (q (w 0x118c26484d70e5a 0x8f40d98631131a 0x25c5db86350efe 0x163428881568287) (w 0xeac3938bd30286 0x8f423a82b90e46 0x18b4318877f0fde 0x25c5db89970c6a)) (q (w 0x1ccc41786fb03ee 0x2b020a1c725041e 0x1ba107c2f9111a 0x1c3c059803f0286) (w 0x1e443158ac080df 0x18b43f784750df6 0xeac391854f176e 0x1cb424a852e8287))) (q (q (w 0x2ab437282630286 0x11d437d86310cba 0x1c8c5db862d0fde 0x1c8c35681438756) (w 0x116a15dc7270756 0xff421c462b8442 0x22362088438905f 0x1f2c5bd84550a59)) (q (w 0x129425582ea9173 0x26463f7847491cb 0x11024d9c1131779 0x16bc4c689b317f2) (w 0x10445db86350c62 0x1c8c1f1830b012e 0xaec1e483bb133a 0x2fe4221499d8e4e))))) (q (q (q (q (w 0x18c42d7898d1366 0x267404b8bb70c6a 0x1c9439582bb0e4e 0x162c554858e8577) (w 0x19843bf88768b17 0x130442e846d0a1a 0x11b637282c1027e 0x1bc38780b30575)) (q (w 0x1cb40f585088577 0xcd419984bf0d6a 0x217617c84650662 0x18c44c6865d17a6) (w 0x1c944f786e5176e 0x1bc395870f0166 0x2f9432f406f8576 0x2f0439740b3955a))) (q (q (w 0x9ba15dc70f00de 0x183416e82d90482 0xf1406242418efe 0x7dc5ed426f8a8a) (w 0xb645278732933b 0xa5429b85391367 0x2f043928789133a 0x1e26292868d0c1a)) (q (w 0x2d8422381f50a39 0x1cb4372885d0922 0xbcc5f38ad50e56 0x2f0439283510746) (w 0x1a0442688490e46 0x27de292868b1266 0xade1fe82b70275 0x217411481730459)))) (q (q (q (w 0x1cb43728b47011a 0x2b54062854d0e56 0x145414182f317ce 0x1bec15b89f70746) (w 0x21343e789330f12 0x1a0434580a106a2 0x2f0429287230e4a 0x1439887e71092)) (q (w 0x1c3c037872f007e 0x2fc14f83b282e7 0x9bc0638513084a 0x1cbc2a08733000a) (w 0xff43eb87fe8507 0x14dc2a087330506 0x259c39142838e5e 0xa7e1e483f3084e))) (q (q (w 0x107457583150615 0x1bec06a8bc50e46 0xa7c40e856f0ad6 0x15ba14fc3c107fa) (w 0x107413c830b07ea 0xff41e0829f018a 0xd04025429f800a 0x1b94396803b03d6)) (q (w 0x42c08b8ad517d2 0x2840c5827d00aa 0xeec18c80c50616 0x1094002856f0ada) (w 0x3141dd8bf08097 0xa7c002804b04f2 0x1cbc38781730506 0x18ba025c03f00de)))))))) (q (q (q (q (q (q (q (w 0x1bec341881d0fde 0x45e3918bc50a4a 0x12c08b83f317e1 0x1bc397803f0506) (w 0x1cbc5f081730e1e 0x42a025c70f00de 0xc2c050827d00aa 0xe2c21a83e9018a)) (q (w 0x156002840d0776 0x126c18584b117e9 0x9ac1d0857105de 0x1b3406280a104f2) (w 0x154002840d04de 0xf0c27486cc80ab 0x90202ac0a100aa 0x1ccc16082ff0152))) (q (q (w 0x1fbc49987dd06ca 0x1a34341868b0556 0x1c8c5e285250df6 0xfb4063854f074a) (w 0x1cbc15d872500aa 0x1c9c387803f00de 0x288416e41178096 0x1dfc3e781738582)) (q (w 0x1a3434186810c1a 0x2fa120cbc50a4a 0x3442b7426f8a26 0x45c13783ed087a) (w 0x1c9c15d872500aa 0xfc037872f0096 0x12c393840d0e1e 0x15ca02ac2bb0e4a)))) (q (q (q (w 0xe9405f40d1940e 0x63a08bc40d06a2 0x17c032804503be 0xc401a86b5009a) (w 0x2b543728bf905fe 0x444292868b1266 0x244436680b904fb 0x1a0c3f781170e46)) (q (w 0x1cc45e087250a4a 0xfc037872f00aa 0xfe02587270e1e 0x12e1e483e716b9) (w 0xe9439982410e45 0x2f0415587250fba 0x156063870f0e62 0x2bc15c8095020d))) (q (q (w 0x10435a803505b2 0xadc54b827d000e 0x39c07282870542 0x18342d787cf0222) (w 0x1494392868d0d02 0x1c3c01f80551782 0x1e40468bce80ab 0x1a0c37d87ef00aa)) (q (w 0x2f8c3918525178a 0x1fbc02540558e1e 0x15629280550d06 0x1b345f1826b075d) (w 0x156387851f00aa 0xd442d78acf06f1 0x2f0429287250d1a 0x1c8c08986b5006a))))) (q (q (q (q (w 0x110c5f98bf880df 0x90608886cc822f 0x1a0c3f7836500fa 0x1bc02a81170a4a) (w 0x15602a870f022e 0x1cac3728b0b1559 0x45e205843880df 0x2752135c35506f1)) (q (w 0x157415c87330a6e 0x183414c82d913f6 0x12c36687af0d1a 0x1fbc5ae83e50e62) (w 0x1541e485270d06 0x120c248806e8097 0x1be0dd850680ab 0x117213ec1ab0975))) (q (q (w 0x100c4294283888a 0xaee5ea8364853f 0xd0620184090615 0xf1a1bcc40d0879) (w 0x1b321c5c4050a8e 0xfa41f587310c4e 0x144c2b543c18792 0xc34188837707eb)) (q (w 0xc2c1a9885289d3 0x25c282462789d2 0xb0406981f70182 0xff438784130e66) (w 0x18be1f484390a0b 0xf061f183c10e45 0x1cc41e087ad0871 0xf0638781f70c5e)))) (q (q (q (w 0x18d42d78bcd0a61 0xff406980c1012e 0xfac088843a81a7 0x1224556872a8c5f) (w 0x1e24548872c8f13 0x14b413186e50532 0x21345db8725122a 0x18a430f860d0f3e)) (q (w 0x1cc4366807d06ce 0xf8c1f483eb0e46 0x1bec06984390792 0x12c397870f0782) (w 0x14344d8872a81a7 0x28dc2ae84850e66 0x1e443d7854f1582 0x75c14c82df0c0a))) (q (q (w 0xe8404a8bcc86cf 0xda431485af05da 0x1c8c03e8bb70e4a 0x1cc41ec83e50616) (w 0x1e7c21c83c906ce 0xd9e4268aad0e56 0xd9c36683ed1341 0x168439283410872)) (q (w 0x2ab439584850e52 0x1c3c0ae8265109a 0xd06069804b0e5e 0x14141b3cab711cd) (w 0x123437d872b03ee 0x14c41a086e504c6 0x2134025872f0e1e 0xd06025872f0a5a)))))) (q (q (q (q (q (w 0x11b21e0c0970f25 0x19c22d0c6fb04c6 0x104c02c46718096 0x75c0b480330d6a) (w 0xce13186e5027e 0x14c4019815d04c9 0x12c39783410b8a 0x1e6c39140598e1e)) (q (w 0x1a4c55083e5050e 0x1b9424989e70a82 0x14c401986fb00b2 0x138c069870f0e66) (w 0x192c33885e50b8a 0xce025872f0682 0x2b0410b83ed17d5 0x1c9428289e90872))) (q (q (w 0x192c2f284930782 0x1dfc025872f0682 0xcc26084650cc2 0x11b438781f70ce2) (w 0x1cbc2d0870f0066 0x14c4019870f0096 0x1caa019c04b0e5e 0x184433880330cd6)) (q (w 0xce025872f0682 0x14b4247803900d5 0x22f202cc2630dca 0x1ca43728aad109e) (w 0x1bec338848f092a 0x245c39587c700b2 0x1cbc06980330e5a 0x2f7a02cc70f0096)))) (q (q (q (w 0x2ab432f88cf122a 0x16429a84950dca 0xcc39689170e56 0xce025872f0e1e) (w 0x1b3202cc1a90975 0xf5c1ed87231166 0x75c396406b8792 0x24443d586cc81a7)) (q (w 0xcc417d86130fde 0x1cca1a0c0390066 0xd4c1c5878701e2 0xbec49983410e46) (w 0x12c397803f0e1e 0xcc198803900d6 0x3c61ab80be80d7 0x1c945db87a105f5))) (q (q (w 0x1c3c01c806b01e2 0xbe2035c0330662 0x271456042fb8c22 0x5a455681390e56) (w 0x18442e78791109a 0xdc17e861b0c26 0xc7439686b503b2 0xcc41858bfb067e)) (q (w 0x1cbc019806b0a9e 0xbf2035c70f0096 0xcfc35a803711c6 0xf941ec87230616) (w 0x1a4a1a0c3310792 0x1cac4e284810a22 0x21340b48aad0272 0xbf430d86110b9e))))) (q (q (q (q (w 0x1cb435a81d9006e 0x2fec19f8321063a 0x1c921c5c3310616 0x15bc1ab87230102) (w 0xc242a183c70c4e 0xfc38783410716 0x1cbc03587310066 0xc7c3e2406b8096)) (q (w 0x14b2035c03300d6 0x206025872f092a 0x1cc41a0c3d90d25 0xc242c587331262) (w 0x21c4287438b8e5a 0x124c1c585370a86 0x1bec0fb852d091a 0x101c040872d04c6))) (q (q (w 0x1b94387804b0e5e 0x12c397853100d6 0x184442683668103 0x1bec0fb803505fa) (w 0xd9e246872b04c6 0x1ad41c5c52d0a62 0x2fec18f833f0e5a 0x1cbc38780810616)) (q (w 0x1b9401983310096 0x1e5432f406b80d6 0xf5e26084650103 0x14c413185050df5) (w 0x1f02236c04b0e5e 0x1ccc2fd8233046e 0xc44187856b0a82 0x2ab43958b8d1582)))) (q (q (q (w 0x173c3c8884d02d2 0xbf430d86130c22 0x11b4372803703b2 0x12c397870f07fa) (w 0x1cb4188830d0662 0x1ac1a286b50686 0x224c30341d98066 0x1b940eb84528467)) (q (w 0xa1c298852d06ce 0x2e3439542378ae6 0x1e444268ac1155a 0xdc17e86130c22) (w 0xd9e1c5872c85fb 0x8dc1b382fd0dc9 0x12c397870f03b2 0xc44186830f0662))) (q (q (w 0xd1435a83430e5a 0x1caa019c03300d6 0x1bec39881430f86 0x2edc31687ef08ea) (w 0x1c8c38783a90e4a 0x12c39780330756 0x1ac2a786ac80d7 0xea41d587250e46)) (q (w 0x1094025872f0066 0x25ac39340338e1e 0x2d52025c98d0066 0xcc393870f176e) (w 0x2ab2035c04b0c62 0x1ac242872b0102 0xcc39383330e1e 0xcc059872680d7))))))) (q (q (q (q (q (q (w 0x1e5432940818e1e 0x121439488bd0167 0x1ac37d80810e56 0x1ae01987270666) (w 0x1ccc25f813b1131 0x21345608ab708ca 0xbe430986110f22 0x124c01987270666)) (q (w 0x1ac372848d0e56 0x2b042a08a8c8103 0x184c3088791109a 0x1c9445882f90e66) (w 0x1234249872b0102 0x18c4199806b0dca 0x12e01987270096 0xccc17d8c0f0e1d))) (q (q (w 0x13ca035c0330e4e 0x2e7425f808183ae 0x21343398aad0e56 0x256c06486111266) (w 0xcc39383330e1e 0xf2431c87308193 0x1fc15d87f1052a 0x1b9441f86fb03ee)) (q (w 0x14b439183330192 0x12c03587251202 0x12e01987270e1e 0x2fc5a18bc91115) (w 0x11c033406b873a 0x108420c830b068e 0x7ac0be878d149a 0xd436686b51256)))) (q (q (q (w 0x2bc03c807b0062 0xae41e087330156 0x7dc4cb823d0272 0x1cb401f883f0df6) (w 0x16bc3bf80970096 0x2edc3188bd30c6a 0x2f2c38780330e4e 0x2edc04b86350b5e)) (q (w 0x166423a40c98e1e 0x1cc415588108287 0x1cc20ecc3c90796 0x8de14382ab10fe) (w 0x1cac3e78a6d1739 0x24dc29c821d0c3e 0x87638780330e4e 0x145422c8a5105d1))) (q (q (w 0x129425e89ff0a22 0x76411b821d0e62 0x50c37d8b550582 0x29ec366804b0e5a) (w 0x32439289010e46 0xe401987270e1e 0x150415589fe83b3 0x1cac2648b9c843b)) (q (w 0x24dc30f884d155a 0x1cb45aa821d0e62 0x29ec36680c90096 0xe401987270e1e) (w 0x2ab45a2872a843b 0x11d430f884d0276 0x764399821d0df6 0x12c39689010e46))))) (q (q (q (q (w 0x32439280330e4e 0x17e43c441d98e1e 0x1cb4387803903b2 0x125406b41d98096) (w 0x324480872481af 0x1cb40ec86e5092a 0x1fc058421d8096 0x1c8c06b86290b5e)) (q (w 0x1b94025872d043a 0x1b9424a89f103b2 0x8de025872d03b2 0x125413185f70305) (w 0xc406b86250ca2 0x60e01a86b503d6 0x22d455a8b0f02b5 0x2d1449586391566))) (q (q (w 0x4ec36687310a82 0x21dc14982950e66 0x464143817d0272 0x1bec0fb880d0f36) (w 0xd435a81eb0306 0x1dfc2f782370062 0x87439180d70c52 0x1c940ec86e5092a)) (q (w 0x1c3c025872d0192 0x1cba025c0330e4e 0x1cca064c04b178a 0x5cc1e482ab0fba) (w 0x1f3c4a68b5d0d9a 0x1a04306877f0fde 0xd7c292868d0d06 0x1c9c38788490e62)))) (q (q (q (w 0x1bec025872f0066 0x2b5437240c98192 0x7720adc49101af 0x29fc398855b032e) (w 0x2bc399813b006a 0xae415f82350582 0x16bc3d782d905be 0xa1c34686830c1a)) (q (w 0x14340fd868f0a4a 0x32439184e303ea 0x12c397870f15aa 0x14e430689b28277) (w 0x149433b868d0a6e 0x1cbc38787cf056e 0xa8c02b41738096 0x1a3c14381730e62))) (q (q (w 0x324391813b1032 0x12c39780330e4e 0x60e143884280af 0x7720ecc04b16b5) (w 0x3034366828b0476 0x60c16c82dd032a 0x1c8c271870f0582 0x1454025872f0192)) (q (w 0x60c59787328307 0xf24213853b07fa 0x1c9c56a8bed0ad6 0x1454025872f0066) (w 0x24ac02080e28307 0x1554366853b0d6a 0x5cc33b82870532 0x1e443f981830e62)))))) (q (q (q (q (q (w 0x1a34341868b0c1a 0xfc09d805703b2 0x1c8c3e787a91032 0x2e1c01987270192) (w 0x2a5202bc04b0e5e 0x206402b80070406 0x3243918351007e 0x1cbc2fb80d6807f)) (q (w 0x15e34187910096 0x142c283848b0d41 0x126c19886b503d6 0x1ca422582f914e2) (w 0x1a0c3c880330e4e 0x1caa09dc68b1266 0x4e40a7817388d2 0xc435a81eb02fa))) (q (q (w 0x4ec02a8bfd14e2 0x1c9c025872f0e1e 0x24cc426803f0066 0x1cbc06b80570d16) (w 0x12c39785250096 0x2f84025872f170e 0xfe025872f0e1e 0xa5429c82b71365)) (q (w 0x15aa02ac5370e1e 0x14fc36683f317da 0x32439180550e62 0x2f04392899d0a6e) (w 0x1f3c34187910c1a 0x1bec292868d0d02 0x1c3c025872f007e 0x1cbc01987270186)))) (q (q (q (w 0x134c28140338096 0x12e2678508807f 0x221a02ac2f70735 0xae412d405786ae) (w 0x3261ab839c8187 0x4ee22e8c0508b1 0x96a0a7c14d02fd 0x60e28d817f85a2)) (q (w 0x10fa0cac81f04b5 0x7d412d41d98662 0xae42bc85df03bb 0x6d426341fb8066) (w 0x112c1e48aee843b 0x8de10885de846b 0xbda11dc3c9150d 0xf941bb423d805a))) (q (q (w 0xade1f287cc8517 0x243215dc14d04ad 0x103c58442bf8f3e 0x5162de814485f7) (w 0xec217ec1a50265 0x5340b94367884a 0x16ca0b9c0330272 0xe2e1fe84bf0aee)) (q (w 0x42c08887d30d99 0x11f419382f5004e 0x1194395848708f6 0x145428c85df0716) (w 0xff4019825b03ea 0x183c2e0438b82e6 0x130c01a81410676 0x11a417c82ff156e))))) (q (q (q (q (w 0x2134019823108ca 0xcee34589330d02 0x11f422d84a913bd 0x1cac222848708f6) (w 0x1ccc0c781250676 0xe2c16882cd058e 0x1c9c56a86e502e6 0x1a0c28f803306ce)) (q (w 0xe0c426868d0bde 0x1a043cf8387012a 0x1cb20b9c7250a4a 0x734275817d0916) (w 0x177a19dc033029a 0xb7c366820d0aa6 0xc408c833b14be 0xbe417f844f0896))) (q (q (w 0x1a343068bc50e46 0x22f4372868b1266 0x83629286830f22 0x7e42ef827305b1) (w 0x5042dd85d30512 0x119422781b5023a 0x22f4106872b08d2 0x1e4442681730e52)) (q (w 0x1a3434186810c1a 0x47601982310a4a 0x14dc2bb89990e65 0x5ce25f83fd0066) (w 0x9c416c826d0bad 0xb12106c0330462 0x5040e982dd03f6 0x17840fe85bf0bfa)))) (q (q (q (w 0xcc118820d030a 0x5cc2ef81b50272 0xe0c04a846508d2 0x18343cf884d070e) (w 0x149434686830d02 0x35a0b9c11d0e4a 0x1bec0ff825704ba 0x47604a8033023a)) (q (w 0xcc08e814d01ad 0x1c9406681730e56 0x5ce12e8228823b 0x63c185854b1375) (w 0x116409282e111ba 0xc2a0c2c03308b6 0x12a4253818f119a 0xbb417984cd030a))) (q (q (w 0xd442228a0b08f6 0x616019814d0916 0x1ad422781eb16c9 0x1a0c01880350f22) (w 0x614394852517fa 0x1b94019848b029a 0x126c283418595aa 0x21720fdc72d0896)) (q (w 0xcc40fd872902b6 0x119417c81eb097e 0x1e4442689330d6a 0x1a0c340868b006a) (w 0x614395852917fa 0x2fa456a872d0dca 0x47608e83a50e4e 0x56e12e8129115d))))))))) (q (q (q (q (q (q (q (q (w 0x2f1437d818581ae 0x1fbc1b280790066 0x47439185250d06 0x7fc155822c83f7) (w 0x83457941fd8066 0x4640da81fd0e62 0x112c22784650332 0x1bec0fd872908d2)) (q (w 0x1e44346860d178a 0x1e45ae8681109a 0x1fbc1b2807d0d9a 0x47439185250d06) (w 0xc419d82de83f7 0xbe456a8bfd0dca 0x4640fe87310aae 0x2f1437d844f0896))) (q (q (w 0x24cc3c8868d0c1a 0x1b3403c8b5d0d16 0x1a0c3f7836500fa 0x1cac08e87230a4a) (w 0x61439441fb83f6 0x1fbc1b2807903f6 0x2f1429286fb0d06 0x476019811d0e46)) (q (w 0x24220c2c29505b1 0x25fa0fdc305067a 0x63c489896f0596 0x6f60de84de83fb) (w 0x836234816105fd 0x1eca136c3ab0a59 0x21ba138c3cb0a72 0x116c139c4590346)))) (q (q (q (w 0x1294408856b0a22 0x11a40da8140858b 0x111433f433b88ca 0x97c046822a86cf) (w 0x14e43f0438b83fe 0x21c45f43c18796 0xd5c14f445386aa 0x144c4ea429f87b2)) (q (w 0x12f616489aa88db 0x63a060c79f0181 0x15bc2b581a904ee 0x1b641f9873c89a7) (w 0x5e2279c07b00fe 0x2da2282c0150012 0x12d422f450f86ae 0xd9e24383668a77))) (q (q (w 0x14fe0e4832f09b9 0x2aa2a9c3ff0709 0xa64453455595ce 0x9fc51e4577879e) (w 0x166659080aa8af3 0x1132282c19f0a09 0xa6442145a1893a 0x149456d80b08b67)) (q (w 0x16fe04a85548b77 0x11322e0c15313c9 0x4c417445d38936 0x1786097880a8baf) (w 0x15f22f2c4c91355 0x2cca2bec53907fe 0xc9c17a45f78292 0x17ee26481568bf3))))) (q (q (q (q (w 0x21022fec2610a65 0xeb42fe460f850e 0x189e1f6856e8bfb 0x2b3231cc3711719) (w 0x77c49d465387fa 0xc7e18f844283bf 0x17ea32fc3ff084d 0x1a7c2ae45fb8912)) (q (w 0x2a3c16e46618a72 0x185c2f582148cd7 0x19de1a489a88ce3 0x15ca347c01905d1) (w 0xfa406846a1895a 0xd441d2868681a3 0x9f618d827c8d0f 0x20f2356c25f1481))) (q (q (w 0xc3c274470f86a2 0x17de24585f689d3 0x234231bc3dd0c6d 0x150455947878a82) (w 0x1e3612f8b968f13 0x7ca3c9c3051659 0x2caa0f8c1f10312 0x123c16241f386aa)) (q (w 0x1e861188032858b 0x142a3d4c2610a5d 0x86a3d6c4ad03d2 0xf8440e47b3905a) (w 0x111c28e47c18a86 0x1f1631084688f87 0x2634328820d089d 0xd8430f8625109a)))) (q (q (q (w 0x1f4e18a85728f8f 0x2eda3ebc25f0a61 0x25c01c80ad0f7e 0x1f86189868e8f7f) (w 0x12543d447e788b6 0x1e5e3cb80aa8fe3 0x1ffe199849d11c1 0x15ca406c5410a39)) (q (w 0xc2a40ec4ad0552 0x482416c3d907d2 0x272424041218326 0xc7e18f843c907b) (w 0x10fa41fc40b0745 0xa2a420c34307d6 0x7fc0b9484f874a 0x416089810482e7))) (q (q (w 0x1e5629287950d15 0x21761a2833f0615 0x852438c51706f9 0x121c23d47f98ff2) (w 0x1ba243bc445029a 0x1dca443c7470236 0x502459c71f0fe2 0x1c7a0a0c5d50b7a)) (q (w 0x1e5a2dec7211132 0xc4c3e948cd812e 0x234632888bc8fa7 0x1b3a470c5150ad5) (w 0x239e03f88e380f6 0x219e47e850d10cd 0xaba47ec9e10895 0x17fa484c189031a)))))) (q (q (q (q (q (w 0x9744a845ff830e 0x24ae1648592921b 0x11ea49bc1390901 0x46c0b5493b8906) (w 0x149c54c8168929b 0x25ae09f88ba92cf 0x2b24bfc5390f71 0xd4402a49978b5e)) (q (w 0x2e6c12a49a18412 0x19c40b549b184a6 0x259a338c11b03ee 0x5c17449678072) (w 0x116c43784589367 0x259e09c896690df 0xbd24e4c3e7087d 0xd4442749e18752))) (q (q (w 0xf941a88bc8909f 0x279e428839c93cb 0x23b24f4c1ff04a5 0x25412d48ed8532) (w 0x16e42ea49f18572 0x27de01c816a8b73 0xb7a07ec02d01f9 0x14e42ad42138426)) (q (w 0x18f4426846493fb 0xffc26083330852 0x23ee3f788fa940f 0x15f247cc3c911f1) (w 0x1ee2448c3ff1122 0x1aa44f684ef05aa 0x213432e87af0cd2 0x14e4260849d0cb2)))) (q (q (q (w 0x2ce059844a85ab 0xb7a334c6090cd5 0x1854444466b934e 0x1ee616a8ab68d53) (w 0xbda4d3ca2912fd 0xe8408589ed804e 0x149458083009417 0x28760fc82148603)) (q (w 0xd5410380991379 0x28860da8594937b 0xb5a27ac1d709e9 0xac17a4a2983ae) (w 0x255629c89549467 0xb6251ec0ff00b9 0x28c4504a418572 0xb0c15e85d89143))) (q (q (w 0x176604589b4857b 0xb5a4dac13908d5 0x57c45d4a4f908a 0x6dc233415f85ae) (w 0x104c56641b38366 0x22ee16885e4836f 0x2ff2250c4a10ab5 0x4840b44a518152)) (q (w 0x1fb4386412182ce 0x1c040db870c94a7 0x24ba385c6f90e16 0x297e293868d0b5e) (w 0x149c536c89f0d01 0x128614b84a094df 0x29ee26b82d31355 0x175253ac2a714e9))))) (q (q (q (q (w 0x55423e4145828a 0x1d4c0db87668bab 0xa3c50e4a858e2e 0x15a62b4845e943b) (w 0x24ea17ec01105f9 0x116249dc4450992 0x135c44c4a878a22 0x2a3e2418458951b)) (q (w 0x2a3a54ac4b30265 0xccc57b4a8f888a 0x494254845a9533 0x2d2c52a4a9d8922) (w 0x2ac628682149543 0x1c02141c4870505 0x134444e4ab380fe 0x2af603f87069573))) (q (q (w 0x1f72560c111087d 0x257453a4ac7854a 0xb244b7881a94eb 0x2543f6481b859e) (w 0x7840f3818e95a7 0x11405c818e95af 0x39e15280ed01ce 0x63a56cc1291219)) (q (w 0x243256dc2cd058e 0x68c2b9490d8246 0x2b9e28a89d495cb 0x207a577c89d0add) (w 0x10642ed481f839a 0x2bce20c830a8bb7 0x122c26481e70a05 0x2bde0ff82ba83cf)))) (q (q (q (w 0x23f2580c285031d 0x29440664b078936 0x1a0c3f7836514a3 0x20d444e4b098a42) (w 0x15fc27382d6906b 0xa542ad849f057a 0xcf421f449f8a72 0x2b6c4a4818e89cf)) (q (w 0x25264f183828ab7 0x2df424884a5150d 0x155404a817e93c7 0xf4414e8274950f) (w 0x25bc0b942759486 0x25bc56d8b669487 0x2c2e0ff82291306 0x8bc0918adb0f09))) (q (q (w 0x298c5c88a2d12de 0x5343d18704945b 0x28b437d4a638272 0x2c3e03c83fd0222) (w 0x2e4258cc07d0db5 0x2c644b088c7024e 0x2c2403c8b0f1246 0x2c2c03e86d2961f)) (q (w 0xffc03c8b0f0e02 0x4e44eb8704961f 0x294c129848d012a 0x164428a84bf0a5e) (w 0x1c2438682d10b1e 0x290a382c111145a 0x1de440d8253028e 0x1a8c3b3481b83fe))))))) (q (q (q (q (q (q (w 0x6fc1298095059e 0x8a408c896f028e 0x7fc0ad881b12c2 0x2c2438246a39612) (w 0x206e24985328e0b 0x6e230827d0035 0x294c129809514c5 0x163a4ebc70d05a2)) (q (w 0x1c3416889d70a2a 0x1b7a4ebc3fd1616 0x260c5d28a2d80fa 0x248c1fe807903fe) (w 0x275e03c8b0f13ae 0x2c2a521cb090e5d 0x1ab44554a5380f2 0x49c2a789bf14c7))) (q (q (w 0x2c3e46381ff12c2 0xd02590c44f0ec9 0x111c28e8b71060e 0x2c843f88947091a) (w 0xd060ff835f0a6e 0xd042c082b914c5 0x4640ad8381161e 0x1aac5298961024e)) (q (w 0xe143168791119e 0xd0603c88c7012a 0x28dc1e883cb0da5 0x1b74402875a919f) (w 0x298e1668252900b 0x233c402889d028e 0x1ebc31e8a530682 0x2541c2862d0f3e)))) (q (q (q (w 0x290c11488c7050e 0x1bec4eb807903fe 0xe0c3f48ab68683 0x14740388006870b) (w 0x94c0a687e9888e 0x1e1c51882c90d5a 0x25844c18127145a 0x7fc0ad86a31632)) (q (w 0x1c12351c0791612 0x1c1638680790826 0xe041af83ad0a61 0xd0435187090e0a) (w 0xd0435189231612 0x2b6c4b7890c8683 0x14e447646a3859a 0x201601a8a1a8e0b))) (q (q (w 0x2c2c0418089171d 0x233c35186c8919f 0x260c56d46a39486 0x20243f448cf83fe) (w 0x94c3f4c147029a 0x8a409388cf0d5a 0x290c0ff815b12c2 0x9442828ada9013)) (q (w 0x1b5c04a87a28a0b 0x28e445948cf8e0a 0x53444e88cf0eda 0x14141298139028e) (w 0x2024034809312f2 0x7fc1a0823106be 0x202604a86a31486 0x13044bf87d908d5))))) (q (q (q (q (w 0x1c1436b87f10db2 0x286428e446b8e62 0x24c091844700da 0x22744bc887515b2) (w 0xae409c88c708d6 0x2bdc36481bf04ae 0x7fc1a0835f1012 0x1d9a235c6a31486)) (q (w 0x94c382c2c91062 0x4640ff898302b6 0x8a40ad87e912c2 0x1f664b0812703fe) (w 0x4643ec87050d59 0x7fc0ad89611306 0x1a428280928e0b 0x14144bc80068a0b))) (q (q (w 0x141603481ff04a6 0x4e404a87a30e55 0xd043828505029a 0xd7c52186a308d6) (w 0x141403486568a0b 0x290c1a0835f0e0a 0x26fa282c46b0d46 0x61a32bc229113a)) (q (w 0x2d42d884670362 0xb6c065855d1592 0x18342da884d0d3a 0x243c314861f1076) (w 0x1b7c3bd876f07a2 0x63c16881910572 0x2bdc1438277113a 0x1b240df82570272)))) (q (q (q (w 0x15e400340b583fe 0x2b640918447031e 0x195c05a897910ea 0x1b240df82570296) (w 0x1a8c235850515ee 0x2d60ff83411486 0x38a065cba9130d 0x2d437d40498092)) (q (w 0x61e3e28364816b 0x243a0c8c621156d 0x14ba0d8c3cd11f6 0x49440542db891a) (w 0x98412e87088683 0x20c205acb09016a 0x89c114811900f2 0x11ae266847a844f))) (q (q (w 0xc2a05ac0b50065 0x14043db4505868a 0x1044273450186ca 0x16c6259818e8af3) (w 0x25222dac31305d1 0x1944225462187fa 0xd8424e864e8caf 0x1a543e7897e8d47)) (q (w 0x11744af845a8e0b 0x1ede27282f88f47 0x18d23e2c60d0ce9 0x5c4af4635932e) (w 0x1e2a3ecc45d08b6 0xfac185478b8586 0x193c1b043eb87b6 0x8d611a83608c9f)))))) (q (q (q (q (q (w 0x164a1b0c2a70459 0xba444d47e989b6 0x22ce25f89689013 0x2262467c4d51131) (w 0x84422748b39166 0x1fbc3c885df06ca 0x127403f8bac8423 0x42c29f859291db)) (q (w 0x23ee52082548a7f 0xe0a486c9db000d 0xd0c17447e38fc6 0xd40ed866a9293) (w 0xd143b886c312bf 0xc7c203830b0686 0x25fe1d78443087a 0x25fa4c3c2cd04b5))) (q (q (w 0xf241e886db0222 0xe041af875911ee 0x2c2403f8777052a 0x1ddc05a8965016a) (w 0xd0c221497f9612 0xcc3f8897e932f 0x286e32c846493af 0x2eb23d4c4930f51)) (q (w 0x1fc3968729093a 0x25fc3d489d7016a 0x1eae20987aa945b 0xb6a516ca2d0065) (w 0x1edc5d642db84c2 0x263416d876d08ca 0xd9430f8625109a 0x1c7a3dbc7a90eca)))) (q (q (q (w 0x28b43b987b70a02 0x25fc05a89d700fe 0x25fe258830a8f6f 0xbd424049d78ae2) (w 0x28c61f68ac6945b 0x63a529c4b30ff9 0x96c28c820508d6 0xd0c1854ac795b6)) (q (w 0xffc56687789617 0xffc3994b0f87fa 0x1f8e03f87e29643 0x17de2fb82a5164d) (w 0x2c8e01987f10e59 0xb6c3954b279486 0x11d2595c0331486 0x2c9c05a8b2b0322))) (q (q (w 0x2c9e13085308323 0x1e4410885370469 0x139423242118fde 0x844309865905f2) (w 0x6dc3aa4211975a 0x134a11ac2db0ede 0x29fc26a8a8d105a 0x1c542de87190a82)) (q (w 0xff411a854f0e42 0x12fc2e48a1a846b 0x84454287a90b7a 0x153c1fe82351646) (w 0x1edc521819100fe 0x64605a87e3016a 0x10941d68b270065 0x290c1c0835f0322))))) (q (q (q (q (w 0x846152856e8323 0x8d627689730851 0x1d4a0c8c7a10321 0x10fa272c755173e) (w 0x247a276c325063a 0x24fc32545bd806e 0x29fa2e4c11b089a 0x1ea62a0858d0656)) (q (w 0x1ede0ac806904ad 0xe1a3f1c11b1061 0xa1c10d46358c6a 0x24fe0e18258923f) (w 0x86a4b9c3b50615 0x183c31d4a1b8bde 0x294c52a460f8436 0x294e53f82d3113a))) (q (q (w 0x1172211c1c90845 0x11ea52ac459152a 0x19745564a8589ae 0x54c4c445f58bea) (w 0x108c23e498984b6 0x81412287b5031e 0x25f64be821a8847 0x2a120f3c4ad03cd)) (q (w 0x15ba542c18f12ae 0x2b6c4c44a9587c2 0x2ab6256818e9313 0x14442a28b150ae6) (w 0x67c2814b238ade 0x6e42814b27895a 0x2cb609a82189657 0x25aa599c4ab0615)))) (q (q (q (w 0x12f24b5c2c10bea 0x2cd615282ad09a2 0x4d2595c1c31655 0x25cc2c74b379002) (w 0x12ac25e82c9099e 0x15043fe856f095a 0x2cf62ed8acc92e7 0x142a27bc4f70979)) (q (w 0x1f9c5c64b45833a 0x116a3f3c48f088a 0x116a5a2c86f168a 0x13da0cec86f033a) (w 0x1f8c39444f7895a 0xb2c3f24b4780fe 0x2ce24d80b28597 0x1f8a3f2c3ed0fb9))) (q (q (w 0x2c540c747e380fe 0x1a3a5a5c5110a8a 0x144422c845b0fa6 0x1a3e24784a513fe) (w 0xa924ffc4831711 0x286a5acc4bd09ae 0x135c25e4a1b850e 0x2d661568b5896bb)) (q (w 0xa1c24d8a690429 0x29a626e89aa842b 0x108a300cadb0c01 0x108e3008adb0a32) (w 0x1e022d8c5450b61 0x2d7e19987818072 0x1a4a5b0c07f0be1 0x2a541854b658622)))))))) (q (q (q (q (q (q (w 0x15bc2d88572952b 0x1ea453445b1854a 0x2d9e13b82ae94d3 0x1d825b2cb650ad5) (w 0x12dc2b94b5f96be 0x261a5b4c2a5031e 0xba452a4b7782a6 0x19ae01c866a94ab)) (q (w 0x4e44834b8783ae 0x12cc572880a9713 0x2e5e149866a95cb 0x16c25cdc1430dc9) (w 0x2e6c37d45b187da 0x1aa635480809737 0x26625d0c4d70b81 0x1fdc16f4bad89aa))) (q (q (w 0x2cde59b88f48fef 0x1d603a83c306b9 0xf0e10288cb050a 0x2bda4f2c3a513c9) (w 0x107c5974af784ba 0x128e0cb84a2965f 0x17da4d0c3a71341 0x5545d945f78916)) (q (w 0x2ede01c8afe9767 0x2d343ba8bb983ae 0x2ef612f89510232 0x7fc5dfcb4f1139) (w 0x2ef612f89c3177a 0x2ef65de8485128d 0x1bdc29784851699 0x2ef65cd825f177a)))) (q (q (q (w 0x134a5e6c3c9133d 0x134a546ca7f151a 0xe453b4bcd979a 0xca5e7c3c914ef) (w 0x1a412a4bbd977a 0x8a4097809315b6 0x7fc12f895112f2 0x285c16889b097a3)) (q (w 0x2e624d8c1ff04be 0x20c4311861f02c2 0x2f420b0c76706ca 0x2540df889d0b62) (w 0x17c401c875d0c6a 0x58412f8b8b0eea 0xd7c4d8876f0dee 0x1c820b0cbbd1736))) (q (q (w 0x2a822d8c6f70f7e 0x71c5e645db8bb6 0x23341fe889914fe 0x2bb230fc0970a82) (w 0x123c38b462387fa 0xeb438d87c70a5a 0xd7c21285f1162e 0xf243e346358702)) (q (w 0x275452984d30e2e 0x18d438a84130802 0x16c430f87190a82 0x10044c286e28803) (w 0x5865cd8bbd02c2 0x2a0a200c12f15b5 0x1eda2d8c2ab07da 0x2cc40498189000a))))) (q (q (q (q (w 0x7fc12f89790452 0x254422b85728c3f 0x19aa31ac2ab07da 0x2a0423d466b850e) (w 0x16ac09c845b0cde 0x2edc058859d0232 0x75c01c8485088a 0x25409c8a388f6f)) (q (w 0x227456d81bf04a6 0x227411347bf8552 0x14bc24286ed169e 0x262c37181ff04be) (w 0x20c656d8252844f 0x61c30f81390552 0x7fc12f835f0b62 0x1efc37841878dde))) (q (q (w 0x61c5c5863517a2 0x1bbc4d186eb0a5e 0x1b8c12f81ff044e 0x584280898b06be) (w 0x151455641619736 0x61e152856f0ae6 0x2c20b0c19102c1 0x136c1854191806a)) (q (w 0x136e28a825a844f 0x1bca0b0c1611485 0x283c2ad4501925e 0x4e40ca455b95b6) (w 0x25cc55c84bc832b 0x209459644bd961a 0x187e30186050f9e 0x1b3231acb3705b1)))) (q (q (q (w 0x97c03c883300fa 0x1cbc0b08b9b0066 0x108416987e88f7f 0x121426a81568fd3) (w 0x1f436348cd888a 0x1fc05a87be925f 0x2c9c2b6416182c2 0x179426482c9095a)) (q (w 0x101418547bf8a82 0xf64203843c92e7 0x5865848160930b 0x9ce222827313fd) (w 0x79e2f281e70591 0x26c644e8aab031d 0x128a507c5110add 0x86c31d84a38512))) (q (q (w 0x169c0e788250f22 0xe408d80b115fe 0x1bdc3b3870d142f 0x26dc52d80b09473) (w 0x153c27187bf1472 0xd24588863a8f7f 0x7542d386b70f22 0xe457f80b1039a)) (q (w 0x1bf437387370236 0x7e40a2463b8e72 0x209430b8219135a 0x169c2d581cf03a6) (w 0xe408d80b115fe 0x247a0a2c6eb0ea6 0x169c591811b104a 0x14041f286f30ec6)))))) (q (q (q (q (q (w 0x516231814504da 0x1c2410cc26d0e01 0x1efc0b0863b028a 0x20943c8860e828b) (w 0x285c3b145018236 0x51424487090de6 0x270a0a2c4e30a9e 0x5160a2871d04ca)) (q (w 0xb72307c0950f2d 0xa4458982bd0c3e 0xf52144c11b0512 0xa2430e88d50526) (w 0x5842a7872d1072 0x46c57f428987fe 0x1d9c15ec1d70072 0xa245af43d58eea))) (q (q (w 0x285c3b0461f87fe 0xccc32987808c77 0x187c1ea863b0f03 0x1b821eac6e50a9e) (w 0xf561ea87070be2 0x9b43ab461f828a 0x1d4a3dfc7710e7a 0x20e63b1873904da)) (q (w 0x58441c82bd0f7d 0x1b9c13686ea91ab 0x86437e491f8de6 0x187c48f88d50e12) (w 0x24e210cc14502c2 0x1d5c01c83e50a02 0x187e0b0873d0ec2 0x27da46ac11b1772)))) (q (q (q (w 0xa943c449b78b8e 0x285e3698a7b167a 0x261418f80d10615 0xa1c14986d50222) (w 0x2c42d6860b05be 0x1d4c1d583e50072 0x187c0eb88d50e72 0x1b941ea849902c2)) (q (w 0x136c5e48b9081a3 0xae4143856f0a26 0x16b430582dd05be 0x75c2ce80b10272) (w 0x1c041d583e50072 0x1c2437e87070dc2 0x58410c83d501a2 0xaf438d40d1828a))) (q (q (w 0x34437187170df2 0x18e41d640d1828a 0x51648b84a5058a 0x10940a285f10e59) (w 0x9b43f342198702 0x121425282c5028a 0x5143db87be828b 0x12140b083810432)) (q (w 0xcfc21d40d181a2 0x1b94068872e8433 0x2141aa882081a3 0xf562668508857b) (w 0x1f3224cc01506fd 0x2eb22cec5410d22 0x197c21386df07fa 0xc2c292868b0fe6))))) (q (q (q (q (w 0x1b9452f80d08c3f 0x18e60a9818e81a3 0x17a348c2c3108d 0x3e605d80f910ba) (w 0x1be620880530215 0x1ede25882e108bd 0xe0439f848d0bf9 0xae40ee45fd82c2)) (q (w 0x2c3c14987f5042e 0x2540a682db0db6 0x2c3a0eec3f30792 0x192421387e785b6) (w 0xf240ee80ab0b5e 0x1dc43f988de83bb 0x2b6c2c084ad0d56 0xaec15c82610ef2))) (q (q (w 0x14540a6809509b6 0x1f9c3cb85410a6e 0x77415dc5730ade 0x1de20eec0d10bfa) (w 0x96c0bf82b90c6a 0xb6c10b81f50c1e 0x63a2b9c14d0fce 0xa1c2b941bb8376)) (q (w 0x77a0eec0d103ba 0x6a40c782af021e 0x1b0c12d820511c2 0xb7c16c805b0572) (w 0xf2419882bb050e 0x109c2148031012a 0x1f9c16d80b10156 0x16b43f98605029a)))) (w 0x3440ee85ed104a 0xb7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(13,5111761501465224958596606862622853),(15,1044962122310688903),(25,182),(31,8892393620597305114799),(36,56825896815999337094086789),(37,9408924972659376775344),(42,69521425955105635693084806),(43,120411020517526),(44,1135039063399170237),(45,344404141326080906149207362427611781701652),(53,75263823616290072873836754),(55,8892402629995650343087),(57,972894631594926228),(58,117661972979867),(64,1657386792661942313),(89,15905628240),(90,92914571714612),(95,999917878962176135),(96,227055460081719),(97,824256599484973119),(100,999919528296767638),(101,47834460241940),(102,8120885270),(103,1121523314164293729),(104,76473081297127646855348244),(105,16106528809),(107,1376377),(115,76472675441732034132869265),(120,999919528296767623),(122,8228238735114278961292),(124,557121380504181488981495611528),(126,972895731106242695),(128,9335137996365948010660),(130,8302034716959037333646),(139,9408852908468806017232),(142,1777785),(144,89471284000410158097547272),(154,1720444882952634419),(157,70126147164355531113824388),(160,2140065532221906550823),(161,5704687657),(162,626472924403044530715452932264),(167,70126220762173494038659208),(171,9408961004756541432034),(173,1031424932129874068),(175,792375319181330021054232731685),(176,16979255381),(177,11843025890646184722440),(182,8301953676907440742550),(184,22884286472),(185,846777347407683732),(191,1148518522240155798),(193,1148533915738488982),(194,175930249560117),(195,1139543211641258141),(200,18790645777),(202,11806740463772523429927),(206,71335183677961894102442152),(214,196819493986351),(216,4612194978517299208212),(217,196819494101039),(219,140204712927415),(221,105015844151468),(222,1144046262788145329),(223,828762948898250902),(226,7047444454062500708488),(232,8302034751047723122833),(236,1013431976714305617),(243,9408979020804250853545),(248,131953274978448),(249,1026939476591943827),(253,77078319244940828349309135),(254,1148517422460141725),(260,1121518367436087431),(262,1612468993418141733),(263,138553766846544),(264,1139548159443583133),(265,1441181021038223381),(266,8744607926796794871844),(268,68010268698602297288294545),(270,1648386740367253543),(271,9187523500932721074310),(275,1148549311250399407),(281,2695489),(282,4169459615997507649616),(283,1878068118379864085),(284,1148536114828992690),(285,121504155836510),(286,126457663250599),(288,15100813340),(309,990910679572709523),(310,136904768757973),(311,1130525566757953671),(312,4686036004055785652309),(313,596758434119240263244606505128),(314,4612235516961259692061),(318,138554573168781),(320,454892702778335252),(321,1040457421158686884),(324,5132043879329851051754967949189140),(325,9335065929974743187652),(335,1139534415481462938),(338,139100905914525),(344,1135011022027194523),(345,138551150149788),(347,1148557009039925461),(350,1139529467276009619),(351,27717197911),(354,76473745654667421699965096),(356,140200551833772),(357,17114325164),(362,13245334270803194994789),(365,136904701305001),(381,1148557009375469775),(382,98967322140813),(384,8120827912),(385,18858246152),(399,1013430876934627488),(401,8191295734861366821014),(412,14966202465),(413,1612450301720576040),(416,9335097462319832473769),(432,6678523090535292575892),(433,414379000178327572),(435,1040457421293019305),(444,1013430876934693024),(450,572019281996005463),(453,9187437916045448609949),(455,9408965499558397796542),(460,14966907031),(480,4686036005155297280085),(481,619038331847659695132846284983),(490,8892375605649106927791),(491,69826572509264),(501,123709890871453),(506,139104060408019),(512,1031429330310701221),(529,42207694957195132044009056860709847190),(552,4686036006804832878628),(553,959366236768223379),(565,8892375605650314879142),(566,140202833764542),(570,22817710133),(588,8117540287062857785477),(591,1000371018179327176932072497205),(592,1711436586065633325),(593,37480832969651913400655918),(606,1148557009375125685),(610,1837530228068237358),(617,1139548159443722414),(621,1130507972356915350),(626,9187487456185803374688),(627,8892344075504718569632),(628,1139529467276435661),(630,1013430876330582176),(633,9335133486711153532949),(634,1657386792527724585),(635,9408979020804653916343),(640,126039851738173835412054036),(642,1013429776953229457),(647,1148538315999994054),(669,8449626711987856973988),(670,139100905914420),(671,631424986754742959875395158166),(681,1540300898059345942),(682,8120352788),(685,67102135271650004267352209),(687,3449189),(692,76473007717346079250292900),(699,563017030140936221),(700,1085491220020060320),(702,14093884498193632993367),(709,9408965509455546138830),(714,224854020571180),(715,15385147558008749203476),(716,34088887173140),(717,508960090515759126),(718,140204712886445),(719,5838651400),(720,1603350194404761636),(721,1017933926403367090),(724,55617340012278741486346248),(726,3514649),(727,3547417),(728,76472970819333990231900317),(729,68727597416477),(730,121510263562372),(732,161082346160172),(733,8120336392),(734,180327490592785),(735,10134429716),(736,8781695141208258961583),(737,3350823),(740,3984960646211910934569),(741,68727597834341),(743,3547433),(744,213858904293420),(745,195728975372324),(746,8560329705973257527431),(747,8449563661043385147557),(748,8449599696438547423365),(749,1148555360107856044),(750,8560081976655523119113),(751,27985395762),(752,9335097462319832539309),(753,69825498636343),(754,1148557009375518910),(755,37782510891628420458061844),(756,3121461),(759,3547445),(760,62128916865044),(761,572025878663061589),(762,170980970782761),(763,76473450461721296794624157),(764,131406002446470),(765,1148554810352263394),(767,4648863265240792809516),(768,1040432681274671254),(774,3547457),(778,3023177),(779,3481897),(780,1148538865957093533),(782,3318109),(783,340320752801387181355409468942462952857628),(784,14965989384),(785,235860210229340),(787,1139548159779242141),(789,71335183677961894706487477),(791,8302034751047790600349),(793,124258908332187),(794,4685896367176086364180),(795,1139543211574493397),(796,1040433780786299047),(797,72543961450683292040110100),(800,1873523836016951304),(802,436899745416683537),(803,8120664112),(806,32988570238996),(807,59380406648917),(808,3481957),(809,140204712583263),(811,28522152037),(813,2941249),(814,3481959),(815,1585336894333091927),(816,1945624866401779772),(817,210015244501051),(818,68915560935102388437680265),(820,130579631929373738161274928),(821,103907070386196),(823,3481969),(824,30527590802285351592599560),(827,8892344072205847756945),(828,229254952820777),(829,229255422976036),(830,563012082606710825),(831,8560329705973257527465),(834,3121529),(835,1139534415213011092),(839,9335174030110769184956),(840,69827108929583),(841,9335178533160573698252),(843,153934379532308),(844,76473413595259146662994117),(848,1139543211641372845),(849,563012082607030357),(851,2924585),(852,62129789599785),(854,1121500773102297223),(868,1121500773102297238),(892,8301967182756507205777),(895,972895731307806868),(897,1017933926738911410),(898,14056991010046415265854),(901,6641395388264651079732),(903,1121518367436087446),(958,9335169515514951041052),(959,3547447),(960,77078355877154767646302228),(961,828761848849604741),(962,855785096552554646),(963,9408969982265559056532),(964,140204712763580),(965,1720444885033271343),(966,9408979025201559167157),(967,1144052860663316653),(968,3416421),(969,623994625845600194305648066696),(970,991312),(972,51682885156872),(973,1387155418501275701),(974,9408812373322977894598),(975,3383639),(976,55),(977,8560320698774942154884),(978,463922444504449046),(979,3800452665381587591190),(980,140204712779966),(981,1148541614803320989),(982,9335137996364538290321),(983,3416445),(984,3121505),(985,1535760461839237140),(986,1071984270166614182),(987,9335083949870810767524),(988,572025879736934501),(989,140203706269907),(990,76473413554725100480798868),(991,8855482056472349376596),(992,139102919237789),(993,1126026365982359730),(994,3023169),(995,463926293131075625),(996,959353042293014660),(997,9335115471769868869780),(998,140204713017564),(999,3383679),(1000,3137917),(1001,139101979844796),(1002,8744711522236567945300),(1003,136903694672053),(1004,8560320698774942154901),(1005,846777896961998900),(1006,140204712886460),(1007,436900847076171798),(1008,121510263562405),(1009,55531041890345),(1010,1148557008301424797),(1012,140204511453359),(1013,1148519072331514006),(1014,1148519072331612310),(1015,3416405),(1016,136905372393641),(1017,3514721),(1019,436900846270644272),(1020,1445688469291941924),(1021,1013428677844287638),(1022,140204713017532),(1023,4612194980717128286268),(1024,3137857),(1025,25569378407),(1026,68727060865041),(1027,227057674756183),(1028,623994323909329235074583462020),(1029,9335097462319832473764),(1030,1148557008368713906),(1031,7464798320405253933127126395519024),(1032,1139543212245614780),(1033,2891897),(1034,846777897163399315),(1035,959370087072440467),(1036,117110136283270),(1037,1121522215793655977),(1038,1139543211641315501),(1039,21476401329),(1040,9335025395928627650708),(1041,121510330744989),(1042,3416373),(1043,1139543211641512124),(1044,1139543210634739869),(1045,175930249445405),(1046,139103322218702),(1047,1013430876934635615),(1048,828762948696899750),(1049,9334881264245931221140),(1050,626455090828532136795864113302),(1051,25703202864),(1052,8560316136893681762388),(1053,3514709),(1054,77077544414117043620905126),(1055,9408852905719624155286),(1056,8892344075503711551645),(1057,8120680508),(1058,2629753),(1059,8120680496),(1060,68727597703253),(1061,8120868884),(1062,3383655),(1063,1139534415213011140),(1064,950360688727212182),(1065,9335052421375286984858),(1066,9335065933273479381197),(1067,139103053660317),(1068,1139548159779184797),(1069,7859141737249454137405),(1070,123709689569425),(1071,9224371956933029240979),(1072,9335137996364538290345),(1073,4686036006804967112752),(1074,12987647376048819806288),(1075,68725181423645),(1076,1711436586065690677),(1077,563017031751532604),(1078,37783433305389451108974621),(1079,71335183677961894102401192),(1080,1022438075987951764),(1081,2941225),(1082,1121499673590669476),(1083,1071983720276615337),(1084,27649359932),(1085,139103053717710),(1086,3121473),(1087,572025878327312444),(1088,163284725309476),(1089,2531625),(1090,279249567927812104),(1091,8412679160296561352741),(1092,22012362793),(1093,83023128215684),(1094,1013430876934635727),(1095,732916120596957449859809705992),(1096,572025879535558743),(1097,3449161),(1098,2940969),(1099,53332622835720),(1100,140204713033950),(1101,76171182117838041390874820),(1102,139100905971886),(1103,27716730967),(1104,1013431976379195575),(1105,3449129),(1106,626453277144609765429198618758),(1107,4612235510914550038588),(1108,623994323909329235074650570885),(1109,100615448477828),(1110,1387141674270367780),(1111,828762948898160788),(1112,188025011970135),(1113,9408979010350299668502),(1114,139102919516317),(1115,138004615635100),(1116,626472923960295646400991633556),(1117,1148557009375518903),(1118,195719848173609),(1119,7748447747163028619411),(1120,2687017),(1121,8120926293),(1122,103916332499109),(1123,828762948898046100),(1124,99516339626118),(1125,1126024165750956215),(1126,1148554809681158351),(1127,1148557008704356559),(1128,233652999331881),(1129,6912663593),(1131,563003286044205141),(1132,1139534965237235890),(1133,14020088513050473963612),(1134,108312969494662),(1136,139104060407987),(1137,954848888547090453),(1138,1139543212782297220),(1139,116558701961237),(1140,8855464076159572877366),(1141,563017030878871612),(1142,563012082606972981),(1143,563017030140674077),(1144,1085498367650955437),(1145,1148536114828992693),(1146,279256165802983444),(1147,68725651447861),(1148,193528878473313),(1149,11806744970122809753660),(1150,7248584712),(1151,1085498367650930864),(1152,136904768676053),(1153,563017030878797872),(1154,1121523864994226360),(1155,162730942472230),(1156,103915929854108),(1157,819740899793092629),(1158,7342632904285098229892),(1159,1531292598487195668),(1160,186925366026269),(1161,140204578291884),(1162,136904298913976),(1163,136905372786904),(1164,121504558489687),(1165,21542125576),(1166,1067457028019355804),(1167,8560045920915770998824),(1168,9297978721614351212598),(1169,98966516178965),(1170,53332622893136),(1171,62128917299287),(1172,69825498636329),(1173,9408965508355497320620),(1174,117661771554950),(1175,756690505009790997),(1176,572025879736541237),(1177,3514697),(1178,115457101795692542446780460),(1179,1071983720075411495),(1180,27917451272),(1181,1148550411634647206),(1182,175925887311889),(1183,8818399452329718177942),(1184,76171587973225411937550522),(1185,75868175800576053846638739),(1186,27917623316),(1187,136904768413877),(1188,8892344070006422151300),(1189,18791718932),(1190,10920927384338698674184),(1191,186926976696405),(1192,846777897297813668),(1193,8560320698775009263749),(1194,14093884498193834369118),(1195,1040433780048076967),(1196,233653804998664),(1197,180327491051561),(1198,8449437548707872874653),(1199,62126433665041),(1200,1121496924677243028),(1201,50583239565320),(1202,68725986992181),(1203,91817341485097),(1204,60480052453398),(1205,572013781216305193),(1206,508960090381525012),(1207,103915996954781),(1208,1080956276055875593),(1209,1148541615004565708),(1210,7584096348),(1211,18790817814),(1212,1121499673590669445),(1213,62128917225501),(1214,1265544484197007380),(1215,1139541013222342862),(1216,136904701681880),(1217,828761849185280148),(1219,824256600089084054),(1220,619039842045572910599080485014),(1221,5704589332),(1222,3481929),(1223,62128917299208),(1224,27985092661),(1225,136904768757975),(1226,14967038156),(1227,8892344074404938490016),(1228,1148555359906676919),(1229,50583374045206),(1230,67078329917493),(1231,50583239311380),(1232,9187514498681872752846),(1233,572010484829167636),(1234,113263389155483),(1235,38388006967746290587762736),(1236,1013428677844271264),(1237,140204713033918),(1238,10920927384338228887560),(1239,62870636653085369849487502),(1240,1139531664151920812),(1241,116561924366485),(1242,196823789453415),(1243,228701640138788),(1244,9371909852130196578344),(1245,1126024165952250003),(1246,117110270566547),(1247,76169374120719644240347284),(1248,136904298897592),(1249,136905372786872),(1250,1121523316177813670),(1251,66497856833787026402869393),(1252,8302034749398522790045),(1253,25569362021),(1254,623979512796944334466520883333),(1255,1013430327178879174),(1256,972895730301067411),(1257,118209782145156),(1258,140204511600830),(1259,76473782494107425654292668),(1260,8892344072205848141984),(1261,896317493198864519),(1262,6936804534663689461894),(1263,1144046262788087982),(1264,9187491977934352736390),(1265,9335137994716076343465),(1266,1139534415213011077),(1267,67103352950426848959185046),(1268,855785096552554662),(1269,8302007725051778171037),(1270,126457663250575),(1271,56630687752233),(1272,824256599484260375),(1273,828762948695810071),(1274,8781474434586324025489),(1275,162730942472228),(1276,8523251547150365376687),(1277,572025880273715260),(1278,1711437685778645052),(1279,1085497268072390820),(1280,8855473099851636269140),(1281,563012082607030325),(1282,140203706310846),(1283,572019281996030039),(1284,9408852906269715513494),(1285,569519521424225365397653946518),(1286,8523224525002509566087),(1287,139103456428220),(1288,1135011021691650204),(1289,8449437547608159715461),(1290,1076461478293684399),(1291,77078356093388578427240476),(1292,76473819184913246393303190),(1293,1950162546057314324),(1294,1387177408666705956),(1295,563016479579283476),(1296,1842033274382549031),(1297,1148555358832672879),(1298,131951059410985),(1299,1017928977191755954),(1300,1441214007326769193),(1301,828762948696850495),(1302,71939609680763667063554182),(1303,66528037576798),(1304,1148557008301310109),(1305,117661570228375),(1306,1080961229026295973),(1307,1711437685778513980),(1309,9408978992213794414773),(1310,57732701861173651116753032),(1311,116558702747783),(1312,21476401212),(1314,1071984270167023814),(1315,9335178529312350109893),(1316,1720444885033402430),(1317,1135007172124975158),(1318,1148550411030347948),(1319,66524614721584),(1320,8120885269),(1322,5132024103121443089840328007811204),(1323,125355601207437),(1324,544968543817842708),(1326,9408668240540568223894),(1327,8120508436),(1328,66528037290001),(1329,828762948696924326),(1330,8892344075504718643407),(1331,5132068672287809267906468764098770),(1332,9408979020254427988142),(1333,193528878342238),(1334,25300811863),(1335,8120942679),(1336,22012502033),(1337,846777897163571333),(1338,4462585730052859261148631011664020),(1339,50583239467028),(1340,50583239368712),(1341,140204712976559),(1342,136903627808952),(1343,140204712902846),(1345,76472970796818191319736488),(1346,77077581330138582339649705),(1347,9408663734191356059668),(1348,1130522268155822230),(1349,25568968752),(1350,9408979025752053498076),(1351,1085497268072390852),(1352,175929444237353),(1353,175934544945193),(1354,9335178514467265151133),(1355,118209647976595),(1356,66528037576796),(1357,544961945942654984),(1358,1085493419445690537),(1359,140204712845502),(1361,1080994217999442092),(1362,1148540514956067020),(1363,846776247694557221),(1364,1080995317645164735),(1367,8117540287063797440669),(1368,1387176309222187044),(1369,1008905279020638229),(1370,140204713058479),(1371,196821105123431),(1373,9408979020254428250318),(1374,1080962874132307989),(1375,195721459277925),(1376,1013431976714698909),(1377,14020097521898996146236),(1378,138553766912113),(1379,72846340961463739788607638),(1380,208915598639163),(1381,1116978477884440637),(1382,140204712902839),(1383,18791702536),(1384,9150431836806961201300),(1385,1148519072331612183),(1386,991273),(1387,132503634845865),(1388,1031427681043259561),(1389,12819292332),(1390,8120352776),(1391,140204712845495),(1392,1135029716073300092),(1393,9408924972660920287408),(1394,9335097462319832858797),(1395,140202833592499),(1396,8120508438),(1397,990910129817288852),(1399,1139548159443640494),(1400,175930384293947),(1401,140202699505868),(1402,1004420926618452022),(1403,1040432131384615062),(1404,18791718953),(1405,1026906483659022357),(1406,18791702569),(1408,75564874335436931207626906),(1409,9408924972660920205478),(1410,968378385771675814),(1411,15905628168),(1412,8120885333),(1413,1085491219885859022),(1414,1148557009375109293),(1415,76473708499910564254572631),(1418,8892375605650314944687),(1420,1116978477548609557),(1421,9408979020803646873781),(1422,999917329072046230),(1423,2941209),(1424,139644487065687),(1425,76473450466230945212498103),(1426,139105066926284),(1428,8412688192243149996164),(1429,1085497268139057319),(1431,1148557009375387829),(1433,1139543212782469326),(1434,9408979020801432281245),(1436,1220616),(1437,1148557009375371469),(1438,140204712755383),(1439,4686035998008270356540),(1440,1603336995969769511),(1441,1121517267924459668),(1442,596758434119231254397359390888),(1443,125350030254121),(1444,8892267488468502978700),(1445,76473819441645366543835308),(1446,77078356174455570743861416),(1447,1040432681274720431),(1448,6789217068525882155156),(1449,7859141737249454276765),(1450,1026920227353051177),(1451,963856087936311317),(1452,9408979015303874142365),(1453,3080440),(1454,9408979015303471423660),(1456,508960089911500841),(1457,130307430326404),(1458,9335178533160573698257),(1459,860291444757594268),(1460,9335043405927480148125),(1461,118207634522244),(1462,131407076188294),(1463,1013431426489106636),(1464,981902380739747991),(1465,131404995559591),(1466,193520556818449),(1467,1040432131183337622),(1468,9335178524913900683425),(1469,9335065929974743072916),(1470,1139548160853319900),(1471,69521204589670402033369222),(1472,68915560935102388437680260),(1473,8892375604550803300525),(1474,9187550532977523703905),(1475,62126433837076),(1476,162738928484393),(1477,136905372770488),(1478,1121526065091354820),(1479,100615448576132),(1480,12282159236),(1481,972895731307823254),(1482,9187519006128649724039),(1483,238717171281403924),(1486,1121527164602982497),(1487,136904701681848),(1488,9408884439714383716527),(1489,8265136760400524206236),(1490,9408839377876499710124),(1491,22012633105),(1492,27716673558),(1493,1139540463198052540),(1494,9408965504507206820023),(1495,8449437547608159789189),(1496,7969961830873688367239),(1497,1040432681274720391),(1498,572025880273862718),(1501,180336082034897),(1503,76473081337668846038196402),(1504,8120885303),(1505,1720506462113882237),(1506,8120868917),(1507,1126026915805282482),(1508,990910679573217413),(1509,18791858198),(1511,121501739458580),(1515,1148550411030347951),(1524,8121098337),(1527,1148555360108077278),(1532,2687185),(1533,132506252427473),(1534,991240),(1535,1148550411231813822),(1537,69827377963058),(1538,1067452079008948356),(1540,140203706147006),(1541,140203907473598),(1543,27716673591),(1544,959353042293112966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34402d82db0eb1 0x16c16d870880b7 0x1e7c2a9405b81a2 0x16e02d803283bb) (w 0x11ec33f8b7713bd 0x5342b78a0f0a2a 0xaee16d872e83bf 0x64401a83370605)) (q (w 0x1c44246826c8607 0x58402d82bb0e3a 0x584391405b81a2 0x1b4c32f86de8577) (w 0x2c8c2a9c3c907e6 0x1494149868b0fe6 0xffc11d457383ce 0x8ee380870d1646))) (q (q (w 0x160605589f105b1 0x17bc2fec21703ea 0x15cc346860d0b5e 0x79c0a6823b0a4a) (w 0x7342ee423b8576 0x4642b9c2df0162 0x16bc2f785dd8436 0x534292868d0c1a)) (q (w 0x21842df8ac68c1f 0xffc40984290662 0x53430787010e1a 0x79e11d828703ce) (w 0x277c0e3894b09b5 0x15bc507847b0cfe 0x1a342d7814d0aa6 0x1b4a11dc68b0fe6)))) (q (q (q (w 0xfcc1ee860f8c3e 0x1ff42b783190792 0xaec149823b0a82 0x18340a685dd0a4a) (w 0x149434685af0bde 0x8ec14385dc8477 0x1a3430685af0bde 0x28ba11dc14d0a4a)) (q (w 0x814543461f87fe 0xc2c1f7859d031e 0x2b3453d84210832 0x1c04383861f0e1a) (w 0x79c0a682bb0476 0x1494403868083cf 0x17f614985fc8477 0x79e06881e700b5))) (q (q (w 0x20a42b785791649 0x187e36783ed0222 0x187e30f83e51645 0x19261f283ed0d9d) (w 0x19fc0e3861f13bd 0x15bc50784db08f6 0x17741438649029a 0x17f40b080ab012a)) (q (w 0x1a342f7860d0b5e 0x17760db814d0a4a 0x21840c883490d61 0x187e4a5814d158e) (w 0x40c18a80d506f9 0x238433f81c902da 0x2ddc28c851b0f6a 0x44415682a515b6))))) (q (q (q (q (w 0x231206ac3e5029a 0x24242c08573040a 0x5340ef828701aa 0x187c2df81b707ca) (w 0x1494346860d0b5e 0x3560b085dd0dfa 0x61c0f5834907a9 0x28c42ce8b5c82db)) (q (w 0x35402d41df87ca 0x18d206ac1e701a2 0x1b4c36f828707fe 0x2f241758b690fa6) (w 0xb1c269851306ee 0x79e12d8b770572 0x145428d8a6711c1 0x183a0f3c55303ce))) (q (q (w 0xf241f983dd07de 0x2f245b18570858f 0x85c14382c706ee 0x15040bf81f50a36) (w 0x17f40a6894b03ce 0xe041d887230df6 0x18340a6851f02c2 0x1fcc34685ef0b5e)) (q (w 0x3a20f3c5210d16 0x5dc1528045147a 0x95c5bb8adb02ea 0x3e2074c14d04b6) (w 0x1ad207cc0410222 0x17f4324811101d2 0x6440b085ef0c1a 0x148434685af029a)))) (q (q (q (w 0x17bc30685fd0d9a 0x534290868d0b5e 0x85c143856e81d3 0x192407481f50a2a) (w 0x16bc2f7860d0bfa 0x5840a685210d1a 0x148434685af1296 0x79c37d805b01a2)) (q (w 0x35406884870916 0xc34175405b80b6 0x15042098a8c81a3 0x16e02d803281ab) (w 0x3a6164820504b5 0x1de20bac1f9042d 0x1e8402d417781aa 0x86c0c982de80b7))) (q (q (w 0xfcc10841e78522 0xb1e08e872e8423 0x1f2a1eac31d0615 0xfcc410837f0d32) (w 0x142404f892c8aa7 0xab40f084cd158e 0x122c59185f7030e 0x1b322b8c3f3029a)) (q (w 0x84c0b5457380f6 0x1606170830a8427 0x28b22dfc153030d 0x18042bc8519013e) (w 0x54c0c48111169e 0x294402d45dd899a 0x9a42ee45f78e5e 0xca2b8c1870ae2)))))) (q (q (q (q (q (w 0x183e2fb85dd85b6 0x187e1d589810f79 0x17dc02d80790e4e 0x2d2c583856a8c6b) (w 0x61c41c81890cbf 0x1b4c0a2803907e6 0x12241d58265123e 0xe0431a89171386)) (q (w 0x1ec2fb851f02c2 0x263a31ac60f00b6 0x77439680a907fe 0x2bc4b8842883bb) (w 0x7741ff863d0b4a 0x108c29588208cff 0x6245bb86010a36 0x1b64360810f01ce))) (q (q (w 0x10a41e483350666 0x18f433f8095084e 0x15d403c838103ba 0xcc1ff842500f6) (w 0x18d430785f700b6 0x16fc3d68ac681cf 0x2dd446086c70d5e 0x2f2c1e48331012a)) (q (w 0x184431e84270852 0x122413288070b4a 0x18d41ff80e71386 0x183c02d807b0bee) (w 0x245c30f40e78576 0x39c37d41dd8756 0x1b7c0db86d281cf 0xfcc06681768577)))) (q (q (q (w 0x5de0ef8778819b 0xdfc2a983530b01 0x167416487a91042 0xe04066875d0762) (w 0x39c03c86cd07e6 0x352066c05b00f6 0x1b2c390871507e6 0x16c03d80e7019a)) (q (w 0x77e15d86ca819b 0x5de0ef8bfd02ed 0x9540bf814d04d1 0x2084168851b0577) (w 0xe040bb875d0762 0x5de0ef805b00f2 0x5dc39080d50e29 0x25405481df07e6))) (q (q (w 0x16c03d80e7019a 0x19243d540a98f42 0x1d0c3678737075e 0x39c0b083810152) (w 0x842054c05b00f6 0x842066c54114f6 0x15041f9859d16ba 0x5de42f830a81ab)) (q (w 0x2fbc17d84ab12e5 0x1b4c0efc541056e 0xfcc2b843358dbe 0x1b14245816c8847) (w 0x5b601c80350dee 0x108c3908097015d 0x5b434685af0702 0xcd43bc852507e6))))) (q (q (q (q (w 0x39c02d807b0152 0x1d720b6c0a903be 0x1ec19a816d019a 0x33607380a900b6) (w 0x1c440b6cb351051 0xff420280c10616 0x15045f782fb0d02 0x1d0c36787370a4a)) (q (w 0x58405480cd0e7e 0x2a602d807b01ce 0xc2a060c0e70e65 0x4c17180f5175a) (w 0xb4415d837f1722 0x20841a9851b0a82 0x1e421283810762 0x2a4060857307e6))) (q (q (w 0x13542c040a980b6 0x1c8c05480328183 0x173c10940a982c2 0x186c4ad40cd8c1a) (w 0x77e01c81d7019a 0x7743ae82db0dee 0x197c3b3421380f2 0x12240c381450312)) (q (w 0x84c37b87750072 0x1b7c1f9838105b6 0x39c02d80a900f6 0x5143d08720828b) (w 0x77c363414581ce 0x285c06a807b0db2 0x1e40ee807b1176 0x108444c40d585b6)))) (q (q (q (w 0xca109c4d503bb 0x2a402d814501aa 0xa943c48a948153 0x1b3c2a08a7b0426) (w 0x39c0b080a90e86 0x16e37d805b00f6 0x1fda054c4bf0469 0x1aba06ac33303ae)) (q (w 0x136a073c1d703b6 0x81448e4145859a 0x136c12d856f0ad6 0x1204197802e8427) (w 0x13402f402f85e2 0xaee2ca84c4846b 0x86a171c2eb0515 0x1df42b743359106))) (q (q (w 0xdda211c2870526 0x9ca213c3dd06a6 0x131625282738906 0x1472295c0790aa9) (w 0x67c283455386a6 0x302c57944ad895a 0x2cec2a084d314fe 0x133c0ee4571956a)) (q (w 0x134a0eec57110f6 0x1e922b8c54105a6 0x94c12a8139012a 0x238410a856e8ae7) (w 0x85612d84db03ea 0x165623488731359 0x1ec2fbc97d0161 0xdc422c46018526))))))) (q (q (q (q (q (q (w 0x278c2a185808c1f 0x150c5be461f96fa 0x2e3426583710b02 0x18d648b84a5173a) (w 0x197e3d383fd1165 0x2cec58685410bb5 0xc7c31b8b0a8bb7 0xdda33fc3e50886)) (q (w 0x2cec59e46998a26 0x1d542b885e48d57 0x126c35587150b92 0x2fba2e4c7010f9a) (w 0x27cc23445e5880a 0x1e7c42683890d57 0x2b5c01f818e8713 0x129428885450682))) (q (q (w 0x2ccc3e5403f8922 0x15c42c843418c6e 0xf945e482e28d63 0xfe01f861e85c7) (w 0x172230fc0690121 0x17263f886eb0f1a 0x19c43808a7b1361 0xe404b865f0eaa)) (q (w 0x1e24143859d0ea6 0x197e3ab86eb03ae 0xe408d888102d5 0x197c38a878d0e02) (w 0x1d5c3a986eb03ae 0x180232fc7cd0936 0x159c28e46718236 0x144431545678452)))) (q (q (q (w 0x2df45c58811058a 0xb8a162c48f094a 0x144c145462b8a26 0x2eac2b78b630d8b) (w 0x1c06111808f0dfb 0x17aa383c4f7056d 0x18435745eb91a2 0x34009832d006a)) (q (w 0x13fc5b1843911fa 0x1f2c5bd833d0936 0xc2a386c3e50682 0xf9425584fd111a) (w 0x1384283477d8c6e 0xabc18284e9033e 0x144c2a2890905c6 0x1df45d5856b01be))) (q (q (w 0xf9433f87070e1a 0x5ac0ea86b4855f 0x4c19680610072 0x13fc5b18439001a) (w 0xd043e58b7b067a 0x46c1d583e50a5a 0x2de2196c6790b8e 0x110c32a85131436)) (q (w 0x13f422682e30872 0x46c1f2849b0956 0x13fe2f5821a85c7 0x1e41718bab050e) (w 0x14b4157811b065a 0xeac48b89c104ca 0xcf43108438855f 0xb8e1d583e50682))))) (q (q (q (q (w 0x2232196ca2513ed 0xf941a085eb867a 0x18861f287008683 0x1bb401c8b3905c5) (w 0x2d94274862a8cff 0xf9445c44e987ca 0x291c21347018756 0x115436244278a86)) (q (w 0x11561f28bab0ade 0x16044bf83f50515 0x1154136428b87ca 0x103c46743f58756) (w 0x115640e89b0881f 0xb72362c26904b1 0x174c3e64707839e 0xb0c38345d38236))) (q (q (w 0x78e0f1818e8e0f 0x94a386cb9104b5 0x1a642b7477d82aa 0x11942a08a228d33) (w 0x2134019873305a2 0xffc1fe85290d02 0x16c395878d94de 0x2bdc15f86808f2f)) (q (w 0x1e34019872b0a52 0x116215fc0d70f2e 0x1e361a58311061a 0x47a2fec07b0bf9) (w 0x86c0d781f90b72 0x191c16c821703ce 0x17bc306829300f6 0x113a08fc5250d1a)))) (q (q (q (w 0x19e439445b98232 0x11b62b8846c8f2f 0x1c9a2b8c09f04b5 0x20bc1c147a5857e) (w 0xf945dd811d0f4f 0x1a043cf868b1266 0xada3d6c7a50a52 0x1e94399844b0936)) (q (w 0x1ca429486830f22 0x1f9e55b872c8f97 0x1fd62948681109a 0x2df23d6c7ad0f96) (w 0x89a01fc3e5007e 0x11b420986b10c32 0x12c40db86cb1462 0x112408f83e5056e))) (q (q (w 0x5743d28bc10e66 0xfc3fa87ad01ae 0x6de06b87ad0f4a 0xa1c16c82b91069) (w 0x2540198ad904ba 0x153c607870b1752 0x1a04346860d057e 0x21340db87e70a52)) (q (w 0x1e9401f85290d02 0xfe39580d70f5a 0x5542b841b780b6 0xade12e89e8844f) (w 0xada15fc2b91085 0xa8c4ab803315b6 0x5cc01942b78552 0x35c0db803f056e)))))) (q (q (q (q (q (w 0x25457b803282e7 0x14a434685af0156 0x6dc01f817300f2 0xb9c22f403f81ae) (w 0xe1437b41738262 0x1bac37789b90de2 0x281c39041b78702 0x2c3c06a42b78e36)) (q (w 0xfc38e84230ee2 0x13cc09c821481ab 0x18ec08d859505a2 0x1e6419980950ec2) (w 0x108e01c854f112e 0x108a2b8c1df0be1 0x35429782650ca6 0x1e0206ac5410dca))) (q (q (w 0x1da4377871903be 0x1e840ee849701aa 0x172432f869281ab 0xe433886d307e6) (w 0x1d4c37587590e2a 0x1e8401f854101aa 0xb74251844c81ab 0x227c301864b05b2)) (q (w 0xe42ca813d0236 0xae448c8214827b 0x1e6404a8733027a 0x4e42a784e30236) (w 0x1ca459080390b2a 0x776372872b0066 0x1e6415c80950429 0xffc09e84f30272)))) (q (q (q (w 0x1dd431d811b0b2a 0x15c401c854f0ec2 0x77c144413d856e 0x4f43af876f0ed2) (w 0x167a09ec1dd036e 0x61c1668215012a 0xfcc2ca81390236 0x6de01c86710da6)) (q (w 0x75c55b887302d5 0xe40db84970f7e 0x1bac3ae87150236 0x35409e87550ea6) (w 0x3563d0803f02c2 0x1bea09ec5710e59 0xdc32040d581aa 0x1b0c08d867903aa))) (q (q (w 0xabc37640378ec6 0x24e20dbc03f0de6 0x19fc171867900f2 0x12fc4fa41dd8072) (w 0x5ac2328187039a 0x171c32c86db0272 0x19e43388595006e 0x7743b1871d0236)) (q (w 0xfc0db803913de 0x247a01bc0d507ca 0x2adc3bc41b7884a 0x17143c8884d0ba6) (w 0x46c0eb816b0b8e 0xf9401f87630ee2 0x5840db826d0072 0x35401b8497007e))))) (q (q (q (q (w 0x9b41578496806f 0xfc01b876b0ebe 0xd0c3d3403781aa 0x17ac2d2830b0f3e) (w 0xe417180790162 0xeac13684970c6e 0xf9401b87090dc2 0x21e201bc03f01aa)) (q (w 0x3562b983890572 0x1bda0dbc03f0e5d 0x29ac54141dd8bb6 0xe2406a82870c7a) (w 0x178c371825f03fe 0x35637581dd07fe 0x4e40578b1f08d1 0x2b6c0df8253012a))) (q (q (w 0x7760ff881d08aa 0x7741b9836b0acd 0x77e12f87d703fe 0x27bc01c85db0e42) (w 0x7741b988c6842b 0x254019825f0fae 0x111c10a83ff0f32 0x1c520eec039006e)) (q (w 0xe422381dd03be 0xdc0db80d513de 0x225c587871c81ab 0x1dc4199803913de) (w 0x77601f87590de6 0x7740efc9470065 0x1cac01b80d5092e 0x18841a087bc81ab)))) (q (q (q (w 0xdc0db83ab1382 0x77c02d403781aa 0x35601b81b70912 0x94c0a988191149) (w 0x16c12f81ff0d5a 0x77601b82b90066 0x1b9401c80d30b51 0x77401981ff04be)) (q (w 0x6dc06a803700b6 0x54c44e89dc806f 0xae43c282530efa 0x241a069c1ff0b52) (w 0x16b430b860b032a 0x137206ac1d70b56 0x70c23b8195864e 0x164428984db0746))) (q (q (w 0x1a1429141dd8b1e 0x8560478a1283bf 0x115c0d384f70971 0x28ec43a87fd0f12) (w 0x28542834289928e 0xade04a80ac855f 0x96a171c4cb1489 0xbdc1d143419712)) (q (w 0xae4051825486d7 0x9c624e827086e7 0x10ea10cc4110431 0x1ffa191c4110646) (w 0x276c17a4389879e 0x11f412b84cb072a 0x18dc1a7441188f6 0x15aa211c3070612)))))))) (q (q (q (q (q (q (q (w 0xd3c5be87630166 0xcc42a183070612 0xf6421e81130872 0xd3c27e852c8167) (w 0xf642b583070612 0x1f1427844558a86 0x10e422a80b28947 0x2ce1ec843d0226)) (q (w 0x58422ac03f0e45 0x1adc01a83008973 0x44c05983310846 0xc061ec8439087a) (w 0x1b4403e80350b75 0x3bc06480358d72 0xc0408880b30972 0x3261ec843d0226))) (q (q (w 0x12e4064829f0069 0x44c18081110166 0xeba01ac3d9087a 0x1c9428f8035007e) (w 0x2cc1d287228167 0xb412d40b3806a 0x116c0d2886e8193 0x111431c848081df)) (q (w 0x74620481d0834b 0x11e201ac4030069 0x1c3214fc4d505da 0x102c53f430183fe) (w 0x1114242847887b3 0x37413c82b48847 0x81c04e807681bb 0x44c33b427986b2)))) (q (q (q (w 0x2ce20380b28973 0x1d0226ec48508b9 0x75c4d344f38cfa 0x25403c88c689ef) (w 0x53a057c0af0162 0x2a920a7c261091a 0x123c09d448d8836 0x13f625289fe8277)) (q (w 0x117a291c3450c5d 0x133c1b545678962 0xdae2c785910a26 0xb722b9c31d05ed) (w 0x75c4ad85958466 0x1696187843c8b3f 0x1bf22cac5951181 0x13a4048844301be))) (q (q (w 0xb7a2d4c3e50f7a 0x13b417a41db83b6 0x16a61d285a889db 0x137a2adc0a30ab5) (w 0x70e23e84790386 0x38a2ddc3a706f5 0x104c5d245c5808a 0x143443545c983fe)) (q (w 0x100c05f45d394b2 0x14741e2830a8bb7 0x1622f5c44505da 0x5cc568845d0906) (w 0x11140ad82e70262 0x186645b845e82b7 0xd4c4eb46218442 0x88443d837d0a26))))) (q (q (q (q (w 0x58402d873f044a 0x114c1aa86328c5f 0x13642c0862e8c6f 0x15142a1818f034a) (w 0x11f422b856c8c5f 0x18bc4dd800702aa 0x8840978131088a 0xc02133c12904ce)) (q (w 0x1c0aa830195b6 0x154e2a385528c5f 0x2a4231cc65b1521 0x158614c856110fa) (w 0x18ee1d587010f79 0xc2a24cc0190931 0xf7e1ef83f10f26 0x123c320c4a708b1))) (q (q (w 0x6400a85ba8cb7 0xcac1d045bb86a2 0xf8c4cb465f864e 0x66c0cb864687c7) (w 0x1ec14e821a832f 0x1a342e789f68337 0x39415880ec8cef 0x19e61a887fa8563)) (q (w 0x23d226ec44509b9 0xa6416081f700f6 0xc1418483f88cff 0x1a161ff8b3e87f3) (w 0x127429c89cb11b5 0xd1e1a38b488d27 0x11a2358c0010121 0x21430f46e1912a)))) (q (q (q (w 0x279433c863b0b52 0x45422145a98752 0x15861e885608cf3 0x10f4221840317f5) (w 0x13d630a84f48807 0x2dba0ecc3c903b1 0xe9420189d907c6 0x100e1798bb087c7)) (q (w 0x18ca30aca051709 0x2ec08446e380ea 0x11ec01684ec8ddf 0xb624284450846) (w 0x3c628780f105ed 0x1e72211c0a30745 0xc76190831d0f76 0xe8a287c41d0615))) (q (q (w 0x2262127c51b049e 0x133e26786fd8836 0xe7a2adc10f0ab5 0x27412b439f85e6) (w 0x1e4455f4701840e 0x1c2e04587c88e13 0x826104888b0e1d 0x1ac2386c2e11329)) (q (w 0x24cc53846b1800a 0x18a3b4c5290d16 0x151c2c54063809a 0x1df61738aea8ed7) (w 0x163c26981c71131 0xe9c03547818a82 0x45421d406b86a2 0x1e660e384de8f27)))))) (q (q (q (q (q (w 0x1e96009831705d1 0x67e13b819f0375 0x2040b484bf126d 0x26d458241bb83ae) (w 0x1e9e051839d0a36 0xc9617a8325071d 0x168a1c7c4550e61 0x93445f435b86b6)) (q (w 0x96a22ac1ff0452 0x54c2e085a3838e 0x11142fc847c8f5b 0x8a22fcc359000a) (w 0x9de0ff82770492 0xf0c3c282210f45 0xd542898003088a 0x11ea038c07106b2))) (q (q (w 0x1b403882770bf2 0x27417a4071888a 0x11f423d825b064e 0x1c428e827f000a) (w 0x1f6213bc44503fe 0x21c0348785044a 0x9ec13f827708aa 0x1114038851d0c66)) (q (w 0xa64367407183fe 0x1bcc2b0877084ef 0x1f621aac73f0db6 0x116c0d4822d010e) (w 0x11140a9818f025e 0x1e6222ac07103fe 0x8942c2845b0952 0x96c12b851d031e)))) (q (q (q (w 0x7fc034806d0f5a 0x11ec23e832700e2 0x8b2036c44508aa 0x1156097845b0352) (w 0x11540c780990f59 0x7fc222807100da 0x4c43ec8a1280db 0x63c1ae8a2680e3)) (q (w 0x1f642548309045a 0x4098845b05ea 0x15bc2da84588ac3 0x137c44e84a51696) (w 0x11ec01582f10f5a 0x17840ff815508fa 0x16d60368007088a 0x1f3c2be8b090e6d))) (q (q (w 0xf022fcc5250d02 0x17e439f875907fe 0x2c243bc43c18e4a 0xf061e087510e86) (w 0x170426c82f508f9 0x1f64116889d02a6 0x11142da80010262 0x8ec3ad45b583fe)) (q (w 0x16d43bb877b0e9e 0xa8c0c743c18782 0xb9422a822d0976 0x158422e845b0fb2) (w 0x17040aa80070262 0x7fc222847b08f2 0x2274580456180da 0x150426b82c900ea))))) (q (q (q (q (w 0x11142f085b5101a 0x116a03ac56103fe 0xc1c25d889b0bae 0x1114489851d06ba) (w 0x132403a806d03fe 0x1f6422a44d78ac2 0x16d60ff8445025e 0xba422c84f90871)) (q (w 0xd741de83b7060e 0xebc1e0827f0a3a 0xac4ef825f04b6 0x11140aa847d13b6) (w 0x158425f806d03fe 0x135c0c7806d000e 0xedc21c45c18b6a 0x13e428e830b077a))) (q (q (w 0xebc25d827b0996 0x97c172822d0782 0x1c422e845b0fb2 0x63c26b85c10262) (w 0x158425f81ff088a 0x11f2038c5b500ea 0x54c26c87ad1466 0x15840ff844500e2)) (q (w 0x1604320830a80e3 0x96c13f851d06a6 0x7fc23b82f50056 0x111458a8b83031e) (w 0x1a03ac4cb00e2 0xf060aa83bd8262 0xf0423bc953000d 0x1d423e83c182aa)))) (q (q (q (w 0x1d6038844500da 0x11de003813108ed 0x1b422283c108f5 0xdbc22e43c180e2) (w 0xb2428e812f08aa 0x1eb412d89df0b0a 0x11dc0aa847d0056 0x1c403681ff088a)) (q (w 0x1c61e080750782 0x1d6222806d08ed 0x12ea1b7c2f30ba9 0x116c18582a30996) (w 0x5c46e82e5045a 0x11721e0c445000e 0x63c38183c1077a 0x11f423c81530b6a))) (q (q (w 0xdbc03a806d03fe 0x12ea1e0c44500e2 0x14740a9846b0aca 0xc2c3818357031e) (w 0x116c3ec82e5045a 0x16d4003813108ba 0xdbc03a806d03fe 0x1c41e082ed088a)) (q (w 0x12c4164854c80db 0x1c6183827f096a 0x1bc203ac22504f1 0x12143b8848715aa) (w 0x23621e0c06d0906 0xb942b3445586ae 0x165223bc1310616 0xae406b86f303ae))))))) (q (q (q (q (q (q (w 0x11dc003809d04b6 0x12140ff844508aa 0xbcc0368473090e 0xd8226bc3c105da) (w 0x2f42a682c9025e 0x20c45f825b0a3a 0x7fc222809d06b2 0xd8656d8b04817b)) (q (w 0x4c4044822d054e 0x11cc0ff80bd000e 0x2f618382f300da 0x14ac1aac3550eed) (w 0x117c310849b045a 0x1c28e813105ca 0x96c04a809d072e 0x12140ff844504a6))) (q (q (w 0x1b42398483090e 0x2f626b80bd05e6 0xe5e05e84b515b5 0x14ae09882e508bd) (w 0x1c040ff824b02fd 0xd6428e827f0a9a 0x11141cb852b000e 0xbcc036847303fe)) (q (w 0x2f605e84d7060e 0x5c1cbc05908bd 0x24340988a1314e6 0x120c0ff84450e02) (w 0x257a295c06d08e6 0x44c42186c31632 0x1bcc58c8b868ac3 0x10fc19887950acb)))) (q (q (q (w 0xae414382a70ac2 0x92c1ce83b315b6 0x159e48d8a908ac3 0x158458245958072) (w 0x147411683b9077e 0xc2c22f8357002e 0x12140ff84450262 0xbb40368473090e)) (q (w 0x135c05e852b0782 0x17ac03a845e8ac3 0x158400382e906b2 0x14ac17981ff088a) (w 0x156203ac4d7017a 0x14ae37a86c707a2 0x156604180d706a9 0x1a0c3d78a5f0a55))) (q (q (w 0xd5428e85290a6e 0x1c185808906ae 0x16411680790ab2 0x2f403a849b08ae) (w 0x121c24281ff088a 0xbb4179806d0906 0x166203ac72309ae 0x20cc0b086d100fa)) (q (w 0x8a416482870a9a 0x9fc15c81ff1306 0x29cc00b8618817b 0x1a400381310112) (w 0xc245b8851d017a 0x276c12b82f5012a 0x11cc0ff844504a6 0x1ba205ec07500da))))) (q (q (q (q (w 0xd5222bcb0914be 0xd5622b874d02c2 0x22400b845f0936 0x115a26bc13100f2) (w 0x115e2b28b0916ae 0x9ec22b82ab1281 0x4c426b822d050e 0xbd41848399000e)) (q (w 0xaac1cb452b8056 0x19dc37443978442 0x14aa2accb090a52 0xc245b8851d0132) (w 0x1114125802b05ea 0x11bc243848503fe 0x2f403a806d0906 0xe5c116452b8e46))) (q (q (w 0x1e41aa45618106 0x158422b8287045a 0xc14174845f0936 0xd56001800505ea) (w 0xa1c11684d70125 0x44402e44d788ae 0x6840d587590d86 0x1bcc180859f0606)) (q (w 0x1b42398487090a 0x2ec20381048603 0x6840d58060820b 0x24cc4448adb0662) (w 0x1484181868b0d72 0xae41808b090dd2 0x8403c852b04b6 0x135c0448007004e)))) (q (q (q (w 0x1d439180bd06aa 0x7fc242848708e6 0x6860368483088a 0x6ae3748ad50e99) (w 0x6ac0b0817f0a99 0xc1c1ae851d04fe 0x2240d0845f05d2 0xd5426b852b04b6)) (q (w 0x11cc03a8723017a 0x1b42418485090e 0x2b6a0d0c44503fe 0x135c0d0822d054e) (w 0x121c242844506aa 0x1c8c05e80750906 0x1b4239852b04b6 0x14ac12d840103fe))) (q (q (w 0x2f6036847303fe 0x1cf43a58b090ee1 0x12142418075017a 0xac455407580da) (w 0x4c40978adb04b6 0x44c1d840bd83fe 0x15a4062837f0212 0x1c173815b072e)) (q (w 0xca40e581f10132 0xac17a83050612 0x96c11182210732 0x11140c682cd04a6) (w 0x11bc243848503fe 0x1b4241847300ea 0xc140ad88aa818b 0x96c111802b05ea)))))) (q (q (q (q (q (w 0x1d424281ff04a6 0x1b4062889d08e6 0xb5c11982fe8343 0x6ae52786f30072) (w 0x1bcc37a85b30d8d 0x68415c81ab03ae 0xa1c062896f113a 0xf040368487090a)) (q (w 0x1b424380d6818b 0x1b423980bc81af 0x6ae06a80b08343 0x8b403c808f1722) (w 0x35c37980390342 0x121c24281ff018a 0x3161e0806d00ea 0xee406bc3190615))) (q (q (w 0x117a0d0c77d02e6 0x17ac1708071017a 0x1c04e845304b6 0xd4440c851d0342) (w 0x1d406282f305da 0x1b40ff844508e6 0xfbc20f854c80e3 0xf141a882e106fa)) (q (w 0x18dc1d183c50a1e 0x1474038809d08a6 0x1d622281ff06a2 0x8b42b1831900b1) (w 0x2f63be813102e6 0x96c19585830f31 0x2940aa83a30902 0x2f604780bc818b)))) (q (q (q (w 0x2f4003808700e9 0x11141a8851d018a 0x1c4036848303fe 0x4bc154822c80eb) (w 0x6940a985a2817b 0x31603881ff031e 0x160416884d51811 0x8b42a681a908be)) (q (w 0xf14062812f017a 0x21c0ff84530c6e 0x6920d0c4451376 0x72e13d818f142a) (w 0x20f20d0c0990341 0xc2426f41f18a92 0x151c06042238a9a 0x1c0aa84810446))) (q (q (w 0xa9c0d4862102e6 0x6240c5812f045a 0x1b424181ff088a 0x2e3a060c1a100e2) (w 0x3142a6830702b6 0x11140ff851d0342 0x2e3a119c06d090a 0x8b412d82ff8262)) (q (w 0x7c4119827b04fe 0x7fc28e81a100e2 0xef411641f1888a 0x11c40aa81a504f6) (w 0x1c403680c103e2 0x11140ff851d0342 0xc2c1f7837c8183 0x6940c784d90b02))))) (q (q (q (q (w 0x3042a18545017a 0x11140ff851d00e2 0x260c0e582288183 0x7fc222851d0182) (w 0x4444e440c180e2 0xc441bf83b101ea 0xad402c827d07e2 0x1643db830a80b3)) (q (w 0xd4c2c0822108be 0x16417f822c80b3 0x3140c78a1509b2 0x12140ff8445034a) (w 0x1d4038806d0906 0x1cba02cc0c10342 0xdfa060c06d090a 0x111422f8319023a))) (q (q (w 0x89c003813105c2 0x14ea08ec1a103fe 0xb2411341a5825e 0x2b6c08e41cb89be) (w 0x111417081a50182 0x7fc0c681ca823b 0x63404f80c4831b 0x23c00381550902)) (q (w 0x1c40368483023a 0xb840d283050342 0xb243cc411d888a 0xc2c2a98798831b) (w 0x1ccc5da87308397 0x7c401f872483e3 0x8b403c81aa807f 0x34c133889d0496)))) (q (q (q (w 0x1d43a6807103fe 0x120c3b881d70072 0x1b424284870de6 0x14e441b857e81a7) (w 0x1de40eb80d30eee 0x135401f86f30ee2 0x7fc15c81c70396 0x12fc08e8483090e)) (q (w 0x1c422281550902 0x89c036848500ea 0xa8c02c403f83fe 0x5cc0ad822d0966) (w 0xfc003808f0262 0x12140ff8445023a 0x117a01fc1a100da 0x4c400b8a730352))) (q (q (w 0x28343c28007139a 0x5e0ff84450146 0x284c00380a51419 0x1dd200bc1ff002e) (w 0x12fc15c8bb502fe 0x7fc222848104b6 0x166036848300e2 0x1b642e883d11591)) (q (w 0x8b4090896f0b6e 0x241c08c8193039e 0x82c09c815302ce 0x16203ac03903fe) (w 0x112403a8b050496 0x173c584874b03fe 0x149c34187af0d1a 0x121c378803f0e7a))))))))) (q (q (q (q (q (q (q (q (w 0xe4567806d0906 0x2c243a58773002e 0x1bc4293868d0b5e 0x120c01f873d090e) (w 0x102c1d9401780da 0x2bf413c86330a9a 0x274428e83a3077e 0x16bc00b809d06b2)) (q (w 0x2c243a585270d1a 0x7fc222873d0de2 0x1b424384850906 0x153200bc03f00e2) (w 0xecc31983c5107e 0xd644e882790a3a 0x96c0e3896e80b3 0x4e4368822d0902))) (q (q (w 0x1564483882b0232 0x2c240ff80590e9e 0x1a342e7860d03ae 0x121422280990a42) (w 0xfc038806d090e 0x2942ac4075802e 0x8ac5098119000e 0x2a4c11640d383fe)) (q (w 0x92c11380070262 0x18340eb81ff01a6 0x121c00b85210d1a 0xd02069c07500da) (w 0x8b414382d70572 0x96a08ec1d703fe 0x4e40178481031a 0x5ac0b280070062)))) (q (q (q (w 0x111408c8131025e 0x1c4036848303fe 0xa8415380c4805f 0x34c017811c8243) (w 0x1a3430685cf00ea 0xbe00b81d70a42 0x16203ac1210459 0x12140ff8445013a)) (q (w 0x16601f807100da 0x152412d84710b19 0x1b40ff80c50592 0x1b1c497890e81a7) (w 0x47603684870242 0x1bdc2408bc304b5 0x4bc00380d302aa 0x111408e822d0262))) (q (q (w 0x16437a807103fe 0x1b458484870dd2 0x1a043f787cf0146 0xbc37485210d06) (w 0xbe03684871612 0x121c01f8ae90dcd 0x1d2069c09500da 0x20ac4fb86cf0232)) (q (w 0x1484346860d0b9e 0x1b9c3a081d701a6 0x5c01f81ff005e 0x1b9a00bc06d090e) (w 0x121c01f8ad51096 0x5e00b807900da 0x1a342d780950d2d 0x894447402f8a52))))) (q (q (q (q (w 0x262203ac1ff0232 0x8b403b812f0a26 0x34e0ff8121016e 0x1dc439f8acb08ad) (w 0x1ddc01f805901a6 0x120c2428017090e 0x4bc317405980da 0x4842b240d38262)) (q (w 0x164069822d050e 0x1dc401f873f03fe 0x121400b84870906 0xa1c2b3405980da) (w 0x120c3b881ff045a 0x5c24386f30072 0x16404a806d090a 0x34c0988b9081a7))) (q (q (w 0x1e9422f405980b2 0x8c277805f0936 0x232425f8115003a 0x46436d84810eb2) (w 0x1b0c09c83310666 0x241c0dd89f71056 0x2634337860b0b7a 0x2b42d585ad0c2e)) (q (w 0x1dc40eb8445012a 0x17e03c86f30072 0x2c43b881ff01a9 0xe402c807900be) (w 0x120c00b86f30eee 0x1c40368487090a 0xe40d54017807e 0x27dc1558aa680b3)))) (q (q (q (w 0x1f43a586d103ae 0x1c8c02fc07902c2 0x1a342e781ff005e 0x584374402f8a52) (w 0x28c01780ad8dce 0xfc03684870906 0x1d2a017c0c1002e 0x1c8c0b0805f00b2)) (q (w 0x14a434685cf03fe 0x1f4c0d24059815a 0x1024062830b0552 0x14741d183b30a8a) (w 0x16422a835913a2 0x1c401f80c1005e 0x1b42418485090e 0x17e22281ff002e))) (q (q (w 0x554240879904b5 0x16422a8477000e 0x1c401f80c1005e 0x5c0368483090e) (w 0x31602f844503fe 0x22742b684b315b5 0x7fc23884d904b6 0x31420483a30a26)) (q (w 0xfc00b802f00b2 0x1b424380710906 0x28940b440d38182 0xcfc03040d58072) (w 0x644357405380a6 0x3c004805301aa 0x12cc11681ef00f2 0x2274003856d0262)))))) (q (q (q (q (q (w 0x120409c815302aa 0x1a342d785cf01a6 0x10241d185130a52 0xfc060802f00b2) (w 0x1b4241848700e2 0x17c22281ff002e 0x2324116400f818a 0x2bbc00383f70262)) (q (w 0x12040a98155113a 0x3c1d98a890cbe 0x16422a80c5060a 0x1c401f80c1005e) (w 0x1b42418485090e 0x17c22281ff002e 0x12042c4825a801f 0x106c23b800702aa))) (q (q (w 0x304017805908aa 0x120c2438071007e 0x11140ff801700da 0x2f2029c00f00be) (w 0x216416484770126 0xe841d983d9081e 0x17c007854100a6 0x304017805908aa)) (q (w 0x121c038803f002e 0x7fc0368483090a 0xb44573400f888a 0x1624362401782fe) (w 0x5c1d883510746 0x11140aa8481138a 0x96a00bc367001e 0x5a017c51d0b0a)))) (q (q (q (w 0x20fa00bc007013e 0xebc1d9826910a2 0xd9c007809f002e 0x5e0038155138a) (w 0x2e8409280e9031d 0x1faa01fc4870506 0xebc2c0803f04d2 0x554179802b001e)) (q (w 0x145412189d480a7 0x55c1ae8b9f005e 0x111402983ab090a 0x5c01582f302aa) (w 0x30145c64053800e 0xb6c02cc58109ba 0x3c02983b1075a 0x5e003801705e6))) (q (q (w 0x14e39f81610e99 0x1fac007898104d1 0x1c015801702aa 0x1b62c0803e80bf) (w 0x81422d81251509 0x111401f802f062a 0x1b41ae8877090e 0x554179802b00be)) (q (w 0x2e3201fc0070616 0x20aa02fc31b062e 0x1f8427e406d83aa 0x1192038c4a5151e) (w 0xd9205ec469043a 0x2e408440c18f66 0x31620688a08173 0xb8a069c1130df1))))) (q (q (q (q (w 0xd5c2ed40d58906 0x47620d831c81d3 0x3b2090c3dd084d 0x49617e82b10346) (w 0x2b02098c5470bc9 0x29320adc3db080e 0x6e423d41698592 0x28420b5c5111226)) (q (w 0xeac3d541738312 0x214135417f87ce 0x6362478992810b 0x68620685a51351) (w 0x6960e885050885 0x6a61f6811106f1 0x9bc02a41ab8752 0x117202ac513060a))) (q (q (w 0x2a740c741b990e2 0x11020ddc519040a 0x22220e3c43d061e 0x17d411f41cb89ea) (w 0x74635388bc839f 0xf1a0f8c2f50385 0x57a10ec0bb07b6 0x10420afc77f0c1a)) (q (w 0x132430a4221829a 0x151c20c858e844b 0x8ce12f8532844f 0x1e2a11fc1ff04ad) (w 0x2884333424387fe 0x9a644988c084cf 0x24420f1c1e903c5 0x4444f5417182e2)))) (q (q (q (w 0x74c54584a083d3 0x200412141d3852e 0xa641c442438e0e 0x2e7425f86a884d7) (w 0x136c2c942798666 0x63c48988ca84fb 0x12fc09c827c84ff 0x1e4a13ec46508d2)) (q (w 0xc243b5428387ce 0xa8e41687808543 0x21b215ac32913d9 0x120c5c142d78a72) (w 0x151c2c742e3888a 0xbfe1e6874085e7 0x57e2f7815f1159 0x1bea180c39f000d))) (q (q (w 0x105415043038f0e 0x4fe09f81ce8623 0x4fa0e7c4fb0339 0x101c10e413f83ee) (w 0x77e0ef89fc843b 0xc5e37d892311c5 0xc663688b090d9d 0xa6c4fe81990435)) (q (w 0xf2c1e786ce8333 0x116c17084ba8537 0xc6e242844509ba 0xc7643485e90435) (w 0xb1218dc1330635 0x644a4407180e2 0xd5625182de8683 0x1c2092c10f0249))))))) (q (q (q (q (q (q (w 0x6ec11040718c6a 0x11142428b1504c2 0xdb44a189ba8377 0x264174830b06ea) (w 0x142c00c88dd061a 0x6ec0e784cb08b6 0x12142228b85001e 0xd6e1ad830a8443)) (q (w 0xb9c18587030759 0x129c0c7835b000e 0x2c5421282210952 0x12142228b850996) (w 0x3ac44886d08443 0x126c13980ef0e66 0x14dc1e288eb11de 0xdc41b68581178e))) (q (q (w 0x96c1d682b906ea 0x5541b78b950056 0x17ec25f84250442 0x2e140dd82950996) (w 0x3c37d8485088a 0x1f3c2be873481d7 0x21a428e869506a6 0x63c29c87030a96)) (q (w 0x126c25487330616 0x12fc0758b8d0cb6 0x2e142658b150bf6 0x1bec4b28485088a) (w 0x43c36840eb801e 0x9c44882d700ba 0xc341a6836f003e 0x3bc46e81190e66)))) (q (q (q (w 0x12a422c845b0a16 0x814122818f138a 0x2e7c07581f5040e 0x2c542fd84bf084a) (w 0x2e140dd81cf0996 0x3c37d8485088a 0xd5200fc9810e62 0x1b9c39e833303ae)) (q (w 0x9e4374402785ce 0x3be13c86f481d7 0x88c2a388cd00b1 0x62c0c484451376) (w 0x89a02cc00f0636 0x277c00b81bb85a2 0x1640038b9505e2 0xb6c1d6831b0312))) (q (q (w 0x11145c28425001e 0x5e4c0801f090a 0xe8a0e7c4bb10dd 0x137c0178583019e) (w 0x1eb428e8809060a 0x274c003820706b2 0x2e1400b83a706de 0x260400f8485088a)) (q (w 0xb241c6858e802f 0x11145d0827f1226 0x259439e402f890a 0x14e43a140cf8ee6) (w 0x39c07789651206 0x6f40e48061019e 0x2e141d3802f09be 0xc143c6805f1302))))) (q (q (q (q (w 0x7c2228485084a 0x2c5c684b50936 0x5c17284dd0256 0x1fe20dec00f0df6) (w 0xa5448182df0a1a 0x46424d80e701de 0x3c37d84dd0256 0x88600b82e5171a)) (q (w 0xe451281631279 0x1dcc37886c1052a 0x137409581190442 0xb9409c800f0df6) (w 0x418282f508fa 0x6f400f8445090a 0x3dc2c74163802e 0x28d40b1806700c2))) (q (q (w 0x70c0a989130592 0x2c0de82f508fa 0x2e3426e84b50256 0xc1402f82e50f1a) (w 0x7c2128485088a 0x137a02fc0170002 0x2e14197830b0376 0xd2a07bc485088a)) (q (w 0x3dc03041638642 0x12142228b8502c6 0x25940134061884a 0x12fc06780ef052a) (w 0x116c24d88a9170a 0x226c46e800d029e 0x7c242844500be 0x1bec00b80010006)))) (q (q (q (w 0xa1c4324017801e 0x13c433987f306aa 0x7e03080e70666 0x126c17e800b146a) (w 0x2e1425f8b8d09ba 0x5c16d800f14aa 0x7a013c445090a 0x116c405849b03de)) (q (w 0x9c46e800d0026 0xe8c52a851306b2 0x54c12683050656 0x2e1425f847d0386) (w 0x2e7c00782db002e 0x36242844506de 0x43445a83bb0425 0x115412380570722))) (q (q (w 0x72443784b10616 0x2dcc4ef87990312 0x11145c2800d05da 0x3c16d8017090a) (w 0x9e4056400d973e 0x12cc0d187fc8027 0x34296802f1016 0x121422282db0026)) (q (w 0x36019872d002e 0x2402009c2db01d5 0x4c3a5401f890a 0x7c007801700b6) (w 0x1c2006c033001a 0xcc00b800d0fe2 0x1fc4262868e801b 0x40f84013801e)))))) (q (q (q (q (q (w 0x226c0d38133060a 0x12142228b8d09ba 0x7e29c831c802f 0xc2a013c3a90069) (w 0xea4393402f85ca 0x21a202bc00d1302 0x85c24d805f8a1a 0x4642f7869d08b6)) (q (w 0xd9406086291076 0x2e7a030c29500fe 0x153428e8071848a 0x73c001818b06ba) (w 0x5c182830905d2 0x11e400783ab13c2 0x1114242847b02aa 0x73c3c78bc681cf))) (q (q (w 0x5c182830906da 0xeb42428445043e 0x118c07384e5048a 0x11e400789810892) (w 0x1114242847b02aa 0x3ae19389e081cf 0x88c1ae8071178d 0x73c404818b0006)) (q (w 0x70c0a983050612 0x3c242844508fa 0xc540e740718756 0x1c44ef818910de) (w 0x3c2428445002e 0x73c18a801680e3 0x11144ef818910de 0xdb428e4017890a)))) (q (q (q (w 0x62c03082230e6e 0x914182889b039e 0x5c23e81c302a6 0x118c073807109ca) (w 0x260424284450892 0x5e00786fb0e62 0xb844548059000d 0x121422280610e6e)) (q (w 0x166398800f0df6 0x126c134866d09dd 0x12fc5ca8059171a 0x1663ab86eb03ae) (w 0x69c099800105e9 0x23340078b8d09ba 0xeb40dd858080e3 0x23344c0805900e2))) (q (q (w 0x1214222801702ae 0x2024183803e80b3 0x233407580050002 0xeac242844502ae) (w 0x1c620282f2807f 0x1fc18b81150d6d 0x16b449980b10b7a 0x1bec01c81670b9a)) (q (w 0x2af414a80c081cf 0x1b9a060c6fb0e7a 0x30437d80e700c2 0xc4c1868119087e) (w 0x244c25a845908b6 0xc2c20983ab0b1e 0x11f409c824900e2 0x2e8402c852f007e))))) (q (q (q (q (w 0x12142228017119a 0x3439880571302 0x1ba200bc033001e 0x1d141d587350286) (w 0x15c4c0801700b6 0xcc006800f0df6 0xb143078012802f 0x121422284a5122e)) (q (w 0x180409286d28027 0x2d142658119069a 0x11140ce850308b6 0xfe37580390df6) (w 0x18cc0aa8077000d 0x2c540c78ac7040a 0x15c254803e80af 0xdc41b682e71722))) (q (q (w 0x4c22282e106ea 0xfe1d5800f090a 0x1aec08783df0561 0x1a7c369860d127a) (w 0x5400588690c02 0x126c254811905fa 0xfc5c684dd0276 0x1d7414a85390072)) (q (w 0x3c37d83ab0dd6 0x4c39884450bf6 0x17bc559821a807f 0xa5429c88690d3e) (w 0x15e37d875d0e6e 0x2e4185832901a9 0x152c1e1405987b6 0x16415983fb00c3)))) (q (q (q (w 0x3c2228435085a 0x1b7c491801e80b3 0xac200fc6fb052a 0x9d400f40718222) (w 0xe4300401f8df6 0x7c36786e700ef 0x1c415983c30a6e 0x15c1d48adb00b2)) (q (w 0x46417e8015031e 0x4ec32d849b0952 0x3c37d8b8d09ba 0x11142428b150bf6) (w 0x5601f80130e62 0x7e22d83411689 0x10cc21b84f90059 0x92403040578752))) (q (q (w 0xacc195847d0616 0xac421f802d09da 0x40078485088a 0x16608882b2805b) (w 0x132c28481cd1205 0x121429b854b005e 0x2712030c00f0df6 0xd74124830913c2)) (q (w 0x1640308bc7050a 0x1e944e18013005a 0xc10289b30936 0x15c25382e90002) (w 0x7c254818f0dc6 0xea42428b15001e 0xedc5e3402d888a 0x9ec07140578a96)))))))) (q (q (q (q (q (q (w 0x15c1ae83fb1196 0xc371802d086a 0x63c4d982e9040a 0x1e9400f84a9094e) (w 0x121458a800f0752 0x262a001c013088a 0xc37587371566 0x1cc4007803f002a)) (q (w 0xcc00b89170026 0xe01982db001a 0x85a006c20b04c9 0x19f4372401380be) (w 0x181c4498888802b 0x1ca200bc1db066e 0x562ee8003002a 0xf9c04684991701))) (q (q (w 0x7fc12f83ab0716 0x4641438450803f 0x7fc12f89610452 0xfe5d988c8805b) (w 0x1bb40ff86f7005a 0x7fc01f402d84be 0x17241e48a7480af 0x45401686a300ae)) (q (w 0x1bb437388050d5e 0x71200fc01f04be 0x181c451832d022a 0x25bc4fc82b91452) (w 0x199408c8a57050e 0x97c0ff89610452 0x97c0ff801f007e 0xcc00180150df6)))) (q (q (q (w 0xf4432740158bba 0x2eca016c49d003f 0x165201fc1ff04be 0x23c14388c7012a) (w 0x7cc01f800712f2 0x1b5201fc25f0756 0x1e44304882b0b42 0x4e40b285c70c2e)) (q (w 0x25844df811904a6 0x75c0ff825f0a9e 0x75c335897880af 0x54019805700f2) (w 0x4e444240598006 0x1a436482570572 0x15c01c80590126 0x5400181d7007e))) (q (q (w 0xfe019825f03fe 0x1f5a00fc01f0dcd 0x1b1c24e801f0756 0xcc001803f0dda) (w 0x1b5200fc0150bba 0x1ec5c3403f8cfa 0xc372803f053a 0x7c37d80150bba)) (q (w 0x14042e3894c802b 0xe43f1864903ae 0xfe03f8722803f 0x1d1a00fc6fb003e) (w 0x16c00f86d50356 0x1abc08a81a4803f 0x9c4c885a70322 0x2b41f6807f0752))))) (q (q (q (q (w 0x1bec00f86c70dce 0x5439885dd0006 0x1b3c0b086d0803f 0x7c12f89150b62) (w 0x1cc401985dd0006 0x16b4057401f802a 0x1a401c80750b9a 0x25444bc82290126)) (q (w 0x245405681ff018e 0x97c0ff8bbf04be 0x1d1c3f1873480af 0x34c1854059815a) (w 0xae404a81130342 0x169c35782d90156 0x1b9c4c8895f0c0a 0x1bec0638317170e))) (q (q (w 0x16401382930752 0x7c02b86fb00b6 0x1cc401985dd0006 0x1f5c2d4401f802a) (w 0x75c4db40578756 0x1ba43a388870a02 0x1f5c03c86fb00ae 0xeac31d83e5006e)) (q (w 0xc00a8731003e 0x29e200ac5dd0066 0x54396401f87a2 0x15e16789f8802b) (w 0x1bea02cc9d30601 0xcc12f872d0ae2 0x2d0a02fc5dd0dca 0x2564334406187e6)))) (q (q (q (w 0x75c1998039019a 0x1c63f186d480d3 0x1ce203ac26b0d8d 0x1f8c3b2409389e6) (w 0x1b92049c09312ca 0x55442840b98bba 0x2c202cc059000e 0x256437d85ab00d2)) (q (w 0x1a601c874316aa 0x14c2060cb550df5 0x1f8c06040d580be 0x1ca405c80030702) (w 0x2d6440740c18006 0x190c36785410cea 0x256433880930b9e 0xe403486fb129a))) (q (q (w 0x1ce45aa81d70666 0xc06a83a70182 0x2e41c0872d0066 0x10a43d88ac280d3) (w 0x24e19989b90dee 0x3062ee813d0dc9 0x9ac049885b0d8d 0x1ba437680370dea)) (q (w 0x1b9c13886f4806f 0x26e437b8037015a 0x2d4449740378dda 0x2b4c4cf409380f2) (w 0x24e0ff83cb0126 0x24c3738b5300e9 0xdc5a680570dea 0x2ba01bc6ed03fe)))))) (q (q (q (w 0xdc01c89590b56 0x17c03480c10df6 0x1cb401985dd0006 0x15e24e867a806f) (w 0x5601b80150e4d 0x1d9a01bc7e30e6d 0x270c00a405f8fc6 0x1f8c001872880d3)) (q (w 0x1bec13687230dca 0x542448727128e 0x1a6019806904c2 0x1d9437a87e30e81) (w 0x24e3f186e480eb 0x146423f839516ed 0x17740498728815b 0x122401989470df6))) (q (q (w 0x2b2049c003002a 0x16fc0c38b15099a 0xe8c31185cc815b 0x145c09c824d135a) (w 0x132c1768b8508fe 0x1b3c05683c910ae 0x1ce437380390ce2 0xe9c03480750126)) (w 0x1bec4e185dd122e 0x542448033128e 0x758006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711999717),(6,101717040758837),(7,127008962437301),(9,114859316620748507757060116),(10,16712073447),(11,62126433837073),(13,5111761501465224958596606862622853),(15,68725181227016),(19,1139547610023682263),(22,563012082606972957),(23,1031444175261311109),(25,182),(26,1139534415481471191),(27,8265096163674661756969),(31,14227513365),(36,56825896815999337094086789),(37,9408924972659376775344),(41,1139547059529613432),(42,9261301474976778084557),(43,1878069771674361892),(44,571993588077033591620754358404),(45,139103724535895),(47,9371972879434429931561),(48,9335174015816043831444),(49,7674638256168252833927),(52,16711999584),(53,1121518367771648213),(54,1441220602986995729),(55,8892402629995650343087),(56,8412417905886226620444),(57,972894631594926228),(58,136904701567100),(59,29139809894429),(64,1657386792661942313),(66,990910679572783251),(84,8818052633371196768336),(87,1261109063015899144),(89,1139534415480692820),(90,92914571714612),(92,16711999528),(94,1648514284655607911),(95,999917878962176135),(97,824256599484973119),(98,123709488275639),(100,7342659925882862485639),(101,47834460241940),(102,15975119085003753037832),(103,9298239993615932465205),(104,125358352932996),(105,1013423728363749521),(107,130306960736462),(110,1135028614817218715),(116,1013430327178879111),(120,77077507502626044578029774),(122,8228238735114278961292),(124,68007870329103000978653317),(126,972895731106242695),(128,9335137996365948010660),(130,8302021207809422663822),(139,9408852908468806017232),(142,1148536666665394383),(143,544990534050316317),(144,9335101965918990434517),(152,1148550411634614491),(154,1720444882952634419),(159,463901001746030614),(160,2140065532221906550823),(161,5704687657),(162,1130504123529347222),(173,123709756670109),(175,15975159623998408925225),(176,16979255381),(180,1148550411030290604),(181,77078282337941882249027756),(182,9408979020802506023069),(184,562996684611813384),(185,138551150108828),(186,1387141674538803220),(187,75566055071188231870718099),(191,1148554809278374045),(193,1148533915738488982),(194,175930249560117),(195,1139543211641258141),(198,1121528813736173783),(200,18790645777),(202,1080995317645107374),(203,8121065517),(204,114859316629765052390809620),(205,1387177408263913501),(207,12819341489),(212,1139534415280136349),(214,196819493986351),(216,4612194978517299208212),(217,196819494101039),(219,139104865656919),(220,70126147137343280272146580),(223,828762948898250902),(227,1013431976446238880),(229,62129655382057),(232,6778429481),(233,563017030408970281),(236,1013431972687224913),(237,175929444237329),(238,77077876437505318000713878),(239,572025880273846332),(241,132503634845841),(243,1441321209106374676),(244,1013428677374484637),(253,77078319244940828349309135),(254,1148517422460141725),(260,9187478466036428349572),(262,1612468993418141733),(263,138553766846544),(264,1139548158973821085),(266,8449568153646822473861),(268,8302025743848468381841),(270,1126023616599310493),(274,77078208564476386293039201),(275,17114554558),(281,1121523865061089461),(282,7674566190327542120583),(283,1878068118379864085),(284,1148536114828992690),(285,69827109331031),(286,126457663250599),(287,828762948898177174),(288,15100813340),(289,4686035998007800225833),(295,8191322751510859112615),(307,1652882090032988199),(310,136904768757973),(311,1130525566757953671),(315,954848891298807869),(318,108208269694890486170566759),(320,454892702778335252),(321,68010268680586249578455185),(324,9408979025199143248053),(325,76473007712840831697854670),(333,954848891298914397),(335,9408884439714182652111),(336,1148549861811667163),(337,1148557008301703374),(338,139100905914525),(343,596758433233584853234555945135),(346,15436669071),(347,153941761490952),(349,4132570628148563394604),(350,1139529467276009619),(351,12818784316),(355,2031833),(356,140200551833772),(357,17114325164),(362,13245334270803194994789),(369,1085494519158710445),(381,1148557009375469775),(383,9298113844446847803421),(385,9408969982263881269300),(392,1148549861811642583),(396,963886878959804444),(399,1013430876934627488),(401,68010194893606654997430422),(402,9408965495159814340742),(410,1337602078234935316),(412,14966202465),(413,1612450301720576040),(419,8892253977669620867212),(432,968374537145385126),(433,414379000178327572),(437,631422266302677912840251293830),(441,968375087236792383),(450,572019281996005463),(453,9187437916045448609949),(455,68177841807444),(490,119860794851527),(491,69826572509264),(492,1148557008301646014),(497,1085491219684565152),(501,123709890871453),(506,9335174023513430991036),(508,1135030266232430748),(513,8523368657785120546951),(529,999917328870719671),(565,8892375605650314879142),(566,1148557008301686995),(570,22817710133),(582,140202699579596),(588,990910679572848773),(591,1000371018179327176932072497205),(592,1711436586065633325),(598,9335137999663073304749),(604,1085491219751690385),(606,1148557009375125685),(615,1148557009375387855),(617,1139548159443722414),(621,1130507972356915350),(627,8892344075504718569632),(628,76473413554725100480798929),(635,38388006967746290587762729),(639,3726512548006781550612),(640,126039851738173835412054036),(657,8302034751047588880529),(670,139100905914420),(671,631424986754742959875395158166),(682,8120352788),(685,8191322743263783526545),(687,3449189),(696,62128916963369),(697,126457864577158),(699,563017030140936221),(700,1085491220020060320),(704,1031444175731146949),(709,9408965509455546138830),(715,15385147558008749203476),(717,508960090515759126),(718,140204712886445),(726,3514649),(727,3547417),(729,68727597416477),(732,23892107365),(733,1121514519010779269),(735,76473450461721295787974813),(737,3350823),(738,56825896815999337094086801),(741,68727597834341),(745,4612231004563861577748),(748,8449599696438547423365),(750,16711999657),(751,27985395762),(753,69825498636343),(755,37782510891628420458061844),(759,3547445),(760,62128916865044),(761,572025878663061589),(763,270245117116448776),(766,96725430024628251178475549),(767,4648863265240792809516),(774,3547457),(779,3481897),(782,3318109),(783,810733704968315012),(787,1139548159779242141),(789,76473819383094722090934476),(796,197369920978985),(797,9335174029560744943764),(802,436899745416683537),(803,8120664112),(804,1139534415614607388),(806,32988570238996),(808,3481957),(809,140204712583263),(811,28522152037),(814,3481959),(815,1076479072627450006),(816,1945624866401779772),(817,210015244501051),(824,454892702174257160),(828,8302025743848535466129),(830,563012082606710825),(831,572025875844210717),(834,4686035998008136097852),(835,1139534415213011092),(839,9335174030110769184956),(840,69827108929583),(841,572025879736918108),(844,9335043411976606220476),(848,1139543211641372845),(853,13208697519724735291415),(854,1121500773102297223),(856,98966516703367),(868,1121500773102297238),(880,6912548902),(887,8191340761509778399374),(894,1148557009174061263),(895,972895731307806868),(896,968375087236694163),(898,14056991010046415265854),(900,229256563925093),(901,117108525670534),(902,1031446924644491461),(903,1121518367436087446),(948,8120967185),(960,140204712902876),(961,828761848849604741),(962,855785096552554646),(964,140204712763580),(968,3416421),(971,229263475646505),(973,1387155418501275701),(974,9408812373322977894598),(975,3383639),(976,55),(979,886432171481282706975266553959),(980,140204712779966),(983,3416445),(986,1071984270166614182),(988,572025879736934501),(989,140203706269907),(992,139102919237789),(993,1126026365982359730),(995,463926293131075625),(998,140204713017564),(999,3383679),(1000,3137917),(1001,139101979844796),(1002,8744711522236567945300),(1003,136903694672053),(1004,8560320698774942154901),(1005,846777896961998900),(1006,140204712886460),(1007,436900847076171798),(1009,55531041890345),(1010,1148557008301424797),(1012,140204511453359),(1013,1148519072331514006),(1014,1148519072331612310),(1015,3416405),(1018,131949919150183),(1022,140204713017532),(1023,4612194980717128286268),(1025,25569378407),(1026,68727060865041),(1034,846777897163399315),(1035,959370087072440467),(1036,117110136283270),(1037,1121522215793655977),(1039,21476401329),(1040,9335025395928627650708),(1041,121510330744989),(1042,3416373),(1043,1139543211641512124),(1044,1139543210634739869),(1046,139103322218702),(1048,828762948696899750),(1055,9408852905719624155286),(1056,8892344075503711551645),(1057,8120680508),(1058,2629753),(1059,8120680496),(1060,68727597703253),(1062,3383655),(1063,1139534415213011140),(1065,9335052421375286984858),(1066,9335065933273479381197),(1067,139103053660317),(1068,1139548159779184797),(1070,123709689569425),(1073,4686036006804967112752),(1075,68725181423645),(1076,1711436586065690677),(1082,1121499673590669476),(1085,139103053717710),(1087,572025878327312444),(1091,8412679160296561352741),(1096,572025879535558743),(1100,140204713033950),(1107,4612235510914550038588),(1111,828762948898160788),(1112,188025011970135),(1114,139102919516317),(1118,195719848173609),(1120,2687017),(1121,8120926293),(1123,828762948898046100),(1124,99516339626118),(1129,6912663593),(1131,563003286044205141),(1136,139104060407987),(1138,1139543212782297220),(1139,116558701961237),(1140,8855464076159572877366),(1141,563017030878871612),(1142,563012082606972981),(1144,1085498367650955437),(1145,1148536114828992693),(1146,279256165802983444),(1147,68725651447861),(1148,193528878473313),(1149,11806744970122809753660),(1150,7248584712),(1151,1085498367650930864),(1152,136904768676053),(1154,1121523864994226360),(1155,162730942472230),(1156,103915929854108),(1157,819740899793092629),(1162,136904298913976),(1163,136905372786904),(1168,9297978721614351212598),(1170,53332622893136),(1171,62128917299287),(1172,69825498636329),(1173,9408965508355497320620),(1176,572025879736541237),(1177,3514697),(1178,115457101795692542446780460),(1181,1148550411634647206),(1182,175925887311889),(1183,8818399452329718177942),(1186,27917623316),(1187,136904768413877),(1189,18791718932),(1190,10920927384338698674184),(1191,186926976696405),(1192,846777897297813668),(1194,14093884498193834369118),(1196,233653804998664),(1198,8449437548707872874653),(1201,50583239565320),(1202,68725986992181),(1203,91817341485097),(1204,60480052453398),(1205,572013781216305193),(1206,508960090381525012),(1207,103915996954781),(1210,7584096348),(1211,18790817814),(1212,1121499673590669445),(1213,62128917225501),(1217,828761849185280148),(1219,824256600089084054),(1222,3481929),(1224,27985092661),(1226,14967038156),(1228,1148555359906676919),(1229,50583374045206),(1230,67078329917493),(1232,9187514498681872752846),(1233,572010484829167636),(1234,113263389155483),(1237,140204713033918),(1239,62870636653085369849487502),(1245,1126024165952250003),(1246,117110270566547),(1248,136904298897592),(1251,66497856833787026402869393),(1255,1013430327178879174),(1257,118209782145156),(1260,8892344072205848141984),(1266,1139534415213011077),(1267,67103352950426848959185046),(1277,572025880273715260),(1280,8855473099851636269140),(1281,563012082607030325),(1283,572019281996030039),(1284,9408852906269715513494),(1285,569519521424225365397653946518),(1289,8449437547608159715461),(1292,76473819184913246393303190),(1294,1387177408666705956),(1295,563016479579283476),(1301,828762948696850495),(1307,1711437685778513980),(1309,9408978992213794414773),(1311,116558702747783),(1312,21476401212),(1316,1720444885033402430),(1317,1135007172124975158),(1320,8120885269),(1326,9408668240540568223894),(1327,8120508436),(1328,66528037290001),(1329,828762948696924326),(1330,8892344075504718643407),(1332,9408979020254427988142),(1334,25300811863),(1337,846777897163571333),(1339,50583239467028),(1342,136903627808952),(1352,175929444237353),(1353,175934544945193),(1355,118209647976595),(1356,66528037576796),(1357,544961945942654984),(1359,140204712845502),(1361,1080994217999442092),(1364,1080995317645164735),(1367,8117540287063797440669),(1368,1387176309222187044),(1369,1008905279020638229),(1371,196821105123431),(1373,9408979020254428250318),(1377,14020097521898996146236),(1378,138553766912113),(1379,72846340961463739788607638),(1385,1148519072331612183),(1386,991273),(1388,1031427681043259561),(1389,12819292332),(1390,8120352776),(1391,140204712845495),(1392,1135029716073300092),(1393,9408924972660920287408),(1394,9335097462319832858797),(1400,175930384293947),(1402,1004420926618452022),(1404,18791718953),(1405,1026906483659022357),(1409,9408924972660920205478),(1410,968378385771675814),(1412,8120885333),(1413,1085491219885859022),(1414,1148557009375109293),(1420,1116978477548609557),(1421,9408979020803646873781),(1422,999917329072046230),(1428,8412688192243149996164),(1429,1085497268139057319),(1431,1148557009375387829),(1433,1139543212782469326),(1434,9408979020801432281245),(1440,1603336995969769511),(1441,1121517267924459668),(1443,125350030254121),(1444,8892267488468502978700),(1445,76473819441645366543835308),(1449,7859141737249454276765),(1450,1026920227353051177),(1453,3080440),(1456,508960089911500841),(1457,130307430326404),(1459,860291444757594268),(1461,118207634522244),(1462,131407076188294),(1470,1139548160853319900),(1471,69521204589670402033369222),(1475,62126433837076),(1477,136905372770488),(1479,100615448576132),(1480,12282159236),(1481,972895731307823254),(1483,238717171281403924),(1489,8265136760400524206236),(1491,22012633105),(1492,27716673558),(1493,1139540463198052540),(1495,8449437547608159789189),(1504,8120885303),(1506,8120868917),(1508,990910679573217413),(1511,121501739458580),(1515,1148550411030347951),(1524,8121098337),(1532,2687185),(1534,991240),(1535,1148550411231813822),(1537,69827377963058),(1541,140203907473598),(1544,959353042293112966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195456385af15f1 0x2d2c2b5849b089a 0xfcc2df81870312 0x221c01c86710da2) (w 0xc02d86e90e8e 0x177424489470df6 0xeb43988033002a 0x5403a8917084a)) (q (w 0xb44112407580d2 0xe9c4b287228127 0x1d448b80690e4a 0x122401989470df6) (w 0x122404940ad802a 0x24e0198069002a 0xaea060c6a51269 0x74c0608825143a))) (q (q (w 0x14e4121811b1122 0x2e439483ff0df6 0x1a4271800308c6 0xcc00a8489128e) (w 0x24c39980ad00ea 0x132c176847e8007 0x1bec0e88728802b 0x15dc366406996aa)) (q (w 0x24e1f6867880eb 0x2b61a883a706ed 0x18603082bd1821 0x2e61f284e90885) (w 0x30602882d30211 0x3040fe896f0b89 0x7f2041c083016e 0x2de06080e3008a)))) (q (q (q (w 0x26940728041069d 0x38e26a86fc81ab 0x18fa072c2270615 0x1bea02bc42900ae) (w 0x1f4456140e784c6 0x10343a340eb92aa 0x3de1f3808481df 0x43638d81db0d65)) (q (w 0x4960fb82c111e9 0xa8209dcb2f0df5 0x2b209ec003080a 0x22620a7c87b0b02) (w 0x54e20d879d064e 0x15ca0aaca730df5 0x1144d7805d0042 0x23437d4021856a))) (q (q (w 0x55e2048a64811b 0x16320b1c34310a9 0x1bea037c4d100de 0x302c07241658d92) (w 0xc2420a80f082cf 0x62e10186fa81e3 0x176084819f00b9 0x26920cec9790df5)) (q (w 0x34e06981070a46 0xb7c43481931561 0xa92083c291032e 0xc2c41480471692) (w 0x44c1a4857902b6 0x10fa0adc0c70c92 0x44c20688b510ba 0xeba0c9c0c70c92))))) (q (q (q (q (w 0xff41c2873b0006 0x10fc0cbc7350e7a 0x31c324811310ba 0xaac3f2874302b6) (w 0x1bec3e086fb0326 0x10340cb87428327 0x1924089843f0826 0x25a20cbc15b018e)) (q (w 0x16c3a1873b1402 0x214c39a809508da 0x217405d88b5020a 0x192402681970862) (w 0x64c105815b018e 0x24028805c8177 0x189c02080d5054a 0x26942a18177000e))) (q (q (w 0xd1419f843110ba 0x56c06386490226 0x192421f40418176 0x1060208113018e) (w 0x1cd402d83850e75 0xff4209840d0e86 0x1cf40c9820b0082 0x2174049404182b6)) (q (w 0x10421e8041080e 0x10606381130c92 0x1bea02dc2a70df5 0x48c37d405d825a) (w 0x2ee11586fa8127 0x1bea06ac7830df5 0x97c37d41238f0a 0x56e11686fa825b)))) (q (q (q (w 0x2420bbc22f0df5 0x22437d40918416 0x21e04386fa8113 0x1bea047c08f0df5) (w 0x97437d4127824e 0x65e0ff86fa8327 0x1bea0d0c2010df5 0x4bc37d41298252)) (q (w 0x4ce1058132825f 0x1bea0d1c2a90df5 0x21d437d41a592a2 0x6ae46386fa834f) (w 0x1bea0ddc96f0df5 0x260c37d41bd928e 0x71651d86fa8387 0x1bea0dfc1bf0df5))) (q (q (w 0x2a5c37d41c99426 0x74658d86fa839f 0x1bea0e9cb0d0df5 0x206437d41ef96a6) (w 0x7ce42c86fa83e3 0x1bea0fbc6ad0df5 0x232437d41ff91e6 0x80e4ae86fa8403)) (q (w 0x1bea109cbaf0df5 0xe2c37d4217915e 0x8861058908843f 0x2aca111ca190df5) (w 0x7f437d42258416 0x89e40a86fa83fb 0x1bea114cad90df5 0x82c5b3422b897a)))))) (q (q (q (q (q (w 0x2be05786fa845b 0x1bea117c2890df5 0x82c30f42438fae 0x91e40b86fa848b) (w 0x1bea105c20b0d61 0x3c37d4215842a 0x8fe11f86fa801f 0x1bea119c2330df5)) (q (w 0x20c37d424985c6 0x2de05b86fa8107 0x1cea126caaf0df5 0x287a12ec73f0006) (w 0x84c0e4831900f2 0x142c18684608427 0x271c0fe425f894e 0x3040dd42638376))) (q (q (w 0x1ebc00940b7816e 0x4444204265904a 0x2794472884e84d3 0x584398426b9756) (w 0xae4382886884e3 0x4e412b8259032e 0x130429c82d508ce 0x1fa41524273893a)) (q (w 0x15042b5856d10ae 0xae01580c884eb 0x326254812f08c1 0x59a097c12d045d) (w 0x59e08884131082 0x17602d805d02b5 0x2ada0a7c153029d 0xd5c10e41538cb2)))) (q (q (q (w 0x3a417b421d8a8e 0xf52074c3a9139e 0x144c1cd843900aa 0x8be433827080ab) (w 0x3a6001830901d1 0xe8213cc2930249 0x2e8c3c0427b8766 0x9fe00183111576)) (q (w 0x18aa142c3e9104d 0xf9434c856f0fa6 0x29a4110856e8513 0x2a8c2b742918a82) (w 0x5444c3429d8ada 0x8a43724151814a 0x92c3dd839c8453 0xa861d489150816))) (q (q (w 0xa84125865f1551 0x92e00183a9122a 0x972150c9210e21 0x118c00187770796) (w 0xa6c17f86dc854f 0x1dec4b287428537 0x1c4458487128553 0x4a609486e48557)) (q (w 0x1c62158c81b0dc9 0xcd44a642b3940e 0x207c47f42bb8236 0xed406b42c58b1a) (w 0xb5603e8a1e81af 0x3d6210882301e9 0x392076c20101d9 0x1ada16bcbff04d2))))) (q (q (q (q (w 0xb6e35c86c31612 0x7443fe87a901ad 0x24206bc2c90fba 0x2461bd837707e6) (w 0x9c20e8c271071d 0xc4d042e18be6 0x866089821885c7 0x992172c0030b15)) (q (w 0x22c07a4265852a 0x1664e9805881eb 0x98a05bc10f016d 0x154411b4263821e) (w 0x1b9405a899b0896 0x18c432e898d041a 0x18b43c8844f0196 0x1b9205ac271070e))) (q (q (w 0x79437240cb892a 0x24e04986e483cb 0x1b92106c4930dc9 0x121c37242378922) (w 0xbc624586e485db 0x1b92130c2610dc9 0x78437241eb83d6 0x5be0b786e483c3)) (q (w 0x1b9201ec03d0dc9 0x49c372403b8076 0x64e0c986e4824f 0x1b920a3c1470dc9) (w 0x53437241498292 0x4ae09586e4829b 0x1b920a5c14b0dc9 0x5ec37240e781ce)))) (q (q (q (w 0x5e60bc86e482f7 0x1b920c0c1810dc9 0x5740ac417d82fa 0x4de0ae813682b3) (w 0x7b2099c15d0265 0x57424b41ed82ba 0x360ae800c85e7 0x1da0aec2950ba5)) (q (w 0xbc40be40778236 0x19a0bec1eb029a 0x10e02181e5007a 0x172033c14b000d) (w 0x12202ec5150112 0x3cc16580fb00b6 0x3a418540498112 0x16e1d481c713b2))) (q (q (w 0x1cd2044c3a902ad 0x240dc40f3881a 0x107c38740098016 0x3ee04582088017) (w 0x1d5c0dcc0cb0a59 0xb9c3a9813f1406 0x26c05180070e2a 0x1ac1e480fb0dfe)) (q (w 0xc3aa841f017e 0x26e005809506a2 0x37435d80e10181 0x174402815b03fa) (w 0x302c2c987570a2a 0x112459480490b76 0x106c046854f0016 0xfc4185879d064e))))))) (q (q (q (q (q (q (w 0x3c41a8809b049a 0xb9c5b540498006 0x1bfc00580490ea6 0xc2c3ce82ef011a) (w 0x3c404d824d07e2 0x2e1a887590006 0x1a0a024c351029d 0x2dfc5c9405d8e12)) (q (w 0x1cc10582f68137 0x46c27f4073860a 0x14c400680ca817f 0x23840a840c18a5a) (w 0xc4c18a820b030e 0x40488b2905d6 0x14b42478351000a 0x161a8809a8003))) (q (q (w 0x81412c8147031d 0x19a048ca5d0592 0x19e3f687eb040e 0x85a04dc0cb0a5d) (w 0xbc40c040dd8252 0xa3c0ba40e1829a 0x1c16481f681f7 0x5ea09fc1270126)) (q (w 0x29220a7c253033e 0x1ba0bac2c30986 0x1e242b5853d061e 0x9ea037c5410956) (w 0x11aa0bdc2f7163a 0x141a0a4c2f10292 0x60627084ad03da 0x5a2071c0e30545)))) (q (q (q (w 0x6409941698d42 0x119413380bc8033 0x23c40b540bd88d2 0x141a099c4c915c6) (w 0x6920b5c343095e 0xac0bd41c78126 0x26641d0851b064e 0x5ee20f82d1073a)) (q (w 0x64c0a580a5047d 0x64c0d181c683d7 0x68c114829c8347 0x28c0ee41c7838a) (w 0x776019841f05a2 0x7743928b090e45 0x64c2a081c683bb 0x7b60c981fe838f))) (q (q (w 0xe6a0fec1e50595 0x1644289826f16da 0x71406b41ff8b1e 0x1be037830a81af) (w 0x35a0e2c4cf01e2 0x1c9206bc1d30326 0xecc0ee8bc5038a 0x1c7a0e2cb090a3e)) (q (w 0x1e8442481d383da 0x2c240e28bc50e4a 0xf620e2c7270e46 0x1a3430681d31482) (w 0xda20e9c7a10a52 0x71c0f983c91216 0x1e8439885410fba 0x1a0c3f781d3050e))))) (q (q (q (q (w 0x71458487250a52 0x13c18541c7978a 0x21740318065008e 0x144c15a883e808f) (w 0x13e205853f0216 0xee01d8311008d 0x1c05b803d01f1 0xf60e7840b0142)) (q (w 0x28402781fd0075 0x8040f5810d022a 0x11e294868d0c1a 0x26bc13184331411) (w 0xb4c07f81e50042 0x2dc01e804f0596 0x1834205810d022a 0x7b429480470d1a))) (q (q (w 0x444050804e8043 0xf402740478402 0x1b343d08020807b 0x172c35e402185aa) (w 0x1d7a027c6b30452 0x18e38c82290e12 0x1a0442681b30bfd 0x19614682970a52)) (q (w 0xf608880470079 0x1c1f5833f0085 0xea021c04501da 0xf4165804303ca) (w 0x7b43658111039e 0x18c0328a61009e 0xa1c29486830aea 0x16e40bb403b8532)))) (q (q (q (w 0x64c11482010ec2 0xec38d86d903d6 0xa1c29486830f22 0x71401087a10532) (w 0x2e42010c1c7178a 0x65c16882550426 0x36c11a403b8326 0x4241858219067e)) (q (w 0x29c011801d0dde 0xec42182b901a6 0x44420980830a46 0xb540ed831905b6) (w 0x149c346860d0a3e 0x2c243a585cb0e8e 0x1e8411482aa8047 0x1d1c1d78023050e))) (q (q (w 0x71c010874b0b96 0x2f140e28b090a3e 0x4ec38f40218e46 0x2ffc072402383da) (w 0x843d080228077 0x287c3654023978a 0x9a415f803a807b 0xee20582d50d96)) (q (w 0x97c185833d0095 0x2f2021c2370252 0x1c6401d8297051a 0x8c01084e30aea) (w 0x14a4340884d038a 0x8e3d08bc503da 0x1d1c22585571185 0x59a01dc2870452)))))) (q (q (q (q (q (w 0xb5442183190572 0xaac06b87310076 0x2c2429286830f22 0x7145e280230f42) (w 0x5a2010c7230042 0x2cd4185841507c2 0x14f2011c4cf02da 0x274c1298155028e)) (q (w 0x64c0d18a5d0592 0xb54369403b832e 0x1dcc01d871a808b 0xf6485803c808f) (w 0x12e128819f02f1 0xa6a027c2710e49 0x1d6c1648a9901aa 0x1c0401d805904a6))) (q (q (w 0xecc0cb8193029a 0x11c010851f0066 0x2124022403b978a 0x94c00382c901aa) (w 0x64c0a6870103d6 0x2f140108033032e 0x68405d403b8076 0x4a40a487d9031e)) (q (w 0x11617884450492 0x1c093814f0349 0x64c0a6870103d6 0xec1788033032e) (w 0xee3d08bc50042 0x64c0a682d104a5 0x845e282ab032e 0x38a01dc7a10076)))) (q (q (q (w 0x8401d87310816 0xbc10e803c808f 0x117414f831505d2 0x3c176812908b6) (w 0x845e2803b088a 0x17436c402f808e 0x35416a85290daa 0x7ac12980070592)) (q (w 0x65c0c9814d0e02 0x845e2802f0066 0x2c2439287a1008e 0xf617d806e805f) (w 0x24ec021816f0089 0x183416240438262 0xd0c09985250d1a 0xf402181fb0616))) (q (q (w 0xbc26482f10262 0x1c8c01d8bc50042 0xb3c49f892a8043 0x654127402f8312) (w 0xbc12c82550b26 0x7040ac402f8a2a 0xf6051817a8077 0xea010cad50041)) (q (w 0xb4438f4025804a 0x1d9401186d48077 0x10e14a815e8047 0xa611e80290745) (w 0xe72017c02f04a9 0xd4428f80a3058e 0xba022c0330042 0x33452f402f8146))))) (q (q (q (q (w 0x107c02240478072 0x1660a68b02808b 0x1c8a02ec0450e65 0x30c09a4063978a) (w 0xd1c185406583ea 0x156c081841d01b2 0xa9415682cd00a2 0x14645a810f0146)) (q (w 0x14c415683930121 0x1faa037c7810fba 0xecc01e80a3029a 0x60a037c54100de) (w 0xf4051839d029a 0x1bc13083b3083e 0xf241af84250a82 0x2bd43c0403d8e66))) (q (q (w 0xf61e4803d0e42 0x1dec01d8ae1005d 0x1c7c15382610e3e 0xf2c1af803d0eee) (w 0xee1eb872a805f 0x1cbc01ec3330006 0xcc3968231005e 0x18342f781e6805f)) (q (w 0x20e130803280df 0x1cbc050c0cb0a5e 0xbe391802f014f 0xbc396833900d5) (w 0xbe1e4872f014e 0x18342d785ef0bf9 0x1e0420a8b32814f 0x8b205bc4cf0f9a)))) (q (q (q (w 0x1f742468291096e 0x2f600187cd0f02 0x1c8c061c3cd0d99 0x2dc05e40cd805e) (w 0x9141058004817b 0xd441d38b431792 0x1cbc00180cd01a7 0x116a017c3c9005e)) (q (w 0x83429740cd85da 0x32c041890481af 0x17dc08d872881b3 0x105c03c85810072) (w 0x1ac0568b43083a 0xa426d40db852a 0x302c2c7836b0a26 0xa600182d10146))) (q (q (w 0xf2c39780db0e45 0x1caa06dc3c9005e 0x39639780e38006 0x1605180010009) (w 0x1444080801908b1 0x1c8a00cc4a516fa 0x3b61e480791686 0x22f43b040f98e5e)) (q (w 0x2c42d387910e1a 0x1ac05685f10072 0x17c439e40ff8792 0xc06940ff81fe) (w 0xbc07c80fe8203 0x2d8439640f98e5e 0x1d0a07cc02f01f2 0x1dea05bc741016e)))))))) (q (q (q (q (q (q (q (w 0x20a428e825b0b0e 0x2fc140828703ea 0x3fc011876681ff 0x29407e844705d6) (w 0x1e4003848f001a 0x2f24042890114fa 0x1ac05683a71686 0x31c00180b706a2)) (q (w 0x192c3e780648047 0xa0445e80a501fa 0x25ac1fe80070e3e 0x1ac1d38bc9010a) (w 0x2512032c74106a2 0x8c07680650a02 0x36c39780e501f2 0x182011c3c9005e))) (q (q (w 0x1c3405640018002 0xf243a0876500d6 0x61d3800080c3 0x341d38b8b0e71) (w 0x28c0a240658182 0x1f542478b7d1656 0x61c03280010e72 0x1cbc07c84e300c2)) (q (w 0x8c1e4802f01b6 0x1514572818e8047 0x123c5be82210a22 0x18608087390d1e) (w 0xc03080d30e81 0x40403b86ce80c3 0x8c1e480610792 0x3e439780db005e)))) (q (q (q (w 0x1ca424780188047 0x1cc41e481870312 0xa620f80288033 0x8c06187e30031) (w 0xbc06d872f01f2 0xf8c06f826a8033 0x1d4c39c80238d0e 0x1963868752805f)) (q (w 0x3ba03bc2f30a59 0x2fc1c08065031a 0x1ac0568b4300f2 0xd0c0f44085852a) (w 0xea404480e90616 0x21604280a58e6e 0x29205bc0e91615 0x192042c08501b2))) (q (q (w 0x1d5c005875d01d6 0x1cc414a80030eaa 0x2b420683fd074e 0xc8c505406580d6) (w 0x3cc15c81110146 0xe0449884f70e22 0x2961d482950006 0x3402a824b0b1d)) (q (w 0x1d0c48a813d0816 0xea439e8003014a 0xe840a58572814b 0x44405189e70876) (w 0x24c438880f304c2 0x30e1d480030702 0x10e408e805505c9 0x1d0c069c13d0816))))) (q (q (q (q (w 0x1cdc1d480a50186 0xc032825d0e7a 0x1c9a032c731010a 0x183454940858032) (w 0x20402a86750ade 0x10f202ac4390662 0xf24088840d0752 0xc0694081810a)) (q (w 0x2fc03040858752 0x152030c10111ce 0x18439e8a0101e6 0x2f43a180030702) (w 0x4043678293004e 0x9e438840558752 0x2454473805504c2 0x4043a187370d9e))) (q (q (w 0x10e2030c731017a 0x3a4185834301e6 0x2961d483810112 0xae442680f30f4d) (w 0x218c3018a010e22 0x75c5488743024a 0xe04052873d010a 0x2961d482950006)) (q (w 0x1c4408b867f0e85 0x14d418582610686 0xea4065808901d2 0xac41398738817f) (w 0x19fc38882610146 0x2fc39e80850e86 0x1b3c1d488e7014a 0x404030825d0e6e)))) (q (q (q (w 0x13840f1816a80c3 0x8840c08545031e 0x12ac1a182850ad6 0x2f400180890616) (w 0x5442694027804e 0x144c28d85730056 0x28c21c839d0742 0x2261d48003081a)) (q (w 0xf243988915001a 0x63403840a58e4e 0x103431c87a680e3 0x1b6427b84c10572) (w 0xea43d086cb00e2 0xf4400186d7052a 0x10e453280b680e3 0x2161d4840b010a))) (q (q (w 0x2941e880710dbd 0x1c61e48727010a 0x1c9c042c0831229 0x641e4806100e2) (w 0xc2a00cc72f0102 0x1034088826909ce 0xd40ab830a80c3 0x9412d403582c6)) (q (w 0x42c15a84230a36 0x1cb4199803a804b 0x1cbc01e872c8077 0xf639783a90e4e) (w 0x1dd43a1807f12d9 0xe9c00c803d0eba 0x1d6a01ec72f0752 0x25b4391407191ee)))))) (q (q (q (q (q (w 0x1d82052c0190103 0x126c25986250cae 0xb2c13f827506d2 0x2943918a9f083e) (w 0x1cbc1d483a70032 0xe9c04040a5807a 0x29406780190e5e 0xe9c01f872f074e)) (q (w 0x12cc13a403f8e5e 0x2a7c20f82cb04fe 0x1e6c56f87148103 0x112c24d87fd050e) (w 0x18a431285ef0ca2 0x894040875306d2 0x1c41d483a70e6e 0xe9c00c803f0e6e))) (q (q (w 0xf601e872f0752 0xfe39b807f14ed 0x25d2038c20d0a59 0x1ca040c72d0032) (w 0x14c2039c0ad07e2 0xf401980a584c2 0x107c17140ad8e5e 0x1cc4005810107f2)) (q (w 0x23dc39d400b8e5e 0x2f647b8742816f 0x2fe49888f70e21 0x1cda061c8f70e79) (w 0x165c0a940cb91ee 0x1c9c0628032819f 0x192404440d38102 0x345cb8a770113)))) (q (q (q (w 0x22206cc1d70a62 0x3406c807f00f6 0x1cb439785310032 0x20405680d3007e) (w 0x92044c019007a 0x3cc47380a30222 0xa5427b80cf0572 0x23dc1c080b7017e)) (q (w 0x1cc406180bd0006 0x20400c803f0112 0x96069872f015a 0x14b41798049007d) (w 0x2c024c00301e2 0x6401e80ad004a 0x1cc4065872f0102 0xf439780190092))) (q (q (w 0x2e01280ad0102 0x7fc48a824b0019 0x9400580030816 0x2e397803d015a) (w 0xb0414a80430cc1 0xde01b8752804b 0xada01ec0510d1d 0x10e2f6870f0b5a)) (q (w 0x28dc453857b1005 0x12614a853910fe 0x2e4c4ca870d00e5 0x241400680a30e1e) (w 0x123c0018351074e 0xf435b40518142 0x1c8a01ec07f11ce 0xf405885a71322))))) (q (q (q (q (w 0x1a3c14380390c8a 0x1440508b8b001a 0x1cac0248730807b 0xc01e82a90093) (w 0x63401f403d80a2 0xf60508051007a 0x2c00180050181 0x122002c72f074e)) (q (w 0x1439780030032 0x2d1c39140058e66 0x1400c80a1007a 0x1d0a002c00b0e5e) (w 0xf9402a403f80be 0xd7c3a9802f0093 0x4369402f8a9e 0x122000c00b0e5e))) (q (q (w 0x19c400080238046 0x3042a7835f005e 0x6397800b074e 0xbe00689c10e29) (w 0xbc45e80c50ea5 0x28dc012869b0abe 0xe40008731052a 0x8a000c72f0032)) (q (w 0x2011c35f0a9e 0x1cbc00580a1007a 0x192000c0050032 0x961af872f07ce) (w 0x10bc03d80430335 0x1cc401281010dbe 0xe41f180230236 0xf4000875d0ece)))) (q (q (q (w 0x64397800b0142 0x258c39c4001800a 0x960d486ce8047 0x7544ec81130d6d) (w 0x1ec01382bb105a 0x1f8c01280c70526 0xe401b83a90046 0x1ada011c0a1007a)) (q (w 0xdc1d488f70972 0x28dc34f860d127a 0xfc0118731052a 0x28401e80050002) (w 0x600c872f0016 0x2c00080290065 0x111406640018e5e 0xac2888324800b))) (q (q (w 0xb5a005c47b0f6a 0x1dea00cc41305a2 0x1d3c3b9876d140e 0x281c36f40238006) (w 0x1cb2012c6d90dae 0x439280e3140e 0x9e39387330e5e 0xb4414887a910f5)) (q (w 0xccc32989248053 0x9c01980010e4a 0xac014873c8057 0x58401380030066) (w 0x9e000872f0e4a 0xff431e88f90f01 0x1c9a014c59b1752 0x43924027804e))))))) (q (q (q (q (q (q (w 0xa4c2f387308057 0x9c396833300f6 0x1c8a013c7270d9a 0x8bc130802f9382) (w 0x1cbc03d8293170e 0x9c019872d0056 0x2a44d540278d9a 0x38c5038726806f)) (q (w 0x25c0148732807b 0x1cbc0008725007a 0x126c1698036807f 0x1e043e6821107fa) (w 0xccc01f87210a82 0x1c94013803d07e6 0x1cca01bc0010e5e 0x1cbc0008725007a))) (q (q (w 0xa404a8090807b 0x9c1f9803d0b3a 0xdc13080010e4a 0xa639887270e5e) (w 0xde14380790c99 0x1c8c39385710051 0x1cb4000872504e2 0xa2406f80b88053)) (q (w 0xf631d83ab00e2 0x48406f831f0515 0xbcc1d583ed07ea 0xf431d800304da) (w 0x1cbc01380290e62 0x439282710e46 0xb9c004801a8053 0x19a004c08b0256)))) (q (q (q (w 0x23e4004401b971e 0x2634106801b0c86 0xbe41078261137a 0x1cbc19980330e66) (w 0xffc014854f004e 0x1c9c01589270056 0x1cb439385710e5a 0x405287128013)) (q (w 0xcc41eb40018e5e 0xe1408883fd0876 0x4071801b8e66 0xeac3d0802707ce) (w 0x240bf872f0012 0x14c2000c72f004e 0x241d58231001a 0x110a006c0010e5e))) (q (q (w 0x1afc026810510ba 0x1c088809f002e 0xf9c38c875f0bb2 0x2401383ab01ee) (w 0xa54006872f0006 0x600080290cfa 0xeac0bf83e70035 0x24013802b0002)) (q (w 0x1c8c000c72d0e5e 0x23b406b87288013 0x1cbc004803304c2 0x50c39140098052) (w 0x639680090002 0x1e5a004c72f0142 0x23041368613091e 0x1cbc00480010e4e))))) (q (q (q (q (w 0x1c8c01580091252 0x9f2000c0090286 0x25dc1c1809507fa 0x18442d7879f109a) (w 0x1ccc46082d10c36 0xcc004802b01ca 0x6436b40018002 0x1cb45f480008013)) (q (w 0x5e3fa8000801b 0x2006c00d0e4d 0x10435b401b95aa 0x1c2c36640278d9e) (w 0x1c8c34385fd0806 0xb1c23a8731029a 0x3428f80330e56 0x1a342f785af0c1a))) (q (q (w 0x429086830fde 0x75c02340298e4a 0x429080290d1a 0xbe427581de8053) (w 0x183414a82df0e66 0x148434589330d1a 0x11d4391402b8002 0x5c0158028807b)) (q (w 0xa60a38252802f 0x1c9200bc0170e65 0x5e00b8001008a 0xf4a015c00103a2) (w 0x1a34306849f0c3a 0x1ebc58486810f9e 0xfe00085210d06 0xfc3b780050ecd)))) (q (q (q (w 0x126c24e8119023e 0xa54132815d0436 0x1a342f78683084a 0x456a80010a42) (w 0x213455b8732800b 0x1400085210d02 0x1600b800d0056 0x1401fca510001)) (q (w 0x2e9c35a4005802e 0x4290868b1266 0x4c24e811e8083 0x1ebc34685ef00f6) (w 0x1b3400085210d06 0xff41414013852a 0x4c1638bf90706 0x1e7c006851f0082))) (q (q (w 0x148434589330d02 0x40028021002e 0x1cb40008ad50056 0x360318000800b) (w 0x1d22009c8b500c1 0x1c8200bc76f008a 0x1a015c713008a 0x1b3443d8499057a)) (q (w 0xc405386b502fa 0x2ff439387690806 0x14a4346851f058e 0xbc40a680150002) (w 0xcc00287310e56 0x14a434187ef007a 0x9a01ec7250002 0x429486831322)))))) (q (q (q (q (q (w 0x14a434685af0322 0x2cc03040278002 0x29c013807f11ce 0x4294868d105a) (w 0x14178814d002a 0xf439580c50e62 0x40e887250066 0x2c1200ac00115aa)) (q (w 0x5340fa81850572 0x14e439587250bbe 0x1494346860d0d06 0x6c00a80330002) (w 0x1e7c4588726804f 0x401ec5250d02 0x29c120843a8083 0x2fe41c1814d07fa))) (q (q (w 0x104019872b058e 0x1a043cf868d0a3e 0xf24292868b1266 0x2b54000829513f6) (w 0x9e00a8001004e 0x132402c82d10015 0xac0a6805d0ea2 0x400b82f10f42)) (q (w 0x2e01380050036 0x6bc2ff803f01f5 0x1e840c28647020e 0xa5434685ef0c1a) (w 0x429286830f5e 0x2e0058027002a 0x561d283e50069 0x5e00081ad0d21)))) (q (q (q (w 0xe740a083fd0cc5 0x1c94391846906a2 0x25400b82c708ea 0x16bc28f80ab00de) (w 0x213434187ef0d1a 0x429086810f9e 0x208200bc00b0f42 0x1c9439886cd06a2)) (q (w 0x428f800d058e 0x3600b807b00f2 0x11a40fc81070281 0x5d429c8c03133a) (w 0x1a342f7860d001a 0x1f3c42686830f5e 0x400585210d02 0x3402e8724801b))) (q (q (w 0x664263400d8002 0x6d42e181410cce 0x1194234833b01f6 0x345e081d1007e) (w 0x1a342f7800509c6 0x1a0442686830f5e 0x2b54000800b0a42 0x11436840018002)) (q (w 0x843a140058dbe 0x53c0a581f08017 0x4a40cb822901ba 0x36000820d01ce) (w 0x2ea00bc3750191 0x6e000818b010e 0x95a013c2b90b65 0x149434685af1296))))) (q (q (q (q (w 0x4a400d80070296 0x37403c8197042a 0xcc56a80010326 0x36006801b8e5e) (w 0x5940d5801715b5 0x85424782331722 0xcc00d812d032e 0x4e451540178002)) (q (w 0x185c305890705ba 0xe405785ab0b5a 0x4b40cb872d03ae 0xcc006801b002e) (w 0x405d400d8002 0x6e00080d4802f 0x1f6a015c0010245 0x40ad403f8002))) (q (q (w 0x10e00081768083 0x21a022c0010119 0x404740478002 0x13600081968093) (w 0x69a028c0010349 0x40b240558002 0x17600081aa80b3 0x67202fc0010375)) (q (w 0x40de40618002 0x19600081c280c7 0x6fa033c0010a79 0x40e4406f8002) (w 0x1ce00081ce80e3 0x7ba03dc0010605 0x40fb407f8002 0x21e00081548103)))) (q (q (q (w 0x87a044c0010405 0x4111408b8002 0x23e0008226811b 0x4ba048c0010455) (w 0x412140978002 0x29e0008246814b 0x8fa007c001001d 0x40f840a98002)) (q (w 0x2b6000812c8157 0x64a057c001024d 0x404940b18002 0x2ce00082288127) (w 0x68a05bc00101b9 0x409f40b98002 0x600081ea8177 0x1cfa020c1190081))) (q (q (w 0x183447d400b8016 0x14942aa868d012a 0x1e40598287009a 0x2ce01980b1016e) (w 0x1cba05bc20d00c5 0x2ce01980b70166 0x2b6a05bc72f15aa 0xcc0068a3f0112)) (q (w 0x174054806f02b2 0x2b4059800f00b2 0x84397400d8066 0x2dc0568b8a801f) (w 0x56202cc72d0066 0xdc038406f82e6 0x27c04c800700c2 0x2dc056800d012a))))))))) (q (q (q (q (q (q (w 0xcc026805903ae 0x21c003400d8166 0x2ac02e4037814e 0x28c03480b10002) (w 0x5a02cc723001a 0x172030c049015e 0x1844e98007008e 0xca023c0b10002)) (q (w 0x19c01b405980b2 0x2b6c12c81470296 0x1c6058804d0172 0x11a02cc0590e49) (w 0x1643934047809a 0x1c00d8ada80b3 0x134051807304aa 0x253a00dc0010162))) (q (q (w 0x2e414380430536 0xae456d82d90126 0x1fbc051801b04aa 0x2c434686830c1a) (w 0x1341af80690a4a 0x1c9c006803300b2 0x1ce026837280b3 0x16639280590e5d)) (q (w 0x1c02480af0085 0x25402e4043814e 0x51c531404980f2 0x95c0a580aa8113) (w 0x25ec3b9409980ba 0x1ca204fc7410dba 0x26c01d40a7801a 0x1c9c02c80030106)))) (q (q (q (w 0xee393800d00d2 0x51c0a580670085 0x1c402940438162 0x1845c8803b0702) (w 0xe0402980b1009a 0x8ec3bb871d0076 0xea029c03b0f42 0x344157403d807a)) (q (w 0xf241d8837f16c6 0xfc0f082870d0a 0xe04030804500fe 0x34058804d0076) (w 0xfc46b873e807f 0x1dc438e85770db6 0x1e840298539007a 0xea01ec03b07fe))) (q (q (w 0x2e4418403f8bc6 0x1c6c021c04d0086 0xfc04180a10ee6 0x26c39e4053807a) (w 0xec1c0804f00a6 0xca029c03d0106 0xca02cc07f0112 0x1d40418059009a)) (q (w 0xf401d853907fe 0xb84388405980a6 0x268c02487de80e3 0x1c439183ff0796) (w 0xfc02c803b0106 0x4da01ec03d00a6 0x24a401d404980ca 0x14943bb403d807a))))) (q (q (q (q (w 0xec1ff81b714da 0x14e01d82710e46 0x166006854f1589 0x14e029803d0e5e) (w 0x340018a070ebd 0xc021871880cb 0xe040118a070106 0x14c01f84e30aea)) (q (w 0xec494803b007a 0xc05282b28047 0xccc08c80568087 0x9450387190116) (w 0xffc2ba80650aee 0xfc29c800309c6 0xec01e80530046 0xfc1d680428047))) (q (q (w 0x8c029803b0702 0x262011c727007a 0x1343554025809a 0x4a01dc84d015a) (w 0x5343e1401387da 0xd6404e8701011a 0x405c8087000e 0x6006804d0162)) (q (w 0x41b0814700cd 0xcc01ec04d0172 0x1b3a01fcad50e62 0x28c00d802b004e) (w 0x9e01980b1008e 0xb54019801b0d99 0x1c9456a803f004e 0xc40e680e0804f)))) (q (q (q (w 0x95c04a8add108e 0x2c40a682530572 0x214397402b809a 0x242c5e740318046) (w 0xea405280350e22 0x103400980150e5e 0x1e8401187310062 0x5c2009c725004e)) (q (w 0x5636d873f1632 0xf241e8806b0e21 0x1b430287af0aba 0x44c52586cb0d66) (w 0x6e402d80a50222 0x1e84206872f0752 0x14e42a780270046 0x4e39687250026))) (q (q (w 0x74400940279782 0x5d40a084688063 0x9c34087cf109a 0x1a0c3d785390942) (w 0x1494346860d15e2 0xcc015872b014e 0x102013c72f0062 0x2b54013402b850e)) (q (w 0x340248016804f 0x9e013872e802f 0xec30840318142 0x29c00980b51182) (w 0x1c8c01880030e56 0x9c01180ad1382 0xda009c72d0066 0xc040825300de)))))) (q (q (q (q (q (w 0x1cc2013c0ad009a 0x259c5824031807a 0xc40eb82dd0572 0x2114019804d0026) (w 0x2b1400940318e5e 0xd600680310a9e 0x23ac14c801b0db5 0x127429c80b100e6)) (q (w 0xde00680130ec6 0x72c349811103b1 0xe4062840d002a 0xd43b1849d006e) (w 0x4c01180330062 0x1dc0424015801a 0xea4001801309c6 0x1c9400a800d0046))) (q (q (w 0x4a018c1d1002b 0x4a018c03100b2 0xc439740138f72 0x8c138802e8063) (w 0xcc01880ad002a 0x1cac00687290026 0x26ea009c0310006 0x92003c00700f6)) (q (w 0x2c40308b910162 0xa200ac033009a 0x8e058804d059e 0x1cca003c0ab000d) (w 0x51c51540258026 0x4143806705b2 0x12000c0b1009a 0x43bd82d50036)))) (q (q (q (w 0x2c2434687510c1a 0x5400580210a4a 0x142000c0130066 0x7416480930096) (w 0x1c0a5825704a6 0x2c4026806100fe 0x439740058046 0x1d4c0d886d48003)) (q (w 0x2ea003c00d0ec2 0x20c02f8055011e 0x2e01980230002 0x1ce413b829b0ffd) (w 0x1400587410e7a 0x20c01280970136 0xcc0008003088e 0x26c3964015801a))) (q (q (w 0x1a00dc0010106 0x10ac31f870915f6 0xa6c04f801b0666 0x9404b809b0016) (w 0x20c212801506be 0x1e00680010066 0x111c01280050e45 0x3401980010006)) (q (w 0x1d4c01686d2800b 0x2b4c1b14015801a 0x1b543a383d100fa 0x1b3200ec00d009a) (w 0x5448a801d005a 0x25c00587310036 0xcc0038005004a 0x3d2000c0010106))))) (q (q (q (q (w 0x1741678bd70022 0x22c022807f002e 0x1600080ad009a 0x9a003cad50001) (w 0xb44048872f000a 0x9401980070002 0x1e1c08068800b 0x1639680050e45)) (q (w 0x3400182f304d9 0x1a245ad400b8002 0x401c800512b2 0x401c8bfd0eb2) (w 0xbcc03180328023 0x1427180110006 0xaa008c00d0002 0x297c3238a9b00f2))) (q (q (w 0x1340eb80010072 0x1cbc00080050066 0x540058722802b 0x1600284e30022) (w 0x3c012400b86be 0x1c000400f8016 0x234c3904007801a 0x1c3ae83a9014a)) (q (w 0x400980030ede 0x2b411c4007801e 0x1c0078033009a 0x1c5415087c6800f) (w 0x153c1d680a50e2e 0x1e840078007009e 0x340058001000a 0x1c641d680a48023)))) (q (q (q (w 0x1c00187a10022 0x72005c00b001e 0x1c5c3b380ad0032 0x2c0078007009e) (w 0x4c002800d0f42 0x1e445a082de8023 0x186c30985570c1a 0xe446086e111fa)) (q (w 0x44003804f0f8e 0x1c5a008c0050002 0x56006800f00c6 0x18c474803911f9) (w 0xc00882f3002a 0x1e840078007009e 0x46002800d0002 0xbcc01c801f0011))) (q (w 0x1dbc38c80ad0a5e 0x13c00187a10022 0x14005800f000e 0x9800d0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h58 h59 h64 h79 h100 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R (R (R Z2408 u15 15) u39 39) u45 45),Z3613⟩,⟨Z478,(R u85 Z1490 85),(R Z2646 u123 123),Z3858⟩,⟨(R u79 Z765 79),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),(R Z2906 u128 128),Z4041⟩,⟨Z1040,Z2170,(R (R Z3234 u59 59) u64 64),Z1040⟩⟩,⟨⟨(R u65 Z118 65),Z1325,(R u79 Z2428 79),Z3708⟩,⟨(R u79 Z556 79),Z1532,Z2771,Z3880⟩,⟨(R (R Z908 u2 2) u17 17),(R u101 Z1987 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4064⟩,⟨(R u85 Z1106 85),(R Z2221 u123 123),Z3341,(R u85 Z1106 85)⟩⟩,⟨⟨Z284,(R (R Z1366 u28 28) u59 59),(R Z2486 u128 128),Z3760⟩,⟨(R u79 Z656 79),(R u32 Z1560 32),Z2811,Z3914⟩,⟨(R (R Z957 u3 3) u17 17),Z2047,(R u121 Z3132 121),Z4122⟩,⟨(R u85 Z1167 85),(R u101 Z2317 101),Z3505,(R u85 Z1167 85)⟩⟩,⟨⟨Z402,Z1429,(R Z2593 u122 122),Z3792⟩,⟨Z713,Z1755,(R Z2858 u117 117),Z4017⟩,⟨Z992,(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4144⟩,⟨Z1215,Z2365,Z3557,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1282 u81 81),Z2413,Z3617⟩,⟨Z502,(R u32 Z1501 32),Z2678,Z3862⟩,⟨(R u79 Z774 79),(R u101 Z1895 101),(R Z2910 u128 128),Z4047⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u35 35) u44 44) u59 59),Z3257,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1337 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩,⟨(R u12 Z567 12),Z1544,Z2792,Z3884⟩,⟨Z924,(R u101 Z1997 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u33 Z4087 33)⟩,⟨(R u85 Z1111 85),Z2255,Z3434,(R u85 Z1111 85)⟩⟩,⟨⟨Z290,Z1372,Z2541,Z3764⟩,⟨Z690,Z1592,Z2837,Z3944⟩,⟨Z969,Z2057,(R u121 Z3144 121),Z4126⟩,⟨(R u85 Z1171 85),Z2329,Z3510,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1446 u76 76) u96 96),(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),Z3826⟩,⟨Z721,(R (R Z1760 u97 97) u100 100),Z2869,Z4024⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2143 u34 34) u44 44) u58 58),Z3204,Z4150⟩,⟨Z1224,Z2369,Z3566,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1296,(R u79 Z2417 79),Z3652⟩,⟨(R Z506 u76 76),(R u32 Z1511 32),Z2686,Z3868⟩,⟨(R u79 Z807 79),(R u101 Z1934 101),(R u121 Z2939 121),Z4054⟩,⟨Z1076,Z2201,(R (R Z3262 u123 123) u128 128),Z1076⟩⟩,⟨⟨Z141,Z1341,Z2466,Z3721⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1548 u96 96),Z2796,Z3901⟩,⟨Z929,Z2011,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u33 Z4099 33)⟩,⟨(R u21 Z1133 21),(R (R Z2274 u76 76) u100 100),Z3446,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1384,(R (R (R Z2567 u34 34) u52 52) u58 58),Z3780⟩,⟨Z700,(R u79 Z1598 79),Z2841,Z3951⟩,⟨Z979,(R u121 Z2093 121),Z3166,Z4132⟩,⟨(R u32 Z1191 32),Z2348,Z3517,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u21 Z1458 21),Z2627,Z3830⟩,⟨(R u79 Z753 79),Z1810,(R Z2883 u64 64),Z4030⟩,⟨Z1023,Z2154,(R Z3209 u122 122),Z4162⟩,⟨(R Z1233 u96 96),Z2373,Z3572,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),(R u79 Z2424 79),Z3658⟩,⟨(R u79 Z550 79),(R u32 Z1516 32),(R Z2699 u100 100),Z3875⟩,⟨Z883,(R u101 Z1939 101),(R u121 Z2943 121),Z4058⟩,⟨(R u21 Z1083 21),Z2214,Z3333,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1358,(R Z2482 u128 128),Z3752⟩,⟨(R u79 Z647 79),Z1553,(R Z2802 u117 117),Z3908⟩,⟨Z936,Z2031,(R u57 Z3106 57),Z4116⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3491,(R u85 Z1156 85)⟩⟩,⟨⟨Z369,(R Z1392 u123 123),(R Z2588 u122 122),Z3786⟩,⟨Z705,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2851,Z3957⟩,⟨(R Z985 u81 81),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),Z4138⟩,⟨Z1201,Z2358,Z3524,Z1201⟩⟩,⟨⟨Z459,(R u85 Z1481 85),(R Z2641 u123 123),Z3835⟩,⟨(R u79 Z761 79),(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52),Z2888,Z4034⟩,⟨Z1036,(R Z2166 u122 122),Z3226,Z4166⟩,⟨(R u57 Z1242 57),Z2379,Z3579,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2409,Z3614⟩,⟨Z491,(R u85 Z1493 85),Z2674,Z3859⟩,⟨(R u79 Z771 79),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R Z2907 u128 128),Z4042⟩,⟨Z1041,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59),Z3251,Z1041⟩⟩,⟨⟨(R u65 Z125 65),Z1326,Z2429,Z3710⟩,⟨(R u79 Z557 79),Z1533,(R (R Z2777 u38 38) u53 53),Z3881⟩,⟨Z920,(R u101 Z1988 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u33 Z4081 33)⟩,⟨(R u85 Z1107 85),(R Z2222 u123 123),Z3372,(R u85 Z1107 85)⟩⟩,⟨⟨Z285,Z1368,(R Z2487 u128 128),Z3761⟩,⟨(R u79 Z657 79),(R u32 Z1562 32),Z2824,Z3915⟩,⟨(R (R Z959 u3 3) u17 17),Z2051,(R u121 Z3137 121),Z4123⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),Z3506,(R u85 Z1168 85)⟩⟩,⟨⟨Z403,Z1435,Z2594,Z3817⟩,⟨Z718,Z1756,Z2859,Z4018⟩,⟨(R Z1010 u28 28),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3192,Z4145⟩,⟨Z1218,Z2366,Z3559,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,Z2414,Z3618⟩,⟨Z503,(R u32 Z1503 32),Z2680,Z3863⟩,⟨(R u79 Z775 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2911 u128 128),Z4048⟩,⟨(R u85 Z1062 85),(R (R (R Z2196 u35 35) u41 41) u59 59),(R (R Z3258 u123 123) u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1338 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3716⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1545,Z2793,Z3885⟩,⟨Z925,(R u101 Z1998 101),Z3098,(R u33 Z4089 33)⟩,⟨(R u85 Z1112 85),Z2261,Z3436,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1373,(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z3775⟩,⟨(R Z694 u16 16),(R u79 Z1595 79),Z2838,Z3945⟩,⟨Z970,(R Z2058 u100 100),(R u121 Z3150 121),Z4129⟩,⟨Z1180,Z2341,Z3512,Z1180⟩⟩,⟨⟨(R u65 Z437 65),Z1447,(R (R (R Z2619 u35 35) u52 52) u59 59),Z3827⟩,⟨Z722,(R (R Z1761 u97 97) u100 100),Z2875,Z4025⟩,⟨(R (R Z1015 u28 28) u52 52),Z2144,(R (R Z3205 u122 122) u128 128),Z4151⟩,⟨Z1227,Z2370,Z3568,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1305,(R u79 Z2418 79),Z3653⟩,⟨(R Z507 u76 76),(R u32 Z1512 32),Z2688,Z3870⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),(R u121 Z2940 121),Z4055⟩,⟨(R u21 Z1077 21),Z2203,(R Z3263 u123 123),(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1352,Z2472,Z3722⟩,⟨Z618,(R Z1549 u96 96),Z2797,Z3902⟩,⟨(R Z930 u81 81),(R u36 Z2028 36),(R (R Z3102 u122 122) u123 123),(R u33 Z4101 33)⟩,⟨(R u21 Z1140 21),(R (R Z2275 u76 76) u100 100),Z3454,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1389 u123 123),Z2574,Z3782⟩,⟨Z701,(R u79 Z1599 79),Z2842,Z3952⟩,⟨Z980,(R u121 Z2096 121),Z3167,Z4133⟩,⟨(R u32 Z1193 32),(R (R Z2351 u38 38) u45 45),Z3519,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u21 Z1462 21),Z2630,Z3831⟩,⟨(R u79 Z756 79),Z1811,(R (R Z2884 u52 52) u64 64),Z4031⟩,⟨Z1030,Z2156,(R (R Z3210 u122 122) u128 128),Z4163⟩,⟨(R Z1234 u96 96),Z2374,Z3574,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1314 u28 28) u58 58),Z2425,Z3660⟩,⟨(R u79 Z551 79),Z1518,Z2753,Z3876⟩,⟨Z898,(R u101 Z1941 101),(R u121 Z2944 121),Z4061⟩,⟨(R u21 Z1085 21),(R Z2217 u123 123),Z3335,(R u21 Z1085 21)⟩⟩,⟨⟨Z173,(R (R Z1363 u28 28) u59 59),Z2483,Z3756⟩,⟨(R u79 Z648 79),(R u32 Z1554 32),(R Z2803 u117 117),Z3909⟩,⟨Z941,(R (R Z2035 u38 38) u39 39),(R u57 Z3112 57),Z4117⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3500,(R u85 Z1157 85)⟩⟩,⟨⟨Z372,(R Z1393 u123 123),(R Z2589 u122 122),Z3787⟩,⟨Z706,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2852,Z3958⟩,⟨(R Z988 u81 81),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64),Z4139⟩,⟨(R u32 Z1202 32),Z2359,Z3525,(R u32 Z1202 32)⟩⟩,⟨⟨(R u12 Z471 12),(R u85 Z1482 85),(R Z2642 u123 123),Z3839⟩,⟨(R u79 Z762 79),(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44),Z2889,(R u33 Z4036 33)⟩,⟨Z1037,(R Z2167 u122 122),Z3231,Z4167⟩,⟨(R u57 Z1248 57),Z2380,Z3602,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),Z2411,Z3615⟩,⟨Z492,Z1496,Z2675,Z3860⟩,⟨(R u79 Z772 79),(R u101 Z1889 101),Z2908,Z4043⟩,⟨(R u21 Z1046 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3252,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1328,Z2435,Z3712⟩,⟨Z558,Z1536,Z2790,Z3882⟩,⟨Z922,(R u101 Z1995 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u33 Z4083 33)⟩,⟨(R u85 Z1108 85),Z2250,Z3432,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1369,(R u121 Z2516 121),Z3762⟩,⟨(R Z669 u69 69),(R Z1579 u15 15),(R (R Z2829 u39 39) u53 53),Z3917⟩,⟨(R (R Z962 u3 3) u17 17),Z2052,(R u121 Z3138 121),Z4124⟩,⟨(R u85 Z1169 85),(R u101 Z2322 101),Z3508,(R u85 Z1169 85)⟩⟩,⟨⟨Z404,(R (R Z1441 u76 76) u96 96),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),Z3823⟩,⟨Z719,Z1757,Z2862,(R u33 Z4020 33)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z3193,Z4146⟩,⟨Z1220,Z2367,Z3563,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1293,(R u79 Z2415 79),Z3619⟩,⟨Z504,(R u32 Z1504 32),Z2682,Z3864⟩,⟨(R u79 Z776 79),(R u101 Z1932 101),(R u57 Z2925 57),Z4049⟩,⟨(R u85 Z1066 85),Z2197,(R (R Z3259 u123 123) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1339 u122 122),Z2462,Z3718⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1546,Z2794,Z3886⟩,⟨Z926,(R u101 Z1999 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u33 Z4095 33)⟩,⟨(R u21 Z1130 21),(R (R Z2271 u76 76) u100 100),Z3437,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1375,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3776⟩,⟨(R Z695 u16 16),(R u79 Z1596 79),Z2839,(R u33 Z3947 33)⟩,⟨Z971,(R Z2059 u100 100),(R Z3155 u117 117),Z4130⟩,⟨Z1182,Z2342,Z3514,Z1182⟩⟩,⟨⟨(R u65 Z441 65),(R u21 Z1452 21),(R (R (R Z2620 u35 35) u49 49) u59 59),Z3828⟩,⟨Z723,Z1808,(R (R Z2880 u52 52) u64 64),Z4026⟩,⟨Z1017,Z2145,(R (R Z3206 u122 122) u128 128),Z4152⟩,⟨(R Z1229 u96 96),Z2371,Z3569,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),Z2420,Z3654⟩,⟨Z512,(R u32 Z1513 32),Z2691,Z3873⟩,⟨Z818,(R u101 Z1937 101),(R u121 Z2941 121),Z4056⟩,⟨(R u21 Z1078 21),Z2205,Z3328,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1353,Z2474,Z3724⟩,⟨(R (R (R (R Z644 u5 5) u9 9) u15 15) u45 45),(R Z1550 u96 96),Z2798,(R u33 Z3904 33)⟩,⟨(R Z931 u81 81),(R u36 Z2029 36),(R (R Z3104 u122 122) u128 128),Z4114⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3458,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1390 u123 123),Z2579,Z3783⟩,⟨Z703,(R u32 Z1608 32),Z2849,Z3953⟩,⟨Z982,(R u121 Z2100 121),Z3168,Z4134⟩,⟨(R u32 Z1199 32),(R (R Z2354 u38 38) u45 45),Z3521,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u21 Z1467 21),Z2636,Z3832⟩,⟨(R u79 Z757 79),(R (R Z1813 u97 97) u100 100),(R (R Z2885 u52 52) u64 64),Z4032⟩,⟨Z1033,Z2158,Z3211,Z4164⟩,⟨Z1235,Z2375,Z3577,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1315,(R u79 Z2426 79),Z3694⟩,⟨Z554,Z1519,Z2764,Z3878⟩,⟨Z901,(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4062⟩,⟨(R u85 Z1103 85),(R Z2219 u123 123),Z3337,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R (R Z1364 u28 28) u59 59),(R Z2484 u128 128),Z3758⟩,⟨Z650,(R u32 Z1557 32),(R Z2804 u117 117),Z3910⟩,⟨Z943,Z2045,(R u57 Z3118 57),Z4120⟩,⟨(R u85 Z1159 85),(R u101 Z2313 101),Z3501,(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1422,(R Z2591 u122 122),Z3789⟩,⟨Z707,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2855 u117 117),Z3959⟩,⟨Z989,(R Z2112 u97 97),(R (R Z3181 u58 58) u64 64),Z4140⟩,⟨Z1205,Z2361,Z3545,Z1205⟩⟩,⟨⟨(R u12 Z472 12),(R u85 Z1487 85),(R Z2644 u123 123),Z3840⟩,⟨(R u79 Z763 79),(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52),Z2897,Z4039⟩,⟨Z1038,(R Z2168 u122 122),(R (R Z3232 u59 59) u64 64),Z1038⟩,⟨(R (R Z1256 u9 9) u17 17),Z2382,Z3608,(R (R Z1256 u9 9) u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1277 121),(R u79 Z2412 79),Z3616⟩,⟨Z495,Z1500,Z2677,Z3861⟩,⟨(R u79 Z773 79),(R u101 Z1891 101),(R Z2909 u128 128),Z4046⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59),Z3253,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1336 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3713⟩,⟨(R Z562 u76 76),Z1543,Z2791,Z3883⟩,⟨Z923,(R u101 Z1996 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u33 Z4085 33)⟩,⟨(R u85 Z1109 85),Z2252,Z3433,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,Z1370,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3763⟩,⟨Z671,(R u79 Z1591 79),(R (R Z2830 u39 39) u53 53),Z3943⟩,⟨Z967,Z2053,(R u121 Z3143 121),Z4125⟩,⟨(R u85 Z1170 85),Z2325,Z3509,(R u85 Z1170 85)⟩⟩,⟨⟨Z405,(R (R Z1445 u76 76) u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3825⟩,⟨Z720,Z1758,Z2863,Z4023⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2142 u34 34) u41 41) u58 58),Z3194,Z4147⟩,⟨Z1221,Z2368,Z3564,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1294,Z2416,Z3620⟩,⟨Z505,Z1507,Z2684,Z3866⟩,⟨(R u79 Z805 79),(R u101 Z1933 101),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R u33 Z4051 33)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2198,(R (R Z3260 u123 123) u128 128),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R Z1340 u122 122),Z2465,Z3719⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1547 u96 96),Z2795,Z3900⟩,⟨Z927,(R u101 Z2000 101),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u33 Z4097 33)⟩,⟨(R u21 Z1131 21),(R (R Z2273 u76 76) u100 100),Z3439,(R u21 Z1131 21)⟩⟩,⟨⟨Z333,Z1381,(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),Z3778⟩,⟨Z698,Z1597,Z2840,Z3950⟩,⟨Z972,(R Z2060 u100 100),Z3158,Z4131⟩,⟨(R u32 Z1187 32),Z2345,Z3515,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u21 Z1456 21),Z2626,Z3829⟩,⟨(R u79 Z751 79),Z1809,(R (R Z2881 u52 52) u64 64),Z4027⟩,⟨Z1020,Z2152,(R (R Z3207 u122 122) u128 128),Z4153⟩,⟨(R Z1230 u96 96),Z2372,Z3570,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),(R u79 Z2421 79),Z3656⟩,⟨(R u12 Z522 12),(R u32 Z1515 32),(R Z2696 u100 100),Z3874⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1938 101),(R u121 Z2942 121),Z4057⟩,⟨(R u21 Z1080 21),Z2211,Z3331,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1355,Z2479,Z3747⟩,⟨(R u79 Z645 79),(R Z1552 u96 96),Z2799,Z3907⟩,⟨(R Z932 u81 81),(R u36 Z2030 36),Z3105,Z4115⟩,⟨(R u21 Z1144 21),(R u101 Z2307 101),Z3488,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1391 u123 123),Z2580,Z3784⟩,⟨Z704,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2850,Z3954⟩,⟨(R Z983 u81 81),(R u121 Z2102 121),Z3178,Z4137⟩,⟨(R u32 Z1200 32),Z2356,Z3522,(R u32 Z1200 32)⟩⟩,⟨⟨Z455,(R u85 Z1475 85),Z2639,Z3833⟩,⟨(R u79 Z759 79),(R (R Z1814 u97 97) u100 100),Z2886,Z4033⟩,⟨Z1035,(R Z2164 u122 122),Z3225,Z4165⟩,⟨(R u57 Z1239 57),Z2377,Z3578,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1316,(R u79 Z2427 79),Z3707⟩,⟨(R u79 Z555 79),Z1525,Z2768,Z3879⟩,⟨(R (R Z906 u2 2) u17 17),(R u101 Z1986 101),Z3052,Z4063⟩,⟨(R u85 Z1104 85),(R Z2220 u123 123),Z3339,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R (R Z1365 u28 28) u59 59),(R Z2485 u128 128),Z3759⟩,⟨Z651,(R u32 Z1558 32),Z2806,Z3911⟩,⟨Z945,Z2046,(R (R Z3129 u45 45) u53 53),Z4121⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3503,(R u85 Z1166 85)⟩⟩,⟨⟨Z401,Z1424,(R Z2592 u122 122),Z3791⟩,⟨Z709,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2856 u117 117),Z3960⟩,⟨Z990,Z2117,(R Z3183 u58 58),Z4141⟩,⟨Z1214,Z2362,Z3555,Z1214⟩⟩,⟨⟨(R u12 Z475 12),(R u85 Z1488 85),(R Z2645 u123 123),Z3854⟩,⟨(R u79 Z764 79),(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52),Z2898,Z4040⟩,⟨Z1039,(R Z2169 u122 122),(R (R Z3233 u59 59) u64 64),Z1039⟩,⟨(R u121 Z1265 121),Z2388,Z3610,(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
