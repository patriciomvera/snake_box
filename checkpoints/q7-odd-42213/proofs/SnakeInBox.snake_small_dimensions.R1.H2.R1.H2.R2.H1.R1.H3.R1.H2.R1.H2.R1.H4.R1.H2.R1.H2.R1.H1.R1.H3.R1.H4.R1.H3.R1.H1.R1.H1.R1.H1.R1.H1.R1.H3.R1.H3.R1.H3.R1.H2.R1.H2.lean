import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 5436383241) (lf 131407143362735)) (node (node (lf 92919001391241) (lf 11274838056) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160329) (lf 6510223377) (lf 1153061708313116862)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 121510666272924) (lf 3244331)) (node (lf 1286173) (lf 12819325083) (lf 1612345298024710182) (lf 3293535))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1925327) (lf 9445818464107210014928)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 1925295) (lf 712787) (lf 3260675)) (node (node (lf 100615582834835) (lf 2031723) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 123710025162959) (lf 3424567)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 136905372803301) (lf 3506533))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 15906480269) (lf 17249018089)) (node (node (lf 7674638247921714299016) (lf 16644489270) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992653) (lf 1540282755446259734) (lf 3522833)) (node (lf 18143619768341) (lf 1396149973036711974) (lf 193520556818512) (lf 3375433)) (node (lf 855771900466610318) (lf 1614019) (lf 7584194661) (lf 3375473))) (node (node (node (lf 1677795335) (lf 548899) (lf 1677795335) (lf 1677795335)) (lf 22542605918217) (lf 14966972615) (lf 25502367852)) (node (node (lf 1946329107) (lf 2031683) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 136354006220952) (lf 3293473)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 6913040483) (lf 3391829)) (node (lf 10805813401) (lf 6912925767) (lf 62129856897071) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 180324605132808) (lf 9372022478413690945710)) (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 132506252353743) (lf 141304358904033)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 69825498701915) (lf 3178801)) (node (lf 88521223397525) (lf 103916332548268) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 927837190414786694) (lf 131953475846196) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703013) (lf 5839151123) (lf 3416479)) (node (node (lf 14429659287) (lf 16644964464) (lf 14429659287) (lf 14429659287)) (lf 29140480991253) (lf 15101321423) (lf 3359035)) (node (lf 14966595735) (lf 4228259873) (lf 1117024664621465828) (lf 3424615))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 6376005711) (lf 16712016057)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 122609976533143) (lf 3277079)) (node (lf 1261021641035644936) (lf 105015777091751) (lf 193520556703776) (lf 3490121)) (node (lf 999903581619536014) (lf 6778626117) (lf 7584194605) (lf 3482023))) (node (node (node (lf 1677795333) (lf 15033720928) (lf 1677795333) (lf 1677795333)) (lf 1333091880732508168) (lf 14966972559) (lf 3113068)) (node (node (lf 1946361877) (lf 123159664394326) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 8255168603) (lf 3326245)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 55531981545509) (lf 3539285)) (node (lf 15100813465) (lf 56630687883271) (lf 69826438291535) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 88253503491431971867082756) (lf 745549) (lf 1657386792662171696)) (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 483373) (lf 123709085556881) (lf 141304291786976)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 69825364451415) (lf 3375413)) (node (lf 103914386186381) (lf 4228309039) (lf 127558852591782) (lf 3514795))) (node (node (node (lf 11074183301) (lf 10201423896) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 7315497029) (lf 1007667)) (node (node (lf 82208726765350394861289480) (lf 13087719478) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315234853) (lf 186922480205844) (lf 3514795)) (node (lf 12282159251) (lf 1387137825643986964) (lf 17114587355) (lf 3408193)) (node (lf 14966546583) (lf 175926021586976) (lf 1117024664621449384) (lf 3178861))) (node (node (node (lf 13355835527) (lf 15771861020) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 5302181903) (lf 141303956054201)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 118761685827734) (lf 3424537)) (node (lf 101715631349911) (lf 104465954168998) (lf 141302345474257) (lf 3244363)) (node (lf 53328528777241) (lf 6778626117) (lf 132507057823949) (lf 3391859))) (node (node (node (lf 2751668233) (lf 1335403) (lf 2751668233) (lf 2751668233)) (lf 101716705222823) (lf 6510223439) (lf 1720444884831944766)) (node (node (lf 1946329093) (lf 15772336214) (lf 1946329093) (lf 1946329093)) (lf 3288719401) (lf 14832853147) (lf 3326247)) (node (lf 1270064576834265106) (lf 1116994424628740248) (lf 1603336999258325028) (lf 3473751)) (node (lf 123705863938193) (lf 127008023044231) (lf 110621361574202983892762670) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 1794253) (lf 132507192107185)) (node (node (lf 1216014783430647814) (lf 12080144436) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1532077) (lf 1008921229322190992) (lf 3195139)) (node (node (lf 10256632912558071889926) (lf 16644882534) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1080961229026328720) (lf 12913288357382577635406) (lf 3506485)) (node (lf 6936696433977169445004) (lf 12819325111) (lf 128108608659625) (lf 3375461))) (node (node (node (lf 1543577607) (lf 139648178307096) (lf 1543577607) (lf 1543577607)) (lf 30239724199943) (lf 14027432077) (lf 1666398938913718322)) (node (node (lf 114908697043081) (lf 126456051843126) (lf 114908697043081) (lf 114908697043081)) (lf 15906250925) (lf 52232641372183) (lf 3178761)) (node (lf 14429642887) (lf 846777897163456660) (lf 17114587343) (lf 3522881)) (node (lf 12819030159) (lf 565315) (lf 1007723) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 14027448519) (lf 1007707)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 136903762043033) (lf 3195163)) (node (lf 119309428007061) (lf 101717107974313) (lf 9445746397716005191840) (lf 3359055)) (node (lf 53328528744465) (lf 112163408068740) (lf 1067481769849749676) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 2031779) (lf 92919001325703) (lf 92919001325703)) (lf 128105521160359) (lf 7583965261) (lf 141304358756543)) (node (node (lf 86321931657363) (lf 125359358771296) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 123709890863261) (lf 3457321)) (node (lf 102814874558611) (lf 8254906427) (lf 1892455) (lf 3391835)) (node (lf 417827) (lf 1035945575395639430) (lf 140203907735759) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 180325276237892) (lf 140203773255855)) (node (node (lf 756688309476966532) (lf 13087604776) (lf 756688309476966532) (lf 756688309476966532)) (lf 6789194545579406164104) (lf 7583965201) (lf 140203706269886)) (node (node (lf 99516071190661) (lf 16644833376) (lf 99516071190661) (lf 99516071190661)) (lf 7583703057) (lf 123160135041180) (lf 3260715)) (node (lf 1279039888305635348) (lf 104466222637210) (lf 1612349146650951718) (lf 3318163))) (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499013) (lf 1794243) (lf 9445818464107210014896)) (node (node (lf 11745222791) (lf 126455917625396) (lf 11745222791) (lf 11745222791)) (lf 1925307) (lf 745555) (lf 3293443)) (node (node (lf 118207768879251) (lf 2031851) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 140202833862871) (lf 3473719)) (node (lf 10805797015) (lf 17114325175) (lf 132506789388457) (lf 3539301))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 17249018073)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 122610110881991) (lf 3178773)) (node (lf 13745439023113) (lf 1396149973036711958) (lf 193520556818464) (lf 3408201)) (node (lf 999887088542466190) (lf 1630403) (lf 62129722662989) (lf 3408241))) (node (node (node (lf 2751537159) (lf 1335363) (lf 2751537159) (lf 2751537159)) (lf 10920688686960707141640) (lf 16040714439) (lf 25502367852)) (node (node (lf 3556941843) (lf 2031811) (lf 3556941843) (lf 3556941843)) (lf 11745419407) (lf 136354476007576) (lf 3178789)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 10805813393) (lf 5839052807) (lf 69826572574799) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 180325276237832) (lf 1974385)) (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 123709085573265) (lf 141303956250849)) (node (node (lf 30238247673875) (lf 15772450916) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849681) (lf 53332690001999) (lf 3244337)) (node (lf 121506840682651) (lf 1564735) (lf 130857454854342) (lf 3440993))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 1187857) (lf 16644472884) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 5570600981) (lf 3449251)) (node (node (lf 100615582834823) (lf 139654083887216) (lf 100615582834823) (lf 100615582834823)) (lf 169328347856932) (lf 17114603743) (lf 3277119)) (node (lf 14966841505) (lf 175926021586976) (lf 1080992019110461608) (lf 3457383))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 7449747535) (lf 16711884985)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 122060287959238) (lf 3326231)) (node (lf 1261025489527685128) (lf 105015777091735) (lf 141302345490649) (lf 3539273)) (node (lf 999903581216882830) (lf 827461) (lf 7315693645) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 15301640227) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732491784) (lf 16040714383) (lf 2089087)) (node (node (lf 29138736029701) (lf 125358687682646) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 6376087579) (lf 3211559)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 59930162274341) (lf 3359063)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 69826438291503) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 112710479093893) (lf 16644374568) (lf 112710479093893) (lf 112710479093893)) (lf 10994736881380318609442) (lf 132505178579089) (lf 141303889133792)) (node (node (lf 47832447000599) (lf 15435915366) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 69825364418639) (lf 3391797)) (node (lf 88521223348365) (lf 8523341879) (lf 130857387475110) (lf 3539297))) (node (node (node (lf 13221666949) (lf 15771828248) (lf 13221666949) (lf 13221666949)) (lf 30239321546759) (lf 14027432133) (lf 811091)) (node (node (lf 82209907429036952849072136) (lf 117659958689846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686309) (lf 186922480205844) (lf 3547567)) (node (lf 14429642899) (lf 169328347742228) (lf 140202699579599) (lf 3440961)) (node (lf 12819062927) (lf 175926021586976) (lf 893035) (lf 3244397))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 7449862223) (lf 136904835801273)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 4228243471) (lf 122060220711062) (lf 3473689)) (node (lf 119307280507017) (lf 104465954168982) (lf 141302345441489) (lf 3260747)) (node (lf 2214830097) (lf 6778560517) (lf 132507057823917) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 1925283) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824393) (lf 7583965263) (lf 1720444884026638398)) (node (node (lf 3557007381) (lf 131955757547606) (lf 3557007381) (lf 3557007381)) (lf 3288719377) (lf 14967070875) (lf 3375401)) (node (lf 10537361555) (lf 1116994424628641944) (lf 1603340847750348836) (lf 3490135)) (node (lf 123705863905425) (lf 1035945575865442498) (lf 140203907735783) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 1925325) (lf 141303419363537)) (node (node (lf 9731956871) (lf 13087703092) (lf 9731956871) (lf 9731956871)) (lf 1925293) (lf 1080978823360118928) (lf 3219847)) (node (node (lf 10256777027746147745798) (lf 139653412798566) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3691421747) (lf 123710025195735) (lf 3522869)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 14832738501) (lf 2040037)) (node (node (lf 114910844559501) (lf 12214689846) (lf 114910844559501) (lf 114910844559501)) (lf 12684992677) (lf 1540282755446358086) (lf 3211529)) (node (lf 14429905047) (lf 1499191) (lf 9371954918371161194702) (lf 3547567)) (node (lf 14966513807) (lf 581699) (lf 1941739) (lf 3244399))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 14966989007) (lf 1007675)) (node (node (lf 15944596496403) (lf 1925315) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 136904298930329) (lf 3293467)) (node (lf 119307817394313) (lf 101717107974297) (lf 9445746397716005126304) (lf 3440975)) (node (lf 6509830169) (lf 1630279) (lf 1957999) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 17046986878) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160357) (lf 5436448785) (lf 140754603065566)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 3288702993) (lf 123160135155916) (lf 3506473)) (node (lf 120407060603027) (lf 11585104751532957909018) (lf 61029808136231) (lf 3211615)) (node (lf 811043) (lf 5436399685) (lf 140203907735727) (lf 83572547584016))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 1477224662940811272) (lf 8855513644349823500462)) (node (node (lf 756688309946753158) (lf 117659019165736) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123428) (lf 62128917192721) (lf 141304358969585)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 91882494582086001678942224) (lf 1826911) (lf 3309867)) (node (lf 1279039888305635340) (lf 103916399665309) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 13892706439) (lf 12080472116) (lf 13892706439) (lf 13892706439)) (lf 1053944579064430754) (lf 679955) (lf 3326211)) (node (node (lf 10268893319) (lf 17046683755) (lf 10268893319) (lf 10268893319)) (lf 92484965266054652776169490) (lf 15101321431) (lf 3506487)) (node (lf 10805764239) (lf 17114325167) (lf 136904835899561) (lf 3359079))) (node (node (node (lf 79187223900077411688054791) (lf 13087506460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059377319) (lf 1695823) (lf 17249018041)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 122610110881943) (lf 3162391)) (node (lf 10330320810210796666888) (lf 1396146124410372118) (lf 1585320401457250336) (lf 3424585)) (node (lf 999903581619568790) (lf 1613893) (lf 62129722662957) (lf 3441009))) (node (node (node (lf 13745036271621) (lf 1597603) (lf 13745036271621) (lf 13745036271621)) (lf 1333091880732508196) (lf 13893165199) (lf 3113082)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 1794139) (lf 3227941)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 1876069) (lf 3473749)) (node (lf 15100813469) (lf 6912794631) (lf 69826572574767) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 180325276221448) (lf 62129856946225)) (node (node (lf 95118293082253) (lf 11275165736) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 132505178595473) (lf 141304291852528)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 69825498701911) (lf 3309873)) (node (lf 86322065875085) (lf 4228341815) (lf 130857454854310) (lf 3473761))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 7315529805) (lf 1007715)) (node (node (lf 44533509398541) (lf 139650057355316) (lf 44533509398541) (lf 44533509398541)) (lf 7315267629) (lf 22817685572) (lf 3457285)) (node (node (lf 118207768879239) (lf 17047683198) (lf 118207768879239) (lf 118207768879239)) (lf 169328347856916) (lf 140202699612375) (lf 3350935)) (node (lf 10403111055) (lf 21475344432) (lf 1117020816129425576) (lf 3506535))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 6375989319) (lf 141303956185305)) (node (node (lf 1812111379) (lf 15301640259) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 999917878962077846) (lf 3375385)) (node (lf 1261025489527668744) (lf 101717107859607) (lf 123709890961617) (lf 3162443)) (node (lf 1318945) (lf 565253) (lf 7315693613) (lf 3539313))) (node (node (node (lf 1677860873) (lf 15302156388) (lf 1677860873) (lf 1677860873)) (lf 97318121824421) (lf 8781650092566125265038) (lf 1720444884832075870)) (node (node (lf 1677893637) (lf 126458199326806) (lf 1677893637) (lf 1677893637)) (lf 8781505959783715618958) (lf 12765696389844703002650) (lf 3227943)) (node (lf 1269787) (lf 833265998702641304) (lf 1603340847750594628) (lf 3408215)) (node (lf 88521223381137) (lf 127008023109831) (lf 110620845065368920025317422) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 131951059927056) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274414894044026257412) (lf 1695949) (lf 1657386792661942320)) (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 132506252353681) (lf 3162371)) (node (node (lf 47832446984211) (lf 15772467302) (lf 47832446984211) (lf 47832446984211)) (lf 797232803100295312) (lf 12913153249393756520526) (lf 3424565)) (node (lf 121506572181645) (lf 8523341871) (lf 132506789404901) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 14832771277) (lf 811059)) (node (node (lf 114909770817679) (lf 123157516910646) (lf 114909770817679) (lf 114909770817679)) (lf 12685025453) (lf 22817570836) (lf 3358983)) (node (lf 118209782145171) (lf 103916265447589) (lf 14967038159) (lf 3473729)) (node (lf 14966546575) (lf 21475229728) (lf 909419) (lf 3309933))) (node (node (node (lf 13355901063) (lf 16644276252) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 7449731087) (lf 1153058409375531192)) (node (node (lf 10403111059) (lf 876611) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 136904298930391) (lf 3490073)) (node (lf 119309428007063) (lf 101167352037526) (lf 9445746397716005191888) (lf 3293515)) (node (lf 6509830173) (lf 125907840311429) (lf 130307497500845) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289447) (lf 62128917192783) (lf 141304358887647)) (node (node (lf 3556941829) (lf 16644751446) (lf 3556941829) (lf 3556941829)) (lf 7583703087) (lf 122060556427418) (lf 3408169)) (node (lf 12550643867) (lf 1531963) (lf 15638241477) (lf 3539287)) (node (lf 303139) (lf 963883583311200390) (lf 132507192058063) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 1695939) (lf 141303419363505)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 1433763) (lf 1080987069898670224) (lf 3227907)) (node (node (lf 10256777044238822162438) (lf 16107044971) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3959857203) (lf 140202833862875) (lf 3359031)) (node (lf 8117414157133615939732) (lf 17114325179) (lf 132506789404841) (lf 3424613))) (node (node (node (lf 4764803079) (lf 92369446043676) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 13758931085) (lf 2039989)) (node (node (lf 6493974569610265067656) (lf 15772074038) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 1540282755446358038) (lf 3244303)) (node (lf 118209782145159) (lf 34638307680279) (lf 1843297) (lf 3211591)) (node (lf 14966841495) (lf 680003) (lf 1958123) (lf 3285391))) (node (node (node (lf 1140924423) (lf 12080930868) (lf 1140924423) (lf 1140924423)) (lf 1384489) (lf 16040730831) (lf 8523833435)) (node (node (lf 29138736029715) (lf 16107044931) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 136354476007638) (lf 3522845)) (node (lf 119309428072601) (lf 136901614297269) (lf 9445746397715736690848) (lf 3178833)) (node (lf 6509830161) (lf 5839118407) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (lf 128105521225897) (lf 62128917192781) (lf 140754603065534)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 7583703085) (lf 123160135155868) (lf 3522857)) (node (lf 14698111123) (lf 12819341499) (lf 1612349146651181126) (lf 3244383)) (node (lf 1351843) (lf 4765294601) (lf 140203773452495) (lf 85771570872336))))) (node (node (node (node (node (lf 1335429) (lf 9664225296) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1477224662940811272) (lf 9372026984762365821102)) (node (node (lf 756688309946753156) (lf 123156577386536) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 141304358969569)) (node (node (lf 810733704834072708) (lf 126459138850916) (lf 810733704834072708) (lf 810733704834072708)) (lf 97318524493969) (lf 53332690034775) (lf 3326251)) (node (lf 1279039888305586188) (lf 103915996946589) (lf 128108608413863) (lf 3375457))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 13892968591) (lf 15772057652) (lf 13892968591) (lf 13892968591)) (lf 1417261) (lf 6107619411) (lf 3350935)) (node (node (lf 12282175639) (lf 17047576702) (lf 12282175639) (lf 12282175639)) (lf 1482805) (lf 140202833862863) (lf 3522871)) (node (lf 12819112087) (lf 1144019321196298414) (lf 136905372803241) (lf 3408231))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 5436465223) (lf 16712016089)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 119311441649815) (lf 3211543)) (node (lf 1261025489527685140) (lf 1396149973036613654) (lf 1585320401457250336) (lf 3457353)) (node (lf 999903581619568782) (lf 630853) (lf 7584194637) (lf 3457393))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 1333088032240467976) (lf 16040845519) (lf 25502367852)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 6376087635) (lf 3309861)) (node (lf 7969822186296669536392) (lf 136901614280873) (lf 59930162520101) (lf 3490133)) (node (lf 10805780625) (lf 56630687948871) (lf 62129856700463) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 647245) (lf 1657386792662171728)) (node (node (lf 112710479126669) (lf 15771959336) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 132506252353741) (lf 141304291852512)) (node (node (lf 30238247673863) (lf 16644866148) (lf 30238247673863) (lf 30238247673863)) (lf 132503030833321) (lf 69825498701903) (lf 3227955)) (node (lf 121506572230805) (lf 8523341883) (lf 1071984270166769830) (lf 3490145))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 5436448781) (lf 1007699)) (node (node (lf 26940249612297) (lf 12214362166) (lf 26940249612297) (lf 26940249612297)) (lf 3020201997) (lf 22817685524) (lf 3482023)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 14967070935) (lf 3375425)) (node (lf 12819062935) (lf 21475344416) (lf 1117024664621465768) (lf 3539303))) (node (node (node (lf 11208351879) (lf 10469859356) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 7449731143) (lf 141303956185273)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 3154436111) (lf 122060287959190) (lf 3408153)) (node (lf 119307280507029) (lf 855785096552431766) (lf 141302345474265) (lf 3195211)) (node (lf 2214830105) (lf 6778560517) (lf 110016382146554406048989228) (lf 3359091))) (node (node (node (lf 2751602697) (lf 15436374118) (lf 2751602697) (lf 2751602697)) (lf 92919941079177) (lf 1712209) (lf 1720444884832075838)) (node (node (lf 3556974613) (lf 14362173526) (lf 3556974613) (lf 3556974613)) (lf 1450033) (lf 14967087323) (lf 3309863)) (node (lf 1270046982634954770) (lf 1116994424628740264) (lf 1603340847750594596) (lf 3424599)) (node (lf 123705863938201) (lf 118211393151111) (lf 110621361578709332567638062) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 1679555) (lf 1657386792527724592)) (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 1080987069898670284) (lf 3187075)) (node (node (lf 47832446984199) (lf 131956831289446) (lf 47832446984199) (lf 47832446984199)) (lf 1080961229026328744) (lf 12913288357932669026382) (lf 3473717)) (node (lf 121508719730829) (lf 11732696719070832541742) (lf 136904835916005) (lf 3342691))) (node (node (node (lf 1105927) (lf 16644243480) (lf 1105927) (lf 1105927)) (lf 56627600613383) (lf 15906513101) (lf 679987)) (node (node (lf 97316510998665) (lf 125356540198966) (lf 97316510998665) (lf 97316510998665)) (lf 11879686285) (lf 1761367) (lf 3383707)) (node (lf 12282159239) (lf 12416622757) (lf 17114587351) (lf 3506497)) (node (lf 14966841499) (lf 1597507) (lf 876643) (lf 3342701))) (node (node (node (lf 13356032135) (lf 139648446742556) (lf 13356032135) (lf 13356032135)) (lf 8486322024707362447522) (lf 100949364644900102929432590) (lf 1040507)) (node (node (lf 84672462880915) (lf 1925187) (lf 84672462880915) (lf 84672462880915)) (lf 7449468943) (lf 123709622509721) (lf 3522841)) (node (lf 119307280490633) (lf 104465886920854) (lf 8302034753247350751392) (lf 3342667)) (node (lf 2214797329) (lf 125358017388738) (lf 1080994218401956012) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 2031651) (lf 92918464454791) (lf 92918464454791)) (lf 101716168335497) (lf 6510223437) (lf 141304358887615)) (node (node (lf 83417800140907063963435012) (lf 139652339056726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 123709890977949) (lf 3424553)) (node (lf 14698127515) (lf 4228341811) (lf 1062977070777794724) (lf 3359067)) (node (lf 319523) (lf 1035941177349128326) (lf 132507192058031) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 1794255) (lf 141303419314353)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 1532079) (lf 1080987069898653840) (lf 3252619)) (node (node (lf 10268893331) (lf 16108052592) (lf 10268893331) (lf 10268893331)) (lf 3557187603) (lf 15101321435) (lf 3408183)) (node (lf 8117414157133615939724) (lf 12819292335) (lf 136904835915945) (lf 3457381))) (node (node (node (lf 2617434119) (lf 98966515908636) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 14832738445) (lf 1876149)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 1540278906820018198) (lf 3457297)) (node (lf 1253401) (lf 34638307581975) (lf 53332689952801) (lf 3342663)) (node (lf 14966841487) (lf 811075) (lf 1941613) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 12215148598) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663461) (lf 14027448463) (lf 8523833403)) (node (node (lf 1677893651) (lf 16107724912) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 123159866687640) (lf 3244321)) (node (lf 119309428007049) (lf 101717107875993) (lf 9445746396616225063072) (lf 3375445)) (node (lf 10625756950164750401552) (lf 6912860231) (lf 62129856897103) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 100066832859176) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 7584096337) (lf 140754602934462)) (node (node (lf 86321931657349) (lf 15772418144) (lf 86321931657349) (lf 86321931657349)) (lf 3288670225) (lf 1008927827197264028) (lf 3162411)) (node (lf 981886983818403986) (lf 12685107355) (lf 1612349146651181094) (lf 3277151)) (node (lf 1368227) (lf 5436399625) (lf 140203773452463) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea497c3e10975 0x1e2a498c3e70a16 0xce2499c6d10fb2 0x88e0828223070e) (w 0x24d6082821d0671 0x12f249bc6570ce1 0xaf40cc49398942 0x18bc256493b8576)) (q (w 0x1f943b2893d8cc2 0x1e743cf86ab0d5e 0x1abe2e083cb0ae6 0x11b249fc62f0ce1) (w 0xb7c29481c900aa 0x1f8c3cd494185b6 0x13024a2c7c31287 0x52c36686b70ed6))) (q (q (w 0xc6c077832c928f 0x252e29984ca9293 0x1d044a6c7ef0ed5 0x25463f7871c929f) (w 0xc6c0a383430d9a 0x1f8c3f0495381de 0x19844abc78912ab 0xbac05449598a86)) (q (w 0x2576089814692b7 0xd0a4afc5dd0cdd 0x1fcc39286710c62 0x1dbc3b986ab0d62) (w 0x14a428f842692c3 0x259631b84bc92c7 0x133a4b3c4a1095d 0x1fbc3f649698252)))) (q (q (q (w 0x6624b6c7df12d7 0x524b7c17301fa 0x22c4b8c11f024a 0x25d64aa87c292e7) (w 0xcb24bbc60f0cc2 0x5a24bcc63701ce 0x15842be497b83d2 0x1dac3f7875e92fb)) (q (w 0x26063f1873092ff 0x1e1a4c1c7dd0e9d 0x261e3f689858fde 0x25fc25849898a8e) (w 0x1adc3e786389317 0xd941b488928f9f 0x263e1d282a4931b 0x1dc24c8c7d90e29))) (q (q (w 0x1c424c9c7ab0f92 0xe8c1a7499592a2 0x26663198570932f 0x1d824cdc3a306a5) (w 0x267e3c4899d8fc6 0x12ec4c2c9850ed5 0x268e3c8878e9343 0x269e2a389a58e6e)) (q (w 0xeac4d4c9810e25 0x26b63ec87629357 0x19b24d7c525099d 0x26ce25d89b18c5e) (w 0x263443e836b1155 0x26d61c98670931b 0x1cba4dbc24f00b1 0x1fbc3ef49b98fde))))) (q (q (q (q (w 0x46636381189377 0x7024dec9510e5d 0xb3c1a049bf83c2 0x7840e142cf85a6) (w 0x270e3f787c09383 0x26f41d949c58f4a 0x1c143c18754938f 0xd524e4c2930826)) (q (w 0x11544d949cb8496 0x85c19c445188a2 0x26ce1c5835288ab 0x1c1e14986a70e0d) (w 0xd3a4e6c93f0975 0x18d42b849cf8496 0x274e29b896893a3 0x1b2a4eac1e102c5))) (q (q (w 0x1f8c38946cb8d4e 0x21e4471801493af 0x27663c8871891c7 0x12c419789db8ece) (w 0x1e7c3e4876493bb 0x15c44f0c4b113bf 0x27964cf854893c7 0x1fb24f3c39b0549)) (q (w 0x26a41da49b99372 0x27ae31b84b293d3 0x279425a49ed8662 0x27c63c8876693df) (w 0x13324f9c9db0961 0x1fbc3d249f58a4a 0x19c24fcc79913ef 0x1c1414949fb8cba)))) (q (q (q (w 0x7a4295855c8e0b 0x270e4e187ec93fb 0x5dc0e149ff8cde 0x280e23186089403) (w 0x7220bdc17b09e9 0x48c00a4a058746 0x231c4b84a07825a 0x217a504c12910ce)) (q (w 0x52505c1ff06aa 0x239c461812b0242 0x283e4de83ae941b 0xcb4508c9910fc9) (w 0x28563ec87e49427 0x285e479868511ed 0x1aac32b87e50cc9 0xcac33e871511ee))) (q (q (w 0x954104831b05c2 0xd8c32288851166 0x18f444e81ff06d6 0x285a50cc63b11d6) (w 0x199433486570b82 0x286e09481c8942f 0x1f7a50ec96d0cc5 0xe4c332834112a2)) (q (w 0x1a1441a4a1f8cae 0xd744114a219072 0xda444b4a239042 0xd02511ca2306c6) (w 0x3e400a4a258726 0x283c1a04a2781fe 0x26043f04a298726 0x1bd2515c3af1303)))))) (q (q (q (q (q (w 0xcac13287130fc6 0x5aa516c2090602 0x1f643994a2f81fe 0x13cc29d4a318dee) (w 0x7240e084610a77 0x28d612e836c9467 0x1ee251bc6370659 0x17b451cc4131306)) (q (w 0x1fcc3b989cc9477 0x1c8439286ab0d62 0x27361c9850d0682 0x1fcc51ec7d90edd) (w 0x26d4520c4bb147f 0x14344e686310c6e 0x290e3ec8744939b 0x291e2058a458f16))) (q (q (w 0x1f643904a498a8e 0xd04525c7f30e43 0x1bc3fd4a4d8ce2 0x29463eb869c949f) (w 0x1bda529c0010e02 0x29443a846f78fb2 0x17b2528c4130002 0x195c49b866d072a)) (q (w 0x1aa43f0866494ab 0x29664ab866494af 0xc6c1954a5b8a92 0x195c2e08a2094bb) (w 0x12ea510c6650cd2 0x1f945104a5f8a1a 0xf2c25687630d56 0x2886250863b105a)))) (q (q (q (w 0x29863b087e30e85 0xd02531c3930765 0xc6c1a04a658c6a 0x29a6104857094cf) (w 0xe9a535c9870ce1 0x29b60e481c30702 0x1a9c3524a6f8212 0x1a1450f88388d4b)) (q (w 0x18dc1a046a78636 0x18cc2b64a71895a 0x1d843cd84ad14e7 0x17043a1879b8d52) (w 0x1a9c1e588350806 0x18f431d8821105a 0x29d6411822d07b6 0x20d4353863d1041))) (q (q (w 0x9344118a7508fe 0x268c2a04a75845a 0x4ec4114a778fee 0x82435788350d4e) (w 0x18ec2678821105a 0x29d440f86430c7a 0x1a9e1168a211052 0x1dca510c94d0fbd)) (q (w 0x29ee3928a798f22 0x199253ec20904c9 0x1dac35b8a7f8fbe 0x195c25084bb1503) (w 0x12bc066816e9507 0x1d8c20984a309da 0x1a6c35586d90e9e 0x295433287b90fca))))) (q (q (q (q (w 0x15042a1847103aa 0x296449b838f0cae 0x20cc29784270852 0x195c28288251062) (w 0x29fc35b87770fda 0x20e432b8a831052 0xf6c1e1860b0d0a 0x1a9c23085050af2)) (q (w 0x1a6e10486ae819b 0x29d4410882d103e 0x33441a863d0c76 0x1a9e1c98a66819b) (w 0x12ba36cc3931499 0x11fc2a3477781e6 0x29d64ab854894ab 0x824411824d103d))) (q (q (w 0x1c54116832b143e 0x195c33287e50d56 0x1aac3b184ad0c6e 0xf2c32b86650fca) (w 0x18f431d8821105a 0x14dc33d4a859072 0x1284544c829150f 0x1ac43928a669517)) (q (w 0x2a241c584bb0ee6 0x8b41ed824d1046 0x141431e88211516 0x334542867b0cfa) (w 0x26941d74a898b12 0x952546c5431517 0x19f41708a890746 0x3342c4805703fe)))) (q (q (q (w 0x26842a140cd950a 0x1ac439283469343 0x128408984bb0ee6 0xe2c28283db113a) (w 0x8b431e88970a6e 0x1adc3888948950b 0x2522544c3410e3a 0x2a3e3b386b10e32)) (q (w 0x1aa43c481db0a85 0x2a244594a918ec2 0x2a4425786370942 0x14dc077838b0a0a) (w 0x12ea542c22d150a 0x2a1433e4a898942 0x1992542c0cd0b12 0x11fc2a44a919456))) (q (q (w 0x1e2454ac1db1527 0x19ea54bc7e10d52 0x150a542c589150a 0xd2433e4a9994b2) (w 0x18a415c86208693 0x2a6e4c285428573 0x2a1454ec3a30cf9 0x130c33d4a858b12)) (q (w 0xae42ec4a9f8caa 0x11841fa4aa18c42 0x952552c67b1547 0x1952553c2d904e2) (w 0x26043314aa989be 0x2ab613883169557 0x2abe18d81db1451 0x1ac437d830104d1))))))) (q (q (q (q (q (q (w 0x2ac623f840b0e92 0x130453dca7b0689 0x22fa559c1130636 0x17243314ab5939a) (w 0x2ae63c88748956f 0x9a42058abb8df6 0x2afe3068662957b 0x53436bc6b30dad)) (q (w 0x2b0e29784ce9583 0x28a2562c0710815 0xf2c25a4ac78636 0x298e0ed8a629593) (w 0xbbc3f086a90e62 0x1b41e584049597 0x1884189846f1006 0x19842df85c11152))) (q (q (w 0x2b2e32b83db1596 0x16fc2e086231151 0x11bc31488a8959b 0x1e240ed8549152e) (w 0x2b3433087e10d52 0x225c2c485871596 0x2a5e32b863d049a 0x2a5a565c3cb0959)) (q (w 0xbbc5314a978e8a 0x1ccc3f28661159a 0x3a441f4a638cae 0x298c3558a96959f) (w 0x161c31e8897115a 0x1522531c24d0b12 0x18ec4504a9788de 0x1f92531ca6315a3)))) (q (q (q (w 0x18bc2574ad3935a 0x1f943b38ad58cca 0x1c5438c86ab0d62 0x2b2256cc94915af) (w 0x199445b87e913e2 0x2abe32b80ef155e 0x1a7634f869d0001 0x1a7e126822d155d)) (q (w 0x18ec34f8ad91185 0x93431e8a6301de 0x298e31d89108d3f 0x2abe56b83330412) (w 0x2b663558763095d 0x199419687e50c6e 0x2abc44a4adb95ae 0x3bc542869f15bb))) (q (q (w 0x18ec4754adf819a 0x297a571c20915c3 0x2b9625084af12fe 0x334573c0ef15b5) (w 0x188256fcadf0cae 0x10dc2ec4ae988de 0x5322ecc6230c52 0x5d40e24aeb83b6)) (q (w 0x2b34177826895db 0x1ac43f086fb0cc2 0x10243a187490d52 0x228403886570796) (w 0x18f431d887d115a 0x16242c3822d07b6 0x2b7c0668a850d3e 0x1d262868a828d3f))))) (q (q (q (q (w 0x1aac38e876314e1 0x29c63ef87e50d6e 0x424541c505099d 0x1b3c3c4814b0a86) (w 0x1022542c7e10d52 0xf2c4504acd80e2 0x18943c58a9695bf 0x19843a285bf0d56)) (q (w 0xf6c0388a850812 0x2a5e38387be950b 0x198423785bf0c49 0x1e243f28aef8a92) (w 0x1d843b186a90d56 0x1e1c3ef8aee95e3 0x2bce1e588b695df 0x2b7a57ac4310cc1))) (q (q (w 0xbbc1d94af78c7a 0x2bbe3978aef15f3 0x195c573863b15ed 0x1aac3a2840295ef) (w 0x12d257dc5490f16 0x12044014afd81b2 0x1bf635986fc95ff 0x1024177874b04d2)) (q (w 0xf6c43e8071150a 0x1acc3934a8583b6 0x8b43218a848e4f 0x19ac34885890b0e) (w 0x195c5738af70a7a 0xbbc39883b2950b 0x12b43b08af10d52 0x1adc38e83410c6e)))) (q (q (q (w 0x93444b839315de 0x16242c3822d150a 0x14f4335869103b6 0x18f432b8ae715ee) (w 0x102a542c69f019a 0x2bc60388aef88fe 0xa4a38dc6b30e35 0x1d0c2014a5394a6)) (q (w 0x2c06522854895ef 0x18c4581cad70659 0x2b9e57380ef160b 0x2b9c0664b0790fa) (w 0x1c0638082929613 0x1984585cad3095d 0x2c3e316856c961b 0xa923a8c7510825))) (q (q (w 0x19a21c2c387070a 0x18bc3324b119302 0x1aa43b087e1095a 0x1f1e3e487c69627) (w 0x152430b8b158f1a 0x11fc5808aee962f 0x11fc1e58afa9633 0x76c23f8afa9637)) (q (w 0x22b456f86851152 0x18ec5848a850c7a 0x2a1606683db0d3e 0x27ba584c3cb0805) (w 0x250c3a14b1d88fe 0x2c861808a7c963f 0x1f32591c9430de9 0x1ace39c86170d66)))))) (q (q (q (q (q (w 0xcba592c0290105 0x1f243a34b2781de 0x2b3a594c6d30e8f 0x29842584acf81de) (w 0x289431889b49657 0x289635b871d0fda 0xeca596c08b0341 0x5d41c14b2f8e66)) (q (w 0x1c403688009663 0x2cd649985489667 0x12c259bc35d06a5 0x26743674b39878a) (w 0x1a5c34a80009677 0x1a5e0b981c48d2b 0x1b3c3548761095d 0x1bd41324b3d829a))) (q (q (w 0x2d064a68710967f 0x1b4c5a1c7c90df1 0x2d1e038814c968b 0xc6c5a4ca7b097d) (w 0x13025a6c1131697 0x1adc4cd876b0212 0x1a0a5a7c5430f0e 0x2d3c2828b518746)) (q (w 0x2b9c0ed8749115a 0x191431e858907b6 0x2c9e38d8b26969f 0x2d3c5a9cae71139) (w 0x18f45a94b4f8c7a 0x22a434288ac96a7 0x18c433085c1139a 0x1ac43ef8725068a)))) (q (q (q (w 0x12fc3b587730d6e 0x2b9c44b88a10226 0x18ec5a78b530942 0x1ade11683db0c7a) (w 0x266a5a7c7891525 0x12844d04b5386ba 0x12bc59d814696ab 0x2d661e284ac96af)) (q (w 0x285e3f08a1715c1 0x3325adc10f0295 0x33634f8a850d6e 0x1b4234fc177084d) (w 0x1b4639986b78fb2 0x2a1642089cd10ad 0x2a6e2868a9b14bd 0x297a553c1ff154d))) (q (q (w 0xf0c1fa4b5d8942 0x17b41c78a9696bf 0x2a5e336867105aa 0x26d25b0c31b0689) (w 0x1aae3b786ab0fe6 0x52a3b7c0710295 0x2a42368c3b50da2 0x1fa25b1c6570726)) (q (w 0x1f8433046b18d62 0x1ac4a34b658d52 0x2da6322835296cf 0x299a5b5c20904cd) (w 0x4245194a0f941e 0x2db61a083450716 0x2d7a5b7c1730339 0x2340614b7180ae))))) (q (q (q (q (w 0x2dd6318866496e7 0x1c4c3f08b77865a 0x2de63c486a98d52 0x276636a89d90659) (w 0x26142a34b7b828e 0x52a5bfc4c116fb 0xc440614b299652 0x72c0c581c89703)) (q (w 0x2e0e0388b6a8317 0x2e16442850d1129 0x1a0a5c3c17301ad 0x2e2e1528b89873a) (w 0x2dde3f4871916ed 0x2f4062808f092d 0x26942a44b8d83da 0x2e460f380c4971f))) (q (q (w 0x2df25c9c7ef0e81 0x143445f8b5d08fe 0x1e443d0857296fb 0x2e5e03d80be972b) (w 0x2c825ccc06f1561 0x1b625cdcb091576 0x11fc5cd46d98636 0x2e7636c88bf1737)) (q (w 0x31405e8439092d 0x2ac402d806f101e 0x22fa5cfc53d121a 0x2b1e0e68b9b158e) (w 0xe4c3538301138d 0x73456388b7121a 0x2b1e3f786f2938f 0x2ad44794b9b8e3a)))) (q (q (q (w 0x2044b980be956b 0x2a14402897394da 0x2df40e681d503ba 0xf6c0ff822d139a) (w 0x202a542c66b0786 0x7540ee884712e6 0x202c04080c492e7 0x25cc1d982ef0606)) (q (w 0x25cc0e68a2892e7 0x1a9c38e87ef0e5e 0x2a14459831b0726 0x119422c846103fe) (w 0x19ac02b83c307ea 0x25ce11683db156a 0x12fa542c31b16d9 0x1c943c8877314de))) (q (q (w 0x128446183db150a 0x27943bb477391ee 0x7340b549e58942 0x2a160f0816494df) (w 0x3cc5814ab5944e 0x2db655a88569607 0x2a6c06c81cd02c9 0x4245818b6d15ca)) (q (w 0xf6c0ff822d1692 0x128418d80570786 0x2daa5bec6430c8a 0x1c7444287ef0de6) (w 0x282402d834500fe 0x78455a816b0212 0x23ac5818847144e 0xf0c0ff822d16fa)))))))) (q (q (q (q (q (q (q (w 0x191431d80cd00ae 0x70a38ec31b0c86 0x2c0c42b40d381a6 0xc6c11686d916fb) (w 0x15c3228643156a 0x2df236cc1ff0786 0x2ad428286d90cae 0xf0c0ff8129099e)) (q (w 0xc6c321864500ae 0x12d236cc0cd0e3a 0x2ad43b1884101e6 0x1f9409487d915e6) (w 0x195c3a486651166 0xf6c0ff86d91186 0x18ec06680570786 0x12ba36cc6430c8a))) (q (q (w 0x6ac49f816501b2 0x2b6a38ec38b0a0a 0x133c4238b7d81e6 0x1f643f887630e3a) (w 0x19943f087e50fc6 0x754548471d8e92 0x22540798aae8ec7 0xf6c55a871d16da)) (q (w 0x1c761e186450c86 0x18c432b8b0316d9 0xf0c0938b690e3a 0x198238ec6430c8a) (w 0x93438e47e18b82 0x33402b81ff0db2 0x1c7618d8a1e8db3 0x2a8a548c1d51531)))) (q (q (q (w 0x1522551c3c30992 0x1cdc3c884810f1e 0x1502557c2ff076a 0x1e445bb4b6d930a) (w 0x2e863bb80f30ece 0x260e20989830ef5 0x22c5cb4ba38a32 0x11fc5848ae0972f)) (q (w 0x23cc50b87e30e86 0xdfc1c44a1787b6 0x6840cd82b506ff 0x190c0b54ba58186) (w 0xb6405b8aad174f 0xe6c34140b78d0a 0xe6e0ff829f04aa 0x2041cd838916dd))) (q (q (w 0x2e9404680b7018a 0x7fc5138b97002a 0x2ac441e40b7864e 0x2e2a1cdc05b0102) (w 0x31405f82d9056e 0x8b405b839b8736 0x2de0ea81cd03fe 0x5840b9807f0029)) (q (w 0x2d2408481c3155b 0x954402836b0636 0xf6c11682e10746 0x7fc1e18057144e) (w 0x49c5a5880496df 0x1ff45b781c90212 0x116423284fb016e 0x108420a841f08c2))))) (q (q (q (q (w 0xf0c1ed822d07ea 0x285c250853d00ae 0x7740ea81cd0d0a 0x2d2e17180a8816f) (w 0x544b881730385 0x118422c8465172e 0x1b642c480b692e3 0xf0c4b840b7819a)) (q (w 0x20545b7c3f512e3 0x7540ee80b710a6 0x15c1e181ff039a 0x2de36c8685019a) (w 0x214a5c5c4a11741 0x7fc4b84ba192e2 0x2e2c5d0839b00ae 0x118422c846503ce))) (q (q (w 0x7fc11683f50842 0x162402b83c307b6 0x33436c8685142e 0x203c18183b08737) (w 0x1cdc341863b0716 0x2c6c2a4878f0f22 0x1cdc1da497188fe 0x2e862a4878f0f22)) (q (w 0x25c62c483db12e1 0xf2c5d2c63b1219 0x1e243f18761095a 0x25c440a84810a92) (w 0x15c1e183f508c2 0x285c25080b70736 0x2ab205bc6d90d0a 0x11941fa439b944e)))) (q (q (q (w 0x266a3b0c0570786 0x1f243f34971824e 0x2c8431886f90cc6 0x274a37cc5c1145a) (w 0x1b6405b8a1789b2 0x2a4441f40b7819a 0x4a42678ab50a0a 0x15c1e181ff0c8a)) (q (w 0x136431e88ad0cae 0x1b6605b80cd142e 0x2ac4401805b1721 0xf6c1fa84591732) (w 0x1a144548a278786 0x95417189cd115a 0xdac4c68aa7113a 0x8b41b18a2306d2))) (q (q (w 0x4fc02b83db03fe 0x273636c80b7019a 0xb8c1248a2710f9 0x22a402b822d05b2) (w 0x3343a488ad0d0a 0x2dc1ed86d9113a 0x20fc5b78802944f 0x7fc0e681d503ba)) (q (w 0x22b2556c0570786 0x2d5428287490d06 0x2ad644e83db155a 0xe6e4e081e10735) (w 0x1e3c3c887370761 0x121618184850a92 0x20414682bd0179 0x121440181e7061a)))))) (q (q (q (q (q (w 0xe8c15282550ec2 0x141455a8b890716 0x22a45138aad16aa 0x7fc3a488ad0d0a) (w 0x229c2c4805707b6 0x22742c380cd139a 0x23aa05bc0b70db2 0x2da15ec8f30d5e)) (q (w 0x25cc44e40b78c7a 0x7fc12a83db0e92 0x73458d46d980ae 0x244449587730ec3) (w 0xf6c11686d9115a 0xfd423284610a7a 0x19ec55080570786 0x108420a846108b2))) (q (q (w 0x195431d84d907ea 0x7fc12a836b0c7a 0x16242c380570786 0x221236cc0b7019a) (w 0x1d2444e82bd15c6 0x225215ec4d907b6 0x22b4488892b0d36 0x270c30842bd857a)) (q (w 0x49c1a947738cda 0x19ec55082bc8f1f 0x108420a846108b2 0x18ec31e84d907ea) (w 0xf0c12683630caa 0x3342c4858700ae 0x195c4da4973816e 0xaf2513c50d139b)))) (q (q (q (w 0x1164314863b0c7a 0xaf61e184d907ea 0x2e7c5ce85051435 0x29c433049c7938e) (w 0x228456f83930b82 0x195c4e388971152 0x21f438e887e938f 0x1d2450c83ed138e)) (q (w 0x195431e863b0bb2 0xb8c1ed822d057a 0x92402b82e10cfa 0x1b6414a82a105b2) (w 0x162406680b712e6 0x1be449540cd8b0e 0x18ec45685d91222 0x19f406688950c7a))) (q (q (w 0xa8416c82e10492 0x2dc4b986d9052a 0x2de2c48587045a 0xa5451685d91255) (w 0x95444a89110636 0x2a9c31d88ad1186 0x195431e836306d6 0x8b4482892709b6)) (q (w 0x2a7c55240cd83fe 0x9522ecc3c3057b 0xb842ec836306d6 0x15c0ff80cd0cfa) (w 0x17662508b4c819b 0x1b661d989bd068d 0x16244b9c52b0cf5 0x23a4559889e938f))))) (q (q (q (q (w 0x14144e3882b116a 0x18f41ed822d0cf6 0x198a4e3c589016e 0x148c33d4a139426) (w 0x162454389c69433 0xf0c15e85890692 0xaf62c4858700ae 0xd1447b8109135d)) (q (w 0x1c7c3b384b10942 0x1c4c38c87e30f22 0x24441e580ef1292 0x23da1a4c31b0c76) (w 0xf6c1a484d50bb2 0x176631e88ac8693 0x20e448288c30692 0x2dc06682bd045a))) (q (q (w 0x2e0a1a4c5870b12 0xccc38987e30dea 0x24444e3c20901de 0x225431e88ad0c76) (w 0xaf441c8349049a 0x16242c3822d019a 0x119434f40cd816e 0xf0c4b181c9038a)) (q (w 0x225437c8a62857b 0x2414345822d1256 0x12c21a4c0cd016e 0x1d9c34fc6630c5e) (w 0x1c643ec87910fca 0x3bc4a483cb0e2a 0x230c31d89110b82 0x1a2c4958349049a)))) (q (q (q (w 0xd2606680b7120a 0x1c543ec87e50cd1 0x23dc2508b488e2b 0x59403f8109140e) (w 0x3cc42b81ef02d6 0xc6c38a832d01b2 0x170444a824d1186 0x18ec32289110df2)) (q (w 0x8b41a4883909b6 0x24ac1e183db03fe 0x33405b89050d16 0x2b4c25643498bb2) (w 0x227a2ecc3cb0cd2 0x18ec31e88f90df2 0xd2434386851202 0x1be611680b7019a))) (q (q (w 0x212238ac1cf0769 0x2d24084839b1606 0x12840ff822d0636 0x281e3f787988737) (w 0xfd423084650735 0xf0c1ed89d311d2 0x221c12688b500ae 0x227c32186450df2)) (q (w 0x3341a486870c7a 0x14dc474439b816e 0xd141c581130d06 0x1c4c3f1871f14ce) (w 0xc6c1cd882b1292 0x93445a863d113e 0xd2434386f9110e 0x2dc2c4822d019a))))))) (q (q (q (q (q (q (w 0xd261b1878e819b 0x259c1cdcad30cc9 0x188a37cc0f307eb 0x9a221bc629086e) (w 0x27fc308471380e2 0x27fe265889c8f1f 0x286e25f86330af9 0x102a516c0e912cd)) (q (w 0x27c0624a718906 0x2a7e2ee866c950f 0x1fca3f6ca070fd9 0x2340d04aa58fb2) (w 0x2ab6530840c954f 0x198c50aca150f39 0x132a55ac5731567 0x146c2654ae38a42))) (q (q (w 0x2d3609a84d09643 0x2d5649c897f095d 0x19fa5b7c5f31151 0x26ec3d24b838a56) (w 0x15842e0857f0cc6 0x2c2e58586649377 0x2e760748b998cae 0x2e7e02a805706a9)) (q (w 0x10225d4c4630c0d 0x17ac4e44bab963e 0x18cc2c04bad8bd2 0x2ec64a78408975f) (w 0x18445d9c7d90f89 0xb8412c4bb58f52 0x2ee63e08614976f 0x5a25dacbb50afd)))) (q (q (q (w 0x2e7c5db4bbb8096 0x4bc268835506a6 0x195c2ee89ba976f 0x259c4bf84be9377) (w 0x18425dec4a107c2 0x3cc4f64bbf928a 0x2f06316857c93db 0x12cc5e1cad30ccd)) (q (w 0x1e763ec879c978b 0x8143338a150add 0x277c2b64bc78b9a 0x2a9655287a89793) (w 0x2f2e23785050ab9 0x258e44d88a712c5 0x12c23d5c7c90f55 0x15725e6c4a115be))) (q (q (w 0x14942ae4bcf8912 0x2edc0978a0a97a3 0x1224290855c976f 0x146c27b855897a7) (w 0x2b1e56387a497ab 0x176c5ebc3db0b25 0x176c33d4bd9845a 0x2e565ca876697b7)) (q (w 0x27b63b2871713d9 0x161e268858706a9 0x2f76116810906a9 0x5925efc7c90f3d) (w 0x19525f0c169004e 0x1d125f1c68b0b36 0x1c6419847459766 0x1d9c53487910c6a))))) (q (q (q (q (w 0x3cc3e484ad0f3e 0x1e7e10483cb13da 0x2ece01380290671 0x23ca5f2c4a111d9) (w 0x281c3b54be787c2 0xf841e584bf0ae2 0x1342c8476b8ac2 0x19844ba8616940f)) (q (w 0x2fae241840c97d3 0x2fa2352c6a50001 0x1bc2064bed8cae 0x2fc6025835497df) (w 0x15fa5f9c25306a9 0x27c0e44bf58f4e 0x2fe604d80c497ef 0xd424f3c3a113cd))) (q (q (w 0xb841aa4bfb85ca 0x26e43394bfd86a6 0x18543a2840a97ff 0x15fa600c4830bba) (w 0x148c2674c038ac2 0x8b41c5834e980b 0x30262ee8610980f 0x302e18082ff1029)) (q (w 0xec439cc73b0e71 0x303e1c58350981b 0xe7c1a782e30391 0x304e24186169823) (w 0x31a60ac9e706a5 0x15842c04c17892a 0xacc18b4c1987c2 0x307632b86649837)))) (q (q (q (w 0x2e7260fc3e10811 0x2e4c2044b9d8942 0x1e9660c83cb0f4a 0x2d523d4c7d90f51) (w 0x1ac43344b558942 0x287449b46b18ece 0x2e4e09381648ecf 0x19ba5cacb950959)) (q (w 0xe2c33f4c218cae 0x309631883431847 0x2e244c7c98f0cfd 0xe7433f4c278be6) (w 0x11ac4ad4c29854a 0x2d2e0278b4a92b7 0x182212bc1ff04ad 0x16f430246098b7a))) (q (q (w 0xfce1e183f28c0b 0xf5a1fbc3c307ed 0xf041ec43d78782 0x9560ff82548783) (w 0x96212dc1ff04b5 0xf0c1fc425983fe 0xfe62de860687b3 0x8a22ebc5bb0bad)) (q (w 0x7f4115422983fa 0x181e2de8a028457 0x2ea2501c35b12e1 0x16cc2e74ba98b7a) (w 0x8fe0fb823e8b9f 0x902121c1f70485 0x7e419241f783ee 0xc961dd83ea8483)))))) (q (q (q (q (q (w 0x17ba108c1f50421 0x16d42f843eb8b6a 0x17b62da85ec8bdf 0x84a2b1c5b70ac5) (w 0x7d410a421383ea 0x17c643d8a0c842b 0xaf2506c1ed172d 0x144c22842bd83ca)) (q (w 0x2e5e2da8bac88a3 0x2eda16ec2dd1281 0x1a8c00049418676 0x1a6634c80008d47) (w 0x8a000c6a10001 0x1ad402240238d5a 0x1a8637f8292808b 0x902149c7030525))) (q (q (w 0x1ca41bd42418e1e 0x1ab63a6841286f7 0x104a35ac74f0825 0x1d5420946ff8ea6) (w 0x104e3ab84128e07 0x115a387c75908ad 0x1de427644578eb6 0x1ca63ca856289db)) (q (w 0x18e22b1c7970ac5 0x1f4c31c474d8fa2 0x18e63ea86388e9f 0xdea022c7ef0089) (w 0x1fbc387437b8fde 0x13b63f184ec8e1f 0x1afa3a6c7e30e99 0x1f2401146bf8f92)))) (q (q (q (w 0x1d3e3ec874e8047 0x1b7236ac7910da9 0x1cec36046dd8e76 0x1b163ed86c48d83) (w 0x1ab2350c7db0d41 0x1f7434c46ad8fb6 0x1ad63ee86b48d33 0x1bb2372c7d70dc9)) (q (w 0x1f5c12046ed8fae 0x1ca63eb87288483 0xa4a000c7bd0001 0x1ef437f42938f7a) (w 0x1b6e3c186da8dff 0x1e02370c7830dc1 0x1e0c351473b8f06 0x1c0e3c187028d47))) (q (q (w 0x1bc2374c72d0dd1 0x236c00a46f18e5a 0x107620e80148e5b 0x523a9c8d90029) (w 0xf0c00a43b7876e 0x105e20b80148787 0x52211c4230029 0x233c00a47559106)) (q (w 0x1d6647380148eaf 0x523adc8df0029 0x22c400a4779918e 0x1e0e46980148f03) (w 0x523c8c8270029 0x226c00a47959196 0x1ef640480148f2f 0x109a00ac8450029))))) (q (q (q (q (w 0x219421340138026 0x2600484268f93 0x1f22007c00f084d 0x21cc396442790e6) (w 0x1d4e43887528e5b 0x158a1dbc863076d 0x7ec394456383f6 0x1d5642c87548e53)) (q (w 0x1d623abc86d0ead 0x21d43ad475990f6 0x1de643387788eb7 0x1e0a3c0c85f0f01) (w 0x20743c8478390de 0x1e5643487948f23 0x1ef23cbc85d0f2d 0x20ec00a47bd8ffe))) (q (q (w 0x8244e8832a802b 0xc7c18e8a528f93 0x275c4a187c88fa3 0x3c00988e28f93) (w 0x1cc23e9c9230012 0x48447147d58d52 0x9342c847d78256 0x1f6e39383428fb3)) (q (w 0x1f762e8848f0c41 0x1f8e18185c11825 0x1a723f7c3e11145 0x12f426084a907c6) (w 0x22a42ee88a28fff 0x209e1e589109013 0x20ee3e189550cd1 0x21963f188458b82)))) (q (q (q (w 0x21ce09581210ea9 0x1632441c9611271 0x168c2f9889b849a 0x231e4f4832a9163) (w 0x232e25284a314a1 0x1032467c0e90969 0x2cec25a48d388fe 0x3a446dc14d11b3)) (q (w 0x239e580840c91bf 0x53435b87330769 0x27a628284d293a3 0x275c4ce89eb0659) (w 0x29465828ada93d7 0x2b6e118823714a5 0x1a72580c13b06a5 0x14244fd4b058216))) (q (q (w 0x11d423e841293f7 0x2ede11a8c02975b 0x47600086c90239 0x304e0a5833f04d1) (w 0x176c615c5050cf5 0x30be18083b4985b 0x30c62d985b50c21 0x5cc619c13301ad)) (q (w 0x1b5c6094c3581fa 0x17c3524c138dfa 0x261c2a14c3780ce 0x27ee28489fb1873) (w 0x1a94190810b0685 0x814119822f0e0e 0x30ee13582690416 0x42c61ec3230685))))))))) (q (q (q (q (q (q (q (q (w 0x30fc61b8c3a987f 0x30ee2848542986f 0x12ba620c5370cfd 0x1e1c4ce896b127e) (w 0x304a621c5430f12 0x26c0e44c1380e2 0x311e29b84ca988b 0x312608580db028d)) (q (w 0x1602625c7390769 0x1d142064c4d846a 0x14d429787d2989f 0x15842ee857c98a3) (w 0x315604580c698a7 0x315e03883cb0819 0x152262cc2330689 0x43c582447d88fa))) (q (q (w 0x316e2e0856c960b 0x31761dc83bf119a 0x317e2d985b90cc5 0x2e8a630c6570fc1) (w 0x1992631c6650cb2 0x11fc58b4c658cb6 0x4cc09c88e298cf 0xb24165866e98d3)) (q (w 0xef41dc84ac98d7 0x31be09d84d098db 0x15ca638c6a10e11 0x1ab43ae4c738042) (w 0x1d761d1867e8d5b 0x2b3263ac0210299 0x1c0263bc3bb0772 0x1602120c3770482)))) (q (q (q (w 0x82c13343778c6a 0x172c1e8879a98f3 0x31f6587866098f7 0x160263fc5cb0856) (w 0xb1c6014c818082 0x3b40a642cb8596 0xf444654c8380ce 0x321663684af096a)) (q (w 0x15f2022c0450d99 0x31d2643c44d08a6 0xfc6404c7580ce 0x31061d18c409903) (w 0x15b2385c69d0e15 0x82c6394c898ac2 0x16e42da866c98e7 0xe3c32f86709917))) (q (q (w 0x323e1c783ae991b 0x2d6a648c4810819 0x4243b74b5b80be 0x4c00787569927) (w 0xab43344c958012 0x1a0c2f98692992f 0x19c1354c998cfe 0x4ec1ab4c9b8416)) (q (w 0xf6c28284cc993b 0x2c604c80b0993f 0x19ba650c7bb0bd9 0x17e433d465f8cbe) (w 0x28424680c29947 0x329e1168356994b 0x32a6215842d1279 0x1ed638187b50b9d))))) (q (q (q (q (w 0x52a655c7bf0bd9 0xbdc3824cad9266 0x9442c64caf85e2 0x3c3bc4cb18bee) (w 0x32ce47880130012 0x29162a38a450819 0x15243c58a4318ad 0x32de1cb83ae996b)) (q (w 0x255463282930e56 0x15243c987890e72 0xbdc178892110ee 0xe5e39583969973) (w 0x1d3a65cccb91741 0x47402084090ad2 0x32c13382410416 0xebc0a5814d045a))) (q (q (w 0x1b5c37e8a4306ae 0x1f9409d83a30e72 0x139c32c86650fd6 0xbdc03884771746) (w 0x248443b832705e2 0x24b446088f511c2 0x318a3a7ccb90892 0xed423b873112aa)) (q (w 0x248465c84490e9e 0x32da3a7c90f11c2 0xa4c39587930e72 0x1e244aa8c6505e2) (w 0xbdc43b89210a86 0x1e4c39c83b50e9e 0x323a395c74f0a86 0x9a23a7cc651302)))) (q (q (q (w 0x133a4c0c3b31462 0x4fc282813b09c6 0x2a6446088f50a7a 0x60a395c72b0cae) (w 0x1b6c351817101ca 0x31943328caf0cb2 0x1b744aa8b5b1892 0x5c63c987890dae)) (q (w 0xcfc3808c790d39 0x2d6c0a5838d0216 0x1ce436b86fd075e 0x2e8c32c86650fd6) (w 0x1c465a844908ee 0x248443b82f105ee 0x28c6487872b11c2 0x250c4aa8c7f18c5))) (q (q (w 0x2e8422483b50e62 0x243c47089211462 0x31d44cc84ec9463 0x196434e816f0416) (w 0x11c40a587030216 0x1c0463f86db00e2 0xbdc65a8caf02e2 0x2384490887705e2)) (q (w 0x1e4c36b8b5b1286 0x150c3c4895518ca 0x5bc60983b282df 0x28c42a187930e72) (w 0x8a0b7c72b121e 0x10bc105806718e6 0x2d6c2a4869d0856 0x1b5c3ce89a3187e)))))) (q (q (q (q (q (w 0x1f943f387e90e4e 0x27242e586610fd6 0x8e17882f70e02 0x198461b85cb0825) (w 0x1ccc4a889550dee 0x8c1d9872f0e62 0xe4c32b850f0a12 0x30e44da40238e9e)) (q (w 0x1cac0b786570046 0x243c470892110ee 0x5be52385488047 0x12b20b8cc8d1391) (w 0x2ffc1d944ed8946 0x1bde36b8c828db7 0x1022395cac704d1 0x2c8c133474f879e))) (q (q (w 0x28c62b082350ae2 0x30250aca150ad9 0x13320d2c0c7034a 0x76c0114a4787b6) (w 0x28ae5158c1c8047 0x150a563cc39126d 0x173455a4b5b8892 0x26642564bff840a)) (q (w 0x30de32b8a989827 0x19ea011c63d0045 0x31263428c398be6 0xeba631c7270f5d) (w 0x14243814c739556 0x14243a84c758a1e 0x3a46214c798a1e 0x31fe342867e9887)))) (q (q (q (w 0x150a646c7cf0ebd 0x14dc4724cb5934a 0x8d43958580996f 0x4ec4cd472b8ac2) (w 0x52a65dc35d1973 0x32f61348b45968a 0x185a65fc22d06a9 0x118c3414cc18b82)) (q (w 0x33161ed84d29987 0x331e0a689330a8d 0x1e6a664c3f109a1 0x250c2b64ccb8b82) (w 0x333e18580c2999b 0x247c009800f0eb5 0x1cbc4a8834299a3 0x335632c866099a7))) (q (q (w 0x1724588cb110769 0x162c172825499af 0x1adc59742e58b22 0x260611a8980965f) (w 0x33662a1899f095d 0x181266dc96b0cdd 0x337633f867b05d2 0x184266fc5db1805)) (q (w 0x1f1c2b78c0304be 0x150c4c3866c99c3 0x339632b866c99c7 0xc2c152839d0cf9) (w 0x17e45504ce78622 0x33ae04781a099d3 0x33b6185809f0185 0x33be2fd83a50cf9))))) (q (q (q (q (w 0x1cca678c09b0179 0x339c3144cf38f52 0x33d639f832499cf 0x151a648c06d1921) (w 0x33de2388403089a 0x15b267cc3ff0295 0xa9267dc3c90b96 0x18945c4830f0612)) (q (w 0x33f61ed84ca9713 0x33fe1dd83b90805 0x2e22680cc870a8d 0x2d6c2a44b898be6) (w 0x31c6638830496b7 0xd02681c25b050d 0xd12682c3910476 0x111c2be4d07847a))) (q (q (w 0x3406680844b8896 0x300a5c4c59d1711 0x10040a64d0987d6 0x1ee63dc83ea9a17) (w 0x9606280250185 0xd4217dc2fb0769 0x14b42654d0d848a 0x344615882109a1f)) (q (w 0x344e1e980ed0969 0x19ac2c580cd0b19 0x161423183f69a2b 0x2a8e02a8aa28b0b) (w 0x140e281841909f9 0x25da68bc1d50a85 0x2a268cc5dd0cae 0x147c0e281c305ce)))) (q (q (q (w 0x1d343f84d1b883e 0x177432b87729a3b 0x347e4aa87e08ee7 0x1e3e2e086570f1d) (w 0x348608f81250ea9 0x348e3b887c70c1d 0x12ca692c7f70ce5 0x26b43ce8a7394e6)) (q (w 0x1f8a693c6690fca 0x2f12627c483189e 0x1a7a5e2c62d0c66 0x1e845ef89f10fce) (w 0x27c4259469f8ada 0x15b431789e09a53 0x30024f0cbc50cce 0x1341fb4c0187c2))) (q (q (w 0x135c09489ae9a57 0x34be03d849a9a5b 0x20f2503c04b140d 0x12c0b34d3181e6) (w 0x28543344d3386aa 0x261425e4a158b82 0x4bc2674d358a86 0x34e652b87f09a6f)) (q (w 0x1ec0b54d3b8cae 0x34fe4a6892e9a7b 0x19526a0c12f09a1 0x11841fb4d438d0a) (w 0x5a26a2c4d1099e 0x1d40f38d47824a 0x177c1ef857c9a93 0x35362ee86729a97))))))) (q (q (q (q (q (q (w 0x2c5630a8b150a91 0x353e0b2804902d5 0xf844978c2d0af9 0x35460948164985b) (w 0x31a53aca750cd1 0x27dc2c14d53811a 0x2ebe5d7892e9aab 0x27925cac3cb1729)) (q (w 0x3fc3aa49e583aa 0x2dc2c64d5781f2 0x29e46924d598b16 0x2b2a692c92f0bba) (w 0x1d226adc92f12fe 0x357e44a8d5d87c2 0x1eac332862d0b01 0x24bc3b6877112aa))) (q (q (w 0x5826b0c3e10942 0x2f26b1c0ff00f6 0x359612a809f05b2 0x1d525fdc2e917f5) (w 0x1d526b3c131026e 0xf2c4674d6981fa 0x35b602982589ad7 0x3562535ca6b0a85)) (q (w 0x11443874d6f8b2e 0x25ac4a685e307ba 0x1c3e4c9857c88a3 0x1d4262dc56118b5) (w 0x16026b8c2110dca 0x270c3074d739326 0x15841e589e29387 0x35de66d87de9aeb)))) (q (q (q (w 0x286e4a689f71435 0x19ba6bcc2d904b1 0x2f242584d7b954a 0x35fe2b0856e9afb) (w 0x66a6b4c1051ad1 0x34d20d4c1a90362 0x19a26c0c507094e 0x171c6c1ca9312ae)) (q (w 0x325e64b83b49b0b 0x12fa6c3c4e7095d 0xc6c1964d898226 0x39c0e78b7a9b17) (w 0xc6c41281771086 0x13cc2678109115e 0x192c27984cf0252 0x363631e889896f7))) (q (q (w 0x5dc4214b7b96f6 0x1c40ed88df1b1f 0x237e0e888de9b23 0x13644648d911049) (w 0x51a6c8c3b909aa 0x3a40e888d991b2 0x23940e78b629b27 0x364c46485590d0e)) (q (w 0xee40d181771086 0x13cc2678109115e 0x4a441241a389e2 0x13cc6c884cf0346) (w 0x365603f8a2e9b23 0x4a442181d11049 0x7442a44d9782ee 0x25a626c89689b33))))) (q (q (q (q (w 0x364c6c74d9b89e6 0x364e41283b90212 0x1da4145873915f1 0x3a446f84b500b6) (w 0x167c05b8d8f03b6 0x20946c984d307ee 0x13cc20f83b91b36 0xe4c6c8888116f6)) (q (w 0x13540d148df915e 0x209257cc8df1192 0x237c4648af91a5a 0x2be62cf83f691bf) (w 0x23744668d971635 0x1a1c342863b1192 0x133c2658af90caa 0x13cc20f83bb09b2))) (q (q (w 0x23946c8888116f6 0x68c4124af991be 0x1b5c0a341a395f2 0x1d943a38b0896f7) (w 0x3bc31d84b1119a 0xee41de83bb1132 0x312446e847f0c7a 0x2394279841f07ee)) (q (w 0x232457c882511be 0x134a46fc1a309aa 0x135446488df1b26 0x68e2798af90346) (w 0x237e3b6899d18d9 0xeec1de8af99b12 0x39c0a34d8f918a 0x364e0ed81469b23)))) (q (q (q (w 0x2586286839312c1 0x169c4688c4d1101 0x100c23f88dd0b36 0x1d1c1df83b90776) (w 0x3cc0c14d978f56 0x1b740bb884303aa 0x18f444c8c6d0ed2 0x34a45bb418382da)) (q (w 0x2dde44c83b9077a 0xeb455fcabf0cdd 0x1cc43f887df1b37 0xef418d874d0f9e) (w 0x36761c98657077e 0x7a42ab8d2f02d5 0x23746ce889906d2 0x34be343868b11ca))) (q (q (w 0x23226cfc5db1add 0x363c41284db0306 0x2dda6d0c8af0346 0x2dde44c884301e6) (w 0x7bc07f8d2f0ab1 0x18f40be83b716ee 0x20946d081831192 0x106420f88af1b1e)) (q (w 0x5f60d184f109e6 0x60e1de83bb1b11 0x1a020d1c50d1a2d 0xbac0e444f38bf6) (w 0x15f446845fb8d02 0x34be24a855a96ef 0x7220bec17d11c1 0x15c446640a7814e)))))) (q (q (q (q (q (w 0xd9410f83389b1f 0x368e3e78a7e9b43 0x36961df83bd0636 0x369e1de83bb097d) (w 0x1a026d4c05b0811 0x36b62fc8dab8a4e 0x36be0098009076d 0x27cc1964db18912)) (q (w 0x36d622f81c89b67 0x239a6dbc0f30659 0xee45344db98902 0xeec6264dbb877e) (w 0x123c6d84dbd877e 0x29e29480a69b63 0x2e0a6dfc52b0d01 0x25345ae4dc18d12))) (q (q (w 0x136425688c50ebe 0x370e1dc83bd0776 0x15726e2cd970ec9 0x1c6c3d14dc78916) (w 0x13426e5c32f1b93 0x1db26e6c4cf08c2 0x1c441964dcf999a 0x1fb42b64dd18f9e)) (q (w 0x374e249862a8fdb 0x5824d7c4d5135d 0x375e0f38dd58102 0xee41de80f31b65) (w 0x376e0d7867e9bb3 0x377638b8bdf0ae1 0x23726efcdbd1101 0x76c3428de19526)))) (q (q (q (w 0x379618d87ce9bc7 0x26743c48de30cf5 0x13642318c6d104a 0x379e29984cf09a6) (w 0x37a63e7831b1b19 0xefc1de8c6d0ebe 0x379c6f5c8e50cae 0x6c60d884ca9bcf)) (q (w 0xefc1de86571bd1 0x176c2fe8b769bd3 0x37a44728de30d02 0x13642628825035e) (w 0x1d7c4fb83bf0776 0x379c636899d0f12 0x131646488af11c2 0x20946f181af0d01))) (q (q (w 0x26743c488e113a6 0x23925bbc8c918da 0x2a8c2318b771bd2 0x31b43af84c50362) (w 0x238446488af1bce 0x131666983ae8363 0x11fc3b2874719fd 0x2a5446e4b7798da)) (q (w 0x6c60d888c49bc7 0x37826f3cde90ebd 0xfdc4128c4903a2 0x133c269884309b2) (w 0xf542214de182e6 0x16fc044846f18ba 0x75433481850a92 0xa7c614868511ba))))) (q (q (q (q (w 0x210c27e817f0532 0x1b740b688d710c6 0x1e243b28bdf0ed2 0x31b44f887e9133a) (w 0x218c4c740899192 0xc3c21b416d91ae 0x36f42be88810bb6 0x377a0c2c3bf0776)) (q (w 0x23440b681850b4e 0x2ddc46e86851892 0x1d7c4fb808902ea 0xedc00488c918da) (w 0x26743c488d71bc2 0x15f2044c8c918da 0x1a040c2c8d10bb6 0xefc1dd86851892))) (q (q (w 0x4a40d788251bc6 0x23146f388e50112 0x26743c4875f13ee 0x2372044c8c918da) (w 0x379c65b44fd98ba 0x2264628c6d0112 0x2224c7c2ff0765 0x23840be88af0362)) (q (w 0x31240c28ce68113 0x120446e88070d0a 0x365c67f846f08fe 0x2a245ae850511ca) (w 0x1d944a689f70e8e 0x23240448c6d0ebe 0xefc46b88630776 0x36c2044c8e1115e)))) (q (q (q (w 0x6c64fe818591ae 0x27325bbc3810cfd 0x369267fca790fee 0x1d1c2044da58cae) (w 0x195c68e89cc9b63 0x141429588e51bbf 0x378618d83bf077a 0x23726f1c63b1199)) (q (w 0x18ec0d888cd142a 0x136c1df83b90d0e 0x37ac0be88e10112 0x22620d8c8af11c2) (w 0x1e626f3c63d1bc2 0x18ec62e88991bca 0x37961df83bd0c7a 0x37a63d68ab91599))) (q (q (w 0xeec26a8af91189 0x7345b14af9877a 0x379c57c868b0aba 0xe4c3374de7830a) (w 0x379c6f288dc9bd7 0x5f404481b1104a 0x5f645788e10cae 0xefc1de831b0c71)) (q (w 0x148c6ed46398cae 0x262c0c14ddb980a 0xef40778ddb118a 0x6c441288af0772) (w 0x2240be88e50d0e 0x3bc4c5417d91c2 0xef426a88c50306 0x165c27e498b8772)))))))) (q (q (q (q (q (q (q (w 0x27dc5ed857c89fb 0x372a5edc3bf0776 0x5f26e5cdbb0412 0x209445788991316) (w 0x18f447080890362 0x7ac2ae408991c2 0x132c02a84ce82fb 0x262e6e28c6c8363)) (q (w 0x36f4468859b09f9 0x1d0c3a0894313ee 0xee41dd80710812 0x27c463644fd915e) (w 0x371646e8c5d0f42 0x13f444085a50b4e 0x376e26c81b089fb 0x376c292898b1191))) (q (q (w 0x22445784fd104a 0x2324011882489fb 0x262e25b84d509b2 0x226418d80ef1b95) (w 0x233426c898b104a 0x372e1f784cc9317 0x87c6c74ddb8272 0x2f6c4724d8f8402)) (q (w 0x18f432188990c72 0x6c4636875f13e2 0xc6c6ef8cb697b7 0x363428283bf077a) (w 0x2f6e04488af17b6 0x164402984d509a1 0x18ec4c54cb787e2 0x14c127888109a2)))) (q (q (q (w 0x2f6c46883f10b22 0x13f604488af09fa 0x183a4c5c1ef0ab1 0x31b24a2c56d128a) (w 0x1ac66f185c10d62 0x377e6248bdb91ba 0x237e1dd88df1511 0x13f44628ddf0a0a)) (q (w 0x378e0f285589bbf 0x18e46f2c9f10959 0x377c472863d1132 0x18e645783b9077a) (w 0xc6c6efc3930685 0xef407784b09bcf 0x17cc6e24ded8772 0x1e826e2c63b1a2a))) (q (q (w 0x37961de8a691bca 0x31726f7c3bf0772 0xee41dd8403163e 0x37ce6f68d8c9be3) (w 0x20940c1876d133a 0x25ea6fac8c909b6 0x424440836b00f2 0x60c6d38dbd104a)) (q (w 0x31b43af894d13ee 0x23144688df51192 0x18e445784fd0112 0x2ddc15b816c9b4f) (w 0x26c0f380bf018a 0x141441288e5100e 0x297c237848100b6 0x100c204892f0306))))) (q (q (q (q (w 0x36f43d68ab914f2 0x5b61dc83bd0776 0x2374189809b1721 0x11bc240847f100e) (w 0x27dc6164b7780f2 0x23945bb84030e82 0xeec0c18a5f104a 0x60e1df83b9077a)) (q (w 0x201c46e83130c51 0x11bc240847f0bb6 0xee41dd84030afa 0x1eac6cb8b77877e) (w 0x22040c187710e8e 0x13f4462808902da 0x369c31c88d1115e 0x1a1451388e48113))) (q (q (w 0x1a144728a5f147e 0x2f6c0b6c3bd0776 0x13f44628da70112 0x25c0e44089915e) (w 0xb7406241838716 0x22604488e085bb 0x61227ec52b0ab5 0x3ec06b4185801e)) (q (w 0x3c6d746398246 0x122446b81849723 0x235e46b8b90830b 0x175a5c8c12d1b95) (w 0x73c0a345d7858a 0x365e5a0832c97b7 0x369e22d845d0d01 0x235e294851f11ad)))) (q (q (q (w 0x13e46d7cdd91085 0x1f943ce8c5c9b97 0x23946ce88dc9bb3 0x15526fac6870d16) (w 0xc6c6fa8dcb1bc2 0x155a6e5c8af11c2 0x23426f0c4f903ca 0x36326dec59b1b7a)) (q (w 0x36ba6e5c8e11b96 0x14ac0be4df789ee 0xc0c24186149bf3 0x37f65348d8c9bf7) (w 0x36ca6d2cda511c9 0xee41de882501de 0x37fe45788990636 0xc6c6ff81ef1b5d))) (q (q (w 0x157431e88af1132 0x235e4708dcb11ae 0x36be3d389431bf9 0x22bc46b8df51b19) (w 0xc6c6fb48d791c2 0x37d62d388dc9b97 0x18f444c8dcb09e9 0x147c4708089115e)) (q (w 0x237431d8df08113 0x238404481851b97 0x1cca044c8d708de 0x372c47041859486) (w 0x235c044848f08de 0x209457c88ae8113 0x226470808909b6 0xcaa46bc3010c29)))))) (q (q (q (q (q (w 0x160257cc20113ae 0x26243394dcb93ee 0x36963428da49313 0xefc4578daf1b79) (w 0x168446685a71102 0x36be1dc86b111ba 0x22bc31e8da51131 0x23326d2c6b111ba)) (q (w 0x37944664dbd9bde 0xdac44c88810c76 0x36bc6d2865506d2 0x22626d2c3bf0772) (w 0x36be31e863b1b7a 0x27dc3a38b7711a1 0x23943af87651b8a 0x169c46f850d18da))) (q (q (w 0x23140b68daf1102 0x232435888dd09b2 0x5b64578da50112 0x237e249808f018d) (w 0x37b43b2874718ed 0x2dde0b688251b1a 0x1da436b80ef15d5 0x23240b688251be6)) (q (w 0xa32044cd8d0112 0xefc1dc83671b1e 0x37cc3b28bdf0b4e 0x1b4403831300b6) (w 0x201c4a48898900f 0x37cc3b4871b0112 0x5b44128b771102 0x22645786b111ba)))) (q (q (q (w 0x5b646a886118e1 0x16b2403c2010aed 0x7541d745ad84ba 0x22be1fb84ca90c3) (w 0x2382044c08911c1 0x4ac69948d58c76 0x2dde1808c4a95d7 0x156a638c3a306ad)) (q (w 0x1d244724c7788de 0x1ac635888e09a67 0x2394084822d132d 0x31b63af8c6c9b1b) (w 0x16026c7c3290e99 0x27dc52f84bf1b1a 0xef41dd8c6d129a 0x34ca52fc089077e))) (q (q (w 0x166c1dd86550d0a 0x37144724c6d91a2 0x23442cd8c6d1b86 0x1ac446e88e114be) (w 0x23461b188e08d63 0x222358c0890d62 0x4bc1a948d191a2 0x2e7c05b83f694bf)) (q (w 0x4bc26784d108c2 0x2344470808909b2 0x4bc1aa86b1118a 0x1ac446288d10112) (w 0xee41de84b08d63 0x31746fa888091a3 0x210a62ec8cd1b76 0x364079816503de))))) (q (q (q (q (w 0x136c044836311a2 0x7bc6d4816a91a3 0x12ca636c3b90776 0x12ce1dc83bd01e6) (w 0x12cc42180ff18d9 0x23440958121076e 0x31743d08ab913e2 0xd8c35888c909b6)) (q (w 0x18f444c88d50112 0x195c6ec87e08967 0x1a2c34388dd11ca 0xd8c26d84b30caa) (w 0x232446a88cd0112 0xbfc13544b38d62 0x12ce25988e08d63 0x592468c24d06a9))) (q (q (w 0x1346a048d583d2 0xe2c17783ac98bb 0x34ce0e6816898db 0x33a26c6c4d71809) (w 0x33a634484150912 0x2cc26d2c9650689 0xa941c28da9873a 0x26da6d7c3110616)) (q (w 0x66a4dbc3f10136 0x294a6ddc4f9011e 0x34141a2838d0196 0x9842044a538682) (w 0x25626decc1907c2 0xb4411f49598cae 0x338a6e1c57d0b02 0x3d43524dc58cae)))) (q (q (q (w 0x4c3c84dd981c6 0x37964198009001e 0x5fa069c0d101a5 0xdf41524ded8702) (w 0x247c0048cd09bdf 0x1f463e8832c99a3 0x70a4eac12513a9 0x11a42694ded9bda)) (q (w 0x5926f8c0a907da 0xfec2a04df389ba 0x86418682869beb 0x135c266421980fa) (w 0x16643ec4df7825e 0x45c62c82129bfb 0x1c1438086a30dca 0x380615886689bff))) (q (q (w 0xbae175846b0c09 0x25544eb8e010655 0xa5414f83888c0b 0x380e1e585709c03) (w 0x7e60fa81f90655 0x1daa702c72f0759 0x264c260476b8942 0x302703c3e11832)) (q (w 0x1db2060c0c50326 0xe2c1a441939626 0x382e31e88769c13 0x380a706c13d1395) (w 0x12f20fac1fb03ea 0x1ac0a641fb9362 0xdce12e83729363 0x18524dbc077136d))))))) (q (q (q (q (q (q (w 0x141454f4e0f88fe 0x195c286866c9c23 0x385624085489c27 0x2d7a51cca3907d5) (w 0x38662c68e1788c6 0x216a70dc5db0c1d 0x34520fcce0b03f2 0xe2c5c1485b8be6)) (q (w 0x387626d86549c17 0x216a70fc45b0abd 0x37240fc485b8b36 0x7d631d886b03ea) (w 0x195c0fcc7eb0cc9 0x2d0c38b832a90d7 0x7d60fa88769c43 0x21de126835f06a9))) (q (q (w 0x388e0f984950ab9 0x2092712caa5153d 0xefc39444b38966 0xefe1df85628e53) (w 0x26da220c4410bad 0x7c46dd45638272 0x20960058d448baf 0x335a4dbc42119d1)) (q (w 0x144c2284cd785fa 0x310e0e88c4288a3 0x2160428003010d 0x21e24f84150939) (w 0x114224ec50d1a49 0x1584534445188e6 0x293e0388a4e893f 0x30b2674cd8f0961)))) (q (q (q (w 0x19ea616c7a70eda 0xcaa692c5fd0a4e 0x15c26c7c31b0e36 0x99c6c787a307fa) (w 0x36ee2b082350b02 0xcf435283bf0f9d 0x24dc1f183e1022a 0x25344b584bb097a)) (q (w 0x29fc0fa833b0112 0xcf625083cb079a 0xcf41cdc39b0959 0x2ab4256433d8942) (w 0x389e25083cb155b 0xcca697c6891a5d 0x36f42b84e2993b6 0x1d944fb874717be))) (q (q (w 0x15842508acb0ebe 0x25444a68da49b7b 0x12a408684be9b4b 0xcba716c3e11c57) (w 0x13842ac4ddd9bba 0x38c62d282849c5f 0x2c2e31886371615 0x7d4182816d0e15)) (q (w 0x1c2e532857e82db 0x11fc532c5c114e9 0x38d61f0857c9c67 0x242c64a4e378ac2) (w 0x148c26b8e22992b 0x1e412582889c47 0x2c00181069c73 0x1ad43bd8516820f))))) (q (q (q (q (w 0x38ee1f084be8ef7 0x7240e581e102fd 0x454191834482ff 0x267457a84ac9c7b) (w 0xb442f74af592aa 0x1a5436180f69c7f 0xd946f940f783ea 0x34f60818d3c8d87)) (q (w 0x390609180fb02c9 0x1a0a721c5ff0b1d 0x47c3ca4e458bfe 0x4c3de4e47824a) (w 0x3926409800f0012 0x24e270fce1f0ab1 0x392e2a08985930a 0x44c08a811701ed))) (q (q (w 0x123c27c855a9c9b 0xb1c16886149c9f 0xbee0eb82fa9ca3 0xc6c669ccd30759) (w 0xb046f74e538726 0x27040cd819d05ce 0xfc08d42e7838a 0x13326f7c3430682)) (q (w 0x133a72ac049009a 0x14443364e578266 0x144c4e44e598cba 0xeb272dc1f50a22) (w 0x397e3f58e5d8e72 0x3986248848b0011 0x2e5a54bc1f5152d 0x7d456d4b9783ea)))) (q (q (q (w 0x1a560fa869495b7 0x1a62000c1f50001 0x7d4465469983ea 0x1a960fa86a49197) (w 0x1a8a34ec1f50d39 0x7d438246a383ea 0x1c1e0fa87068e0b 0x1a82380c1f50e01)) (q (w 0x7d414946a183ea 0x1ffe0fa87fe8527 0x472642c1f51909 0x7d40b8411d83ea) (w 0x27260fa89c882e3 0x32ba120c1f50481 0x7d45824caf83ea 0x294e0fa8a52960b))) (q (q (w 0x37623e8c1f50fa1 0x7d46ff4dd983ea 0x3e407f88e283eb 0x1a8c37781f69bff) (w 0x399635187049cc7 0x1632733c3e50b01 0x2212734c24d0b32 0xa0a735c8eb0412)) (q (w 0x37642094e6d8102 0x1ae634a86b89cdf 0x39c610986a30dcd 0x7b4739c08102d1) (w 0x1c04376823e9ceb 0x20dc73a8816847f 0x141c66c4e7590aa 0x238c03c81689cef)))))) (q (q (q (q (q (w 0x1e5273ccd950fae 0x23fc0098009001e 0x39f635284129cf7 0xebc1da838d195d) (w 0x11c41ee84029cff 0x3a0e09a84ce9d03 0xf2c3b28bdf093d 0xa41424e859592)) (q (w 0xb0c0d04e878516 0x2eac2b642c5858a 0x3a261ad8bfc9757 0x3a2e0968e5502c5) (w 0xcac196801f1ce1 0xf8c6ec83be9ce3 0x1a6408c4e8d87c2 0xa4e14983968233))) (q (q (w 0xe5e12783f10b21 0x1d42747c0cb01ed 0xd4a748c50b0a0e 0x279c3414e9386c2) (w 0x3a5e1e38e7c9d2b 0xd0a5ebc22d17ad 0x29a274cc31b0226 0x143449b4e9b8c6a)) (q (w 0x21de09788769d3b 0x242a74fc04d16bd 0x16542c64ea18aee 0x3a96104826a9d47) (w 0x16f42c680570b15 0x94c5cf85929d4f 0x4bc1aa4ea98b7a 0x195c286833c9d57)))) (q (q (q (w 0x5a4068816a9d5b 0x2e6e5cd82689d5f 0x299a34fc5c10d3d 0x30ac4934eb1846a) (w 0x3ace32b895e9857 0x160a75ac5dd0f1d 0x17244e44a47948e 0x3ae633e89269d6f)) (q (w 0x82437a89d714b9 0xd446b683529d77 0x30644c9892e9adb 0xf2c6de4ebd8942) (w 0x3aee75d82649d7f 0x9aa760c3e10805 0x3886104831b1c42 0x3622761c5c10c21))) (q (q (w 0x582762c3450c6e 0x45425e4ec781fe 0x154028817e9d93 0x13c0bf4ecb8016) (w 0x2eea766c00b00a6 0x347c38f4bbb80a6 0x247c32b88a714ce 0x1882767c90b0c7a)) (q (w 0x356447f868b092a 0x5a2768c5bb0b7a 0x1445364ed3825e 0xf2c7504ed580aa) (w 0xf0a750c5bb078a 0x7b40b180ff01f2 0xc5476889229daf 0x3b46150829b062e))))) (q (q (q (q (w 0x248a0bec52502f9 0xa6c18b8ed10b36 0x167c4914ed18542 0x3b646ac89229db3) (w 0x3b6e47f8ed10b7a 0x226a76cced91da1 0x1a0c493489b8b7a 0x3b762de838b0726)) (q (w 0x3b3a76fc4d516bd 0x9c476f8be30c76 0x3a9c2c58927045a 0x248c2cf8d150b1a) (w 0x3b4421085bd1dba 0x4ec45e4ea79db6 0x226c13e88d11d4e 0x3b3e7688ea7117a))) (q (q (w 0x9f47678ea916bd 0x22f4126889b0b26 0x3b4421085bd1d4e 0x15c76c858c9d4f) (w 0xc6c5264ea98b7a 0xe4c31e88a70cae 0x16341168923019a 0x3a9c28285bd1db2)) (q (w 0x226c13e85869d9f 0x2d7c2618ecf117a 0x3b442108aa31d52 0x3b642c744c39d4e) (w 0x9d42c545878b7a 0x130c76885bd0b0e 0x257c3168e348987 0x3a9e1ac83508b0f)))) (q (q (q (w 0x842754c63f1215 0x16f450c4ecf803e 0x6de0db819c9433 0x29442a180d9039a) (w 0x14f4212841b09f6 0x268c2828d1710a2 0xe241c583ad0e6e 0x18f433e867b114e)) (q (w 0xbbc15185bd0536 0x3aa42e08c668547 0xbbc57381db114e 0x248c1518685123e) (w 0x10961778ba08713 0x2e9a633c6af1d51 0x319c4538a5101b2 0x80423f8425039a))) (q (q (w 0x20cc1b580810512 0x1a1448f83190712 0x248c150829b0546 0x23fc34389728547) (w 0xa8e49185bd0546 0x242a1c4c5dd1c1d 0x4ec1a744258c76 0x25ac49f892e974f)) (q (w 0x2b9c4534c67929a 0xeb2768c63d1d53 0x3b4449149a99352 0x3b6e4aa8c1c9db3) (w 0x3b761c983ad0e62 0xdac770c12706a9 0x3b961778edc9dc7 0x3b9e03f821d0511)))))))))) (q (q (q (q (q (w 0x20cc7718ee51179 0xa8c49389231db2 0x22f41b083508547 0x3aea76cc38b0726) (w 0x229a75dc2350412 0x242c75d8ee38c7a 0x223c261891505de 0x3aa44194ebb8c76)) (q (w 0x3aec45e836306ba 0x3bae57388329dd3 0x18f41aa88a7024e 0x3aee75d88bd1dd2) (w 0x357447842a38546 0x3576261891509b2 0x22ba754c0231d51 0x3ba629288af8362))) (q (q (w 0x248a776c3cb093d 0xf845d742a38546 0x2a762de8a9c975f 0x8d429b8ebd11e1) (w 0x130c48a8a9d117a 0xc5c15185a11216 0x1414150829b04ba 0xeca54ec5bd0cf6)) (q (w 0x2a744914ebd83b6 0x283407c872c953b 0x754419885102c2 0x6fc1f9805903b6) (w 0x76c4198a17037a 0x9f413f84c3039a 0xc642de867b0cfa 0x169c24b829b0542)))) (q (q (q (w 0x223c491853d0836 0x106e21082a3153a 0x151c3c687c71981 0x247c282847f0836) (w 0x16942d3890b0cf6 0x16f454e888f1246 0x242a20dc2a305de 0x1f3254ec5a50b82)) (q (w 0x2a7430b8c0d981a 0x247c177847f1246 0xa8c20d861f062e 0x1cb2660c2a10536) (w 0x1cb67578d491b2a 0x3bbe07c811f1bad 0x6340e086791381 0x26c09280bf02c2))) (q (q (w 0x1cb432686928cf3 0x76c0ea883310a2 0x248a396c53d039a 0x1e343e38617153a) (w 0x1a0c282847f0a8e 0xe2c48f82ef0b7a 0x9fc13e872d1982 0xa6c1508319062e)) (q (w 0x9fe151841b0c3e 0x9fc47f86871245 0x187e1d18b828837 0xd02396c38b1b7d) (w 0x106c4b9437786ee 0x9fe2de827f11fe 0x169448582ef1d69 0xa8c75d85a7123e))))) (q (q (w 0x130c48a827f124e 0xe4c5d388bc8837 0x249c20d89738716 0xa8c75d827d04fe) (w 0x27dc3e08ec284fb 0x242c2b082ef1c6a 0x169c48f85dd0b4a 0x9fc49382a31d76)) (q (w 0x134a13fc4c3122a 0x4a426642a38276 0x9fc13e88f08837 0x1344695816284fb) (w 0x9f613e892284ff 0x96a54ec0e30231 0x2e9e0b48bbb025e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,8412530502476195242009),(18,7674638256168252850309),(34,84929621543246900267909127),(66,92369178460297),(67,131956429430928),(68,1491011),(83,8301967182757513920662),(88,45199228300413280565343183557747605510),(91,1121523314164293729),(96,62870636581021727692275848),(102,1121523314164293758),(105,999887088206897294),(123,163423802254450952530827460612),(131,98966516703367),(140,19949268380100378662846468),(142,25994340335139282386731012),(182,18610368442077862137924355328336510980),(183,436893149017931784),(184,63473212927221098099327446318045315116),(189,999920078253432979),(190,9445746394417134698641),(191,549711270910478341008260219022),(193,999887088273317903),(194,2695489),(197,8191349768708831756430),(201,2809924),(209,1585336894333050909),(210,7674638251220450508936),(212,8228238735114278961292),(216,122060287959175),(219,67405731871198902352060564),(250,28317776298909169624835092882556359134184931999748),(251,10847144907794660253702),(252,3539066),(253,115465033918161135642271766),(264,10773132750418941878276),(265,10773348923201055662084),(266,10773348927599370608644),(268,8560068465856640852101),(273,828761848849604741),(276,810742502202318980),(277,1026919682631049348),(287,262460819745340580137078677510),(288,262462330902642123870004674578),(289,10847144912193109417990),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981531652230),(318,15772033190),(319,569517707998561897618575900820),(329,38085074311363111413989420),(337,122060220711095),(348,9445818464106941382829),(350,70730462401132714161053846),(354,8744747577974843482260),(357,1612345298225864751),(359,1396146124410445839),(366,4564057206446336809721012212007047),(370,8560329690579020873862),(371,38884422116383384638197439641393741972),(373,131957436235919),(381,175924880547857),(402,12027736550504854511622),(414,572024229194293303),(420,136901949841561),(441,1116994424628510761),(443,108210298300744259745538086),(445,15237560078127449128986),(447,103915929829531),(450,8633927506343123763357),(452,13577375657532226019376),(459,1044962121572753543),(461,8187953220),(475,80273342496835),(479,224307217989731),(480,13691822212),(481,896305396087570564),(491,15302492357),(492,126458200121478),(501,13503584177088541343790),(505,126458200178887),(506,8187994132),(507,126457663250566),(508,1144046262788145326),(521,15053020595190753755202),(523,923326993851793540),(525,999917878962077849),(526,932334193106534532),(529,986377388634980484),(530,16712032356),(531,119860593524899),(539,9445818464106941358256),(544,16108069005),(549,1612345298024800335),(552,1860056472676393039),(554,6936804533563641110676),(555,126941269766614630185615374),(574,1585329197751574560),(578,508960088367824913),(590,38387564200849228427837502),(591,13134545706772720951337),(601,548888),(609,15772475569),(610,279253416822439958),(630,22817759300),(633,9445881516150320775343),(638,9445881507354093682848),(641,15034196124),(669,9371954918370892693659),(689,1040449722765156487),(706,131407277514886),(707,945894393560868001294238539838),(726,1117020816129425449),(743,13429734148748914294828),(747,8301958157414907936913),(748,7248584786),(758,13503521126143398363182),(759,13503584176538181550126),(760,9371635123209427206198),(765,77380661294717441678770326),(770,229251731570733),(771,1144045712428294318),(772,1144045712428351662),(783,140754602959031),(796,968373436022988947),(815,1720444884026376251),(828,42706621894078026427078628511581274247),(842,1751936540138848260),(843,8191210140627708854419),(844,1769950938648330244),(845,62129185398825),(846,1787965337157812228),(847,508962289807294484),(848,1751958533056086060),(849,1823994134176776196),(850,1842008532686258180),(851,1396185707164639270),(852,27984830484),(853,1544804499364495415),(854,12433582936723997425730),(855,7584129060),(856,1333088032106094600),(857,1445717610041311280),(858,14499618272979467206722),(859,3449113),(860,1193490186344906756),(863,3481873),(864,3547409),(865,5030592243527423947435725055770772),(866,3186967),(869,3350807),(872,216190375977730056),(874,3514649),(875,3547417),(876,2287643989510319243286),(877,4685968442362444513312),(878,3547421),(880,3318049),(882,3252517),(884,3350821),(886,3252519),(888,3350823),(891,1950081180787482629),(892,67076048199709),(894,3547433),(895,14794766178158820032578),(896,1783483730447679532),(897,14942340130748496445506),(898,1819512527466643500),(899,1842030525603495980),(901,108210298332287599078989862),(903,1544795152240623686),(905,1333091880732508185),(906,175925081907225),(909,3547445),(910,69822679785510),(912,3449143),(915,3547447),(916,218259904036963),(917,31133566412661804285370376),(918,1153061708313141311),(924,3547457),(925,3318111),(930,3023177),(931,3481929),(932,69825498636358),(934,1878068121400131634),(935,1477236207812411397),(936,14610298737421724516418),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,1143994578694602878),(941,1080944183911415920),(942,140754602934455),(944,725141669192409158),(945,67076719362077),(947,572024230133874750),(949,463926292795129878),(951,1261030437799796758),(953,4685981960860659859504),(955,186922480082973),(956,963850593599782998),(957,311992929976338370547801489474),(960,819735405523927094),(961,1035908187637710950),(967,4685981961960037007408),(968,684627416702812184),(970,1008886589873487968),(971,810728206269186100),(973,229255422976068),(974,3449189),(975,454908645898264605),(978,3800484190579985793032),(980,3449191),(981,3481959),(986,2271899778577775274351287710793772),(988,14462814868921438027822),(990,657604719426961424),(995,3481969),(996,1878056574514536489),(999,1860053722890649650),(1000,6247244621162274576897000062631940),(1001,136354073264332),(1002,21542379540),(1003,1116993323170717828),(1004,1044962120432017577),(1005,1950092727203282966),(1006,77380144857964065217847501),(1008,208915397484645),(1009,202317723639825),(1014,1724938037689598020),(1015,1035926876180766772),(1023,119998505593084561080893444),(1027,1062977070777794597),(1028,8855473082259450224692),(1042,1035946675980648595),(1043,139653278580805),(1053,3022956),(1058,24764096613),(1069,140204444623079),(1072,175928370511901),(1074,7584129041),(1077,3539071),(1081,6752265019837868179496),(1083,1040449723704877209),(1089,4685896380920115945494),(1101,1058473471284535465),(1111,1035949974583173326),(1112,9408924972111030050985),(1123,238718271262851104),(1125,32039596730626465721270276),(1127,186921540362265),(1128,1040432681274646678),(1129,1477242806694608904),(1130,8302007711854148894868),(1131,1657386792661942313),(1132,306262368525139988),(1133,306262368525123592),(1135,72845344589573134576918664),(1137,136349240836228),(1139,436893148883714056),(1175,1540287703718486098),(1176,12618036870511105556559),(1177,2892057),(1178,6936804533563372576901),(1179,210015244501054),(1180,188022797295638),(1181,6383316631413488566420),(1182,208930027176004),(1183,1720444882952806462),(1184,69521204589656107308613785),(1185,3416421),(1186,34156213174253781957345348),(1187,28412966809682178847457288),(1188,169328482099225),(1189,1148536666665377990),(1190,3383639),(1191,2810185),(1192,3383607),(1193,2287643992258695602198),(1194,3416445),(1195,3121505),(1196,572016532814282784),(1197,131401304367238),(1198,10330568524683647590420),(1199,14093884496544566927422),(1200,12655038445049581330454),(1201,1013432525396541492),(1202,1540282755446104086),(1203,22817726484),(1204,136904097587353),(1205,3383679),(1206,3137917),(1207,6936791011218812985484),(1208,140200082071705),(1209,8670938089729584783423),(1210,3121521),(1211,549501284329029712),(1212,1387154318519672857),(1213,8302007711854148894856),(1214,1612349146651205702),(1215,2810197),(1216,31132127499066211769253896),(1217,12950091770787864870978),(1218,194070111248406),(1219,3137889),(1220,38387453493361538668937248),(1221,77379554490089514531528857),(1222,101715093651496),(1223,1441185968370745361),(1224,3449141),(1225,2941271),(1226,2548021),(1227,1148519072331514006),(1228,1603336998251692068),(1229,140200082071702),(1230,3416405),(1231,2892117),(1232,3579091736498885148704),(1233,3514721),(1234,2892097),(1235,1445708813008764960),(1236,20737146928),(1237,169878707634208),(1238,3449173),(1239,136904298913942),(1240,10330361346455935025169),(1241,101167351906367),(1242,1720444884831944759),(1243,9408924972660719100111),(1244,3137857),(1245,572019281996062758),(1246,2629943),(1247,7010469897823791005838),(1248,8191061518541202309262),(1249,1724940787072729168),(1250,3023207),(1251,454892702174330905),(1252,262470492037476332793191841836),(1253,828762948092739719),(1254,210015244501047),(1255,7010591510957722353799),(1256,216190375977713672),(1257,140202229817497),(1258,7969700589106596216967),(1259,3416373),(1260,154484940881940),(1261,2793781),(1262,3025572302003441532948),(1263,2924885),(1264,1711427238807240724),(1265,3726683700737352171540),(1266,436896997979889693),(1267,9408893424920318804130),(1268,118210788769887),(1269,229252738228244),(1270,1909563628957499421),(1271,436893148883714068),(1272,3514709),(1273,169880049975316),(1274,1013428677844189334),(1275,3383655),(1276,2941285),(1277,572010485097414688),(1278,9445881507353825247385),(1279,8191327255110284394548),(1280,8191340745016902598798),(1281,140200014946457),(1282,9408839377325200162958),(1283,127558852092039),(1284,84122774044758),(1285,101166009729078),(1286,7674552683927042113669),(1287,279253417023815712),(1288,3121461),(1289,549498531724279828),(1290,62129185767492),(1291,140204444410009),(1292,1153061708111814871),(1293,15237506057473788264470),(1294,25703694444),(1295,69822679760934),(1296,3121495),(1297,1121498015665127448),(1298,1860056471401062438),(1299,1720444883154165815),(1300,571987392601571360),(1301,8523333664),(1302,186922815430681),(1303,65288783381671362859958405),(1304,31133566403654604560826376),(1305,628941247698974383220416757902),(1306,833265998702510121),(1307,169330361147412),(1308,2555860942180513008015369606545454),(1309,2271904730338006202848682145497134),(1310,3449175),(1311,3137879),(1312,1724930340168548422),(1313,3449161),(1314,3579091732649654616072),(1315,886432171481282684980134993958),(1316,3579091732649788833800),(1317,3137847),(1318,38387896201690914952200230),(1319,83572547723273),(1320,434196),(1321,421967749342159458715783104809592705564676),(1322,1585329197751713824),(1323,3416186),(1324,2891898),(1325,67076719509536),(1326,169328482099236),(1327,968378385838825625),(1328,2793801),(1329,139654687866980),(1330,508962289740283936),(1331,1396149973036736550),(1332,13134536697924198768681),(1333,4686022487209387999264),(1334,76774980719648480066453646),(1335,7969822186296535220257),(1336,1477242804882251784),(1337,13135613063734913171476),(1338,59380138115104),(1339,210562987049040),(1340,3514711),(1341,1544764912113598486),(1342,10920927384338698674214),(1343,3375226),(1344,2809978),(1345,118761685434463),(1346,7969822188495894134932),(1347,7674638264415596716168),(1348,188022797295686),(1349,23689936928),(1350,53332622688288),(1351,187470423957529),(1352,67076719624221),(1353,193521630584864),(1354,193521630584857),(1355,7748194942241286634894017040072748),(1356,67076719624224),(1357,4685909891720340357152),(1358,163424407639697964630605348868),(1359,14093884496544566927454),(1360,633898146676450631113330262220),(1361,14966907031),(1362,3137895),(1363,66497856833787026402869393),(1364,77380439978843247752970392),(1365,21542944876),(1366,45085346005000),(1367,53329065672721),(1368,4169401048307872350216),(1369,23958863980),(1370,549498534945652772),(1371,208915397484589),(1372,3514697),(1373,2695465),(1374,2951794330158475034632),(1375,115466435870717335912824881),(1376,1950076232515354632),(1377,120411020517526),(1378,1477224662940590105),(1379,572010485298741280),(1380,22817841172),(1381,22817841234),(1382,1477219165248233497),(1383,98966515687445),(1384,136901278072884),(1385,3121493),(1386,25504153620),(1387,2531348),(1388,28253503508),(1389,2150190453584585897409895756611588),(1390,9372067478119100358676),(1391,125356405727284),(1392,136903559774294),(1393,1013428677844263110),(1394,572010484829044756),(1395,434201),(1396,9445818464107210014801),(1397,7969822202789545279623),(1398,8191210155471317213334),(1399,1477242806694625288),(1400,12101573072442370629657),(1401,125356539945014),(1402,229256362344525),(1403,228703787860036),(1404,229259247788082),(1405,436893149018226720),(1406,22818234436),(1407,810727104274112564),(1408,118210252177591),(1409,3557179421),(1410,14647012062339038109700),(1411,98967321116697),(1412,180326685605958),(1413,417812),(1414,67077457723412),(1415,1603349094557589572),(1416,7248150560),(1417,3416132),(1418,4169459609949052469280),(1419,4169450602749797728288),(1420,508960088904695816),(1421,508962289740202016),(1422,508960088770478100),(1423,2924873),(1424,1013430327178879174),(1425,2924841),(1426,756695457309204614),(1427,1950087779065298969),(1428,1481701871268839432),(1429,180875166253076),(1430,66497856775238581375606917),(1431,154485544845344),(1432,104466222637213),(1433,92368640614409),(1434,154487893917728),(1435,1121500773102297238),(1436,186930197839892),(1437,2793753),(1438,369312763308310536),(1439,1873523836016967716),(1440,2810165),(1441,3481897),(1442,1337586683192983560),(1443,1261030437799796756),(1444,26297162157928486757777430),(1445,113260906021007),(1446,972895730301067411),(1447,228706002673696),(1448,140203706269879),(1449,1148554806459539606),(1450,51682885156884),(1451,369312763308326932),(1452,22818627666),(1453,193520556695584),(1454,1540300898059345990),(1455,117661570228358),(1456,1396146124611698710),(1457,8523276320),(1458,27985395820),(1459,232759024104956945363508576273),(1460,1157562006184059030),(1461,10920927384338228887560),(1462,188572754493520),(1463,9408915964908486393908),(1464,117661570228391),(1465,62870636653085369849487502),(1466,3113011),(1467,238051851051040),(1468,23689863188),(1469,1950076232515371028),(1470,8187715613),(1471,29319919505397767626555414),(1472,72845455256526777146785932),(1473,140754602959038),(1474,9371909852130196578344),(1475,86321730322579),(1476,5172611207365368985342241506926754),(1477,5838905373),(1478,4868332964280174423327107244474504),(1479,176478126473248),(1480,8191327264457945718919),(1481,7969822202790015082644),(1482,59380406566948),(1483,314470321470415540720478142508),(1484,8523497492),(1485,1400645875143065608),(1486,69824827072537),(1487,109413756493959),(1488,53331683049504),(1489,311992929939422362203222278210),(1490,136905304703076),(1491,4665489063923407471610222594957448),(1492,1144046262788087982),(1493,3984951637364395507720),(1494,123314603042287727034376258),(1495,13209409044479757443110),(1496,188570942341128),(1497,846777897163235461),(1498,34156213174254881468710950),(1499,13208364209366676987945),(1500,1855545176266244144),(1501,7969822193993922060423),(1502,56630687481876),(1503,1607847196761096240),(1504,1612356293946564678),(1505,22885122156),(1506,59380272234516),(1507,549494686453440553),(1508,1535786853340037188),(1509,9445746394413442785361),(1510,12544812889799420968980),(1511,77380144799411771631329440),(1512,9445746394417134698656),(1513,77380144799408473029337248),(1514,77379554476576516559077533),(1515,130857386434599),(1516,127001042673703),(1517,1261023840260243476),(1518,101167350997015),(1519,3481957),(1520,7969822190145161576581),(1521,9187564043226247266488),(1522,126458199326803),(1523,1080981565830127687),(1524,549501284194582576),(1525,1477242804748034056),(1526,572019282331435056),(1527,1477224662806372369),(1528,828762946817564807),(1529,1040432681274491015),(1530,1873557925038669862),(1531,8191210148874247389329),(1532,7674638256168252801159),(1533,131403989049519),(1534,101167352111254),(1535,549494684440174633),(1536,38387564200843728251920392),(1537,1612349146651205670),(1538,1148541614534877334),(1539,828762946816958503),(1540,13577375657532561612848),(1541,131951059410985),(1542,202864056467488),(1543,101167352037439),(1544,8191183131675536392342),(1545,1603468391099170852),(1546,77077654905422054251839638),(1547,72846082459336082153635976),(1548,1612345298226176038),(1549,1080961229026295973),(1550,3113087),(1551,1477237308465381384),(1552,210015244632126),(1553,140754602934335),(1554,93701196901639459355156502),(1555,633902378027499746207540281506),(1556,77380661348778229326250146),(1557,1153052362262167647),(1558,125737731121361709865558098),(1559,175929444081696),(1560,202317723689008),(1561,118207835963539),(1562,118209647976595),(1563,69825498693664),(1564,1153061708514517214),(1565,1585336894333083680),(1566,1396149973036482579),(1567,1396149973036507155),(1568,140754602877111),(1569,4685909895567288541209),(1570,8191210140627239051399),(1571,140202229817542),(1572,1148554810352263390),(1573,29058531360),(1574,13208332681418425950249),(1575,508962287793610760),(1576,136354408882380),(1577,13208440776058035019846),(1578,62870636594536924620849285),(1579,1477236208483770393),(1580,11437229051169969717255),(1581,1603343596663906372),(1582,7969961814377993674887),(1583,3113067),(1584,208915733028965),(1585,2941239),(1586,3113019),(1587,15237582618667923464254),(1588,136353871487108),(1589,1720444884831576111),(1590,21476401329),(1591,118761685827767),(1592,140200014823574),(1593,67077457559584),(1594,122408425186410819356295234),(1595,9445746397716004733009),(1596,119688342092277903713206338),(1597,27985223757),(1598,1711563578719117380),(1599,1148554810352189630),(1600,1612345298024325127),(1601,1261030437799796741),(1602,102762605831893550935097348),(1603,1612345298024915023),(1604,1603340847884836932),(1605,210015244607582),(1606,1535794549719973938),(1607,175930383753248),(1608,1477234008655077393),(1609,1261090911543361561),(1610,1026940575633997924),(1611,208928684482592),(1612,9408956497308086419646),(1613,10920927381589449711621),(1614,118210252169382),(1615,972895727079120967),(1616,14610325770565971460142),(1617,1153061708514443471),(1618,8892262985418631422092),(1619,104465886789671),(1620,208930026954829),(1621,15053047628335000698926),(1622,1589788262325731336),(1623,1819512527466668073),(1624,1085495069048758447),(1625,981902380337037398),(1626,176478126587936),(1627,9187523510829600923783),(1628,140202162454711),(1629,1148554808607039669),(1630,14508622639543973983731720),(1631,101167351906343),(1633,1148539964663324862),(1634,122060220317767),(1635,29319919473846178935898120),(1636,1040450275608019079),(1637,229255758520388),(1638,1878060425020194884),(1639,72845455265533976401526924),(1640,1080983771162443888),(1641,279253416822571030),(1642,25502253147),(1643,7583670304),(1644,436900846404632596),(1645,1860056473280561214),(1646,9445881515601102094542),(1647,1612420065151197222),(1648,70622499260159227230391533803200593961),(1649,4686022494356415168544),(1650,210015244632158),(1651,5192928280801425508401058518679697),(1652,1032544755960121344578873106469),(1653,66498484090639526938181777),(1654,8892267488468502978700),(1655,140754603090095),(1656,6493974569610130817159),(1657,2941249),(1658,15053002578593220976646),(1659,12987985061900917964832),(1660,10330541511881976389654),(1661,195719848542285),(1662,122060287959111),(1663,188574767759415),(1664,108211847827261846859669536),(1665,4706088535477877643381044008779910),(1666,1396172513025081391),(1667,11437445226701466550279),(1668,7424248318089935559901143877664806),(1669,10330541510782464761876),(1670,855785096552505513),(1671,1148538315999994054),(1672,10773389459995748507652),(1673,186923754921989),(1674,1148554810150944999),(1675,193520556818461),(1676,572019282331623504),(1677,68010157747887788702957702),(1678,1724945734069534770),(1679,229256362598501),(1680,756688860172288040),(1681,1544796801977909328),(1682,1153061707843379407),(1683,59380406452244),(1684,235850747641876),(1686,15101255833),(1687,77077913344508114605703313),(1688,756690502862307349),(1689,7969822186296669437985),(1690,3579091736498884837398),(1691,999917878961954969),(1692,3137658),(1693,3137663),(1694,65288783476248604302254213),(1695,1860043277261791314),(1696,972895730301067417),(1697,9408961006405808750776),(1698,1035946675980648582),(1699,7969822190145161461895),(1700,972878684850626695),(1701,1612350795918622799),(1702,14093884491596093440062),(1703,7969822190145161560199),(1704,7969961814928219381908),(1705,62870636653085369849487496),(1706,1860047126156328998),(1707,6198813158030546354216),(1708,1121527164670107745),(1709,463926293265309778),(1710,75264303218103745801871457),(1711,9371702650813209567272),(1712,56631157776422),(1713,55616491367525793297211525),(1714,450660955346235410771977764998),(1715,824251100920053800),(1716,6678478045741919027240),(1717,186923754954777),(1718,8486358059002946240680),(1719,1121527164602982497),(1720,17614096554156082120610028742137651204),(1721,1544791303614152742),(1722,463926292459585556),(1723,1715941285204705342),(1724,1035925232349929606),(1725,1616862093402554430),(1726,3984951637365200814100),(1727,1603340847884836900),(1728,436899197472735254),(1729,62129655521312),(1730,62128917159968),(1731,186923352809492),(1732,12617964804669589348377),(1733,169328482099220),(1734,1148541614467260566),(1735,238047958835236),(1736,10330415389651731947542),(1737,1261061223655587860),(1738,65288783422205409042309253),(1739,188569801342996),(1740,1585320400517308441),(1741,115466436739914813378797630),(1742,572019279579766837),(1743,1121523316177100897),(1744,8449455562006065258644),(1745,67076786634802),(1746,15237433991081509568534),(1747,1153061706366836926),(1748,140200350539933),(1749,9445881514501254799550),(1750,9445881516150522241214),(1751,631422266450067196952605597841),(1752,233650919079944),(1753,369332556396904468),(1754,8191295734861366821014),(1755,169328347856925),(1756,436886549397905416),(1757,886454532439467932373360123940),(1758,463926292795392041),(1759,1153061708313141438),(1760,140203907621054),(1761,886453927976544622506294968326),(1762,572017632325910560),(1763,77379554490087314904318097),(1764,2924853),(1765,1860043277530087462),(1766,118761685901462),(1767,1544794052594778180),(1768,4501446951832146821140),(1769,77380144848956864352092305),(1770,55616823422429918951276689),(1771,6789163011584847675537),(1772,1842008535035191302),(1773,999917878962151559),(1774,30528992813381748808515604),(1775,1396185707164614678),(1776,8302034751047790600349),(1777,9445746397716005191837),(1778,981897982155882520),(1779,1396185707164639254),(1780,1616830753696718873),(1781,1720444884832075831),(1782,549711270947254737214635131022),(1783,767606847874518221259964350482),(1784,69823398966405338145874054),(1785,614085967227482249434072531092),(1786,1585320401457176645),(1787,8302034750497363517593),(1788,9445881507353825247377),(1789,202317723713553),(1790,1040457421293019305),(1791,1116979029519540358),(1792,12685050031),(1793,195719848542244),(1794,27649359920),(1795,3800484194429417340950),(1796,136901479833663),(1797,140754602958911),(1798,968375087236718727),(1799,1657386792662081584),(1800,14094316844858177626215),(1801,1720444884026662999),(1802,193520556310545),(1803,131406002446470),(1804,8560329699376254730374),(1805,1657456062096048208),(1806,9445854489604955504793),(1807,9445746396616225054880),(1808,3726490030009114501128),(1809,77380661380305078736593041),(1810,13245334269153927553118),(1811,55531176329224),(1812,187470289600532),(1813,1540278906014343187),(1814,1540287703248216083),(1815,633900261816965561004399526040),(1816,75264081708555524902273188),(1817,62129185759264),(1818,1612349146651181143),(1819,1612349146651205719),(1820,70124486763719268796407943),(1821,1540287703248683030),(1822,1396163716931960851),(1823,13503584176538181550119),(1824,65289927187903518518485139),(1825,9408884439712303276198),(1826,1148544913472209071),(1827,1008890439305035872),(1828,981897982155816976),(1829,436900846740570134),(1830,215421516141055859897210675204),(1831,77380144799411770892746909),(1832,1657386790648406055),(1833,571987392802979862),(1834,999917878961578119),(1835,122060287959187),(1836,1720444884026613847),(1837,2576128491667288936085707345477676),(1838,29058646064),(1839,25568985136),(1840,8634089656273022886021),(1841,252559716987521837668862312452),(1842,262463237744553761983627837444),(1843,1612345298024448007),(1844,1071983720276615337),(1845,8412679160296561352741),(1846,55617081717386495296479377),(1847,262470492037476332792856092678),(1848,6247229765881803170348101124898822),(1849,65288783422205408773849233),(1850,614083548268970816252791685136),(1851,3579078225700002725908),(1852,5030572427419925521217902966153362),(1853,1008926177124515936),(1854,262470492037476332790507159556),(1855,14906410421715883860000),(1856,1477234009930588228),(1857,999917878961954963),(1858,463926290513469460),(1859,8560118009301034123397),(1860,824258249356419222),(1861,67103352950413652806238343),(1862,30226798337544528532512789),(1863,163423802254450953630540414980),(1864,119687567288493311217205314),(1865,1121500773102198934),(1866,77077802704576066511798434),(1867,262470492037444807593115566084),(1868,11437373172956055117849),(1869,13134536681430517702697),(1870,1720444883154165822),(1871,117661570228361),(1872,129208186863685),(1873,1085498367584018598),(1874,10920927384338698674184),(1875,855784546662424742),(1876,8670996588690615377945),(1877,968375087236694169),(1878,69825498636343),(1879,7969822190145161552008),(1880,11437445230550093045801),(1881,1720444884228038718),(1882,4685981958111746310192),(1883,2292182188181057955849465059819566),(1884,1153052362262691966),(1886,1441205211233648665),(1887,56631627538473),(1888,1477237308465479748),(1889,1657386792662114352),(1890,846844681832268992830538719254),(1891,55616491367525793297137797),(1892,12617996332616565317651),(1893,67103426665348848495566983),(1894,67103426624814251550908551),(1895,10773132750418941878293),(1896,16712032281),(1897,65289927187904618030112904),(1898,76774980796214072717869191),(1899,4381493223491685054086858595696774),(1900,9187536987539662430271),(1901,3416191),(1902,8523276336),(1903,9187491977934352736390),(1904,101167352037529),(1905,16712032308),(1906,11879309367),(1907,70124486754712069675884677),(1908,1035951623850614990),(1909,15771828277),(1910,1603338098971156521),(1911,6789163013784072249489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce025827304b1 0x33064a689f7175d 0x2722695c7070f7d 0x18f44914ebb8bc2) (w 0x3bce17783b49de3 0x78477ac6431775 0x96c1388db710a2 0x1cc44eb833b0542)) (q (w 0x229c13e831b0986 0x3bd2428c9231de2 0x96c4288ef3039a 0x248c26182a10676) (w 0x248a428c27d04e2 0x4245de4ef38c86 0x3bcc0b5816901b2 0x130c139891511e2))) (q (q (w 0x73413e82710542 0x3bcc26c8ba69de7 0xa842618273039a 0x2e9e13e82711246) (w 0x5a45b481ab099d 0x130c139812f09b2 0x22f413e82710542 0x3062139c92310a2)) (q (w 0x2da41c583b119e6 0x2e9c116891505de 0x242c261827311e2 0x214445e827d0c76) (w 0x214445e81271246 0x2d74615892e84e7 0x3a84256875f129a 0x23fc47884a107c2)))) (q (q (q (w 0x9cc32a84db09b2 0x248c26189150b7a 0x9f4136827104ea 0x9b677888a71dd6) (w 0x242c7768b2314f9 0x130c48a82ef0b42 0x223c491827d045a 0x9b4150829b062e)) (q (w 0x23fc6ae8d4884e3 0xc54342868b124e 0xa6c18b836304b2 0x9f4150826d04ae) (w 0x36f2139c9230986 0x18ec478890b1d42 0xd8c139865509b2 0x8a41388ae71066))) (q (q (w 0xa6c4478915064e 0x9b412b82590006 0x248c261827d0542 0x3ae2114c9231dc6) (w 0x9b62de838b0726 0xd9c453836b1dd5 0x229c485869b111e 0x188c48f863d0c76)) (q (w 0x9c62dd85bd0452 0x19ec2828b6d1511 0x24541f0849d124e 0x23c46ac84a108fe) (w 0x247c26d84d911fe 0x16ec2de82290c46 0x20ca138c2710caa 0x9b413882739da2))))) (q (q (q (q (w 0x15841e58a1484db 0x223c44d891504e3 0x242c31e88a70d36 0x8a4311891f0c76) (w 0x9b445e85bb0b7a 0x9d62e085d884db 0x23c213ec63b1216 0x247c13e84a1142e)) (q (w 0x23c213ec26d0d0a 0x143406c81cd1aa2 0x268c2a08a510a92 0x11bc3218c1d0fd2) (w 0x9b429e86910c4a 0x249c2dd85bd0452 0x191431e88a704fa 0x32c738427d84da))) (q (q (w 0xc6c758832d0686 0x1a9c55b87e1047a 0x1fe438d87270cae 0xe4c75987f112aa) (w 0x22f411686a68537 0xa862de889b0b1a 0x26ec759822d1db1 0x1fac39382a1122a)) (q (w 0x195c3f087df12d6 0x18f44538687124e 0x9f447f868b123e 0x1a6c44742a184da) (w 0x9b4345891f0542 0x9f447f863d114e 0x1a8c377426d884a 0x9b4139427d9b86)))) (q (q (q (w 0x27dc3ce8ce084db 0x15843ef87e50fce 0x363c4a088bc84e7 0x1e8c47880ef1066) (w 0x127c1048dbd1d0a 0x247c2d383cb111e 0x23c2150c91504da 0xf8445e88331a82)) (q (w 0x101c5188c5707b6 0x204c3d0806f1572 0x11bc24a849f0412 0x169c31383cb111e) (w 0x8a42dd85bd123e 0x14342a0431584da 0x1284256442588fe 0x130e23f8540893b))) (q (q (w 0x268c2108cdd0a0a 0x17041e5856d0f42 0x24542b085a7123e 0x9b42d2890b0b3e) (w 0x23c42508c2c8843 0x250c21088ff1432 0x24542b083cb0ada 0x169448585c10b3e)) (q (w 0x108613685a7123e 0x191632b8d1f0f4d 0x25cc75983cb0fd9 0x38dc60188f1045a) (w 0x108449385dd0c8a 0x15842d3891f0b82 0x167c48a85a51216 0x271471a442184da)))))) (q (q (q (q (q (w 0x15b458f84028fdb 0x214632c89c89027 0x9b444786410841 0x250c7768ee28843) (w 0xf841e584030e86 0x166c48a842111e2 0x11bc13685a11216 0x16ec48f85bd0c4e)) (q (w 0xa8445342298452 0x3aa4419863d09b2 0x8a421084b70b36 0x9b448f85a11216) (w 0x18f418a88a68543 0x8a415088ff09aa 0x1684485859b122a 0x9b4320826d123e))) (q (q (w 0xa8665a83b48453 0xc561c981131105 0x19842ddcad31595 0x19065208a9e8b7b) (w 0x8a4485869b1dc5 0x1ea471a42298842 0x2a7c32087f30c66 0x8a2210c3e10bba)) (q (w 0x82419542298c76 0x20ce1c989808c83 0xeb2447ce5f0fc1 0xfda44dceb31372) (w 0x192411448a780a2 0xf2c258422984da 0x22f6085814684db 0x23c62b88d110ad9)))) (q (q (q (w 0x19b247fc31d0655 0x27aa485c50f0bd2 0x35c248ac0ef0796 0xf2c276491f8b9a) (w 0x129c28884ba924f 0x32c732494187c2 0x1a843d84973803e 0x260656d85808f63)) (q (w 0x9aa4ddc6a3195d 0x121a4e2c20505ee 0xf4c2b844878d5a 0x11dc2a446ad8416) (w 0x28c61c7865e9433 0x1a7258fc0710819 0x185a591c7010466 0xc041d64b5d8602))) (q (q (w 0x43408886a4974f 0x315e32d86629857 0x2d7a65ac35906a5 0x195c54f4ce180aa) (w 0x344646883f699e7 0x183a6a8c2fd0759 0xeba6aec615055a 0xec7624d7183b6)) (q (w 0x183a01dc113007a 0xe3c3824d8f8b8e 0x397e63a8dbd872a 0x257a114c2291245) (w 0x128457a49239782 0x275603a89d49783 0x2a7c750c62d0afd 0xd7c4b84ea98bba))))) (q (q (q (q (w 0x3b1603f8ec69d73 0x299a763c1170d39 0x15fa768c3ad04be 0x329a76cc2cd05aa) (w 0x43644ca7825e 0xf2c4cc40019bde 0x7744c746c99596 0x266607a869c931f)) (q (w 0x3b8e22984490c29 0x30ac35283e9097d 0x13c17182589dd7 0x79463883a30392) (w 0x2104638885685c7 0xb8e29582e29de3 0x144c25d844f19c9 0x3bd6250826c9de7))) (q (q (w 0x1a0277bc52b1a5d 0x104a77cc3a30d12 0x90a77dc6a5124e 0x3bf6133826b058e) (w 0x99a77fc05f0291 0x183c48e4f018086 0x12fc1fe81489e07 0x22b21fec4a10962)) (q (w 0xb341d64f059336 0x3c2610483329e0f 0x144c32b8bc10825 0x8341994f0b8a22) (w 0x3c3e12f8c029e1b 0x39f61e683dd1cf9 0x3c467548c071a99 0x9aa789c2530b21)))) (q (q (q (w 0x1f3a78ac019003e 0x3bf278bc5b90b6e 0x113c3074efd8dd6 0x80c1994f19888e) (w 0x12cc07a8a9c9e37 0x3c7632e8412953b 0x16208cc4b30231 0x17cc2c54f1f8136)) (q (w 0x462791c5951e43 0x3c9602081198196 0x1f3a793c57b0c1d 0x9621bcc34106f2) (w 0xf8c73e404f809e 0x11ac3414e7d878e 0xf47804f298392 0xfc01c82669e03))) (q (q (w 0xd42780cf01097e 0xf1c2564f2b83fe 0x3a8e2f98ea29e5b 0x3cbe1f180630811) (w 0x30f2798c2350b05 0x11242014c3d822a 0xa9611482a49e67 0xaf21c2c2290709)) (q (w 0x8a455042bd8452 0x309e1148c269543 0x30a24f3c22913cd 0x8a460a4c298452) (w 0x261148008982b 0x4a007c229001d 0x8a45c440138452 0x339e1148ce69713))))))) (q (q (q (q (q (q (w 0x39826d7c2291b5d 0x8a41734e618452 0x8a61148e9485cf 0xde274ac3210f9d) (w 0x196c74a43798642 0x3cd600487969d2b 0x2b2a79bc3910e09 0x4c3c04f39933a)) (q (w 0xe946144f3b8012 0x11347994f3d8cfe 0x3cfe4bf8e3a9e67 0x4c79ac00f1e69) (w 0x3d0e3028e709e83 0x168c10d85d30aed 0x13a4643877a9e8b 0x104428b4c878c5a))) (q (q (w 0x1f1c308440f881e 0x2400987548823 0x33be6778c289e8f 0xa92279c3a509e5) (w 0x3bc4114f49874a 0x32046e14f4b912e 0x3d3604580349b87 0xeb27a7c6310655)) (q (w 0x3d461958e710552 0x3d4e41580ef113d 0x3d56256856515bd 0x1ff27a7cf4f0cc9) (w 0xea430b4f5783ae 0x1bbc71d81f69eb3 0xd0c1a286a30722 0x45c1f184be9eb7)))) (q (q (q (w 0x3d7e2b085709ebb 0x17ea7b0c2eb0391 0x3bc45445fb874a 0x3cc4104f63906a) (w 0x156a7b2cacf1036 0x3bc4164f6783ca 0xe947224f699142 0x3dae2ed86809c8b)) (q (w 0x21227b6c5fb1851 0x1ff27b7c1e103d2 0x5aa7b8c1e103ce 0x7846f94f738102) (w 0x78441e4f75824e 0x15ce2e085729eef 0xe844f3838508a9 0x279e084899a88ab))) (q (q (w 0x2f27bcc1e51ec9 0x37f43f74f7b813e 0x4ac4e74f7d87b6 0x3e407f8794939f) (w 0xc2418782a49eff 0x3e0e37182129f03 0x3e161cf83990549 0x1627c3c4630cf5)) (q (w 0xb9a123c2470146 0xb2c1d84f8982e6 0x3e2e2cc858a8597 0x37ea7c6c20d0655) (w 0x3bc54e4f8f8bb6 0x3e4e04980349f23 0x3e560f781f30ff9 0x17bc71f839114cd))))) (q (q (q (q (w 0x17cc18786229c7f 0x3c7a34f978b3a 0x3cee0078f3a9e8f 0x58269fcd3f0f31) (w 0x3e227ccc079024a 0xf3474b4f89823e 0xe147c28d0c9d2f 0x1e52686c9350446)) (q (w 0x1a927cdc131026e 0x1e427cec0df01da 0xee474b4f9f8262 0x17962f2866e8773) (w 0xa227d0c0111f11 0x39a27d1c24f0b32 0x2b7a734cdfd1752 0x3dbc0b04fa59efa))) (q (q (w 0xeb27d3c0d901e6 0x2adc6de866f0c1a 0x156a306c6570cc6 0x2bb41524fa98912) (w 0x31ac1d64fab9f0a 0x38c07a8e6498d7 0xf845d884ba9f5b 0x2f0e5e187769f5f)) (q (w 0x3ec603f8b8711c5 0x18fc60e85bb121d 0x3ed626d8fb39156 0x3ed446ac12711a9) (w 0x217431e88789f6f 0x240c31e889e9f73 0x238a7decfb71f77 0xd4a7dfc1370262)))) (q (q (q (w 0xce410b8fc19f0a 0x18f47df8c11070a 0x26b47aa4fc39a1a 0x307471887e51142) (w 0x24ec0488199056a 0x1e5c1a88f85035e 0x3062718c1370262 0x22847aace3b1326)) (q (w 0x3f1e4518fc58c76 0x424718822d049a 0x22ac0f28fb90942 0x102478587429c63) (w 0x4440a18c2b1d2e 0x144425083e11f8e 0x37c44c88ab0a26 0xd5411688a301da))) (q (q (w 0x3ef44108e3111a2 0x7947e184a10a1a 0x50e06c8fb90a0a 0x38662cf8e190b21) (w 0x20da7e3c7430811 0x18f47e4c85501d2 0x14347de81431eca 0x14347dd84a101b2)) (q (w 0x22b4343875c8287 0x3ee40f28fc31156 0xa9406a83829f7b 0xce449a821711c6) (w 0xd44122824b070a 0xe0e4968455196a 0x1fbc4be89931c75 0x2e7c2c844559146)))))) (q (q (q (q (q (w 0x38ea4c9c59f1c32 0x373e2e085611b9e 0x3f2e0f784db02c9 0x3f121c1c63d0705) (w 0x3f1645188ab0942 0x3f362bb84410069 0x424116824d1f89 0x22b41d18f0506a2)) (q (w 0x3f227e2cfb90706 0x3f3e31e892d1406 0x3f3c45689711ec9 0x50e06c81431f8a) (w 0x6da7e1c1e51f85 0x13e45fe8353070a 0x3efc294851f0fa6 0x3ee40f28d0d1f86))) (q (q (w 0x76c6f98836836f 0x34347df8c37039a 0x3ee425b81b71206 0x59a0dbc14301b2) (w 0xf2c7d7805b1f6a 0x128409388d11232 0x2682686c63f121e 0x240c0e68d351e4a)) (q (w 0x3c40938d0d0d86 0x6dc42a8fc901d2 0x50c19d84a1096e 0x3a4a0dbc63d01b2) (w 0x3bec45046c38716 0x12ec0888f7d07ba 0x26745e08a3d1272 0x1b0c49b87f10fe6)))) (q (q (q (w 0x3f2c41080df01da 0x36425086571c62 0x6dc45588990286 0x34363f787488d87) (w 0xf6c686859f0fb1 0x3e945224d0d8e92 0x200c02d81dd1492 0x29160f08dd702c2)) (q (w 0x22ac3618d0d113d 0x12847db46c3836e 0x12b2524cf6501b2 0x1e2454d899d1f4a) (w 0x292444f81a303aa 0x12840db86c3107e 0x3641c18fce8347 0x3642958fbc836f))) (q (q (w 0x2bfc5224383915a 0x227c06c81271bae 0x42478246c38706 0x150c3c3894d1272) (w 0x227c361882103b6 0x50c0d181b70706 0x170445443839f72 0x228432a85a70bb2)) (q (w 0x22ac31d868709b6 0x3a7c7d146c39eca 0x37f410d85fd16be 0x24bc56f88a31ade) (w 0x30544ce894d095a 0x150c09387890f0e 0x3d94361889f03aa 0x22ac4568383107e))))) (q (q (q (q (w 0x12dc0a181a3036e 0x1f820a1cfb90942 0x2a620d1cacb15a6 0x12845cc41b783b6) (w 0x313a361c1430707 0x1a0a522c3cb00da 0x1d7c28289f719be 0x18fc48784af16aa)) (q (w 0xd44116824d1232 0x266c25081090746 0x1b0e0a186c3125a 0x17747598aa50b05) (w 0x1b0e31e86c29493 0x71a54dc5611755 0x2440cc4b5585d6 0x1a1461688a299bf))) (q (q (w 0x18b42e088a910b6 0x27c43f486650cd2 0x18ec45084af133a 0x22ac1c188ad0942) (w 0x2d3e4ce8b4e985b 0x50e36181431859 0x2a7c3368d9f1145 0xd841ac88aa8d87)) (q (w 0x38ea0a1c143153f 0x1b440b41938326 0x34362dd8c1c985b 0x29e42588f5d1f39) (w 0x1c7c392899d1e16 0x8043574d9f8942 0x38c62508d0c9bfb 0x3bee08f812511c5)))) (q (q (q (w 0x33fe2868cff1271 0x5822fbc5f70b19 0x3c160808f991f62 0x1224785c4f70fa5) (w 0x3c962ae85591c9e 0x16a27bec2751251 0x8b477382830612 0xe1472289191eaa)) (q (w 0x3bec10e893500fe 0x16a6084856510f2 0x1f4a773c6891e49 0x3df27d1c48b0922) (w 0x3df60f2852b1dce 0x128429585a909c2 0xa927d2c92d096e 0x38c47d24da99b52))) (q (q (w 0x3c160f78f049f4b 0x12dc27084a11ef9 0x2572782c92d1e0a 0x12842588b3b9676) (w 0x114c6918d889efb 0x348e3bd844d0892 0x3c167188fa51e09 0x76c67cccf90a91)) (q (w 0x141408485a9106e 0x128408484bf1272 0x2c4c3c4876d0d9e 0x33e46c445a98796) (w 0x385267cc11303b6 0x33e473a8e1583ba 0x1b3c3b687890b52 0x128426e83cb1626)))))))) (q (q (q (q (q (q (q (w 0x240c0c084b71182 0x35ce6b98d888b53 0x16a273ac0fd170d 0x38c449681431e0a) (w 0xf846438a888b53 0x19943448c391232 0x1db43d387e91252 0x2c4c4f885c10b96)) (q (w 0x12841e58acb0bb2 0x3c16496852b0a7a 0x20dc25781cf1675 0x2cee42a84a11f92) (w 0x38c40a180891e09 0xe4416589189e0b 0x141c23789c91712 0x345c2a48c650a0a))) (q (q (w 0x1e243d387e91d02 0x172c49487310e86 0x2c4c4f885bf0b9a 0xf2c56585d91c66) (w 0xb2e0ea88790942 0x240a5c4c23b1391 0x24b442a8f050596 0x23042d480891c62)) (q (w 0x14a43e942cb8286 0x2d3e5a78aca8b53 0x2b2a782c5310fa5 0xff279fc4a11e7e) (w 0x267436a8fa594f2 0x24627d8c71f0e4a 0x1db471d4fb587c2 0x3ef631f890e9f6f)))) (q (q (q (w 0x3e640b0807f11c5 0xb2e1658fbc9f87 0x3a5a7dec2db0391 0x47c3c04fc5822a) (w 0x16ee2dd86649f9f 0x25ee03c812512f5 0x169c7e8c68b0ca9 0x2c3e58787e09fa7)) (q (w 0x2c3a6d4c3851b51 0x1d944f88bdf0fd2 0x2d3a587cacb0b82 0x47c3ab4b4f83aa) (w 0x1f7c4b58eb29fab 0x4041c283389d67 0xb2e31e82ca9faf 0x3f127ecc69d1d21))) (q (q (w 0x24c471d84030a0e 0x12847ae83e1125e 0x3f6e39c87cc9f8b 0x1e847eec9f11595) (w 0x12842b085711fbf 0x176c2c64fe18796 0x3f960f4816a9fc7 0xa227f3c7c11bf5)) (q (w 0x17044094fe9845a 0x20ac2b083e108fe 0x2ba27f5c82f106a 0xf8471b84030bb6) (w 0x1da431a87da95d3 0x3a40e78f7c8fb7 0xee01d814a9efb 0x33fa7f6c173038d))))) (q (q (q (q (w 0x171c75b4fef8226 0x5ac0f988029d6f 0x204c02d80d90906 0x1fbc2b08bab1afa) (w 0x2b7c45084a11146 0x22b27f8c8ab09b6 0x167c32a86871a1a 0x3f4c45485c11fe2)) (q (w 0x22ac250889f09b6 0x11fc7e24ff19142 0x169c2cf88a91146 0x383c4544fc59156) (w 0x96c6ac885b0bb6 0xa2414682ef05b2 0x228c42d88a89fe7 0x1abe4558fe10d5e))) (q (q (w 0x8b41278c191145 0x389a7f0c2891fe6 0x2bfe02d808115fe 0x22ac35782011fc1) (w 0x1f1c4fb8ead115a 0x25343b287471f8a 0x225c2508acb0ebe 0x208457f81430112)) (q (w 0x22844108ff10596 0x373c45146af8596 0x2bfe2d3859f1152 0xe4c18a8d9f068d) (w 0xa241168d9f8226 0xa2c16f8ed49b9f 0x79470c85910b1a 0xc5441f822d0a0a)))) (q (q (q (w 0x22425b8f7d1b3e 0x8aa16fc897115a 0xace1598e190006 0x8043b582df1145) (w 0x2b7c45080891b9e 0xb7e44b88ad0226 0x38626e7cf3f1145 0x367c1168dcf140e)) (q (w 0x44c57f8089096e 0x12844558143112e 0x1fbc5d88e3a9b3f 0x367c16f4bb19146) (w 0x1abc0898aff115a 0x228456f8143112e 0xb7e25082cb1156 0x3d546cfc2011fd1))) (q (q (w 0x348a7aac4a10ed6 0x267463d8da5124e 0x44c25087c30f82 0x37f41464d238b82) (w 0x8b4691861105de 0xacc1454da58b82 0x2246d242b38512 0x50c44b811315fe)) (q (w 0xacc16584a11156 0x216c68a88a90bb6 0x2bfc25b8f551146 0x50c44b86af0226) (w 0x19ac25088a115be 0xb2c455889f05be 0x13dc27c80129b4b 0x11bc3cb84fd1bfb)))))) (q (q (q (q (q (w 0x200c30781f100fa 0x3df45228d23107e 0x19ac0a188970112 0xb2c455889f0d0e) (w 0x176c70c822d0b82 0x34545038d251152 0x369402d8bb110b6 0x2bfc25b82df0d0e)) (q (w 0x50c44b86af0226 0x128445588a115be 0x33e216fc2cb113e 0x267436b894d0f12) (w 0x2b2c27ec7690ebe 0x128445086af05be 0x18ec1658143112e 0x12b2165c2cb1156))) (q (q (w 0x38c448742df9792 0x3c92357c2cb06ce 0x12dc270852b03ca 0x2cec49689030d12) (w 0x128413a4aff86ce 0x2bfc5d8c9291677 0x230412e898d0d5e 0xb2c1b3890f0286)) (q (w 0x2b2c4bf8f5c8d5f 0x1f6c2b8497f8942 0x25fc34e47db895a 0x2d5c07680df1d22) (w 0x76c08984a11a6a 0x18b43f4866095ff 0xf4425682df13e2 0x22457f43d18b96)))) (q (q (q (w 0x1abc1e881431182 0x26341b38837121e 0x1abe250825d0596 0xc0c57fcb2f0295) (w 0x180c3414b2f80da 0x1abe31f86ae9793 0x1f6c0fb828f0421 0x2f7c37386ef068e)) (q (w 0x1da43b286a30e4e 0xf2c79f8acb12fe 0x37c07681f78942 0x263441081130112) (w 0xb2c0a1889704ba 0x1a40fb46ef8d5e 0x1c9c36b8c3f0292 0x128437784af0ed2))) (q (q (w 0x263441081130112 0xb2c0a1889704ba 0x2dba0fbc6af1142 0x12841e58455161e) (w 0x1a1c29586810bb6 0x7dc1c58393115a 0x263441081131142 0x22ac0a1889704ba)) (q (w 0x7de357889f0596 0x7da22ac1d7165d 0x7de35788ab0c76 0x128427e8acb15a1) (w 0xb2c4c6882103ee 0x22ac0a1889704ba 0x136c7e941438d5e 0x2ba42df82de83ef))))) (q (q (q (q (w 0x1d7c4fb83cb0ac2 0x128456587650e8e 0x13f661c89188597 0x3c12357c4f91e15) (w 0xf2c16f46ef8a72 0x13dc6fe8f3485bf 0x1db44ce8ce88fb7 0xf2c2508e3b0ed6)) (q (w 0xca42b8476b8ac2 0x26744a1874d0962 0x2cbe25085ba961f 0x1c7c5b7c99d0959) (w 0x33a618d83930686 0xf744e68a3f1511 0x38c44964a3f8a26 0x33a267cc90f0d12))) (q (q (w 0xe546354ce98942 0x3c3410787d118d7 0x1fc43b4871b0666 0x348e25889eb0e62) (w 0x37526d2cefb02d1 0x1f8c258881701b2 0x26b425081ef0796 0x37563f387c70fca)) (q (w 0x20da782c46f0c2d 0x33e45d84f0b95ce 0x47c3ad4cf9921e 0x3cd626d8fcb1a9e) (w 0x3e43ad80791a8d 0x3dbc4298d951e6a 0x2cec26d853d16fa 0x2cec4954d478286)))) (q (q (q (w 0x5226a3cd470cae 0x1b3c79ac11100c2 0x12841e589151a46 0x24ac41a86571a47) (w 0x1a1c1938f6311ba 0x351c59d81430d16 0x3a626a3c68b0d0e 0x22fc1c98949132a)) (q (w 0xdac59d892b106a 0x1a1c0a18d4706c2 0xf8462949958d16 0x26564ca8cf89a8f) (w 0x3f2c6a781210ead 0x212c26d81ef1b2a 0xc9c06c80f31ed2 0x3d8e09b8e189eab))) (q (q (w 0x20b24c9c24d1325 0x3d541c14f7d95ce 0x3d560a186871222 0x3f527e2cae70285) (w 0x3f2c7cc84db1b2a 0x3f860f280d91ed2 0x25ac39887eb1b35 0xcb438889d70e36)) (q (w 0xe4c5be884b1fc2 0xc9c7aa88b70636 0x195c0a1868b121a 0x3a626cdc6871222) (w 0x20b41c981131f62 0xd841b588b71ed2 0xc9c4ca89111b36 0x265667c86870286))))))) (q (q (q (q (q (q (w 0x33e643c8f891f85 0x273c71c821b1f09 0x33e407c80ff11c6 0x153c2a58879024e) (w 0x3e446a4cf983de 0x21540f78cf91cf2 0x33e62d186570df2 0x1a3467c8fc5106d)) (q (w 0x33e64ca81430cd6 0x366e2508a811c75 0x2d7a71ccd4b1d2d 0xbac3414e798bfa) (w 0x25c47854e978392 0x33e60a18cf9125a 0x50c67c835f1e15 0x3d560b988e299f3))) (q (q (w 0x29e43a88e3b0e51 0xf1c28985110e9a 0x33a4441871f0e4a 0x195c18d84a10686) (w 0x152c7c447298726 0x21e40b28fc30a9e 0x364528454b83ca 0x44c41b854b1107)) (q (w 0x215447087290212 0x1db2674c31b1606 0x12840c94b6f96de 0x8f43d58e388327) (w 0x2d243b8862d0cb2 0xf8471d8d9b0326 0x64e071831b0942 0x1c7c6cdc9d71e85)))) (q (q (q (w 0x8b45a4834507c6 0x64c48c85990512 0x159412e84a101c6 0x8840a1831b11c2) (w 0x3bc41b8efb00fe 0x38e6084814314a2 0x364077854b106d 0x1a244948e3914a2)) (q (w 0x2c0c42a8ce9125a 0x152e0a185650636 0xf7428b869d0ef9 0x128425f89391eba) (w 0x31941c881f499d3 0x255430283430656 0x1dd43b687270e36 0x13a46d14fe98636))) (q (q (w 0x12fc49c8ce91d1a 0x5c07184e99fd2 0x42477d872914a2 0xc6c470853d0942) (w 0x1c6c7a84ce98286 0x4544358da38e72 0xc6c1c98729022e 0x38c07a84e88e53)) (q (w 0x1ca418d84a114a2 0x9740a1856511c2 0x162c3e18e1a89d3 0x2c4c2e384790b32) (w 0xf8473e84131232 0x386e47083db07ba 0x37ec73889910f89 0x26c1528817054e))))) (q (q (q (q (w 0x238412e8059048e 0xf547c9424790f2 0xfcc12388e31d1b 0xa0413d82790b32) (w 0x368c3d742798aca 0x8b476685830716 0x97448c83f3048e 0x3b2a123c07911c2)) (q (w 0x93c2c685910cee 0x3a32123c565048e 0x91c471807f0442 0x5d40bb87d304f2) (w 0x111435782e71f12 0x21e429e851708a6 0x1a24494852b03ca 0x1c6c7a14247925a))) (q (q (w 0x2a2213cc7750eda 0x36425b8e1b048e 0x9e45288dd90f0a 0x24a42748117022a) (w 0x33a4394892d0d12 0x14f458188550a96 0x50c2b288e10636 0x120c0ef424784ba)) (q (w 0x172417e8cd70c2e 0x1f9c38d87c71ce2 0x91c32c86650fd6 0x294407a869d0dbe) (w 0x24a42748117022a 0x4fc394892d0d12 0xc9c12e854b06e2 0x2c0c47085650a7a)))) (q (q (q (w 0x91e0a188c10636 0x253436a89f107f9 0x9e64a487110e32 0x91e4ca8cf9048d) (w 0x3a4a13dc24d1c31 0x44c13c42819f0a 0x26521b8c0ef04f3 0x3f3a123c2470c76)) (q (w 0x3a0420943fd824a 0x2c4c32c8dd90e86 0xf441e585bb12fe 0x15ac334454b8942) (w 0x275c4aa8b130656 0x10c7ec497f8636 0x1db41a284bf1272 0x38c07a897f0e3e))) (q (q (w 0x49c460831b14a2 0x20dc47084a10212 0x306448c497f95ce 0x1e9c4cb822d049a) (w 0xd7c4cac3cb1626 0x152c5284ce9921e 0x25fc67488c119f3 0x2384250890f07a2)) (q (w 0x50c57388370d1e 0x3ed24bfc2471206 0x3fa425f83db1e42 0x230452880e301ea) (w 0x23842508109024e 0x168c2b28ae7106e 0x16c3a18c1e99d3 0x86c1e2828d1626)))))) (q (q (q (q (q (w 0x305448c830f1e8a 0x168c43c835f1162 0x12041f0816e9163 0x3a8c40b891903ba) (w 0x58c02d82770102 0x12dc26e81e11be6 0x36442a8c1f9206 0x230418d8a511606)) (q (w 0x20dc4bf8ce91162 0x50c349868f15ce 0x288449c497f848e 0x2be41464a21983a) (w 0x394c1a182ef0e3e 0x1e5418d839300fe 0x230a57cc8b5120a 0x2442674c8b71a1a))) (q (q (w 0x33a47568a510a96 0x14345104ce98942 0x47c6748af89443 0x169c3428127024a) (w 0x4fc259836b0286 0x2cec4804af98212 0x33e445f4e5391f2 0x2cec09f84b30286)) (q (w 0x1f0c71f8d8e9d1b 0x366c3df84130e3e 0xf8c283847f1bb2 0x12fc49c844d07c2) (w 0x294400b80e31fd2 0x2434092831b1faa 0x12cc12e8e8d116e 0x12840a18109027e)))) (q (q (q (w 0x19ac0938e531b1f 0x25fc1238af90d22 0x195c3b588fa95f3 0xdac47c890511a2) (w 0x234479f891a8ed7 0xdac3b58a211222 0x23e468689048ed7 0xb4460c4e3f8942)) (q (w 0x3a0448d89c91c6a 0x17343a187a711a2 0x195c32c865b1626 0x16ec1e585d90c5a) (w 0x2b621e8c4a107a2 0x307402087e5153a 0xf4256cc4a10e92 0x24441b5813f0966))) (q (q (w 0xcec3b58e3f15b2 0x50a1e8c13f0286 0x38fc09f84b319d2 0x2be44bf824707a2) (w 0x1dae1b5899a87a3 0x2e82749c7431611 0x203c24081dd0606 0x243452880d91bae)) (q (w 0x3a361b581431d1a 0xf44342876b1ca6 0xf464bf824715f2 0x91c3b5cae71055) (w 0x2882123c3d10286 0x9d441a4ad995b2 0xcec56c88390d0a 0x2be60a18ae70942))))) (q (q (q (q (w 0x12cc57c8cf91045 0x2b9c416814315ce 0x25fc0a183d1048e 0xf465cf83c2848f) (w 0x2a7257cc4a11ab5 0x27dc25884bf1902 0x1d0c3a0899d129a 0xf2c23f83e11612)) (q (w 0x36da54ec5610942 0xc6c584c77713b6 0x3b2e0f08ec49ab7 0x91e4bf863b048d) (w 0xa244bfc2d904b5 0x171c7934ecd851a 0x1f0c5d68413068a 0xfa46cd8dd90e3e))) (q (q (w 0x50c071831b04ba 0xfc6d187f89e4f 0x1c7467f8393144e 0x3d0e52880e30636) (w 0x12fc49c85071e4d 0x3d407184a11fd2 0x392c285814314a2 0x1fac1d48da29c97)) (q (w 0x3a442e386690c2e 0x1e243e185490a82 0x392c08b8d9b0d3a 0x3d4071831b04ba) (w 0x392e23f814314a2 0x24ba3d8c7b10b9d 0x1c3a5b6c47f16da 0x10841f0892f0c5a)))) (q (q (q (w 0x243c6ba89188e1f 0xa0c2d1859d0402 0x92c1cc8f810516 0x3e9c07c88e3139e) (w 0x7bc762887902c2 0x2a821ccc35f1206 0xf042a6895b1e8a 0x7bc7278f891382)) (q (w 0x2e1a793c17301f2 0xe6403c88e301f2 0xd7c48181ef1d8a 0x21546ea87e08733) (w 0x195c1af81270df2 0x205c3e38dfa9bab 0x17744af830d0fea 0x39a410d89190506))) (q (q (w 0x92c1c58f85073e 0x58407c88e3139e 0xd7c762866b10f2 0x300448c49cf9252) (w 0x20440b830311a2 0x375448789cf00b6 0x21540f783991252 0x240c25081270df2)) (q (w 0xe660a1865706be 0x195c25085bb0e51 0x9741cc88c1139f 0x24b21ccc14311c2) (w 0x375641b83991d72 0x309a734cf3f09f9 0x884766828d061e 0x1fc734890f0b46))))))))) (q (q (q (q (q (q (q (q (w 0x21e42958efb024a 0x38e44874e698212 0x91c73489291762 0x23041cc892d1206) (w 0x243c7c589189c73 0x116422e8b3b0326 0x3c94357892914a2 0x55429589fd0ab2)) (q (w 0x24b447082471c72 0x356c42a81ef0732 0x240c25081431182 0x64e41b8dd50212) (w 0x36c2576c39d15d9 0x2b2c48c876507c2 0x3e6402d8f270b3a 0x3647d38fc31bae))) (q (q (w 0x3d1448783cb1b66 0x21e42508ec50782 0x36c648181ef1c9e 0x156c0bb84890fa5) (w 0x7bc727887905ce 0x2f7c64489189baf 0x2b2c4db87650b3a 0x243a71cc5650796)) (q (w 0x189c2df8e390ba6 0x375c357854d0bf2 0x3b9c7c08db102b2 0x17ec57682a50942) (w 0x21e448181ef0a56 0x3b8c2f384569b63 0x386c17a82cf08e6 0xf1c32c87050ea2)))) (q (q (q (w 0x199463286a30d3a 0x1fac07a8dd9095a 0x2b5c38f87c313e2 0x366c38c871b1322) (w 0x13a408a81171ce2 0x36c44948b3b121e 0x17ec57682a5054e 0x2384123825d0a56)) (q (w 0xc6c1cc892d10f2 0x23046ad885503de 0x240c25081431baa 0x24a20c9c193106e) (w 0x1a942cc8f211c36 0x3d7448c83db0a0e 0x3fa471d84bf1272 0x24b4071854b121e))) (q (q (w 0x230400b8ead14a2 0x128408481271df6 0x2b62167c14311c2 0x243a1ccc92d1d5a) (w 0x115e1af89951162 0x3642a58c1f121d 0x23046ad8a5110aa 0x50c47084a108ae)) (q (w 0x266a22bc2cf0a7a 0x152e41b84e986be 0x16442c684631d3d 0x16640b18df304ee) (w 0x294448c80d903c2 0x21542a588c11c96 0x11fc13a89e5121e 0xb3c1cc84571252))))) (q (q (q (q (w 0x238425084b709ba 0x64c29e88370286 0x9de1cf83568327 0x64e0a18ae70325) (w 0xb3e257899f0a81 0x20e21ccc24d1ec5 0x3f14250882d1a1a 0x18ec1b08fd309b6)) (q (w 0x273c41144578326 0x152e044814304ba 0x22da0fbc36b03ed 0x348c39485e78c76) (w 0x3bc32b808904ba 0x7dc2a581430326 0x230a2a5c4570326 0x115c2a5883906e2))) (q (q (w 0x115e0c981f70286 0x3640ce82c10335 0x13dc0bb8db319de 0x26dc4168de50796) (w 0xb062958e4f103a 0x12fc41783db1e41 0xac40fa454b9c76 0xcac333838d0722)) (q (w 0x1c6c4aa8343184a 0x152c3ba876d0e4e 0x38c2b2831b0942 0xac681466781ea) (w 0x174c1e08f970006 0x30a47c08f450436 0x365a394c5fb15da 0x1ca4084854b0cce)))) (q (q (q (w 0x207404485a70582 0x356c40d8e4f0636 0x12840a1861f1046 0x14ac123819303ee) (w 0x3e5c61342c188ae 0x35f42df8ae91172 0x36cc3a187a70c6a 0x128445b8af3122a)) (q (w 0x169c31d885f01de 0x64c13c861f0a56 0xb040a180ef048e 0xb2c417427988ae) (w 0x91c31d885b105a 0x115c0c981f70b4e 0x152e56087688583 0x2104402877700da))) (q (q (w 0x7ac07784a106e2 0xb040e6861f03ca 0x91c0a1827908ae 0xb061b0899284f3) (w 0x214c79f81091f95 0x2cec07980d9122e 0x115c7f0884a88af 0x50c079836b064e)) (q (w 0x18ec32a859f14a2 0x64c123836b09b6 0x18ec41644578286 0x64c394cb3b0ccf) (w 0x3f1413c8457106a 0x9ec50382b284f3 0x9ee2cf8361049a 0x9ea159c52b1bc5)))))) (q (q (q (q (q (w 0xb2c48d427b8c76 0xe8c1a442cb9c62 0x2aa413d82cb08af 0x50c1b08327096e) (w 0xb2e0c982470b4e 0x20b456c84571221 0xcec0a182cb11f2 0x351a165c1930c76)) (q (w 0x2b6447d89010c8a 0x24ac54e891a9163 0x245a458c8b1120a 0x424274499184ea) (w 0x3fac45889911e7e 0xcec0a184a10796 0x50c19384b704f6 0x244213dc2cb0326))) (q (q (w 0x23e44168ad912e2 0xd8419d814304f6 0x3f1413c81930c76 0x2c3c4fb8c8684f7) (w 0x3ebc3a18741081e 0x3e9c3c2805b0812 0x273c08b8db31bb2 0xf8418d85610212)) (q (w 0x23ec1b583cb1e7e 0x974250882b116a 0x2ba2165c1430112 0x33e445f88b90b4e) (w 0x2c4c2df87430f4e 0x12841e582750bb2 0x50c0448193048e 0x103e6c78e8c848f)))) (q (q (q (w 0x91e0c982470595 0x159471f885b1ca5 0x33e442d88be8597 0x224250827519d2) (w 0x91c16585650286 0x18ec47c42478326 0x13a67f48e3a8597 0x4247628b870ead)) (q (w 0x212c0f08f9909d2 0x64c1b5863b120e 0x36425080891ab6 0x50c52880f501c6) (w 0x64c12385e70cce 0x33a442d840e89d3 0x179c7a186670c76 0x91c165808909d2))) (q (q (w 0x2b9c12e81430326 0x64e13d82790286 0x22e4123c85b1185 0x7f40ff828484f3) (w 0x103e4b8892c84f7 0x2d22274c6b30759 0x39921f4c23d07d2 0x3cda2f3c38d0722)) (q (w 0x3e141ab48b1871a 0x264e1b088d09323 0x30024cac4db0ab9 0x177438749cf8606) (w 0x281e07988568e1f 0x12f254ec0030781 0x45c1f44a7b94f6 0x8cc1f18b4887d3))))) (q (q (q (q (w 0x2b660288b5e9583 0x1804233846b14d9 0x18060378bea88cf 0x241a574c48117dd) (w 0xde2587c59b0b42 0x385c172437992a2 0x2fbe31a89e297d7 0xa92600c5db1ab1)) (q (w 0x8cc53d40a38146 0x14c2c84c1f822e 0x309e3c48540984b 0x1c8c5a187ab1b75) (w 0x25ac7544c878412 0xc4c3154ce993ee 0xc2c5434cf988de 0x5dc04a87d2950f))) (q (q (w 0x3ac2681c19d0342 0x2602643c393190e 0x260631a831f063a 0x19c4336838f172d) (w 0x2e561048b949a1b 0x3d22691cf850691 0x3e140e4439d873a 0x2efe5df8d7e9a8f)) (q (w 0x35f61b1812702d1 0x3c025c9c3631725 0xeb26bfc6f50eda 0x2e4c45a4d8f8e62) (w 0x366e2988f469b2f 0x52a208c5dd0821 0x7bc2af4db180be 0x94413b4db389b6)))) (q (q (q (w 0x1c40e789d084ef 0x30c43f6891293a3 0x2bba3f6c5b50b6e 0x178c5dc4aef80c6) (w 0x234a228c47308a2 0x178e00c8f151576 0x2d42469c5df1d75 0x2aee1d181271ec2)) (q (w 0xcaa4d3c9a70769 0x3fc5964bb98406 0xe4c4d4832c965b 0x1d44714c318636) (w 0x2b0608b8ac09bab 0xff26ebc52d09a5 0x1a2471143fd824e 0x385e0f58ef69bc7))) (q (q (w 0x3da1dec3bd1195 0x12cc74740f78966 0x386e1dd8e7c9197 0x3ada233c5fd08cd) (w 0x16d44694e238b66 0xcf632b833c91a7 0x1a7a173c1e105cd 0x129c73b469f81e6)) (q (w 0x36ee1048dba9c73 0x2a5a33cc1e30cf1 0x3e47d04a979916 0x19e603a86789917) (w 0x5aa71fc4a119b1 0x22940a14e4b83da 0x39de49281929cd3 0x39f61b583611045))))))) (q (q (q (q (q (q (w 0x532746c8310325 0x3872036c1d700da 0x3a3e7468e1d86d6 0x36ee4fb8b431b75) (w 0x3eaa2d4c51f0b51 0x71a5fbcf8517ee 0x318c2c04e9f813e 0x17be69585ee9d53)) (q (w 0x2722695c1770389 0x18d45a4465d8cba 0x2bfa6b9c1131ae6 0x1bd2035c06b03ae) (w 0x7742424aff8f92 0x14e41d28bc8890b 0x3ade03d81629793 0x3ae640f80e91079))) (q (q (w 0x210275dc48b0ab5 0x281c4564ec581e6 0x3bde079884c9dcf 0x16a2780cfbd14d9) (w 0x3c562af8559091e 0x1dc439387ab06ed 0x1adc01d43778eea 0x1c0201dc951129a)) (q (w 0x34743374f21854e 0x64c2dc85b50b6e 0xd7c60a45b78726 0x3c961488e709a3b) (w 0x379a793c1ef020d 0x83c3e84f378212 0x2722786cf0d0666 0x24cc0a34f4385e2)))) (q (q (q (w 0x1c423f8cc69267 0x3d160ff8354998f 0x3f0265fccbf04d1 0x398405f4f499e8a) (w 0x7220d6c177035a 0x3d862948e618142 0x2840e4845b0189 0x3a1c15f822a9ec7)) (q (w 0xb6c152422b850a 0x3e061e187d8857f 0x6b604581e50359 0x1a8a7c4c47f16b9) (w 0x113c6504f8b80c2 0x1ffe26081fb0ffe 0x36c2650c6991df9 0xb5449f4db18222))) (q (q (w 0x1ffe3ff81fb097a 0x7d6104820303e9 0x1ffa49fc3010da1 0x7d23ffc94d12d6) (w 0x7d619d80890636 0x151a49fc071127d 0x1d2c3c98af10972 0x76c180893f1896)) (q (w 0xac05f493f88fe 0x12a47644c4b805e 0x178e01085e29d93 0x269e23f8301134d) (w 0x3bf618083031001 0x31627c9c09b017d 0x1c1c6554c59822e 0x26a64d486409957))))) (q (q (q (q (w 0x7227cbc31b0c81 0x27c7b181c10a76 0x8b40848e068a77 0x102a703c35106a6) (w 0x18cc7544b299652 0x18dc5a4cb49068a 0x147461c4d739ae6 0x13045ee8c189d53)) (q (w 0x13061f0894d13ee 0x39925eec51d0cfd 0x44c6b94e658642 0x3daa6b9c23507c2) (w 0xc4c1454f638716 0x14602881c89ed7 0x20ba7ccc5270ab9 0xeca7d0c84d03a2))) (q (q (w 0x1bc35842f185e2 0xbc61ca82f08d63 0xc5a185c30b0549 0x18bc3874317856a) (w 0xb5414944218842 0xebc17e88b08527 0x1d40b04faf876a 0x19b416a85ec9f6b)) (q (w 0x17b61d1887e85ab 0x1ef27dec7031f5d 0x340fe81ff1cda 0x3b1a736c011000e) (w 0x38dc4894ec7822a 0x16d47814fc18b6a 0xb443dc4f038b66 0x3f0471b8c190d6a)))) (q (q (q (w 0x3ef623e8fbc8f73 0x1a926c8c1131b21 0x2b3206ec0eb01ba 0xe3c56d40eb87c2) (w 0x1cb62ed872c9f83 0x1d3a7e1c13706ad 0x38b413e474f80d2 0x25ac2c3427d87c2)) (q (w 0x3c922c3c5dd13ee 0x2dc42c64f25863a 0x94c7e14b718b16 0x3a9e1268ea69f87) (w 0x9f27e2c50d0841 0x1c227e7c94d13ee 0x20d2384c3050d42 0x1ff27f0c8391f8a))) (q (q (w 0x21fa7f4c1d503ba 0x5927f5c8950726 0x83c1954ff186c6 0x30f41a181171cc6) (w 0xc6c393871b14ce 0x3fd61e58cca9fe7 0x15347fbc4f109f5 0x31c0d08199086a)) (q (w 0x247423f8f029ff3 0x3fee26c84d09e07 0x278a7fec63b1211 0x8241e58ddd0c6e) (w 0x132c0d8858493c7 0x148c34386550cf6 0x32e445d458589aa 0x22927ffc92511de)))))) (q (q (q (q (q (w 0x24841ae900195ce 0x3ffe4188fff1176 0x34da6c6c12f1b19 0x136449050038a6e) (w 0x22ec4928fff2006 0x14143394fff91de 0x400e1a784cf0716 0x19ca52fc36314bd)) (q (w 0x16d42dc85b3143a 0x4bc5418a5f0716 0x287645d892109b2 0x26ba52fc5f50b15) (w 0x22ec47789210276 0x1a7e1e5869e9507 0x19bc580c38b1601 0x300c55285b50b72))) (q (q (w 0x23441aa8913045a 0x22341ac813b0b6a 0x18fc47789090046 0x4721acc83111fa) (w 0xd648004aa5894a 0x3ffc50e88311506 0x2c8a1acc8bb11de 0x1fac55f4a1d845e)) (q (w 0x30c4388871b12d6 0x2a0e32b831b065a 0x1c9c38d81f50655 0x36d42ab4abf8636) (w 0x10c42e74b238a52 0x30c62d38d428b9f 0x17d42638b9f16bd 0x350e2c6859106aa)))) (q (q (q (w 0x26fc23480470151 0x3e92234c153038a 0x27726dac6d513e2 0xfda7d2c207079a) (w 0x276c1364fff8362 0xe9e17483a6a003 0x3222802c9431911 0x2b6c13450078796)) (q (w 0x402e292855aa013 0x403622c800f07ed 0x32b26e3c5211b8d 0x7425a4cad80e2) (w 0x1e4c36b80ed029a 0xf6200ec789133a 0x170473843d9898e 0x640a3500f8b92))) (q (q (w 0x30fc35290118296 0x1cbc39989510d6e 0x325c6328700a027 0x334e4588cd2a02b) (w 0x51c0a680391909 0x34fc8034c859a26 0x3c3c2b74d138942 0x1fc43f989430f52)) (q (w 0x158467985dd0ee6 0x15c75147738b82 0xf0c26540579e46 0x17cc33787589a7f) (w 0x195c4474f0f8bb6 0x16c699488f8726 0x30066008ce49e47 0x3fee7fd80b706a9))))) (q (q (q (q (w 0x2f8a80bc4db11a9 0x3c9c5dd501989b6 0xd54170825915d6 0xd8c26d81f706a6) (w 0x196c32c8e2295d7 0x3c9e180889a9777 0x1ee280dc6870c3d 0x27dc67d8e3b09ce)) (q (w 0x1b342248943129a 0x251c0a58b290d9e 0x139e1f085610af2 0x1d3a0dbc657036d) (w 0x1eb66e187ad1572 0x38ea4a3c4d51fa5 0x1b344eb894d12f2 0x25e60738bdb0d9e))) (q (q (w 0x2f6e56f8b1f10f9 0x3f4e4f1863304d9 0x4076299852d1e81 0x9ea213c4f7084d) (w 0x20418c427b8b4e 0x3414b82851d9a 0x7f614e81ff03fa 0x1a6c14bc63b10d9)) (q (w 0x37266e48e028633 0x39b617783031cd9 0x1d5a18cc31910e9 0x398a766c755190e) (w 0x398e01f80cb003e 0x2974196825f058e 0x1c9c38d83ad1bce 0x1c7478787f90e72)))) (q (q (q (w 0x1c00883930636 0x21bc32b8863001a 0x1e041b18a0a84bf 0x282e00680070022) (w 0x16442c6825f1751 0x21ec14e81ff10de 0xdac772827a84bf 0x1d6c38e823510b2)) (q (w 0x4a4505825f0536 0x44431863d0f2e 0x285c43d800d000e 0x1e040978a0a84bf) (w 0x9ee00680070022 0x1d6c2d085a71d99 0x3400380110536 0xc643aa429d90c6))) (q (q (w 0x21bc2cd859f0633 0x340038011053a 0x282e31e885c853b 0x285c43d825f053a) (w 0xff47a2425f84f6 0x1c008878106c6 0x3afc3aa427b801a 0x1c00688710326)) (q (w 0xa7612f88670022 0x16442c685f516bd 0x7fc14e886f0b36 0xa5c006887904be) (w 0xa6c13d429790f2 0x21e431e879710c6 0x21d40088007001a 0x14145d7427b852e)))))))) (q (q (q (q (q (q (q (w 0x3ac44a88e04853b 0xc0443c863d0f2e 0x21d400680070022 0x3b1c5a443fd852e) (w 0x9945dc82070e02 0x21c443186f30e22 0xe341c882350636 0xa74340487b87c2)) (q (w 0x25344fb85830bb6 0x388c5f4429d87c2 0x21a423f892f0a0e 0x1a1c2ef862d0c66) (w 0x27dc14e85830b02 0xe341f0887b129a 0xc041fe838b0722 0xa5c43a8863046a))) (q (q (w 0x9ec3ac825f10ce 0x207443c863d0f2e 0xa7600680070022 0x12fc3e1862f1a3d) (w 0xff62e0847f0c2e 0xff443486871b7d 0x306471b833f0bb6 0xe2c1f0894d13ee)) (q (w 0x184432c88d287fb 0x1f043318f8d19f6 0xff43ef87110f32 0x21d4431838d0b82) (w 0x21421fec5610636 0x34147c6866318ae 0x275c4aa847908e6 0x1cbc39884e912a2)))) (q (q (q (w 0x21c443183ad0b82 0x16943ab83fd0636 0x21641b58e6d03fa 0x97c433833b053a) (w 0xa5c43a863d0f2e 0x207413d87590af2 0x21e4003800d0022 0x7f422b878083fb)) (q (w 0x3443c827b0eb2 0x7f640e8011000e 0xc640ff800d1c31 0x1e5c14b81fd10de) (w 0x207443c825f0c7a 0x7f600680070022 0x109a12fc4911bc1 0x260c28a427b89f2))) (q (q (w 0xa761ef8402852f 0x3d400043198896 0x2722000c31b01c6 0x14dc74b43fd889a) (w 0x112e0718998884f 0xfda28ac50519f9 0x10c08e458388b2 0x21466068e0e903b)) (q (w 0x34008800711c5 0x7f45738a0a801b 0x3fd4613400d801a 0x3bc7e9486388fe) (w 0xf1c2e3893c90df 0x21d61c58d7090e3 0x21ee3888dbb0e2d 0x156249ecb411b11))))) (q (q (q (q (w 0x1e748034983886a 0x75c4d849998fca 0x282e09d8bf69363 0x1e0a5a0c4d50995) (w 0x27d25d4c22d0b26 0x238a4fac4d70252 0x341e18baf9682 0x13644714c0d8a4a)) (q (w 0x341e184d1184f 0x39ec0ed8de51412 0x105c20e8423181a 0x3792504c4b7001a) (w 0x14dc2694c0d984e 0xf0c2918bae984f 0xc6c2624baf801a 0x107431e87d299fb))) (q (q (w 0x347e00684170846 0x13646b8cae70f21 0x132c28285429b77 0xebc39b89a31b76) (w 0x28241e18d1f0f2e 0x10743e98baf1cf6 0x347e00684170846 0x364c0a580df1f15)) (q (w 0x1e4c66b86d71162 0xedc3a98a93003a 0x10745d78e7b1412 0x1e440848423082e) (w 0xf0c29b84d30252 0x19825d7cd1f001a 0x32ec4714d1f8b8e 0x311a5d7cbaf0f02)))) (q (q (q (w 0x238a623c00d0786 0x2ebc3cb8c471b76 0x311e2cf8f80975f 0x33a26ddc3fb0ad9) (w 0x311c3c18d4d180e 0x301e4b5800d06c2 0x1c4c0a580df1039 0x320c0388cc715e2)) (q (w 0x290c60387550602 0x1e1c3c586d70dfa 0x39ec23f85470f26 0x4ec26989af0a0a) (w 0xf0c21183b70676 0x12dc0068417083a 0x151e5d787591412 0x28946a685db1751))) (q (q (w 0x25ac00683c30db6 0x1b6e1c983b30e5e 0x1b6c2828c9309a5 0xc041d987330d6e) (w 0xe4c504800d0786 0x151c3c08baf0eb2 0xd0c0308e64903b 0x1c840a59011187e)) (q (w 0x18f43cb47218d6e 0x1414269810912a6 0xe4c504800d0786 0x151c3c08baf0eb2) (w 0x1e0c2cf858a92a7 0xf0c3398d4d0bb6 0x4243904a25801a 0x135452a8e7a95e3)))))) (q (q (q (q (q (w 0x1fdc4d18af109a2 0xbf417a8a250fe6 0x20743aa89530db6 0x1d4c2a387810726) (w 0x10741e18423076e 0x1d64504800d082e 0x30342a3c8e3175e 0x34211841d082e)) (q (w 0x207609484d08db7 0x105c2a38de50786 0x1b6c0068423083a 0x37c07686a28a8f) (w 0x254e71186608db7 0x962504c08d0331 0x1a1c1594a259822 0xf747998a8894ab))) (q (q (w 0x32cc3a9819295e3 0x108c20b841d0a8e 0x18ec64a4ba9801a 0x1e5c5d487550d36) (w 0x108c20b841d0c7a 0x3fd47494ba9801a 0x2ea44714baf88fe 0x301e28d81b09753)) (q (w 0x3b02606c6891871 0x298625084ad14c2 0xb7e317862d05bd 0x304665788b10765) (w 0x1de2623c2df0cc1 0x1de2649c0fb0206 0x1de2663c1210256 0x2d9a674c07b00ea)))) (q (q (q (w 0x24f44a44b6783ae 0x25547a7493d8942 0x1e4c3c4871b1bcb 0x2b5c58583309c0b) (w 0x25545ba864095af 0x275c6f24b7593ae 0x386631686649bcb 0x304e4ce89431825)) (q (w 0x2ae46c4874f04f9 0x1e643d0894d13ee 0x3f3a13ec3e10ac2 0x297a71bc06900c2) (w 0x8d45b04e6587da 0x31c22f80bc96c3 0x39ee6f28fb69cdb 0x2d22749c30104c9))) (q (q (w 0x2dfa766c23507c2 0xb925bfc50b08e2 0x2d145b54c25984a 0xfb45714b4580e2) (w 0x3b9628d84ce95c7 0x35606880d50331 0x322a787c5c90cd1 0xdfc0d04c8b83c2)) (q (w 0x74c1da437f8336 0x1a2c2d086549e8b 0xc6c43d86409f17 0x14ec16c8f1e9f6f) (w 0x133a29dc09b1466 0x48c2684a338696 0x105420f84fe9f9f 0x3f4e2868c3689ff))))) (q (q (q (q (w 0x13bc22d84351e81 0x19c47048896a023 0x258a704c657136a 0x407e2ac855f091e) (w 0x34b44508e271139 0x1bc23784db1f16 0x7dc43e84951006 0x8d46aa872ea043)) (q (w 0x228c1d585db07c2 0x30e4705867b113a 0xbfc5b188ad13a6 0x20fc8108a2303a6) (w 0x12547a0880309ee 0x4fc24790110912 0x7a480f81f710fa 0x34ec4e64d5589b6))) (q (q (w 0x408609f8a23203f 0x2284811cebf1145 0x40847c59019204b 0x27f4282889d115a) (w 0x21f46aa899517a2 0x35560f484db03ee 0x36445085c11619 0x225c45188d50b2e)) (q (w 0x128426d833d0e1e 0x27f428288ad0cae 0x355445481e9132a 0x34b444e84db0caa) (w 0x16ae31d85aa867b 0x2282387c8a50286 0x195c38785970346 0x19542508d551152)))) (q (q (q (w 0x68e696889d09b6 0x2e0c1c5830109d1 0x22b431d88a10b82 0x21f419e846f0346) (w 0x355445488a50286 0x2d720d1cd2d113a 0x22b44fe846f1076 0x18ec45085c1111e)) (q (w 0xc0409f8a2309b6 0x68c4c68d551152 0x1f1c78289fc867b 0x19a444787e7115a) (w 0x288c26d88a10b82 0x22a44c68301027e 0x3d020d1c1a31aaa 0x26ca274c4910916))) (q (q (w 0x49c44b470f825e 0x18ec4508301111e 0x39a4696889c9367 0xc40f9816a961b) (w 0xbbc181828d1006 0x2c3443e4f0580fe 0x39743e649b39366 0x26341808e0b1d86)) (q (w 0x1a1c68a86550bb6 0x228426d89b3115a 0x290c20349b38c76 0x2c363458d54880f) (w 0x26ce4d98e0b9152 0x26345118301111d 0x397631d88a1027e 0x136c72e81e917c1))))))) (q (q (q (q (w 0x397658688a91366 0xd8c7c5cb5f05c9 0x349460286551c3a 0x26cc72e88ad0d0e) (w 0x22724d9c00309b6 0x19ec28285231a26 0x17041808bb50bb6 0x22a25dac8a30ac2)) (q (w 0x288c11a8bb51aaa 0x4fc3438655131a 0x228c31d88a109b6 0x35ec5db4bb59366) (w 0x2edc5868808976f 0x4fc4c68a230726 0x26cc451863b1142 0x2c365da88ad0cae))) (q (q (w 0xc0444b8c0f0f1d 0x1914601822d046a 0x136c32a868b1152 0x2efa5dbc63b1142) (w 0x1fc78282890402 0x300c1168bb710fa 0x22a440485c10c8a 0x22b458686550d16)) (q (w 0x18ec45084db176a 0x68a4d9c9b31146 0x193e31d89b30c9e 0x12540b5802d018d) (w 0xbfc40181f300f6 0xbbc26d81f710fa 0x228c4cc8668961b 0x1704180887d0b3e)))) (q (q (q (w 0x22844d98b0d1152 0x2b7c69349998c76 0x68a4d9c8a101b2 0x120c5f688ad0d0e) (w 0x136c0b5807b1006 0x17044d9864f1332 0x1f8a0d1c63b1142 0x68c0f988031076)) (q (w 0x382c31d88a10b82 0x15b431985bc8347 0x195c3f087e50f3a 0x22842e08adf0c9f) (w 0x166c811483b8c76 0x26ce29588ac9333 0x14144d98d3b1c11 0x2c3609187969367))) (q (w 0x30e40d889b707ed 0x2c32324c6490996 0x16f2586c4cf025a 0x227432b85c10942) (w 0x22a434388ad161a 0x68c4d9833d0d16 0x68e26d863b1142 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584464570089381894),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,194065949990917),(17,8412530502476195242009),(18,7674638256168252850309),(29,1042470337879146586326182313991),(34,84929621543246900267909127),(39,1035923583082487951),(40,8191250689517230932103),(43,1148550411634647175),(53,2287612460463764455441),(54,153933305774097),(66,92369178460297),(67,131956429430928),(68,1491011),(81,837764099563708551),(83,8301967182757513920662),(88,45199228300413280565343183557747605510),(91,1121523314164293729),(96,62870636581021727692275848),(102,1121523314164293758),(105,999887088206897294),(106,6936696433976968110220),(110,15089733919008555704326),(117,12101528030948404568089),(123,15717068780756244143063044),(131,98966516703367),(140,1992356458997481521156),(142,25994340335139282386731012),(161,92915846799412),(182,18610368442077862137924355328336510980),(183,436893149017931784),(184,63473212927221098099327446318045315116),(189,999920078253432979),(190,9445746394417134698641),(191,549711270910478341008260219022),(193,999887088273317903),(194,2695489),(197,8191349768708831756430),(201,11342266455),(209,1121520014354227252),(210,7674638251220450508936),(212,8228238735114278961292),(214,68007870329103000978653317),(216,122060287959175),(219,69825498693657),(250,421967749017621098016838501415330152333316),(251,1121528813467279513),(252,3539066),(253,115465033918161135642271766),(254,1335320),(264,10773132750418941878276),(265,10773348923201055662084),(266,10773348927599370608644),(268,8560068465856640852101),(273,828761848849604741),(276,9408911456361258516642),(277,586853704731351957705168593062),(287,262460819745340580137078677510),(288,262462330902642123870004674578),(289,10847144912193109417990),(291,9187564043223360847926),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981531652230),(303,8302034751047588880529),(310,186923755388948),(312,7584145509),(313,115154353777909426801123369),(314,7584129106),(315,127005875363990),(316,9187564016281567674422),(317,1013431426018992285),(318,7241075274680326177755466064666630),(319,569517707998561897618575900820),(320,9187302802008508219542),(329,38085258972461381534007340),(331,262472306053458114634320543810),(333,4685981958109397442613),(334,1477237307995709508),(336,53332622573600),(337,122060220711095),(338,102266259734690),(345,9445881507354093748381),(348,9445818464106941382829),(350,8301953676907440742550),(351,860289795288826018),(352,1121523315171057833),(354,8744747577974843482260),(357,136904230862944),(359,436900846405025812),(362,7748786679091591283086777245089855),(366,4564057206446336809721012212007047),(367,8255275109),(369,77077507516117049029140630),(370,8560329690579020873862),(371,549711874340239876355876110484),(373,131957436235919),(376,1441221702901375008),(381,175924880547857),(389,8892168410377017901201),(394,572008835561480217),(395,1080967826297438376),(396,13209345994085242626116),(402,12027736550504854511622),(420,136901949841561),(428,7181353014),(440,47832447229977),(441,1116994424628510761),(443,12654930343813439741990),(444,15237452002731508555814),(445,15237560078127449128986),(447,66497561681378247422673036),(449,8523538452),(450,851279847053607069),(452,13577375657532226019376),(459,1044962121572753543),(460,9187518997881305768087),(461,8187953220),(462,140200551743650),(467,1144045709810942134),(475,80273342496835),(476,3911115110478472429574),(478,3911083585281550499844),(479,224307217989731),(480,13691822212),(481,896305396087570564),(488,7342632904284024488068),(491,15302492357),(492,1035947224662728838),(500,3800421137435417001991),(501,13503584177088541343790),(505,126458200178887),(506,8187994132),(507,126457663250566),(508,1144046262788145326),(510,2150170653798176453410861072367660),(515,1896059428286267400),(519,1116993874939814014),(520,15680304481935450497072),(521,15053020595190753755202),(523,923326993851793540),(525,999917878962077849),(526,932334193106534532),(528,572019281996005463),(529,986377388634980484),(530,1585336895406874711),(531,77077876473534115019489430),(539,9445818464106941358256),(544,16108069005),(549,1787965339506745350),(552,572019280922140720),(554,508940844431228945),(555,140204444147865),(563,8818584112558756855958),(564,4401753353801517744990785513848969),(574,1585329197751574560),(578,62128917037073),(579,2271892347914856037619194541916176),(590,22817726532),(591,13134545706772720951337),(601,548888),(608,124828380101244950839803991),(609,193521630584926),(610,279253416822439958),(627,20937612818534210665086773302172762120),(628,8302016732799110881332),(630,22817759300),(633,1153061708514443439),(638,9445881519999886803046),(639,123160135065756),(641,15034196124),(650,118761684983879),(669,42207532655818064186526375102639046791),(675,968354193227153521),(677,1535745066797269000),(689,1040449722765156487),(697,1603343596529418276),(705,126457864577158),(706,1148554809278390456),(707,15237582624166085582910),(724,136354543165644),(725,1121528264248836264),(726,1117020816129425449),(731,6235571501900763684914),(733,8188108882),(734,67077457879122),(743,13429734148748914237484),(747,8301958157414907936913),(748,7248584786),(753,4169401036213244305413),(754,14093884496544566591535),(755,262463237929061735117369688068),(758,1148522919614660648),(759,311994441502579288907440308268),(760,9371635123209427206198),(763,1085495069048692902),(765,9445881505701805949078),(768,1477242804748230673),(770,229251731570733),(771,1144045712428294318),(772,1144045712428351662),(774,122115602805093649527742570),(783,140754602959031),(796,968373436022988947),(800,1387164214124494889),(802,197370860937317),(804,42540468496133224866359820373590728889),(807,572019282331607108),(814,2576170584952838601561957374214188),(815,1720444884026376251),(819,136899399024664),(828,636378256888360177224578637959),(842,1751936540138848260),(843,8191210140627708854419),(844,1769950938648330244),(845,62129185398825),(846,1787965337157812228),(847,508962289807171613),(848,1751958533056086060),(849,1823994134176776196),(850,1842008532686258180),(851,1396185707164639270),(852,27984830484),(853,1544804499364495415),(854,1603336999258103813),(855,1117016417478754461),(856,162730472669201),(857,1445717610041311280),(858,14499618272979467206722),(859,3449113),(860,1193490186344906756),(863,3481873),(864,3547409),(865,63475687685751986537701670216299954228),(866,3186967),(868,195735887585316),(869,3350807),(872,216190375977730056),(874,3514649),(875,3547417),(876,2287643989510319243286),(877,1823994134646661126),(878,3547421),(880,3318049),(882,3252517),(884,3350821),(886,3252519),(887,140204377366732),(888,3350823),(891,1950081180787482629),(892,67076048199709),(894,3547433),(895,14794766178158820032578),(896,1783483730447679532),(897,14942340130748496445506),(898,1819512527466643500),(899,1842030525603495980),(900,277330607474187983474303238160),(901,108210298332287599078989862),(903,968375087236587583),(905,1333091880732508185),(906,175925081907225),(909,3547445),(910,69822679785510),(912,69952773377026010453851045877095014422),(915,3547447),(916,1121479877682978840),(917,31133566412661804285370376),(918,1153061707439792191),(924,3547457),(925,3318111),(930,3023177),(931,3481929),(932,69825498636358),(934,1878068121400131634),(935,1477236207812550661),(936,14610298737421724516418),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,1143994578694602878),(941,1080944183911415920),(942,140754602934455),(944,725141669192409158),(945,67076719362077),(947,572024230133874750),(949,123155503644725),(951,1261030437799796758),(953,4685981958111746572329),(955,186922480082973),(956,963850593599782998),(957,311992929976338370547801489474),(960,819735405523927094),(961,1035908187637710950),(967,4685981961960037007408),(968,684627416702812184),(970,1008886589873487968),(971,810728206269186100),(973,229255422976068),(974,3449189),(975,454908645898264605),(978,3800484190579985793032),(980,3449191),(981,3481959),(982,48851218183378343652283336667714215941),(984,277331515939669825596911108140),(986,2271899778577775274351287710793772),(988,487322567291523635773375323645597236953154),(990,657604719426961424),(995,3481969),(996,1878056574514536489),(999,1860053722890649650),(1000,6247244621162274576897000062631940),(1001,136354073264332),(1002,21542379540),(1003,1116993323170717828),(1004,1044962120432017577),(1005,68010231742057156204273716),(1006,77380144857964065217847501),(1008,208915397484645),(1009,202317723639825),(1014,1035890043883544624),(1015,1035926876180766772),(1023,8376949636931804880066890956980228),(1027,1062977070777794597),(1028,8855473082259450224692),(1033,3984951637365066612804),(1038,118761685827737),(1042,1035946675980648595),(1043,139653278580805),(1049,38387195049768031000723464),(1053,1121495271785504820),(1058,24764096613),(1064,4169459609947844509728),(1069,140204444623079),(1072,175928370511901),(1073,62129185759326),(1074,7584129041),(1077,3539071),(1079,1531279402200277017),(1080,208930027216973),(1081,6752265019837868179496),(1082,175934679031833),(1083,1040449723704877209),(1085,11400551763843150684201),(1089,1220661),(1095,572019281861468208),(1101,572019281995743280),(1107,126457663250575),(1111,1035949974583173326),(1112,1819512527802261548),(1118,10330424396850718212115),(1123,238718271262851104),(1125,15717068780757343856017412),(1127,186921540362265),(1128,1040432681274646678),(1129,279808000370424893023302664236),(1130,8302007711856162185364),(1131,1657386792661942313),(1132,306262368525139988),(1133,306262368525123592),(1135,72845344589573134576918664),(1137,136349240836228),(1139,436893148883714056),(1144,881501563282706316697627066372),(1151,169328750534692),(1157,14093884496543895789647),(1162,229254952820761),(1167,148380726297219542958095070402592029057028),(1169,945894393560868001294238400574),(1171,22817841243),(1175,1540287703718486098),(1176,12618036870511105556559),(1177,1589788262325731348),(1178,6936804533563372576901),(1179,210015244501054),(1180,188022797295638),(1181,6383316631413488566420),(1182,391851654179627033),(1183,508960090045620249),(1184,1540300898462031959),(1185,3416421),(1186,34156213174253781957345348),(1187,9187564039927041032361),(1188,169328482099225),(1189,1148536666665377990),(1190,3383639),(1191,2810185),(1192,3383607),(1193,940871306263756782623368101934),(1194,3416445),(1195,3121505),(1196,572016532814282784),(1197,131401304367238),(1198,10330568524683647590420),(1199,14093884496544566927422),(1200,12655038445049581330454),(1201,1013432525396541492),(1202,1540282755446104086),(1203,22817726484),(1204,136904097587353),(1205,3383679),(1206,3137917),(1207,6936791011218812985484),(1208,140200082071705),(1209,2150098843603384418180325745795078),(1210,3121521),(1211,549501284329029712),(1212,3800421121490753363990),(1213,8302007711855222661255),(1214,1612349146651205702),(1215,1035927981732978822),(1216,59485103001829779119350833546369769476),(1217,77379554490087315038904480),(1218,194070111248406),(1219,3137889),(1220,38387453493361538668937248),(1221,77379554490089514531528857),(1222,101715093651496),(1223,1441205211233591313),(1224,824253300950188182),(1225,1121523313090568342),(1226,77380439947316950446899353),(1227,1148519072331514006),(1228,616566985941744600120293752873),(1229,140200082071702),(1230,3416405),(1231,2892117),(1232,3579091736498885148704),(1233,3514721),(1234,2892097),(1235,508960090515382304),(1236,3726521555206640369705),(1237,169878707634208),(1238,3449173),(1239,136904298913942),(1240,1261030437329993745),(1242,1720444884831944759),(1243,9408924972660719100111),(1244,3137857),(1245,262463237744567271133242507268),(1246,2629943),(1247,7010469897823791005838),(1248,8191061518541202309262),(1249,1724940787072729168),(1250,1333121018059104264),(1251,454892702174330905),(1252,262470492037476332793191841836),(1253,828762948092739719),(1254,210015244501047),(1255,4685981958110806417416),(1256,216195324048515092),(1257,140202229817497),(1258,7969700589106596290695),(1259,3416373),(1260,154484940881940),(1261,2793781),(1262,3025572302003441532948),(1263,2924885),(1264,1711427238807240724),(1265,454917441991286804),(1266,436896997979889693),(1267,140200082071575),(1268,118210788769887),(1269,229252738228244),(1270,1909563628957499421),(1271,436893148883714068),(1272,3514709),(1273,169880049975316),(1274,123709488152729),(1275,3383655),(1276,2941285),(1277,572010485097414688),(1278,9445881507353825247385),(1279,8191327255110284394548),(1280,8191340745016902598798),(1281,140200014946457),(1282,9408839377325200162958),(1283,1144000075715223573),(1284,56825896815999337094086801),(1285,549710363957796167558135783569),(1286,7674552683927042113669),(1287,279253417023815712),(1288,3121461),(1289,549498531724279828),(1290,62129185767492),(1291,140204444410009),(1292,193520556679200),(1293,15237506057473788264470),(1294,2150098843603716459575852614696964),(1295,69822679760934),(1296,69825498636310),(1297,1121498015665127448),(1298,4665503909834666873650400097124486),(1299,1720444883154165815),(1300,571987392601571360),(1301,8523333664),(1302,186922815430681),(1303,65288783381671362859958405),(1304,210015244632123),(1305,8191327264456872239287),(1306,833265998702510121),(1307,169330361147412),(1308,2555860942180513008015369606545454),(1309,2271904730338006202848682145497134),(1310,3449175),(1311,69824827482167),(1312,1724930340168548422),(1313,3449161),(1314,62129185169425),(1315,886432171481282684980134993958),(1316,4685981958109665935398),(1317,3137847),(1318,38387896201690914952200230),(1319,83572547723273),(1320,434196),(1321,421967749342159458715783104809592705564676),(1322,9408960997608910422173),(1323,3416186),(1324,2891898),(1325,67076719509536),(1326,169328482099236),(1327,1085495069048955078),(1328,56630687957060),(1329,139654687866980),(1330,508962289740283936),(1331,1396149973036736550),(1332,13134536697924198768681),(1333,4686022487209387999264),(1334,76774980719648480066453646),(1335,7969822186296535220257),(1336,1477242804882251784),(1337,13135613063734913171476),(1338,59380138115104),(1339,210562987049040),(1340,3514711),(1341,28412966863738020437475350),(1342,10920927384338698674214),(1343,3375226),(1344,2809978),(1345,4685981935568670859284),(1346,7969822188495894134932),(1347,8892267488468502978696),(1348,188022797295686),(1349,23689936928),(1350,53332622688288),(1351,187470423957529),(1352,67076719624221),(1353,193521630584864),(1354,193521630584857),(1355,945824577910313307724025806892),(1356,67076719624224),(1357,3984960646212917690376),(1358,13691822215),(1359,101717107875892),(1360,77380144857964065150599372),(1361,14966907031),(1362,25994967578498026805706756),(1363,66497856833787026402869393),(1364,77380439978843247752970392),(1365,21542944876),(1366,45085346005000),(1367,53329065672721),(1368,4169401048307872350216),(1369,23958863980),(1370,549498534945652772),(1371,208915397484589),(1372,3514697),(1373,77077876473537962840424601),(1374,2951794330158475034632),(1375,71946615422695656987404639681611186180),(1376,3210102794234831904775),(1377,120411020517526),(1378,1477224662940590105),(1379,572010485298741280),(1380,22817841172),(1381,22817841234),(1382,1477219165248233497),(1383,98966515687445),(1384,136901278072884),(1385,3121493),(1386,25504153620),(1387,3557064724),(1388,117661570228367),(1389,2150190453584585897409895756611588),(1390,9372067478119100358676),(1391,125356405727284),(1392,136903559774294),(1393,1040455223477985487),(1394,572010484829044756),(1395,434201),(1396,1477234008655208465),(1397,616566985831266842747486806166),(1398,9408839379524223475862),(1399,12101573072442370629639),(1400,1540411398306783300),(1401,125356539945014),(1402,229256362344525),(1403,228703787860036),(1404,56631627595863),(1405,436893149018226720),(1406,22818234436),(1407,1337624619230076969),(1408,118209849516095),(1409,3557179421),(1410,14647012062339038109700),(1411,98967321116697),(1412,45083533918237),(1413,417812),(1415,1121528814003601508),(1416,7248150560),(1417,3416132),(1418,4169459609949052469280),(1419,4169450602749797728288),(1420,508960088904695816),(1421,508962289740202016),(1422,508960088770478100),(1423,1477224662806372377),(1424,1013430327178879174),(1425,68010194893606654997430422),(1426,756695457309204614),(1427,1950087779065298969),(1428,2951794321361308139528),(1429,180875166253076),(1430,66497856775238581711151237),(1431,8188108887),(1432,104466222637213),(1433,92368640614409),(1434,154487893917728),(1435,1121500773102297238),(1436,186930197839892),(1437,7584129111),(1438,369312763308310536),(1439,1873523836016967716),(1440,1121520017173307590),(1441,3481897),(1442,30527332484809677464608790),(1443,1261030437799796756),(1444,31133049903827740552118294),(1445,113260906021007),(1446,972895730301067411),(1447,508962289740300317),(1448,140203706269879),(1449,1148554806459539606),(1450,72544367756494956485935258),(1451,369312763308326932),(1452,22818627666),(1453,193520556695584),(1454,1657386792527724585),(1455,117661570228358),(1456,11437445226701668032534),(1457,8523276320),(1458,27985395820),(1459,28412966809687126649782289),(1460,1157562006184059030),(1461,10920927384338228887560),(1462,4169428084752600719442),(1463,23019012164),(1464,1071984270166900942),(1465,62870636653085369849487502),(1466,229254952820777),(1467,238051851051040),(1468,23689863188),(1469,1950076232515371028),(1470,8187715613),(1471,3579060206902641426454),(1472,72845455256526777146785932),(1473,140754602959038),(1474,9371909852130196578344),(1475,86321730322579),(1476,17614360255192095367082413535133007911),(1477,5838905373),(1478,4868332964280174423327107244474504),(1479,176478126473248),(1480,8191327264457945718919),(1481,9187451426842921345172),(1482,486444290596577321),(1483,314470321470415540720478142508),(1484,8523497492),(1485,1400645875143065608),(1486,69824827072537),(1487,109413756493959),(1488,53331683049504),(1489,311992929939422362203222278210),(1490,136905304703076),(1491,175929444253737),(1492,80273342496881),(1493,3984951637364395507720),(1494,123314603042287727034376258),(1495,62129185759302),(1496,136355548799063),(1497,846777897163235461),(1500,1387137825644060713),(1501,4538408008819061309486),(1502,56630687481876),(1503,34156213174254881670037540),(1504,229256362385485),(1505,549498533670461469),(1506,59380272234516),(1507,549494686453440553),(1508,17114456239),(1509,9445746394413442785361),(1510,12544812889799420968980),(1511,77380144799411771631329440),(1512,9445746394417134698656),(1513,77380144799408473029337248),(1514,77379554476576516559077533),(1515,130857386434599),(1516,127001042673703),(1517,99140329734437501154000921),(1518,1153061707440677054),(1519,3481957),(1520,7969822190145161576581),(1521,9187564043226247266488),(1522,126458199326803),(1523,1080981565830127687),(1524,549501284194582576),(1525,72241878051673468302590086),(1527,3726611635445591998484),(1528,828762946817564807),(1529,1040432681274491015),(1530,1873557925038669862),(1531,549700692145365843807141281937),(1532,7674638256168252801159),(1533,131403989049519),(1534,101167352111254),(1535,549494684440174633),(1536,115461603296707909207728222),(1537,1612349146651205670),(1538,1148541614534877334),(1539,1013430327178879111),(1540,13577375657532561612848),(1541,131951059410985),(1542,1148550411634614494),(1544,1000352269719127415096804188192),(1545,229254952943652),(1546,9408668240540165488790),(1547,72846082459336082153635976),(1548,1612345298226176038),(1549,1080961229026295973),(1550,3113087),(1551,28412966863738020437499911),(1552,210015244632126),(1553,140754602934335),(1554,8560329690579020873879),(1555,140202162569366),(1556,9445881505701738938530),(1557,15089828501747556081668),(1558,136349105725449),(1559,175929444081696),(1560,9408961006404734746793),(1561,118207835963539),(1562,118209647976595),(1563,69825498693664),(1564,1153061708514517214),(1565,1585336894333083680),(1566,1396163717401862163),(1567,1396149973036507155),(1568,140754602877111),(1569,4685909895567288541209),(1570,8191210140627239051399),(1571,25502253157),(1572,1148554810352263390),(1573,7674732831760427630725),(1574,13208332681418425950249),(1575,508962287793610760),(1576,136354408882380),(1577,13208440776058035019846),(1578,62870636594536924620849285),(1579,25502253115),(1580,11437373169107428777991),(1581,1603343596663906372),(1582,7969961814377993674887),(1583,3113067),(1584,208915733028965),(1585,2941239),(1586,3113019),(1587,15237582618667923464254),(1588,136353871487108),(1589,1720550988039798831),(1590,21476401329),(1591,118761685827767),(1592,140200014823574),(1593,67077457559584),(1594,122408425186410819356295234),(1595,9445746397716004733009),(1596,119688342092277903713206338),(1597,27985223757),(1598,1711563578719117380),(1599,1148554810352189630),(1600,1612345298024325127),(1601,1261030437799796741),(1602,841883855432596261045524439060),(1603,4685936921012873895977),(1604,1603340847884836932),(1605,999920074092650643),(1606,1535794549719973938),(1607,175930383753248),(1608,1477234008655077393),(1609,7896021699202881994838),(1610,1026940575633997924),(1611,208928684482592),(1612,9408956497308086419646),(1613,10920927381589449711621),(1614,118210252169382),(1615,972895727079120967),(1616,49183504813245866964854251157456994308),(1617,1153061708514443471),(1618,8892262985418631422092),(1619,968378385771470887),(1620,208930026954829),(1621,277332120402588641210264829996),(1622,1589793210597842966),(1623,1819512527466668073),(1624,1085495069048758447),(1625,981902380337037398),(1626,855784546662424726),(1627,9187523510829600923783),(1628,140202162454711),(1629,1148554808607039669),(1630,14508622639543973983731720),(1631,89467299877542882445697032),(1632,1860043277261791270),(1633,1148539964663324862),(1634,122060220317767),(1635,7896030706402270937174),(1636,1040450275608019079),(1637,229255758520388),(1638,1878060425020194884),(1639,72845455265533976401526924),(1640,1080983771162443888),(1641,122105418738546643587923990),(1642,25502253147),(1643,7583670304),(1644,436900846404632596),(1645,1860056473280561214),(1646,9445881515601102094542),(1647,56825896815999337094086789),(1648,117661570228375),(1649,4686022494356415168544),(1650,210015244632158),(1651,633902378027517761154865971345),(1652,7895895594564756512854),(1653,66498484090639526938181777),(1654,8892267488468502978700),(1655,9445881516150320627874),(1656,6493974569610130817159),(1657,1720444884228038750),(1658,15053002578593220976646),(1659,12987985061900917964832),(1660,77380144848956861935919185),(1661,195719848542285),(1662,279253417023766550),(1663,572010484828921878),(1664,108211847827261846859669536),(1665,614084758006532751171349880980),(1666,1396172513025081391),(1667,11437445226701466550279),(1668,7424248318089935559901143877664806),(1669,10330541510782464761876),(1670,7748194942240954539450896461873196),(1671,1148538315999994054),(1672,62267022343057686991650950),(1674,1148554810150944999),(1675,193520556818461),(1676,572019282331623504),(1677,68010157747887788702957702),(1678,77075773283475643096572054),(1679,208915397484621),(1680,756688860172288040),(1681,1121496924073246873),(1684,235850747641876),(1685,8191340761509778399382),(1686,15101255833),(1687,77077913344508114605703313),(1688,756690502862307349),(1689,7969822186296669437985),(1690,3579091736498884837398),(1691,999917878961954969),(1692,3137658),(1694,65288783476248604302254213),(1695,67103352950414751847989380),(1696,972895730301067417),(1697,72846340961482432291725478),(1698,1035946675980648582),(1699,67102135271651103980306574),(1700,972878684850626695),(1701,1612350795918622799),(1702,14093884491596093440062),(1703,7969822190145161560199),(1704,175929444253741),(1705,62870636653085369849487496),(1707,6198813158030546354216),(1708,1121527164670107745),(1709,45083668160541),(1710,1657386792661942317),(1711,9371702650813209567272),(1712,56631157776422),(1713,55616491367525793297211525),(1714,450660955346235410771977764998),(1715,824251100920053800),(1716,6678478045741919027240),(1717,186923754954777),(1718,8486358059002946240680),(1719,1121527164602982497),(1720,684627416702812213),(1721,463918594066292761),(1722,463926292459585556),(1723,1715941285204705342),(1724,1035925232349929606),(1726,9187451426842921345160),(1727,15348082927576656674823),(1728,436899197472735254),(1729,62129655521312),(1730,62128917159968),(1731,186923352809492),(1732,12617964804669589348377),(1733,169328482099220),(1734,1148541614467506329),(1735,27917795376),(1736,84628017354219986402648089),(1737,1261061223655587860),(1738,65288783422205409042309253),(1739,616561847379731896039025410102),(1740,1585320400517308441),(1741,9408843893572164190248),(1742,572019279579766837),(1743,8560118005450527793189),(1744,8449455562006065258644),(1745,8782530966338594028248931724574726),(1746,74961370638297153993244804),(1747,1153061706366836926),(1748,9408654724793481052317),(1749,9445881514501254799550),(1750,9445881516150522241214),(1751,77077913146324988097437841),(1752,10330568516987066195975),(1753,77380439947315850935247001),(1754,1932092070575652884),(1755,169328347856925),(1756,436886549397905416),(1757,13134568224772871299143),(1758,1819524075560099884),(1759,1153061708313141438),(1760,140203907621054),(1761,886453927976544622506294968343),(1762,572017632325910560),(1763,77379554463065167384281233),(1764,169881325289508),(1765,1860043277530087462),(1766,118761685901462),(1767,8486312977370496532502),(1768,4501446951832146821140),(1769,77380144848956864352092305),(1770,9150274191577006022788),(1771,1148538315932745878),(1772,1842008535035191302),(1773,999917878962151559),(1774,30528992813381748808515604),(1775,1396185707164614678),(1776,8302034751047790600349),(1777,9408924968811555397777),(1778,27984830500),(1779,1396185707164639254),(1780,1616830753696718873),(1781,1720444884832075831),(1782,549711270947254737214635131022),(1783,767606847874518221259964350482),(1784,69823398966405338145874054),(1785,614085967227482249434072531092),(1786,1585320401457176645),(1787,8302034750497363517593),(1788,9445881507353825247377),(1789,202317723713553),(1790,1013431426018943123),(1791,1116979029519540358),(1792,12685050031),(1793,195719848542244),(1794,23689863204),(1795,57430765657729374349934679),(1796,115461603062477847630954548),(1798,968375087236718727),(1799,1657386792662081584),(1800,14094316844858177626215),(1801,1720444884026662999),(1802,23623114769),(1803,1148550411231920273),(1804,3113059),(1805,3911115115426409390098),(1806,9445854489604955381913),(1807,9445746396616225054880),(1808,3726490030009114501128),(1809,34156176199688194714189870),(1810,13245334269153927553118),(1811,55531176329224),(1812,187470289600532),(1813,1540278906014343187),(1814,1540287703248216083),(1815,633900261816965561004399526040),(1816,8523653207),(1817,62129185759264),(1818,1612349146651181143),(1819,8376890211578125284721349147959305),(1820,436899197472735252),(1821,1540287703248683030),(1822,1396163716931960851),(1823,436900846740176916),(1824,65289927187903518518485139),(1825,9408884439712303276198),(1826,140203236507823),(1827,1008890439305035872),(1828,981897982155816976),(1829,65288783368158364619120776),(1830,215421516141055859897210675204),(1831,77380144799411770892746909),(1832,1657386790648406055),(1833,1080989269927657559),(1834,999917878961578119),(1835,122060287959187),(1836,1720444884026613847),(1837,2576128491667288936085707345477676),(1839,314468810091802611547632033836),(1840,8191286718314249896081),(1841,252559716987521837670137520149),(1842,1085495069049020623),(1843,1612345298024448007),(1844,98967388610612),(1845,8412679160296561352741),(1846,7637744768020833730696),(1847,262470492037476332792856092678),(1848,6247229765881803170348101124898822),(1849,65288783422205408773849233),(1850,99516339634323),(1851,139649319157847),(1852,9408915964910768808070),(1853,3800421137435282669590),(1854,1121498023382663192),(1855,14906410421715883860000),(1856,1477234009930588228),(1857,999917878961954963),(1858,463926290513469460),(1859,8560118009301034123397),(1860,824258249356419222),(1861,67103352950413652806238343),(1862,92918933807128),(1863,77380439978843794488090648),(1864,119687567288493311217205314),(1865,1333127614860410916),(1866,1860040527677186103),(1867,77077876473537963310186646),(1868,11437373172956055117849),(1869,13134536681430517702697),(1870,1720444883154165822),(1871,8191210148874247422097),(1872,1612356293946564646),(1873,1148550411634647206),(1874,10920927384338698674184),(1875,1040435979809628329),(1876,9445881516150925041883),(1877,968375087236694169),(1878,69825498636343),(1879,7969822190145161552008),(1880,11437445230550093045801),(1881,1715941284600668222),(1882,4685981958111746310192),(1883,65287897906426778783719557),(1884,756690509506084885),(1885,77379554490089513927573649),(1886,1441205211233648665),(1887,56631627538473),(1888,1477237308465479748),(1889,1657386792662114352),(1890,819740897712709653),(1891,14647106643980540108804),(1892,1540282755446136851),(1893,6789163013784072274053),(1894,3800421122591674408982),(1895,10773132750418941878293),(1896,96725502829749450922336293),(1897,65289927187904618030112904),(1898,76774980796214072717869191),(1899,4381493223491685054086858595696774),(1900,1612345298024652847),(1901,3416191),(1902,8523276336),(1903,9187491977934352736390),(1904,101167352037529),(1905,1657386791655301168),(1906,1013430327178879126),(1907,1144013271868620821),(1908,1035951623850614990),(1909,8296352310013454361379438493581316),(1910,1603338098971156521),(1911,6789163013784072249489),(1912,6125021676485269176348),(1913,14094852773211485651023),(1914,186923755429908),(1915,1035913683047718933),(1916,9408924975959052632247),(1917,136349710737540),(1918,92368641335345),(1919,10330361342607443001351),(1920,76774980719650129333895310),(1921,202326246514785),(1923,175925082054695),(1924,1387164214124421140),(1925,16644243509),(1926,762603104460553606615871422470),(1927,25502294061),(1928,7748766889280406320438368174661726),(1929,1044962120432017543),(1930,77380403125888047138930848),(1931,227056332455986),(1932,1657386792527716423),(1933,1387137825308483604),(1934,123315119627687931564097602),(1935,7305658333200229924999),(1936,1783520567308533806),(1937,7969822186296668594185),(1938,762601289780520574314646487046),(1939,572019281995743273),(1940,9408839390521353044118),(1941,104465954168995),(1942,22817685581),(1943,1477228511097069575),(1944,13208364209364596613161),(1945,180326282944580),(1946,1261055726097432583),(1947,1396198906136027189),(1948,27985223762),(1949,981897982156128310),(1950,1153061707238965410),(1951,56631627538454),(1952,981897982156111924),(1953,2150158270771006118241827769647145),(1954,175925081907217),(1955,981897982156013608),(1956,101167352086678),(1957,819754098428919829),(1958,59243416400319521383055493),(1959,208927879241764),(1960,53175367061162517051377537936527605766),(1961,1008905282778824725),(1962,1116979029653635204),(1963,702640708921819161),(1964,13577312604387119980577),(1965,3813849393540736296070471724484211554981560324),(1966,1540278906819895303),(1967,1603338098971279396),(1968,8301967182756507205777),(1969,1153061707238465599),(1970,98966516727829),(1971,9445746397716005126301),(1972,1026919681288339477),(1973,72846340749786860317974664),(1974,77380661294707545201705110),(1975,88520954478620),(1976,88520953921552),(1977,65288783422205408773832849),(1978,614085967227482262078724710548),(1979,756693258352263196),(1980,1013408883010633749),(1981,6494042131851214160008),(1982,125354526933045),(1983,8264848494286016135264),(1984,574474000446768720772995268740),(1985,14315123785353289572356),(1986,105015642783906),(1987,1153061707239252167),(1988,1657386792527863849),(1989,70126220897294128115941510),(1990,1387164214124494893),(1991,202326179454993),(1992,243223518479818758),(1993,7674566190327542120583),(1994,1013398437112283152),(1995,1387164214258737193),(1996,77380661308242536427020448),(1997,1008906931979452512),(1998,1842008533156143110),(1999,6752192961143177773080),(2000,8486204919017993150497),(2001,1117016417277452433),(2002,3025504746359159422981),(2003,55616233081574214498426901),(2004,77380144799411771899764896),(2005,549700692219197857197966205078),(2006,262463237744585288282276012038),(2007,14906410425567597223968),(2008,1400667314545934356),(2009,136347965341748),(2010,55616491349509745386070151),(2011,463926290647785513),(2012,1335348),(2013,15033172020),(2014,58492522465415955934092620724577951776),(2015,136351724003460),(2016,21103644623539124252712787714802597892),(2017,127006345191559),(2018,572019281996030039),(2019,228703116754952),(2020,136349912072213),(2021,75263934134592488791523476),(2022,594281345004011761899538546821),(2023,972895730300821651),(2024,9187564043776003080376),(2025,69825498636320),(2026,8412404431376664789092),(2027,55617266207344130883035289),(2028,2150175607069896720337864199553028),(2029,3023169),(2030,28790530130),(2031,23958691922),(2032,76775644667288107898036248),(2033,127558852329583),(2034,8302007711854148878472),(2035,226506979524625),(2036,85771571437601),(2037,1144014372185038888),(2038,8191210140627708829838),(2039,572010484828921881),(2040,75263602088697211659665556),(2041,71946534327728328598774704618162470952),(2042,27985322085),(2043,123160135041179),(2044,4401748402645823513273701432918152),(2045,616563962963130836376729337953),(2046,16710983780),(2047,8486502191785355886791),(2048,169881325158420),(2049,7748415323678461416582051009650798),(2050,1878060425154437188),(2051,195720318345317),(2052,402911936794586905668454704529739794677764),(2053,9445746396616157954208),(2054,1035947775090065607),(2055,6247261965319256779952525995556870),(2056,1004424226965717044),(2057,8296300305348318085153005750108166),(2058,14611532850165340028960),(2059,9187491959790866997396),(2060,9187564043226247004313),(2061,140204444491959),(2062,9408843898519966613556),(2063,8523595831),(2066,8486529193583319613481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333219ec0f91f95 0x183c4bb87c30c5a 0xe8c44b49778b82 0x2c3631b8aca9367) (w 0x27225dac9a30f41 0x257c32f862f1e5a 0x1e243c3899d12d6 0x2c542a482fd05ea)) (q (w 0x17744c4850f13f6 0x2cd4036498988fe 0x4ec4684b358902 0x4e40998d3e976f) (w 0x4a44104bed899e 0x1c9c3d4870a981f 0x15846f485808e17 0x12242478f408f53))) (q (q (w 0x344e17f8268999b 0x13a2692c5830ab9 0x349e2ac855f0a36 0x13dc6e384f91e81) (w 0x35aa693c1f11a4e 0x20fc7b289e115a6 0x2b7c52288031a4e 0x68c41088a10b82)) (q (w 0x1f6c2ac4d278c76 0x14940f28bd31c9e 0x148c31d86488fb7 0x349c3ed88a88c93) (w 0x33340be88028fb7 0x1c5443e8ee505fe 0x225c39c83610276 0x73c60e8b630fd6)))) (q (q (q (w 0x192445687db107e 0x68c4108d271152 0x29146fc880282fb 0x2f6c3a28b5c8c93) (w 0x22a42e0864908de 0x1a1c31d88a110b6 0x192612e81a31042 0x50c32a817d1139)) (q (w 0x2294324887d0b3e 0xf9420446498d0e 0x1e746dd897c8e8b 0x15843ef87e513ee) (w 0x336e66d875e8fb7 0x22843c3896b0d85 0x11fc32b88630a82 0x1f8436188a09a77))) (q (q (w 0x1e243c3895512d6 0x2fd2212c657084a 0x16fc115879b045a 0x1584314862b0bb6) (w 0x1b0e7638e908457 0x287252cca590a81 0x216c8124bf58642 0x2b7c5664d3f8c76)) (q (w 0x1c2c3f94d5587b6 0x27fa385c66f0ff2 0x185a4ffc5050a1a 0x17d47a042f985f2) (w 0x3d9472784f71542 0x1d1c20484b90292 0x1da43b2855b0dae 0x14147138acb08de))))) (q (q (q (q (w 0x208403888a10942 0x24ce49985489af7 0x1e5a6ddcfff1a1d 0x18434e4e0b8266) (w 0x1044654e2780d2 0x12ec49c80210083 0x26744a684af095a 0x14342a087890f0e)) (q (w 0x2d543414e5d8942 0x117622e867a96ab 0x18ec45085c117d1 0x13a445488030606) (w 0x22ac32b846f199a 0x13dc7b283f497d3 0x22ac32b81a317d2 0x19945bd87ea87eb))) (q (q (w 0x20fc7b28109039e 0x68c41084f7099e 0x11642654b7b8cae 0xfd444e8b7b1e82) (w 0x153445584352022 0x20846c489b287eb 0x1d7c4a6889f0346 0x27825bdc4a1095e)) (q (w 0x228456f88a90b82 0x2dec3f7863b10b6 0x128425789f10fd2 0x404427b867f1eca) (w 0xfd445685510346 0x26ca4f0c8ab113e 0xe2c22a89b38226 0x13a46d388a91006)))) (q (q (q (w 0x10d44f08f41199a 0x22b40d188210aa2 0x1156455889f07ea 0x160a274c4591295) (w 0x3d040d88d0f0c92 0x22b422a889d09d2 0x404444f854d07ea 0x160a1fac8ab086a)) (q (w 0x6c468784971892 0xfd429e84352022 0x125a22ac8ab083e 0x64c43e44e990b6) (w 0x22944518ebf0aa3 0xfd429e843509d2 0x115444e88ab083e 0x1156455863b1142))) (q (q (w 0xfd429e8435092d 0x1926734887c89d3 0x136424b889d1a7e 0xfd429e88ab086a) (w 0x1e2456f8b129297 0x252c41081db0a92 0xfd423784550c76 0x350a22ac41f1156)) (q (w 0x2fec304894b849a 0x176c6f5889706c2 0x195c2d383130c46 0x18ec5ed49e1915a) (w 0x290c33085bf13c2 0x1e1c3c5895512d6 0x152424b84990f12 0x107c29e843508de)))))) (q (q (q (q (q (w 0x76c22a88ad0cae 0x225a330c8ab07ea 0x1984267813b16c6 0x76c22a88ad2022) (w 0x3b6c3c4466187ea 0x2274286854513c3 0xfd423781db0cc2 0x38222a2c455115a)) (q (w 0x1e1c4b588210a1a 0x19844b4889c8cc3 0x2272330c8210a92 0x19840ea89691cba) (w 0x115445685451042 0x22ac1fa901108de 0xfd429e843509f6 0x12dc29e84de88ab))) (q (q (w 0x28122a2c3f5027e 0x1a4422f84ff03c6 0x198621a8497010e 0x62e22f818b09fd) (w 0x13c40e580b50389 0xe2c0c58f410932 0x1a14456850d126e 0x40443b781090cc2)) (q (w 0x1b5c22a853d086a 0x15243c3896b0f26 0x22ac1fa81db08de 0x143426088a0816b) (w 0x3564456863b1146 0xfd42d38c310c36 0x62e455836108aa 0x125c22fc41f09f5)))) (q (q (q (w 0x2d443e818b0933 0x76c2a487870a8a 0xfd429e843508de 0x14f422f40b5912e) (w 0x39720c5c43507ea 0x1a1445685030302 0x11bc05a818b09d2 0x115445583f50a7a)) (q (w 0x143453b8a26816b 0x22b434284968317 0x14f421a846f0316 0x2d422a88ab07ea) (w 0x10d41fa853d08be 0x62e21a8498816b 0x1a1445689e10a91 0x14f423784550316))) (q (q (w 0x20820c5c8ab07ea 0x62c22ac1db12d2 0x22ac1fa80b5113a 0x7cc73940b5a022) (w 0x27dc4b589228317 0x1ae403943f58bba 0x13066408d068933 0x13a629785351e81)) (q (w 0x18cc26583db0af9 0x13fe049844289e3 0x8541e6801f0961 0x15162ca8e648a07) (w 0x3e4a16ac2d50ce1 0xf4192457d80ea 0x282a330c403081a 0x11c42a046b983c6))))) (q (q (q (q (w 0x2d42ac49238a1e 0xef425640b58aba 0x4d41aa49e181da 0x282e80e81b0940b) (w 0x31942c085cd1711 0x25544fb8c8919f6 0x15843c487871286 0x2e2680287c296f7)) (q (w 0x382a5edc7e30b82 0x1347c94be98272 0x146c2908f409903 0x341e0468ca48a43) (w 0x9342ce82191321 0x264666284088433 0x247a705c09b0185 0x15c4566874f19ee))) (q (q (w 0x250c3a387931912 0x158436786d30dae 0x10e421f85568ae3 0x263e1c9898e923f) (w 0x1c6c0798a370eed 0x28de3c4899d0f26 0x1842174c2e907f1 0xf021fcc5dd1712)) (q (w 0x29ca017c02f087a 0x250c4ce83cb0b82 0xdf415a82be8783 0x18441168fe2857f) (w 0x2ccc0a4443d84d2 0x20a4073884694e7 0x1ee62bc87b89667 0x2e26040836b1ed5)))) (q (q (q (w 0x330a644c13b099d 0x1d6a661cb5f08c2 0xfc4789475b9752 0x274618089d09cbb) (w 0x399607e81050eb5 0x2c2e58180f31615 0x3c1644e8b03108d 0x23cc584c4a11611)) (q (w 0x1aac5444f1390a6 0x3dae17f8f448d57 0x19a4164842d1391 0x325c63283b5075e) (w 0x3ed60928fb4885b 0x2d32697c1f11a5d 0x344670681351a22 0x198a4f0c9e10969))) (q (q (w 0x35f27f1c3ad055a 0x12c27ffc1e909b6 0x5d40e350059c52 0xf6602a83d8a023) (w 0x25a2663c12f198d 0x7b459649698a5e 0x3d860f58f60965b 0x2e2252fc59514bd)) (q (w 0x367414d4b898b4e 0x367629c8f288537 0x3db22dac5b51955 0x78c5fb4cab801a) (w 0x2dfe1ee8b7e97ef 0x862609c3cb1825 0xbfc0354219800e 0x7660ec8b3480d7))))))) (q (q (q (q (q (q (w 0x3e9213fcdcd04fd 0x1c471b4b3581ea 0x2abe0ee8aae9c6f 0x2794cc5f2029) (w 0x317c21640018966 0x37942df8806885b 0x201e4aa83c50cd2 0x110622082c506fd)) (q (w 0x22b47738e29095d 0x3aa63448ea89c53 0x3b9e27b851f1ecd 0x3d9e6158c5f0825) (w 0x11b2606c52b1819 0x243ad4f6d8912 0x40560bb81731f4b 0x1efc209851105a9))) (q (q (w 0x35043c042d59e3a 0x19643324d418786 0x123c2448c949e3b 0x52c0878f9ca03b) (w 0x104c7139021829a 0x22f2811c50f18f2 0x1a403086a51f3a 0x44c69a48bda042)) (q (w 0x22c4546502183b6 0x3934351831b0c0a 0x4544ce84ad0042 0x336469a8789022e) (w 0xd2726c4a10a86 0x10cc1bf81a10576 0xaa42b75025886a 0x48c09687948553)))) (q (q (q (w 0x262e27b898aa04f 0x2bae1b1901915d5 0x36c44ae86db1cfd 0x522814c6d70e72) (w 0x2f42033c06701da 0x333a815c5251306 0xafc0e34ccf892a 0x34e06981730332)) (q (w 0x32b60ed8cad1529 0x14c4816c1e11a55 0x156421a855ca05f 0xef47138744a063) (w 0x128c25283190ea2 0x3dce0f98f728e8b 0x24ba819c12902d1 0x128411a83e106ee))) (q (q (w 0x16342ed8dea86ef 0x34a63198d28a06b 0x2d0281bcbf102d1 0x2cac0754b418a4a) (w 0x18d45934b2b8942 0x82443789e30ed2 0x2fbc4ee486f81de 0x5dc27b84f493bb)) (q (w 0x1c9c39c8ed0964f 0x30ac37b876897df 0x339e2f98ce68def 0x35625aac17716a9) (w 0x14c433f4ed18be6 0x44402f8cbca073 0x14e429d4cbd846e 0x40ee0f38fb48a77))))) (q (q (q (q (w 0x12bc25184a50771 0x48c602503d896a 0xfc42694c0589ae 0x41061ff89eea07f) (w 0x236a821c4a51e59 0x37a44be5045839e 0x33526f4c5e907be 0x1cf44f886b50fd2)) (q (w 0x15ec1de832504da 0x2b3423c8473007e 0x1c4c30881491936 0x1bd43a187c30c2e) (w 0xf042e083010d9e 0xef2192c0710796 0x287438943c18d5a 0x18f447a457b995e))) (q (q (w 0x1ab64378611913a 0xf063198cfb0781 0x2b2a35acf9d19e9 0x36c239eccfb0c66) (w 0x3e74615805f008a 0x1bdc5ab404581da 0xb341698045095e 0x1c0c4e48caf1d7a)) (q (w 0x142c25081db0826 0x1d7444b40458a0e 0x22ac81488ad0d0a 0x11f4282850d1152) (w 0x1da44ce87890a86 0x3cb40ed8899114a 0x98a02fc89d0942 0xb340388acb0a06)))) (q (q (q (w 0x1b9c3828caf1d7a 0x1bf464b8db10db6 0x226445287390dae 0x319425084af03b6) (w 0x32b44544263913a 0x3bac61588a31892 0x141c45588ad0826 0x150c282850d0a16)) (q (w 0x229413187750f26 0x37c02f81db1132 0x227425084af01da 0x36c47ec854284c7) (w 0x1fac3f486d71346 0x12bc06f80ed04c6 0x12840ed8899114a 0x51a131c05f113a))) (q (q (w 0x141c25c84131f3a 0x150c63280450a16 0x1e243f48c971b62 0x26744f887390dae) (w 0x229402f82630ed2 0x11644e81db1132 0x17e17b85cd1621 0x150c2838bad0a91)) (q (w 0x3d041fb8b2084c7 0xb4e4698e34859b 0xc0c7a2447d8b8e 0x185c20089c48a07) (w 0x1bf43ce87c70ae6 0x8143f587e50fce 0x81632b85c1156e 0x15ce2e088450c2d)))))) (q (q (q (q (q (w 0x1c4c5668bd91d85 0xc0437a87430f86 0x227c0d188211996 0x159456f857308fe) (w 0x44436d46178602 0x1d760ed85488def 0x185e45186171155 0x22ac0d18f89113d)) (q (w 0x250c80348458b82 0x170430b88450f86 0x1784118857e908b 0x113468f87029623) (w 0x1dcc1398dbd19aa 0x81462988091d6a 0x182c44c88a50cae 0xc0430b85790b82))) (q (q (w 0xc040ed8b16840b 0x812139c47f1042 0x1e8c80342058c8a 0x225c80d88aa889b) (w 0x113437e8713046a 0x8144568273113e 0x185c42288210602 0x3b456d42058b82)) (q (w 0x9ce2e687a901be 0x228c26a8d731139 0x225c1b6885b0caa 0x1a2c09f825d2036) (w 0x113610288a91156 0x2b7c26583db0f51 0x35cc44e852309aa 0x22ac2b28897046a)))) (q (q (q (w 0x2cac1398baa8c8b 0x159444c88a515be 0x1912139c56100e2 0x11342cd88a32036) (w 0x113610288a91156 0x19162bc87ef04e5 0x8dc3b9c99d13c1 0x2b343d485cb0e86)) (q (w 0x1ea62b080711756 0x37a43d483db1681 0x2294322889d15be 0x113445688ab0aca) (w 0x13540be8be28c8b 0x249c7a1417d8d16 0x267438989c50f53 0x1c43fc87f10dfa))) (q (q (w 0x36d437d89c49013 0x12e47ce83951392 0x339416a866f1cb2 0x16442ed822d1012) (w 0xf6c32b80710b16 0x81444c88a507c6 0x172c2de46fb9146 0x12fc0768f669013)) (q (w 0x25544a68927179a 0x2b343a18741133a 0x159456f88990df6 0x1bee32b84a11012) (w 0x144c566894f0975 0x227425086fb07ba 0x228c2cd8adf02fa 0x22ac22688ad0c8a))))) (q (q (q (q (w 0x113610288a90aca 0x2b42322c9b30d01 0x253e45486fb840a 0x2b7c6bd49b390b6) (w 0x253c2cd868b0c76 0x1ac44f880303d6 0x22b41c983150a1a 0x44c6b988a31366)) (q (w 0x1312035c13f112e 0x404c131494f8642 0x1cdc11c89b39346 0x44c17a8ebd0db2) (w 0x26cc39b423983b6 0x1c843c549b38226 0x253c6a8870704c6 0x225c11c811303b6))) (q (q (w 0x26ca11cc8a51132 0x8e439787330076 0x44c44c88a503b6 0x1bec43e403b912e) (w 0x2fec6b642399cd2 0x1bee7ce8db484c7 0x1c861c781d71455 0x315a185c3110615)) (q (w 0x18a42df85db1aee 0x200c24a830b0c56 0x21741ba838f0e42 0x22a434581a31042) (w 0x2b421bac6570472 0x216c4568375089a 0x22a40d188210b36 0x1136734887d0472)))) (q (q (q (w 0x3de44b180971401 0x26c40598109159e 0xbfc36b86c11652 0x2b14401874b03ae) (w 0x11bc24a848f199a 0x1c863f7882100e2 0x85411882af0161 0x1bf4360826b04d2)) (q (w 0x17e43228e3a8163 0x24bc1dc8511115a 0x2c43a5877501d6 0x1b6c34e86e70d7a) (w 0x226445280ed01be 0x111465e84a100e2 0x3b9c7a08ebf167a 0x2c64b184a100e2))) (q (q (w 0x20fc7b2854b1459 0x320c80442159042 0x1ce436b86fd05f6 0x22b43ba810d06ea) (w 0x1414295892f16ce 0x22940f280b11c9e 0x228c3f7868b1132 0x8e445487210942)) (q (w 0x1c40eb821505fe 0x68c734887d1042 0x3d041888d068163 0x21747738bf71c9e) (w 0x73c10a423183d6 0x228210ac821107e 0x33b413986090fba 0x14a4456808f06ea)))))))) (q (q (q (q (q (q (q (w 0x1c84345852b12c6 0x200c0f582391152 0x8543f788a30162 0x39a443e882100e2) (w 0x2c942bb426b8346 0x312c7b680bf0c32 0x284450808b004a 0x4c47a08ebf0f2e)) (q (w 0x8c472783d9026e 0x854773826b016a 0x1c84058880303d6 0x1c411c88a90d16) (w 0x39a443e81a31042 0x21f2058c44d1146 0x16844508e691332 0x1ac11c88a90162))) (q (q (w 0x39a443e81a31042 0x14840f280b480d7 0x1ac44e84d50d16 0x155420f85008163) (w 0x227426a868b0a42 0xb32058c0b100d6 0x13547a08c0702fa 0x2c405ac06b113a)) (q (w 0x13540be8ee88163 0x2c420a806b113a 0x123c24480b48163 0x135469340b18162) (w 0x2c4454806b113a 0x2d636d870480d7 0x22b4058883b1151 0x133a035c06b0d0e)))) (q (q (q (w 0x141453540b197d2 0x68e297845482fb 0x107c42d83f71a1d 0x8545b188ac842b) (w 0x1ac44f81a30006 0x2fa40be84ce8463 0x227c0d186570726 0x282c10a417d80d6)) (q (w 0x1064118817d115a 0x18ec5d788a082fb 0x1ac44f8d0f07b6 0x85441d88ac842b) (w 0x303a0bec17d1152 0x27fc2688a6b03b6 0xe4c32b841507ee 0x408a10ac06b113e))) (q (q (w 0x2dec06f8a190ae2 0x76c0db89fb11b2 0x4a4265882107b6 0x22644528dcd0212) (w 0x1114035889f0726 0x2b7c10a8f4109d2 0x5f4451863b1142 0xfb44ff41b78006)) (q (w 0x22f210ac06b113e 0x1b3a118c7690dae 0x9ae45e82399626 0x2b7c26781291042) (w 0x18ec44c88a50826 0x143c10a80090852 0x5f44fd8a6b0a0a 0x1ac44f86570726))))) (q (q (q (q (w 0x4a4765417d836e 0x754410883f06d6 0x227c0be81b783b6 0x6dc44f417d80d6) (w 0x1a8c7d741b780d6 0x364c0a580df00c2 0x2a4c3c987390dae 0x10542fc8aa081bf)) (q (w 0x132c1fb85830c76 0x169c42d86850006 0x133c08480df1152 0x229429b89d31042) (w 0x5c035889f1132 0x5f60db817d115a 0xd845db813b1a89 0x5f60be88970006))) (q (q (w 0x2d3474184611a21 0x5f41b08e0d0f2e 0x2c60be80b0836f 0xdac73942158a6e) (w 0x76c0ee88211006 0x195c1c98a6b039a 0x227c2648215115a 0x14140db889700d6)) (q (w 0x2fa426840b18162 0x2082058c17d0162 0x268c2a181db103a 0x14dc45689cd0fee) (w 0x5f6282806b113e 0x5f60be8c6f112d 0x290c56885651aa9 0x20840ed85430f16)))) (q (q (q (w 0x2c443e806b113e 0x3da0dbc17d0a0a 0x82c20484a500c6 0x304c5218acb1592) (w 0x2a443c4878b133a 0x1ac44f8adf0a86 0x1414058887d0aca 0x22b432b817d07b6)) (q (w 0x8560db813f0a6e 0x16c2048b130e85 0x32041ed885d1dae 0x20fc249808f15be) (w 0x7740ea8f411006 0x22a410a81cd0346 0x1ac44f8565040a 0x132423080b110fa))) (q (q (w 0x5f656881b702fa 0x68e3fc8739131d 0x2084094817d099d 0x42411c814a836f) (w 0x76c0388adf099e 0x85620a845e840b 0x1ac44f817d0409 0x18ec058887d036e)) (q (w 0x5f631d8ade8163 0x228c58f82c110f9 0x2a4c3c58a431d82 0x5f4058889d03b6) (w 0x22a4035889f08fe 0xe347118d82836f 0x2dfc44c81db0722 0x227c0ed81131b02)))))) (q (q (q (q (q (w 0x225c01dc03b00d6 0x2274035889f036e 0x373a0dbc8a90162 0x44c7f788ad10b6) (w 0x2274035889f112e 0x18ec45081b70162 0x12b44cf8542840b 0x30c445684a10a1a)) (q (w 0x227c0ed820506c2 0x5f4058889d00d6 0x11443e41b7836e 0x2c4035889f036e) (w 0x30c469f887c808b 0x22720dbc0b1113a 0x35f2102c0b11cd2 0x21f4037880303ce))) (q (q (w 0x1144108897040a 0x2114568420580b6 0x154402288210473 0x9ce058889d114a) (w 0x26344518ebf15a1 0x9cc45481b710b6 0x227c1028ead115a 0x2084058889d00d6)) (q (w 0x7547194205808a 0xabe5bb879284e7 0x2632166c1d51741 0xbee02288210472) (w 0x188a0d1c1a3144d 0x13cc61485a10ba6 0x141417788a10bb6 0x33041348c191e62)))) (q (q (q (w 0x1d2c3a086fd13ee 0x1fbc342820510ba 0x228c11a80b1113a 0x20844c68a2310b6) (w 0x5f42044375808a 0xdd642d87ef06ea 0x22a410280b1113a 0x3ab445643d985f6)) (q (w 0x2274035889f07b2 0xf660228a230162 0x1021bac3751159 0x12b4257893907a6) (w 0x12843a4899d147a 0x208470487f10fe6 0x1ac44f850d008a 0x2ab2020c0b1113a))) (q (q (w 0x12840db88a908fe 0x22840be8041115a 0x2c444e83d9040a 0x10631d806b113e) (w 0x1163c4862f14ad 0x7547e981b71159 0x227c058889d0082 0x9cc568417d80d6)) (q (w 0x1ac44f817d1152 0xe4c430417d8082 0x22a47e98374836f 0x1040ea817d05f6) (w 0x227c058889d040a 0x8e4454404180d6 0x10426c889d1a7e 0x12f401088ca8163))))) (q (q (q (q (w 0x267451e8967095a 0xa9c54b87f10fe6 0xf741f081271e92 0x34ec44b8a2307c6) (w 0x143475687491522 0x1ac44f813f0cae 0x10426c889d0942 0x816160889682fb)) (q (w 0x5f445680b10c91 0x2c602084d9113a 0x1ac44f833b0075 0x18ec30b88a08077) (w 0x22a401d820510fa 0x22742bc882110b6 0x227c28684248077 0x176c671417d80d6))) (q (q (w 0x5f4454859b1ab2 0xec45686570a1a 0x227c41081db113a 0x25ac600403b80d6) (w 0x150c45487870b36 0x1ac44f81db1a76 0x8163c48a1882fb 0x28141878e870f2d)) (q (w 0x4ec1b0824d0502 0x104a11cc59b10ba 0x1b5c63d8281917a 0x225c6f587f90fe2) (w 0x227c0ed8899114a 0x28aa17dc65700d6 0x239c23b8c751b7a 0x8e443e807100be)))) (q (q (q (w 0x35642ed82fb1cba 0x38cc1e588a90b36 0x143c0ed8899114a 0x227c410817d0a12) (w 0xec4568ad100d6 0xbd41c88ebc8077 0x7406f8b050e02 0x31943c9873919ae)) (q (w 0x76c549878912aa 0x22a47198ad081bf 0x20840ed803b10b6 0x38ca01dc06b113e) (w 0x1ac44f817d83b6 0xee058803a8473 0x2e7c30385830571 0xe7c15186470c86))) (q (q (w 0x19ac09d83531f0a 0x81663d82048573 0x104c15c826b112d 0x30dc282850f0a12) (w 0x137c71988a9040a 0x2264452885d15be 0x2c441081db0082 0xec450806b113e)) (q (w 0x200a135c0410c96 0x16fc648875d19f2 0x26742de87470f12 0x196449384a30eca) (w 0x1944329806b113e 0xf7c57d40418082 0xf9408e42b988e2 0x1dbc56688db0196))))))) (q (q (q (q (q (q (w 0x1d1c038833b1906 0x1d9443e836d0dae 0x226449380410ed2 0x1ac44f882103b6) (w 0x3e7482088da8083 0x1e342a1411d87ca 0x21f456685190e8e 0x15c445e889706c2)) (q (w 0x104c37f877f023a 0x2b7c10282b90082 0x229425b82391152 0x2c441081db1132) (w 0x228c450806b113e 0x2a543dc40418076 0x1d1c4fb878d023b 0x12a413e42fb8e82))) (q (q (w 0x1d3c0308e2711e2 0x1d4417d80eb0812 0xae42b08899114a 0x3ae035889f03b6) (w 0x9f623b85cb1025 0xbee28384a71341 0x9f420986e901d5 0x158444c88a50572)) (q (w 0x1ac44f81db05f6 0x9f671b878681d7 0x11c42a1811302de 0xdd62b0850b16fe) (w 0x25343d587870239 0x11fc273411d8ee2 0x4747168e2702de 0xdd420987511856)))) (q (q (q (w 0xbec07583c9079e 0x227c0ed8899114a 0x2274075c7ef00d6 0x228405888210082) (w 0x2082020c03b1146 0xec45180b101d6 0x1e24030877281d7 0x4760ed875d11ce)) (q (w 0x5be2d383130455 0x27dc3a387451595 0x1b3436980ed133a 0x15843b788d90d9e) (w 0xde437e857a8457 0xef436d87690ebe 0x42c08780ed13c2 0x225c11588db046a))) (q (q (w 0x21f4038805f1972 0x11bc240880302de 0x81434282b9023a 0x227411c88a915be) (w 0x9ac456804101d6 0x20840ed8899114a 0x1584035889f0162 0x18ec01d88a31142)) (q (w 0x1062f08b148077 0x3ada035c08d1701 0x10b42a440b181fe 0x3b61c886a081d7) (w 0x3aa08ec5c905f1 0x5be0ea8d170a0e 0x22aa115c41f19b9 0x1194453403b8076))))) (q (q (q (q (w 0x9ae2bb88ea8473 0x3ea215cc527179d 0x26ac19642f98a4e 0x33b21bac0f30636) (w 0x27c0f181c70322 0xde62f98ef88323 0x58c0b2808106dd 0xf3e0928fd48793)) (q (w 0xa9464a853b0ead 0x7240ba817702e6 0xf3c0f1886d137e 0x24421ecc08f011a) (w 0x3e141ce88b7144e 0x14a464a441990da 0x14bc64a44258a3e 0x2594262442d8a6a))) (q (q (w 0x11360ed89610a1a 0xb7205cc0b908d9 0x2ec23642dd8916 0x2ee488860305da) (w 0x408205cc04d0171 0x2cdc48742ed8942 0x2b9c01d8d350212 0xbb445b8f8503b6)) (q (w 0x1284282808d10da 0x109447c842d11d6 0x1d43ab42ed811e 0x78c0e083d902e6) (w 0xf3c047842d084a 0xf6604582ed105a 0x6d43ab80f901ad 0xbb441683cf0136)))) (q (q (q (w 0x307448842ed8116 0x1fc44aa886d073a 0x23417683d90832 0x10b4475842511f2) (w 0x65c59842ed811e 0x3254152875702f6 0x21b4050809f0136 0xbb4045808f011a)) (q (w 0x23e467f80ba82f7 0x14c45b88eb05ba 0x4dc09c804900aa 0xa940848c950eae) (w 0x40440e4817702e6 0x78c436817b038e 0xbb4045808f011a 0x20b47f788ea80a7))) (q (q (w 0x16447c83cf0272 0x2e406284590916 0xa941d382e105b6 0xe744888f85116e) (w 0x1bec209405990da 0x19bc3f887f715ea 0x122c288846d0bb6 0x3fbc47c8657062a)) (q (w 0x4e441688eb0942 0x3b545368109079e 0x24242228059053e 0x3e1445b838b119a) (w 0xdc436839d1222 0x5dc17684f480b3 0x22dc7f788f909ee 0x14c1ce89111f0a)))))) (q (q (q (q (q (w 0x23c64a886d011a 0x1fa419089528173 0x2ee7d88db50686 0x4e441680b911d5) (w 0x32540bb81c3079e 0x22c04781e300b2 0x166046805305da 0x24246b981431111)) (q (w 0x243c31e8f688173 0xb4405d85b48287 0x1fa43fb8fe30cde 0xc8405c8db50e6e) (w 0x3ec474c8343068e 0xc5428885130286 0x4cc41688eb0cae 0x5cc0e18109079e))) (q (q (w 0x78c46680590eae 0x22dc1c582ed0116 0x14c1ce89111f0a 0x13d202cc86d011a) (w 0x32543ab80d7032a 0x6e4050809b0366 0x22c176805300b2 0x3e47be4053811e)) (q (w 0x3f405cc03b00b3 0x272417a87b48177 0x5ee573803a8287 0x30cc4b58e9d11d5) (w 0x6561c58c1d0fbe 0x11fc1d689a50a81 0x241c624890d0602 0x2b0434e8e9106ee)))) (q (q (q (w 0xc6c46689090942 0xa7e26c84ce832f 0x3d4487819711d6 0x20b4040888914a2) (w 0x10a421a80c715ce 0xb6e6fe88f90192 0x297216ec969121d 0x1da4176c71b17de)) (q (w 0x3d425081971e5a 0xdac777431594a2 0xc8418a88888643 0x20b416e88eb121e) (w 0x22dc16d8c9515ce 0x23e40ca89110746 0xe1415f8dfd0076 0x6fc05d81990336))) (q (q (w 0x78c43680a1013e 0xe2c0b980c900a6 0x10d422d8c94832b 0x66c15f84ef0186) (w 0x70c05d886d0332 0x5cc02981e3032a 0x6562458dfc8177 0xe1c4a88e990075)) (q (w 0x24440a5839d0d9a 0x65447c844d03b6 0x23ac05e80c300b6 0x20b406988b70336) (w 0x4c4068813301aa 0x4241e781b9037a 0x78c436838b0176 0xe1205dc17300a6))))) (q (q (q (q (w 0x408401d85051d3e 0x78c43684a106e2 0x28429481c681ab 0x23ac06a88f91bfa) (w 0x4cc41688b70336 0x78c1e7813101a2 0x34605d817300a6 0x1c9c55f838d0685)) (q (w 0x24e453d8775045e 0x2cfa06ac4a10636 0x22c419f86050406 0x3d406a831b0752) (w 0x37d454440d594a2 0x1da43ba8793095a 0x1a8c06a82ed0942 0xc8407a8889183e))) (q (q (w 0x1284726890f14a2 0x3240c088cd1212 0xc6c47c8ae7105a 0x14dc80f89108193) (w 0x32628280c911d6 0x32445b8349121d 0x7146fe8ae7105a 0x27c1c2803b0142)) (q (w 0x21b40f181730382 0x32402c819a8193 0x70404f83850076 0x14c0f1886d01a2) (w 0x66202cc0bb02e6 0x5cc02c896f0172 0x243a02cc05303c6 0x20b4573803b0c7a)))) (q (q (q (w 0x3254245857d0173 0x2ee0f284f709f2 0x34c3ab807b0171 0x2fc43684250186) (w 0x325405081e50916 0x2ec02984f709f2 0x75c425880f00a6 0x33243ad40b9839e)) (q (w 0x3261918bf48177 0x26743bb862f14b5 0x1d9a068c5490f12 0x143471f40d38cae) (w 0x65628f8b2681ab 0x32120dec52d099d 0x35e47bd41bf96b6 0x4d43ad41c184b2))) (q (q (w 0x1241a7422f827a 0x2aac1d640498096 0xb76573882285b7 0x1f0c18ac8071625) (w 0x150a190c3011c1e 0x2b9c41a43239c0a 0xdc61a684d0867f 0x221bbc5311a55)) (q (w 0x18c433143a787aa 0xf562318ede879f 0xdfa1ecc00316bd 0x19dc32a441983ca) (w 0x118c1cc82e9098e 0xd443ec858d11a2 0xba612683610b3e 0x2b24212cad3188d))))))))) (q (q (q (q (q (q (q (q (w 0x10b62e084d91e96 0x22dc2168b3b1165 0xba445f863d0c76 0x2ebc28a8862885b) (w 0x22ec0c988b3089b 0x10b445f863b116e 0x12c222ac2e9116a 0x3c3222fcf4b15e6)) (q (w 0x3645e244619e6a 0x18cc402845f1ee6 0x1e743e3856d0fc6 0x31843f287e7135a) (w 0x1a1c2e088c315e6 0x22dc2cf86550c7a 0x2b9c73e44638c76 0x115423183670076))) (q (q (w 0xba617488bf085a 0xea216c4910abd 0x118e31e84558d36 0x18f431d8455116d) (w 0x119645f82e910fe 0x27c45ef87e918f9 0x26b477a446d8eca 0x3bd2253cc610fca)) (q (w 0x34b444283cb08da 0x12a634d85c105d2 0x1ec40083cb189d 0x3f2c0b5887300b6) (w 0x364079883d03de 0x1a6c40f83630952 0xea254c46505d2 0x12a625484b18c7a)))) (q (q (q (w 0x2fcc5f0833d1751 0x212c09381ef06c6 0x12c469688eb1716 0x119431d84a9105a) (w 0x20b4231881e8953 0x18ec25484db097b 0x18bc50944a985d2 0x11b413644c58c6e)) (q (w 0xcb2236c5c10796 0x131423643cf879e 0x12a2236c5c101de 0x35aa254c4b115ce) (w 0x212a212c5c1084a 0x2bfc75244c78d36 0x1d6c03d881505fe 0x353c0b5812100b6))) (q (q (w 0x214c06c81ef1f96 0x23cc250879f13ba 0x20d41b184db1a5a 0xec104886f0796) (w 0x4112264c891121a 0x18f426444e781d2 0x1194174863b0952 0x1cdc43a83508953)) (q (w 0x1dbc5a286d5045a 0x76c7e9892b13ce 0x18f401d8901121a 0xba444884650952) (w 0x2dd43f844c98c76 0x24ac1c5850d126e 0x20d448084570692 0xec448890d0992))))) (q (q (q (q (w 0xba423284a90c7a 0x3f7438c44c98c76 0x1c5c5ef86c889d3 0x2ea277c71913e2) (w 0x7b40b240bb845e 0x2c2c06c881510a6 0x13640978ad7155e 0x22444868209067e)) (q (w 0xec48084c911e6 0xba423284a90c7a 0x21bc486422f8c76 0x8bc1b188350076) (w 0xba431d88910c7a 0x24fc475422f88ca 0x1326117803b0d36 0x18ec416835d08a9))) (q (q (w 0x11941b1881f045e 0x1a6c41644f585d2 0xfb429a84d28a2b 0x149e437884a8a43) (w 0x119427a835d02f5 0x14ee0be888889eb 0x14ec40f84d90899 0x8bc174863b1112)) (q (w 0x3f3c05b8a048a77 0xa7e097829e8a97 0xa7c0d5c1ab0691 0x4bc2a580bb17c2) (w 0x2ee23284f509b2 0x18ec31e85150075 0x2ee05d822f0a76 0x18ec011c02302f5)))) (q (q (q (w 0x2ee05d853b096e 0xa7e31d83270992 0x353c090807b1751 0x2ea2264c16502d6) (w 0x49c7da8d6300b2 0x2abc06c880f03da 0x23ac4f2884b14a2 0xa7c34d847f105a)) (q (w 0x119411784f50176 0x18cc4ee429f8c76 0x2cec442446593c6 0xba431d829f1112) (w 0xb3205dc0bb045e 0x13d6180829f88fe 0x23e205dc0bb0961 0xba4117888708c6))) (q (q (w 0x2ee05d84a90c76 0x1bd41d78f2304cd 0xf2c11687c90e62 0x19545b4838b06aa) (w 0x20ac1b184d9025e 0x23e4104859b10de 0x8be05d88b50c76 0x195c779880905a9)) (q (w 0x216c79789051bb2 0x1f243a1876d0fe2 0x15e425083cb200a 0x82447e88c90c16) (w 0x23e405d822f11d2 0x8647c0422f8c76 0x1b440685630276 0x20ac7a989150d9e)))))) (q (q (q (q (q (w 0x281443b832710d2 0xb041b0824d0b36 0x8bc443863b11f2 0x1b625880bb116a) (w 0x3b7c20a84891541 0x166c31d858b0433 0x8be05d8be30d16 0xba65be85271035)) (q (w 0x393c27c80930351 0x6a60ca81e50012 0xba601d865705d1 0x25ac0a481fb1051) (w 0x1fac3ef86d7129a 0x18640608663149e 0x110c28281bb0b7e 0x9c2478e4f09f2))) (q (q (w 0x2406c802d0066 0xba40ca81e50352 0x135411785db0bea 0x42431d901917c6) (w 0x1a2c31e86570006 0x21bc41440338176 0xf5410c40c191d6 0x2a0425f41498d16)) (q (w 0x304250859107b6 0xd8c1a686570212 0x166c31e803b0066 0xce09d863b0176) (w 0x30627c84f70011 0x2f7c38c8d2914d1 0x82407989ed0666 0x210424480c08353)))) (q (q (q (w 0x2a8c0d489950ab2 0x195451a815115e6 0x18f401d82e50292 0x1a2c31d8033116e) (w 0x97400180bb0b36 0x17d409d83d88067 0x166c1a6858d0b22 0x73c41e41bb8176)) (q (w 0x1254282855b0182 0x51c5398939039a 0x1da43af86d7129a 0x207c44280ef1dea) (w 0x13542fa82c11112 0x6ec80c8be3045e 0x1a2c31d863d0076 0x2ec01980030212))) (q (q (w 0xec7a58a508377 0x6ec43f863d03ee 0x2ea019c0bb0066 0x2f8a0ddc033048e) (w 0x22541b0824d1a86 0xcc05d859b10b6 0x21bc41c41fb8376 0x862123c9110433)) (q (w 0x18f401d885b06c6 0xb9480c821885cb 0xec0fd885b1222 0x18ec01981bb0c7a) (w 0x91c44a40338176 0x52602a81488377 0x7ee45d819306d9 0x64c61242198c7a))))) (q (q (q (q (w 0x22ec10c8be30292 0x22cc05d859b0c76 0x4cc3c0421980da 0x166c0198219196e) (w 0x265210cc06d0176 0x48c7c58aa30912 0x54461280550786 0x217c10c81f72032)) (q (w 0xcc05d868b0b36 0x21bc3c8415180da 0x338409a87570eaa 0x16442c680550bea) (w 0x18f401d80330c76 0xd841b180bb0b36 0x271c3ab4135869a 0x94c7cf81311ace))) (q (q (w 0x13541cc8591045a 0x4d480c8be30292 0xcc0a8863d0076 0x1b405d859b0c76) (w 0x4d631e817a8067 0xf2c33787c90fe1 0xd4c1c58135105a 0x216c4c981bb0cae)) (q (w 0x18ec31e803b15d6 0xcc5f9822f0bb6 0x3bd20a4c06d0176 0x207c44480ef19b6) (w 0x195c2ed8149110a 0xd4c0dd822f0716 0x216c26a899317e6 0xcc575863b17c6)))) (q (q (q (w 0x2ec036863d0076 0x3bcc6ec82d48293 0x3cbc404900502a3 0x195c4d788290942) (w 0x20c4259860b0af2 0x1fc43b687430412 0x20b401d83cb0f92 0xcc575881f0c76)) (q (w 0xd8405d806d0c7a 0x4d442d88390292 0x1b431e803315d6 0x7ec45941498176) (w 0x1b4019813f135e 0x31ac230417b8292 0x195c01d88bb0112 0x1ce436b871b12d6))) (q (q (w 0x22cc77a87690ebe 0x21fc0bd8279128e 0x15e401d8f4b10de 0x52409f863b116e) (w 0x5ee31e806d0176 0x1db43f88d7f02a1 0xf2c4ee87c91012 0x54625086570412)) (q (w 0x3cec24784f91b65 0x21044598ae31dca 0x230c57981a902a2 0x18f443f885b0076) (w 0x5ec41181f709b6 0x52404488bb116e 0x15e4036868b0066 0xce05d860b0c76))))))) (q (q (q (q (q (q (w 0x2f7c20680630781 0xcaa036c3cb0e8e 0x546104814989de 0x22dc31b863d0076) (w 0x22dc1e586570736 0x2ec2bc82790c76 0x5ac26c88b282f7 0x2040f384a101b2)) (q (w 0x26b44028acb096a 0x19943c487e51c2a 0x9e41e586571626 0x2ec2bc88231cfa) (w 0x21fc31d88b70066 0x19520bdc13502f6 0x166c0bd83611296 0x37943f841fb8176))) (q (q (w 0x14f455442199c26 0x8be05d859b0066 0x190210cc2090431 0x22144758247961a) (w 0x1c6c4b589ad1c26 0x30743f587df0fca 0x29f447f89ba84a7 0x1bd43a184ef1e5e)) (q (w 0x23dc44a8b130412 0x94c4888925104e 0x12cc52880e301ea 0x8bc6a1822d027e) (w 0x18f401d863b0caa 0x176c42d81fb02f6 0x2ec2cd80331ab2 0x20b410c8828845f)))) (q (q (q (w 0x2b9c41c8363103e 0xec31d822f06c6 0x216c0fd817b0c7a 0x166c0198d590bb6) (w 0x172c3d442198176 0x26b453e892311fe 0x1e242778bff156a 0x8241e587e50dea)) (q (w 0x207c4168c1d16ea 0x6ec32b8ae70966 0x195426c8d43045a 0x18f401d80330c76) (w 0x216c0fd859b02f6 0x86425b83590176 0xcc05b8370845f 0x25b433940b782f6))) (q (q (w 0x14141c581bb183a 0x2dc09d84cf06ae 0x18ec11783630c96 0x7ec0bd863d0076) (w 0xcc6ac85db10b6 0x2de10c80bb0b36 0x6ee1e5820908c9 0x7ee2fa83ed0b1d)) (q (w 0x3fea10cc2c102f5 0x5ec1b18033025e 0xec2ed8252845f 0x3b84126863d1ab2) (w 0xd8c05d859b0c76 0x94e117803302f6 0x20a410c86ad1109 0x2c3210cc63b11d6))))) (q (q (q (q (w 0x13bc3f2832b135a 0x18f401d82090cca 0xe2c09d8b3684f3 0x18f458342c19456) (w 0x195c13c82d5903e 0x5ec1b08bb684f3 0x2224011882c85cb 0x94c10c82e504f2)) (q (w 0x1ffa10cc63b0066 0xf8c3ef80f50232 0x12cc3a4866514a2 0x2ec305857915ce) (w 0xcc32b82190a1a 0x49c54241198962 0x8245288e2901b2 0x17c210cc4a10076))) (q (q (w 0x225412689931d0e 0x356447b861d0432 0x4d441c8363045e 0xcc2cd817b0c7a) (w 0x1a1408c863b1222 0x2dc32180bb016e 0x2de73b88f68067 0x325c05dc7031821)) (q (w 0x319419d80891432 0xec05b8adc8233 0x3e5c01941358c7a 0x249c578875082f7) (w 0x1d1c5ef89f10e7a 0x1c4438b8719129a 0x2444413844b02f6 0xc6c09a863b1582)))) (q (q (q (w 0x2dc44a863d0076 0xcec04488f70942 0x54205bc9250066 0x298c01981358636) (w 0x5ee69680b682a3 0x5ec41c846d14c5 0x2dc2268a6282f7 0x2b9c41c4219920a)) (q (w 0x2dc10c84d9045f 0x204725417b82f6 0x3643c48e151032 0x2c0c5288b1310ae) (w 0xdac26c863b104e 0xc6c05b8ae71072 0x2de0a888950066 0x252438c89f10969))) (q (q (w 0x7dc413883901de 0x24ac05b89050c76 0xcc0a8889502f6 0x3c7407540b78962) (w 0x364407389d882a3 0x1cdc64b417b8636 0x86636786d512aa 0x50a129c38d129d)) (q (w 0x19a463285c10b8e 0xb1c7f9427985fa 0x14dc5f642c7875a 0x8b44b5903485cb) (w 0x195c60e8a1f0fbe 0xdc6116871c85d3 0x22c408b801f0d45 0x38f4195832d1f1a)))))) (q (q (q (q (q (w 0x1c9c38d8a67068a 0xe6618d833b0112 0x1f3c19885691789 0x19943f587df0e36) (w 0xb7c5e1433181e6 0x356c019439b8b82 0x23cc1b590188783 0x47c19e43d59052)) (q (w 0x7bc6ca897b0eb6 0xdac26d901910a6 0x18f401d83c11d1a 0x64a08fc3d50942) (w 0x47c1e0c8e911fa 0xba617480b6823f 0xc6c2cf86550d0e 0x1a1c74743d58066))) (q (q (w 0x16dc05b43d98b3e 0xcc18d84a107b2 0x3dcc40543d98076 0x223c541830301b2) (w 0x136c34380b70726 0x167c414836b1c3a 0x47c1e083d90066 0x18ec42543d98076)) (q (w 0x36546a78fd488c3 0xdac0f78fcb0c76 0x3cc230866701b2 0x136c33344638076) (w 0xe4c541446388c6 0xec01980b708c6 0x1a1c70e866688c7 0xf042cf83d908c6)))) (q (q (q (w 0x64a08fc63d023e 0x112c74843c198be 0x1f7c78b819287b3 0x1284019831b0782) (w 0xc0c47941938962 0x2dc39c885b076a 0x77470a8b630f26 0xdc405b43c18066)) (q (w 0xdc6019885b1712 0x1c6c1a28d9f14b9 0x199458987eb0e3e 0x294418d862f0956) (w 0x118c13a8ae088c7 0x7b40b088f30212 0xf04405808106e2 0xc6c7828a5101b2))) (q (q (w 0xdac2cf80330076 0x47e08f81930c7a 0x129400c803d0931 0x2d3c58d88e713de) (w 0xf0601f800086e3 0x1c6c6f386a7065e 0x118e18d83930e4e 0x47e08f81931051)) (q (w 0x4243398a4b1bcd 0xe4c26584d10a0a 0x118e23187f88327 0xf2c2ec86331429) (w 0x18ec41a882d0b82 0xc6c2cf82e910b6 0x1196019863d0076 0x1fac39383c11bcd))))) (q (q (q (q (w 0x12661c9871d183a 0xc6c1a183c10681 0x231a254c7270783 0x804018816b039a) (w 0x1fc743828905de 0x133c06681230eb6 0x216c68a86750996 0x1954019831b016e)) (q (w 0x167c1cb84d906d6 0xec1ea86908063 0x336335859f0caa 0x14146ca9027099d) (w 0x28a45268849039a 0x16341168b030cae 0x167c1b5831b1ab2 0xcc018839309b2))) (q (q (w 0x1414231867287ab 0x8041e18123099e 0x64c2c482851d0e 0x1a2c1ea85db0c3a) (w 0xe5c0188393019a 0x11941b584d90caa 0x167c019863d0076 0xc60fe811f096e)) (q (w 0x20a2066c12d0eb5 0x195c41584d5165e 0x195431e836c823f 0x1a2c2cd80330676) (w 0xdb642d80b68327 0x20ac0188193023e 0x20a208fc63b105a 0x64e41a84d51676)))) (q (q (q (w 0x2d743fd846f1bf1 0x64c3cd87c30fc6 0x223c05b86870796 0x20d42e083010066) (w 0x17ba0c9c031103e 0x64a1cbc3930722 0x20ac31d882d023e 0xd0c0648346823f)) (q (w 0x2da0c9c33b0112 0x26521e1c0330726 0x36aa1eac4db1306 0x3f6c3f144638bfa) (w 0x1a6c64a44658a06 0x7a41ea8cd11e8e 0x118c31e803b0a56 0x1a1c5ee885b0c76))) (q (q (w 0x115447c44ab8716 0x216c31d863d1202 0xf0c2558455910e 0x11521e1c031023e) (w 0xbb443544558062 0x140e31e803b0957 0xcc01888870786 0xeaa22ac455016e)) (q (w 0xeae0e681f31816 0x16d451d84eb06f5 0x11642c9437b88a6 0x3b9478944eb8bfa) (w 0xf542758cd11316 0x8b4084852b132a 0x1cc41d58a670686 0x3e5c38889d712a2)))))))) (q (q (q (q (q (w 0x216c343831b121a 0xcc1e184ab016e 0x18ec08f845509b6 0x166c42d82e88757) (w 0xcc18d83ab1122 0x33426742e98062 0xba617484b0819b 0x7343938f3702c9)) (q (w 0x17043f08c730fd6 0xeae54180d90cae 0xeac44482ed03f1 0x136c31d863d0076) (w 0x115432b803305d2 0x7e6018811f0786 0x31841d5c63b1111 0xcac2f28e6289d7))) (q (q (w 0x1c6c4b58de70d4e 0x13ac3f587df0e4e 0xec18d8a830956 0x15e432b81f906d2) (w 0xba4019833b0112 0x7e6018811f0786 0x15643aa80c11a61 0x148c6028e8b1b8e)) (q (w 0x3fcc196888501b2 0x3bf417a81cd0e36 0x1f8416d8c730fd6 0x170418d833b0112) (w 0xbd401f897285b7 0x299c1a1832b065a 0x1c9c38d83ad1aa2 0xc6c19d80890e72)))) (q (q (q (w 0x14563f5866889d7 0x170416d865b09d6 0x18ec2bc888d1112 0x136c343863d0076) (w 0x32c50e42db8066 0x22432d8a670686 0x81c332831b0676 0x25545dc832b065a)) (q (w 0x1cc4484895113ae 0xb6c5d3869b0e5e 0x18ec31e803b0636 0xcc17481f9016e) (w 0x47c22a80310786 0x33409184ce823f 0x2ba46098742819b 0x114c03687e683f3))) (q (q (w 0x218c13a8977188e 0x1b623f85c10796 0xb6e31d80310979 0xba605b83930a05) (w 0xcc018881f10b6 0x1a1467343c3906a 0x3b4405b4455816e 0xb6e16d83c2897b)) (q (w 0x35ba1e1c1e70af9 0x3ab422a44eb97d6 0x7f408f80330b36 0x16602c875a88ab) (w 0x66401a843b1fed 0x27c18b8c1b0342 0x3fc03d8a0d018e 0xc5e1e181e700b2))))) (q (q (q (q (w 0xc0418b829f1095 0xa7e29e8889121a 0xcc19d859709d5 0x115414f811f0062) (w 0xb6c1e1811f0062 0xc5e1c984aa853f 0x2dc42d84f51219 0x14c42581d516c6)) (q (w 0xcc14f863b1112 0x203a14fc11f0062 0xa7c31d8889155e 0xdb214fc11f0062) (w 0xcc01888890346 0x14f40558087023e 0x388c3094087823e 0xecc6328391072e))) (q (q (w 0x1e3439c89550f8e 0x142c28387930f12 0x2247268cd70a92 0xc04484846f0676) (w 0x11bc08f8579059a 0xc444483010066 0x172455f85148157 0x179a0d1c291051e)) (q (w 0x22439382ed18b2 0x65a147c31b0676 0x141c2e38e230722 0x319433485050a16) (w 0xa3c3c987eb0a82 0x294407180f50346 0x65e484833b0112 0x330c33e864d1c85)))) (q (q (q (w 0x35941ce8da90bfe 0x16403d82231a7a 0xec1b481011f6a 0x14c75680b7032e) (w 0x182c05581d51096 0x7f408f80330676 0x79c018888908de 0xb6c14f8087101e)) (q (w 0x1662988c4880a7 0x325402c8ead016d 0x14c486848d0926 0x47c0198087101e) (w 0x14e570863b053e 0x10dc314845b1965 0x1a1462480590be6 0x12ac4d480b705de))) (q (q (w 0x166c018888500a6 0x12f202cc0330636 0x166c08f80330726 0x21c02c84b0810f) (w 0x16403688f280b3 0x47c018888511de 0x4d4448405980a6 0xcc31e803b1676)) (q (w 0x2ae02c80530062 0x12ac3fc8739058d 0xcec0448a270e3a 0x47c019857906da) (w 0x12c4043805900a6 0x538156 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,767548818549701477222871900166),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,194065949990917),(17,1026874047126118425),(18,7674638256168252850309),(23,1613965),(24,136904701190168),(25,16711999542),(29,1474612),(32,34155954870285605894742048),(34,2891859),(36,855785096552194183),(39,1035923583082487951),(40,8191250689517230932103),(41,136904701558808),(43,1148550411634647175),(47,55528357437472),(51,1261030437330010117),(53,72845455256526777952116878),(54,508965038787928105),(66,92369178460297),(67,1121528813869064216),(68,1491011),(81,837764099563708551),(83,8301967182757513920662),(88,65287897924442826694860933),(90,262463237744553761984097722374),(91,139654688727166),(92,8412728729030459924505),(93,435579043755355389315240134569050794958880),(96,1013431426018943109),(100,262463237633895815541051154436),(102,8855437073259546484868),(104,436893147877081117),(105,69826236891198),(106,572010484828733460),(110,15089733919008555704326),(111,4169441595549603520537),(117,940940827135368202111934808096),(118,14352044305545041469484),(123,15717068780756244143063044),(131,98966516703367),(140,63145470000277654606856945555099426848),(142,1657386790648389673),(143,136904700592152),(161,18112881625602677411431079099358388268),(164,55528894382116),(168,114860940812422875428962336),(182,18610368442077862137924355328336510980),(183,940940827135368200462667366429),(184,63473212927221098099327446318045315116),(189,3209981195944173215769),(190,62129185759257),(191,549711270910478341008260219022),(193,999887088273317903),(194,2695489),(197,68010047175517984041123985),(200,596754201993243226928542097553),(201,767554863178799545422083964932),(202,15101288605),(209,2292174754797133215706132624064516),(210,7674638251220450508936),(212,454900949316870173),(213,1121518915043991705),(214,68007870329103000978653317),(216,122060287959175),(219,1441221706256932893),(221,55528894308372),(222,1148538315999994006),(223,7140250064340820585500923337580564),(224,569503199117631917162293690502),(236,53327991832593),(250,421967749017621098016838501415330152333316),(251,1121528813467279513),(252,3726679189439331467281),(253,8892375605649576943782),(254,1335320),(258,55531847393312),(264,10773132750418941878276),(265,10773348923201055662084),(266,15034196175),(268,18857959456),(273,828761848849604741),(276,9408911456361258516642),(277,9445881515601102094555),(279,139648178307125),(280,15090972416054921527321),(284,15436669071),(287,262460819745340580137078677510),(288,262462330902642123870004674578),(289,10847144912193109417990),(291,1531393204875075625),(297,32439284269078),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981531652230),(303,8302034751047588880529),(305,8818579599613415055528),(309,71335183610391405943095382),(310,186923755388948),(312,7584145509),(313,62129185759261),(314,7584129106),(315,127005875363990),(316,114852122304981473715306545),(317,1013431426018992285),(318,874016801191287238682191536137),(319,69521204589642911155667092),(320,5679337159514505195038023350485017),(327,8782545827965667751368703279775748),(329,38085258972461381534007340),(331,262472306053458114634320543810),(333,572019281995685941),(334,1477237307995709508),(336,53332622573600),(337,122060220711095),(338,102266259734690),(340,13134568224772871036973),(343,194071385940000),(345,9445881507354093748381),(348,77380661380305078804144288),(350,8301953676907440742550),(351,105016045478050),(352,9187446923244703047712),(354,8744747577974843482260),(357,136904230862944),(358,53331683049501),(359,436900846405025812),(361,59485244978705468047377955252112670764),(362,136900473192488),(366,100065759117365),(367,8255275109),(369,77077507516117049029140630),(370,1148536666665009284),(371,549711874340239876355876110484),(372,1144051210052362281),(373,131957436235919),(374,1950092727203307561),(376,1441221702901375008),(380,77380661380305079072579744),(381,436899197473046560),(389,1085469776657268881),(394,229263745523765),(395,69822679785513),(396,13209345994085242626116),(400,70126146655401488649986089),(401,436900844458508320),(402,279806489139345378544250462228),(408,36876222449874756990025757),(414,75263934134592488791523475),(415,131951596798005),(420,136901949841561),(428,7181353014),(438,136905372786814),(440,153824413319302792563012508918167363584016),(441,1116994424628510761),(442,2287643992259769401373),(443,9408825870374608806038),(444,9408924972110761935031),(445,37726371511525987513354182232515752180112603594796),(447,66497561681378247422673036),(449,8523538452),(450,851279847053607069),(452,13577375657532226019376),(460,130870131137938629398536230),(461,508962288733429789),(462,140200551743650),(467,1031444175261311109),(469,136900472766504),(475,80273342496835),(476,3911115110478472429574),(478,3911083585281550499844),(479,224307217989731),(480,93694924139367856106307605),(481,936832844864520327),(484,5030572426815351890409900714655889),(487,1711537190439657492),(488,7342632904284024488068),(490,77380439947316950245572761),(491,15302492357),(492,2150175607069896720337866548486150),(500,3800421137435417001991),(501,13503584177088541343790),(505,126458200178887),(506,15237582624166085443646),(507,126457663250566),(508,38387564223370526038982704),(510,2150170653798176453410861072367660),(515,1896059428286267400),(519,1116993874939814014),(520,15680304481935450497072),(521,15053020595190753755202),(523,923326993851793540),(524,68010194731457824743915660),(525,999917878962077849),(526,932334193106534532),(528,572019281996005463),(529,986377388634980484),(530,62129185202201),(531,77077876473534115019489430),(534,77379554481080115515359377),(542,7464659664773292103512009442926600),(544,72544293924459573616550036),(549,1787965339506745350),(550,972895724596142177),(552,572019280922140720),(555,140204444147865),(558,1153061707239268559),(559,102767107202295189834711094),(560,136899667460124),(561,9445881510652964102334),(562,62129185202193),(563,8818584112558756855958),(564,4401753353801517744990785513848969),(566,62129185398809),(574,59485244993562259971238458862919434284),(578,62128917037073),(579,2271892347914856037619194541916176),(588,4685860334530306703381),(590,22817726532),(591,13134545706772720951337),(595,572019281861730324),(596,130869393092517703228522517),(597,571991241227935785),(600,2039860),(601,548888),(608,108210298300759652438523911),(609,193521630584926),(610,59379198369812),(611,8412417921279389409308),(612,534845714311215542739106144369),(627,37385341706248),(628,20737466450),(630,22817759300),(631,20737466404),(632,108207052182773762571952211),(633,1153061708514443439),(634,62128916865053),(638,9445881519999886803046),(639,71334740861516989099909253),(656,127008023109782),(674,1085494519158989007),(675,968354193227153521),(697,62129185620016),(705,126457864577158),(706,1148554809278390456),(707,15237582624166085582910),(724,136354543165644),(725,1121528264248836264),(726,1117020816129425449),(733,8188108882),(743,13429734148748914237484),(747,8301958157414907936913),(748,7248584786),(753,4169401036213244305413),(758,1148522919614660648),(763,1085495069048692902),(765,9445881505701805949078),(768,1477242804748230673),(770,229251731570733),(774,122115602805093649527742570),(776,14362001460),(783,140754602959031),(796,968373436022988947),(807,572019282331607108),(814,2576170584952838601561957374214188),(815,1720444884026376251),(816,99143944944950097314693188),(819,136899399024664),(828,636378256888360177224578637959),(842,1751936540138848260),(843,8191210140627708854419),(844,1769950938648330244),(845,62129185398825),(847,508962289807171613),(848,1751958533056086060),(849,1823994134176776196),(850,1842008532686258180),(851,1396185707164639270),(852,27984830484),(853,4686022485559650861111),(854,963825851366187033),(855,1117016417478754461),(856,162730472669201),(857,1445717610041311280),(858,252565762797351157964472492038),(859,3449113),(860,67103315912816914985099409),(863,3481873),(864,3547409),(865,2150175607069896720337866682720260),(866,3186967),(869,3350807),(872,216190375977730056),(875,3547417),(876,2287643989510319243286),(878,3547421),(880,3318049),(882,3252517),(886,3252519),(887,140204377366732),(888,3350823),(891,14942254549157879668757),(892,67076048199709),(894,3547433),(896,1783483730447679532),(897,14942340130748496445506),(898,1819512527466643500),(899,1842030525603495980),(900,277330607474187983474303238160),(901,38387896273771049448300582),(903,968375087236587583),(905,1333091880732508185),(906,175925081907225),(909,3547445),(910,69822679785510),(915,3547447),(916,1121479877682978840),(917,31133566412661804285370376),(918,1153061707439792191),(924,3547457),(925,3318111),(926,195735887585357),(931,3481929),(932,69825498636358),(934,1878068121400131634),(936,14610298737421724516418),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,1143994578694602878),(941,131951194325124),(944,725141669192409158),(945,67076719362077),(949,123155503644725),(955,186922480082973),(956,963850593599782998),(957,311992929976338370547801489474),(960,819735405523927094),(961,1035908187637710950),(967,4685981961960037007408),(970,1008886589873487968),(973,229255422976068),(974,3449189),(978,3800484190579985793032),(981,3481959),(982,48851218183378343652283336667714215941),(984,277331515939669825596911108140),(986,2271899778577775274351287710793772),(988,59485508672314747789346716269643661378),(990,657604719426961424),(995,3481969),(996,1878056574514536489),(999,1860053722890649650),(1000,6247244621162274576897000062631940),(1001,136354073264332),(1002,21542379540),(1003,1116993323170717828),(1005,14056914439506230026321),(1009,202317723639825),(1014,1035890043883544624),(1027,1878128603330814005),(1028,67076987961421),(1042,1035946675980648595),(1043,139653278580805),(1049,38387195049768031000723464),(1064,4169459609947844509728),(1069,140204444623079),(1072,175928370511901),(1073,62129185759326),(1074,7584129041),(1079,55528894308377),(1080,208930027216973),(1085,11400551763843150684201),(1089,1220661),(1101,572019281995743280),(1111,1035949974583173326),(1112,1819512527802261548),(1123,238718271262851104),(1127,186921540362265),(1129,279808000370424893023302664236),(1130,8302007711856162185364),(1131,1657386792661942313),(1132,306262368525139988),(1133,306262368525123592),(1135,72845344589573134576918664),(1137,136349240836228),(1139,436893148883714056),(1144,881501563282706316697627066372),(1151,169328750534692),(1157,14093884496543895789647),(1162,229254952820761),(1167,8302034751047588905101),(1169,193522570109007),(1171,22817841243),(1175,1540287703718486098),(1176,12618036870511105556559),(1177,3579028655863706599444),(1178,6936804533563372576901),(1179,210015244501054),(1181,6383316631413488566420),(1182,391851654179627033),(1183,508960090045620249),(1184,1540300898462031959),(1185,3416421),(1186,34156213174253781957345348),(1190,3383639),(1192,3383607),(1194,3416445),(1195,3121505),(1196,572016532814282784),(1197,131401304367238),(1198,10330568524683647590420),(1199,14093884496544566927422),(1203,22817726484),(1204,136903896260761),(1205,3383679),(1207,6936791011218812985484),(1208,140200082071705),(1210,3121521),(1212,3800421121490753363990),(1214,1612349146651205702),(1215,1035927981732978822),(1216,59485103001829779119350833546369769476),(1218,194070111248406),(1219,3137889),(1220,314470926044064370817350746144),(1221,77379554490088964775714969),(1222,101715093651496),(1223,11806488217656794357777),(1224,12102064029678308982792),(1226,77380439947316950446899353),(1227,1148519072331514006),(1229,140200082071702),(1230,3416405),(1232,3579091736498885148704),(1233,3514721),(1235,508960090515382304),(1238,3449173),(1242,1720444884831944759),(1243,9408924972660719100111),(1244,3137857),(1245,262463237744567271133242507268),(1246,2629943),(1248,8191061518541202309262),(1249,1724940787072729168),(1250,1333121018059104264),(1252,262470492037476332793191841836),(1253,828762948092739719),(1254,210015244501047),(1255,4685981958110806417416),(1256,508929299827597332),(1257,140202229817497),(1258,7969700589106596290695),(1259,3416373),(1261,2793781),(1262,3726611635445726216212),(1263,2924885),(1267,140200082071575),(1268,118210788769887),(1269,229252738228244),(1271,436893148883714068),(1272,3514709),(1273,169880049975316),(1274,123709488152729),(1275,3383655),(1276,2941285),(1278,9445881507353825247385),(1281,140200014946457),(1283,1144000075715223573),(1284,56825896815999337094086801),(1286,7674552683927042113669),(1287,279253417023815712),(1288,3121461),(1290,62129185767492),(1291,140204444410009),(1292,193520556679200),(1293,15237506057473788264470),(1294,2150098843603716459575852614696964),(1296,69825498636310),(1298,4665503909834666873650400097124486),(1301,8523333664),(1302,186922815430681),(1303,65288783381671362859958405),(1304,210015244632123),(1305,8191327264456872239287),(1307,23689863197),(1308,2555860942180513008015369606545454),(1311,69824827482167),(1312,1724930340168548422),(1313,3449161),(1314,62129185169425),(1315,886432171481282684980134993958),(1316,4685981958109665935398),(1318,38387896201690914952200230),(1320,434196),(1321,421967749342159458715783104809592705564676),(1322,9408960997608910422173),(1324,67076719624272),(1325,67076719509536),(1326,169328482099236),(1327,1085494519158923462),(1328,56630687957060),(1329,139654687866980),(1330,508962289740283936),(1331,1396149973036736550),(1333,4686022487209387999264),(1334,76774980719648480066453646),(1335,7969822186296535220257),(1336,1477242804882251784),(1338,59380138115104),(1339,210562987049040),(1340,3514711),(1342,10920927384338698674214),(1343,3375226),(1347,8892267488468502978696),(1348,188022797295686),(1349,23689936928),(1350,53332622688288),(1351,187470423957529),(1352,67076719624221),(1353,193521630584864),(1354,193521630584857),(1355,945824577910313307724025806892),(1356,67076719624224),(1357,3984960646212917690376),(1358,13691822215),(1359,101717107875892),(1362,25994967578498026805706756),(1363,66497856833787026402869393),(1366,45085346005000),(1367,6509895697),(1368,4169401048307872350216),(1369,23958863980),(1371,208915397484589),(1372,3514697),(1373,77077876473537962840424601),(1374,2951794330158475034632),(1376,3210102794234831904775),(1377,120411020517526),(1379,572010485298741280),(1380,22817841172),(1381,22817841234),(1382,1477219165248233497),(1386,25504153620),(1387,3557064724),(1388,117661570228367),(1389,2150190453584585897409895756611588),(1392,136903559774294),(1394,572010484829044756),(1395,434201),(1396,1477234008655208465),(1397,75264524615064727682490518),(1398,9408839379524223475862),(1399,12101573072442370629639),(1403,228703787860036),(1404,56631627595863),(1406,22818234436),(1407,1337624619230076969),(1408,118209849516095),(1410,14647012062339038109700),(1411,98967321116697),(1412,47832312987677),(1413,434205),(1414,22817841203),(1415,1121528814003601508),(1416,13208377720165357707305),(1417,3416132),(1418,4169459609949052469280),(1420,508960088904695816),(1422,508960088770478100),(1425,68010194893606654997430422),(1428,2951794321361308139528),(1430,8117414155484079988869),(1433,7895909108658213396501),(1434,369324309858295813),(1435,1121500773102297238),(1436,186930197839892),(1437,7584129111),(1441,3481897),(1443,1261030437799796756),(1444,31133049903827740552118294),(1445,113260906021007),(1448,140203706269879),(1449,1148554806459539606),(1450,631421964071223011381980954781),(1451,369312763308326932),(1452,22818627666),(1456,11437445226701668032534),(1457,8523276320),(1458,27985395820),(1461,10920927384338228887560),(1462,4169428084752600719442),(1463,23019012164),(1464,1071984270166900942),(1465,62870636653085369849487502),(1466,229254952820777),(1468,23689863188),(1471,436896997912608790),(1473,140754602959038),(1474,9371909852130196578344),(1475,86321730322579),(1476,9187564009137426866321),(1477,5838905373),(1478,4868332964280174423327107244474504),(1479,176478126473248),(1480,8191327264457945718919),(1481,9187451426842921345172),(1482,486444290596577321),(1483,314470321470415540720478142508),(1484,8523497492),(1485,1400645875143065608),(1486,69824827072537),(1487,109413756493959),(1489,311992929939422362203222278210),(1490,136905304703076),(1491,175929444253737),(1492,80273342496881),(1496,136355548799063),(1497,846777897163235461),(1498,2924897),(1500,1387137825644060713),(1501,4538408008819061309486),(1502,56630687481876),(1503,34156213174254881670037540),(1504,229256362385485),(1506,59380272234516),(1507,549494686453440553),(1508,17114456239),(1509,9445746394413442785361),(1512,9445746394417134698656),(1513,77380144799408473029337248),(1514,77379554476576516559077533),(1515,130857386434599),(1517,508963389520248849),(1519,3481957),(1520,7969822190145161576581),(1522,126458199326803),(1523,1080981565830127687),(1526,999917878961782916),(1528,828762946817564807),(1529,1040432681274491015),(1531,67102135271651103778979985),(1532,7674638256168252801159),(1534,101167352111254),(1535,549494684440174633),(1537,1612349146651205670),(1538,1148541614467260563),(1540,13577375657532561612848),(1541,131951059410985),(1542,140203907670241),(1545,27985223716),(1546,9408668240540165488790),(1547,72846082459336082153635976),(1548,1612345298226176038),(1550,3113087),(1552,210015244632126),(1553,140754602934335),(1555,140202162569366),(1556,9445881505701738938530),(1558,136349105725449),(1559,175929444081696),(1561,118207835963539),(1562,118209647976595),(1563,69825498693664),(1564,1153061708514517214),(1565,1585336894333083680),(1566,1396163717401862163),(1567,1396149973036507155),(1568,140754602877111),(1569,4685909895567288541209),(1570,8191210140627239051399),(1574,13208332681418425950249),(1576,136354408882380),(1577,13208440776058035019846),(1578,62870636594536924620849285),(1580,11437373169107428777991),(1581,1603343596663906372),(1582,7969961814377993674887),(1583,3113067),(1584,208915733028965),(1585,2941239),(1586,3113019),(1587,15237582618667923464254),(1588,136353871487108),(1589,1720550988039798831),(1590,21476401329),(1592,140200014823574),(1593,67077457559584),(1594,122408425186410819356295234),(1595,9445746397716004733009),(1596,119688342092277903713206338),(1597,27985223757),(1599,1148554810352189630),(1603,4685936921012873895977),(1604,122060287959223),(1605,999920074092650643),(1606,1535794549719973938),(1607,175930383753248),(1609,7896021699202881994838),(1611,208928684482592),(1612,9408956497308086419646),(1614,118210252169382),(1615,972895727079120967),(1616,49183504813245866964854251157456994308),(1617,1153061708514443471),(1618,8892262985418631422092),(1619,968378385771470887),(1620,208930026954829),(1621,9445881505701604622486),(1623,1819512527466668073),(1624,1085495069048758447),(1626,855784546662424726),(1628,140202162454711),(1629,1148554808607039669),(1631,89467299877542882445697032),(1634,122060220317767),(1635,824242854582845526),(1639,72846082454832482526281868),(1641,122105418738546643587923990),(1643,7583670304),(1644,436900846404632596),(1647,56825896815999337094086789),(1650,210015244632158),(1652,7895895594564756512854),(1653,66498484090639526938181777),(1654,8892267488468502978700),(1655,9445881516150320627874),(1656,6493974569610130817159),(1657,1720444884228038750),(1659,12987985061900917964832),(1661,195719848542285),(1662,279253417023766550),(1664,108211847827261846859669536),(1665,614084758006532751171349880980),(1666,1396172513025081391),(1668,7424248318089935559901143877664806),(1669,10330541510782464761876),(1670,7748194942240954539450896461873196),(1673,1333088032240312328),(1675,193520556818461),(1676,572019282331623504),(1677,68010157747887788702957702),(1678,77075773283475643096572054),(1680,756688860172288040),(1681,1121496924073246873),(1682,633894821650777292973083459718),(1686,15101255833),(1687,77077913344508114605678737),(1689,7969822186296669437985),(1690,3579091736498884837398),(1691,999917878961954969),(1692,3137658),(1694,65288783476248604302254213),(1696,534855082711522775972787028022),(1698,1035946675980648582),(1699,67102135271651103980306574),(1700,972878684850626695),(1701,1612350795918622799),(1702,14093884491596093440062),(1703,7969822190145161560199),(1705,62870636653085369849487496),(1707,6198813158030546354216),(1709,45083668160541),(1710,1657386792661942317),(1711,9371702650813209567272),(1712,56631157776422),(1713,55616491367525793297211525),(1716,6678478045741919027240),(1717,186923754954777),(1719,1121527164602982497),(1720,684627416702812213),(1721,463918594066292761),(1722,463926292459585556),(1726,9187451426842921345160),(1727,15348082927576656674823),(1728,436899197472735254),(1730,62128917159968),(1731,186923352809492),(1732,12617964804669589348377),(1733,169328482099220),(1734,1148541614467506329),(1735,27917795376),(1739,616561847379731896039025410102),(1740,1585320400517308441),(1741,9408843893572164190248),(1742,1148531717184946326),(1744,8449455562006065258644),(1745,8782530966338594028248931724574726),(1746,74961370638297153993244804),(1747,1153061706366836926),(1748,9408654724793481052317),(1750,9445881516150522241214),(1751,77077913146324988097437841),(1755,169328347856925),(1756,436886549397905416),(1757,77077507502626044578029774),(1758,1819524075560099884),(1759,1153061708313141438),(1760,140203907621054),(1761,886453927976544622506294968343),(1762,572017632325910560),(1763,77379554463065167384281233),(1764,169881325289508),(1765,1860043277530087462),(1766,118761685901462),(1768,4501446951832146821140),(1769,77380144848956864352092305),(1770,9150274191577006022788),(1771,1148538315932745878),(1772,1842008535035191302),(1773,999917878962151559),(1774,30528992813381748808515604),(1775,1396185707164614678),(1776,8302034751047790600349),(1777,9408924968811555397777),(1778,27984830500),(1779,1396185707164639254),(1782,549711270947254737214635131022),(1783,767606847874518221259964350482),(1784,69823398966405338145874054),(1785,614085967227482249434072531092),(1787,8302034750497363517593),(1789,202317723713553),(1790,1013431426018943123),(1791,1116979029519540358),(1792,12685050031),(1793,195719848542244),(1795,57430765657729374349934679),(1797,7674638256168252833927),(1799,1657386792662081584),(1800,14094316844858177626215),(1802,23623114769),(1803,1148550411231920273),(1804,3113059),(1805,3911115115426409390098),(1807,9445746396616225054880),(1808,3726490030009114501128),(1809,34156176199688194714189870),(1810,13245334269153927553118),(1811,1787965337627672585),(1813,1540278906014343187),(1815,633900261816965561004399526040),(1816,8523653207),(1817,62129185759264),(1819,1022569605905532871670086443017),(1820,436899197472735252),(1821,1540287703248683030),(1822,1396163716931960851),(1824,65289927187903518518485139),(1826,140203236507823),(1827,1008890439305035872),(1828,981897982155816976),(1830,262472608248006008348652863516),(1831,77380144799411770892746909),(1832,1657386790648406055),(1833,1080989269927657559),(1834,999917878961578119),(1835,122060287959187),(1837,2576128491667288936085707345477676),(1839,314468810091802611547632033836),(1840,8191286718314249896081),(1842,1080963426908545158),(1843,1612345298024448007),(1845,8412679160296561352741),(1846,7637744768020833730696),(1847,262470492037476332792856092678),(1848,6247229765881803170348101124898822),(1850,99516339634323),(1852,9408915964910768808070),(1853,3800421137435282669590),(1855,14906410421715883860000),(1856,1477234009930588228),(1857,999917878961954963),(1858,463926290513469460),(1860,824258249356419222),(1861,67103352950413652806238343),(1864,119687567288493311217205314),(1865,1333127614860410916),(1866,1860040527677186103),(1867,77077876473537963310186646),(1869,13134536681430517702697),(1872,1612356293946564646),(1873,1148550411634647206),(1874,10920927384338698674184),(1875,1040435979809628329),(1876,1148550411634614491),(1877,968375087236694169),(1878,69825498636343),(1879,7969822190145161552008),(1880,11437445230550093045801),(1881,1715941284600668222),(1883,65287897906426778783719557),(1884,756690509506084885),(1885,77379554490089513927573649),(1887,56631627538473),(1890,819740897712709653),(1891,14647106643980540108804),(1892,1540282755446136851),(1893,6789163013784072274053),(1894,3800421122591674408982),(1895,10773132750418941878293),(1897,65289927187904618030112904),(1900,1612345298024652847),(1901,3416191),(1902,8523276336),(1905,1657386791655301168),(1906,1013430327178879126),(1909,8296352310013454361379438493581316),(1910,1603338098971156521),(1912,6125021676485269176348),(1914,186923755429908),(1915,1035913683047718933),(1917,136349710737540),(1918,92368641335345),(1919,10330361342607443001351),(1920,76774980719650129333895310),(1921,202326246514785),(1923,175925082054695),(1924,1387164214124421140),(1925,16644243509),(1927,25502294061),(1928,7748766889280406320438368174661726),(1929,8855401011470265655346),(1930,77380403125888047138930848),(1931,227056332455986),(1932,1657386792527716423),(1933,1387137825308483604),(1934,3113051),(1935,7305658333200229924999),(1936,1783520567308533806),(1938,762601289780520574314646487046),(1939,572019281995743273),(1940,1783634381123207200),(1941,104465954168995),(1942,22817685581),(1943,1477228511097069575),(1944,13208364209364596613161),(1945,180326282944580),(1947,1396198906136027189),(1948,27985223762),(1950,1153061707238965410),(1951,56631627538454),(1955,981897982156013608),(1958,59243416400319521383055493),(1959,208927879241764),(1960,53175367061162517051377537936527605766),(1962,1116979029653635204),(1963,702640708921819161),(1964,13577312604387119980577),(1965,3813849393540736296070471724484211554981560324),(1966,1540278906819895303),(1967,1603338098971279396),(1968,1013423728363749521),(1969,1153061707238465599),(1970,98966516727829),(1973,175924612145169),(1975,88520954478620),(1976,88520953921552),(1977,68010047175517984041107601),(1978,614085967227482262078724710548),(1979,756693258352263196),(1980,1013408883010633749),(1981,6494042131851214160008),(1983,8264848494286016135264),(1985,14315123785353289572356),(1986,105015642783906),(1987,1153061707239252167),(1990,1387164214124494893),(1991,202326179454993),(1992,243223518479818758),(1993,7674566190327542120583),(1994,1013398437112283152),(1995,1387164214258737193),(1996,77380661308242536427020448),(1997,1008906931979452512),(1998,1842008533156143110),(2000,8486204919017993150497),(2001,1117016417277452433),(2002,8855419053362740609158),(2003,55616233081574214498426901),(2005,549700692219197857197966205078),(2006,262463237744585288282276012038),(2009,136347965341748),(2010,6789122479188067098759),(2011,463926290647785513),(2012,1335348),(2013,15033172020),(2014,58492522465415955934092620724577951776),(2015,136351724003460),(2016,21103644623539124252712787714802597892),(2017,127006345191559),(2018,572019281996030039),(2019,228703116754952),(2020,136349912072213),(2022,594281345004011761899538546821),(2024,9187564043776003080376),(2025,69825498636320),(2027,55617266207344130883035289),(2031,23958691922),(2032,76775644667288107898036248),(2033,1711543788449021997),(2034,8302007711854148878472),(2035,226506979524625),(2036,85771571437601),(2037,1144014372185038888),(2038,8191210140627708829838),(2040,75263602088697211659665556),(2042,27985322085),(2044,4401748402645823513273701432918152),(2046,16710983780),(2047,1121520014555553928),(2048,169881325158420),(2049,7748415323678461416582051009650798),(2051,195720318345317),(2053,9445746396616157954208),(2054,1035947775090065607),(2055,6247261965319256779952525995556870),(2056,8191210155471317213326),(2058,8855365009064546492550),(2059,9187491959790866997396),(2061,140204444491959),(2062,8892357587952733921380),(2064,3579091736498885025817),(2066,4239531216986871672426098831982725),(2068,1072088113765389842375961215001),(2069,9445746394417134674080),(2070,8191340761509577040022),(2071,9408825870374407446678),(2072,9445746397715736666272),(2073,7969961814928219381896),(2075,65288783485255803557036167),(2076,140754602909886),(2077,828746454008995975),(2078,1531282152656896006),(2079,1040453574142902407),(2081,22817644563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40469e8d4f0a8d 0x16626c83691c82 0x12ac055c5c11111 0x2dc1c980d30c76) (w 0x7f406682e50a0a 0x14c26c80330062 0x34e31d84c6819b 0x73401880b1107a)) (q (w 0x14c26c811f03aa 0x1a6c31d880e826b 0x4a406681351002 0x47c0ee80530062) (w 0x35bc2ed8320819b 0x207c34d882d0b2e 0x47c018803b019a 0xb9417440cd8c7a))) (q (q (w 0x205426c81290162 0x33441a889110a6 0xcc0e681d503ba 0x14c0fe811f0062) (w 0xc5c4e980b6819b 0x14c26c80330076 0x14a09ac0311122 0x2ac6394197942e)) (q (w 0xe4c32b863b0956 0xec09a8197016e 0x33401980310c7a 0x199c418806c8157) (w 0x2ac40f8835023e 0x3e4619406d8062 0xf0c0618417036a 0x2c4249808f099e)))) (q (q (q (w 0x13644b481291e8e 0x207c400883d03f6 0x7f438e84ab045a 0x734430859b00a6) (w 0xeb417783af03ba 0x21c31e803b023e 0x2ae019803100da 0xdea061c85b00d9)) (q (w 0x19bc7c6842905a2 0x25ac4eb8f47126e 0x1cbc39881fb12d2 0x2ac116888d103e) (w 0x2dc32b871d0956 0x18f401d831b0186 0xc419d80890af2 0x166c30580530066))) (q (q (w 0xeaa029c06d010e 0xc431e803b0956 0x14c03680870066 0xea018c06d06da) (w 0x7544f7403380b2 0x27c1d281c680a7 0x36a41c28a0880b3 0x1b607e817300b2)) (q (w 0x1640cc808d1b51 0x2ae0338192810f 0x13dc05bc00f1f49 0x2da061c4f91bfa) (w 0x7c421640b78026 0x47e2e0864e819b 0x1d0c2398f190805 0xf1c72d41358f86))))) (q (q (q (q (w 0x66c045849a832f 0xa5a0fdc003202a 0xf2c08f429188a6 0xcec04480de823f) (w 0xa5e32b876281bf 0xc20dfc1d1037d 0x2da018c4b115ce 0x3342ac8e1f0a3a)) (q (w 0x132c7c388ae853f 0xb461b3803a858f 0x140216dc5c10cd1 0x10542aa855d03de) (w 0x158450a42e9883e 0xd9e1c98cfc8643 0x2efa1b6c1cf1ead 0xdee17e85c5041a))) (q (q (w 0x19521cbc2351d25 0x3b2216c0310b56 0x32c79240ed871a 0x299c1a186a1047a) (w 0xeb439789511a0a 0x7c10986e301da 0x10de18d832b065a 0x1cc430a872d0759)) (q (w 0x115638b89d70f8e 0x10da22dc51f1315 0xc0c15383cb08aa 0x2244400839d14c2) (w 0x3d1c244848b1b4e 0x14ac4fe83d508de 0x7bc42c888d1102 0x136c018888b08b6)))) (q (q (q (w 0x26542448f46886f 0x1aac448850507aa 0x10dc44a86570536 0x222c1f084db08b6) (w 0x3cfa1eac1ef0062 0x10b44448aeb0212 0xf5443f83630c76 0xc9c018888b09b6)) (q (w 0x2f8481b875a87ab 0x21fc1b18127067a 0x1a2c44a88910536 0x222c26d83d50d0e) (w 0xcf625881ef0062 0x3321eacb0b0961 0x2f547a3842d89f2 0x358a21bc4d51b8e))) (q (q (w 0x137a22ac1e3024e 0xc2c012445b9972 0x12ae5e98f468937 0x8ae018851d0455) (w 0x377225eca7719e5 0x1502107c3d3041e 0x366a1e9c4750a16 0x14e473044758a72)) (q (w 0x8ec11e80b4898f 0x3140128082816b 0x2f4026858289bf 0x13611c808d16e6) (w 0x3ae44678d0b0a91 0x145a275c83d027e 0x7c421b45039e3a 0x14566528f46886f)))))) (q (q (q (q (q (w 0x18f45838a17103d 0x149e29b8f3c8a2f 0x23c1e188250ea9 0x20f440080b10926) (w 0xc40e681d503ba 0x3faa29cc12909b2 0x14e4515838b0692 0x145c44a8ae7103e)) (q (w 0x397c25e45178962 0x225225ec47f1312 0x21fc1ae84bd08b6 0x76c06f8b0719ae) (w 0x223444084d9103e 0x224429e80311116 0x37c65d887e88b7 0x2e8a29ccb07111a))) (q (q (w 0x14e444a453b9b0e 0x335c25e85171122 0x222c446888103b6 0x10a428b88910062) (w 0x3ddc06c8ff0897b 0xa6c5858a5110fe 0x222c31e803b0252 0x3dda29cc8910062)) (q (w 0x5a477e847f059a 0xc41fb8e551a92 0x151e29b8129099a 0x3ddc06c8e8b07ed) (w 0x151c4c68b0b14a2 0x225429b8129099a 0x224420a80310a72 0x207c214851708b6)))) (q (q (q (w 0x2d4c5c244bd897a 0x1b3a28bc87f0212 0x69405845398d52 0xad43aa807b204a) (w 0x66c0d0837f02e6 0x39ea0d2c9d5011e 0xd405882010212 0x201a2a3c08f00f6)) (q (w 0x22444448b130b42 0x24bc5b68af90eda 0xc6c1f4844b1d22 0x34840b2836310fe) (w 0x22040d2843b0a8e 0x10a4018888b111a 0x75441e81cd0942 0x294419381dd1002))) (q (q (w 0x21fa0d2c4bd110a 0x201c1f48653132e 0xca415888891ce2 0x2c4c6f28acb0cd2) (w 0x22044eb899d12aa 0x225452880e30942 0xc444583e10e92 0x71476385ec8653)) (q (w 0x24bc71d85051d22 0x380412c83290eda 0x22043aa81730332 0x7342508429111a) (w 0x20f40ee8801011e 0x294407a832703aa 0x222c1f08749112a 0x10ee25e88850062))))) (q (q (q (q (w 0xd8c05e82d904ad 0x1d47da809b1e3e 0x23c0e68d210876 0x75441e81dd1002) (w 0xc420a81a507e6 0x1b0c71d43f3897a 0xd8c3b6887f125e 0x22344408d630652)) (q (w 0x73425080311116 0x77440081d5107a 0xeaa194ca5101ea 0x70419481091e7e) (w 0x6941f9800300f6 0x221421480311116 0x200404781cd097a 0x6960ea883d03ba))) (q (q (w 0x12c20e0c2270069 0xfa422541a5834a 0x21fc748831b044f 0x220408481271a6a) (w 0xf62194c4a1111a 0x128418d8e4d07d2 0xd8c51289968757 0xca4225887f006e)) (q (w 0x2c2c5288f770756 0xc4445888d1102 0x220474884b10653 0x22542148505111a) (w 0x222c1f089a10e92 0x221425081a50062 0x150a0d2c2d5097a 0x2c1c0a3895d0a2e)))) (q (q (q (w 0x1e243b486d703b6 0xeae4428967133a 0x3aa1ecc1010075 0x1da439c88811c72) (w 0x253449889f10fd2 0xc444584a10ebe 0x22144b3899d0f12 0x294401d40eb81b2)) (q (w 0x3ac0ea883d0202 0x69406c83ab103e 0x7540a840eb897a 0x294401d8101107a) (w 0x25343c487e91262 0x1d7c4ce89f10e72 0x220425089670ed2 0x54606c80311116))) (q (q (w 0xb040d2cb6310fd 0x2e42160c83d03aa 0x22540de8f470a66 0x3ec3aa812d0582) (w 0x294401d81030202 0x3ac0a8888509b2 0x37347a3410181b2 0x14ea0dec1bd02a3)) (q (w 0x26743c985430892 0x24cc36786d70856 0x6f408488d9028e 0x76c44688810cd6) (w 0x4ec0d241bd896e 0xfbc6b482c0834b 0x2b0c7a38535099a 0xec0de8895034a))))))) (q (q (q (q (q (q (w 0x76c06c80eb15ce 0xea0d2c101103e 0x6240e441bd966e 0x3641d541898396) (w 0x336400e8aa48397 0x2e7c4f481db0a86 0xd545fe8259006e 0xc4440833b06ba)) (q (w 0x2c1c0e584b701b2 0x145200ec109103e 0x26c0e18177031a 0x31fa0c6cd6903c6) (w 0x2d8c43088950716 0x7443f81db107a 0x3c02160c101103e 0x78c0c6809b1b5e))) (q (q (w 0x13aa0c6c8591ad2 0x1cdc4ce86b71346 0x63416087310e66 0x740848b0703b6) (w 0x207c06c81d91002 0x225200ec0eb0202 0x742828537186e 0x72c0d2845b03b6)) (q (w 0x2d9200ec101103e 0x11c436782190f6a 0x51c31784a30796 0x745ab88d91266) (w 0x2234440845b0c16 0x72c0d281db01b2 0x27ba00ec101103e 0x76c00e83c708ee)))) (q (q (q (w 0x7606c8101103e 0x542080c1e71d6d 0x136407589690252 0x14b46dd415185aa) (w 0x1a1433d418d883e 0x76c29c814c834b 0x72e32c8a98829b 0xc444584751abd)) (q (w 0x8660a8888501d6 0x23478f84590785 0x22541d2839d04ae 0x7241b1887f1d5a) (w 0x1d54690903b00ea 0x20f40e6803110b2 0x2840ed881f03aa 0x2222160c1dd1002))) (q (q (w 0x298459d83c50382 0x123415a889106fe 0x2cb450680bd08de 0x322c160807b0116) (w 0xc444580a1042a 0x54444282190a7a 0x75441e81cd003a 0x76c40f81dd1002)) (q (w 0x71c15f80bc8383 0x40e43428b54842b 0x21fc1be8ead112a 0xc442c8d23054a) (w 0x186c5aa42c1907a 0x5b21d2c6832072 0x21fc13c83e91a0a 0xe941c583a3075a))))) (q (q (q (q (w 0x31943328b850c62 0x1e243f489310a82 0x27c4398871f0eda 0xf14237849d1626) (w 0xaec15a8035018e 0x294407182c1054e 0x85404f83850076 0x5c03d808b0332)) (q (w 0x222c42c888d1102 0x5dc27288010062 0x5b644284a1107a 0x70c04d80d70ea9) (w 0x20040e6816d1a42 0x5dc0ed881f03ba 0x7040ea883d1e8e 0x8640a8801d01d6))) (q (q (w 0x38ec01086c282db 0x253424e89671e5a 0x12843c48787133a 0x33bc1c380868043) (w 0x224419486850076 0x286423f88011d22 0x223444085491c2a 0x26840c08f7710b2)) (q (w 0xf843a488950942 0x40b20e0c0311116 0x8443f83a3024e 0x1d244d088950382) (w 0x222c446888107c2 0x221425081770062 0x6920e0cf4705aa 0x842a441a58bf2)))) (q (q (q (w 0x280c43f8e4d08fe 0xc4445888d1102 0x3a440e587508043 0x8401d8d850652) (w 0x223444081a51122 0x30da010c4450302 0xb540108895170a 0x8640b681c1110a)) (q (w 0x76075801d02a2 0x12c400e8b0b1079 0x8631f803a803b 0x3ae3b487eb15a9) (w 0x54607586dd030d 0xea0b6c3870075 0xda401d4187842e 0x706111803a834b))) (q (q (w 0xea0e5c35d0075 0x25bc01d42158672 0x86649a803a842f 0xea082c1050075) (w 0x3ec01d40fd81fa 0x40e081803a81f7 0xea111c3370075 0x87401d427986ca)) (q (w 0xb061ad803a843b 0xdba10fc21f0075 0xcd401d42d5864e 0xcd61c2803a8653) (w 0xea19bcbb30075 0x30d401d43399406 0xd766d0803a86b7 0xea1b2c6390075)))))) (q (q (q (q (q (w 0x390401d43699b5e 0xe1669e803a86df 0xea083c327020d 0x32d401d43879d12) (w 0xeae1938f64874b 0xea1f7cda90075 0x3f5c01d43f39cea 0x10ee753803a8857)) (q (w 0x3de21bfc32706fd 0xc9c8124449864e 0x116e732803a88b3 0x2baa220c3270881) (w 0x324c01d4475864e 0x117e193845e897b 0x10621e4c3270791 0x1b401d4327864e))) (q (q (w 0xee043803a80db 0x21e1af8cc702c1 0x63220cc493018d 0xc6c6db44eb89ae) (w 0x145e0838d4e8a2b 0x24da296c10f1dfd 0xa4632b866f0522 0x14ce1348bd70815)) (q (w 0x30ba29dc0ff1e99 0x2a9c1f745478faa 0x284416d454b866a 0x3fb22a8c631065a) (w 0x14dc20d455583ca 0xec02c83348837 0x2cc0c183b28077 0x147427b8d2e8307)))) (q (q (q (w 0x156616083528a3b 0xf3a2afc62f1521 0x20ca1e7c9d712aa 0x794727456385fe) (w 0xaa615682a88ad3 0x387a26fc49509bd 0x140620a841f0a02 0xe222b6c2350e39)) (q (w 0x219440543898602 0x158434f45719ee6 0x12f4423863b11d6 0x7dc479800301fe) (w 0xdac7f2803111da 0xf2c0d4457b89b6 0x15f626d8fe48353 0xd8c0d28fb71165))) (q (q (w 0x221401888ed0afa 0x23aa2becae10af6 0x36425e863b1d0a 0x23b42bd88850afa) (w 0x405a25ec0030062 0xcba2bdc4bd004e 0x39ac18d8f8d14a6 0x8d447588c511de)) (q (w 0x275c4a884b1110a 0x1cac37a86f307ca 0x16c00b82ff04d2 0x23ac0028ce91016) (w 0x15ec45982350c76 0x23b425e807f110a 0x21ec52e40058062 0xd8c0d288b31cd6))))) (q (q (q (q (w 0x18ec44288eb000a 0xc447684bd00fe 0x1a6c23a88f2800b 0x22147db88b3198e) (w 0x23ac002803111da 0x1f8c0c5880a865f 0x15c406c83cf0f86 0x1426d8cc70b82)) (q (w 0x160fb88f306d6 0x36426285511ba1 0x158426d85c10ae2 0x23b40fb88f306d6) (w 0x14459831b0062 0x1647a88eb065e 0x25ac4af865f0cb9 0xbd417e847308f2))) (q (q (w 0x401c1fc89450f32 0x62e2ee85610796 0x1647a80050961 0x1c8c38587ab1d41) (w 0x7de1c986a70bba 0x1647a863b0009 0x4fc17ec49914a1 0x23b2197c8f50962)) (q (w 0xf3e47a803104e2 0x1f9c25487c71eb1 0x29443348a750fd6 0x3b60768f8287f3) (w 0x3d438d84a914ba 0x18b46a58ba288eb 0x1fac2a086651e3a 0x172423a87930f5e)))) (q (q (q (w 0x11fc52883f90b8e 0x4fc46288ef079e 0x184401888ed04ba 0xf3e00288e911ea) (w 0x2e243df822d1a11 0x130418c880b1bb2 0x1e243d38d051c2a 0x1584589871f0e86)) (q (w 0x18ec4758a510796 0x184418d83cf11e6 0x1447488c5065e 0xc6647a803111da) (w 0xcbe18181dd10a1 0xf3e0ea847f01a1 0xa341fcc20115ad 0xf3c47985a70626))) (q (q (w 0x272c3bc43cf81e6 0x204663808701f2 0xf3c423845503da 0xdac18c88b30102) (w 0x21e47a800511d2 0x2c4c56583c504d5 0x18bc2df8789133a 0x77452d8a751c2a)) (q (w 0x23ac2d2821b0902 0x23dc4ce8d1d1596 0x385431786570f12 0x22cc4338cc714b6) (w 0x12040ee88f50632 0x1447480871016 0x9ac0938eca84d7 0x23d418c88b306d6)))))))) (q (q (q (q (q (q (q (w 0x9ac068884684d7 0x21c40581dd0902 0x23d4258800511d2 0x21e5ef8f5e800b) (w 0x1e8419589f11619 0x23b4776826b89de 0x23d400288850062 0x18ec00288eb1cd6)) (q (w 0x23d4258800591ea 0xf3e7c2834e8633 0x81c31a8b110fa1 0x11d6199832d0406) (w 0x22ba0bdc1d102f5 0x1a246d644798a36 0x12f601e86a48933 0x1166047807b08b1))) (q (q (w 0x355a262c6871129 0xd8c264816918ba 0xcc14d887f025e 0x132631d88928067) (w 0x68211fc043047d 0x183a28dc08b020a 0x4b40b0455188e6 0x3bc1e0457180ea)) (q (w 0x11e626a84788783 0x100a2bdce511d41 0x28c22bec3c708ee 0x114e3da87b108a6) (w 0x11e22c4c01d1125 0x72223cc031083e 0xdc81e458b8472 0x164e225903c8b1f)))) (q (q (q (w 0x17743178e1109e1 0x2c4c2b58de489e3 0x224a2b5c9550cd2 0xcc26245978962) (w 0x207c40081ef086e 0xf2c26a846d17b6 0x1324018888b1112 0x221a019c5971126)) (q (w 0x764498033003a 0x14940f285690955 0x11e400e88910d16 0x224c2c4888709aa) (w 0xce2508b6e803b 0x104c37887ad1dd5 0x195c28885131012 0x38ac43f901b112a))) (q (q (w 0xcc6c484bb1c76 0xf2c19e83e1103e 0x15842508881111a 0x221444980311116) (w 0x762648889003a 0x7600e8589110d 0x7441e83d51125 0xce0ea8b1c803b)) (q (w 0x12ba19ec5291d75 0x27c46b543d589e2 0x322c47144378f42 0x12be7128c528957) (w 0x2b241e580870ec9 0x1f403b88e2810f 0xc0405e84bb803a 0x30bc41a44c585de))))) (q (q (q (q (w 0x11d456d8e668993 0x18d418e831f040e 0x28ca18fc32d0666 0x11d626a85850a46) (w 0x103420180190979 0x6401e80f6897b 0x1a5200cc40d0806 0x164201ec10b021e)) (q (w 0x246207bc58d1cf2 0x42e47a892d0842 0x77c23d80af0809 0x12e436f87510772) (w 0x3d744da8ec70a22 0x1fc41d783ad1bce 0x1cc438f87430eda 0x128407a80e31db6))) (q (q (w 0x28fc75686570df2 0x1b5c5a340af94a2 0x16264e1866e88f7 0x72021c0430811) (w 0x87c00e428d851a 0x16366318c4c843f 0x27ba2cbc12f070d 0x238a2cdc3cb0902)) (q (w 0x7e22cfc123025a 0x2abc40b41f98796 0x14dc18c45ab83ce 0x16d618c812d099e) (w 0x85448782011825 0x134a13cc27906ba 0x4fc0fe82c107a2 0xd7609680030016)))) (q (q (q (w 0x25544d1872f0231 0x46638f872512a2 0x3142378a8b0a91 0xbbc17f88170136) (w 0x28645d1854287a3 0x1b2c4588dee8b6f 0x1e1439d8637019e 0x12cc5d185191e5a)) (q (w 0x33c2af80188a33 0x26746548f2d078e 0x319428c80bb12aa 0x25545218c97207a) (w 0x1e243c58739133a 0x12cc08c85b70f26 0x6633580371242 0xe7205dc9551e39))) (q (q (w 0x26c0e480c50622 0x152470a846f102e 0x6605d8018819f 0x2ca05dc3d10765) (w 0x26c40b82ff00de 0x2ec1c581c9012e 0x1ce4360801908e2 0x7f406787930f12)) (q (w 0x263418c812d027e 0x25e24687d28033 0xec04d80c502ee 0x215440b836911be) (w 0x57c00c81d503ba 0x240c09f81fd02ba 0xc641ae88c109ae 0xbfc03781828033)))))) (q (q (q (q (q (w 0x1b0413c801d0b56 0x38543c987890e72 0x40ec40b81dd0902 0x240c29b812d0032) (w 0x6618c85b509ae 0xc047078f630765 0x1ce413c87c7003a 0x15243c987890f1a)) (q (w 0x13ea05dc92908fe 0x152c0bb8f93086a 0x32ac2fd803b011a 0x77442a881700ea) (w 0x1a4c05d81cd03aa 0x14dc096813f03fa 0x16d426b80191206 0x354c1f740198632))) (q (q (w 0x311205dca8706d2 0x72067c8e31df6 0x8d455e407980f2 0x4b610481f88233) (w 0x136401881231049 0x21047db884a8247 0x60e7db875682bb 0x7213cc5d30c4d)) (q (w 0x15c447142898512 0x4a46b183d906b6 0xe3c17b870686bb 0xbc617883af076a) (w 0x7141e8c09b1ea9 0x74452d44fb8392 0x11fc2e08d188a33 0xd4412283348a97)))) (q (q (q (w 0x20da2b8ca9f1e56 0x16d619c85ab8962 0x7241d2809f009d 0xdb4778852b0746) (w 0x73c33581cd0676 0x266a027c2e30b6a 0x240a027c04f153e 0x76c02783a3037a)) (q (w 0x1414703404f8b6a 0x70413188f90452 0x23ec434834d0042 0x4ec4748f9b0746) (w 0xd440e58902837b 0x8620dec3a3037a 0xe8c0de8a9f0ae2 0x1d6a0dec8491f36))) (q (q (w 0x2a7c2b882191b82 0x20c05d42198746 0x126470b849504f6 0x8641d187bd0eb6) (w 0x15a481c80088453 0x9ee29586890932 0x7405c8bb10d59 0xcd404881a10042)) (q (w 0x4140038bc907de 0x3782003c1cd04f6 0x21401a40b989c2 0x41405c84910866) (w 0x24c0d083290126 0x72c00380090182 0x9ec5aa81050432 0x4ec09b81310452))))) (q (q (q (q (w 0x73c02781bd0a56 0x16d409f81d703b6 0x2d42003c3a3039a 0x4c410c800704c6) (w 0x6f429583a3026e 0x16d40ed81cf009e 0x13e2588854800f 0x1e2da81cf000e)) (q (w 0x1c01881cf10a9 0x2160038031106e 0x1f9c37e87c70879 0x16c403882db0fd6) (w 0x84180890f0b82 0xde421d801d0062 0x24a2049c3a30a56 0x14ac1bc80930062))) (q (q (w 0x1c0188127106e 0x2e60ed89028127 0x20dc00380930062 0x24e19c80070062) (w 0x520dec4330069 0x30200ac79503aa 0x1d6c04881a11b3a 0x3eac19a845b02e6)) (q (w 0x14ac0ff8379038a 0xe8c7e1827718e2 0x2140038093039a 0x2e40188836810b) (w 0xce40038031010a 0xb040938bf0800f 0x24b41c188f4810b 0x2140b08fff01b2)))) (q (q (q (w 0xb0400381cd1a5a 0x12c43e94085824e 0x3ec20b841d0846 0x24e09f81fd0206) (w 0x24b447a84a11f65 0x24c46a84db09ae 0x2161608007010a 0x3fa440681d31091)) (q (w 0x1ec01483870856 0xb040e6810302c2 0x49c042813f03fa 0x24e0428fba8053) (w 0x136442383e115c9 0x2fcc6a4884d10aa 0x3ec7f48857002a 0xb0400380d907b2))) (q (q (w 0x7540148127010a 0x24c0ea804e802b 0x205c1ae8df28053 0x77400a84b10052) (w 0x21416081cd0126 0x6b40cc4015824e 0x3e4a014c08b066e 0x76c406404b8096)) (q (w 0x774415404f8ff6 0x76c2d5408583ae 0x7ea049c0151f76 0x333c24584910186) (w 0x27c082808b004a 0x9426f875a804b 0x4c409b824505b2 0x961cf8351013e))))))) (q (q (q (q (q (q (w 0x3efa014c1050051 0x3ee419a80290962 0x24c00a81cd004a 0xa600a85aa804b) (w 0xa40eb84b1102d 0x3e4a012c0250173 0x2fdc02485a9011e 0x21e404d806b1f0a)) (q (w 0xfcc47140c1892a 0xd4c0ffcf850382 0x7fa060c8790182 0x1e3a0ffc35310f2) (w 0x84046890f098a 0x17741a9838b1f0a 0x2c5f9809b1232 0x24b4060892903fe))) (q (q (w 0x9405c84b110f2 0x2e00381cd0126 0x9642a81cf106d 0x2e00a800b0962) (w 0x2c0e580150049 0x1ae4046819a8127 0x5dc2118d1b020a 0x14941ad813b09ee)) (q (w 0x2fdc0b6851a8173 0x12c47140c189f6 0x23c67683350a36 0x3d8435780c10b52) (w 0x67a025c49506ae 0x1ac65281b30d5e 0x3e1419a808d0622 0x12a060c495073e)))) (q (q (q (w 0x12e060851b1f7e 0x27c667808f0b51 0x64624a83350322 0x2847df90110935) (w 0x13e435785a91ec2 0x3f40ce419f892a 0x67c025819d82e6 0x12e40b80c10322)) (q (w 0x3060e3834b0385 0x24c01481d70095 0x21e40e6800b0396 0x2e2025c00b0396) (w 0x147c71780c10136 0x138205cc1cb02ee 0x2dc06684912016 0x340e580c30172))) (q (q (w 0x2464138890e8173 0x8415183ed1252 0x14a4245855d09c2 0x24c00a81cd0172) (w 0x72c02580070d1a 0x2c0e588170016 0x72c481802903ae 0x1e01481db0016)) (q (w 0x8aa005c129184d 0x14d46ed40158d0e 0x12e042804e8053 0x358a027c1ed0161) (w 0x1a2417c408583da 0x2c60988b868127 0xcf205cc07b0a75 0x16cc3d840c183d6))))) (q (q (q (q (w 0x6460188c98819b 0x1ed20cfc3bb0d69 0x7c414f41c78b66 0x46008806c8397) (w 0x11a2036c0f5041d 0x195c635415b82b6 0xee0f1803a839f 0x50a0fac20703e9)) (q (w 0x3bc0004143855a 0x7fe18d8cd28003 0x1954107c36b0039 0x8a62d3801c8433) (w 0x72115c30d0039 0x61c00e4263861e 0x9ee2d2801c830f 0x7214fc5a30039))) (q (q (w 0x167400e42ad8b32 0xb8e1b0801c85b7 0x7217cc3130039 0xc1c00e43098612) (w 0x206040801c860f 0x7203fc07f0039 0x1dc00e407d80fa 0x87610e801c80ef)) (q (w 0x72186c35f0039 0x91400e430f953e 0x926124801c848b 0x72127c24f0039) (w 0x86c00e424d849a 0x886110801c8437 0x72137c26f0039 0xb4400e424b8496)))) (q (q (q (w 0xa16142801c85a3 0x72141c2830039 0xa1c00e428b8516 0x95e12e8256803b) (w 0x96212ac25d04a9 0x9742d7425984ba 0x20e12e8082850f 0x6fa12ec25d05a9)) (q (w 0x81c4c040e981d2 0x9561708254837f 0x3f4216ac0631375 0xb86107822909b6) (w 0x5ac14680d907f1 0x392417c808103ce 0x30743f489a31c2a 0x195434287590962))) (q (q (w 0x105c1078229083a 0x1e5409f81fd0846 0xc4e3ad88e305c2 0x142c283857d0f71) (w 0x15ac57c87430f4e 0x1d2431d87570962 0xc4c26c877907c2 0x2ea41db82e10f2a)) (q (w 0x238c01887830eb6 0x3afc31d87568627 0xc43c184d90ef2 0x60a194c31311c6) (w 0xd8c0d287810c76 0xc4c47180310f06 0x259c47f8fac8307 0x26b40e784a11afe)))))) (q (q (q (q (q (w 0x1fc43bc8bc70e36 0x15843f587e50e62 0x30745ba8d410412 0xedc31d856d0eae) (w 0x1d6432b83130ea6 0xc40fe87830d0a 0xca40c18655027e 0x238c25888e30eb6)) (q (w 0x69625888e28307 0x1f244ee8d7f1f21 0x8241e584a11e7e 0x3afc3c14337990e) (w 0x16843ab83130062 0xcf6471875b0306 0xcf40028fb71a81 0x60c2d08757034a))) (q (q (w 0x7f43c183130652 0x1d6c09f88e30062 0x38dc7e340059ae2 0x140d241838ebe) (w 0x7f60f88c16834b 0x72189c08b05f2 0x3aaa194c2630436 0xbe420c433d861a)) (q (w 0x6bc0b68cde8697 0x5b608281a7073a 0x69e13183090549 0x6be5b582d514f9) (w 0x1bd4031804304cd 0x13a419540438e86 0x11dc223831d077a 0x3a942068409195e)))) (q (q (q (w 0x3d435182090796 0x52216ac1bb01c6 0x13ba0a4c209063a 0x3c1c121431d8412) (w 0x1cc41ef831d1f2e 0x1a8c65786990dd6 0x8240218149035e 0x38c07a86f50796)) (q (w 0x4fc25989210376 0x1984135849e8293 0x376439f83ff0292 0x82402182d50376) (w 0x248437a87430796 0xcaa0a4c13f0966 0x1d9438d8bdf1d36 0x11c41de84ad0ed2))) (q (q (w 0x10c0a484030afa 0x8241e589210e86 0x5262b581bb01ea 0x6be18c84d71206) (w 0x90e0f08129084d 0x27c438d87e91e9d 0x734692426b8ed2 0x133c265810906ce)) (q (w 0x12c44e685050362 0x6c626a868b0062 0x4c00780090349 0x40c45e984790013) (w 0x29c2007c4d50d16 0x1542009c817185a 0x9c04142d58bbe 0x5a409581a4804f))))) (q (q (q (q (w 0x1240d2431d9d5e 0x1e40d24049863a 0xd3607c81a4863b 0xd321abc08102d1) (w 0x4bc0b4816518ba 0x5e406b434d97c2 0xcf6126833c82f3 0xd8c2688b9f07ed)) (q (w 0xd766e68031025e 0xe2c75889bd174d 0xe5c1c681f486bf 0x2d0c1a08e3d1a0a) (w 0xc6c388871712a2 0x386462641f5846a 0x1c4438d89f70fd6 0x8a434282188683))) (q (q (w 0x14141168a468433 0x27dc4b58f112006 0x162c26643618bba 0xdae2c68eb086cf) (w 0x25ac6a68c9f07e9 0x40c10e821486db 0xd5411687a486f3 0x1e403f87950242)) (q (w 0x23ec1f0820f00b6 0x8a414443838062 0x306462d822d1202 0x1d7c3b289f717be) (w 0x3646ba826d0402 0x12841e5810902ce 0x83c01888fb1e7e 0x9b631d88f90706)))) (q (q (q (w 0x5940b480791efd 0x3dfc03f816a870f 0x3dbc1c381251c8e 0x12842588d5b1092) (w 0x9b6107826d116a 0xe1e146897f0511 0x49c0928e470442 0x54c79f88f904f6)) (q (w 0x83c01888fb0212 0x98c146439784da 0x362a1d2c229051b 0x27e462d43b793e6) (w 0x18ec47c83cb1832 0x96c03c83a51202 0x83c01888fb045a 0x98c1424295852a))) (q (q (w 0x3c743bd43bb8452 0x1f2c4388a891dc6 0x2ae44ce8955129a 0x120c20587430e82) (w 0x16c040880d0606 0x23ec1f088fd1192 0xf2c5ed43ed8062 0x8ac47c880d07e7)) (q (w 0xfb4144828304f6 0x266c14a83bb1202 0x83c01888fb0cd6 0x161c53f43f5872e) (w 0xa541c983bb1202 0x83c01888fb116a 0xa561fa89050cae 0x24041d283830595))))))))) (q (q (q (q (q (q (q (q (w 0x8b41a4838b1492 0xfd4482829506aa 0xc447d83e1041e 0xe4c0574295872e) (w 0x30641cc87ae8693 0x23f431d88f90962 0x348c45a803111f6 0xe0e14a8869045a)) (q (w 0x9ec6c5900111f1 0xe6610782891f4e 0xc447d829b07d9 0x56c1ce89048777) (w 0xa1417783091dba 0x5cc1dd89010452 0xe6403c80810f2a 0x83c4348d5b1092))) (q (q (w 0xa541cb826d0942 0x22d20adc4b10706 0xa541c1815b079e 0x56e1cb820f10d2) (w 0x3722136c3551169 0xc6c47c832b0ac2 0xa1610081870436 0x5cc0ba80a30349)) (q (w 0x2412051c1c50392 0x28c1c5839d015e 0x1c444a68a890a0a 0x356c19588491ede) (w 0x23f443488c90636 0xc447d83e1027e 0x3f7c70142958942 0xa5410f88f90ac2)))) (q (q (q (w 0x128401888fb050a 0x87e0ad8201072e 0xa167d38d7511f1 0x9bc69181870436) (w 0x80410f88b504da 0xc447d886902b6 0x56e1cb84a1041e 0x80410e82210509)) (q (w 0x128401888fb041e 0x87e0ad807f072e 0x9b610783a51a45 0x9b44808b3b0595) (w 0x87c0ad807f10d2 0x8a413d8e5284db 0x1fc10f826d070e 0x83c018815b0006))) (q (q (w 0xb2c01888fb1d7e 0x4ac09081a482b7 0x87e11082888257 0x25c2136c08102c1) (w 0x9341aa426f861a 0xa561568590850b 0x33c20adc15b1205 0x17ac610432b80ee)) (q (w 0x8d40fb4383872a 0x339476c83fc870f 0x15845cb866f12fa 0x8342b743978cae) (w 0x8362e68ab30b9a 0xe6616d82490bed 0x188431385ad034d 0x174c131862a874b))))) (q (q (q (q (w 0x122417443bb853e 0x18a413c85ac85d3 0x2213cc4890bf2 0x2f4c00443cf8912) (w 0x1e403f800487db 0x14dc1d18e9687eb 0x4f41aa43f78276 0x23a209ec30f0496)) (q (w 0x7c07643f982b6 0x22c03e80be803f 0x4e430a81a508de 0x1a0c74b85db05d6) (w 0x14dc0e6838b0752 0xffe1e28b1287fb 0x2c2206c30d0e1d 0x3b4a0abc3f502ae))) (q (q (w 0x14ac55d4417861a 0x23c04e80b68833 0x2da04ece0b018a 0x27604e84910916) (w 0x106205bc5231d2d 0x40c4004441983d2 0x13ac17481ef083b 0x108e291868909ae)) (q (w 0x1a2424c90390011 0x10ce0508008884f 0x15a40ca8ca30011 0xb5221dc5230d12) (w 0x1a4c62042d5a01e 0x40bc2638008887b 0x61c146444783ce 0x1d442e38668851b)))) (q (q (q (w 0x255456a445b9e3a 0x18cc6e54469933a 0xfe61fc882a8937 0x127e34485231871) (w 0x131641a844d1059 0x78c046822b018d 0xc24124828a898f 0xe8c1a8424985b6)) (q (w 0x1541aa4309849a 0x934156859101ee 0x3de1f28aee80ab 0xfda265c38b174d) (w 0x7b467544cd83ca 0x137e094827e89a3 0x122080c1290201 0x5dc01d404997c2))) (q (q (w 0x284061403b8a62 0x13a6771850289c3 0x992275c2390015 0x722132c203194e) (w 0x4bc2ac44eb89d6 0x33621880cc89df 0x255458985cf0cd1 0x13ee03183b88863)) (q (w 0x15e751805704a9 0x363a12ac31b1771 0x31940664503862a 0x3364aa86691626) (w 0x14dc09781ed09d5 0x31c03d800489d7 0x124c185809b02e6 0x7245fb81c5012a)))))) (q (q (q (q (q (w 0x78c093844715da 0x146e0938446800b 0xe2c1fe81331d2d 0x1f43ad4133839a) (w 0x23c1a543fd80ee 0x13602682a28697 0x1d6228fc1ed11bd 0x582298c0f901fe)) (q (w 0x31229dc30d025e 0x10ce0f188df0866 0x10cc2a8c48d0011 0xfd2219c2f911be) (w 0x2e9a2acc1c502e6 0x351a149c8d70526 0x1234050806b0a6a 0x123600681e30276))) (q (q (w 0x11dc29f82f10825 0x13ec20542f18a12 0xbc466284038806 0x13ee09785050a12) (w 0x99e031823704cd 0x40ca29ac24d132d 0x78404084d9041e 0x2341ce80a28adf)) (q (w 0x40ca2b8c00d0116 0x78c219458b83c2 0x166614f890e8b1b 0x15be41a856f1029) (w 0x16760948f7102d1 0x168609481e104fd 0x222d1c2e31971 0x14dc72245a58852)))) (q (q (q (w 0x40ec04281a48b4f 0x13641b1834c8b57 0x7842d7c12f069b 0x95e16c82568b63) (w 0xe4c4a88f3706d9 0xb2e43782ca85b3 0x78c297804d0d71 0x1244004404d801a)) (q (w 0x22c0d2436d8916 0xff40f88e6d013a 0x31c0478008813b 0xff40f88fa3013a) (w 0x1a242b48008813b 0xd2a049c1e50126 0x7cc1ab434b8102 0x8e42c180be83e7))) (q (q (w 0xc1e1838f7a817f 0x52a1abc5dd0b11 0xa8a0a5ce27160a 0x1d1c299405180a2) (w 0x15ec4e4448b9686 0x27dc3e38d4b11a6 0x18b432c865b0b92 0x296c53a87870f1a)) (q (w 0x248423f8a931b0a 0x1ce4178453391c2 0x296c54c87eb08e2 0xa8a2c1c657183a) (w 0x1446f842a38472 0x3415240518392 0xcd60068334854b 0xda22c4c00d1851))))) (q (q (q (q (w 0x341734369801a 0x16d60068f8485cf 0x10aa1f7c00d07dd 0x347d5442b801a) (w 0x16f60068bf68b6f 0x2fb22e2c00d0d71 0x341ce45cf801a 0xafe00682be873b)) (q (w 0xb92185c00d0615 0x3429342e5801a 0x2ee00680ba8a4f 0x69a051c00d0145) (w 0x341d241a7801a 0x5b6006816c874b 0xea2f0c00d1829 0x34002403b801a))) (q (q (w 0x3615181c8800b 0x6de16c872f036d 0x2302142c30d0509 0x34b478542a3867a) (w 0x7a46f6800c8bcb 0x135c741812f1dca 0xef22f3cdf70472 0x18cc260858107be)) (q (w 0x12d43bb83cd078e 0x1c7c3d3871913e2 0x3cc18d86a90a2a 0x248c39882f08a2b) (w 0x28dc35480d10a86 0xa72178c0f303aa 0x375c3e9429d88e2 0x2f40638239086a)))) (q (q (q (w 0x17b6585885488e3 0x5cc26982391381 0xbf446042398252 0x3c2c496813f096e) (w 0x10347598c1c8bdf 0x24644948f0b0bde 0x410c27d45ef925a 0x3dc2c985090ea2)) (q (w 0x248447089230a82 0xe1c460847f1e16 0x1f0c4ce87cd0e72 0x1f2c4d187c51486) (w 0x246449685ef0712 0x37fa284c9031252 0x163e49080d90b1e 0x5a40b280f907e9))) (q (q (w 0x37fc0d982e68bdf 0x39b41958471017a 0x121440b85710456 0xe2c1ce823907ea) (w 0x78412181290a6e 0x142449485ed1e16 0xe2c28141b39206 0x24a418085ed0486)) (q (w 0x3c2c0d7890f050e 0x35246ff41af896e 0x121412e881702ca 0x90c094838b0746) (w 0x6bc2f68f0b03c2 0x240c28481b31252 0x242c4c38922835f 0x314481687d28367))))))) (q (q (q (q (q (q (w 0x14ec11c83f48487 0x26b449b858f0a0a 0x1f7c3f2840d12d6 0xbf460e81b31182) (w 0x4fc25b81e10cae 0x3c2c48c892d0bda 0x9a40318592850f 0xea41328adb0e02)) (q (w 0x13ec338838b071e 0x25ac4d68a430706 0x1f7c3f287390dfa 0x230407180f50fd6) (w 0x29442c18c1d0366 0x12dc143865705fa 0x3c2c09f892111c2 0x3b2132c919125a))) (q (q (w 0x12a43028de50ad6 0x3d418d87930f12 0xcac05f428794a2 0x69c21985711bae) (w 0x230205fc53715da 0x11a414380d90a76 0x2fc40b8e150f12 0x4a429b823907ea)) (q (w 0x4fc49084b703c2 0x2fe78582650bda 0x21681d808511c5 0x21412e83a309d5) (w 0x294455780d9102e 0x17b409485370472 0x2fe05f8f0b04ca 0x8e66f282030861)))) (q (q (q (w 0x395c1fa888302c5 0x3c2c0f081290a6e 0x2fc0d742658bda 0x243a05fc5e51206) (w 0x40fc2828863052a 0xa8a0d7c3f1049e 0x3c2c09f84b705fa 0x3c2a14ac92d017e)) (q (w 0x12aa151c5ed03c2 0x39b424b8459086a 0x37fc1158571098e 0x38cc07688c68753) (w 0xc6c0ee8303090a 0x205c04083a887e3 0xa9c52880f507e2 0x14dc21e85891182))) (q (q (w 0xa542f689210b4e 0x3c2c0d786930546 0x4a405f89031252 0xa1c70a41af9e16) (w 0xf141ff8af6850f 0x15ac38f83c08547 0xf6c15143f194a2 0xb0c15d846f0aee)) (q (w 0x3fe4263890f1bae 0xe2c1f880810866 0x205c1a58571088e 0xa9452880d9050e) (w 0x14dc5768399034e 0x248425b81e1052a 0x240c16d85ed027e 0x2fc0d7833d1182))))) (q (q (q (q (w 0xc5448741af9e16 0x99414a42878ad6 0x6be7858129035e 0x2c543c685db0915) (w 0x11fc03781dd1c2a 0x6145d342658602 0x7141ed838b0816 0x14dc02d81730016)) (q (w 0x9744968161010a 0x4fc25b833b05fa 0x4a42f681e108fe 0x290c27d400b9e16) (w 0x1fac3f2850f0e72 0x24b432b8c1d14b2 0x38c00588c1087a 0x24844708a5101b2))) (q (q (w 0x3c2c132881708fe 0x6bc05f89031252 0x90e09482428017 0x6bc78584b70291) (w 0x15c34b41499206 0x97449680850a6e 0x78405f833b062e 0x21678581290bda)) (q (w 0x18ac1ed846f0805 0x16f427285d309a6 0xbbc4908c510fa6 0x9942e88dd284cb) (w 0x1414336426585de 0x188418885db0b8a 0x90c2e884930c56 0x1a3c13285030716)))) (q (q (q (w 0x4a433586571246 0x1e243a1854501c6 0x21446083150fe2 0x294406c8aaf102e) (w 0x165478585ed1206 0xe8c00240bf817e 0x2fc4968537000b 0x36440b80851182)) (q (w 0x5245288aaf121e 0x6bc48185ed1e16 0x199a005c5e50016 0xc4573882f0a96) (w 0x13543b5800b067e 0x3572042c22f0016 0x4ec00640bf8f8e 0x5265bc8a92801b))) (q (q (w 0x6be077833f03b6 0x20b43c4827b0629 0xc441782710a92 0x8be41a847f0016) (w 0x1c7c3e181330781 0x14dc2d182dd062a 0x9c4416827b0096 0x20d452883ab045e)) (q (w 0xc425b81af105e 0x12e042800b09aa 0xf2c25a89df18b5 0x1354025876a8267) (w 0xabc54a404b8016 0x1322117c33f03b6 0x255422d4243971e 0xf7c37a844b04cb)))))) (q (q (q (q (q (w 0xc04558826907ca 0x2d84302871e852b 0x1a8c363811b03fe 0x8d414a80630d32) (w 0x7341fb82dd0636 0x294407180f50486 0x12cc418882f0602 0x12dc19f847f045e)) (q (w 0xb2c41540638062 0x1354042804b00c6 0xe4c1ab404b8016 0x16cc2dc8359124a) (w 0x21631d800a80c7 0x300c6298a31047d 0xbd44fb896b05b2 0xdec2a48b150f0e))) (q (q (w 0x7c1d7411b8bba 0x1e2439c86a91bca 0x7e66b85490f26 0x12c0d780850989) (w 0x17743ed8d18810b 0x241a0d7c5c118c2 0x4ca117c91b023e 0x117a099c91101de)) (q (w 0x33cc27885051912 0x1f944fb896b135a 0x4cc60e829b0fbe 0x4ce018863b045e) (w 0x20bc41c81af0ccd 0x2c02580310266 0x9c4416404b867e 0xc4573882f0c76)))) (q (q (q (w 0x12d454788be8267 0x243433f83cb08ea 0x18ec291868701de 0x12c09988351202) (w 0xb1a025c0850016 0xca042c5230d0e 0xf2c2c5884d1dee 0x18ec26c8031120e)) (q (w 0xcbc2ce4033841e 0x4ce2ee8393036e 0x22dc08d81291a65 0x12dc01980630266) (w 0xfd4107863b09b2 0x241a019c47f0246 0x26744fb896b07aa 0x27bc3c487870796))) (q (q (w 0x59c0e680d90a92 0xc4019812f082e 0xfd4107863b09b2 0x2442019c47f0246) (w 0x18ec26c8033089a 0x105c0d58d368067 0xcc49582fd117e 0xfd426c813f096e)) (q (w 0xce005804b0246 0x18bc79983df095d 0x8f42e18acb077a 0x1b40c587410ebe) (w 0xc6c1c982d903ee 0x2bf2031c3cb0ac2 0x4bc1b081670ebe 0x24141e58063116a))))) (q (q (q (q (w 0x23f447d890111f2 0x12cc26c80310066 0xfd4107863b027e 0xce005804b0246) (w 0x294400f80d914dd 0x1d82031c47f1212 0x4a420d816907b6 0x11a43c4406380c6)) (q (w 0x59c0e680d90a92 0x113445b812f082e 0xfd431d847f00c6 0x18e10784d90246) (w 0x3854585856f10a5 0x24341e58b130f12 0x18e31d813f00c6 0x23ec480827111f1))) (q (q (w 0x18ec018803300c6 0x5aa019c04b0016 0x1f8c19880d91f2a 0x1f0c31a8633178a) (w 0xf2c7fa85c1142a 0x18e48d89070cae 0x1b648888270641 0x22dc3ef812f06c1)) (q (w 0x1b40d7829b183a 0x1304000406380c6 0x618d83931b16 0x27dc0008fff117d) (w 0x1fac3ef87270e36 0x243432b85610cca 0x12dc03189171256 0x48c1fa863b0062)))) (q (q (q (w 0xcc04284d9041e 0x12c00584d90062 0x12dc17e891a8003 0x342019c13f0062) (w 0x126c3c3406383aa 0x3c7c2a082cf07b6 0x2e3478082570a0a 0xa403a809b03ce)) (q (w 0x215c13f853101b2 0x2abc40c81e700c6 0xcc1c382350252 0x11fc01884d90676) (w 0x22e42d8884c8053 0x164c63c40338062 0x3dc2a089231e5a 0x25ac52189a309e2))) (q (q (w 0x1f143e5899d13ee 0x11fc1c487c30f82 0x20640f685ae80db 0x2abc03688c310ae) (w 0xa41ac80630066 0x12cc26c84b708fe 0xe2c0244029827e 0x1cbc6178ba7039a)) (q (w 0x22d4097836306c2 0xa447d8905070e 0xa6018812309b2 0x27d45e8902b2019) (w 0xc418b891a8067 0xce0f4803280c7 0x14940f4835f06cd 0x136401880630252)))))))) (q (q (q (q (q (q (w 0x1b6005804b0002 0x14940f4834d0bcd 0xc445c812f010b 0x77c3708dbc81a3) (w 0x30bc6048dfb0b92 0x1fac3f387390f8e 0x177444d8b0b183a 0xd64180853d027e)) (q (w 0xc404240f7896e 0x281c2a34085825e 0x1d6a08dc1cd03de 0x46c1a6851717c2) (w 0x3dc461812f06c6 0x48c26c806d01a2 0x2c02580010052 0xc42b689168053))) (q (q (w 0x214c7b885ae80db 0x4fc25982f1155e 0x240403688bf123a 0xc5c000406d9256) (w 0x21445f40d19256 0x12c014806d01a2 0x12c50b80010016 0xd8c2c240018016)) (q (w 0x16f2014c8b711f2 0x12e297804d0622 0x104c647853f0979 0x12d439e839702e2) (w 0x1fc44d6879d0706 0x129439887430f4e 0x15ac0d987e50946 0x195c60e85bb041a)))) (q (q (q (w 0x158441884b30796 0x6c2026c031105e 0xb8c3ef882312d6 0x13543458655183a) (w 0x20e4416804d1056 0x13631d822915ce 0x123402585a50ea1 0x13b41d5844b0276)) (q (w 0x20c42598087053a 0x3c22025c3cb105e 0x7c41f6406d8756 0x11e4345806d085a) (w 0x1fec025882b09aa 0x2ae44f886b104ce 0x1e8c3d086fd0e36 0x8246438eed1046))) (q (q (w 0x2b9c4178839105a 0x2c018863b009a 0xe34790404b8002 0x29441f8844b0a4e) (w 0x12dc18d8d050982 0x1c7c2b088310966 0x1361e58b130f4e 0x20b402685a31045)) (q (w 0xc441786850c76 0x1c6c4f88246809b 0x20b477687a30f42 0xc4417804d0c76) (w 0x4005804b15ce 0x351408381668097 0x83c1fa81290b16 0x13609184d90062))))) (q (q (q (q (w 0x2c2c06c8f7104fd 0x13640188a51155e 0xca036c129009a 0x25a426c80310d16) (w 0x3647b78d968067 0x1345288b0b062e 0x1b426c8033120a 0x1b60f684de809b)) (q (w 0x6ec40880d91dee 0x18ec0188907025a 0x21626c804d0432 0x294442580d90b41) (w 0x21e11a89090a2a 0x19fc1ed838b06d5 0x21c2b085370836 0x86431d86850062))) (q (q (w 0x21604284d9009a 0x364762806d1009 0xc445b81bb025a 0x136402682190c76) (w 0x4bc1ae406d810a 0x6a4426408589b2 0x18ec47d89070846 0x21e26c82190062)) (q (w 0x74c17f838b06e9 0x108c407867f1096 0x23e40148de30a46 0x136431d82190d0a) (w 0x108c42040298062 0xa47db88b50352 0x864042806d010e 0x12c26c8031009a)))) (q (q (q (w 0x14ca000c00b0002 0x1754221400b83a2 0x14e40a34029812a 0x2ca4209806101ba) (w 0xf840ed82fb16fe 0x389c06e814c8097 0xbec2858e910826 0x2dca026c3e103b6)) (q (w 0x27440b4061856a 0x1b649482ef0606 0x3f4a042c6b30769 0x1634616408783b6) (w 0x12ec2c6409580b6 0x3461cf80a6813b 0x1a241d18569084d 0x5dc27f87d281bb))) (q (q (w 0x20c162819b0056 0x2840fe86af004e 0x7941888b73011a 0x8d45a44027892a) (w 0x255c261402b8636 0x26142614083983a 0x41e510892c81ef 0x2db208dc3b914c1)) (q (w 0x11623f8541008a 0x1e243f483d308b5 0x48e24e8b1313e2 0x33a096ca410cd9) (w 0xf42067cc8b165a 0x4ce0e481c5009e 0x447a8ead1259 0x53603d8dd4828f)))))) (q (q (q (q (q (w 0x1d241f18f9114a1 0x447a8147020e 0x9cc00f4107925a 0x23d20a3c1d508fe) (w 0x26820b3c0011716 0x3ef20b8c1d50abe 0x42450d872f0f0e 0x246417583e10392)) (q (w 0x23040f0892111c2 0x3c2c0b388551252 0x23d428585070a0a 0x1a040c885db0002) (w 0x14f43498505020e 0x275c7fa8e708317 0xa9c398803f022a 0xe741d78a0f19fa))) (q (q (w 0x41c470818b0716 0x23d449488c10636 0x3d74225419b8002 0xf141ff81230eda) (w 0x243c77d82210172 0x128413a8a510266 0x78449088e109ba 0x59c42a88f51252)) (q (w 0x6a60008f0b0a7a 0xcac05e81b90751 0x6a41ce808d0456 0x66c0ee88170102) (w 0x784083853d0a0a 0x3c2c0b388551182 0x1c6c08b8e70817b 0x1e2407b860501c6)))) (q (q (q (w 0x130c13a8a510f26 0x230418d80bd0942 0x24a400088f511c2 0x2f60838f0b04de) (w 0xe2c4a88ec70325 0x171c2e482070ea2 0x141c285818b0e5e 0x269c6178085118e)) (q (w 0x11fc47a892111c2 0x449480bd0602 0x1a8a042c8c10636 0x362c4588ec90bc6) (w 0xbb44a68c5904aa 0x1f343e087270e36 0x3bea07bc31b0602 0x37cc0b5807b80f6))) (q (q (w 0x62e26e8a5101b2 0x78404281dd102e 0x14f40008f0b04ba 0x21605e816710aa) (w 0x1ce430287c70525 0x1e243c686310cb6 0x14142618a590f26 0x21419d83a30cfe)) (q (w 0x24a423f80bd0d26 0x14f4083866b1242 0xa1c2b58598810b 0x3a442a140bd810a) (w 0x1e247ae8a190896 0x128452880bd0eda 0x447a892111c2 0x5ac03d81648327))))) (w 0x294455780d9102e 0x7840c9825d09ba 0x59c42a853d1e16 0x3dc8c10002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(2,631422266007354335387110744117),(3,12281348129),(4,14631420108),(5,9150094023949189095449),(6,8486502191233922162848),(7,9187564039927511048352),(8,77077212075463598836686900),(9,12102181084233474818073),(10,1148554810285105371),(12,631424380373024951038085087284),(14,8560081975006121230376),(15,2292174758727691777558557346824224),(16,1876020),(17,1026874047126118425),(18,136349912072225),(19,5030634336813010452352528391651369),(20,69219120677191388044304541),(21,31133049903827740753469462),(23,1613965),(24,2040039),(25,1121528813467656345),(29,9408825852231861542964),(30,14351864157159685283844),(32,34155954870285605894742048),(33,1873534831133229063),(34,508963389252026455),(36,534847527736942039470343110802),(37,17614360272525976147790863283226091542),(38,144296839352552605758951502426187583602694),(39,7969700589106730508421),(40,4685786328807751968062598087360656),(41,436893148883689492),(42,77077544427636638461911080),(43,77077913371533558714646569),(44,9408839372927153684625),(47,55528357437472),(48,62871116268431286297829518),(49,9372067441830451912745),(51,1261030437330010117),(53,72845455256526777952116878),(54,614090803336742198309974057000),(59,79723788034088),(60,84121834545192),(61,1116992769656004640),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,69826572460126),(66,136355548766261),(67,69825498636313),(68,1491011),(73,77077913344508114606178461),(74,74962293128621569949769737),(75,9150670547930928742545),(78,74962293128621577064292392),(81,67102393526067036201074820),(83,8301967182757513920662),(85,6288240255592839508152576035201046),(87,314468809722737117986927583256),(88,100615851245715),(90,2150190453584585946951140925186069),(91,631421964071236519981839810710),(92,7231862353554964619397),(93,631422265490741918531276832820),(94,1878137390565335080),(95,1914091971422060589),(96,1153045214430617745),(97,1080987620459790493),(100,262463237633895815541051154436),(102,1878062623975915564),(103,5030587293580987662298289181761681),(104,8301967178909223223446),(105,9187181172375190577180),(106,572010484828733460),(110,9408924968812025405597),(111,508965038519148569),(116,871612556682229075378530656281),(117,3538964),(118,262473513798528459466831339524),(123,61312933480337065524452015043479248937),(125,84122639949876),(126,86321663205428),(128,7969961797884983779461),(129,84122639835188),(130,86321663090740),(131,139654620520501),(133,9372063008610239520862),(140,31132791649410708484202504),(141,262474421489161485400863293446),(142,1657386790648389673),(143,8523751525),(145,119687825583443839308824642),(149,100615582834820),(150,38387896273766103323918406),(153,5030587292372061716581220904779921),(154,1873559574641500228),(158,968374534258720808),(161,2211045120312826832450082897870897),(163,34156065550736304592191517),(164,508960087763845140),(165,983009018435182895615164170244),(166,1116976830026489993),(168,17594132365324),(171,65590977929573873754742824),(173,123155570753623),(174,68915487035494863510773788),(179,16643432477),(182,9408699751442496397364),(183,940940827135368200462667366429),(184,436900846740488221),(188,842259452048605331),(189,3579060193707361017881),(190,62129185759257),(191,549711270910478341008260219022),(193,69126772337535740596030186378469228569),(194,2695489),(195,95118829191208),(196,8191210138977971642510),(197,614085967227482249434072490037),(198,1148544363515281623),(200,1148544913606688958),(202,15101288605),(203,2576128491667288904560509953884204),(206,8117414157133615882292),(207,30830781591473527273463814),(209,2292174754797133215706132624064516),(210,9798992004),(211,132503634845736),(214,68007870329103000978653317),(221,55528894308372),(222,63173937978606307440132229),(223,59485103001829779119350833546369769509),(224,828757449729155124),(227,277331515718263861816842534956),(229,633902377990565719615758114961),(231,210028196782127),(236,53327991832593),(249,68010047175509187746734120),(250,765081100343942785382335553577),(252,454916891430125585),(253,4868323061667661521313334088073349),(254,72846082459334432886194312),(255,122105418738548292855365654),(258,55531847393312),(263,136901614051368),(264,10773132750418941878276),(265,10773348923201055662084),(266,846777896022474804),(267,6936696433976699617332),(269,125905692565544),(270,90718635196456),(271,70126146975187851136770088),(272,125905155432488),(273,12416491572),(275,8052371654594968086557776429858837),(276,136905372803112),(277,97318390079528),(280,15090972416054921527321),(284,15386223929317491384361),(288,262462330902642123870004674578),(290,100617059360808),(292,8892371076208741384232),(293,100616522227752),(294,127005875298344),(295,127004801294376),(297,32439284269078),(298,1387138925357015081),(300,1035923583015108649),(301,1035927981531652230),(302,1116994424627699753),(303,8302034751047588880529),(305,132503030833192),(306,15386368045055725912130),(309,22884556836),(310,55616491349509745386070056),(311,140200014716968),(312,7584145509),(313,62129185759261),(314,7584129106),(315,127005875363990),(316,42540468493657344861576027869608779817),(317,136904835899432),(318,874016801191287238682191536137),(320,5679337159514505195038023350485017),(321,6789194543930004275240),(322,1040432129505411112),(324,8560118003803140194344),(325,8560118009300832550952),(326,72846340749789057327202344),(327,8782545827965667751368703279775748),(328,7748194937404992988558750296588350),(330,18777495630924890760954135574252527624),(331,69825498431517),(333,572019281995685941),(335,132506789388328),(336,53332622573600),(338,12483674284),(340,1603336999258169389),(342,128108608659496),(345,9445881507354093748381),(348,77380661380305078804144288),(350,8301953676907440742550),(351,12819341489),(352,101717107744820),(358,53331683049501),(360,136901613223976),(361,59485244978705468047377955252112670764),(362,500946821677626462218645911278978802532358),(365,132506789404712),(367,8255275109),(368,1121528813467148328),(369,136901614297128),(370,140202229817476),(371,67103500263154165560295572),(372,77380144799411771631329433),(374,1950092727203307561),(380,132503030603816),(381,436899197473046560),(387,6457081081462711713832),(388,1148544910922014760),(389,132503634845841),(390,101717107744808),(391,101717106917416),(393,72846082373759442292351016),(396,14362550358),(398,689131016531509288),(399,59489200073339399239978217400858648596),(401,436900844458508320),(402,279806489139345378544250462228),(403,68010194695420780783697973),(404,72846340952451042572828712),(410,103915527053364),(411,4685936921015021379625),(412,140200014716980),(414,1040449723704746024),(415,131951596798005),(416,1391668914404384809),(420,38387305874357557878235160),(428,7181353014),(429,118208037281844),(434,968358592548855860),(436,9408924942419383951412),(438,123709689569425),(439,65289927187891973176582196),(440,153824413319302792563012508918167363584016),(441,1116994424628510761),(443,9408825870374608806038),(444,6936804518167793008680),(447,66497266479428222669914165),(449,210015244574767),(450,65288783381669163299807284),(460,132506654728232),(461,508962288733429789),(462,17114325164),(466,5192910949640875522083311016607930),(467,1031444175261311109),(469,85772107948053),(475,369332556531146772),(476,3911115110478472429574),(477,9445818459157528158248),(479,224307217989731),(481,936832844864520327),(484,5030572426814613989120105539313717),(487,1085491219885859020),(491,15302492357),(492,86321931657268),(500,3800421137435417001991),(501,13503584177088541343790),(503,1148513574035103796),(505,62129320009745),(506,689131016530862120),(508,123159664394264),(510,1080944184649654312),(513,812120705626203512130515574802),(515,1896059428286267400),(519,1116993874939814014),(520,15680304481935450497072),(521,15053020595190753755202),(524,9408920467961378431129),(525,1148536666665304217),(526,77379554490088415020302496),(528,572019281996005463),(530,62129185202201),(533,6789185535630768283700),(534,9445746394416463192209),(536,1878201163246764076),(539,196269603790873),(541,1148550411231879325),(544,72544293924448578298871861),(548,1013398437045379093),(549,1787965339506745350),(552,572019280922140720),(553,4259615214973147842881896816383645245340237868),(554,6789226064178855420037),(555,140204444147865),(557,14611532736365886816322),(558,1153061707239268559),(560,136899667460124),(561,9445881510652964102334),(562,62129185202193),(563,8818584112558756855958),(564,3416084),(566,62129185398809),(573,1950081180787482644),(574,59485244993562259971238458862919434284),(579,2271892347914856037619194541916176),(581,128457150024608933168357384),(588,1148550411231813822),(590,22817726532),(591,1148550411634614487),(595,572019281861730324),(600,2039860),(601,548888),(609,193521630584926),(611,7674624743720103247912),(613,175934679162921),(614,77077876473539614255538333),(616,66498484090637877402304657),(624,8855450586803315286159),(627,37385341706248),(628,940945663945581922085992390704),(631,968378385771470900),(633,1153061708514443439),(634,62128916865053),(638,9445881519999886803046),(639,71334740861516989099909253),(640,9445746394416597434524),(652,549492486222094361),(653,77076548127799228436258961),(654,9408924968811823866001),(655,72845344589571485041041544),(656,127008023109782),(659,140754602877100),(662,10330424401798520537095),(666,9408879910273145815080),(680,1085487370991141009),(682,8302034736750716412046),(684,4503165397588425029978278794272808),(689,38387195049764182105923592),(692,9445818456959444689053),(693,27985223733),(694,572013781216305193),(696,77077212075463599038013581),(697,62129185620016),(701,911232072313303401007386591279),(702,180326417145926),(707,15237582624166085582910),(708,1153061707238981804),(710,8892312514568165326888),(713,119998431860146513969061894),(715,968374536943902772),(717,454916890826014737),(719,1117010915356762244),(724,136354543165644),(725,55616380669045303128768657),(726,1117020816129425449),(730,12819292332),(731,67102135280663800793243798),(733,8188108882),(734,8191178622027387027601),(743,122060287959172),(747,8301958157414907936913),(748,7248584786),(752,1148519072331563158),(758,16644276277),(759,534845713462651804549718122536),(768,1477242804748230673),(770,229251731570733),(774,122115602805093649527742570),(783,140754602959031),(819,136899399024664),(828,636378256888360177224578637959),(844,1769950938648330244),(845,62129185398825),(848,1751958533056086060),(849,1823994134176776196),(852,27984830484),(855,1117016417478754461),(856,162730472669201),(859,3449113),(863,3481873),(866,3186967),(872,216190375977730056),(875,3547417),(876,2287643989510319243286),(882,3252517),(886,3252519),(887,140204377366732),(891,14942254549157879668757),(892,67076048199709),(894,3547433),(896,1783483730447679532),(897,14942340130748496445506),(898,1819512527466643500),(900,277330607474187983474303238160),(905,1333091880732508185),(906,175925081907225),(909,3547445),(915,3547447),(916,1121479877682978840),(924,3547457),(931,3481929),(932,69825498636358),(934,1878068121400131634),(936,14610298737421724516418),(955,186922480082973),(973,229255422976068),(981,3481959),(988,59485508672314747789346716269643661378),(995,3481969),(996,1878056574514536489),(999,1860053722890649650),(1001,136354073264332),(1003,1116993323170717828),(1009,202317723639825),(1014,1035890043883544624),(1072,175928370511901),(1080,208930027216973),(1089,1220661),(1129,279808000370424893023302664236),(1131,1657386792661942313),(1132,306262368525139988),(1133,306262368525123592),(1135,72845344589573134576918664),(1137,136349240836228),(1139,436893148883714056),(1144,881501563282706316697627066372),(1162,229254952820761),(1167,8302034751047588905101),(1171,22817841243),(1175,1540287703718486098),(1176,12618036870511105556559),(1181,6383316631413488566420),(1182,391851654179627033),(1183,508960090045620249),(1184,1540300898462031959),(1185,3416421),(1190,3383639),(1192,3383607),(1194,3416445),(1196,572016532814282784),(1197,131401304367238),(1203,22817726484),(1205,3383679),(1210,3121521),(1212,3800421121490753363990),(1221,77379554490088964775714969),(1222,101715093651496),(1223,11806488217656794357777),(1224,12102064029678308982792),(1229,140200082071702),(1230,3416405),(1233,3514721),(1238,3449173),(1243,9408924972660719100111),(1244,3137857),(1248,8191061518541202309262),(1250,1333121018059104264),(1254,210015244501047),(1255,4685981958110806417416),(1256,508929299827597332),(1259,3416373),(1261,2793781),(1267,140200082071575),(1269,229252738228244),(1272,3514709),(1275,3383655),(1278,9445881507353825247385),(1292,193520556679200),(1294,2150098843603716459575852614696964),(1301,8523333664),(1302,186922815430681),(1303,65288783381671362859958405),(1308,2555860942180513008015369606545454),(1313,3449161),(1314,62129185169425),(1318,38387896201690914952200230),(1320,434196),(1321,421967749342159458715783104809592705564676),(1322,9408960997608910422173),(1325,67076719509536),(1327,1085494519158923462),(1328,56630687957060),(1329,139654687866980),(1330,508962289740283936),(1333,4686022487209387999264),(1334,76774980719648480066453646),(1338,59380138115104),(1340,3514711),(1347,8892267488468502978696),(1348,188022797295686),(1350,53332622688288),(1352,67076719624221),(1353,193521630584864),(1355,945824577910313307724025806892),(1357,3984960646212917690376),(1358,13691822215),(1366,45085346005000),(1367,6509895697),(1371,208915397484589),(1373,77077876473537962840424601),(1376,3210102794234831904775),(1379,572010485298741280),(1381,22817841234),(1382,1477219165248233497),(1387,3557064724),(1388,117661570228367),(1389,2150190453584585897409895756611588),(1395,434201),(1396,1477234008655208465),(1398,9408839379524223475862),(1404,56631627595863),(1407,1337624619230076969),(1408,118209849516095),(1410,14647012062339038109700),(1412,47832312987677),(1413,434205),(1415,1121528814003601508),(1417,3416132),(1420,508960088904695816),(1425,68010194893606654997430422),(1433,7895909108658213396501),(1434,369324309858295813),(1436,186930197839892),(1437,7584129111),(1441,3481897),(1443,1261030437799796756),(1445,113260906021007),(1448,140203706269879),(1452,22818627666),(1457,8523276320),(1462,4169428084752600719442),(1464,1071984270166900942),(1466,229254952820777),(1468,23689863188),(1473,140754602959038),(1477,5838905373),(1481,9187451426842921345172),(1482,486444290596577321),(1484,8523497492),(1485,1400645875143065608),(1486,69824827072537),(1489,311992929939422362203222278210),(1490,136905304703076),(1491,175929444253737),(1496,136355548799063),(1498,2924897),(1500,1387137825644060713),(1501,4538408008819061309486),(1502,56630687481876),(1504,229256362385485),(1509,9445746394413442785361),(1517,508963389520248849),(1519,3481957),(1520,7969822190145161576581),(1522,126458199326803),(1523,1080981565830127687),(1529,1040432681274491015),(1532,7674638256168252801159),(1535,549494684440174633),(1538,1148541614467260563),(1541,131951059410985),(1542,140203907670241),(1545,27985223716),(1548,1612345298226176038),(1550,3113087),(1552,210015244632126),(1553,140754602934335),(1558,136349105725449),(1563,69825498693664),(1565,1585336894333083680),(1566,1396163717401862163),(1567,1396149973036507155),(1569,4685909895567288541209),(1578,62870636594536924620849285),(1583,3113067),(1586,3113019),(1587,15237582618667923464254),(1588,136353871487108),(1590,21476401329),(1592,140200014823574),(1594,122408425186410819356295234),(1595,9445746397716004733009),(1597,27985223757),(1605,999920074092650643),(1606,1535794549719973938),(1614,118210252169382),(1616,49183504813245866964854251157456994308),(1621,9445881505701604622486),(1624,1085495069048758447),(1628,140202162454711),(1631,89467299877542882445697032),(1650,210015244632158),(1654,8892267488468502978700),(1659,12987985061900917964832),(1661,195719848542285),(1664,108211847827261846859669536),(1665,614084758006532751171349880980),(1666,1396172513025081391),(1670,7748194942240954539450896461873196),(1673,1333088032240312328),(1675,193520556818461),(1677,68010157747887788702957702),(1690,3579091736498884837398),(1692,3137658),(1700,972878684850626695),(1701,1612350795918622799),(1703,7969822190145161560199),(1709,45083668160541),(1712,56631157776422),(1721,463918594066292761),(1722,463926292459585556),(1726,9187451426842921345160),(1728,436899197472735254),(1730,62128917159968),(1733,169328482099220),(1734,1148541614467506329),(1740,1585320400517308441),(1742,1148531717184946326),(1745,8782530966338594028248931724574726),(1746,74961370638297153993244804),(1747,1153061706366836926),(1756,436886549397905416),(1758,1819524075560099884),(1759,1153061708313141438),(1761,886453927976544622506294968343),(1762,572017632325910560),(1772,1842008535035191302),(1775,1396185707164614678),(1777,9408924968811555397777),(1778,27984830500),(1783,767606847874518221259964350482),(1789,202317723713553),(1791,1116979029519540358),(1793,195719848542244),(1802,23623114769),(1803,1148550411231920273),(1805,3911115115426409390098),(1808,3726490030009114501128),(1809,34156176199688194714189870),(1816,8523653207),(1817,62129185759264),(1819,1022569605905532871670086443017),(1821,1540287703248683030),(1826,140203236507823),(1831,77380144799411770892746909),(1832,1657386790648406055),(1847,262470492037476332792856092678),(1848,6247229765881803170348101124898822),(1855,14906410421715883860000),(1856,1477234009930588228),(1864,119687567288493311217205314),(1866,1860040527677186103),(1872,1612356293946564646),(1874,10920927384338698674184),(1876,1148550411634614491),(1878,69825498636343),(1880,11437445230550093045801),(1887,56631627538473),(1891,14647106643980540108804),(1894,3800421122591674408982),(1895,10773132750418941878293),(1902,8523276336),(1914,186923755429908),(1915,1035913683047718933),(1917,136349710737540),(1920,76774980719650129333895310),(1921,202326246514785),(1925,16644243509),(1927,25502294061),(1929,8855401011470265655346),(1930,77380403125888047138930848),(1931,227056332455986),(1933,1387137825308483604),(1934,3113051),(1939,572019281995743273),(1940,1783634381123207200),(1942,22817685581),(1943,1477228511097069575),(1944,13208364209364596613161),(1945,180326282944580),(1948,27985223762),(1951,56631627538454),(1960,53175367061162517051377537936527605766),(1965,3813849393540736296070471724484211554981560324),(1966,1540278906819895303),(1968,1013423728363749521),(1973,175924612145169),(1975,88520954478620),(1976,88520953921552),(1978,614085967227482262078724710548),(1991,202326179454993),(1992,243223518479818758),(1996,77380661308242536427020448),(1998,1842008533156143110),(2000,8486204919017993150497),(2001,1117016417277452433),(2003,55616233081574214498426901),(2011,463926290647785513),(2016,21103644623539124252712787714802597892),(2017,127006345191559),(2018,572019281996030039),(2020,136349912072213),(2022,594281345004011761899538546821),(2032,76775644667288107898036248),(2033,1711543788449021997),(2035,226506979524625),(2042,27985322085),(2044,4401748402645823513273701432918152),(2046,16710983780),(2051,195720318345317),(2056,8191210155471317213326),(2058,8855365009064546492550),(2061,140204444491959),(2062,8892357587952733921380),(2064,3579091736498885025817),(2068,1072088113765389842375961215001),(2070,8191340761509577040022),(2071,9408825870374407446678),(2077,828746454008995975),(2078,1531282152656896006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf247ae81091eb5 0x364071871f0eda 0x128452880f5017a 0x23d478588e109ba) (w 0x230418d80010a7a 0x1ec0ee8817039a 0x2f412e818a817b 0x1ec0e681dd102e)) (q (w 0x1ee29e80011e16 0x1ec083826f1e15 0xbdc10480cc817b 0xa8419187890592) (w 0x12066c543151a 0x2abc40b80cd0a0a 0x21540838f0b017a 0x1ec042860b02ce))) (q (q (w 0x2b2c104826a800b 0x58c058814c817b 0x124c1e18dff09ba 0xe8c093851b011e) (w 0x140e681dd102e 0x59c42a808500f6 0x4083853d1e16 0x248447080ae800b)) (q (w 0x3c2c00088f5027e 0x39c203dc92d0726 0x25344eb8c3d1eba 0xeb4397873112a2) (w 0x1b461180858636 0x32ac17382a702ee 0x24b42958c8b0942 0x2484470813f0692)))) (q (q (q (w 0x7bc460800111ea 0x3c2c00289030bda 0x38c7a840af8aca 0x29e4397832d1eba) (w 0x1c7c392895113ae 0x336250831b0686 0x369c0fd84390379 0x3bec11080cd0716)) (q (w 0x159444180af0212 0x322c1fa81ef0ab6 0x4fc1a4892d0a56 0x2484002890311c2) (w 0x17b4460800111ea 0x9d448740af9e16 0x128449480af020f 0x116a057c00111ea))) (q (q (w 0x45c7638da30fd6 0x7fa08bc31b019a 0x42403686a3054e 0x7242aa83e9054a) (w 0x180c23589192022 0x45c1c58dbf08c6 0x9d422280e301ea 0x2bc06184f714a2)) (q (w 0x17b40f789290636 0xd24496852b0942 0x240c4708f0b027e 0x447a8921000a) (w 0xc0c1d640af9182 0x19e44eb88170e62 0x3646ff81591b16 0x1448185531e16))))) (q (q (q (q (w 0x13fc001901482cb 0xa9401780a3014e 0x2141538327073a 0x1104173817700da) (w 0x3340848aed02ca 0x154c25081ef1252 0x14ac057854f1916 0x3c2c09f8349125a)) (q (w 0x2484002890311c2 0x17b4460800111ea 0x27c459c8028810b 0x40bc05287190fa6) (w 0x53c0c48d8b0146 0x7bc06c80ff1bfe 0x447a84a11e16 0x53e00289030a56))) (q (q (w 0x3b401a826b16b1 0x5c1108091054e 0x29405381a5054a 0x28a00bc38b0aca) (w 0xeda051c4ff0052 0xa9c01b87010896 0xbc1d3837f11c6 0x5c3e980a3078a)) (q (w 0x1284576902f0392 0xe442958c8b07ea 0xe2c0a78441071a 0x24b42a98565010a) (w 0x2484470813f0692 0x3c2c0f788c111ea 0x1448180af0a9e 0x1db200bc0010bda)))) (q (q (q (w 0xfa471d844b04ca 0x1a0a017c4a10636 0x294401789190bfa 0x24b42958929088a) (w 0x2384785813f0692 0x23d449080051206 0xe9a053c8c10002 0x8841568fcd032a)) (q (w 0x177c05f870081db 0xbc225877108e6 0x3b448c83e91c76 0x42477d80a714a2) (w 0xe441c6814f002e 0xc6c2b280850716 0xfd42a984a11252 0x14ac057854f1916))) (q (q (w 0x238409f8349125a 0x23d449080051206 0x3c2c2f688c10002 0x12840838928802f) (w 0x6f2042c00111ea 0xe2c05381fb123e 0x42477d80cd0442 0x155c1fa888302c6)) (q (w 0x14ac2f681ef1916 0x3c2c09f8349125a 0x2484002890311c2 0x21400b856511ea) (w 0x58a057c8c10002 0x42405340bf8ab2 0x3d408b838b017e 0x294422280d901c6)))))) (q (q (q (q (q (w 0x159400b80af0186 0xd24496852b010a 0x4fc47a892111c2 0x7bc00089291182) (w 0x3c2c00289030bda 0x96c54e8576802f 0xa7c194821b0ba6 0x362c4ed8ef4810b)) (q (w 0x2be0bb82e6814f 0x1f3a05fc52b0126 0xe943af85bf05be 0x1abc2a68acb0bf2) (w 0x158405380d9017e 0x2bb41528085121e 0x303448c8f6f0942 0x1a24295856909e6))) (q (q (w 0x3c2c09f8349125a 0x240c00b892111c2 0xc6c5848855000a 0x21600088f51182) (w 0x96c487829f043d 0x3bec09281551e7e 0x303448c80850212 0x24b4344852b09e6)) (q (w 0x2384785813f0692 0x23d449080051206 0x21600b88c10002 0x243c2df83cb1535) (w 0xa944ad83bb074a 0x322c57681c30a9a 0x1e4040815302e6 0x3dbc042805b07ea)))) (q (q (q (w 0x13cc18d8b0910aa 0x24641f086890a56 0x4fc1a4892d181a 0x230449088e11e16) (w 0x23d400b80051206 0xba435740858002 0x1a2429580850566 0xd24584892d10aa)) (q (w 0x4fc47a892111c2 0x400289031e16 0x5e00b88c10636 0x3c3c334847d1231) (w 0x24b44fb87e900aa 0x196c3af89f1121e 0xe6c5cc862d0cb2 0x238407986f90eee))) (q (q (w 0x24a47858017061a 0x15600088f50942 0x205c2ee85871fcd 0xa0c156822b1232) (w 0x243a042c21b0512 0xe2c2da8085094e 0x3e9c6ff824b069e 0x447a830d02c2)) (q (w 0x49c002890303de 0x17bc0ab80171e16 0x7bc00b830d024e 0x24b478580051206) (w 0x49c29a8418810b 0x15442a8085061a 0x3c2c00b80051206 0x35d448740559252))))) (q (q (q (q (w 0x98c14182010436 0x37fc125834f0b6a 0x3dbc7d3885502c2 0xc3400286570df2) (w 0x15414289190942 0x447a8f0b002e 0x3c2c00b830d081e 0x1567858017024e)) (q (w 0x21540b98dff01ad 0x48403c86570df2 0x3c2c00b805507ea 0xc34207800111ea) (w 0x70a00bcf0b002e 0x340a02ac18f014a 0x1ec46040798186 0x21612e801680f7))) (q (q (w 0x1f3205fc3e10231 0x176c1c588d705da 0x120c295867b1706 0x14481807b102e) (w 0x33600b89291182 0x1f9c3b2859308b5 0x2b0422284670916 0x35e180831b0942)) (q (w 0x2a60238e450151 0x19dc5d3848b0e69 0x35c05481c90716 0x120c05f8919019a) (w 0x14ac18088e1102e 0x220c0b0805b1242 0x21540f7892900f6 0x230418d80171612)))) (q (q (q (w 0x14481800111ea 0x70a054cf0b010a 0x5340b98c8b09c2 0x14ac44181610152) (w 0x2c2442a81ef010a 0x3c2c00088f500f6 0x230418d80051206 0x1a8c0d181fe810b)) (q (w 0x2cd45608a5101c6 0x21408483010942 0x23d449088e11252 0x230418d8001002e) (w 0x16a405787d2810b 0x16545ca890e8153 0x17d431386290b7e 0x447a84a1002e))) (q (q (w 0x1abc2d482e8815f 0x3360f78f1509f2 0x1bc17f80bf1231 0x156c40b8ea908de) (w 0x14ac3448e170126 0x15602a8dfe8127 0x1c7c02b8b75121d 0x5c76683431232)) (q (w 0x447a88c10636 0x2e6c75840bf8716 0x243c02b8919046a 0xe2c46080171c42) (w 0xbbc057827880af 0x1540b0805b00ae 0x13cc12e8aed054a 0x1a24066854d0a56))))))) (q (q (q (q (q (q (w 0x7bc04986af0932 0x5c58488551e16 0x447a88c10636 0x21403d80051206) (w 0x15408480be80ab 0x1ec04986af0932 0x214584885503de 0x447a88c10636)) (q (w 0x1448180171e16 0x37fc0ac8bf280ab 0x1c0a02bc9191e16 0x1fd430688711e3a) (w 0x1ee39a87e70eca 0x273c48c8f8f0915 0x1f1c180806f0906 0x141463b88d6810b))) (q (q (w 0x24b448c810b0bba 0x6d4030837e8127 0x175c04784d10ab6 0x15e402b80a90922) (w 0x21440b80c10126 0xc04228807b0f8e 0x248447081270d1a 0x2e2c42a81ef00aa)) (q (w 0x23d400b8929125a 0x3c2c00289030002 0x2e9c1c58f6080c3 0x1fac0428739102e) (w 0x30c2228c1d00f6 0x215449088e100c2 0x5c494892d1716 0x447a80051206)))) (q (q (q (w 0x18602a8f0b024e 0x16a44c58fa30ab9 0x1ec0428817085a 0x184346830108a2) (w 0x24b45c5885503de 0x240c785892111c2 0x23d400b8929000a 0x290c30040618002)) (q (w 0x235c01487c5078a 0x2d446ce85db0fa6 0x205c30f84830aa6 0xa61d183770a56) (w 0x15c406782b5018d 0xddc0148fa3029a 0x7bc29581c502e6 0x118a014c1270746))) (q (q (w 0x24a401480c30a9e 0x7bc1d1852b1576 0x7245a58c708053 0x4cc6ce81270746) (w 0x2aec72285b70052 0x7bc093852b0746 0x2e2c42a869b121e 0x154002890300c2)) (q (w 0x447a89291e16 0x15d43124029802e 0x57c0d08035056a 0x6941a78091044a) (w 0x2942358dff04b2 0x322c244841f02fe 0x14a42db85d30532 0x243c0f7812701a2))))) (q (q (q (q (w 0x240c01485ed066e 0x24647858055000a 0x447a892d002e 0x25040e38662806b) (w 0x1cc44a689551782 0xd41c583ad0e5e 0x14a406885b7054e 0xbfc0f7860b088a)) (q (w 0x23d432b88e1066e 0x240c01485ed0002 0x5c48c8127000a 0xd602a8f0b125a) (w 0x27ac4a68f911c75 0x238c3a18741006e 0x28c1e283a70812 0x40b43e9848f0ba2))) (q (q (w 0x12841f081ef0676 0x240c014800111ea 0x322c02a8127000a 0x198a01bc5ed1e16) (w 0x2f044a0838308a6 0x25344b58c6712aa 0xeb4153872f0e62 0x18632b838b0b6a)) (q (w 0x1ac478e82031a19 0x29e437e89550fee 0x24bc21487750eda 0x128447085050b52) (w 0x447a80170cae 0x2c8a042c0051206 0x1bc0f78037006a 0xcdc0308127121e)))) (q (q (q (w 0x182c78585ed05fe 0x1448180550052 0x2384490800111ea 0x24b448c8017010a) (w 0xeb47e08268806b 0x16dc39c86fd054e 0x3443f580e301ea 0xd43578c1d14a2)) (q (w 0x1bc17f8127010a 0x17b40f7892111c2 0x3c2c02a80051206 0xd600b8919125a) (w 0x534046831103f9 0xde0938c8b0b7a 0x1db4221899d16b1 0x16a4497808f0ba2))) (q (q (w 0xcdc48780370a0a 0x1542f6892d0942 0x246400088f51e16 0xd440b8495002e) (w 0x21601480051206 0x16a4050806b0b79 0x23627c86af024e 0xd440b8495010a)) (q (w 0x240c01485ed03de 0xd67858055000a 0xaf415b82bf0341 0x297c2e980570c4a) (w 0x15e42f681ef0b2a 0x105402a8f0b024e 0x17d400289030912 0x2bfa02bc0350052)))))) (q (q (q (q (q (w 0x155a042cea50796 0x32c42db848900ae 0x7bc01a80290b2a 0x49c00289030bda) (w 0x308202bc0551e16 0x1642048c3ad1372 0xe2c0e48ad91696 0x15c5b885db0122)) (q (w 0xd4042890f0b2a 0x205c09382ff00de 0xa42f6800103de 0x24b40028903002e) (w 0x339202bc0551e16 0x16545b885db1a72 0x14142948085121e 0xbfc03780350cae))) (q (q (w 0x5c0148001102e 0x24649680051206 0x2a5c256838f032d 0x26b415381cf075a) (w 0x12842db873912d6 0x3443f587df0fca 0x15c3578c1d088a 0x205c17f81270122)) (q (w 0x182c00b892111c2 0x40f7865711ea 0x240c01485ed125a 0x15e47858055000a) (w 0x6d40354017806a 0xf0c6ff85d706fe 0x15401b85a9011e 0x125478585ed03de)))) (q (q (q (w 0xa40028903002e 0x7bc00b8495011a 0x1448180290bda 0x37200bcf0b00aa) (w 0x17b400b80358a56 0x1448180550052 0x21347e28856800b 0x20c47b401790a6)) (q (w 0x44c4bc402991e6 0x246c022892a806f 0xc40008029186e 0x11fc52d4055800a) (w 0xa4286865711e6 0x143402a402991ee 0x10202bc0010052 0x196c5dd85c70286))) (q (q (w 0xbec52d8a750a16 0xf8423f827300aa 0x15c48d89251256 0x1060028031002e) (w 0x211c41481d10051 0x2c64316827c8053 0xf8423f85191526 0x246c472892b02f6)) (q (w 0xa400b80571072 0x15600280310002 0x1540e88fe11f41 0xc40008029002e) (w 0x2e744244029800a 0xa41fc890511d2 0x75402040298002 0xc640ad84b3002e))))) (q (q (q (q (w 0xc40008029027e 0xdc47d4017800a 0x2de46cc40298062 0x2ccc414847f006f) (w 0x10600088f30632 0x11fc52d85b9028d 0xc6c78981d509ea 0x234c30a40558002)) (q (w 0x17242e381430f8e 0x296c53a878d0cb6 0x142c0ea82730a92 0x22e423f80450a0e) (w 0x10402a88bb117e 0x10600280310112 0x352c71188d30af5 0x196c2e489f70f8e))) (q (q (w 0x1e1c3c6862d0cb2 0x152452d8a751b0a 0x23b4414847f03a2 0x44798319118a) (w 0x52202ac0050062 0x15e018882f01ce 0xde23f80e7006d 0x27dc3e38e510afd)) (q (w 0x1e342858e2311a6 0x196c2e485c70f0e 0x29d42a480450c5a 0xdc2598a5b05f6) (w 0x75423f805707c2 0x1e2450c804c806f 0x5c4354810d0222 0x2f9c48e88dd12f2)))) (q (q (q (w 0x1401889170002 0xdc41a81d101ce 0x10422b8055000a 0x7a01bc005002e) (w 0x35cc23f884f1c66 0x7e0ed8031109a 0x361417189e70095 0x11fc4278843127e)) (q (w 0x7c4208031109a 0x76c0028001108e 0xf1c737401f90a6 0x2944283850b07d2) (w 0x210c02284a114c2 0x213418d847f109e 0x115c42040418062 0x214c00f881b0082))) (q (q (w 0x140008037108e 0xb8c4cd401f802e 0x39c4bc810913a2 0x22d4480803111f6) (w 0xfe447488490052 0x7c00280170002 0x7e18c8828802f 0xa631d846d11d5)) (q (w 0x1cbc4fb8f1b063d 0x107201bc73113ae 0x7a429584db0a02 0x21341f0893d1036) (w 0x215c00a86870062 0xc442688530536 0x11623684608083 0x4245ed81f30ff9)))))))) (q (q (q (q (q (q (q (w 0x18ec4258f3f0796 0x2134022881b09b6 0x10442082e30062 0x5c0028001108e) (w 0x1ea00bcb0b10a6 0x11442888e230822 0x10847938395071e 0x34c00b40418602)) (q (w 0x5e0028b0b10a6 0x3c0a022c1e11725 0x2ef2025cc5f12ea 0x128418d8ec7044e) (w 0x15631d8906809b 0x1402bc0311676 0x1ae0008ae7003e 0x27c410987e91e1d))) (q (q (w 0xb4a041c96715ae 0x199463285c90c5a 0x1dc44aa87ab0cd2 0x11fc53083c70eda) (w 0x2362508b6d0a0e 0x27dc332862d1b85 0x102c3a1874112aa 0x37640468e3b0072)) (q (w 0x1b94376804d0106 0x141c2858e910826 0x29845b683c7079a 0xf8423f804b0942) (w 0x2b9c00f83f90966 0x1ac138806b0002 0x1e4c08e828e80d7 0xf1c74884c301ee)))) (q (q (q (w 0xc6c560844b0246 0x20e07a80e308fe 0x115481d80b10349 0x204404188b906c6) (w 0x20bc5288aaf01b2 0x7c259801717ca 0x14018804b0002 0xe401f82948107)) (q (w 0x38ec07185070236 0x2345288b6d1262 0x7c259847f0942 0x1ac041804b0002) (w 0xe60008ae707f2 0x4dc4cd81310349 0x11dc202403f9336 0x141c74883b900e6))) (q (q (w 0x1e2449789311c2a 0x1aec25087430eda 0x1814218404b8d32 0x112c3db804b0ad6) (w 0x128418d83e91bb2 0x12e07a80e315ce 0x42440a8f7104d9 0x1db43c48e3b1c2a)) (q (w 0x4ac2f0406b8942 0x9ec2bb82210436 0xf142df8acb121a 0x26744aa8b130cd2) (w 0x36402588bf00d6 0x2f9c3a4892b14a2 0xc448b80170302 0x23cc250891d11ba))))) (q (q (q (q (w 0xcfc002820f0002 0x1c7a035c0391202 0x2ee452987b30472 0xfa411a8341009a) (w 0x294407a84a10636 0x142c6b0404d9d7e 0x3c7410181c715b6 0x3794796866918ca)) (q (w 0x38c250899d12aa 0x1ce75f8a5101ea 0x1db449785051575 0x7b402688bf00e6) (w 0x1d24557892b102a 0xc448b801717ce 0x128448e88dd000a 0x240419f800111e6))) (q (q (w 0x1201cc06b0072 0x418c88290052 0xd2409388b88053 0x13641789130966) (w 0x362c07182d5005d 0x1dd43b8871b0f8e 0x83c2f78109097e 0xfa439484db03de)) (q (w 0xf8425084b30636 0x42479f88b6805f 0x7bc10785ef0c76 0x317a035c82309b6) (w 0xc6c0178f170fbe 0xfcc416402f8942 0x7bc0f887fb0c76 0x4ac1fa8a2e80e7)))) (q (q (q (w 0x20b426d85ef0242 0xb8c039863b1676 0x2b9c02b802f00d6 0x1400b80390052) (w 0x2d0c02d8cbe8053 0x22e403d8d7d06c6 0x7bc026834908a2 0x5c489882f09b6)) (q (w 0xc401483010072 0x2b9c00f84b3000a 0x1fb4020402f8002 0xc4014802f0602) (w 0x2b9c00f84b3000a 0xc402a402f8002 0xa434d8041800a 0x1fac274892e809b))) (q (q (w 0xa3c3be87750f9a 0x7d408a8ec704aa 0xf843f6802b166a 0x14f418d84a10602) (w 0xbc02684b30062 0xa45738001003e 0x122015c0050072 0x36407c80370996)) (q (w 0x7bc022812706c6 0x12cc41c88c309b6 0x136c80d8822806f 0x157422e80c280ab) (w 0x794295805514aa 0xc43f680370d0e 0x3e6406140378602 0x1560f881cb06da)))))) (q (q (q (q (q (w 0xbc026802b006d 0x140008ae7003e 0xa60148039002e 0x3bd2015ce370811) (w 0x15841e589150306 0x2f9c49e863b121a 0x3bc46e8031122e 0x14014800111e6)) (q (w 0x245c79f8ba4805f 0x83c2f781090062 0xde41a81ef09b6 0x1246a48c0b00c1) (w 0x49c07c80ff034a 0xcdc45f8363008a 0x245c48e88dd0692 0x7bc26d88350062))) (q (q (w 0x23cc0178037106a 0x1400b80290002 0x2145d240458072 0x15440a8c0b00de) (w 0x1144958687002a 0xbc41a84db006e 0x5c01c802911e6 0x4b200ac0050002)) (q (w 0x5e28985e907ce 0x199a014c63b0009 0xbe57380051f6e 0x12a01bc0630009) (w 0xc4483890907c2 0x12cc00a860b000a 0xe60008ae7003e 0x172c7408f5d1cdd)))) (q (q (q (w 0x1d0c3b685b90cb2 0xf2c2b585bb0bb2 0x1431d8a510072 0x2b9c00f84a10966) (w 0x98413540398002 0x386c7968aad068a 0x141c748853f0972 0x1cc473f871f0896)) (q (w 0x2cd452880e30d46 0xc6c01c8ac10966 0x4573801f0942 0x127432c8c8c808b) (w 0x150423b83fb0ea2 0x294422583dd008a 0xc6c01c8ac10966 0x4573801f0942))) (q (q (w 0x15f474840458f12 0x294422580451512 0xc6c01c8ac10966 0x4573801f0942) (w 0x8e41df876d0e86 0x1ecc6ec80150c16 0x2b042598a510896 0x7c250831b0072)) (q (w 0xc4489800115ce 0xfac7984045800a 0x1e9c1f08d051262 0x8e4022871f0eda) (w 0x112c3d987bb017a 0x3ab401c8ac114a2 0x12cc00a860b0636 0x4573801f0942))))) (q (q (q (q (w 0x195c22b891a8073 0x22e401489070b76 0xe42508031105e 0x4573801f000a) (w 0x1d240148910808b 0x2b9c00f804507c2 0x115c45b40498002 0x199c024804b8c76)) (q (w 0xe657380050072 0x142c2e587a70f71 0x2be42ec8b130a0e 0xf843a480390796) (w 0x12cc00a860b008a 0x4573801f0942 0x2d2c023801c8073 0x14740e18d1b1276))) (q (q (w 0x242c481a702ee 0x26dc72784f315da 0x36422483ab0a56 0x12cc1a480a71072) (w 0x42441882290d16 0x7c014882d1e7e 0xe41fc82e1105e 0x1401880150002)) (q (w 0x3ce43d3401d95ce 0xb8c1aa822d1832 0x3cfc084801d1046 0xb844178029105a) (w 0xfe400f84a10062 0x140008ae70072 0xbc417401d802a 0xbe57380050062)))) (q (q (q (w 0x14ac4fe898b2039 0x15b4014891102ba 0xcec00a868b0082 0x136c00f84a11ab6) (w 0xfe4002801d005e 0xa60008ae70072 0xae42b4898b0011 0x3bdc01b81e90a56)) (q (w 0x136c01481bb1f6e 0x143458031005e 0xe41fc801d002a 0x344a014c00115ce) (w 0xf1c2008487046e 0x38ec25684031f22 0x25344d68a431282 0x1f7c3f280e30dfa))) (q (q (w 0x5c60e8a510fd6 0x12cc00a860b0cae 0x20c401480390942 0x20bc000801f07c2) (w 0x7457380050062 0xccc78d81be805f 0x1da43d3871b065a 0x20c425989670d52)) (q (w 0x20bc000801f07c2 0x7457380050062 0xdc01a83aa806f 0xfe400a802f1072) (w 0x401488230072 0x16c650402f95ce 0x10c0f786f502d6 0x38c07a8ef70f92))))))) (q (q (q (q (q (q (w 0x6ec1e5820901b2 0x22e41b18655161e 0x5434584b30062 0xbc26d8029003a) (w 0x2b9c01c83f9000a 0x2f2c20140378002 0x25345218941125e 0x3dbc3ef87e501c6)) (q (w 0x5c60e8b0b14a2 0x5434584a10cae 0xfe4002802f09b6 0x2b9c00f83e10072) (w 0x298c00e80370002 0xa402580051ffa 0xdc75f8005005e 0x4573801f003a))) (q (q (w 0x1612283508003 0x69200ac48f079d 0x4258401780ea 0x860008020803b) (w 0x5dc543851f012d 0x79c4e08a6d1e02 0xbe38683048053 0x2ea01bcc3b0501)) (q (w 0x69201cc00103c6 0xf640f68d4f070a 0x14b481e40418002 0x3ac3f286d7135a) (w 0x286401b40438cca 0x1ccc39b86b71346 0x40e0403783b6 0x11e0008214808b)))) (q (q (q (w 0x3ea024c001042d 0x4081404b8002 0x1560008210809b 0xcd202bc0010445) (w 0x419c405b8002 0x18e000835a80c3 0xd92035c0010481 0x41b440738002)) (q (w 0x1ee000836e80eb 0xfba041c0010709 0x421540858002 0x24600088f0811b) (w 0xb02049c00101f9 0x41ec40978002 0x4600080108143 0xb42051c0010209))) (q (q (w 0x44c640a58002 0x2a6000821c814f 0x62057c0010339 0x400340198002) (w 0x2c6000830e800f 0x165a05dc001030d 0x41bc40bd8002 0x306000828c817f)) (q (w 0x4f2061c0011d9d 0x40b640cd8002 0xee000803a819f 0x5a000c00109dd) (w 0x5e0508163009e 0x28e2027c02516c5 0x18b47508581089e 0x28e05181a481a3))))) (q (q (q (q (w 0x264203ec07d0625 0x1940a240d3879a 0x2adc38280b50d46 0x1adc1a18c3f0c62) (w 0x8ec11e895112aa 0x1b6439787310e66 0x75c12983030766 0x131c183808480cb)) (q (w 0x7941fe836d0ae2 0xb5c35e8098816b 0x2cc6fd8b0507be 0x1afc3e380d30026) (w 0xecc39987351486 0x30b440b81d70906 0x148c084810f016a 0x182c031819500da))) (q (q (w 0x2140d680588027 0xdb405a84c718d2 0x794031852307fa 0x4c0324059832a) (w 0x248448c8059102e 0x42436840138c16 0x75c009838b016e 0x1b402c8c2d102e)) (q (w 0x182c03181e5032a 0x19602581a48027 0x173c036c04d0201 0x2ce7ce8b468133) (w 0x163205ac0d91731 0x26c03b81c302ee 0x1b8a03bc1e30272 0xac40618def0d8a)))) (q (q (q (w 0x1e6c6098637094a 0xf2c4ce84ad096a 0x249c63d8290816f 0x1b9c04840c3933a) (w 0x1e2439380b681a7 0xb403240b78f26 0x31406381610136 0x205c17c81e70102)) (q (w 0x2dc2a48e1508de 0x20dc09480a7121e 0x2842d5402d8042 0x215440b806580c6) (w 0x4a401681d503ba 0x20dc4608393014e 0x1e243178f38805b 0x3165b188c0816f))) (q (q (w 0x31e4c7818515d1 0x2de53580b70a85 0x293206bc29710a9 0x82c31b84a5143a) (w 0x255460984ad18ca 0xe4c4e687f1133a 0xc2a06ec6570796 0x22c0cc8ff902ea)) (q (w 0x27c04d805b034a 0x2ffc06e85050052 0x4a40a680170cae 0x75442a80630142) (w 0x31c40b80c5039a 0x24844608089005a 0x243c1e588370cd6 0x16aa014c0211252)))))) (q (q (q (q (q (w 0x77440b812900c6 0x243c08f8028805b 0xb2014c0211206 0x159c069402d8142) (w 0x250c609879b0d46 0x1e2407880e100ba 0x120470a859b11ce 0x2fe202ec3cb03aa)) (q (w 0x13402981a508de 0x79c0b080d90096 0x205a026c2f90102 0xdc1d74053813a) (w 0x2dc28781db0726 0xe4c0ed89210112 0x240c010890f1182 0x1adc4d180e8806f))) (q (q (w 0x1cc43998737133a 0xa601b80288117 0x11c1c080bb0549 0x2fc0d2804b00e6) (w 0x69402285b4806f 0x2c409d806306a6 0x25c032404b819a 0x1344944065825e)) (q (w 0x215402e8271102e 0xdc48c805b0796 0x243c47080cd067a 0x2f4000812f012e) (w 0x205a039c021106e 0x234032820103f2 0x20dc05e8097121e 0xe2c06b802100e6)))) (q (q (q (w 0xba000c8370002 0xec41c18c75015a 0x296c39887f1085e 0x9c432b846902a2) (w 0x16d412682a71232 0x310c09d835306aa 0x12c42a8fc91602 0x409f80230162)) (q (w 0x23844878903000e 0x84014833b06b2 0x24c051400191ea 0x33ec5da8a188053) (w 0x600e8000805f 0x2032c021121d 0x1ac3a640739d5a 0x32c3c485eb0b9a))) (q (q (w 0x37144ac8ac71a6a 0x158425080d50a86 0x243c49086570a1a 0x1ae01088c1000e) (w 0x1f5c054807f0511 0x246412682db06aa 0x20dc46080a700d6 0x21c03980011252)) (q (w 0x3dd2035c01d0002 0x2a444608855012e 0x20dc2508ead016a 0x195c000850d096e) (w 0x2b1c37b8dbc80e7 0x128402f80d51a6a 0x2384490890f03b6 0x1ac000850d00e6))))) (q (q (q (q (w 0x256202fc01d0042 0x1942e088c1000e 0x17c000850d1d5a 0x744814001803a) (w 0x7448740018002 0x294114865480bf 0x17e010805e80d7 0x1ec0b48be10639)) (q (w 0x135c05381e90252 0x205a03dc00100e7 0x149476e82ff0132 0x1ec00084d70066) (w 0x1ee00e89288067 0x2c0451540338066 0x744608007012e 0x7441b40338066))) (q (q (w 0x69200fc01f0066 0x18c292807d00ee 0x205c0eb8b628067 0x4fc02780010066) (w 0x3ccc0214033803e 0x2c4c5ff874301ba 0xcec04486570282 0x2aa021c3cb16c6)) (q (w 0x1c9c36b89551fc6 0x13e3fc87f10e72 0x377c03389c50191 0x1c7c36786f5068e) (w 0x14f4021804f0186 0x248404486570002 0xcc19d80710726 0x1ff2019c05f003e)))) (q (q (q (w 0xf2c273884d0ac6 0xf2c46d404380e2 0x7940f58042809f 0x1ac292800f039a) (w 0xcc01884d50d16 0x3e00f805f0002 0xc609f8fc9009d 0xce46080071455)) (q (w 0x9442db802700a1 0xe2c64e800d1f86 0x4fc0f2804b0066 0x2304000813b0a4a) (w 0x1fac23d80b08003 0x3f245158c1d1602 0x4fc46080070002 0x600f800f003a))) (q (q (w 0x1ec000801d11e9 0x362cf84ce8003 0x60008e3100bd 0x84000811f121d) (w 0x1b8c02a4001803a 0x29c41b400f8d42 0x31542cf401f814a 0x7b42a4816108de)) (q (w 0x132013c02d0142 0x20401388550252 0x1e2470a881705f2 0x9c41e589291626) (w 0x23d441b801f00ca 0xce0398902804f 0x9e41b88f5004e 0x14a021c38d075d))))))))) (q (q (q (q (q (q (w 0x18c04a88e70902 0x24a427183cb031a 0x23d4496813f0af2 0x9c0ed853d00ca) (w 0x230449080df0002 0x34045d1404b804e 0x25544d18f1d1a2e 0x1cbc398873713ee)) (q (w 0xaa4384404d8002 0x10c1c8805d086e 0x2c02688610e2a 0x76c017804b10aa) (w 0x248401385610112 0x24a2005c0651182 0x23d446080130876 0x24b404480270af2))) (q (q (w 0x2e000800b1206 0x2364048803d0dc5 0xc47e4843700d2 0xf2c0058855004a) (w 0x224013813f1182 0x3a005c0650ac2 0x401c11d801b0b9a 0x2f7c60c84091c06)) (q (w 0x1d944fb8e950e8e 0x12841e584ad0ebe 0x2c032856107c2 0x12005c8c11242) (w 0x11a002c0b10742 0x23d2007c02900b6 0x2c49680b11972 0x18449640138002)))) (q (q (q (w 0x6e00588370002 0x2c49680b1007d 0xf2c01540278002 0x1d7c3b2874707c2) (w 0x2a40078855145a 0x4c00d80270006 0x243c4968561000a 0x2c19d80b111c2)) (q (w 0xa92001c0210002 0x69405d839902f2 0x6405f80470b3e 0x28400f88f5125a) (w 0x205a002c001106e 0x9243c480811c2a 0xf2c002805b1626 0x240c41b801f121e))) (q (q (w 0x246449688f5093e 0x1601080010006 0x644127837d006d 0x924060828b054a) (w 0x205c282808105f2 0x2c4c3c48e150a86 0x1442a81d50796 0x243c16d849f1206)) (q (w 0x23d449680031232 0x840008837003e 0x243c0168a64800b 0x14494847f003e) (w 0x2e010883711ea 0x21540ea805d06e1 0x22423f83cb0016 0x840028929121e))))) (q (q (q (q (w 0x1647a88370066 0x1b5c4aa814b1e51 0x1e4c3c482f30e72 0x385416680e501b6) (w 0x2e0ed848103b2 0x10c1da83910e11 0x33c267400f90c2 0x138c29b82e50322)) (q (w 0x246424f8005027e 0x449688f50006 0xed4155800e8027 0x3f24045800b02a2) (w 0x240c0ed801310aa 0x2484044860b093e 0xc48c88c1121e 0x1409f88f5125a))) (q (q (w 0x243a005c0210002 0x2c494800502fa 0x16440b400f8042 0x243c0078903148a) (w 0x24a400288f5125a 0x3e00080210016 0x24a4007842510a9 0x8448780050016)) (q (w 0x79c0418da4800b 0x1e2470a88170102 0x243c26e8acb133a 0x14f425b8837003e) (w 0x2e01080050942 0x81456582310825 0x3604810850b03b6 0x2c250811303b6)))) (q (q (q (w 0x248448788c1000a 0x2462005c0210112 0x240c4968003181a 0x12005c0010016) (w 0x84487800b1762 0x21402d8078800b 0x2e00081e5125a 0x2c449683091231)) (q (w 0x740008003000a 0x8d468280d08007 0x1600180010c62 0x1d401c88df0aa1) (w 0x18441b400f83c6 0x8401189028027 0x449640198006 0x12421f80ae8003))) (q (q (w 0xc0378db88037 0xec0a6800e803f 0x77400f400f8142 0xf2c031800f102e) (w 0x840008837121e 0x196425185ba803f 0x1e2473f8cf70e06 0x81458987310e86)) (q (w 0x248400f885503aa 0x243c1e588c111c2 0x15ca00fc0210006 0x7c494830108fe) (w 0x8400188f5121e 0x16a00fc9030032 0x124c047801b19da 0x79c00780110dde)))))) (q (q (q (q (q (w 0x20dc0ed9028801f 0x205c0b78855001e 0x1e243f48e8115d2 0x27c449487390e8e) (w 0x2cec3b48765133a 0x23041e5801f093a 0x240c48788e11242 0x3e01080030002)) (q (w 0x400780190025 0x104c05988368023 0x3cbc2a1850700c2 0x1b5c3a387891d02) (w 0x8143b48765133a 0x23844908011093a 0x243c1e5800f000e 0x8400180011206))) (q (q (w 0x262c00a855c801f 0x16b2008c4d703de 0x1144db8c690a42 0x65429385690012) (w 0x1a24291801106e6 0x840018001001e 0x172c00284fc8013 0x25543cd8f1d0cca)) (q (w 0x1cbc398895113ee 0x182c48788e11242 0x1c401840058042 0x205c6f18837004a) (w 0x2442a80051ed6 0x148c48783cb1182 0xc000800f0d12 0xd401840058042)))) (q (q (q (w 0x1c6c6883700e2 0x4007890f000a 0x2e2002c0210006 0x5c1eb859f00ae) (w 0x301426b804104be 0x1e01081f10a46 0x1f8c24184070f89 0x106c40b83db00de)) (q (w 0x243c1e584d7000e 0x1e01080031252 0x2b341198235033d 0x4d437a87430e26) (w 0x1c41b83251fea 0xf2c47089211182 0x3c2e08301096e 0x448780051252))) (q (q (w 0x2a003c0210006 0x4ec2668d9d04ee 0x205c06c81f10746 0x363441b8a45064a) (w 0x3c4708921000e 0x1449484b7121e 0x1e01080030002 0x205c26b806d0019)) (q (w 0x243c2128465106e 0x14494800f0a46 0x84000800710aa 0x189c636867c800b) (w 0x3aa42f98689002a 0x16fc48c89290e62 0x176475f82751626 0xf2c00288f50942))))) (q (w 0xc0078001121e 0x1d0042 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,(R u36 Z1831 36),Z2851⟩,⟨⟨Z184,Z4020,Z184,Z184⟩,Z1035,(R u36 Z2029 36),(R Z3261 u125 125)⟩,⟨⟨Z497,Z4137,Z497,Z497⟩,(R u32 Z1200 32),(R (R Z2380 u106 106) u126 126),Z3521⟩,⟨Z671,(R u85 Z1487 85),(R (R Z2618 u52 52) u59 59),Z3755⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,(R u101 Z1896 101),Z2906⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2067 42) 57),Z3323⟩,⟨⟨Z541,(R Z4156 u60 60),Z541,Z541⟩,(R u57 Z1248 57),Z2413,Z3575⟩,⟨Z723,Z1597,Z2684,Z3782⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,(R u101 Z1941 101),(R u122 Z3089 122)⟩,⟨⟨Z402,(R Z4062 u60 60),Z402,Z402⟩,(R u85 Z1110 85),(R (R Z2195 u44 44) u59 59),Z3399⟩,⟨Z566,(R (R Z1363 u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3652⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1692 65) 101),(R u62 Z2764 62),Z3826⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3989,(R u36 Z150 36),(R u36 Z150 36)⟩,Z992,(R u101 Z1995 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u42 Z466 42),(R Z4097 u60 60),(R u42 Z466 42),(R u42 Z466 42)⟩,(R u85 Z1166 85),(R (R Z2273 u100 100) u106 106),Z3473⟩,⟨Z612,Z1429,(R u57 Z2490 57),Z3708⟩,⟨(R u79 Z804 79),(R u36 Z1773 36),Z2813,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2858⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,Z1039,Z2045,Z3298⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1215,Z2385,Z3545⟩,⟨Z698,(R (R Z1548 u96 96) u126 126),Z2639,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z930,Z1905,Z2910⟩,⟨⟨(R Z349 u69 69),Z4046,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1077 21),(R u57 Z2080 57),Z3331⟩,⟨⟨(R u79 Z545 79),(R Z4162 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1296,(R u79 Z2417 79),Z3589⟩,⟨(R u79 Z757 79),(R u32 Z1614 32),(R Z2694 u100 100),Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,(R u37 Z1960 37),(R u122 Z3093 122)⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,(R u21 Z1131 21),Z2214,Z3427⟩,⟨(R (R Z589 u28 28) u44 44),Z1372,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3658⟩,⟨(R u79 Z775 79),(R u36 Z1724 36),(R u62 Z2768 62),Z3830⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4000,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u42 Z472 42),Z4124,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1170 85),(R u37 Z2290 37),Z3496⟩,⟨Z616,Z1436,Z2551,Z3715⟩,⟨(R u79 Z810 79),Z1785,Z2823,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,(R u37 Z1875 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z290,Z4030,Z290,Z290⟩,(R u21 Z1046 21),Z2052,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,Z1224,Z2394,Z3563⟩,⟨Z705,(R u32 Z1558 32),(R (R Z2644 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z374,Z4052,Z374,Z374⟩,(R u21 Z1083 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3337⟩,⟨(R u79 Z550 79),(R (R Z1313 u30 30) u58 58),(R u79 Z2424 79),Z3615⟩,⟨(R u79 Z763 79),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2699 u100 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,(R u37 Z1971 37),Z3097⟩,⟨⟨(R u65 Z434 65),Z4089,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R (R Z2220 u105 105) u123 123),Z3434⟩,⟨Z597,(R (R Z1389 u89 89) u123 123),Z2475,Z3665⟩,⟨Z790,(R u42 Z1729 42),Z2791,Z3835⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4007,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1020,(R u36 Z2016 36),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u42 Z477 42),Z4128,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u32 Z1187 32),(R u101 Z2311 101),Z3506⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1443 u96 96),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨Z818,Z1811,Z2832,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u101 Z1891 101),Z2889⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4036,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1062 85),(R Z2059 u100 100),Z3319⟩,⟨⟨(R Z533 u15 15),(R Z4151 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1232 u96 96),(R Z2408 u15 15),Z3569⟩,⟨Z718,(R u79 Z1591 79),Z2677,Z3775⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3939,(R u1 Z90 1),(R u1 Z90 1)⟩,Z953,(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z392,Z4058,Z392,Z392⟩,(R u85 Z1106 85),Z2188,Z3351⟩,⟨(R u79 Z556 79),(R Z1335 u89 89),(R u79 Z2428 79),Z3619⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z985,(R u101 Z1985 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R u85 Z1156 85),Z2259,Z3443⟩,⟨Z607,Z1422,Z2484,Z3680⟩,⟨Z795,(R (R Z1760 u100 100) u106 106),(R Z2804 u126 126),Z3861⟩⟩,⟨⟨⟨Z175,(R Z4012 u60 60),Z175,Z175⟩,Z1024,(R u36 Z2023 36),Z3247⟩,⟨⟨Z486,Z4133,Z486,Z486⟩,Z1195,Z2370,Z3512⟩,⟨Z650,(R u21 Z1462 21),Z2594,Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1815 u100 100),Z2840,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2852⟩,⟨⟨(R Z191 u100 100),Z4021,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1036,(R u36 Z2030 36),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z499,(R Z4138 u60 60),Z499,Z499⟩,(R u32 Z1202 32),(R (R Z2381 u106 106) u126 126),Z3522⟩,⟨(R (R Z694 u30 30) u46 46),(R (R Z1496 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨Z61,Z3924,Z61,Z61⟩,Z926,(R u101 Z1898 101),Z2907⟩,⟨⟨(R u79 Z343 79),Z4043,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1073 85),(R u57 (R u42 Z2070 42) 57),Z3325⟩,⟨⟨Z542,(R Z4157 u60 60),Z542,Z542⟩,(R u57 Z1251 57),Z2414,Z3577⟩,⟨(R u79 Z751 79),(R u79 Z1598 79),Z2686,Z3783⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,Z1957,(R u122 Z3090 122)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,(R u85 Z1111 85),Z2201,Z3412⟩,⟨Z567,(R (R Z1364 u28 28) u59 59),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3653⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1698 65) 101),Z2765,Z3827⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3991,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1010 u28 28),(R u101 Z1996 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u42 Z469 42),(R Z4098 u60 60),(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1167 85),(R (R Z2275 u100 100) u106 106),Z3488⟩,⟨Z613,Z1430,Z2511,Z3710⟩,⟨(R u79 Z805 79),(R u36 Z1774 36),Z2814,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2859⟩,⟨⟨Z284,Z4027,Z284,Z284⟩,Z1040,Z2046,Z3307⟩,⟨⟨Z515,Z4143,Z515,Z515⟩,Z1218,Z2387,Z3547⟩,⟨Z701,Z1553,(R (R Z2641 u113 113) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R u37 Z1906 37),Z2911⟩,⟨⟨Z353,(R Z4047 u60 60),Z353,Z353⟩,(R u21 Z1079 21),(R u42 Z2126 42),Z3333⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2418 79),Z3610⟩,⟨(R u79 Z760 79),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2696 u100 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R u37 Z1961 37),(R u122 Z3094 122)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R (R Z2217 u105 105) u123 123),Z3430⟩,⟨(R (R Z590 u28 28) u44 44),Z1373,Z2467,Z3660⟩,⟨(R u79 Z776 79),(R u42 (R u36 Z1726 36) 42),(R u62 Z2770 62),Z3831⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z2000 101),Z3211⟩,⟨⟨Z473,Z4125,Z473,Z473⟩,(R u85 Z1171 85),(R u37 Z2291 37),Z3500⟩,⟨Z617,Z1440,Z2560,Z3716⟩,⟨(R u79 Z812 79),Z1791,Z2824,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨Z291,(R Z4031 u60 60),Z291,Z291⟩,(R u21 (R Z1059 u5 5) 21),Z2053,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1227,Z2399,Z3564⟩,⟨Z708,(R u32 Z1560 32),(R (R Z2646 u113 113) u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z378,Z4055,Z378,Z378⟩,(R u85 Z1103 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3339⟩,⟨(R u79 Z551 79),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2425,Z3616⟩,⟨(R u79 Z764 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R u37 Z1972 37),Z3098⟩,⟨⟨(R u65 Z437 65),Z4090,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1143 21),(R (R Z2222 u105 105) u123 123),Z3436⟩,⟨Z600,(R (R Z1390 u89 89) u123 123),Z2478,Z3666⟩,⟨(R u32 Z791 32),(R u42 Z1732 42),Z2792,Z3837⟩⟩,⟨⟨⟨Z162,Z4008,Z162,Z162⟩,Z1021,(R u36 Z2017 36),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u42 Z478 42),Z4129,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u32 Z1190 32),(R u101 Z2317 101),Z3508⟩,⟨(R u79 Z645 79),(R Z1445 u96 96),(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨Z821,(R Z1812 u100 100),Z2837,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,(R u101 Z1892 101),Z2893⟩,⟨⟨(R u79 Z331 79),Z4037,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1064 85),(R Z2060 u100 100),Z3320⟩,⟨⟨(R Z534 u15 15),Z4153,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u57 Z1239 57),Z2409,Z3570⟩,⟨Z719,Z1592,Z2678,Z3776⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,Z954,(R u101 Z1936 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z395,Z4059,Z395,Z395⟩,(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),Z3352⟩,⟨(R u79 Z557 79),Z1341,Z2429,Z3620⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3821⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,Z988,(R u101 Z1986 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,(R u85 Z1157 85),Z2268,Z3447⟩,⟨Z609,Z1423,Z2485,Z3683⟩,⟨(R u32 Z796 32),Z1765,Z2806,Z3866⟩⟩,⟨⟨⟨Z178,Z4016,Z178,Z178⟩,Z1030,(R u36 Z2024 36),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,(R u32 Z1196 32),(R (R Z2376 u106 106) u126 126),Z3514⟩,⟨Z651,(R Z1470 u30 30),Z2613,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),Z2841,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z896,(R (R u36 Z1840 36) u44 44),Z2855⟩,⟨⟨(R Z192 u100 100),Z4024,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1037,Z2031,Z3295⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,Z1205,Z2382,Z3524⟩,⟨(R (R Z695 u30 30) u46 46),Z1532,Z2626,Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,Z928,(R u101 Z1901 101),Z2908⟩,⟨⟨(R u79 Z344 79),Z4044,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 (R u42 Z2074 42) 57),Z3327⟩,⟨⟨(R u79 Z543 79),Z4160,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1256,(R u79 Z2415 79),Z3578⟩,⟨(R u79 Z755 79),(R u79 Z1599 79),Z2688,Z3784⟩⟩,⟨⟨⟨Z113,Z3948,Z113,Z113⟩,Z967,Z1958,(R u122 Z3091 122)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R u85 Z1112 85),Z2203,Z3422⟩,⟨(R Z586 u28 28),(R (R Z1365 u28 28) u59 59),(R (R Z2459 u46 46) u64 64),Z3654⟩,⟨(R u79 Z773 79),Z1712,Z2766,Z3828⟩⟩,⟨⟨⟨Z152,Z3992,Z152,Z152⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1997 101),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R u85 Z1168 85),Z2276,Z3491⟩,⟨Z614,Z1434,Z2541,Z3712⟩,⟨(R u79 Z807 79),(R u36 Z1775 36),Z2815,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2863⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,Z1041,Z2047,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,Z1220,Z2388,Z3550⟩,⟨Z702,(R u32 Z1554 32),(R (R Z2642 u113 113) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3932,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨Z369,Z4049,Z369,Z369⟩,(R u21 Z1080 21),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3334⟩,⟨⟨Z547,(R Z4166 u60 60),Z547,Z547⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2420,Z3613⟩,⟨(R u79 Z761 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2697 u100 100),Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z971,(R u37 Z1969 37),Z3095⟩,⟨⟨(R u1 Z411 1),Z4087,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1140 21),(R Z2218 u105 105),Z3432⟩,⟨(R (R Z591 u28 28) u44 44),Z1375,Z2472,Z3661⟩,⟨Z777,(R u42 (R u36 Z1727 36) 42),(R u62 Z2771 62),Z3832⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4002,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1016,Z2009,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u42 Z474 42),Z4126,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1180,(R Z2299 u46 46),Z3501⟩,⟨Z618,(R Z1441 u96 96),(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨Z814,Z1808,Z2829,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z908,(R u101 Z1889 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z293,Z4033,Z293,Z293⟩,(R u85 Z1060 85),Z2057,Z3317⟩,⟨⟨Z528,Z4149,Z528,Z528⟩,(R Z1229 u96 96),(R Z2404 u15 15),Z3566⟩,⟨Z715,(R u32 Z1562 32),Z2674,Z3769⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,Z945,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z388,Z4056,Z388,Z388⟩,(R u85 Z1104 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3340⟩,⟨Z554,Z1325,(R u79 Z2426 79),Z3617⟩,⟨(R u79 Z765 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,(R u37 Z1974 37),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1144 21),Z2255,Z3437⟩,⟨Z601,(R (R Z1391 u89 89) u123 123),Z2482,Z3668⟩,⟨(R u32 Z793 32),Z1757,Z2798,Z3840⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,Z1022,Z2019,Z3245⟩,⟨⟨(R u42 Z479 42),(R Z4130 u60 60),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u32 Z1191 32),(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨(R u79 Z647 79),Z1447,(R u122 Z2581 122),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),Z2838,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,(R u101 Z1894 101),Z2894⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,(R u85 Z1065 85),(R Z2062 u100 100),Z3321⟩,⟨⟨(R Z538 u15 15),Z4154,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u57 Z1242 57),Z2411,Z3572⟩,⟨Z720,(R u79 Z1595 79),Z2680,Z3778⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,Z956,(R u101 Z1938 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u85 Z1108 85),(R (R Z2193 u44 44) u59 59),Z3385⟩,⟨Z558,Z1353,Z2435,Z3644⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3984,(R u36 Z148 36),(R u36 Z148 36)⟩,Z989,(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,(R u85 Z1158 85),(R (R Z2270 u100 100) u106 106),Z3458⟩,⟨Z610,Z1424,Z2486,Z3689⟩,⟨(R u32 Z797 32),(R u36 Z1770 36),Z2811,Z3868⟩⟩,⟨⟨⟨Z179,Z4017,Z179,Z179⟩,Z1033,Z2025,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u32 Z1197 32),(R (R Z2378 u106 106) u126 126),Z3515⟩,⟨(R u79 Z657 79),(R u85 Z1475 85),(R (R Z2615 u52 52) u59 59),Z3753⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),Z2849,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3904,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R (R u36 Z1841 36) u52 52),Z2856⟩,⟨⟨(R Z193 u100 100),Z4025,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1038,Z2035,Z3296⟩,⟨⟨(R Z510 u106 106),Z4141,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1214,Z2383,Z3525⟩,⟨(R (R Z697 u30 30) u46 46),Z1543,Z2630,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨(R u79 Z346 79),Z4045,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1076,(R u57 Z2076 57),Z3328⟩,⟨⟨(R u79 Z544 79),Z4161,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1288,Z2416,Z3579⟩,⟨(R u79 Z756 79),(R Z1601 u96 96),Z2691,Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,Z968,(R u37 Z1959 37),(R u122 Z3092 122)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R u21 Z1130 21),Z2205,Z3424⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R u79 Z774 79),(R u42 (R u36 Z1723 36) 42),(R u62 Z2767 62),Z3829⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R u85 Z1169 85),(R u37 Z2287 37),Z3495⟩,⟨Z615,Z1435,Z2548,Z3713⟩,⟨(R u79 Z808 79),Z1782,Z2816,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,(R u37 Z1873 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z288,Z4029,Z288,Z288⟩,(R u21 Z1044 21),Z2051,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z520,(R Z4145 u60 60),Z520,Z520⟩,Z1221,Z2390,Z3557⟩,⟨Z704,(R u32 Z1557 32),(R Z2643 u113 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z941,(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨Z370,Z4051,Z370,Z370⟩,(R u21 Z1082 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3335⟩,⟨Z548,(R (R Z1312 u28 28) u58 58),(R u79 Z2421 79),Z3614⟩,⟨(R u79 Z762 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2698 u100 100),Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z972,(R u37 Z1970 37),Z3096⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1141 21),(R (R Z2219 u105 105) u123 123),Z3433⟩,⟨Z595,(R Z1388 u89 89),Z2473,Z3663⟩,⟨(R u32 Z789 32),(R u36 Z1728 36),Z2776,Z3833⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4004,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1018,Z2011,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u42 Z475 42),Z4127,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1182,(R u101 Z2304 101),Z3505⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1442 u96 96),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨Z816,Z1809,Z2830,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,Z920,(R u101 Z1890 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,(R u85 Z1061 85),(R Z2058 u100 100),Z3318⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,(R Z1230 u96 96),(R Z2406 u15 15),Z3568⟩,⟨Z717,(R Z1579 u15 15),Z2675,Z3774⟩⟩,⟨⟨⟨Z88,(R Z3937 u60 60),Z88,Z88⟩,Z946,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z391,Z4057,Z391,Z391⟩,(R u85 Z1105 85),Z2170,Z3341⟩,⟨(R u79 Z555 79),(R u122 Z1329 122),(R u79 Z2427 79),Z3618⟩,⟨(R u79 Z766 79),Z1659,(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z984,Z1983,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4092,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1145 21),Z2256,Z3439⟩,⟨Z606,(R (R Z1393 u89 89) u123 123),Z2483,Z3670⟩,⟨(R u32 Z794 32),(R (R Z1759 u100 100) u106 106),(R Z2803 u126 126),Z3854⟩⟩,⟨⟨⟨Z173,(R Z4011 u60 60),Z173,Z173⟩,Z1023,(R u36 Z2022 36),Z3246⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,(R u32 Z1193 32),Z2359,Z3510⟩,⟨(R u79 Z648 79),(R u21 Z1458 21),(R Z2590 u113 113),Z3733⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),Z2839,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u101 Z1895 101),Z2903⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1066 85),(R Z2063 u100 100),Z3322⟩,⟨⟨(R u79 Z539 79),Z4155,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u57 Z1245 57),(R u79 Z2412 79),Z3574⟩,⟨Z721,(R u79 Z1596 79),Z2682,Z3780⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z957,(R u101 Z1940 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨Z565,Z1358,Z2444,Z3651⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1678 1) 37),Z2753,Z3825⟩⟩,⟨⟨⟨Z149,Z3986,Z149,Z149⟩,Z990,(R u101 Z1988 101),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z463 42),Z4096,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1159 85),(R (R Z2271 u100 100) u106 106),Z3471⟩,⟨Z611,Z1428,Z2487,Z3707⟩,⟨(R Z799 u15 15),(R u36 Z1771 36),Z2812,Z3873⟩⟩,⟨⟨⟨Z181,Z4018,Z181,Z181⟩,Z1034,(R u36 Z2028 36),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,(R u32 Z1199 32),(R Z2379 u126 126),Z3517⟩,⟨(R Z669 u69 69),(R u85 Z1481 85),(R (R Z2616 u52 52) u59 59),Z3754⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),Z2850,Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
