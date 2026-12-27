import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2543380 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138548666662936) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 47833655336967) (lf 1974385)) (node (node (lf 92919001325703) (lf 1032227) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 7449862223) (lf 1157563659344281824)) (node (node (lf 29139004465157) (lf 13422649416) (lf 29139004465157) (lf 29139004465157)) (lf 1080961229026328744) (lf 1794139) (lf 3178801)) (node (lf 101715094462601) (lf 4094124085) (lf 15839297700) (lf 3211631))) (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 127008023044231) (lf 9445818464107209818288)) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 53331750412305) (lf 3547567)) (node (node (lf 12147990677) (lf 15772418144) (lf 12147990677) (lf 12147990677)) (lf 103916265447589) (lf 2072781) (lf 3375425)) (node (lf 120407194820755) (lf 4228341815) (lf 1071983720075411622) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 15771877406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 10035389090457605750792) (lf 117659958689846) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7449600047) (lf 123709085556937) (lf 3408153)) (node (node (lf 84023517438318590189256710) (lf 16913358972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091751) (lf 69825364418639) (lf 3424585)) (node (lf 1302559) (lf 105015844192430) (lf 1925347) (lf 10939924496))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 5436448781) (lf 16980484285)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 1613973) (lf 3211559)) (node (lf 118209782210711) (lf 136901614280873) (lf 193520556818512) (lf 3211615)) (node (lf 123705863954577) (lf 1613893) (lf 69826572574823) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 11611218085) (lf 98530627489893313900199942) (lf 13577312605488510992432)) (node (node (lf 92918464454789) (lf 11274838056) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 16040730831) (lf 3219847)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 1794203) (lf 3424565)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 57731273252903) (lf 3375473))) (node (node (node (lf 2483134469) (lf 10603487262) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 1646665) (lf 2056403)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 53331750395921) (lf 3178765)) (node (node (lf 17044108140563) (lf 15033417824) (lf 17044108140563) (lf 17044108140563)) (lf 828761849185206420) (lf 1135030266031079580) (lf 3506497)) (node (lf 981886983952621714) (lf 4228309023) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 2617434119) (lf 10604232734) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 114362699776136) (lf 16980599003)) (node (node (lf 114909770817679) (lf 15772074038) (lf 114909770817679) (lf 114909770817679)) (lf 12819243183) (lf 132506252353737) (lf 3522841)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530086) (lf 123710025195735) (lf 3162443)) (node (lf 122608365609119) (lf 175926021685296) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 13745036271621) (lf 15033720928) (lf 13745036271621) (lf 13745036271621)) (lf 101716168319113) (lf 1679557) (lf 210015244632126)) (node (node (lf 12013723795) (lf 1925315) (lf 12013723795) (lf 12013723795)) (lf 3288670225) (lf 188022797295686) (lf 3408169)) (node (lf 7896026202252887867526) (lf 1116994424628641944) (lf 15101321377) (lf 3440993)) (node (lf 123705863905425) (lf 13758963909) (lf 69826438291535) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 127007486189767) (lf 141303419363565)) (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 13893165199) (lf 3293443)) (node (node (lf 12147925139) (lf 14362173526) (lf 12147925139) (lf 12147925139)) (lf 6863008549520194945170) (lf 1843419) (lf 3359031)) (node (lf 828750302635278472) (lf 8389107741) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 12101532530700077023300) (lf 1728691)) (node (node (lf 87420906365063) (lf 15772057652) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 62128917192721) (lf 3227925)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 53332690034719) (lf 3227973)) (node (lf 1279055281468424212) (lf 8523341855) (lf 66528037642281) (lf 3441023))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (lf 57727649128457) (lf 1695939) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 12214845494) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 8855446076609906966672) (lf 3440925)) (node (node (lf 100615582834823) (lf 16912466044) (lf 100615582834823) (lf 100615582834823)) (lf 855784546461073558) (lf 123710025097375) (lf 3342667)) (node (lf 8191210140627843104910) (lf 21475328048) (lf 16175177933) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 1335403) (lf 22541666230281) (lf 22541666230281)) (lf 828755251310133384) (lf 15906480269) (lf 141304224751857)) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494582086001678942224) (lf 1540282755446259734) (lf 3522857)) (node (lf 153933305790484) (lf 12819341499) (lf 1892579) (lf 3539297)) (node (lf 319523) (lf 1679557) (lf 110621361574202983892762670) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 127007083520135) (lf 132507057660081)) (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1712209) (lf 3416479)) (node (node (lf 99516071190661) (lf 138552827412566) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447603) (lf 1843405) (lf 3522871)) (node (lf 87421711769747) (lf 139100905971885) (lf 130857387704518) (lf 3424633))) (node (node (node (lf 11074117765) (lf 117658348077086) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 12101532530700077006856) (lf 1024053)) (node (node (lf 113810124955783) (lf 12080627764) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 114912858284177) (lf 3227927)) (node (node (lf 47832447000599) (lf 16108052592) (lf 47832447000599) (lf 47832447000599)) (lf 170427993604118) (lf 69825498701903) (lf 3211591)) (node (lf 12684861595) (lf 69823216607263) (lf 893035) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 16980599021)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 14698602707) (lf 3522847)) (node (lf 118208171532435) (lf 101717107875993) (lf 1008928926708908190) (lf 3424599)) (node (lf 88521357631633) (lf 1614019) (lf 16980484269) (lf 136349106503696))) (node (node (node (lf 79791760605864921497911300) (lf 16643981347) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 7449747535) (lf 141304157634800)) (node (node (lf 29139004465171) (lf 1597566) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 122060220809366) (lf 3260715)) (node (lf 84122774184073) (lf 16845889723) (lf 15839543492) (lf 3506535)) (node (lf 1859747) (lf 1630279) (lf 131407143362735) (lf 10201423896))))) (node (node (node (node (node (lf 548871) (lf 10201579544) (lf 548871) (lf 548871)) (lf 10773096719422698307588) (lf 56629748359175) (lf 62129856716849)) (node (node (lf 110511187370119) (lf 1335422) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 100949364644900102929432590) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 15772221512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1080961229026328720) (lf 1827035) (lf 3211569)) (node (lf 101715631349909) (lf 4094124061) (lf 1892455) (lf 3244399))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 7896134315035445444742) (lf 1153054011731607728)) (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 53331750395977) (lf 3383707)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 101716973625493) (lf 1679517) (lf 3408193)) (node (lf 120409073901723) (lf 4228341791) (lf 66528037642343) (lf 3187075))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 10035389090457605734408) (lf 123157516910646) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7449468943) (lf 132505178579145) (lf 3424537)) (node (node (lf 84023517546408279781031942) (lf 1032299) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107859607) (lf 69825364418591) (lf 3457353)) (node (lf 10551960982613777399830) (lf 105015844126878) (lf 2056427) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 14362001443) (lf 22541666164743) (lf 22541666164743)) (lf 101716168335497) (lf 14027432133) (lf 1153060609606910140)) (node (node (lf 10403094675) (lf 876611) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 14094467220) (lf 3309863)) (node (lf 118209782145159) (lf 136901614280857) (lf 193520556818512) (lf 3318163)) (node (lf 88521223381137) (lf 42336097181701) (lf 62129856897071) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 98531217785703672605851654) (lf 13577312605488510795824)) (node (node (lf 110510650499205) (lf 13087604776) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 14027448463) (lf 3227907)) (node (node (lf 10268876947) (lf 13422805064) (lf 10268876947) (lf 10268876947)) (lf 12550856883) (lf 16846151899) (lf 3473717)) (node (lf 720660063086346376) (lf 8389107765) (lf 61029808136231) (lf 3441009))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 57729796874311) (lf 2056371)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 62128917192777) (lf 3211535)) (node (node (lf 30238247673875) (lf 15435915366) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 1826911) (lf 3522881)) (node (lf 1286173) (lf 8523341879) (lf 66527500754985) (lf 3506557))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 12175328519692063703106) (lf 16980598971)) (node (node (lf 97317584773257) (lf 131953610063926) (lf 97317584773257) (lf 97317584773257)) (lf 12819226791) (lf 132505178546321) (lf 3326235)) (node (node (lf 87421443301511) (lf 16107159664) (lf 87421443301511) (lf 87421443301511)) (lf 855785096552530070) (lf 123710025195679) (lf 3195211)) (node (lf 7010483411371519295630) (lf 21475344444) (lf 62129722466349) (lf 13087408144))) (node (node (node (lf 22541666164741) (lf 15435874339) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 15906480325) (lf 210015244501054)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 188022797295638) (lf 3424553)) (node (lf 1253401) (lf 1116994424494424216) (lf 17248821457) (lf 3473761)) (node (lf 1008894837687255184) (lf 1646789) (lf 69826438291503) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 113812943986823) (lf 141303419363537)) (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 16040845519) (lf 3318163)) (node (node (lf 86321931657349) (lf 15772336214) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 2072795) (lf 3424567)) (node (lf 828750302635262088) (lf 95509714816837451367415836) (lf 13208364209916567142438) (lf 3539313))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 12101424440460528091144) (lf 137454121795762)) (node (node (lf 113809185431687) (lf 131953475846196) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 101553901350691461298487312) (lf 3277077)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 53332690001999) (lf 3293509)) (node (lf 1279055281468424204) (lf 69823216705591) (lf 62129453998121) (lf 3473791))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 10920688686960707141640) (lf 1794255) (lf 208915598770236)) (node (node (lf 7674638256168252850316) (lf 13422362691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 1761491) (lf 3490077)) (node (lf 118207768879239) (lf 101717107974313) (lf 122610245099679) (lf 3359055)) (node (lf 8191210140627843072142) (lf 1597507) (lf 16175177901) (lf 126453501706256))) (node (node (node (lf 40133852274697) (lf 1925283) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173576) (lf 1695823) (lf 141304224751841)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 122609976631495) (lf 3162411)) (node (lf 1261021641035644936) (lf 12685107355) (lf 15906660517) (lf 3359079)) (node (lf 1351843) (lf 13758931077) (lf 132507192058063) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 127008023109831) (lf 1153054011731837136)) (node (node (lf 6198790635083801870468) (lf 136350717116456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 53331750412361) (lf 3449251)) (node (node (lf 10268876933) (lf 14362329174) (lf 10268876933) (lf 10268876933)) (lf 101716973740197) (lf 2072801) (lf 3277117)) (node (lf 102815008792731) (lf 139100905971869) (lf 130857387704486) (lf 3449251))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 110514274869385) (lf 2039929)) (node (node (lf 927837190414786694) (lf 12214362166) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 132506252353743) (lf 3277079)) (node (node (lf 47832446984211) (lf 16643981419) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 53332689936415) (lf 3227975)) (node (lf 10805813389) (lf 96114251522628260181950494) (lf 909419) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331913224) (lf 1679437) (lf 139105067180221)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 14430134419) (lf 3178789)) (node (lf 118209782145171) (lf 136901614297257) (lf 1843297) (lf 3473751)) (node (lf 123705863954589) (lf 1630403) (lf 15906480301) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 6375989319) (lf 141304157634784)) (node (node (lf 15944596496389) (lf 117661166649416) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 118211594469526) (lf 3309867)) (node (lf 101715094462613) (lf 12550824091) (lf 15839543460) (lf 3539303)) (node (lf 1351717) (lf 47834058006599) (lf 1080995317913796814) (lf 15771828248))))) (node (node (node (node (node (lf 548883) (lf 86871887822876) (lf 548883) (lf 548883)) (lf 10773132750418740527108) (lf 56630687948871) (lf 62129454063665)) (node (node (lf 110512261111943) (lf 98967321215016) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 14027448519) (lf 3187075)) (node (node (lf 10182836931262867980292) (lf 131954818023496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282405043) (lf 1794259) (lf 3375413)) (node (lf 101715094446217) (lf 8389107771) (lf 61029942616135) (lf 3285391))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 30239724199943) (lf 8486430125394151096454) (lf 1153054011597390000)) (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 62127843418185) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 136354475212896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163571364) (lf 2072733) (lf 3440961)) (node (lf 981871590655615122) (lf 8523341883) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 1543577607) (lf 136350046027806) (lf 1543577607) (lf 1543577607)) (lf 8486322024707362447522) (lf 110514207752328) (lf 2039992)) (node (node (lf 88520417992845) (lf 126456051843126) (lf 88520417992845) (lf 88520417992845)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 3473689)) (node (node (lf 87421443301523) (lf 1925246) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 10551960982613777367054) (lf 4228358193) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 40133852209159) (lf 14362632278) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222821) (lf 1712333) (lf 69826438225983)) (node (node (lf 12013707411) (lf 1925187) (lf 12013707411) (lf 12013707411)) (lf 3288702993) (lf 1761367) (lf 3326247)) (node (lf 6715326495144419672198) (lf 136901614182553) (lf 23623114832) (lf 3375457)) (node (lf 123705863938201) (lf 1459208065340948484) (lf 69826572574799) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 12148088997) (lf 98531217821735768159698950) (lf 13577312605488242360368)) (node (node (lf 92919001325701) (lf 109962437656616) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 14966972615) (lf 3252619)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 14967070875) (lf 3506485)) (node (lf 828750302635278484) (lf 4094009373) (lf 1612349146718330950) (lf 3457393))) (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 44535120453641) (lf 1859795)) (node (node (lf 1171471) (lf 126455917625396) (lf 1171471) (lf 1171471)) (lf 8707709976289488437388) (lf 53331750363153) (lf 3522833)) (node (node (lf 47830433718291) (lf 15772467302) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 53332690034775) (lf 3547567)) (node (lf 33537050976269) (lf 4228243487) (lf 57731273269289) (lf 3359103))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (lf 57727649128487) (lf 1695949) (lf 16846119099)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 132506252353681) (lf 3375389)) (node (node (lf 100615985504407) (lf 138555109113976) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 123710025162959) (lf 3244363)) (node (lf 8191075032088930599054) (lf 175926021685296) (lf 13429788191944845393964) (lf 109960827043856))) (node (node (node (lf 40133852209157) (lf 15436374118) (lf 40133852209157) (lf 40133852209157)) (lf 828759099802173604) (lf 1941709) (lf 1720444884026638398)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 188022327394326) (lf 3457321)) (node (lf 13745439023113) (lf 4228358203) (lf 17248821409) (lf 3490145)) (node (lf 1335331) (lf 13490495621) (lf 110620845065368920025317422) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 12148056197) (lf 127008023060679) (lf 141303419347153)) (node (node (lf 110511187435657) (lf 11275165736) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 16040714383) (lf 3326211)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 1794205) (lf 3473719)) (node (lf 1269787) (lf 103916399665309) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 12101532526851584983048) (lf 1024121)) (node (node (lf 96217938927759) (lf 136351522422836) (lf 96217938927759) (lf 96217938927759)) (lf 3288719375) (lf 123709085573321) (lf 3293461)) (node (node (lf 30238247673863) (lf 15436071014) (lf 30238247673863) (lf 30238247673863)) (lf 170428463505446) (lf 69825498701911) (lf 3342661)) (node (lf 1279055281468375052) (lf 69823216672815) (lf 66527500509225) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929636) (lf 1925327) (lf 17249050875)) (node (node (lf 7674638256168252850312) (lf 13423370312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 1794259) (lf 3522845)) (node (lf 118209782161559) (lf 101717107974297) (lf 122609976598687) (lf 3178833)) (node (lf 8191210140077751713934) (lf 565315) (lf 139104396091565) (lf 15771762704))) (node (node (node (lf 40134926016521) (lf 16107044899) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802157192) (lf 5436465223) (lf 141304224686305)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 122609976533143) (lf 3195179)) (node (lf 153933305790472) (lf 16845873339) (lf 15235326117) (lf 3424615)) (node (lf 1368227) (lf 13758931077) (lf 132507192058031) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 118211393151111) (lf 1153054011731837104)) (node (node (lf 7379454313395251101828) (lf 138549740404776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 62127843434569) (lf 3482023)) (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 101716973740181) (lf 1843357) (lf 3277119)) (node (lf 120407194837147) (lf 1135011022429847708) (lf 127008761233574) (lf 3473785))) (node (node (node (lf 13221666949) (lf 126454441230366) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 114912455614601) (lf 25233924200)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 123709085573265) (lf 3293463)) (node (node (lf 47832447049751) (lf 16644923512) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 69825498701855) (lf 3342663)) (node (lf 12684894365) (lf 105015911309471) (lf 1941739) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 101716168335525) (lf 5436448837) (lf 17249050861)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 3288719377) (lf 1728709) (lf 3227941)) (node (lf 100615985488007) (lf 136901614297241) (lf 193520556818512) (lf 3490135)) (node (lf 88521357598865) (lf 1728707) (lf 9298240007368015970476) (lf 9664708624))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 7449731143) (lf 141304157569248)) (node (node (lf 29139004497941) (lf 123158724870216) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 122060220711062) (lf 3326251)) (node (lf 88520954929289) (lf 16845856923) (lf 15168209060) (lf 3309933)) (node (lf 29140078370853) (lf 56630151028807) (lf 1080995317913600174) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 56630687883271) (lf 13577312605488510992464)) (node (node (lf 84122371432581) (lf 100066832859176) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 14966989007) (lf 3195139)) (node (node (lf 86321931657363) (lf 136352864600136) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 2056411) (lf 3391797)) (node (lf 101715631349897) (lf 4094074925) (lf 61029942616103) (lf 3342703))) (node (node (node (lf 1409392645) (lf 10470015004) (lf 1409392645) (lf 1409392645)) (lf 56628540203047) (lf 8486466157489704943750) (lf 2056419)) (node (node (lf 112709673787525) (lf 109963242962996) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 62128917192781) (lf 3211529)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 16980222109) (lf 3473729)) (node (lf 981886983818403986) (lf 4228309039) (lf 62129454243881) (lf 3391869))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 8486285992611741450374) (lf 114362699792520) (lf 17181909176)) (node (node (lf 97317584773263) (lf 12214689846) (lf 97317584773263) (lf 97317584773263)) (lf 11879702695) (lf 123709085556881) (lf 3490073)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3539273)) (node (lf 122606352326799) (lf 175926021685296) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 40134925950983) (lf 15033172003) (lf 40134925950983) (lf 40134925950983)) (lf 97318121808009) (lf 15906513101) (lf 210015244632158)) (node (node (lf 10403111059) (lf 1597547) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 52232641372183) (lf 3375401)) (node (lf 7895918115861830975622) (lf 833265998702641304) (lf 17248821471) (lf 3408225)) (node (lf 123705863938193) (lf 13758963909) (lf 69826572574767) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 11342749829) (lf 118211393167559) (lf 13577312604388730732592)) (node (node (lf 110511187370117) (lf 117659019165736) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 16040714439) (lf 3260675)) (node (node (lf 10537312403) (lf 126458199326806) (lf 10537312403) (lf 10537312403)) (lf 12550824083) (lf 16846119067) (lf 3522869)) (node (lf 828746454143238280) (lf 8389107757) (lf 1612349146718330918) (lf 3482023))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 57729796874249) (lf 1859763)) (node (node (lf 9961593105864873598982) (lf 12080472116) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 62127843385361) (lf 3178773)) (node (node (lf 17044108140551) (lf 131956831289446) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 69825498701915) (lf 3178821)) (node (lf 10478020865789331144716) (lf 8523341871) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 10134560903) (lf 12080021539) (lf 10134560903) (lf 10134560903)) (lf 57727112224777) (lf 1679555) (lf 1135045110511911098)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 8265082710607389065360) (lf 3391773)) (node (node (lf 118208171548823) (lf 16644030584) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 123710025162911) (lf 3293515)) (node (lf 8191210140627843104918) (lf 21475344432) (lf 16980517101) (lf 117657408552976))) (node (node (node (lf 40134925950981) (lf 1925155) (lf 40134925950981) (lf 40134925950981)) (lf 792726454291169416) (lf 1679501) (lf 1720444884026638398)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 1540282755446259734) (lf 3506473)) (node (lf 1261021641035644936) (lf 4228341787) (lf 1153045214564843680) (lf 3514795)) (node (lf 303139) (lf 13490495621) (lf 110621361578709332567638062) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 118210990497927) (lf 141303419347121)) (node (node (lf 110512261177481) (lf 15771959336) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 8781650092566125265038) (lf 3350935)) (node (node (lf 10537345173) (lf 136353804124246) (lf 10537345173) (lf 10537345173)) (lf 1387141674136010772) (lf 16980336797) (lf 3506487)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 131407143297191) (lf 3375481))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 12101532530700077023240) (lf 991285)) (node (node (lf 113810124972175) (lf 138550545711156) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 132505178595529) (lf 3211543)) (node (node (lf 47830433718279) (lf 16107044971) (lf 47830433718279) (lf 47830433718279)) (lf 170428463505430) (lf 53332690001951) (lf 3162439)) (node (lf 10805813403) (lf 69823216672799) (lf 1925227) (lf 3539327))) (node (node (node (lf 13355835527) (lf 548899) (lf 13355835527) (lf 13355835527)) (lf 10920940888539839889416) (lf 1794243) (lf 141304224768189)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 1728659) (lf 3490079)) (node (lf 100615985488019) (lf 136901614297269) (lf 1008928926708973774) (lf 3359063)) (node (lf 88521357631641) (lf 581699) (lf 16980484301) (lf 131951059927056))) (node (node (node (lf 40134926082057) (lf 16107462768) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 6376005711) (lf 141303956250849)) (node (node (lf 29138736029715) (lf 1032259) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 122060220809414) (lf 3244331)) (node (lf 153933305774088) (lf 12819325083) (lf 15906414757) (lf 3457383)) (node (lf 1466531) (lf 1613957) (lf 132507191861423) (lf 126454038577176)))) (node (node (node (node (lf 872488965) (lf 15771861020) (lf 872488965) (lf 872488965)) (lf 30239321546759) (lf 127007486173319) (lf 1085498367919390896)) (node (node (lf 7379454317793297612932) (lf 11275321384) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906250925) (lf 62128917192783) (lf 3514795)) (node (node (lf 10537312389) (lf 15033262176) (lf 10537312389) (lf 10537312389)) (lf 103915996995749) (lf 15101173917) (lf 3350935)) (node (lf 102815008776339) (lf 1564735) (lf 130857387475110) (lf 3506553))) (node (node (node (lf 13221798021) (lf 10604077086) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 114362699792580) (lf 2097401)) (node (node (lf 10035389073414974177288) (lf 109963377180726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 4228243471) (lf 132505178595473) (lf 3375385)) (node (node (lf 47832446984199) (lf 16912449643) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957927) (lf 69825364451415) (lf 3375433)) (node (lf 12684861581) (lf 105015642808479) (lf 1958123) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 13422362659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 7315529805) (lf 17249050813)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 1728661) (lf 3309861)) (node (lf 118208171532423) (lf 101716973658265) (lf 23623114846) (lf 3539287)) (node (lf 123705863954585) (lf 1859779) (lf 1957999) (lf 85772107743256))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 5302181903) (lf 141303889133792)) (node (node (lf 29138736029701) (lf 126457259802696) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 999917328870719638) (lf 3457327)) (node (lf 101715631349911) (lf 1548349) (lf 129757540286628) (lf 3342701)) (node (lf 24741763391493) (lf 56630687899719) (lf 1076488969238724782) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a24a9c3a90795 0x168c465495587fe 0x14944114957918a 0x1ec043801a92b3) (w 0x25763cd876892b7 0x25862af895f8d86 0x19aa4b1c3050695 0x23c00d4965876e)) (q (w 0x1d5c27749678106 0x25a60ba86bf0d46 0x1ebc3ab496b8a6e 0x16424b7c73f12db) (w 0x1a763ad869d0eee 0x1afc4b8c7af0e21 0x25d60b8833712e7 0x1e9a4bbc53d12c9))) (q (q (w 0x86c19a49798f52 0x1bdc1018279076a 0x1a2c342868d0db6 0x2ea4bdc0070d06) (w 0x18bc2cd497d85aa 0x26062f0866892ff 0x3424c1c20d0655 0x2ce22c80ab0166)) (q (w 0x13ac4c2c96d0d7d 0x1a6c3d8866a930f 0x152c22c49898eb2 0x4f419b498b8aa2) (w 0x263e3d787ac931b 0x26460a2814b0035 0x138a4c9c13d09d9 0x69a4cac12307da)))) (q (q (q (w 0x22da4cbc30d0616 0x19124ccc8b30b9e 0x8342c0499b86c2 0x1ea4367499d87d6) (w 0x26863d48722933f 0x1d924d1c7a50e95 0x269e3d689a58f5e 0xd8c44d49a98ac6)) (q (w 0x1e6c38449ab86be 0x26b62d1860c8e13 0x1d6e3bb878f0eb5 0x15e24d7c3eb0889) (w 0x26ce1f589b18b9e 0x16724dac9a50ead 0x10542ce49b78472 0x26ee3b7876c9373))) (q (q (w 0x26fe2b189bd8e52 0x26ec2b049c1879a 0x271620a84fa9387 0x1ed24e3c54f09f1) (w 0xd9445a49c98d3e 0x13f24d5c9ab110a 0xeac33549cb882e 0x273e3d78720939b)) (q (w 0xcd44e8c9710e41 0x47440649d3879e 0xafc15d833493ab 0xafe08e88848577) (w 0x1e224ebc11d114d 0x276e3b989d98f5e 0x63a349c6930d79 0x1a7c36946bd823a))))) (q (q (q (q (w 0x277608e88b88da7 0x158a4efc11d1165 0x1d8c3a749e18eca 0x278e13c844b0df6) (w 0xc9a4f2c2370699 0x27a608889e78612 0x13a24f5c1110035 0x1a5c37e447f88fe)) (q (w 0x8dc1a746fd84f2 0x27be0eb818a93db 0x275235cc7950d71 0x148c22c49d5822e) (w 0x75c41649f18a2a 0x158c4de83ce93e7 0x22141ac88a093eb 0xd7c1aa888693ef))) (q (q (w 0x118c22349f793ee 0xa6c1464463888a 0x27ee3d4870693f3 0x23c643d88f10035) (w 0x6a4fec41709f5 0x8c41a749ff861a 0x273e4e787ac9403 0x18c427d4a03879e)) (q (w 0x7940eb883a940b 0x7cc0fa827083cb 0x1e663cd8798940f 0x1ebc3b94a098e4a) (w 0x282e318834c8ee7 0x1eb237dc6fb04f1 0x276633487ad93b2 0x8e420c89ff0699)))) (q (q (q (w 0x140c234845893ff 0x283e4e78980941b 0x2846351875709d5 0x52400d4a138eca) (w 0x20d400d4a1582a6 0x54c0a488359056 0x264441c4a17829e 0x264650b886511b2)) (q (w 0x285e20d841111f5 0x6a50cc9d10795 0x141c31980e907ee 0x7d4271846908b2) (w 0x1c4419c4a1b9206 0xec2be4a1d8d46 0x286c070801b007a 0xf626981f509f2))) (q (q (w 0x15e24f5c12313d5 0x140c22c846d08d2 0xf6c211803d1206 0x116201ec59500ba) (w 0xec27184d508da 0x15f412e82a5042e 0x244c0fa83eb0af2 0xd41954a1b8c8a)) (q (w 0x1484232839d0892 0x135c22c801b07ce 0x18ca50fc63109aa 0x6c22c83090a0e) (w 0x287c27183ed07ce 0x9ec1428a1f93d6 0x286c1b083570486 0x191448981f50356)))))) (q (q (q (q (q (w 0x286c4f888169437 0x288623284489437 0x135c22c896707ce 0xfac271496789aa) (w 0x259e1ed89671447 0x289608d810b0035 0x246a4b3c3db12ce 0x274a513c3cb0756)) (q (w 0x2454514c3ab05d6 0x138a515c6711236 0x141c2944a2d87ee 0x18cc27189f107e6) (w 0x13e250aca150622 0x52450a4a2f89a6 0x28342714a1582f6 0x193a512ca25141b))) (q (q (w 0x28c614382850a16 0x28b24adc19912b5 0x28ce0ac801b0246 0x18ca51ac4d307b6) (w 0xa1c5188a0d063a 0xcce4e88332863b 0x1f82518c3a912a6 0xe440938a311466)) (q (w 0x27c418e87df09f2 0xcbc1b3880109a6 0x289427c431d850e 0xd5c3f54a2589a6) (w 0xd8c4504a318fd2 0x2852518ca3106ba 0x23241218a25050a 0x285626981f506ba)))) (q (q (q (w 0x2854519c6391001 0x28c4189824b0ab6 0x28de32a8632942b 0x134c51281490622) (w 0x90c14282871473 0x28f629589cc9477 0xcd24e9c3ab13a5 0x41c00d4a3f8756)) (q (w 0x286419a4a418226 0x200c522c3ab1487 0x1fac3f48389148f 0x27c411c83610fbe) (w 0x191410c87fb0fce 0x1e9e4d087a69493 0x268638387a90dd1 0x292e375879b0e49))) (q (q (w 0x72c246850d0aad 0x10444b34a4d83a6 0x15f24b3c05d03ea 0x135422c4a4f87d6) (w 0xe244f887de94a3 0x19343194a538ff6 0xa144f88a1e94ab 0x291250fc24304f6)) (q (w 0x14845194a578712 0xd841ab8a1e94b3 0x1fa250fc64503ea 0x19245194a5994b2) (w 0x1fac5298a4694b7 0x135452d8633067e 0x287c3f48a5908b2 0x8641ed84110c8a))))) (q (q (q (q (w 0x294e3fd859500ba 0x1a8c52cc7650abd 0x29762748a5b8eae 0x29864018a5f8a6a) (w 0x2982523ca470fd5 0x1c1c18b4a6187f2 0xd9a531c69903f6 0x92c2838633067e)) (q (w 0x106c2698a4908b2 0x16541ed8a610fe6 0x291a530c6450ff6 0x2852523c3890432) (w 0x1914523832f0a42 0x11342118a49089a 0x165402e83db14c2 0x28ca50ac7e914a6))) (q (q (w 0x28543ef87e90a4a 0x291e0fd8254942b 0x13a2524c3db13e1 0xcd438b869f0eba) (w 0xf42529c3ab0a6a 0x8644e94a618722 0x1d663cd875894cb 0x29a62748a678f62)) (q (w 0xbac3fe86710639 0x294c3f9841b14ca 0x28c43f382431006 0x2854189836106ae) (w 0xfe41ed86450c7e 0x165402e821903ea 0x28561d883ce863b 0x1a8c532c75709d1)))) (q (q (q (w 0x1d063cd874094d7 0x29be21b8a6d8ed2 0x1e6c3894a718ac6 0xcd453ac7b114e7) (w 0x1a2a53cc66b14ef 0x29ee00386f70f2a 0x1772532c53514c9 0x29f62bc857d054a)) (q (w 0x177414f82a504e9 0x2a061cc828c94ff 0x1e2c541c79b0dd5 0x2a061cb8a80950b) (w 0x74c0ea81d9132d 0x26943884a878696 0xea429b833d0ac6 0x26961fb8a7c867b))) (q (q (w 0x13a2544c3050651 0x175c2bc4a8b8a6a 0x2a3e1d583ce951b 0x2a46187864b0c65) (w 0x158c549c9a70cd5 0x2a5e1d8853d152b 0x74c0e683770781 0x1a5634b86949533)) (q (w 0xa3234bc30901e1 0xca419383bd0542 0x18ca54dc30512c6 0x1dbc3ae4a9d8616) (w 0x279a550c717153f 0xc2c14649e7821a 0x2a961d58a789547 0x29e2553c6490c65))))))) (q (q (q (q (q (q (w 0xf2a554c53d076e 0x2ab62af8aab937a 0x2912557c4ab0ac9 0x2a8419c4ab18716) (w 0x2ace09c84ef1543 0x4cc4b54ab58a6a 0x2ade3b7874492d7 0x2ae612c84370dde)) (q (w 0x2aee17585b30956 0x5dc364c6a10d91 0x2afe0938174957b 0x1592560c4b10ac5) (w 0x1a2c0034ac38932 0x11b42bc468b8d1a 0x25864b081768d1b 0x73a562c0771575))) (q (q (w 0x1c40ba4ac78336 0x295626c8a549593 0x7d411e8aa30695 0x2b3618283249597) (w 0x25762b2895d0dd5 0x1c62378c6a10de1 0x29b421947198d42 0xc2400d4acf8aca)) (q (w 0x2b4e11a828c95a3 0x2b5625585b3086d 0x1a843874ad780ee 0x29ee53d82788e1f) (w 0x159256cc3571511 0x25741294adb94da 0x1f5c17484ad12bb 0x257256ec0771576)))) (q (q (q (w 0x1f3417580710962 0x2b3a4aecadd120a 0x12ac2184acf895a 0x1bde37b827895bb) (w 0x112a56fc0770869 0x82c568474d8e9a 0x1e32568c32d064e 0x2b863b5878d8f1e)) (q (w 0x252a571c5650c1e 0x2a42572c9510ce2 0x1ea43604a9189b6 0x1a843c947a98e0e) (w 0x27a350c72b0c1e 0xa841934ae7806a 0x1d0e3c7874295d3 0x2bb60bb8aeb8d8a))) (q (q (w 0x1a8c577c711147d 0x1f32578c5630eca 0x2b32579c4ab0962 0x1cc3e14af586ae) (w 0x2bb456a4af780ee 0x257c2b24af980ee 0x258a57ec17715f7 0x17642bd4aff86ae)) (q (w 0x2c0e098833a9603 0x5d24bdc20112f5 0x1a0c003497392e6 0xedc5814b058d0a) (w 0x1bb63c786ec960f 0x27243334b098d8a 0x7ec2be475d8eba 0x2a8655084ec9393))))) (q (q (q (q (w 0x4d40ba4b0b8272 0x6760ce8458961b 0x1c94587c79b0d85 0x209a589c1711623) (w 0x2afa58ac80f14a6 0x296c5454abf80c2 0x2c660368176962f 0x4d41d982e312f5)) (q (w 0xcd412c82570256 0x1a7c38886ef0672 0x2b5439f87450d46 0x23ec48d80770b66) (w 0x244444788c11152 0x352171c8d710c6 0x1afc0ec8a99157e 0xbbc35188170f9e))) (q (q (w 0x8d4388838905ae 0xb8c19a8a4513a6 0x20e424884850756 0x108c45488c1122a) (w 0x17410c83f907b6 0xb8e29e85350a56 0x11623a2c7650ac9 0x144c145c3110516)) (q (w 0x138c51b846901d2 0x144c145863292f7 0x25ec07086550a42 0xf6c20d84d309f2) (w 0x286a145c59503ea 0xa2c48982e30822 0x19c42ca805d07b6 0x23ea171c5350a56)))) (q (q (q (w 0x223c5628a171436 0xfe41ed8913122a 0x28bc2ca805d0432 0x25ee11c86450686) (w 0x24544478ac511f5 0x14d44bd82e2942f 0x2992171c6710a56 0x158c3b28a1b8d46)) (q (w 0x2c5a55fc4ab14cb 0x13cc51b4ad587f2 0xfe456a897b142e 0xb8c33885950432) (w 0xcfc11c831d0c7e 0x294451b44f38c8a 0x25ec2de857892f7 0x13cc20883eb0a42))) (q (q (w 0x16541ed8645067e 0x180c2b144f38c7e 0x2b562ca8a4e94a3 0x205441084ab15e1) (w 0x12ac4534b17901e 0x1c841e583891166 0xeac5778af10d46 0x50c06f81ae95df)) (q (w 0x116c35486b70146 0x1bd422c86850d12 0x20c413c85530de6 0xec41d283af05ce) (w 0xf44011804500e6 0xc5c0b881770796 0x1b3c38386c30e52 0x1db434c869b0d3e)))))) (q (q (q (q (q (w 0x12ac2b187670ed2 0x106c145838901fa 0x232445088bf1196 0x2bbc4608853118e) (w 0x19c41718b1707b6 0x97456a85250432 0x2afc46540a38c8a 0x2b540518a53117e)) (q (w 0xfe4322836704ba 0x13cc17186710432 0x1b6a051c31d0c7e 0x1c10186830f46) (w 0x8c095813505ce 0xc5c0b8817707a2 0x1a7c38386c30e52 0x1da43b686990d36))) (q (q (w 0x12ac56285630ece 0x209c171c0fd0712 0x105420d890b1492 0x8641fc8ab31236) (w 0x13ce4a288f71102 0x14ac1458b0b1235 0x8641fc88d109e6 0x194405188b915ca)) (q (w 0x25ea145c31d0c7e 0x1044322833f0a42 0x8e444f8ac51216 0x28c57289450516) (w 0x165410c83f907b6 0x28e31f8651063a 0x8d41b08a8115a1 0x104450f428b83ea)))) (q (q (q (w 0x227c562890b09e7 0xfe457289450516 0x27ac32885950432 0xa2e1ed81f500ba) (w 0x165402e83db09e5 0x11a4289845889e7 0xf6c21184d309c6 0x92c52f8a168d07)) (q (w 0x1a0c20d821907f2 0x1744f5867109e6 0x28c14583db03ea 0x1912342c31d0c7e) (w 0x1a6e121868986ae 0x7d41258685050e 0x2992342c0a300ba 0x12ac20d8a170a6a))) (q (q (w 0x2264279888d0d06 0x27ac10c83f9112e 0x266c1ed81f500ba 0x19c4051828b0d0a) (w 0x227a051c31d0c7e 0xa2e1fc888f14a6 0x202c1c88a45113d 0x8641ed841b13e2)) (q (w 0xd5c443828b112e 0x266c10c889d0c8a 0x28c327428b8146 0x1741ed842308a6) (w 0x1a7e1fb857c8d0b 0x18cc26b86a98036 0x165418c83210d0a 0x13cc1ed828503ea))))) (q (q (q (q (w 0x1aa218cc05d050e 0x27ac19486858612 0x85400d46a987b6 0xf6c31984d70d6f) (w 0x165418c86a9063e 0x13b218cc1f500ba 0x193c18c46a98eae 0x108c22982850146)) (q (w 0x17414384f307b6 0x106c4f8839c8633 0x9ec05183db0632 0x59218cc287050a) (w 0x141c3198309146a 0x138c27c846908b2 0x165420d84d3141a 0xf6c0fa805d13d6))) (q (q (w 0x1ada361c287047a 0x1ade193832d0612 0x342342c31b0d09 0x187c4ae80d50376) (w 0x6c26b84e30aee 0xcac0fd8ae7042a 0xfe429486b70d0a 0xc742ca85970432)) (q (w 0x28c4cd81f513d6 0xb1c166828b0ab6 0x1214229844d0632 0x13cc1ed86c30846) (w 0x5d20ddc05d050e 0xc661e8828b9622 0x1a6a342c07702e9 0x1740fa899b0376)))) (q (q (q (w 0x1a6e07f81768377 0x233a35bc52b09f1 0x27c441246c38c72 0x2ac452289410712) (w 0x106c10c83db0d86 0x2ad446746cf8146 0xfe436786391232 0x1b3e051831d0432)) (q (w 0x1b0a3abc0a901a5 0xe2c52147678146 0x13e4093833892bb 0xb8c351852b0e22) (w 0x292425588250e8a 0x105420d84d31212 0x250418e821907f2 0xb8e05188f310fa))) (q (q (w 0x2b941718b0b1231 0xc7410c83f90c72 0xb8e3b386cf0146 0x1a8e27789b50ac5) (w 0x34a367caeb02e9 0xfe452f474585f6 0x24245628ae50ecf 0xc7410c83f90822)) (q (w 0x24641718239113a 0x286c35f497b8146 0x27c61f58448936b 0x18403887db0996) (w 0x252457289b502ee 0x298c52749b581fa 0x26d417583d10e46 0x108c412838901fa)))))))) (q (q (q (q (q (q (q (w 0xf6c48c897b1492 0xc742ca805d07f2 0xb8c11c889d1282 0xfc44e4497b8146) (w 0x116434c8707062e 0x18cc0bb85070d82 0x209419f838901fa 0x2424524864500ee)) (q (w 0x25ec20a841b09a6 0x16541ed8941113a 0xc7417182390146 0x74a383c6390d33) (w 0x19aa0dbc1d5036e 0x14d444f497b8a7a 0xc3431949b5911e 0x66407849c989ae))) (q (q (w 0x297c45c4a17821e 0x6ec1fc87071152 0x294c45c4a1f8836 0x287e50f863e946b) (w 0x3cc521cabd0ee1 0x1dc2958a0d0abe 0xd6c1a1888509f2 0x1741ed842309a6)) (q (w 0x291445c4a0d9162 0x228445b82190722 0x22c4524880d141a 0xc74322803d0e0e) (w 0x287c31f81bb0146 0x18424c89f0807b 0x1afc3b281750aca 0x22a409c86a90f5e)))) (q (q (q (w 0xc741fc82e31142 0xf420a863f0376 0xc7629a88b885c7 0x132c30f85c50ca5) (w 0xba417587c51166 0x1ca43d583d105ae 0xc742af876d0ede 0x2214524880d0722)) (q (w 0x6ec2cb88a91162 0xb8c1ad8415143e 0xf631c803d0c8a 0x18fc01e8699116d) (w 0x28e201ec0a30376 0x22e452988a90836 0x22dc4588243050a 0xd74518836306ca))) (q (q (w 0x7d410c86450c7e 0x165402e83db07f2 0x1592051c03d02d6 0xd7432241bb937a) (w 0x1b9a18ec03d05c7 0x28ea34cc7110f5e 0x106c322863f06ca 0x165402e83db03ea)) (q (w 0xc740518313007a 0x221c529888e8b2b 0x245452988ca8d53 0x1db61b286448e0f) (w 0xec44e047ab807a 0x77458a88310712 0x1d43e380d503c6 0x22fc55d84ab00c2))))) (q (q (q (q (w 0x2706175853514a6 0x27044608a2b0c7d 0x124424283f90e0e 0x1c1c33886228e0f) (w 0x1eac12186a9058e 0x165c1fc81f50432 0x121418e80a3007a 0x1741ed85950846)) (q (w 0x212409e833c8d53 0x1d43ee80d503ba 0x227c1638abb00c2 0x242c25587ab0486) (w 0x864572891b11a2 0xc7401e83f903ea 0xf6c2118491090a 0x1654354863f00ba))) (q (q (w 0x90c1438966867b 0x7d419e864506ca 0xcf618e803d00ba 0x53c0e5895b0315) (w 0x158c23c85ec8397 0x72c423853d0cda 0x9e437a87a50f02 0xba417083810fb6)) (q (w 0x7d452083cf148a 0x24fc43e805d07b6 0xfe452989190756 0x1c443d787650e42) (w 0x28fc389879b0f62 0xba43ed41cb8432 0x72c0f18595879e 0xb341658a57104a)))) (q (q (q (w 0xd94121889d055e 0x1c443d786450e42 0x19f41d58a3f0c02 0x156c02e81f50432) (w 0x114c29441cb919e 0x72c4a846a9889a 0xcf4051803d0b06 0x732051c63f063a)) (q (w 0xea419a41cb81c6 0xcf65178912863b 0x1c1e1ed841b1449 0x18ca051c6390145) (w 0x1d821bec37d06f6 0x151c388c44b1346 0x1c4e16680ba8a8f 0x19123b0c2e907a1))) (q (q (w 0x2aa441747ab86c6 0x1c1c51888b9029e 0x8643d588b10c8a 0xf40b5805d03ea) (w 0x28d445447078146 0xfe410c8a3106c6 0x1c1c051803d02d6 0x28e150839c807b)) (q (w 0x182201ec03d0c89 0xf3a150c6670f5a 0x18e449343338666 0xd5c32047079156) (w 0x73c248819c92b7 0x6761ed898b03a6 0x19cc4b3c63912a1 0x18fc01e898b9252)))))) (q (q (q (q (q (w 0x15f4235857a9347 0x283628e88269383 0x1c941e88a1f8722 0x16cc12c86eb0f36) (w 0x864279890b00ee 0x200c3398951128a 0xd8444f82eb0f56 0x252c4d188b90c8a)) (q (w 0x18fc01e89290cee 0x1bae58983d089e7 0x19aa4d1c4d309c5 0xd2a512c5430762) (w 0x2c0a515c35d029a 0xeac51ac13112e6 0x28ee58481769473 0x290603b85b304b2))) (q (q (w 0x16cc524c07704b1 0x298e05a80d494af 0x1832532c5e10ccd 0x1e6c3d84aa98f5a) (w 0x2ace33b86409563 0x2ad613d827f0785 0x13da55ec5710b39 0x136c27d4abf8a9a)) (q (w 0x13ea568c15b158b 0x56c4784ad589a6 0x16c02e834c95d7 0x2bc624785fc95df) (w 0x2c0e2f485eb13c5 0x16324f5c3db13d5 0x166a4edc60913b6 0x1e243064b0b8ae2)))) (q (q (q (w 0x2c5628481a69627 0x4640c980350651 0x25962a18964962f 0x1dd43cd87b10cdd) (w 0x1e6e08e83288cdf 0x1dd258dc66f0b1d 0x19bc2c647759562 0x1dde3c787768cdf)) (q (w 0x1682558c4bb0add 0x150c4234b1d87f2 0x63258fc91912a2 0x138a590c1910066) (w 0xdc40514b23806e 0xc9a051c329064e 0x25b43cb4b25823a 0x2ca61fc8590964f))) (q (q (w 0x2cae01980350659 0x23fa596c5df0b31 0x198a597c5b50b56 0xb244fc4b318b9e) (w 0x2cce029859c93f3 0x138a59ac52b03a5 0x18bc1924b37823a 0x2cee31783289673)) (q (w 0x2aa59ec4d3166d 0x1a540034b3f88e2 0x2d0603a84388d2b 0x2d0e4a582ed0fb9) (w 0xf0a5a2c0b503a5 0xa141ce4b4786e2 0x2d2e10a83289693 0xc144b182cb0699))))) (q (q (q (q (w 0x2d3e4e7866c969b 0x2d1e4b18b4d168d 0xca25a8c419088d 0x17843044ae995d2) (w 0xbac17487d696a7 0x1cae396872a96ab 0x150c5128a6709d5 0x2d3454d8b4696af)) (q (w 0x1ff25a3c305064e 0xd225acc7b905da 0xfa42bc4b5b80b2 0x15c42cc4b5d8ba2) (w 0x1b6639686d896bf 0xf3a5b0c14d0319 0xe444074b639412 0xe4440d4b65919e))) (q (q (w 0xe4440a4b679266 0x1cac1e74b699212 0x28941d88a0296d7 0x2dbe28c8a7c96db) (w 0x2dc62da85b11209 0x1c4a4bec49512f9 0x7d4122471380aa 0xc460fb8310848b)) (q (w 0x17fa327c5c30c9d 0x16fc2fd45ff8b7e 0x109e1ed84268bf7 0x108a212c3db0849) (w 0x7d4121442387b6 0x9260fa82488487 0x17f2123c1f5048d 0x16f42ee45fd8b7e)))) (q (q (q (w 0x85e0f982168bbb 0x2bc24fcc1f313f1 0x16e42e64af18b7e 0x8ae0f8822a8b9b) (w 0x8b2117c1f1045d 0xf541f2422d83e2 0x10261eb840887cb 0x102a206c3d70819)) (q (w 0x16ec2f7440b87ae 0x17c62dd85f08bdf 0x80a2f6c5bb0bd9 0x7bc102420383de) (w 0x2dce1ad8644840b 0x67253fc5bd14fd 0xf6c4ff419d83b6 0x11fe2a0847e93ff))) (q (q (w 0x2a6a581c5bb1605 0x540594a9b969a 0x1a4634880068167 0x1a343c687000d) (w 0x1bcc13c40078d1e 0x1bce37a82788d1f 0xb1213cc6f904f1 0x1d2422542c58dfe)) (q (w 0x1be63a5844a8deb 0x112a37fc74f0895 0x1d4c241444b8ea2 0x1e3c16244838f5e) (w 0x1b1e3b786c6858b 0x1b5236bc76f0dad 0x1cb435646d58e5a 0x1cb63d187368d5b))))))) (q (q (q (q (q (q (w 0x1bd2347c7a30d1d 0x1e9434346f58f46 0x1bce3d286f28d0f 0x1ac237cc7a50df1) (w 0x1e5436e46b18f2a 0x1cc63ca87308dbb 0x1a39bc7950e75 0x1e1413c40078f0a)) (q (w 0x1ad63b186b484f3 0x1a42399c7630e65 0x1d8c37f46918ec6 0x1b2e38f86ca8dff) (w 0x6a372c71f0dc9 0x114400d471f91d2 0xf761ee801a88a3 0x6a1ecc3d90035))) (q (q (w 0x239c00d473b90b2 0xf4e1e9801a8e93 0x6a1edc3db0035 0x113c00d43df87be) (w 0x115e22b801a889f 0x6a3a5c88b0035 0x23d400d474f91aa 0x1d4e47c801a8ea3)) (q (w 0x6a3b1c8ed0035 0x22f400d476f91b2 0x1e3e470801a8f0b 0x6a3cac7ef0035) (w 0x229400d47a391ba 0x1ebe3e5801a8f4b 0x116200dc8130035 0x217422c40198032)))) (q (q (q (w 0x3e00784588f97 0x1f2a00ac01508b1 0x21cc38f445990e6 0x1cee0f6873a8e3f) (w 0xf4a3a4c8710e91 0x7e41ef43d390b6 0x1d2e426874a87bf 0x1d423a7c8610e9d)) (q (w 0x220c3a9475190fe 0x1d8e43b87628ea7 0x1e123b7c8650edd 0x21b43c7478590aa) (w 0x1e563f287948f1f 0x1e923d1c8690f45 0x1f043d747a590a2 0x6e404801a8f5f))) (q (q (w 0x2ca3e0cacb069d 0xe2c41240b38012 0x13244f847cb8712 0x5400c88f08fdf) (w 0xf62404c93d001e 0x23c2409c151028e 0x263242cc151028e 0x1c6419b485d8752)) (q (w 0xedc4b288738f6e 0x174c1ce488b827a 0xcb4194857b060e 0xca2452c20d1676) (w 0xf2a45ec20d0612 0xffc45648d59412 0x178445648d9914e 0xea446848dd9166))))) (q (q (q (q (w 0x82c19448e18762 0x2032474c30511cf 0x1e92476c38b0722 0x166a47ac151028e) (w 0x2a1430748f98472 0x1c4258825b150b 0x49c27d4acb85da 0x2dde01d832496eb)) (q (w 0x10e25bcc4ab0871 0x14ac27f4adb95b6 0x8741118a7a96f7 0x2df6095868a94f7) (w 0x112a5bfc52f0cd5 0x13ea5c0c49f094e 0x3ec0bb4b838c52 0x2e1e298855e970b))) (q (q (w 0xcc60ba833104b1 0x18225c4c2eb07a1 0x9525c5c5b90b76 0x3c25c6c1f103de) (w 0x2e4626d8b8f82b2 0x43608681990612 0xcc637886c90661 0x50e0a180070d75)) (q (w 0x1df637f877d0b99 0xcda5c9c9a70abd 0x1bb43ce4b958256 0x2e66297855e972f) (w 0x2e6e0fd806104b5 0xe4e1c982790e35 0x13da359c0070d65 0x8842c8471b882a)))) (q (q (q (w 0xedc29e866c973b 0x44409183d2973f 0x2e8e20984409743 0x2e962aa85531011) (w 0xce25d3c0f50d21 0x543a9421f843e 0x35a5d4c945001e 0x2df25d5c0a50116)) (q (w 0x4c419b4b7d826a 0x272e0af89ca975b 0x19aa5d7c6d90385 0x57c4fe4bb1931e) (w 0x2ed62aa84fc9767 0x2ede0ac815f11e1 0x19a2575c16315d5 0xda25dcc2b3056e))) (q (q (w 0x2eee196832b060a 0x28ba3aac6f50ea9 0x49c5174bbd82c2 0x58c0ad8750977f) (w 0x1ace35981049783 0x16425ddc1fb1775 0x12042c64bc38096 0x1245e14bc588f6)) (q (w 0x2f1e36487a09787 0x199a5e4c07704ad 0xad40e24bcb8b76 0x2f1c31e41c58566) (w 0x2f1e3cf863c856b 0x2f36376879d0c79 0x10da5e7c4150b31 0x11e43334bd180ee)))))) (q (q (q (q (q (w 0xf2a5e9c5390ac6 0x36c3594bd5874a 0x2f6601f83d897af 0x2c325edc4ad0871) (w 0xac12b4b0d80c6 0x2f7e26989c497bb 0x5c25f0c1230ea1 0x2e5c12d4be3856a)) (q (w 0x2c2412d4be58c7a 0x2adc3cf4be782ee 0x2f660f98bd897d3 0x28261e88a090c79) (w 0x13f25f5c16106a1 0x2fbe0938bed8a56 0x19aa5f6c3f917d9 0x4c419c4bf18a72))) (q (q (w 0x138c234852897e7 0x2dc25f80d297eb 0x2fe610c835097ef 0x17b25fdc01907b5) (w 0x257c0ba4bfd8f0e 0x2f561c28bd497ff 0x300616c82e10df5 0x300e2fa823d0b35)) (q (w 0x6400780150edd 0x29b421c4c059226 0x1cac5ea4a6d8ac6 0x30265d88720980f) (w 0x9621ddc71d0775 0x208a38ec3cf1496 0x4445114c0b8722 0x105c0b184fa981b)))) (q (q (q (w 0x304639583ca981f 0x304e1fc84d309fd 0xf2a537ca6f0ac9 0x1c941e54c159812) (w 0x263c4e64c17961e 0x306e58881769833 0xf3a60ec98f0cd9 0x25c419b4c1f969e)) (q (w 0x308e4dd85649843 0x95a612c5211011 0x25cc19d4c278442 0x1c6e269871a92e7) (w 0x111a614c40f09ed 0x130c4044c2b882a 0x29d44bb4c2d896e 0x198a583cb07185f))) (q (q (w 0x2e4c3354c318c96 0x30d61f084349867 0xcda61bc01517b1 0x1c643bd4c398756) (w 0x14e429786fe9877 0x14e4297874c987b 0xf1e52583c6987f 0x2ea64a280191751)) (q (w 0x2dd260ecc1d0ec9 0x1edc3364b7587f2 0x28d61d48a349883 0x5ba621c9bd0abd) (w 0x5d20b7c7170d8e 0x311612c8b099612 0x1dc43958331079d 0x1592198c2eb0ac6))))) (q (q (q (q (w 0x7cc1924c478952 0x1ce42064c4983ee 0x49c1fc84fe8e73 0x31364af85629897) (w 0x18b42ce4c4f82ee 0x108427d4c5189fe 0x103c20b8bfa98a7 0x3156610872097f7)) (q (w 0x13da62bc4d31329 0x159262cc40f0aaa 0xeac6104c5b8ee2 0x166416782429843) (w 0x14ac54a4c5d8b3a 0x132c2234a9589ee 0x111c01b843e98bf 0x308439083ce98c3))) (q (q (w 0x30241e74c638756 0x319e110833298cb 0x1c72634c11109c5 0x2ddc1934c6b8442) (w 0x31b61d4833296ef 0x193a637ca0f079d 0x136c1ee4c718a0e 0x269e4d3866698e7)) (q (w 0x31de2f08c758abe 0x190a63cc6710c85 0xec460f4c7b8cfa 0xcaa63fc53d18fb) (w 0x19c431f4c8189c2 0x321609888389907 0x2f6a643c4890bf9 0x11ec2b14bdb80e6)))) (q (q (q (w 0xcda23dc49b0862 0x158a644c1310752 0x89c19a4bc5978a 0x8a419c4c8b874e) (w 0x1bec37b869116fa 0x11e423a858c991b 0x234a5e2cbc508f3 0x323e1eb83d50862)) (q (w 0x324606a803101a5 0x158a172c2e507a1 0x134c319453b8a76 0x1664279859a9927) (w 0x32561bc864e89e7 0x158a64bc9bb0f3d 0xc40554c99895a 0xd3a018c0d301aa))) (q (q (w 0xb4405d4c9b824e 0xa8205dc1cf039a 0x19cc32142a18bc2 0x3276246842685a3) (w 0x327e04781190325 0x32860a2814b0e95 0xdc651c631166d 0x1445994b17962e)) (q (w 0xd34028818e9667 0x329e292880a994b 0x13e2509ca130abd 0x325c2b14ca982aa) (w 0x32b604381929957 0x32be0aa8a0b09f5 0x1092658c08307b9 0x13ec27c8cb3891a))))))))) (q (q (q (q (q (q (q (q (w 0x64265bc4db196b 0x32e603d81dd0296 0x159265dc5e10cd9 0x224a65ec60d15c2) (w 0x64a65fc88d0b52 0x15f2660c18d009e 0x12642214cc39676 0x331e31b8884998b)) (q (w 0x33262e982110af5 0x166a665c5af1131 0x15ea01ec599007a 0x15c42bc4ccd8ae2) (w 0x1d2a668c5c5199f 0x2af2669c1230222 0x2d6c57f4cd58482 0x1dd42c74b5b860a))) (q (q (w 0x336602c824699af 0xf266dc219069d 0x11fc2414cdd8ae2 0x11fe4b685e507f6) (w 0x120e277875b0b19 0x29923adc7ad0c0d 0x1dd43344cdf94ce 0x338e0b18ad499c3)) (q (w 0xcd2672c52d1425 0x4e42764ce783e2 0x33ae2b8863299d3 0x1edc36c83b70385) (w 0x2f62676c9770a7a 0x33be19683270612 0x2222678c0fd02e1 0x33ce1b0817500ee)))) (q (q (q (w 0x262267ac0e307a5 0x337267bc5350756 0x46c67a4cf98bbe 0x33ee31b88ee99eb) (w 0x2b7267ec6371145 0x2b761ea83d70b5e 0x18f267fc3eb11a5 0x264a593cce9164e)) (q (w 0x854195499387ae 0x340e20885989a03 0x62682c3ab11ed 0x14944084d078a42) (w 0xd7c106832c9a13 0x2a2c29a89889a17 0x341447b898987ae 0x23ca687c8bb1a1b))) (q (q (w 0x2ebc3af4d118c6a 0xea44c98537027a 0x83413649939066 0xcd4451821906be) (w 0xf3c16b87190c6e 0x157a5d7c3a90e56 0x18f4689c79f1376 0x222419a824d1a2b)) (q (w 0x1cac38c83cf175e 0x1dc42af4baf8752 0x14f447b4baf975e 0x2ebe46d8833175e) (w 0xe0c0a086b90ded 0xf3c19b8c8b0526 0x1e8439587190796 0x106c46f85a90c7a))))) (q (q (q (q (w 0x234c00c855509fa 0xfdc1f5881107a6 0x228c59e852508d2 0x239431a863711e6) (w 0x1400188e310ae 0x235c0a781c102d6 0x236c6878baf1a0a 0x10d2001c5091176)) (q (w 0x146c47946b997d2 0x6400783d2975f 0x2ebe31a8bae9a2f 0x12b456d40038006) (w 0xf5c2da84349a33 0x15c462e4d1b87aa 0x16ac46988df082a 0x85a68ec8890b6a))) (q (q (w 0x2640c74d1f854a 0x2e761eb8b9c9a43 0x346c5f4cbe90c79 0x237a68dc0770b6a) (w 0x10542224d23938a 0x1e5c4b68ce89a4b 0x38c08f83d29a4f 0xcac10683689a53)) (q (w 0x33842c64d2b864e 0xdfc6954d2d8bc2 0x293a695c63b0796 0x34c61068d2f8ae2) (w 0x234c699c3eb0b01 0x34de56e86611a6b 0x15c446985a911bd 0x173c2c0857b07d6)))) (q (q (q (w 0x8341958d3711d6 0x33a431e88d71a3a 0x1c944b687990e82 0x236c6828d2b0e42) (w 0xc3f683d7175e 0x3b40718d111176 0x82c1b44d2b99fa 0x33f45d083270656)) (q (w 0x6ac0d3837b06e6 0x34ac1e9863b0a12 0xe6888d090006 0xfdc27180f312e9) (w 0x3c2aa84f9024e 0x134c2928521034a 0xf4c472898911ae 0x264a1bdc8f70756))) (q (q (w 0xfdc1e9498983ae 0x134c52f88d69327 0x46c47b899309c6 0x146c46d837b0fda) (w 0x142445d83d307ae 0x264e4c2817086f7 0x342627c848d09f5 0x236a4c9c99309d9)) (q (w 0xd8c1934d2b8a36 0x1d7c38c898c9a6f 0xf5c52f44f189e2 0x34e647b851b11b6) (w 0x13e427d848d1a0d 0x3bc4728d3911ae 0x39e284837b01ce 0x2fd21bdc46909c5)))))) (q (q (q (q (q (w 0xb5c1e84d0789a6 0x33cc03b888904e6 0x10269cc17500c2 0x3bc1ee83ed042a) (w 0x86469c88d317ea 0x5d4030872b10b6 0x6cc05081390d92 0xf5c674875f0daa)) (q (w 0x228c5d08d0711ae 0x204447981950c72 0x235c1eb81391542 0x18e44518ba11a0e) (w 0x2044479839111e6 0x234c56787c88143 0xf5c030808f010e 0x18e445141b387aa))) (q (q (w 0x69c1b98d37159f 0x33d45fa863101de 0x28647980a10fda 0x26240c98363159d) (w 0x39c47981950366 0xc47783d31a52 0x28b445d84d311ae 0x28b2077c3d31a52)) (q (w 0x142407380a11a52 0xf4c00188ef1176 0x7ec16b826e8367 0x19146798ace9313) (w 0xf5c674875f0d92 0x12642244cf38272 0x33cc46983ed0aca 0x1b243b2817500c2)))) (q (q (q (w 0x4e4674875f12da 0xf5c0d984d311ae 0x3bc3f683d311e6 0xc47780e70142) (w 0x3be46d88bb0a12 0x1fb40988ced11ed 0x6e431c88a31a6e 0x3bc07681991066)) (q (w 0x65445d80a11a52 0x23cc00188ef0a12 0x2e72050c8db01ce 0x31541e540ed8b5a) (w 0x6ce17483ce81df 0x6e631c87ab1145 0x4f42784b9d91e6 0xf5c69644f18752))) (q (q (w 0x23bc0738b9c99db 0x1ecc4e64cf38006 0x19dc31f4cf58eee 0x2dae1d58b6a9a0f) (w 0x4e4469841511ad 0x25c4541833b14ae 0x8641e787210e4a 0x1edc33485df0b36)) (q (w 0xbac2b88c5d16d6 0x228c46f83611112 0x19141d5863919da 0x33cc3f68d0711d6) (w 0x23bc07388f30142 0xf3a5b5c8bb0006 0xd84395888905d6 0x18e44e688a30f6e))))) (q (q (q (q (w 0x33ce29588f30756 0x26025d6c3b71759 0xfac5b74d298756 0x16cc46f88d30ae2) (w 0x341c44488eb0b4e 0x39c5b588e506c2 0x191400188ef0142 0x23cc567800311de)) (q (w 0x18e4479400381ce 0x23da073c8a30143 0x134c27b40038006 0x13dc02d84f8959f) (w 0x2dbe20e84fc96d7 0x69400a8d2d82be 0x34e61d483ce9a6f 0x33b269dc4d316d5))) (q (q (w 0x1b5c38b4ced8b4e 0x2fcc0e1c3a90386 0x3b446946d78262 0x20cc47b8bb319ea) (w 0x134c0dc87ed0dae 0x32220dcc52b0442 0x228a0e1c1310386 0x6e444486391336)) (q (w 0x19ba0dccd3b032a 0x23ac47b85e10756 0xf5c31f866f8ce2 0xfac04284448daf) (w 0xd9c2d288d3082e 0x18fc322867111d6 0x22ec0b5852b0dae 0x23ac2d3888899eb)))) (q (q (q (w 0x191433883611a7b 0xf5c3374d3f8c7e 0x33d469f86d68cdf 0x34f236bc52b1176) (w 0x1914338866f06ca 0x23cc36b87ed0c7e 0x22ec69d852b0372 0x124c2fe41b98006)) (q (w 0x1b5e2ce8599047e 0x13f424384d90029 0x164223846309f6 0x57c27f446380a2) (w 0x167c249855899eb 0x2dac0af80590a1a 0x34f6316842109f6 0x23ac3398cf311ed))) (q (q (w 0x341c31f864516d6 0x1b5a679c62d1a7a 0x167402c84fd1a0e 0x173c2bd46d78842) (w 0x167402c8ad49a7b 0x6e446f842119e6 0x13ea0dcc0031176 0x176c10b4cf380b2)) (q (w 0xf5c67b8a8a8bb7 0x8fc64384469a7f 0x15c455e8b330b32 0x25bc6744d418832) (w 0x1fb42d98077086a 0xf5c1b083631112 0x234c3228d4387aa 0x23ac31c88a31a82))))))) (q (q (q (q (q (q (w 0x236c339867711e6 0x22ec31f88f71a7e 0x34fe0dc88d70006 0x33b6676899b1111) (w 0x23ac31c83ab1146 0x19cc33b88f711e6 0x237c45d88db0c7e 0xfac2bc4d3f9a7e)) (q (w 0x35161eb8ce89a83 0x1f2447582fd0c45 0x126425684ab0bbe 0xf541eb84310b1a) (w 0x351e29a89cc8f93 0x2992533ca6711ee 0x343469f4d498a6a 0x6e645d81b911ae))) (q (q (w 0x2b7656e85af17d1 0x2cdc318865f064d 0x19742bc4be9823a 0x352e1f589a29a7f) (w 0x22ec38c8d05066d 0x9bc11d88de9a9b 0x2224469820d0b52 0x3cc16b82511a96)) (q (w 0x5d40b883cf00c2 0x1c5c4b886c70e42 0x18f44518d05066e 0xc6a687a10c6e) (w 0x1fb445d8d0f11ae 0x13fa128c1b911de 0x143c0d34d05883a 0x2efc1284d4d8c96)))) (q (q (q (w 0x19ea6a7cd0f11ae 0x14342aa80150a42 0x94409888331a9e 0x6e400188e50fda) (w 0x343c46b855b1176 0x5420e8bb484a3 0x4741bd8509034a 0x134c29286371146)) (q (w 0x235c0a9801111ca 0x9442ad88ef0cf6 0x9460dc80031a1e 0x5258ac3731629) (w 0x343446b4d0f8a42 0x353e3cb863c9a1b 0x351446b8417135d 0x23ba4d7c76512da))) (q (q (w 0x354e0dc8d519a22 0x1074293c5270029 0x353431488e509fe 0x4432581a902be) (w 0x155429346298a1e 0x143c6a681a90c52 0x6a600888e50c96 0x14940d285551a1d)) (q (w 0x69600888e50a1a 0x198c284846d1a6d 0x4458a801111ca 0x9446a981a9034a) (w 0x34346a985250006 0x106422240039176 0xe0018d2a834b 0x6a6210823b1579))))) (q (q (q (q (w 0x3542128c5a911be 0x3c2001c1b90006 0x524084830909b6 0x6e600a8d1681e3) (w 0x6e2286c5cf1861 0x54c5b741b991ca 0x149e15585dc8a1f 0x288a314c1270315)) (q (w 0x15c42be4b1589ae 0x30c61d583c896df 0x2afa686c411087d 0xd8c3214d0f89a6) (w 0x34ae33980a09a2f 0x322269bc2eb18c5 0x18fc4774d4d92e2 0x12bc3064d51975e))) (q (q (w 0xaa42ee4d5385de 0x33b667688ea9aab 0x15c453e8d4319fd 0x237c475864511ca) (w 0x34ac45183ab19da 0x22ec28c867711ee 0x2ebc4778d510ce6 0x106c28881b899ff)) (q (w 0x33fc46b86d718ba 0x237c32283610ae2 0x23dc45183ab19da 0x14646a886771a56) (w 0x1b5e5d788ef1176 0x323a5d7c4d916d5 0x16942c68779156e 0x33b6175860c8ef3)))) (q (q (q (w 0x199c67fccf911bd 0x13a454f87b51a92 0x1b5c46d853507ae 0x194433e4d2b91ee) (w 0x350e36b863f0c02 0x31726a8c7730b21 0x15c4231cabd08c6 0x235c20a88e506c2)) (q (w 0x310638c8c409aaf 0x318c19b85630c06 0x271429581271526 0x1b5c46d84d30e36) (w 0x235c45d88f70756 0x105423146039a56 0x18142b144638ae2 0x14ac60f866f1526))) (q (q (w 0x236c2f083ab09ee 0x180c46f84d30dae 0x350c479863f11ee 0x180e69588d71176) (w 0x180c20785130371 0x23cc69588d70a42 0x17843bc46039a86 0x19a2302c8d307ae)) (q (w 0x33e445d866f8756 0x237c647873f131e 0x236c46984ab0c0a 0x1de647b86030dae) (w 0x1a0a4e2c127066d 0x13dc5b580f30836 0x1edc336852b02e2 0xcdc38b87190d8e)))))) (q (q (q (q (q (w 0x19b2341c4d30756 0x13e42958c8f9352 0xd943f68683024e 0x33742ef84d30c8a) (w 0x237c3bc85b31112 0x180c46984ab0c0a 0x350c47988f70756 0x1b5c46d88bb11ca)) (q (w 0x2e82301cd2b11ae 0x20cc2698a231766 0x222446f8221160e 0x1fb41b08d5711ee) (w 0x236c45d87ab0c8a 0x282302c4e50dae 0x1814451863f0ce2 0x1fb2050c60311d6))) (q (q (w 0x1ec43ac8d450f56 0x228c47b8535139a 0x235c36b88db0c72 0x23aa050c8bb0142) (w 0x28447986031906 0x181629a89548143 0x2e72341c14f145d 0x18fc30188eb0ce2)) (q (w 0x2e761108a528ef3 0x1de4695c3670c89 0x300435a81049a87 0xf2c1e781770722) (w 0x215c39586c917aa 0x6002800111c6 0x1edc0768cff0cd1 0xeac05088d30ef6)))) (q (q (q (w 0x22ec36b88db11ee 0xeac6a183130002 0x18fc33888f311ee 0x1dc125860311d6) (w 0x1de43f680a111a6 0xd8407340019176 0x222431f86450ce2 0x630188eb0002)) (q (w 0x23ba002c3f70b01 0x12050c0010c6a 0x82c05088f30b9e 0x315c4698d1b1112) (w 0x3472002c00111de 0x254c31e837f1306 0x23bc45d87210f2e 0x2e3c4198d4d0002))) (q (q (w 0x2e8400283d30612 0x1626988bb0006 0x111a073cd2311a5 0x236c20b80851586) (w 0x14ac2af40ed8dae 0x346c46989cb0c07 0x1b5c46d800111de 0x1f2432f832a8d6b)) (q (w 0x15c412888df09c2 0x15ec2c088d30c5e 0x1ad4444820d01da 0x322447988330b9e) (w 0x1e7c55b89bb0c6a 0x236c00088ef1176 0x1dcc4b880050dae 0x8341288d3481db))))) (q (q (q (q (w 0x346c2d580e684a3 0x173c0af82511112 0x18d464488f31066 0x22ec4b880ed0c7a) (w 0x14269800111de 0x237c1f58cce81cf 0x222468d85ab11a6 0x18d447985cf04a2)) (q (w 0x1407387970c7a 0x3512002c00111de 0x22ec00288d714ce 0x23bc67e86d711b6) (w 0x2b0c22040058002 0x2e8420983eb135e 0x144c0dc86371146 0x234c05088f30a42))) (q (q (w 0x22ec00288eb15ba 0x447786d711b6 0x1b1c2d88bc681cf 0x18404281771112) (w 0x234c0798ba101ce 0x228c00288eb15ba 0x236c00088ef0c6e 0x104446f40e78dae)) (q (w 0x18424c85a30886 0x1e5c0ba85650c7a 0x1d7c4b686c90eca 0x352c46b8d450272) (w 0x144c29081b901ce 0x234c1f580a111e6 0x22ec00288eb15ba 0x447786d711b6)))) (q (q (q (w 0x28659e8cfc800b 0x236c56e88d307d6 0x1fb400088ef0dae 0xfac21f40e7800a) (w 0x94620784b701db 0x1fb400080a111dd 0x54c27d40a1800a 0x228c07884510d6b)) (q (w 0x23bc001885b0c6e 0x1de600287ed0002 0x16a445183891411 0x187c46f80f105ae) (w 0x123c242841b07a6 0x2841fb8779083a 0xc2e7825111a6 0x1494408800111de))) (q (q (w 0x23ac26980050fda 0x148428981b901ce 0xf5c52f88f68007 0x1b5c46d800311ae) (w 0x1624384408007 0x3442050c11b1459 0x600088ef0006 0x13da001c5370abd)) (q (w 0x90c2cd40e7884a 0x6e626c84f881e3 0x15e21e9c155145d 0x347c2bc46d78c5a) (w 0x1f2631687798afa 0x228a42bc65d0a51 0x41aa835d19f6 0x238e1c483ca9177)))))))) (q (q (q (q (q (q (q (w 0x1b5a4c1c10b1629 0x4741938b370cc2 0x18dc47988a3060a 0x26be45d80010c6a) (w 0x22ec4d7864511dd 0x26be0a88ca49177 0x32ba533c2390699 0x23ba56ec05100a6)) (q (w 0x4745a34b1585c6 0x216c31b88a306aa 0x458a800111ca 0x2c541fb8812962b) (w 0x216e45d800110b6 0x22ee10681090651 0x2a2258ac2a3042d 0x1fb25c7c353041a))) (q (q (w 0x11025d0c85b1a36 0x10846394bc78116 0xc92639c4fd09f2 0x109a192c20d060e) (w 0x10fc224848f00a6 0x32be01f8216994b 0x16342c882bd0455 0x33f62b889b699f7)) (q (w 0x1e5267fc5af0c79 0x1fec00780150032 0x72e07081ca9a23 0x521bbc377034d) (w 0x24ba68dc4b50982 0xcda68ec5a90b5e 0x348e4b88d1f8272 0x3f469ac5251041)))) (q (q (q (w 0xdde1bb81cc9a87 0x1b7409f821f0405 0x87e37d86f70d22 0x2d1a6a2c53509d5) (w 0x213a0f6c86f03da 0xd740f68d4d8c72 0x14d4517886283db 0x214c1d58a790a56)) (q (w 0x214a0f6c1f103da 0xd941ae884b1452 0x21d46abc64503e2 0x3cc0f6887d0ce2) (w 0x355c44041ed9102 0x7b4433867710ea 0x355e3db898083db 0x34dc43a4d598e32))) (q (q (w 0x18e443e86711102 0xd941ae884b10a6 0x357631c887c9ab7 0x356e0938d5b0c89) (w 0x7b46ad87ab109d 0x356e4c78a2483db 0x51c39d81191695 0x5c26afc30502a2)) (q (w 0xffc4b54c17982e 0x12ac537496b80ee 0x358e29e855e9ac3 0x2f260f781f11791) (w 0x2792473c12311cd 0x18d443c49e582c6 0x359e473873a9acb 0xc141a682370222))))) (q (q (q (q (w 0xcc1384d6986a6 0x2d5c4404d6b8416 0x58c0ae88631052 0xd4c1a38d6b0e76) (w 0x359a1a3c0e1024e 0x3841a3834900b2 0xd1e1a983051ad2 0x2d5a6b3c63510f9)) (q (w 0xd1c5c74d698266 0xd4c18288e6868f 0x2c2e11e8b0a9ad7 0x2f226b6c7370f05) (w 0xfac2214bc9979a 0x18d44d9887c979b 0x217c2d5886b0ae2 0x16c443a85b51367))) (q (q (w 0x1a2443c83471096 0x95c03086bc9adf 0x21e431e87a10de2 0x35bc0f781f10d12) (w 0x357c1aa83471096 0x19d46b346bd86aa 0x359e29a86669abf 0x177c3cb898f10ce)) (q (w 0x1efc265861f1102 0x7bc0f8825700e2 0x2e34175887505ae 0x217c31e87a10de2) (w 0x21e46b787e31792 0x1a241a3884b0d7a 0x21d426586251abe 0x217c5c682d705d6)))) (q (q (q (w 0x1f8c03887bf1792 0x1e8437882570d7a 0x35bc0f781f10c7a 0x1a2443c83471096) (w 0x18d42e7887c9abf 0x35ce17588751ae3 0x1e843788b8d1abe 0x35bc34488790c7a)) (q (w 0x2e326afc3471096 0x18f43d086f11ae6 0x212c6b7868910f2 0x163c4354d73868e) (w 0x132c30f85df1856 0xb5c0f882eb10ea 0x35cc6b783471096 0x217c3df8d5f10c6))) (q (q (w 0x1af43f18bc900e2 0x1dcc5c6825700c2 0x18f43d087970de2 0x1a2443c81ef03e2) (w 0xd1e6b783471096 0x28fa35ec07102ed 0xbac5c646998d32 0x173c6664bc98b62)) (q (w 0x21ac6afc20d1857 0x18c41944d6f8b52 0x5400c873a9ae7 0x35bc43a4d75801e) (w 0x34c44354d6f8b5e 0x35de2d1885f1a63 0x212a698cd311095 0x2c026b7cd6f0b6a)))))) (q (q (q (q (q (w 0x35bc4d94d798422 0x16c443a49b38c7a 0x22024d9c63d1366 0x12642b14d7b947e) (w 0x212c4ce885e9afb 0x18f44d98d6f1ae2 0x26ce0f88a3e933b 0x26cc4b887971339)) (q (w 0x21e41a388531102 0x34c442f49b38c7e 0x18f46b785b10b46 0x18fc43c89b310ea) (w 0x26cc5e488749a63 0x21e469887a10de2 0x7c46bd4bc98c7e 0x18f46b78d769a63))) (q (q (w 0x212c69889710f2e 0x21d41a388531792 0x26ce31f88791366 0x2f3a5e4c4b10ac9) (w 0x18ec33f4bcf8ae2 0x26042f08cd69a63 0x339a6b7c1f119af 0x19fa673c3cf13a2)) (q (w 0x26cc28d8879133a 0x212c1758ce6933b 0x267433888751336 0x7c451f89710f2e) (w 0xd1c42983ab1366 0x1bb452b499d9102 0x28fc231871510be 0x341c43a888105d6)))) (q (q (q (w 0xd1c429886f03e2 0xd8c3f183611096 0xeac2d38d6e9367 0x214c33b888110ea) (w 0x18fc1b0884b068e 0x19f24d9c9b310d6 0x217a673c99d0c02 0x18403b83f918be)) (q (w 0x1ddc3df82570b22 0x274c38a82e90dda 0x339c43a8881147e 0x26cc0f781f10c7e) (w 0xd8442583630fc6 0x1cea62fc34710a6 0x764265810d1756 0x14ac3df88071396))) (q (q (w 0x29e416b82e90722 0xeac4e98a451052 0x21d442f8881160e 0x7c462f85a70b5a) (w 0xd84425834710a6 0x26cc433899d10fa 0x19a239dc3630fc6 0x28fc3dfc3ab14ea)) (q (w 0x22041a3885303e2 0x1cec4358cdd0bbe 0x1cee32289b310ce 0x26ce09383f916f5) (w 0x21bc2a985551ae9 0x2eae2958a6496f7 0x19dc4408a2910e9 0x214c32283611096))))) (q (q (q (q (w 0x28a631f81f1068e 0x199c5328cf910d5 0x220429a8aa498bf 0x218c1a3885303e2) (w 0xd1e51488670e76 0x159239dcb9704ad 0x135c6064a29895a 0x21f41a38d64972f)) (q (w 0x26766a68347933a 0x166c606c48f0845 0x21e631b887899cf 0x18fa67cc4670af1) (w 0x267443e8d4d8ce6 0xe2429288069acb 0x35be1fc8a8a900f 0x21d43b2898f18bd))) (q (q (w 0x18fc44085350ce2 0x3594433899d10fa 0x219c44085350abe 0x33dc6a248679aca) (w 0x298a6b2c13918bf 0xec41e542f385e6 0x35c629a855e94c7 0xd1c427886710f1)) (q (w 0x213c3388d5c90cf 0x28ba6aec63f068e 0xec4414816116f6 0x1c9c4408521079e) (w 0x219c4318b8d0dda 0x92c0b5834706ce 0x21f46ae887505d6 0x19746674829933a)))) (q (q (q (w 0x217c4358b7b87d6 0x20a42d985a70c7e 0x357443a899d10fa 0x201c52248298c8a) (w 0x213c0f8899d10fa 0x212c5b98853068e 0x21f20f8c8811052 0x7bc4ce8317100e)) (q (w 0x21aa0f7c347109e 0x16cc2d3885f08c6 0x7bc38586ed171a 0xd740f6884b05d6) (w 0x1f8c31f864506ca 0x219c431886f03e2 0x213c43c8d5d10ea 0x216c3f641ed868e))) (q (q (w 0x7c6238852683df 0x23a21a3c35716b5 0xd7c45d446386a6 0x149e0088cb688e3) (w 0x11fa3bec5b90ef9 0xc24238447f8a82 0x11fe24e847e88e3 0x1f8e44d80970fb1)) (q (w 0x1fb644d808511e1 0x2e9a403c0e11589 0x30da414c1ed01f6 0x2cbc65f484b8032) (w 0x88c0318256909f 0x216e1ad864090a7 0x17562ea82fb0c49 0x33a2312c2210671))))))) (q (q (q (q (q (q (w 0x4b4276485f930a 0xcd2433c3ff10c7 0xadc2c7486b86da 0x21d61ff858c90df) (w 0x1d4a43cc12d09d5 0x13b243ec1530292 0x4ec19c488187fe 0x23a615e85f09177)) (q (w 0x32b24c2c2910409 0x18d449e499d8232 0x14f429b891a958b 0x20e429a884896b7) (w 0x18d44934b5b96b6 0x2e9e31a8918971b 0x5400780190f5d 0x26a453247d58faa))) (q (q (w 0xeac62a83c8986f 0xcd4024814098ab 0x44445e4cad866e 0x13c02984fc917b) (w 0x2aa6554866c996f 0x32fe1db813d0675 0x199a5e3c3ed178d 0x1cf42054d5d8a7e)) (q (w 0x131c25e800e8e7b 0x35de09981749aeb 0x29ea581c1ed1605 0x7b45824a7b83da) (w 0x1e0f68006960b 0x1a52343c1ed0d0d 0x7b4345469583da 0x1a460f686908d17)))) (q (q (q (w 0x1bf237dc1ed0df5 0x7b437b46fd83da 0x1a3e0f6868e8def 0x9e2379c1ed0de5) (w 0x7b40a1427983da 0x278e0f689e28287 0xe4a600c1ed1801 0x7b4359439383da)) (q (w 0x2f5e0f68bd68d67 0x32325bec1ed16f9 0x7b410f4c8d83da 0x87e087874a83db) (w 0x8b24bdc3b112f5 0x15626bdc6910dc6 0x34bc4874d7f8a06 0x15c447c4d8191f6))) (q (q (w 0x242425687da91f3 0x304660887b69b07 0x187a4bdc3b112f6 0x1a926c2c2a50536) (w 0x2aa2352c079160a 0x12ac3064d878956 0x362e29a866c9b13 0x6400780150f45)) (q (w 0x1a542254d8d9242 0xf441d08c009b1f 0x1e6431e4d918796 0x136c0ad84f89b27) (w 0xcc23284409b2b 0x2b4a6cbc3e706f6 0xd545a64ad383ea 0x31cc21284fc9b33))))) (q (q (q (q (w 0x15041fd84e89b37 0x2b361a98acc9b3b 0x367e11d84210b39 0x3686299852d0e99) (w 0x2a8a6d1c2b70bd9 0xd6c1a7834b0462 0x4641aa8b4a9547 0x369e4e889529b4b)) (q (w 0x1ec26d4c3a9066e 0x88433482551506 0x2c726d5c5e10b4e 0x8e42d04dad8432) (w 0x17042de8d409b5f 0x36ce31b893c9b63 0x25026dac0530845 0x33bc6514db78c6a))) (q (q (w 0x328e08e8cc1064e 0x36e62cd805d0b31 0x33d26ddc5c10b7e 0x18dc4584cf58842) (w 0x36fe11083349b7b 0x39a6e0cdb11205 0x164a073cd3b09a6 0x17244f14c139826)) (q (w 0x8841db833a8b93 0x53c0aa88411192 0x88412c4dc3824e 0xd2466c834a9b8b) (w 0x17042e18c9299b3 0x18e44a04c93860a 0x372609c8a1c9b8f 0x36f239ec6950e79)))) (q (q (q (w 0x149440f4dcb860a 0xfe42cc481f9282 0x373e01e8d8c9b9b 0x32be2bd8caf0af1) (w 0x37462e085bd0502 0x13aa6e9c3f70afd 0x133430d4dd58276 0x16fc01e89210cee)) (q (w 0x36da6ebc5c10b7a 0x3766266861b0cea 0x375c49e85bd0b7e 0xa1c14082ff0602) (w 0x17042df85989bb7 0x377e09c8c629bbb 0x33de29a8cf709dd 0x16fc52982190b35))) (q (q (w 0xfe46ed89210b82 0x294e46489451bba 0x294c489842101e1 0x37742e082870b7e) (w 0x6441aa8dd081e3 0x55450a884103ba 0x96403080770ff6 0x18f43d0872b0de2)) (q (w 0xb5c20a89030b6a 0xc046eb893d112e 0x3774143828105fe 0x3c42cd8219128a) (w 0x244a078c5bf0b82 0x24844a280f10ece 0xf6a078cddd1bb6 0x78c0c58113020e)))))) (q (q (q (q (q (w 0x1d9e5b1863c8227 0x294e18283550f35 0x375e2cd82190669 0x17042de820d0af5) (w 0x377631b88b11bb7 0xe2440f4de181e2 0x984322481f8716 0x16fc6f0893d0b36)) (q (w 0x13e2078c0f10b82 0xeac4a24a0b9416 0x15ec13286449bc3 0x377449e85c10b7a) (w 0xe041c386fc84cb 0x37964b689549bc7 0x134c4894de78e42 0x37ae3198ddf1bd3))) (q (q (w 0x1fea6f6c095088d 0x191418d83631bd6 0x16f42e1857b1ba2 0x371a6f5c2d70b82) (w 0xa1c14083010ce2 0xd5c31f8dc79162 0x9943228deb1192 0x37be3458c3e9bd7)) (q (w 0x28fa6f8c0770e39 0x1e8438c8df38442 0xe141c789e29beb 0x16fc6ec89209bef) (w 0xa0418082ff0b7a 0x37ac49e8265050e 0x36c01581428503 0x96c0ba81770446)))) (q (q (q (w 0x16ac03b8dc504b2 0x371640f88b085ff 0x372c1a84dd9860a 0xd546e24dcb873e) (w 0x372c1e48dd9069a 0x139417f87fb1b86 0x1b24378872b142a 0x1e8438c88e505ae)) (q (w 0x16ac6d889030c7a 0x37ac49e8265112e 0x232217fc0f1125a 0x1e8438c82ff1be6) (w 0x24b444b85ab0c7a 0x37ac49e826501e2 0xbfc302891285ff 0x240c31e879712da))) (q (q (w 0x24f42d582811b62 0x225c078892d1bd6 0x4fc276428184ca 0xa044a242ff880e) (w 0x18161ae86428503 0x25a240fc81f1411 0x1dc12d4dc38266 0x326e1cf8c9a9b8b)) (q (w 0x338a6e5cdf50c79 0x3766123824500ba 0x22c2679c05d19e5 0x1c7c1a288e7103e) (w 0x9242128ad109f6 0xa1c6ec8cf304c2 0x16a414082d708aa 0x134c078892d1206))))) (q (q (q (q (w 0xa0410c8d5084c3 0x3c449683ff0b52 0x16a413089131a9e 0x36c4078892d1206) (w 0xd1602e842484c3 0x24f218ac31507a1 0x371a38fc2610c8a 0x98449e871f06ae)) (q (w 0xa041438265048a 0x18fc49e40f181e2 0x15ea078c0f104c2 0x90a122c5c10b7a) (w 0xa1c2df859b1b76 0x18e445842618b82 0xa0650c8d1e84cb 0x19141b283631ba1))) (q (q (w 0x14d42558c36850f 0xeac439866c8e3f 0x370240fc5350272 0x16fc01e892d0e3e) (w 0x251433889390b82 0x2b4631f86731242 0x12ac4968c371289 0x14ac33889391206)) (q (w 0x2b444898db101ce 0x18fc3398921007a 0x115622a85c10b7e 0x1b8a568c96d1101) (w 0x29e267dccfb0d22 0x207c29a8cf70b16 0x278268fc1390756 0x347c6f449e18956)))) (q (q (q (w 0xd5c18d88c90c66 0x191414387fb0b86 0x25142df803d125a 0x250413282450b82) (w 0xbac6d5428788aa 0x98444b83ab125a 0x19141ab83611192 0x248433b8939128a)) (q (w 0x9140fd863f050e 0x91622a894104ca 0x359c3d8875912a9 0x45c29442618a6a) (w 0x310c1e8426589c6 0x115629a8c76850f 0xf422e0ca031399 0x21cc4e645c39836))) (q (q (w 0x2992501c139125b 0x31aa534c3ff14d2 0x292c12d4c438756 0x290c5574d4f87a2) (w 0x35466ac8dbe9487 0x35664c089cf0791 0x36ca6b3c0570849 0x9145624dab848a)) (q (w 0x36ce6ed8896958b 0x36ee29c85e90ccd 0x371e1ff853f09d1 0x12ca6e8c6911801) (w 0x55c50b44b38eaa 0x15923aac4d7061a 0xb46f74a178946 0x2f4421c85630096)))))))))) (q (w 0x36c50b861f0932 0x2adc4dd817502ee 0x18f43d0879f0d92 0x24846e080770b6a) (w 0x16dc2df8675128a 0x24e407888e50b7a 0x2504122893d0ff6 0x2dbc897158a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,193520556761119),(2,8228180212511533465736),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(24,515044718053547161499015979150),(30,1121527164602957921),(80,14094114949),(81,76169374120719644240347284),(89,38884340957047103400135936313234882695),(93,549707643026093256057979797638),(115,1035949974515990728),(118,13960290502),(119,34088887443478),(120,1925297),(134,968373436358566035),(137,492749102924242514252317917318),(161,212945636025492529259076435972),(183,1400633229484130312),(206,579423947990079194407487381654),(210,1040442027995627655),(212,127008022798471),(217,175926021529617),(219,8191210140077953040526),(220,122060489285782),(221,21542740048),(225,423368603623178265),(226,10551960975468025602070),(229,8191075032088595030158),(242,725165861937872926),(246,421967749017640905964235219188644524998660),(247,548888),(248,138554573168781),(257,1315075283132653572),(258,1315079681447600132),(267,810742502202318980),(271,6198813155830516449320),(277,10846928735012546469894),(278,10847144907794660253702),(279,10847144912193109417990),(289,819750800968704134),(290,2040043),(291,1035923583082487942),(292,1035927981531652230),(296,132505581248713),(304,4685968447312595968073),(306,76170591758966841065111705),(316,1806001728584532012),(320,391847256468676633),(323,53332622671920),(325,176473294159880),(336,38387564223371075929227312),(346,18858582120),(349,170427993677839),(351,756688860037414952),(354,128452426897000134244352014),(360,139104932864184),(369,16711606425),(370,175925887344657),(377,62870599741582824055120008),(383,1540287703248461831),(392,837769598330101906),(394,1441181021038223381),(396,270242367599198216),(398,170427993604127),(402,846779546632364201),(408,2292169806060729590862042806558728),(409,279253416688271382),(414,129207515660374),(418,1035941177416278183),(419,1121500773102297223),(443,4503234731599910820776388678795406),(445,14094540948),(446,124258908332187),(457,307041168527758110209454997532),(477,120897230824728158263427102),(483,163281637965872),(489,122060220588185),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(498,178125984538628),(516,12027664488512367419398),(517,12027736546106405347334),(518,12027736550504854511622),(529,963883583378350214),(530,1035941177416278150),(531,1035945575865442438),(549,15053020595190753755202),(551,923326993851793540),(552,932334193106534532),(554,572019281996030039),(555,986377388634980484),(556,119860593524899),(561,824258248953725061),(568,99517144965267),(572,1612345848116158543),(573,106397573658627413702680644),(575,15237582624165011775561),(577,33249297426092078395867158),(601,2271892347914856037619194541916176),(632,423386198426705951),(633,1121527164602957950),(646,1153060609002537147),(647,999917328669024391),(659,1035946125218201747),(669,1585320400517718047),(675,2555846082063747991168796903096350),(714,11807051193453369606185),(731,1157554308126015600),(736,572008833883758640),(737,270242367599181832),(740,20771479616327491572077834781940203566),(742,1639378441399271468),(746,9445872508950126370961),(749,8744680027829260558468),(750,1135039063399170220),(758,13503521126143398363182),(759,13503584177088541343790),(760,13503584176538181550126),(765,131957436235982),(766,131957436039342),(767,131407076245678),(769,23624147041),(770,140754199961753),(786,1396172513025007638),(788,720660062952030231),(807,138555311210682),(823,210015244632119),(833,122060220391577),(834,1261048030589820950),(835,1769950938648330244),(836,16711606453),(837,1787965337157812228),(838,15168282820),(839,1751958533056086060),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,7748447747163028619411),(844,163286000001062),(845,1261037034399662085),(846,1544791853705510950),(847,15167946885),(848,11843318661460032880688),(849,3579091736498750930966),(850,178283314408939000453610389508),(852,138553499181212),(854,3547409),(856,3252501),(857,19949194611137382822494212),(858,968389381894381703),(859,118211594076255),(860,13909313446075121041416),(862,1261030437329993745),(865,138550679355445),(867,3514649),(868,3547417),(869,3350811),(871,180871340670984),(873,3514653),(874,3547421),(875,15839420612),(876,3547423),(878,3252517),(882,3350823),(885,270242367599198228),(886,3481897),(888,3547433),(889,1769972931565568044),(890,14352044320389790793794),(891,1783483730447679532),(892,14499618272979467206722),(893,1819512527466643500),(894,1842030525603495980),(895,14942340130748496445506),(899,138553498959968),(900,3449141),(903,3547445),(904,12950091770787864870978),(905,113260906021007),(908,3547447),(909,127008492937417),(910,3837202016899514548232),(911,4685981958111478079561),(917,3547457),(918,3187015),(920,3252549),(921,3318085),(923,3252551),(924,14462706768234515324934),(925,13909313428480787251208),(926,252563344724350999821138575364),(928,3449161),(929,3481929),(930,72845455256526777146785932),(932,80273342496875),(933,756685010740740136),(934,14610298737421724516418),(935,900800198816596040),(936,1134987379439861884),(937,80273342496894),(938,100615985537171),(939,62870636653085369849487502),(940,3449175),(941,14130714927699797540944),(942,188574767890526),(944,175925887311889),(945,1080944183911415920),(947,66527433310256),(950,16711491737),(951,963850593599782998),(953,3383655),(954,3137895),(955,3481959),(956,1017921280006226052),(958,37480722203628425615786028),(962,819735405523927094),(966,3481969),(967,1035908187637710950),(970,684627416702812184),(972,3449209),(973,828761849185206425),(977,1008886589873487968),(978,810728206269186100),(979,3121473),(980,2531609),(981,16711590041),(982,3137905),(983,657604719426961424),(991,170982581846071),(992,70730683699002957085638806),(996,950367285595668612),(997,138548934582325),(1002,981897982155816976),(1009,9150490359409638965264),(1014,74960817064825511073480744),(1015,132506252288136),(1027,118210788761747),(1028,1117012568181407864),(1033,7268841412844082880644),(1039,4685968444013389733913),(1044,14942159953224739758086),(1050,711649014467035166),(1061,8634058124478226407589),(1063,1035937876733272169),(1065,89464348038143194538647559),(1067,9482693930158330052764),(1068,9150409303414520447096),(1069,140754199961769),(1070,170430141227039),(1071,1265559328744988697),(1073,1540278906014343187),(1075,12618036865012607426579),(1077,1396149423549374502),(1079,13208337187765423038502),(1081,210560637919254),(1082,13208364209916567281737),(1084,1540282755445891091),(1086,968358042658701438),(1088,1540287703248609302),(1093,69824827285535),(1106,76171218795127014591529108),(1117,1396163716931960851),(1118,101167217844371),(1130,25300549692),(1132,8486403092793753395252),(1134,8855473082259450224692),(1136,12214329375),(1137,175926021627933),(1139,828761849185247365),(1140,13503584176538181550119),(1142,98966516506685),(1144,1116972980930379896),(1146,6752319063033396625460),(1148,130857387352233),(1174,572008833883758614),(1193,175925887426591),(1194,1540287703718486089),(1195,8855473083358559150134),(1196,139104864895004),(1197,140754199961781),(1198,562984041973194790),(1199,2892057),(1200,436900842579329032),(1201,855785096552554646),(1202,1720444882482815007),(1203,16912465973),(1204,3468379737509561810952),(1205,31133418915280303409061913),(1206,3383639),(1207,2810185),(1208,3383607),(1209,2287643984011888607240),(1210,279253415144636436),(1211,1720444883153903647),(1212,3416445),(1213,69825498415135),(1214,131401304367238),(1215,130857387319462),(1216,1720444884228038718),(1217,13490135187),(1218,1315079681783144452),(1219,154487692648470),(1220,761199605617926181),(1221,1157562001888378933),(1222,1396163717401862175),(1223,3383679),(1224,689133764974657566),(1225,391851652166107156),(1226,115462211281029),(1227,981885336094474395),(1228,1067452076055724084),(1229,16711590057),(1230,6789217058628868120709),(1231,3416349),(1232,2531625),(1233,14430011540),(1234,9298240005718211657861),(1235,194072326029406),(1236,210562987049040),(1237,833250051756556328),(1238,111225640025578959729721392),(1239,6789226075723727536263),(1240,139104396001476),(1241,968389374981496855),(1242,963862685744357416),(1243,1040455772025577641),(1244,1040455773166575782),(1245,3514721),(1246,2892097),(1247,176478126587984),(1248,15168282788),(1249,235851754487888),(1250,170434436251703),(1251,1013428127752511638),(1252,137454121574547),(1253,999917328266420359),(1254,210015244501047),(1255,3137857),(1256,2629943),(1257,69822679744550),(1258,84122639171612),(1259,900804048113434676),(1260,202868419051582),(1261,34156213174255431560249392),(1262,84122639777844),(1263,1080948033208582196),(1264,1855545175393943625),(1265,262470492037476332793191841836),(1266,7932928714643804070023),(1267,846777897163399315),(1268,103366442524819),(1269,896315842521899142),(1270,7010591510957722353799),(1271,5866771764703841648776),(1272,13960290440),(1273,6198831174628346757150),(1274,436900846270660656),(1275,833250047327371304),(1276,1053947328648847525),(1277,3416373),(1278,968389382095683719),(1279,4685734330490177342700902465847428),(1280,7010591510958125162646),(1281,4685896380920115945497),(1282,118210789007510),(1283,101166412488840),(1284,66527433293872),(1285,8191322743814277611670),(1286,15100526620),(1287,1445725306958438462),(1288,227055460081686),(1289,53332622893078),(1290,175930383663135),(1291,193520556679241),(1292,20871364668),(1293,1860056471602651206),(1294,227052842434582),(1295,123703514865725),(1296,112713432334472),(1297,14094508180),(1298,210015244443679),(1299,1441269534274584631),(1300,193520556646417),(1301,9187334333253817720985),(1302,14094073989),(1303,14899929238),(1304,1121498015665127448),(1305,138548666081304),(1306,247718872306884616),(1307,1157564207623454898),(1308,4685720713594532995080),(1309,163279154610184),(1310,210021687222327),(1311,170432825581606),(1312,34154847844943360432480276),(1313,4169401049956065902600),(1314,69823015346214),(1315,10921215642752396894246),(1316,89464347903039054343880729),(1317,2629929),(1318,554661822473859659052858130574),(1319,15168250020),(1320,12987016795678822875185),(1321,100617461989529),(1322,1017933926738911410),(1323,89464679944432381115809817),(1324,27649646686),(1325,23019135070),(1326,53332622893126),(1327,69825498636358),(1328,175930249445405),(1329,175930383761439),(1330,1720444884228038750),(1331,8523224525002509721750),(1332,4685981958111276752969),(1333,227055460081734),(1334,31435650401713008532815880),(1335,3837359660480806305800),(1336,31435650401713008532832264),(1337,3449143),(1338,3137847),(1339,210560637919270),(1340,572008833883758630),(1341,2150190453584585897409895756611588),(1342,9298240005718211657924),(1343,76171182140342292813521032),(1344,9335106447525834768546),(1345,3449129),(1346,10957874945921974403120),(1347,4503234731298564917676309767921806),(1348,828762948898160788),(1349,1540300898059345990),(1350,139103389196484),(1351,175930383720496),(1352,1139534964968611987),(1353,194072325898302),(1354,64987511328579827870072894),(1355,69825498578975),(1356,67102098387169056237207694),(1357,579411555725583813176189960340),(1358,1126024165750956215),(1359,3514711),(1360,391851654179504150),(1361,616564868735153834017265303702),(1362,69825297047590),(1363,1139534965237235890),(1364,314470926191642825358326612016),(1365,23689936956),(1366,53332622688316),(1367,193521630584905),(1368,9445818456959444705440),(1369,136905372737720),(1370,12819210398),(1371,3514697),(1372,257515709381291302889053274120),(1373,34155733401264832295256072),(1374,15503769766),(1375,1013428127752904902),(1376,1585329197751713809),(1377,23624032353),(1379,67102393593621030745907350),(1380,1261030437330010129),(1381,279807093712985176152765308945),(1382,846777347407683748),(1383,14899929286),(1384,1860043276791914518),(1385,8634116660276118233255),(1386,14430027926),(1387,99136086609449551411879961),(1388,1121496924677243028),(1389,3837359660480806289416),(1390,7932928714642126086279),(1391,99135754459968184181399577),(1392,3023201),(1393,4169450606599229538352),(1394,1157562001888608368),(1395,7379454324941129851014),(1396,828761849185280148),(1397,9150553435095270719608),(1398,180871340654600),(1399,896317493198864519),(1400,131957435981998),(1401,900799097895395409),(1402,1121499673590669476),(1403,756683907134595081),(1404,34155733401264832295149588),(1405,18858385488),(1406,436893145997934600),(1407,1121500773102297238),(1408,139103388934308),(1409,314470321470415540720478142508),(1410,1751936540138848260),(1411,4685909874125201203225),(1412,163279154626568),(1413,130857387352239),(1414,1261038134985170951),(1415,3449113),(1416,2629913),(1417,15200626083974682902576),(1418,810740302977540228),(1419,6789217058628868055173),(1420,1261048029516038149),(1421,38387453524891684802379814),(1422,1071983720075149383),(1423,1135024764445753439),(1424,828750302635278469),(1425,115458654150789),(1426,846777897163571353),(1427,4464580488032411901977),(1428,1612398074985766950),(1429,846777897163235461),(1430,127008761233519),(1431,1035937873579024425),(1432,1153060609606951100),(1433,127008760733831),(1434,7010483411371250794591),(1435,115461875736729),(1436,1022420481855627428),(1437,1022418282630906004),(1438,118210654806169),(1439,1067447680156934276),(1440,99135754491495030840434705),(1441,1080943083862237225),(1442,67102393539577835217404049),(1443,70728949673533180319285396),(1444,1135011021691650204),(1445,828761849185075333),(1446,828762948898250902),(1447,1445725306757038142),(1448,1040445876621869191),(1449,111225861386506744800010288),(1450,131951059410985),(1451,69824827088918),(1452,8855121781692070961176),(1453,117658348167263),(1454,132506319429833),(1455,15973802182),(1456,6789226065828525580436),(1457,25300549680),(1458,1135007172124975158),(1459,1135033560404377661),(1460,1135017067729715261),(1461,122060220809351),(1462,69824827228191),(1463,15503753380),(1464,1080973869852729385),(1465,16711606441),(1466,118211593429015),(1467,846777897163571333),(1468,99136086640987943144554504),(1469,141304224604361),(1470,14647012062339038109700),(1471,1720444883154198590),(1472,123314603042287727034376258),(1473,138003139313814),(1474,1261023840260128773),(1475,193520556793887),(1476,175929444237353),(1477,1657386792460812336),(1478,138553498476640),(1479,100617462030484),(1480,7932901679850289528979),(1481,25703489630),(1482,1396149973036507155),(1483,13490364563),(1484,193522570109019),(1485,10921215660898096906281),(1486,38387195238940657773371433),(1487,14093884489946423025695),(1488,66525352976425),(1489,7674777890300112208007),(1490,9150589481488032718968),(1491,138552827387990),(1492,119860593524862),(1493,1720497661725778023),(1494,1396185707164459033),(1495,122060489285767),(1496,227057674731582),(1497,968389382095757447),(1498,968387732626989206),(1499,9150553421901131186296),(1500,210015244132399),(1501,74960337607122625355743269),(1502,122060220588191),(1503,14899929111),(1504,9298127387684947132540),(1505,1612345848115683335),(1506,13209454081026391023695),(1507,936859236700397701),(1508,193521630584849),(1509,210015244607582),(1510,114362699792520),(1511,130857387614409),(1512,99135754491495030974652441),(1513,1720568580225638479),(1514,175930384293947),(1515,19949194611138482535448580),(1516,108312969494662),(1517,99135754568056224505602065),(1518,89464347758918367367462917),(1519,127008023060630),(1520,9297974246605583335548),(1521,544992731194376212),(1522,4464580466589988847624),(1523,31433842382078812268691464),(1524,9482765972356923302041),(1525,7932955736241568268447),(1526,118207567093831),(1527,118210788319255),(1528,1720444883154100286),(1529,1396146123605008409),(1530,9298167939327006572692),(1531,72845418376549429549342860),(1532,855784546460942375),(1533,579421832775745762476176982148),(1534,15053047628335000698926),(1535,194065480204296),(1536,1819512527466668073),(1537,1085494518957400239),(1538,981902380337037398),(1539,238052791263291),(1540,176480139853886),(1541,1116978477884440637),(1542,1076477972109123718),(1543,968389382095954055),(1544,25703202876),(1545,886432171444096440866301599782),(1546,69825297104956),(1547,279256163923705876),(1548,227057674731575),(1549,176473294143496),(1550,1589840494832894014),(1551,572017632124321840),(1552,227057674412054),(1553,28790497360),(1554,1139547059797999736),(1555,89464348038150891455676424),(1556,999917328870793417),(1557,139104396042404),(1558,9150670547930928717944),(1559,1400689309610598431),(1560,1441221703773904944),(1561,69825498693694),(1562,12101951378659562012680),(1563,4685981958111478136912),(1564,170432825581590),(1565,2941239),(1566,122408425186410819356295234),(1567,119688342092277903713206338),(1568,1400689310483333182),(1569,38387232159432809294143496),(1570,31433842382079911780335624),(1571,193520556679185),(1572,103366442524835),(1573,999917328869679127),(1574,154487894032464),(1575,3579091732646768836616),(1576,8523395679381877997718),(1577,1040449725516660871),(1578,571990141716267030),(1579,118210990350469),(1580,968389382498754719),(1581,28991823952),(1582,8523413684433464918150),(1583,572010484828921878),(1584,114362699792517),(1585,69822679744534),(1586,69825297104944),(1587,3800308532600855928854),(1588,115461875736723),(1589,31435871618512959398289416),(1590,247724370334834710),(1591,572019281995743280),(1592,16913490106),(1593,8523395679379461947524),(1594,69826371133534),(1595,572019281996030046),(1596,139104932995256),(1597,1135044011402985656),(1598,572017632124207135),(1599,572017632325533727),(1600,887312492833161380),(1601,16980582641),(1602,7895918079571503816727),(1603,131957436063918),(1604,170427993546777),(1605,170431214968879),(1606,421967749342159459622661945971799740268548),(1607,4685968444013859700798),(1608,7674638256168252850309),(1609,129207046168757),(1610,138555311210687),(1611,3088737),(1612,1585320401457192977),(1613,828762947890700311),(1614,1035950524204638342),(1615,7416419879479216906373),(1616,6198822165229935296552),(1617,846777897163423897),(1618,8818579612809165349060),(1619,139099495530524),(1620,999917328870596761),(1621,207264452165712),(1622,767606847874518221258622173202),(1623,1062973768954380456),(1624,63778253305456582278062212),(1625,1035950523265114246),(1626,8486470663288422318214),(1627,122060220211335),(1628,828749752879423623),(1629,14093884491596093440062),(1630,4169459613798484279344),(1631,11437553330685045162015),(1632,828750302635262087),(1633,882806694182420628),(1634,905332389907071057),(1635,98967321780264),(1636,132506319233197),(1637,8855193826645483528232),(1638,15839584420),(1639,15839584452),(1640,15503753325),(1641,815243901531111464),(1642,127006882062471),(1643,4685981958661636341798),(1644,69520245219352135872135336),(1645,855785096552300583),(1646,136905171460193),(1647,1544804498760589406),(1648,197370860912702),(1649,118210789040263),(1650,53332421566486),(1651,69823804974946436332699782),(1652,1540278906014588953),(1653,137454457340082),(1654,13577312605488242360361),(1655,7268863942938726662278),(1656,1261037034668236822),(1657,118211594215559),(1658,8523395679382683246727),(1659,4685909891719534927894),(1660,124258841370820),(1661,59485062437010571816014483202435497988),(1662,127006882062505),(1663,206716307120201),(1664,846776247694557317),(1665,1071983720075485385),(1666,8191322758109539254407),(1667,16712081633),(1668,118211594543254),(1669,846776247090618516),(1670,1040445877025054916),(1671,123709488226502),(1672,981897982155882520),(1673,25300836446),(1674,66527433597022),(1675,140754199945369),(1676,3837359656632179630088),(1677,8634089656273023344775),(1678,1080990362527146057),(1679,4685936918815998140441),(1680,7416419872881677353108),(1681,1860034479021023257),(1682,1040449724913057928),(1683,1697904892972556313),(1684,1720444884228038711),(1685,1121496374854353048),(1686,999917328669073543),(1687,15503794340),(1688,141303352131705),(1689,15839338660),(1690,139104327958556),(1691,572019278774345750),(1692,175925551824927),(1693,14899929223),(1694,139104396001444),(1695,141304224563396),(1696,15839543497),(1697,9335133426783810166805),(1698,1540300898059345942),(1699,1720444883154165815),(1700,14093884491596093464663),(1701,14430052500),(1702,16980582625),(1703,3837193009700259790856),(1704,4685981958109129007145),(1705,13577312605488242302993),(1706,1135039063399170237),(1707,1945624865596563518),(1708,4685981958109129048112),(1709,227057674674207),(1710,1720444884026613847),(1711,1139543212379513001),(1712,4169432588350818664456),(1713,193522570108959),(1714,572010484828921881),(1715,1035941177416278159),(1716,69824827088921),(1717,100617462030469),(1718,3006791),(1719,1540340482491293783),(1720,193522570109015),(1721,950360688592978068),(1722,8634089656273022886021),(1723,1261055726500126728),(1724,139103388999853),(1725,252559716987521837668862312452),(1726,193528073035870),(1727,123160269275294),(1728,963860487056572488),(1729,9298059812248247607377),(1730,1085498366040055973),(1731,2576145827361938038853907807453232),(1732,111225344864159682557190192),(1733,14093884489946423287870),(1734,1008926177124515936),(1735,262470492037476332790507159556),(1736,14906410421716219519017),(1737,28253823080),(1738,122060220588179),(1739,945868635180155013),(1740,824258249356419222),(1741,549710364806472495737670254724),(1742,1540300897388191817),(1743,1040455773166313607),(1744,119687567288493311217205314),(1745,13503521126143398363185),(1746,824258249557745797),(1747,170978085101599),(1748,32989040074774),(1749,1925173),(1750,1071983720074371111),(1751,8781690634857772146857),(1752,1925321),(1753,15772065832),(1754,963883583378350217),(1755,16913358969),(1756,130857387704455),(1757,1720444883556900943),(1758,15772057721),(1759,1396172513494884393),(1760,1925192),(1761,3468379737509964488712),(1762,89464347903039054343864345),(1763,12618144960200965808201),(1764,1860034478551121945),(1765,4686017987458655248425),(1766,130857387704391),(1767,616566079173800146065191190732),(1768,262463237744567271133242507268),(1769,129757540024453),(1770,1540282755446136851),(1771,11438053309419996299319),(1774,15771967609),(1775,572004985123242009),(1776,15771099191),(1777,1842030525804879918),(1778,1860043277261791305),(1779,1445712111543705673),(1782,936859236700463249),(1784,31434764813864688064708633),(1785,1396185710385881129),(1787,309517049676330112222436499502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543380,get4 s2543380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fee31e8c230f3d 0x16f42df85b70c39 0x24f2078c93901e2 0x1c0a2dbc2451bba) (w 0xbc403680650d0e 0x3c62db80f08b7b 0x24822dbc3a50cd1 0x24f46db85bf8a36)) (q (w 0x1ac3484703848a 0x1dc21c489782ee 0x22c66d588b091cb 0x248609681370d29) (w 0x28ba49cc3f909d1 0x2502562c1610a9e 0x16c21145bf8b7e 0xe3c17383c89283))) (q (q (w 0x36ae5c085629847 0x3c46dbc5af1b81 0x1c0c68a8245127a 0x25126e0c245127a) (w 0x11c19c4dd98a6a 0x129c2b24ddb8272 0x16fc6ec8dc09bbb 0x37844e28a2e8b7f)) (q (w 0x324c4648dc10a56 0x1e8438c85bf1226 0x36f4122893d0c7a 0x24f46db8245127a) (w 0x24f431a80f1048a 0xe9437d40f1848a 0x8642c945bf875e 0x16d46d948c9869e)))) (q (q (q (w 0x2992649c245127a 0x36de3cb8db3931e 0x36f63cf89bb1ae1 0x1c0c4a28dc18c7a) (w 0x18826ecc245127a 0x157c3814ac39586 0x37a61bf8d0a9bc3 0x40e58286af0205)) (q (w 0x1aea357c8d50c79 0x3782003ccad000e 0x24f431e879f1376 0x15c0e64245848a) (w 0x14ac6ec833c8d77 0x14f44a2433d848a 0x53c12287031082 0x3c46ec8913067a))) (q (q (w 0x240c64988b081e3 0x952078c0f11b62 0x11dc306424597f2 0x101c276433d8902) (w 0x199a381c9210d2a 0x8ba420c4e908fa 0x22c612b825b0562 0x8ba46ac07104b5)) (q (w 0x181c49b490384ee 0x95c4c282589227 0x19a42c5833a927b 0x26161c48316928b) (w 0x1d425fcc4c9087d 0xbac5c54c938106 0x36c6120859c995b 0x96a5eec02117b9))))) (q (q (q (q (w 0x233a6ecc0210056 0xc5a6f0c80106aa 0x17a6f5c1fd070e 0x173c2c0405f8162) (w 0xe8c1d686f69bdf 0xeb61c183ca8747 0x211a6fac1df1009 0xe458a4df98a6e)) (q (w 0x7dc0fa83488073 0x10040338434962b 0x37ee110859280cf 0xcda6fec1510ea1) (w 0x176410b4dff8276 0x22b44cc8cce9c03 0xa36078828c9c07 0x2692059c0f10165))) (q (q (w 0x3c43e049a581e2 0x2a6e0788a9a8f83 0x67253ec0f114f9 0x3c44fc419d81e2) (w 0x2a060788a8093f3 0x3a5a3c0f1168d 0x3c400a400f81e2 0x660788018802b)) (q (w 0x346a5fdc0f117f5 0x3c46ba4d1b81e2 0x212e078884a9aeb 0x2b4a551c0f11545) (w 0x5143a840f181e2 0x381666d825695a7 0xd3a703c00f0f49 0xd541934e0982ba)))) (q (q (q (w 0x1bea705c8c3060a 0x643c24e0d874e 0x643a84e0f801e 0x130425a8ba89c23) (w 0x6400a878e9c27 0x8346614e15801e 0x6400a8e069987 0x385e093818c9c0f)) (q (w 0x386610485d30b01 0x386e00780190e95 0x52c05c837703a5 0x296052804086ef) (w 0x384600780151c21 0x38761c083870df5 0xca270fc3911015 0x2062710c1f703e6))) (q (q (w 0x1eea0f2c1e51bea 0x1ef23ddc1d703ba 0x1eee3dd880503c6 0x202a6fac0930325) (w 0x8345b749f393e6 0x27b60a889ec9c47 0xbe617a82f90519 0x2b32712c13319e1)) (q (w 0xef41464e27841a 0x1846624e29877e 0x6a662c1770ac6 0x6e0078019002a) (w 0x24c04684710f5d 0x37f44674e2b8102 0x23a41d383349bfb 0x5470d45f18be2)))))) (q (q (q (q (q (w 0x383e00a8e0e91d3 0x299a2f1c5e30c19 0x18bc4db4e1b860a 0x26dc3c74e2d94ce) (w 0x382611b8e08936f 0x38be0ab815d0f45 0x38a24dbc3df136d 0x9c2566cacd040e)) (q (w 0x2a045664e318476 0x33f457888f8959b 0x38a4563828c9c67 0x23261cf88c8958f) (w 0x1d3a4ffc9ff1c59 0x77c0c64e358102 0x339c2ce4e37829a 0x38e6578859a99cf))) (q (q (w 0x160471dc1f10081 0x2b86570860c9c7b 0x2c0271fcdb504e5 0x52c4784e418412) (w 0x17d42cd4e43828a 0xb3416581d29c8b 0x12f426388089c8f 0x392617a8274898f)) (q (w 0x5c234ec69d19d1 0x15444044e4b8272 0x393e16481d29c9b 0xc9459c8b010519) (w 0x9c413a82c71502 0x2ce61068099064b 0x1d42728c1450f09 0x1772729c08d0102)))) (q (q (q (w 0x1e4a72ac57b08d6 0x177c2cd47938e56 0x83450383249caf 0xc1c103828c864b) (w 0x1a8a503c327065a 0x3966299849f080a 0xf3a2e4c5c70b91 0x14dc50947938f26)) (q (w 0x1aee02d86ba9cb7 0x10da72ec2df079d 0x2b4435f4e5f8e86 0x23404083de95a3) (w 0x83423883251a7a 0x17441f485809cc3 0x123c17c8e3e9cc7 0x299c716830b12fe))) (q (q (w 0x2043b14a678472 0x38fe0a287629c5b 0x109a569c14b15a5 0x39962228449090a) (w 0x1602733c5df0b3d 0x2a8a734c20f07de 0x52c7284aa39c52 0x52c0a287529ca3)) (q (w 0x15944de83d09cd7 0x3386670858e937b 0x922577caef07b5 0x92613a8271058e) (w 0x1d42736c2190671 0x3342737c15702ba 0xe8a303c60707c2 0xbbc2e143a38d16))))) (q (q (q (q (w 0xefc1a84cd180e6 0x306e60d83ca9ce3 0x101620384051b1d 0xf3a733c3f91ccd) (w 0x12c44df8e7385de 0x39de17383d09ceb 0x101e11484071541 0x32ea706c3a11c19)) (q (w 0x39141464e798762 0x38a41a8862f0616 0x39f629a894e9cf7 0x2b0273fc4ad086d) (w 0x3a0625882ef15c2 0x101a741c13302e1 0x125454c4407827e 0x2af2742c5f90926))) (q (q (w 0xb3c16982d5149a 0x3172526ce850bfa 0x257c35e4c0d981a 0xfe410c8abc9d0f) (w 0x3a2e2818e069d13 0x15f2746c5f30b3d 0x15f2700c5791c02 0x1672747c3ef042a)) (q (w 0x177c30e4e9180b2 0x7cc0fc8d3c9d27 0x3a5e5b8888c9d2b 0x3a6644f85b11295) (w 0x3a6e45985b11109 0x3a7644985b1125d 0x3a7e1f7820f16dd 0x21da71cce390b39)))) (q (q (q (w 0x3a862d88e959d2a 0x6400780150e9d 0x1ea63d483169d47 0x2a32746c4111d19) (w 0x17cc6814a8d87d2 0x3a96163861c9a07 0x132c2b18e870fa9 0x3a923eac499096e)) (q (w 0x38a466d4e87859e 0x2410b4cdb84aa 0x32bc14d857a9d4b 0x2e761ff8b9c9d4f) (w 0x1f02754ce2903a5 0x5340c84eab9c52 0x1c45f34ead86ba 0x2d861ae8b609d5f))) (q (q (w 0x29d66df8a751975 0x1df26d5c6fd1b55 0x33744624eb188be 0x5d2759c5df0bc2) (w 0x3ac46764eb580c6 0x39c611e8e709d63 0x18322e1c0770b85 0x1eb45c54eb78cca)) (q (w 0x179458947ad9796 0x387223fc49d08fe 0x348c35f449d85be 0x3ae64df83d09627) (w 0x27b26d2c3051b49 0xd4c70d49ed86b2 0x39460a68e509c37 0x2d4a656c5b11959))))))) (q (q (q (q (q (q (w 0x19447014ebb8b46 0x1cf61eb873c9c07 0x398259cc35f1671 0x31245034e6186be) (w 0x2a6e7108a9a940f 0x17221bbc01106ed 0xf5c20245c98b72 0x38867108b46880b)) (q (w 0xdda437c22710dd 0x4cc72d437788a6 0x2c6e2f08b1a9cb7 0x28aa75ec1f51501) (w 0x16b44974a2b860a 0x1cc0bb4ebf8b66 0x864526859a9d83 0x15c461c8a3f024e))) (q (q (w 0x152e2a58e4c949b 0x299c4a0c48f1281 0x1cf2533c8f919fa 0x1822726c5e50bc2) (w 0x2d145634ec38532 0x35b42f64ac79c52 0xcd461d8590968b 0x35b62d382549877)) (q (w 0x94a762ca1d0d7d 0xd4434882191802 0x3b1e093816d026e 0x3b260ba80610885) (w 0x2a622f3c5e7183d 0x376c0ba4e4f9c9e 0x322a765c971161e 0x31061d585eb1882)))) (q (q (q (w 0x3b3617382df0df9 0x2472503ca81140d 0x2262767c8910b56 0x248a768c5a30b56) (w 0x24d2769c8910b62 0x3a5a76ac89f0b56 0x2132665cb711996 0x18bc1a54e979d42)) (q (w 0x3b6620c83da9daf 0x177c1a8839f0cd9 0x49c2ce859f0c5e 0x263c54584eb07f2) (w 0x299a76dc53512da 0x27fe1ac881313fe 0x38ca533c15d0ea5 0x168c4564e3385a6))) (q (q (w 0x19842c04edd9166 0x23fa76fce27041a 0x241a770c9050b46 0x261c0b84ee38c7e) (w 0x270e5c089c2930f 0x179e2df85e70df5 0x179a772c12d130d 0xe0624e8381070e)) (q (w 0x29aa773c13709d5 0xf3c60f87211c9a 0x149440a4a6b8a6a 0x251c6a689229c9b) (w 0x23f43398ee29dd3 0x226c6a688909dc7 0x5740ab87a49dd7 0xfac69f863e9ddb))))) (q (q (q (q (w 0x1edc3878dea9a7f 0x307c34886670b7e 0x18c17585351dca 0x35746d54eef80d6) (w 0x27ec4c787711bd6 0xebc36086bf0d92 0x3bbc60f8177074a 0x15c469f4dab8a6a)) (q (w 0x1b243b88d709ddf 0x252c778c07702ee 0x3a245204ef3920a 0x36aa77ac2eb15f2) (w 0x24044858dab85d6 0x320c7798ef511a6 0x3bce66e85df1dde 0x15f477bc3f91869))) (q (q (w 0x8640fd8743157a 0x5dc5208be70d8a 0x29062d980770ae2 0x290277cc5251031) (w 0x3b8c6418ee905d6 0x2022520cef31dde 0x10443258a9d09aa 0x21ec5858599051a)) (q (w 0x15e452782a5151a 0x253a54ec57107d6 0x251c54e85df1b56 0x15c41f585790b9e) (w 0x253a54ec8ef1276 0x233454e89071de2 0x36ae28d8924953b 0x158a520ca41153a)))) (q (q (q (w 0x139444f89b5134e 0x144c29088e8934f 0x226425589a6953b 0xf44468c830bbe) (w 0x290444d8eeb1a7e 0x3bd445949a78ae2 0x35344538c831156 0x269c45a88851a7e)) (q (w 0x14d440149a78ae2 0x14943ef4a418ac6 0x1e444dd8a409dc7 0x16cc25585df0c1a) (w 0x1fd43fe8cdd05d6 0x34fc6a687f11906 0x15c44d387ff0fce 0x269e57085628f23))) (q (q (w 0x203a520c95f02e1 0x17547554ae18a4a 0x1af40b887c5024e 0x35c43ea87710d92) (w 0x144c42888b90a6a 0x175631b88b30a42 0x1f56741895f0005 0x175445c8ef1114d)) (q (w 0x175631b87d5105e 0x16d415ac2b502ed 0x17643314ee980ee 0x49c3e0834b0c56) (w 0x1b241e78171073e 0x28243d0837f0e56 0x17542d882eb0c7a 0x176631b88a08bab)))))) (q (q (q (q (q (w 0x18ec1b58cc70baa 0xfac45345d58f22 0x2e02775c6371c06 0x18dc4064ef18d2a) (w 0x3bd631b882e9de7 0x14ac1a58997039d 0x26ec0b8855f024e 0x265e3d0879f0d92)) (q (w 0x3bee31e85b11dd5 0xab4007884b1c01 0x2a1c06280c7016e 0x156c4cb8ed703d6) (w 0x1e843648171024e 0x1e7c4dd855f0a56 0xe7c47188b8818b 0x31c06287c0818f))) (q (q (w 0x149428985351de6 0x197c32e855f0a42 0x1e7c4dd872b06d6 0x1e843648171024e) (w 0x18ec2c18ee91df6 0x7dc0fa834c818b 0x1e4406285d4818f 0x331c3c887d51dea)) (q (w 0x18dc45c40c58f22 0x1e4406285d8855b 0x18f42da8efa818b 0xf5e1eb8a8a8bab) (w 0x3143e0c6370fd1 0x19d449440c58f22 0xf2c24e83ce8ceb 0x18dc3c8449d8b7e)))) (q (q (q (w 0x1f562ea8cc68f23 0x1e444cbc51b1155 0x2dc0e940c5818a 0x18dc45547918aa2) (w 0x331e42d8e7c950f 0x253a13cc2790775 0xfe42ef84e90eba 0x331c42d8cfd11f2)) (q (w 0x1d7629a8a128777 0x19fa612c5131849 0x49c09988451cf6 0xfe44c9887b0472) (w 0x2dcc2b88cfd1c82 0xa321ddc0c50776 0x2dcc49242c98592 0x39da1ddc0c50776))) (q (q (w 0x1cac348849d0702 0x158c627877100da 0x97469749938956 0x25c4f84cc78c8a) (w 0x158c56084990f8e 0xe2457049f19196 0xf444c483169583 0x1c3c0bb80611582)) (q (w 0x27c43b8872b0d92 0x4dc4c988bf198e 0x3b9446588c70002 0x14d44c388d10a6a) (w 0x230c31f867111a2 0x3141dd88cd1142 0x262672f86c48777 0x6a1ddc51b0775))))) (q (q (q (q (w 0x264e29285130a42 0x149440c8d71104d 0x2b0676d876493e3 0x22ac45c8cc79ae2) (w 0x16fa72fc2390c6e 0x14847034e7785ce 0x15c4107869e9cf7 0x31472f83ba9de7)) (q (w 0x38ce71988f89cbf 0x1bea72fc51b1cbd 0xf4277ac383071a 0x351273bc3cb1cee) (w 0x9dc70e4efb92da 0x1a4413bc49d1cee 0xeec72f85d8893b 0x17e03e805e8777))) (q (q (w 0x19b42ef8b1d09d1 0x17661dd87c089d3 0x1fac2ec8b730ffd 0x13b2062c0c50776) (w 0x25c44b683391d12 0x31409c8e4b0d7e 0x176608787a48777 0xf4258ec1391421)) (q (w 0xe1e1c383170522 0x1afa58ec5351639 0x351c4014e5f9df6 0x1fa431b87fe9dfb) (w 0x3b8a780c3bb1dff 0x35bc55e4f038712 0x28fc10c87b10eb2 0x35be6a387b70e32)))) (q (q (q (w 0xeec7808d4d0fea 0x3161dd8803018a 0xeee28d86371249 0xf62780c2e904b5) (w 0xfc422c80150032 0x146c77c4f0587ee 0x3c2611c8eda9e0f 0x3c2e07e863712b1)) (q (w 0x4dc24e4f0d818a 0x25a224ec0f701fe 0x1dc2787c0650802 0x32aa061c0c30d5a) (w 0x331a655ccff0956 0x36f43ea4cc78472 0x35c2663c583198e 0x331c4504f118eca))) (q (q (w 0x3c3428d88ab116a 0x3ad609b8eb4998f 0x2032786c1371e1d 0x1d946be4f0f8a4a) (w 0x3c4e1fc8ce89afb 0x1e5a78ac1391a89 0x3c544cb4f179842 0x4e419b8717153e)) (q (w 0x331c0628f0b0756 0x7b60fe81ec998f 0x3c444078f091031 0x3f46a685251032) (w 0x96a784ccc7018a 0x1bb43948315862a 0x3c2e0ba86c50d8e 0x3146a680fd1df1)))))))) (q (q (q (q (q (q (q (w 0xbac7854f19998e 0x127425589be9e17 0x14d44448899111a 0x1dc4395849c9e37) (w 0x12ac536856307aa 0x39342d9816d0a6a 0x14d44c78bcb01fa 0x263c5e58f1b1a86)) (q (w 0x3b1a536cefb0a6a 0xe942df8a8303fa 0xbac24e8a6b0e4a 0x3dc09b80ff0d22) (w 0xd0465383d71a86 0x10a43228edb067e 0x263c5e58efb14da 0x3c4429a80fd12da))) (q (q (w 0x3c2466380c51a56 0xd066638c831e32 0x14d440f8a511bbd 0x4e462f8f18893b) (w 0x4dc41443418682 0xe0c4b685e709d6 0x157c1438765071a 0x3c3c5b9888505d6)) (q (w 0x22ac29a88a3115e 0x1d9424e45e79a9a 0x22ac2f388a1163a 0xe94600449d9a9a) (w 0x22ca2f3c3d10796 0x331c24e8a6b9906 0x7b21a0c341018a 0x3c2a0f6c32f0002)))) (q (q (q (w 0xc5224ec0770b66 0x158a18ac72b0de2 0x1d1c3b88ad709ce 0x12ac175849d062a) (w 0x209a24ec5b300ee 0x3f41a08a6d8a4a 0x31340ba40c5818a 0x3b1e64b8aae998f)) (q (w 0xd0445c4f0999fe 0x144c73d4f0b818a 0x40e0f781029cf7 0x2a2a77fcf0b1dfd) (w 0x28fc33682191cce 0x14d44b8896d131e 0xe241434e678756 0x14943f387df05d6))) (q (q (w 0x3c3e6a687f516e6 0x3c3c3f58e6714b1 0x1fd429a87e90ffa 0x3c2c4018eff1a9a) (w 0x3ae277fceff1906 0x33aa787c4ab05d6 0xbbc3e14f1189aa 0x2d5444c4f1985d6)) (q (w 0xeec4cb4f1b9e32 0x265e05880ce8777 0x2ff278ec63711e1 0x268418b4bfd8dfa) (w 0xe2477c49a184b6 0x20ec4b88a4c9e3f 0x31541e4813d0e42 0x3c7c17188c30756))))) (q (q (q (q (w 0x1db444882eb09ca 0x354a526cc831246 0x166c47e85df0b66 0x7743e885711a7e) (w 0x263451f883b0432 0x1c8439389710f1a 0xb8c46183ab079e 0x1db444882eb149a)) (q (w 0x353445589291246 0xeee77f83bb1906 0x173c1f586d71445 0x293608587628daf) (w 0x261a014c0290405 0x261e09c820381fa 0x15fa62ac1391591 0x25c442e457f9902))) (q (q (w 0x1f6403989069903 0x37606e81c29e43 0x70e09e81390fc1 0x5da72fce5f02e1) (w 0x1ea40bb49899312 0x3c8e1c480fd0f53 0x10da792c36518f1 0x39b42ce46cf8d9e)) (q (w 0x2a861108aa09cdb 0x124c3104f2787fe 0x3cae25f87d09e53 0x3cb616b82e90c42) (w 0x3cbe28985211b19 0x1a72798c2210d39 0x1682799c22107fe 0x8fe2fc823f083e)))) (q (q (q (w 0x492770cd1d1dc1 0x11641ee4f3581c2 0xea45898e829e6f 0x24142d388fe9627) (w 0x25b47894e839d7e 0x5d410c86bf0b3e 0x370a789c13912e6 0x16b47994dc38a86)) (q (w 0x9ec17b80309e73 0x364677a8d909e77 0xe9c79ec2d9079d 0x1d47804d919b22) (w 0xeb61d283ac9e03 0x102a79fc0b70061 0x162c15e847d168a 0x4fc33683351516))) (q (q (w 0x102e29a8d450756 0xe64087650005 0x25c44b6898f0815 0x18f41268a788817) (w 0xeac632840b0f2e 0x3b9444b424d8a6a 0xebc79e447d9052 0x34c1538030912f)) (q (w 0x157c1cf8a928063 0x641ef8578854f 0x173c7828015001e 0x17dc4418a80968b) (w 0xb5c4dd8ac29e7b 0x2b0e31e8a090f3e 0xb1c242859f1da9 0x3a5c30e861b1502)))))) (q (q (q (q (q (w 0x22e45a28f3d1586 0xdfc29085130b9e 0x126430d4ac38c6e 0x18f43cf89bb0aca) (w 0x3a1c746890a9e7b 0x17dc79e85b51daa 0x22e42bf8211051a 0x18ac44f88831752)) (q (w 0x2b0c598850d0c4e 0x18dc29085130b9e 0x263c74986669587 0x157c143876505ae) (w 0x213a743c37f0a6a 0x15e41fc83eb0b32 0x177c3cc863d14be 0x14d42af8c750ed2))) (q (q (w 0x3a1c59886271d1b 0xa32561c5cf1586 0x47436b4e8785ee 0x186c25b88fc9d27) (w 0x3cb45048f3d8b6a 0x3cbc5438a810bee 0x224443485cf06fe 0x17cc79e4f419586)) (q (w 0xd4279ec8911d9e 0xe7c1d588c31c5e 0x95441d8219079e 0x1bc44c78f2d144a) (w 0x1e843cb85f70e56 0x854108863d051a 0x18dc455857f03f6 0x189c3158f2f1e7a)))) (q (q (q (w 0x24a47a08b310a1a 0x173c56188691122 0x17de09c88be8a1b 0x1df44f182c10c11) (w 0x74605b81d09587 0x1d8a598c5b11b81 0x31244284f2d8482 0x3cf62da86ae9893)) (q (w 0xd544c189af0ec5 0x22cc18289df1b4a 0xbac2d88a089e83 0x14346b8894a9e87) (w 0x3d1631e879f1376 0x2b027a0c6371e81 0x19646b889c91e5a 0x232c7a08eff1d1e))) (q (q (w 0xfac2b88579049a 0x3b4466585b51d3a 0x143444c894b1e8a 0x14b42538ac28cb3) (w 0xe342af85650a66 0x23dc1b68cad0ca2 0x1e8439583cf1e86 0x26ec3ce878d05d6)) (q (w 0x227c536863d0f3e 0x2b062868e990cb2 0x2a742088b2d18e9 0x332c74e85710a6a) (w 0x2b045988dc11da2 0x282232cc50d0cb2 0x3b4c44882eb06fe 0x2b0628686591246))))) (q (q (q (q (w 0x24a2561c4130889 0x5345a34b2d8cb2 0x1d9a598c11d06aa 0x382a3b3c3ab05d6) (w 0x3b9c23e4b47823a 0xf443048ef50cca 0x25b43c683cf112e 0x1e5c3ce872b0d92)) (q (w 0x2d1c3fa863d0f42 0x247c46d85c50ece 0xeac5b1447d85d6 0x1bc412247678c7a) (w 0x20ec3d08e291c5e 0x2d1c3fa8d690c7a 0x84410a87671186 0x189c315857f03f6))) (q (q (w 0x18dc455847d0cc6 0x2cb45608ed310d2 0x2244286892305d6 0x91632c8ef90cb2) (w 0xf441e582e71c19 0x14366de889e88fb 0x3ec0bb801f035d 0x6220d7c6d50d92)) (q (w 0x1ac5c2457f80f6 0x1966035869a8c57 0x1e1a05ac0b51e75 0x199c27585ed1242) (w 0x25b44c788970c56 0x1dc43b2872b0d92 0x37042d585351ae2 0x1ec43ac8a8a8d37)))) (q (q (q (w 0x14d42b18bd308ea 0x25b44c788408ecf 0x1d9e29a87670eca 0x21061c682e107a1) (w 0x17b2560c5351bc9 0x1cf22f6c6670582 0x5d407a80630e06 0x25b449084ed02e2)) (q (w 0x1e84364862b0f2e 0x332c5bd8e9c8e7b 0x17140fd8580965b 0x2d04307825b07c2) (w 0x1cba307c2ed00ea 0x14d45364b41960a 0x131425c8ba896c7 0x2e1631b88ac96f7))) (q (q (w 0x2cb25e9c5351b65 0x8742f74b2d9da2 0xf3c16c8ef48bdf 0x5340e9839f0d5e) (w 0x2dc0ee8d9111a2 0x250c5d487dd0dfe 0x14d429689b516b6 0x157c256849b0a56)) (q (w 0x285c28985210aca 0x26ec3d0872b09ca 0x5ac0f7863d0f3e 0x35c6296855e995b) (w 0x32b468a85351215 0x3cc4c289dc995b 0x19fc6f786d703f6 0x32b4689853507d6))))))) (q (q (q (q (q (q (w 0x1c3c2ad82450c76 0x34524c2c63d0f42 0x26164c28b6396c6 0x18ac225892102e9) (w 0x200c4a18a1700ee 0x1b24286890b11ee 0x1e7c4dd8d710f42 0x3b22656c5330a6a)) (q (w 0x16426d9c3f909ce 0x1e1c6d9858d0bde 0x24d42b284990e7a 0x23dc40185790ae2) (w 0x1e8436485cf0a1a 0x1e7c4dd87970ee6 0x32b421485330a6a 0x32b41f58d310c7a))) (q (q (w 0x9144c28d150c7a 0x180433f450d8ab6 0x156c122863b0a1a 0x21c3a7450d96c6) (w 0x204c6cc8a808bdf 0x27dc4438305064e 0x18dc4458885057e 0x27dc755473d905a)) (q (w 0x35e473388871ca2 0x1da43cc86370faa 0x1cf42af85710eca 0x213c2b8857907ee) (w 0x143474b84290b52 0xafa39ec89f0b9e 0x1cf444686d70c6e 0x204c1aa8e208e7b)))) (q (q (q (w 0x275c45388bf07ee 0x15c431b824d0af2 0x9362da884f1216 0x16ac6898e930ba9) (w 0x180474b824d0a1a 0x2cb4286873d0b9e 0x936286855b048a 0x10a442785711d19)) (q (w 0x31d42c28a5c8bab 0xfac2bc85711126 0x143444f85d5111a 0x1d9c34d45d58b9e) (w 0x1fc440a890b0d37 0x1a6c40d473d91a6 0x15c476a88df0fee 0x16ac39e83eb0af2))) (q (q (w 0x93428685d50b6a 0x2cb429285cf0c02 0x936286855b048a 0x16d42b88d411215) (w 0x2cb42e789b51daa 0x1394286824d0a6a 0x3572126c55b048a 0xee4336450d8bc2)) (q (w 0x175608d8a4c8773 0x281a179c1dd05e5 0x22cc4ef869b86be 0xe9c72e473d90ee) (w 0x1d9e37f847d1dea 0x1da61f580990891 0x1f562dc85bb1225 0x20bc415811d0d35))))) (q (q (q (q (w 0x204e77a847c8d37 0xabc4028a170dfe 0x20fc421869b0a4a 0xf9234dc16b03de) (w 0x9621b8431004a 0xbca489ce611171 0x22cc39e87d71c56 0x1fec24c84ab095a)) (q (w 0x1e7c39589bb0d36 0x18dc489863d0f42 0x14b42998535049a 0x2e3a179cd150a6e) (w 0x234431b88b913ba 0x345429a824d05e6 0xfe42738e6c85e7 0x1a6e6ee876689cf))) (q (q (w 0x1d4c4a5820b1c91 0x26ec0a2814b0d36 0x1e7c503818f0e56 0x277431e835f0f42) (w 0x149441386371172 0x250c48588830132 0x7bc12684e516b6 0x14b4299853502d6)) (q (w 0x27b239ec2f31a2a 0xe243a986af073e 0x209c08d810b13ba 0xd640a68525031e) (w 0x2d6c48588d10132 0x345429a82f30e7a 0x33c2179c24d09ca 0x3dc34a473d8272)))) (q (q (q (w 0x10b4277491381fe 0x10b650b8da10ac6 0x1e42af8c471b41 0x1a2c34386a7085a) (w 0x3bf203cc02101ea 0xbcc31e8797131e 0x376c03c89f085e7 0x5c478a81751286)) (q (w 0x25b44dd82f30272 0x1e5c3cf87190d92 0xcbc000863d0f42 0x1e6126824b0ab6) (w 0x1d4a179c9391799 0x14d4156442d8162 0x3af41a746a79a2a 0xdfc357839f1402))) (q (q (w 0x299a49cce2706a6 0x35ac49c898582ae 0x345429a8b5b11a2 0x1a9c03c824d09ca) (w 0x1a9e1eb88f680f3 0x1fda49cc5130029 0x3b6422249d79dfe 0x3bcc04c898307d6)) (q (w 0x27de2d7890a93bf 0x22fa526c6371db9 0x277a533c8cb0b5e 0x229a596cd2f03e6) (w 0x214445989df0b5e 0x1da24efcb850c6e 0x229c29a840b1afa 0x93431b88a11172)))))) (q (q (q (q (q (w 0x1f0403c85a90b46 0x1d642158a8a8817 0x27343b287b10ac6 0x22b429a8eeb1cce) (w 0x180431b88a11172 0x275c4ef840b00f2 0x102e03c824d0816 0x18dc4508d1f1171)) (q (w 0x5ac7858b850816 0xfac6f7440b8816 0x398410687f10857 0x1f0603c85a9049a) (w 0x37bc1f58d1f1215 0x1e42d4824d041a 0x10aa3e0c40b0f82 0x16a43e088bf041a))) (q (q (w 0x1f062058079049a 0x1fda4efcc810f2d 0x102c1268d5f1cc2 0x317c49a4b638f82) (w 0x9346af8b858272 0x311c6af88c4988f 0x102c12687c116c6 0x1fdc2d187fc8f83)) (q (w 0x28742c484ee96c7 0x162609c8a5912da 0x168c2c485351295 0x293c0fc8b3916c6) (w 0x1e41268ee1041a 0x7e459c8b63170a 0x83403c8ee1149e 0x38b41924589849a)))) (q (q (q (w 0x2ce63fe835f08e2 0xd7c2388e350649 0x2ce659c85af0fe2 0x35944fbc9f71295) (w 0x16247798d2f1672 0x162603c824d041a 0x388c2d783eb117d 0x1f042c489571196)) (q (w 0x102e03c824d0816 0x121421385210029 0x2643b48513088a 0x27fc77f458987d6) (w 0x3bcc6af8e950af2 0x242a3b4c5cf0ae2 0x229a3e0c9350b52 0x1fc24abc8ad0b52))) (q (q (w 0x255a4ffc7f70b52 0xd4259cc0790c6e 0x3bb43178ed704ba 0x1fa46b4882f1c52) (w 0x37bc2bc82ad0c6e 0xfac2c48e691c32 0x173c20584e51672 0x2ce612686011d2a)) (q (w 0x2a0417c823104d9 0xd4c1068e27072e 0x102c1268e951672 0x139430087690c02) (w 0x293a17cc40b049a 0x29323b4c1f303f2 0x93477083eb1dbe 0x1e617c840b00f2))))) (q (q (q (q (w 0x34bc596820d1dfd 0x3bfc71989ec949b 0x2934211805b1c36 0x1e447c8cfd091e) (w 0x1394126840b05f2 0x230c6e5867480f3 0x247412288911d9e 0xffc56f424d80f2)) (q (w 0x93628d824c85f3 0x2cc2205c079150d 0x3ba247cc07910d2 0x18ac6c749ed81e6) (w 0x2554440853f026e 0x10d422e89f11b3a 0x1fd403b886717a2 0x2adc4dd883b11f2))) (q (q (w 0x1e7c364896d1ab6 0x18f41ff87a10f2e 0x224448f88db11fa 0x102c03c82450cea) (w 0xd541f58be891f3 0x1a44096817092ab 0xe946008adf9052 0x1b2439586af07a2)) (q (w 0x10aa596c63d0f42 0x1e84378885303f6 0x1a4477a442b8c7a 0x2cb456f8ef49673) (w 0x10ac4f8862b112e 0x1e7c39586c91376 0x25543fa863d0f42 0x3b3c33a840b11f2)))) (q (q (q (w 0x247c48e82451122 0x146c126807911b6 0x10ae3b98874849b 0x10aa47cc5e110e9) (w 0x248439a442b8bc2 0x27c64148ef492ab 0x9361268d310489 0x2b7e2248053087d)) (q (w 0x932596c9dd1005 0x146c48e424d8a36 0x2e16091879496c7 0x4e41d589451a4d) (w 0x1e5c4c787a10e32 0x28040888a06928b 0x35ac7048e2f0f46 0x3a500c86906a6))) (q (q (w 0x2b32503c4b70986 0xefe4348a01077e 0x204e0b888291025 0x28061ff886719f5) (w 0x146c47e85890fe9 0x23e44944acd8b52 0x248c31e87970ee6 0x22ac2c48e6111fa)) (q (w 0x93456686370fea 0x21d247cc4e500f2 0x146c47c47758eea 0x20ec1df88c290eb) (w 0x24a46b48945077f 0x1e431e86371156 0x37bc1068a8691f3 0x16a449188fd07d6))))))))) (q (q (q (q (q (q (q (q (w 0x23e603c88f90b46 0x2c624a2c2690891 0x1b8437186871052 0x21d428d88f8950f) (w 0x93603c8b63049a 0x348a43ac2ed11a9 0x13457348d58756 0x1a42026c0d701a6)) (q (w 0x2ce2069c8291632 0xf7210dc21b00de 0x18cc4e48b4d02a2 0xc141aa86571502) (w 0x15c44618b471b4a 0x86c12d465790d2 0x86e2da8c3104aa 0xb5c1748f2b0c3d))) (q (q (w 0x37fc1f080670436 0x33341d5857903f6 0x236c2b886750be6 0x1bc438c872b123e) (w 0x18f43cf8ab70f42 0x197440c867f0b6a 0x18ec32b85251e5e 0x22442058245049a)) (q (w 0x5d2033c07911fa 0x86e03c87f50272 0x39c44588a811775 0x3d40938137150e) (w 0x160c31d8ee902ea 0x18f43d086f10d92 0x3be418280770b6a 0x35dc41d821b1186)))) (q (q (q (w 0x93403387f500ee 0x1b24205886911b6 0x22442da863d0f42 0x1fd2033c07911fa) (w 0x102c033811d13da 0x19e03c88fd1122 0x11c419280810f45 0x23541df421b86be)) (q (w 0x18f43cb89291ad2 0x248c2d7821b0fea 0x19c779840b1abe 0x19e126807911fa) (w 0x19a03cc2151ba5 0x197412240678a36 0x15c41f585790a36 0x19e033824d149a))) (q (q (w 0x280210dc3ab14e9 0x2be2122c96d0ee6 0x1a3c380424d893a 0x1c7c3fe43bf85e2) (w 0x127609c8cf68817 0x211232bc3a513c5 0xeac1d888cd1662 0x221a33ac94f10f6)) (q (w 0x38fa458c89f0756 0x17540c9818d010e 0x19aa2eac1dd1972 0x12ac3ea48f98766) (w 0x18d449f47d5926e 0x28060918b4a93db 0x2aba1a2c345069d 0x643a44a4d9376))))) (q (q (q (q (w 0x19b253ac015001e 0xd3c505839f0a56 0x273e4e786689417 0x2d7a543c485159d) (w 0x2d2c3a44acd8be6 0x34ec182835713d6 0x365431c88af159e 0x146c49f89ed1276)) (q (w 0x1d26463891110e2 0x15342a4851914e9 0x24da3a4c9110e92 0x16bc44a892b1abe) (w 0x20fa438c5b50b52 0x27b6295853d177a 0x27b64f685bb18e9 0x29d617585a713b5))) (q (q (w 0x250c3a489ed123d 0x109a3a4c8c71222 0x114c28184571b2a 0x112429480530066) (w 0x18b430a8a23087e 0x293c731858103f2 0x14a24f6c3eb1a5e 0x18b426a85790ba2)) (q (w 0x3612573c3eb1446 0x9ec22684c30bfe 0x132c0f580ba95f3 0x114c28185ff1b0a) (w 0xd4455a8af90a52 0x9ec2e98ccf048e 0x4418680e101c6 0x27b401d8125042e)))) (q (q (q (w 0x2b9c1f5864506ce 0x28bc67584268177 0x14a422985030a0e 0xf6c26b80e101ca) (w 0x10fc224809100a6 0x2b9c1f586150ba2 0x13e2071c7690cee 0x130c00c84270a06)) (q (w 0x3842228449090a 0x1db409282690022 0x1604316820d0c8a 0x38c7348ccf0af2) (w 0x38e33b8ae707d6 0x22a24f6c7cb062d 0x22e4518882f12ca 0x1d94387898f13da))) (q (q (w 0x1c1c5ad85610ee2 0x15c24c85031532 0x11142248529082e 0x5ec13d8af907be) (w 0xd740858183030a 0xc8c05d821702d6 0x16040fd803b0c8a 0x3cc1f58ccf0af2)) (q (w 0x2ee071867715ce 0x2b9442387cb12f5 0x375a071c6390c02 0x19a445685df0ae2) (w 0x19dc45c88b31302 0x25dc45c41858752 0x25c44c781851156 0x6161c889530e42)))))) (q (q (q (q (q (w 0x33742ef86691171 0x263c19a8221115a 0x15861e5872112e2 0x22142b083ab1171) (w 0xd8c0b58a3106ca 0x49c72345618722 0x86402e833b0486 0x177c2b885990b36)) (q (w 0x263c4e686690a56 0xf24456872112e2 0x22cc1d582eb1ab2 0x22ac33b81df1172) (w 0xe440c2882f0ac2 0x203445b88851462 0xd8c1ae836502d6 0xb4c16a8b34830b))) (q (q (w 0x166c2ef8af10cda 0x28fc0938219157a 0x15c40ef89511872 0x18e449388471266) (w 0x25c46df898f0c02 0x1f2c17583c90e42 0x177c60f4707830a 0x864517859b0a56)) (q (w 0x254461c8a3f024e 0x263449989190ae2 0x1f2c1e4872112e2 0x25c46df87070c72) (w 0x1f2c17583c90e42 0x19dc4a44707830a 0x1c1c31c8965924e 0x18e444e4707830a)))) (q (q (q (w 0x6141b28707131b 0x1c1c1d589668e0f 0x6141ae86c3030a 0x27b62d98d888e0f) (w 0x1c1c55ac55b0cf9 0x38e383818501c6 0x13e427d85550849 0x166402e824295cf)) (q (w 0x312c21b4b198b36 0x1e7c3648ab702ea 0x7e43194b358f42 0x254c4684b3983ee) (w 0x1741a84b479092 0x2eee31b891696c7 0x32ba5dec48f0c41 0x30a25e8c57b0546))) (q (q (w 0x18b42d04be98a9a 0x30c603b8bfe9853 0x311e29c85e50cd9 0x312e0b1815b07b1) (w 0x860ba802102e1 0x3206170838f1a9d 0x1a52656c3ab01dd 0x25c45878b950042)) (q (w 0x14a234ac7210e4a 0x1eba282c4e30a0a 0x25404787bd028a 0x1f340a285ee99ef) (w 0x6346608cf7106e 0x18c41bd45ef8326 0x85459d869e8f9b 0x33ee158833499ef))))) (q (q (q (q (w 0x33f61ed83dd09ed 0x1d443c78d5f0e95 0x1e942d485b50ec6 0x18dc31e8cff0c6a) (w 0x11642aa81ce9a4f 0xe7428983c1034e 0xf64144828304fa 0x1d4222cc14f08d2)) (q (w 0x11641cd8d318c6a 0x1d44750863c88b3 0xf2c39287990c6a 0x35063a583d90752) (w 0x1ebc75082e91411 0x11640de81dd073a 0xf64144827d06fe 0x1dbc1bf8d41106a))) (q (q (w 0x183a0dec7850e96 0x1dfc2e64459895e 0x275419344af8dfa 0x1736189837f0722) (w 0x25ea307c38912f5 0xf1c12d477f8716 0x35621e3c2e900ea 0x3840b34d4185d6)) (q (w 0x49c0798a9a82cf 0x5c254dc17502ee 0x1672568c0fd15a2 0x10546a7c1f503f2) (w 0x19c4544d5b90ca 0x35a631c87a49abf 0xc0a6bcc63910fd 0x9f413682490126)))) (q (q (q (w 0xa0c0fa81f30026 0x7dc1b1879a8493 0x39441e1430383e6 0x1e141ae8b15018e) (w 0xa0c009800d002e 0x173c6bc43c38512 0x1e940fc81f30af6 0x34009887b0606)) (q (w 0xd941244303802e 0x21ec1e1832f0b06 0x35443a542498606 0x4c1e183ab0492) (w 0xc0c43b8017001a 0x3400b875310f6 0x1d2a124c7e50026 0x12ac35143c385d6))) (q (q (w 0x38e443646a387fe 0x7e40fa83030492 0x339a124c7e50506 0xc0e0fc81f50026) (w 0x2c56033863510fd 0x15ea2a2c7110a89 0x1e6a388c1f903e6 0x339e0f981f706be)) (q (w 0x13ea58acb150491 0x134c0aa83d31966 0x11e41fe84309967 0xcac1aa81bc87fb) (w 0x4743cd8b3719ce 0x7dc269863710a2 0x3400b876f03e6 0x1f941248b150026))))))) (q (q (q (q (q (q (w 0x9262428424837b 0x193c229850b01cd 0x7e40f989c08f37 0x260452687b48fcb) (w 0x1e4c6c447b58756 0x15ec3f285dc8f27 0x270661e85be8fcb 0x5c0068f0911e1)) (q (w 0xf0c3c94b158026 0x1e140b080c706b6 0x3400b85a50f6a 0x14d444140c78026) (w 0x14f4063882a8787 0x1dbc3c788830bc2 0x34784887b0786 0x166a063c013002e))) (q (q (w 0x353a1e1c1f903ea 0x31c1e187b595e2 0x220a063c2830c02 0xf0e1e185df0cda) (w 0xf0c3c78cbb1105 0x31c2b18765131e 0x12ac009800d002e 0xca4090839c818f)) (q (w 0x1ed401e43c39892 0x21b4300828303f2 0x1e145f5882a8507 0x7dc00b83ab0762) (w 0xe7c0fa8013001a 0xa0e1418b1483eb 0xa0e141871f1105 0xa0c3b781f51105)))) (q (q (q (w 0x31c0098017001a 0x7cc13e87e4818f 0x18d447841f583f2 0xa0e1d9866883f3) (w 0x21821d9c5e118fd 0x2f9a063c0c70ed2 0x9f41e147b585d6 0x214414481f303ee)) (q (w 0x9f607e85c283ef 0xf0e29f85c914e9 0x21a428d860103e9 0xbbc1e840c7818e) (w 0x11e023817283eb 0x33f20b9c161158d 0xf6c27d47e5818e 0x1112430c0c707ba))) (q (q (w 0x1e3c52789b904be 0x16c42d18ea30e96 0x115c1ef863d19fe 0x113c22883db07b2) (w 0xe2c077425f818e 0x1e3c2ef8b5e90db 0xf6c1758c6f183e 0x2dcc3a54a75818e)) (q (w 0xec427b852b14ea 0x31c1ee83db106a 0x58427d4a758ea6 0x31c1ee83db14ea) (w 0x2c562958cfc94eb 0x2c52539ca73066d 0x16643c74b15818e 0xf7c3368cbb0bbe))))) (q (q (q (q (w 0x29ca624c0c707b6 0x31243d884fb024e 0x29d43c283ab162a 0x1d4c06383dd07b6) (w 0x29cc12f88f094e7 0x19b45288d8c84bf 0x20d427f852b0a9e 0xf3c19b81270262)) (q (w 0x1cac38c898f1376 0x97c3d087970f3e 0x11441ed84570756 0x1d4c06383dd089e) (w 0x1e3c2ef8dae84bf 0xf6c1ef8cbb0cda 0x168c4db454f818e 0x153c3d887990c7a))) (q (q (w 0xf6c63282eb0e96 0x584430454f818e 0x2c542a783b1106a 0x1e1453988f10ea6) (w 0x146c698425f84be 0x1e9408a801a8a9f 0x64c3a8838b0722 0x24c0f4836505a2)) (q (w 0xbbc17587af0e96 0x308439083cb079e 0x31c227845108ae 0x15643c2854f1012) (w 0x13ec093814f02aa 0x34443a983dd07b6 0x115c228844f04be 0x13ea08ac7e5018e)))) (q (q (q (w 0x344408a83b11322 0xf6c22b875304be 0x31c1ee844f08a2 0xb3c2fe411589ca) (w 0x2f2212fc59d0b32 0x38043a8454f9376 0xf641ef86390f33 0x1ebe063824b0626)) (q (w 0x1342352c12d0d49 0x180421f8445012e 0x115c75183db07b2 0x1d2c063844f08a2) (w 0x18e43a847af8f5e 0x1ebe3d7851b0f63 0x1f9647880671a61 0xf641ef860114f9))) (q (q (w 0x218632880c7089e 0x26de1828a3712b5 0x1dc42b28499087d 0x26dc3c28e4b0d92) (w 0x146c07987951b1a 0x19c40484e3166e 0xf641ef88610ea2 0x45460283dd07b6)) (q (w 0x113c22884571d46 0x1ebe3d787a5018e 0x16cc3c78e230e95 0x1ebc06383d90b4a) (w 0x193c1428cd8936f 0xd5c1828633192a 0xf7c2c18f330f0a 0x1a2462e4a518e96)))))) (q (q (q (q (q (w 0xf7c28d8a510f1e 0x1e544cd89b707b6 0x1ebc1ec83dd166e 0x113c2288115180a) (w 0x97a528c0c708ae 0x11441ed83df0c02 0x1dac5574a73818e 0x1e3c1ff84370e86)) (q (w 0x29446c684ab14e6 0xf6459b879500ee 0x114408a8c0507ba 0x1ebc0638457089e) (w 0x26de4cd874b136e 0x1db477f4a519ad2 0x363438f875294e7 0x1e3c1b282d185a2))) (q (q (w 0x45460289b714e6 0x31c22b844f08a2 0xb443c74a758f5e 0x45460289b714e6) (w 0x31c22b844f08a2 0x149400d42d18f5e 0xd6c3c2813915a2 0x1e9453a879505a2)) (q (w 0x21843a88a730f1e 0x45460287af136e 0x31c22b844f08a2 0x6c52887988037) (w 0x31c1ec83df136e 0x113c08a8c050fca 0x6e063845708a2 0x4562a881df06ed)))) (q (q (q (w 0x2daa168c54d16d5 0x1b2440943778a92 0x33e453e47998e56 0x1b8c48182048fcb) (w 0x4b458286910db6 0x5d4024802b0272 0x1dc524825b02ee 0x2002015c2eb0b66)) (q (w 0x46c27148618c6a 0x52405083de9207 0x28631684f916d6 0x5460a381510edd) (w 0x26de040808d0edd 0xfac2248b9b0b01 0x25e454186530b8a 0x169c5c487230e4a))) (q (q (w 0x227c33b894b05d6 0x25e43294a518c7e 0x294449a4a758e46 0x384c5d483910822) (w 0x14742888519104e 0x194c3d38b8894a3 0x13aa58ac3910f4f 0x40c34581391b42)) (q (w 0x2e6e3d588b889d7 0x91603680650489 0x261644189851545 0x96a551c20d1171) (w 0x1dc6634b099612 0x1acc3488d909893 0x1afc06e8b0d0042 0x14dc6918b130e42))))) (q (q (q (q (w 0x37609888f71286 0x24d4359c41b1599 0x141c110867d1e0a 0x18fc3198973146e) (w 0x138c485857500ee 0x37448d84d31a96 0x2e6c401813111c2 0xc8c18d855b113e)) (q (w 0x37645c835711a2 0x4342aa8d3b0ea5 0x28dc2838bf51e0a 0x138c2ba863f0c66) (w 0x156c48d84d3042a 0x1f740ec81d0946f 0x15942af84ad0a56 0x3c14364819b0ee2))) (q (q (w 0x5d43278bf5192a 0x242c31980770a0e 0x227c1f5857509ba 0x16b4485419b8ab6) (w 0x125c1fc84131e62 0xf400a89350172 0x14ac30a86110ba2 0x135450985790ea6)) (q (w 0x66c271862d09ae 0x28dc10a8139113e 0xd5c468855b0cfa 0x2e631f831b0646) (w 0x27b20cdcf391215 0x1e342ef8ae505d6 0x24d43628cdd0c7e 0x227c03b8f3902ea)))) (q (q (q (w 0x242a0e8c6510272 0x1b9a0e8c1d11dde 0x169c17582551b92 0x2b9431f44978442) (w 0x74449a84971627 0x212451b80b90ca2 0xc6c19188d101ba 0x227c40181fb06ae)) (q (w 0x2a8c32288b91736 0x294421f40b9929e 0x18fc4a883eb0ad6 0x287c5c440dd9a9a) (w 0x16cc12d86ed0e4e 0x254433b894b05d6 0x242c03b8d4d0c7e 0x227c05c892901ba))) (q (q (w 0x7ec5cd88031546 0x2e2457240b9929e 0x227c31f80dd8c72 0x7ec18b89fb0e46) (w 0x200c41380fd0712 0x125e292896683a3 0x125c41341d183a2 0x7460e8894e946f)) (q (w 0x15e2528c3eb0f91 0x18e45724aa38ba2 0x29465288a229737 0xffc0a04cbb9216) (w 0xc5c06d85911786 0xe2453689508283 0xbac6b64cc78716 0x5040798cba99cf)))))))) (q (q (q (q (q (q (q (w 0x227c1108313062e 0x5041c48a6c8283 0xce418e8e0d0d26 0x27ec4b88773066a) (w 0x169c12a86e90dce 0x250c4a5867d05d6 0x50644f822102d6 0x62c066810b0859)) (q (w 0x18045cd431d83ba 0x5062ad8141085b 0x36d4349c5530371 0x2ccc7428c5d1e0a) (w 0x61e1f58571030e 0xd74742842d0bf9 0x1e344f68b9a885b 0x209c1c487610e4e))) (q (q (w 0x1f74174842d03ae 0xd7444f8187063a 0xfac4858cdd0bbe 0xbac2d98792830f) (w 0x238431c8ae5063b 0x21247358186885b 0x177c1f5890b085a 0x50449a8cdd199e)) (q (w 0xa6c15282a30c7e 0x7ec10b827b051e 0xd74468889f0626 0x6ec3b041418c8a) (w 0x1f741c48187895a 0x6ee0eb81dd104e 0x13b444084e71269 0x2b9214dc97112da)))) (q (q (q (w 0x159406e84ab0716 0x284c14d87210eca 0x3740dd862881bb 0x2dec23284d081bb) (w 0x39942248411140e 0x156c06e890b088a 0x18b4004835d11a2 0x138c269891b09aa)) (q (w 0x37644f863f0236 0x1c8429288e3104d 0x217431c897112a2 0x246c06e884911c2) (w 0xd401f84e309a6 0xd7446881410236 0x146c49440dd8c8a 0x7444b380dd0283))) (q (q (w 0x14dc35140dd929e 0x253c3b680dc8377 0x8a4762817483a3 0x262c31f429b80ca) (w 0x5640af8752885b 0xfc01d84e289cf 0x172c305462989a6 0x33a4275858b094e)) (q (w 0x25c44b6878d0672 0x11f417387210e4e 0x24d420386911c1a 0x3fc4a88ae51dfe) (w 0xc5c31c80f701fa 0xa0418988f71286 0x11f45cd42819006 0x8407b8ddb0d22))))) (q (q (q (q (w 0x1b1c391817102ea 0x1c1438689fb12e2 0x139c48d82818502 0x200c47b8943024e) (w 0x140c2aa8ba88673 0x101e2698a2f06f6 0x23dc4a181390501 0x333c29342819006)) (q (w 0x119423681250892 0x154c5d48f050a46 0x28bc20382690aaa 0xce4140891b0c8a) (w 0x10b431f831303f6 0x8244c288d103a2 0x253c05c80dd041e 0x2d1a104c0b9198e))) (q (q (w 0x27ec339872310b6 0xe2431c831712a2 0x200c07e81fb1252 0x246c3018a2e8503) (w 0x26ec6788e25024e 0xe2418b870d0d8e 0xa0442480fd03f6 0x82424b88271006)) (q (w 0x253c05c80dd03a2 0x37600284fc8173 0x14642888be91751 0x367c44f41d189a6) (w 0x242c3e085b50ae2 0x18d428d89508413 0x227c10787528503 0x82648585b50412)))) (q (q (q (w 0x16d444f820d0559 0x94474c43399216 0x144c290820d1752 0x18d431b89511172) (w 0xce605c863d0672 0x101e6628bef02e1 0x352c05c86371659 0x1d4c20b8406885b)) (q (w 0x24a431b88b90222 0x1b244dd842d03a2 0x2e419c87a10f3e 0x352c01d80f307d6) (w 0x242c77480b883a3 0x3cc106889f03a2 0xab605c8803055a 0x2e4156863713b9))) (q (q (w 0x101e14080b8855b 0x14c41e7886f13c5 0x209c1d48383071a 0x2d1c49a87c11092) (w 0x31cc0ee81e311a2 0x128c29587dd07a6 0x15942af8477095a 0x1e7c39587731376)) (q (w 0x62c19c87a10f2e 0x21f447b89431106 0x242c26984e3007e 0x24a405c81d1055a) (w 0x140c425442d880e 0xfe430f84fd0926 0x10d416b894b0932 0x2adc12d8b790872)))))) (q (q (q (q (q (w 0xce43d0879f0de2 0xf841bd81fb113e 0x138c01f887d0aee 0x744156890b09a6) (w 0x10b403084071252 0x24c68c87dc8873 0x134c27183e10872 0x24a40e882ad1216)) (q (w 0x101e2168061080e 0x13ec281848d1e09 0x101c3e0842d98e6 0x220c271803f10fa) (w 0xab40e884d30172 0x10b6269842c880f 0x18cc28386b31e09 0x27dc104842d01d2))) (q (q (w 0xfc26988830f82 0x124c27b42098aea 0x3dc45c44398b32 0x227c3a6820d0d16) (w 0x1dc03284a30a62 0x5d401085650abe 0x1e843cf86c91376 0x23dc4a1833917c6)) (q (w 0x2e40e882091216 0xfc2738849024e 0x200c15684d309c6 0x18d44a84477880e) (w 0x24a42398476892f 0x2e223bc0b90502 0x11dc78244eb8c6a 0x138c27589510a26)))) (q (q (q (w 0x227a23bc2ad09a6 0x10d430f807705fa 0x252c27e83f9091e 0x157c55784990a56) (w 0x1f742898f050aca 0x186a275c3e117b6 0x124c27e45758cf6 0x2fb42ae45cb891e)) (q (w 0x32dc06846a38862 0xbdc16a8d9b0156 0x17fc28a850304f6 0x252c2ba85cb1096) (w 0x13ac35184990956 0x2adc4dd8bdb0fba 0x18ec2ad83390f3e 0xdec20388031216))) (q (q (w 0x744104857707c2 0xfc23b842d0172 0x220c15684d309c6 0x744140892883a3) (w 0x1dc61341d18172 0x1b406c868a8413 0x1240ba428180ca 0x1dc59a404980ca)) (q (w 0x3a4462e42ad8a56 0x148c28a800e85ab 0x101e20d8abe8673 0x35e06881c701ad) (w 0x110a0e3c4d718d1 0x11de265841900fe 0x74448d8067092d 0x11741f240b98172))))) (q (q (q (q (w 0xf962a481b883a3 0x240a22ec5531e09 0x18b42be449787da 0x632275c3eb1446) (w 0x15c4279457586ba 0x15de17188ce89e7 0x20ba351c14909f5 0x3bfc45446e982b2)) (q (w 0x1ba4517484b882a 0xeac647852b0a7a 0x2dcc3d288b91142 0x3bfc2ef88a91b3e) (w 0x22b466e85711de6 0x16bc2d28885116a 0x3a374c4ab0b66 0x3c242dcbfb081e))) (q (q (w 0x39044dc87a51522 0x3b742b88e9f1b3e 0x119470340f19d36 0x215a42ec503090e) (w 0x43c2b3850308da 0x10e242bc9a3199e 0x140c2168e0709ea 0x367c3d2885707e2)) (q (w 0x15c442884d30c7e 0xbac4d344f59de6 0x22061d58d5890af 0x22da471c0750e39) (w 0x14740c249858a36 0x61631f86730c8a 0x381a4c5ca7514c1 0x27762a689b98a32)))) (q (q (q (w 0x27de0a981490f49 0x135c16a805b0f49 0x288c4a04a6d8c5a 0x33742b88a6d05aa) (w 0x61445588f513ee 0x250651688f58eda 0x381c21183f31441 0x135416a803d091e)) (q (w 0x6044a0862d09a6 0x614455864505c6 0xfce47a80090eda 0x228247ac14f105d) (w 0x1c842cf8c210686 0xec463f83cf0bbe 0x28141a84941824e 0x163c2c6821907f2))) (q (q (w 0xec44e783ce8b1f 0x2f1c3e249cf85d6 0x215c74083f90932 0x22a43d785350906) (w 0x49c0b0815d02ae 0x13ea0aec5a7114e 0x1484517855310b6 0x44732448389a6)) (q (w 0xec5f3812500c2 0x1494241858103f6 0x288c0ae80f30cba 0x18fc6a6862d1156) (w 0xbac2d383eb1a7e 0x22dc42888b311ba 0x1fa444288a71172 0x120a0aec8ad06ce))))))) (q (q (q (q (w 0x5741a088a902c2 0x320c3f488b910a2 0x57645b88a706ce 0x22a4455894117bd) (w 0x22dc77f8d4d1096 0x273a1a0c8a71172 0x574417834111ba 0x22dc64188b305d6)) (q (w 0x22a20aec8851172 0x14ac29a882f0d06 0xbac2d38b1b18fe 0x22ac1d588b311ba) (w 0x320c4568221030a 0x28c444288b9116e 0x1c821a0c15d02d6 0x14d42e044839832))) (q (q (w 0x22ac0b58a310756 0x22cc17588b9030a 0xfca2e0c8b71906 0x17044548bdf02f6) (w 0x2214453815d0682 0x5ee62c8e7a82bb 0x5ea0aec15d0c89 0x216c222417b89a6)) (q (w 0x1f1404b83eb0a26 0x4c461087211ce6 0x1fa41d5817b105e 0x320c290876d1166) (w 0x228445c88b710a2 0x25e453815d16e6 0x1fa20bdcd4d116d 0x22e479283419a3e)))) (q (q (w 0x29cc4568b731142 0x57445b80971152 0xd021f9c17b1156 0xd06125863b1356) (w 0x237440f85890fd1 0x29cc0bd88ab07e6 0x2dcc45080971152 0x22e445b88a702ba)) (q (w 0x22e438f8a6a812f 0x361a0aec097116e 0xeac45985b305d6 0x5ac2ef86711462) (w 0x22b477f8cdd0c7e 0x14d404b888502ba 0x57632288b71172 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,53332152868895),(2,8228180212511533465736),(3,51509329287318229683830175380585627652),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496881),(16,153933305790469),(18,99143871166977702927867974),(20,1315075283132653581),(21,49187115198536189462117949517523656729),(24,515044718533180521813973803150),(28,98967322140813),(30,1121527164602957921),(35,10330352335408188260359),(36,1261048030455603207),(38,4219236426774196512525347661684876),(47,59848063818106017361830023),(51,16979533911),(60,129757540163717),(75,1121495271583842356),(80,124809469681817),(81,76169374120719644240347284),(82,59243416400319521383055493),(89,4422080338314117699579800034803847),(90,596749970605233053198351302801),(92,1351806),(93,77682782190781888294625436),(97,13023761630398553096200),(98,76473081297118850762317849),(99,1335409),(105,1002816059322052934992117514246),(107,67405289081771194986889352),(110,64987400661665223802011784),(113,77682782190751096734187673),(115,1035949974515990728),(118,13960290502),(119,34088887443478),(120,626470203360584571033815425076),(129,1033125766064871882756),(134,968373436358566035),(137,492749102924242514252317917318),(138,8301967165713808564359),(160,16979574880),(161,212945636025492529259076435972),(168,7896030706402270937174),(174,75262273855550115193479220),(179,7895918115861831000198),(183,1400633229484130312),(185,4503227301542266204636248473313425),(194,136904298405940),(195,436889300056219665),(205,60450940024156627608608793),(206,68009604521225754697244822),(210,1040442027995627655),(212,127008022798471),(215,15975150599754777567237),(217,175926021529617),(219,8191210140077953040526),(220,122060489285782),(221,34155954870289455863029782),(222,1335320),(225,711652309847171095),(226,10551960975468025602070),(227,13154820243),(229,8191075032088595030158),(232,178126320082948),(242,725163659088871452),(246,421967749017621098016838501415330152333316),(247,548888),(248,138554573168781),(250,175929444237329),(251,138550814466100),(252,1116972980930379901),(257,3468379728163981434902),(258,1315079681447600132),(260,732891939128613175295111102489),(267,810742502202318980),(269,4685981958111276490793),(271,6198813155830516449320),(277,10846928735012546469894),(278,10847144907794660253702),(279,10847144912193109417990),(287,1040455772629491847),(289,819750800968704134),(290,68623504908037006635269986841375481865),(291,1035923583082487942),(292,1035942826683719814),(294,279803768539683866969412804633),(296,132505581248713),(303,1080990919330218182),(304,4685968447312595968073),(306,76170591758966841065111705),(315,14906410433264648798261),(316,311992928758686608703401328670),(318,22065110055972998865985561),(320,14647376863807211249673),(321,1720444884026351671),(323,53332622671920),(325,176473294159880),(326,102266259734690),(333,3800358072195213344775),(336,38387564223371075929227312),(339,105011884073054),(342,7647000798266015343767633581645849),(346,544992731194359816),(349,170427993677839),(351,756688860037414952),(354,128452426897000134244352014),(356,860289795288826018),(360,1013428127752904839),(362,8523413684433464918167),(369,16711606425),(370,175925887344657),(377,12618509805649872535639),(380,812120101642940573180854870041),(383,1540287703248461831),(385,127007955943587),(392,837769598330101906),(394,130870057134768111030018056),(396,270242367599198216),(398,4169459609948582821929),(402,1139511872942579848),(408,2292169806060729590862042806558728),(409,279253416688271382),(412,13825712261),(414,13577312602189103489072),(416,41375974060291678047711960855027834932),(418,569514685130579030131716055190),(419,1121500773102297223),(443,1013430327111729287),(445,14094540948),(446,124258908332187),(448,122106193763037307189305397),(451,1441321209106374676),(457,307041168527758110209454997532),(465,262463237929012188374643032068),(470,175930383753245),(473,4685981958111477760031),(476,14093884489946221633567),(477,1139537711398125655),(479,277330607474187983474303238160),(481,11602063196714858899717746501376146798093822967849),(483,31434764813871285134458897),(489,122060220588185),(491,1540300898059345987),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(498,123709756727446),(510,108210962388052655999623236),(514,262474421489161483201370275844),(515,1040455223410835663),(516,12027664488512367419398),(517,594257162724064806676216750104),(518,12027736550504854511622),(529,963883583378350214),(530,1035941177416278150),(531,1035945575865442438),(533,124826276857169123924959305),(534,8523364144286465704068),(540,8523413693781193121990),(549,15053020595190753755202),(551,923326993851793540),(552,932334193106534532),(554,572019281996030039),(555,986377388634980484),(556,911223011752229737491532685329),(558,1004420928229646495),(561,824258248953725061),(568,99517144965267),(571,8892371085555999580295),(572,1612345848116158543),(573,106397573658627413702680644),(574,14906410425567597264951),(575,38387564205347329960124464),(577,176480139853879),(587,115462211051653),(590,4685909891719534927897),(599,37480722275684918933962796),(601,2271892347914856037619194541916176),(611,9150598490336890331256),(627,968361341193584766),(628,7748727289405614060789395989651518),(629,13490225300),(632,423386198426705951),(633,136905171460222),(634,75264155671193646422892596),(642,9298167931629485654164),(646,14093884491596093415511),(647,999917328669024391),(659,1035946125218201747),(669,1585320400517718047),(674,2150173131189928875084353894891550),(675,2555846082063747991168796903096350),(677,9150598493085333971064),(679,235852828254225),(688,75262458255437407633965085),(698,9187302795410364612756),(699,1135044005563695158),(703,55616491349509745386070151),(711,886430054901723552358106726503),(714,11807051193453369606185),(731,210015244632123),(734,152458630924802334858062705820768063848457),(735,1819524075560099884),(737,2693494877130267500564),(740,309519165997544756919495245870),(741,131406069620886),(742,6789217068524472606781),(746,8855265905133464199280),(748,6641535013599545688116),(749,8744680027829260558468),(750,1135039063399170220),(753,111225344837137533896097839),(755,14906410433264178659369),(758,945896811412502722554310017087),(759,55616491349508640773226512),(760,110628150043578852197384247),(763,7379517332449589927959),(765,131957436235982),(766,131957436039342),(767,131407076245678),(769,23624147041),(770,140754199961753),(771,111229698309275175898185797),(775,572010482547023901),(786,1396172513025007638),(788,14429757573),(789,1261030437598470149),(807,138555311210682),(811,2576128490155799620174094440710188),(812,1261037035473543173),(823,210015244632119),(826,1116992223658836031),(834,1261048030589820950),(835,1769950938648330244),(836,16711606453),(837,1787965337157812228),(838,15168282820),(839,1751958533056086060),(840,1823994134176776196),(841,120410952949910),(842,1012731970867714610003559235590),(843,7748447747163028619411),(844,163286000001062),(845,58492522465415955934092620724577951773),(846,31435871731111196889497625),(847,15167946885),(848,11843318661460032880688),(849,968389381894381715),(850,14456814951072598404406563834676953092),(851,188022998622275),(852,138553499181212),(854,3547409),(855,66527433310268),(856,3252501),(857,132506655056079),(858,968389381894381703),(859,118211594076255),(860,13909313446075121041416),(861,8191250673024489439367),(862,1261030437329993745),(865,138550679355445),(867,3514649),(868,3547417),(869,3350811),(871,31435023117833409453539336),(873,3514653),(874,3547421),(875,139104395796628),(876,3547423),(878,3252517),(882,3350823),(884,626452067148604240308285808692),(885,270242367599198228),(886,3481897),(888,3547433),(889,1769972931565568044),(890,14352044320389790793794),(891,1783483730447679532),(892,14499618272979467206722),(893,1819512527466643500),(894,1842030525603495980),(895,14942340130748496445506),(897,1012738319093439244299231444996),(899,77682782190751096599945312),(900,3449141),(903,3547445),(904,1933475),(905,113260906021007),(908,3547447),(909,127008492937417),(910,3837202016899514548232),(911,4685981958111478079561),(917,3547457),(918,3187015),(920,3252549),(921,3318085),(923,3252551),(924,14462706768234515324934),(925,13909313428480787251208),(926,10330568524685056909337),(928,3449161),(929,3481929),(930,72845455256526777146785932),(932,7181353014),(933,756685010740740136),(934,14610298737421724516418),(935,900800198816596040),(936,1134987379439861884),(937,80273342496894),(938,100615985537171),(939,62870636653085369849487502),(940,3449175),(941,14130714927699797540944),(942,69825498636310),(944,175925887311889),(945,1080944183911415920),(947,6490650879657268016648745268994077),(948,1646755),(950,16711491737),(951,963850593599782998),(953,3383655),(954,14130701413602044862537),(955,3481959),(956,1017921280006226052),(958,37480722203628425615786028),(959,572025878662783007),(962,819735405523927094),(966,3481969),(967,1035908187637710950),(968,68009715161141307633746065),(969,34156213156237182746738736),(970,684627416702812184),(972,71946757446607021893549752472572182534),(973,9298289543114351247546),(977,1008886589873487968),(978,810728206269186100),(979,563012083076530217),(980,2213847999418284015624),(981,16711590041),(982,4685981960310971154480),(984,1134987379439861813),(986,34155991511547983381561352),(989,725163654659670032),(991,170982581846071),(992,1035937873914699881),(996,950367285595668612),(997,138548934582325),(998,13758783636),(1002,13577884560991651110985),(1009,9150490359409638965264),(1010,1135039062661013700),(1014,74960817064825511073480744),(1015,132506252288136),(1021,66527433597008),(1027,118210788761747),(1028,1117012568181407864),(1033,435607954930828453738943761955108021256198),(1044,14942159953224739758086),(1050,711649014467035166),(1056,175924880678941),(1063,1035937876733272169),(1065,89464348038143194538647559),(1068,9150409303414520447096),(1069,8043748802220925706402),(1070,122609573724212),(1071,1265559328744988697),(1072,138548666638360),(1073,1540278906014343187),(1075,12618036865012607426579),(1077,1396149423549374502),(1078,562984041973194774),(1079,13208337187765825708079),(1080,9334867719357222166601),(1081,210560637919254),(1082,89464680084040120937947153),(1084,1540282755445891091),(1086,968358042658701438),(1088,4685981958108994789424),(1093,69824827285535),(1099,175930383654953),(1106,76171218795127014591529108),(1112,100066832932904),(1117,1396163716931960851),(1118,101167217844371),(1124,7261558255355645797758816974585919),(1130,1860056470931300377),(1132,8486403092793753395252),(1134,8855473082259450224692),(1136,12214329375),(1137,31434764813864688064708625),(1138,99135754491495030840434713),(1139,828761849185247365),(1140,981897982156013608),(1142,98966516506685),(1144,1116972980930379896),(1146,7932910683750807273502),(1148,1720444882952609847),(1153,115461875507333),(1161,15089733919008555704326),(1168,15089828501747556081668),(1174,572008833883758614),(1180,139102047010951),(1182,732948758678933967724783665156),(1186,7674750865952830988453),(1193,175925887426591),(1194,11990775497364351410180),(1195,8486403092796035375156),(1196,139104864895004),(1197,140754199961781),(1198,562984041973194790),(1199,2892057),(1200,436900842579329032),(1201,855785096552554646),(1202,9482761497890326970464),(1203,16912465973),(1204,3468379737509561810952),(1205,31133418915280303409061913),(1206,3383639),(1207,2810185),(1208,3383607),(1209,2287643984011888607240),(1210,279253415144636436),(1211,1720444883153903647),(1212,3416445),(1213,69825498415135),(1214,131401304367238),(1215,130857387319462),(1216,1720444884228038718),(1217,13490135187),(1218,123707138736180),(1219,3468379729265103708185),(1220,31435023117833409453522952),(1221,563009331076136989),(1222,138549739823144),(1223,3383679),(1224,689133764974657566),(1225,16980230172),(1226,115462211281029),(1227,62870046294216368882516103),(1228,1067452076055724084),(1229,16711590057),(1230,6789217058628868120709),(1231,3416349),(1232,257509664014224383754369138696),(1233,14430011540),(1234,1135039062660972677),(1235,34156213156237184156172336),(1236,210562987049040),(1237,833250051756556328),(1238,111225640025578959729721392),(1239,6789226075723727536263),(1240,139104396001476),(1241,968389374981496855),(1242,963862685744357416),(1243,7895967656007152246870),(1244,1013429776751689780),(1245,3514721),(1246,53331683147824),(1247,176478126587984),(1248,314468810091802611547632033836),(1249,1062275868309898563590751469634),(1250,170434436251703),(1251,1013428127752511638),(1252,137454121574547),(1253,999917328266420359),(1254,210015244501047),(1256,2629943),(1257,69822679744550),(1258,84122639171612),(1259,9334863232799689334808),(1260,202868419051582),(1261,34156213174255431560249392),(1262,8302039255747399155764),(1263,207263780757535),(1264,1855545175393943625),(1265,262470492037476332793191841836),(1266,7932928714643804070023),(1267,846777897163399315),(1268,103366442524819),(1269,896315842521899142),(1270,111225344864155832655675433),(1271,5866771764703841648776),(1272,262463237855234218180017823750),(1273,6198831172421740118044),(1274,436900846270660656),(1275,7932910683750807928884),(1276,105015844151461),(1277,3416373),(1278,968389382095683719),(1279,8486403077402872586264),(1280,101167217918085),(1281,4685896380920115945497),(1283,1085487370991116421),(1284,66527433293872),(1285,945851176566060885467527635054),(1286,15100526620),(1287,1445725306958438462),(1288,227055460081686),(1289,53332622893078),(1290,175930383663135),(1291,193520556679241),(1292,20871364668),(1293,1860056471602651206),(1294,227052842434582),(1295,123703514865725),(1297,14094508180),(1298,210015244443679),(1299,1441269534274584631),(1300,193520556646417),(1301,9187334333254019047577),(1303,14899929238),(1304,1121498015665127448),(1305,138548666081304),(1306,247718872306884616),(1307,8456151068),(1308,4685720713594532995080),(1309,163279154610184),(1310,210021687222327),(1311,170432825581606),(1312,194065480204308),(1313,4169401049956065902600),(1314,69823015346214),(1315,10921215642752396894246),(1316,89464347903039054343880729),(1317,2629929),(1318,235852828254281),(1319,15168250020),(1320,905322492423471236),(1321,100617461989529),(1322,1017933926738911410),(1323,89464679944432381115809817),(1324,27649646686),(1325,23019135070),(1326,53332622893126),(1327,69825498636358),(1328,175930249445405),(1329,175930383761439),(1330,1720444884228038750),(1331,8855337975369738035254),(1332,4685981958111276752969),(1335,3837359660480806305800),(1336,31435650401713008532832264),(1337,9335174024609922359383),(1338,176480005750844),(1339,210560637919270),(1340,572008833883758630),(1341,2150190453584585897409895756611588),(1342,1135039062660972740),(1343,76171182140342292813521032),(1344,1139514621721690274),(1345,3449129),(1346,10957874945921974403120),(1347,122060220801231),(1348,828762948898160788),(1349,1540300898059345990),(1350,139103389196489),(1351,175930383720496),(1353,194072325898302),(1354,64987511328579827870072894),(1355,69825498578975),(1356,67102098387169056237207694),(1357,84631596599101415626055688),(1358,139102046715944),(1359,3514711),(1360,3800421130838347161622),(1361,132506319429828),(1362,69825297047590),(1363,1139534965237235890),(1364,314470926191642825358326612016),(1365,23689936956),(1366,53332622688316),(1367,193521630584905),(1368,9445818456959444705440),(1369,136905372737720),(1370,141304157569121),(1371,3514697),(1372,257515709381291302889053274120),(1373,34155733401264832295256072),(1374,15503769766),(1376,15237582618668124790857),(1377,932355636938735751),(1378,123709488029855),(1379,4503148070054836992469201363058833),(1380,1261030437330010129),(1381,279807093712985176152765308945),(1382,132506654990534),(1383,14899929286),(1384,31133049917337438513209366),(1385,9297875169613139968124),(1386,14430027926),(1387,99136086609449551411879961),(1388,1121496924677243028),(1389,3837359660480806289416),(1390,7932928714642126086279),(1391,114362699776135),(1392,139100435169308),(1393,4169450606599229538352),(1394,1157562001888608368),(1395,69521167673658756234920070),(1396,828761849185280148),(1397,9150553435095270719608),(1398,180871340654600),(1399,60150848751903525773131908),(1400,131957435981998),(1401,900799097895395409),(1402,1121499673590669476),(1403,756683907134595081),(1404,8892366584155731239077),(1405,18858385488),(1406,436893145997934600),(1407,1121500773102297238),(1408,139103388934308),(1409,314470321470415540720478142508),(1410,1751936540138848260),(1411,4685909874125201203225),(1412,31433842382078812268707848),(1413,130857387352239),(1414,1261038134985170951),(1415,3449113),(1416,2629913),(1417,136897654390896),(1418,563012083076374557),(1419,6789217058628868055173),(1420,8781690634856698331304),(1422,15237582615368918556697),(1423,1135024764445753439),(1424,828750302635278469),(1425,115458654150789),(1426,846777897163571353),(1427,4464580488032411901977),(1428,1612398074985766950),(1429,846777897163235461),(1431,1035937873579024425),(1432,824258248484053145),(1433,127008760733831),(1434,7647018130941633363885791708913672),(1435,115461875736729),(1436,16778936483),(1437,1022418282630906004),(1438,118210654806169),(1439,1067447680156934276),(1440,1463706163987136516),(1441,1080943083862237225),(1442,1139543211507302604),(1444,1135011021691650204),(1445,828761849185075333),(1446,828762948898250902),(1447,1445725306757038142),(1448,1040445876621869191),(1449,111225861386506744800010288),(1450,131951059410985),(1451,69824827088918),(1452,8855121781692070961176),(1453,117658348167263),(1454,132506319429833),(1455,15973802182),(1456,9187302795410767290516),(1457,7342659925882862485639),(1458,1135007172124975158),(1459,1135033560404377661),(1460,1135017067729715261),(1461,122060220809351),(1462,69824827228191),(1463,15503753380),(1464,1080973869852729385),(1465,16711606441),(1466,118211593429015),(1467,846777897163571333),(1468,99136086640987943144554504),(1469,981899631221940350),(1470,14647012062339038109700),(1471,1720444883154198590),(1472,123314603042287727034376258),(1473,138003139313814),(1474,6678405983749633261592),(1475,193520556793887),(1476,175929444237353),(1477,1657386792460812336),(1478,138553498476640),(1479,100617462030484),(1480,7932901679850289528979),(1481,25703489630),(1482,1396149973036507155),(1483,13490364563),(1484,193522570109019),(1485,1157562001888510005),(1486,38387195238940657974698025),(1487,14093884489946423025695),(1488,66525352976425),(1489,7674777890300112208007),(1490,9150589481488032718968),(1491,138552827387990),(1493,1720497661725778023),(1494,1396185707164459033),(1495,122060489285767),(1496,227057674731582),(1497,968389382095757447),(1498,968387732626989206),(1499,9150553421901131186296),(1500,210015244132399),(1501,136353803845685),(1502,77380144848943670346965168),(1503,14899929111),(1504,9298127387684947132540),(1505,1612345848115683335),(1506,13209454081026391023695),(1508,193521630584849),(1509,210015244607582),(1510,114362699792520),(1511,130857387614409),(1512,1062973768954347661),(1513,15237582624166085664855),(1514,175930384293947),(1515,19949194611138482535448580),(1516,108312969494662),(1517,99135754568056224505602065),(1518,10920940888539839766533),(1519,127008023060630),(1520,9297974246605583335548),(1521,544992731194376212),(1522,4464580466589988847624),(1524,1013428127752904905),(1525,7932955736241568268447),(1528,1720444883154100286),(1529,1396146123605008409),(1530,9298167939327006572692),(1531,72845418376549429549342860),(1532,1085491218744918212),(1534,277332120402588641210264829996),(1535,194065480204296),(1536,1819512527466668073),(1537,1085494518957400239),(1538,981902380337037398),(1539,238052791263291),(1540,176480139853886),(1541,1116978477884440637),(1542,591805162583386717836973244550),(1543,968389382095954055),(1544,25703202876),(1545,886432171444096440866301599782),(1546,69825297104956),(1547,279256163923705876),(1549,279256163923689480),(1550,1589840494832894014),(1551,572017632124321840),(1552,227057674412054),(1553,1441220607819104301),(1554,139104865599608),(1556,1071983719068778662),(1557,139104396042404),(1558,9150670547930928717944),(1559,1400689309610598431),(1560,1589810803387867158),(1561,69825498693694),(1562,12101951378659562012680),(1563,4685981958111478136912),(1564,170432825581590),(1565,3837386676580274069542),(1566,122408425186410819356295234),(1567,119688342092277903713206338),(1568,572013783833567279),(1569,38387232159432809294143496),(1570,31433842382079911780335624),(1571,14093884491595690663998),(1572,29319919473868719998050326),(1573,7932987261437885997188),(1574,154487894032464),(1575,3579091732646768836616),(1576,8523395679381877997718),(1577,1040449725516660871),(1578,10330568524684251570193),(1579,118210990350469),(1581,28991823952),(1582,8523413684433464918150),(1583,572010484828921878),(1584,114362699792517),(1585,69822679744534),(1586,69825297104944),(1587,3800308532600855928854),(1589,31435871618512959398289416),(1590,247724370334834710),(1591,572019281995743280),(1592,16913490106),(1593,8523395679379461947524),(1594,69826371133534),(1595,572019281996030046),(1596,139104932995256),(1597,1135044011402985656),(1598,572017632124207135),(1599,572017632325533727),(1600,4612154417530397818888),(1601,16980582641),(1602,7895918079571503816727),(1603,131957436063918),(1604,170427993546777),(1605,170431214968879),(1606,421967749342159459622661945971799740268548),(1607,4685968444013859700798),(1608,7674638256168252850309),(1609,76169742915970285777748092),(1610,138555311210687),(1611,3088737),(1612,1585320401457192977),(1613,828762947890700311),(1614,1035950524204638342),(1615,7416419879479216906373),(1616,6198822165229935296552),(1617,846777897163423897),(1618,8818579612809165349060),(1619,139099495530524),(1620,999917328870596761),(1621,544997683829129289),(1622,69823015346198),(1623,1062973768954380456),(1624,63778253305456582278062212),(1625,8486470657789723353222),(1626,8486470663288422318214),(1627,122060220211335),(1628,828749752879423623),(1630,4169459613798484279344),(1631,11437553330685045162015),(1632,828750302635262087),(1633,882806694182461588),(1636,132506319233197),(1637,1080973873006977129),(1638,15839584420),(1639,15839584452),(1640,4169292956418183430161),(1641,815243901531111464),(1642,127006882062471),(1643,4685981958661636341798),(1644,69520245219352135872135336),(1645,402924898390401051614844615763555439157284),(1646,136905171460193),(1647,1544804498760589406),(1648,4685968447862754230310),(1649,118210789040263),(1650,53332421566486),(1651,10920981455021548027940),(1652,1540278906014588953),(1653,137454457340082),(1654,13577312605488242360361),(1655,7268863942938726662278),(1657,118211594215559),(1658,8523395679382683246727),(1659,101167217672325),(1661,1396149973036703791),(1662,8191322731717166416004),(1663,206716307120201),(1664,846776247694557317),(1665,1085494518957596873),(1666,8191322758109539254407),(1667,16712081633),(1668,118211594543254),(1669,846776247090618516),(1670,1040445877025054916),(1671,123709488226502),(1672,981897982155882520),(1673,25300836446),(1674,66527433597022),(1675,140754199945369),(1677,1013429776953188487),(1678,1080990362527146057),(1679,4685936918815998140441),(1680,7416419872881677353108),(1682,1040449724913057928),(1683,13872609142651317329993),(1684,1720444884228038711),(1685,1121496374854353048),(1686,999917328669073543),(1687,15503794340),(1689,15839338660),(1690,139104327958556),(1691,572019278774345750),(1692,175925551824927),(1693,14899929223),(1694,139104396001444),(1695,139104932872393),(1696,4685981958109129048105),(1697,9335133426783810166805),(1698,1540300898059345942),(1699,1720444883154165815),(1700,14093884491596093464663),(1701,14430052500),(1702,16980582625),(1705,13577312605488242302993),(1706,1135039063399170237),(1707,1945624865596563518),(1708,4685981958109129048112),(1709,127007083225174),(1710,1720444884026613847),(1711,1139528365549494324),(1712,4169432588350818664456),(1713,193522570108959),(1714,572010484828921881),(1715,1035941177416278159),(1717,100617462030469),(1719,1040401339421220919),(1720,193520556793943),(1721,950360688592978068),(1722,1013429776952729733),(1723,1261055726500126728),(1725,252559716987521837668862312452),(1727,123160269275294),(1728,963860487056572488),(1729,9298059812248247607377),(1730,1085498366040055973),(1732,111225344864159682557190192),(1733,14093884489946423287870),(1734,1008926177124515936),(1736,14906410421715883859997),(1737,28253823080),(1738,122060220588179),(1739,945868635180155013),(1743,1040455773166313607),(1744,119687567288493311217205314),(1745,13503521126143398363185),(1746,100617461899397),(1747,170978085101599),(1748,32989040074774),(1749,139104864895072),(1750,1071983720074371111),(1752,1040455772025577607),(1755,1697926886091186270),(1756,130857387704455),(1757,1720444883556900943),(1759,1396172513494884393),(1761,4685864846374794895368),(1762,89464347903039054343864345),(1763,12618144960200965808201),(1765,4686017987458655248425),(1766,130857387704391),(1767,616566079173800146065191190732),(1768,262463237744567271133242507268),(1770,1540282755446136851),(1772,10920940892388331790341),(1774,193521630584909),(1775,572004985123242009),(1776,9297992278594801811480),(1777,1842030525804879918),(1778,1860043277261791305),(1779,1445712111543705673),(1780,815244451555475517),(1781,1387137825308483604),(1782,936859236700463249),(1783,139104395755684),(1784,31434764813864688064708633),(1785,1396185710385881129),(1786,6789163015433339699345),(1787,309517049676330112222436499502),(1788,9297870650066969813079),(1789,108202919607636518030991401),(1790,76167972019532010070442038),(1791,1396163717401862163),(1793,9334935305787561263156),(1794,6004063715513162776193889242218504),(1795,981897982156111924),(1796,7010591510957722427527),(1798,1819512527802261548),(1799,981897982156128310),(1800,1135026966690889852),(1802,1035947774888738918),(1803,828750302635261975),(1806,1819512527668027438),(1807,756690507694317608),(1808,828762948898046100),(1811,103366375415977),(1812,860288145685758111),(1815,8264965591174996852832),(1816,8523224517304988532871),(1819,8301863596116719902868),(1820,1080990919329956006),(1821,623994324093648022934819766405),(1822,76171181955672715442585733),(1824,139103388934313),(1825,9150301217023463555192),(1826,1085494518957334694),(1829,1261055728110739476),(1830,139101643276316),(1831,67102098400679855119319182),(1833,9297920205609078169724),(1834,9298240001318218727588),(1835,127008760971375),(1836,4169428084752130891798),(1837,53332152672281),(1839,4685909891716514758676),(1841,132504910110884),(1842,8486466154740724072582),(1847,9297983259302731743356),(1850,508960090515554321),(1851,14906410433264648798268),(1852,14093884491596093440031),(1853,139102046814260),(1854,1116958684795887703),(1855,99135754568056224639754248),(1857,1080990367828746281),(1858,72241841050081336164081814),(1859,8892168410377017901201),(1860,15502729255),(1861,1004415980292964404),(1863,124258304303237),(1874,810742502202318983),(1875,1062973768954421416),(1876,549700692145365843807275499662),(1878,9187302795410767290504),(1879,31433842382078812268691473),(1880,500916249433740749382464885348342799106089),(1881,75262347457872778935148598),(1882,1261055727171215367),(1883,911162256478245234053829091376),(1884,436900846270644272),(1885,111225861422538290866479152),(1887,1080990361453142057),(1888,1261048029516038161),(1889,111225344864159680141066285),(1891,207265525932105),(1893,127254679916888010556358663),(1894,1842034377115516977),(1895,8486511172590022500448),(1901,124830114095222515898785879),(1902,8855473082259047522356),(1904,1080990367828877417),(1905,139098421690392),(1906,423386195406520339),(1908,544975689837912084),(1912,2292174757820739162940198124306436),(1913,15503532165),(1914,1819512527667970077),(1915,12101960436988187844616),(1916,139103254085660),(1917,1860056471602651158),(1919,1139537711398584407),(1920,10920940906132227260433),(1921,1139494272702521368),(1922,14631420101),(1923,16979329052),(1924,66528037576777),(1926,423386198627786759),(1927,4169401061504159547433),(1928,137454457413810),(1929,71939609054679745840750600),(1930,12618144956902162227225),(1931,207266465112086),(1932,92368641335345),(1933,131952670801969),(1934,1116972980930379829),(1935,1139533857469997109),(1936,9150485859658302169097),(1937,238710573406298120),(1939,3800421132487614603286),(1940,77380144848951916751347888),(1944,31435871731111196889522201),(1946,6641530511650326749316),(1947,65894242622850078675615876),(1948,3800421132487614603289),(1950,544975691247484969),(1951,4219253766397522424581977686638737),(1953,66528037273641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29cc45083411159 0x22dc322815d06b6 0x1e643b8415d9172 0x2abc40682df00ca) (w 0x22842928c630d9e 0x20bc09383f902c2 0x14ac29e8a2f09ee 0x22dc45788a3191e)) (q (w 0x57445484d31172 0x28ba0bdc0970956 0xd06295853d11ea 0x23740bd876d0fd1) (w 0x22cc2d285831172 0xfce45b80971906 0xd6c0b08e0915cd 0xeac1d888a1105e))) (q (q (w 0x22e426983f3073e 0x57445480970852 0x2fdc2ff43f38b06 0x12b457d8ec08b13) (w 0x1642aa81648b83 0x342427b859f100e 0x22dc4d18e7b0836 0x2dfc34d416589a6)) (q (w 0x1d0c395898f0ed6 0xfe421887470e7e 0x17940b283e1152a 0x22841d5817b0bbe) (w 0x5ac26986e916e6 0x22b445c88af1146 0x57445488b707e6 0x1fa440680970956)))) (q (q (q (w 0xe4a0b2c8b30eda 0xf2c43582e705be 0x5ee3958719079e 0x8409384f518e5) (w 0x12416f8d7b003a 0x1b240bd83cf172a 0x228c428872b0e32 0x1fa41258097115e)) (q (w 0x5940d588b30eda 0x22841d5815d1152 0x22e41f988ad16e6 0x57c0ac8cfc82cb) (w 0x59462d417b98e6 0x320c04b88b30956 0xfe43674165916e 0x134c51784f7024e))) (q (q (w 0x31245ba8a7087e7 0x12ac1f9c3f30a56 0x25c03b88b30b66 0x22a40b2888509a6) (w 0x24092409782ba 0x22dc641809682cb 0x20bc4708c32812f 0x1fa41a0814f02aa)) (q (w 0x22e40ae88a9012e 0xd061108a44812f 0x134c04b8d091cf5 0x25e0ae88a9116e) (w 0x22aa0aec3ab1141 0x15ea04bc097130a 0x10747148cfd0426 0x13f40ce8e070c5a))))) (q (q (q (q (w 0x147c1f2821389f2 0x203450a882f02c2 0x1edc6ca872b14c2 0xa8453288a10b8a) (w 0x169c04b88510436 0xa8644282eb115a 0x58428f85010425 0x17142e385451b2a)) (q (w 0x37cc304833d1142 0x228c42887b30f1a 0x139404b855b115e 0x22b42d3860111ba) (w 0x20bc150888505d6 0x13f428f819c8427 0xe7c1d588a102c2 0x1edc38c82128543))) (q (q (w 0x20bc45682a11302 0x1dcc0b0858e8427 0x356439088a1073e 0x20344768a611102) (w 0x237404b882f0426 0xbac45685a70c02 0xec46374213910a 0x221445682eb0426)) (q (w 0xa8631a88b68427 0x313219ec1611141 0x37ea27acac90962 0x155422e450187f2) (w 0x147e29a8a0288bb 0x3a2a2a2cd5f0541 0x16045b58d090ba2 0x42c4fb82170f4a)))) (q (q (q (w 0x163e26984e30236 0x39427c850b0c65 0x3a431940e581c2 0x3942718507085a) (w 0x333a072c57109a6 0x10b678280e98ba2 0x1e9407286b31c0e 0x22144598d9f1de6)) (q (w 0x255c2da85af0ae2 0x10fa341c851114e 0x1ba638d841510ba 0xa8239fca410ac9) (w 0x3b7412887999cf6 0x1a0e34183eb0dd2 0x26e23d7ce030541 0x134c20387b38a22))) (q (q (w 0x2e00580e4903f 0x18cc2fe82850621 0x108428585a119c6 0x142e2698cf316d6) (w 0xfdc271803b16dd 0x2144005850b0f4a 0x1a32285c57109a6 0x142c70385a19e0a)) (q (w 0x106c21c450b8ae2 0x15c4269850b0873 0x1a3629e8caa8a17 0x160c0728f050f5d) (w 0x3bcc3d286b30c02 0x21442b8850b1b3e 0x39478284e29097 0x266242bc4d30216)))))) (q (q (q (q (q (w 0x18042b88caf0c6a 0x3c12470c84b0a16 0x23842e985790016 0x142c359857110a2) (w 0x18042c187ae91c3 0xa445dc86f68f5f 0x95c45082830e6e 0x9042ef840d04b2)) (q (w 0x2af42cc84750432 0x108403b843511ca 0xfac3d288a70086 0x2adc3d783e107ee) (w 0x1e5c3cf86f1131e 0x1394457863d0f42 0x22e447085710b06 0x1a0c285884b110a))) (q (q (w 0x215c62984568523 0x21441fb8f0513ee 0x174c2c7440d89a6 0xa443f4840d199e) (w 0xa4628586b31096 0x49c62586251141 0x10d41fc84fd10a2 0x1e843cf8719156e)) (q (w 0x1dc1f086830c7a 0x11d66848798881b 0x142e1fb84d313ee 0x31944cc82d70c3d) (w 0x22e441783b10c6a 0x14ac2aa8493090e 0x58427f458f8c02 0x1e6633788a08e6f)))) (q (q (q (w 0x199c29e882f0e6e 0x12fc30f85df091e 0x22e45ed87c505fa 0x1e5c3cf898f156e) (w 0x134c28d88ab0c7a 0x229c3f4858f07c2 0xbf6341850b07d6 0x19603680650d15)) (q (w 0x12dc45580f10ff5 0x3c66af8499096a 0x240a285cb5f12ad 0x27dc2c7c3f709a6) (w 0x146c3fd88aa8f5f 0x122424280f10a16 0x3c61508e7b0932 0x3c445a856b0c7d))) (q (q (w 0x3c431f88b48a17 0x142e28588aa9097 0x1a405f802702ed 0x2fe0a781b8804f) (w 0x29ea42bc5d3199d 0x21e412c8dd9071e 0xba435e876100e2 0x22e43e2853517aa)) (q (w 0x1cac45788a30996 0x25b43b886f10d92 0x142c24c85650eca 0x19f407888b5012e) (w 0x2dcc442855b0ca2 0x22d428588a1012e 0x752470c84b01e2 0x49c1cf80c1015a))))) (q (q (q (q (w 0xba40388509105e 0x381c512875d0366 0x132c25b88b90f8a 0x217447085a71166) (w 0x263c3b886ad0e56 0x22845b988850eca 0x142c24c856508ca 0x752056c0f1116a)) (q (w 0x49c1cf882f0e26 0x6cc2848a251db6 0x1f1470388b91592 0x119442e84cb096e) (w 0x263c3b886c90e56 0x142c24c85650eca 0x194455a850a8e27 0x212c07888b5012e))) (q (q (w 0x221405688ad0e26 0x3c445a88a116e6 0x122c0db86a8815b 0x75406481ce836f) (w 0x6dc70384cf0a12 0x22e429a866b073e 0x1a146bb8127105e 0x1944232885d00ee)) (q (w 0x263c3b886c90ab6 0x142c24c85650eca 0x229c07888b5012e 0x6de5b988848193) (w 0x3c445a80ad0192 0xb8c45a40ad9142 0x2b43f488a101e2 0x14d44d48d46815b)))) (q (q (q (w 0x2b428584991172 0x3263168a7c815b 0x20ba245ca2307d6 0x2a5c656833d867a) (w 0x145451788ed024e 0x2a1c70388b9012e 0x217405688a908ca 0x142c07888b50932)) (q (w 0x963988024815b 0x3c6229854901cd 0x381a267c98f1301 0x357a285c5530aaa) (w 0x194404b88b50d06 0x357c1288e7a8e27 0x1cc63288097116a 0x1d762ef8bcf11b9))) (q (q (w 0x14841f5885b087d 0x13f40b0882e9097 0x158a42ec52b0a7a 0x1d7445c48e18a7a) (w 0x194404b88b51abe 0xb3c2ce47318e62 0x17ec2fe84150ae2 0x357c2078e7a8bf7)) (q (w 0x1d763288097116a 0x22d46af885d0f31 0x263c3338651012e 0x22ac3ae863d0f2e) (w 0x22d445c87310e26 0x1c4e28d8651012e 0x19aa398c08f1961 0x1ec4cb45ed8bda))))))) (q (q (q (q (q (q (w 0x5ce0ec81728ebb 0x14e42aec49b0ab9 0x21761db8c8e8f33 0x2abc459899905f9) (w 0xc340ad834c85fb 0x2142098bcc91cb 0x240e26989fc91eb 0x71437d80210d21)) (q (w 0xf3c5ea8b95071e 0x1afc38c86d90796 0x273461087b70e42 0x22dc45788a3076e) (w 0x303c45080430e26 0x57c41781270fd2 0x229c5b5852b1206 0x105c35a88b909a6))) (q (q (w 0xa820e2c8a709a6 0x46c59142a18a36 0x5e401b89a28d6b 0x140c782403793ee) (w 0x14c3d2810b1346 0x28bc35a84fb1a12 0x268a01bc03709a6 0x1a0c31e417987ee)) (q (w 0x18d429088b68db3 0x1ebc26984748f4b 0x240e25687fa88eb 0x250640689d513dd) (w 0x35fa4abc67d0c7d 0x158432249419282 0x61468488ab1282 0x11d445a8097145e)))) (q (q (q (w 0xde26980370f5e 0x194431f881f0cf9 0x21cc3374475812e 0x2dcc45085618756) (w 0x22cc5178213024e 0x25c328863f0cfa 0x2772109c47511ba 0x194433e82130a92)) (q (w 0x1762109c63f012e 0x140c0dc4475823e 0x11b401985291e6a 0x11d405680bb0892) (w 0x10a46a583eb038a 0x19dc04b8651006e 0x28bc07083da8177 0x22820e2cacf1a76))) (q (q (w 0x5dc4e68077036e 0x1dc43b286c9131e 0x11d435441b78abe 0x6dc2958d3b01ce) (w 0x194401b87e901e6 0x229c33b88ab012e 0x2ee31f82130176 0xeac2ecc53d1865)) (q (w 0x564450882f0f5f 0x34ec51783db1896 0x2ec240fc851159e 0x157c41787650762) (w 0xfdc40f852b0a16 0x134c05d837b09c6 0x18fc10986771156 0x6dc37488a68177))))) (q (q (q (q (w 0xdc3f4852b09c2 0x2ec31f86771156 0xcf20dbc0f30426 0x23b460b8cad0762) (w 0x34ec5178475024e 0x1fa404b80f3036e 0xfdc40f41b7806e 0xd0c58388a0867b)) (q (w 0x12342f9859f0432 0x140c4178e071a12 0xdec271833d0a16 0x22ac05d8645036e) (w 0x134c31f82130cee 0x345205dc0370fd2 0x14ac05d88b50d06 0x6dc4ee88aa836f))) (q (q (w 0xbf444241b78a06 0x39ec45688a7081a 0x22dc14883eb07ee 0x22d401b87e90c6a) (w 0x1b643cf89bb0176 0x2ec45a81b71156 0x22d415084d309c6 0x1e9445a41b78176)) (q (w 0x440b242138176 0x1fa45df8be282cb 0x2ec45a80f30d06 0x180c01bc037036e) (w 0x1a0c31e879f1376 0x381a0dbc0bb116a 0x22ac01b85490a9a 0x1aba01bc213036e)))) (q (q (q (w 0xa4c1e741b78756 0xa4678b863c8427 0x2e42150cc3f0abd 0x126c29d42fd8342) (w 0x103601b88b8867b 0x335a23ac3ab0365 0x78c055450b8756 0x17f229dc0d101aa)) (q (w 0x15c4720459f85a6 0x22741b288008c07 0x167421d8b6e8d07 0x10ee2b8826304d2) (w 0xb261b8829d0591 0x16d431e437184d6 0x1ba61d889508db3 0x1c844c78a2512a1))) (q (q (w 0x4a409783a28f4b 0x1b241e8817505c2 0x1b6435787a10e56 0x10646d841298b6a) (w 0x141c6818e108747 0x15e4108846d0bba 0x1d441f58d2f1392 0x141e2b883a31d1e)) (q (w 0xc1419383430d2d 0x2c2c1698350903f 0x2d7421142d3847a 0x123c578815b0032) (w 0x442ce859b06a2 0x135c31983790c9a 0x21461428571060a 0xdd44288111103d)))))) (q (q (q (q (q (w 0x15c426b863306fa 0x444195437d860a 0x8442bd82a9103f 0xc142b8823d051a) (w 0x167a11ec37d002e 0xa34191857b0ba6 0x3841698351069a 0x123c1be8017060a)) (q (w 0x15c411e859b0b3a 0x15ec154832a8b3f 0x192400c42a98422 0x108c3198c71151a) (w 0xa34169815b01d6 0x166c247859f0552 0x5c1be823d0b3a 0x3ae18285710022))) (q (q (w 0x7cc0638c2b10ed 0x8f63b4830283e7 0x13547828aa30029 0x16c1a883790c66) (w 0xa3418285970846 0x8f42b88c031992 0x7e43a842a98be6 0xf62181c241042a)) (q (w 0xc0a1bcc57d0d3e 0xde42e7861112b6 0x3ac154859d0482 0x2f642bc823d0ae2) (w 0xaa42ce824106f2 0xaa611e80eb0ae2 0x9041ed821506f1 0x3ac2b8859b0b32)))) (q (q (q (w 0x6c3b14303847a 0x165e1bc821506fb 0x167402d82d315e1 0xc142b885970482) (w 0x8f6181823d01d6 0x1844283895b03f1 0x3a3c1f585790b9e 0xc0c11e82a90746)) (q (w 0x156211ec0eb0ae2 0x115c228816117f2 0x356c5ef871b0b2e 0xe8c747841507d6) (w 0x8f427280eb0ae2 0x16d439d8d268553 0x86403b895b11e2 0x2af42cc87950c22))) (q (q (w 0xf6c3a78b3d0af2 0x83410a8bd90e96 0x3ac1bc859703f6 0x3ae1548571047a) (w 0x1dc2da86b90db1 0xa240f98c708553 0x8f4269863301d6 0x36c2075c571060a)) (q (w 0x8f407581f38842 0x31c43b40eb8ae2 0x8f626c8aa6818f 0x2272169c28b1711) (w 0xde603383038c6a 0xc144728b4b15dd 0x8441cc832a8747 0x193c22985fc8733))))) (q (q (q (q (w 0x15661bc888e8a0f 0x2532145c28b1429 0x3c142bc459d8c72 0x138c28a81648b3f) (w 0x176c5b746b989aa 0x176e2b88f050b3e 0xd441a7830506d5 0x144428c88e886d7)) (q (w 0x1cee18589f88e37 0x29823b1c1111709 0xfac42b485185d2 0x18ac75a868a90af) (w 0x15fe0a5857e90e7 0x1a2c08280470675 0x2022023c6b116fa 0x54243bc5110a32))) (q (q (w 0x154c05f415182aa 0x1d8e08e8762817f 0x33da3c8c1e10f21 0x13641bb49418246) (w 0x1a8e26d86a286ef 0xbe2257c5b9095d 0x16ec5fe42f98b5a 0x26160ec8ac692b7)) (q (w 0x38e2215c5a50855 0x16b410449978ae2 0x26661748eae8413 0x262a4dcc3b519f5) (w 0x4d414d498b8722 0x91603b82448537 0x24ca094c0770251 0x23124e6c9090b52)))) (q (q (q (w 0x25224e7c8bf0b52 0x24ca4eac89d0b62 0x25424eec9490b46 0xfa407449ef91aa) (w 0xb961c782e481d3 0x27de48485af1291 0x22724fcc00f06f9 0x229a4fec9090b6a)) (q (w 0x2d22501c8bf01d6 0x14f442e4a0584f6 0x288631c893290bb 0x28b60a481530f45) (w 0x23f2520c36d066d 0x13ac486891d1e72 0xfdc09189a316de 0x107c5664a6b842a))) (q (q (w 0x13541ee801514fa 0x15c427181c708da 0x29ce3d588a694db 0x29ee1d58c110cdd) (w 0x2aba543c0650ded 0x19c44e4a919862 0xae41608592952b 0x10dc0e884348573)) (q (w 0x153428c8e1083a3 0x271c42342c18a92 0x2a5e0f48df4938f 0x2a8e28e87cb01dd) (w 0x22dc1608a2f024e 0x233c4a883ab06c2 0xb0644e864506b6 0x4e41b08aa3116d)))))))) (q (q (q (q (q (q (q (w 0x233c16089190d06 0xb0644e864506b6 0xb02551c51d1049 0x19141ad88cf0756) (w 0x142a160c951113a 0x2ad62d38aa78442 0x18fc322851d0e0d 0x34dc16047078ab6)) (q (w 0x2afe38388010272 0x20040938131138d 0xf3c3908c210e0e 0xbac55f891909a6) (w 0x25224e3c3ab0582 0x259431f4abf9a0e 0x25442ad89c712cb 0x2b3c0e283a2938f))) (q (q (w 0x307c38e852b0432 0x21fc56288470762 0x16cc383880100ee 0x280416082eb1212) (w 0x24cc2f0830506ae 0x271c467895101d6 0x10ac3738a568747 0x2c7c737834d0432)) (q (w 0x24cc1d1891914d2 0xc1407589511402 0x2424383880106ae 0xb044e388cf05d6) (w 0x20943e5827c8747 0x22dc16082eb0a3a 0x1c1c40089090746 0xe8e5a081d084fb)))) (q (q (q (w 0x2592215c3571c41 0x2d4a13ec55b04fa 0x24cc2e2871d8b4e 0xc5c0fd8d2f0b02) (w 0x1c8c39389fb0f1a 0xfac17587cb1712 0x254455f82c10a3a 0x1a2404b427d84fa)) (q (w 0x9f64e388cf04fa 0x2a8a160c0710fb5 0x200434488b701fa 0x9f44e388cf0e0e) (w 0x1c1e45e8e5284fb 0x22da3e5c1df0325 0x7740c94965842a 0xcb41bf87610fb6))) (q (q (w 0x1e84395889d12ca 0x1d8208cc1190626 0x21c59587db06fe 0x1e84395889d0232) (w 0x132c1608c4e8233 0x108c62e42c18932 0x23e0478c9292cb 0x271e499871f1211)) (q (w 0x118c52bc1471bf9 0x2afe1af86449547 0x37f2563c4ab0ff5 0xf3a564c8cf08c6) (w 0xbbc56483a90f4a 0x394c0c787cb108e 0xd7c54b88bd0fb6 0x2b1c4934a979292))))) (q (q (q (q (w 0x253448489f7152e 0x2a8c4674a979292 0x239c31889949547 0x1e946f4895291cf) (w 0x2a8c4738ad3108e 0x22941af8a971a42 0xa32473cabf06be 0x27a45748373140a)) (q (w 0xdce26b83090d2e 0x233a4a9cb1715a5 0x222c4a84a5794ae 0x327c6608750952f) (w 0xc4234aa3972e 0x64c58b8ad314ae 0x2afe13e8927031a 0x211c564c3a90d5d))) (q (q (w 0x328c5698a5706fe 0x2afc4a689fd031a 0x360c3fd4abf91ce 0x27f43a8807b159b) (w 0xdce43f88e706e6 0x1aba566c9fd1599 0xdfc0cc88470dd2 0x1d4426b89e70d2e)) (q (w 0xdcc4fe8acd00f6 0xdcc2388e5286e7 0x21c03d875086e7 0x1d445cb821680f7) (w 0x11dc42b8d2f0116 0x24cc4ea89fd07d6 0x254223bc89d0b56 0x11dc22446e98a6a)))) (q (q (q (w 0x27544fe84cb07d6 0x135401d8a2288ef 0x12dc20c8e110ea2 0x260c0478449088a) (w 0x279e07483eb1a5e 0x209437480fd0581 0x34bc10a88b70a2a 0x12dc70884c9124e)) (q (w 0x2c744a842c181d2 0x233c374cc550d7e 0x249c160821701d6 0x1f6c42b8d2f0992) (w 0x24cc4f3880108ee 0x27544fe889d0b56 0x19363268f108583 0x340c1468e110616))) (q (q (w 0x215c2b8887f1806 0x1ba43ed485781d2 0x233c4f3880108ee 0x22742d5893310ae) (w 0x384223bc9d513fa 0x11dc49385111a1a 0x27541f580e90582 0x22742d5893313fa)) (q (w 0x2f7c42b82d48583 0xb0448c84150ae2 0x27544fe85ab1266 0x36842af42c1913a) (w 0x5243a844778d16 0x277c31e468b82a6 0x2a5c6f046e98582 0xf043c849d582d6)))))) (q (q (q (q (q (w 0x1464708819f016a 0x1ec28884d70d2e 0x77c0c58355099a 0xf061d58950833f) (w 0xb046c987250366 0xd7c44e8363129a 0x15ba4efc16b1bc2 0x12f44f3c5510cf2)) (q (w 0x71c34b81a11e0a 0x277c3ed807b09ae 0x4741b181df0316 0x47428e819e897b) (w 0x364c39281b2833f 0x37841e0819f0fb6 0xd7c160889d02d6 0x25420cfc363129a))) (q (q (w 0x18f43d087191872 0x5ac6f0819f024e 0xd8c4a6835f0582 0x1bc455b8458833f) (w 0x18f43c587a10f3e 0xf064a4894d1b26 0x18b410a8e3b00f1 0x2b4c08e83ed132a)) (q (w 0xfb60cf84bd0302 0x14447088d7513cd 0x24241e087db0a32 0x67c25e8ad307da) (w 0xd7c160889d03be 0x211a0cfc363129a 0xf06493819f13aa 0x1a2a1f6c2211875)))) (q (q (q (w 0xfb41fc84fd02f2 0x101c2a684599266 0xea41e0891909a6 0x67c44e82c1108e) (w 0x4740b58de106be 0x1464708827d129a 0x6320cfc9270a22 0x4740ef87cb12a6)) (q (w 0x24621e0c19f124e 0x2a8c58b868b157e 0x147408e818d0326 0x233a25ec19f124e) (w 0xf4c269840708b2 0xec40d987a51232 0x12f40f485690fb6 0x47444e82c112a2))) (q (q (w 0x1464708827d129a 0xf0442389270a22 0x34a4452894883d3 0x24cc5318721131e) (w 0x32a4467840712a2 0xdfc47389190a9a 0x1166383819287a7 0x153428783d319dd)) (q (w 0x239c48c8b3d09a6 0x67c1e0884703d2 0x144428c8e110a3a 0x11620cfc11d124e) (w 0x2b220f4c11d06be 0x211c322894d0582 0x2c5c1bf8a5715a6 0x4740c681931946))))) (q (q (q (q (w 0x49c52043c183d2 0x14ac29889e309f2 0x15942af847b0946 0xb6459e84d307c2) (w 0x1ba41e7891905c2 0x23cc49f83a91592 0x1cac0b58de10582 0x26ec55b87a10e32)) (q (w 0x7a444e86d90f3e 0xf041b1894d033e 0x11661fb8ad287a7 0x116427186311a01) (w 0xf4c4238ad3023a 0x29c29444599212 0x138c02084d5037e 0xc843b087db07ee))) (q (q (w 0x604569845906fe 0x1e84395855b023a 0x67c0f4889d0db2 0x211c1e08363129a) (w 0x2fd2020c90907a6 0x135c34b81a10332 0x1ec6c18564814f 0x211c020818b014e)) (q (w 0x1b643cf89bb07a6 0x22742ad811d1212 0xf041b1894d033e 0x29c047404183d2) (w 0x67c2ad811d0316 0x35144a840a78082 0x246431e879712da 0x67c0538127029e)))) (q (q (q (w 0xd8c4a681e90582 0x352c48c40a78782 0x10405388470dd2 0xf046f08363129a) (w 0x10608e816b03d2 0x23a053c11d1a95 0x23e08e818f172e 0x253437480a71231)) (q (w 0x23c6f0835f06c6 0x1adc2af40a782d6 0x24643cf84d31376 0xd8c4a686e90db2) (w 0x211c0538909033e 0x1ec2ca4199913a 0xdfc3d089e90e56 0x22744fe8ac90c7a))) (q (q (w 0x19144a6407b8752 0x211c053807b0343 0x1ee08e8199031e 0xd7c45e8e53031d) (w 0x378471040a7823a 0x5ac053807b119e 0x369452b407b823a 0x1a2a053c07b119e)) (q (w 0x24620cccb3d07ee 0x67c03d81990006 0x1912001c0a7108e 0x18f203dc04102fe) (w 0x1ec4a682c10232 0x2b4c0a7891911ce 0xc0eb811d02fe 0x4641b9407b8082))))))) (q (q (q (q (q (q (w 0x75c473889d0db2 0x4740c780410006 0x67c03d808f1212 0x1ad401a8d72811f) (w 0x23c0d040a7823a 0x12846b889e2811f 0x6cc1d387fb0952 0x1e843cf872b1376)) (q (w 0x282431e838d0706 0x23c1b1894d0582 0x20940cf88f3127e 0x474473889d05d2) (w 0xc0ee87db03ae 0x2cc4467408f8082 0x23e001887f011e 0x134c08cc69317e9))) (q (q (w 0x75c03d808f1232 0x156c08e80410006 0x7742bf4003833e 0x1ee182834c8083) (w 0x1a44414812b17c5 0x1b24315872b1b22 0x1a6a047c63d0f42 0xad403482f1188e)) (q (w 0x1a3c34888290e02 0x2a3c5bf89b91dea 0x1cac38c898f1376 0xe0c1c681350256) (w 0xa443d087970f3e 0x1a61d5863d036e 0x35ec3c182eb1b45 0x4d4197800116fa)))) (q (q (q (w 0x108461484fe82ff 0x177c0bf801d0ea2 0x16dc5f882190a56 0xe4c086886b11f2) (w 0xa4c1d58b95104a 0x211c0938933127e 0x1a20bfc8b70262 0x18dc0bf8069811e)) (q (w 0x24fc48c8291026a 0x26e40db832f0002 0x1e843958a8f0e32 0x1e5c4b6898f1e2a) (w 0x4d4034408f8c7a 0x1a619780010522 0x1e1c6d18b810ff5 0x16dc5f8822d0dca))) (q (q (w 0x263c5bf839310d6 0x4d431b82930f2e 0x26e419780010522 0xeac38c872b151e) (w 0x1a40db863d0f42 0x1f4a0bfc6350b06 0x3854177841d00be 0x1be43c3845b1b46)) (q (w 0x7437086e50f1e 0x2fc410c8d7b045a 0xe4c28b886b0b6e 0x224c0868635011e) (w 0x243c41e88ad1036 0x263c5bf896d1e2a 0x4c409382930f2e 0x414881350c6e))))) (q (q (q (q (w 0x1cac54789b9065e 0x1e841d58719172a 0x5fc03481b70c7a 0x23e03b896080bf) (w 0x157c2968b810ac9 0xe4409c8cac82ff 0x67e28e880c8333 0x124401d81cb0249)) (q (w 0xfac2c080ed0916 0x159c2b68b150b8a 0x6ac05687b30a32 0x22a45b6882f033e) (w 0x22e445980bb05d6 0x1c4c45b863f0cee 0x22d45b98885030a 0x67e68388b28177))) (q (q (w 0x6860b5824b1a55 0x3ba0dbc22119c1 0x1a540bf41bf870a 0x1ca411281cb9376) (w 0x4e416f83cf0666 0x4e40e5872883d3 0x37fc01080468397 0x5fc3b887190d92)) (q (w 0xf2c37b86fd0722 0x7a409c81bf1846 0x22bc45180971142 0x1c9476581ca808f) (w 0x228c45780470e42 0x23b2023c8a10272 0x25c02388ab0a3a 0x11e450813901de)))) (q (q (q (w 0x2c3c01580bb114d 0xf3c63787251506 0x228c5b9888505d6 0xae45c80470c76) (w 0x7ec55e8ef716dd 0x2a0c12c8dc50432 0x1fa2023c0770e82 0x22e2015c1850056)) (q (w 0xac5b9815d82ba 0x18ec05d815c82ff 0x2f440f3804c8177 0x1f1424c857b1d4e) (w 0x18246a9860d0b8a 0x13644285b305d6 0xffc23f83c314d1 0x22142d382eb1146))) (q (q (w 0xe941d7809702fe 0x2ec453415d8056 0x180446e815d0177 0x57645c88ad0056) (w 0xd0c211844d0339 0x177c5af859b0482 0x1e2c530880d009a 0x10a42d980470e4a)) (q (w 0xbac04b81850fd2 0x139405d88850ae2 0x6143f481a1073e 0x22e41d8882f0c8a) (w 0xac0bf888502ba 0x13617d8e868057 0x22a2015c02b033d 0x1762015c02b081a)))))) (q (q (q (q (q (w 0x25408940978762 0x1cac23a40bb882e 0x21cc6d041138f6e 0x1f2401a8a4e82bb) (w 0x7fc640417f8c5a 0x22e450d88a8830b 0x67601588ab081a 0xfe446c80ad01d9)) (q (w 0x199c2ef8cdd033a 0x22ac45c8535131e 0x296420688a90056 0xac45588b90a6a) (w 0x26f2015c40d1152 0x44c6a340ad8722 0x6761d583ca8227 0x177c67680470f15))) (q (q (w 0x16cc17584ab19ba 0x126c1fd8a70833f 0x72e2968a5c8343 0x79e53782450ec9) (w 0x22d20f4c0a90e89 0x214a015c02b0a8a 0xdc01541ff840a 0xadc2c9402b9172)) (q (w 0x8420240378562 0xaac59f422589de 0xa462488d66848b 0x5466d2815112c5) (w 0xaa178c4851809 0xeac0db43438c72 0xdce02e8444836f 0x521e0c11117c1)))) (q (q (q (w 0xa821bbc37705a2 0x18f43cf89bb142e 0xf4e2b88cc88787 0x3ec3648b7d0d09) (w 0xf0c36c8ee90f42 0x103629b8c488787 0x23ea22ccaab155d 0x54c629447b80ce)) (q (w 0x5f60be8b168943 0x2522254cd170055 0x5141be44bd8c72 0x47c087837c8a1f) (w 0x293c01d87788a2f 0x24222a2c3eb1446 0x18e413e45678c72 0x15fe6178bac8ad3))) (q (q (w 0xb122c9c0710569 0xaec2f5822710de 0x104c21f42bb876a 0xed667789a2858b) (w 0x1cda2cacd6b0055 0x56c1be45d98aaa 0x103c687460982c6 0x1a5631a8e108d1f)) (q (w 0x1a5e028804f069d 0x243a35ac0031001 0x19c48646b780ce 0x1ba6361802a8dcb) (w 0xac2b88e410d85 0x2dba380c64506c2 0xd0a383c5711caa 0x233c389c64506c2))))) (q (q (q (q (w 0x3942d08e0e8e8b 0x3bfc4608d9f0036 0x2af42cd848f0e8a 0xd9442a857104ba) (w 0x3bcc465864506c2 0x15ec32e87068b43 0x1c0431f85710b42 0x168433886c28b43)) (q (w 0x191431f83610056 0xc8c5368cce8b43 0x15c469783eb1d1e 0x147440747018c8a) (w 0x11c3928a610e8b 0xc4c518819f1186 0x221c2d9864505d6 0x232c38088bf0b42))) (q (q (w 0x11e37488cf10aa 0x14d401e85df18e9 0x11c33b88d11186 0x11e31f85711182) (w 0x1ba621082d518a5 0x383c78281c70bb5 0x10e442a878501ca 0x15c42d084d30dd2)) (q (w 0x1e0c314869e8f07 0x11e02387838ae2 0x22fc2d984ab134d 0x221c17585711a7e) (w 0x19c44658eb30b42 0x230c3c188c10a6a 0x11c468863f0ce6 0x17f413d8cae808f)))) (q (q (q (w 0x16cc3038b788b43 0x15c401e85df0956 0x225c70e85e68c0f 0x209428a859e8bcf) (w 0x7ec2f980771e46 0x18442bd88571212 0xac2b8803d0c7e 0x20045b9889d01d6)) (q (w 0x1e0e075834305c6 0x333a0cfc19f111d 0x15c44d283f708da 0x15c44e4837d0f17) (w 0x1ece2ad89568f4b 0xb8c40047838f06 0x1f2e2ee8cae8f8b 0x67e5b9819f11f5))) (q (q (w 0x17f413d865d195d 0x2dcc31f84d30872 0x24523f4c57101d6 0x1e0c77f87f3033e) (w 0xb8c69f87e901d6 0x11c3c18571007a 0x67e02387831906 0x2f6418684db19d5)) (q (w 0x2f620f9c57103e6 0x18a410b478381ca 0x3ac6678b6f054a 0x1fa41fb86088fd3) (w 0x8f41f2867c901b 0xfd61fa800e847b 0x191419f823d1e09 0x166c40687e90c7e))))))))) (q (q (q (q (q (q (q (q (w 0x8f62b885990836 0x7cc13d8af11705 0x3ac2b8857b195e 0xcfe63e883a83e7) (w 0x6e434989290a56 0x224449182eb1b1a 0x97c13d8af0905f 0x11ac41786730f96)) (q (w 0x177c31f85cb03e6 0x15c43f4880d047a 0x7ce023819f01d6 0x2bc42838cd50f49) (w 0x1f2c11ec27b04fe 0x18fc07585710ce6 0x243477f867c8a0f 0x11ae23585068b97))) (q (q (w 0x19cc235823d195d 0xb8c31f85710b96 0x1e2c10b423d81d6 0x2dbc0758ccf054a) (w 0x3bfc339890c88d7 0x9fc32787a48a0f 0x108c22684530f96 0x11ac1f580eb0ae2)) (q (w 0x8f42cd85990482 0xb8c31f850708d6 0x249a11ec0eb0ae2 0x7cc11e424184fa) (w 0x9020f9c047033e 0x7cc641823d8c72 0x67c02380eb0056 0x13ba023c04716e6)))) (q (q (q (w 0x2a1443a419f94b6 0xe3c37e41f385da 0x166617585c288d7 0x12ac1f9c07707e5) (w 0x4ce099840c8b97 0x6a206c6391231 0x64c6608147010e 0x6e08b81e30aea)) (q (w 0x1032043c2e30fe5 0x184c64341478ce2 0x31741678051088e 0x15c4023832f157a) (w 0x1e9666887dc888f 0x13cc30886071295 0x1f2e184881e8c0f 0x34ba3f4c0711889))) (q (q (w 0x287c33e480d8172 0x227c3d3881f92a2 0x1e92417c9511296 0x98c401881f01a2) (w 0x2af424a882f0eda 0xa7c6438af10bfa 0x19740f885dd04f6 0x13cc322857b0b8a)) (q (w 0x203448580b90ae2 0x7c631f894b08d2 0x1e342b886070af5 0x1dc0bb86c50e86) (w 0x18e401583631006 0x24a45728713113e 0x1804683863f0c8a 0x203448580b903e2))))) (q (q (q (q (w 0x13cc308857a83e3 0x98e31f80b90ae2 0xac33e80fd1419 0x20bc3b6899b1006) (w 0x15c42bd85c50cba 0x18fc13181f10172 0x7c405c8b6e83e3 0xe4403b82d283e3)) (q (w 0x194c14a83d084c7 0x1b0436389790e52 0xe840df4295871e 0xb4e1c88458837f) (w 0x63222cc99b0055 0xbbc75c44698a1e 0x4fc20084ee89e7 0x263c51e8a2e8803))) (q (q (w 0xf2c0778721024e 0x3c0c02383ab0fe6 0x13be0158eff03e2 0x13bc287c6390d05) (w 0x92c1b0802b06ca 0x18fc339823c89df 0x1912389c7f50c0f 0x1a1c39c44ef89de)) (q (w 0x1ce64c7866e8d0f 0xc3e325830f19d5 0x28fc093821918a1 0x54c1be464b9872) (w 0x86452387068f4b 0x177c58c859b04f6 0x1c944c78a830cd2 0x11c2b8832f0e42)))) (q (q (q (w 0xe4428e87de8e0f 0x1fc42d987070792 0xd9c0f887010756 0xbac6a688010c8a) (w 0x11c1978d070ffa 0x1fd427787e7037a 0x11c1d581f08e0f 0x207e3d5802a901b)) (q (w 0x1c1c417c7ab0685 0x1eac78f802a90a7 0x36342eb8cce90af 0x106c0dc8c7307ea) (w 0x6e6023864b138a 0xfd610c8e570cd9 0x28fa1ddc7ab0775 0x24340dc852b07ea))) (q (q (w 0x25c40f885710776 0xbac1e48721131e 0x224442b8c831246 0x13bc4298241008e) (w 0x181c4068707037a 0xeee3d28c728373 0x6e638381b9103d 0x31ca1dac3b50055)) (q (w 0x2ed21ddc3bb0292 0x49c68443c9829e 0x181e2168d1087eb 0x11c3f98d6f03e1) (w 0x1d72325c82f0372 0x184433e466d83ba 0x15c42ad857b0c7e 0x2d42383c1b919ba)))))) (q (q (q (q (q (w 0x2674234475d9666 0xaa234c1dd1972 0x1ecc0dc411d823a 0x295430347a58ca2) (w 0x33242fa828d060e 0x15c466e86b30056 0x6e40de882f0c72 0x1fc2303c7a50c96)) (q (w 0x11c1d583eb063a 0x33742ef84ef0fce 0x18fc33887fd0372 0x192e0f886071002) (w 0x192c667865d0c7d 0x3622325c6071002 0xbac1d585b313b2 0x177c02381f10372))) (q (q (w 0x14d40bd88fa8f4b 0x15c462e8009183e 0xbac63f87a5106e 0xeac27781bd065e) (w 0x177c0dc81f1008e 0x26d20bdc48f0926 0x77478c8c1f0792 0x6e40f883ab1d0a)) (q (w 0x15c416a85df0c96 0x13bc2478047065e 0x124c42e882c8927 0x13bc0bd888d0956) (w 0x177c0dc81f1008e 0x14ec1518b0082f7 0xa8e16b8b5501a2 0x307c29a83c91229)))) (q (q (q (w 0x241518c7f1086 0x15c455e8c5d00a2 0x12240bd89491132 0x177c2f98495091e) (w 0xeac30384ef065e 0x192c0dc81f1008e 0x5ee0dc8cdd089a 0x134c32e846d04c9)) (q (w 0x6e42ad8f050b3e 0x1682151c63f0ae2 0xa8c32544939906 0x1eac2ed42a382f6) (w 0xa8c4b28009002a 0x192c2778047065e 0x124a0bdc57102f6 0x3842151c5710f56))) (q (q (w 0x3a433e44939a7e 0x111c2478493151a 0x13bc2b88cdd0c7e 0x5ec30381b90ab6) (w 0x1eac26a854482f7 0x15c40bd864b09de 0xa141888cea8927 0x320c32485fd09aa)) (q (w 0x14ee2298047065e 0x211c23a866d0fb5 0xe43db888b0e56 0x19f43838d8b0c26) (w 0x1eac29d8919113a 0xeac303855b0c7e 0x33742ef864b03e2 0x124c4b280110372))))) (q (q (q (q (w 0x13bc0bd84530ae2 0xa8a01cc047065e 0x33740bd84530cba 0x192c31f84ef0372) (w 0x333c01f87828547 0xa8c33e86110af6 0xe426c863f0dd2 0xcbc0bd857119ba)) (q (w 0x6e42ad84ef008e 0x149440b4039837a 0x5ee2238b5e807f 0xcca0dcc1391909) (w 0x29ea151c3ab1e36 0x353438043338722 0x111e0158d07018e 0x31c26b862d0b2d))) (q (q (w 0x106459984448927 0x130c3098dce89df 0x15160078f368a77 0x25f454c8b5b18e9) (w 0x5ac197808b03d6 0xe42ef804703e2 0x16846b2876e8b43 0xcbc0b4803d0bea)) (q (w 0x7c401c816b008e 0x24340cc8818807b 0x1514291803d0482 0x7c42ab853b0892) (w 0x317424984111906 0x134c26b84dd09de 0x11c197862d09aa 0xf631f899b0072)))) (q (q (q (w 0x1e8c3b7849d1105 0xfe427181c713d6 0x11c20a841907d6 0xf601e89950072) (w 0x13420b4ce1f1139 0x10fc222846500fe 0x18fc4cd817a8333 0xf60158447007a)) (q (w 0xa8a0bdc333102d 0x2ce059817b0272 0x205a0bdc2eb14c1 0xa1463843338722) (w 0x30341848b1919d6 0x15c4023832f06fa 0x11c18080b28833 0x36e42ef8b330072))) (q (q (w 0x6e415140b38ae2 0x8442bd82ab019e 0xb5410c8e850166 0x2ccc20f8997092a) (w 0x101c20c823f1b72 0x1e2c53e84dd1e0a 0x15ac2b681f10ae2 0x266c01c8047065e)) (q (w 0x147428c85111a0e 0x2ce2ad851b0482 0x18fa067c01513f1 0xc6c67540b38166) (w 0x1974667857b09ba 0x18fc33e85710caa 0xc6c32641b98166 0x1c44666859f051a))))))) (q (q (q (q (q (q (w 0xf4c2b885f50c22 0x8641c88a448547 0x33742cd88190482 0x1aa402385710546) (w 0x6e4641863f03e2 0xac01e80b30c8a 0x135c6388cea8373 0x2c643d182850612)) (q (w 0x29ac6c685f31b72 0xe4023832f1122 0x17cc15142ab8ae2 0x18fc32282ab19ba) (w 0x148c4ab80b31336 0x2cc0dc85250a2a 0x33a01ec03d0056 0x1aac05740b38032))) (q (q (w 0x33e2f28c8e815f 0x15120dcc1210055 0x4d406942a3802a 0x30742af42ab9dea) (w 0x974752824285ab 0xcbc24785f9157a 0x90e01e8313008e 0x97626a864919d5)) (q (w 0x9742cf85d71809 0x135c187425d8622 0x144c29080b28603 0xedc54988e0861f) (w 0x1c645d643118a7a 0x10e418744198f6e 0x141c2698571083f 0xc4c01c816b0c7e)))) (q (q (q (w 0x301221ccc83007a 0x10ec12185131a4a 0x31469783eb151a 0xe40b5803d0626) (w 0x90e30186450ae2 0x108c142801104b9 0x9762b8825f0bfa 0xa3411d83010edd)) (q (w 0xcbc12e85f91c72 0xf418980c5008e 0x320c063803902d6 0x90c77986030ae2) (w 0x8ec269841e8477 0x15c43228cdd06ce 0x5ac023832f0872 0x320c01e83130072))) (q (q (w 0x8ec11e803c8477 0x97631c803c8487 0x167a12fc4c10165 0x6a43a8861101ca) (w 0x15c47798cdd0d66 0xd9c31f823b10fe 0xf41898047065e 0x19f401c816b0c8a)) (q (w 0x18e42ad823b0c7e 0x257c5e440e5807a 0x39412141a98d7a 0xf601e823b081a) (w 0x8ec1208c5f03e1 0x11c01c803d0272 0xd84015403984ba 0x11e3448342807b))))) (q (q (q (q (w 0x3961d88a0f14c5 0x7c626d815909f1 0x398a11dc3ab10d9 0x90e26183e9128a) (w 0x294212ec22119cd 0x1cc43d58e650012 0x260c1f5803909c6 0xd0e31c82be8603)) (q (w 0xc06272884d0602 0x17841d8853d05a9 0x5842b0888686c3 0x22440938361105a) (w 0x19c444c85e10ce6 0x227444f80391126 0x32421b0c6510c7e 0x2bdc73f404d809a))) (q (q (w 0xdd432743e98f86 0x107e35d842686eb 0x1f9a20cc419173d 0x108e07982bf1c96) (w 0x213a21ccb770055 0x9fc026443b8d66 0x1d540ec81730e96 0xdc77a404d909a)) (q (w 0x69a01bc3cb079e 0x6bc14281d10502 0x75477a8247032a 0xdc1cf83af06d6) (w 0x1bd437f874d0e5e 0x22544448a171732 0x11cc229863b02d6 0x1e5c3b987a10e56)))) (q (q (q (w 0x18f43cf89bb156e 0xfa4026880b1126 0x106c20e84850922 0x2adc0b0873707f2) (w 0x134c2aa863d0f3e 0x3340298248809b 0x33614880a90eae 0x65637c87810bd9)) (q (w 0x4120d3c53d1a25 0x19421a8177005a 0x4164318da10d62 0x108408683390e95) (w 0x2224082888f0836 0x25b43d086c9112a 0x1594251855f0f2e 0x1e7c55b81ab1376))) (q (q (w 0xfe401c889b0c7a 0x47c10f41058056 0x226c31b8104823f 0x2a740b441058072) (w 0x22c2082c1050836 0xac08286af01d6 0xe444d882d0c6e 0x41601c889b0ab2)) (q (w 0x26ec0828d63113d 0xe444d863d0f3e 0x1b8450b86f8820b 0x163402482bd0456) (w 0x34542988c890b22 0xfe444a8889067a 0x1b2438c81051126 0x26ec3cb87730f42)))))) (q (q (q (q (q (w 0xda0eac63d0f3e 0x285c37f85470cca 0x16345e28a95194e 0x1cac1fc88951112) (w 0x26ec3cb87730f42 0xde44e863d0f3e 0xda10fc5251139 0x414449889f0a5e)) (q (w 0x1e7c4dd855f03aa 0x1d2a01bc6350c7a 0x134c1bd8d97100e 0x15fc68d8890820b) (w 0x20b444387e70882 0x2ecc6078153009e 0xcc00288e883ab 0x201c0ea874b020a))) (q (q (w 0x2b5426984f71346 0x142708d4a800b 0x227c26984f70a06 0x41639c8796800b) (w 0x1d2a0eac51b0605 0xe2c0dc422b87ee 0x226a13fc65102d2 0xac3f386350f56)) (q (w 0x178401c88928503 0xaf644f88990cf2 0xc0e2e78f05199d 0x30cc1cf8aff1161) (w 0xdec2958cd302be 0xe422684d301ce 0x1d2a073c02b113e 0xf9c62b8bb3038e)))) (q (q (q (w 0x39e01580e709a6 0x1cac531852302d1 0xec429e866b0f6e 0x2634073889f105a) (w 0x26ec4da855e81cf 0x14cc2af43398e52 0x1b2414a89e30ee2 0x4e41d0842319ca)) (q (w 0xe7c1598347110e 0x1f9c19c83cb07a2 0x222413f82bf19a6 0xa56015888f112a) (w 0x49c09c842b110d 0x25b443c8224857f 0x157c3b887650d92 0xa5415f8ce5112a))) (q (q (w 0xe4449802b08b6 0x227407389b5111e 0xf2c66c88b0844b 0x173429180a3140a) (w 0x1f9c4d587cd164a 0xac01c863b044a 0x227422d80e7052a 0x896140889c8147)) (q (w 0x202c07a840509d9 0x224c672845b112a 0x148c073888f0072 0x89415f81710042) (w 0x1c84392896d161e 0x227401582950146 0x86073888f08b6 0x82051c5330ab9))))) (q (q (q (q (w 0x28a2010c89d0c72 0xd0c44e40e79376 0x298c1d88c08844b 0x14ac4748553105a) (w 0xa062698a2f1a12 0x334c443823b0055 0x25ec416815f02c2 0x227c13f8281024e)) (q (w 0xaa11dc021113a 0x118414a428195fe 0x9fc31c81b50aca 0x1dc4360899f01e6) (w 0xac090880b0d92 0xa9c57f41218c72 0x227c4da86390056 0x5c40938139110e))) (q (q (w 0x8ec079888f0242 0x48644e82250fce 0x896281855511d1 0x28bc69d81590455) (w 0x8404b882d044a 0x8644f81211346 0x29720acc3090055 0x224c446822587fe)) (q (w 0x8ae29b83010072 0x20b41158e5b0fcd 0x6340538ca08457 0x18e401589ab0326) (w 0x6ac31d81c113e6 0x223c4da8a12814f 0x263401581c1857e 0x223c11580a70fce)))) (q (q (q (w 0x29e44e81210042 0x22c20e0c1c1111d 0x26d460a839f1456 0xac0e087e7113e) (w 0x5a431c888f0456 0x22740908021014e 0x1cac75b83ce814f 0x4863ce878d0f42)) (q (w 0x2c9a0e0c067127d 0xe1a115c3ff0b52 0xc8c139423b81fa 0x81c015427f84de) (w 0xa561b1802a840f 0xaa153c3290055 0xc9c01542bf92c6 0xc261ab802a8603))) (q (q (w 0xaa193c32b0055 0xc4c0924329865a 0x426084802a824b 0xaa088c1110055) (w 0xc8c01541238246 0xcae1af802a8647 0xaa105c20b0055 0xd54015432d86a6)) (q (w 0xc16182802a8673 0xaa18dc31b0055 0xc1c015431f863e 0xcf61ca802a860f) (w 0xaa1a1c3970055 0x844015420d841a 0x85610a802a8423 0x85a1a9c31306cd)))))))) (q (q (q (q (q (q (w 0xc8401542178626 0xd561cd802a8643 0xaa1abcaf50055 0x2cdc015435f95b2) (w 0xd9e59e802a86c7 0xaa1b5cae90055 0x2d3401543879502 0xe5e59d802a872b)) (q (w 0xaa086c10d0055 0x2654015439b88c6 0xfa6669802a87cf 0xaa1a3c3470055) (w 0xc4c3e444059a16 0x108662b802a883b 0xaa211cb8f0055 0x11c4015442b9512))) (q (q (w 0x114e4f5802a888f 0xaa22dcda50055 0x330c01544619c42 0x11c6713802a88c7) (w 0x312249ce8f0055 0xc9401540c58626 0x125618989d6864b 0xaa03cc0790055)) (q (w 0x19d4015449d9536 0x13464a0802a8983 0xaa26dc3130ef1 0xc4c79a44dd90e2) (w 0x13de592802a89db 0xaa0e3c1c70055 0x3ac015450793d2 0x14de598802a81d7)))) (q (q (q (w 0xaa29dc5970055 0xc4c35c43998732 0x151e3b1802a8a8b 0xaa0b2c31302c9) (w 0x1ec01545579402 0xe001802a80f7 0xaa0bfc31302fd 0x54401545599ae6)) (q (w 0x1586529802a82a3 0xaa2b5c6890055 0x1f2c015456d8d6a 0x5f60be802a8af7) (w 0x29421e0c3c10055 0xf4c01543138626 0x11a6234802a87a7 0x10da015c27f0055))) (q (q (w 0x2ca13fc2591b5a 0x2de221bc5150a46 0x146c486459195da 0x89c16f89d28b2f) (w 0x19cc31f8bba844f 0x18e448c890d1776 0x1b41f185908b37 0xa0c64689e301fe)) (q (w 0x16944b8898f172a 0x12ac647852f0a72 0x1d9455745918bc2 0x89c3c982e70b22) (w 0x89e1d585e10b4a 0x97a2c8c51b04f9 0xcf4193425f896a 0x18b4511433d860e))))) (q (q (q (q (w 0x112402984530a76 0x97c25ac1c7087e 0x18e41f586010a22 0x48c71e45a190f6) (w 0x17360e388f1042a 0x241a1c2c38508d5 0x2b52235c9171a96 0x105c22085d7809e)) (q (w 0x18e4088842111e2 0x241c2908465129a 0x2eb22edc4e1122e 0x1104098806102de) (w 0x216c4a78845090e 0x13842ed8ba51012 0x245c483887b01e6 0x11ae235816f8a06))) (q (q (w 0x16722edc0f51dc9 0x2fa405945f38c6e 0x17d628c851109a6 0x341c347869510ed) (w 0x146c28885190bea 0x17e61748c428beb 0x233a2fec5a90c79 0x249c4238919158a)) (q (w 0x181e29289188c07 0x2462308c38901dd 0xe2e1c58389007e 0x1f3c2658ca51b09) (w 0x1c8c5c48761122a 0x7ec10b831713f6 0x19742064613911e 0x192e1f585810c93)))) (q (q (q (w 0x3cc325803b0c25 0xfac1c5863f0072 0x2401a8e648717 0xe41c5831309d6) (w 0x104c076438b87d6 0x11b400a848b096e 0x18fc2bc876f0cba 0x13ac31684d5042a)) (q (w 0x3b61f581c71446 0x24641998a75144d 0x160431f85c50cba 0x191418483231182) (w 0x3b61f580ed0372 0xfac2c086490c7d 0x151423282f089d7 0x9a47328449088a))) (q (q (w 0xe2c32280390eda 0x3b607684eb07d6 0x23ea0a3c1470c7d 0x8342c042f18716) (w 0x13ae31a86068717 0x157c25185310dfd 0x281c22445318aca 0x184e3b689168c0f)) (q (w 0x12a2324cb731181 0xbb44d3464b8ce2 0x245c0b580868c9b 0x19562f08cec810f) (w 0x246c2858c831229 0x243c04388c10442 0x184c44789170072 0x51c48a4087881a)))))) (q (q (q (q (q (w 0xe448780870b4e 0x21e309888f122e 0xf2c44b88410cad 0x21c40f8916828f) (w 0x23ea285c635010f 0x230451183a91e7a 0x21c08e85610ab2 0x13ae27580868ac3)) (q (w 0x1abc460839f02a1 0x5462da80871592 0x16d4174807517c9 0x288c02088fb0f9e) (w 0x7ec10a86310ede 0x47419483010a0e 0x3a42824613810e 0x23ec48783eb0dae))) (q (q (w 0x16c42da85ab122a 0xba43928a8304b6 0x77403087cf0ec2 0x6340c781df03ae) (w 0x184c1bf8087023a 0x20e40fd82151322 0x77c481890c81d3 0x1dbc02087cf031a)) (q (w 0x23ec2da88391322 0x19845d34041810e 0x288c0ac804100f2 0x3a41cb8559054e) (w 0x20e408e80870c26 0x3a61fb84628083 0x26dc0748991031d 0x474020888f088e)))) (q (q (q (w 0x243c2d486ae8083 0x293c3b788fb1c62 0xdfc07489b70752 0x101422388c1072e) (w 0x21c08e8423041a 0x158402040e98082 0x21a202c0e9111e 0x3a4447804102a2)) (q (w 0x26bc6d488c082a3 0x1dba223c18f024e 0x288c3988447042a 0xc7c0a888fb1306) (w 0x474432837f080a 0x325c298431f8082 0x243478284730db2 0x3bd448c851b0a26))) (q (q (w 0x235c48888170666 0x288c47d808706c6 0xabc0a884eb023a 0xc1c511828d11f6) (w 0xca418082110c62 0x104074888f063e 0xf0a020c865023a 0x45c51140e98b6a)) (q (w 0x1da4398844882a3 0x14a218fc3eb1306 0xb6c2f1433388ca 0x119c24282a285b7) (w 0x18b41f58579088a 0x260c3b4873109aa 0x2e8c059431f863e 0xfac28885191a36))))) (q (q (w 0x125c4c1837d0106 0x12e45d143c3863e 0xc7c31b8362880b 0x18fc2ce444787d6) (w 0x118c071859c88c7 0x118a0e6c183039a 0x14240e686450d02 0x15c18780b30a06)) (q (w 0x288c1b1848500b6 0x125c4c1837d0786 0x119422383eb02a2 0xdf40418445063e) (w 0xfac18f84971306 0x260c1be80830892 0x15e18f849707d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,138548733771828),(2,968384434092179496),(3,51509329287318229683830175380585627652),(5,1040451924875559059),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,75262421497074844980879473),(16,9298280527665604337704),(18,119997989129282645867962438),(19,84634842762101855451463685),(20,1315075283132653581),(21,6494015113552253222964),(24,515044718533180521813973803150),(27,492750914984585657365360345113),(28,2040039),(30,136901614182452),(31,139102582915100),(32,963871485595402292),(35,16711606397),(36,1261048030455603207),(38,22016266024189776556209862314602907630999974510617),(43,16107774105),(47,2576165633193640807843323214888985),(50,14647043593583743614985),(51,16979533911),(52,314473343895708103674589061145),(60,129757539770420),(61,828762947891413044),(67,117658012811350),(71,3579091728799551922196),(75,8523620383),(80,124809469681817),(81,1585320400987480137),(82,59243416400319521383055493),(83,1135044006570106920),(86,563003285104361501),(87,14462598659850004193286),(90,596749970605233053198351302801),(92,1351806),(93,532374972757682964120619630737),(95,120410952949913),(97,13023761630398553096200),(98,9335092916379678318617),(99,1966243),(100,1135039061654339780),(102,569512871704852527901645709457),(103,38387564173825980926386238),(105,1002816059322052934992117514246),(107,67405289081771194986889352),(110,64987400661665223802011784),(113,77682782190751096734187673),(114,572019281995726879),(115,235851754315793),(116,21103948867120188807617410311779491865),(117,15503646772),(118,136903560601686),(119,34088887443478),(120,1035951624051941576),(129,1033125766064871882756),(130,207266465562679),(132,84122639949876),(134,968361341596360756),(136,10000425012),(137,4685909891718528180241),(138,8301967165713808564359),(140,623989487578775872821441773716),(142,10268876852),(143,756691059061342248),(144,113945944480637460815675440),(145,10000310324),(146,5756068780064155664437),(148,2454434027395512070339127830323204),(153,29319661219451688064376857),(160,16979574880),(161,212945636025492529259076435972),(163,53171695959886790715772456505453125661),(168,115462211084441),(172,12013690932),(174,381133865190024195672912568119749062631442),(178,702645114753835061),(179,7895918115861831000198),(180,1134999475543580712),(183,614085662597662345131018608665),(185,549710363957796167558068674705),(188,14429618309),(189,1441220607818932253),(190,6789090952890425581620),(191,7785431330393947185205),(194,4612154417530397589509),(195,436889300056219665),(202,63473212942080005791004776564813037634),(204,72543814246074809807569031),(205,60450940024156627608608793),(206,175930383761463),(207,436900846740488214),(208,31435650401716857226207240),(210,1040442027995627655),(211,207266465456159),(212,4169401032363879858193),(215,15975150599754777567237),(217,175926021529617),(219,4685968447862754172969),(220,10537312308),(221,34155954870289455863029782),(222,1335320),(223,68723436609558),(224,68177841971287),(225,711652309847171095),(226,999917325649092740),(227,13154541620),(229,53332421566534),(232,99143871166973854233985028),(234,123706333405224),(242,725163659088871452),(243,480495984145638690157464497096575884378137),(244,72845455256526777952116878),(246,421967749017621098016838501415330152333316),(247,548888),(248,122060220391571),(249,279807093712908614959100010513),(250,175929444237329),(251,138550814466100),(252,1116972980930379901),(255,49187358565168813515078392299078606852),(257,3468379728163981434902),(258,1315079681447600132),(259,95119098552372),(260,89464311009554755215458329),(261,92919806599220),(262,11342749748),(264,11611185204),(265,175926021693485),(266,11074052148),(267,774711505958502453),(269,4685981958111276490793),(271,92369513840680),(274,463924094242054217),(275,21103786607845173868458687461235007513),(277,4464575984432985858073),(278,10847144907794660253702),(279,10847144912193109417990),(285,11807303344999421419545),(286,138555175993397),(287,1040455772629491847),(288,138555176222816),(289,1085480223628533929),(290,130302598029444),(291,1035923583082487942),(292,1035942826683719814),(294,279803768539683866969412804633),(296,132505581248713),(302,10920981455022487576612),(303,1080987620258488521),(304,4685968447312595968073),(305,37783101155903134801010710),(306,76170591758966841065111705),(315,14906410433264648798261),(316,311992928758686608703401328670),(318,138555177050236),(319,446499651663900788226638423720145010892808),(320,1121500773102043188),(321,1720444884026351671),(323,53332622671920),(325,4685689184548448026632),(326,102266259734690),(328,126457260597391),(330,136901614051380),(333,463910897484767239),(336,119696643221691613122756674),(337,981900731069595794),(339,828760198978109492),(340,4464440867097980248089),(341,381133864703174556804201245064295560175634),(342,7647000798266015343767633581645849),(346,544992731194359816),(348,13208337187766832455727),(349,1052357243690982083009507156015),(350,9482761492945477427240),(351,855785096552300596),(352,1134999473396588649),(354,936862535437025415),(356,105016045478050),(360,1013428127752904839),(361,4612194978516494172189),(362,572017632325910590),(365,111225344837137533896089641),(369,16711606425),(370,175930249420817),(376,9187442411392362676277),(377,12618509805649872535639),(380,99135717629532080812924953),(382,8080642276071874658451),(383,1540287703248461831),(384,846777896961998900),(385,1139543212379816142),(386,12282388532),(387,12550823988),(388,136901614297140),(391,16980508878),(392,572010484359159839),(393,905315894011396149),(394,130870057134768111030018056),(396,270242367599198216),(397,101716839407668),(398,4169459609948582821929),(399,14161617049),(400,103916265316404),(401,101715899752500),(402,1139511872137003060),(403,846774597487591476),(404,846777896022474804),(405,101716168220724),(406,101717107875892),(408,2292169806060729590862042806558728),(409,1135030266031120540),(412,101717107744820),(414,842263300809064500),(415,67705675641564158260658224),(416,572013781551865897),(417,139100906020916),(418,569514685130579030131716055190),(419,1121500773101920308),(425,833265997897203765),(426,139100905775156),(427,1121499673590530100),(431,1121496923536261172),(432,9335174015813023883304),(433,115461875507252),(435,118210654576692),(437,828760199582089268),(440,472950223541155074972583215240),(441,905331288449286279),(442,138555311210685),(443,1013428127752880263),(444,92367097618472),(445,14094540948),(446,131951194325124),(448,122106193763037307189305397),(450,1842040974185308206),(451,1139514621251829812),(453,129755526799412),(457,307041168527758110209454997532),(458,828762948495392820),(459,1022418281489924148),(460,1139508573870653492),(461,824251650474549300),(465,6652887863591398307536650763288580),(470,175930383753245),(473,4685981958111477760031),(474,7932946729590055813172),(476,14093884489946221633567),(477,72544072572557129944342660),(479,277330607474187983474303238160),(480,1134989028707237940),(483,31434764813871285134458897),(484,968387732626989209),(489,132506654711860),(491,1540300898059345987),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(498,123709756727446),(499,115462210887732),(500,756686660007526440),(502,3837386676580274069545),(505,532377689335602946719101558809),(506,118211594543127),(510,108210962388052655999623236),(512,12617996332615961337863),(514,7637857377802727260295),(515,1040455223410835663),(516,12027664488512367419398),(517,594257162724064806676216750104),(518,138552827101237),(524,4685968444011242053657),(526,950367284790067253),(527,569519521350397852855865434266),(528,118210989957172),(529,100616656551988),(530,1035941177416278150),(531,1035945575865442438),(533,828762947757178932),(534,1085494518420717773),(539,16107815069),(540,846777896961876020),(541,72845713664088188186992745),(549,15053020595190753755202),(551,923326993851793540),(552,932334193106534532),(553,896305396288897076),(554,572019281996030039),(555,986377388634980484),(556,16711491636),(557,100615582687284),(558,122609976516767),(560,828762946817654836),(561,140754400772149),(564,72542338294853338922098740),(565,74961628604443122408546329),(568,103366375317556),(570,1441221703438245905),(571,7139670653093377691281150787502084),(572,1612345848116158543),(573,1139528366891671624),(574,14906410425567597264951),(575,38387564205347329960124464),(577,176480139853879),(581,1135039061184553108),(585,124258303909940),(586,9334737104521325355032),(587,115462211051653),(590,84631596599089313817501704),(592,1040449725516685447),(596,140754199715892),(599,4575283464424686731308),(601,2271892347914856037619194541916176),(602,8855374014617151094836),(606,138554572144693),(608,1116976828280987700),(611,9150598490336890331256),(615,1860056472676524094),(616,12349120564),(621,1017921279200624693),(622,9334597495682864062516),(627,968361341193584766),(628,7748727289405614060789395989651518),(630,5756068781163868618805),(631,1040455772227010695),(632,423386198426705951),(633,4169401061504629309457),(634,34155733495824480477560849),(635,846777896962039860),(640,108206203155103788065808425),(643,103366442246196),(645,117658012852310),(646,14093884491596093415511),(647,9298280511165211934744),(651,131951932645510),(655,4685909891718998056985),(659,1035946125218201747),(667,824247802922213428),(669,8855455057966611349556),(674,986396080735313973),(675,81922609283096),(677,9150598493085333971064),(679,235852828254225),(683,101167016222772),(684,950360687451996212),(686,1585320401457242185),(691,138551887462453),(692,138555177050165),(693,16711606324),(694,138546787024920),(698,9187302795410364612756),(699,1135044005563695158),(701,103365100068916),(703,572010482681241625),(708,4888652519338559649412119413268620),(711,14429659269),(712,16711950460),(713,4464580462740624277521),(714,100616656429108),(715,139102582997078),(716,4169292956419257212948),(717,117654187327541),(718,138555109081141),(719,129757540466894),(720,9150598480985404145777),(731,210015244632123),(734,152458630924802334858062705820768063848457),(735,1819524075560099884),(736,436889297707237393),(737,2693494877130267500564),(740,309519165997544756919495245870),(741,532377689667675874589113917465),(742,623996742055967701241324044340),(746,8855265905133464199280),(747,118210788663431),(748,7933045821429597528223),(749,423386195674996755),(750,1135039063399170220),(755,14906410433264178602025),(758,115465919361877773749305422),(759,55616491349508640773226512),(760,110628150043578852197384247),(761,16913465397),(762,15101255881),(763,7379517332449589927959),(764,38387232159432808824184840),(765,1080995316638531785),(766,206716307038281),(767,131407076245678),(769,9297717512285737893918),(770,140754199961753),(771,8892312538760843690117),(772,1080982120351064196),(775,572010482547023901),(776,279253417023741974),(786,1396172513025007638),(788,14429757573),(789,1261030437598470149),(804,1121513966301528118),(805,1139547611096883252),(806,279807698175895012607363719185),(807,138555311210682),(810,111225861386504545709457449),(812,1261037035473543173),(823,210015244632119),(833,9298280511169976664088),(834,1261048030589820950),(835,252565762797351157964002607108),(837,9298127371192272715900),(838,4686017992406055067679),(840,1823994134176776196),(841,120410952949910),(843,855785096552194183),(844,163286000001062),(845,58492522465415955934092620724577951773),(846,31435871731111196889497625),(847,15167946885),(848,11843318661460032880688),(849,118210788794515),(850,14456814951072598404406563834676953092),(851,188022998622275),(852,138553499181212),(854,3547409),(855,66527433310268),(857,132506655056079),(859,1139537163924217958),(862,1261030437329993745),(865,138550679355445),(867,3514649),(868,3547417),(869,3350811),(871,31435023117833409453539336),(873,3514653),(874,3547421),(875,139104395796628),(876,206716306792489),(878,3252517),(882,1139533865389334624),(885,270242367599198228),(886,3481897),(888,3547433),(889,1769972931565568044),(891,1783483730447679532),(892,14499618272979467206722),(893,1819512527466643500),(894,1842030525603495980),(895,14942340130748496445506),(897,1012738319093439244299231444996),(900,3449141),(903,3547445),(905,1121479876541849624),(908,3547447),(909,123708883927080),(910,111225861386506744732450857),(911,4685981958111478079561),(917,3547457),(918,3187015),(921,3318085),(923,8191322758108935544991),(924,227057674862647),(925,860288146155643045),(926,10330568524685056909337),(927,436893145997950996),(928,3449161),(929,3481929),(930,123707272380444),(932,7181353014),(934,14610298737421724516418),(935,900800198816596040),(936,1134987379439861884),(937,80273342496894),(938,100615985537171),(940,3449175),(941,14130714927699797540944),(942,1040455772696813703),(947,6490650879657268016648745268994077),(948,1646755),(951,963850593599782998),(953,3383655),(954,14130701413602044862537),(955,3481959),(958,37480722203628425615786028),(959,572025878662783007),(962,819735405523927094),(966,3481969),(967,1035908187637710950),(968,8301967182756440096913),(970,684627416702812184),(972,1585336894332985417),(973,9298289543114351247546),(977,1008886589873487968),(979,563012083076530217),(980,2213847999418284015624),(982,4685981960310971154480),(983,69825498374175),(984,1134987379439861813),(986,34155991511547983381561352),(989,725163654659670032),(991,170982581846071),(992,1035937873914699881),(994,1135044007576961048),(1002,13577884560991651110985),(1009,9150490359409638965264),(1010,1135039062661013700),(1012,31433842382079911780335633),(1014,74960817064825511073480744),(1015,132506252288136),(1021,66527433597008),(1028,1117012568181407864),(1033,435607954930828453738943761955108021256198),(1039,16711360564),(1044,14942159953224739758086),(1050,711649014467035166),(1056,175924880678941),(1061,9335034404227260162210),(1063,1035937876733272169),(1064,1441220602986995729),(1068,9150409303414520447096),(1069,8043748802220925706402),(1071,1265559328744988697),(1072,138548666638360),(1075,12618036865012607426579),(1079,13208337187765825708079),(1083,136354543026296),(1086,968358042658701438),(1088,4685981958108994789424),(1093,69824827285535),(1099,175930383654953),(1117,1396163716931960851),(1124,7261558255355645797758816974585919),(1130,1860056470931300377),(1137,31434764813864688064708625),(1138,968375087236694163),(1140,981897982156013608),(1144,1116972980930379896),(1146,936862535436804231),(1161,15089733919008555704326),(1168,15089828501747556081668),(1174,572008833883758614),(1180,139102047010951),(1182,732948758678933967724783665156),(1194,11990775497364351410180),(1195,138555177173216),(1196,139104864895004),(1197,33854018585804027250196524),(1198,562984041973194790),(1199,2892057),(1203,16912465973),(1204,3468379737509561810952),(1205,31133418915280303409061913),(1206,3383639),(1207,2810185),(1208,3383607),(1209,2287643984011888607240),(1210,279253415144636436),(1211,1720444883153903647),(1212,3416445),(1213,69825498415135),(1215,130857387319462),(1216,1720444884228038718),(1217,13490135187),(1218,549700692145365843257385468049),(1219,3468379729265103708185),(1220,31435023117833409453522952),(1221,68726724886557),(1223,3383679),(1224,689133764974657566),(1225,16980230172),(1228,3837107434709196111889),(1231,3416349),(1232,257509664014224383754369138696),(1233,14430011540),(1235,34156213156237184156172336),(1236,210562987049040),(1238,111225640025578959729721392),(1240,139104396001476),(1241,968389374981496855),(1242,963862685744357416),(1244,1396185707164606511),(1245,3514721),(1247,176478126587984),(1248,314468810091802611547632033836),(1249,1062275868309898563590751469634),(1251,623991300413729154540505931863),(1253,999917328266420359),(1254,9298194951023394496617),(1255,8486403093895547002934),(1256,2629943),(1261,34156213174255431560249392),(1262,9298240003512342618217),(1264,1855545175393943625),(1265,262470492037476332793191841836),(1266,7932928714643804070023),(1270,111225344864155832655675433),(1271,15238145580165746843673),(1272,262463237855234218180017823750),(1274,436900846270660656),(1275,9298239987019668201577),(1277,3416373),(1279,8486403077402872586264),(1281,1040441469917642804),(1285,945851176566060885467527635054),(1287,1445725306958438462),(1288,227055460081686),(1290,175930383663135),(1291,193520556679241),(1292,20871364668),(1294,227052842434582),(1296,138553900974133),(1297,14094508180),(1298,210015244443679),(1302,8265109703064537825376),(1303,14899929238),(1304,1121498015665127448),(1305,138548666081304),(1306,247718872306884616),(1307,8456151068),(1308,4685720713594532995080),(1309,163279154610184),(1311,170432825581606),(1313,4169401049956065902600),(1314,69823015346214),(1316,89464347903039054343880729),(1317,2629929),(1318,235852828254281),(1319,15168250020),(1322,1017933926738911410),(1327,69825498636358),(1328,175930249445405),(1329,175930383761439),(1330,1720444884228038750),(1331,8855337975369738035254),(1332,4685981958111276752969),(1335,3837359660480806305800),(1336,31435650401713008532832264),(1337,1121506268646277172),(1339,210560637919270),(1340,572008833883758630),(1341,69826370830391),(1343,76171182140342292813521032),(1345,3449129),(1347,2150116177182228783602249391816713),(1349,1540300898059345990),(1351,175930383720496),(1352,4169401049957139685398),(1356,67102098387169056237207694),(1358,139102046715944),(1359,3514711),(1360,3800421130838347161622),(1362,69825297047590),(1363,4685981958661636284457),(1364,314470926191642825358326612016),(1366,53332622688316),(1367,193521630584905),(1368,9445818456959444705440),(1369,136905372737720),(1370,572019281995685929),(1371,3514697),(1372,257515709381291302889053274120),(1373,34155733401264832295256072),(1376,15237582618668124790857),(1377,932355636938735751),(1378,123709488029855),(1379,544997684298915913),(1380,544992733543456799),(1381,279807093712985176152765308945),(1383,14899929286),(1384,31133049917337438513209366),(1386,14430027926),(1387,99136086609449551411879961),(1389,3837359660480806289416),(1390,7932928714642126086279),(1391,114362699776135),(1392,139100435169308),(1393,4169450606599229538352),(1394,1157562001888608368),(1395,69521167673658756234920070),(1397,9150553435095270719608),(1399,60150848751903525773131908),(1401,900799097895395409),(1404,8892366584155731239077),(1405,18858385488),(1406,436893145997934600),(1409,314470321470415540720478142508),(1410,1751936540138848260),(1411,4685909874125201203225),(1412,31433842382078812268707848),(1414,1261038134985170951),(1415,3449113),(1416,2629913),(1417,136897654390896),(1418,563012083076374557),(1422,15237582615368918556697),(1424,828750302635278469),(1428,1612398074985766950),(1431,1035937873579024425),(1434,7647018130941633363885791708913672),(1436,16778936483),(1441,1080943083862237225),(1442,1139543211507302604),(1447,1445725306757038142),(1450,131951059410985),(1451,69824827088918),(1452,8855121781692070961176),(1453,117658348167263),(1454,132506319429833),(1456,9187302795410767290516),(1457,7342659925882862485639),(1458,1135007172124975158),(1459,1135033560404377661),(1460,1135017067729715261),(1461,122060220809351),(1464,1080973869852729385),(1469,981899631221940350),(1470,14647012062339038109700),(1471,1720444883154198590),(1472,123314603042287727034376258),(1475,193520556793887),(1476,175929444237353),(1477,1657386792460812336),(1478,138553498476640),(1481,25703489630),(1482,1396149973036507155),(1484,193522570109019),(1485,1157562001888510005),(1486,38387195238940657974698025),(1488,66525352976425),(1490,9150589481488032718968),(1493,1720497661725778023),(1495,122060489285767),(1499,9150553421901131186296),(1500,210015244132399),(1502,77380144848943670346965168),(1503,14899929111),(1504,9298127387684947132540),(1505,1612345848115683335),(1506,13209454081026391023695),(1508,193521630584849),(1509,210015244607582),(1510,114362699792520),(1511,130857387614409),(1513,15237582624166085664855),(1514,175930384293947),(1515,19949194611138482535448580),(1516,108312969494662),(1518,10920940888539839766533),(1521,544992731194376212),(1525,7932955736241568268447),(1529,1396146123605008409),(1535,194065480204296),(1536,1819512527466668073),(1539,238052791263291),(1541,1116978477884440637),(1543,968389382095954055),(1544,25703202876),(1545,886432171444096440866301599782),(1546,69825297104956),(1549,279256163923689480),(1554,139104865599608),(1557,139104396042404),(1558,9150670547930928717944),(1562,12101951378659562012680),(1563,4685981958111478136912),(1564,170432825581590),(1566,122408425186410819356295234),(1567,119688342092277903713206338),(1568,572013783833567279),(1569,38387232159432809294143496),(1570,31433842382079911780335624),(1571,14093884491595690663998),(1573,7932987261437885997188),(1578,10330568524684251570193),(1581,28991823952),(1583,572010484828921878),(1584,114362699792517),(1587,3800308532600855928854),(1589,31435871618512959398289416),(1590,247724370334834710),(1591,572019281995743280),(1595,572019281996030046),(1596,139104932995256),(1597,1135044011402985656),(1601,16980582641),(1604,170427993546777),(1605,170431214968879),(1607,4685968444013859700798),(1610,138555311210687),(1612,1585320401457192977),(1613,828762947890700311),(1614,1035950524204638342),(1618,8818579612809165349060),(1621,544997683829129289),(1622,69823015346198),(1625,8486470657789723353222),(1626,8486470663288422318214),(1627,122060220211335),(1628,828749752879423623),(1630,4169459613798484279344),(1631,11437553330685045162015),(1637,1080973873006977129),(1638,15839584420),(1639,15839584452),(1645,402924898390401051614844615763555439157284),(1647,1544804498760589406),(1649,118210789040263),(1650,53332421566486),(1652,1540278906014588953),(1653,137454457340082),(1654,13577312605488242360361),(1658,8523395679382683246727),(1663,206716307120201),(1666,8191322758109539254407),(1667,16712081633),(1668,118211594543254),(1678,1080990362527146057),(1679,4685936918815998140441),(1686,999917328669073543),(1687,15503794340),(1689,15839338660),(1690,139104327958556),(1692,175925551824927),(1693,14899929223),(1694,139104396001444),(1696,4685981958109129048105),(1697,9335133426783810166805),(1699,1720444883154165815),(1700,14093884491596093464663),(1701,14430052500),(1702,16980582625),(1706,1135039063399170237),(1707,1945624865596563518),(1708,4685981958109129048112),(1710,1720444884026613847),(1712,4169432588350818664456),(1713,193522570108959),(1714,572010484828921881),(1727,123160269275294),(1728,963860487056572488),(1729,9298059812248247607377),(1730,1085498366040055973),(1743,1040455773166313607),(1747,170978085101599),(1749,139104864895072),(1755,1697926886091186270),(1757,1720444883556900943),(1759,1396172513494884393),(1761,4685864846374794895368),(1763,12618144960200965808201),(1765,4686017987458655248425),(1766,130857387704391),(1768,262463237744567271133242507268),(1770,1540282755446136851),(1774,193521630584909),(1775,572004985123242009),(1777,1842030525804879918),(1778,1860043277261791305),(1779,1445712111543705673),(1781,1387137825308483604),(1782,936859236700463249),(1783,139104395755684),(1784,31434764813864688064708633),(1787,309517049676330112222436499502),(1788,9297870650066969813079),(1794,6004063715513162776193889242218504),(1798,1819512527802261548),(1803,828750302635261975),(1806,1819512527668027438),(1812,860288145685758111),(1815,8264965591174996852832),(1819,8301863596116719902868),(1825,9150301217023463555192),(1826,1085494518957334694),(1830,139101643276316),(1831,67102098400679855119319182),(1836,4169428084752130891798),(1839,4685909891716514758676),(1841,132504910110884),(1842,8486466154740724072582),(1850,508960090515554321),(1851,14906410433264648798268),(1852,14093884491596093440031),(1854,1116958684795887703),(1857,1080990367828746281),(1860,15502729255),(1876,549700692145365843807275499662),(1878,9187302795410767290504),(1880,500916249433740749382464885348342799106089),(1881,75262347457872778935148598),(1882,1261055727171215367),(1885,111225861422538290866479152),(1887,1080990361453142057),(1888,1261048029516038161),(1889,111225344864159680141066285),(1891,207265525932105),(1894,1842034377115516977),(1895,8486511172590022500448),(1904,1080990367828877417),(1905,139098421690392),(1906,423386195406520339),(1908,544975689837912084),(1912,2292174757820739162940198124306436),(1914,1819512527667970077),(1916,139103254085660),(1917,1860056471602651158),(1920,10920940906132227260433),(1922,14631420101),(1923,16979329052),(1924,66528037576777),(1926,423386198627786759),(1927,4169401061504159547433),(1929,71939609054679745840750600),(1934,1116972980930379829),(1936,9150485859658302169097),(1939,3800421132487614603286),(1940,77380144848951916751347888),(1944,31435871731111196889522201),(1948,3800421132487614603289),(1951,4219253766397522424581977686638737),(1953,66528037273641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543380 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112421f808307b5 0x111404c84da8167 0x260c3b483db07be 0xc7c24b83eb06c6) (w 0x60c20f80e28133 0x288c0a8863f0c8a 0x144c2848503034a 0x2cc25b8465002a)) (q (w 0xc7c3b48983092e 0x15c0418445082e 0x54289859d07d6 0x12dc23283630132) (w 0x260c18f84970166 0x18dc02b876907d6 0x15e1f5831f06c6 0x118a041cb450a51))) (q (q (w 0x19142ce40998c2a 0x2ce04c8d3304d2 0x2ca071c0ed122d 0x288c019809b0c6e) (w 0x12dc04184d50a26 0x10fc23284c90996 0x2ce02b83eb088a 0x94429085130105)) (q (w 0x60e28d86e482a3 0x32e2b780cb0c45 0x244019817f1445 0x99c10b417f87d6) (w 0x112404c8580839b 0x352c1f580330076 0x2666a58769038a 0x191457c8243042d)))) (q (q (q (w 0x112401a859d1cc6 0x140c29483331cc6 0x17d420a81510132 0x26631b80b307d6) (w 0x39946c281cd0c3d 0x314616803b091e 0x144c36b85cf184a 0x1ffc05983eb0be6)) (q (w 0x26431b891700ae 0xec6f7859c8077 0x186a01dc63707d6 0x341c35485cf0ce2) (w 0x3994213843d091e 0x2cc04c803b0072 0x1fbc294403b87d6 0xc4c316808516ba))) (q (q (w 0x5942a28a230dae 0x15c1f5803b0012 0xf7425b88f48077 0x1da426b82a3083a) (w 0x12dc162409987d6 0x191c78e40b3802a 0x132c30a809b04d2 0x111421f8a4f0af2)) (q (w 0x288c08783db07be 0x2cc02b87690132 0xfac01d85230a2a 0x2640bf86068133) (w 0xee1f5803b0a2a 0xa8c059849308a1 0x148c51185150c5a 0xec0e387690372))))) (q (q (q (q (w 0x1324041409987d6 0xf6c2278451087e 0xfac01d81c70ed2 0x130c56f40838132) (w 0x18b41f340998166 0x26404140b38926 0x20e01d80b307d6 0x2663fd86350581)) (q (w 0x1f444488ecf0b25 0x26624c88610132 0x38c4928a5f129d 0x144c28880570132) (w 0x2b7c2658a2301e6 0x2cc22b8b6b0ae2 0xec28181c70ed2 0xfe404184d507d6))) (q (q (w 0x185419185808133 0xaa071c63f0c8a 0x17404c838b0c32 0x115c56f80e300a6) (w 0x288c0e387690166 0xfac01d808309aa 0x1b2462d8ece80bb 0x12644308177056a)) (q (w 0x43e57d86bc8133 0x1fb43ff89250fb2 0x111403080850132 0x15c2b880e300ba) (w 0x288c07985130a22 0x2b7c265849909aa 0x1da4059808308ae 0x1761f5803b038e)))) (q (q (q (w 0x1f6444d810f0ffd 0x266444e4099924a 0x18d42b687db0582 0x1854323809903f6) (w 0x293c2bc820d0646 0x2b7c24c84cb00ba 0x144c22b8a2301e6 0x2cc041851109aa)) (q (w 0xfac3b4803b038e 0x1b945c6403b80ae 0x144027835080bb 0x16c5b1404f8886) (w 0x444478404f809e 0x249202dc4230b2a 0x1fc20240838a3a 0x2ce292859c8133))) (q (q (w 0x288c29185250191 0xec1f580b30372 0x2e240fa87e28193 0x5dc36387290712) (w 0x324411806101fa 0xec4a380570ffe 0xdfc09c831881c7 0xbbc3f6857b119a)) (q (w 0x214048820d00b6 0xec4a3889b0fc6 0x16e03080570ffe 0x2f22048c54f0e51) (w 0x6a425881ad0186 0x246175809103ea 0x26ec061cddd08ed 0x2c2407d86ef026e)))))) (q (q (q (q (q (w 0x24c42d387b504b6 0x15ec1b481fb01d6 0x1ffc49d88ef0a0e 0x43e06c82eb0496) (w 0x26ec3158eb50185 0x2e243928729161e 0x23c406c810f06fe 0x2443ec808b00fe)) (q (w 0x18449d88ef00b6 0x15c3ff80c91046 0x16e071803b128e 0x167203fcd49129d) (w 0x71c0708d09184a 0x245c6a584d307d6 0x11ac466408b80b6 0x22c1be8c0f196e))) (q (q (w 0x245c6a584d30066 0x1ffc01d842900b6 0x16844a6405b80ae 0x249401d89470a36) (w 0x167202dc05b0117 0x4441be40918a36 0x30e01d8d4b0842 0x146c43b84130b99)) (q (w 0xec288825f0882 0x1a6a070c05b07d6 0xa1a071c7290ee2 0x226c17581519cfa) (w 0xc0448b820d06fe 0x18c426984df0ab2 0xec4a380e1124a 0xc041bf815082ff)))) (q (q (q (w 0x377c4a74151860a 0x251c1758151119a 0x1ffc07089250076 0x2c3c0ae415180ae) (w 0x1bac39285c7025a 0xe445308b15050e 0x1f64202830f129a 0x4440d4882311e2)) (q (w 0x54407981b90246 0x16c49d88ef07d6 0x15c3ff80e1124a 0x54601d894705d6) (w 0x272c0938c6d1089 0x23340b7822109fa 0x105c0d28c0f1262 0x54448b8d4b0186))) (q (q (w 0x1ffc1f5842905d6 0xec4a3805b00ae 0x11b453f415182fe 0x54444d838b064a) (w 0x54602d803b07d6 0xac091837311e1 0x355414f83270af6 0x23c2015c46d0bba)) (q (w 0xc9c2bd81231586 0xac0aec661184a 0x8341c58a4f0c5e 0xae02d803b07d6) (w 0xc9c0dc8b151045 0xfac0ae894d1aaa 0x226c02d803b128e 0x57623685c50056))))) (q (q (q (q (w 0x182c16186e3045d 0x169c4148c5504a6 0x1bc4356878d0182 0xbb40f981a90d92) (w 0x1f643b8876b00e2 0x110c24c84b90aca 0x30647780430826 0x12e43ec8071021d)) (q (w 0x15c3ff802b1136 0xec4a380e1124a 0x18c0358ef080e3 0x34416b810f15c6) (w 0x24c42d38acb0fb2 0xfe420884910396 0x14ec06c80710886 0x245c41182450182))) (q (q (w 0x17746a58c250a4a 0x84419183210ae6 0x1da40ae81fb042a 0x23bc01d894707d6) (w 0x16c49d80570ffe 0x226c070892502a2 0x1c623685c50056 0x306317831b149d)) (q (w 0x1fa087c67f0cc5 0x12642b28765131e 0x1fe4a389251262 0xe7c39084cf129d) (w 0x109c411804f14c2 0x13e4988947086e 0x1d544a783b31089 0x13c354841306fa)))) (q (q (q (w 0xfe479888cd05d6 0x43c4a6807f0886 0x24c46a585a7122e 0x15c410a83230642) (w 0x1c42bc85810c4e 0xec4a383eb0182 0x54402d80570ffe 0xac44d80e1124a)) (q (w 0x13e04889248057 0xbca038c59d0055 0x25b43b885630932 0x22c02d86bf0d92) (w 0x1c3436981b480ff 0x8c00f8389062e 0x208c07f807f02ee 0x15c01587ff0192))) (q (q (w 0x1b1c36480e2803f 0x22c73e801e80ff 0x103c27680dc803f 0x245c6a58c250a4a) (w 0x15c1f5801d003e 0x76038802b00b6 0xfac612840f0889 0x67a00fc07100b6)) (q (w 0x2f32060c3f91cfa 0x7c48b80c100b6 0x126439f405b8116 0x149441180fd00b6) (w 0x1ffc038802b0116 0x4dc352405b80ae 0x5c40bb8b8903ea 0x32441180fd0712))))))) (q (q (q (q (q (q (w 0x7401588ef0852 0x7c48b80570ffe 0x1afc390803b128e 0x35744e187288183) (w 0x253c29a85e104ee 0x4dc09689210d22 0x23bc060898f00b6 0x251c045801d1276)) (q (w 0x245c06289310076 0x1ffc038802b003e 0x10b4474401d80ae 0x223c665884f0876) (w 0x18d410f401f86f2 0x14ac39b888680b7 0x32ac4168069006e 0xde44a868d0b5e))) (q (q (w 0x18d444e8513003d 0x20b40268a9c803f 0x18f403481a7110e 0x227c01b8899003e) (w 0xde444784d3112a 0x22444468635113a 0xde02d880b03aa 0x22742698d091539)) (q (w 0x69c416814f0c6a 0x1f9c0ea88910c7a 0x227c1bc888f006e 0x103c002401f803e) (w 0xde44478005953a 0x7e00f8635113a 0x13e201bc5551539 0x226c269803706c2)))) (q (q (q (w 0x320c44d4037803e 0x183c405404d803e 0x39e202dc11f07d2 0x226425580719352) (w 0xe4449853d009a 0xdc416801f1136 0x146c448889f111a 0x227c02d8a22809b)) (q (w 0x134c02685f51122 0x323a026c037105a 0x141d8888d0956 0xe444988990bc2) (w 0x134c0268b6b0a56 0xdc416801f1136 0x2244168871a800b 0x320c02684d3000a))) (q (q (w 0x1644f801f1136 0x29ec4168ac5110d 0xaf428e816901ca 0x227c683863f1132) (w 0x224c00280211122 0x1600f889b0072 0x178453d8047110d 0x7c44d80391126)) (q (w 0x7c683889a8043 0x5a2010c0211132 0x227c32880210a3a 0x8600f889b0b22) (w 0xde1d4813d0c21 0x11e51283b11821 0x224c6418c771131 0x7c44d80a70072))))) (q (q (q (q (w 0x844488005136a 0x8441ab4005913e 0xc241ca8387051a 0x8610986ae803f) (w 0xf2a026c03901e1 0x3cc193405b8b7e 0x29e02b88028117 0x12060c5491011)) (q (w 0x1a442f340c99b3e 0xdc41a440dd8cb2 0x1d34259802481c3 0x38e01d87f0804b) (w 0x1ffa02dcef500b5 0x11c400240e58c6a 0x4ac09a8b0481e3 0x243c55a8914821f))) (q (q (w 0x12c0a1411f8072 0x3fc03587a88097 0x1dc51d820881ff 0x1b45be82a0827b) (w 0x26ec0bb8171142e 0x12ac17841518d8e 0x1417585a7197a 0x243c64189150bc2)) (q (w 0x1914184891b0072 0x47c48d415d8b2e 0x140ae88c1023f 0x1d6c334415d9906) (w 0xdf40ab816682d3 0x5720abc3470502 0x3b447d416788b2 0x1fcc113864881db)))) (q (q (q (w 0xe4487863b010e 0x59c076891111ae 0x320c48a815d1236 0x2b52076c1670b36) (w 0x9d4002415d80a6 0x5be317830082cf 0xc020bfc20d0009 0x564153419f8c62)) (q (w 0x54c47841098212 0x67c27d41a58292 0x14e0a9818f00a6 0x67e46687af1089) (w 0x120d6c03b11f9 0x88455c40818102 0xe40a48526838b 0x73638f88c48293))) (q (q (w 0x18820eac057117d 0x9c400241f38ba6 0x836290893883eb 0xf441d282e10df9) (w 0x84e44b8de30796 0x3aec4d6845f095d 0x178426783af078a 0x16942d78930843f)) (q (w 0xe1c11880e0845f 0xc141cd84390066 0x3812019c20b065a 0x10ac1b581fb1c52) (w 0xce423040e1860a 0x91603388168487 0x16ac128c0eb1079 0x146c4234253800a)))))) (q (q (q (q (q (w 0x9462d1825084cf 0x182415f839f099d 0x180441580331092 0xe7c30482be84d3) (w 0xbac1bf83cf0872 0x20f413480051e86 0x1e843cb872b01d6 0x180418282510c7a)) (q (w 0x9a622c800484a3 0x94612886451089 0xae4396849f0811 0x81413c86db05b6) (w 0x8c14b8063043e 0x1bc4524825504b2 0x1e743c687970ee6 0x1e8439583cf06da))) (q (q (w 0x8e17585b10c7a 0x18240b882150115 0x8c10c8351024e 0x1cac36483cf073e) (w 0x3d0c31e837f0f42 0xbac2d880eb107a 0xcb41848005108a 0x1394133883b04a2)) (q (w 0x211c41f8305065e 0x15ac42240238c02 0x211c011883900ce 0x18e1848c788047) (w 0x22e774803b106d 0x20dc3428bc30285 0x201431580f50076 0x1e5c36487730a4a)))) (q (q (q (w 0x3ac31e883d0f42 0x140338833065e 0x22c031884504a6 0x210c0318845000a) (w 0x11c2045c8470046 0x20d40ad8395070e 0x22c19689e50066 0x18c42280671072)) (q (w 0x211c41580231086 0x3ec0944023860a 0x2e8446940339dd2 0x22e03388c080c7) (w 0x1d441be8d0703f1 0x2f641ef837d1a7a 0x2f6469e87b08253 0x2ce20fcc37d07be))) (q (q (w 0xe414484d30f36 0x347c1848854840b 0x1e8c0fc875303ee 0xe43c781bd0252) (w 0x34f43b482050ede 0xdf41ec83df17b2 0x18d469e887e8253 0x2f641ec812911e2)) (q (w 0xdf2094c3df06fa 0x1d4409483df1362 0x138c292812483f3 0x8166208e1c824b) (w 0x31210fc4c904bd 0x155469640c582d6 0x94e01c852684a3 0x10b20bec18102f9))))) (q (q (q (q (w 0xec2454181889a 0x6e1ae801a84ab 0x130212fc0c70775 0x31c29d42678072) (w 0x9c63b4884a818f 0x6da0d0c5330341 0x12c427942758b56 0x32e26680ca84ef)) (q (w 0x120f6c20103d9 0xa26323827986ca 0x12103c2070009 0xbd4002429786b6) (w 0x24e0498004853f 0x12046c08d0009 0x1f400240898112 0x216042800480fb))) (q (q (w 0x12105c20b0009 0xcb400242a186b2 0x8c611880048547 0x12119c2330009) (w 0x8e40024235846a 0x83e10780048473 0x1211bc2370009 0xf400242b58656)) (q (w 0x9b61368004807b 0x12135c26b0009 0x9bc002427384e6 0x91e1258246800b) (w 0xda210bc24b042d 0x92c04e426f8496 0x26e125809a813b 0xd4a04fc24b013d)))) (q (q (q (w 0x18d40fc424b8496 0xaf60bf857c8573 0xaf415fc63903f1 0x1912160c12907be) (w 0xb0410b89a30646 0x23c42bc857d054a 0xb0609483df0572 0x15e42be82a5042d)) (q (w 0xa9613c8644842f 0x5fa161cab304c9 0x13da162c1f90c72 0x2aca168c3050672) (w 0x4a41be826504f2 0x113c1ee81f90ca2 0xae447881bd08ae 0x85c14a426582d6))) (q (q (w 0xae447883df0252 0x4a41be82c304ca 0x113c1ee81f90ca2 0xae447881bd08ae) (w 0x327406541bd82d6 0x1124652843f0136 0x4a455984c9007a 0x19dc01c82bf037a)) (q (w 0x35943a9409b86fa 0x191a065c1bd0f2a 0x26c3a78f39007a 0xdf406587a30cee) (w 0x1e3c15f81bd0f2a 0xb1204dc4e50072 0xd241428357048e 0x18cc64a864f06ea)))))))) (q (q (q (q (q (q (q (w 0xc240fb83dd08ae 0xf7c04d8785060a 0x23c401c81f90ca2 0xb043b7409b857e) (w 0x32e15c809b8136 0x24aa094cbb9077d 0x34e20fbc93b0072 0xea41758dbf13a2)) (q (w 0x3062a680c083f3 0x9962e883f10b01 0x96c111802f0745 0x1d6454188671492) (w 0x1d0417c807707fe 0x1ffc062859c805f 0xe7c31784e8818b 0x2844093834f069a))) (q (q (w 0x88e4c7896d0472 0xd12142c1070195 0xae62698ad51a12 0x6440c68add0509) (w 0x32a142cb2102aa 0x17ec244875d18c2 0xb0620a8bcf0ae2 0x52e0a581450195)) (q (w 0x169403b82eb18d5 0xb1629282408587 0xae20f6c3a103d9 0x7b412e42b982aa) (w 0x1bb419a88bb1916 0x884382870b12e2 0x15c4107869e83db 0xb6e20b85d6841f)))) (q (q (q (w 0x11341bd81650849 0x14ac10c8c1282cb 0x1dcc4c78a651416 0x6cc3e842ef8bc2) (w 0xfdc1b341b38762 0xbce338828885e3 0xbd65778ce30135 0xc4e091862906bd)) (q (w 0x30a18dc2eb18cd 0xa5c322431f981e 0x85e31682168643 0x2b9a191c4d31969) (w 0x57601c84d302ba 0xad40ac817f054d 0xd2c1658246864b 0xcae186815b11ca))) (q (q (w 0xd3c1a6873b04e5 0xcb6118828c84e7 0x90c41d812716ad 0x24a4434811d0a6e) (w 0x1842fc87d08667 0xd160c6818f03ba 0x20ec1a281271e4d 0xccc461811d1116)) (q (w 0x23f415285ad052a 0x24a401c891d00ae 0x16b41d583ec8667 0xd1601c891d07fe) (w 0xa3c0fe82e119b5 0xd4e31c8332868f 0x1c7430684a50ef9 0x133a1abc5e10b5a))))) (q (q (q (q (w 0xd662f087731192 0x1b9c3c4834706ad 0x14fc41d814d06b2 0xbac534847f0a86) (w 0x249c30286711246 0xd14461835d06a6 0x16b41ff89290666 0x2474152805711fa)) (q (w 0xcce43488db0072 0x1721a2c17f0855 0x176199892509ca 0x7d21a3c1110195) (w 0xb24136427384e6 0x17ac33443498692 0x8044d04353875e 0x16fc6ac435780d6))) (q (q (w 0x1c8c06e435985d6 0x37ac38689fb0d8e 0x169c1ab869106b2 0x6b4491435785d6) (w 0xd6648e85a30b52 0x15c435985130b3d 0x12145de435b8b9e 0xd8679484fe86bf)) (q (w 0x144146820702cd 0xec4e640518466 0x81e1af836082cf 0x32a1b0c2351c89) (w 0x3e00780150032 0x9b200cc17f0b01 0x1464007405180a2 0x14442a8800e86cb)))) (q (q (q (w 0x20404682be86d3 0x240215fc30d011b 0x58c03d430d8faa 0x243203dc2a3046e) (w 0x3b34225436b80ba 0xdc66f1844a86db 0x32a1b9c2b50081 0x3600b800d0026)) (q (w 0xbfc40983a7066d 0xdac3fa40138272 0x64c0a2808c802f 0xb361668246828b) (w 0x24f217fc30714a9 0x2f74087816d0db6 0x15602a82cc821f 0x47432f80530769))) (q (q (w 0x57e0af8d0480a7 0x3bd2166c0730b79 0x144c007437590de 0x160bf800486f3) (w 0x1184153820b1781 0x1ec15183050782 0x33606687368417 0x6f21becec70db1)) (q (w 0x4741bd411b8236 0x148440041bd89a6 0x16ec33787488717 0xe8e0b087e08737) (w 0x3aa21d7c4ab0ca9 0x12fc05b81e90aaa 0x7a600681d902c2 0x14bc25182130895)))))) (q (q (q (q (q (w 0x2c0c1dc89e2876b 0xa3c185832c8773 0x33a147c34b069e 0x5541d140cf8a72) (w 0x126c2f48c8e8617 0x1dec5e2432d8a72 0xadc4ad434b8ee2 0x1d944c78dba856f)) (q (w 0xe8e24d85390ac6 0x1ca20c0c1811011 0x187a0a8c19d02a2 0xeac50743bb8b9e) (w 0x7448343bf833a 0x120c0ce43c3845e 0x16fa1ecc389078b 0xa3e006839f051e))) (q (q (w 0x3720c0c6b30301 0xa1206ec72b0d92 0x2c4a142c15506ba 0x123467143db8c02) (w 0xf76321824b061e 0x117417585e1067d 0xcfe29586731246 0x7940f187210365)) (q (w 0x5541ae828505de 0x169c0d58ab51186 0xe4008832a8367 0x154c06681728023) (w 0x33600681d909b2 0x350444083b11061 0x17840b4417385d6 0x796188884482d3)))) (q (q (q (w 0x134c67a820f0195 0x1945be8174841f 0x1bb43a1827e850b 0x16042e289da84ff) (w 0x318422483f9006a 0x694684403587de 0x148c28a800e8657 0xfa6291800e87bf)) (q (w 0x2a1a202c0b31045 0x5dc159836f01be 0x8ec0d883d10e7e 0xace1c480fd0796) (w 0x1b2438786d5080a 0x12ac55787710e56 0x23bc4928907128e 0xdbe3ff801d1276))) (q (q (w 0x23bc49d8151129d 0x1ffc41180fd0712 0x157c50b89c08813 0x1ca43b8823b0796) (w 0x1b0436386c913f6 0xe94094440f8712 0x1c8c11d83cb07a2 0x1b444cf898f0e12)) (q (w 0x50c06f81b10d9a 0x5c40bb804500da 0x17041c4860f081e 0x13944a7804581fa) (w 0x102430088ef1276 0xdbc49287ff1046 0x128c1b840df920e 0x2a3c2b287990562))))) (q (q (q (q (w 0x1dc451f8b7f0796 0x1b244b8898f0e52 0x4a61d586bf0d8e 0x1ca461f89bb142d) (w 0x3bc1e58aad16fa 0x14944a641718756 0xec05980de8363 0x103c4a740df86de)) (q (w 0x24ec483807702ee 0x3f449280df11de 0x2cc411801d0ffe 0x37e5ff8d628167) (w 0x37c3b8812f01b9 0x1a4c007423b9ac6 0xd421b7c1e90563 0xa4439b863100aa))) (q (q (w 0xa36006828c80ab 0x1142148c00d070d 0x3442d4351801a 0xe1e006845286e3) (w 0x2612204c00d1c51 0x346254411801a 0x2e006800a8827 0x2ea164c00d0591)) (q (w 0x3425a40bb801a 0x7e006801e882b 0xbd2070c00d01c1 0x3402842f5801a) (w 0x36006834880a3 0x2ce2ce851b0165 0x134c1a4cd09061d 0x26a20fc14f083b)))) (q (q (q (w 0x1540e9409b8016 0x1086177878883a7 0x25321dfc389077d 0x183c31c8845083e) (w 0x2494411894f0166 0x108430640918122 0x26ec6b1441f8bc2 0x10861db8dbf0e2e)) (q (w 0x12840c0858f0135 0x28469e409b89a6 0xf6418b852b03f6 0xe240ce872313f6) (w 0x3e408080068143 0x1c8411489710142 0x183c1d5819d148a 0x5ac47784e5129e))) (q (q (w 0x208c1c480910166 0x24c40278639129a 0x3424106859c800f 0x2cc659815509a6) (w 0x2ca003c007119a 0x1e00380910136 0x1494003803b0121 0x14f403840078b3a)) (q (w 0x634083808c80e3 0xea44ae40918322 0x177c13f40a18442 0x1c3c36a82b28167) (w 0x41e0b081d281f3 0x64610e8bb904b1 0x126c0e9cb110769 0x288210ec08f02ee))))))) (q (q (q (q (q (q (w 0x149440d42298072 0x237c39582b304b3 0x1c3c36a84ab0d92 0x24ac4978aaf0ee2) (w 0xd22114c2290072 0x134c255873f024e 0x203c113882684ff 0x5a2113c5250002)) (q (w 0x16e43a489430756 0x1c40b088048567 0x14944c988271a12 0x9fc07e822709a6) (w 0x8a425585a50566 0x112113c4e5000e 0x1494410838902a2 0x350c49b88eb09ca))) (q (q (w 0x1c4ab82271296 0xc2c68440458ab6 0x1f7c1df830f0fd6 0x1ff43fb84d30a4a) (w 0x12ac03880070072 0x1143fb87fd1006 0x11451980070072 0x89e1288350808b)) (q (w 0x172a114c45d03e2 0x9fe01c8e8309a6 0xfca159c1270839 0x24dc4758077043a) (w 0x3a0c6a1894b09a6 0x12f210ec27f0072 0x107210ec21d04fe 0x2ad403887eb0616)))) (q (q (q (w 0x200c3fe80390fee 0x28cc10e87fd0956 0x148c0b2421d843a 0x8740224165801e) (w 0xefc40a4045800e 0x1c01c88ff0a4a 0x1c19088bf120a 0x156c4858957008a)) (q (w 0x2b3a10ec045000e 0x1c542aa87770a02 0x10740938625061e 0x8747418419106e) (w 0xe447f85e10fe2 0x9fe0228905000e 0xecc41b81610839 0x23fc13f88bf05d6))) (q (q (w 0x11410e89050072 0x159c022890b000e 0xacc61c4045808a 0x24a41d58d570e32) (w 0xa5c6a688c3123a 0x353449180390c8a 0x11411e8045000e 0xa2c41d421d800e)) (q (w 0x49213fc12702c2 0xc8c00483dd067e 0x230c13f8a2f04a6 0x248c4948ab505d6) (w 0x146c2698039123a 0x4962a683648013 0x1c02280090479 0x114389821d00ee))))) (q (q (q (q (w 0x146c2b34009800e 0x26022800911fa 0x11600482a5000d 0x54e1a881531a11) (w 0x206c18783f50c21 0x288426980390a4a 0x87601c89350756 0x21240a7841d12cd)) (q (w 0x7e610e8ab503f2 0x53c4c78bab145d 0x1c41d788310f12 0x12ac01c88d1118a) (w 0x3424187867c80e3 0x7e403881550c0a 0x1c601c8e8309a6 0xd7417787211711))) (q (q (w 0x2064461838902aa 0x247449481b3156a 0x1c601c8e8300e2 0x1c0d9c51b0ad1) (w 0x1140d9807083f3 0x672038c0070012 0x1c8469a821d8712 0x8844a48a3f12e2)) (q (w 0x94e01c892f0c72 0x554302841d0cf9 0x7e44a582531196 0x114003800900e2) (w 0x32e4590874e80e3 0xecc579883703ba 0x7e40d988fc83f3 0x22fc0aa835d083e)))) (q (q (q (w 0x3a0c0a4890b156a 0x2414175803911fe 0x1c004804500e2 0xdc42438ace8013) (w 0x1484289830f04e2 0x17d400389570012 0x7c43ca40098012 0x1a442958204808b)) (q (w 0x4ac0368a2f02e2 0x4a44ba8177024e 0xa6c4a8893f0756 0x8a4782406d8c72) (w 0x20942bf8515108e 0x268c31c817912a2 0x1b0c03680f301fa 0x8f401c8a210002))) (q (q (w 0x191464182970ace 0x1914641850e80db 0x74c0bb406d80da 0x1c624d8077011e) (w 0x8ec5e0836f108d 0x3dc0bc837b104a 0x360c03880f301fa 0x1d2426988f312a2)) (q (w 0x18e403b84e5065e 0xe451085ad07e6 0x320c2b38c8309a6 0x8f403686450496) (w 0x1c457e40f79906 0x34240b2407180ee 0x1f841858ad50d26 0x320c12588010efe)))))) (q (q (q (q (q (w 0x1fd401c84d30c8a 0xbec20841299a0e 0x200a066c553019a 0x2403680f70252) (w 0x1b6004803b000e 0xd7475681c90571 0x233c1ec882481ef 0x83407b863912a2)) (q (w 0x14ac00a837b022e 0x28bc191815d1a12 0x2fc0a7803909a6 0x13ec1fc83ec802b) (w 0x18e42108846817f 0x20c43bf88ce81ef 0x212207bca2101ee 0x24d44a888d10142))) (q (q (w 0xe464182e301ee 0x8f200ac015054a 0x134c1918d09041a 0x28600a814f0072) (w 0x230c2c78a2d017d 0x20ec17185ad0762 0x341c49488fd123a 0x284152803909a6)) (q (w 0xfbc3454015802a 0x132c6f684490176 0x8743ed8825012a 0x28fc4b8872108ea) (w 0x18e449989510442 0xa9400a8c830072 0x1b464182e30d86 0x245a003c0070012)))) (q (q (q (w 0x24c4004c007018a 0x241c5688958802b 0x1ffc46681391262 0x24003894d122e) (w 0x2aba004c639003a 0xf0c19788ef03ce 0x251c1ff84ab0b06 0x744838007122e)) (q (w 0x13c3ff8009002a 0x5635083d08013 0x892004c03b0011 0x2564a7806d8a6a) (w 0x24940038917120e 0x1c48b80c51262 0x112c489808e8143 0x3743af40bb8946))) (q (q (w 0x29c409680bb1b8e 0xffc29a8f0d12d2 0x2ee03b85ad0342 0x18e44a6851b0141) (w 0x2fe1d28dd08143 0x622004c0090141 0x16b4538408d811a 0x26fc10e40a187fe)) (q (w 0x37629a83d8818b 0x245c06e81b11045 0x3de31c894f000e 0x1d9478782a10445) (w 0x12ac29a83890ac6 0x251c38f8931080a 0x3dc466894f0012 0x4a60038917120e))))) (q (q (q (q (w 0x4ae29a8de70795 0x8e41a682bf04e5 0x42c08d414f8542 0x3540c480b10217) (w 0x1f6424c81dd0126 0xf3464c856305ae 0x14d46f287210eca 0x622058c907129e)) (q (w 0x1f640ee80930216 0x8dc6f287651932 0x24c4058839f069e 0x183c422814d029e) (w 0x241c4a785350712 0x23341508007122e 0x232058c00901ee 0xa840a681d70eaa))) (q (q (w 0x1dfc0d8408d822e 0x23344a7808d108a 0x2c4411800901ee 0x1d425680a08013) (w 0x245c560890680eb 0x112a046c94f000e 0x84c50b8b990146 0x652050c7210eca)) (q (w 0x14d450b8b990146 0x2a2a051c0a1131e 0x1e1c29a85ed07f6 0x1cac4b6898f0426) (w 0x28404680a30ee2 0x23bc49d81290c02 0x245c4a789070012 0x3cfa004c01d000e)))) (q (q (q (w 0xa40da401d897e 0x1bdc08086dd062e 0xe9c1d082e70d22 0xf2c1e88dd50802) (w 0x1c3c36a896d08fa 0x158c3b887650e56 0x17c2014c3890956 0x1df43c081fd04ba)) (q (w 0x26ec4f68a170df2 0x544b88a830f1a 0x1c943938729015a 0x2e2417585b30e42) (w 0x64a00ac3890956 0x13a046ccb90216 0xffc0e240098012 0x3acc465404f8b5a))) (q (q (w 0x209c38f88148147 0x1fc2058c8211036 0x35638f8efb0bee 0x1fdc3fe871f0fe1) (w 0x2ab4069828e81ef 0x24bc7878297081e 0xe2401c88df1256 0x4dc096812700da)) (q (w 0x2412080c5350406 0xe408088ff08aa 0x3e207bc03901ee 0x3e63b8872b0d92) (w 0x42e1c485990641 0xe4080840b0fed 0x18e44e389488203 0x1c20680090072))))))))) (q (q (q (q (q (q (q (q (w 0xb8c45f411b92ce 0x14cc00a82a48253 0xb8c46840158a5a 0x1cf408088c4829b) (w 0x12542b187710d92 0x14d401c871f0956 0x406004800701da 0xe4080806d125d)) (q (w 0x2c4004800701da 0x2401c800701da 0x22fc35f873c80db 0x241407b87f101aa) (w 0x3b4058806d11fe 0x1b60048039000e 0x242c25580f9155d 0x200c47b89431296))) (q (q (w 0x3b401c80b100da 0x1cf2036c009000e 0x42c46140d590be 0x248c1ff80fd01aa) (w 0xe448e88fd002e 0x2064004800701da 0x8f408d806d80da 0x2312036c00900da)) (q (w 0x1c7c25580c505c6 0x21c29a80090072 0xb8c46540c5800e 0x21c00480c501ba) (w 0x7bc00a40c5800e 0xa200ac94302d6 0x5ac0f780151e1e 0x252c0a683891286)))) (q (q (q (w 0x2401c80b1018a 0x21a00ac007010e 0x242c094800701ba 0x1c04380b1002a) (w 0x21c02e80090072 0x23200ac00700da 0xa60ee809304f2 0x2400380ed0819)) (q (w 0x403f873c80db 0x252c05388d11286 0x1fe29685330a6a 0x1d92046c20101fd) (w 0xe4462855f17a6 0x24e4c388d10012 0x1f72062c0570929 0xa640188490052))) (q (q (w 0x17841d58b4f0439 0x2401b82770052 0x2ad40534029818a 0xdc1c48028806f) (w 0x9e463d4029818a 0x24cc4008037014f 0x2403f80390052 0xde0ea87ea8053)) (q (w 0x24ca014c4290052 0x3160048039018a 0x1b403f80930051 0xf644654029802a) (w 0x5403f80291296 0x15c400402980da 0x24e190800880ff 0x377409b812d08ed))))) (q (q (q (q (w 0x5dc1278b8b0d4e 0x2c3c3c689bb062e 0x1c9c394896d13f6 0x1bac39087230e4a) (w 0x23407e82eb1712 0x4dc05f40d58712 0x80c2ed8aad050e 0x23ac49b894b0a6a)) (q (w 0xe24049808d01aa 0x2fe17188028127 0x299406ac0570fed 0x1c844c780bf0a6a) (w 0xc841c480391712 0x3de02b87fc817f 0xa40048093017e 0xa631c806d002a))) (q (q (w 0x206c4078d1f104d 0x8043da40938072 0xd5c1c0869100d6 0x169c72f8ee5026e) (w 0xd410b406b8a6a 0x1ac07983eb1446 0x14d42f089a70932 0x169c175881d1022)) (q (w 0xe440d80930642 0x1f7a01ac821104e 0x54004803500ae 0x560148007102e) (w 0x4e44ba83ab1251 0x4b409b83568053 0xc8417586eb1252 0xe448e891f11b6)))) (q (q (q (w 0x3f41c480291186 0x240038017121a 0x164400a89231032 0x1fca00ac6390012) (w 0x3ac438e4029810e 0xd617585e10a1a 0x24ca049c0ed1231 0x3a05fc0390a4a)) (q (w 0x5204cc5130132 0x14944a440ed8a4a 0x242438f895081f3 0x5405f80ed0482) (w 0x2fe00380090126 0x2b7a07fc4b9001d 0x3cc28b873f0932 0x40629183eb04aa))) (q (q (w 0x149412088cf0272 0x1c04980bf0642 0x24205fc009002a 0x2002048c1d7028a) (w 0x2405f80ed014e 0x2fe1ff824c814f 0xc545c087b70a19 0x4dc035816d1226)) (q (w 0x169c29a85e1134e 0x337c1eb406b85d6 0xbac29a87ad00d6 0x40400a406b8b4e) (w 0xe449980bf1212 0x2fe00480070126 0x24cc05f806b12a1 0x24049803901da)))))) (q (q (q (q (q (w 0x5416280a7000e 0x75c5b0406b8012 0x37ac70683ec817f 0x7b403781030d22) (w 0xbac09f804f0276 0x12ac1ff85a703de 0x6ec05f8846809f 0xffc08b8aa1119e)) (q (w 0x1d2037c0391266 0x15d43ed81d71bf2 0x49c02788cf0036 0xe449981ab00de) (w 0x6e4008117127e 0x6c027c07f1211 0x29c035801701da 0x1c0048093002a))) (q (q (w 0x242c8801501f2 0x6e2518a6e802b 0x24d200ac6390029 0xbc392406b8336) (w 0x1fe14b864080df 0x22053c03b1215 0x359412040bf8c7e 0x2fc3388639119e)) (q (w 0x2e6c004806d002a 0x5400480bf0c02 0x230a05fc0090642 0x2ac400740ed8a36) (w 0x3e628c851106d2 0x24ac12c80fd00e1 0x2401c80bf11be 0x1c600480391442)))) (q (q (q (w 0x2472080c1db01f1 0x5401c80711a0e 0xec47f40718012 0x2400a803900e2) (w 0x24641801480e3 0xbe2085c23d0207 0x46e1ea83d712de 0x4a62dd87751795)) (q (w 0x16b429a811b0176 0x2a42c4861c8177 0x2a613d82fb0ba6 0x2ec085c10b0011) (w 0x1c603680bf00e2 0x54081803b0acd 0x341c47e407180e2 0x1c0c39a40bb8076))) (q (q (w 0x25b43a1886703a2 0x2340bb86bf0d8a 0xffc2d6807701fa 0xe40388934811b) (w 0xe2404640fd8012 0x3f405f8071146e 0x1b603888f700da 0x29a046c6770201)) (q (w 0x1b600a807100da 0x3b8a038c1170121 0x28cc03680090512 0x200c03f87eb01ba) (w 0x1b401480090512 0x3744124091800e 0x1a0c3e288cf00e2 0xa43008ae51002))))) (q (q (q (q (w 0x24338800700da 0x1c60488639002a 0x1fe144807f0fd5 0x20f4171888b1189) (w 0x24601c87f7126a 0xa2403f81c318bd 0x24003806d0052 0x1f843bf880080ff)) (q (w 0x211c44588ce817f 0x19c405f82e30c72 0x1c036802900fe 0x234203fc009002a) (w 0x200c42482e309e2 0x2404883ff00fe 0x1b4014807116b6 0x37940504071800e))) (q (q (w 0x14d43fc807f83de 0x1c01480390fee 0x246038800900da 0x181446280dd04b1) (w 0x1b401480150ce2 0x2401c8091000e 0x24600480391442 0x14d42d6812900fd)) (q (w 0x244003806d0052 0xf6c00a407180e2 0x1c603886390012 0x1fe00a8535014d) (w 0x1b407182f3009d 0x1c431c8009002a 0x1b403f8028809f 0x320c400407f800e)))) (q (q (q (w 0x246004801500da 0x2401c80c511fd 0x1e003806d0052 0x8840388aa5014d) (w 0x1fc0038015009e 0x181401b400780e2 0x1c400380910ce2 0x15dc0368009002a)) (q (w 0x18e40048091000e 0xa4c76140078216 0x179429c86668013 0x32642958b34802b) (w 0x16d41568caa809f 0x24ca036c4ab0db2 0x91441240718d6e 0x24628d893e80ff))) (q (q (w 0x742050c51b1231 0x32a05fc16d12aa 0x12b402740c599ea 0x5d40258434809f) (w 0x95c74482a88097 0x30ac66781fb07c2 0x1bc403b85b50b9e 0x13a06ec6d90f42)) (q (w 0x13e3cf89bb00e6 0x14f45c38a170771 0x100c0e840739b76 0x1bdc399869100ca) (w 0x1e7c55b85a90df6 0x22c46740fd8bfa 0x30f42ae86fe8117 0x32a080ca171732))))))) (q (q (q (q (q (q (w 0x1acc181410386ee 0x45e29083788217 0x1c209dc0a11219 0x2faa09fc8ff1a96) (w 0x131407f41458812 0x536684811681ff 0x24420a7c1c10e91 0x146c47e41658382)) (q (w 0x246048891e82db 0x27720cac0670275 0x18dc003416782ce 0x286050836a800f) (w 0x20da0cdc5870cdd 0x15c48541a180ae 0x6ce66689348363 0x5fc15a83971a79))) (q (q (w 0x372c40d41b5800e 0x29e20ddcb2f101e 0xfe41e481a10a7a 0x4fc1d5822107da) (w 0xc08b811d03aa 0x3bd40a3413f800e 0xe6c5cc81478202 0x1cac4c789bb112e)) (q (w 0x1e843cb879f0946 0x6ec09f863d0ff6 0x1494272816b03de 0x2cbc001811708e6) (w 0x21f4684413f800e 0xc08b84d3027e 0x47408581b5000e 0xc28982f100ae)))) (q (q (q (w 0xc940a9416b800e 0x1c17884d3023a 0x24a46e5891c82a7 0x42c0b58b2f1186) (w 0x54c289851b00ae 0x42e0038003022e 0x128420d86a30195 0x6c4563894a82d7)) (q (w 0x9d209fcb2f027e 0x24a4491891d0bc2 0x15c085813f1186 0x45c0b581530a36) (w 0x1c26982f10006 0x4fe0aa82428217 0x42e003811d0216 0x14a0aac0070c95))) (q (q (w 0xcac00384a9052a 0x134c17881170216 0x372a029c0070006 0xb5c00e410b8b6a) (w 0x18412d8525022e 0x1c0ee811d0316 0x1e40fd83f11322 0x15c41e98c2b199e)) (q (w 0x20e43e7810b00e2 0x28404581a708ea 0x1e84378872b0b9e 0x16d402083390c7a) (w 0x19c1b9805708f6 0x246c00380530006 0x1c029800300ce 0x24541be847a8083))))) (q (q (q (q (w 0xdcc020818300ce 0x14c02b800300ce 0x19144834041800e 0x25fa050c007056a) (w 0x323c49885df046a 0x12ac29a871f0756 0x36ac0038291129e 0x2841528947119a)) (q (w 0x6d421582a70652 0x15c08e817f056a 0x192c48340a1800e 0x1cac44b4183800e) (w 0xe341c1877112b6 0x2ab416a855f08e6 0x14d42928823022e 0x60c5ce83ab0c02))) (q (q (w 0x3820d0c0a100ae 0x37940c486e700c2 0x4ac1d8884503ba 0x16b422d88590672) (w 0x3ac49880750fb2 0xdfc03ac0070a6a 0x5540d088cd05a2 0x28402b811d0306)) (q (w 0x99c4fa40e1800e 0xbac255871f1262 0x28402b8907128e 0x4ae00380e10a6a) (w 0x556482821b11fd 0x20f473a84690fa5 0x5545ce888b125e 0x55600385350756)))) (q (q (q (w 0x232a0c1c0070ad5 0x5540c181d5039a 0x3840958039052a 0x1c0508057023a) (w 0x38603c8e428143 0x4ae04380a1129d 0x12a405c865f0651 0x474050812b052a)) (q (w 0xdaa043c007010e 0x14c02080870a36 0x1a2001c0070006 0x209416088cf13ba) (w 0x30c0dc8111181e 0xc400803b1a96 0x24642698951127e 0x162c61a4041800e))) (q (q (w 0x28fc15e82cd0506 0x2e543178bb90726 0x2adc1938a8f0042 0xdfc3958719131e) (w 0x1abc3d087970f3e 0x23cc2d485fd00d2 0x24240018801127e 0x25441d586010082)) (q (w 0xbfa029c00702fe 0xaf4782828d000e 0x15c41e986b306c2 0x6e44124087800e) (w 0x2734499806900a6 0x24fc0018801010e 0x1c02089511232 0xf7c11f893280a7)))))) (q (q (q (q (q (w 0xc1c10480cb051a 0x5bc0fd8211042a 0x43437883290602 0x1abc41287a106fe) (w 0x16d407486d901e6 0x211c0298ee904de 0x18ec197857f0756 0xc400893f11e6)) (q (w 0x10448489511232 0x3341f44053800e 0x1c0b080eb03d2 0x50c36f81fe8143) (w 0x209431588410202 0x1f6c0ba80db0142 0x1b2437889bb0046 0x1e7c0d3804f0e56))) (q (q (w 0x18f403b8ee90f42 0x3ac4e689330416 0x24fc4798053119e 0x134c4a880031002) (w 0x1c02089091232 0xeac4c0805e80a7 0x17c10588ce80bf 0x1e5c090898f05d6)) (q (w 0x252431e84ab1956 0x104484805313ee 0x200449f891912a2 0x1e5a020c0070006) (w 0x1c448485fd1582 0x36dc4a4405389ca 0x14c0b3803b0c7a 0x359404580eb00e2)))) (q (q (q (w 0x139400188010a6a 0x1064a880070082 0x26e419b8b950555 0x1cac38c86c9151e) (w 0xeac31e86af0f42 0x59c2da808680a7 0x3f2066c90913ee 0xe0c3158ee901ea)) (q (w 0x84499820b1772 0x3ac1d88a1514c6 0x180c39586c9131e 0x14c3d08797119e) (w 0x209448480cd0c7a 0x24644a8851d0bea 0xc49f88f31002 0x860038041124e))) (q (q (w 0x2a7c2ef8dcd19d1 0x15c419b87170f7e 0xec484822b00e2 0x8409c83ab09ca) (w 0x18f2066c0031002 0x4162d185e1020a 0x2354484879719fd 0x252408280711a5e)) (q (w 0x200401084e5019a 0x2544003817f0006 0x4c28e807e819b 0x1cac38c86c912da) (w 0x168c31e87a10f2e 0x1394493893f11e6 0x1b644f787968027 0x2004010803b1212))))) (q (q (q (q (w 0x105203fc0cd0006 0x1c2b883eb0fca 0x4143428908820b 0x1e84364801300e2) (w 0x1fc4a485b10c7a 0x13940208139019a 0x4e00188010042 0xf2c5f182371935)) (q (w 0xd141bf80f30782 0x1e8439582a301e2 0x22c07581670c7a 0x200401084e50026) (w 0x2fa020c0070006 0x3ba41ff8175005a 0x1e84364807705f2 0x1fe31e879f156e))) (q (q (w 0xa6430684790069 0x2544175871d0bc2 0x242401d89491712 0x263c3c6804100fe) (w 0x1e5c3ce872b0ee6 0x1c40b3863d0f42 0x1394009808b01d6 0x23cc00188010042)) (q (w 0x2142224013800e 0x1c1f580c3082e 0x6741ba83ce8043 0x26ec01ac3ab0202) (w 0x1e7c3ef872b0ee6 0x18f429287a10f2e 0x21c3fa89ff0fee 0x200c3fc81ef0a36)))) (q (q (q (w 0x19c3f980210fe2 0x1f7c50b87668083 0x1fd46238b7f0a4a 0xeac3fe87f903de) (w 0x1e84395851b1006 0x1e7c4dd8797131e 0x10403fc7fd19fe 0x19c3f980210fe2)) (q (w 0xd12020c0030026 0x1fac151807b0a8e 0x19c00187f30082 0xc9a020c0070026) (w 0xcd2042c00709c2 0x1c844b8898f0336 0x1a4042837f033a 0x18bc29288150756))) (q (q (w 0x34f40d6801911fe 0x5fc28d85cf010e 0x2404009890b0082 0x33aa05fc0070042) (w 0x3360ac857b0cb6 0x33342be845d041e 0x20540348ee10ae2 0x23f42bf8525106e)) (q (w 0x240448584d302fe 0x2fc28d80070042 0x8b205fc0410026 0x40419a86e30092) (w 0x13744b88b0f1376 0x1c9439483590b52 0xeac1e586af0e42 0x146c003832f0002)))))))) (q (q (q (q (q (q (w 0xa44157837f010e 0x6469e862f010a 0x126003817f0b9e 0x163424c85df0775) (w 0x2adc27f83f90862 0x1e7c22e84e70ee6 0x2b242fe88490f2e 0xa7c02481b30f82)) (q (w 0xfdc042837f0522 0x34f400c862f07c2 0x134c0bf85cf010e 0x2082024c0070042) (w 0x263c1cd852500be 0x17e033863d0f2e 0x263c1cd80531e0e 0x4033863d0f2e))) (q (q (w 0x1c0664105865e 0x33406480c6819b 0x5fc68e8571199a 0x252a063c00709a6) (w 0x31c08281411e12 0x10405f80130092 0xa8c20983948093 0x1f400240bf800e)) (q (w 0x16003829f0466 0x1940cb81af0095 0x2e64225874d0d96 0x69c35783a5142e) (w 0x26ec55b87a10d92 0x1406580d90f3e 0x1f1c3b98ab707fa 0x17f402787970f3e)))) (q (q (q (w 0x234440788c3139e 0x2fc00088bf118a 0x1494042837f0522 0x6431783e107ee) (w 0x146c2e780871a7a 0x84269817f00ce 0x155c1a3404b800e 0xc14151807b068a)) (q (w 0x3bd473b404f800e 0x48440782df0202 0x425585630a4a 0x26ec3d0872b1196) (w 0x33fc46880ed0f3e 0x22fc53380659196 0x1240a7804b009e 0x12602080130042))) (q (q (w 0x59448d806900bd 0x243403389150b46 0x11ec01d8d810a36 0x19c024804102fe) (w 0x246a020c0070026 0x1cac3b989bb006a 0x205c3d087970f3e 0x1c429285a90bfa)) (q (w 0x5fc28d8c2b121a 0x19c02488d702ca 0xd600380410026 0x1e7c4dd8aaf0329) (w 0x10401a891519fe 0xd6024801300ce 0xa8c182817f0019 0xa44118800701e2))))) (q (q (q (q (w 0x12401a808b01e2 0x2aa201ac0070026 0x12c42f083b70a7a 0x2d643dc87f70fc2) (w 0x2642d882c104a2 0x1ff43fa8111022e 0x17d46a583eb0186 0x200c3f880e30716)) (q (w 0x10600380130006 0x12648080691c99 0x29c0d6835b165e 0x1ef2025c51b0076) (w 0x45c04c82510d7a 0x14841f580c301e6 0x242a02fc0071a96 0x1b24644805f0092))) (q (q (w 0x12631e87a10e32 0xfac061857109dd 0x16c42d58b71125e 0x1174062405f800e) (w 0x122034c4d307ee 0x1f42024c04b00be 0x30c07980990b26 0x17d46a5852107d6)) (q (w 0x1240b6807b800e 0x4c020804b00be 0xc7c01b4041806a 0x12600384d30fe2) (w 0x1ec46581a90f8d 0x17c0798c0f0132 0x352c29083eb0186 0x12e00384d30076)))) (q (q (q (w 0x86408b8b290bb1 0xc142698399028a 0x2cbc31e87970ee6 0x94408b405f800e) (w 0x1c08881230196 0x69c011805f00f7 0x22fc47f88fd1216 0x280c597851b0c7a)) (q (w 0x10400180490096 0x1060038013006a 0x1c742538009095d 0x16dc67688971e86) (w 0x263c3d0872b05d6 0x18f43ce878d0f2e 0x42c3fb40098bc2 0x12603f880306b6))) (q (q (w 0x1f7c080884100b5 0x225c3f0805f0372 0x1fe40f78429034e 0x26ec3d0872b1006) (w 0x1fdc2da863d0f3e 0x1c02487eb01d6 0xc01a80410026 0x12e28d87f48093)) (q (w 0x12600980030092 0x149408782211035 0xe6c774868501d2 0x1b24214806300ce) (w 0x1e5c4c787a10de2 0x16e00385b50c7a 0x18c774810f0d09 0x1e8437886c90852)))))) (q (q (q (w 0x88400385b50c7a 0x8a02dc05b126a 0x4c06e842900be 0x1040248ee901e6) (w 0x1aba011c007006a 0x4044208ef50b7e 0x1e7c4dd842900c6 0x18f43d0872b112e)) (q (w 0x8c12c405f8b6a 0x18f40d3805f15c2 0x37402d814f0b6a 0x4c01a80410092) (w 0xd54019882680fb 0x3ba4079832706fe 0x234449a83050046 0x16c0a7807d0172))) (w 0x10a4031801301ba 0x1c01a80410092 0x47 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,1253500),(2,1085463727195611176),(3,53),(4,314474251143515673105915453481),(5,127008291610771),(6,57128534202866953104949288),(7,14631420108),(8,9187446923794593243177),(9,16912449657),(10,1720444884227989583),(11,123159664394264),(12,129755525840936),(13,3837359658831538864136),(14,4888573283318027548572236979077265),(15,9335173999871111905332),(16,14430052392),(17,1085485716018765921),(18,3657474676673783328104095730006725926293356560),(19,84634842762101855451463685),(20,117655797940248),(21,136352931708980),(23,8539151965798574524923558423240729),(24,515044718533180521813973803150),(26,8322490408),(27,100060390408216),(28,2040039),(29,1974473),(30,136901613223976),(31,139102582915100),(32,118205822476360),(34,67103315804719526932676632),(35,69824827326495),(36,118205822476312),(37,139098422247448),(38,1121520016971981000),(39,14429904936),(40,56221839806623085169639464),(41,2576165633193640677221891590823961),(42,38219808106123012211099813100884451369),(43,1646745),(46,123155570753623),(47,38387859362265205722914845),(49,109959283499049),(50,626470202142739133515724038198),(51,16979533911),(52,1040449724644319378),(53,69520613892972046862065689),(54,532377689962864312165113077785),(55,6510911005433407482528833294639129),(56,1035945570361876582),(57,520009945263137002555953664352035166060575),(58,337590517179549673704416760823281665671209),(60,129757539770420),(61,139102650622101),(64,84121834545192),(65,136349978919008),(66,108314513260708),(67,132506655055912),(68,79723788017704),(69,963870384137904182),(70,1121528813467197597),(71,3579091728799551922196),(72,8322375776),(73,136903559970902),(74,9150125549146581164105),(75,8523620383),(77,9150670555078156558456),(78,7379346223155702169641),(79,7379382251952721133609),(80,72845713632553644342878353),(81,75264487527891005329907766),(82,59243416400319521383055493),(84,633898146381027966769658306705),(86,563003285104361501),(87,14462598659850004193286),(88,72544035579957350767452188),(89,70619923072274548569651967543614971912),(90,596749970605233053198351302801),(92,1351806),(93,136905371680840),(96,9150598493086072537208),(97,118210989965364),(101,9798992004),(103,4685981954811802279998),(105,1002816059322052934992117514246),(106,126457326911512),(107,67405289081771194986889352),(110,76473450461666862579392537),(111,4685909860930189180936),(112,614089594447550357251516465204),(113,132501352284184),(114,136349643415576),(115,235851754315793),(117,15503646772),(119,34088887443478),(120,103366374359080),(123,131954885132312),(124,1153054010858799263),(126,164714279949947314822863057770932166868996),(127,119860794826897),(129,8302003222551595204740),(131,4665503919204469264050270221099049),(132,828752501658509364),(134,968361341596360756),(135,49183545378065376905500901325257498645),(136,10000425012),(137,4685909891718528180241),(138,8301967165713808564359),(139,2072782),(140,623989487578775872821441773716),(141,314467903397401870129531527193),(142,10268876852),(143,9187559530271441608745),(145,10000310324),(146,123710025187543),(148,38387342844427242545274953),(153,29319661219451688064376857),(157,117656066457686),(158,31132533327431984753090580),(159,968374535467466804),(160,16979574880),(161,212945636025492529259076435972),(162,7932924208294994952351),(163,32156604313392685734581185947533242145056183623709),(164,1121514518138265747),(165,87421443301508),(166,139102651039894),(168,2576128492271235292019663055298580),(169,118211392774184),(171,5050914267212664854467792319053876),(172,12013690932),(174,9187446932589075677321),(175,8191322758109539328135),(178,117656066662507),(180,38387564223371075929112638),(181,8523364151436311208068),(184,2576128492271235292019663055298564),(185,55011954535612201663168553),(188,14429618309),(189,1441220607818932253),(190,689133765310586932),(191,11073388584),(192,9150670555078358392952),(194,4612154417530397589509),(195,436889300056219665),(200,945875655210623438293335089160),(204,72543814246074809807569031),(206,175930383761463),(207,9150404802562061434977),(210,9150553418602596302968),(219,4685968447862754172969),(220,10537312308),(222,118211258556468),(223,68723436609558),(227,13154541620),(229,53332421566534),(242,74959230559257430934028343),(248,122060220391571),(249,9445818464105330507949),(250,828753601908244520),(251,8053940326),(259,5192893616968319584908098972024982),(264,11611185204),(266,11074052148),(269,4685981958111276490793),(271,123709689569481),(275,968387730009636996),(279,1117019159009239113),(283,100616522227752),(288,138555176222816),(291,1035923583015108649),(292,1035942826683719814),(303,8855477608954727702660),(304,4685968447312595968073),(305,37783101155903134801010710),(306,16174915748),(308,16710533160),(309,6789194543930004275240),(310,828759099600830504),(311,1116994424628510761),(318,138555177050236),(320,1121500773102043188),(322,983009018693486864887382687748),(326,12483674284),(328,139100905914420),(330,136901614051380),(333,463910897484767239),(335,132503030849576),(337,101717106917416),(339,828760198978109492),(344,968387183273828502),(346,101715093651496),(347,33854018585804027250221100),(349,1052357243690982083009507156015),(350,124257967702056),(353,34155954762189319702913049),(356,12819341489),(360,103366375186484),(361,4612194978516494172189),(362,572017632325910590),(365,118210989990023),(370,175930249420817),(376,118207768731700),(378,64986552030362041398100088),(380,99135717629532080812924953),(382,8080642276071874658451),(386,12282388532),(387,12550823988),(388,136901614297140),(390,13577884612119143186529),(392,572010484359159839),(393,1121514516997251124),(396,270242367599198216),(397,4169428065508529610774),(398,4169459609948582821929),(403,846774597487591476),(404,846777896022474804),(406,4685936918815461417022),(408,2292169806060729590862042806558728),(409,1121519462786007127),(412,101717107744820),(414,842263300809064500),(416,572013781551865897),(417,139100906020916),(418,828762946682650664),(421,1945612220541706319),(425,210015244574767),(429,139104396042455),(431,9445818463005751959728),(433,115461875507252),(435,118210654576692),(438,279806488733480985624857493553),(441,963854438668599336),(450,1842040974185308206),(451,109411407282228),(460,1139508573870653492),(465,572013784035090505),(470,175930383753245),(482,69825297088567),(483,31434764813871285134458897),(489,132506654711860),(495,1687709),(498,123709756727446),(499,115462210887732),(505,532377689335602946719101558809),(515,1040455223410835663),(516,105015642783903),(522,1080978273268695092),(526,139104328802454),(549,15053020595190753755202),(572,1612345848116158543),(573,1139528366891671624),(590,84631596599089313817501704),(592,1040449725516685447),(596,140754199715892),(601,2271892347914856037619194541916176),(611,9150598490336890331256),(616,12349120564),(627,968361341193584766),(634,34155733495824480477560849),(645,117658012852310),(655,4685909891718998056985),(677,9150598493085333971064),(683,101167016222772),(684,950360687451996212),(693,16711606324),(735,1819524075560099884),(737,2693494877130267500564),(740,309519165997544756919495245870),(741,532377689667675874589113917465),(746,8855265905133464199280),(748,7933045821429597528223),(749,423386195674996755),(759,55616491349508640773226512),(767,131407076245678),(789,1261030437598470149),(806,279807698175895012607363719185),(823,210015244632119),(834,1261048030589820950),(835,252565762797351157964002607108),(840,1823994134176776196),(841,120410952949910),(843,855785096552194183),(844,163286000001062),(846,31435871731111196889497625),(847,15167946885),(852,138553499181212),(854,3547409),(857,132506655056079),(867,3514649),(868,3547417),(871,31435023117833409453539336),(886,3481897),(889,1769972931565568044),(895,14942340130748496445506),(908,3547447),(911,4685981958111478079561),(917,3547457),(924,227057674862647),(927,436893145997950996),(929,3481929),(930,123707272380444),(934,14610298737421724516418),(953,3383655),(966,3481969),(968,8301967182756440096913),(979,563012083076530217),(989,725163654659670032),(1010,1135039062661013700),(1012,31433842382079911780335633),(1028,1117012568181407864),(1039,16711360564),(1056,175924880678941),(1064,1441220602986995729),(1083,136354543026296),(1093,69824827285535),(1099,175930383654953),(1137,31434764813864688064708625),(1144,1116972980930379896),(1168,15089828501747556081668),(1174,572008833883758614),(1195,138555177173216),(1199,2892057),(1204,3468379737509561810952),(1205,31133418915280303409061913),(1206,3383639),(1208,3383607),(1209,2287643984011888607240),(1211,1720444883153903647),(1212,3416445),(1213,69825498415135),(1216,1720444884228038718),(1220,31435023117833409453522952),(1221,68726724886557),(1223,3383679),(1241,968389374981496855),(1245,3514721),(1264,1855545175393943625),(1272,262463237855234218180017823750),(1291,193520556679241),(1292,20871364668),(1294,227052842434582),(1297,14094508180),(1303,14899929238),(1304,1121498015665127448),(1306,247718872306884616),(1308,4685720713594532995080),(1313,4169401049956065902600),(1314,69823015346214),(1317,2629929),(1318,235852828254281),(1332,4685981958111276752969),(1335,3837359660480806305800),(1337,1121506268646277172),(1339,210560637919270),(1341,69826370830391),(1351,175930383720496),(1352,4169401049957139685398),(1356,67102098387169056237207694),(1363,4685981958661636284457),(1366,53332622688316),(1367,193521630584905),(1373,34155733401264832295256072),(1387,99136086609449551411879961),(1389,3837359660480806289416),(1393,4169450606599229538352),(1397,9150553435095270719608),(1411,4685909874125201203225),(1414,1261038134985170951),(1415,3449113),(1422,15237582615368918556697),(1441,1080943083862237225),(1450,131951059410985),(1458,1135007172124975158),(1459,1135033560404377661),(1460,1135017067729715261),(1469,981899631221940350),(1471,1720444883154198590),(1472,123314603042287727034376258),(1476,175929444237353),(1481,25703489630),(1484,193522570109019),(1486,38387195238940657974698025),(1490,9150589481488032718968),(1495,122060489285767),(1499,9150553421901131186296),(1503,14899929111),(1514,175930384293947),(1515,19949194611138482535448580),(1529,1396146123605008409),(1536,1819512527466668073),(1539,238052791263291),(1541,1116978477884440637),(1546,69825297104956),(1549,279256163923689480),(1557,139104396042404),(1563,4685981958111478136912),(1564,170432825581590),(1569,38387232159432809294143496),(1570,31433842382079911780335624),(1591,572019281995743280),(1601,16980582641),(1604,170427993546777),(1622,69823015346198),(1630,4169459613798484279344),(1631,11437553330685045162015),(1638,15839584420),(1650,53332421566486),(1658,8523395679382683246727),(1667,16712081633),(1668,118211594543254),(1679,4685936918815998140441),(1690,139104327958556),(1693,14899929223),(1694,139104396001444),(1699,1720444883154165815),(1702,16980582625),(1712,4169432588350818664456),(1714,572010484828921881),(1727,123160269275294),(1729,9298059812248247607377),(1747,170978085101599),(1749,139104864895072),(1761,4685864846374794895368),(1763,12618144960200965808201),(1784,31434764813864688064708633),(1787,309517049676330112222436499502),(1803,828750302635261975),(1815,8264965591174996852832),(1819,8301863596116719902868),(1831,67102098400679855119319182),(1836,4169428084752130891798),(1857,1080990367828746281),(1887,1080990361453142057),(1888,1261048029516038161),(1908,544975689837912084),(1916,139103254085660),(1920,10920940906132227260433),(1922,14631420101),(1923,16979329052),(1926,423386198627786759),(1929,71939609054679745840750600),(1936,9150485859658302169097),(1944,31435871731111196889522201),(1948,3800421132487614603289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543380 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x134c02f806d1a69 0x1e743c68429061a 0x252a019c5b50c7a 0x4c0118033155e) (w 0x12431e879f1376 0x8e01a80410b6a 0x18c2da80531df1 0xeb407e40338852)) (q (w 0x149440c862b1082 0x1dc774817501b6 0x1b24395842900c6 0x24a42da863d0f42) (w 0xd4c28d80dd123a 0x146c06e8929123a 0x1e5c4c780230122 0x1042da80490c7a))) (q (q (w 0xca029c013006a 0x12400980910a36 0xce01180350082 0x36c07e83831711) (w 0x225c315891d1246 0x3ac28d8ee902ea 0x18c03b80651082 0x1e84364872b0852)) (q (w 0x3c1c00385b50c7a 0x12401180910066 0x14c00980350082 0x8e00980230282) (w 0xd4033805f007d 0xec009847b02ca 0x19c011891b0046 0xbac54740338026)))) (q (q (q (w 0x1e843958067122a 0xcc48a85b10c7a 0x4c0338023006a 0x3ac0048070807f) (w 0xd401989150b62 0x1c00980670046 0x2401f808a8013 0x19c48d40098046)) (q (w 0x4ec01180130012 0x2600980670046 0x3a009c00704d1 0x57468480d708de) (w 0x211c0938693145e 0x25cc24c8d8305ae 0x16b41f98df11472 0x884269890900ee))) (q (q (w 0x200401c89330026 0x244a682410006 0xec4ab40238756 0x244a6827d0046) (w 0x105c16d84448047 0xce00383eb0186 0xbd2011c02312a1 0xc1418483130022)) (q (w 0x4c01188cf0023 0x8e0038009129a 0x2400180130ffd 0x241c6418904806b) (w 0x285c142874c807f 0x263c58789bb16fe 0x1c9439480f501f6 0xdfc1e581510e42))))) (q (q (q (q (w 0xcb429280851046 0x6469e89310c5e 0x251c1d585cf010e 0x13c000817f1276) (w 0x253c0038021007e 0x660278013119a 0x2edc01fc12302f1 0x1c5a020c007083a)) (q (w 0x2112024cc89149a 0x233430080490082 0x8400c8907009e 0x2401180350026) (w 0x8c00480131b56 0xeac2f0831c8033 0x842b587ea8043 0x12c00380390fee))) (q (q (w 0x1fc464187fd1006 0x2400187ff0066 0x2912010c0190046 0xca40fd813d13e2) (w 0x4d42d68c4305b2 0x1dc1d5822112e6 0x43a01ac07b000e 0xdfc0a8819d1496)) (q (w 0x14944228823006a 0xeac1378a3912e6 0x24ec001832f0442 0x253c010807711de) (w 0x8c1ad89310b5a 0x64004802b120e 0x14940114035800e 0x17ac09789f08083)))) (q (q (q (w 0xb5455680df011e 0x24ec422853d0762 0x8400c807711de 0x24c44a7802b120e) (w 0x24020882306b6 0x342024c0070046 0x27c12381eb05ee 0x57c08380550492)) (q (w 0x45c5d280ab0bb2 0x1240a284090a42 0xc9c1cc821515d6 0xac00c84d30006) (w 0xc14011835b0ab6 0x1040048035119a 0x285c0a34049800e 0x1dc41a581911732))) (q (q (w 0x1b244c786ed0e52 0x16b435f86c50d8e 0x197c1af85d88097 0x21140a282c7022e) (w 0x1241bf829112f6 0x12c0bb80f30732 0x233418280411046 0xd6c4a78931006a)) (q (w 0x24ec01184d30b9e 0x8400c807711de 0x1c004802b120e 0x1062f08cbc806b) (w 0x12625585b305d6 0x2a3c18e80b30e4d 0x3ac466804f8756 0x1dc02489310ae2)))))) (q (q (q (q (q (w 0x251c25585b305d6 0x126003802b120e 0xcc455d89b31889 0x16cc17580770442) (w 0x1244a740538956 0x8400c8009006a 0xd601180091b56 0x22fc09383ab0635)) (q (w 0x241447f856b083a 0x320c01980391216 0x49c0a64049800e 0x24dc497804b0d0a) (w 0x172c47588211296 0x134c292804900ee 0xe40198c831d06 0x310c00888c28093))) (q (q (w 0x2474491807705d6 0x12428d88fd1252 0xe40198c831d06 0x8c0048021006a) (w 0x23c2008c0070032 0xd0c088829f00a2 0x3c41a285570522 0x23344a383050546)) (q (w 0xac4838d1f0e3e 0x278200cc00702fe 0x30ac4668947163a 0x14d400c893101d6) (w 0x1c0bf802b120e 0x245c00187ff1b56 0x253c004894d0022 0x16fc60a40198012)))) (q (q (q (w 0x225c0bb80d313e2 0x1dc439586c91082 0x14d478685db0abe 0x253c03b88ef1276) (w 0xac48385251046 0xffc6b04021800e 0x1ffa011c0770b66 0x4448b80030042)) (q (w 0x36ac00c8009129a 0x7d2004c009129a 0x1a74367821900c2 0x8600980088033) (w 0x24c68f856b119d 0x90401c89330022 0x1c00480031002 0x2e74518403592a2))) (q (q (w 0x19c46a68641002e 0x4c01c87f701c6 0x15ac01b4049800e 0x1fdc29a871f0436) (w 0x1243fe80070072 0x5c00180930026 0x4401a80090a36 0x3201bc0031006)) (q (w 0xd140ab82910596 0xf40bf830501e2 0x19343e3400d800e 0x169c289849901fe) (w 0x28c46583eb082a 0x14d42b58007117e 0x1f4a024c0071a3e 0x231407f813909ea))))) (q (q (q (q (w 0xfac20a856b0a26 0x14d402488ff125e 0x1fa2024c0070072 0x4e411087d105da) (w 0x15ac28988c301fe 0x24742d383eb082a 0xe4024892311fa 0x1272024c0070a36)) (q (w 0xc2429280b10096 0x46c09488cb1086 0x10a45348f3912d6 0x14d403b80391d7e) (w 0x3afc1984051800e 0x15625580770072 0xc242b1895f0939 0x4cc41e8055118a))) (q (q (w 0x14d4028892f0956 0x14600380770072 0x38bc14083bd003d 0x20ec18283090aae) (w 0x29a479c85431186 0x1240288923123a 0xdc01c80211906 0x2428d80110126)) (q (w 0x1fa200fc007006a 0x252c5a187dd0b4e 0xfac20a851316f6 0x4e4110890b000e) (w 0x2342010c0131906 0x24d2024c0070ad6 0x8601c80490042 0x252c2d284ab0031)))) (q (q (q (w 0x4e479c817f007a 0x6600383ff1906 0xf4268800d11a1 0x1b2424e400d800e) (w 0x212456b83090e8e 0x1c03b894b11a2 0xc00c800d12d6 0x7c01083ff1906)) (q (w 0x440498035006e 0x7c28d89290012 0xe400f8935006a 0x140c5d740038012) (w 0xbc4084800f0196 0x1fca004c2b502a6 0x22006c00706e6 0x1c0de800702fe))) (q (q (w 0x26001800d01ca 0xca41bf85350789 0x1c0bf811d056a 0x36004800301ca) (w 0x2041358059031d 0xe741fb829d0196 0x14740848363060e 0xad41948559054e)) (q (w 0x5fc0018651023a 0x3400b80e5000e 0x2600484e50006 0x362698d0907bd) (w 0x208a008c3910681 0x26c4988011001a 0x1c00182f1034a 0xa006c0030c6a))))))) (q (q (q (q (q (q (w 0x2e946bf40198c6a 0x2a9c498825f02d6 0x6448389470b66 0x134c0de82f1001a) (w 0x142c003855b00ae 0x3c12006c0030012 0x1284065800b02d6 0x1c178836709a6)) (q (w 0x147400888228017 0x18d4492801f9262 0xc28580030016 0x351a005c00d0012) (w 0x3332006c5351726 0xf1c4c581fb0b8a 0x382010c39105d2 0x7405a8a990c2e))) (q (q (w 0x15bc01087d9016e 0x11c42281df0a96 0xf4c28e88230722 0xc197801f0ae2) (w 0x15c00c89070756 0x1464288800f0976 0x7e003800d00ba 0x17140c580790139)) (q (w 0xba4656898b024e 0xe4402b811d017a 0x393a010c0070006 0x2dc00e861701c2) (w 0x4542b780210fb2 0x11c42281df0a96 0xf4c28e88230722 0x7c2d689310ae2)))) (q (q (q (w 0x3c19780030976 0x3402e85190a22 0x1c02b8019120e 0x131c01087d8803b) (w 0x77c2a581150ade 0x208c1c88047108a 0x2a9c49885710a3a 0x7433c89470b66)) (q (w 0xc3288019120e 0x1464288800f00ae 0x24005800d00ba 0xbf2004c00301ca) (w 0x644a7400b82b2 0x85434f40098012 0x224052400d800e 0xa3400280cb07ee))) (q (q (w 0x43419e81d90152 0x16003817f0372 0x3e0ac8111054d 0x2b6a00ec007007d) (w 0x12b47608bd7005a 0x211400287d91e42 0x208c19780010262 0x21c49889070536)) (q (w 0x1c00480190056 0x1edc0398844803f 0x1c641c780051376 0x30e40778f210e2e) (w 0x400f8175037e 0xac483893b065e 0x2400180871262 0x1c00c88230756))))) (q (q (q (q (w 0xf2c50b8df6803f 0x1dc415d802196fe 0x25c43b9898f0e52 0x1afc36286c70d92) (w 0x24ec1978001003e 0x21c49883a30756 0x640158003120e 0x1bcc057401f800e)) (q (w 0x2f54172802705ba 0x9e39586ad151e 0x1edc21985850cdd 0x2f5c01680270e8e) (w 0x1f6479084ad1d82 0x4c409a8845000a 0xe8c49d832f0002 0xc48380871262))) (q (q (w 0x64411802b0012 0x792013c007003e 0x241c790842f000a 0x21c00c802b0012) (w 0x9c0ba4005800e 0x208c00f80050012 0xd4c01040058032 0x1b244c787290ee2)) (q (w 0x7e1d186bf0d8e 0x860a880fb02e1 0x19ec00f80050722 0xcbc00086510756) (w 0xac00489071276 0x249400180871262 0x2fca002c0070032 0x144a740279b4e)))) (q (q (q (w 0xdb2002c019128e 0x171c29787b7180e 0x5a46378c371302 0x33c49d822f1262) (w 0x1a415e402d8956 0x208c086802d0ae2 0xc441d5884505a6 0x12ac001832f0002)) (q (w 0x24940158907000a 0x644a780070032 0x3045df8cac800b 0xc1c8817f04ca) (w 0x251c002851d1046 0x253c0038019122e 0x101c43b402d8032 0x29ec2f080359262))) (q (q (w 0x208c001839109a6 0x245c002894f0a3a 0x253a002c02d0032 0x249400480051aca) (w 0x1c007402d8032 0xde1d5894e801f 0x4e428e8c0b01dd 0x640028003006e)) (q (w 0xf7a002c02d0012 0xf94092402d8d66 0x1a640874037945e 0x16b400f897302ee) (w 0x1dc19780010442 0x24c200fc0070756 0x24ec001801f005a 0xac28e8925120e)))))) (q (q (q (q (q (w 0x1c00480050032 0x644118019129e 0x16cc03b804e805b 0x15c44a782eb0956) (w 0x2426980531262 0x241c0168947000a 0x208c28e89250056 0x253a016c0070032)) (q (w 0xb401ec0030022 0x32a01fc0050032 0x33d427f83870016 0x6040068553176e) (w 0x2e003857109a6 0x263c58680150d0d 0x1d9407a80fb0d92 0x2abc6b08a430ee2))) (q (q (w 0x67c00589470b66 0x241c03b832f0002 0xb4004802b000a 0x6448b803f1262) (w 0x2e00c894f000e 0x12006c3a90585 0x6448b802d007a 0x134c0058925006a)) (q (w 0x1ce2005c019122e 0x5d478986bf0bbe 0x3ce449883ab0272 0xac48380770016) (w 0x1c00c8009000a 0x4fa002c019129e 0x1a5a004c007023a 0xa8c13681f50592)))) (q (q (q (w 0x32a005c007046e 0xdc00e815b02c6 0xac03a8906802b 0xdfc4a78339068a) (w 0x474004891705a2 0x1c00c8005119a 0xb471b8016805b 0xdfc19c8047108a)) (q (w 0x2448b894f05a2 0x1ffc00288cd023a 0x23c2004c0070032 0x3c400785570016) (w 0x2334182817f0546 0x2e0038019000a 0x211405081870fb1 0x241c193837f12f6))) (q (q (w 0x54492802b0016 0x1400c88cd060a 0x1bba007c0070372 0x2843ec8f0101ce) (w 0x3c0fd8097108a 0x24c400585ad1046 0x54492890701d6 0x640158005119a)) (q (w 0x81c2ff400f800e 0x5142e982fb03e6 0x1c18280eb048e 0x5141678622805b) (w 0x1264016827b05ee 0x49c021840314de 0x21143ec80f50286 0x61c0bb862b0d0a))))) (q (q (q (q (w 0x3c1c8804b12f6 0x23bc49d86510cf6 0x2c2d68077060a 0x134c0758931120e) (w 0x54492802b0012 0x6400288cd122e 0x251c4a780070006 0x12ac020400f8032)) (q (w 0x16b400782eb129e 0x3ac49889070016 0x233448b8015124a 0x1c00c802b000a) (w 0xac4838095001f 0x6446680eb1262 0x20c00ac007000a 0x68c404402d8032))) (q (q (w 0xba40378850806b 0x1e4401a403d8b5a 0xd62a581e1039e 0x12cc4bc845f0ca5) (w 0x1b3c36085410a7e 0xa3201fc17512d2 0x21da01ac409006a 0xbec1938031016e)) (q (w 0x146405a80350422 0x1400c88cd060a 0xc600381e1099a 0x11e401283e305f1) (w 0x1dcc3a186911b8e 0x1b141d28c0112da 0x306c2e189890d7e 0x4dc01880f302ee)))) (q (q (q (w 0x1f6401f8127025a 0xb44118391007a 0x24ec0018dc3108a 0x2c2d6807711de) (w 0x241c00783ff0012 0x233407589310056 0x6400a8925000a 0x644a780070c02)) (q (w 0x5ec0168822802b 0x251c175802f0e4a 0x16b44778003002a 0x3ac49889070016) (w 0xac0078005119a 0x1600380090032 0x1c002881f0fe1 0x1f8469d80448013))) (q (q (w 0x29dc33589770a56 0x28c43fb83ab0442 0x1c01c8645103e 0x2601980088017) (w 0x341c40f800b0fe9 0x1c0028013003a 0x1fdc55387fc8017 0x40c33e400f8fd6)) (q (w 0x3c2548149037a 0xc328800b1d7e 0xcc269801d0072 0x1c00480050026) (w 0x2e40f88028013 0xa40028009000e 0xf7a004c0050c76 0x56003810d044e)))))))) (q (q (q (q (q (q (w 0x20dc00a8b690681 0x23fc47e8221160e 0x16ec0db40198ca2 0x20f200fc5ad003e) (w 0x82012c015012e 0x7dc012881b16ce 0x20ea010c651003e 0x4451c8819002a)) (q (w 0x1dc010891d0442 0x25c41840198032 0x3cc08c4015802a 0x20c43428177024e) (w 0x2d94407897b0096 0x22fc4618077002a 0x194400c88c7118a 0x134c000863b0072))) (q (q (w 0x1400e80130066 0xb0c41040158006 0x32b41c88b6916ce 0x5ca00cc6510756) (w 0x6446288cb16ca 0x49c69d80cb03e2 0x13428e8037024a 0xc32880151a0e)) (q (w 0x7400980330072 0x34241584015800a 0x99451a884909ce 0x24d405c80770442) (w 0x134c01c890b11a2 0x1400e80130066 0x14c4a54019802a 0x86485892909a6)))) (q (q (q (w 0x23fc49785cb1239 0x172c46540259d06 0x9401088bf1186 0x8601c8e8309a6) (w 0x20844218391004d 0x940068848804b 0x234449a82210a3a 0x34ec06581f11216)) (q (w 0x64010804d024a 0xcc009801d002a 0x3600280390006 0x2432009c0130009) (w 0x23ec48d801f1a0e 0xe448780030076 0x2304009811f000a 0x260028009001a))) (q (q (w 0x1fc414a87bb0bdd 0x1c1108b9d197e 0x78c70b892c801b 0x343fb87d3052a) (w 0xeac01c81ab0372 0x1edc38c85350226 0x2052006c0071a8e 0x672008cb9d0022)) (q (w 0x1cac006801116ce 0xe43288d470f6e 0x346838016801b 0x2ec002401189ca) (w 0x222c046883c802b 0xe400a8f39123a 0x4c01d80110a3e 0xeac0048003000a))))) (q (q (q (q (w 0x2da450c833a802b 0x6609c8f390442 0x6fc24082e1056d 0x1dc53d8319125a) (w 0x5400c88ff16ce 0x2432880110272 0xeac00180130072 0x46002803b0c02)) (q (w 0x14d4006821b01ed 0x87a00ac0050006 0x1c1f584150a22 0x1f5c5aa88e28033) (w 0xe4402388430baa 0x29cc14a851d1042 0x64741800f154e 0xe41108015002e))) (q (q (w 0x4c00484e5000a 0x1c00883ab0006 0x64c0be814a801f 0x11c41e81df031a) (w 0xccc14a851d16ce 0x3543fb800d023a 0xe40018651001e 0x1c0098009000a)) (q (w 0x241400c8922801b 0xcec38c87b71302 0x147c09c8f390442 0x98c28e881a801f) (w 0x5648e801911fe 0x1401c800f125e 0xeac001851f0272 0x4c0048011001a)))) (q (q (q (w 0x1c0058004801b 0xec035400b801a 0x24009800d0016 0x1cfa006c0050072) (w 0x1f943168a2301e6 0x19441f584150932 0x2e02007c0070006 0x17243d38ae3070a)) (q (w 0xbac72c831b074e 0x3c74189051202 0x40018ce5037e 0x3409c80050072) (w 0x24009800b1e72 0x1aa41fc81988023 0xf9c79881b90196 0x248c31685a71446))) (q (q (w 0x105400c81c70fca 0x1c001865107d6 0x5ec50e8720802f 0x241447e851d102a) (w 0x4e40018011002e 0x240058f39001a 0x23fa008c0130442 0x2c09c800f1522)) (q (w 0x4449780130012 0x5400680050072 0x4c004800b0272 0x1401c8011125e) (w 0x1faa005c003001a 0x2c0038005103e 0x30540c285be801b 0x1bfc2258921070a)))))) (q (q (q (w 0x72c00d89690bd6 0x1dc29a82610746 0x1f1a007c5ad07fe 0x3e440781e1007a) (w 0x3c4618677011a 0x231c0008dc31062 0xe446283ff00ee 0xc01d88bf11a2)) (q (w 0x1400580130012 0x6e4511400f801a 0x1f94056862d101e 0x22fc1f584150932) (w 0x232c17580030ca2 0x1c009800b001e 0x231400980090046 0x232c00680050072))) (q (w 0x1d12008c00b001e 0x22fc017872502f6 0x169c00888c30032 0x3400788cb05d6) (w 0xc009800b118a 0x2400080050072 0x42b580048003 0xe)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543380 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3938,(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,Z1774,Z2859⟩,⟨⟨Z175,(R Z4015 u127 127),Z175,Z175⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R Z3316 u96 96)⟩,⟨⟨Z476,Z4108,Z476,Z476⟩,(R Z1230 u96 96),Z2276,Z3545⟩,⟨Z599,(R u32 Z1501 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3957,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1811,Z2909⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,(R u85 Z1107 85),Z2020,Z3339⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1325,(R u110 (R u106 Z2372 106) 110),Z3614⟩,⟨Z657,(R u32 Z1554 32),(R Z2646 u123 123),Z3864⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,Z982,(R Z1866 u108 108),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z378 u16 16),Z4055,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1144 21),Z2048,Z3433⟩,⟨⟨Z534,Z4159,Z534,Z534⟩,Z1372,Z2399,Z3654⟩,⟨Z724,(R (R Z1601 u96 96) u127 127),(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z1020,(R u37 Z1909 37),(R u110 Z3204 110)⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1193 32),(R u110 (R u106 Z2161 106) 110),Z3500⟩,⟨Z557,Z1435,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3752⟩,⟨Z812,Z1712,Z2811,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z922 114),Z1787,(R Z2881 u64 64)⟩,⟨⟨Z179,Z4020,Z179,Z179⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z3320⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,(R u121 Z1271 121),(R u110 (R u101 Z2311 101) 110),Z3566⟩,⟨Z612,(R u32 Z1512 32),Z2604,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3961,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,Z1818,(R u121 Z2940 121)⟩,⟨⟨Z287,Z4040,Z287,Z287⟩,(R u85 Z1111 85),Z2026,Z3372⟩,⟨⟨Z513,(R Z4140 u127 127),Z513,Z513⟩,(R Z1338 u122 122),(R u110 Z2379 110),Z3618⟩,⟨(R Z670 u69 69),(R u32 Z1559 32),Z2655,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3980 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,(R (R Z1870 u108 108) u116 116),(R u121 Z3137 121)⟩,⟨⟨Z388,Z4060,Z388,Z388⟩,(R u85 Z1157 85),Z2054,Z3439⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R Z1389 u123 123),Z2409,Z3661⟩,⟨Z760,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2768,Z3904⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,Z1029,(R u110 (R u101 Z1936 101) 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4094,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1199 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3509⟩,⟨Z562,(R Z1445 u96 96),(R u110 Z2465 110),Z3760⟩,⟨Z821,(R u114 Z1750 114),Z2823,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z927 114),Z1797,Z2887⟩,⟨⟨Z183,Z4025,Z183,Z183⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z3325⟩,⟨⟨(R u106 Z495 106),Z4127,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1282,(R u110 (R u106 Z2356 106) 110),Z3572⟩,⟨(R Z616 u108 108),(R u32 Z1516 32),(R (R Z2618 u49 49) u59 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,(R Z1839 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,(R u21 Z1130 21),Z2031,Z3415⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,Z1358,Z2386,Z3635⟩,⟨(R (R Z694 u16 16) u46 46),(R u32 Z1563 32),Z2665,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1008,(R u101 Z1894 101),Z3158⟩,⟨⟨Z402,(R Z4064 u127 127),Z402,Z402⟩,(R u85 Z1169 85),Z2061,Z3454⟩,⟨⟨Z546,(R Z4167 u127 127),Z546,Z546⟩,(R Z1393 u123 123),Z2417,Z3670⟩,⟨Z774,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u114 Z2791 114),Z3909⟩⟩,⟨⟨⟨Z158,Z4007,Z158,Z158⟩,(R Z1039 u116 116),(R u101 Z1941 101),Z3301⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,Z1205,(R (R Z2196 u41 41) u59 59),Z3515⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1475 85),(R u121 (R u114 Z2516 114) 121),Z3764⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 (R u106 Z1755 106) 114),Z2832,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1801,Z2901⟩,⟨⟨Z187,Z4030,Z187,Z187⟩,(R u21 Z1085 21),Z2011,Z3331⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,Z1315,(R u110 (R u106 Z2366 106) 110),Z3579⟩,⟨Z645,Z1544,(R (R Z2641 u116 116) u123 123),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R Z1844 u44 44),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z344,(R Z4049 u127 127),Z344,Z344⟩,(R u21 Z1140 21),Z2044,Z3425⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2390,Z3644⟩,⟨(R u110 Z707 110),Z1573,(R u37 (R u21 Z2710 21) 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),(R u110 Z3192 110)⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u32 Z1187 32),(R u121 Z2102 121),Z3467⟩,⟨Z551,Z1428,(R Z2432 u127 127),Z3719⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3915⟩⟩,⟨⟨⟨Z164,Z4011,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z465,(R Z4102 u127 127),Z465,Z465⟩,Z1221,(R (R Z2219 u108 108) u123 123),Z3522⟩,⟨Z593,(R u85 Z1488 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3791⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,Z2851,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z906 u50 50),Z1775,Z2869⟩,⟨⟨Z176,(R Z4016 u127 127),Z176,Z176⟩,(R u85 Z1065 85),Z1983,Z3317⟩,⟨⟨(R Z481 u42 42),Z4109,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1232 u96 96),(R u110 (R u101 Z2304 101) 110),Z3546⟩,⟨Z603,(R u32 Z1503 32),Z2594,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3958,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,Z1813,(R Z2910 u116 116)⟩,⟨⟨(R Z270 u5 5),Z4036,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),Z2022,Z3341⟩,⟨⟨(R u106 Z505 106),Z4137,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1328,(R u110 (R u106 Z2373 106) 110),Z3615⟩,⟨Z660,(R u32 Z1556 32),Z2652,Z3866⟩⟩,⟨⟨⟨Z88,Z3977,Z88,Z88⟩,Z983,(R Z1867 u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z379 u16 16),Z4056,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1145 21),Z2049,Z3434⟩,⟨⟨Z538,(R Z4160 u127 127),Z538,Z538⟩,Z1375,Z2401,Z3656⟩,⟨(R Z747 u16 16),(R (R Z1603 u96 96) u127 127),(R u101 (R u85 Z2746 85) 101),Z3900⟩⟩,⟨⟨⟨Z149,Z3997,Z149,Z149⟩,Z1023,(R u101 Z1932 101),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1195,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3505⟩,⟨Z558,Z1436,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756⟩,⟨Z814,Z1725,Z2813,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1788,(R Z2883 u64 64)⟩,⟨⟨Z180,Z4021,Z180,Z180⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z3321⟩,⟨⟨(R u106 Z489 106),(R Z4113 u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3568⟩,⟨(R Z613 u108 108),(R u32 Z1513 32),Z2613,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3962,(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,Z1824,(R u121 Z2941 121)⟩,⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),Z2028,Z3384⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,(R Z1339 u122 122),Z2382,Z3619⟩,⟨Z671,(R u32 Z1560 32),Z2656,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121)⟩,⟨⟨Z396,Z4061,Z396,Z396⟩,(R u85 Z1166 85),Z2056,Z3449⟩,⟨⟨Z543,(R Z4164 u127 127),Z543,Z543⟩,(R Z1390 u123 123),Z2412,Z3663⟩,⟨Z771,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2769,Z3905⟩⟩,⟨⟨⟨Z155,Z4003,Z155,Z155⟩,Z1036,(R u101 Z1937 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1200 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3510⟩,⟨Z565,(R Z1446 u96 96),(R u110 Z2475 110),Z3761⟩,⟨(R Z829 u96 96),(R u114 (R u106 Z1752 106) 114),Z2824,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z928 114),Z1798,Z2893⟩,⟨⟨Z184,Z4027,Z184,Z184⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z3326⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,Z1288,(R u110 (R u106 Z2361 106) 110),Z3575⟩,⟨(R Z617 u108 108),Z1525,(R Z2619 u59 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R Z1840 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,(R u21 Z1131 21),Z2035,Z3417⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R (R Z1362 u25 25) u28 28),Z2387,Z3639⟩,⟨(R (R Z695 u16 16) u46 46),Z1566,Z2666,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1010 u28 28),(R u101 Z1895 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z403,Z4079,Z403,Z403⟩,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3456⟩,⟨Z547,Z1422,Z2421,Z3680⟩,⟨Z775,Z1659,(R u114 Z2792 114),Z3911⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,(R Z1040 u116 116),Z1958,Z3302⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,Z1214,Z2207,Z3517⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1481 85),(R u114 Z2574 114),Z3784⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1756 106),Z2838,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,Z1808,(R Z2906 u116 116)⟩,⟨⟨Z188,Z4031,Z188,Z188⟩,(R u85 Z1103 85),Z2016,Z3333⟩,⟨⟨(R u106 Z500 106),(R Z4132 u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1316,(R u110 (R u106 Z2367 106) 110),Z3602⟩,⟨Z647,Z1545,(R (R Z2642 u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,Z1848,Z3052⟩,⟨⟨(R Z349 u69 69),Z4051,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),Z2045,Z3427⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),Z2391,Z3645⟩,⟨(R u110 Z712 110),Z1579,(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1015 u28 28),Z1905,Z3193⟩,⟨⟨(R u1 Z408 1),Z4085,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,(R u121 Z2106 121),Z3488⟩,⟨Z554,Z1429,Z2435,Z3721⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3916⟩⟩,⟨⟨⟨Z172,Z4012,Z172,Z172⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z470,Z4104,Z470,Z470⟩,Z1224,(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨Z594,(R u85 Z1490 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3792⟩,⟨Z883,Z1770,(R Z2853 u127 127),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z908 u50 50),Z1782,Z2878⟩,⟨⟨Z177,Z4017,Z177,Z177⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3318⟩,⟨⟨(R Z484 u42 42),Z4110,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1265 121),(R u110 (R u101 Z2307 101) 110),Z3563⟩,⟨Z605,(R u32 Z1504 32),Z2600,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z953,Z1814,(R Z2911 u116 116)⟩,⟨⟨Z284,Z4037,Z284,Z284⟩,(R u85 Z1109 85),Z2023,Z3351⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,(R Z1336 u122 122),(R u110 (R u106 Z2374 106) 110),Z3616⟩,⟨(R Z666 u69 69),(R u32 Z1557 32),Z2653,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3978,(R u1 Z90 1),(R u1 Z90 1)⟩,Z984,(R (R Z1868 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z381,Z4058,Z381,Z381⟩,Z1154,Z2050,Z3436⟩,⟨⟨Z539,(R Z4161 u127 127),Z539,Z539⟩,Z1381,Z2404,Z3658⟩,⟨(R Z749 u16 16),(R u32 Z1608 32),Z2753,Z3901⟩⟩,⟨⟨⟨Z150,Z3998,Z150,Z150⟩,Z1026,(R u110 (R u101 Z1933 101) 110),Z3231⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1196 32),Z2170,Z3506⟩,⟨Z559,Z1440,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3758⟩,⟨Z816,(R (R Z1737 u42 42) u50 50),Z2814,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z924 114),Z1791,(R Z2884 u64 64)⟩,⟨⟨Z181,Z4022,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3322⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3569⟩,⟨(R Z614 u108 108),(R u32 Z1514 32),(R (R Z2615 u49 49) u59 59),Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,Z1825,(R u121 Z2942 121)⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,Z1128,Z2029,Z3399⟩,⟨⟨Z516,Z4149,Z516,Z516⟩,(R Z1340 u122 122),Z2383,Z3620⟩,⟨Z688,(R u32 Z1561 32),Z2657,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,Z996,(R u101 Z1889 101),(R u121 Z3150 121)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,(R u85 Z1167 85),Z2057,Z3451⟩,⟨⟨Z544,Z4165,Z544,Z544⟩,(R Z1391 u123 123),Z2413,Z3665⟩,⟨Z772,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2778 u50 50),Z3906⟩⟩,⟨⟨⟨Z156,Z4004,Z156,Z156⟩,(R Z1037 u116 116),(R u110 (R u101 Z1939 101) 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3512⟩,⟨Z567,(R u21 Z1449 21),(R u110 Z2477 110),Z3762⟩,⟨Z830,(R u106 Z1753 106),Z2829,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z929 114),Z1799,Z2899⟩,⟨⟨Z185,Z4028,Z185,Z185⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3327⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,Z1305,(R u110 (R u106 Z2362 106) 110),Z3577⟩,⟨Z618,Z1532,Z2636,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R Z1842 u44 44),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,(R u21 Z1132 21),Z2042,Z3418⟩,⟨⟨Z520,(R Z4153 u127 127),Z520,Z520⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2388,Z3641⟩,⟨(R (R Z697 u16 16) u46 46),Z1571,Z2667,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1011 u28 28),(R u101 Z1896 101),(R u110 Z3187 110)⟩,⟨⟨Z404,Z4080,Z404,Z404⟩,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3458⟩,⟨Z548,Z1423,Z2426,Z3689⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),Z2794,Z3913⟩⟩,⟨⟨⟨Z160,Z4009,Z160,Z160⟩,(R Z1041 u116 116),(R u37 Z1959 37),Z3304⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,Z1215,Z2214,Z3519⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1482 85),(R u114 Z2577 114),Z3787⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 Z1757 114),Z2839,Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,Z943,Z1809,(R Z2907 u116 116)⟩,⟨⟨Z190,Z4032,Z190,Z190⟩,(R u85 Z1104 85),Z2017,Z3335⟩,⟨⟨(R u106 Z501 106),Z4134,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1317,(R u110 (R u106 Z2368 106) 110),Z3610⟩,⟨Z648,(R Z1550 u96 96),(R (R Z2644 u116 116) u123 123),Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1851,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z353,Z4052,Z353,Z353⟩,(R u21 Z1142 21),Z2046,Z3428⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,(R (R Z1367 u25 25) u59 59),Z2392,Z3651⟩,⟨(R u110 Z713 110),Z1591,(R u101 (R u85 Z2736 85) 101),Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1017,(R u37 Z1906 37),(R u110 Z3198 110)⟩,⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1190 32),(R u110 (R u106 Z2148 106) 110),Z3491⟩,⟨Z555,Z1430,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3722⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),Z2803,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z471,Z4105,Z471,Z471⟩,Z1227,(R (R Z2221 u108 108) u123 123),Z3525⟩,⟨Z596,(R u85 Z1493 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3816⟩,⟨Z894,Z1771,(R Z2856 u127 127),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,Z1785,(R Z2880 u64 64)⟩,⟨⟨Z178,Z4018,Z178,Z178⟩,(R u85 Z1068 85),(R u101 Z1986 101),Z3319⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,(R u121 Z1268 121),(R u110 (R u101 Z2310 101) 110),Z3564⟩,⟨Z608,(R u32 Z1511 32),Z2601,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3960 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,Z954,Z1817,(R u121 Z2939 121)⟩,⟨⟨Z286,Z4038,Z286,Z286⟩,(R u85 Z1110 85),Z2025,Z3352⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R Z1337 u122 122),(R u110 Z2375 110),Z3617⟩,⟨(R Z669 u69 69),(R u32 Z1558 32),Z2654,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,Z985,(R (R Z1869 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R u85 Z1156 85),Z2052,Z3437⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1384,Z2408,Z3660⟩,⟨Z759,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2767,Z3902⟩⟩,⟨⟨⟨Z151,Z3999,Z151,Z151⟩,Z1027,(R u101 Z1934 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1197 32),Z2188,Z3508⟩,⟨Z560,(R Z1441 u96 96),(R u110 Z2464 110),Z3759⟩,⟨Z818,(R u106 Z1749 106),Z2815,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z925 114),Z1796,(R Z2885 u64 64)⟩,⟨⟨Z182,Z4024,Z182,Z182⟩,Z1076,(R u101 Z1996 101),Z3323⟩,⟨⟨(R u106 Z492 106),Z4126,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3570⟩,⟨(R Z615 u108 108),(R u32 Z1515 32),(R (R Z2616 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,Z1837,(R u121 Z2943 121)⟩,⟨⟨(R Z326 u5 5),Z4044,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,Z2030,Z3412⟩,⟨⟨Z517,Z4150,Z517,Z517⟩,Z1341,Z2385,Z3632⟩,⟨(R Z692 u16 16),(R u32 Z1562 32),Z2664,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1005,(R u101 Z1890 101),(R Z3155 u127 127)⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u85 Z1168 85),Z2059,Z3452⟩,⟨⟨Z545,(R Z4166 u127 127),Z545,Z545⟩,(R Z1392 u123 123),Z2415,Z3668⟩,⟨Z773,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u114 Z2790 114),Z3908⟩⟩,⟨⟨⟨Z157,Z4006,Z157,Z157⟩,(R Z1038 u116 116),(R u110 (R u101 Z1940 101) 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R (R Z2195 u44 44) u59 59),Z3514⟩,⟨(R (R Z586 u16 16) u28 28),(R u21 Z1461 21),(R Z2486 u108 108),Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1754 114),Z2830,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,Z1800,Z2900⟩,⟨⟨Z186,Z4029,Z186,Z186⟩,(R u21 Z1081 21),Z2009,Z3328⟩,⟨⟨(R u106 Z498 106),Z4130,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1309 u25 25) u28 28),(R u110 Z2365 110),Z3578⟩,⟨(R Z644 u5 5),Z1533,Z2639,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3969,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R Z1843 u44 44),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,(R u21 Z1133 21),Z2043,Z3424⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2389,Z3642⟩,⟨(R u110 Z701 110),Z1572,Z2700,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3989,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1013 u28 28),(R u101 Z1898 101),Z3188⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,Z1182,(R u121 (R u106 Z2100 106) 121),Z3465⟩,⟨Z550,Z1424,(R Z2429 u127 127),Z3716⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3914⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u21 Z1044 21),(R u37 Z1960 37),Z3307⟩,⟨⟨Z462,(R Z4101 u127 127),Z462,Z462⟩,Z1218,(R (R Z2217 u108 108) u123 123),Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u85 Z1487 85),(R u114 Z2586 114),Z3789⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 (R u106 Z1758 106) 114),Z2842,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,Z944,Z1810,(R Z2908 u116 116)⟩,⟨⟨Z191,(R Z4033 u127 127),Z191,Z191⟩,(R u85 Z1106 85),Z2019,Z3337⟩,⟨⟨(R u106 Z503 106),Z4135,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1319,(R u110 Z2370 110),Z3613⟩,⟨Z656,Z1553,(R (R Z2645 u116 116) u123 123),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z375 u16 16),Z4053,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u21 Z1143 21),Z2047,Z3432⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,Z1369,Z2394,Z3652⟩,⟨(R u110 Z717 110),Z1596,(R u101 (R u85 Z2742 85) 101),Z3898⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,Z1018,(R u37 Z1908 37),(R u110 Z3200 110)⟩,⟨⟨(R u1 Z417 1),Z4089,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1191 32),(R u110 (R u106 Z2150 106) 110),Z3495⟩,⟨Z556,Z1434,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3724⟩,⟨Z810,(R u101 (R u65 Z1704 65) 101),Z2806,Z3918⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z473,Z4107,Z473,Z473⟩,(R Z1229 u96 96),(R Z2222 u123 123),Z3540⟩,⟨Z597,Z1500,(R (R u114 Z2592 114) u122 122),Z3817⟩,⟨Z895,Z1773,(R Z2858 u127 127),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
