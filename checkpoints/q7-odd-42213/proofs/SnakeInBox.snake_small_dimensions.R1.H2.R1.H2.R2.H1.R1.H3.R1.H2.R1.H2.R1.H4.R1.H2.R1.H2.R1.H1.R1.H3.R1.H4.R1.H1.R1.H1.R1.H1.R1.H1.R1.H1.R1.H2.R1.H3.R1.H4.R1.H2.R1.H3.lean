import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 57349) (lf 11215841098488869093392) (lf 69825498701903) (lf 3277149)) (node (lf 13892722831) (lf 11658630518499585720364) (lf 131407143297191) (lf 126458065109076)) (node (lf 14832328845) (lf 116561924366468) (lf 1876149) (lf 14832328845)) (node (lf 96218610196615) (lf 5839151123) (lf 3293463) (lf 96218610196615))) (node (node (lf 10000343173) (lf 3959857203) (lf 17114587355) (lf 3309935)) (node (lf 5570207763) (lf 9298023808194401697964) (lf 68726792429645) (lf 138553901154406)) (node (lf 12819062927) (lf 14631420108) (lf 68727664771132) (lf 12819062927)) (node (lf 8560081976655523119240) (lf 122610110881991) (lf 3195179) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 12416508055) (lf 9445746397716005191840) (lf 125355600674856)) (node (lf 10182981059645083369476) (lf 140200686117039) (lf 69826438094895) (lf 10182981059645083369476)) (node (lf 1581217) (lf 6376005711) (lf 17249067261) (lf 1581217)) (node (lf 3984766962290204639244) (lf 6376087635) (lf 3277117) (lf 3984766962290204639244))) (node (node (lf 92918464454791) (lf 4228358203) (lf 486445941139456036) (lf 125357211287616)) (node (lf 2214780949) (lf 35738154827808) (lf 1153051262549885104) (lf 2214780949)) (node (lf 55528894275589) (lf 1712209) (lf 3187075) (lf 55528894275589)) (node (lf 12819243183) (lf 139103322218715) (lf 3342663) (lf 12819243183)))) (node (node (node (lf 1106053) (lf 12953460911) (lf 12913288357382577635406) (lf 3318163)) (node (lf 1187857) (lf 12953559227) (lf 1908841) (lf 125358687682646)) (node (lf 846764701211852940) (lf 56630687883271) (lf 8523849851) (lf 846764701211852940)) (node (lf 15503581351) (lf 51132995510293) (lf 3178789) (lf 15503581351))) (node (node (lf 11074117765) (lf 1482805) (lf 17114587343) (lf 3219847)) (node (lf 10134659219) (lf 1432179870104240174) (lf 1639378441399271468) (lf 10134659219)) (node (lf 855771900466610318) (lf 7315529805) (lf 69827243663455) (lf 855771900466610318)) (node (lf 483375) (lf 118761685827734) (lf 3326251) (lf 483375))) (node (node (lf 13355835527) (lf 12349390998) (lf 6913040483) (lf 1474612)) (node (lf 14295408773) (lf 1564847) (lf 17114718439) (lf 14295408773)) (node (lf 15101075617) (lf 5302181903) (lf 17249067233) (lf 15101075617)) (node (lf 11611185293) (lf 122060556427418) (lf 3277119) (lf 11611185293))) (node (node (lf 1207006484530044932) (lf 12819341499) (lf 1892455) (lf 139650862661696)) (node (lf 2147663892) (lf 9445602264933595545776) (lf 811091) (lf 2147663892)) (node (lf 99517413531813) (lf 15101206735) (lf 3260675) (lf 99517413531813)) (node (lf 11745419407) (lf 123709890928845) (lf 3260747) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 123710025162959) (lf 3195245)) (node (lf 114910844559501) (lf 106115557138605) (lf 66527500738601) (lf 126458870415456)) (node (lf 990895282450497676) (lf 117661570228358) (lf 8523833403) (lf 990895282450497676)) (node (lf 26940786663461) (lf 50583239688212) (lf 3309861) (lf 26940786663461))) (node (node (lf 1543577607) (lf 32988906012708) (lf 53332690051105) (lf 117657408552976)) (node (lf 1220629) (lf 1432213954964701230) (lf 16980484301) (lf 1220629)) (node (lf 999903581619536014) (lf 14027432133) (lf 69827176546366) (lf 999903581619536014)) (node (lf 12483674284) (lf 136904298930389) (lf 3309873) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 16711622837) (lf 57731139264581) (lf 125356405981236)) (node (lf 5838659591) (lf 35738356260913) (lf 16040714415) (lf 5838659591)) (node (lf 123708011454609) (lf 14027448519) (lf 17249050849) (lf 123708011454609)) (node (lf 3288719399) (lf 68725718605909) (lf 3178821) (lf 3288719399))) (node (node (lf 11610988677) (lf 1548349) (lf 56631493189671) (lf 1867876)) (node (lf 155037179535378) (lf 9445602263833815416992) (lf 2072825) (lf 155037179535378)) (node (lf 99517413499013) (lf 123709085556881) (lf 3350935) (lf 99517413499013)) (node (lf 1450033) (lf 14832804045) (lf 3244369) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 106114751733905) (lf 15101321423) (lf 3162479)) (node (lf 7674638256168252850312) (lf 16980123837) (lf 15638241449) (lf 126459138850916)) (node (lf 12819112087) (lf 745551) (lf 68727731888189) (lf 12819112087)) (node (lf 468396903785332744) (lf 51682885648454) (lf 3260711) (lf 468396903785332744))) (node (node (lf 4764852231) (lf 12685090997) (lf 53332622835744) (lf 1376296)) (node (lf 3556941829) (lf 12953575599) (lf 1957999) (lf 3556941829)) (node (lf 6510092321) (lf 15906480269) (lf 140754603065534) (lf 6510092321)) (node (lf 7315267629) (lf 136354476007636) (lf 3309875) (lf 7315267629))) (node (node (lf 1140924421) (lf 106115288703145) (lf 59930430971973) (lf 1572928)) (node (lf 1237127) (lf 292768064666468384) (lf 1153052362330144944) (lf 1237127)) (node (lf 29139809902597) (lf 13893165199) (lf 17249018049) (lf 29139809902597)) (node (lf 7449468967) (lf 68725718556749) (lf 3342661) (lf 7449468967))) (node (node (lf 9731956871) (lf 35738221977645) (lf 468430992672604198) (lf 2080894)) (node (lf 14698111123) (lf 1459212463857246212) (lf 2072805) (lf 14698111123)) (node (lf 56627600613383) (lf 5839167571) (lf 3178773) (lf 56627600613383)) (node (lf 35737416605737) (lf 53332690034775) (lf 3227987) (lf 35737416605737))))) (node (node (node (node (lf 155653) (lf 11215908654132681342992) (lf 69825364451415) (lf 3293533)) (node (lf 11745222791) (lf 11658900736126696767532) (lf 130857454854342) (lf 136353669906516)) (node (lf 12684796045) (lf 125358554259588) (lf 1745077) (lf 12684796045)) (node (lf 11342766215) (lf 12470404365078758055954) (lf 3162395) (lf 11342766215))) (node (node (lf 11074084997) (lf 3557187603) (lf 140202699579599) (lf 3342703)) (node (lf 1812127763) (lf 1564735) (lf 68726792429613) (lf 139653412798566)) (node (lf 12819030159) (lf 1679437) (lf 68726725247036) (lf 12819030159)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 3244331) (lf 8560118009301034107016))) (node (node (lf 11208302727) (lf 104465954029718) (lf 9445746397716005126304) (lf 138549740404776)) (node (lf 12147925139) (lf 17114341567) (lf 1648386740300070990) (lf 12147925139)) (node (lf 1843361) (lf 7449747535) (lf 141304359002337) (lf 1843361)) (node (lf 11879686309) (lf 8255168603) (lf 3309885) (lf 11879686309))) (node (node (lf 92918464454789) (lf 4094124083) (lf 468429893160960036) (lf 126456722931776)) (node (lf 1543675913) (lf 106115691421857) (lf 1007715) (lf 1543675913)) (node (lf 10773132750418941878276) (lf 53331750412305) (lf 3195139) (lf 10773132750418941878276)) (node (lf 11879702671) (lf 15101305051) (lf 3162443) (lf 11879702671)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 123710025195735) (lf 3342687)) (node (lf 2951623176328392572936) (lf 139101174472891) (lf 66527500755045) (lf 136353804124246)) (node (lf 990879889287708812) (lf 1468229558850871302) (lf 8389615707) (lf 990879889287708812)) (node (lf 15503515783) (lf 50583239802948) (lf 3195173) (lf 15503515783))) (node (node (lf 13221601413) (lf 33538661834773) (lf 9371954918371161194702) (lf 98965710602256)) (node (lf 10403094675) (lf 11732696719620923932718) (lf 16980484325) (lf 10403094675)) (node (lf 999887088542466190) (lf 6241755205) (lf 69827243532351) (lf 999887088542466190)) (node (lf 163831125229612) (lf 122060220711062) (lf 3178801) (lf 163831125229612))) (node (node (lf 11208417415) (lf 12752044182) (lf 194620404039779) (lf 116560312827956)) (node (lf 954862087049461892) (lf 17114325167) (lf 16040911055) (lf 954862087049461892)) (node (lf 12953329809) (lf 7449862223) (lf 17249067201) (lf 12953329809)) (node (lf 15906349229) (lf 1810525) (lf 3309887) (lf 15906349229))) (node (node (lf 9731940485) (lf 12685107355) (lf 61029942616135) (lf 1736788)) (node (lf 1476558856) (lf 9445602264933595545760) (lf 811059) (lf 1476558856)) (node (lf 125905692598437) (lf 123709085573265) (lf 3293443) (lf 125905692598437)) (node (lf 16040452263) (lf 15101305045) (lf 3293515) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 140202833862871) (lf 3244397)) (node (lf 6493974569610265067656) (lf 12953559221) (lf 15638257893) (lf 136354475212896)) (node (lf 990895282853150860) (lf 126457663250566) (lf 2072701) (lf 990895282853150860)) (node (lf 22542605918217) (lf 990910679573102740) (lf 3326245) (lf 22542605918217))) (node (node (lf 2617319431) (lf 32988906012692) (lf 53332622934096) (lf 123154966773776)) (node (lf 3556941843) (lf 12953575611) (lf 16980484269) (lf 3556941843)) (node (lf 1318945) (lf 14832771277) (lf 69827176415294) (lf 1318945)) (node (lf 1417261) (lf 123159866687700) (lf 3162419) (lf 1417261))) (node (node (lf 1122313) (lf 12953526441) (lf 59930162520133) (lf 126455917625396)) (node (lf 1252047976952643590) (lf 35738356260897) (lf 140203773255855) (lf 1252047976952643590)) (node (lf 1351717) (lf 14966989007) (lf 17249050817) (lf 1351717)) (node (lf 4228259887) (lf 53332555767885) (lf 3227973) (lf 4228259887))) (node (node (lf 13758472325) (lf 35738222026805) (lf 61029808136231) (lf 1884262)) (node (lf 1269907) (lf 1613893) (lf 2040037) (lf 1269907)) (node (lf 1026915284316102788) (lf 14027432081) (lf 3178761) (lf 1026915284316102788)) (node (lf 35737416622121) (lf 16980353229) (lf 3260753) (lf 35737416622121)))) (node (node (node (lf 4630683653) (lf 12953460905) (lf 17114603743) (lf 3211631)) (node (lf 7674638256168252833928) (lf 12685058221) (lf 16712016041) (lf 136354743648356)) (node (lf 14966595735) (lf 181425459019852) (lf 68726792364093) (lf 14966595735)) (node (lf 468400752277372936) (lf 51682885648406) (lf 3309863) (lf 468400752277372936))) (node (node (lf 2617434119) (lf 846777897163456660) (lf 53332488618016) (lf 116559507521576)) (node (lf 5704425477) (lf 1581247) (lf 69826438291535) (lf 5704425477)) (node (lf 53330676293649) (lf 8707854109071898083468) (lf 140754602934462) (lf 53330676293649)) (node (lf 4094009381) (lf 6376104027) (lf 3326259) (lf 4094009381))) (node (node (lf 2751537157) (lf 136902151184553) (lf 57731139018789) (lf 116561118134336)) (node (lf 14429642887) (lf 35738289143856) (lf 1071986469257216176) (lf 14429642887)) (node (lf 55528894308389) (lf 16040845519) (lf 17248821441) (lf 55528894308389)) (node (lf 7449600047) (lf 12839366271999406669900) (lf 3211591) (lf 7449600047))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 495453140528185382) (lf 117661971955796)) (node (lf 14698373275) (lf 1459221259950268420) (lf 2072789) (lf 14698373275)) (node (lf 1324083581899038726) (lf 6107603027) (lf 3227925) (lf 1324083581899038726)) (node (lf 26941055115281) (lf 69825498701915) (lf 3277139) (lf 26941055115281))))) (node (node (node (node (lf 155655) (lf 106114751783081) (lf 69825364418639) (lf 3342685)) (node (lf 13892968591) (lf 11658900734477227950124) (lf 130857454854310) (lf 139652204838996)) (node (lf 14832607381) (lf 1630279) (lf 2039929) (lf 14832607381)) (node (lf 15503532199) (lf 1744981) (lf 3326235) (lf 15503532199))) (node (node (lf 13221568645) (lf 3959840787) (lf 14967038159) (lf 3252619)) (node (lf 3422740499) (lf 69823350956091) (lf 1639378441399468108) (lf 139654620758136)) (node (lf 14966841495) (lf 5436448837) (lf 1153060608667254972) (lf 14966841495)) (node (lf 385069) (lf 122060287959238) (lf 3260715) (lf 385069))) (node (node (lf 13355786375) (lf 12752191654) (lf 9445746397715736690848) (lf 139649252048936)) (node (lf 14295408787) (lf 1564859) (lf 1648378493358686254) (lf 14295408787)) (node (lf 12953329809) (lf 6375989319) (lf 141304359002305) (lf 12953329809)) (node (lf 12685025453) (lf 14967087323) (lf 3211583) (lf 12685025453))) (node (node (lf 92368171745412) (lf 4228341811) (lf 486445941139210276) (lf 136352327729216)) (node (lf 2214780937) (lf 106115557171377) (lf 1007699) (lf 2214780937)) (node (lf 10773348923201055662084) (lf 53331750395921) (lf 3227907) (lf 10773348923201055662084)) (node (lf 16040468655) (lf 14832853205) (lf 3195211) (lf 16040468655)))) (node (node (node (lf 9798992004) (lf 106114751766697) (lf 140202833862875) (lf 3309923)) (node (lf 97316510998665) (lf 12685107381) (lf 57731273498665) (lf 139652339056726)) (node (lf 990895282853200020) (lf 127008023109831) (lf 8389615675) (lf 990895282853200020)) (node (lf 1035923583082487942) (lf 50583239802900) (lf 3227941) (lf 1035923583082487942))) (node (node (lf 13221666949) (lf 29140480991253) (lf 1843297) (lf 1179664)) (node (lf 10403111059) (lf 1432213955031851066) (lf 15906676941) (lf 10403111059)) (node (lf 999903581619568790) (lf 7315497029) (lf 69826438225983) (lf 999903581619568790)) (node (lf 1433773) (lf 123709622509781) (lf 3211569) (lf 1433773))) (node (node (lf 13355901063) (lf 12953526453) (lf 1876069) (lf 117659824472116)) (node (lf 1237015) (lf 2089151) (lf 17114718415) (lf 1237015)) (node (lf 15100813457) (lf 7449731087) (lf 141304358772929) (lf 15100813457)) (node (lf 8707709976289488437388) (lf 53332555817045) (lf 3326271) (lf 8707709976289488437388))) (node (node (lf 11611021453) (lf 12819325083) (lf 61029808365639) (lf 1753174)) (node (lf 2147663880) (lf 9445602264933595480224) (lf 679987) (lf 2147663880)) (node (lf 99517145063557) (lf 14027448465) (lf 3318163) (lf 99517145063557)) (node (lf 16040583343) (lf 15101305037) (lf 3342667) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 12953460909) (lf 15101321431) (lf 3309933)) (node (lf 7674566190327676371080) (lf 12953559213) (lf 16712016103) (lf 138553498501216)) (node (lf 10805797015) (lf 647245) (lf 68727732019293) (lf 10805797015)) (node (lf 26940786647049) (lf 1761367) (lf 3211559) (lf 26940786647049))) (node (node (lf 4764803079) (lf 29140413874196) (lf 436900847076114464) (lf 136349106503696)) (node (lf 5704425491) (lf 12953575611) (lf 15906480301) (lf 5704425491)) (node (lf 4362346513) (lf 15906513101) (lf 69826371108926) (lf 4362346513)) (node (lf 3288703013) (lf 136354006221012) (lf 3195187) (lf 3288703013))) (node (node (lf 1140924423) (lf 16711688377) (lf 59930162520101) (lf 138550545711156)) (node (lf 1237139) (lf 35738356162593) (lf 17248919785) (lf 1237139)) (node (lf 29140078370853) (lf 14966972615) (lf 141304224555201) (lf 29140078370853)) (node (lf 7449485359) (lf 68725987057749) (lf 3260741) (lf 7449485359))) (node (node (lf 13758734477) (lf 68723839311931) (lf 495453140528414790) (lf 2031736)) (node (lf 1532059) (lf 55531042086981) (lf 2040021) (lf 1532059)) (node (lf 1368103) (lf 15101206673) (lf 3326217) (lf 1368103)) (node (lf 26941189333009) (lf 9298167940976811344076) (lf 3293521) (lf 26941189333009)))) (node (node (node (lf 4630814725) (lf 11879653521) (lf 140202699612375) (lf 3244399)) (node (lf 1543675923) (lf 16980091061) (lf 1117020816129425576) (lf 138553766936676)) (node (lf 10403111055) (lf 1695949) (lf 68727664902236) (lf 10403111055)) (node (lf 468400752277356552) (lf 47834259308566) (lf 3326247) (lf 468400752277356552))) (node (node (lf 4764917767) (lf 12819308711) (lf 9445746397716005191888) (lf 117659019165736)) (node (lf 5704687637) (lf 17114341567) (lf 69826438291503) (lf 5704687637)) (node (lf 1297089473536073744) (lf 1695823) (lf 1153061708313116862) (lf 1297089473536073744)) (node (lf 7315234853) (lf 6241869907) (lf 3178813) (lf 7315234853))) (node (node (lf 2751602697) (lf 1116998273120764072) (lf 59930162274341) (lf 117660629778496)) (node (lf 1761431) (lf 35738289143840) (lf 1153052362329948336) (lf 1761431)) (node (lf 55528088969221) (lf 14966972559) (lf 9482770506747171569856) (lf 55528088969221)) (node (lf 4058562945784431820814) (lf 12839492374438441861196) (lf 3227975) (lf 4058562945784431820814))) (node (node (lf 113809185431687) (lf 68723839311917) (lf 131407277777063) (lf 123159530176596)) (node (lf 10403094669) (lf 125908377247941) (lf 2072757) (lf 10403094669)) (node (lf 1324114368627269638) (lf 5704933395) (lf 3277077) (lf 1324114368627269638)) (node (lf 35737416605713) (lf 53332690001999) (lf 3178845) (lf 35737416605713))))) (node (node (node (node (lf 141838207991812) (lf 106114751783057) (lf 12913288357932669026382) (lf 3211615)) (node (lf 927837190414786694) (lf 106115557187765) (lf 127558852591782) (lf 123159664394326)) (node (lf 14832607373) (lf 56630687948871) (lf 1153058409375531192) (lf 14832607373)) (node (lf 11745419399) (lf 51132995624981) (lf 3326241) (lf 11745419399))) (node (node (lf 10000375941) (lf 1378133375302656018) (lf 17114587351) (lf 3187075)) (node (lf 5570224147) (lf 69823350956079) (lf 1639370194458083372) (lf 139654889193596)) (node (lf 14966841487) (lf 6241787981) (lf 2089087) (lf 14966841487)) (node (lf 483373) (lf 122060287959190) (lf 3309867) (lf 483373))) (node (node (lf 11208351879) (lf 12752191638) (lf 9445746396616225063072) (lf 105565196386356)) (node (lf 12147925125) (lf 17114325179) (lf 1648386740299874350) (lf 12147925125)) (node (lf 15100813457) (lf 7449731143) (lf 17249067257) (lf 15100813457)) (node (lf 15906250925) (lf 14967070875) (lf 3244351) (lf 15906250925))) (node (node (lf 1155085) (lf 4501284810151336230938) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 2214764553) (lf 7121298999747529801888) (lf 1007667) (lf 2214764553)) (node (lf 10773348927599370608644) (lf 1513254010252525584) (lf 3252619) (lf 10773348927599370608644)) (node (lf 12819226791) (lf 16980353243) (lf 3244363) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 15101321435) (lf 3178861)) (node (lf 114908697043081) (lf 16980091067) (lf 66527500754985) (lf 125359358771296)) (node (lf 990895282853200012) (lf 118211393151111) (lf 8523833435) (lf 990895282853200012)) (node (lf 1384489) (lf 46734747664404) (lf 3260709) (lf 1384489))) (node (node (lf 1105927) (lf 33538661720085) (lf 53332690051153) (lf 116557896908816)) (node (lf 84672462880915) (lf 1432213955031851054) (lf 15906676909) (lf 84672462880915)) (node (lf 999903581619568782) (lf 7315628109) (lf 69827176546398) (lf 999903581619568782)) (node (lf 1532077) (lf 136904298930391) (lf 3260721) (lf 1532077))) (node (node (lf 13356032135) (lf 12416622761) (lf 59930430972003) (lf 123157382692916)) (node (lf 5838659603) (lf 1581121) (lf 17114718383) (lf 5838659603)) (node (lf 15101075617) (lf 4058707078566841466894) (lf 17249050873) (lf 15101075617)) (node (lf 1433647) (lf 68725987057755) (lf 3350935) (lf 1433647))) (node (node (lf 13758505101) (lf 104466222637210) (lf 61029808365607) (lf 1835104)) (node (lf 2147647496) (lf 9445602264933327044768) (lf 67076786634802) (lf 2147647496)) (node (lf 125905424130181) (lf 15101206733) (lf 3326211) (lf 125905424130181)) (node (lf 8781505959783715618958) (lf 16980386013) (lf 3178833) (lf 8781505959783715618958)))) (node (node (node (lf 4630618117) (lf 11879686289) (lf 140202833862863) (lf 3342701)) (node (lf 7674638256168252850316) (lf 139101174472877) (lf 15638257833) (lf 139653010145376)) (node (lf 14966595739) (lf 745549) (lf 68727732019261) (lf 14966595739)) (node (lf 468400752277372964) (lf 52232641372183) (lf 3227943) (lf 468400752277372964))) (node (node (lf 1543626759) (lf 32988905898004) (lf 53332622934048) (lf 105564391079976)) (node (lf 46732801122323) (lf 140200686117051) (lf 1135037413527748780) (lf 46732801122323)) (node (lf 6509830161) (lf 14832738445) (lf 140754603065566) (lf 6509830161)) (node (lf 4094042157) (lf 136354476007638) (lf 3227955) (lf 4094042157))) (node (node (lf 2751537159) (lf 16711622825) (lf 55531981545509) (lf 139650057355316)) (node (lf 14429642899) (lf 35738221944865) (lf 1153052362330144976) (lf 14429642899)) (node (lf 55528357437477) (lf 16040714439) (lf 17249018081) (lf 55528357437477)) (node (lf 4228243495) (lf 68725987057741) (lf 3293509) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 68723570860085) (lf 495453140528414758) (lf 2064508)) (node (lf 1794203) (lf 55531042021381) (lf 2039989) (lf 1794203)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 3260685) (lf 56628003282983)) (node (lf 35737416622097) (lf 1826911) (lf 3162451) (lf 35737416622097)))) (node (node (node (lf 2508919334607006007301) (lf 12953460881) (lf 14967070935) (lf 3285391)) (node (lf 3422724115) (lf 16980091053) (lf 1941613) (lf 139653278580836)) (node (lf 14966546583) (lf 1794255) (lf 68727664902204) (lf 14966546583)) (node (lf 8560118009301034123428) (lf 51682885550102) (lf 3162411) (lf 8560118009301034123428))) (node (node (lf 4765048839) (lf 12819308695) (lf 8302034753247350751392) (lf 123156577386536)) (node (lf 46732801122309) (lf 12953575599) (lf 61029808201775) (lf 46732801122309)) (node (lf 1319057) (lf 5436465223) (lf 140203706269886) (lf 1319057)) (node (lf 7315365933) (lf 8255152219) (lf 3244349) (lf 7315365933))) (node (node (lf 9740061023700435124228) (lf 1531963) (lf 486445941139456068) (lf 123158187999296)) (node (lf 14429642887) (lf 35738289045536) (lf 1153052362061512880) (lf 14429642887)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 3162371) (lf 55528894341157)) (node (lf 11879702695) (lf 123709890978005) (lf 3293511) (lf 11879702695))) (node (node (lf 11745239183) (lf 68723570810925) (lf 128108608413863) (lf 125358553464916)) (node (lf 12684845197) (lf 117111747289221) (lf 1876181) (lf 12684845197)) (node (lf 11745435815) (lf 6107619411) (lf 3277079) (lf 11745435815)) (node (lf 35737416572945) (lf 69825498701911) (lf 3195229) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa618383fd0731 0x8ea355c0bd01d1 0x1ab606381710536 0x1abe063816d0475) (w 0xe6a358c5090a65 0x13941c546b386f2 0xb040d846b58a3a 0x139429942b7856e)) (q (w 0x4c4026835e8583 0x7960f081e50832 0x92a35bc0bd0465 0x6c4165853903d6) (w 0x7ae292828f053e 0x1ae620c840f0641 0xe3235dc4ed0735 0x30c08446bd86f2))) (q (q (w 0x187c2cc46bf81e6 0xad415f81b08b33 0x1b0e22484748d83 0x90a362c6290bc9) (w 0xb3412346c7859a 0xe9a365c6690d93 0x139429746cd882a 0x5a40d846cf8732)) (q (w 0x1b4e245868e8da3 0x149236ac20d0361 0x15b42c046d78956 0x13c427d86828adb) (w 0x13f427d864a8b03 0x169c30485ea8db3 0x192236dc1ab0636 0xd3436746dd89ee)))) (q (q (q (w 0x86c17443498692 0x1b3e0b4823a869b 0x16a60d585710b51 0x1b7e15d81830485) (w 0x6c2370c4eb08c5 0x12c429241c38386 0x5fc12146e387e6 0xb1e16381b08dcb)) (q (w 0xe3a373c49f0a49 0x143c29946e986f2 0x1bb6276838e8dd7 0xf222d3c5a70355) (w 0x86c17740f981f2 0x1bc6186866c8ddf 0x1482379c15b046d 0x1bde13d86f58a12))) (q (q (w 0xd541e3c3c70855 0x1482215c1310252 0xffc1cc46f989ce 0xc6c362861a8df7) (w 0x159237fc4c50dfb 0x1c2d187018c4a 0x1c38085e68e07 0x127c28f47018636)) (q (w 0x1c1e31285e68e0b 0xf22384c4e308c1 0x6c2385c0f707ce 0x118a147c28f053e) (w 0x15c42b7470d82b6 0xe2c274845e8adf 0x1c3e0ad81968ae3 0x10da388c27b0a41))))) (q (q (q (q (w 0x2f41c647138272 0x1c5e1ea87128e2b 0x135a38cc23d0a71 0x14e20e3c4df038e) (w 0x14da38dc481059a 0x12da1d0c5070742 0xc4225bc4d7038e 0xeca1aac53706aa)) (q (w 0xb8226bc50709ea 0x1974326813904f6 0x137c0f8825504a2 0x107c1d3471d86a2) (w 0x1c8614a86c08e3f 0x504391c2f105de 0x1b0414482ea8e4b 0x13d433547278362))) (q (q (w 0x1cae284851c8e53 0x1a396c14105d5 0x1a7a2b2c5670aca 0xe322b3c15b09e6) (w 0x1cc605e872f89da 0x2f439885670469 0x1c6c0c283d50c8a 0x1c7428345678e52)) (q (w 0x13c21683b30622 0x1af41c2848108fe 0x1c6e39480bd07aa 0x1c760f381df05d1) (w 0xbc419a814b06ed 0xcd621684df09b2 0xacc19a82150361 0x141c1d1871d048e)))) (q (q (q (w 0x120423f865904aa 0x1424290827b04e2 0xc34394856707aa 0x1cbc11a430d8e36) (w 0xe8e15d8246866b 0x4b22b3c13901dd 0xc3436e471b81ea 0x1cbe02e80ec861b)) (q (w 0x3a2398c5a90c45 0xcb428e4733819a 0x142438886dc8e6b 0xa8c298473787aa) (w 0x1cee17b86708e73 0x1962381c7030355 0xc3439b873d8ab2 0x1cfe27382328e6f))) (q (q (w 0x1c46388827b017a 0x195a3a0c5470cd1 0x15643a047438a8e 0xc341ea87110e6e) (w 0x168e2d181aa8e83 0x1d161c684e50a39 0x117a3a3c4e70a39 0x179c18d474989c6)) (q (w 0xa1e14381b08bcf 0xa3614d828d0361 0x1d2e1c584e50a41 0x1d0439b84f70e85) (w 0x3dc1e4430d861a 0x8d23a0c4210e6f 0x2f411a47438dda 0x1d3e03681cc8e9b)))))) (q (q (q (q (q (w 0xe2a3a8c4e70a65 0x157c003475387a6 0x13c433b455f8ac2 0x1af2186c30d0ac3) (w 0xfdc21b4755817a 0x1d6607b83208eaf 0x1cc23adc3790739 0x14cc0ed84c5054a)) (q (w 0x2e407747318a5e 0x1c1613d87048ebb 0xb9a186c30d0cd5 0x3cc086475f8282) (w 0x1be637c82328ec3 0x25a2c1c6270b05 0x13d41864763842e 0x18f41ff8644861b))) (q (q (w 0x1d9e07980ae8ecb 0x61431b4769818a 0x1db607b810c8ed7 0x1482055c0ab0255) (w 0x1b14303476f87aa 0xa82204c4090636 0x7a4043426b84d6 0xa1e1488286810f)) (q (w 0xd52150c4810e31 0x11fc02782a10742 0x2f411b42a18902 0xa86150867886ab) (w 0x4c409683590eb1 0x13941c743a18d72 0xc342ab869688ff 0xa8615085470542)))) (q (q (q (w 0x1b1611a84eb08c1 0x138238cc20905dd 0x14ea23ec4dd08fa 0x17431647598826) (w 0xa2414a81b08ee3 0x1dce20d853a8513 0x922365c0cd0d95 0x1b6a027c04d009e)) (q (w 0x141a3bac4bb097a 0x8243934777892a 0x1de63918727842a 0x1b023bdc209050d) (w 0x1df617582f1042a 0x11123bfc4150889 0x111a3c0c3690822 0x155c3bb478387da))) (q (q (w 0xbc410986c08eef 0x1fc0f7478585d6 0x1e260c482448f0f 0x9123c5c0f504dd) (w 0xeb41d3478d857a 0x84011823a8f1f 0x8e07a810c8043 0x70a3c8c48f0ce5)) (q (w 0xfdc09841c383c2 0x1e5626485368f27 0x9222b7c56f000d 0x62c12447978086) (w 0xbbc15c82868f33 0x1fc098479b85e2 0xb1e16582c68f3b 0x1e7e12381e70491))))) (q (q (q (q (w 0xe9a3d0c44908ed 0x7a409847a38826 0x91a3d2c2c90486 0x112423c47a7858e) (w 0x10c02380928f53 0x6c415c87188f57 0x6c238cc2970516 0x90a14bc2970516)) (q (w 0x142429847ad8576 0xc6c38385d28f5f 0x1dec3be470785f6 0x7240b9477b8f36) (w 0x11c04340298052 0x72606c86de810f 0xd221d0c1430741 0x78c0f24349880a))) (q (q (w 0x7962b5800683c7 0x1a2b1c563000d 0x167c0d540078ad2 0x15ae2d081aa8ad3) (w 0x89a0d5c5a50355 0x16d4113459f8b6e 0x16962dc82268b43 0x89a2d9c5b3044d)) (q (w 0x178c18d42278b76 0x16de2f2831a8b6b 0xc6a2dcc5e90635 0x17b418d45bb8bd6) (w 0x178e2fc83828637 0xe0a2f2c5fb0705 0x183422543838bee 0x17a631386188897)))) (q (q (q (w 0x16ca2b4c6270ad1 0x189c2da45b38c4e 0xe0e31383828b6b 0x17fa2c5c6290b15) (w 0x18a430845eb8c52 0x158e31485628bdb 0x16822b5c6290ad5 0x18a42db45a18c52)) (q (w 0x15ee312857a8b6f 0x165a2c6c6250b19 0x18942e945978c4a 0x177631285dc8ba7) (w 0x178a2cfc6250b3d 0x187c2c745e38c4a 0x175630f85d48b1f 0x16ba2bbc61f0aed))) (q (q (w 0x187c2f945af8c3e 0x1e30f80068be7 0x16e20d5c61f0355 0x18242eb45b98c3e) (w 0x177e30485de8baf 0x180a2fac6090be9 0x18240f245f78c12 0x16ee30485ba83cb)) (q (w 0x164a2e6c5cf0b99 0x173c2c245938b9e 0x16762e7859c8b0b 0x161a2bac5cf0ae9) (w 0x173c11345878b9e 0x72612981c8844f 0x8c22e7c15b0d89 0x19c22fcc15b0dc2))))))) (q (q (q (q (q (q (w 0x88438145fb8922 0x8cc0ac85ff8446 0x6142434603846e 0x183619686da8c13) (w 0x184623084630372 0xbba30cc4c90a71 0xa5c103861f8572 0x1eac12446258f0a)) (q (w 0x174417c462781be 0x8ec01481128c53 0x1184271851c8d8b 0xdf41bd87008dbf) (w 0x1e1637682328dc3 0x1e6e0bb81790e05 0x84e10982070361 0x1baa3d5c3f3021d))) (q (q (w 0x30c00646eb87f6 0x28e05180f08f63 0x2ba385c41f0e15 0x1ece06180f301ae) (w 0x1e06980070afd 0x1ed612680dd0745 0x1cca3dbc45309dd 0x1ee617382430266)) (q (w 0x1eee1e683fb086d 0xaba3dec4270a75 0x13ba156c2ad0352 0x6ac2e042af88ae) (w 0x14ea3e0c2850f7f 0x151421387c38586 0x109420f83208f8b 0x1f1e2a2853a883f)))) (q (q (q (w 0xb9a3e4c2c305d9 0x1b404947cb849a 0x93412347cd80f2 0x1f4615d87ca8f9f) (w 0x10ea3e9c0df0019 0x142c20447d587aa 0x14c23ebc6f50a42 0x16ec20485a704c2)) (q (w 0x1f6628685208813 0x14c206bc0d70fa5 0x14d23e9c1d303aa 0xbb23edc1d303aa) (w 0x5043e847dd8aa6 0x3b401d81988fbf 0xb3429d47e180ae 0x1f223f2c5410fc7))) (q (q (w 0x19623f3c54b0282 0x1fae09c87e98f6a 0x1fb62da860f0951 0x196a3f7c4fd0ced) (w 0x6e43f647f18a06 0x1f262a587c88fdb 0x16aa3f9c4c50a5d 0x17ba3fac2030ad2)) (q (w 0x12a23fbc3670b6a 0x15bc2ec47f98372 0x3023fdc01b05f2 0x1e1a3fec55f0af2) (w 0x150429b47878592 0x200600d80ee8fff 0x168a401c1ff0cb1 0x14c2402c2650b3e))))) (q (q (q (q (w 0x152c3e14807898a 0x1f2e14987ca9013 0x4cc32c880b8576 0x98c277480d8272) (w 0x204606e83aa901f 0x1fda406c1f11019 0x12841fd843b0682 0x1312409c5090a3a)) (q (w 0xf4204845508f2 0x2d406987e10076 0x204c02e80ef01da 0x15fc37a81b70fa6) (w 0xfec2dd86210b72 0xd04284851d0942 0x406044098876 0x16e42bc857f01a6))) (q (q (w 0x3bc076809d0b6a 0xd04114881300ba 0x147425083fb0876 0x13ba204c4090a12) (w 0x12841b3457f8892 0x16c428685f50a3a 0x148a2d8c2030fea 0x20562518813836e)) (q (w 0xa042e085f306cd 0xbd42b845f38fae 0x17d41b348178942 0x9d43ec48198b4e) (w 0xd0440a85b09037 0x8a42f945b18876 0x5143e445f38682 0x17ce2f9843a8f93)))) (q (q (q (w 0x128419287490a39 0x16c40d485f2903b 0x203421d881d102a 0x20741a088188b63) (w 0x16c40f9881b0876 0x13ba2d8c80d102a 0x1f9c33c45f388aa 0x2066286852104e2)) (q (w 0x15a42de82810fad 0x7d440182291032 0x102440e85b103fe 0x7c4406843b0682) (w 0x1fd20fac7ef102a 0x1bd435887db04c2 0x109c06e83a68813 0x202c33483b90b63))) (q (q (w 0xe1409c8133085a 0x202c3f847d783e2 0x1f5c3f8c1390266 0x10dc09c81370812) (w 0x7c43f7881503ea 0x102601e847883eb 0x1f5e0ea81d10f41 0x200e02d80bb01dd)) (q (w 0x1b82405c44908c1 0x20361c6839105ea 0x200240ac34b08e9 0xec204480180b6) (w 0x19a416687bc8813 0x2076224845e9033 0x14e240fc4fd0ccd 0x1192410c4cf0596)))))) (q (q (q (q (q (w 0xe0a411c32b065e 0xe1e1c383bd0142 0x1fb21dec0dd0495 0x186c4034825865e) (w 0x138c36d85b7054a 0x201e41184611016 0x14ca411c5a90c2d 0x19a2413c2a50a22)) (q (w 0x1a9a414c5410aa6 0x20a641486670a96 0x20ae12682930475 0x14f2416c32f08bd) (w 0x1124204482f8992 0x20ce2a087bc9063 0xe0c1c380a701d5 0x98428f845509de))) (q (q (w 0x1ac42d587f504ca 0xf5409b84310406 0x6d428487d3079e 0x10bc1b187f2870f) (w 0x16bc03482030116 0x15e42be85e90aee 0x1ff406080371062 0xe1c07680ef013a)) (q (w 0xf540da819502ba 0xe1e28487d307ae 0x1ac415187cb0cb1 0x17a60f881330862) (w 0x5f42cd856d01a5 0x2004069c4630892 0x3b4077809d0ffa 0x1f8428487d30332)))) (q (q (q (w 0x10e41a1852e8adb 0x6dc28f47cb8802 0x1742b647f38946 0x1f2c2da85ab0406) (w 0xf5411483870bd2 0x1fcc3e983cf07ae 0x16d42bc43878a12 0x3b4077809d0182)) (q (w 0xb722b6c19502ba 0x1b6c28d85ab854a 0x4e43e5856d100e 0xf5c1ea8229070e) (w 0x14243f987d3079e 0xf540f887f0870f 0x22c1b185b48adb 0x17a628a85f28117))) (q (q (w 0x17a42f9c7490a3d 0x6a42d9828105f2 0x16fc034808b0406 0xe0c2ea85770b5e) (w 0x15e42be857b006e 0x3bc04e80c10ffa 0xf5c114856d01da 0x6540da83d5079e)) (q (w 0x1204340403782ba 0x92c281853f0756 0x9942f440698cf2 0x15a413a82dd0be6) (w 0x17541ea83d705f2 0x3042bc857d0706 0x7cc07680ef013a 0x6540ae80370272))))) (q (q (q (q (w 0xf541e78229036a 0xb741518068806f 0x146c232406984ea 0x174415882f905ba) (w 0x22e2b585690b8a 0x15741b0847d0495 0xfdc21384390d46 0xb3c289842d00d2)) (q (w 0x1a613a82dd0546 0x143428f849f0afe 0x29c052808b04ea 0x1f841ea83d7000e) (w 0x662060c0cd0272 0xc02d880101a6 0x30609c87e10182 0x37428f849f00d1))) (q (q (w 0xf5c04582750a1a 0x14342bf406987aa 0x28404f808b00d2 0x3b4074805b0ffa) (w 0xf541eb82290182 0x7cc0fc81390fc2 0x1fbc01b838703e2 0x1c243f9403783ea)) (q (w 0xdc3f440698946 0x22e27e869c806f 0xe32060c0190331 0x19c2053c0b5014e) (w 0x6e44094037806e 0x7d6264853e81a7 0x80e0ae805b0339 0x6721c1c3d50fdd)))) (q (q (q (w 0x140c335438782a6 0x2c41c3882a88cb 0xe0c232438781de 0x2d42b285f08707) (w 0x15c02e880d06ce 0xc94194857088fb 0xf0c22e851c8903 0x159437085e70716)) (q (w 0x6740cd80a70076 0xd04401847d01da 0x75c0ab87c0814f 0xb7c0ce819b04c2) (w 0x29c333847d05c2 0x10ec21b84810682 0xdc11484fd1006 0xe1a053c4650706))) (q (q (w 0x10dc240834108fa 0xe0c01b88030876 0x14ca01bc0a708ca 0x1fac01b40a78802) (w 0xe0e2888530806f 0x25a1c3c4cd0a6d 0x19c2232c08106da 0xca435a4037806e)) (q (w 0x1854253447d864a 0x188c262455d8b76 0x15c613e87028adb 0x148201bc5fb006d) (w 0xdc33645778a16 0x15e613a85aa806f 0x15ee0f981f90b4d 0x14ea2bec2a705bd)))))))) (q (q (q (q (q (q (q (w 0xaec174457f858e 0x16be2e482b08b57 0xe9a01bc0370ce9 0x5d40cc45bf8772) (w 0x17a641386da8bab 0x14ea2f8c37b0715 0x14722f9c54b056e 0x51417646818652)) (q (w 0x1ac04b4145843e 0x1d2637a86788e13 0x1f0620083fb0b75 0x1f8620083fb0bcd) (w 0x1b223f4c3d5086d 0xd9421d47eb81ba 0x85410481b086cb 0x17562ea82488fe3))) (q (q (w 0x25a01bc4f7006d 0x142429747f38416 0x82c03f80969003 0x1e2616487888417) (w 0xe2a403c27d05c1 0x175c30a480d88b2 0x6c2ebc4a705f6 0x17c2409c38d037e)) (q (w 0xbd435a445988b2 0xcfc23a46b58942 0x131c3d048358686 0x20e60fe82e0906f) (w 0xe4241dc17f0489 0x11da41ec2f70176 0x1484271853f0972 0x120c15084848a7f)))) (q (q (q (w 0x9ec28f42a18a4e 0x1c6638c877c907f 0x1c623bec5450a71 0x174417d47198aa6) (w 0x5cc11d48418abe 0x120c186848482e7 0x210e06c800c861b 0x12c0c6484581aa)) (q (w 0xd261a4834e908f 0xd3e12180470261 0xea20a8c1510c49 0x31c3d843a981be) (w 0x46c08f810a8c4b 0x9f406982e08237 0xeec1e0838c823f 0x212605e838e8f63))) (q (q (w 0xbc4175826d0385 0x9b628484ee8387 0x110221ec5570879 0xdd4221484b8ab6) (w 0x133420b853c909b 0x214614c8524909f 0x14f20e1c1c30475 0x1b32429c4cd0852)) (q (w 0x53c22146cd875e 0x1e8e06d87a290ab 0x215e1d2804d074d 0x110242cc36f088d) (w 0x1324150485b8286 0x21761b084328543 0xf2242fc05d01dd 0xf8c1e448618816))))) (q (q (q (q (w 0x218e1ea87108793 0x21961b9806f0135 0x208214ec29d0dad 0xc4c1d248678a82) (w 0x21ae257846690d3 0x922436c1d9098d 0x165c0be486f830a 0x21ce166824a90e3)) (q (w 0xb7243ac47902ea 0x1bc085487784f6 0x81436a487987da 0xcbc1dd831a8dab) (w 0x11e40ec817a90f7 0x39421c487d88ea 0x2dc05f856e90ff 0x1d2e1ea874a9103))) (q (q (w 0x2182055c0a90155 0xb1c29c43e187c2 0x17fe2ff823290c3 0x148a441c27f0a41) (w 0x221613f8231037a 0x1aca443c33f0615 0x374124488987fe 0xd9c2fa86209117)) (q (w 0xc9c29787cb098a 0xffc09c8439086e 0x17962dc85e4911b 0x223e28483ff0a5d) (w 0x147a448c3d50d79 0x4cc3ab4893894e 0x225615e86ee8eaf 0xe3244bc0e1073d)))) (q (q (q (w 0x9c4373489987aa 0x226e26782968dcf 0x1c4a44ec50f09dd 0x139437d471387fe) (w 0xa8244fc7cb067e 0x4e417042a1892a 0x228e1ea86f89143 0x1ea2452c5410c31)) (q (w 0x122c41847a98916 0x1f2610f87c89063 0x202a43cc14d10f1 0xf6435a48a78916) (w 0x22a6126877a8d6b 0x1a20a8c55502a1 0xf6440b4069836a 0x12061938480902f))) (q (q (w 0xc6a23ec3d908f9 0x1c32455c3cd07a6 0xfbc14e470d8892 0x22b63c88638853b) (w 0x2132457c1610469 0x17d430a484d8a92 0xe04067839c9163 0x22d61da84409167)) (q (w 0x1c0245bc0cf0735 0xe640678701860e 0x181c20348b98d66 0xf441c548bb8b6e) (w 0x22f62b788410636 0x22fe1ec87350715 0xe2c290801b0ae1 0x6d40b34571871a)))))) (q (q (q (q (q (w 0xdbc1f684429183 0x94c0c2878c9187 0x231e05e85ce918b 0x20e2464c27d0a41) (w 0x100c2974839826a 0x178418548cb8a1e 0x100c20286da919b 0x1ade11086b6919f)) (q (w 0x23461b8836b0641 0x10da469c5430fc5 0x1b6a193c439064e 0x12a20fec7f703fa) (w 0x11243868461065a 0x157c2b948d582b6 0x7942c8457380be 0x101429a48d782ca))) (q (q (w 0x44408b811291b3 0x45e0ad82348223 0xf6a3bec89b0ef9 0x235a44dc5b50bfa) (w 0x236e11882330032 0x179a2d7c1ab0b5d 0x131246ec3fd07f2 0x177418548df83aa)) (q (w 0x211c12348e18bce 0x15bc4664847848a 0x15b62d4856c919b 0xb7a471c3eb0885) (w 0xebc18848e58272 0x6ec0df84608623 0x9cc13c85a891cf 0x215e42b886891d3)))) (q (q (q (w 0x168a475c1bb05c1 0xf4428e48ed8b1a 0xb343b948ef8a16 0x23ce0a9823091e3) (w 0x8c247ac5090a3d 0xde41c548f782b6 0x23ee05e878491f3 0x8c2024c0490625)) (q (w 0x12ec29743138442 0xbe247fc40111fb 0x24063a682350172 0xfac20a83ad087d) (w 0x20c41cb887c9207 0x3543b449058892 0x33c05a80ea8ed3 0x57417b8462920f))) (q (q (w 0x242e18487a89213 0x7642d4490d82f2 0x24460eb819a921f 0x244e28583bb0a39) (w 0x245635980e10d79 0x245e06780d10add 0x246628682770a3d 0x1ba248dc24f048d)) (q (w 0x4e443b491d85e6 0x247e12982ee90ef 0x248615382a50b4d 0x22fa48fc2bb123d) (w 0xd1c18d48bf86f2 0x15541f788509247 0x24961ba84dc90a3 0xc6a1b2c3d706c9))))) (q (q (q (q (w 0x76c23b492787f2 0x344075492983ae 0xfc0cd492b80ae 0x24be185892d806a) (w 0xc6c2ed8917073a 0x106c46949318b6e 0x24ce00e819c91a7 0x1acc49ac3450739)) (q (w 0x9840dd85a6926f 0x66c0ce81e503ae 0x38c06882df05c2 0x23ac0b3493981c2) (w 0x23ae0cd819701ce 0x245c2b783090739 0xbec1dd85f09277 0x1d6a49ec5d90636))) (q (q (w 0x5e4184819b0062 0x11c0f4818c82f3 0x50c43982cd0262 0x99413182da808f) (w 0x21ec22f41e98b4a 0xf0c2f382f50716 0x24e4359839d068a 0x13bc05a80bb06f2)) (q (w 0x24ec0f2856503d2 0x5e405a80bb06f2 0x145c45341798892 0x7a4142816309de) (w 0x98447385910b86 0x20c416f82e103ca 0xe2a28bc44901c2 0x131a416c2f5105a)))) (q (q (q (w 0x6443d087a9068e 0x185c31187f9114e 0x100c41347d78fae 0x1e8425d85a70636) (w 0x1f5c3fc88a70322 0x7e449d81e50c2e 0x2ec3ebc90d03e6 0xde4224882d016a)) (q (w 0x6441a587a08ff3 0xf4423185e71172 0xde42d3881b0712 0x79422481f303f2) (w 0x64605a80bb0aca 0x1124486882d0ff2 0x38449b47f986f2 0xf4413285e705ba))) (q (q (w 0x143440d827509de 0xde40f285650b4e 0x13ba49bc0b50176 0x18140f483dd077e) (w 0x205249fc93b03ca 0x24ec18d88b9060e 0x128c453481586f2 0x64e0bb81930db6)) (q (w 0x1e840cb81570ee9 0x142427782250326 0xe741a288bb0892 0x205406789070d66) (w 0x2434224837907a2 0x11e20d804682af 0xe640c9c3471001 0x4d402f47a1880a))))))) (q (q (q (q (q (q (w 0xd143f688a69283 0x1acc1ce81950f62 0xcac3eb80cf120e 0xde41c782f7071a) (w 0x145411284ee8fdb 0x6541a288a70c22 0x33c48386b3073a 0x24343f683d1102a)) (q (w 0xbdc1c6832b0892 0x6560f98379071e 0xf723f6c379127d 0xf722dcc5b90c02) (w 0xe6448b87b10c0a 0xe341c7832b073a 0x146416d460186f2 0x7a40be84ef03ae))) (q (q (w 0x115c2b181e50b2a 0x3ac0cd819d01a2 0x115e17b8379120e 0x14661ee83190615) (w 0x14340cc845d0a3d 0x7942ca85a702fa 0x3bc06882d70ac6 0x7e417b890701d6)) (q (w 0x146430048a783e6 0x34448b85e10c0a 0xe341c7832b01d6 0x241c3f6493f86f2) (w 0xe341c7832b0452 0x51c22347ed86f2 0x1fb4223c77106ea 0x6540ab86770aa2)))) (q (q (q (w 0xbdc1c6832b0796 0xe142828395076a 0x11241bc838f0cde 0x15442234157921a) (w 0xe341e58677127e 0x19e2223c66f06f2 0xfdc20d83990326 0x115c3b88375087e)) (q (w 0xcac1e583791262 0xc8222bc3d105ee 0x1fb6207841900de 0x14c1ba843f0136) (w 0x7c40ff88a70c5a 0xf2c223814308ae 0xe541da82f7071a 0xe3c33783850a0a))) (q (q (w 0x55e114815706f2 0xac427184491119 0x98414281a511ce 0xa1609c88e505c2) (w 0x10e421fc8870731 0xcac142819511ba 0x3bc02e838d07aa 0x171448b85e10aca)) (q (w 0x33c0f285c30ac6 0xbdc09c80e901a2 0x55c0cac379071e 0x106c42641578452) (w 0x55e0ab8638850b 0x55c3fc822902f2 0x15bc496839c888f 0xd144974457922e))))) (q (q (q (q (w 0x24e41bc86b3073a 0x2ec1bc84570bc2 0x13f435047f9816a 0xb342a4853c911b) (w 0x1a9c453c4c90836 0x24c616688a4925b 0x24b644684fd1259 0x1a5434b89310d21)) (q (w 0x168c413892d925a 0x250e46f8382927f 0x24b42d18921080a 0x15940f28623127e) (w 0x7e405a80bb0ade 0x250c2d1493f83e6 0x138c29849438c3a 0x188c18d88df105a))) (q (q (w 0x13ac41685b6928b 0x144426282670c36 0x16142d480f10706 0x24b420180f1928a) (w 0x3b41a282d505ae 0x34402b86b3073a 0x7e405a8379127e 0x147a2c2c7f903e6)) (q (w 0x664271845504ea 0x16540be89370b46 0x38c06885650ac6 0x7cc0fc80b50176) (w 0x15de1e88576925b 0xb5c2bb80f11175 0x233402b80ed05aa 0x24b4359839d068a)))) (q (q (q (w 0x2ec1bc8585102e 0x1fe40f981f9016a 0x1f5a078c157088e 0x24340bc882d0322) (w 0x2d405d83790892 0xcfc1e685e682f3 0x10e41cc8327086e 0x120421d419186f2)) (q (w 0x6441fe88dd1156 0x4e406889170aca 0xff402b88cc888f 0x111c359839d01da) (w 0x3c40bc813906f2 0x55c05a80bb0452 0x128c28f40f18c72 0x2ec1a288cc82af))) (q (q (w 0x14cc3344179816a 0x3943ed89108903 0x39621c85110552 0x1f3a2c2c2650b49) (w 0x33407886590576 0x7440be47d78d66 0xc823fcc199033a 0x4f240bc3e307da)) (q (w 0xd14218831b0b0e 0x241c1ce80e900ba 0xe343d88815019e 0x242448687d701e2) (w 0x241e1bc8449105a 0x912488c5770ccd 0x5d441b492d849a 0x13f448882bb125a)))))) (q (q (q (q (q (w 0x13bc2d282630352 0xc641e184030c36 0x2d440a856303ca 0x2434484882d120e) (w 0x3c411483790892 0xd142da461b8fae 0x1ec41ee86010bfa 0xde41c6838f0656)) (q (w 0x3a448b88aa8c03 0xde41c6843107fa 0x15bc02b80ea902b 0x141854837922e) (w 0x245c41b85db073a 0x1f3a2edc31b0b6e 0xd141ce82bb019a 0xbdc32c85db06f2))) (q (q (w 0xe341c787b10656 0xfc0cc45db86f2 0x1f3e0688057073a 0xe742ca80e30ff1) (w 0xde43e781790ac6 0x19620bcc0b50176 0x1434140490781e2 0x241a484c5230a3a)) (q (w 0x2c40bc81531056 0x3c43eb861b0bb6 0xaec422834e82f3 0x53c36280c70c4a) (w 0x18dc126844d0526 0xe341e583f701e2 0xe3c17b88150c7e 0xd3e0bc87d706f2)))) (q (q (q (w 0x53c084855b0385 0x1134149823b0052 0x18fc40487648053 0xfdc1a780b10052) (w 0x18dc1ca824d0fae 0x22d2014c17901e2 0x3c60a7855507de 0x21020bcc5fd07b9)) (q (w 0xd3e06881c3819e 0x154414e45db8656 0xa76439869f0d2e 0x5d423982d50a6a) (w 0x200c0cc819d0272 0x186e4208015003a 0x7442cb81f90b45 0x740cc87f9033a))) (q (q (w 0x34441385db002a 0x17ac2ef85188b2f 0x1fe409c85950b36 0x176c00a801d1006) (w 0xde41cc85130c36 0xcac06880cf019a 0x186e28688928a33 0xf442da86db0c1e)) (q (w 0x1b1643986a68c6f 0x7e416a85350c6e 0xb5c0ba817708e6 0x744018199033a) (w 0xcac1838841002a 0x1f5e286851e8ecb 0xc2c2b5831907ba 0x17ac2f685df094e))))) (q (q (q (q (w 0x7442ca859b03f2 0x1fe40ce813905ae 0x5400e88030332 0x196428c87650bb6) (w 0xe641c6838f0656 0x34406780cd06f2 0x11c33445198d66 0xcb421a872b0cbe)) (q (w 0x22f41ec838b064a 0xde41cc8469060e 0x66c0d2817c886b 0x177e3fc88c102ce) (w 0x33427e84350ccd 0x7942c885df0d66 0x10d611485630b2a 0x794413857b1271))) (q (q (w 0xb622f5c0cf01a2 0x69c0d281bb0562 0x14820d2c8c102ce 0x24dc13a850d07b2) (w 0x7e42bd829d0d8a 0x6740ba817708e2 0x6442f581a50332 0x17142c885df086a)) (q (w 0x158c0f285650b2a 0x146405d80e101c6 0x33c06680290452 0xde41cc86b301a2) (w 0x5d412687ac82ef 0x5400e81a58332 0x3341c6838f0bb6 0x8ea16cc3790d66)))) (q (q (q (w 0x1f7a21ac153049a 0xa4c21a819d03e2 0xb6405880e3086b 0x5de01486b302ee) (w 0x17f414e84050b69 0xb66218851307ba 0x98c1c1846f09dd 0x18dc467826108df)) (q (w 0xc6c2c3813d03f6 0x11c33484050a12 0x10c41bc865f0cce 0x5d416c846903a2) (w 0x16d431b8178808f 0x15a40518266827b 0x147c253860f0b06 0x11d436284eb09c6))) (q (q (w 0xb5409e834b080a 0xb6402382d703f2 0x5d42188397019a 0x740ce819903a2) (w 0xcac0e18803002a 0xa41c787b11256 0x11e0bb8379071a 0x1b12051c8730cd1)) (q (w 0x129c2b587d7053a 0x101405182d703f2 0x1fe42ca85ed0b6e 0x200c21880cd008e) (w 0x6740cc81d102ea 0xcac0e18015003a 0x5dc3d8892b071a 0x6941bc838f0052))))))))) (q (q (q (q (q (q (q (q (w 0x3340e18015003a 0xe3c195892b0052 0x1c1a023c379071a 0xe74075834500b6) (w 0xe3c3d8832b008e 0x5dc0148379071a 0x7e413a861a808f 0x5d405189390af6)) (q (w 0xf741a5840508f6 0x15bc06688dd127a 0x157c2fe86150aca 0x16540f285910bbe) (w 0x34405d80b50ac6 0xe5c07183bb0452 0x144423782dc827b 0x23042bd8199054a))) (q (q (w 0x101c0bcc81f1272 0x4f418a83d907a6 0x181c07081770776 0x7942c885df06f2) (w 0x38c05a85630b2a 0xa406880470176 0x1cac0bc413d8452 0x177c30380e1080e)) (q (w 0x158c2ca81e50b22 0x10ec11480d101c6 0xc5418b8325065a 0xde409e838b069e) (w 0x2d405d81770052 0x2c421a804701c2 0x1f3a071c04701c6 0x164c22b856f1182)))) (q (q (q (w 0xc6c1ec881e827b 0x1444239853082f3 0x23042bd82d50332 0x14ac16d41a58b22) (w 0x11c40b384ef0376 0x6940cd819d03d2 0xd140f288cd0b22 0xb542c68942834b)) (q (w 0x24bc0da81f31182 0x3b40d283090f9e 0x4f42f0839d068a 0xb74236880e834b) (w 0x15ec49085110706 0x11c427741fb83f2 0xb7c47581e90a56 0x794466859103f6))) (q (q (w 0x6960d2805701ce 0x4f4305840702f2 0x8a401480bb016a 0xde4071839d068a) (w 0x22ac02381770776 0x4f40bb839d068a 0x11c05d80b501c6 0x5e61bc82290052)) (q (w 0xc6c196872b103d 0xc5c49e41e98806 0xd140f481fb880e 0x4f43058177073a) (w 0x11c05d80b501c6 0xde40bc838b0452 0xd140d241e98052 0xde405d80b5073a))))) (q (q (q (q (w 0x182c1ce834503f6 0xde405d80b5027a 0x11c071817703d2 0x6720d2c2290052) (w 0x143414081bb036e 0x1f3c460892e8377 0x17042af858f0612 0x7a609e85e10b7a)) (q (w 0x4e421d832505f5 0x4f42ec81a50cb2 0xa402380bb016a 0xde40bc838b0452) (w 0x1a3c078869c82f3 0xc6c1ec81a58a02 0x4f41fb8395070a 0x14141dd83790452))) (q (q (w 0x2d41bc839d068a 0x1cac0d241fb8176 0xbec18b832d080e 0xfdc1ca83850a0a) (w 0x182c2ec839d068a 0xde41c58229027a 0x69605d80b503f6 0x6ea0fdc5010115)) (q (w 0x10ec28e852301ce 0x7a4192832d03f6 0x4f42ec839d05f6 0x22ac1c582cf0452) (w 0xd1409e8179034a 0x2ec05a80e3073a 0x8a41bc8177008e 0x5442040478052)))) (q (q (q (w 0xd1400a870681c7 0x3ba073c39d01d6 0x20542188177802a 0x5e61bc838f071a) (w 0x39a0d2c0f50251 0xe3c19586b30f62 0x19020ddc379071a 0xa601480470a02)) (q (w 0x8dc11088e70505 0x1c3a023c64702b6 0x15ec2d288cb08e6 0x9e446a41e9904e) (w 0x195a0fdc15b046e 0x7a40fd82678d92 0x233422484ef008e 0x170c1ee8319077e))) (q (q (w 0x146c11b404783ca 0x22d20f4c8c702b6 0x200432b85490836 0x193c18d8143068e) (w 0x141402383d103d2 0x3440668395070a 0xe341c7832b0796 0xe6441b86170c0a)) (q (w 0x176c35980cf06f2 0xde41c6838f0d66 0x193c4698656808f 0x1efc14141fb8caa) (w 0x8dc11081b70507 0x14d214ec6470e9a 0x8dc0fd859708e6 0xa741cc82d505ae)))))) (q (q (q (q (q (w 0xde41c7838d0d66 0xa8c24041fb83a2 0x1d3412186c709ce 0xa14315429d8c8e) (w 0x1ac411b86570c9e 0xa7409a82d505ae 0x674099817503f6 0x5400e88030332)) (q (w 0xe3c1e5804705ee 0x1acc0668379071a 0x191c2f58266808f 0x97402380bd0176) (w 0x141401486b3019a 0x169412f87f0808f 0x2334176844909de 0xf7418c83bf0532))) (q (q (w 0x52415d81e506f2 0x181432786550aaa 0x1acc06780d1122e 0xe3c1c6832b0732) (w 0x6fc25441fb86f2 0x7ec463815b046e 0xcac35989170c2e 0x176c1bc838d071e)) (q (w 0xde41c6838f0d66 0x7a60f4864883f7 0xe3c19581fb1082 0x1acc06880cf071a) (w 0x3d43f841fb86f2 0xaa212fc2ed021a 0x2004358826103b6 0x2f432442678dea)))) (q (q (q (w 0x92a0fdc1fb050b 0x6640ba829d8576 0x2ec02d838f003a 0x1acc066804703f6) (w 0x39a023c02906f2 0xe320e1c92b0386 0x11c300837903d2 0x1ec40e141e98052)) (q (w 0xde41c6838f0656 0x16920e1c04703d2 0x50c45a41e983ca 0xc6a16cc38503f7) (w 0x100c2028509117e 0x70c0148284862b 0xe0e01486488387 0xa7412e88cf0d95))) (q (q (w 0x8dc11082d7036e 0x5d40e883830e9a 0x740668199033a 0xe341c780eb0656) (w 0x70c05d805b1006 0x14140148379008e 0x14bc07288d8808f 0x394452865681cb)) (q (w 0x221c1a386470576 0x22ac2e281950ca6 0x158c2ed88b90bc2 0xe6406880cf122e) (w 0xf4c1e6838f0d66 0xde41c683d50caa 0xaec14c87dc81cb 0x4e40ce864703e2))))) (q (q (q (q (w 0x16c401801d0266 0xe3c1ea865501ca 0x642072c379071a 0x39405d856501c2) (w 0x39635980cf01a2 0x1fe20c8c2f50ea5 0x165445c833f10fe 0x56c48b85631156)) (q (w 0x1acc06880cf05ee 0xf4c1e6838f0732 0x6561bc80bd071a 0x8840db81d10505) (w 0x1d3411b8199033a 0x3bc09c834f003a 0xf4c1ea819501c6 0x39405e838d071e))) (q (q (w 0xde435980cf01a2 0x1f1c484865481cb 0xe2c323845d0576 0x6d407684310272) (w 0x245c22b80570f9e 0x16d418d85650b7a 0xff41fb837911ba 0x2ec1ff865707f2)) (q (w 0x6440728179016a 0x4e421d419186f2 0x6de2a287e2832b 0x9c409b87c90c55) (w 0x6dc32a85230876 0xc9419681950c8e 0x4f418d88ab0716 0x5e405d80b50322)))) (q (q (q (w 0xff41fb83790cae 0xa407283f907fe 0x2f40bc413d808e 0x11c072813d0323) (w 0x57c11b40298052 0xefc491404784f2 0x79449085330a6a 0x2f417b8047122e)) (q (w 0x39606880cf0656 0x250209ec0290c71 0xe7407580e9006a 0x1b220afc575122e) (w 0x9b430041b7819a 0x15bc18582230892 0x17741ce80eb006a 0x101418d85e7122e))) (q (q (w 0xbdc3d8838d0656 0x70e1bc80bd071e 0xc6c0e8c5cd0551 0x9f40ab426d83b6) (w 0xa0e2a488b482af 0x232c185846d09dd 0x65a14ec319077e 0x21c42d1416782ce)) (q (w 0xe0e00a8932869f 0x3021dfc6c1048d 0x143c18d40118022 0x143c1a385b88183) (w 0x142203c5330a6a 0xd1c2dd443580f2 0x139c3a8852f0b0a 0x1444130853288af))))))) (q (q (q (q (q (q (w 0x11be19f843884c3 0x11c624984c90905 0x11ce1ec83d10bcd 0xc4a240c3ef0cdd) (w 0xcac420431384ee 0x1a5a249c38d071e 0x155434b44a98fc6 0x15142a1865e8a23)) (q (w 0x146428886688a33 0x146619684a68a23 0x8bc291452b8a46 0x1a5427e864e8ac7) (w 0x16162ad88a88b07 0x1a5a2c3c55b0ef5 0x364121458f9012 0x163e2c7865e8b23))) (q (q (w 0x89e39582270f6d 0x165e0ec81d70f5d 0xbaa28ac5150f6d 0x139c28f45bd8526) (w 0xa60c780288b83 0x2d417a893b0635 0xde441e838d0716 0x176e40486628b9b)) (q (w 0x17342ed88c50cb1 0x4f41fc83fd07ee 0x6142e686a28bbf 0x177c33482bb125a) (w 0x177e1fc83fd027a 0x22ec1a2834b0d85 0x17ae1bc838b05ea 0x9642a682c30b79)))) (q (q (q (w 0x1dac05145bd8286 0x3342c785db0b7a 0xaec41740a38052 0x17f616682448b7b) (w 0x22ec1a280a30739 0xde42f5838b05ea 0x6a40bd40a387ee 0xc240f281e90b36)) (q (w 0x5ee22486c308ee 0x6a40ec890b03d1 0x24ec311817b098e 0x13bc41e838d013e) (w 0x5ee224802906f2 0x5ea0d4c21b123d 0x15342de41d98452 0x1dac12785fc88ef))) (q (q (w 0x7642c785db08ee 0xa405183190786 0x5242c240a387ee 0x4f405186970cd2) (w 0x152c37740a38bbe 0x11de182839c83b3 0xaec0a0825303b1 0x64432341d9827a)) (q (w 0x1dca0ecc0a303b2 0xe3405e864f0a9a 0x76405183790576 0x131e38a864683b3) (w 0x7642a6c7150cad 0x28e1bc80a3098e 0xbbc1788291056d 0xa1c15b82ea83b3))))) (q (q (q (q (w 0x7660ec8205041a 0x762148c54b1129 0x4f412c854b0282 0xade280869e83b3) (w 0xa220ecc0a303b2 0x86c29e87e7099e 0x4f41fb82c30a96 0x7660ec83790a9a)) (q (w 0x163e24c816b10d5 0x19841bc8501098d 0x193a051c0a303b2 0xb9a078c38501e2) (w 0x131e36081d98daa 0xbc417582b30da9 0xa5c36a861e8567 0x9ba145c2b30516))) (q (q (w 0x4563d381b1022a 0x127c27388f308cd 0x102443e426f8a42 0x102622e816485e3) (w 0xe722cdc27b0a45 0x245c076856f006a 0x16f61bc8139016a 0x6c1fc83fd0636)) (q (w 0x8c22edc3790716 0xc940ca45df89ce 0x1af41bc838b0bb6 0x4f22edc0a3032b) (w 0x9e42d345fd849e 0x1b24351460784e6 0x21bc2ec82fb0bd6 0xd141ce80cd122e)))) (q (q (q (w 0xe2c00d85db1176 0x17662fe86bd06f2 0x8ec0b485490afd 0x1a7c347852304e2) (w 0x14042ec82f5065a 0x2c42ed83f7027a 0x17f41bc838b0d7a 0xb4c16b81dc85eb)) (q (w 0xfc01a803901da 0x18742d1839d0986 0x13bc0f4859f01a2 0x6c40d817b08a6) (w 0x148411483790716 0xe635e80b51192 0xe434f88450d91 0x140411d813d02da))) (q (q (w 0x2c42fe852104e2 0xc641e189130d7a 0x193a01cc0a305ea 0xa1435e403f817a) (w 0x177c29040398072 0x3414686ae82f7 0x36406a817f03bb 0xa1616686c9048a)) (q (w 0xe435380290c86 0x1c5432a42f58bfa 0xe61bc803905ea 0xbd6361886d0f51) (w 0xb621e1c4fd0071 0x150c1fb8505072a 0x194216cc03f07de 0x65416c44c3817a)))))) (q (q (q (q (q (w 0x28c1e1838d0a9a 0xc8201cc03906f2 0x12cc371852507ce 0x150416384cd051e) (w 0x2ec2de40a38596 0xa16142813c832b 0x50c14142cb8bfa 0xa0e2828395070a)) (q (w 0xeec1ea83d91175 0xf0e1dd88ba85b3 0x19522a1c19502f1 0xe41fb83d50fca) (w 0x154076454d8596 0xf0e1e1803880ab 0xa0e1e583f70505 0xb2c01c854d0c9e))) (q (q (w 0x20e40fb85fe8597 0x197c319827b05c2 0x34400a8141027e 0x153609980e901de) (w 0x1a42148c2530521 0x13ac4398475030a 0xa4432f827b0466 0xd141a5839d019a)) (q (w 0xfc1c7854d05b2 0x18fc165822906f2 0xfe01c83d50052 0x12a20c8c1910595) (w 0x64434a83f70a82 0x724006403f807e 0xfa0c8c6430cce 0x59201fc0390506)))) (q (q (q (w 0x157c22e81bd0b12 0x8dc273801d0a3e 0x34406788fb0466 0x6c20e4c029017a) (w 0xada141c2c9058a 0x33443786a30d86 0x22ec1a2834b073a 0xeec1bc86570bfa)) (q (w 0xf541ec80290c8a 0x1a8a15bc03f0072 0x90c0ba818508f6 0xd2c1ce82bb019a) (w 0xe41bc82d9068a 0xa401f864504a6 0xf0c0e48934858b 0xe41ec83d506f2))) (q (q (w 0xfc162866904f6 0x13f432b41c9856e 0x53c14542b78d4e 0xb12165c253058b) (w 0x2f40bc86970a22 0x19143348253056e 0xfc0e486a70052 0xff42a188aa82f3)) (q (w 0x72427e86a6856f 0x13e434f42c5807e 0x724353860105ee 0xe3c01f8039056e) (w 0xb1432b8379017a 0x76201cc03f02f2 0xa641a6403f81ea 0x72648a843682f3))))) (q (q (q (q (w 0x195415e854502f1 0xf5409e82850c8e 0x94c32341798392 0x4f40bc81d98bfa) (w 0x245c0bb838e82f3 0x22aa0cac379032a 0xa160ca8439067e 0x5e435983990272)) (q (w 0x5e601c83790392 0xba4102820d0229 0xe8c3654115857a 0x72601c86b3019a) (w 0x4f40e482530cb1 0x4e414287148393 0x5e40e486b30732 0x7aa0bcc03906f2))) (q (q (w 0x1a3a0e4c5410966 0x1aca0f5c64f0a02 0x7ea01cc039036e 0xe142a483950836) (w 0x14ea0dbc3cb0a0a 0x7ee166841b0a92 0x5e401c85fd0c9e 0xa1600e84928073)) (q (w 0xe320bcc1790cdd 0x5e405e8379036e 0x9e446b40398072 0x6544554179803a) (w 0x19e20cac139086e 0xcfc18d40398072 0x10e43dd8327122e 0x6de1ff80e10176)))) (q (q (q (w 0xe437d83ff0d66 0x22443f742b786f2 0xa0215bc649056e 0xbec2518453101e) (w 0x14241c5872b0dea 0xb160c282448503 0x43416cc0f30019 0xa041e582930d5e)) (q (w 0x170c2e88565005e 0xde42dd85b50bce 0x2c445f84050806 0x14240a080bb016a) (w 0xc52140c039027a 0x3540ee43c3922e 0x198c017886f0f12 0x2d405d893b0ade))) (q (q (w 0x4f41bc8281062a 0xfc08641dd8072 0xa4c10d87d08503 0x131a23dc141027a) (w 0x3643cf44a981ea 0x3d407981b1001a 0x8ec357810d02d2 0x198c112893a898f)) (q (w 0x1e2428a84a3119e 0x9c4146851f039e 0x140433082f7098e 0x8961e5850906f2) (w 0x340c180d90491 0x50c11280c3018e 0xe3418a847b0cbe 0x4f41bc81dd071e)))))))) (q (q (q (q (q (q (q (w 0xe428488bf056e 0x896254810c83bb 0x4f40ec81dd0c91 0xcdc10c807683b3) (w 0x1b04112810905ce 0x3540c840778952 0x5a40b684fd077e 0xae441d41918476)) (q (w 0x160a0c8c191050e 0x7640eec1410b0a 0x8960ec881f056e 0x89432380f10ca9) (w 0xfdc15b8505072a 0x11cc13340f183b2 0x27405d85650b8e 0x14bc1a386b3007a))) (q (q (w 0xde401c83990a12 0xa412c819083b3 0x4f407881d90162 0x13bc236844a8323) (w 0x9843eb82650a2a 0x9b20ecc5090a5e 0xde41cc852f068e 0x14bc1a385bb03b2)) (q (w 0xf641e8838f0732 0xde428486b10d7a 0xadc0ee42258072 0x6460788191044a) (w 0x1acc15180cd1235 0xe40c8881f0d62 0xb2a078c0f1027a 0x3c432441918aaa)))) (q (q (q (w 0xa34141883a81e3 0x57a0eec6af0d5a 0xa41bc838905ee 0x2ec251816282bf) (w 0x57c1c7845f08c6 0x21bc34885cd0892 0xc542c981dd108a 0x100c078802906f2)) (q (w 0x4f40f585fd080a 0x13f434a803907fe 0x15ba0b1c03907fe 0x39a0f5c0b50176) (w 0x100c35e815f82be 0x142445f8379062a 0x206c11342258072 0x2d405d83890e0e))) (q (q (w 0xc542028403044a 0x142407888bf06f2 0x27c2d242278072 0x206c395845309de) (w 0x142400d83890e0e 0x774006409f8b76 0x89e113838e84cb 0x36406a82650279)) (q (w 0x1e9414642678bfa 0x9940798143021a 0xe2c1e581eb005e 0x100c1fb8379013e) (w 0x142445f8163080a 0x17f401c80f1062a 0x99c1bc8227027a 0x89e437888c813f))))) (q (q (q (q (w 0x996017800d01aa 0x2d41bc81eb1276 0x994185426783ba 0x178418d882d0892) (w 0x77404580bb04ce 0xe4202840306f2 0xc6a0eec5010bfa 0xe3c35e832b02be)) (q (w 0xde401c84050806 0x9960da82e082bf 0x27c0af81dd0279 0x27e0788379073a) (w 0xf0a0afc32b0b71 0x77604f80390176 0x43411d80f50da1 0xf2c0a187a5051a))) (q (q (w 0x58c1fb81dd0d7a 0x4f42fe809f019a 0xb7413185a082c7 0x1654296852909de) (w 0x223448286c30892 0xa41bc80e10116 0xe3a0eec0cf072e 0x58c0ee86bd02be)) (q (w 0x3342fe850110de 0x4f40788379013e 0xe4202840307fe 0xde4112838e813f) (w 0x245c280873a82c7 0x1af4195831b02c6 0x2c41c784050806 0xffc2dc803906f2)))) (q (q (q (w 0x101420186bd0656 0xe41bc80b1071e 0x1a6204fc0f1013e 0x76c26241638a02) (w 0xc6c05d891683bb 0xe2c28488bf07a2 0xe43598379071e 0xde41cc8801068e)) (q (w 0x209422f42258072 0xc1c28b8449053a 0x22340f4808b0bc2 0x140443780bb03d6) (w 0xf406688270052 0xe3c04e838b0732 0x4f42fe86b306f2 0x3c404f82250072))) (q (q (w 0x2741c48570844b 0x13bc052845684c7 0x1af41e888e108da 0x22fc153834704c6) (w 0x209c28486b11002 0x1acc1bc8399007a 0x1732131c03901e2 0x22c1838449113a)) (q (w 0x3341bc8501044e 0xde41cc83890bfa 0x6c0f480390d66 0xf4413813d013a) (w 0x3c435983790732 0x27c11282630072 0x58e43781628117 0x201430784a50381)))))) (q (q (q (q (q (w 0x232c23684ef0b66 0xa9c16982d50a1e 0xc1c07784070b72 0xbdc00e801702c6) (w 0xcac4138379002a 0x181414e83dc802f 0x209c2b781e90bc2 0x58e1bc8399007a)) (q (w 0xde41cc80170279 0x1af41958163019a 0x27c35982630116 0x17f4112803901e2) (w 0x5e04f86b3019e 0x58e1bc84470925 0x33c0b180150acd 0xf4112808b002e))) (q (q (w 0x27c35983790732 0xa0a00bc64901e2 0x4e4237408b8b1e 0x27e1bc8399032a) (w 0x3c600b83791091 0xb6a0b1c1bd0461 0x110a0cac53111be 0x7a62a881c186d2)) (q (w 0x198c112c55b0ef1 0x1c6c0d8422790de 0xfc09642638506 0x1f4c16d403f8512) (w 0xfe3d2803e84cf 0xe41ff81c3002d 0x22fc1bc80cd01ce 0xe41c484030a12)))) (q (q (q (w 0x6f400e840881cf 0x9b613d851f046e 0x2404275887d044d 0x6ec000801d072e) (w 0xffc07381c305f6 0x22fc2da85d10b3a 0xe241368403080a 0x3c428483150b26)) (q (w 0x50c0148039002e 0x6ec066803e81cf 0x197c15d81410386 0xa41c4826d01ce) (w 0x5c28483ff07ee 0x3c401c83150b26 0x39e0a18224807f 0xde400b803f0e29))) (q (q (w 0x614045824a807f 0x2404275887d0cc6 0xe5c1e180d1003a 0x70c0dd8661019a) (w 0xffc00b802904da 0xc542ce859305e6 0x142445f85b50ba2 0x3c401c8403080a)) (q (w 0x5c05e803f04a6 0x100c1ff815e807f 0xfc0788039080a 0x4f41bc80170e2a) (w 0x2fc2b28472807f 0x22e1c7838b016e 0x17140ec826d0551 0x11cc2db85bb0b1a))))) (q (q (q (q (w 0x142445f838907a2 0x20041a3808b03b6 0x22e1bc8399007a 0x98405b80bf0e05) (w 0x22c37a838d1106 0xe64400803d03b6 0xde428486b10d66 0xfc00b80390052)) (q (w 0x7416982368053 0x33c071849301de 0xcac1c4837901ca 0x27c1958407007a) (w 0x22e35983790732 0x86c2a982530e49 0x3c404586770cb2 0xe401f8029002e))) (q (q (w 0x5e09e80170eaa 0xa22014c7f105d9 0xe61598723040a 0x193a01fc283048d) (w 0xe62045c69309ee 0x27e1bc86b3036e 0xa4c35786cf00ed 0x396061876680ef)) (q (w 0x1f32078c4190641 0x159446e413d80c2 0x4f6107813c82bf 0x99a01cc14f0071) (w 0x743c241b7854e 0x13e027800c8387 0x129a0ecc03308f1 0x10fc219420f9046)))) (q (q (q (w 0x89e164824a844b 0x216a01cc2530071 0x3dc08542678836 0xa1e14482e884db) (w 0xe3a14ec3090e01 0x7611a8493003a 0xc159c3d30e0d 0xe00e838f071a)) (q (w 0x592000c0010565 0x5e43a6401d91da 0x245a0bcc0bd0466 0xace07480ef00b2) (w 0x8da15bc2830495 0xa2a142c785050a 0x217a08ac253022a 0x4dc39742cb826e))) (q (q (w 0x91438e884685ab 0x8dc37385ce862b 0xefe3c581b0866f 0xbb21e1c78b0fe1) (w 0x22042f043dd852e 0x8961bc838d044a 0x1a3a203c4f90bf5 0x19d2204c63f0922)) (q (w 0x101c00b443f89e2 0x111e12985aa880f 0x5de37481771081 0x101c31c821b088d) (w 0x101e2a98299087e 0x454223c2bd0ef9 0x101e2038658822b 0xefe1668867077d))))))) (q (q (q (q (q (q (w 0x2182225c48d1015 0xa7e147829f099e 0xe3a229c2830261 0x6001838d0002) (w 0x1084001c4290641 0x10a602b80ec8843 0x89a22bc2210db5 0x55411842278312)) (q (w 0x118e246870c88bf 0xa2a236c1431205 0x150414f428b84a6 0x1de12c8076853f) (w 0x38a12cc1410501 0x4fc09e40e3806a 0x1de0a08076827b 0x98e141879d04c5))) (q (q (w 0x18e2140c0f70259 0x123c348446f8bf6 0xffc04f44738c7e 0x10fc2378016813f) (w 0x2f4169873e88f7 0xd1c21c852f0a6a 0xde41ff86fb067e 0xf4c1e688e0868f)) (q (w 0xde41cd803d044a 0xde41ff86fb068e 0x139c05e8000844b 0xd1c23588cb0a5e) (w 0x5c1bc83ff0df6 0xd1e27c847a8003 0x1d6a23dc9310cf1 0xadc30480cd060a)))) (q (q (q (w 0x123600b8489030a 0x124e34f848b0d45 0xf2c0e4829f077d 0xe6c06680bd071a) (w 0xde42a087e307ee 0x194424586528393 0x12962458672877f 0x11ec1df81c90925)) (q (w 0x1a420e4c43f002e 0x894337447b8da6 0xc14243449388d2 0x12241bc864f0df6) (w 0xd1c2498185002e 0x124e21f84070392 0x9c429284b30919 0xe3422d83cb046e))) (q (q (w 0xd1c00b83790dd2 0x19242a880bd087e 0x1a4222dc6710926 0x116c1df848b044a) (w 0x10fc20381c9002e 0x1a64000868e844b 0x5c22d83bf044a 0x621f84070392)) (q (w 0x10fc00b845b0949 0x22d41fb8750844b 0x5e4142813305a6 0xf2c06880cf02ee) (w 0x1ba41c681bb0656 0xe141ca82250986 0xd1c0c7850506f2 0x72400b845b077e))))) (q (q (q (q (w 0x42a8843f080e 0x11ac1cc400189f2 0x627e800082ef 0x16020bcc4a50ce1) (w 0x56c19b41bb8002 0x896068839a8393 0x5f2142c92105b9 0x13ec335417d8066)) (q (w 0x15f21a3c001066f 0x12442e743bf83e6 0x44a21fc49f080f 0x25222dc06b0192) (w 0x47607b811d11a2 0x11ae20c80810261 0x20409883530131 0x124e0f081b0891b))) (q (q (w 0x47603581430239 0x8ca254c1f711c9 0x3143b044b38442 0x9e41328236898b) (w 0x427d867c84cb 0x143e0ad8198898f 0x1cb2214c0d10851 0xa942bd45118aaa)) (q (w 0xc8228ac2e105ba 0xa7c371451781f2 0x14a61bf839a853f 0x1e404a452d8806) (w 0x8dc11187fa812b 0x134626881ee8a6b 0x4c22a1c4e90731 0x1fc2468129078e)))) (q (q (q (w 0x123616a862c878f 0xc822a6c77101dd 0x10343ca455f86de 0x15fe16188528ae3) (w 0x17e20d5c1ab0b91 0x14d60ad88f70a6a 0x1d722c2c05b122d 0x227c21c458980b6)) (q (w 0x77429745a187fe 0xb0627282c103bb 0xe641cd803d11c1 0x2e4059856e807b) (w 0x4562a281148b4b 0xe7a2a2c0d90495 0x22da2d5c0d10612 0x106447145b38702))) (q (q (w 0x62e0c585448b6f 0x18622a2c13901d9 0xe922dcc2bd0a96 0x156c42a43a5875a) (w 0x170e06e878e8b7b 0x91a1d1c2550745 0x3741d145c78e72 0x5fc10d82868747)) (q (w 0x20d41a08542850f 0x173610b81b08a87 0x1b922e7c55b0351 0x84c1ee45d184a6) (w 0x21c12543dd80fe 0xaec06e813107ba 0x15541f0831f01f6 0x193207dc1490816)))))) (q (q (q (w 0x1a2a1eec64b0002 0x101c31e41bb8376 0x4344828b017a 0x6ec27e83dd093e) (w 0x53c27d84f909e2 0x6ee2aa80fb10a2 0x13ec0dd83470cf5 0x12442ea40fb81f6)) (q (w 0x18ec0ad862f00ba 0x1b6433d80dd0cfe 0x5441a384fb0b02 0x54620881e880bb) (w 0x53c08983390642 0x724058829910a2 0xfbc33f84910aaa 0x19ec31d864b0d06))) (w 0x13f402e825509f6 0x64427c80fb068e 0xbb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,140202699604172),(3,387322213545590788),(8,468396903785209861),(11,66527433515093),(14,30225285519868054475153412),(16,846777897163235461),(17,990895284665188500),(20,9445602264933595562144),(27,1026920227353051177),(28,140752589430953),(30,30831076793430702073430092),(31,12349440150),(35,454899300049461268),(36,126457663250575),(39,109413756190852),(42,17593662578695),(46,139103321989204),(52,563007134804353069),(59,106115020169364),(67,113260906021007),(69,123153356161076),(74,7674566190327542120583),(79,572010484829167637),(81,140204713042111),(83,572024229395554366),(85,999887088206897294),(96,1837538475210555468),(105,68725651152941),(107,14429642884),(113,3689691127350883926025),(114,12147933331),(115,15101075640),(120,123710025187532),(124,122060556427411),(125,139103322202305),(136,1004423675800354956),(138,140204712665257),(139,454892702778335252),(141,1004423673317326988),(142,8301732974134400450693),(143,563000535318634528),(158,95119098388615),(162,1153027620231151761),(168,9335065932173900636320),(171,563017030409134125),(175,29319956398883712532529156),(177,490925348289396781),(179,5922721126019523290836145675747332),(185,564557484216872358152156381316),(187,4095650118955552137298),(188,126459139006569),(189,563000534983155748),(190,1324114368627269641),(197,15503704199),(200,139103321989289),(201,572025878461669447),(202,906210496653136089734894305340),(210,855786744276238478),(212,140750441750688),(213,175375997321260),(219,572024227247915055),(224,9445746397716005118112),(225,3136216737647807332357),(227,1153052362061512877),(232,1842007436194955310),(236,3837386691973973352455),(238,110621398517228527652814911),(241,68009752131199995640807559),(242,222652312633348),(244,9335065933273747808416),(245,224855832305670),(250,140203236507838),(253,2089185),(254,222853690697250030531020988462),(257,468429889805295621),(261,936844940499099788),(263,4021840609816753848364),(265,106115355779217),(274,51682885648391),(275,15503581334),(300,66498041377804352138584212),(303,77379369892027893688828052),(304,69825297096763),(305,999893686014886033),(306,292763115857379348),(307,1153061707440685272),(309,9298023808193998979227),(310,990912325283381388),(311,574473396463276071850569334837),(320,999919526551486614),(321,1564844),(322,14905541204448148553760),(323,9445602264933326987431),(324,12953559214),(326,12685058222),(327,16980091054),(328,140200685936800),(331,139101174472878),(334,31133160660864922755940356),(335,140754603188429),(336,17114800359),(342,174830805057599),(343,4501460462632102674469),(345,1842020078497988625),(347,11544084630),(352,13503588675189469765710),(354,127006345199785),(355,17114325164),(357,53329065574417),(362,53329065590801),(364,10402971780),(376,88859885128367218314510359),(378,906210194384796718875747663942),(390,1121527164670107745),(392,9187491977934352736390),(393,68723436593188),(394,77379738826909367880057000),(397,224306412503116),(403,53332622811168),(410,414377898519330836),(411,2072660),(419,2072663),(420,38387453479846891496267846),(422,9445602264933595545769),(423,3763397025106856566790),(426,46733271146532),(434,563003284902903825),(449,468412297619251205),(451,140754602934479),(464,1013422079700615318),(465,16711868609),(466,1013431976379195590),(468,118761685827719),(478,14429962406),(479,571992889958408224),(481,106115624304817),(483,42207532655818064223487422742362464392),(484,123709958086810),(515,4464598510126361813012),(516,8412724196295184293984),(527,14967038156),(528,17114587340),(532,47831507533831),(533,628941247698974383220416757902),(538,7305658333200229924999),(542,9187491980684071469264),(543,8744301682022133604372),(547,140204712665277),(549,486445391383175204),(553,999893686014886030),(555,27203708975707367282163756),(556,4021863141561068118101),(557,8117526762517664243845),(559,270245118056177705),(561,463926291520200745),(562,932341890627543180),(565,8301967182756507205777),(566,123709488275664),(567,125355600846953),(568,140203236565190),(569,8486511172590022500448),(571,109407246106646),(573,8486529217774857560160),(574,68725181653069),(575,67625669918740),(576,16980353120),(582,79171347095574),(585,105015844151468),(594,126451958227045),(596,436884902143975441),(601,32989308690452),(603,77380550686333686760734924),(609,1026919677798555669),(610,990909028627644563),(611,139103254085719),(616,7637807827213723418766),(619,9445854489604888641720),(647,3837377660033761067016),(648,9335065917328815784120),(650,14905541204448148529184),(651,999920077381402771),(652,1639370194458026028),(660,51683154124822),(661,110016861721360227189096492),(662,69825095983126),(666,257522056647699677509469937670),(671,5172564151737207253092909745405990),(673,3837386685927398170694),(674,53330676203528),(678,79167588925460),(686,4021840617514677665836),(687,123709689569486),(688,2039932),(689,4612172457768235868181),(690,218254266122244),(691,53330676187144),(692,213858904293420),(693,216057927548972),(694,4095636594410358423596),(695,224851335888900),(696,1153061707843379419),(697,1475820599486753849348),(698,3350793),(699,68725584339004),(700,572025876515348512),(701,1819489987478298665),(702,571992890025566240),(703,140754602811585),(705,123153624596532),(706,1842020079101992969),(707,1013416031379955872),(708,29139809861637),(709,3219749),(710,3252517),(711,125907236135081),(712,104465954029703),(713,3350821),(715,69827377356839),(716,3285287),(717,563009333223759925),(718,3350823),(719,1787960941393371154),(720,572010484829118496),(721,217707194990636),(722,224853684822022),(723,222105241501740),(724,224854020571180),(725,56631157776391),(727,567488191557648428),(728,17114530007),(729,6308945939),(730,213861052039244),(731,9445746392767397486752),(732,17114652865),(733,222657145061452),(734,1013431976714698945),(735,9150593988936689418390),(736,68726724984883),(737,123709958054101),(739,828744803332079726),(742,102266461077649),(743,123708011520160),(744,869299193432580246),(745,3252549),(747,4021840609817492029444),(750,3252551),(751,67623992074276),(753,14647120165776485146642),(754,27204004159657838140555282),(755,217709342736460),(756,314465183056012789434441646124),(758,3219821),(760,50583642480708),(761,140202632290476),(762,3318097),(763,3318109),(764,3837377668281373466665),(765,125352446599209),(767,18135842856281024290144260),(769,18135842856281025699545094),(771,1819489987679658030),(772,127558852591785),(774,32946549349750620708782124),(776,2109620692289712716710386317246500),(786,12147925126),(787,64986551998826948334813319),(788,1747442840008957956),(832,563017029805285453),(852,463924093772251215),(853,46732801212438),(854,101167217877125),(856,69827377741886),(858,68726255427661),(859,46733271195701),(860,15101321420),(861,51682885394454),(862,50583374045204),(863,846776246486589580),(864,12953575596),(865,495453140528439366),(870,136904298913942),(875,1153060608197492924),(877,3320765255823988736044),(878,2039860),(879,4612172464368527310884),(880,3136320334185749331972),(881,140754468577468),(882,855785096015585430),(884,47834460618772),(885,69825498669118),(886,46733808001044),(888,127007486173270),(889,454896551270359060),(890,69827377725500),(891,572025878327337013),(892,563000534983155732),(894,201766424133708),(895,4095636601008770613294),(898,1067421839351357493),(899,3689754181594427990020),(900,7674638256168252850309),(901,16980336855),(903,3837377660034230853670),(904,563000536660975669),(905,572010485164728385),(907,563003286044188737),(908,139101174431904),(911,120411020517526),(912,12953575613),(913,1153027619828400288),(914,140750441873584),(915,1153027619828408480),(916,2039892),(917,69827377856604),(920,38387896237737305700835372),(921,10133700628),(922,563017029805252677),(923,14899970267),(925,125350030385157),(926,17249017920),(928,17114562779),(929,382843355278901268),(930,563009333223923732),(931,68726725247027),(932,139646366089276),(933,563003285440069692),(935,8707709976289488437393),(939,122606351818844),(940,1153061707440644286),(941,47834460635158),(943,869299194305118384),(945,7674624745369370738828),(948,1745043),(950,990912327162527892),(951,563017030140862524),(952,9664012297),(953,140754602959038),(954,38387490413869084560539692),(955,1121523315909525688),(956,140750441873568),(959,9445746394417134698656),(960,9445746394417134690464),(961,9445746394416664912032),(962,382843355748802580),(963,1071953480082833553),(965,12752224443),(966,140200686059686),(967,1013431976379195542),(968,126451958226985),(969,855771900198109279),(970,140754603008222),(971,101165137207431),(972,127005942268039),(973,31131979875570177766735876),(976,572025877991931983),(977,1148541614534877319),(980,544992186539229222),(981,9334975842585475760268),(983,69827377872958),(985,14429888659),(986,14429986997),(988,58337681405931764137115668),(989,572010485097603104),(990,140754602877118),(992,1824027674583752780),(993,140754602934465),(994,140204712845505),(997,572024229395554336),(1000,869298094323663008),(1001,69827176046639),(1002,563003285440167968),(1004,68725651243067),(1005,69825296998447),(1008,1783495277937418316),(1009,17181958366),(1011,140200686092464),(1012,563003286044188704),(1013,17114521784),(1014,123710024589453),(1016,12953534641),(1017,7674633752568625479820),(1018,2361444477154332344336),(1019,405368501919383568),(1022,3099287203109908037636),(1023,140204713033950),(1024,69827377872990),(1025,46731995906053),(1027,562985690770808864),(1028,17114579137),(1030,4021863141561068068946),(1032,14899929286),(1033,269901155104287026273338302525),(1035,15101305038),(1036,1153039714992767040),(1037,68725651284027),(1038,486445941273698372),(1040,17181958319),(1041,200664764760108),(1043,69825297129531),(1044,141295700901952),(1048,544992186538844167),(1049,140204712845502),(1050,468430992672694351),(1052,35738154803217),(1055,563017030878896181),(1056,3689691126247949647876),(1057,10134634628),(1058,1237124),(1061,8302034753247350628512),(1062,9408852909568585629841),(1063,1153061707440578750),(1064,139104060448961),(1067,1035949974583173326),(1068,9445746396616225038496),(1070,114905475432540),(1073,563003285440045109),(1074,923334691372802184),(1076,8486502191785355886726),(1081,17114120342),(1082,9408515074717494558790),(1083,563003284097843253),(1084,1013422626436186257),(1085,1837528577726980174),(1086,88859885128367218314510342),(1089,563017029805056045),(1090,563000534513369133),(1092,572010484829167638),(1093,14429913254),(1095,572025879535558743),(1096,563003285574426644),(1099,423386198426525717),(1100,563003285440184340),(1101,3542193746401240399948),(1104,53330676514864),(1105,4612122914324513988628),(1106,140204712976574),(1107,17114652897),(1108,140750441848992),(1109,1837521980522930254),(1110,126455112474729),(1111,454892702778163205),(1112,2990417),(1113,5839044627),(1114,633900261816965561004399952032),(1119,563017029469773901),(1121,1153045214564819104),(1127,38386900045993434027507756),(1133,247606143699950350403966746630),(1136,3763541157889266212870),(1138,53330676531248),(1140,1842007985816510510),(1143,68726725238869),(1144,17181958369),(1146,69827377856572),(1147,454896551270432809),(1148,50583374045252),(1150,572024229798330447),(1151,572024229798355023),(1159,1842033274382549031),(1163,224855966539780),(1164,68726724976693),(1166,108307734503444),(1168,1819524072808636460),(1170,9445804952208077619345),(1171,15052980065543490486348),(1172,468430992672546863),(1173,47831507435527),(1181,15089900570890291265540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c17186e5052d 0x2f427e864c8377 0x12ac34441c98002 0x19340c8863d080e) (w 0x21440e4849f09fa 0x14420c8c05d0002 0x1a2c12a82990576 0x17602e80010322)) (q (w 0x3ec0a886e30641 0x1741f78299029e 0x1dc431c405d8aaa 0x5461f2874081f7) (w 0xc6a0c8c1f9100d 0x206c2d141c986ca 0x9fc22f411f823e 0xa5e1e7831a8517))) (q (q (w 0x1f2c1ff8713064e 0x15ac2e282b10a12 0x1b82158c1390b52 0xe441c68031002a) (w 0x11e2171c0e901de 0x20c40768033006a 0x7de0fb87f68067 0xbaa19cc0170cb9)) (q (w 0x20021eec14f0512 0xf8622184b907ee 0x119a22fc1490b9d 0x8cc0a984e70e0a) (w 0x226a0a9c27b046e 0xd1436d44ab865e 0x15561be838c8a23 0x9c437c40b7816e)))) (q (q (q (w 0x173e209878e8b03 0x11022eac3330881 0x37443943df87be 0xdfc20182248bb3) (w 0x2f405983db03ca 0x98a112c5f70172 0x2ec0f245db81ba 0x13941ce45eb816a)) (q (w 0xea618783a88bef 0x17f61f883e50641 0xb82300c3e910b1 0x422305c1bf0372) (w 0x147a056c0a9015a 0x24ec1a2817b10f6 0x88c35d80b9073a 0x8c411b84e709da))) (q (q (w 0x186e49384368c33 0x10ec21b834106cd 0x42c13581128c3f 0x10f61b4843c84d7) (w 0x10ac1e381df0869 0x11f421d43c780f2 0xccc190442b87aa 0xe9a23ec353086b)) (q (w 0xda42af43a781ae 0xbb614482ec8abf 0x1c9a315c4271011 0x156431bc7250282) (w 0x18f621283208c77 0x1ffa31fc01b0e0d 0x14ca211c4cd0846 0x4fc2ed41dd83ba))))) (q (q (q (q (w 0xf0405085e48bb7 0x87c2ad89248143 0x1b6c13e82a88783 0x14cc40081db04c2) (w 0x9862dd85cb0a12 0x9b22e5c3e50e6d 0x82c2e6426d87ca 0xb7a2e6c06b0e12)) (q (w 0xba22f2c9210fb6 0x150a0ddc7190376 0x71424942e9867e 0xad40d241c584d2) (w 0x4a20d2c13f0426 0x21e07a824b010e 0xbc207dc0fb01d5 0x84e1cf839909d2))) (q (q (w 0x16d43d7834b0a65 0x1bfa15ac4a70c1e 0x14c40ea834b0776 0x20fc19782db0a66) (w 0x75613d86f50a12 0x147c0ca832f0df9 0x14841dd85090dea 0x1ebc358834b0a12)) (q (w 0xbc60a6884c832b 0x76e35881db1001 0x15fa19fc0f5025d 0x10542e144938a96) (w 0xae615c85d08a67 0x98a0a3c14708d5 0x94c1434263827e 0x7de0fb81fc850f)))) (q (q (q (w 0x1d6a019c48b0065 0xe3419580eb01c6 0x54a0fec6e906f2 0x122405e8153923a) (w 0x12240a9446b802e 0x9bc2cd4153802e 0x9be13d82f30712 0xe261c5863f0719)) (q (w 0x17c21c5c7070dd1 0xf442bb88ef1026 0x15c218bc379062e 0xf8c2de45438a92) (w 0x9c424f88f48ae3 0x5de0bb88008aef 0xc5a2bfc27d1071 0x5c1e888ef08b2))) (q (q (w 0xe24406872a88b3 0x150c2af81c68713 0x150e2a484890992 0x6840d1823d0a75) (w 0xc041908025081a 0x5ac270836906de 0x5e410884af0b1e 0x15242448543115a)) (q (w 0x14ec00b8385058e 0x1922012c5490836 0x100c18d423d8a02 0x1d6a163c62303ba) (w 0x179c4708565014a 0x1d6c01a80ea8603 0x1144277830101a2 0x19c423486e90e76)))))) (q (q (q (q (q (w 0x1e8428488bf08b2 0xde400080170cee 0x3ae1828608806b 0x11bc24480d10eb6) (w 0xc6c01a81eb002e 0x1e8428488bf08b2 0x433b80250cf2 0x2f411e403586f2)) (q (w 0x113400280d103fa 0x50c4254005806a 0xfdc11e81530cb2 0xc6c01e83cb03d6) (w 0x14243d088bf0712 0xde400b8679062e 0xd42268469004a 0xe541c283b5000a))) (q (q (w 0x30416340058a0a 0x40028676806b 0x19242358658800b 0xe5445a855b0a02) (w 0xfdc1e58179070a 0xe2433981770286 0xc5c3d08509117e 0xde40128679094a)) (q (w 0x1400086770a0a 0xeec2904005802e 0xda419040258a16 0x1d425a833a8183) (w 0xa24036810e82a7 0x1de20bbc2bf0d82 0x17543bf41eb84aa 0xdd43f941fd882a)))) (q (q (q (w 0xb1e208843c857f 0x20020c9c3450325 0x5e2180c3430682 0x714097431789f2) (w 0x2ae05580f30212 0x11121a1c40f07bd 0xf221c4c4410666 0xf141fa43bb81ee)) (q (w 0x6c21e4c10f0256 0x122c40e43df80da 0x3a42c280ee87eb 0x76e1ff81da887b) (w 0x18a2228c90f0c45 0xbfc1c944598b6a 0x12d60a1878288d7 0x23ba285c3d511f1))) (q (q (w 0x150e30b831b094e 0x9842c2c60b11e9 0x10dc19382b1079e 0x15e40ed87cb0d62) (w 0x1b43b142b18272 0x1bd425588f48b1f 0xf5c34084328957 0xa62a980288b37)) (q (w 0x702024c3590091 0xcac39a41c1882e 0x4600887fc8657 0x82a00dc01b08b1) (w 0x1fc09f812f01fe 0x1e4057800c86b3 0x1da442140af8252 0xe0a88002882f))))) (q (q (q (q (w 0x1ac0818417015d 0x1b414180ff027e 0x23e047835e815f 0xc3c0f381ed00a2) (w 0x3dc06d83210262 0x4fc262810d001a 0x107c03f80af00d6 0x35c09540ff80de)) (q (w 0x4fc20f80ff0202 0x3fe03f806b00de 0x40e08084170255 0x78e1b581e30131) (w 0x134c0f7809106bd 0x1ac20b40918d3e 0x116022808e861f 0x11402883510131))) (q (q (w 0x4c40f381ed03c2 0x3407b8321061e 0x4fc08184c5021a 0x1fc057806b00de) (w 0x78420b83c6808b 0x1db2028c06b027e 0x10c3c3408f87ca 0x14404c408d811a)) (q (w 0xc07f807f011a 0xc841a9835b0d72 0x1bc09f80af011e 0x1da40064003808a) (w 0xe0358003008b 0xa0c028c4170251 0x1b400181b101ea 0x23c190808100d6)))) (q (q (q (w 0xe037813f015e 0x1e407e813f00a1 0x1ac00180c5001a 0x5ca001c06d0506) (w 0x130c126829300ee 0x226434e40518162 0x1ae434783790002 0x107c34480030cfe)) (q (w 0xc33f805100de 0x1982028c06d00d6 0x1a741fb80510e2e 0x1a3c20f86890002) (w 0xc33f806f0d72 0x3e4083878a80a3 0x1e419081b1001a 0x1bc036808100fe))) (q (q (w 0x24203bc05100d6 0x1a240f1868f1112 0x36c020804d0096 0x6c40668321001a) (w 0xcfc09880f701e6 0x1b409f8077025e 0xc33f806b00de 0xe036828300a2)) (q (w 0x12e43182bb0cc1 0xf9c40b869d0d1e 0x31433f80c30c92 0xf6415a883e809b) (w 0x13428b40518e22 0x13609380810642 0x6c40e583030675 0x205c1b8810f04d2))))))) (q (q (q (q (q (q (w 0x12e025864880ef 0x12c34e828f0f55 0x19fc02680770d1e 0xc09f80c50186) (w 0x13603f808101e6 0xfc403bc8630cfd 0x24640b808d8d1e 0x244190815100ed)) (q (w 0x1a7434786f50d3e 0xf2c40b86490cc2 0x9c41468289051e 0x1fc02681090216) (w 0x3cc001813f0102 0xf1423e8096809b 0x1de084810b038a 0x107c1e480010d11))) (q (q (w 0x4fc09580030d72 0x12c34e40918cfe 0x2441f683f30d1e 0xc0958077020a) (w 0x1ae2025c67f027e 0x14c2b3868f06e2 0x7143308093012e 0x30c025810f02ee)) (q (w 0x4ac03b80b1018a 0x3cc001813f009a 0x1361b588168097 0x1a3c39085450cc1) (w 0x24c04b8053009a 0x2a405680ab0216 0x12c0668123024a 0x12e0798003027e)))) (q (q (q (w 0xf1440b808d0641 0xa343248081025a 0x4a403f828f0d3a 0xf2026c13f01e6) (w 0x63423483790f42 0xf44125824704ae 0xc8c00287110d36 0x106c35c86890d3e)) (q (w 0x19fc431868f082a 0x1a74026810b018a 0x1fc146828f0c92 0x354096812907ee) (w 0x3cc0058003027e 0xf1421a400b8096 0x25c05483530216 0x1fc103812f0252))) (q (q (w 0x4fc00586610512 0x2e02580f30006 0x10ca01ec6bd0d11 0xdec3a2855d0602) (w 0xf4213869f071a 0xc8c1fb86f904fe 0xfcc34e868f0642 0x204190867f102e)) (q (w 0xf1432480b1018a 0x42409681290796 0x2c056810f0d7e 0xc09f80f30096) (w 0xf642e80968017 0x8a41ea84c30719 0x32c10f826a8097 0x25c1818153009b))))) (q (q (q (q (w 0x1a3c35c837507da 0x1e4001813f0096 0x8a41c2800b001a 0x12c419d404b8a26) (w 0xfcc181807786e6 0x1a740008689083e 0x12e1c280030096 0xc0c00183f300ed)) (q (w 0xde4344841f070a 0x13404b408d8096 0x1e4001837302a6 0x1a2420f83030452) (w 0x3409f804b06f2 0x13604683850016 0x25c0d288630cc1 0x23434e804d0666))) (q (q (w 0x107c06d84150d1e 0x4fc02583790d12 0x2c00680790006 0x192428086608017) (w 0x1361f4846a8097 0x19da046c0bd1145 0x2f4048c0011122 0x25e28c83908127)) (q (w 0x18b2054c55903d5 0x50405440ab8596 0xaf42dc83148153 0x2be20783ba815b) (w 0x175a062c2770fb1 0x4c2b940cb865a 0x56419585d681b7 0x147419a8391022e)))) (q (q (q (w 0xf5427684e5110a 0xd7409440f99132 0x2740af40ff825a 0xd941658429086e) (w 0x192204ec13705aa 0x2f419a4103849a 0x1a340028684820b 0x10c0208242820f)) (q (w 0x42e15e884e8083 0xaec3b4818b0019 0x5142bb83c0822f 0x12b424e41238ab6) (w 0x1fc2092c4df09ba 0x3406c8125010e 0x12e409181170ed2 0xfdc20d86791002))) (q (q (w 0x117c15d81490886 0xc7402e86770ab6 0xcea08bc3e906de 0x32403981110aee) (w 0xbfc1f4841b0cf2 0x17433b855b0886 0x2a408b83e906de 0x103c2e541178292)) (q (w 0xc841b485b68247 0x45c0a4855b0246 0xcac1bd855c822f 0x6fc0ad838d0722) (w 0x14243a28521066a 0x48c08586788247 0xda420884430796 0x19b402e8677067a)))))) (q (q (q (q (q (w 0x192408b866b000a 0xeaa02ec55b1152 0xdd407d80cd0742 0x156c46183210ae2) (w 0x17415d8415029e 0x22a431c8649017a 0x19b42ad814f0072 0xe608b866b000a)) (q (w 0x51202ec5030c91 0x154c09b862d0532 0x37427d85be81f7 0x10dc1fb83ff0cda) (w 0x42e33782bb01f6 0x56c27d81050cd5 0x13e412686710c92 0x111c08a83150c72))) (q (q (w 0xaec0858679114a 0x10fc338410b8aa6 0xa6431c86d70a4a 0x86c0dd41158aa6) (w 0x3a4066811504a6 0x3ee15d80fb0aa6 0x192407d80bd066d 0x19bc08583cb09fa)) (q (w 0x42e129834c81f7 0xf2c058814104bd 0x51405541158576 0xaec0858639022a) (w 0x1ccc15c40ab8cde 0x4dc144854d0c72 0x912085c66f0c5a 0x17e208ac253050e)))) (q (q (q (w 0x45e31c867108de 0x174c33c87e10871 0x6c17c882106c6 0xf3c1eb84ff022e) (w 0x18b409b83d50cd6 0xaec08581150172 0x19dc055828904e2 0x134200dc66f01f6)) (q (w 0x7ba03ec18700fa 0x1fd203dc18700f6 0xc4c02b819d00d2 0x19c4237815b0a6a) (w 0x52c0d484ff0c72 0xa240e7801b0112 0xb3c1eb80ab04e2 0x19dc33783d50cd6))) (q (q (w 0x6e054803901f6 0x8cc25382211045 0x1714154406991ea 0x1b6c2b580a70113) (w 0x1a6284806904ee 0x29e20084c11001 0x52c13080790f25 0x94c12340ab8c5a)) (q (w 0x147c05582cb0c72 0x19b406f80a70aba 0xaec167806903b6 0x19e428483cf07ae) (w 0x3ec33b801b0a96 0x113401c866f0152 0x42e0de82368157 0x179a08ac27f11ea))))) (q (q (q (q (w 0x5842ff8565014e 0x45e11982370446 0x94c10d81830f71 0x9c428d84070c72) (w 0xbc0558671022e 0x4541e783d70576 0x6c2a586790cde 0x2a401c80fb0cee)) (q (w 0x18b416586388157 0x112091c21f0436 0x18e4165862d08b6 0xaec13882e704a6) (w 0x2ac1ea866b0796 0x3ec33b81230282 0x11601c866f0152 0x45403480a70ab9))) (q (q (w 0x1dd4218852e80d3 0x94c16286730066 0x1a408b815b0c72 0x8cc11b84eb0442) (w 0xb3c08a804511ea 0x14241e783d70576 0x19dc00d854b0cf2 0xe433780a901f6)) (q (w 0x12e40bf81ee808b 0x18b4400828900fe 0x4cc09b843105ce 0xffc160406984a6) (w 0x8b427785e30066 0x19ca053c0b308aa 0x8c427582c50066 0x13fc33840a7814e)))) (q (q (q (w 0x19ac47a80a70157 0x18842f3825307aa 0x1f2c18d856f0b76 0x142415d821b00d2) (w 0xf3c00d854b0cf2 0x3ec33b866f07ae 0x2cc05c80a90072 0x9c412c4069808a)) (q (w 0xf2c15d825300d2 0x143a034c0450162 0xec27f867108de 0xc6c2b7805701da) (w 0xc82053c6390f96 0x82c136846506e6 0x87c22d806b0512 0x3d41ef8110822f))) (q (q (w 0x1ec09481310512 0x45c00680d900f2 0x20043b4821f0972 0x29c09b84310c5a) (w 0x2e405980690282 0x19e428480450162 0xf3c335801b0a96 0xaec1e583d707aa)) (q (w 0x19bc05480fb0cee 0x1b4246401b8072 0x73c0ed81b1000e 0x148413b827f0b4e) (w 0x1f9c07a86790a12 0x7940a08113021a 0x7bc2678748808b 0x9c414481870106)))))))) (q (q (q (q (q (q (q (w 0xbc31c82bb008a 0x1fc41448022805f 0x4c2011c1410412 0xedc212808501ba) (w 0x3d40d883930642 0x23c038802b00e6 0x17ca015c113021a 0x1bd421b867907ee)) (q (w 0x4dc0158271052a 0xbc00681170c5a 0x2f4059866b0ed2 0x3ec33b866f0576) (w 0xc82017c0230282 0x1b403781b100fa 0xb2c015862d001a 0x3dc07980f90cd6))) (q (q (w 0x1604089810d01ea 0xaec0a08023005e 0x19bc05480fb0cee 0x8e31c801b0072) (w 0x1bc131863d076d 0xbcc316839300da 0x3e400f866b0596 0x3dc079800d01b2)) (q (w 0x1604089810d00ce 0x2e402d81590282 0x3ec33b8023001e 0x6c01c866f0152) (w 0xfdc01e400f8c72 0x364094813101fa 0x324316800d00f2 0x19ac09182cb0ed2)))) (q (q (q (w 0xaec058814101f2 0x19bc05480fb0cee 0x7e31c801b0072 0x40403280d901fd) (w 0x20423280990e12 0xfc4190802386da 0xb2c335862d011e 0x50431c80f90246)) (q (w 0x157422781988057 0x2841fd803b09de 0x2741b28437000e 0x18b43b8813705aa) (w 0x87c01140078a12 0xfc4190833d000e 0x8bc115866b011e 0xac05e80b90166))) (q (q (w 0x1484138827f0e56 0x3ec33b82bb0a12 0x6c01c866f0152 0x50400f800f0c72) (w 0x19ac05e80f8800f 0x19e4404842107e2 0x2a407d8677000e 0x3c31c80390cde)) (q (w 0x1d5c3e14007803e 0x1d7a007c54b0522 0x19e4284852104e2 0x1c129821b001e) (w 0x3ec33b82bb0036 0x1e01c866f0152 0xa4c126821b0ebd 0x19b404f8890801f))))) (q (q (q (q (w 0x152c056401b8f6a 0x19ac007801b0cf2 0x19bc15d85030526 0x19dc0038649049a) (w 0x1e01c80a901f6 0xca41b388b1094d 0x6e2638686801f 0xaec0a0878b0051)) (q (w 0x15ac044401f8532 0xa605a88408047 0x1452015c2730d6d 0x794017c3bf0c0e) (w 0x8cc05988da8077 0x19ac13d8354807b 0x139c41f40458cb2 0x1a613e85a880cf))) (q (q (w 0x1922033c0670465 0xda425b4037806e 0x13cc2418311063a 0x1c63bb8557092a) (w 0x230c1f680730235 0x1ce05781430642 0xfb403dc7050675 0xc84013802d06de)) (q (w 0x39c05780730cb2 0x144c00480710996 0x155c27b86490a12 0xde423b84868013) (w 0x904066866b0cda 0x37424a84f50012 0xa8433c40098ac2 0x19b2004c009004f)))) (q (q (q (w 0x244224073868e 0x14242e340098cde 0x1e6403884b90cee 0x24150867909e2) (w 0x6cc02840718cde 0xf4428482a30506 0xf840e340518e22 0x1ae4140407d8286)) (q (w 0x2160a1836f0abe 0x2c43c802d00f5 0x6c407a80870006 0x106435c82b70312) (w 0x144042844300fa 0x1c441e585090286 0x192412a8659004e 0x1c403986770cd6))) (q (q (w 0x155c27a84f70012 0xe33784f3092a 0x18e4001815b0089 0x192427a80730cee) (w 0x1c412b825509ee 0xe33780090d9a 0x26342888f0cf5 0x218c05e88910cb9)) (q (w 0xc21684d68017 0x9540054027892a 0x192433b80270012 0xa8427884f509ee) (w 0x1254001830d0972 0xe8c37b86588013 0xc33583d50cf2 0xa8427a84f70c92)))))) (q (q (q (q (q (w 0x2627886770012 0x22005c0730ced 0x218c01b40278e7a 0x13dc4318648805b) (w 0xe39480270006 0xc004854f0ced 0x2604986968007 0x11aa013c3f90a51)) (q (w 0x1922022c3210bfa 0x2a432c4051851a 0x9fc0b1851e80e3 0x1ee27e864880e7) (w 0x10ca03ec2930c91 0x1fc43f3408587fa 0x2643848064810f 0x23e2c289208113))) (q (q (w 0x8ca04ec27b0df1 0xb840e9826508ae 0xf3c21b409f85ba 0x20fc0da85de8143) (w 0x29e13c860b05c2 0x1922054c29b0c91 0x5a432440ad82e2 0x39e3568648816b)) (q (w 0x192207bc2510c91 0x1afc32440f98476 0x31e063864881f7 0x1922061c0c30c91) (w 0x5b432440fd8472 0x406127864881ff 0x1922088c22904b9 0x1ecc32440218042)))) (q (q (q (w 0x46e3e88648822f 0x1922072c0e50c91 0x189432441238b0e 0xbdc37688ae824b) (w 0x540098742824f 0x2fc0e18236802b 0x1a613a80688253 0x51620683e305e1)) (q (w 0x14da0a5c1431185 0x433b4153883a 0x58e11e803682bf 0x129a044c3750111) (w 0x148441f8169865e 0x1f2c36d416d84f6 0x9ec137874a82e3 0x1a220b9c3d5013a))) (q (q (w 0x56c0b4417789f2 0x5a60d383131232 0x152c161814105d9 0x1fc4144878a8313) (w 0x14e20c4c2bd0312 0xaf42a58189099e 0x52409141898cba 0x19e13d80668247)) (q (w 0x52621e84290b49 0x215a047c08f05b9 0x74401a418d8816 0x6e42bc8170806b) (w 0x6dc17083d7079e 0x9ec37a883f0272 0xfec05041718a12 0x69613984b28333))))) (q (q (q (q (w 0x44e03580c70225 0xc18f83af0319 0x69e25e87ae831b 0xb8a0d4c4e71109) (w 0x23a20dac391064a 0xc402f89210952 0x3bc0238127013e 0x4e43dd80bd0d56)) (q (w 0xee2c4803a808f 0xc0425d84050691 0x27e1ea874480bf 0x15f202dc05b01dd) (w 0xc6c04780690fa6 0x4ec1b281990b76 0x68c31c40698a12 0x49e10d8638811f))) (q (q (w 0x18e20ccc50b02bd 0x7e42d441a38936 0x23a416e82e1054a 0x1e416c41b9877e) (w 0x732096c131025a 0xd2c2b641bb842a 0x4e44788686837f 0x71602e867c8387)) (q (w 0x4e40e3c1fb0cdd 0x18d4002862e8397 0x1e5c04a41cd8c62 0x1b407d800d01b2) (w 0x42207dc0e70152 0x860358021023a 0x1ac010820b00a1 0x36406a8125001a)))) (q (q (q (w 0x1ae07d8283048e 0x35600680430129 0x4cc0e6837500d5 0x1ae02e81350a0a) (w 0xa0c073804f1021 0x37420a8117048e 0x4e4319404f80d6 0x3410b862680d7)) (q (w 0x91c14180e700da 0x1ac09980dd022e 0x11ca07dc04f026a 0x3400b813d0f32) (w 0x174073867d01ca 0x1022084c2470506 0x1d6c244847b01d6 0x33411e81c5002e))) (q (q (w 0x3ec09c86870212 0x13e027813500d6 0x1ae02781390115 0x3640bf81df0111) (w 0x226164824500fe 0x14442280c70041 0x86099806b0112 0x8601081350c59)) (q (w 0x13c09a86dd0c69 0x1ae40378094809f 0x163c14182630082 0x32020c37500f2) (w 0x91c14180e701ca 0x1ac010804f0082 0xcac1fa40218266 0x205c08940418942))))))) (q (q (q (q (q (q (w 0x26c232807900ca 0xdd410b80a90b1e 0x18b420a85db00da 0x840808133026a) (w 0x98c0548112809f 0x44c06a4065825a 0x1ae4037820b00a2 0x92c0a3881700ca)) (q (w 0x205c087406586ea 0x85c2c784650242 0xb24141805100da 0x2114032406b86ea) (w 0xafa032c06b0226 0x1441ac807f0fda 0xcfc2e6406d86ea 0x1ae40a38081108a))) (q (q (w 0x1e61ba83ed102e 0x19407980c30219 0x1ac036807900cb 0x51c190406b8c6a) (w 0x8fc095406d81b2 0x17340064079825e 0xa0c07980f500da 0xc84040858f00f2)) (q (w 0x148416986b107ee 0xfac33b81070a12 0x1941e583e307da 0x1ac03d837501fa) (w 0x4cc01080f7026a 0x732032c1cb009e 0x8407b806500ba 0x4e4337804f026a)))) (q (q (q (w 0x9601280a08043 0x112027c5490381 0x122c17a40458192 0x1ae28481b680cb) (w 0x5202fc30700bd 0x112401940158176 0x1b610686388067 0x18e203cc2110c71)) (q (w 0x81431c407f816a 0x22e10c86388113 0x18e204ac4990c71 0x95c31c409b892e) (w 0x2d612d86388143 0x18e205dc2530c71 0x18c31c40c3843a 0x186030863880c7))) (q (q (w 0x18e2063c0ff0c71 0x5fc31c40c98202 0x3560c08638819b 0x18e206cc1850c71) (w 0x5bc31c40e582d6 0x3ce0c1863881d7 0x18e207ac19f0c71 0x63c08840f78342)) (q (w 0x13ac28d846081f7 0xa2207ec235046e 0xaec12182e7019a 0xa1207fc0bb01ba) (w 0x1f9a080c1350afe 0x4540114107824e 0xee214803a8213 0x15942bd8169023d))))) (q (q (q (q (w 0x185c30180b303ca 0x9ec0a484290b12 0x36404d80f6821b 0x22c07f40f78186) (w 0x17ac2aa81e48117 0x10e420088aa821f 0x150414f41118876 0x36405d878c8227)) (q (w 0x1e040c68320822b 0x4761d785570712 0x119a08fc3af058d 0x592090c4ad05fa) (w 0x88418982330032 0x4ae2c5856b04ee 0x12ca096c4910e1d 0xd141cd412f84ee))) (q (q (w 0xa9c0d34135873a 0x20044948510827b 0x11243ba85310d86 0xffc2d541478a12) (w 0x54c051853a8293 0xc82051c01b083a 0x6c21180a30226 0x1fc047401b8d2a)) (q (w 0x10e06a80430362 0x254257807909c1 0x104c3d1886880f3 0x1b0c2288064811f) (w 0xd5c04740658f52 0x104c1d683a50a7a 0x10e02180f4811f 0x7f41a187810641)))) (q (q (q (w 0xd0c0784095875a 0x37c12440a38c02 0x19b206ac0c901e6 0xce432d40df802e) (w 0x37e06f867a81e3 0x3d60b2858d0c25 0x14141dc85b101bd 0xc5c33b40df802e)) (q (w 0x44e0bc848902e6 0x37c089823d02f1 0x6a089c6590cd6 0x19ba00dc6950a82) (w 0x6ac15541138226 0x3d607a816c82a7 0xc820b5c0810641 0x52c057816d870e))) (q (q (w 0x302057c4130a92 0x52c133844507c6 0xed420d85490286 0x30405781128183) (w 0x1c92060c1130a0a 0x304093854b0176 0x149c41488188183 0x4bc10780668227)) (q (w 0x143407a831282df 0xd940b780b90b5e 0x74c09585ad0402 0x4e405388a105ba) (w 0x5dc33b412b84f6 0x7ba0b9c27b02be 0x2241ee40838106 0x17620bbc14f05de)))))) (q (q (q (q (q (w 0x104c3ca417f81b2 0x36424241818a92 0x30404d81838992 0x61605e809e8183) (w 0x63e13b850d0edd 0x56405f83830e85 0x5cc4198676817f 0x9942d781d7025a)) (q (w 0xac05e81391142 0x30415185270036 0x5ce27c86768057 0x160c060815f006e) (w 0x44c0c4402b8056 0x1f1433b411382be 0xac0c488291032 0x218c015c52702be))) (q (q (w 0x164c0b3419f8cde 0xd042d7854303ae 0x1fa4226827d0856 0x228409c88030faa) (w 0x5c1ea881b005a 0xa2016c0c10a4e 0x10a40cc80910856 0xb424881631006)) (q (w 0x67c060802b0042 0x24a40a940298cde 0x14840bd84e302aa 0x13a41178898805b) (w 0x54c3cd8929032e 0x2fc0c7802d04fe 0x1962016c3d5016e 0x75c0be40918b72)))) (q (q (q (w 0x54e0ad870f033a 0x61405e827f012d 0xf540168153011a 0x17242cc85c50bda) (w 0x3042938029055a 0x18ac331402b8056 0xac016c48f0122 0x302015c0290182)) (q (w 0x2461ca808d82c6 0x1c025402b8056 0x62400b84910126 0xae01480c10056) (w 0x123c00b862b0d0d 0xac32f85b90d22 0x1d2a014c0c10052 0xe42015c3d50a56))) (q (q (w 0x12e1ea809f0196 0x1d6204bc14b0641 0xa8c3b9409f8a92 0x1e42014c0290a92) (w 0x32e33680c10302 0x8200dc8e50035 0xb7c16d801b04f6 0x20a43de41538052)) (q (w 0x38c23c41638a4e 0xe4427284e90656 0x66c29f822f071a 0x63c3cd812d032e) (w 0x2441ea80b7017e 0x7d433140918182 0x54c0b1865f0122 0x197a048c4270c56))))) (q (q (q (q (w 0xaec08940b78c56 0x2461668090817f 0x2440c488e50d0d 0x6a048c0170052) (w 0x24401482db04fa 0x62405f81628037 0x9fc0bd40bf802e 0x3040aa80bf07aa)) (q (w 0x5c05b8188817f 0x2dc05f808c816f 0x6e048801b002e 0x70c16f408d815e) (w 0x152400b8029011a 0x27c0c440298036 0xb3400d8029002e 0x3040b985fa8037))) (q (q (w 0xb601680c08053 0x30424780070cc5 0xe641fb81f4811b 0x16e43308471060a) (w 0x30424882cd06f2 0xb6046802d0312 0x32a046c01b02a6 0x6e046801b000a)) (q (w 0xac16b842b0c3d 0x169c2b485f50c1e 0x7fc0f983d51036 0x37a015c3d501a6) (w 0x124401540298052 0xa4060801b01be 0xa633780df005a 0x230c0b6402b815e)))) (q (q (q (w 0x7340a2814d0a92 0x3040ff85050056 0xa420d80290036 0x1405781888037) (w 0x6e33580290036 0x22840c881f30219 0x1faa014c27b0272 0x1d3a015c50501f6)) (q (w 0x48426683770512 0x12bc072807909b2 0x49c00d848902f2 0xb62f981ad0a96) (w 0x21d422484ff0d39 0x204418284fb0d42 0x19ca03cc01b01ba 0x6407a845510ea))) (q (q (w 0xc4c097850d1232 0xb740e980a70b5e 0x4cc293827b05c2 0x6431586588033) (w 0x20440248131060a 0x5fc03c80dd059a 0xb409586588033 0x149c33b866f094a)) (q (w 0x60c00c801b09f6 0x6c02e80190912 0x60408c808e8033 0x642a485cf012a) (w 0x66315802b0036 0x109c00c805d0035 0x16ec2f285e88033 0x21940b580988057))))))))) (q (q (q (q (q (q (q (w 0xb82016c0c3027e 0xc9c01581f704f2 0x1962015c8270872 0xe3c17d801f008e) (w 0x1f843e086e10ba6 0x44433b83d30aea 0x100405e87d50876 0x10bc0da40478cf2)) (q (w 0x2f433c8401008e 0x1c2c016862c808f 0x10e41b0802b06c6 0x1962016c0190cf2) (w 0x1fa433b802d003e 0x14c00a8031008e 0x1eec05e86ab01de 0x5600c866b0cf2))) (q (q (w 0x4dc32c808b0c59 0x5600a81330272 0x2042c7842508a5 0xb609f80dd06da) (w 0x100421881b91155 0x10e41b1802a8063 0xbcc23f40478276 0x4e403b802b0f96)) (q (w 0xb4190806f017a 0xc438580470c5a 0xf3433b801f0cb2 0x6433c83cb07aa) (w 0xfcc0378076803f 0x12c01686770642 0x18b417980dd0e3e 0xe440aa815b02b2)))) (q (q (q (w 0xee405e81050596 0x542168505003e 0xa2c47b820e802b 0xae0978108803f) (w 0x19d2016c5470fc5 0x11e1ea80318e52 0x19d2016c4270059 0x12d2023c0470ac2)) (q (w 0x155c0c6832106de 0x11c3374049823e 0xebc1e58048808f 0x7a41904047808e) (w 0x154420a81430296 0x11e02386748093 0x25a025c0610019 0x13e0a1804f0a92))) (q (q (w 0x14e32f83d50ccd 0x15640d180b50a0d 0x1be05a863a80c3 0x1de093814101fd) (w 0x1e6391806d0d81 0x168a040c0f30491 0x176a045c27704fe 0x1b04175408d882a)) (q (w 0x1b6392814100da 0x1e60a7807902ed 0x19e2038c0710ce9 0x19d427886770dee) (w 0x19d40168071008e 0x11e09b8054805b 0x13e1f58151009d 0xada02ac15b02dd))))) (q (q (q (q (w 0x224144408f81b2 0x312036c72500da 0x243424089879e 0x10c42d9829c8013) (w 0x158c36f409187ae 0x25e016866c812b 0x19d204cc0a109ad 0x68c04c406f80de)) (q (w 0x12a04cc02d0cea 0x1cf404c404b80c6 0x28c22040638cea 0x196c1d8814307d6) (w 0x19d4031855700de 0xecc05a807880c7 0x19d4016838500c2 0x14e029838c805b))) (q (q (w 0xb6031802d0cb1 0xb42ab855900a5 0x18c0008379017a 0x19c2000c0970cea) (w 0x1e14033823708ba 0xc40af827b017a 0x19d42798001012e 0x19d400186728003)) (q (w 0xb603586028007 0x8da029c40511f9 0xe2a030c27b02b2 0x9ec37c83d107b2) (w 0x1bcc030815f017a 0x2f413d850900a6 0x1c4001800102be 0x633c80970062)))) (q (q (q (w 0x25c0af8863038d 0x6000803100e2 0xe35b801d046d 0x8ca00ec0cd0489) (w 0x6fc3d740318b82 0x1852029c0230d62 0x24640b4832f044a 0x126385804880c3)) (q (w 0x128c47a406387de 0x1f840ee406f84fe 0x13fc34740718c3a 0x89433e892102ae) (w 0x1bd419781d502e2 0x1e6284883f04f6 0x3da027c41b009d 0x42c018404b8096))) (q (q (w 0x165c096409784fe 0x26628480010fa6 0x12200cc0190cf1 0x19aa024c66f0902) (w 0x54024409f802a 0x19dc00084fb0cd6 0x4e42d9803a802b 0x54005403b87fe)) (q (w 0x5604f80008017 0x12633680770cb1 0xffc0c988970b41 0x1bfc044803480ef) (w 0x1ac42cd802b00ee 0x1241ff81db111e 0x2c0b8800b0a12 0x6600c866c806b)))))) (q (q (q (q (q (w 0x19e2044c0350002 0xd43398659022a 0x28600d8684813f 0x26c26d83310841) (w 0x19e41c981f50992 0xf2c24f8673076e 0x4bc06289190162 0xa8c0e981f10b5e)) (q (w 0x4e443b88a1014e 0x24c050809f04f6 0x141401a8089072a 0xd6000800b085a) (w 0x2c02481710031 0xf3c37a40498002 0x16942b2831b0116 0x1ac42cd802b0172))) (q (q (w 0x76c1ff81710b66 0x226284814911fe 0xe7a045c3d7052d 0x24601384310122) (w 0x24e1fe82e90871 0x8d41cb84eb10f9 0x17bc1b380130872 0x16d42ce82b3122e)) (q (w 0x3bc1eb83cf0116 0x26e04980e901a2 0x4c00787470469 0x7242b9401380b2) (w 0x194009c013122e 0x10dc21d83f9072e 0x4bc04480930136 0x3a406780d101de)))) (q (q (q (w 0x41c32c40598002 0x157401882710137 0x27e1e783d70063 0x13b41b180db0469) (w 0x28e1fe86a90872 0x10dc21d83f90025 0x1642458679013e 0x34406780a30112)) (q (w 0x4e00080ef01d2 0x3f2018c0310cf1 0x22c2b7803102c2 0x15aa02cc3cf07ae) (w 0x13a42ca8475097e 0x16418386a90426 0x22421885ab0b66 0x4e04b8013025e))) (q (q (w 0x21202cc09b0cf1 0x9c402c4085906a 0x22400986f90137 0xf3c35480308027) (w 0x8cc37c84ed07ae 0x4c245805904e2 0x4e0008089012e 0x2e42d28917008d)) (q (w 0xc4045861a8063 0x764076403186ca 0x169449d891709d2 0xf5c1e7808b053a) (w 0x11e04980b30172 0x1fdc194809b0a45 0x11c21b843b07f2 0x4c04480930062))))) (q (q (q (q (w 0x186403981648127 0x24ec48b85f709da 0xf5c045829d0b26 0x148c0de800e8117) (w 0x94045843b02f6 0x224018805904e2 0x122c00980b30172 0xf2007c0010126)) (q (w 0x13b427280730136 0x3c1fe86a90b56 0x404480930916 0x17dc184803c801f) (w 0x9c430c8521045a 0x128414e402580b2 0x2e40128065012a 0xc600080c50166))) (q (q (w 0xc201ec1a91105 0x942458449010a 0x3840138091007a 0x22400980b9001e) (w 0xd4024800b0002 0x11c245812a801f 0x4bc06280010272 0x228405381d30b5e)) (q (w 0x3c13d813910ee 0x2c01a80490112 0x4e01c8658801f 0x3c00080258cde) (w 0xe64068830a804f 0xc64201837f0a5a 0x19c407588428063 0x6cc037804b011e)))) (q (q (q (w 0x1da408089210c5a 0x19cc33581d5044a 0x9ec37a88f5065e 0xf6a01ac001000a) (w 0x16a42f086050062 0x1401a81a5012e 0x1bd447a832f00d6 0x1e201ac00104f6)) (q (w 0x1e843984039817a 0x25c11988cf09da 0x14240ea82a50072 0x1bd447a832f00d6) (w 0x19e201ac03504f6 0xd43378673114e 0xd6005800f004e 0x1ac407080a71241))) (q (q (w 0x12ac11284030a5a 0x1bd447a832f00be 0xe6000800504f6 0x1b6c20185ab0bfd) (w 0x25c11b820f02c2 0xcbc02f813d034a 0xf613d86f511ea 0xe601e80390cdd)) (q (w 0x14050804f0cf1 0xe4337803d8002 0x2c013800f006a 0x1343788320806b) (w 0xeb41d383a50b96 0x19b4339866b082a 0xe605e80350162 0xeb4236836910ad))))))) (q (q (q (q (q (q (w 0x11a4336866b082a 0x19bc01a80bd0072 0x1ac0014039801e 0x19c3c2823708ba) (w 0xe13d8129012e 0x19b4023c5330cd5 0x9c01c80350006 0x64007866f0016)) (q (w 0x19b2001c001006a 0x1ac02a400f8a66 0x2741ec8097046e 0x19ac012827b017a) (w 0xc000842d001e 0x1bac306400f8016 0x8c47f84630896 0x264037831300a6))) (q (q (w 0x5c4055850902b6 0x19b433780150cde 0x3e001800b001e 0x24ac04b827b0059) (w 0x14b43d084aa802b 0xbc00f80e109da 0x400a8012803f 0xcbc112801e802b)) (q (w 0x1bd441f806b00c2 0x54009850904f6 0x3c0008005085a 0xc200ac00b0006) (w 0x166c03886ff0bba 0x223c1ff808900ee 0x1ac4015850903b6 0x19bc0ed83ff0076)))) (q (q (q (w 0xc005800f002a 0x560008019001f 0x21a00fc00f007a 0x6c00440238f16) (w 0x61c04140098002 0xa24172800d099e 0x18dc02280230ed2 0x19642a584930586)) (q (w 0x19bc1db81510052 0x2c00085050cf2 0x7c00483950006 0x1ec000c00f002a) (w 0x2600080108007 0x2e00081030245 0x2a2007c0010479 0x405640118002))) (q (q (w 0x7e00080e6802b 0x1b72011c00101f1 0x402e40258002 0xa60008050804f) (w 0x167a015c001022d 0x408d402d8002 0xc6000807c805f 0x49201ac001006d)) (q (w 0x406340378002 0x8600080208073 0x1fa01dc0010191 0x4021403d8002) (w 0x600080d48087 0x1ebc13a827d037d 0x8a022c1950d62 0xb7401e8271006e))))) (q (q (q (q (w 0x4123803f0546 0x8406e80350076 0x9c33d403f801e 0x9c33e403f807e) (w 0x9c32d403f807e 0x7c141403f807e 0x3740158247001a 0xd4000c0010076)) (q (w 0xabc1c74049801e 0x1594074837d014a 0x66c0cb80570bd6 0x126024866e8097) (w 0x1f543e580690fed 0xc33b85090d6a 0x1a2434380210f76 0x3c01f80490cba))) (q (q (w 0x50436082e6807f 0x1c01f40498062 0xc8403a81ba800f 0x35c1d4871f09aa) (w 0xf400f800d0086 0x1b401583b9035e 0x2ec01880270092 0x1a2c3498035024e)) (q (w 0x94007803f000e 0xec0798590800f 0xe0018676806b 0x142400383ff0561) (w 0x3c2003c0030cb2 0x3c33086650922 0x5041e1802e807f 0x1e00382bb0062)))) (q (q (q (w 0x80c277837f0c21 0xb60f2802d02ba 0xe0445981350615 0x16a017c429019e) (w 0x1c33740098012 0xc60078670800f 0x10e00380630ced 0xcc0a383d1021d)) (q (w 0x11c00340338d6a 0xa400a874e808f 0x62c113808d001a 0x127c339862d0056) (w 0x7c40ff82d111ea 0xa8c1de81750096 0x168c01980dd008a 0x15e41df88030b4e))) (q (q (w 0x55c00080470042 0x10c2848031000e 0xec06c888a8003 0xc4000849102f2) (w 0x4c0034001801e 0x472000c66d0002 0x1c20a86750286 0x94345400d8002)) (q (w 0x2112000c00d0002 0xdc01182470072 0x74014400d806a 0x20401b400d801a) (w 0x4400f8023108a 0xec0068283007a 0x233c2d9802c801b 0x1244224804100be)))))) (q (q (q (w 0x168c00085090062 0x242b240118b4e 0x168c1a785e1005e 0x15e400884290b52) (w 0x55c0108429077e 0x1c00280030a12 0x4018800d0922 0x9c005803e8007)) (q (w 0x41ca80070006 0x60128675001a 0x62001c0270cd5 0x3434f8491002e) (w 0x1a9400780010006 0x6c33a40018002 0x1280270002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1205 u56 56),Z2390,Z3746⟩,⟨(R u79 Z335 79),(R Z1521 u14 14),Z2639,Z4117⟩,⟨(R u78 Z706 78),(R (R Z1760 u97 97) u100 100),(R u122 (R u121 Z2981 121) 122),(R u78 Z706 78)⟩,⟨Z968,(R u57 Z2080 57),Z3428,Z968⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u79 Z2424 79),Z3824⟩,⟨(R u1 Z415 1),Z1548,Z2770,Z4152⟩,⟨(R u79 Z764 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z764 79)⟩,⟨Z1038,Z2201,Z3519,Z1038⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1375 91),Z2484,Z4026⟩,⟨(R Z484 u14 14),Z1588,Z2826,(R Z484 u14 14)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1960 37),(R u120 Z3292 120),(R u79 (R u78 Z806 78) 79)⟩,⟨(R Z1102 u150 150),(R u37 Z2287 37),Z3602,(R Z1102 u150 150)⟩⟩,⟨⟨Z173,(R u21 Z1449 21),(R (R Z2563 u58 58) u178 178),Z4071⟩,⟨(R u12 Z566 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2911 120),(R u12 Z566 12)⟩,⟨Z903,Z2011,Z3318,Z903⟩,⟨(R u85 Z1157 85),Z2358,Z3651,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1217 120),(R Z2408 u15 15),Z3756⟩,⟨Z353,(R u78 Z1529 78),Z2647,Z4125⟩,⟨(R u78 Z718 78),Z1785,(R u57 Z3106 57),(R u78 Z718 78)⟩,⟨(R u91 Z980 91),Z2135,Z3488,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R u79 Z2428 79),Z3868⟩,⟨(R u65 Z434 65),(R (R Z1574 u15 15) u27 27),(R (R Z2777 u53 53) u56 56),(R u65 Z434 65)⟩,⟨(R u79 Z771 79),(R u37 Z1908 37),Z3225,(R u79 Z771 79)⟩,⟨(R u21 Z1050 21),(R (R Z2220 u105 105) u123 123),Z3525,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u57 Z2490 57),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u78 Z503 78),(R u91 (R u79 Z1596 79) 91),(R u120 Z2837 120),(R u78 Z503 78)⟩,⟨(R u79 Z813 79),(R u37 Z1971 37),(R u120 Z3298 120),(R u79 Z813 79)⟩,⟨(R u85 Z1108 85),(R (R Z2325 u105 105) u125 125),Z3610,(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1475 85),Z2594,Z4078⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1654,(R u57 Z2926 57),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z920,(R u120 Z2045 120),Z3323,Z920⟩,⟨(R u85 Z1167 85),Z2366,Z3666,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1221 120),Z2413,Z3811⟩,⟨Z395,Z1537,Z2662,Z4134⟩,⟨(R u78 Z722 78),(R (R Z1813 u97 97) u100 100),(R u57 Z3118 57),(R u78 Z722 78)⟩,⟨Z990,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495,Z990⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z3908⟩,⟨Z459,(R (R Z1579 u15 15) u27 27),(R u120 Z2793 120),Z459⟩,⟨(R u79 Z775 79),(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2261,Z3550,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R u91 Z1424 91),Z2544,Z4042⟩,⟨(R u12 Z521 12),Z1608,(R u120 Z2842 120),(R u12 Z521 12)⟩,⟨Z823,(R u101 Z1985 101),(R u120 Z3304 120),Z823⟩,⟨(R u21 Z1130 21),Z2335,Z3632,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1500,Z2610,(R (R Z4106 u36 36) u100 100)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1658,(R u122 (R u121 Z2973 121) 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z926,Z2052,Z3328,Z926⟩,⟨Z1182,(R u78 Z2373 78),Z3691,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1225,(R u79 Z2417 79),Z3818⟩,⟨Z404,(R u78 Z1542 78),(R u120 Z2686 120),Z4141⟩,⟨(R u79 Z756 79),(R u37 Z1879 37),Z3168,(R u79 Z756 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3503,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z101 1),(R u122 Z1327 122),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u12 Z473 12),(R u91 Z1584 91),Z2806,(R u12 Z473 12)⟩,⟨(R u12 Z796 12),(R u101 Z1941 101),(R (R Z3259 u123 123) u125 125),(R u12 Z796 12)⟩,⟨(R u21 Z1080 21),(R (R Z2275 u76 76) u100 100),Z3560,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1431,Z2553,(R (R Z4067 u36 36) u100 100)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1627 u28 28) u160 160),(R u120 Z2907 120),(R u91 (R u79 Z555 79) 91)⟩,⟨Z897,(R u101 Z1997 101),(R u120 Z3308 120),Z897⟩,⟨(R u21 Z1142 21),Z2346,Z3641,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1511,(R (R Z2618 u59 59) u179 179),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u78 Z651 78),(R (R Z1734 u33 33) u36 36),(R u122 (R u121 Z2977 121) 122),(R u78 Z651 78)⟩,⟨Z946,(R u57 Z2067 57),Z3412,Z946⟩,⟨Z1193,Z2383,Z3701,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1206 u56 56),Z2394,Z3747⟩,⟨(R u79 Z343 79),(R Z1524 u14 14),(R (R Z2641 u113 113) u123 123),Z4121⟩,⟨(R u78 Z714 78),(R (R Z1762 u97 97) u100 100),(R u122 (R u121 Z2982 121) 122),(R u78 Z714 78)⟩,⟨(R u91 Z970 91),(R Z2086 u33 33),Z3441,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2425,Z3825⟩,⟨(R u1 Z417 1),Z1553,Z2771,Z4153⟩,⟨(R u79 Z767 79),Z1905,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z767 79)⟩,⟨Z1041,Z2205,Z3521,Z1041⟩⟩,⟨⟨(R u65 Z117 65),(R u91 (R Z1388 u89 89) 91),Z2485,Z4032⟩,⟨(R u78 Z491 78),(R u79 Z1589 79),(R (R Z2827 u53 53) u56 56),(R u78 Z491 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1961 37),Z3293,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1103 85),(R u37 Z2290 37),Z3603,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u21 Z1452 21),(R (R Z2565 u58 58) u178 178),Z4072⟩,⟨(R u12 Z567 12),Z1635,(R u57 Z2923 57),(R u12 Z567 12)⟩,⟨(R Z904 u17 17),Z2020,Z3319,(R Z904 u17 17)⟩,⟨(R u85 Z1158 85),(R u78 Z2359 78),Z3661,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1218 120),Z2409,Z3757⟩,⟨(R Z375 u136 136),Z1530,Z2649,Z4130⟩,⟨(R u78 Z719 78),(R (R Z1788 u33 33) u36 36),(R u57 Z3111 57),(R u78 Z719 78)⟩,⟨(R u91 Z982 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3489,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1294,Z2429,Z3901⟩,⟨(R u65 Z437 65),(R Z1575 u27 27),(R u120 Z2790 120),(R u65 Z437 65)⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),Z3227,(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2222 u105 105) u123 123),Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4039⟩,⟨(R Z509 u76 76),(R u91 Z1597 91),(R u120 Z2838 120),(R Z509 u76 76)⟩,⟨(R u78 Z817 78),(R u37 Z1972 37),(R u120 Z3299 120),(R u78 Z817 78)⟩,⟨(R u85 Z1111 85),Z2329,Z3611,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1481 85),Z2600,(R (R Z4103 u36 36) u100 100)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1655,(R u57 Z2927 57),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z922,Z2046,Z3325,Z922⟩,⟨(R u85 Z1168 85),(R u78 Z2368 78),Z3668,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,Z2414,Z3813⟩,⟨Z400,(R u78 Z1538 78),(R u120 Z2674 120),Z4138⟩,⟨(R u78 Z723 78),(R (R Z1814 u97 97) u100 100),Z3158,(R u78 Z723 78)⟩,⟨Z992,(R Z2165 u105 105),Z3496,Z992⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u12 Z462 12),(R u91 Z1580 91),(R u120 Z2794 120),(R u12 Z462 12)⟩,⟨Z777,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z777⟩,⟨Z1076,(R (R Z2271 u76 76) u100 100),Z3553,Z1076⟩⟩,⟨⟨Z141,(R u91 Z1425 91),Z2547,Z4043⟩,⟨(R (R Z538 u15 15) u27 27),Z1609,Z2852,(R (R Z538 u15 15) u27 27)⟩,⟨Z883,(R u101 Z1986 101),(R u120 Z3305 120),Z883⟩,⟨(R u21 Z1131 21),Z2340,Z3635,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1501,Z2613,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1712,(R u122 (R u121 Z2974 121) 122),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z932 u81 81),(R u120 Z2053 120),Z3351,(R Z932 u81 81)⟩,⟨Z1187,(R u78 Z2375 78),Z3692,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1226 120),(R u79 Z2418 79),Z3820⟩,⟨Z405,(R u78 Z1543 78),(R u120 Z2691 120),Z4145⟩,⟨(R u79 Z757 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3178,(R u79 Z757 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1335 u89 89),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4023⟩,⟨(R u12 Z474 12),(R u91 (R u79 Z1585 79) 91),Z2823,(R u12 Z474 12)⟩,⟨Z797,Z1957,(R (R Z3260 u123 123) u125 125),Z797⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z3561,(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1438,Z2557,Z4068⟩,⟨(R u79 Z556 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2908 120),(R u79 Z556 79)⟩,⟨Z898,(R u101 Z1998 101),(R u120 Z3310 120),Z898⟩,⟨(R u21 Z1144 21),(R Z2351 u14 14),Z3644,(R u21 Z1144 21)⟩⟩,⟨⟨Z332,Z1513,(R (R Z2619 u59 59) u179 179),Z4114⟩,⟨(R u79 Z660 79),(R (R Z1735 u33 33) u36 36),(R u122 (R u121 Z2978 121) 122),(R u79 Z660 79)⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2070 57),Z3415,(R (R Z957 u17 17) u27 27)⟩,⟨Z1194,Z2385,Z3703,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1213,Z2399,Z3749⟩,⟨(R u79 Z346 79),(R Z1525 u14 14),(R (R Z2642 u113 113) u123 123),Z4123⟩,⟨(R u78 Z716 78),Z1765,Z3052,(R u78 Z716 78)⟩,⟨(R u91 Z971 91),Z2117,Z3449,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1254 57),(R u79 Z2426 79),Z3854⟩,⟨(R u1 Z420 1),Z1557,(R (R Z2774 u53 53) u56 56),Z4166⟩,⟨(R u79 Z769 79),(R u37 Z1906 37),(R Z3208 u125 125),(R u79 Z769 79)⟩,⟨(R u21 Z1044 21),(R (R Z2217 u105 105) u123 123),Z3522,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2486,Z4033⟩,⟨(R u78 Z492 78),(R u91 (R u79 Z1591 79) 91),(R (R Z2829 u53 53) u56 56),(R u78 Z492 78)⟩,⟨(R u79 Z811 79),(R u37 Z1969 37),Z3294,(R u79 Z811 79)⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3608,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1458 21),(R (R Z2567 u58 58) u178 178),Z4076⟩,⟨(R u12 Z570 12),Z1643,(R u57 Z2924 57),(R u12 Z570 12)⟩,⟨(R Z906 u17 17),Z2026,Z3321,(R Z906 u17 17)⟩,⟨(R u85 Z1159 85),(R u78 Z2362 78),Z3663,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1219,Z2411,Z3773⟩,⟨Z391,(R u78 Z1532 78),Z2651,Z4132⟩,⟨(R u78 Z720 78),Z1808,(R u57 Z3112 57),(R u78 Z720 78)⟩,⟨(R Z985 u81 81),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3491,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1296,Z2435,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u65 Z443 65),(R (R Z1576 u15 15) u27 27),(R u120 Z2791 120),(R u65 Z443 65)⟩,⟨(R u79 Z773 79),(R u37 Z1911 37),Z3231,(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),Z2250,Z3546,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1421 91),Z2541,Z4040⟩,⟨Z512,(R u91 (R u79 Z1598 79) 91),(R u120 Z2840 120),Z512⟩,⟨(R u78 Z818 78),(R u37 Z1974 37),Z3300,(R u78 Z818 78)⟩,⟨Z1128,Z2330,Z3612,Z1128⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1487 85),Z2606,(R (R Z4104 u36 36) u100 100)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1656,(R u57 Z2928 57),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z923,(R u120 Z2047 120),Z3326,Z923⟩,⟨(R u85 Z1170 85),(R u78 Z2370 78),Z3670,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1223 120),(R u79 Z2415 79),Z3816⟩,⟨Z401,(R u78 Z1540 78),(R u120 Z2678 120),Z4139⟩,⟨(R u79 Z751 79),(R u37 Z1873 37),Z3166,(R u79 Z751 79)⟩,⟨Z1001,Z2170,Z3500,Z1001⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3915⟩,⟨(R u12 Z463 12),(R u79 Z1582 79),(R u120 Z2795 120),(R u12 Z463 12)⟩,⟨(R u12 Z794 12),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u12 Z794 12)⟩,⟨(R u21 Z1077 21),(R (R Z2273 u76 76) u100 100),Z3555,(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1427 91),Z2548,Z4048⟩,⟨(R u91 (R u79 Z550 79) 91),Z1614,(R u120 Z2896 120),(R u91 (R u79 Z550 79) 91)⟩,⟨Z894,(R u101 Z1995 101),Z3306,Z894⟩,⟨(R u21 Z1133 21),Z2341,Z3637,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1504,(R (R Z2615 u59 59) u179 179),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1729,(R u122 (R u121 Z2975 121) 122),(R u79 (R u78 Z647 78) 79)⟩,⟨Z936,(R u120 Z2057 120),Z3359,Z936⟩,⟨Z1188,Z2376,Z3694,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1227 120),Z2420,Z3821⟩,⟨(R u1 Z408 1),(R u78 Z1545 78),(R Z2697 u100 100),Z4146⟩,⟨(R u79 Z761 79),(R u101 Z1889 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z761 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),Z2482,Z4024⟩,⟨(R u12 Z475 12),(R u91 Z1586 91),Z2824,(R u12 Z475 12)⟩,⟨(R (R Z801 u14 14) u15 15),Z1958,(R Z3261 u125 125),(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),(R u37 Z2281 37),Z3598,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1446 u76 76),Z2560,Z4069⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2909 120),(R u91 (R u79 Z557 79) 91)⟩,⟨Z899,(R u101 Z1999 101),Z3313,Z899⟩,⟨(R Z1154 u151 151),(R Z2353 u14 14),Z3645,(R Z1154 u151 151)⟩⟩,⟨⟨Z333,Z1515,Z2627,Z4115⟩,⟨(R u78 Z702 78),Z1755,(R u122 (R u121 Z2979 121) 122),(R u78 Z702 78)⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2074 57),Z3417,(R (R Z962 u17 17) u27 27)⟩,⟨Z1196,Z2387,Z3742,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1216,(R Z2406 u15 15),Z3752⟩,⟨(R Z349 u69 69),Z1527,(R (R Z2644 u113 113) u123 123),Z4124⟩,⟨(R u78 Z717 78),Z1782,(R Z3103 u123 123),(R u78 Z717 78)⟩,⟨(R u91 Z979 91),Z2124,Z3475,(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1256 u17 17) u27 27),(R u79 Z2427 79),Z3866⟩,⟨(R u1 Z421 1),Z1562,(R (R Z2776 u53 53) u56 56),Z4167⟩,⟨(R u79 Z770 79),(R u37 Z1907 37),Z3211,(R u79 Z770 79)⟩,⟨(R u21 Z1046 21),(R (R Z2219 u105 105) u123 123),Z3524,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2487,Z4035⟩,⟨(R u78 Z502 78),(R u91 Z1592 91),(R (R Z2830 u53 53) u56 56),(R u78 Z502 78)⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),(R u120 Z3295 120),(R u79 Z812 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2317 101),Z3609,(R u85 Z1106 85)⟩⟩,⟨⟨Z247,(R Z1470 u157 157),(R Z2590 u113 113),Z4077⟩,⟨(R u12 Z576 12),Z1653,(R u57 Z2925 57),(R u12 Z576 12)⟩,⟨(R Z908 u17 17),(R (R Z2034 u36 36) u56 56),Z3322,(R Z908 u17 17)⟩,⟨(R u85 Z1166 85),(R u78 Z2365 78),Z3665,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R u79 Z2412 79),Z3810⟩,⟨Z392,(R u78 Z1536 78),Z2656,Z4133⟩,⟨(R u78 Z721 78),Z1809,(R u57 Z3117 57),(R u78 Z721 78)⟩,⟨Z989,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3493,Z989⟩⟩,⟨⟨Z88,Z1305,Z2437,Z3907⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1578 u15 15) u27 27),(R u120 Z2792 120),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z774 79),(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z774 79)⟩,⟨(R u85 Z1062 85),Z2255,Z3548,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1422 91),Z2542,Z4041⟩,⟨(R u12 Z516 12),Z1606,(R u120 Z2841 120),(R u12 Z516 12)⟩,⟨(R u78 Z819 78),(R Z1983 u167 167),(R u120 Z3301 120),(R u78 Z819 78)⟩,⟨Z1129,Z2332,Z3613,Z1129⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1496 u89 89) u125 125),Z2607,(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1657,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z925,(R u120 Z2051 120),Z3327,Z925⟩,⟨Z1180,(R u78 Z2371 78),Z3689,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z1224 120),Z2416,Z3817⟩,⟨Z403,Z1541,(R u120 Z2680 120),Z4140⟩,⟨(R u79 Z754 79),(R u37 Z1875 37),Z3167,(R u79 Z754 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2188,Z3501,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4019⟩,⟨Z469,Z1583,(R Z2804 u117 117),Z469⟩,⟨(R u12 Z795 12),(R u101 Z1940 101),(R (R Z3258 u123 123) u125 125),(R u12 Z795 12)⟩,⟨(R u21 Z1078 21),(R (R Z2274 u76 76) u100 100),Z3557,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1429 91),Z2551,Z4049⟩,⟨(R u79 Z551 79),Z1620,(R u120 Z2906 120),(R u79 Z551 79)⟩,⟨Z896,(R u101 Z1996 101),(R u120 Z3307 120),Z896⟩,⟨(R u21 Z1140 21),Z2343,Z3639,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1507,(R (R Z2616 u59 59) u179 179),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1732,(R u122 (R u121 Z2976 121) 122),(R u79 (R u78 Z648 78) 79)⟩,⟨Z943,(R Z2059 u100 100),Z3376,Z943⟩,⟨Z1190,Z2382,Z3697,Z1190⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u120 Z1228 120),(R u79 Z2421 79),Z3823⟩,⟨(R u1 Z414 1),(R u78 Z1546 78),Z2753,Z4147⟩,⟨(R u79 Z763 79),(R u101 Z1895 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z763 79)⟩,⟨Z1037,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517,Z1037⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1373 91),Z2483,Z4025⟩,⟨Z479,(R u79 Z1587 79),Z2825,Z479⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1959 37),(R (R Z3263 u123 123) u125 125),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1085 21),(R u37 Z2284 37),Z3601,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1447,(R (R Z2562 u58 58) u178 178),Z4070⟩,⟨(R u91 Z558 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2910 120),(R u91 Z558 91)⟩,⟨Z901,Z2009,Z3317,Z901⟩,⟨(R u85 Z1156 85),Z2356,Z3649,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1518,Z2630,Z4116⟩,⟨(R u78 Z705 78),Z1756,(R u122 (R u121 Z2980 121) 122),(R u78 Z705 78)⟩,⟨(R u91 Z967 91),(R u57 Z2076 57),Z3427,(R u91 Z967 91)⟩,⟨Z1199,Z2388,Z3743,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
