import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 12685025453) (lf 7315529805) (lf 17248936173)) (node (node (lf 9731956871) (lf 1925315) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 414377900465750036) (lf 2089211)) (node (lf 1269787) (lf 69823216672815) (lf 69825498701911) (lf 3293463)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 131407143526567) (lf 3211631))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 5302181903) (lf 1007667)) (node (node (lf 3422724115) (lf 125358553464916) (lf 3422724115) (lf 3422724115)) (lf 105015642742935) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 270233571573268492) (lf 17114325175) (lf 140202699612375) (lf 3162411)) (node (lf 127004935774343) (lf 127008023044231) (lf 128108608659625) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 15436529718) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 53331750363153) (lf 2056371)) (node (node (lf 10182981059645083369476) (lf 15772418144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4228341811) (lf 136904298930389) (lf 17249067233)) (node (lf 1297089473536073744) (lf 12953559201) (lf 53332488618016) (lf 3326271)) (node (lf 468400752277372936) (lf 114912455614661) (lf 909419) (lf 12214255651))) (node (node (node (lf 40134925950983) (lf 139650862661696) (lf 40134925950983) (lf 40134925950983)) (lf 3557187603) (lf 5839167571) (lf 16712130775)) (node (node (lf 1237127) (lf 139654620758136) (lf 1237127) (lf 1237127)) (lf 4362575917) (lf 4501428942933745877018) (lf 3252619)) (node (lf 1368227) (lf 55531042054213) (lf 59930162274341) (lf 3342667)) (node (lf 1532079) (lf 745539) (lf 15906480301) (lf 15301640227)))) (node (node (node (node (lf 548871) (lf 125355600674856) (lf 548871) (lf 548871)) (lf 11611185293) (lf 7315628109) (lf 17248919785)) (node (node (lf 13892706439) (lf 17047249022) (lf 13892706439) (lf 13892706439)) (lf 103915996881045) (lf 1098997070630109332) (lf 17114816699)) (node (lf 119859250946194) (lf 12953575611) (lf 12913153249393756520526) (lf 3211553)) (node (lf 125906229436549) (lf 47834058006599) (lf 8781695141208057757862) (lf 3342703))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 16040730831) (lf 67076786634802)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 1499305) (lf 9076798001593970114710) (lf 572024230268092478)) (node (lf 14966841505) (lf 35738356260913) (lf 14967038159) (lf 3309867)) (node (lf 6715398561535624495238) (lf 1646665) (lf 136904835915977) (lf 116557896908816))) (node (node (node (lf 9597689991) (lf 139650191573046) (lf 9597689991) (lf 9597689991)) (lf 12953460911) (lf 14027448521) (lf 9224480056518695862450)) (node (node (lf 12147925125) (lf 15301697636) (lf 12147925125) (lf 12147925125)) (lf 12819341499) (lf 16711885013) (lf 17249018081)) (node (lf 12953329809) (lf 1597507) (lf 1153045214564909216) (lf 3293509)) (node (lf 128104984289447) (lf 8560262142083443769540) (lf 1958123) (lf 548899))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 12282405043) (lf 5839151123) (lf 17114783927)) (node (lf 14429905047) (lf 12685107381) (lf 1126021967331868826) (lf 3326211)) (node (lf 29140078370853) (lf 55531042021381) (lf 486444291670442020) (lf 3342673)) (node (lf 1053944579064430754) (lf 1679555) (lf 69826438094895) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 114908697059465) (lf 125357748158536) (lf 114908697059465) (lf 114908697059465)) (lf 34638307680279) (lf 1761367) (lf 140754267570412)) (node (lf 6241624091) (lf 12953575599) (lf 140202833862875) (lf 3227941)) (node (lf 1368103) (lf 12027664488512300269574) (lf 1908841) (lf 3195259))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 13893165199) (lf 2007251)) (node (node (lf 1220629) (lf 15436791894) (lf 1220629) (lf 1220629)) (lf 2039989) (lf 14564384981) (lf 9445881521099197104318)) (node (lf 999903581619568782) (lf 292768064666468384) (lf 1843297) (lf 3244337)) (node (lf 22542605918217) (lf 57729796874311) (lf 15638241449) (lf 15436218384))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 14027432137) (lf 2007269)) (node (node (lf 954862087049461892) (lf 1884267) (lf 954862087049461892) (lf 954862087049461892)) (lf 12550824091) (lf 9150593986187843240136) (lf 17249018081)) (node (lf 15100813457) (lf 811075) (lf 1859683) (lf 3227975)) (node (lf 876589) (lf 8560262142083443769480) (lf 1639370194860933196) (lf 13422362659))) (node (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (lf 12550824083) (lf 14698602707) (lf 2039929)) (node (lf 14429905047) (lf 864795044787683500) (lf 53332555767885) (lf 3293453)) (node (lf 55528088969221) (lf 125907840344261) (lf 9003074085041039229092) (lf 3162467)) (node (lf 3288702989) (lf 1794255) (lf 16040911023) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6376005711) (lf 1153052362061512880)) (node (node (lf 7674638256168252850312) (lf 136352864600136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34088551858198) (lf 47834259308566) (lf 137455329968316)) (node (lf 6241624097) (lf 140200551866551) (lf 15101321431) (lf 3211559)) (node (lf 10846892702916925472774) (lf 118210990497927) (lf 66527500509225) (lf 3342715))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 35737416605737) (lf 53331750412361) (lf 2023635)) (node (node (lf 3556941829) (lf 139652339056726) (lf 3556941829) (lf 3556941829)) (lf 1116998272919437480) (lf 136903762043081) (lf 2105599)) (node (lf 4362346513) (lf 35738289045536) (lf 53332622934096) (lf 3309885)) (node (lf 26940786647049) (lf 360328107062231048) (lf 15638012073) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 15436611648) (lf 13356032135) (lf 13356032135)) (lf 7084346957107568115856) (lf 15101206729) (lf 16443547829)) (node (node (lf 1252030384766599174) (lf 16643981419) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 4362575931) (lf 8255152219) (lf 3187075)) (node (lf 319523) (lf 1859779) (lf 1876069) (lf 3195211)) (node (lf 1433773) (lf 745549) (lf 15906676941) (lf 14362001443))) (node (node (node (lf 9887797121270329483268) (lf 1884355) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 51132995510293) (lf 8523833435)) (node (lf 1319061) (lf 35738356211759) (lf 1826911) (lf 3162391)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 9003074085041038983332) (lf 3178861)) (node (lf 7315234853) (lf 1053962173398220994) (lf 140203773452495) (lf 100066832859176))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 11879686285) (lf 6241755205) (lf 16040960209)) (node (node (lf 11745239183) (lf 16643981379) (lf 11745239183) (lf 11745239183)) (lf 12685058213) (lf 50583239688212) (lf 2056411)) (node (lf 1270064576834265106) (lf 11732417495893935570990) (lf 69825498701903) (lf 3326231)) (node (lf 125906229469349) (lf 8412670170696942895236) (lf 131407143297191) (lf 3244399))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 7449862223) (lf 811091)) (node (node (lf 3422740499) (lf 15436775508) (lf 3422740499) (lf 3422740499)) (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 414348759649124364) (lf 17114325167) (lf 14967070935) (lf 3195179)) (node (lf 127005875364007) (lf 7896134315035445444742) (lf 16712016103) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 12147925139) (lf 136354475212896) (lf 12147925139) (lf 12147925139)) (lf 8254906427) (lf 15101272277) (lf 17249067201)) (node (lf 1319057) (lf 17248559281) (lf 123710025179345) (lf 3350935)) (node (lf 468400752277356552) (lf 119310502125765) (lf 876643) (lf 12215148598))) (node (node (node (lf 40134925950981) (lf 13422362691) (lf 40134925950981) (lf 40134925950981)) (lf 3959873587) (lf 6107603027) (lf 16712130743)) (node (lf 1499287) (lf 4094074925) (lf 14967070875) (lf 3260675)) (node (lf 1466531) (lf 46734143692805) (lf 486445941139456068) (lf 3178833)) (node (lf 1925295) (lf 876635) (lf 15906676941) (lf 15302156388)))) (node (node (node (node (lf 548883) (lf 15436415016) (lf 548883) (lf 548883)) (lf 15906218149) (lf 14027432133) (lf 15906709713)) (node (node (lf 927837190414786694) (lf 116561655005256) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857884217955877012) (lf 9002984002601856041108) (lf 16846119099)) (node (lf 2214813717) (lf 140200686117051) (lf 12913288357932669026382) (lf 3244321)) (node (lf 6641602578041397330052) (lf 43435608825863) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 14027448463) (lf 2023669)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 2039991) (lf 123709622509781) (lf 9445881521099734106334)) (node (lf 855771900466610318) (lf 35738356260897) (lf 17114587351) (lf 3326251)) (node (lf 8486322024707295297670) (lf 44535120453701) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 15101206735) (lf 2040053)) (node (node (lf 14295408773) (lf 15772450916) (lf 14295408773) (lf 14295408773)) (lf 12685107355) (lf 15101272265) (lf 2105569)) (node (lf 15100813457) (lf 565315) (lf 1153045214564843680) (lf 3342661)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 1925347) (lf 1597475))) (node (node (node (lf 13490004103) (lf 14362001475) (lf 13490004103) (lf 13490004103)) (lf 12148170899) (lf 14430150867) (lf 16577781975)) (node (lf 14429642899) (lf 12953559221) (lf 53332555817045) (lf 3350935)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 3211615)) (node (lf 1417261) (lf 1794253) (lf 1648378493627121710) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 15906480269) (lf 1153052362330144944)) (node (node (lf 6493974569610265067656) (lf 15436677192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 52232641372183) (lf 1153058959936815292)) (node (lf 4093911061) (lf 140200686117039) (lf 15101321435) (lf 3309861)) (node (lf 30239724216359) (lf 118211393167559) (lf 66527500738633) (lf 3219847))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 16040845519) (lf 2007219)) (node (node (lf 3556941843) (lf 14362173526) (lf 3556941843) (lf 3556941843)) (lf 1581225) (lf 123709622509769) (lf 9445881518900173848766)) (node (lf 999903581619536014) (lf 35738289143856) (lf 53332690051153) (lf 3326257)) (node (lf 57727112241189) (lf 44535120453641) (lf 128108474212521) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 12953460905) (lf 15101206733) (lf 2007253)) (node (node (lf 1237015) (lf 1925350) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 1794139) (lf 17249018049)) (node (lf 15101075617) (lf 1614019) (lf 13060772240729089523746) (lf 3293511)) (node (lf 483375) (lf 8560262142083443753096) (lf 1639370194860933164) (lf 13423108168))) (node (node (node (lf 11342585993) (lf 15301640259) (lf 11342585993) (lf 11342585993)) (lf 6863008549520194945170) (lf 14430134419) (lf 16712130777)) (node (lf 118209782145159) (lf 1564735) (lf 6510321749) (lf 3211535)) (node (lf 29140078338053) (lf 125908377215173) (lf 8707908163813707907236) (lf 3195235)) (node (lf 7315267629) (lf 1925327) (lf 17114718415) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 7449747535) (lf 1153051262549885104)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239925518358) (lf 51682885550102) (lf 140753864851644)) (node (lf 6241296397) (lf 17114325179) (lf 140202833862863) (lf 3227943)) (node (lf 10846928735012479320070) (lf 127007083520135) (lf 15638257893) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 26941055115281) (lf 53331750412305) (lf 2023603)) (node (node (lf 5704425477) (lf 125359358771296) (lf 5704425477) (lf 5704425477)) (lf 1531963) (lf 14564384969) (lf 17249067233)) (node (lf 6509830161) (lf 35738154827808) (lf 436900847076114464) (lf 3162431)) (node (lf 57727649128485) (lf 468414498119122952) (lf 9150634525732254580904) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14027399313) (lf 16443416757)) (node (node (lf 1252047976952643590) (lf 16644923512) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4094124085) (lf 6376087635) (lf 3195139)) (node (lf 417827) (lf 1613893) (lf 59930162520101) (lf 3244363)) (node (lf 1532077) (lf 647235) (lf 15906676909) (lf 14362632278))) (node (node (node (lf 112711552868493) (lf 876611) (lf 112711552868493) (lf 112711552868493)) (lf 32988906012708) (lf 50583239802948) (lf 8523833403)) (node (lf 1220745) (lf 69823350956087) (lf 53332690034775) (lf 3211543)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 135805726957799) (lf 3244397)) (node (lf 7315365933) (lf 1679437) (lf 140203773452463) (lf 105564391079976))))) (node (node (node (node (node (lf 548869) (lf 117659019165736) (lf 548869) (lf 548869)) (lf 15906250925) (lf 7315497029) (lf 16040960177)) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 1098997070630109380) (lf 2056379)) (node (lf 14698111123) (lf 11732696719620923932718) (lf 69825364451415) (lf 3244315)) (node (lf 125905424130181) (lf 8412670172895966150788) (lf 9076870068535266394310) (lf 3285391))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 14027448519) (lf 811059)) (node (node (lf 3025491222364862709779) (lf 14227955796) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1499317) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 414364153214615564) (lf 9371810785588751548590) (lf 17114587355) (lf 3244331)) (node (lf 127005338427527) (lf 8486430125394151096454) (lf 15638257865) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 14295408787) (lf 139653010145376) (lf 14295408787) (lf 14295408787)) (lf 8254873627) (lf 136903762026697) (lf 141304358772929)) (node (lf 1581217) (lf 17248559265) (lf 1153045214564909264) (lf 3178821)) (node (lf 11342766245) (lf 128106595147973) (lf 1007723) (lf 12885426211))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 3691405331) (lf 5704933395) (lf 17114783975)) (node (lf 1761431) (lf 11658630518499585720364) (lf 14698569883) (lf 3293443)) (node (lf 1859747) (lf 55530236715013) (lf 486445941139456036) (lf 3211601)) (node (lf 1532067) (lf 12175328519692063703106) (lf 15906676909) (lf 1884195)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 15906513101) (lf 17248919729)) (node (node (lf 2951695233922430500872) (lf 117661166649416) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1499191) (lf 1098995421161226388) (lf 16846266557)) (node (lf 4093911067) (lf 12953575607) (lf 12913288357382577635406) (lf 3178789)) (node (lf 8412490009117514285188) (lf 47833655336967) (lf 9076870068535266164902) (lf 3162491))) (node (node (node (lf 2508919334607006007301) (lf 136351522422836) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040452239) (lf 14966972615) (lf 2056437)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 1581237) (lf 119311441764553) (lf 9445881521099734106302)) (node (lf 999887088542466190) (lf 35738356162593) (lf 17114587343) (lf 3178801)) (node (lf 1384489) (lf 57729259987013) (lf 16712016101) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 14027448465) (lf 16712114405)) (node (node (lf 14295670933) (lf 136354743648356) (lf 14295670933) (lf 14295670933)) (lf 16845873339) (lf 16711950553) (lf 2105537)) (node (lf 15101075617) (lf 581699) (lf 9445746397715736690848) (lf 3162439)) (node (lf 385069) (lf 8560226109437932765320) (lf 2056427) (lf 1335363))) (node (node (node (lf 110510650499205) (lf 14362894422) (lf 110510650499205) (lf 110510650499205)) (lf 12550856883) (lf 14698586323) (lf 16577781943)) (node (lf 118209782145171) (lf 12953559213) (lf 6510321755) (lf 3178761)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 130307497435301) (lf 3293535)) (node (lf 3288703013) (lf 1925325) (lf 17114718439) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 100067638165556) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 1695823) (lf 1071986469257216176)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 51682885648454) (lf 140754267570364)) (node (lf 6241394709) (lf 17114341567) (lf 123710025162959) (lf 3326245)) (node (lf 25841275035655) (lf 127007486189767) (lf 66527500738601) (lf 3277179))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 16040714383) (lf 2056439)) (node (node (lf 5704425491) (lf 15772336214) (lf 5704425491) (lf 5704425491)) (lf 2040001) (lf 136904298930391) (lf 9408965512754617893054)) (node (lf 999903581216882830) (lf 35738289143840) (lf 53332690051105) (lf 3227955)) (node (lf 26940786663433) (lf 44535120437257) (lf 16712016073) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 11879653521) (lf 123709085556881) (lf 2007221)) (node (node (lf 47832446984211) (lf 16644882552) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 6376104027) (lf 17248821441)) (node (lf 1335331) (lf 1630403) (lf 15504023779) (lf 3342663)) (node (lf 876591) (lf 647245) (lf 1639370194860736556) (lf 14227767331))) (node (node (node (lf 13490069641) (lf 15302418532) (lf 13490069641) (lf 13490069641)) (lf 1482805) (lf 14698569875) (lf 9445854497302812360920)) (node (lf 1237141) (lf 35738356244535) (lf 6510321741) (lf 3244303)) (node (lf 55528894341157) (lf 117111478853765) (lf 9003056068993060733092) (lf 3309923)) (node (lf 4094009381) (lf 1794243) (lf 17114718383) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 109963242962996) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 6375989319) (lf 1007715)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 34088551759894) (lf 122610110881991) (lf 2089087)) (node (lf 6241624085) (lf 12819292335) (lf 15101321423) (lf 3309863)) (node (lf 127005338443943) (lf 127008023109831) (lf 136904835916005) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 53331750395977) (lf 2056419)) (node (node (lf 5704687637) (lf 15436873824) (lf 5704687637) (lf 5704687637)) (lf 4228358203) (lf 16711885015) (lf 17249067201)) (node (lf 6510092321) (lf 12953575613) (lf 53332622934048) (lf 3211583)) (node (lf 468400752277372964) (lf 468418346611163144) (lf 1925227) (lf 12080021539))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 15101206673) (lf 17114800375)) (node (node (lf 1237139) (lf 17046683755) (lf 1237139) (lf 1237139)) (lf 35738221977645) (lf 8255168603) (lf 3219847)) (node (lf 811043) (lf 46734412161093) (lf 55531981545509) (lf 3260747)) (node (lf 1925293) (lf 745551) (lf 1941709) (lf 15033172003))) (node (node (node (lf 112161729912964) (lf 1925187) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012692) (lf 50583239802900) (lf 8255135803)) (node (lf 1777801) (lf 69823350956079) (lf 69825498701915) (lf 3227927)) (node (lf 88255274414894044026257412) (lf 125908377182341) (lf 131407277777095) (lf 3309933)) (node (lf 3984766962290204639244) (lf 5436448837) (lf 131407143362735) (lf 11274838056))))) (node (node (node (node (node (lf 155655) (lf 123156577386536) (lf 155655) (lf 155655)) (lf 12684992677) (lf 5167947789) (lf 17248936145)) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (lf 12148056213) (lf 972894631594852500) (lf 17114816731)) (node (lf 14698373275) (lf 11732696719070832541742) (lf 69825364418639) (lf 3277083)) (node (lf 125906229502117) (lf 1630279) (lf 9076870068535266394278) (lf 3309935))) (node (node (node (lf 2483200005) (lf 15436513332) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 14966989007) (lf 679987)) (node (node (lf 10403094675) (lf 15772319828) (lf 10403094675) (lf 10403094675)) (lf 1581239) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 12819112091) (lf 1581121) (lf 140202699579599) (lf 3260715)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 15638257833) (lf 109960827043856))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 123709085573321) (lf 1728691)) (node (node (lf 117110136283283) (lf 15436906596) (lf 117110136283283) (lf 117110136283283)) (lf 4501284810151336230938) (lf 14564368585) (lf 2105593)) (node (lf 1843361) (lf 9445602264933595480224) (lf 1013431976446263456) (lf 3227973)) (node (lf 11879653543) (lf 119311039013063) (lf 1941739) (lf 12886237248))) (node (node (node (lf 9740205138888510980100) (lf 14227767363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 92484965266054652776169490) (lf 6107619411) (lf 17114783959)) (node (lf 14429642887) (lf 12953559227) (lf 16846119067) (lf 3318163)) (node (lf 1351717) (lf 55531042086981) (lf 468429893160960036) (lf 3293521)) (node (lf 1925307) (lf 1695949) (lf 1957999) (lf 1884323)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 15906480325) (lf 17248886961)) (node (node (lf 2951695242168969052172) (lf 123158724870216) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34638307680295) (lf 1098997070629994644) (lf 17248919741)) (node (lf 6241345557) (lf 140200686117047) (lf 123710025195735) (lf 3195173)) (node (lf 8412526040113556504708) (lf 12027628456416746422278) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 16040714439) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482921) (lf 136903762043093) (lf 9445881521099733975230)) (node (lf 999903581619568790) (lf 35738221944865) (lf 9371954918371161194702) (lf 3211569)) (node (lf 26940786663461) (lf 40136939708425) (lf 15638241481) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (lf 12953460909) (lf 123709085556937) (lf 16712114389)) (node (node (lf 117110136283269) (lf 139653278580836) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 16711885001) (lf 17248821441)) (node (lf 12953329809) (lf 680003) (lf 1153045214162190496) (lf 3211591)) (node (lf 483373) (lf 8560262138234951729288) (lf 1941613) (lf 1597603))) (node (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 12282388627) (lf 14295916691) (lf 16577650871)) (node (lf 14429642887) (lf 12685058221) (lf 6241869909) (lf 3326217)) (node (lf 55528894308389) (lf 117111747322053) (lf 9003074085041039229124) (lf 3318163)) (node (lf 4094042157) (lf 1695939) (lf 16040911055) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 105565196386356) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 5436465223) (lf 1153052362329948336)) (node (node (lf 7674638256168252850316) (lf 15772221512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858214) (lf 51682885648406) (lf 140754267504828)) (node (lf 6241394701) (lf 12819325111) (lf 140202833862871) (lf 3162407)) (node (lf 30239321546759) (lf 127008023060679) (lf 57731139051561) (lf 3309947))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 35737416622097) (lf 1712209) (lf 2023651)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 2039977) (lf 15101272279) (lf 17249067257)) (node (lf 1318945) (lf 292768064666468384) (lf 53332555735073) (lf 3309875)) (node (lf 57727649128487) (lf 468418346611163204) (lf 16712016041) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 12953460881) (lf 14027432081) (lf 16443547861)) (node (node (lf 47832446984199) (lf 17047535742) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026805) (lf 6241869907) (lf 3162371)) (node (lf 303139) (lf 1728707) (lf 8634112179769926238370) (lf 3162443)) (node (lf 10994736881380318609442) (lf 630851) (lf 1941733) (lf 14228414548))) (node (node (node (lf 13490266249) (lf 1884227) (lf 13490266249) (lf 13490266249)) (lf 29140480991253) (lf 1744981) (lf 2056315)) (node (lf 1319063) (lf 69823350956091) (lf 6241820749) (lf 3293461)) (node (lf 55528894275589) (lf 125907571875973) (lf 9003074083391570215076) (lf 3342691)) (node (lf 3020201997) (lf 1925339) (lf 16040714415) (lf 98967321215016)))) (node (node (node (node (lf 872488965) (lf 116560312827956) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 7449731143) (lf 1007699)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 12819292327) (lf 9076798002144061571270) (lf 69827243532351)) (node (lf 6241624077) (lf 140200551833775) (lf 17114603743) (lf 3326247)) (node (lf 127005875314855) (lf 127007486173319) (lf 128108608659657) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 125356540198966) (lf 1543577607) (lf 1543577607)) (lf 35737416572945) (lf 53331750395921) (lf 2056403)) (node (node (lf 46732801122309) (lf 15033262176) (lf 46732801122309) (lf 46732801122309)) (lf 8254890043) (lf 123709622493385) (lf 17249067257)) (node (lf 53330676293649) (lf 12953559217) (lf 53332622835744) (lf 3277119)) (node (lf 468396903785332744) (lf 468418346611146760) (lf 893035) (lf 12080930868))) (node (node (node (lf 22541129293831) (lf 136352327729216) (lf 22541129293831) (lf 22541129293831)) (lf 3959857203) (lf 1728595) (lf 16712130791)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 4362575925) (lf 8255135771) (lf 3227907)) (node (lf 1351843) (lf 55530505183301) (lf 57731139018789) (lf 3293515)) (node (lf 1433763) (lf 876623) (lf 1941677) (lf 15033720928))) (node (node (node (lf 1216014783430647814) (lf 1597547) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 29140413874196) (lf 46734747664404) (lf 13946306040904549089338)) (node (lf 972865490509791368) (lf 69823216705591) (lf 53332690001999) (lf 3277079)) (node (lf 99517413531813) (lf 7822338331541218279556) (lf 128108608413863) (lf 3342701)) (node (lf 11879686309) (lf 6241787981) (lf 9372022478413690945710) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a33fc5c50cfd 0xc4c0f448e388c2 0x187c352430b8616 0xf362d583cc91cb) (w 0x1a5e34d862d0d2d 0x15ce2b9862f0af1 0x75c1808193052d 0x1b84386872502f6)) (q (w 0x3436b86df0db2 0x18ec32285868af3 0x18e431f86aa8d37 0x175c01c838091cf) (w 0x1a0c34884850912 0xa62474c46d0ca6 0x189c24b48eb8c42 0x123c318848691db))) (q (q (w 0x1a4431f8488890f 0x97414c448f8ca6 0x194c340869091df 0x23ce230847c91e3) (w 0x39447ac6670945 0x374070801c91ef 0x128431c84a691f3 0x129e28a83930943)) (q (w 0x23ee06783750915 0x23f642f82b70ff5 0x228247fc5d71049 0x18d434849018bae) (w 0x241615687fa9207 0xc440f44907855e 0x131440f43098612 0x222a484c82d103a)))) (q (q (q (w 0x22a2485c4c9099e 0x242e4858899098e 0x243626784cd111d 0x243446184cb1131) (w 0x1a0435e8694921b 0x24460668488921f 0x23f2489c4610929 0x175c4784915856a)) (q (w 0x21444308857122f 0x204c48b88089233 0x1e4c3ac49179006 0x245415988109237) (w 0x11642a248fd91fa 0x200c2618806922b 0x247e3408694923b 0x24861758655121d))) (q (q (w 0x2042491c64f0ce9 0x3fa492c2af0562 0xc8c0f44927828e 0x223c263889e9253) (w 0x132c261888a9257 0x12ec456492b9256 0x132c446492d911e 0x159a496c92d096e)) (q (w 0x175c2b7492f8c46 0x2142499c3731263 0x15ba49ac84f098e 0xaa441849378b66) (w 0x1fe249dc7fb1273 0x24ee49d82a70566 0xb1626f82c50205 0x128a26fc3970949))))) (q (q (q (q (w 0x187c350493d8a32 0x12124a0c495127f 0x132c42a494386de 0x132c4624945909e) (w 0xadc41649479136 0x1a4a4a4c9250fee 0x196c488494b8d02 0x60c46581e89223)) (q (w 0x12820bfc15f02fe 0xbec352494d8732 0x247e35d891e929f 0x36a4a8c6fb01b1) (w 0x133c41649538df6 0x11642a74955903a 0x256612e827e92af 0x188412f86a1060d))) (q (q (w 0x20b406688a892b7 0x257e2eb869692bb 0x22a2373c6e70e01 0x1fda380c64b0ca6) (w 0x258648388170566 0x22aa4b1c653103d 0x258a4b2c82f019a 0x1dbc3af49638caa)) (q (w 0x259e0eb83e50e52 0xbb42e485f503d1 0xe6400e496985ce 0x25b62fa861292d7) (w 0x1a524b7c6530d29 0x25ce32a897185d6 0x1caa4bac4f30245 0x1292395c1d70dd6)))) (q (q (q (w 0x11ac24449778c62 0x25ee472849492f3 0x23da4bec6250acd 0xabc41048f78a56) (w 0x1e2c37e497f900a 0x260632984888dfb 0x260e3fb82a91029 0x260c15782a50ff1)) (q (w 0xf3c20583d09307 0x1c0e3758702930b 0x22163f888850039 0x261e40682a91085) (w 0x12924c4c5dd0d2d 0x140429f498b8732 0xc6618c81e8931b 0x263e4118153102d))) (q (q (w 0x21424b5c35512d5 0x1a5a4c8c89f02a6 0x118423f49938b9e 0x265e28c84a0932b) (w 0x18424ccc6790d49 0x1a0c274499b8bae 0x267e313847e933b 0x1a42394c72903ad)) (q (w 0x239424b49a18c66 0x1f6c43688f89347 0xb7c13e48f981ca 0x9f24d3c25d134b) (w 0x1d407f49a984ba 0x26b609b833a9357 0xac440f49af8462 0x26ce17d82969363)))))) (q (q (q (q (q (w 0x15d24dac4e30a5d 0x1a2c32449b786e6 0x26e622883d28d17 0x189c13e49bb86de) (w 0x26fe2808494937b 0x1e024e0c6c70ce9 0x17ac4e1c3e51236 0x271e35f8674938b)) (q (w 0x26cc4e4c621129d 0xcea4e6c5011397 0x4fc29f49cf85be 0x274e34086aa93a3) (w 0x1c944eac78b0dbd 0xbbc0f449d7801a 0x27543ad49d985d2 0x25424eac3e5001a))) (q (q (w 0x1b7600686db0dba 0x1d6a4edc25d04f5 0xd8423d49dd8f16 0x278623089be93bf) (w 0xa5a4f1c5e30add 0x1bac37449e584ba 0x2be13580ae8dd3 0x158a135c0b10905)) (q (w 0x7a2375c47b0c46 0x5bc0de49e7840e 0x27ae17d89e493d3 0x13cc4f6c0bd08f9) (w 0x27c61c389be93df 0x159a4f9c621052d 0x1aaa4fac16f0b2e 0xd8442749f78a56)))) (q (q (q (w 0x17841fc49f990ae 0xd5430c8613084a 0x1864102861093f7 0x27f619086ac840b) (w 0x27fe32784af0ce9 0x280610e81c70351 0x1862501c68903d1 0x148c2514a05884a)) (q (w 0x28262cb81be940f 0x32505c4370a81 0x11f236fc6e10dbe 0x19342b746e18c4e) (w 0x283e1b08482941b 0xeea370c6e104fd 0x11c43454a1186c2 0x20741b088249427))) (q (q (w 0x285e3958788942b 0x286641f8361106d 0x7a2505ca0b0c29 0xbcc3514a1b833a) (w 0x275e4eb81d6943b 0x287e0b3835b0ae9 0x75a510c62104f9 0x1d6c1f247258e4a)) (q (w 0x288e2eb85708eb7 0xa2a055c0ab04e5 0x17942b8427384b6 0x289e1ad847e944b) (w 0x11ea514c6210d49 0x1b5c0064a2b89e2 0x13cc23e46d78db2 0x28b627988f28db3))))) (q (q (q (q (w 0x126a517c4f30a79 0xc8435a4a3181a6 0x280a51ac4f91467 0x149435a4a038b9a) (w 0x1a043564a378d0e 0x28060b08a009473 0xe8a51dc4610931 0xbdc50b4a3d898a)) (q (w 0x1a84352821b0bd6 0x28260b78a08942f 0x15d251fc5010935 0x189c24c4a4186fa) (w 0x2916280853c9487 0x121a4e8c44113a1 0x14044094a4786fa 0x9bc3244a49900a))) (q (q (w 0xc6c35a426f88de 0x19d44ff8a3c9497 0x281251ec64f06aa 0x133c15583a31402) (w 0x197c3638675097a 0x160c2bf805906aa 0x2f4516457f8c96 0x28b61b083b68b07)) (q (w 0xa6a526c0730131 0x2f413e4a4f81a6 0x294e23584a294a3 0x1daa52ac23f0675) (w 0x143448dc3e51236 0x292e3448a4a8a1b 0x1262112c2250115 0x50c04c4a5781a6)))) (q (q (q (w 0x293612a8a4c94b3 0xa02491c4c91245 0x14642a34a5b82ce 0x297e1ad848694bb) (w 0x122a530c4250a8d 0x18942b24a6388d6 0x184a533c27f14cb 0x262534c619081a)) (q (w 0x17ec0f44a6b8106 0x3b423984a494db 0xde424240ed8cde 0x29c628f86ae94df) (w 0x153a539c5550b0d 0x285423f4a75889e 0x153253bc3a908c2 0x14542a64a798896))) (q (q (w 0x32c2444a7b8896 0x29fe1ad83ca94fb 0x224a540c35b0acd 0x1540d44a838b32) (w 0x1a4a150c2230542 0x13c2c54a858bae 0x2a26066848a950f 0x1aaa545c63d0d59)) (q (w 0x19ac2c74a8d8bda 0x196c2358a88951f 0x2a4e206854e9523 0x161a374c6e90019) (w 0x19ac2c54a958cca 0xefa54bc5550b36 0xc7c18c4a9980ca 0xc7e1cd83d08633))))))) (q (q (q (q (q (q (w 0x1a6254dc5d70aed 0x280c3564a9d8cee 0x11642d283d0953f 0xbb417381e89543) (w 0x2a962aa85849547 0x280a550c39b1541 0x2a9e35986af0bea 0xdb41f289dd0e8d)) (q (w 0x292c4948aa693bb 0x15da554c6650bda 0x2ab63488aab8c7a 0x280c0f4831b0d5d) (w 0x1ac431a86b2955f 0xcc104818c8d63 0x89602882248067 0xca150c1610541))) (q (q (w 0x17242ff403382be 0xe9e1aa83a68bff 0x155a1d2c3550749 0xd541d1455786b2) (w 0xe161a983848747 0xe021bfc35306fd 0xd4c1c1438186a6 0x129e25984a68707)) (q (w 0x6aa0d4c1610351 0x57c0c641ab82c2 0x62e0af818a831b 0x27fa0c7c15f031d) (w 0xb4405546b38cc2 0xb462588a908157 0x17522e8c5bf0ba1 0x16fc2e945d58b7e)))) (q (q (q (w 0x66e0ac819a8ba7 0x99a0ccc1590331 0xd2c1b6426782b6 0xe461a6839086db) (w 0x5e21c7c34d071d 0xd2c1b5417982ae 0x17ae2e085ea86d7 0x5ea2a9c5c30aa5)) (q (w 0x55c0be417b82ae 0x26de32b89b682fb 0x29024ffc6511449 0x196c5444a258cae) (w 0x2a263288aac9483 0x23a24fdc1dd13f5 0x9744ad48e987ea 0x15e60ab857892b7))) (q (q (w 0x32372c6e50019 0x1b8c00646db8db6 0x1b8e39081d6801b 0x75a390c72303ad) (w 0x1cd413341d78e4e 0x99e39b82668e47 0xf92393c75707c9 0x1d741f247358eb2)) (q (w 0x1d5e3af83e48e6f 0x154a1f2c76107c9 0x1dcc2a947598eee 0x1d7e3ba85528ebb) (w 0x19fa2a9c7710aa5 0x1e6433f47618f2a 0x1dce3c8867e8ee3 0x19fa3bac7970cfd))))) (q (q (q (q (w 0x1e3c39d467f8f1a 0x1be63c786f88e77 0x1d3238bc78f0e2d 0x1e3c371474d8f1e) (w 0x1c9e3c787268dc7 0x19fa2a9c78f0aa5 0x1e4c387467f8f1e 0x1b6e3c986da8e1f)) (q (w 0x1cd2390c7930e41 0x1e4c3ae47358f26 0x1dce3c987728ebb 0x1c6a388c78b0e21) (w 0x1e2c3a3471b8f16 0x1d463c587508e8f 0x32391c78b0e45 0x1e140eb400d8f0a))) (q (q (w 0x1cde3c2873683af 0x1bda378c76f0de1 0x1dbc3a446f78ede 0x1d4e3b787528e93) (w 0x1db23b3c76f0ecd 0x1dbc372476d8ede 0x1d5e3b787568dcb 0x1c523a0c7430e81)) (q (w 0x1d0c38f47158e86 0x1bbe3a186ee8e3f 0x72399c7430e65 0xfbc00e47439102) (w 0xd5e1ab801c87df 0x721a9c3530039 0x21fc00e476f8f96 0xd261a4801c8eef)))) (q (q (q (w 0x721aac3550039 0xfa400e435986b2 0xfd61fa801c87d3 0x723c2c7ff0039) (w 0x219400e478b90ea 0x1e3e434801c8f1b 0x723c8c84d0039 0x21b400e47939112)) (q (w 0x1e5e41a801c8f2b 0x723ccc8790039 0x206c00e47cb90e2 0x763d2801c8fff) (w 0xfe200dc01b07f1 0x441fc47a58f9e 0x5e00b83f88023 0x1d0a1fcc7ed0f49))) (q (q (w 0x5942ab47438fda 0x2ae0b180aa8aaf 0x1dda0aac1550edd 0x1f341a4476f8fd6) (w 0xd660b283588693 0x1d7a3acc15d0eb1 0x5742a9475f82ba 0x1d760ae875c8aa7)) (q (w 0x1e2a3bbc7bb0f09 0x1f4c3c647858fc6 0x1e363eb878e8f17 0x1e4a3c7c7c70f21) (w 0x1f6c3ca47918fea 0x1e563e187968f27 0x1f2a3cbc7e70f31 0x1efc3ff47998fbe)))))) (q (q (q (q (q (w 0x763cd801c8f4b 0x299a1f5c3eb11d1 0x5bc2b5479b82de 0x1f3e4be827a8f97) (w 0x1ac55047ff82de 0x16642ca88909037 0x98412f89d6906b 0xa0413e816d109b)) (q (w 0x16bc1b983d290cb 0x5c00d888490d3 0xf4a436c8db0022 0x21c62d7845906ee) (w 0x21d60cf866d0b15 0x186c342824d05e1 0x19442eb86970d22 0x114c30848798b62))) (q (q (w 0x83434a487f8bb2 0x222605e847e9103 0x23a606280cb0eed 0x16fc0f9840512cd) (w 0x184a4ebc5650ace 0x1b7a533c5a70bda 0x125c24d8469071a 0x233c1b0889a9523)) (q (w 0x226c2c988ce9543 0x20fc2c98836955b 0x22842c9888a9563 0x146c22585449567) (w 0x24442378352956b 0x164c4124ab7890e 0x67c2c34ab9903a 0x123255ec5ed1577)))) (q (q (q (w 0x179c3514abf86b6 0x2b0631e86770b1e 0x2756232846313a9 0x1aba561c99f04f9) (w 0x13f44cc4ac58d02 0x2b1e31f84a49333 0xa62564c4eb07c9 0x2c423f4acb84ca)) (q (w 0x2b3e275847a959b 0x13ac568c4fd0a79 0x2b560cd81bc95a7 0x199c56bc52b1589) (w 0x2b6e3338ac495b3 0xc3618683151091 0x25a56ec6850d29 0xc5456d4adf810a))) (q (q (w 0x2b42570c6bd0a56 0x104403e4ad189da 0x31c067834895c7 0x5c00d878e818f) (w 0x65c14d40cf8022 0x4400b879095cb 0xc541a34ae791be 0x5742b287e095d3)) (q (w 0x3bc4a64aeb82ae 0x2bb60588488929b 0x262a577c4ad0911 0x98c314498b81de) (w 0x2bce29484a095e3 0x221247dc65b11f5 0x1a8a57ac0eb01de 0x11ea57bc213042a))))) (q (q (q (q (w 0x1a9a57cc34f0696 0x1a8a57dc213042a 0x129257ec5c50b82 0x175257fc66f01e2) (w 0x1004580c7270ef2 0x1df2581c5bf03e6 0x16fc5804b058eae 0x2bda583c1f31603)) (q (w 0x27ce109821113e6 0x1a82574c6c315d1 0x1b8c3964b098bd6 0x1d8a586c2431617) (w 0xa5a3b1c4430e4e 0x6bc14b4b0f85fe 0x2c4e0f985d49623 0x1d2a587c263161d))) (q (q (w 0xd2c014836b0dd2 0x11ac25684a2962b 0x2c6635c89d2962f 0xc845624b1b8bda) (w 0x9ca58fc6b9163b 0x170c2b2427382ce 0x2c8e220884e9643 0x1a8a592c6b915b5)) (q (w 0xa72593c67b0bd6 0xa5a594c2130422 0x55c0df4b2b8426 0x169430a4b2d82b2) (w 0x2cc6175828a965f 0xc84333852b0d5d 0x2cce43088310d02 0xc121b5c3fd06d5)))) (q (q (q (w 0x17b430c43058586 0x19544ec828a966b 0x2ce621c875a966f 0x15aa59dc6cd1061) (w 0x212a59ec4030812 0x3c41514b3f8d9a 0x2bbe2358aee9683 0x1a525a1c5df0611)) (q (w 0x2c1a5a2c28b0c82 0x1cac3bf4b078812 0x1a82589c5bf1626 0x1a925a3c5c50b82) (w 0x2d2e17b8b498cf6 0x2d3635c86cd10c1 0x158a5a7c4791629 0x19545a24b518812))) (q (q (w 0x2d4e1cb8584968b 0xcd25aac5ed0b4a 0x1ae456b4b5785aa 0x106c3504ad78cce) (w 0x2d6e281853f16b3 0xd4a590c5bf1641 0x9c0df4b5d8076 0x6c00b878496bf)) (q (w 0x17b435a4b618022 0x11ac25684de96c7 0x2d9e35c869496cb 0x2dae32a8b698d02) (w 0x2db633385ed0b19 0x1a925b7c6cd0d29 0x57c5ae4b7185e6 0x33e42e80ce96bb)))))))) (q (q (q (q (q (q (q (w 0x1baa5b9c1670ad5 0x1e7a5bac3fd0802 0x1e0c2f54b7784ae 0x16fc2e1856296f3) (w 0x2df633d86a296f7 0x252a5bfc1030249 0x19541778b818bbe 0x28762f38a1c9707)) (q (w 0xd525c2c1910545 0x1e242f54b878036 0xd1c5a1861a9713 0x16942f685869687) (w 0x8cc11c87289717 0x2e3e17e8338971b 0x2e462f881a30b0d 0x1e4a5c9c6b91705))) (q (q (w 0x22d400d8011002e 0x12a43218584972b 0x2e5e2d283970bda 0xce25ccc43d0a81) (w 0x18f435a4b9b85f2 0x2e5c2c282a1173b 0xe5c33585ed16da 0x2e0c18c86ae8543)) (q (w 0xcd25b6c6810d72 0x2d2c4b34b9785b2 0x2e86231847a973f 0xa625d1c6850d31) (w 0xc2c55349c99392 0xc2c54f4ba58d86 0x2a7e361824f0492 0xa825d3c7870bd5)))) (q (q (q (w 0x5245a142a18b4a 0x526366825708b6 0x2d0e2d285ed14d1 0x2d0a5d4c1f30ac9) (w 0x2eae36185ed153e 0x162c2c2822703d1 0x1a542ef863d0d0a 0xe5c1e84bad8d2e)) (q (w 0x21b25d8c5a5175f 0x1a4a5d9c44908a2 0x8ac5574bb58d0a 0x2b6e5c18adb13a6) (w 0x27645c1c5df0d25 0xd6c1dd4bb783d2 0x2eee00b8b5c9773 0x161a5dec0110701))) (q (q (w 0x1afc2f686ab0c7a 0x18f42c24bbf8b46 0x17b42bf8bc18d56 0x2efe35f85a3177e) (w 0x1d5a553c323154d 0x2e6a5e1c50309fa 0x13f43ad4b9b8466 0x10e429f4bc58a06)) (q (w 0x2f262f386a6978f 0x2e62567c463159d 0x6c5734b9989e2 0x12bc2444ae791be) (w 0x14ac4434bcb88d6 0x93c12481e8979b 0x12a4321858a849f 0xe4c1cc8b86979f))))) (q (q (q (q (w 0x2f461cb84a0970f 0x2f4e4c28385079d 0x6a24e4c2fb1391 0x89e2c58585044e) (w 0x2f560ac815b1365 0xf222abc5cb0aad 0xf22018c3d10062 0x11cc1ab4385870a)) (q (w 0x2f662ee88f097af 0x2f6e1258083012d 0x2f762fa83230d59 0xf424e3c65d138d) (w 0x2be44334bdf870e 0x2f8e29586b497c3 0xe025f2c71b0331 0x2c2c1204be7881e))) (q (q (w 0xd2c1db88629617 0x148424f4be9869a 0x2d563338b5497d7 0x161a55ec5a71579) (w 0x19742bfc5850afe 0x15f421783a497db 0x2fbe06b81988afb 0x25c04c802f00f9)) (q (w 0x25e09e8a2e805f 0x153203ec07d0135 0x22a5f8c51d088e 0x22e097812d0452) (w 0x28e2114c64f0915 0x13e43524bf38cd2 0x2fde365869097eb 0x2fe632885d70d21)))) (q (q (q (w 0x2a7a305c60b0d21 0xe9254fc6650bda 0x39449e4bfb809e 0x134543493d896e) (w 0x2ff62e78562950f 0x1a5a5ffc0e90945 0x1af451c4c018bbe 0x301603583569807)) (q (w 0x301e251842d0749 0x1b343fd4c09894a 0x1b5c3a2836c9817 0x303e36186b0981b) (w 0x1aba608c41f071d 0x15542b84c138646 0x20c10e8092982b 0x11ac2524c178352))) (q (q (w 0x306e2eb86989833 0x197c2ce85550afd 0x30760fc8b008b3b 0x186a60fc3610acd) (w 0x3cc60c4c2188b2 0x308e22c854c81e7 0x136c23e4c258966 0x56c14b44db89aa)) (q (w 0x1b3c2a44c2782b2 0x30ae17d88869853 0x30b61a5834f08fd 0x128a617c64f14f9) (w 0x139425e8c3181ca 0xee2619c66109c6 0x1b442a24c35886e 0x30e60538348986f)))))) (q (q (q (q (q (w 0x221a61dc5a310ed 0xb2c0f489bf1826 0x192c3488695041a 0xd3c43e87cd069a) (w 0x30cc43584e309ce 0x12246178c389827 0x30f627284c90c9e 0x21bc61fc1470a91)) (q (w 0x221a620c4e31826 0x21bc35b8c43937e 0xd3c1a68c410da2 0x304a620cc3310d6) (w 0x3104266886f0d8e 0x1b242668c3e9827 0x31061a689e110de 0x3102622c501012d))) (q (q (w 0x30f44334c4189c6 0x26fc4374c3d9882 0x197461e88869883 0x304e619886b1826) (w 0x4ca619c5f50d61 0xc4c0a286b1045a 0x12644df80d3110e 0x2c424484b110d6)) (q (w 0x9741a7834d04fa 0x30e60658c388627 0xc4c43586bd1885 0x219c61c84890962) (w 0xd3416a8aa313de 0xc4e1a7887d0f9a 0x12c461ec9bf10d5 0xd3c1a68c390912)))) (q (q (q (w 0xc4c59f8694988f 0xc9c27184e509ce 0x20641758b6e8627 0x30b2189c4e70626) (w 0x219c5b7c819017a 0x31263298655185b 0xab440c43138626 0x313605e89949897)) (q (w 0x130c43588670696 0x21bc0a98c29096e 0xc4e41984e30626 0x312a614c4c31221) (w 0x12cc2a243138626 0x27bc40c4c4b88b2 0xd3c329865510ce 0x31461b98862989f))) (q (q (w 0x269c40c4c5390e6 0x1d82063c0b1018e 0xbd40f681d783ae 0x9ec19d82f905f6) (w 0x1f2416f813d066a 0x315612e83e110f6 0xb5435c8c2b0669 0x158a615c6990d22)) (q (w 0x173c2eb88730b26 0x218a62bc3510696 0x31c62b8489098e 0x13cc5f040c79856) (w 0x4f40638c5990ce 0x313e27284e7189e 0xbec4438aa910ed 0x83443e87cd066a))))) (q (q (q (q (w 0x1b2c34a869105aa 0x313c43784e309ce 0x317622e854a98b7 0x4e43d18c5f8d96) (w 0x21bc2718c5b026e 0x220c4198c49189e 0xc4e189884b1826 0x2d8a438c07110e1)) (q (w 0x2d8e44388770cca 0x295a609c6b90d61 0x31a52bc34f069a 0xe542c240c78ca6) (w 0x313e33285f91893 0x2d9a063c0ad018d 0x1a0406381090596 0x219c32982fb110e))) (q (q (w 0x13e45b140c7827a 0x221c06386811226 0x31e1a682f305f6 0x2d8e340865316cd) (w 0x48a5b3c5950acd 0x1bc437b80790182 0x21ec3e48b8d047e 0x161eb800b000a)) (q (w 0x1600282af0ff9 0x1e619a82d516c5 0x26fa060c6651519 0x3162091c34f069a) (w 0x31c091888700f2 0x20cc189884b027a 0x18a410881d680f3 0x206412e89e505ae)))) (q (q (q (w 0x1f241a7869d16d6 0xb541f0835110f6 0x31e19c833503de 0xb5c06d86fd0e49) (w 0x2443d87c911de 0x11ac62340098016 0x12005c4f310ce 0xd2c1a7800b08f6)) (q (w 0x206432a886b0202 0xce40f789f30012 0xafc5784005866a 0x141a8834f0013) (w 0x12c447b4005866a 0x31c443400b88d6 0x2f345924005800a 0x1417982fb110e))) (q (q (w 0x21ac425886f027a 0xd3c12e8628800b 0x1e400240c786a2 0x24f2002c83310de) (w 0x11ac61c84890c56 0x315c3484079896e 0x75e28a8a608203 0x3fc2a3805d1869)) (q (w 0xd340a380e50a32 0x2b3443184b70696 0x1e4433834b069e 0x151c227801080f3) (w 0x12dc0728519094e 0x1454223854687af 0x21f41eb8348888f 0x129e3358b5287af))))))) (q (q (q (q (q (q (w 0xf5c00d844f14b9 0x1e425b887d088e 0xd3424c4079828e 0x16643fe43d7869e) (w 0x17403783bb088f 0x42227c34b069a 0x1b2c2a584530896 0xd3424a84f910fa)) (q (w 0x1e44358147069e 0x1dd2378c313000a 0xa4428586290eda 0x45419a82fb05ea) (w 0xf6c4ca8be1023a 0xf841a8834b069e 0xd341edc49510ce 0xeea1f0c531069e))) (q (q (w 0x1dc43988630b26 0x3fc15c865700ba 0xf842618ab70912 0x1bc41a480a7015a) (w 0x1f341a683d701a6 0x1e443586710696 0xc4c4258005028e 0x146c35840059066)) (q (w 0x441a440798be6 0x1bc622583e18036 0x97437bc0bd1349 0x153421581328edb) (w 0x29863288a8494bb 0x3fc038844f10c5 0xeea227c349028a 0x2a161a5834d0b32)))) (q (q (q (w 0x2d9a546c66b0949 0x2b361a8834b02de 0x3142578c20b0315 0x2b402e848b150a) (w 0x195c0a2844f01fe 0x2b3424c887301a6 0x206461c834f069a 0x17b443b444f855a)) (q (w 0xc543618a858d62 0x12544df84f9110e 0x130c258886f10d6 0x152a5b1c34f069a) (w 0x134424a84f90d9e 0xd3c338834d10d6 0x2f36279886e96cf 0x1e8c0a78b67096e))) (q (q (w 0xedc1dd843700ca 0xd2c1a683a90b32 0x2d9e5b18be110ce 0x2d9c43184cb1799) (w 0x2d8e5b1886717c2 0x2d8c5b3c2b30ff9 0x113e2278b6696c7 0x195c4398acd16cd)) (q (w 0x113c435846b0912 0x2d8c15688191872 0x2d8e24c886a889f 0xd3c1a680d301ca) (w 0x137e33584de96cf 0x219c5e6c2ad16dd 0xf82002c005089e 0x1524243840b084e))))) (q (q (q (q (w 0x21f40a984c30a9e 0x1bc622986f0889f 0x1ac25f0c3730915 0x1a6261ac5f30a5a) (w 0xc41c24c398ca6 0x311e1768692870b 0x31462f286510d02 0xd441a786770c51)) (q (w 0x424165869498af 0x1a0435b864b18b7 0x318e165810898c3 0x1304617863f18b5) (w 0x316e1a4864b0d92 0xa2c40c82df0669 0x31961a480cb16ba 0x3194114846b1879))) (q (q (w 0x4f4165888705f6 0x32c264810918c2 0xd3c1a68c5b10de 0x1202114c3490c96) (w 0x12061a5834f017a 0x120461ec2b11031 0x1b1c34a448189e6 0x31863408bdc98b7)) (q (w 0x219a632c2fb0665 0x220c42582290902 0x8a64198313000a 0x318c08482d30d29) (w 0xc4c114886f0d92 0x8a600288830c96 0x220c11482b10155 0x1444182b5000a)))) (q (q (q (w 0x128c21684a48157 0xc4e3258c5a8453 0x271a240c1431355 0x31c61e4c5b8b6a) (w 0x2be261ec3130cee 0x48c4434af989e6 0x319e32f867498c7 0x29c32584c90911)) (q (w 0x29444334c69815a 0x206412e82d518d2 0xcd261ecc3d0562 0x13042444c6985f6) (w 0x30f40554c6b8c96 0x1600288831066 0x902055c5f10c29 0x8fc19c4c3d8e5e))) (q (q (w 0x1bc643e86f098db 0xb4e16982cf0d5d 0x1464637c49510d5 0x31c61a7834d09f2) (w 0x31ce32f85a30ce9 0x31d624f80570945 0x192c33084bd0ce9 0x1b444374c778d8e)) (q (w 0x192c33089c098f3 0x31ee61d8c769383 0xdfa63ec427002d 0x114c2a74c7f9312) (w 0x2efe32f8bbe9903 0xd34327891310cd 0x2efc27c8c3b138e 0x31e25dfcc7b10d6)))))) (q (q (q (q (q (w 0x19d263cc8870246 0x2efc63c85a30c96 0x2efe32f8c7b10d6 0x219c435834d13c1) (w 0x31e4266886e98f3 0x31e42608c4098f3 0x3106435834f069a 0x27d25f6c5ed17d9)) (q (w 0x167263cc3510696 0x1ff463c88730bda 0x16762678863056e 0x310444382b11032) (w 0x5a5dfcbbf18f6 0x153c271842708a6 0xdcc2b74c418a92 0x19d432e8c6298f7))) (q (q (w 0x20452c4c838c96 0x10dc22087a304aa 0x2efc43b4a5980d2 0x3216058827c977f) (w 0x26410182cf1251 0x50c04080950266 0x10dc220805d0f46 0x1f341a68be90776)) (q (w 0x80e431834b10fa 0x19942f681a114e5 0x164c3fe887710e6 0x13e410185910b32) (w 0xd341eb849501a6 0xd346218863069e 0x1ae444347a3869e 0x195c5f049298246)))) (q (q (q (w 0x2f86294801694e7 0x12b44a1c6531285 0x139c0844c4388d6 0x244440c44e78d0a) (w 0x11ac17d833505be 0x21ac57c88670962 0x32264438c87827a 0x310c25084e317c1)) (q (w 0xd1407f4be18732 0x32266448b3e868b 0x32225f0c0e717c1 0x24a641989290d72) (w 0x218a1ccc3991309 0x19dc3298be10202 0x12c41568819018e 0x321a080cc5910fa))) (q (q (w 0x2c4434be18922 0x3164080884b17c2 0x20cc5df8883000a 0x111c10141019252) (w 0x384035806910c6 0x111e16a896e8407 0x974063827d0cee 0x3fc05880cd1032)) (q (w 0x49c5424be181c2 0x221c101886717c2 0xd3424a84f9137e 0x131c3d14127869e) (w 0x21ac57c8867024e 0x2efc44180050202 0x30a2080c9291066 0x83408482f109ca))))) (q (q (q (q (w 0x139c34a86910596 0x4c36583270ca6 0x49e080886f000a 0x138c0a68a570265) (w 0x2a8c0848311010e 0x212c36786950596 0x21f43e68653024e 0x4c273810110de)) (q (w 0xf6c1eb4127800a 0x2f34425834f069a 0x404419812710ce 0x15242078c7c824f) (w 0x3102101c6910a9e 0x2a4c34b43db8d96 0x21f40a383da89cf 0x54c2a443db896e))) (q (q (w 0x2c44d347a38d9e 0x49c1ed886a9253 0x16080886f000a 0x186a080c5171849) (w 0xbac4af412784a6 0x1b2c2a543db8d9e 0x13e421b8147134f 0x21ac1a6891317d2)) (q (w 0x130c43384cb096e 0x2a4e62b8690950b 0x21cc12e86510bae 0x218c54286cb0b26) (w 0x20625dfc8330996 0x16643fe8bbf055e 0x2a162658863150a 0x1bc25dfc6cb0a9d)))) (q (q (q (w 0x114c22586f1802e 0x175c348854f0d06 0x2f3632c887d0d96 0x3345f0c373090d) (w 0x2a140a38bcc9883 0x31f60a3854e979b 0x51c5df843717d1 0x2efe0a38bbe990f)) (q (w 0x2daa644c5170a89 0x11645df4c8b93b2 0x32362378488977f 0xf4a647ca85177d) (w 0x164c6434c9180ee 0x2f344398c8f10c6 0x5c1f04bcd950a 0x2ed62eb8bb487c3))) (q (q (w 0x1bc6225887d0de1 0x3fa1f0c87d07c1 0x34c07f4c878162 0x29ce2378a72991f) (w 0x25c2649c50f1339 0x175c2b949718d9e 0x30b65e68c2c992b 0x325e288868709d1)) (q (w 0x326621384290d61 0x11b40a98203089d 0x9f405884870912 0x21f4329869505aa) (w 0xf82101c67704ba 0x152428e844f8a26 0x2c4243840b028e 0x80c42582df04fa))))))))) (q (q (q (q (q (q (q (q (w 0x80e63e80c704ba 0x12421580910115 0x151c5b3812d01fe 0x9f4058814718e2) (w 0x80c367884b05be 0x30b412e8a85000a 0x1264198bcd1032 0x1a42045c07707a1)) (q (w 0x102c20684850c7e 0x1b4463e40918ca6 0xa62101c0491106 0x11c463a4a8585f6) (w 0x2f36062834896cf 0x19d437886830c15 0x220c364864b0406 0x13a4378460b8092))) (q (q (w 0x182c31a8639000a 0x109c227460b8406 0x80c22982030c16 0x1260248883099a) (w 0x2f32101c47309bd 0x16d44e0444f8196 0x320c43744b98972 0x12e443585b50092)) (q (w 0x21ca305c4cf0d8e 0x206433a864d18f2 0x1b1c15b87fd0562 0x182e30588631876) (w 0x182e305865f10ed 0x26fc443859d10ed 0x12f4435834f069a 0x2064305804910de)))) (q (q (q (w 0x112430c459d8562 0x1b2635c8c608c17 0x1bc643d87c91615 0x15ba3e4c6b915b5) (w 0x26a243dc3730aaa 0x17dc3094adb8162 0x2f3609e83349617 0x161a616c4c71881)) (q (w 0x5140974c3b8352 0x13e462a884b062a 0xf5c24a888701a6 0xd3c1a680c7137e) (w 0x1244378833000a 0x304c1168c8a9883 0x1409a887d0f9a 0x8b41918c8a845b))) (q (q (w 0x1f341a6849509f2 0x310440c834f10fa 0x1244378c6314ae 0x14844d98886845b) (w 0x64415984e91096 0x180c1f0858d08e2 0x12ec1cb8bb10892 0x19ac43185dd00ee)) (q (w 0x1ff443b85910b26 0x18a456685630cee 0x141a8834b069e 0x20cc12e822d10d6) (w 0x162e7859d1106 0x1a5c43382d514a1 0x20cc12e86b911e2 0x21bc62a80c68b3b))))) (q (q (q (q (w 0x1bc252bc8330092 0x97452846f183da 0x219c3298a9294a3 0xd3c52b8b3f13de) (w 0x20cc12e804910de 0x2be44374005800a 0x12c44bc4a578092 0x195462c8979819a)) (q (w 0x21bc43980051032 0x16116886b0092 0x21ac4bc8a5710cd 0x8b60028651045a) (w 0xccc10881af0de1 0x30ac17d89eb027e 0x19ec16a8b3f04f6 0x315c44386990d22))) (q (q (w 0x206412e859d018e 0x20cc024886f045a 0x1600285d70ca2 0xa8a024c471140d) (w 0x11c425140c785e6 0x167615487fc845b 0x190c2ba8af10add 0xa9400246f18c62)) (q (w 0x281e0628a729067 0xd3406980e916c5 0xbcc1994a57869e 0x2a4e328893094e7) (w 0x220a578c59b0aaa 0x1b2c4af4af98556 0x30ae152881896c7 0x1a42620c2a71095)))) (q (q (q (w 0x1a042eb8c558d72 0x2bc443b4c578ca2 0x220c56687fc90ef 0xa9415582a91032) (w 0x21de43b8873000a 0x12122cecacd0b39 0x1aec4784af18ca6 0x294e3378a5298b3)) (q (w 0x221c58fc669163d 0xd3424a89bf09f2 0x21bc4358005069e 0x21ca630c4c30962) (w 0x10dc5f483730b3a 0x21dc00281470a8e 0x20cc40c8c7118c2 0xf842908c6e8b3b))) (q (q (w 0x1a4427c8433081e 0xd3c1a68ac50d5a 0x1a04002866910ee 0x1419086530d72) (w 0x2b3452c87fc9067 0x14fc4398863089e 0x4f41bc836f0912 0x148c27c852907c2)) (q (w 0x21ac337846b0946 0xd344198887137e 0x194c43b8005069e 0x30ac630859d10de) (w 0x2be40028c41000a 0x166462943e1800a 0xaa444187fd0b2a 0x21dc00283e10556)))))) (q (q (q (q (q (w 0x2dba1f0c00514ae 0xf844338005054a 0x113e161833487c3 0xa6a036c06d0795) (w 0x6c3c6459d91da 0x20ce45380170022 0x21de06180c90f19 0x128425183a117ad)) (q (w 0x13c1d34a578cd6 0xe9e1e483d3085e 0xe8a52cc6650b09 0x2be62c385890cd6) (w 0x102620484d507c9 0x16325b2c66b16c9 0x259a5b7c5ed0cca 0x62a5f4c2ff0602))) (q (q (w 0x28341038c2b8076 0x257c348863d0ae2 0x21d2506c6c70bae 0x2fc3744c418aaa) (w 0x11c46494c53816e 0x318e167810898c3 0x2fca637c6bb14e1 0xb240f44bf38632)) (q (w 0x31c634a8691041a 0x2faa426c84d04f9 0x4b25f5c66708e2 0xac36e412d98c6) (w 0x9f4140825d04c2 0x12dc25046dd88f2 0x16846204c6381d2 0x35c572817a9883)))) (q (q (q (w 0x1ca439286e50e22 0xa6c023849898eb 0x105c1c74c7981ae 0xbec28089a298fb) (w 0x320e35f87f29347 0x56415589b30f81 0x320c36987c502b6 0x29062648a408da7)) (q (w 0x320e0ae8157183d 0x2a5a575c5cf15d5 0x24fc24b4c8b872e 0x324e2aa8b54927f) (w 0x1f0264dc3970fc9 0x89a5eac2a517aa 0x1745964c9d8cd6 0x5c00d8154993f))) (q (q (w 0x61c4ff4ca18022 0x17b43328a389947 0xbcc3f987e5194b 0xab43e28c271366) (w 0xa943e0815b02b2 0x32a616a8698994f 0x1fca5a9c55516a5 0x1b346534bd597aa)) (q (w 0x1f1435c8bd49957 0x32825eacca71956 0x32863f485230a52 0x137a653c6650d5d) (w 0x10cc00b4cab81ca 0x16242128af8995b 0x32c61d58538995f 0x182a659c2b30f71))))) (q (q (q (q (w 0x1d041f2460b8be6 0x255e2658956996b 0x9ea65bc5931905 0x54c3e28cb985be) (w 0x2f543de815702b6 0x1f8465b87d09977 0x1b2c65d8bf912ae 0x264e16a89929977)) (q (w 0x56c31486771975 0x306a65dc46102ba 0x56c13f4c1b8ca2 0x32f65ea87bd02ae) (w 0x118465d89ef0fb9 0x32ee3f78bd50f7a 0x32943f94cbf856a 0x56461389eb05e6))) (q (q (w 0x1f143f28bd50f7a 0xaac3e04c27997e 0x32ec3638cbb184e 0x32ee16a8694984f) (w 0x152252fc0b114bd 0x2a8a65fc1470a3e 0x9145354cc18bea 0x330e03b80fe848b)) (q (w 0xd6c2e785690fc1 0x18fc246869712be 0xb540ae8157088e 0x2c461387d50ca6) (w 0x55c0ad827b04fe 0x153a0aecbd50f7a 0x1b2c0ae4c27884e 0x44c52287f2998b)))) (q (q (q (w 0xb7c3e286bd023a 0x33143ee8cbd04f6 0x1ef40ab815b02ba 0x187c4df415d97aa) (w 0x14fa3eecb5b082e 0x168c5f64a45886e 0x1f442cb8c8297db 0x19d42d685b50fc2)) (q (w 0x5743ec8661097a 0x1b4c15b87b90c96 0x56c576827e8da7 0x192c5ea87bd02ae) (w 0x1b4c3ea84af08d6 0x293a369c15d0fb2 0x293e3e0815b02b2 0x164c3e884df0fc9))) (q (q (w 0x293c65084a2998b 0x1f42527c15d0fb2 0x5743ec8c831936 0x293c07484a5198a) (w 0x18ac0ae87d91312 0xb5432887e10c62 0x56c36987ef04f6 0x1ef432987d502ae)) (q (w 0x32dc3f74a4f97aa 0x1c41e74c838da6 0x37c1014c9b86ee 0x26142388cac8407) (w 0x39c54384df0942 0x161464d820302aa 0x1fa43358555072e 0x1f020aac15d0fb2))))))) (q (q (q (q (q (q (w 0x56406980e90536 0x1fa60ae87d902b6 0x16643f081550fa1 0x55636987ef0b2a) (w 0x326e0a28c9f01fd 0x55464d80b104fd 0x2f543de815702b6 0x32e264dc7e51966)) (q (w 0x2f543de815702b6 0x96264dcc9b0f8a 0x2f465e4c9f8402 0x32b63ea8bd50f7a) (w 0xdfa64dc7e91935 0xb5434b4cb38076 0x1f842eb827b197b 0x12ec3ea87d1196e))) (q (q (w 0x55c0ad8c9b0962 0x1b4c3f7815d0fb2 0x186a369cbd50f7a 0x137a3f7c5dd08a6) (w 0xbcc5624c9b8976 0x29845758692996f 0x293c25182d50c7e 0x55c0ad87e904f6)) (q (w 0x2f543de815d0fb2 0x1f92527c6d30b22 0x5743ec8a4f0cd6 0x1f842cd87e4949f) (w 0x12ec3e886d31906 0x5743ec84b10faa 0x11742a646d3949e 0x2624650454d82a2)))) (q (q (q (w 0xb54369815d0fb2 0x2f543de815704f6 0x1741df46d382b6 0x1f642588cac8fa3) (w 0xaa43e0415d82ba 0x1f140ad81591366 0x1ae436941598566 0x1f920acc1590fe6)) (q (w 0x1ee40ae859102aa 0xb7c3e2415582b2 0x9ec0ae87e9068a 0x9fc0588b2d00ba) (w 0x56c0ac87b90da6 0x5540ab8bd50f7a 0x55e1a8875e82ab 0x154a0acc3510eb1))) (q (q (w 0xd443ae415b86a2 0xd163278bca82bb 0x32921a8c6bd18a1 0x33443b45538d72) (w 0x1d662638a068da7 0x80a3aec65b12f1 0x132c40d42038976 0x1ee63608ab48ebf)) (q (w 0x2af22bfc65f0afd 0x19445da47bd8cca 0x3ce33780f28f83 0x25c23e2c4cb10e1) (w 0x16fc20447d58caa 0x1f665a689188813 0x2db23f0c0cd156d 0x19945d547e58cd2))))) (q (q (q (q (w 0x19363268a0c8fd3 0x2eda3f9c6351581 0x18dc2c6481b8caa 0xfb43f445898b12) (w 0x1fa61ff8b748b1b 0x1f22326c5ad0c99 0x165446347c98cce 0x21de0b7895890e3)) (q (w 0x27546298ac908f5 0xeec21e843900c2 0x24660aa80bf076e 0x25c627584f107c9) (w 0x202a4bcc01b1775 0x264c3e54a079506 0x9fa506c5930ffe 0x5546064a4f82ee))) (q (q (w 0x2ade35d89d2956b 0x15fa55ec6c118b9 0x1a5a560c0cf0bde 0x314c4b84ac9881e) (w 0x2bae0aa89df08fe 0x2afa58ec6691639 0x2cb624a83b708be 0x2db634086bd194d)) (q (w 0x19225b0c8cb16c1 0x1a5a5bac6810cd2 0x15325d5c5df05de 0xf3a5dac517096e) (w 0x16544094bb78b4a 0x1cd43b5850a9777 0x2f5644388dd1797 0xa6a09ac1090269)))) (q (q (q (w 0xef2606c0d504ca 0x31461c489130832 0x29b262ec1ed02f9 0x29b6332858f0b92) (w 0x159c2b181f90ba9 0x6c00e4c838c46 0x32863d980170022 0x152a613cc270a91)) (q (w 0xc545384ca588a6 0xa5c02180da94e3 0x13c2504ca78532 0xdd4036404b8096) (w 0x19e428286a080db 0x331647586a2995b 0x259a663c755071d 0x33260aa85050a0e))) (q (q (w 0x14f2665c6bb1639 0x285a666c53f07fe 0x5544324a1782aa 0x275e0aa89d690cb) (w 0x3236bc1550dad 0x55436d400d82aa 0x27560aa89d48db7 0x1b7a374c1550dd1)) (q (w 0x55437246df82aa 0x1ca60aa87288dcb 0x1c92395c1550e55 0x554371472582aa) (w 0x1c860aa87208dc7 0x2e7a548c1551521 0x5544b34b9f82aa 0x2e360aa8b8c92cf)))))) (q (q (q (q (q (w 0x2d3a586c1551619 0x55458a4b4f82aa 0x2c4e0aa8b12962b 0x1b725f4c15517d1) (w 0x55442646dd82aa 0x314e0aa8c52909b 0x22da0aac15518e9 0x227263ac4c90962)) (q (w 0x1c740cc4ccf897a 0x167c5a94cd18dca 0x334e2d789b696a7 0xe342f586df0f05) (w 0x259a3c1c9bf083e 0x333a66ac763047a 0x161a667c67118ea 0x335e2aa819f0b42))) (q (q (w 0x3366457816f1009 0x82e10581ff0c29 0x1c4a376c6d70dd9 0x1a9a66dc17b0dca) (w 0x5c3cc4cdd8a0e 0x337e460801b0022 0x33862ee84510c21 0x2e32671c6e907c9)) (q (w 0x339619a833b05ea 0x339e21c8389076d 0x9fa674c5d70c35 0x33046014ceb82de) (w 0x268632089a09983 0x33b60a984b70a9d 0x42250dc1611435 0x3fa056c0ad09ca)))) (q (q (q (w 0x294a025c0e70096 0x9c66d44e581d2 0x15aa529c27b04fa 0xd842c9847f04f2) (w 0x141c1c4849499df 0x254636d895099e3 0x33ce0ec81e105e1 0x162a67ac17504f5)) (q (w 0x33de33581a10742 0x1d6a4d5c4bb1355 0x17aa67cc4ff09f6 0x10342a34215842a) (w 0x33f61ae8ce299f7 0xdd406584c7090d 0x9fc31289f499ff 0x34060cf858e93eb))) (q (q (w 0x1654681c253101d 0x172422c86109a0b 0x16646814d078b8e 0x335e3368cd69a07) (w 0x171c32b859f18f5 0x194c3494c7b8b96 0x232a684c5c70b9a 0x59c0b78d0b8ae6)) (q (w 0x16140c883c3037a 0x172c2e385c90b0e 0x2aee3368aba8787 0x161a686c0b112b1) (w 0x5bc0e14d0f8b36 0x161c02c85849a23 0xe3a689c5cb0b92 0x1a4a68ac75b0ea2))))) (q (q (q (q (w 0x345e2e385cd0caa 0x230268cc0d719c5 0x195c2b74d1b896e 0x34762e585c706e6) (w 0x6f40b782ad1055 0x3143a14d1f8462 0x34762d98d1c8e87 0x331a690c6650d59)) (q (w 0xe1c5184cc78dd2 0xe41bf4a318546 0x34960b7882a9a47 0x3442693c2eb1a2d) (w 0x166c44b8b6100ca 0xfcc1f685910b4a 0x18ac2b84d2987ee 0x59c0b785871196))) (q (q (w 0x34ae0e081c30322 0x171c1188d0300ca 0x94c40782571942 0x172c46982b511b6) (w 0x17241f683f307ee 0x171c2e48d2a9a07 0x30ac2b74d2b8b96 0x171c0ee8d2d8ae2)) (q (w 0xd0c3084d2f8b96 0x34c62e385c90782 0x337c24589e1114d 0xd0c3088d07078e) (w 0x6c44ac80b11a62 0xfdc129880f0b8e 0x129c45a83ed07e6 0x17242e58d03112e)))) (q (q (q (w 0x2d8468f838711a6 0x199442288df1a5e 0x162431586390cda 0x172c69582750b0e) (w 0x17241f683f307ee 0x8c44698253101e 0x344c15381a88687 0x232c2b8862b078f)) (q (w 0x6440de816702de 0x171c0f182310686 0x172c4698253101e 0x18ac1e385868687) (w 0xd0c68288cb1a5e 0x236c13a81e304a6 0x17242e588d3056a 0xf1e05b88a68687))) (q (q (w 0x8c412b8d291941 0x234c1fb83f307da 0x125a1a1c343101e 0x19946014d0381aa) (w 0xd0e12983429807 0x4c02b80530269 0xab41a1882a9a0b 0x341e1b088ca8687)) (q (w 0x347e19982d50515 0x34ae2e585c90afd 0x1184324865b114d 0x34c62e585cd08be) (w 0x171c22e86cb0c21 0x7741a182590b92 0xd846854d3383c6 0x20aa685c5c706b6)))))))) (q (q (q (q (q (q (q (w 0x11fc05b8d35854a 0x10e41f289d50dd2 0x342c1db843d159e 0x18c0b384b1114e) (w 0x16640e081bd00c2 0x21f42de8397112e 0x131c4534d0b870e 0xfcc45a83a313c2)) (q (w 0x237c68589e1870e 0x34cc460880f0462 0x6a40c88d2b11b6 0x172c2c381e31a26) (w 0x12745194d0b8b92 0xfcc2e485cd0746 0x17242e68a34893b 0x20ac1348d309467))) (q (q (w 0x31ec46585950786 0x22d424a8461114e 0x28cc2e485cb094e 0x344c0d48d0b093a) (w 0x8c42e585c90b0e 0x78c69588db101e 0x34144f04269870e 0x19ac46f83250a5e)) (q (w 0x79c13486650cda 0xd0c0f183f707e6 0x4d2134cd331182 0x14bc009805500a2) (w 0x19b433583250352 0x17242c2858914b2 0x172c1fb83f303ce 0x1461a181e31a66)))) (q (q (q (w 0x79c19283f71a09 0x29c1aa43c383c6 0x4bc24080a78072 0x1d41e98a3f01a6) (w 0xf0c57c845b0286 0x12444e6852f0322 0xfdc1f987ed0b92 0x96469988c10b96)) (q (w 0x9a41c3885d03ba 0xc9442288df00a2 0xf0e1a181e303ce 0x22d433583a11875) (w 0x172c0f185c90786 0x195c69143c380a2 0x5bc4658d2f0ae6 0x50c07f82a51056))) (q (q (w 0x6f402e816701d2 0xe5c44b85990382 0x203c11885c707da 0x77412c8d2b11b6) (w 0x144134834303c6 0xf0c33685870322 0x4ba1f6c5c90b96 0xf4c24080a7053e)) (q (w 0x1fb403a80e30286 0xd0c0ee825908b6 0xfb429783a303c6 0xf0c33685871a26) (w 0x172c1fb83f30b92 0x14602882691a66 0x4f419c82f30aa5 0x8c469988c100a2))))) (q (q (q (q (w 0x20aa028c34310ba 0xcec4e782d51a2e 0x29e1a1885d0462 0x4f446085190a99) (w 0x1443078259014e 0xd0c42e81e303ba 0xa94688882a814f 0x1ba405a847e825f)) (q (w 0x10f421c83e513aa 0xedc567806100c6 0x12c445383610776 0xe1c05384b71182) (w 0x1644407887d0b7a 0x166c46585a5112e 0x5bc69a426980a2 0x232c11883c3837a))) (q (q (w 0x1724134858f0322 0x16442cd866d0b96 0x203a134c80f00a2 0x3422097c8cb025e) (w 0x254424c43ed85aa 0xfb413d862704c2 0xa3443e82a51056 0x135420c8ce2893b)) (q (w 0x12641db809f07fe 0xd8423f847b092a 0x14be43e85bd08c2 0x229c1528d250939) (w 0xf409780630a5e 0x8c41f983870746 0x22d44658897101e 0x163c0c883c2825f)))) (q (q (q (w 0x17243368269025e 0x164440782310b96 0x166c46585a50c1e 0x13dc3ad412f80a2) (w 0x16f4134c6df09de 0xbec46f43c390fa 0x9940c8829914da 0x1fb40ee8c0d01aa)) (q (w 0xe241e185cb03ce 0xd84230852f08f6 0x346a1e1c06300c2 0x3482053c0a709e6) (w 0x26cc14b88df05e6 0x64405389df0c4e 0xf0c45a866b0b1e 0x16442e585c90b9a))) (q (q (w 0x21742d288970c1e 0x166c465812f108a 0xf0e407834300a2 0x11fc17d80b11a3d) (w 0x2754315863b11be 0x1fa42c78a6d1056 0x59c0b8816f082e 0xeec1df8191032e)) (q (w 0x17241e181c10386 0x172c2de81e70fda 0x21742c8823110fa 0xd84407812f108a) (w 0x166c46585a5112e 0xf0e1a181dd00a2 0x14bc45a80a708f5 0xd841dd806100c6)))))) (q (q (q (q (q (w 0x232c1e18387101e 0x16442d288970b36 0x2ed446f40a780a2 0x10e40d888c11366) (w 0x189c31189d50ace 0x1841b0887d0b7a 0x14bc45a80a700c6 0xedc03080630fd2)) (q (w 0xd841e183870776 0x225c307859104b2 0x4bc422885d0b4a 0x774028859b1196) (w 0x29e40781e30686 0x9740b783ed04f5 0x237c5398d208787 0x8c42e485cd18ca))) (q (q (w 0x4bc422885d0c1e 0x345a1f6c34300a2 0xf0c41583ed05aa 0x4bc42280a7114e) (w 0x144307859b1196 0x29e2d38051901e 0x1a42097c2d51871 0xf0e2e385cd0ca6)) (q (w 0x78c465817f0ae1 0x5fe2e585c703ce 0xfb62e585c91575 0x14224eca29052d) (w 0xabc02841c7838e 0x161c31586988a5f 0xccc4f282d50322 0x172c2e385c90b9a)))) (q (q (q (w 0x183e1a1885d0462 0xbec46f86650d69 0x18ee2e485cd05e6 0x18ec297860f1055) (w 0x1442d3834310ba 0x21142d383ec8a5f 0x14be028852f0c1f 0x199446f82fb12f5)) (q (w 0xfb42c388450c77 0x1641d088b5014e 0xd0c42e85cb0b92 0xe1c29784f900a2) (w 0x2736295852e8fdb 0x27344e5c9cb11bd 0x14bc27c834310ba 0x17242e585870322))) (q (q (w 0xe8c30780a70cd6 0x183e02883f30fda 0x172c2e4866d1a01 0x172405385888fdb) (w 0x72452c89ca814f 0x1fb442280a70322 0xd0c42e85cb0b92 0x29e29784f900a2)) (q (w 0x161a0e4c0cb0e85 0x22d442281c70c76 0x183c2d2839707da 0x14bc27c80a7070e) (w 0x21742e585c900a2 0xaa442240518686 0x71e540848c814f 0xd0e2e385cd025d))))) (q (q (q (q (w 0x1a62028c05111a5 0x173416a852f8ca2 0x2f8c46f460f8b8e 0x19640bf463b85f6) (w 0x9c0bc417f9196 0x1734179863a8e87 0x7ec2b2463b8b92 0x199c46f47ed83ea)) (q (w 0xf4231dc63b05f6 0x195c2b849cb80ea 0x11ac337893c939b 0x28ce374875493c3) (w 0x254a4e5c4bb1395 0x5b40e149538db6 0x1bb63768066946b 0x238c23e80d3190d))) (q (q (w 0x3942504a3f88c2 0x12945fd80fe94db 0x2a0605b895094e7 0x9ea55dc0590749) (w 0x15fc4694bb582ce 0x9ea5fdc5cb0b92 0x1d744534c3b82de 0x3406230847a990f)) (q (w 0x342e0b883650acd 0x34462e385cd0d21 0x2fee5fd85a311a5 0x11fa68dc0530749) (w 0x59c2bb4d1f86c2 0x5fe0bf880e9a47 0x70a692c6e30ef1 0x1a82695c16b0472)))) (q (q (q (w 0x159a698c41b0832 0x2bba699c17106d2 0x1b6c3974aef8ca6 0x34de17b8b7c9a6b) (w 0x1b7a69ccc7b1195 0x9f269dc725032e 0xd6c4ca4d3d997a 0x17242e689fc9a7f)) (q (w 0x1c624fec8df0cd2 0x19ac4694d418e42 0x35066a081989a87 0x351617e82f70e51) (w 0xb543d981390669 0x1b2c30b8d1708ba 0x345e02885c70b92 0x225a693c6cf1a4d))) (q (q (w 0xbec68b4d399a72 0x349c42e82a5108a 0x270e4e182149a2f 0x70406b80230dbd) (w 0x86414e8c0d037a 0x1cd43c085eb042a 0x8e43e85bd0eb6 0x341e2cd8d070775)) (q (w 0x1ecc11f8d2911a5 0x1b2c309861708ba 0x349e02885c70b92 0x184c40785a711a5) (w 0x171c2e486cb1a4e 0x217468b882b00a2 0xb5456d4d279182 0x34a620f83e495b7))))))) (q (q (q (q (q (q (w 0x2f412e85c71a79 0xf0c45382a7108a 0x349c68b882b0d9e 0x18ac68843c39182) (w 0x172435d851f156e 0xf0e46083c311be 0x236c2cc859302fd 0x9ea0bfc59117f6)) (q (w 0x4fc3d948c183da 0xf0c21b845b0a7e 0x345e09e8ccc9a23 0x26644df841f0046) (w 0x211417d88e50d4e 0xf0c46f8501054a 0xab442e4d27901e 0x344430a4d279a4e))) (q (q (w 0x349e1578d269a7b 0x344430a85a511a5 0x140402885c70b92 0x4f41e14d478786) (w 0x229c56989669a93 0x21f42de834305ba 0x19e450b43438786 0xd0c19d823912ce)) (q (w 0x352429f8ccd0872 0x2d2c43e85bd05fa 0x351c44b83c30a02 0x237c693882b101e) (w 0x5bc1d785668687 0x166c0c888cb1412 0x234c33685850b1e 0x1a944df861d070e)))) (q (q (q (w 0x14042e585c911ca 0xd843ff4ad38786 0x225c1a18ad29a93 0x349c41588df1a8e) (w 0x8fc4e74343901e 0x2fec1a182b895a7 0x34f21a1c3271a4e 0x1442e385c90b72)) (q (w 0xb740b9827a9a7b 0x66438c87210db6 0x35406b86a70432 0x9744e489eb05f6) (w 0x14045a5887d0b7a 0x6b405381738786 0x349c41588df0686 0x55463d83c6814f))) (q (q (w 0x9c0b781691196 0x21f42de89a904f6 0x2a421a1c8d304ba 0x225c0aa872501aa) (w 0xd0c013816f02d2 0x21f42de89a904f6 0xbfc12e83c30a02 0x1b341a343438602)) (q (w 0xbcc1a182d5078f 0x349c41588df00a2 0xd0e053885d028a 0x5b44658b3d0a71) (w 0x8c3c1859b087a 0x107c2c485a5112e 0x26fc46980d5070e 0x266414c81910326))))) (q (q (q (q (w 0xd0c4f288e50d4e 0x1724153884504ba 0xf0c46f850110fa 0x29c42e8d271056) (w 0x29c42e82b3101e 0x29e3288d2e8047 0xd0e2c28d130745 0x8c34e86b913f9)) (q (w 0x173432a8c5493fb 0x315641580230b8e 0x171c2e48d11165d 0x131c2404b2f80a2) (w 0x344606b86de98f7 0x3154693c2750571 0x234a697c9fd17f6 0x173418a86c31a42))) (q (q (w 0x27926a3c0230b92 0x1a4a6a5c333035e 0xb5435c86ab0c56 0x34be6a38d2e9a9b) (w 0x17242d386650685 0x234c1a1c5cb07e6 0x34bc01184911a7a 0x351e159885c9a7b)) (q (w 0x304a69ecd2f1a7a 0x304e27c85c905e6 0x35c06a8d350481 0xa6410881ed027e) (w 0x304c199833513ca 0x21f413e827b004e 0x27f4422825d0046 0x34f469781ad18aa)))) (q (q (q (w 0x17346a683c310ba 0x13e401185c70b92 0xc5460749fd9a7a 0x8c69e84f913fa) (w 0x96c5c240238b92 0x234a4fec27b037a 0x5bc46580a70b36 0x203c152882b014f)) (q (w 0x8e45ad8a16970b 0x9ec4fe8621065a 0x3a42de88df170a 0xbcc01188b50cde) (w 0x2174152882b0786 0x17242e68be3101e 0xbcc01188b50cde 0x17345f149fd8552))) (q (q (w 0x29c13d4b858b92 0x2e14053c8df1452 0x27f401188b50cde 0x2e1640782a51056) (w 0x20ac5c28321014d 0xaa440789fd054a 0x18ec5e683c2814f 0x29c4228023116a)) (q (w 0x6bc13d40a790ba 0x27f612e833313ca 0x1bfe653800d0dfd 0x1eca5c2c2a7014d) (w 0x4dc1e189ab0276 0xe1c02e8bb897c7 0x195c25280ff0aee 0x2f4453846b0962)))))) (q (q (q (q (q (w 0x225c09b85cb0b8e 0x8c45a80b117c6 0x8c45a882b1a86 0x172436686169773) (w 0x14fc21b80510b8e 0x232c15683c31772 0x39413d816702de 0xab4415825d1352)) (q (w 0x22d40538b85108a 0x29c159880f0046 0x14f427988a6814f 0x161c1c38d06970b) (w 0x644469866b0b1e 0x8c45a85cb0b92 0xf0c09b8a2e9773 0x33409e8b84981f))) (q (q (w 0x28bc1e14b858786 0x4fc4d587b29827 0x321a3d9c3c3026e 0x20ac5c287b31826) (w 0x26ae09e83388f67 0x203c1e18bb9036a 0x22d415288450c76 0x18c4a94b858046)) (q (w 0x304c19781c100c2 0x2e1414e829704ca 0x18ec40780a710fa 0x22d441582a5108a) (w 0x1ecc44b8c870046 0x3944158023116a 0x20ac1578023116a 0x5bc1b089f48f67)))) (q (q (q (w 0x1ecc16f80a692a7 0x27d615687b390ba 0x232a5c2c2a70f65 0x9fc307c16f0c1e) (w 0x27d4415825d0162 0x2f8c5174c13814e 0x21146098023116a 0xf1a5f1c3c3170a)) (q (w 0x29c16a805105e6 0x14e21e3c7b3181e 0xe1c48c8479076a 0x6c4335858f12b2) (w 0x27940c88bb911a6 0x17245f18897078e 0x22d443e85cb0b7a 0xf0c5c288450046))) (q (q (w 0x34221dac9f51056 0x1ecc05382d50d9a 0x39440783b5114e 0x1ecc1598023116a) (w 0xed61b0892e814f 0x195434c43c793be 0x16f641585c70b9a 0x18ec1e182d51799)) (q (w 0x21142de8023116a 0x16f642e882b054a 0x27ba2e6c13f18d9 0x16f431dc6f70c4e) (w 0xab42dec3c310ba 0x2564307827c8f67 0xa9c422825d017a 0x203c2de87b31056))))) (q (q (q (q (w 0x12c46a184a28b7b 0x13e42de88a708d6 0x16f60538023116a 0x19442b8460f855e) (w 0x188c13c85668f67 0x20aa43ec9df141e 0xf0c42e860f0c76 0xbcc0c889e48c1f)) (q (w 0x16f4159860e9233 0xabc0c781ca8c1f 0x1dc68e8375078a 0x7241d281ab0916) (w 0x1441f981e303ba 0xc920c7c4b108d6 0x19ac0c78d050566 0x128425188f50c56))) (q (q (w 0x229c23584b109ca 0x79c0f185bd0c1e 0x13e401188b507ee 0x8c45a80e5014e) (w 0x16443328d128047 0x13cc50540a78046 0x1442e385c9027a 0x63e1e180230b22)) (q (w 0x184a0d5c0bf0dbd 0x1442e385c90d9a 0x25620eec0230b22 0x77442e41e382ce) (w 0x166469c418f831e 0x63c45388d30b2a 0x7760118bfb11b6 0x29c1e081c9090d)))) (q (q (q (w 0x2cbc28088df14b2 0x171c2e484c70c2a 0x229c46980510b96 0xf0c0118591031e) (w 0xd0c0b988de80a3 0x14444b817f1056 0x77440783ed108a 0x22d4011859111a6)) (q (w 0x1460ee880f1a8e 0x232c32b81c50ae1 0x129c57c88970b26 0x774407805119ee) (w 0x16440c788a711a6 0x172c5fd88db0046 0x8e2e483f30b8e 0xe3c02080470381))) (q (q (w 0xcec1708d4480a3 0x5ce28f8cca814f 0x5fe19c81130665 0x1ba20c7ca3318f9) (w 0x1aec56241c581ae 0xdb426a8ba08393 0x11ea0eec74b07ca 0x18a20f3c36716a2)) (q (w 0x19944e9434389b2 0x31f424a43c38bda 0xfb628f8abc878b 0x2df21f9c3210aa5) (w 0xfde6a28507042a 0x1fa42a044a78e4a 0x171e1b3847a8b7b 0x2154418817310c1)))))))))) (q (q (q (q (w 0x99e16082668b93 0x6fc0e182110335 0x172e02381be8583 0x1a82307c31516d9) (w 0x66a407c6990cee 0x31740be81c1039a 0xc1c198482b8582 0x5f40e781cd03ea)) (q (w 0xff42a0484598ba 0x225e17d86a290bb 0x20aa453c7750c51 0x1b6c37287190e26) (w 0x232e1ae8cc6916b 0xa742e0819707ca 0xf5c28282fb198a 0xf5e2308499083a))) (q (q (w 0x234e0df8c5d0381 0x236e01283af1569 0x2e34053c0a70671 0x20ba47acb4b11bf) (w 0x24be40a882302e6 0x5bc4fac2df0501 0xa040fd85d49417 0x2be662f879c9467)) (q (w 0x2cbe16e81750501 0x1a9435384d91a51 0x2e9a5a8c6e51a8a 0x35125c2c38f0ea6) (w 0x46403383331a56 0x1bbc5c688f50272 0x2d2c1f083e50eae 0x2e9e15288309743)))) (q (q (w 0x2ea40de4bb981aa 0xa54180872902d6 0x1a8466e861d0cf6 0x1ba41f2841f174e) (w 0x1141f08bb90dca 0x2ea61b48461092a 0x255a5f1c16b0379 0x303e0a38bfb8d96)) (q (w 0x304e2ac82a51432 0x304c62ac2a51079 0x2e8420f8cdd05f6 0x125402284031752) (w 0xd841b488e308c2 0x208c6078a149743 0x156423e84ef1742 0x5d0c46108fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,441397847553171511),(5,17114521813),(6,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(17,235),(23,62871669684270893737582734),(24,8560262142083443769477),(25,125355601207437),(36,1108005919353659542),(37,8191327264454791561351),(40,98531291572679967443910697),(54,65289853509024612403519621),(60,1153061707440578750),(62,515044718053547161498277707908),(69,8560262142083443769513),(72,1153040266158547149),(75,53332622876737),(83,14905541226988472500256),(85,8707908164912011411631),(86,14161494171),(87,7748447747163028619411),(96,1153061709118496990),(99,9076622340864584368191),(103,981897982156210240),(118,972895730301067411),(121,7969961830873688367239),(128,9445881507353758081184),(145,69825498636355),(147,9445795942808658911401),(150,67103426629303556386209934),(151,137454792908861),(154,67103426624814250410000526),(164,70730720642035648543604881),(170,1182075622925584638699248678375628351238979588),(171,27112800355),(172,27381235811),(173,26106167395),(174,26374602851),(185,17114603703),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(191,35738289045525),(197,810742502202318980),(198,1026915284316102788),(199,24483404498134713598263300),(204,1324083581899038726),(205,1324087980348203014),(212,819750800968704134),(213,119989023840511190087385094),(226,123615875086332472095555588),(227,604179122219459154038571679780),(228,1148553160011006142),(235,8302007728900203405472),(238,67792777968065419576748815993490915332),(241,90713400713236),(243,3837377684775725842509),(257,127008023060627),(258,1153052362061512877),(261,1071984268623061157),(266,201218077605937),(274,113260906021007),(275,609136625549358428175966994566),(276,9076770979996205965462),(278,9076798003793396162710),(290,7674633757517434462344),(295,1053948428160475298),(307,14905252968024146075666),(308,262471398990104467993576652804),(309,81919790981188),(311,75566940623001156706558099),(313,9002857884215941685285),(336,9408879931166014644392),(352,88859884907659498210000902),(354,155039394127890),(360,118211795779765),(361,9445881518899099820187),(386,11732696752056584101934),(388,1053948428495978658),(389,9408893426020367302818),(390,106115690905654),(393,16779255996),(396,9408893424920318804130),(399,70126220906302428157116551),(417,441403896880578610),(418,136903627808916),(420,80273342496835),(424,140203102052525),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(437,11953868506667541897220),(438,11953940561512800755716),(447,954875284611965060),(448,1026932878649892996),(449,1026937276696404100),(450,574473094970082798742581878982),(455,1468216364308684806),(456,1468220762757849094),(460,70125667499474967975755911),(465,963883583378350214),(466,1035941177416278150),(467,591805464962424588981524570308),(474,3837377677628765970468),(481,140754603008222),(482,98530922678336388128636934),(483,3837377681477190885412),(486,69823140833611887920095368),(491,4549524899728990187664782655207882526489198596),(493,125909182455989),(496,67),(498,15053020595190753755202),(500,923326993851793540),(501,1153041915627348168),(502,140202833346705),(503,932334193106534532),(505,17114652855),(506,986377388634980484),(507,67133437463521998110997021646119116844),(508,119860593524899),(516,15053034108739421585474),(547,140754267316285),(551,553978492321488928),(576,972888030498160785),(579,118761551593620),(583,1153051261476184212),(590,572008833883758630),(592,999917878962077846),(595,549962109153704294039051458824322597371948),(604,16711868617),(621,52232909922324),(623,8523368657784919367830),(626,999917878962200759),(627,9445746394416463446176),(646,311992929939422362203222278210),(663,137454793040060),(678,1153045214564909201),(681,17114652862),(683,15436906723),(697,1062977070777794724),(700,1416241616446957777358985134688689933623803908),(702,1076488417469587590),(703,1121527164670107874),(705,53332153114677),(708,1071984270166769830),(710,9408879921819226218658),(718,423386197419933718),(734,31435797989182994966487072),(739,454914145604223053),(740,864760404130660406),(741,3837242545447534395399),(742,436884902143926289),(744,200118431940684),(745,200118431940652),(746,200118431744044),(757,201218077605934),(767,1144045712428351662),(773,9445881511201511907504),(775,140203236507841),(797,53332018733109),(806,136904567062696),(831,1751969532534800442),(837,74357940935341590908985522),(843,17181802684),(845,1071984270166614182),(856,1153061708313116862),(857,1153058409375523029),(868,17114775727),(873,99515802632276),(875,1751936540138848260),(876,53332018872340),(877,1769950938648330244),(878,230282539526695494737429979142),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,3318039),(884,1842008532686258180),(885,3984965149814021595204),(886,21763099804354644795244548),(887,3350793),(888,70126147096801536703266948),(891,46733606690866),(892,3186967),(894,3252503),(895,212945636320753039272520499204),(896,16442654804),(897,3350807),(903,3219749),(904,3252517),(906,3350821),(907,3186983),(909,3252519),(911,3350823),(912,1769972931565568044),(913,14646976032994075500562),(914,1783483730447679532),(915,14352044320389790793794),(916,1819512527466643500),(917,1842030525603495980),(921,3350833),(922,14499618272979467206722),(923,14794766178158820032578),(925,3187007),(928,3350847),(929,10773132750418941878293),(931,3252549),(932,3318085),(934,3187015),(936,3252551),(937,3318087),(939,14942340130748496445506),(940,125908377215123),(941,14610298737421724516418),(942,14430150837),(943,127008694149255),(944,1801509128435875898),(945,262470492148165809933201719312),(947,3318097),(950,46733606707253),(951,80273342496875),(952,1837537925454839866),(953,1769983931044282426),(954,1819523526945357882),(955,756685010740740136),(961,21103746020738209601300213889958559748),(962,1026900988382969956),(965,900800198816596040),(966,954843394345042004),(967,864771401797632064),(968,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,126453636186244),(972,1008886589873487968),(973,3984965149811403989012),(977,123709958062273),(978,810728206269186100),(985,1062977070778040484),(988,140202833805519),(990,1148544913740587177),(992,140752857825467),(994,125909182521477),(996,9408893441964896592034),(997,3984965149812410720297),(999,3837377668281373466660),(1000,617050328923709508),(1002,137454054547637),(1004,864760404399259712),(1006,4685909891720273322016),(1008,7969952806079831261316),(1010,9408893441962749108386),(1012,468429892288651341),(1014,468429893160902701),(1015,1153049063056842928),(1017,9261305965378909757502),(1023,3837377668281373466665),(1031,9003074060844937363550),(1037,77380476881317701491212450),(1045,48855051566221677926310734652843802628),(1049,981901280825409620),(1050,1026930674324283433),(1058,52842735608045787679416270799371501572),(1062,2150098844208105591415719610859524),(1070,436899746557763616),(1074,2150098844208105591415721020260358),(1076,8449581680390435315848),(1078,1117012568181407864),(1080,1035953266741813289),(1082,8560329705973257527465),(1083,454893802491289620),(1084,9445764404416053936297),(1085,73753182904657293078077641),(1086,257522056942888122233301475381),(1087,9445804950009323200717),(1088,1153058959936823469),(1090,1116972980930379896),(1092,46734747664437),(1099,572024230267854903),(1107,122106156801986368461291570),(1114,17281992349588679117672921435973140484),(1120,270245118056210477),(1125,1724197958230962281383138372403204),(1129,722988418703555085364703068164),(1133,247610980067397176060280905734),(1135,122106193731489567393259552),(1137,51682885672982),(1138,69825297276990),(1139,1153061708313116883),(1140,959359089606967336),(1141,67624126308374),(1142,51682885394454),(1143,34088551882774),(1144,140754603049173),(1145,50583374045204),(1146,122106193731505510781624352),(1147,140202229817554),(1148,10134519894),(1149,7969952822025367494789),(1150,8053588008),(1151,130304208306228),(1152,130306355789908),(1153,140754066243820),(1154,99517077127208),(1155,12147228712),(1156,8006697641899207491636),(1157,119305065365576),(1158,119305065463880),(1159,140204108685500),(1160,118761551708341),(1161,51682885673030),(1162,1153045214564909257),(1163,9445489639752632795176),(1164,105014568083509),(1165,12950091770787864870978),(1166,977373484559269928),(1167,140204108947644),(1168,17114341557),(1169,1153058410315186389),(1170,12147687464),(1171,1013428673481703560),(1172,81917978796085),(1173,119303454752840),(1174,119303454769224),(1175,810717208602132532),(1176,1099005867797004484),(1177,9003056068993060872393),(1178,977386677893398592),(1179,73753182891143743537709225),(1180,105564458188854),(1181,4295409704),(1182,135255031472338),(1183,572017632124526614),(1184,572017632124526662),(1185,972894631594926281),(1186,977386678698704960),(1187,1144033610820223048),(1188,8053489704),(1189,1153061708715884732),(1190,999917878962102407),(1191,572024229194113079),(1192,2435213424755130548228),(1193,3726625148993387438100),(1194,977380083239551028),(1195,140752589496480),(1196,30240126828564),(1197,96113661366432238636785710),(1198,1116974629257904180),(1199,17181745340),(1200,4295393320),(1201,16442359860),(1202,1143996227424780340),(1203,262470492037476332793191841836),(1204,1148549309572554914),(1205,7933005284632488460420),(1206,9445881513402212679855),(1207,140754267316412),(1208,123314344747336099095494722),(1209,140754267152565),(1210,3579051173861910544396),(1211,9076901584935490994326),(1212,8634058124478226407589),(1213,572008835561603134),(1214,468429891147554852),(1215,117653515960360),(1216,118761551708308),(1217,3624304680),(1218,8560262140434176327816),(1219,7181090856),(1220,17181548732),(1221,9076770979996205916295),(1222,572010484829126688),(1223,810736450055700532),(1224,954851638131720256),(1225,17180762173),(1226,47834460618772),(1227,1013428677844189334),(1228,69825498669118),(1229,1153052362061684944),(1230,122060489244826),(1231,46733808001044),(1232,17181802675),(1233,4685909891719199383574),(1234,35737685082132),(1235,123709957996704),(1236,32989040254996),(1237,53330676531248),(1238,88515048603696),(1239,97317584117820),(1240,136903425425460),(1241,571992890495352870),(1242,9371954918370892693659),(1243,8560320698775009566884),(1244,8560262140434176311432),(1245,8560262144832491298952),(1246,45633759518740),(1247,572010484829143110),(1248,136904768684247),(1249,33551602609416438540681265),(1250,33551602609416438540681262),(1251,1148554810553598168),(1252,572008834085085206),(1253,8560257638483816398993),(1254,8707908163813708046500),(1255,35737685065760),(1256,436900845800923153),(1257,1153061708850118878),(1258,262468981064678267941168398340),(1259,17282012711237326575327518455906025508),(1260,1053946228801650850),(1261,32989040255012),(1262,2150183033198643116711202311913476),(1263,454914145604223049),(1264,123709488275639),(1265,9003056068993060806852),(1266,34088551882790),(1267,8633927509091902857378),(1268,3837377660034230853670),(1269,571992890495377446),(1270,50583239802933),(1271,53332018872373),(1272,896286151345365074),(1273,69822679752751),(1274,35737684967444),(1275,9445881521099734106327),(1276,8412616123095850721344),(1277,77380034150470326601253037),(1278,2398355985748178935849),(1279,1044961022799356068),(1280,100067437764742),(1281,1148555905367113890),(1282,9445804950007846592688),(1283,1035937876733272169),(1284,3726571094801937383432),(1285,454899300049428500),(1286,77375717022305803995357225),(1287,454914145604149268),(1288,3837377677628094857224),(1289,74357940935341591244529842),(1290,8412616116498780954676),(1291,38387896255751704210317356),(1292,8412616117598292582454),(1293,8634116660276118233255),(1294,131404458352762),(1295,9003056068993059692581),(1296,67623992074260),(1297,1099005867797004452),(1298,8560320698775009263749),(1299,108307600261140),(1300,69825297104947),(1301,436895898602676292),(1302,3837377677628564643910),(1303,53332622876704),(1304,609126650398519927660924878935),(1305,13429720619804935880724),(1306,3837161484502867968005),(1307,1148553160883396798),(1308,1153061708850118846),(1309,47834460635158),(1310,633900564823228747904940826758),(1311,65287897829834795034271829),(1312,1121513419298078901),(1313,47833453846550),(1314,114905475432480),(1315,1031443076219043973),(1316,9371909852130196578344),(1317,1148553160883421371),(1318,936841641964216462),(1319,454892702778163205),(1320,46733271162933),(1321,2028404386586195586886435954900998),(1322,292766963879641105),(1323,69823657410009289765077124),(1324,9408911461862038323398),(1325,90713736257556),(1326,633893310382795283698187239574),(1327,118761550553109),(1328,140754267447484),(1329,9002984003701568995476),(1330,486445941139071012),(1331,9445881513402145570985),(1332,1153052362061488304),(1333,7674638264415596716168),(1334,122060287959238),(1335,9003042551046480740557),(1336,9445881521099733999809),(1337,40878426359450087458638502489129926804),(1338,9445746394416463552672),(1339,68915412937760300121620500),(1340,9445746397715736682656),(1341,9445746394417134690464),(1342,1098997070630109317),(1343,7969930299079226622021),(1344,210469755947025351500909035524),(1345,1035937873579024425),(1346,571992890495352854),(1347,9076843046387410083975),(1348,1153051262348460196),(1349,9445881518900173889726),(1350,8523368657784919343254),(1351,8781690634858913120422),(1352,119989355976491107170304004),(1353,127558718603460),(1354,9408911461862038323366),(1355,1040457422433992870),(1356,3837283095438514528273),(1357,1099004218327990436),(1358,134156257820795),(1359,9408893446911222489250),(1360,9371972920119111884869),(1361,1053948428361777314),(1362,9076870068535266418886),(1363,77380661402821424921804962),(1364,77380661348783180349800610),(1365,9261364533069014925476),(1366,9371972920119112179817),(1367,633902378211967181993612247202),(1368,8412616117600708796470),(1369,8412670170691841892436),(1370,247610980104290664207699984388),(1371,1148553160883445982),(1372,8412616116501197168692),(1373,1035941177416278183),(1374,1148541614937079953),(1375,1098995421160833093),(1376,616564265785070720821954609216),(1377,382843355748802580),(1378,1153061708849987774),(1379,9261373529272213880982),(1380,140751247286460),(1381,34088551628819),(1382,544991084745760809),(1383,53332421550148),(1384,69825498669088),(1385,292763115588943889),(1386,727940177163578140033491959814),(1387,17114521790),(1388,140754602877118),(1389,103913848496181),(1390,140753864458427),(1391,7674777876553801015436),(1392,17114521793),(1393,108313439215748),(1394,247725470047715335),(1395,1144034165945630846),(1396,1148524020469465248),(1397,144296507045528899218114112860379381407750),(1398,1098997070630109205),(1399,118211795820692),(1400,118761551708356),(1401,972895730905170070),(1402,1117010915222388856),(1403,69827176046639),(1404,8302034731253358821392),(1405,69825296998447),(1406,8523702334),(1407,972895731106496695),(1408,4021795574921199894572),(1409,4021795576570601553969),(1410,13466600604851732316226),(1411,4021809092317285990449),(1412,13503588686184586002478),(1413,9445795942808591663279),(1414,32038895664264827462058000),(1415,69822948237350),(1416,2287643990610569142309),(1417,4021732513529488326700),(1418,25390246441303524251942918),(1419,9076798001594171465878),(1420,140204243271902),(1421,140204243214558),(1422,140754602934455),(1423,17114579127),(1424,58830852235300),(1425,7379562373944026071057),(1426,140202632470718),(1427,13503588661993182552110),(1428,30239858483222),(1429,247725470584791078),(1430,4949435350481835827335046489514054),(1431,454899300049461268),(1432,9002880402216092729492),(1433,9445701345220747591734),(1434,9445881511203122577584),(1435,70728838970546891768742036),(1436,980480551227314684194674253890),(1437,141299458506806),(1438,468429892825489444),(1439,17247526976),(1440,9076766462650871070886),(1441,9445881510651621875888),(1442,1153024870847905940),(1443,8523702366),(1444,69825297104955),(1445,69825297129531),(1446,17248010304),(1447,28110329535436439895031814),(1448,37269707993553474998644113508798271820652716539908),(1449,9076870067985376272585),(1450,1148544913740849353),(1451,103908211408928),(1452,572024229194244175),(1453,572024229395554336),(1454,108312969494662),(1455,3837107435808439205893),(1456,1026940575633997924),(1457,15369773244),(1458,1040449725718405270),(1459,9076798003793396162695),(1460,17114759356),(1461,17114300597),(1462,1148544913472233662),(1463,1148545463832068262),(1464,105011884277854),(1465,743153319124181060),(1466,9408938480159858024626),(1467,869294795519344656),(1468,217710752022574),(1469,58830852235332),(1470,69826370846779),(1471,698225990771489792647470661644),(1472,1153061708715491501),(1473,1153058959936422061),(1474,4095528504721639063558),(1475,579421832775745762476176982148),(1476,224307821789230),(1477,9408947490108965724326),(1478,14905446628855839596585),(1479,571992890025566240),(1480,9076843046387410460847),(1481,17114243245),(1482,981902380337037398),(1483,35738289135648),(1484,436895898267099168),(1485,292764215503298592),(1486,9408947493957323702462),(1487,21103644601263457654040081686669410348),(1488,2141044420115716223168689061871664493201006612),(1489,134156257820859),(1490,77078097852481246535712930),(1491,105565263495222),(1492,1177092027266588700038258374327048300413637010595789479959),(1493,17181352109),(1494,5192905998787265153306742857629858),(1495,70126220906306276918108296),(1496,8523368657784785150088),(1497,1117012568382709880),(1498,90713736257586),(1499,8523368650087532626056),(1500,7084364923670072844307),(1501,9371702663459204046949),(1502,70730573144651400432124101),(1503,15101264073),(1504,633902378211985201893505482950),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,436900846203641888),(1508,131400163115070),(1509,311992929976338370547801489474),(1510,53330676531260),(1511,609136625549340423124380074134),(1512,8523395679932774949014),(1513,574473094970082794893887996036),(1514,76771438557433324471173196),(1515,968389929234120836),(1516,140754602860749),(1517,936844940499099788),(1518,1153061709118619823),(1519,8560262142083443261511),(1520,1031443076219478164),(1521,3837377657285250457638),(1522,1787954343518199814),(1523,1067478469435760772),(1524,2576128490155799620174094440783916),(1525,1148538315999994054),(1526,140204444541154),(1527,88859257722867340760375319),(1528,9445746394416597770400),(1529,77380661366799225509478562),(1530,122604070322238),(1531,137455329968353),(1532,17181917413),(1533,15101141152),(1534,1067410293070250052),(1535,9076798002144061571255),(1536,17181409453),(1537,1148548762366910654),(1538,7785431311700773118084),(1539,4990042280206309504225034221305990),(1540,609136020532996765652469596294),(1541,141298518982696),(1542,47832447107091),(1543,1843401),(1544,1468234506250543110),(1546,9003074085041173471396),(1547,450660955346235410771977764998),(1548,9076770979996407218326),(1549,16779092156),(1550,4021795574921199894565),(1551,3837377684775725768740),(1552,9445795942809799827632),(1553,9445746397715736633504),(1554,9445746397715669524640),(1555,1153045214162182304),(1556,123709354033333),(1557,887308094182588581),(1558,125908377215157),(1559,1121515068766961797),(1560,1108007568621101266),(1561,1153061707239112879),(1562,140754602811582),(1563,1121520017173315792),(1564,137454792908988),(1565,454896551270432809),(1566,14462468055461750177808),(1567,140752589668568),(1568,1040457421293019305),(1569,118211795853513),(1570,572010484829167681),(1571,9445858999802390913197),(1572,74357719601440902302261449),(1573,1153045214564901065),(1574,47834460618805),(1575,9408884439714182586569),(1576,3837314627233714348040),(1577,15089819494550180372486),(1578,123157449801782),(1579,2089189),(1580,140203572076757),(1581,1148554810553467081),(1582,10773348927599706152964),(1583,123709957603473),(1584,123709756727450),(1585,1013431976379072695),(1586,571992890830938160),(1587,9445854496202495418584),(1588,571992890830938144),(1589,1121520016569286804),(1590,292768063391268881),(1591,1148555360443572414),(1592,77380476926380086715072674),(1593,1153058410180960472),(1594,119311306784854),(1595,16712007895),(1596,391858251249369095),(1597,959377231616049297),(1598,1468218013576126470),(1599,9445687838824677736580),(1600,1153045214162165920),(1601,13429698115552707969092),(1602,81917643235378),(1604,9445881507353825304784),(1605,1040457422434017446),(1606,1098997070629601427),(1607,972865490375475223),(1608,8560262142083443753129),(1609,1148544913942175945),(1610,127558718357668),(1611,1148541614736162970),(1612,1153061706366836926),(1613,1040449725517078678),(1614,574474002033395896488501248134),(1615,7084401001952498221200),(1616,981897982155816976),(1617,1044961022799421613),(1618,1153045214564819104),(1619,10256777048639016419346),(1620,137455329968189),(1621,1040450275608510665),(1622,69826371084375),(1623,589329584920792349826102902918),(1624,3579091739247060246597),(1625,954875284611965093),(1626,11769500150070453567554),(1627,1153061708849987647),(1628,35737685082148),(1629,140754267570237),(1630,17181802557),(1631,140754602959064),(1632,77078097852465303415922850),(1633,7969898756287098962068),(1634,572017629976780822),(1635,23576710133423741717233668),(1636,2576128491667288936085707345477676),(1638,53332622811168),(1639,136903760986196),(1640,19948973304261589440970756),(1641,1031448573777617060),(1642,144294679032498808326202026140991415001134),(1643,1071983720276615337),(1644,8412679160296561352741),(1645,247607956756593339174915981316),(1646,572017631654699070),(1647,1008926177124515936),(1648,1153052362061488329),(1649,262470492037476332790507159556),(1650,122105418783588137889505312),(1651,3837359664329499680836),(1652,1153049063325302960),(1653,454892702778335252),(1654,1153045214095081665),(1655,299614134230816775455837233205),(1656,572004986935435337),(1657,105565801316527),(1658,454896551270432813),(1660,119687567288493311217205314),(1661,8744770122914773704864),(1662,17614096571487847391846150224063021060),(1663,14295834757),(1664,50583374045252),(1665,423386199232012307),(1669,3837377684774920200197),(1670,81917307691044),(1671,9076870067985376362662),(1672,119989097627488584571437060),(1674,262470492037476336092599304198),(1675,53332622811201),(1676,17614096576439607659654618920056406020),(1677,1035941177416278159),(1679,454910297112125460),(1680,9445881521099197178046),(1681,9003074083391570214949),(1682,1643872141999194156),(1683,1116998272919339061),(1685,3837377666631099293704),(1686,604186074354943536044875022504),(1688,69827176308815),(1689,3837377684775725506565),(1691,69826370871355),(1693,17613609726801645310645872814238875652),(1695,108307734503444),(1696,32038674249289998237229062),(1698,14905541226988472623148),(1700,31435797935129352399659049),(1701,19647332235249081842475045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19942fd83231471 0x20dc0b9889a9827 0x332e1f08d14990f 0xf2267bc2a51091) (w 0x132c682c5a508b2 0x218435d8cbe9a0f 0x303c5504cbf928a 0x344e0a389569a13)) (q (w 0x147c4e94d1d8d76 0x347444986650bda 0x15646848d1d8d76 0x11845d0847f06c2) (w 0x2dac5ee89d89a53 0x22f434086650d72 0x2e8469487df118a 0x16941e44ba18046))) (q (q (w 0xe1c68288268793 0x2e844118a150996 0x11fc2ac849506b6 0xa9441b4ba188c2) (w 0x28544c78bfa9a53 0xc9c2ac82ad1046 0x118423f8ba11a5f 0x18a40518cc69743)) (q (w 0x2e842e283df0b86 0x11fc1f0836906c2 0x238c2308495008a 0x20ac09c80669743) (w 0x1c5c38a86ef11ea 0xdb43a2874b0e92 0x23d624a80450806 0x1d6c386871b1055)))) (q (q (q (w 0x16bc30d4d358e4e 0x1a045fc4d398bae 0x20aa6a1c6bb1a7b 0x1c5438f86e901aa) (w 0xe241d78d4787ca 0x2ee65dc8ab49a9b 0x353e314829311a5 0x1ba437281590e26)) (q (w 0x1364152883101aa 0xebc6a3881708c2 0x100c40b8bb90712 0x1c7c4154bb9808a) (w 0x56e0ad81590e1a 0x23d405183af0c52 0x1141f0894f12a2 0x35447a4d47892a))) (q (q (w 0x11420183e1156a 0x351c26c8d4d092a 0x1254022840307c2 0x125447183e11772) (w 0x2f242c448f588c2 0xa5442c859f1793 0x215c42782a51062 0x118424a8387102e)) (q (w 0x1c640cd4d478322 0x3044353419b8e42 0x2e343a9819b05f6 0x8446a38b4b0472) (w 0x9401581c3037e 0x125402288f506c6 0x2b520cdc8e308c2 0x4e433f884503a6))))) (q (q (q (q (w 0xf740338629047e 0x11841c7882b02ae 0x2ad406a87490146 0x1c5c39d83e1008a) (w 0x1bbc38a87450e9a 0x19e201836d0e96 0x56c31484d91a69 0x353a051c8b50146)) (q (w 0x56e0ac871309b2 0x35437486e507ca 0x19c1c483af0146 0x100c1f084611772) (w 0x350c4124067808a 0x362051c823105e 0x1d4c0ab467f8dce 0xf7426c838f0c52))) (q (q (w 0x226c4a38d048dcf 0x2dba377cd1d11ae 0x223c46288bd0b3e 0x6fc0c886ef1176) (w 0x19c1b180250056 0x12541c3835b11c6 0x205a033c19b08c2 0x5f40de419b974e)) (q (w 0xd8c1c48ce28ddf 0x11f4033847e8e2f 0x2052033cba108c2 0x2116156873b854e) (w 0x1b9c68a841f19b9 0xac0df82950526 0x11406a88db156a 0x1b940ad46e78806)))) (q (q (q (w 0x11841b187170dd2 0x100c02280d511b6 0x125442286e702b7 0x1e8a373c8e308c2) (w 0x207441784cb0a3e 0x56c156882311eb 0x12541f086e7108a 0x11fc03388e308c2)) (q (w 0x19e5d0846108fa 0x23245a38d4311b9 0x19e5d08067117e 0x1c920adc6e916a1) (w 0x6bc2b246e797c6 0x98c16382970c3a 0x251e5c6832d065e 0xccc56ac2bf0c51))) (q (q (w 0xa54149855d0e52 0x251c0e081c30326 0x3624a3cd2b0baa 0x25c44ee87030006) (w 0x2d46275840307c2 0x118423e84f300cd 0x2e860d3858a80cf 0x1a5c5a285cf16e5)) (q (w 0x9a605d826896e7 0x2fec4278bb98712 0x114033809f07c2 0x2d1c4718461092a) (w 0x2d7a5f1c855028e 0x2ec4a84b5f8042 0x1254022809f07c2 0x19c608c8e308c2)))))) (q (q (q (q (q (w 0x8401381c29a3b 0x1a9c20f82689a6b 0x11404f83e105f6 0x2d1c4718461092a) (w 0x2f8e0338be31a3a 0x27c69a867f1719 0x32fa33fc951008a 0xf8442a885b1772)) (q (w 0x118424a8045013e 0xfb43d34bb991c6 0x17142e1862887db 0x1b044ab83ec8f4f) (w 0x2dbe2d28b6e87db 0x51c1c48bfb1135 0x347646288dd04d2 0xe241348b7b1191))) (q (q (w 0x1aec23c8d3d07da 0x11404f823f028e 0x1c940b5815887db 0x1dd43d381bd0c52) (w 0xbd417c8291052a 0x47408a84610662 0x1b9436f86e909de 0xcc6022809f0176)) (q (w 0x34741f688bf19c9 0x2ec372811d022a 0x12541988045013e 0x30441f088e308c2) (w 0xfb60338be31772 0x25425f1c275055a 0x353624a8d1d808a 0x2fec4fc4d4f87c2)))) (q (q (q (w 0x21540a38d518ab2 0xebc4a28a3e9aa7 0x118424a847b00ba 0x18a433c8716947f) (w 0x351c149815906ba 0x11ec6a98c5d037e 0x11437287130dd2 0x216c4718461092a)) (q (w 0x351e42a8147147e 0xf7433c85eb0d51 0x1c5c5d4836c87bb 0xa404f86e90e96) (w 0x1141f08be308f6 0x19c4718461092a 0x232a354c85b04ea 0xa541ee86a907aa))) (q (q (w 0x28fc6a381c10326 0x1ba43c48855028e 0xf8424a80451a9e 0x27c5f1847b0052) (w 0x118413a806711c6 0xbec5c6817e8d53 0xf92465cb471696 0x232c3544a3f86ba)) (q (w 0xa404f86e51a9e 0x1141f08be308f6 0x19c4718461092a 0x11846a646a984ea) (w 0x1c92465c3e111c6 0xab43544235846a 0x64c14a83dc8d53 0xd841ae88d30e2e))))) (q (q (q (q (w 0x1b9438986e90f12 0x238c2308495008a 0x5a416e82809753 0x70c1948a2897c7) (w 0x94015827f0502 0xf8405f8a809a8f 0x100c6a3815a9503 0x19fa0adc47f17c6)) (q (w 0x2d2c04f804507c2 0x351e14682b88cff 0x19c41488170cfe 0x118424a86a90ce2) (w 0x7bc140467f91c6 0x19e41f24d4d82d2 0x353e35386a5083e 0x215a6a9c3e112a1))) (q (q (w 0x5bc16a86f716c6 0x232c130827f04fa 0x74c17f83dc9aab 0x1e2455a85790e2e) (w 0x2564374816f02d2 0x1254022825d01aa 0x11f423f840311c6 0x98437b43dd88c2)) (q (w 0xf746aa885502b6 0x238c24a804507c2 0x1e26230847d168e 0x215442b82d516c5) (w 0x5b41b4815b0502 0x11f423f87890006 0x118424a804507c2 0x351a0adcb4711c6)))) (q (q (q (w 0x2a0435487898ce2 0x1254022867f02b6 0x22d20adc8e308c2 0x2ea233fc02906c2) (w 0x22d62308495075e 0xdb45d4c3d5198d 0x1ba43a58d2f116a 0x125402283e10052)) (q (w 0x238c04f882908c2 0x1aa40ad80670e76 0xe245fd881c8e77 0x125402283e104d2) (w 0x238c04f882908c2 0x208c4c7873b08f6 0xc9c354846100ce 0x28cc3cd46a982b6))) (q (q (w 0x5b41ee473b82de 0x20fa3a5c95907bb 0xb545b18a33854e 0x9fc13e816f17f7) (w 0xa02465c8cb04c2 0x232c0b6836917f6 0xf72465c46108fe 0x232c12e89590f4e)) (q (w 0xb021eec3e108c2 0x23c37648cb875e 0x2832697c1c317f7 0x5a42bc4a0d86c2) (w 0x2f41ee4d4784ba 0x20f21eec6a902b6 0xf843a58d55854e 0x5bc6a3474b917e))))))) (q (q (q (q (q (q (w 0xf7405e874a9a8f 0xb020adc15b0d52 0x8446a687250e36 0x16e040805a87bb) (w 0x22d420b83fd0885 0x1da423d85390276 0xf8437484f3145e 0x118424a8045168e)) (q (w 0x110e60888e3013e 0x13c4353841f1385 0x6fc23d8acf052a 0x8401480271a6a) (w 0xf840338c110886 0x2d1c230849511c6 0xaf4352444382b6 0x27bc22142bd8cf6))) (q (q (w 0x28620adc15b08c2 0x2962221c8491a7a 0x1aa62cd85ed0aaa 0x20fc45d8173119d) (w 0x2ad427787168e97 0x100c1f0816d02de 0x1e6c3f685d48ed3 0x1dfc38c88cb156a)) (q (w 0x11fc20186e90db6 0x118424a804508fa 0x9fc312828111c6 0x6fc1ee81c2916b) (w 0x9fc12f88b5004a 0x11f423f83e10ed2 0x238c2308495008a 0x1da63288a9a87bb)))) (q (q (q (w 0x22d61c4875702ad 0x243c465c2a71091 0xb542e4874b0ca2 0x22d43ab88a68b93) (w 0x1bdc2e448a78712 0x98413f827d02de 0x350c46443dd87ba 0x16fc45f88dd0f36)) (q (w 0xf760ad806707ba 0x8d22dfc8cb10c1 0x16bc2b942358476 0xa9c42b423b8bae) (w 0x1bb40df45c9907e 0x1b7c39282350422 0xebc33f48cb87c2 0x66e422819a8cff))) (q (q (w 0x213c42c89451a09 0x341c413484590aa 0x25161ad8823142a 0x702163c61d058d) (w 0x20a413449c397f6 0x2a6e04f8d529433 0xf725fdc495008a 0xf844e143dd9822)) (q (w 0x1c5c0ab83429387 0x11f423f816f0806 0x118412e87a712b2 0x11fc2018ab48687) (w 0xafc3b84c1188fa 0x32fc42a4d0589b2 0x2fc0b68958997f 0x21dc1a18c109a0f))))) (q (q (q (q (w 0xd0e68386e508c2 0xd0a51fca3f08f5 0xf846974343817a 0x3541f083429a5f) (w 0x147c554434381ae 0x8c46787e3118e 0x11ec3d382689a9b 0x70c0de83af0526)) (q (w 0x3566156885a9aaf 0x2dec1344d5b9052 0x2ad26aec36113be 0x357e23d8ba99752) (w 0x29c26b0c66514e1 0x1f54348882f0c56 0x231449088228fab 0x2ee433b87d51ac7))) (q (q (w 0x15842ad847b0c52 0xf8423086ed0386 0x45404745618b9e 0xb0c314408f8236) (w 0x208a3eac2970587 0x359e42a8d65855a 0x211642282ad1289 0x18a40a082c50249)) (q (w 0x23414a82930666 0x11ec1d783ab11a6 0x7340e8807f04d2 0x355c0be81f503ee) (w 0x1b7c38587050dea 0x1bd61f086e50e26 0x18a45c6867d0e2d 0xd7446982930f4e)))) (q (q (q (w 0xc9c1f6847b075e 0x1b940ab86f50e26 0xd0c033838907c2 0x238c06a80d7092a) (w 0x4924a2c46107ba 0x7bc0f88d578282 0xb1433e8725046a 0x234c0c982930c52)) (q (w 0x11ec1d7835d0e2e 0x1bd44a28d5b04d2 0xd0c033838902ae 0x1c2c3828461092a) (w 0x35437287130dbe 0xf7447180d707c2 0xc9c1f68d5e8cfb 0x19f406b80d507c2))) (q (q (w 0x238c23084950686 0xf845d443ed87ba 0x1a043628d608deb 0xab44178705904e) (w 0x359c37a847b1772 0x35c06a867d07da 0x118424a834300ce 0xfb61ee815b11c6)) (q (w 0x19f623083891ab9 0xf8406a80d7198e 0x118424a834300ce 0x1c2e1f683dd11c6) (w 0xa5417c82f50dcd 0x1c2c1ef884502fe 0x156436f838706b6 0xd0c03383ed0cfa)))))) (q (q (q (q (q (w 0x35406b8461092a 0x1b9e1f083dd11c6 0x158439282c70ac5 0x64c14a829302d6) (w 0x23c4e18d2f169a 0xcc413484170842 0x47408d810f022a 0x1b7c373847b16f6)) (q (w 0xd0c03383ed0cfa 0x35c230849502b6 0xf841ee88e301aa 0xcd40858946811f) (w 0x2e3437682f505b2 0x1ba43bf86e5047e 0x331c1ef884507c2 0x15641c3835b06ce))) (q (q (w 0xd0c03383ed0cfa 0x35406b8461092a 0x23c1f083dd11c6 0x359c15688f4811f) (w 0x47408a8ce51772 0x1b94047847b16f6 0xd0c03383ed0cfa 0x35c230849502b6)) (q (w 0xf841ee88e301aa 0x12541a180670176 0x23e23083dd11c6 0x9f2087cd3d10ad) (w 0x1c5c13088a715aa 0x28d208dc461116a 0x18a20adcab511b6 0x8ec42742c782ae)))) (q (q (q (w 0xd0e2c1808e8663 0xf764178c571049 0x21821efc4f3011d 0x2d341ee8973021e) (w 0x11465886f4821f 0x27c23d84950052 0x19c047846111c6 0x1cea1f6c3df0686)) (q (w 0xda413086e90efe 0x158618a85528843 0x8c40b87c7166d 0x1b9e2b088268cfb) (w 0x1ba43aa8c7d0a71 0x11ec1b483e1008a 0x27c24a83df13be 0x23c1f6834300ce))) (q (q (w 0x2e32033c8e308c2 0xe3408d408f84be 0x315c58f883e8237 0x9fa1efc4f90687) (w 0x40b6815b011e 0xe08d89dd0006 0x46e16a8a5b1511 0x56e2eb8b630d96)) (q (w 0x46e2eb811b12bd 0x1a6413f863d1a45 0x1b7406c82d504c2 0x366328835b07c2) (w 0x401f83bd06d9 0x366201849301b2 0x1d1c06c80030931 0x14cc67c87570dfa))))) (q (q (q (q (w 0x175c0ad88c509fe 0xd6c1ef88dd119e 0x11f423f84db0806 0x1c5a001c3e108c2) (w 0x308a06cc35d071a 0x2f400143ed8996 0x2c7441e400380ce 0x172e02085ca8deb)) (q (w 0x1ae458e83c31081 0xfc0df43c389f2 0x172e2e584990086 0xe00180bd1415) (w 0xb7c37b808f0665 0x232237ec7571a8a 0x100c37e88bf02b6 0x11f423f8be306b6))) (q (q (w 0x2fe43418ca082b7 0x317c2a587af0896 0x56a37ec6cb028e 0x14042828507017a) (w 0x11841f0800300ce 0xf9459e85c682b7 0x2fc05b86e90b8f 0x5bc5058b210b96)) (q (w 0xc282850702b6 0xe03383e108c2 0x16fa0adc11b0b91 0x1b3442a43df87be) (w 0xd6c0ad85c98d96 0xf7c28080bd08fe 0x2cf4210415b88c2 0x5bc23e847f04fe)))) (q (q (q (w 0xc1e185be87bf 0x141c2e3442180ce 0xf7c62984210a0a 0x56c0b78b210b96) (w 0x19c1f084610006 0x56e37a88c48007 0x21521efc6cf1189 0x2182210c6bd0d76)) (q (w 0x9f21efc42107be 0xb8c14044219952 0x35405245c782d2 0x351c3b082c6814b) (w 0x444052800d0dca 0x31e43d38d0705b6 0x11f412e827d09b6 0x15d2163c95908c2))) (q (q (w 0xcc442b45758ca2 0x1bd62f68d208663 0x19c1f080bd058d 0x2f44ac42c78006) (w 0xe00182c702de 0x19942aa85ed1a1d 0xe3403083ba858f 0x12641d7882a8e17)) (q (w 0x1d8669e8cf68e2f 0x1dfe35c86cb1189 0x1d2e497874b0ec2 0x33cc342815f13cd) (w 0x194434b86911512 0x1d86011882511fe 0x2a22415c2a5107d 0xd6c5b185d70506)))))))) (q (q (q (q (q (q (q (w 0xd6c3b0882b18aa 0x1b2c4114761864e 0x8fc09c80a6908b 0x236e3658c54814f) (w 0x11fc0018761108a 0x1d24389476188c2 0x10c1de88d306da 0x107420c8499007e)) (q (w 0x10c24c47498002 0x1c4c1c6806111a6 0x43a4875713ba 0x2516153881691eb) (w 0xf6c4184947902a 0x251c152883f107a 0x33da1edc0030ec2 0x140427c83dd0686))) (q (q (w 0xc03383db0687 0x1c4c38e871687b7 0x19fc24c4717813e 0xa41f0846112a2) (w 0xd7447a87570e2e 0x19fe1f084610052 0x317c21b8a990f39 0xfb440e867f0a96)) (q (w 0x51c41484f9108a 0x1d2c28385051046 0x1d8631e856e8e2f 0x19fc0a383ed106d) (w 0x13e41528843107a 0x20f233fc5070a0a 0x236c33f49478d96 0x254605a82688cff)))) (q (q (q (w 0xfb44a8870b106d 0xa94421883d028e 0x118423d84f907c2 0x1d2c283867f11b6) (w 0xf6c00180670e2e 0xd0e00180670686 0xf6e3ab80a715f1 0x13e40a380a30a0e)) (q (w 0x100c26d88291046 0x19fe230847d08fe 0x22d438bc69f0c51 0x35413284990532) (w 0x20bc28383e50dd2 0x132c40e83630e0a 0x23d433f88170f46 0x13e41f088231052))) (q (q (w 0x11f423f840309b6 0x17ec55b467f88c2 0x3532382c9d90cca 0x1a54348820d17f2) (w 0x22ea106c6550d02 0x1a0435c820d17f2 0x1d2e2cd856e841b 0x233c46b85550bae)) (q (w 0x1bf246dc655041a 0x2b2a37ec147194a 0xfdc5c649c381aa 0xac01281c30472) (w 0x1d5c1f287870dd2 0x270c57e850711ea 0xfde1ad88db05f6 0x247c3e3870510b1))))) (q (q (q (q (w 0x1c1601186551242 0x1c5e13287171385 0x25cc34885d710ad 0xa4c24c49e78caa) (w 0xd8c01281bf071e 0x1c5c31486e90056 0x28d6283846102ae 0x1ba40158025037d)) (q (w 0x17244f34025981a 0x1d3c51a867713cf 0x23d43ab873507ca 0x356428383e108c2) (w 0x136c33f83f711b6 0x11f423f840306b6 0x209a1fbc3e108c2 0x136e412882f058e))) (q (q (w 0x19fe01480d9198d 0x215251ac2ad10c1 0x1044694a5b855a 0x126256ac1971597) (w 0x1b6c06b81971596 0x1e241a1470f8e1e 0x1d341c74789864e 0xdb438a874515aa)) (q (w 0x7761ec83e303ba 0xe3a3a6c35b11b5 0x50c07f48db86ba 0x1e22268c4d10f5a) (w 0x13dc5ea474d8e9a 0x2b2e26a841d041a 0x142c3b580bb0e1d 0x2b2c24c809f09aa)))) (q (q (q (w 0xfdc23083e108f6 0x2314607889a95f3 0x2be420c83b7041a 0x11843a6847b1596) (w 0x1e2403380030686 0xa740cb86e8841b 0xf5e17d89c307ae 0x85425385c50d45)) (q (w 0x1b940bf82330472 0x1e041eb80d70dbe 0xf8423080290e1e 0x129e17d89c30a0e) (w 0x1d3608e81150669 0x118417d84a708f6 0xc1a1820d07ee 0xab442c420d80ce))) (q (q (w 0x28d452d8d4d058e 0x1c940f583df09b6 0x234c13181910326 0x1b5c0ac870d0c52) (w 0xe341d786e90dbe 0x142c1f184dd03ba 0xf84230870f0ed6 0xebe51a882e83bb)) (q (w 0x77601480b503b9 0x2ada1f1c6e7102d 0xf8a253c6650bda 0x17403284d10e0a) (w 0xea414988d307c7 0xf6426e8ab50c52 0x1dac0ac870d0a16 0x35c38786e90dae)))))) (q (q (q (q (q (w 0x77424c80d3013e 0xf84230849108ee 0x2c41d7802909f2 0xea41f18c5083bb) (w 0x1264069809f156a 0x7741ea841d0e92 0x11842488477075e 0xa405884f907c2)) (q (w 0xf662aa874a83bb 0x209441388ff0ca2 0xc2e011830a87c7 0xc220f4c02303d1) (w 0x8c55443098046 0xc66011831889a3 0x276226dc0231545 0x8c55744dd8046))) (q (q (w 0x4601180108a17 0x6a00bc023002d 0x8c0a4401b8046 0x1b9e01187e48293) (w 0x2eb23a4c0230f91 0x8c40d474b8046 0x1e260118ba48ed7 0x93a3e4c0231779)) (q (w 0x8c54f424f8046 0x206e0118b868fcb 0x2fca4ecc02318e1 0x8c4bc4a358046) (w 0x286e0118a1a92f3 0x2c32011c0231981 0x1c44594823503da 0x172c56a805104c6)))) (q (q (q (w 0x1d3c33f80d918f2 0x296e01484610e1e 0x55c3a988db0ead 0x356452d80070e2e) (w 0xd6c1f0846107c6 0x77424985070a0a 0x43a0eec67107ee 0xc10683af0d02)) (q (w 0xf8450c410f835a 0x9a21d7c0d7013e 0x27c06b83af1ab2 0xfdc10683e10932) (w 0x19c08785070006 0x11840d6834308f6 0xf84385895084d3 0x18a41478cc4875f))) (q (q (w 0x5743c386770bd6 0x2ca43a7875313ce 0x9c69a838f037e 0x1c9238bc0010042) (w 0x98c3888b2903da 0x31e42e58ad500a2 0x1c5c3878cc70e9e 0x43c28383e1075e)) (q (w 0x9a4249846108f6 0xd0c1fb820d1ab2 0x2d40d680670006 0x19c1a1800307ee) (w 0x2a6437e4269835a 0x152c2658437103a 0x205c4c786cf0f46 0xc27c82691046))))) (q (q (q (q (w 0x9a60d68067041a 0x1bb40da8b0f0469 0x355a0dac3e10dbe 0xb14465823503de) (w 0x234c14986290cf6 0x1c1c36f8c5d036a 0xf8436b870d001a 0x34bc08981fc836b)) (q (w 0x64c0d8807f0e52 0x18a433d869f052e 0xcc20fec3e10dca 0xa4c0de81671662) (w 0x502198c65504b6 0x7d403f8125011a 0x70c0e085790326 0x18a40fe867b058a))) (q (q (w 0x101420381b50662 0x35641f283fd06ba 0x1ba423c835b0162 0xa404f800d0e0e) (w 0x1c240ac83e307c2 0x35c38786e90de6 0xa40ee8499013e 0xf84230826906b6)) (q (w 0x834001834307ee 0x19c08785070a0a 0x98c3ea407f835a 0x8d41988628811b) (w 0x234c376808d0ee2 0x1b5c38686df0dd2 0x90c0e1408d87c2 0x5f4092813b0dda)))) (q (q (q (w 0x1dc416281cf057e 0x2340c982930c52 0x1c3400687070dd2 0xd7420383e10dae) (w 0x19fc0ac83e50932 0x13ec28084ff0dd2 0xd6c058806700fe 0xa4387872f08f2)) (q (w 0x6b41f080030686 0x296c24c400d88c2 0xc230800d01ae 0x13ec27f834307c2) (w 0x35640d6806700fe 0x20bc3078826801b 0xc14314408d902e 0x1d3c3aa815d0e82))) (q (q (w 0x22d416188a6821f 0x64c087838f06ba 0x30344e184990f4e 0x3400380d50142) (w 0xf840018461011a 0x140427f834309f2 0x6b4033807f09f6 0x43e279847a801b)) (q (w 0x1b6403f8461001a 0xf92006c07f08c2 0xf84374813d10ba 0xcb402841258052) (w 0xa741fe835d0a82 0x35c0cb88f50932 0x1184387874f024a 0x13fc1a183e10006))))))) (q (q (q (q (q (q (w 0x340d6806709f6 0x506014847900fe 0x5760ae87730c51 0x1d3c1c7835d114d) (w 0x270c24c82f502ba 0x50400380d50142 0x13fc1a183e108c2 0x19c03f84fb0a02)) (q (w 0x2c6a050c00d035a 0x50646e88d10cca 0x1dd419c828f0c51 0x43a004c009171a) (w 0x14040a084610142 0x6b403384f900fe 0x339400480248143 0x25c43ab88f502ae))) (q (q (w 0x11f423f853509e2 0xc23081410142 0x13fc1a184f907c2 0x6b403384fb0a02) (w 0x1262004c07f001a 0x2af43ce400d871e 0x1fe36083ec804b 0x2860d680030335)) (q (w 0x1e92087cc551045 0xbe439441578022 0x964c7802482bb 0x1fe424807f106d) (w 0x3600380d50019 0x5ac02882130e51 0x172c24c8263053a 0x1b7c06b8c79032e)))) (q (q (q (w 0x33e43ab8751001a 0x232006c4ff09f6 0x1414028ccbf055a 0x35424c841d1a2a) (w 0x13e41f08461000e 0x3427c8050811b 0x11ec1b383e106d2 0x284004846113be)) (q (w 0x1460d680670006 0xa740b583011991 0x31e40cb85cb04c6 0x1d6c36f817d81ae) (w 0x23402885050a0e 0x11ec1b48367001a 0x19c23080a113be 0x240d683e10006))) (q (q (w 0x2366b1885480a3 0x11fa0cbc4f300a1 0x2a6401241b592a2 0x132c21b881d142a) (w 0x20bc1ef87a30a96 0x19c27c8153055a 0x65c04680090ab2 0x2182012c1ad0006)) (q (w 0x23401288170e0a 0x19c0cb84f90006 0x5f44a84025835a 0x28541d78a76811b) (w 0x208c3d184cb103a 0x156427c8003055a 0x141c0cb800900a2 0x5f60d68067004a))))) (q (q (q (q (w 0x21540a38d510011 0x2320bec19702fa 0x94283805107c2 0x5f423f81ad00ce) (w 0x13dc00480a108c2 0x345424c402580a2 0x113a028c3e11536 0x2e5a046c77505b2)) (q (w 0x234314872304ce 0x1c2e5855d027a 0xd9c67c875700a2 0x11f44ef847b06d2) (w 0x241f0800308c2 0x19c27d850109fe 0x1462798025035a 0x11ec1b483670019))) (q (q (w 0xf84033846113be 0x13cc02881ad0012 0x14635d8914801b 0x236008801b0f29) (w 0x321c265805119ed 0x19c27c8003021e 0x11840d689df001a 0x34001892f0012)) (q (w 0x303c41b40a1835a 0xa94004846113be 0x1e72087c00d18aa 0x38c2658481014e) (w 0x43c4118815103a 0x28428285070eae 0x277c23d80b106ce 0xc033846108fa)))) (q (q (q (w 0x6b4012800907c2 0x1b9c46240a1801a 0x1fa087c83d0fbe 0x107420c8147145a) (w 0x13dc27c83e11796 0x2408782a509aa 0x19c27c800d0142 0x34001892f035a)) (q (w 0x52c62f407f835a 0xa9462f879e821f 0x13dc3ab80a7028e 0x3427c83e118aa) (w 0x19c28380a109aa 0x29e012807f035a 0x208c0a384f707b5 0x135403f8507014e))) (q (q (w 0x13e41f080030142 0x340d6802500ce 0x1ae45c984d080ff 0x19c27c88bd0143) (w 0x6b400188230fbe 0x1e5a053c00d118a 0x52e008801b002e 0x5f60a386cb07d9)) (q (w 0xfb444941979136 0x13e40a386bb094e 0x277c03384f9032e 0x6b423080a70012) (w 0x1f7c27c80a0814f 0x28641188bd118a 0x199419187e709b9 0x152c3018ab70d62)))))) (q (q (q (q (q (w 0x1aec348891f028e 0x65a0e7c6810caa 0x107420c8d09076e 0xf840e784f71796) (w 0x13542ac800d0142 0x19c27c8009014e 0x209a053c1ad0006 0x284053882f094e)) (q (w 0x6b403384f90006 0x34641eb400d801a 0x241f0836906ce 0x270c03385070a0a) (w 0x6b4012800d05f6 0x1d3423f400980fe 0x3417d800908f6 0x26230802500fe))) (q (q (w 0x6b403384f90281 0x225c421400d8012 0x17042e28d59054a 0xc0048829001a) (w 0x97463c4003835a 0x107420c83b68013 0x960048c52801b 0x19e00d801702ad)) (q (w 0x1fe008801b0eed 0x30ca050cbdd0a15 0x50626e80a78646 0x4ca0abc32303d1) (w 0x2260708089025a 0xc23089ed12c1 0x962308024825b 0xce436f80d71651)))) (q (q (q (w 0x330a0cbc2f91386 0x7b419941cf8996 0x1ca20eec27b14a6 0x32520fec2d705ba) (w 0x7b44eb420d8b62 0x98c4b387ed0676 0x65c0928c790c4a 0xc3fc813d016a)) (q (w 0x13ec27f88f30052 0x4b423d836719f2 0x65e15783e108c2 0x35c4ee838d0931) (w 0x2d42a0812507fa 0xf8400187f9027a 0x11ec01484fb09fe 0x65c09688f308c2))) (q (q (w 0x132c0284197855e 0x204c403880100a3 0xabc0cb84f90006 0x8d6230847b06c2) (w 0x1a0435d814114c1 0x1eec40988071012 0x8d415784f90006 0x20520cbc2a5032e)) (q (w 0xe1c1e642358c76 0x35c21b8499104e 0x2854092854100ee 0x9409e80b50fee) (w 0x14001836707ca 0x65c23e847b06b6 0x4b427d84ff08c2 0x9431d8824804b))))) (q (q (q (q (w 0x960968197046a 0x18ec092c35b07c5 0x65c23d80250ab2 0x110a012c461025a) (w 0x2052096c5490996 0x11840cb847d017a 0x208c0288a14846b 0x11f423d80bd09f2)) (q (w 0x1460128461032e 0x940cb85590145 0x350c403424380a2 0xb545da42678006) (w 0x99c35c8a61041a 0x8d4028824304ba 0x11ec1ad8681004a 0x2f4417402588c2))) (q (q (w 0x118423e802500a3 0x13e458f8025832e 0x65c1548812832f 0x2daa012c003004a) (w 0x260a0a0c6b90282 0xabc40341978006 0x90e3dd8140846b 0x99e27c8003055e)) (q (w 0x1a0435c80c1104d 0x7a2133c26709f2 0x20f2134c247049a 0x1ae40ad428f8552) (w 0x13cc012415b89f2 0x21520adc15b0527 0x97437b82bf8566 0xc149880702b6)))) (q (q (q (w 0xc49d415b84ce 0xb0e0a3815a8527 0xb1600181730ff1 0xb1415486bb0259) (w 0x13e423082c31112 0x5ea096c15b04ce 0x1dc438686290aba 0xb8c05286e90dae)) (q (w 0x11fc01582db0222 0x1405e895904fa 0x4b4146800904ba 0x1354001846104ce) (w 0xc5c0f44025804a 0x310446b4111863a 0x56e1548848825b 0x94133c0031026))) (q (q (w 0xb1615988608587 0xc182c2af1025 0xabc4174317804a 0x97437b82c48663) (w 0x204c1618317105e 0xf3a012c003004a 0x27bc4b042c38b72 0xd0e0018461062f)) (q (w 0x1ba42ae8d050c51 0xf3611084dc875f 0xf5e292852d019d 0xf6e34085dd0d21) (w 0x9fc13e8a4f075d 0xa943fb43af88fe 0x11454043df8ff2 0x24642a943e3892a))))))))) (q (q (q (q (q (q (q (q (w 0x25c1a143f796de 0xc4b04343804a 0x14942968cde880b 0x8d60018234880f) (w 0x8d4157851f0485 0x28a11ac3430006 0x73c40e846113be 0x34c23e81470162)) (q (w 0x8d43fb882311c6 0x941a1800308c2 0x73e28f81408147 0x11841c480d90369) (w 0x1254265881d09de 0x35c28f81470a92 0x1aec471819701aa 0xf8405182351046))) (q (q (w 0x28e1a1802508c2 0x201a0dac02b1821 0xebc0da4235857e 0x6d623f847d04fe) (w 0x28a121c2dd19e9 0xebc66d4343817a 0x11f423f802b03ea 0x238c06a895904fa)) (q (w 0xd0c149825d0012 0x28c012800308c2 0x934309429387c2 0x1b721d7c5a70bda) (w 0x110e02283e105be 0x113e230847f08fa 0x29d403fc01700fd 0x23600b808c894f)))) (q (q (q (w 0x12522aec2a9106d 0xd0c01288e3089e 0x28e051829308c2 0xe1c1d4812d1541) (w 0xc0518304825b 0xc1605180510527 0x6d2133c0a304cd 0x221c133825d01aa)) (q (w 0x238c2308495008a 0x940518293105e 0x59c2ba41b5860a 0x21242d0855512b2) (w 0xea40968aa111ae 0xc1423f835b036a 0x204c149882f092a 0xc23080250146))) (q (q (w 0x28e10b8198804b 0xa6414d83010331 0x25443748a3e825b 0x15aa0dac0bb016a) (w 0x16c430942678b9e 0x2e22149c82511fe 0x11c182c1990e3e 0x1264662829d0432)) (q (w 0x9417d850708c2 0x841dd429d8006 0x33f21a1c36308fe 0x6d423f444f86c6) (w 0x5f440081b5889e 0x141427c87fd08c2 0x9428088070a0e 0x270c14e80d70006))))) (q (q (q (q (w 0x94202898305f6 0x86418245758006 0xbec353849d083e 0x118424a80450006) (w 0x260c2bcc02511c6 0x15d620280030aea 0x6d233fc1ed0675 0x9417d89c308c2)) (q (w 0x15d20dac0d7080a 0x86c2f54575855e 0x6d40be881c8ddb 0x1414283829d1046) (w 0x65c2bc84f90a02 0x9420285751032 0x152a0cbcc4d02fb 0xef20dac6cb0896))) (q (q (w 0x48401f8139088a 0x36408181f70932 0x98412f817b089e 0x118416f86f70502) (w 0x11e4280817d0006 0x1cdc38387350eca 0x141420183e50e2a 0xd8c1a580250a0e)) (q (w 0x2bdc199412186c2 0xdb45978d451992 0xa04310825f0056 0x5f409082df0dee) (w 0x1c9c3a2875708f2 0x9428285070806 0x65c49d89ed0696 0x4860be800308c2)))) (q (q (q (w 0x125405b80bf1a39 0x11841f088e308fe 0x1d820cbc12102fa 0x2fe42d885d70ca2) (w 0x1184221849483ef 0x24ec0be812111c6 0x238a0cbc1970006 0x118423e812107c6)) (q (w 0x33d2090c17d032e 0x1024314815919de 0x85c34f82ff0e42 0xa6c14c87190e3e) (w 0x9742308493025a 0x566283828d000a 0x113c1f283ff076d 0x12641a180d50dd2))) (q (q (w 0x1184004800302b2 0x5f4090828d000a 0x56601285070a0a 0x4b438e8753071d) (w 0x338a096c5070926 0x11fc13f84030056 0x4b424c80d5017a 0xc282850702b2)) (q (w 0x14230800904ba 0x4840be8025051a 0x1c941808d4e825b 0xac0fa86e90dbe) (w 0x100c36e827f057a 0x238c06a888908f2 0x2412e812d1226 0x94146800508c2)))))) (q (q (q (q (q (w 0x11844f6812102fa 0x93c1a3402582fa 0x203415788288243 0x261a096c0250006) (w 0x1714314825d0006 0x9409685c308c2 0x960c089fe8007 0x153a096c5f10b0d)) (q (w 0x21b20acc6cb08ba 0x14740da417d8a3a 0x6d6292886c832f 0x15c210bc6cb17f1) (w 0x1e5214ec5d70b62 0x179c2c3434381ba 0x6141bf43638d46 0xe3e553850a86db))) (q (q (w 0xf8e0d680031291 0xffe2fc8665156d 0x10162ec83710ae5 0x6d2221c5550539) (w 0xc6c13441b58a5a 0x7a450d812c88f3 0x2a12249c63d0d0a 0x179c2c4450b84ba)) (q (w 0x15e61c68ce28aeb 0xa6a1a1c0e10685 0x6b447e45c38322 0xf161e285388d3f) (w 0x144c36ec45310d9 0x1bce2a78549184e 0x186a18ec31d0545 0xe1c2ba46fd88a2)))) (q (q (q (w 0x1c16366885e8aeb 0xf8c154876d108d 0x24342a443e38006 0xc1f1869e8e13) (w 0x22644868a7487c7 0x144c436470f9186 0x177c0f4471197e2 0x6d238ec6970e2f)) (q (w 0x1a0406085ed19c2 0x57617a815c8e3f 0x1c2646181470e11 0x194410b863d0539) (w 0x1c2438787108e47 0x230c0a38899121a 0x89611282a28e13 0x1914136812d03d1))) (q (q (w 0x44633681110546 0x1a0c225845312f1 0x85c391887903ee 0x374070878e8e1f) (w 0x1c8e0af829c8e23 0x11f234fc6710d3d 0x5b46a3472f89e2 0x13ac06c84948e8b)) (q (w 0x140406a847d08fe 0x36628088e308c2 0x1d9634b85cf0f95 0x16a43b8c4cf0ce9) (w 0x168c56045a98cbe 0x1a5431e86831312 0xb543ff47738c96 0x1fec1b087730eeb))))) (q (q (q (q (w 0x21642d4884f0d3e 0x193442b47738c96 0x1a7c13a87730f47 0x110454c469f856a) (w 0x168c2d688c68ee7 0x1ab42198ac48f4f 0xac440b47d58d02 0x1b1c34f82b510bb)) (q (w 0xd2e1a5844e8d3f 0x1e6a227c5c710c9 0x1622432c2811326 0x177c18548898bde) (w 0x213c2cb87a2914f 0x19d415b88fd099e 0x1a7c2c8864b0ce2 0x205c3638275056a))) (q (q (w 0xc6234fc2b50562 0x62a3d1c5530bbe 0x197c42c48b5840e 0x252a34fc69f056a) (w 0x1862465c553114e 0x2ecc12788d38bde 0x1fc4341868510da 0xab42c1882c91b7)) (q (w 0x23ce00187090006 0x23cc47ac0bd1a3d 0xc156882d08c2 0x311a479c6cd0d3e) (w 0x15c41b88c2b11b6 0x155432885d70ade 0x23cc46688990b3e 0xc1f188d5055a)))) (q (q (q (w 0x136c48748db8d3e 0xd441858c030bf6 0x3621a8c6510fe2 0xd4447088db017a) (w 0xab441688d507c2 0x23cc46682a7108e 0x366366869f0006 0x30ac1bf82ed1591)) (q (w 0x166c2b785710076 0xd462aa86510bae 0x230c36787090752 0x11dc47988cd01b2) (w 0xc15683e311aa 0x8742c440d98d3e 0x230c367870891b7 0x184a479c69f0b06))) (q (q (w 0x1f942f68553114e 0x165c1a888cc914f 0x9d41d482b311fa 0x23cc366869f08ee) (w 0x23ce34f88d501b2 0x20b202ac0550b15 0x23ce34f88f3055a 0x1d5247fc18918fd)) (q (w 0x118423e83c518a6 0x18ac3178584878b 0x4dc1a386950c0a 0x1a8429f82f30cee) (w 0x345420f841719ba 0xf1427884eb0d2e 0x26fc4718387008a 0x22ea302c4610a02))))))) (q (q (q (q (q (q (w 0x255c403491392ae 0x186a489c9130b2a 0x93c1b889790892 0x24562b8856f0d06) (w 0x15542eb8a610f82 0x244e2c889130ca2 0x244c48cc9570fbd 0xd4441a4913828a)) (q (w 0x1814489492f9002 0x9d4497859107c2 0x181623b80d911e6 0x244e40385951175) (w 0x186430984590bae 0x246426d49518b22 0xcfc4f789510be2 0x24bc23086050682))) (q (q (w 0x11dc06c88f304ea 0x24663288a228c0b 0x5943dd85950fc6 0x18124a8c59102be) (w 0x18f448a46058566 0x175c3288a610f82 0x30844f788bc922b 0x175c48a82e7049e)) (q (w 0x1f9c2c8880b10e2 0x118430288930566 0x233a302c8f301b2 0x245445389799776) (w 0x24be2c8892f12a2 0x165430985d7119d 0x229c26d88130be2 0xb9c2c88951049e)))) (q (q (q (w 0x263e2fd8c02930f 0x161a497c987125d 0xacc49745fb8bf6 0x25b2497c27508ee) (w 0x298417384db049e 0x1f9c2c888710bae 0xacc405496d8d02 0x181449788d712da)) (q (w 0x2092302c8f301b2 0x24be15689610b2a 0x25b641285950fed 0x15c42b788ff1039) (w 0x19442aa85d7122a 0x164423b8951125e 0x24be30288f301b2 0x261e12785f10c25))) (q (q (w 0x1efc4b684db0bae 0x164449782e705d6 0xacc30288f301b2 0x19640c18442925f) (w 0x24bc15688268887 0xbac47f46058c0a 0x175c1a885710ade 0x281c40486510aaa)) (q (w 0x16642c982b30b22 0x36430284770752 0x1140c740d991e6 0x238c29c809f0176) (w 0x1404230847d137e 0x1b3406c418f89e6 0x165448a88c881b3 0x2032302c5910fd6))))) (q (q (q (q (w 0xc30288e38566 0x36444a869f11b2 0x1b344c346058d9a 0x20342ca88c90bae) (w 0x181417384db0566 0xc2c888d10fd6 0x181634f80d911b2 0xc302859911c5)) (q (w 0x36634f80d911b2 0x263a302c5a5114d 0x238e26d82ed0616 0x34e2479c5af1229) (w 0xc2409048ff88b2 0x4400b878a922b 0x157c4ca492f8036 0x263e001898792b2))) (q (q (w 0x264e4ca855f0501 0x275e4ca835b03ed 0x136a4eec51d14b9 0x2dca4f3c6130be2) (w 0x1f0412749ed86c2 0x1a0c2f780ce849f 0x7fc5648a610c26 0x15c4696856f040e)) (q (w 0x216432885d70aaa 0x16440d6859510ae 0x36405e881693ff 0x2222511c98f1433) (w 0x288c40b4889872a 0x24ec06c869f10be 0x1a7c42f800313fe 0x28644eb4a2381b2)))) (q (q (q (w 0x217c00189ff0ff6 0x36451188570d3e 0xebe2ef83ae93af 0x19940f48a1b0bf5) (w 0x278e1b889e28bf7 0x186a469c44911a5 0x165448349ff8bba 0x1a7c42f800313ae)) (q (w 0xf5c060490781b2 0x17c422486109433 0x1f0434181e9019e 0x288e2eb87c714c2) (w 0x184430983c111b5 0xdc451184dd0be2 0x21642aa8ca30ade 0x16443e38599109e))) (q (q (w 0x216246dc5d70caa 0x1fec0c185710aaa 0x241c42b85d711b6 0x36442f80030b22) (w 0x236e4eb86550d3e 0x7a450d85fd0b0d 0x18d43418685019e 0x164c0c749078f8e)) (q (w 0x172442f884b0006 0x36446d869f169a 0xd6c2798d00831f 0xc2c885550ade) (w 0x1724328869f10be 0x36446d88570bae 0x36606c818f10b2 0x1a0c43683950e95)))))) (q (q (q (q (q (w 0x2b740f4418f8fe2 0x1a5431a818e8d3f 0x7a20c7c5a91312 0x15fc2f885ef07f2) (w 0x177c31e86830d0a 0x17bc573474b8bba 0x2e4438e484b8bda 0x1c7634a863d0d0a)) (q (w 0x1a5246dc31b03d1 0x22643a5c6970e96 0x169444c418f831e 0x80430949d78b46) (w 0x311406c4a238bbe 0x28fe1258a6a945b 0x1c7c4708a2d0e11 0x20da2d4c9d70b52))) (q (q (w 0x63c16a82ab13b6 0x226440e889102de 0x23820c7c9d70b52 0x296e35c85a9988a) (w 0x297606c86cb1186 0x1c7a0c7c18f0d8e 0x17bc624471f8d72 0x29de51688e094d7)) (q (w 0x2a1632587090c96 0x1b2c4708c451185 0x192c44c871f150a 0x63e06c89d7031e) (w 0x1dc238fc955138d 0x1b1c32583130c6a 0xc4e0c788930b6a 0xb540b789db1081)))) (q (q (q (w 0xc4c0c782ab118e 0x16d4325871e8627 0x344c411471f903a 0x207438f882f145a) (w 0x63c46a86c70626 0x34b41038570831f 0x194431a863714c2 0xc4e2d686c70bae)) (q (w 0xa8a38fc64d031d 0x34f42d4477181c6 0x7fc2b8495581b2 0x24342a649c79a5a) (w 0x17fc100843304b2 0x271c31e855514c2 0x116430882211a7a 0x175c32888c311fe))) (q (q (w 0xc9c4aa88990b5e 0x63e0c7871f01b2 0x15ba219c6830d31 0x18f434c4955944e) (w 0x289e0c8857493af 0x63e38f8a5d031d 0x344a38fc5830fed 0x1c7c4034a5d8d8e)) (q (w 0x63c408880114ba 0x55e18d8156831f 0x1d2a38fc5971a91 0x1b1c32588270b46) (w 0x29765fe86128e97 0x288c16481e9043e 0x2fb42f685530aa2 0x20ba542c6c70b46))))) (q (q (q (q (w 0x1d2c4138a85188a 0x1efc4128a150b2e 0x63c1d480d90b06 0x1c7e16a871e8e97) (w 0x23d60c7846111e9 0x13343d38c67118d 0x1b1c32588f51176 0x133463348f58e96)) (q (w 0x208c4138a858b46 0x1b1c325874b11ea 0x2a14405474b8c9a 0x1b1c3258583100e) (w 0x2baa2c1c74b0fee 0x165c2308ce70e16 0x1d2e44188d906c2 0xd842cb871f0ec9))) (q (q (w 0x1c7e3a588c30d96 0x34b42b8820712bd 0x175c328859b0aaa 0x1c7c46688d50e97) (w 0x63c2c1882d1022 0x18542f3880e91eb 0x230c52d88f4950b 0x233247ac58301b2)) (q (w 0x296e365871f12be 0x2b0a54dc59b1829 0xbc41038a8906b6 0x3641938bf90d0a) (w 0x1b2c38f88cd0bae 0x20b405e8a5b05aa 0x63c2c1881111ea 0x160e4f788ba831f)))) (q (q (q (w 0x259a0fec6e503f9 0x2c7220ac415041e 0x14b4497471f880e 0x149403f48f58a4a) (w 0x2a7e3a2827a94b7 0x52a551c62116b5 0x97c4b34aa78a4a 0x2abe16482f09553)) (q (w 0x68e33681a30639 0x2b8a18ec0610381 0x19ac5a94035806a 0x139625884e4956b) (w 0x10121a1c0e30685 0x169444444058b5e 0x100e2018b4e9113 0x1fba362c6c514e1))) (q (q (w 0x194414e47ef8d96 0x1c8e0b28722853b 0x2e4247fc6cb11fd 0x16945354a718cda) (w 0x27561a789d494d7 0x2c4a3a4c52b0e91 0x19ac5e74abd83e6 0x2b2e1a68cc69583)) (q (w 0x229a052c2650149 0x5cc38f42658d86 0x229e2ca81bc8e3f 0x241a044c0130111) (w 0x2d1c50b49078c7a 0x1c8e3288722942f 0x222052c4690149 0xac40c7408987e2)))))))) (q (q (q (q (q (q (w 0x1dae18d876a95ab 0x2b7634087e30646 0x2fc2571c5130a89 0xadc56a4aeb828e) (w 0x1a5c342871695f3 0x2fc425347178d2a 0xa8a253c14715c6 0x5f257ec6350c82)) (q (w 0xaa40c7417d8a26 0x211c4c3882c961f 0x2be40c783e3161e 0x182c23c86b087c7) (w 0x275c14e44798be6 0x9fc16a81670bae 0x2334328825d04fa 0x63c41683e315f2))) (q (q (w 0xa7657c8b0f108e 0xf8e1ad87610d31 0xf42305c5af1261 0x2be42d4476180d6) (w 0x1b2c38445a981b2 0x2be41d485a91186 0x11842aa89548b53 0x347c46685d70b36)) (q (w 0xa7432a846111aa 0x16a657c85a91132 0x2b2430885f109b9 0x15bc0c4837f08a6) (w 0x19542cd85551536 0x1ed2498c5d70d96 0x255621b845d1532 0xcca4c3c93111a9)))) (q (q (q (w 0x154a4ebc3390232 0x1ae43408c130ed6 0x2c4e3f888d5161f 0xa7657c829d0b52) (w 0x18422d4c03d1109 0x8740d443cd879a 0x1d7c2d2888911a6 0x2c6e09e8c688ebf)) (q (w 0x29de56a8a771185 0x2b5453b8b13031d 0x2c4e05e881c94ef 0x27b2594c0bd104d) (w 0x14c448688110b2e 0x2c40c78a77119a 0x152a4f6cad5053a 0x1941dd454b92aa))) (q (q (w 0x8742c787b5070e 0x185c31a863d0496 0x5f42a185dd0d22 0x17c456a881114ee) (w 0xd8440885970a96 0x51c4668531121a 0x27b426e865514ee 0x235456a87f1031e)) (q (w 0x51c379417d95aa 0x2b5453b817d0a87 0x63a0beca770d96 0x5f43f88477130e) (w 0x29dc29887090752 0x5f653b86cb15aa 0x24920c7c6c718e5 0xa720bec17d035a))))) (q (q (q (q (w 0x5f4416429d817a 0x20020becaf9053a 0x21c4405429d906a 0x16441f189948a97) (w 0x20221f1c17d0006 0x1bce41a829d0b26 0x288c2c3862f0d25 0x17b418c829f0bbe)) (q (w 0x19b434086b90aa6 0x2a041958a20853f 0x107c29f86a10d4e 0x125c4df8045082e) (w 0x332a195c4610a02 0x1141e284f109d6 0x20221e2c461092e 0xf12275c5930b32))) (q (q (w 0x118428089bf0656 0xf146078912878b 0x13ac14e83e11192 0x5f406c800312da) (w 0x2f416f89928d27 0x25b414f89790d26 0x3642c8828d054a 0x5f4001854b12a2)) (q (w 0x152c4a88b0e8d27 0x19c434982b90006 0x1c260be80d9064e 0x26fc24e8a270d4d) (w 0x2b8c5b0490d8a02 0x132c3af814714ea 0x243448986cb08b2 0x1644230883f05f6)))) (q (q (q (w 0xc275829d0a96 0x129a3afc17d01b2 0x201c36584590996 0x16544c182fb121a) (w 0x9d438489790ebe 0x13ac14e86930572 0x164433884610a96 0x5f406c83270006)) (q (w 0x278c2198ae6853b 0x204c2cc889b14d6 0xc2c88d2d040e 0x175c54d855502fa) (w 0x107c50b44a78ca2 0x118428089bf101e 0x13ae34c867701b2 0x1b2c27580bd1045))) (q (q (w 0x81c253899512be 0x19b414f8d2d03d6 0xd6c54d8951054a 0x175c32885550ade) (w 0x5f40018591053a 0xf04205837e853f 0x69450086150783 0x7a42f8812d0b0a)) (q (w 0xa0c60d86350d0a 0xec14f82b91946 0x11dc2aa8a9b0ade 0x36419385910ce2) (w 0x19440be800312a2 0xa7214fc29d0bae 0x34fc1d344a798ae 0x116426586111652)))))) (q (q (q (q (q (w 0x23441e288bd0d96 0xf842c88491104e 0x3640018a070752 0xa9425388d702fa) (w 0xa7c14e85d7051a 0x23fc1e6895e874f 0x28b445e86cb08b2 0xe9c15c8c5711ae)) (q (w 0xa742eb829f140e 0x36419385910ce2 0xa760be800312a2 0xa7e2808b470789) (w 0xb7c4ca8a1f0501 0xe9e0018591017a 0x34b21e2c2fb1219 0xf362aa8a9b040e))) (q (q (w 0x164423083c5053d 0xd5214fc3e10006 0xaa414e44a78736 0x154c1d7831889d7) (w 0x1444c743af8d72 0x146467882f1092 0x149413489fb0bf5 0x17b4060831b14b2)) (q (w 0x152e34086b90aa6 0x19942a581610b0d 0xc2c880510bda 0x1a4e275829d02fa) (w 0x9a40f485df14cd 0x1ae42a986c90636 0x13ac14e817d00a2 0x14634981650c6e)))) (q (q (q (w 0x21d406983871475 0xc2c8819f0222 0x1b2608384e88d27 0xebe1d781650f79) (w 0x52c14085dd1979 0x2a044ca85830abe 0xc843ea828d0006 0x125402285250cd2)) (q (w 0x1ae458e84f9092e 0x263a2afc17d08c2 0x209c2c1c8411652 0x235c2af88c702fa) (w 0x5f22afc051104e 0x5cc46385838b06 0x144413855f11ae 0xa8c17986a680a3))) (q (q (w 0x162c2c486450bce 0x26fc24b838701a6 0x15a22afc5010cda 0x18741b3847b0812) (w 0x3374351827907ca 0x8646328cad0d4e 0x2fc6298cd113e6 0x27ac4c780091386)) (q (w 0xa7c45f883d05f6 0xc2c9800508c2 0x20541e28822853f 0x22ec1e2883e8813) (w 0x16442308409053e 0xa740d682a90006 0x1460be80d900a2 0x303c5588b13131d))))) (q (w 0x13ac001859300a2 0x303c55c429f82fa 0x1440be8003053e 0x13ac3b6883e80a3) (w 0x14606c8051104a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(4,391858251249393671),(5,17114521813),(6,468426593351049284),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,9408947469215828779170),(18,1044961022799356073),(23,62871669684270893737582734),(24,8560262142083443769477),(25,125355601207437),(26,13221855373),(36,1108005919353659542),(37,8191327264454791561351),(40,1040456870328459349),(42,74357498236005667501695111),(45,7305658333200229924999),(51,981897982156111924),(54,65289853509024612403519621),(60,1153061707440578750),(62,515044718053547161498277707908),(63,981897982156013608),(68,122059683528839),(69,8560262142083443769513),(70,981897982156128310),(71,122105418783584289330438185),(72,1153040266158547149),(75,53332622876737),(80,77380661420849020724936866),(81,1324092927747874822),(82,391843405895991315),(83,140754602934447),(85,8707908164912011411631),(86,14161494171),(87,7748447747163028619411),(96,1153061709118496990),(99,9076622340864584368191),(103,981897982156210240),(108,5839167552),(118,972895730301067411),(121,7969961830873688367239),(128,9445881507353758081184),(135,15101313169),(136,70126220757663846895992982),(141,1153047411841998868),(144,77378373754336014845100192),(145,69825498636355),(146,98962757951540),(147,9445795942808658911401),(150,9076843046387410395302),(151,137454792908861),(154,67103426624814250410000526),(160,140202632192162),(164,8560194579841823293585),(165,126458468614348),(170,1182075622925584638699248678375628351238979588),(171,140200551743650),(172,123709554950289),(173,139649319157814),(174,14905446628856175190060),(185,17114603703),(188,10773132750418941878276),(189,10773348923201055662084),(190,8053776469),(191,35738289045525),(197,810742502202318980),(198,1026915284316102788),(199,136905574113496),(203,15101190304),(204,1324083581899038726),(205,4295409716),(209,1040432131183337622),(212,819750800968704134),(213,119989023840511190087385094),(218,1148554259388268664),(226,123615875086332472095555588),(227,604179122219459154038571679780),(228,1148553160011006142),(231,140202833518754),(235,8302007728900203405472),(238,16616688747296235092697038377055305734),(241,90713400713236),(243,3837377684775725842509),(244,102266259734690),(251,140752857890985),(254,2150098845719558045365482201071620),(257,127008023060627),(258,1153052362061512877),(261,1071984268623061157),(262,125907236102308),(266,201218077605937),(267,16779092193),(274,609128766018704253260907282575),(275,609136625549358428175966994566),(276,9076770979996205965462),(278,9076798003793396162710),(282,123151745286184),(285,125907571867812),(289,454899300049502253),(290,7674633757517434462344),(295,9445764396169448267938),(306,1148545463832027298),(307,1067410293070004260),(308,102266461036706),(309,81919790981188),(311,75566940623001156706558099),(313,9002857884215941685285),(327,123156644495414),(329,77380033916260054219915316),(334,11275001941),(336,9408879931166014644392),(350,69825297096763),(351,123156644495424),(352,88859884907659498210000902),(353,7969898772232433639560),(354,139649319157824),(355,140203236565158),(360,118211795779765),(361,9445881518899099820187),(386,4095528490425907470342),(388,106115691282594),(389,1148524020670759074),(390,106115690905654),(393,1121532112270688424),(395,436895898602569768),(396,1148522920622260386),(398,3837251556495415623687),(399,70126220906302428157116551),(405,314466089639728562810724466741),(408,139649319157812),(417,10134519862),(418,136903627808916),(420,80273342496835),(421,262470492295739760873408970758),(424,633895124029761104427284332712),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,609136625549358410580089585726),(437,11953868506667541897220),(438,69218825511269061470003365),(447,954875284611965060),(448,1026932878649892996),(449,1026937276696404100),(450,574473094970082798742581878982),(455,9445881518899099697314),(456,1468220762757849094),(460,70125667499474967975755911),(465,963883583378350214),(466,1035941177416278150),(467,604183958512911816377114304565),(471,140203236188329),(474,3837377677628765970468),(480,954878033323925636),(481,17113538614),(482,574473998380409084108373237815),(483,3837377681477190885412),(484,8523368653936024666308),(486,604186074354952544894001250472),(491,1148540514217754688),(492,1099008066954502340),(493,140754603114701),(494,98964503035956),(495,92362601037864),(496,67),(497,73753182891122845165461524),(498,15053020595190753755202),(500,923326993851793540),(501,1153041915627348168),(502,1153045214564786336),(503,932334193106534532),(505,17114652855),(506,986377388634980484),(507,9408879919620000505909),(508,119860593524899),(511,1148544913673797839),(513,3431418694817707868166),(514,125907840344228),(515,1148541065248735328),(516,38552297669033154216121036867807748148),(522,512560070679870683213390626860),(528,9224471044909783466004),(537,134156258074812),(545,127008962420905),(547,140754267316285),(551,262463237818372264576912883718),(572,633902377695404296489691062434),(576,972888030498160785),(579,118761551593620),(583,1153051261476184212),(585,75869172023864364499280034),(590,572008833883758630),(592,999917878962077846),(595,8523301094991194112132),(604,16711868617),(616,9445881510652762488994),(621,106115557081250),(622,103915996954786),(623,8523368657784919367830),(626,122060220833975),(627,9445746394416463446176),(645,571992890495377430),(646,311992929939422362203222278210),(663,137454793040060),(673,1153057859149955192),(677,9408884439714182275234),(678,1153045214564909201),(681,17114652862),(683,15436906723),(686,109962504765494),(687,574474000446755190729370951762),(688,17114652865),(697,1062977070777794724),(698,1044962118283944007),(700,17614096576439607659686152916426702852),(702,1076488417469587590),(703,1121527164670107874),(705,69519950053387471925452853),(708,1071984270166769830),(710,9408879921819226218658),(718,423386197419933718),(724,1116972980796063751),(734,31435797989182994966487072),(735,139646432968758),(737,91812912316438),(739,29140078370836),(740,17247764544),(741,3837314625581896466439),(742,436884902143926289),(744,200118431940684),(745,200118431940652),(746,200118431744044),(757,201218077605934),(765,631419546256495266526410383522),(767,1144045712428351662),(770,9445881510651353374882),(773,1099004218328031428),(775,140203236507841),(797,53332018733109),(806,136904567062696),(830,58035007166108946034851892),(831,292766964148117536),(837,74357940935341590908985522),(841,4685796222655995548344115868131413),(843,17181802684),(845,1071984270166614182),(847,9445831947414140190882),(852,140203236565190),(856,1153061708313116862),(857,1153058409375523029),(866,1148555360443572417),(868,1126021967331868859),(873,99515802632276),(875,1751936540138848260),(876,53332018872340),(877,1769950938648330244),(878,9150598490336890830968),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,1148539963052564642),(884,1842008532686258180),(885,3984965149814021595204),(886,201218077605951),(887,5922721126019523290836145675747332),(888,70126147096801536703266948),(889,1026930677478531177),(890,1153061709118496958),(891,46733606690866),(892,3186967),(894,9445795942808457650352),(895,212945636320753039272520499204),(896,16442654804),(897,3350807),(898,141303888150592),(901,3837314620635906121735),(903,9445764413761902772393),(904,105563250786368),(906,3350821),(907,1153055657643327650),(909,3252519),(910,633899658055077070532618150050),(911,1153061706031095904),(912,1769972931565568044),(913,15369314467),(914,1783483730447679532),(915,14352044320389790793794),(916,1819512527466643500),(917,1842030525603495980),(919,436895898602676244),(921,3350833),(922,14499618272979467206722),(923,14794766178158820032578),(925,110016086962603933848379412),(928,3350847),(929,10773132750418941878293),(930,21103644531929143198848045331077283846),(931,3252549),(932,140202162430114),(933,1153048513569259688),(934,51131653275669),(936,3252551),(937,3318087),(939,14942340130748496445506),(940,125908377215123),(941,14610298737421724516418),(942,14430150837),(944,8560262142083443769479),(945,262470492148165809933201719312),(946,77378188899537873120174121),(947,3318097),(948,125909249589412),(949,77380661420818781403725986),(950,46733606707253),(951,80273342496875),(952,1107989974220161190),(953,3837359656632179826705),(954,6973337689753358082089),(955,756685010740740136),(959,17248010336),(961,21103746020738209601300213889958559748),(962,1026900988382969956),(964,9408947485158948569250),(965,900800198816596040),(966,954843394345042004),(967,864771401797632064),(968,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,126453636186244),(972,1008886589873487968),(973,3984965149811403989012),(977,1148548212611014818),(978,810728206269186100),(979,16712015972),(985,1062977070778040484),(988,140202833805519),(992,140752857825467),(994,125909182521477),(996,8412697195593711812805),(997,3984965149812410720297),(999,3837377668281373466660),(1000,617050328923709508),(1002,1153061708849864894),(1004,864760404399259712),(1006,4685909891720273322016),(1008,7969952806079831261316),(1010,1148544911525945506),(1012,468429892288651341),(1014,468429893160902701),(1015,127558449995952),(1017,9261305965378909757502),(1023,3837377668281373466665),(1031,9003074060844937363550),(1037,65894390187793823386845316),(1045,125356473090102),(1049,981901280825409620),(1050,1026930674324283433),(1058,141299324551220),(1061,1076487319165960318),(1062,2150098844208105591415719610859524),(1070,136902083084340),(1074,77375089832996300942245908),(1076,8449581680390435315848),(1078,1117012568181407864),(1080,1035953266741813289),(1083,454893802491289620),(1084,9445764404416053936297),(1085,73753182904657293078077641),(1086,257522056942888122233301475381),(1087,9445804950009323200717),(1088,1153058959936823469),(1090,1116972980930379896),(1092,127007486189734),(1099,572024230267854903),(1107,4464566955791106752548),(1114,851279296895164548),(1120,270245118056210477),(1125,77380661393819174677479586),(1129,9445777927860326572208),(1133,1148522920018280610),(1135,122106193731489567393259552),(1137,1148544911526043810),(1138,69825297276990),(1139,1153061708313116883),(1140,959359089606967336),(1141,67624126308374),(1142,51682885394454),(1143,34088551882774),(1144,140754603049173),(1145,9445764400567830413474),(1146,1148540514217820232),(1147,140202229817554),(1148,10134519894),(1149,7969952822025367494789),(1150,8053588008),(1151,125909182521520),(1152,130306355789908),(1153,140754066243820),(1154,99517077127208),(1155,621516025942113148433950122048),(1156,8006697641899207491636),(1157,119305065365576),(1158,574473998380409084108373213239),(1159,140204108685500),(1160,118761551708341),(1161,8412724196295184293984),(1162,77378373745327715139207328),(1163,9445489639752632795176),(1164,127558718603428),(1165,12950091770787864870978),(1166,977373484559269928),(1167,140204108947644),(1168,17114341557),(1169,1153058410315186389),(1171,1013428673481703560),(1172,81917978796085),(1173,119303454752840),(1174,119303454769224),(1175,981897982156275784),(1176,69823915704957071628083362),(1177,9003056068993060872393),(1178,977386677893398592),(1179,73753182891143743537709225),(1180,105564458188854),(1181,4295409704),(1182,135255031472338),(1183,572017632124526614),(1184,572017632124526662),(1185,972894631594926281),(1186,100617394061364),(1187,141299458768950),(1188,8053489704),(1189,1153061708715884732),(1190,999917878962102407),(1191,572024229194113079),(1192,92369916469353),(1193,3726625148993387438100),(1195,140752589496480),(1196,30240126828564),(1197,96113661366432238636785710),(1198,1116974629257904180),(1199,17181745340),(1200,4295393320),(1201,16442359860),(1202,1143996227424780340),(1203,262470492037476332793191841836),(1204,1148549309572554914),(1205,7933005284632488460420),(1207,140754267316412),(1208,123314344747336099095494722),(1209,140754267152565),(1210,3579051173861910544396),(1211,9076901584935490994326),(1212,9371972902526926135401),(1213,572008835561603134),(1214,468429891147554852),(1215,117653515960360),(1216,118761551708308),(1217,3624304680),(1218,8560262140434176327816),(1220,17181548732),(1221,9076770979996205916295),(1222,572010484829126688),(1224,954851638131720256),(1227,1013428677844189334),(1228,69825498669118),(1229,1153052362061684944),(1230,122060489244826),(1231,46733808001044),(1232,17181802675),(1233,4685909891719199383574),(1234,35737685082132),(1235,123709957996704),(1236,32989040254996),(1237,53330676531248),(1238,88515048603696),(1239,97317584117820),(1240,136903425425460),(1241,571992890495352870),(1242,9371954918370892693659),(1243,8560320698775009566884),(1244,8560262140434176311432),(1245,8560262144832491298952),(1246,45633759518740),(1247,572010484829143110),(1248,136904768684247),(1249,47832917008403),(1250,33551602609416438540681262),(1251,604186074354943536044875063464),(1252,572008834085085206),(1253,8560257638483816398993),(1254,8707908163813708046500),(1255,35737685065760),(1256,436900845800923153),(1257,1153061708850118878),(1258,32039670540121858879045636),(1259,51131653275696),(1260,9445858999799370858658),(1261,32989040255012),(1262,77379554463060768196919446),(1263,454914145604223049),(1264,123709488275639),(1265,9003056068993060806857),(1266,34088551882790),(1267,633896635297801651700370899106),(1268,3837377660034230853670),(1269,571992890495377446),(1271,53332018872373),(1272,896286151345365074),(1273,69822679752751),(1274,35737684967444),(1275,9445881521099734106327),(1276,8412616123095850721344),(1277,77380034150470326601253037),(1278,2398355985748178935849),(1279,1153049061915992240),(1281,1148555905367113890),(1282,9445804950007846592688),(1283,1035937876733272169),(1284,3726571094801937383432),(1285,454899300049428500),(1286,77375717022312401400668201),(1287,454914145604149268),(1288,3837377677628094857224),(1289,74357940935341591244529842),(1290,8412616116498780954676),(1292,77380661420840773179932736),(1293,1040433780048076967),(1294,131404458352762),(1298,8560320698775009263749),(1300,69825297104947),(1301,436895898602676292),(1303,53332622876704),(1304,609126650398519927660924878935),(1305,125357278396470),(1306,9445881514498435940514),(1307,1148553160883396798),(1308,1153061708850118846),(1310,633900564823228747904940826758),(1311,936844940499099784),(1312,1121513419298078901),(1313,47833453846550),(1314,114905475432480),(1315,1031443076219043973),(1316,9371909852130196578344),(1317,1148553160883421371),(1318,936841641964216462),(1319,454892702778163205),(1320,46733271162933),(1321,2028404386586195586886435954900998),(1322,292766963879641105),(1323,69823657410009289765077124),(1324,9408911461862038323398),(1325,9408843893572164190248),(1326,633897239760463712101279219780),(1327,118761550553109),(1328,140754267447484),(1329,9002984003701568995476),(1330,486445941139071012),(1332,1153052362061488304),(1333,1108012517094449353),(1334,122060287959238),(1335,9003042551046480740557),(1336,1044962122311065775),(1337,40878426359450087458638502489129926804),(1340,9445746397715736682656),(1341,9445746394417134690464),(1342,1098997070630109317),(1343,7969930299079226622021),(1344,3136189716049103593478),(1345,1035937873579024425),(1346,604186074354848939561710510174),(1347,9076843046387410083975),(1348,1153051262348460196),(1349,9445881518900173889726),(1350,8523368657784919343254),(1351,8781690634858913120422),(1352,119989355976491107170304004),(1353,127558718603460),(1354,9408911461862038323366),(1355,1040457422433992870),(1356,3837283095438514528273),(1357,1099008066954502308),(1358,134156257820795),(1359,172881056005568493751888534610895322628102),(1360,9371972920119111884869),(1361,572010484292018208),(1362,9076870068535266418886),(1363,1148544363783635148),(1364,2150158270771006118239079124811820),(1365,9261364533069014925476),(1366,9371972920119112179817),(1367,864796144500637868),(1368,8412616117600708796470),(1369,8412670170691841892436),(1370,1071983720276877513),(1371,1148553160883445982),(1372,8412616116501197168692),(1373,1035941177416278183),(1374,490934144717955118),(1375,1098995421160833093),(1376,70126220933327874010955926),(1377,382843355748802580),(1378,1153061708849987774),(1379,9261373529272213880982),(1380,140751247286460),(1381,2878016373705731522564),(1382,544991084745760809),(1383,53332421550148),(1384,69825498669088),(1385,292763115588943889),(1387,17114521790),(1388,140754602877118),(1389,103913848496181),(1390,9445881509001414746212),(1391,7674777876553801015436),(1392,17114521793),(1394,247725470047715335),(1396,1148524020469465248),(1397,1153045214162182345),(1398,1098997070630109205),(1399,118211795820692),(1400,118761551708356),(1401,972895730905170070),(1402,1117010915222388856),(1403,69827176046639),(1405,69825296998447),(1406,1130507972356915350),(1407,972895731106496695),(1408,4021795574921199894572),(1409,4021795576570601553969),(1410,13466600604851732316226),(1411,4021809092317285990449),(1412,13503588686184586002478),(1413,9445795942808591663279),(1414,32038895664264827462058000),(1415,140203236171938),(1416,2287643990610569142309),(1417,900818887225442325),(1418,25390246441303524251942918),(1419,9076798001594171465878),(1420,140204243271902),(1421,572010483352567863),(1422,140754602934455),(1423,17114579127),(1424,58830852235300),(1425,7379562373944026071057),(1426,140202632470718),(1427,13503588661993182552110),(1429,247725470584791078),(1430,4949435350481835827335046489514054),(1431,454899300049461268),(1433,9445701345220747591734),(1434,9445881511203122577584),(1436,980480551227314684194674253890),(1437,141299458506806),(1438,468429892825489444),(1439,17247526976),(1440,9076766462650871070886),(1441,9445881510651621875888),(1442,1153024870847905940),(1443,8523702366),(1444,69825297104955),(1445,69825297129531),(1446,17248010304),(1448,144296340892049234050952926176816436273158),(1450,1148544913740849353),(1451,103908211408928),(1452,572024229194244175),(1454,108312969494662),(1455,468396903785209861),(1456,1026940575633997924),(1457,15369773244),(1458,1040449725718405270),(1459,9076798003793396162695),(1460,17114759356),(1461,17114300597),(1462,1148544913472233662),(1464,105011884277854),(1466,9408938480159858024626),(1467,869294795519344656),(1468,217710752022574),(1469,58830852235332),(1470,69826370846779),(1471,698225990771489792647470661644),(1472,1153061708715491501),(1473,1153058959936422061),(1474,4095528504721639063558),(1477,9408947490108965724326),(1478,14905446628855839596585),(1479,571992890025566240),(1481,17114243245),(1482,981902380337037398),(1483,35738289135648),(1484,436895898267099168),(1485,292764215503298592),(1486,9408947493957323702462),(1487,21103644601263457654040081686669410348),(1488,74357498236005667501957255),(1489,134156257820859),(1491,105565263495222),(1493,17181352109),(1495,70126220906306276918108296),(1496,8523368657784785150088),(1497,1117012568382709880),(1499,8523368650087532626056),(1503,15101264073),(1504,633902378211985201893505482950),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,436900846203641888),(1508,70126220825214540153864254),(1510,53330676531260),(1512,8523395679932774949014),(1513,574473094970082794893887996036),(1515,968389929234120836),(1516,140754602860749),(1517,936844940499099788),(1518,1153061709118619823),(1519,8560262142083443261511),(1520,1031443076219478164),(1521,292763115857453076),(1522,1787954343518199814),(1523,1067478469435760772),(1524,2576128490155799620174094440783916),(1525,1148538315999994054),(1526,140204444541154),(1527,88859257722867340760375319),(1530,122604070322238),(1531,137455329968353),(1532,17181917413),(1533,28412966863737468869582852),(1534,1067410293070250052),(1535,9076798002144061571255),(1536,17181409453),(1538,7785431311700773118084),(1539,4990042280206309504225034221305990),(1540,609136020532996765652469596294),(1541,141298518982696),(1542,47832447107091),(1543,1843401),(1545,140754603008175),(1547,450660955346235410771977764998),(1548,9076770979996407218326),(1550,4021795574921199894565),(1551,3837377684775725768740),(1554,9445746397715669524640),(1555,1153045214162182304),(1556,123709354033333),(1557,887308094182588581),(1558,125908377215157),(1559,1121515068766961797),(1560,1108007568621101266),(1562,140754602811582),(1563,1121520017173315792),(1564,137454792908988),(1565,454896551270432809),(1566,14462468055461750177808),(1567,140752589668568),(1568,1040457421293019305),(1569,118211795853513),(1571,9445858999802390913197),(1573,1153045214564901065),(1575,9408884439714182586569),(1577,15089819494550180372486),(1578,123157449801782),(1579,2089189),(1580,140203572076757),(1581,1148554810553467081),(1584,123709756727450),(1585,1013431976379072695),(1586,571992890830938160),(1588,571992890830938144),(1589,1121520016569286804),(1590,292768063391268881),(1591,1148555360443572414),(1594,119311306784854),(1595,16712007895),(1597,959377231616049297),(1598,1468218013576126470),(1600,1153045214162165920),(1601,13429698115552707969092),(1602,81917643235378),(1604,9445881507353825304784),(1605,1040457422434017446),(1606,1098997070629601427),(1607,972865490375475223),(1608,8560262142083443753129),(1609,1148544913942175945),(1611,1148541614736162970),(1612,1153061706366836926),(1613,1040449725517078678),(1614,574474002033395896488501248134),(1615,7084401001952498221200),(1616,981897982155816976),(1617,1044961022799421613),(1619,10256777048639016419346),(1621,1040450275608510665),(1622,69826371084375),(1623,589329584920792349826102902918),(1625,954875284611965093),(1626,11769500150070453567554),(1627,1153061708849987647),(1628,35737685082148),(1629,140754267570237),(1630,17181802557),(1634,572017629976780822),(1637,32039854985043498058178566),(1638,53332622811168),(1639,136903760986196),(1640,19948973304261589440970756),(1641,1031448573777617060),(1642,144294679032498808326202026140991415001134),(1643,1071983720276615337),(1644,8412679160296561352741),(1647,1008926177124515936),(1648,1153052362061488329),(1649,262470492037476332790507159556),(1650,122105418783588137889505312),(1652,1153049063325302960),(1653,454892702778335252),(1654,1153045214095081665),(1656,572004986935435337),(1657,105565801316527),(1659,139650124464182),(1661,8744770122914773704864),(1663,14295834757),(1665,423386199232012307),(1667,382836208453361669),(1669,3837377684774920200197),(1670,81917307691044),(1672,119989097627488584571437060),(1673,17181712585),(1675,53332622811201),(1677,1035941177416278159),(1679,454910297112125460),(1680,9445881521099197178046),(1682,1643872141999194156),(1683,1116998272919339061),(1684,109963310071862),(1685,3837377666631099293704),(1686,604186074354943536044875022504),(1688,69827176308815),(1689,3837377684775725506565),(1691,69826370871355),(1693,17613609726801645310645872814238875652),(1696,32038674249289998237229062),(1697,17114636513),(1698,14905541226988472623148),(1701,19647332235249081842475045),(1705,243207025469734916),(1706,123158255108150),(1714,123158255108148),(1715,123151745286196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c14e82a90b05 0x14602888c700a2 0x155432883a701b1 0x1a4c204429f82fa) (w 0x11842a5829f105e 0x1554012872301b2 0xc2c88051053a 0x1b2c387429f82fa)) (q (w 0xa7406c8327053e 0x315c46b429f80a2 0x2d421d3c29f00a2 0x2a0423e847f075a) (w 0xcac5a38497008a 0xc2308501137e 0x5f60be80d90ab2 0xd6c14081670419))) (q (q (w 0x11841f1847f05aa 0x8362eb8651053a 0x27ac353821919a1 0x5f44e4804505f6) (w 0x6b42308501137e 0x22f406c83e1053a 0x14410680b7017e 0xa7c41383a7053e)) (q (w 0x97400481dc82fb 0xb54154884105f6 0xf8410680b712be 0x6b406c8461074e) (w 0xa7c0288559053a 0xa7c413817d0d96 0x1a7a004c29d055e 0x224a028c65509ba)))) (q (q (q (w 0x2a5206cc8c70b26 0x5840b287f50bda 0x6c008835882fb 0x18bc34a41dd802e) (w 0x131433a420d8c7a 0x162c3638a3c853b 0x5943f8878d1112 0x64007801502c2)) (q (w 0x5bc432429f8b4a 0xa040bb884c8657 0x135c24a43a7965e 0xeb63a9875718fa) (w 0x2d8a1f1c6830d21 0x10262cd85d7079a 0x1c7453585dd07f1 0x1a5c106866d0b4a))) (q (q (w 0x23c2106c6950d06 0x118632986811102 0x215a26bc249068d 0x118418c44eb85be) (w 0x172c6a9454b8aa6 0x160e1198b8e8ad3 0x1e6a349c6b91189 0x1074565469f8b2a)) (q (w 0x189c13088ed0932 0x1c260428132883b 0x26da387c6510811 0x26238ec5550b3e) (w 0x1d4e0428133084e 0x194c2f183790aed 0x87e10f81e88ebf 0x161a3cdcabd0ac9))))) (q (q (q (q (w 0x18f433b8afd143a 0x19b408885df0d32 0x15540c28a248223 0x162434d8a308f7b) (w 0x239435082f30bce 0x19b4280855f0c3e 0x18f40b289d88abf 0xb6417087288d37)) (q (w 0x119c33c84e0909b 0xb8c39444e18a0a 0xd944be486585b6 0x157a43ac177149e) (w 0x9f2440c19f0b4e 0x19fc140488984be 0x238c465467f85ba 0x23942d383c49197))) (q (q (w 0x24321e2c2fb0a02 0x126a471c50111ca 0x243606b829b008e 0x24962858bef13d5) (w 0x18d431e867706c5 0x10bc00b83a286c7 0x286c1bc858b0b0e 0x18fc3428683091a)) (q (w 0x16842aa86530c6a 0xe1c2f38940885f 0xd4a4a0cc4119ae 0xde41fc80170036) (w 0xd5c246495586fa 0x5c00887c90036 0xd7c2bc47c987f2 0x12522bcc3bf077a)))) (q (q (q (w 0x2de21a6c34d069e 0x126c49f8a91083e 0x125c10d88e492db 0x5524b6c96d127e) (w 0x63a0b4c16f02d2 0x25524bec64b0982 0x9740b4498788da 0x27620b4c28d000a)) (q (w 0x1efc35c855317ba 0xbc24c7c6650d02 0x1c6c49249938596 0x2fec4b649258e4a) (w 0x25b61f0850508ce 0x9ec4f981af0331 0x1b6c38c82df02fe 0x27ac17d825d07c2))) (q (q (w 0x11a62348d02835f 0x333429f8ad11671 0x26de313827a932b 0x1a9c0c88575137d) (w 0xbec28089b311ca 0xc040c989e48aeb 0x280627a896693db 0x1e6250bc0b30dc9)) (q (w 0x108250dc0c50196 0x10863528a290cee 0x5a50ec6e510c9 0x2b9250fc40b0852) (w 0x114c0464a2181ae 0xd5c1a98af09447 0x5c008801b07f2 0x153c61383eb08a6)))))) (q (q (q (q (q (w 0x289e36584c312ae 0x68c0f44a2d828e 0x1a5c32086850bbe 0x299461d41a38d2a) (w 0x22ec2e7816f1463 0x2afa51dcbf90d22 0x194c19587ff0162 0x33c42e58ce2947b)) (q (w 0x984014835f12da 0x30ec3ff82810c4e 0x25b62cc83e102de 0x6f45af8a171719) (w 0x1f7c45f81110322 0x9ec385825f079a 0x15bc0b3835b0502 0x15542eb8a9b0b36))) (q (q (w 0xf8416f896d1176 0x166414688bf0ca6 0xaa440380091256 0x297c140411181c6) (w 0x22ec489816f0ffe 0x18fc5764a17900e 0x59c34c828114bf 0x175c2cd8a9b079a)) (q (w 0x285e32982df142e 0xa42e58d530839 0x25b4140862704c2 0x10760b78c3b0ffe) (w 0x4461548111142d 0x44608882a710a9 0x26a413d8027035d 0x35c16f81af84ba)))) (q (q (q (w 0x285e17d850b1386 0x299e4618111107a 0x1a5c34285df1229 0x2e437249158d2a) (w 0xb5448a4a758166 0x2a063ef865314ef 0x59c45d85d71535 0x201c540827b1876)) (q (w 0x172442a81450566 0x44441e825d14ce 0x2314088c8c30ca6 0x28b441145c9945a) (w 0xe0457845c98b92 0x1724264818e94cf 0x165420e45c98ca6 0x107438788a0883b))) (q (q (w 0xa34154880305be 0x22a440f889f114a 0x107600485c91156 0x207c20e8a171071) (w 0x107600485c91156 0x229450bca7510c9 0x2a063288a9a94eb 0x2a460b389011142)) (q (w 0x9ea54ac95910ee 0x2a5453a8c3b1522 0x20e412e89ed1442 0x21441598803054e) (w 0x207c45583e1083a 0x63a20ec0090b92 0x227c20e864b099a 0x30ea20ec0090b92))))) (q (q (q (q (w 0x31424444cd84ba 0x2a4605c8a4e94eb 0x2a56329846d0909 0x2f6434081b50181) (w 0x243c4b486b0957f 0x194c03f86b18a4a 0x25a618a8c3517b2 0x2f6432986b10295)) (q (w 0x1ac63f38315186a 0x118434a810705e1 0x1abc067863909d2 0x2f641eb8653186a) (w 0x29c4ec8ad58d02 0x194c35887c707ae 0x2b8e5ec868104ea 0x163c2d2842d0745))) (q (q (w 0x540b0816502fa 0x232c5ec83d6885b 0x17b434080c1085a 0x194c248869d0cca) (w 0x138c0844ae595c6 0xd4c04381330256 0x121453e8489018a 0x175c2cd83cc89c7)) (q (w 0xe24276857895cf 0x1dcc1de853b06ca 0x14ee2cb80650882 0x138c056c0ad0255) (w 0x8bc0c8829b01a6 0x2b9c61d88cc8af3 0x2044153884704ba 0x9d432982d50566)))) (q (q (q (w 0x9f422f8aec95f3 0x185a57ec8ed092e 0x302594c7b7089a 0x1a7446585ed085a) (w 0x71a597c6650d02 0x4ca0e3c45f0c46 0x20c3a9812b136a 0x7a429280a68ea7)) (q (w 0xbb417387bf00ce 0x243c18a8c3505d6 0x20ba173c65317b2 0x2442487c2e7055a) (w 0x6d40a049b5898e 0x8a598c7f117b2 0x2dd2011c2ed0616 0x80430b430b84da))) (q (q (w 0x2ce62138b378bbe 0xc8e340832313b1 0x1a446178be70909 0x16d414e4b4f8ca6) (w 0xc4e1898674853b 0x18d431c8673169d 0x7dc34189548b6b 0xd0451341f797f2)) (q (w 0x175c62b88c50d2e 0x19ce0a98a268683 0x194c51e863f1475 0x12341ad87ca8ceb) (w 0x1a5434b863f0b9e 0x2c433a8a3b85aa 0x355233ac6530656 0x285a51ec27b04ba))))))) (q (q (q (q (q (q (w 0x9744f689591442 0x22fc4378a3d169f 0x2d4657388bc947b 0x28f40b38a9b1179) (w 0x201c32982a7107a 0x46a51ec8230bae 0x2d4e329848d0162 0x274a38fcbd90e3d)) (q (w 0x17cc3348a351672 0x2ce628880c0946b 0x22f25adc151144d 0x29a5afc7df161e) (w 0x11343d64b6f8a5a 0x2dce118823f0c2e 0x1c5a2a1c4c30a85 0xc5461a471789b6))) (q (q (w 0xc8c2a988bc96f3 0xf425c3c7df0ca6 0x24ac1ca80770892 0x16442c988bd111e) (w 0x2e1c4624b899176 0x9a458581e8970f 0x175c31e8685004a 0x29f453342698b62)) (q (w 0x9a40fb4a678ca6 0x2c2e263894284d3 0x264a578c35715e1 0x247c2368c971852) (w 0x30a45574b8f8ca6 0x15142148c9911ce 0x422473c51b0986 0x2a609981310152)))) (q (q (q (w 0x17f40d2839f0b1d 0x122416a8c848263 0x299a1cfc6530d2a 0x1a5c34a85dd0c7e) (w 0x17f61fc83568b1f 0x20ca1ffc51b07fd 0x2eac0284a6788a6 0xd4649883509723)) (q (w 0x1ac2498c2050631 0x1ac62488653165e 0x2162597cb5f1045 0x1ac45ec86811432) (w 0x30d45b788da8d63 0x14b42928b6091b7 0x202c65d8c3a9433 0x10b41914b5f8ca6))) (q (q (w 0x199406085530bda 0x1a0434e865316be 0x231c50c80c08647 0x1a04248825d0646) (w 0x28d44a5432397b2 0x159423685cf0296 0x5bc12d862516ea 0x202c3f38b5f1082)) (q (w 0x1a043298557140e 0x1a042234a1997b2 0x2e342e586e4888f 0x189c12f82610052) (w 0x2c8461d87ff0502 0x1fe251ac59502de 0x111c1998a3507e6 0x154c27c82f3069a))))) (q (q (q (q (w 0xc8c3408a190182 0x152c41f44478d62 0xc8c22387e3118e 0x152e2968aa6888f) (w 0x2f643f388270282 0x10b4587898e8d63 0x1ac433280c10bda 0x1a0434e86530922)) (q (w 0x28662928140885b 0x209456e8c3516c2 0x10b6223842c954f 0x14e421e843907c9) (w 0x2654085811509c2 0x9ec01386e90dbe 0x243423483e11352 0x194c53b810b84ba))) (q (q (w 0x29240a2880d0f76 0x124440088130ff6 0x2b760a28914888f 0x2dd616a865310c2) (w 0x2dd25d2c3e1169d 0x30ec5908ba50fea 0x974223859502de 0x111c20e88bc888f)) (q (w 0xa9c3fd444784ea 0xa9c4274b758ff2 0x29dc4b64ba9906e 0x5bc5908653028a) (w 0x29de2df8b750b2a 0x38c4b682d50345 0x194c53b88591062 0x2dd42ca816f1642)))) (q (q (q (w 0x1f0a0d1cba90b7e 0x68c3e38a77854e 0x201c48986748347 0x10b422381a29643) (w 0xb8c0b681548347 0x11a40858b4f057a 0x21cc464825d13da 0x215c4678a330a02)) (q (w 0x68c45d88911012 0x2c451d4155885a 0x204c4bc88771876 0x273a0d1c25d0ca6) (w 0x111e09e82df146a 0x256a4bcc813110e 0x1cfc3c082430bd6 0x10e439b873512ce))) (q (q (w 0x3334568833515f6 0x4f416f89cf0a7e 0x14044008b4b168e 0x1d5c5c6473f8246) (w 0x48c2234a358872 0x55421689790e7e 0x2b4451a473f9642 0x4f44e7853f199a)) (q (w 0x233c4bcc5011696 0x232443988911012 0x10b40aa873f1176 0x1cfe487886082ab) (w 0x213a482c9050fed 0xba487c81d055a 0x28d630b80830bba 0x14fc29d84370f3a)))))) (q (q (q (q (q (w 0x3f43a94a3b83b2 0x167414880d30af2 0x20c1178191093a 0xc4451d813b0f3a) (w 0x1c5c0f082490be2 0x2d1c23486530922 0x209c0a287bf0a02 0x104c017422f902e)) (q (w 0x28d2148cbdb0c2e 0x10dc3d081430496 0xb2209c53f0a76 0xb60b8836500c6) (w 0xe241c6875b0dbe 0x13d408b811509da 0xa4208bc539165a 0x92c0418117086e))) (q (q (w 0x104c09b813b0f42 0x194c5d580510be2 0xab442c87c7019a 0x2d1c23483e1045e) (w 0x1cfc28089050b2a 0x5544878155085a 0x359a0cdc1550336 0x1e0a0cdc19b02aa)) (q (w 0x127430e82191a16 0x253c23488e50d4e 0x20bc117c50105f6 0x8645f242918fee) (w 0x35c353849d132a 0x29244e482fb027a 0xd96248880d1026 0x144672820f1099)))) (q (q (q (w 0x10e427687571756 0x4f429f853d199a 0x14ee4268ce48827 0x15e621e84f50a81) (w 0x1d5c29dcb9b0a75 0x104c27f84fb0af2 0x8bc46e87f5027a 0xf842c9829106ca)) (q (w 0x107c6668cca845f 0x2394353813d137e 0x272417d80d71332 0xa4644a889b0a02) (w 0x1d5c46f422f845e 0x333421c875395a2 0x2d2c41487838a7e 0x20bc09e88190a02))) (q (q (w 0x188c4df48df8fee 0x7b42b585650756 0x259c426833b157a 0x1d5c5d58051041e) (w 0x2b442bc853f0872 0x204c5248b4b027a 0x12443fe87bb101a 0xf843c140518b26)) (q (w 0x2d1c5a5813d0a02 0x237c0288cf70a02 0x10b40aa819b045e 0x14fc3ee875280a3) (w 0x4f41d5cccd045f 0x226c3c1c5011696 0x14443188951002 0x34aa028c19b085a))))) (q (q (q (q (w 0x1e0436d872100c6 0x127467882190bd6 0x11a406b88e50d4e 0x31545a589c905f6) (w 0x244c40388bf10de 0x26cc13988a690c7 0x319416a884d0326 0x2c0c0e14273971a)) (q (w 0x5c4031856b077e 0x1d5c1af870b0dca 0x9cc0e98b2686bf 0x270c066835f0f0e) (w 0x141c45f886f05f6 0xbdc5cb41d38a0a 0x218c0e98c5484e7 0x244c4478823118a))) (q (q (w 0x194c0cd8051100e 0x2092028c155085a 0x213419d419b855a 0x1d5c5c88b8d041e) (w 0x333429f8ad10872 0x66c42b813d1696 0x202441288cf0a02 0x23243f188731122)) (q (w 0x10b40aa80511176 0x1eec4b4881280a3 0x11bc60241558ff6 0x34c107c48901fe) (w 0xb544d48afd0162 0x131c3298cff122a 0x14043dd835f828a 0x1fec0aa87f71276)))) (q (q (q (w 0x1d920aac7fb055a 0x10b60048ccd162a 0x2b9443087f515b9 0x194c12e8c3b05aa) (w 0xb542e78a308a0b 0x5bc329869511e2 0x1dd2283c5950d02 0x172c04f842d162a)) (q (w 0xcac05881c7092e 0x16543298009199a 0x141c2df442d82de 0xb9c40b45058a0a) (w 0x14160aa85050e7e 0x24843e383d70281 0x141413a873f17b2 0x2e9461d43d780a2))) (q (q (w 0x5bc2808b4704ba 0x131c67f820e8a0b 0x2640418716841f 0x2ddc3cf845b00ea) (w 0x4dc32982a70276 0x29dc1d48501085a 0x125c069820e8a0f 0x194c19580b1038e)) (q (w 0x1f1c09b816f0b2a 0xea421685050a0e 0x3741a941c78a02 0x131c107848701c2) (w 0x21c056442d99fe 0x31407a87a509c6 0x1c5c0f08311085a 0xab40a28cff0f7e)))))))) (q (q (q (q (q (q (q (w 0x2b2a043c653098e 0x26fc2b5843b02e2 0x117c1ad85cf0f42 0x121c2478481007a) (w 0x33438887e11222 0xea429f8cff098e 0x16543e3850108d2 0x126c1c3806c815b)) (q (w 0x116c24080d30e22 0x1e84263806d819a 0x21c40b80ad0276 0x2b60aa81c70a02) (w 0x21e0aa81c7010d 0x71c40b80ad174d 0x1441eb808702aa 0xb9c3028ae2810f))) (q (q (w 0x2b642b87e3119e 0x28cc28087e306bd 0x215c0cd80ad10ae 0x22f2043c051010e) (w 0x2b63ef80510c0a 0x19c413a81111179 0x21c42a80ad118a 0x21e04388551aca)) (q (w 0x296a056c3230345 0x2f641908b1d186a 0x111a088c8130ff2 0x21c0568111159a) (w 0x30d45b7876a815b 0x286403f41118d02 0x204c3fb8bd90222 0x263c41341118f76)))) (q (q (q (w 0x1ac20aac653105e 0x10b20b8c2f30aa6 0x5c45e6419b819a 0x5c60aa8b6b05aa) (w 0x2d143db82d514a9 0x33fc216818d0286 0x4f43fa8653019a 0x4440aa8bab02e2)) (q (w 0x55626387608223 0x21c02880ad0221 0x86420f8b84815b 0x1a9c5148297137e) (w 0x268c17d80d711ca 0x9bc3bb41118a02 0x33fc0d3868d0b02 0x8342af861b0c32))) (q (q (w 0x202c32985a50cda 0x1fe416f833b0462 0x14fc21b83a90222 0x48c223813d0a02) (w 0x2d1c09183aa82e3 0x5c41ef85011696 0x2b409e83a90222 0xd2056c08700a2)) (q (w 0x2d8404d8a9508c2 0x131c03a8c350286 0x8c411f87af08b6 0xb7c19a833b05e6) (w 0x2f64056880900a2 0x1f8c5ec8aa7010e 0x48e04380ad027a 0x2b4419d823f0ec5))))) (q (q (q (q (w 0x14fc66687dd05be 0x202443988c90752 0x20aa0b8c501027a 0x5c441283a90222) (w 0x1440568123119e 0x1c7c41e40ad810e 0x48e0568b2f0646 0x234c534868319bd)) (q (w 0x8c42d285f10d2a 0xcd419c88bd05aa 0x208c5c88c5505f6 0x1f7c02886530cea) (w 0x21c45d8913100e 0x21e0568123118a 0x194c33a819b1045 0x244c04381370fbe))) (q (q (w 0x14405688071176 0xbac57388d680a3 0x243ec8c5712be 0x2a7a043c5590ca6) (w 0x974510846905fe 0x48e19f8616815b 0x109c29f81370151 0x216409184370856)) (q (w 0x9d45a98ae712aa 0x1a1431f85d70ca6 0x1a842f3895f0d06 0x2fe433b86a505e6) (w 0x209a054c0870a02 0x257c32982eb15ce 0x185c22689548247 0x1e84066824b091a)))) (q (q (q (w 0x2c8c3d041718276 0x185c308824b0b5e 0x2e440b8853f086e 0x2a409187c7102e) (w 0x19dc34186a10bce 0x175c3298bf90c7e 0x1d12043c0870a02 0x2b413d8a211692)) (q (w 0x2a65a3825d08d2 0x18f417682eb1a59 0x2b62eb8bf912be 0x185a043c08700a1) (w 0x14fc19d84370462 0x109c1a181328247 0x2cdc17841718856 0x179c091813702e2))) (q (q (w 0x1a94350894f05e6 0xdf44aa88d70a02 0x194c13a8ae716a6 0x18fc2eb8c57064e) (w 0x2fe434186850cee 0x12320cdc95f05aa 0x68e3298a890512 0xcec118823f1651)) (q (w 0x4f40d189550bee 0x245c41787f51722 0x18fc62b85d70ab2 0x257c16a8bf90d06) (w 0x71e5228616834f 0x1a842f3813d0245 0xb540cd81a70a02 0x245fc895f0cee)))))) (q (q (q (q (q (w 0x21e02880870bae 0x1441568a3d0681 0x315c0284123810e 0x69e12581e88337) (w 0x21c329827516a1 0x2f6c3d6420d80a2 0x4dc09c82f302e2 0x2dcc19d8c650666)) (q (w 0xd41be89550bee 0x208c5d584dd0346 0x2fe431f8683041a 0x201c3ef80510bae) (w 0x66c462812310aa 0x1444af82d5010e 0x23b405c856880a3 0xa04313825d04c2))) (q (q (w 0x215c40b816f1876 0x125c22f88fa810f 0x24d424080d30e22 0xc540a283468247) (w 0x10dc56f87a082e3 0x14f429c81370276 0xdcc26384848337 0x836066848c8347)) (q (w 0x9862988c0b00a1 0x144137c6b91025 0x299412142898a62 0x84c55e8d4502ea) (w 0x5d616f89cf066a 0x1a743fe83650221 0x351411e876285cf 0x5d419d83350b26)))) (q (q (q (w 0x1d5c173898305be 0x2d2c666853f0fba 0x1ff4144850115a2 0x98409e8809101a) (w 0x1404085896c847b 0x26407e84868513 0x92c5ed8083006a 0x50c06682ef09ba)) (q (w 0xe8c0d485888497 0xbc04280830102 0x182430685dd0bbe 0xc04352402f8c02) (w 0x1a6440786770bd6 0x20c442c824b005e 0xa2440b8143054a 0x12441d484410f42))) (q (q (w 0x10dc3e3823d0ca6 0x14fc3ee87570f0e 0x2b442808ccd167e 0x1b3442d8b4d10ae) (w 0xdaa144c53100a2 0xb9e39d87ff0172 0x117c01e8c7d137d 0xb9c40b89110fc2)) (q (w 0xa24427893519fe 0x8f42ca87c70012 0x1d443a387570efa 0x2b4429f87dd0eb6) (w 0x14046668b3f10b6 0x1443668857169a 0x187458442898a62 0x1cec17281cd0fda))))) (q (q (q (q (w 0x1e1c14482bd023a 0x1f743ab87390efa 0x2b44666853d0a7e 0x2d34280885b167e) (w 0x1b3442b823d0b2a 0x6320e6c53100a2 0xcc01d809b04a2 0x2444246828b01fa)) (q (w 0x92c34c863f0c82 0x10dc01780cd0ca6 0x12441d48859022e 0x216c3e38857167e) (w 0x20c423480cd026e 0x194c09d87a1054a 0xbe5a685010d9a 0x3340178123109d))) (q (q (w 0x2d342808009010e 0x1e8442b823d0b2a 0x14436681cd0276 0xbc40b40338a62) (w 0x10e43ab877d0e76 0x216c42b8b3f087a 0x2d64580402f8d9a 0x33ac34f86210802)) (q (w 0x1b440b408785c6 0xbc4278935010e 0x44c086853909c2 0x4ec3d080330232) (w 0x140459f8009039a 0x215c11e8595169a 0xbe29880510d9a 0xce08c81150501)))) (q (q (q (w 0x1b61a684690389 0x1ba403688ed1219 0x14fa036c469069a 0x14045a640878fba) (w 0x47408f802c822f 0x4f429e8ce500da 0xf84223882f19ee 0xe6c0aa402d91ba)) (q (w 0x131c67f85a50fc2 0xf9446b802d1136 0x14f42768ccd0eae 0x20bc09e853f086e) (w 0x1fd446e83e1088e 0x226c22f89b4805b 0xb420b8439092a 0x14fc1f08447105e))) (q (q (w 0x2d2c117402d827a 0x4f46668b47023f 0x14435c802c8247 0xbc1f081230a62) (w 0x2d1c46e402d847a 0x1d5c29d8cf68247 0x4f41f084f502ab 0x4f40aa418d91ba)) (q (w 0xf84223882f11ba 0x16945ef849882ab 0x1d424088d701a6 0x158c44d8623098e) (w 0x10041fe843d0f6e 0x150421b8155087e 0x1ae44b2882f031a 0x140429880510012))))))) (q (q (q (q (q (q (w 0x4f401684fb09fe 0x8f41f08595088e 0x140408f402d805e 0xbc11e811f827a) (w 0x1ae446788731192 0x556016853100a2 0xcea0c6c501010d 0x345a0e2c2e10472)) (q (w 0x1ae446781550a02 0xb4017853100a2 0x2b9c4e38a84805b 0xbe2eb859b0aaa) (w 0x1b34016865310b2 0x14c40288b4d0a02 0x7361528b3a82ab 0x17ac0df8295127d))) (q (q (w 0x238c036830100c6 0x2a6c0b381cd0a02 0x30b442788590b36 0x1cd41f2878102aa) (w 0x175c130865315a2 0x1b3442d8b3f005a 0x140429f8437010e 0x5562988051169a)) (q (w 0x2394117c6ed0d41 0x114665423d8c3e 0x3332125c495092e 0x14c40288155022e) (w 0x213c43d885882ab 0x166432986cd0bae 0x9840aa85910513 0x556016853100a2)))) (q (q (q (w 0x14c415ec6cd00a1 0x1d5c3c3823c85cb 0x334596838905cf 0x45427a827d102e) (w 0x216c1f085390232 0xbbe2338627169a 0xbbc21e843905cd 0x2d3442d83e108ce)) (q (w 0x205c03681cc85df 0x13d4019806307ca 0xf8429c83bf09da 0xa5447141cd90b6) (w 0x6fc0c8855f1062 0x59c1ad81cd0766 0x166c2aa8a9b0ade 0x33c424a849710b2))) (q (q (w 0x194c2eb8b4d05de 0x554016853100a2 0x14408b82e504c2 0x66c06741178a62) (w 0x2c2c01981ff0412 0x33432188170316 0x2a542b78167006e 0x16bc11d8be10bae)) (q (w 0x1b34427893506e6 0x194c0048b4d0a02 0x554016853100a2 0xa243fd4033822e) (w 0x144019859105ca 0xb2019c02d0a62 0xa94017403798ae 0xd9440987f91016))))) (q (q (q (q (w 0x212a017c3e10ca6 0xf3410586990d06 0x15bc1528c2b06f2 0x235c2cd85551536) (w 0xbc08f853b1092 0xdc09185d70eae 0x14fc27684370872 0xcc01686530a7a)) (q (w 0x9ea017c57907c2 0xf7416f89cf011e 0x235c54d82a502ce 0x175c3ab853b1092) (w 0x13ec01b8a4911ba 0x1244017850109fe 0xcc01685590ca6 0x14f2017c57907c2))) (q (q (w 0x226a01bc4fb09da 0x333408f808f8d72 0x14040474117912a 0x1440178801022e) (w 0xbe01983e10a62 0x68c61685af0de1 0x194c017837319fe 0x11b4364402d805a)) (q (w 0xcc09e802c805f 0xce694881c805b 0x2b8a047c2b30059 0x26a208bc6cd064e) (w 0x14e408cc119022a 0x55605c8874823f 0x66e41f8881118d 0x75442d8241139d)))) (q (q (q (w 0x1b7c1f2873103a2 0x10e4666846900da 0x974486853f0882 0x26a20e6c53d09da) (w 0x73405c815509d6 0xf8401681ad039b 0x5f45c841d1811e 0x1ac42d38c13131e)) (q (w 0x50c12242098ca6 0x1fd43db8b9100e6 0x11040e88209105e 0x74629f8437005a) (w 0x1ca211dcae510c1 0xbd43728a5316f6 0x100c013821303da 0x26a413d833b066a))) (q (q (w 0x243411d82df04ba 0xf8401681ad04ba 0x502130c53d08d2 0xa2640e87d311ea) (w 0x188c48885631049 0xd6c1c3849508be 0x1dc2dc83d307a2 0x23c42e78289098e)) (q (w 0x744130833117b2 0x14fc21b808f005a 0x6b40e6833083a3 0x1ae404783e1005a) (w 0x5dc36b426183a2 0x24442b38779105e 0x35c22f86231906 0xd6c1c3849b092a)))))) (q (q (q (q (q (w 0x1dc2dc83d307a2 0x233c130889b098e 0x333421b81d10d72 0x11a41f0802d0a7e) (w 0x4f45578ad483a3 0x9d432984610d2a 0x98604781d10d02 0x982144c13d10c1)) (q (w 0x74404782890d72 0xb4104828884c3 0x82613081d1011e 0x23c10486b90511) (w 0x6b44b041d183a2 0x1a9c10c884c8413 0x82417d8335093a 0x6b456881cd0eae))) (q (q (w 0x2d1c04783e1005a 0x320a0e6cccd010e 0xe1c24a8467160a 0x16e41e983d106b6) (w 0x215c427893500ee 0x333421b81cd0222 0xb400480870a7e 0x7445a3808f07c2)) (q (w 0x55450e810a839b 0x9744868b4708d2 0x21642d388e30602 0x24920aac02d10ae) (w 0xbec16e86a70432 0x2d1c5a581af13d6 0x98623382e6835f 0x97448681af02a9)))) (q (q (q (w 0x23c1f0802d035a 0xb20aac1d108d2 0x33c418241af8412 0x1a9c47280d70432) (w 0x6bc17d89c9093a 0x74401681ad02aa 0x1c44062820e82ab 0xf4c040837506a6)) (q (w 0x4ec3d0845b149a 0x213c49a80770b72 0x4dc0aa81110f8e 0x194c00481d1039a) (w 0x21620aac08f005a 0xb44308831075e 0x32d20d7c155011e 0xaec15483071086))) (q (q (w 0x1a04230869505e2 0x84c0ad83e10ca6 0xdc16f89cf066a 0x10e46668275005a) (w 0x6bc0aa808f0a7e 0xdc35c815a806f 0x6bc09e8155005a 0x6be0d68982806f)) (q (w 0xde0aa802d006e 0x66a0e6c1ad1275 0x2d1c568875702ea 0x4f466680871696) (w 0xdc0d781cd07c2 0xb201bc155005a 0x154c42041759272 0xcd417982a91092))))) (q (q (q (q (w 0x5540ba802d05be 0x5540ba813d011e 0xb40d68983011e 0x84c66a417582aa) (w 0x2b4416f89cf066a 0x2d1c1f081cd1696 0x260c666853f010e 0xdc0aa802d035a)) (q (w 0x4f40e6403782ea 0xb40aa803702eb 0x49e3668126806f 0x2e4210830110c9) (w 0x49c3ec88170216 0x48c3ab83e500da 0x16c42eb82af18ae 0x33342ac83e10012))) (q (q (w 0x13b429f8439086e 0xb432981558a7a 0x2e44d4419b806e 0x2142ff41cd85be) (w 0x50c0398a4d048a 0x20bc12a83c50c2a 0xf9403681cd0f3a 0x175c1578c570246)) (q (w 0x13b40cd83e10b62 0x333421b84390882 0xdc016853f0a7a 0x32b41718be880db) (w 0x2d342f3810b0d4e 0x10f421c861b0c2a 0x95408c8539086e 0x23c42d87a1102e)))) (q (q (q (w 0xb42d885d7055e 0x4ec09e803707c2 0x250442c406d80da 0x2162ac8b3b0fb2) (w 0x854120895b1181 0xb7c4e783350426 0x1ccc3c08085035e 0x48c1f287350e82)) (q (w 0x13b4093887918ae 0x333421b84390882 0x6b4004853f0a7a 0xabc2eb85b107c2) (w 0x42e09e893a810b 0xdc01681ad010a 0xdcc648406d80da 0x175c093884f126a))) (q (q (w 0x16cc1e940858b62 0x66e1b984c700ee 0x10dc03680090109 0x6be01680370a7e) (w 0x66c0d78c570521 0xdc016853f086e 0x47c40b41af80da 0xabc042808f086e)) (q (w 0x1b401b802d0012 0x1572042c1af027a 0xb429f84370336 0x5d4042806d006e) (w 0x7da01bc02d010a 0x94c09386130852 0x1b62eb85b10d9a 0x2b92042c0d51a21))))))))) (q (q (q (q (q (q (q (q (w 0xacc4b088610d72 0xb401b8501035a 0x18e44c984e881ab 0x2c461a8ac50f92) (w 0xb5419a89a905e6 0x1ae45ec8b6908c2 0x9d419386530d02 0x1d5c0ae8334823f)) (q (w 0x90c093c57905be 0x13e408f88dd119e 0xea427d84ff0a02 0xf8401b80d504ba) (w 0x1a0406086b081ab 0xb419881758d72 0x35401b850109f2 0x140400487d881ab))) (q (q (w 0x2304093419b8ab2 0x237412e89cf05be 0xb4036819b18ae 0x13ec27f850107c2) (w 0x1c82036c0d5006e 0x315c417412785ea 0xb406a806d055e 0xda036c0370a02)) (q (w 0xb40ad806d0786 0x1b603680370a02 0x45c06ac13d10b1 0x1b427c86b90182) (w 0x216208bc681006e 0x13e40ba419b8566 0x45e08b8175806e 0x1a0435c80c101a9)))) (q (q (q (w 0xb1401640d5864e 0x4f401b8501022e 0x23c11d406d80da 0x29437241178d72) (w 0x2964d4810d10ca 0x258401b8501022d 0x32da086c02d035a 0xb541cf83350c72)) (q (w 0x1ae408f8b69098e 0x45e12e86810ca6 0xbe417a81ed0e55 0x13d419a827b07ca) (w 0x47e12e89cf05be 0xdc27c8c57022d 0x10fc61e4117821a 0x45a0d7ccd50e42))) (q (q (w 0x43401b84f901aa 0x7b40d740d582ea 0x9ec2a082f905ea 0x273c16f811f066a) (w 0x2184198813d04ba 0x6b406a88dd0566 0x13fc28083e1005a 0x356036803709f6)) (q (w 0x1b406a8b1f106d 0x7a2036c03709f2 0x11b4274810708c2 0x29c3e18479011a) (w 0x1ae45ec85b9163a 0x13e406a806d0d02 0x3540ad802d006e 0xde01680370a02))))) (q (q (q (q (w 0xf3a036cb1f1085 0x1dc3ac8373094e 0x8ea06ac7bd098e 0x215a083c69d0d72) (w 0xb4329859302aa 0x27c2086c501006e 0x1dc3c383d1047a 0x43449a884f075a)) (q (w 0x14fc29e8ccd086e 0x21842808087121a 0x205c418825d020e 0xb4004808f10b6) (w 0x21e00280370b22 0x11e40a5846d073d 0x315c06c84c70a96 0x210441387e704ba))) (q (q (w 0x1a0401b8591005a 0x1862086c6b917b2 0x13e419c8231148a 0x17b42a980c105e6) (w 0xdc2c886b9021a 0x15ba086c681010e 0x35208bc40d0816 0x44206ac71d02be)) (q (w 0x210446b80d90752 0x72c04285c2823f 0xbe417a81670e4a 0xcec19a827b0462) (w 0x90c03b8a9105be 0x15d446e88cf155a 0xdc2c8802d04ba 0x1e542368a74810b)))) (q (q (q (w 0xdbc1cd8395011a 0x10dc1e983d119fe 0x140426380770a7e 0x47c04288491562) (w 0xdc2c8802d0ca6 0x216043810d000a 0xbec29f83b112f5 0x210446b85010222)) (q (w 0xb542178c38811b 0x9744ac827b0162 0x16442aa80250922 0x1252088c02d006e) (w 0x14fc66683b104c2 0x212441b8501031a 0x2a6c0b381111086 0x2142eb808d01aa))) (q (q (w 0xdc2c8802d0ca6 0x2160868087000a 0x20bc41382fb11c5 0xdc2c88085102a) (w 0xb2042c10d010e 0xb2042c085055e 0x164c42740878336 0x23601b808f10ae)) (q (w 0x33440588c8f0b39 0x11a41808a91014a 0x218428088e3121a 0x205c42b810704ba) (w 0x131c03b82b310b6 0x164401681ad011a 0x21409b8005006e 0x4bc13d408d810e)))))) (q (q (q (q (q (w 0xacc40b890704ba 0x942b7816706f2 0x2342eb85551536 0xdc15785910ca6) (w 0x20c201bc087005a 0x4f401680370566 0xaa40164037810a 0x1b94426402d806e)) (q (w 0x2160a687fa806f 0xafa043c0cb0de1 0x1144008408d805a 0x9a410b408f8892) (w 0x255424340a58e46 0x1aec26188e7171e 0x31642f28653123e 0x25541fc8af081ab))) (q (q (w 0x2e3c06280cb002e 0x1aec26180d511ce 0x17942f18653123e 0x1b2c05240d598b2) (w 0xb451688bc814b 0x4361188c64820f 0x44650d8c8d0f31 0x47e01682bd10a9)) (q (w 0x1641d14155811a 0x1420adc5850b0e 0x41a0bac02d0d26 0x66e34e802d083a) (w 0x201c45d81d310c5 0x194c09b842c839b 0x50c21641d18fbe 0x74419c823f0f5a)))) (q (q (q (w 0x1f7c32981cd111e 0x5d40cd80cd05f6 0x556016880702aa 0x5d40cdc69d0839) (w 0xa940bac107005a 0x5560168155107a 0x2ae34780ab09b9 0x231435c802d170d)) (q (w 0xb4083819b005a 0x66c15781548337 0x181c30183e282ab 0x26141e8858919be) (w 0x33fc088839b0342 0x194c5c4892b00ee 0x164c44789130b22 0xb400481551176))) (q (q (w 0xcca088ca2d020e 0x1994637415585fa 0x164c3e9419b8d02 0x1f4404941cd8fc6) (w 0x13740558083086e 0x69407e8c168107 0x1a141b1891103d2 0x50c04186990c7e)) (q (w 0x194c118823f0f5a 0x20e3bf88070fbe 0xccc0c98063006d 0x1c2c04181bd0386) (w 0x270c0b3835b006a 0xbec65185710ade 0x194c3bf859b0bae 0x21bc08381110aaa))))) (q (q (q (q (w 0x16640ba8051117e 0x47c146802d100e 0x5d462a802d111e 0xbc66f4035805a) (w 0x1d7c20386b50bf2 0xc6c33286810aaa 0xbc0b38cb8805f 0xb4088810704ba)) (q (w 0x208c2e485fb051e 0x1684012802d0fbe 0x110c08381110aaa 0x41c0888035011a) (w 0x41c3298408805f 0x15b434c40358222 0x33c09884dd0cfa 0x1f1c1bc837d0f1e))) (q (q (w 0x18fc323846f08da 0x30a415684870c72 0x155432984c3019a 0x444017803504ea) (w 0xdf42bb4035820e 0xb406a85c8806f 0x85a016c111020e 0xda028cc290c7e)) (q (w 0x14401640378312 0x4440178035064e 0xb6088802f014a 0x15542cf86531265) (w 0xb60888107005a 0x2352017c6c70e09 0xad442c4035805a 0x33ac50b8c3a80a3)))) (q (q (q (w 0x23615388468107 0xd601a85b51245 0xb401a86c711a9 0x2d7c52f8cea806b) (w 0x202c463825d0ca6 0x16ec36384c9104e 0x16ec1558841006a 0xb45984035806a)) (q (w 0x29615288468127 0xd401682b111a9 0x110409d853e806b 0x194c57c8adc8157) (w 0x356016882d0fe2 0x32e2083c02d157d 0xe34160411184ba 0x26fc1d9816f0b2e))) (q (q (w 0x14fc4ca871b136e 0x220c16f850102de 0x5bc088802d11b2 0xb444c88cd105a) (w 0x217c08388e1027a 0xb4408803501aa 0x220c280841281ab 0x29401687f111b2)) (q (w 0xab442f809311c2 0x226406a802d1022 0x24e01688c3005a 0x35142c1884d0669) (w 0x10e421e8ad10eae 0x4f40e2813d131a 0x204444c88d91106 0x1ae4017802d11c2))))))) (q (q (q (q (q (q (w 0x24e01688c30126 0x197c36385a31245 0x24e01a8093014b 0x35640982fb0ff1) (w 0xd6049897d0069 0xd4049802d0a85 0x1a9201ac0930d96 0x9ea049c67b05fe)) (q (w 0x1c640bb872105ae 0x35c121819919a2 0x9744f289c30532 0x47e0748c9a820f) (w 0x29c42c289fb03d1 0x348431e86870d12 0xc3c36185ed0fca 0x2374295806c8263))) (q (q (w 0x894099406d9166 0x15340a3864713ba 0x19bc25b893d0d96 0x4fc52a417581d2) (w 0x5d431d88be827f 0x13e417984e5114a 0x20a442d8b470d46 0x17042e282a5054e)) (q (w 0xd845bd41759086 0x6962f78aa48333 0x1b20e8c9bd08f9 0x82a036c8b302ea) (w 0x7641f384510bfe 0x74e0c98d3a82eb 0x21e24380870909 0x161c2c280590351)))) (q (q (q (w 0x2144016885283b3 0x8265fc8be683ef 0x228a107c2a71071 0x14c43628215883a) (w 0x89626184b7113a 0xacc48e8c3b1201 0x18ac34a869105aa 0xa9c41c825d044a)) (q (w 0x14c44288973103e 0x89661f84c30d06 0x30fc26180c11145 0x4e45ab423b8d06) (w 0x228c20e86550d2a 0x22ac17d810f0f52 0x227411285310476 0x1a0c61f84c3096e))) (q (q (w 0x5cc1528214821f 0x12dc44e810f1072 0x43e61f85310986 0x192210ac13915a5) (w 0xa8a112c16302ca 0xbb4600423b80b2 0x207c0048820847b 0x986004878c848b)) (q (w 0xa263ed8269805a 0xa3e00c800f002a 0x702087c513021d 0x5ea0cac19515ee) (w 0xd44503417b85c6 0x20ca148c6cf12a2 0x2ada14acb950012 0x299c67642a38cce))))) (q (q (q (q (w 0x12dc2a4850f184e 0x294215dc6cf02a6 0xd845b042bd85aa 0x1fc65085d71532) (w 0xaf434b84e7125e 0xafe21b86cf184e 0x1b7415f82910de5 0x143c6138ced056a)) (q (w 0x1b3c0a984b70a92 0x309c1538a230576 0x12dc2a4850f19da 0x19a148c6cf02a6) (w 0x309c287829108a6 0x12dc0a98ced0a92 0x33b403384550d9e 0x12dc2a4850f184e))) (q (q (w 0xa4215fc6cf02a6 0x12dc0a982bf02b2 0x289c15d429188ee 0xa4615681530522) (w 0x30fa15dc62b1205 0xacc14842bf8a1e 0xa4428c83ec8523 0x3092148c6cf02a6)) (q (w 0x2b1a160c519029a 0x25dc34842c58c6a 0x2962162c2c50576 0x722172c5f9073a) (w 0xb1a0e4c6670a2e 0x128a02cc6a900b2 0x18d431f867717ea 0xbbe2d3849285db)))) (q (q (q (w 0xc1631986470911 0x127a11bc2370ec5 0x1e42183c35506ae 0xc462f385ed0d46) (w 0xc6e41d80091071 0x7dc191c00310a5 0xcfe16f8bcc8663 0xd06004802d113d)) (q (w 0xe5c0b081650b15 0x19a1a1c7db0cd6 0xa841a3c5270a42 0x208401682448543) (w 0x307c272878c869b 0xc44353861d09f2 0xd642c385e702fa 0x5843368b4105e6))) (q (q (w 0x584547417d82c6 0x18c447b435182ca 0x192c0c7879686bf 0x540078019097a) (w 0x1fc432f829e86cb 0x17bc1d180090fce 0x197c2d1858b0b0e 0x1f6c0b281610fce)) (q (w 0xa7e00a87f106ca 0x342a1b2c5d71501 0x2df404f81d30c3a 0x142c4ac82430622) (w 0x1e5412e82fb13d6 0x3c00c816f02fa 0x179c3f587cd002a 0x5840b2866b0b0e)))))) (q (q (q (q (q (w 0x307c0d88a1082fb 0x187423589b30fae 0xd8c18882250c42 0x54007801905f6) (w 0x19ac2c583870b0e 0x1e520d8c16502c2 0x1efc32a81b1054a 0x1fd43bb895102fa)) (q (w 0x9a43c983650f0a 0x54007801902be 0x11ac329822482fb 0x6c437b87d68363) (w 0xc4431082af0f4a 0xaa43ca82fb06c6 0x161c3c587f502fa 0x3c13487930cd6))) (q (q (w 0x5840b280150032 0x1e4c33585870bda 0x3c0b2816104d2 0x1f9c3c78019002a) (w 0x5f600c8015001e 0x26a43ca80e905d9 0x1d7405887a505be 0x11ac32981b10912)) (q (w 0x64007878d0962 0x2c3c84225802a 0x1e343c782250623 0x89600a8019001e) (w 0x2d043ca82fb0621 0x58c3c6822505e6 0x3c00c878f02c2 0x1a0435a4225802a)))) (q (q (q (w 0x1e5417d87910a56 0x5840b182f31682 0xa3c3f3866b0f1e 0xc4600c8015001e) (w 0x19ac3c8852b1631 0x3c00c80150fce 0x7bc5cf436b851e 0x14cc19a83390b06)) (q (w 0x1ddc64189df0a6e 0x1fa43ab85a70efa 0x1e141b083b70872 0x3c00c89990b36) (w 0x16443f587cd002a 0xfe467d8bf683df 0x51c11682ed0c62 0x1f7c25b8519127a))) (q (q (w 0xe741c3866b03de 0xe2648d850886fb 0x124447c837d06d5 0x19ac1a882250f1e) (w 0x1e2c0be828f0fce 0xc4400c8015001e 0xc4628b82a2844b 0xbcc17d8b410f29)) (q (w 0xdae17d8cc486a3 0x318c250879501a6 0x3c00c84b70a32 0xfec39a437d802a) (w 0x10d41c883f90e9e 0xc944758135008a 0x1f340f281df0f2a 0x5400780190fd6))))) (q (q (q (q (w 0x1cd4629872e826b 0x1f341c8874f0eaa 0x2a5c3f141df8fd6 0x77c02080471412) (w 0xaa415287770f4a 0x7bc2548471026a 0x187c28187d711f2 0x1a8c35389990362)) (q (w 0x1f7c24881610fe6 0x1f9c2bd87f506fa 0x179c0be857d0f16 0x3c00c878f044a) (w 0x641a84047802a 0x58400a800f02c6 0x1a9c27c8046826b 0x1e3c2f387f5026a))) (q (q (w 0x8940be87e70af6 0x17b400c8015001e 0x6414487e7044a 0xd0a023c015001e) (w 0x6413481358b4a 0x11c3f38015001e 0x5940af89cc808f 0x1a0435c8a6082c7)) (q (w 0x5940af876882fb 0x2dc05f86fe8363 0x119465341df84ba 0x6ae05b81aa83cb) (w 0x11f2023c047053d 0x334a0f7c0b708ca 0x11a112c16502be 0x3944cb42898566)))) (q (q (q (w 0x14ac254429f896e 0xd5447c84a8864b 0x8321a1c49106ae 0x51c044420d8cb6) (w 0x1aec61f40898a3a 0x24b41b0889c86a3 0x1e4a1bec5310986 0x267a034c06900de)) (q (w 0x11ea037c6f7017a 0xe740d2439f876a 0x4fe16f813e834b 0x22e202ac055044d) (w 0x1b542a743ab805a 0xd941b683d8875b 0xd6c08d436d8ca2 0x143c116411b88fe))) (q (q (w 0xec62258c36875f 0xc4a018c08f0061 0x2cd2189c5ad0d8e 0x178437e43b38d82) (w 0x206c1c98010876b 0xf161bc84868787 0x151407b84250941 0x1e9207bc515184e)) (q (w 0x91206fc0e701be 0xf3640e84770972 0x2c5c29183c30949 0xa721e8c46b1886) (w 0x3c41e8429d8d8e 0xf34484818e87a3 0xf36413864b0ce2 0xf5e0d686711291)))))))) (q (q (q (q (q (q (w 0xd432584c90625 0xf341d48491048a 0x115c4ff424587ae 0x1a9c29a83388627) (w 0x192c25e818e879b 0x209c122882107af 0x29ec6408066848b 0x12441a643dd857e)) (q (w 0xe8407943e3905a 0x1974545857e81e7 0xfe615a882c87db 0x1efc3f28b430541) (w 0x208441781ad104e 0x1f9441342a18012 0x14ac3c444018f7e 0x53c22b809b00f6))) (q (q (w 0x1efc02e80650f3a 0x17600488210cce 0xefc21b85dd0c2d 0x17b4534859b142a) (w 0x1664200805d104e 0x20bc150881d07f2 0x1962f689d280bb 0x199c02e8347104e)) (q (w 0x1760048821105e 0x1ee12484db049d 0xf6204dc66b0349 0x6964aa814f8bb2) (w 0x1e941d080df0949 0x2d9c1d240df8cd6 0x19bc254424997d6 0xc40f40f181e2)))) (q (q (q (w 0x93e25b84c31042 0x1fda150c66f17fd 0x2ae42cc85d706da 0xe8a1b6c81d104e) (w 0xa6a1d1c6a900b2 0xfe6313846503a6 0x8b2200c6c30181 0x100e33084bd01ca)) (q (w 0x2c042ea85e91a49 0x101e2b1856703f2 0xd34127814707b9 0x302204c245105a) (w 0x180434a4413868e 0x14a403344218d32 0x1b3403d44278a46 0xd341cb882680f7))) (q (q (w 0x1202214c245105a 0x1c4602442b81ca 0x39421384a0885b 0x10d63338b18885f) (w 0x344a21dc5dd084d 0xcd221fc823108a 0x205c2ef813d197a 0x2c941798ae10142)) (q (w 0xd34333843f0f7e 0x1ae43408245105a 0xd34417852b105e 0x207a050c245105a) (w 0x10fc1a68c43012e 0x1d4a220c245105a 0x1104281813d04e6 0xfec41488190fee))))) (q (q (q (q (w 0x11fa050c0a1087e 0x12ec045443f9906 0xd3422880a10b72 0x22e2148245105a) (w 0x10a41a684bb085d 0x22e0458245105a 0xd34250843b0589 0x3942148245105a)) (q (w 0x22c40b86cd069a 0xd3425d8245105a 0x10d2045c245105a 0x28aa050c5f30a4e) (w 0x166c04d42c586ba 0x10e427985388137 0x207440c8b010a06 0x1d541c844298116))) (q (q (w 0xedc01380410dd2 0x1fa42328483077e 0x10a41ea81e709e2 0x206460f856303f2) (w 0x164c567834d0922 0x914416808b103a 0x8be11786a483cf 0x10e4350841f076d)) (q (w 0x13cc4ef43d58a06 0x209450a81e70c46 0x209a0f3c08b103a 0x122453e80c501be) (w 0x207c4b1846b0962 0x914416834d03ce 0x208c422840881bf 0x22c40e859301be)))) (q (q (q (w 0x37e122882d104a 0xd34127851706a1 0x1a42127c245105a 0x1a041a685dd06be) (w 0x20b406f882f0d72 0xd1c1244351848a 0x22c1a880670826 0x914416834d0cce)) (q (w 0x37c41786b90d02 0x10e458086ea868f 0x205c09e8541087a 0x7ac2ef86970046) (w 0x134c4ce82d303d2 0x207433385931032 0x2c944ec86310116 0xd3421a85f50f7e))) (q (q (w 0x91441686b90d02 0x2b3c58142d389e6 0x150421c86eb066e 0xb540118817027a) (w 0xb4c03385dd0d2e 0x206459282f309e6 0xd3433385930f7e 0x20b4045881d0d72)) (q (w 0x207c50a852b048a 0x208c1a683470962 0x164c06f882f049e 0x20b4412808b103a) (w 0x2b3c60e4067848a 0x106421e86eb073e 0xe4206fc53d0a82 0x93e1db83bf0082)))))) (q (w 0xb4e28184390a71 0x19a19bc3a11519 0x109c294865314de 0x209a1a3c4b108d6) (w 0x11ac1a384a30cd6 0x1a3c0e50962 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(4,712789),(5,17114521813),(6,468426593351049284),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,1148553157863252130),(18,1044961022799356073),(22,14295179351),(23,17247961152),(24,8560271153680745021573),(25,109955995058228),(26,1026937826451980375),(27,73753182891143744342892677),(35,1573027),(36,1108005919353659542),(37,8191327264454791561351),(40,16711991360),(42,609136625549358428175966994583),(44,140203236565127),(45,7305658333200229924999),(46,77378373709265926932037673),(50,1153061708850061534),(51,125358151467060),(52,963863238788849750),(54,7181353014),(55,46733808115765),(60,1153061707440578750),(61,125907034841250),(62,515044718053547161498277707908),(63,981897982156013608),(65,262473816140654823666065154054),(66,1013402285940146216),(67,604184865318384903032535417000),(68,15101190279),(69,13490356276),(70,136352394838070),(71,119860794826885),(72,1153040266158547149),(73,69825297080375),(75,53332622876737),(77,127008962699471),(80,17114521807),(81,1324092927747874822),(82,16711999701),(83,140754602934447),(84,314465182945278272999891836969),(85,53332622778385),(86,9445831971607087161512),(87,7748447747163028619411),(96,1153061709118496990),(99,9076622340864584368191),(103,981897982156210240),(106,9371765736939972976680),(108,1035953272043544681),(111,2109620691987555080316468865810464),(118,972895730301067411),(120,999917328870719671),(121,8523368657785120546951),(123,1153045214162247887),(128,9445881507353758081184),(131,17614319682941620644724054434190311464),(133,53329938153505),(134,797206957395509303),(135,140752589643860),(136,35737819324452),(139,9003056068993060839629),(140,51130982113313),(141,9445764336788705812500),(143,1040449725517078711),(144,77378373754336014845100192),(145,17046528094),(146,98962757951540),(147,118780872779649556926545964),(150,9076843046387410395302),(151,137454792908861),(152,77078097843478995083387042),(154,127007083225174),(159,436884901539946513),(160,140202632192162),(164,8560194579841823293585),(165,126458468614348),(167,1099005318041018564),(170,571992890830880815),(171,140200551743650),(172,123709554950289),(173,609138438975003871660595593416),(174,14905446628856175190060),(177,1062977070777933987),(180,17614035657403322253988199937570127876),(184,1153061705292939440),(185,17114603703),(186,76775349870719781553152165),(188,10773132750418941878276),(189,88255274455431388676268036),(190,17114636476),(191,35738289045525),(197,810742502202318980),(198,572010484829118496),(199,136905574113496),(202,38387896246718663948828679),(203,15101190304),(204,481942341511979081),(205,140203236532414),(209,1099004217455689929),(210,73752998423698609201070285),(211,837766849014022289),(212,819750800968704134),(213,14647097636781151133702),(215,9683530055974472675523178019271357606829696057384),(216,15369535651),(218,1148554259388268664),(226,35737148137504),(227,77380034168461628520775712),(228,140202833797310),(230,1026930677142986857),(231,140202833518754),(232,414377898989232148),(233,2150098843603716459575852614696964),(235,8302007728900203405472),(236,609138438975003871658447847592),(238,124809201172684),(239,212951378866001689299296362502),(241,90713400713236),(242,84023517686049007905202226),(243,8412526015369980846132),(244,102266259734690),(247,50583239565331),(251,963875881494413376),(254,2150098845719558045365482201071620),(257,127008023060627),(258,1153052362061512877),(260,9445858995951684329604),(261,1071984268623061157),(262,117112082825397),(263,116561185243190),(266,35737685008401),(267,16779092193),(271,860289795288826018),(274,125908377215139),(275,609136625549358428175966994566),(276,9076770979996205965462),(278,9076798003793396162710),(279,1648387290794016846),(282,123151745286184),(283,17614096561584327188257083269163917359),(285,74356280566225577106915463),(286,17181450413),(289,454899300049502253),(290,16711581748),(292,5172623584951930333818784113606856),(293,262471701406067353584732307528),(295,98531291608713162979352644),(304,954843394345042007),(306,1148545463832027298),(307,1067410293070004260),(308,657599221734514775),(309,81919790981188),(311,141298519490600),(313,69823350923296),(324,1384611),(327,14362632313),(328,15101255873),(329,77380033916260054219915316),(330,981902380739707084),(334,1121531563521777865),(335,15101255878),(336,999917878962176183),(337,1148548761964495063),(349,17181892844),(350,103909553528885),(351,1153045214363582679),(352,1153045214095024321),(353,7969898772232433639560),(354,436895898602676297),(355,140203236565158),(360,118211795779765),(361,572010485164662857),(370,9408884439714182652111),(371,314468809981099632956333981762),(374,9261238420729274294334),(375,9261373537515665170594),(386,118761551454356),(387,609133602681357510002217107588),(388,106115691282594),(389,9408938480159858057399),(390,106115690905654),(392,140203706294487),(393,1153049061714428049),(395,436895898602569768),(396,1148522920622260386),(397,117661972742198),(398,3837251556495415623687),(399,70126220906302428157116551),(401,7896071221203576725568),(402,9408947481311798935702),(405,9445201395629431267348),(408,963875881494577216),(411,8523368657784918950023),(415,53330676531253),(416,123153423269975),(417,74357129229031411410845828),(418,136903627808916),(419,118211795648564),(420,80273342496835),(421,262470492295739760873408970758),(422,117659824758836),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,9261310487120478986302),(434,15504023716),(437,572017630178107414),(438,64080595611976309398118452),(446,8302012231942960496709),(447,954875284611965060),(448,1026932878649892996),(449,1026937276696404100),(450,574473094970082798742581878982),(452,262472306053458114634320543810),(455,9445881518899099697314),(456,1468220762757849094),(460,70125667499474967975755911),(465,9408879935014238273736),(466,1035941177416278150),(467,2150185501824687082370019671310342),(469,1144031967391498361),(470,1013428677374386336),(471,9076811514592278274198),(472,1121520017173315791),(473,9408884439714115485872),(474,9445777913566272553133),(480,954878033323925636),(481,8043748802220925706402),(482,1031443076219510932),(483,3837377681477190885412),(484,8523368653936024666308),(486,38387453493360987906490416),(488,74356907868130568134123682),(490,38387896246746154290192452),(491,16711999703),(492,1099008066954502340),(493,140754603114701),(494,77379554463065165572341812),(495,92362601037864),(496,67),(497,136351522152500),(498,15053020595190753755202),(500,923326993851793540),(501,1153041915627348168),(502,77380661416341023722627262),(503,932334193106534532),(505,17114652855),(506,986377388634980484),(507,9408879919620000505909),(508,17613995154484441645428280801531969540),(511,140203236532431),(512,1148555359436914881),(513,136904097620183),(514,125907840344228),(515,172881887584471195191372177407473497948218),(522,512560070679870683213390626860),(526,1144041311025496151),(528,137455329992892),(533,972895730502107281),(534,950370033166598281),(537,134156258074812),(538,140203706269911),(543,110016086962608883194429460),(551,262463237818372264576912883718),(560,140754602860717),(564,51682885427219),(576,972888030498160785),(579,118761551593620),(592,999917878962077846),(604,16711868617),(614,454896551404675113),(616,9445881510652762488994),(619,9445602264933595472032),(622,103915996954786),(623,8523368657784919367830),(626,122060220833975),(645,571992890495377430),(646,311992929939422362203222278210),(663,137454793040060),(669,14905446628855638204448),(677,140203169407180),(681,17114652862),(683,15436906723),(688,17114652865),(697,1062977070777794724),(700,53331481927712),(705,571992889958408224),(708,1071984270166769830),(710,9408879921819226218658),(711,77380255493383714034483388),(724,1116972980796063751),(734,31435797989182994966487072),(739,29140078370836),(742,436884902143926289),(744,200118431940684),(745,200118431940652),(746,200118431744044),(766,65894242622850078675615876),(767,1144045712428351662),(773,1099004218328031428),(775,140203236507841),(797,53332018733109),(806,136904567062696),(825,15101239489),(831,292763115857379348),(837,74357940935341590908985522),(843,17181802684),(845,1153055660260712622),(852,140203236565190),(857,1153058409375523029),(873,99515802632276),(875,1751936540138848260),(876,53332018872340),(877,1769950938648330244),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,1148539963052564642),(884,1842008532686258180),(885,3984965149814021595204),(887,5922721126019523290836145675747332),(889,1026930677478531177),(890,1153061709118496958),(891,46733606690866),(892,3186967),(895,212945636320753039272520499204),(896,16442654804),(897,3350807),(900,8191286718314249896081),(903,1040457423104934056),(906,3350821),(907,1153055657978871970),(912,1769972931565568044),(915,14352044320389790793794),(916,1819512527466643500),(922,14499618272979467206722),(923,14794766178158820032578),(929,10773132750418941878293),(930,21103644531929143198848045331077283846),(932,140202162430114),(933,1153048513569259688),(934,51131653275669),(939,14942340130748496445506),(940,125908377215123),(941,14610298737421724516418),(942,14430150837),(947,3318097),(950,46733606707253),(951,80273342496875),(952,1107989974220161190),(953,3837359656632179826705),(955,756685010740740136),(959,17248010336),(961,38387305919405099762327593),(962,1026900988382969956),(965,900800198816596040),(966,954843394345042004),(967,864771401797632064),(968,1143994578694602878),(969,963850593599782998),(970,819735405523927094),(971,126453636186244),(972,1008886589873487968),(973,257522057164208510473557360676),(977,1148548212611014818),(979,16712015972),(985,1062977070778040484),(988,140202833805519),(992,140752857825467),(994,125909182521477),(997,3984965149812410720297),(999,3837377668281373466660),(1002,1153061708849864894),(1008,7969952806079831261316),(1010,1148544911525945506),(1012,468429892288651341),(1015,127558449995952),(1023,3837377668281373466665),(1050,1026930674324283433),(1062,1819512527936528430),(1070,136902083084340),(1076,8449581680390435315848),(1078,1117012568181407864),(1080,1035953266741813289),(1083,454893802491289620),(1086,257522056942888122233301475381),(1087,9445804950009323200717),(1090,1116972980930379896),(1092,32989308690452),(1099,572024230267854903),(1114,851279296895164548),(1125,9445881517800192221346),(1133,1153061706232332450),(1137,70126220505421030774784055),(1138,69825297276990),(1140,959359089606967336),(1143,34088551882774),(1145,9445764400567830413474),(1148,10134519894),(1150,8053588008),(1151,125909182521520),(1152,130306355789908),(1157,119305065365576),(1160,118761551708341),(1164,127558718603428),(1167,140204108947644),(1171,1013428673481703560),(1172,81917978796085),(1173,119303454752840),(1174,119303454769224),(1175,981897982156275784),(1176,633902377916810261919564226722),(1179,73753182891143743537709225),(1182,135255031472338),(1185,972894631594926281),(1186,100617394061364),(1187,141299458768950),(1189,1153061708715884732),(1190,999917878962102407),(1191,572024229194113079),(1193,3726625148993387438100),(1194,1031444175731146949),(1195,140752589496480),(1196,30240126828564),(1198,1116974629257904180),(1199,17181745340),(1200,4295393320),(1203,262470492037476332793191841836),(1205,7933005284632488460420),(1207,140754267316412),(1208,123314344747336099095494722),(1210,3579051173861910544396),(1212,2576128492271751832382223520538665),(1215,117653515960360),(1216,118761551708308),(1217,3624304680),(1218,8560262140434176327816),(1219,1031441426817859781),(1220,17181548732),(1221,9076770979996205916295),(1224,954851638131720256),(1228,69825498669118),(1229,1153052362061684944),(1230,122060489244826),(1231,46733808001044),(1232,17181802675),(1234,35737685082132),(1235,123709957996704),(1236,32989040254996),(1237,53330676531248),(1238,88515048603696),(1239,97317584117820),(1240,136903425425460),(1241,571992890495352870),(1244,8560262140434176311432),(1245,8560262144832491298952),(1248,136904768684247),(1249,47832917008403),(1250,33551602609416438540681262),(1253,8560257638483816398993),(1255,35737685065760),(1256,436900845800923153),(1257,1153061708850118878),(1258,32039670540121858879045636),(1259,51131653275696),(1260,9445858999799370858658),(1261,32989040255012),(1263,454914145604223049),(1264,123709488275639),(1265,9003056068993060806857),(1266,34088551882790),(1267,633896635297801651700370899106),(1268,3837377660034230853670),(1269,571992890495377446),(1270,571987392802971689),(1271,53332018872373),(1273,69822679752751),(1274,35737684967444),(1275,9445881521099734106327),(1276,8412616123095850721344),(1277,77380034150470326601253037),(1278,2398355985748178935849),(1280,2150175606465544500002193808932908),(1281,1148555905367113890),(1282,9445804950007846592688),(1285,454899300049428500),(1286,77375717022312401400668201),(1287,454914145604149268),(1288,3837377677628094857224),(1289,74357940935341591244529842),(1291,32038969464754120205443078),(1295,1076480171736342663),(1296,391843407506776071),(1298,8560320698775009263749),(1299,15101239456),(1300,69825297104947),(1302,1843413),(1303,53332622876704),(1307,1148553160883396798),(1308,1153061708850118846),(1311,936844940499099784),(1312,1121513419298078901),(1313,47833453846550),(1314,114905475432480),(1315,1031443076219043973),(1317,1148553160883421371),(1319,454892702778163205),(1320,46733271162933),(1323,69823657410009289765077124),(1326,633897239760463712101279219780),(1328,140754267447484),(1329,9002984003701568995476),(1332,1153052362061488304),(1333,1108012517094449353),(1334,122060287959238),(1337,40878426359450087458638502489129926804),(1340,9445746397715736682656),(1341,9445746394417134690464),(1342,1098997070630109317),(1343,7969930299079226622021),(1345,1035937873579024425),(1347,9076843046387410083975),(1352,55528894382085),(1353,127558718603460),(1355,1040457422433992870),(1357,1099008066954502308),(1358,134156257820795),(1360,9371972920119111884869),(1361,572010484292018208),(1364,2150158270771006118239079124811820),(1365,9261364533069014925476),(1368,8412616117600708796470),(1369,8412670170691841892436),(1370,1071983720276877513),(1373,1035941177416278183),(1374,490934144717955118),(1376,70126220933327874010955926),(1377,382843355748802580),(1380,140751247286460),(1383,53332421550148),(1384,69825498669088),(1385,292763115588943889),(1387,17114521790),(1388,140754602877118),(1389,103913848496181),(1392,17114521793),(1395,9003051565390950203560),(1396,1148524020469465248),(1397,1153045214162182345),(1398,1098997070630109205),(1399,118211795820692),(1401,972895730905170070),(1402,1117010915222388856),(1407,972895731106496695),(1408,4021795574921199894572),(1411,4021809092317285990449),(1414,32038895664264827462058000),(1415,140203236171938),(1416,2287643990610569142309),(1417,900818887225442325),(1421,572010483352567863),(1422,140754602934455),(1429,247725470584791078),(1433,9445701345220747591734),(1435,1153052360450744493),(1436,9445881521098727366875),(1438,468429892825489444),(1445,69825297129531),(1446,17248010304),(1450,1148544913740849353),(1451,103908211408928),(1453,15101239441),(1454,108312969494662),(1457,15369773244),(1458,1040449725718405270),(1460,17114759356),(1462,1148544913472233662),(1464,105011884277854),(1468,140754602811585),(1469,58830852235332),(1471,698225990771489792647470661644),(1472,1153061708715491501),(1473,1153058959936422061),(1477,9408947490108965724326),(1478,14905446628855839596585),(1480,140749636485282),(1481,17114243245),(1482,981902380337037398),(1484,436895898267099168),(1486,9408947493957323702462),(1488,74357498236005667501957255),(1489,134156257820859),(1495,70126220906306276918108296),(1496,8523368657784785150088),(1497,1117012568382709880),(1499,8523368650087532626056),(1503,15101264073),(1504,633902378211985201893505482950),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,436900846203641888),(1508,70126220825214540153864254),(1510,53330676531260),(1512,8523395679932774949014),(1513,574473094970082794893887996036),(1515,968389929234120836),(1516,140754602860749),(1521,292763115857453076),(1524,2576128490155799620174094440783916),(1526,140204444541154),(1531,137455329968353),(1532,17181917413),(1534,1067410293070250052),(1536,17181409453),(1539,4990042280206309504225034221305990),(1540,609136020532996765652469596294),(1541,141298518982696),(1542,47832447107091),(1543,1843401),(1548,9076770979996407218326),(1551,3837377684775725768740),(1555,1153045214162182304),(1558,125908377215157),(1559,1121515068766961797),(1560,1108007568621101266),(1562,140754602811582),(1565,454896551270432809),(1571,9445858999802390913197),(1573,1153045214564901065),(1575,9408884439714182586569),(1579,2089189),(1581,1148554810553467081),(1584,123709756727450),(1585,1013431976379072695),(1586,571992890830938160),(1588,571992890830938144),(1589,1121520016569286804),(1590,292768063391268881),(1594,119311306784854),(1595,16712007895),(1597,959377231616049297),(1600,1153045214162165920),(1604,9445881507353825304784),(1605,1040457422434017446),(1609,1148544913942175945),(1613,1040449725517078678),(1614,574474002033395896488501248134),(1615,7084401001952498221200),(1617,1044961022799421613),(1619,10256777048639016419346),(1621,1040450275608510665),(1623,589329584920792349826102902918),(1625,954875284611965093),(1630,17181802557),(1638,53332622811168),(1639,136903760986196),(1640,19948973304261589440970756),(1642,144294679032498808326202026140991415001134),(1644,8412679160296561352741),(1647,1008926177124515936),(1648,1153052362061488329),(1652,1153049063325302960),(1653,454892702778335252),(1657,105565801316527),(1667,382836208453361669),(1670,81917307691044),(1677,1035941177416278159),(1679,454910297112125460),(1680,9445881521099197178046),(1683,1116998272919339061),(1686,604186074354943536044875022504),(1688,69827176308815),(1689,3837377684775725506565),(1691,69826370871355),(1696,32038674249289998237229062),(1697,17114636513),(1698,14905541226988472623148),(1701,19647332235249081842475045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa19bc0ef066d 0x1b5464041f583ea 0xd7e35c8bd886a3 0x1abc4ec822b13a5) (w 0x194c35c822b8d02 0x102617d85cc873f 0x92209cc750911 0x87a012c5550b42)) (q (w 0x2e2a100c2c90402 0x219a10fc62f0c56 0x11d434542c9805a 0x109e0af8364883f) (w 0x10a633683a11741 0x20121a1c4f90685 0x10ee401842f8012 0x110632b89550add))) (q (q (w 0x110e4548009116d 0x2eda223c3610dd5 0x259a224c35506a6 0x1eca139c2730af2) (w 0x57c225c5d70b5e 0x28c14d415f82ca 0x192c0c740a38532 0x63e3618b7882cb)) (q (w 0x2baa201c5230805 0x19444f144518996 0x119e317869a88ab 0xda0d1c6570345) (w 0x1ae45c040378cb2 0xdf625b837c88eb 0x232a14ec64b0539 0x1b3447944798d7a)))) (q (q (q (w 0x123e3288ae6891b 0x2842249c6cd0e2d 0x19a409844958b26 0xbbe31a82ee8263) (w 0x21a056c6cd0159 0x75411b40878cae 0x8de1148a7283ab 0x77a0eac1d519a9)) (q (w 0xd3c1fc41df87c2 0x20ec6328852869f 0x11641d943f99172 0x92e091824a892f) (w 0x18542c3821d03b1 0x1b043438b3883b3 0x280c10e85868933 0xf7a24ec6650c7a))) (q (q (w 0x1e52019c0330b32 0xf7e1aa835715fe 0x22bc24fc0091141 0x6f659581bc894f) (w 0x1b342eb8aab14c1 0xf040ec44cb8ca2 0x19ac2c281890306 0x166c1ec8a9b0aaa)) (q (w 0x4e463641838cb2 0x136e28c854889a7 0x1386004802d1145 0xec2271c66f1081) (w 0xb440143b18a2a 0x13a6158824489cf 0x2f42275c5130a91 0x12ec21544fb8976))))) (q (q (q (q (w 0x1afc2f683ec8857 0x276c50b895887db 0x12a4078805489ff 0x156238866b0a46) (w 0x152078c3971395 0xb544d640558aaa 0x118c232834a8a0b 0x9ca23ec48308fa)) (q (w 0x4f42818583038a 0x2c042b14273812e 0x2fa43818ca68a0f 0x189c231846507ca) (w 0xb0636a82c087cb 0x69a284ca430531 0x14642a241a784a2 0x1d5c3c3822e84a3))) (q (q (w 0x143e32b8a9a845f 0x144e1ce851518c5 0xd34289870f00cd 0x208c0d68245105a) (w 0x9cc09e8ad08a27 0x2064414808b103a 0x2514289882f103e 0x144e1a3834c84e7)) (q (w 0x9ce122882d04e6 0x9ce139828d1305 0x1b0c02e45158aa6 0xc8428a405d8d3a) (w 0x482139c82704e6 0x123c41341218d9a 0x17441781e712be 0x208c36687f7103e)))) (q (q (q (w 0x145617c86e280bb 0x17413982450571 0x79631381e480bb 0x17412285131059) (w 0x144e40b82b300bb 0x174c3bc86f903c9 0x1b34129829283cb 0x7cc0fd8c65102e)) (q (w 0x187c35185e703ca 0x79c2ac849100ba 0xd1c40f8273102a 0x1de42e8405d9046) (w 0x156402e82c50e4e 0x207c40c882903ce 0x2664045881d05a6 0x11ea02ec823068e))) (q (q (w 0x49640f89df024a 0xeec21e802113a9 0x2a5c41341e5876e 0x27120f3c191070e) (w 0x2064414836d07f6 0x20920f9c245105a 0x7cc22381e503ce 0x864021834b08fa)) (q (w 0x119414b82990d46 0x20a409286270c3e 0x22c40e82d3103e 0x205441183471332) (w 0x144a02ec05d04e6 0x174139881505f6 0x207c279882280bb 0x20b41a6805d068e)))))) (q (q (q (q (q (w 0x9141f1405d848a 0x28462b80668117 0x22c410805d105e 0xf72033c14700bb) (w 0x20b41a686cb096e 0x176033805d048a 0x2fa2033c4311a35 0x239435082e30836)) (q (w 0x187c23183fd1352 0x14e405e89ef0906 0xab4429408b89e6 0x266a092c8ad012e) (w 0x64c0de41e58d96 0x79e156805c837b 0x7ce05e8a271139 0xa9c41d82d51352))) (q (q (w 0x7cc675424596c6 0x9744028245115e 0x7ce15982a71076 0x172122c5531161) (w 0x146c5ca425385d6 0x166c65142738a22 0x1b2c2a242938aaa 0x3fc03982b8868f)) (q (w 0xae6016849e80e7 0x8b2152c2a500b9 0xf42116c6670a42 0x24455434b895a) (w 0x24451434d9172 0x1cf4181436d9162 0xeee27088b08607 0xd2a1e8c3411159)))) (q (q (q (w 0xae4457434b8cde 0xc0e39083028573 0x9601282ef17f1 0x6a177c4bd1075) (w 0x284c00843dd883e 0x7a40c585d904da 0x12d415f426d9a5a 0xdee1bd801087c7)) (q (w 0xbf619a82fd074d 0x59424884c90635 0xbbe155816505de 0xe9e1eb80091171) (w 0xe9e1d380a51155 0xe3606b838d0935 0x57406b80270dc9 0x303413d827d0486))) (q (q (w 0xa3400289e50536 0x10c0ef43fd84ba 0x142c4f5827f0837 0xa5a20fc25d05f6) (w 0xa5e12e82990836 0x27ac06981911581 0x114c067441b8a16 0x6f45108082819f)) (q (w 0x5bc12e828d000a 0x10c600488528107 0x29442843d787ae 0x39457940a587ae) (w 0x29615a80a487af 0xc7a24dc16f078d 0x844199431f950e 0x12f426484a6893f))))) (q (q (q (q (w 0x10243d4451182ca 0x146e158864c8a27 0x592288c511056e 0x190c24444cf899e) (w 0x20041b088028a6b 0x14fe35b822a8a6f 0xac402e816f083d 0x132421d8511199e)) (q (w 0xbbc15b8165097a 0x44405242b1814a 0xadc21d816f05de 0x26c425e84c90a22) (w 0x59426482b10012 0x132400489b08223 0x11d40ab42b182ca 0x168c1f6827b05aa))) (q (q (w 0x11c158825d02de 0x144417780a5064e 0x132432582b70876 0x4441d38165097a) (w 0x2fb42a88c1e814b 0xe9c288816f0b2e 0xadc264843b0222 0x12f4052888d199e)) (q (w 0x259a052c4e902ca 0x133c052411185b2 0xe6c54383ce814b 0xac600885fc82cb) (w 0xbbe44b84230711 0x2e421c4c43110a1 0x5c15843a78be2 0xfb60a684da8563)))) (q (q (q (w 0x2fa2138c27107b9 0x3ac25143dd86ba 0xbd428a442388e6 0x11d63a4805c8863) (w 0x1dda264c52100fd 0xc9c47e44cf985e 0x309c03f45118ce2 0xc9c04284eb06a2)) (q (w 0x199c011896e810b 0x1af4340802d100a 0x204c28888110f76 0x24570880486a3) (w 0xd4640983511006 0x2440184bf0109 0x21616086d5100a 0xe4e1c984bb07ad))) (q (q (w 0xc9c64d845f062d 0x214403880b01ca 0x1fa042c4770876 0x14cc1174317857e) (w 0xd7c264422f8872 0x199c3dd80a1073e 0x12fe00184e687af 0x132640580a51021)) (q (w 0x21e2638373010d 0x260224bc5a5092d 0x23a4258851588d6 0x29ec640807e8a87) (w 0xd1e22983468a8b 0x9221c7c52b071d 0x1fa124c3f10a42 0x2aa413e407f8a52))))))) (q (q (q (q (q (q (w 0xcd419d82130cfe 0x69632b81a484fb 0x10721f8c02d1149 0x13fa2a6c561055a) (w 0xab402e874513da 0x14041c684690126 0x22ac16483f10a9a 0xab6001802d0ac2)) (q (w 0xab615682b3097d 0x12fa11ec6cd0479 0xa9c15988390152 0xc16a85010592) (w 0x2a601682eb00ba 0x333456882e70495 0xc16483f1031a 0xc6a125c5010d3a))) (q (q (w 0xb424882ad054e 0x5243d4424b8496 0xab444585a50276 0x1f5c12582a71072) (w 0x2a60548003005a 0x12441e8899112ad 0x52636683270012 0x240a480a91145)) (q (w 0xeec2d288e28153 0x2efa125c2fb0922 0xe2412583d11256 0x241d484910152) (w 0x92e0738b648153 0x172066c0cd00b9 0x9d4068428b8516 0x30e061805c81a3)))) (q (q (q (w 0x172064c0c900b9 0xa1c02e4285850a 0xb2632a805c850f 0x172173c65b00b9) (w 0xabc02e42eb8cb2 0xbc613a82f0855f 0x172174c2e900b9 0x62402e4187830e)) (q (w 0x62e13a818a8313 0x172141c28300b9 0xb4402e438d9222 0x12fe26e805c85a3) (w 0x17226ec7e100b9 0x2e4c02e454d8dce 0x157e616805c8abb 0x1722b0c6d300b9))) (q (q (w 0x1d7402e40af815e 0x15b613a8cf28ad3 0x34b20a0c14100b9 0x73c02e457584ea) (w 0x15ee13a8b12839f 0x123a2becb0f00b9 0x9d420e448f84ea 0xde01b805c883b)) (q (w 0x1722bfcb9100b9 0x290402e420d841a 0x162e13a88b48b03 0x1722cec2750e95) (w 0x49402e41838306 0x9b613a826c824b 0x172039c27500e5 0xe9c02e42938526))))) (q (q (q (q (w 0x21e13a808680bb 0x9d61b4899f149d 0x22a41b4c0a51145 0x92625b8248874f) (w 0x5360a681f303cd 0x7720f9c2ff0e89 0x127a0eec58714d2 0x2eba17fc3fd02ba)) (q (w 0x14ac53643fd8966 0x74c18e86e4893f 0x12ce0658a46863b 0x1d5c5e681c51a89) (w 0x66c45545a3827a 0x22aa0cdc2f305f6 0xab444585530152 0x2a60cd885105e6))) (q (q (w 0x5261d385310291 0x2acc2cc80251005 0xe9c3eb81491116 0x222a0cdc6cf1146) (w 0x22740cd82ad0292 0x1aaa0a4c3a71146 0x66e33386870a42 0x15ba156c597078d)) (q (w 0x16d61b885d90b5e 0x97414d80d3124d 0x22dc05288b08537 0x28e410086128b77) (w 0x16fe16a8b1a8403 0x170e10c821b13c9 0x22ba2e4c17d115d 0xb54534859b099a)))) (q (q (q (w 0x17b42928ae9172a 0x1b0c3ed8b6d0fca 0x2014458818f062a 0x172e0a281e70566) (w 0x172e2e582a71075 0x14945ca45cd90a6 0x10b426388688ba3 0x21a2e9c759044a)) (q (w 0x13b450040878b5e 0x103421282b08bc7 0x195c2d98937079e 0x11b432184c706e6) (w 0x174c3ac8225085a 0x21e0d1855f010e 0x68e237846d0561 0x2e7202bc0570475))) (q (q (w 0x1ab2112c52d0c6e 0x24273423b8632 0x1b5469380cc8563 0x14642a185490096) (w 0x12ac338814713c2 0x12c15888048097 0x1e636080788097 0x1a8a18cc0410dd1)) (q (w 0x148c03f43738b86 0xf5e1eb881280ff 0x103615885691009 0x2b444d28aa304f9) (w 0x103457682df027a 0x194c23587fd101a 0x15e415888050962 0x12c4038801027a)))))) (q (q (q (q (q (w 0x12e158880507ae 0x14c0a283090255 0xaea029c0e7094a 0x42402986350412) (w 0x29f40f088e9018a 0x8f42498489090a 0xfac329846b0f76 0x12c3fd84b11816)) (q (w 0x23a2025c2b1100a 0x250c577807f129a 0x2014235804b095a 0x198414e404b8562) (w 0x133a029c04b1022 0x11ac25280ef01d6 0x12c4088661095e 0x1fe4179805681cf))) (q (q (w 0x1a4433b894f0d4a 0x121420786c71342 0x14a403f8813074a 0x1fec32784f90a56) (w 0x1984257846b0a22 0x12c40880a501ce 0x12bc2358c3100a6 0x14e02588110cc2)) (q (w 0x204203fc65d0a7d 0x31aa073c04b0a36 0xcfc4038a2701f2 0x18e433180d509d2) (w 0xd4262829d18b6 0x14443fd864f01ce 0x12c4088053100a 0x14e16b88888097)))) (q (q (q (w 0xa9c129808b0ff1 0x1ff44068c0b12be 0x39e3fd804b1006 0x8aa075cc571025) (w 0x3be35d86670a2e 0x12c3dd843b0ca2 0x1674110857e8213 0x45c36587ef03ca)) (q (w 0xc5c32885550b36 0x201404d84b70d96 0x12c40187bb0012 0x25c07341179016) (w 0x12c4018117100e 0x7b44ed40e781d6 0x4c076822681d7 0x287c18f40138cd6))) (q (q (w 0x4c018877702ca 0x2ad4335859f0aaa 0x152009c4bb072e 0x4e00983970b3e) (w 0x2b2018c5ed1025 0xf45eb40558ca2 0x12441c383910952 0x18ec01940ad8cd6)) (q (w 0x294408803f06d6 0x25d2019c04b1006 0x1b7c00f8021027a 0x200c3fe809d0206) (w 0x27c06d401f8096 0x1fe422f836b08fe 0x1ddc1d084290952 0x93c1dc8033003e))))) (q (q (q (q (w 0x1fec69b866b0922 0x1bec3ad835b00aa 0x1d3c05687370e0e 0x3941bf83fb0e6a) (w 0x175c2b783650076 0x200c40687fd09fa 0x155400988010096 0x39c27c85030ca2)) (q (w 0x7ac136401f8f76 0x1a8c06a8d45054a 0x7c299847b0c3e 0xd6c1bf83fb1786) (w 0x175c1b2856f0076 0x203434e809b0be2 0x19ac07387fd0f76 0x1fec328804b1006))) (q (q (w 0x155400985e700aa 0xa940c140138062 0x13cc24180bd003f 0x1554328856f06b6) (w 0x175c02588030026 0xa9410585748027 0x15c401d83c103b2 0x161402585d70ade)) (q (w 0xc6328866b0aaa 0x4c403848f16c5 0x225c33b82168067 0xee3fc81091026) (w 0x201c01d82910ff5 0xa9401885e70026 0x1d3c12740138066 0x4e2cd80128063)))) (q (q (q (w 0xce1ae843d076d 0x202a01dc0bd03a1 0x189c08d40138026 0x10ba01fc0bd0dee) (w 0x4e02588030026 0x10e4f2804311dd 0x15605e82df03a1 0x2f3204ec1ab08f9)) (q (w 0x27cc42640ad9a8a 0x27cc0d740db8672 0x2c6c19c82e105b2 0x1ff440687f901aa) (w 0x28bc2818ad10d3a 0xa9409e804b1006 0x9ac14540d58a82 0x12c004880281cf))) (q (q (w 0xc639a803081db 0x1b5a05fc0bf04e9 0xcc38683bf0082 0x119458081790fd2) (w 0x277c0fd8027804e 0x2b3c37582d3078e 0x1c543a1856a8207 0x42627889711602)) (q (w 0x19dc30e8bfd0d31 0x46e0fd81f4822f 0x1c9c0848779087d 0x2b3c278811707aa) (w 0x426164811b05aa 0x40e08481030905 0x159c580861d07a9 0xf5428341098ad6)))))))) (q (q (q (q (q (q (q (w 0x9e423f861f0c46 0x40c43e84f10212 0x93a081cacf0236 0x158c3a7861d045e) (w 0x4262788b010e6a 0xe2c2ea81ab0ef5 0x10e430e83b70ac6 0x426278810907aa)) (q (w 0xb4c241802713bd 0xc2013cacf0dd6 0x187427883d5045e 0xc65678563088e) (w 0x1322095c2bf0a89 0x2c020b2c0130de6 0x6ae23f817988c6 0x11ec31484d91601))) (q (q (w 0x7e40d5827702f2 0xefc20b849482f3 0x12dc0a3812a8357 0x37a095c0ed100a) (w 0x1ff4400853702ca 0x200c27980131012 0x202a06fc13d0096 0x12ec07284a1072e)) (q (w 0x3b4402809709f2 0x201c06f804b1006 0x2f401341af8256 0xc41e38a0f03f2) (w 0xd44400853702ca 0x13cc0d787fb010a 0x1ff4406812b100e 0x4c404804b1006)))) (q (q (q (w 0x9e605801381da 0x352042c6cb0025 0x37c1d4813d09e6 0x200c04288070c76) (w 0x4c13780270096 0x9e004814c8027 0xa4401386730291 0x12e1598012804f)) (q (w 0x222c00482911119 0x2940a540858ce6 0x241d340d590da 0x22540cc88c881bf) (w 0x1418e872881db 0xadc221412b851a 0x2c44d24149945a 0xdf444e848702cb))) (q (q (w 0xcc20ccc35b06c2 0x6be01385930eda 0xb5413c82670d31 0x7860218cd083b3) (w 0x7820f5c65317ed 0x22e41fc82fb0422 0x7ac2078b9507fe 0x9c198828d000a)) (q (w 0xbe409341e18776 0x27c05188ef0e32 0x782003c25d000e 0x7644ed800702ee) (w 0x11bc23680690536 0x130c24389810c7e 0x2c40d7889d0ca6 0x6644598243035a))))) (q (q (q (q (w 0x97401385930662 0xcc4157825d134a 0x52415c80270b26 0x41c37282fe80d3) (w 0xeec00380a90086 0x144d489db02ee 0xcc412e8243051a 0xfc401680270b26)) (q (w 0xcc403482df0012 0xabc0a482b90b26 0x163a003c1ad004e 0xd406f40698ca6) (w 0xd600383a90b76 0x56422e80fd147d 0x15fc26987a902a2 0x9c02383310d96))) (q (q (w 0x4c2cc83bb0152 0x20c0048035000e 0x4c2cc800907e2 0x20e01a80070572) (w 0xb5c59e8abd0255 0x2fc3e581bd016e 0x254c12184cd10fa 0x22cc009825d19b2)) (q (w 0x11424a409f86c2 0xc7437281b9069e 0x47429d83c713be 0x14170811305b2) (w 0x2ec05a8599051a 0x6ac3f48444808b 0x1d9c3728061077e 0xf1a051c3610b32)))) (q (q (q (w 0x57408a82631622 0x8fc051853b171a 0x166414680050472 0xfe2051c0bb016a) (w 0x14c414680a3039e 0xae44598045013e 0x1c00985990662 0x4aa022c035004e)) (q (w 0x27e4eb82f905ea 0x27c58381b90355 0x34cc60f856302d6 0x120c311846508c6) (w 0x22741b080451a3e 0xa3400280831166 0x4c2cc83310572 0x9c0238035000e))) (q (q (w 0x8fc5ad87aa808b 0x289c28280688107 0xb404184c30d96 0x166419883a9008a) (w 0x9c01a80070026 0x185c02e83ba800f 0x8c448086cb08ba 0xd6004802d0fae)) (q (w 0x158407a80fb00b5 0xb5412d83870516 0x2a419982990a12 0x7040b383bb0322) (w 0x7dc01680350386 0xeea022c0270012 0xb4477805b8152 0x1ea202ec0090b32)))))) (q (q (q (q (q (w 0x156402e8139008a 0x7dc2cc80070ca2 0x11601680270012 0x1760b383650775) (w 0x1a62cc80070386 0xcb401a8d4b09fd 0x140348233065e 0xfc40038559051a)) (q (w 0x35c013800903ee 0x4e43d44035808a 0x240fb802d006a 0x166c1dd4035804e) (w 0x1ea4365845d0c36 0x1564118823f1202 0x240fb802d000e 0xb402d4045804e))) (q (q (w 0x1bba02dc0090b32 0x1c4c42682e10326 0x18448f86e5083a 0xd416a83bb00c6) (w 0x16c4e183390666 0xa340028599008a 0x1c32885590a62 0x9c00481f707e2)) (q (w 0xb43eb8024806b 0xd400983bb0012 0xe3a012c6cb000e 0xc041b940358cce) (w 0xedc0108318808b 0x13cc41c4021877e 0x327c10e877080b7 0x21fc30b85b1034e)))) (q (q (q (w 0x179c0cb8b9508a6 0x1a1435286a105e6 0xaec4d086770d06 0x22e42eb87db17f2) (w 0x18e0a686cb1a86 0x13e4031894f1075 0x65c5ca8453134e 0x214c5fc86770d06)) (q (w 0x1b2c6a188b9029a 0xa9441d4063828e 0x18e0318b6280d3 0x18c446800700d1) (w 0x1f3c1548cd88107 0x4a04fc8af197a 0x173c3e580a38552 0x164c3658083013e))) (q (q (w 0x22741b080071076 0x18c457888d145a 0x1c22041cc0f0b76 0x173445c409f8286) (w 0x20d454b8a828153 0x2ee09a8448816f 0x4a05fc4f31115 0xadc00940d78b6e)) (q (w 0x124410180ba81bf 0xd5416140bb8976 0x1f9450240f586a6 0x1b0c35485ed0746) (w 0x18f420040fd8b36 0x183a083c52705ca 0x29446183d10a56 0x45650680128227))))) (q (q (q (q (w 0x27da08ec9530025 0x311a093c6810cce 0x16bc0f2412b8bbe 0x1b2c4c4413988b2) (w 0x20ec016831a8293 0xa5c021847c829b 0x5662d88a9282a3 0x3d603b84bb01e9)) (q (w 0x4220aec5a51939 0xf1c3ff8acf0236 0x12ec3c5811d06c2 0x1e4c0b7841f07be) (w 0x4c2ca876f0692 0x47608a878a8237 0x1e1413487930976 0x52e0ae814a82ef))) (q (q (w 0xf7c1468115125e 0x9a43c9835902ee 0xfa41fa83ef06aa 0x343424541158f0a) (w 0x1e3432984b107be 0x9a43c9816f022a 0x4c3c2835306ae 0x5761aa829e822b)) (q (w 0xd641aa828d0295 0x52e1f483f507de 0x1f9a0bbc6510c15 0x12440c9c353026a) (w 0xf04301850e832f 0x19ac54b85870a9e 0x1f9c25b86d502a6 0x5845ae8359008e)))) (q (q (q (w 0x9c3ca415386a6 0x166c3f34199854e 0x54e1a98153034f 0x6ae25586d507d9) (w 0x11a0d7c6c11911 0x54c1c183530356 0x130c1d64153832e 0x102c0238197828a)) (q (w 0x32bc3f341ab86a6 0x5841ac81630c06 0x6ac22c838106a6 0xd4c22c8381034e) (w 0xd4c02381970356 0x54e0a9879304c2 0x58613081930705 0x94c2d387ff0025))) (q (q (w 0x95c564831305aa 0x1dcc00e835b0d9a 0xe040e682890026 0xad409a88850f16) (w 0xd4c1ad80470fce 0x763c281530f32 0xad40a9c02d1109 0x740b08353008e)) (q (w 0x5861448012803b 0x31a0b1c4270fcd 0x58c1a940c78cde 0x3434531401d803a) (w 0xa3c15384b10f2a 0x79c15a816f110a 0x194c00e81b10f0a 0x11c14487d70026))))))) (q (q (q (q (q (q (w 0x221409a811c82c7 0x79c15a87e70512 0x1b3400e81b10f0a 0x11e02381630012) (w 0x1b3402382b30229 0x4760f382b5110a 0x4742eb81e30aed 0x12c41ef8a630162)) (q (w 0xad4442802d0f26 0x11c00e835903ce 0x24a4531411d8ca6 0x11c00e84b107be) (w 0x47608e878f0ca6 0x4743c9802d01a9 0x11c1f483f507de 0x16040a98792823b))) (q (q (w 0xd5c00e811d05a2 0x52c1ef411d808e 0x47414a84bb01ea 0x11c1f783e907ea) (w 0x4d62dc801281eb 0xfa41fa80f5125d 0x1e120a5c04707de 0x16642c9801302b2)) (q (w 0x2dc20a9c01d06b2 0x18d433b81210686 0xa54366812b028a 0xfbc1f483f5023a) (w 0x1e3a090c1db008e 0x5f43c881210c76 0x175c2bb858b0316 0x741ac81590ca2)))) (q (q (q (w 0x1e42090c11d0f1a 0x1b3435c878f0236 0x4743c68009022a 0x4560908785008e) (w 0x1043ca82fb03bd 0x1fa401982a9077e 0x7e408482d302f2 0xc43e78ac30ab6)) (q (w 0x1dbc0818acf0012 0x6b4090878506c2 0x4743c68349022a 0x1e3a018c14b02a6) (w 0xc608a80310566 0x1e4433380e50649 0xa541ab83550062 0xfbc1f483f5023a))) (q (q (w 0x12dc1834031808e 0xfd414a86670a2e 0x47402383ef07d2 0x1e5a019c0310f32) (w 0x34c25280418cd6 0x1e4425b83df0a16 0x1e640cc878f0066 0xa541ab83550062)) (q (w 0xfbc1f483f5023a 0xfa41fa80d5008e 0x13a4018c04707de 0x35600483f08067) (w 0x9ca00cc019008d 0x57c24640478a2e 0x4261f381a48207 0x92203fc64b00fd))))) (q (q (q (q (w 0x19a411d41158cce 0x4862c984468237 0x5a2095c6b90401 0x934009414b82da) (w 0x57e2d8801282b3 0x4a0b1c5a10025 0x16ac00941698b4e 0x5e612a801282db)) (q (w 0x4a0c9c2470025 0x674009407780ee 0x6660d08012832f 0x4a0cec19f0025) (w 0x61400941818302 0x67e1578012830b 0x6a2009c1cb0025 0x6b40c541a1835a))) (q (q (w 0x6960d682588317 0x101a0d3c1ad1a4d 0x57414a41a996f6 0x641f483ef07ea) (w 0xc4152415d823a 0x187416281a88357 0x253c4728b4b0d4e 0xd0a0d4c2fb06c2)) (q (w 0x6ac3ca81a90082 0x337c23a8791159e 0x1e2c1b0815302ba 0xd240f380f50f1e) (w 0xfbc1fa82950062 0x1e343c2801907d2 0xce0198885023a 0x742eb83d90f2d)))) (q (q (q (w 0x7601980310592 0xc625d8077079d 0x682019c2d513b5 0x11641fe40418446) (w 0x476173828a81eb 0x54e46c80a511a1 0x7a2028c0a500a1 0x720aec1590326)) (q (w 0x4600d80170022 0x222a00dc4b50761 0x37400e41a1805a 0x6642c440dd81c2) (w 0x14d42c340e18736 0x6a62f68665043e 0x28920d5cc071831 0x58e0b18555030a))) (q (q (w 0x4ce25080670265 0x26e20bac1750315 0x3220c2c3710b5e 0x6aa0d6c0ff034e) (w 0x13c60c41ab88d6 0x1984052846b1812 0x6e605288bc8363 0x7060dc83411185)) (q (w 0xa6015802912b1 0x2c32015c55502ed 0x74c4f481bf00be 0xb8c16d84ff0166) (w 0x13340b78ceb037a 0x8a02fc25d1522 0x1f7c23a40238cce 0xb241ed417787a2)))))) (q (q (q (q (q (w 0x148406088bc837b 0x22ea0dfc68107a2 0x2f44fa816f007e 0x6fc66f835f113e) (w 0x21540bb83d10142 0x3c00a8018807f 0x2f427986e0801f 0xa34599401582de)) (q (w 0x4d42f680e08033 0x175c4f3895e81c3 0x7420bbc07b0b36 0x2f446785d7197a) (w 0x4b20dfc01509e6 0x32ca096c169032e 0x5742b789190fde 0x257c5fc82cd0c7a))) (q (q (w 0x57c32885d7001e 0x64c2a88a5c82bf 0x64e0b485f1025a 0x185a0cbc39d053d) (w 0x6962ff8b37034a 0x9e4288027041d 0x33a00fc5d7003d 0x12dc08a81af0f72)) (q (w 0x456102849c819f 0x185a0d7c5ed0766 0x420e1c4530bc2 0x143a0e5c4eb0a3a) (w 0x21420c0c1810bb6 0x70445641cd8646 0x20e4001883a839f 0x766179829683a7)))) (q (q (q (w 0x21020b0c16108e9 0x58445841db8146 0x5860ed80030eda 0x228c0b08c5701b1) (w 0x1b0460040d990b2 0x7a41678c6082c3 0x5240b085f50022 0x5860e483110142)) (q (w 0x18c00341db85aa 0x36602580d883c3 0x8e007802302c1 0x8b41e181590769) (w 0x12ec072849f006a 0x3c06c86b9026a 0x1a745a68018806b 0xb5400485c88033))) (q (q (w 0xd601a836c81b3 0x15c41ad864501cd 0x2ea073c2eb0ae6 0x5b403b803106ee) (w 0x5866458199072e 0x49e2f686b9024d 0x4ac4a54199806a 0x17b433286b90f46)) (q (w 0x1134233815a8257 0x27443d581790c32 0x22bc1b085930326 0x154c4e98c5709f2) (w 0x24456888d0d72 0xd40b485ed0cca 0x87c095415b8332 0x17420bcc169033a))))) (q (q (q (q (w 0x5e441d83f7072a 0x2435c89d319c2 0x5a42f68665001e 0xe240cc815b006a) (w 0x114c008415b8332 0x18f40d782e502f3 0x126436085170182 0x11c0ac81c28327)) (q (w 0x161c31e86ab0236 0x5a42f68665033a 0x78444640478d82 0x46e00781930012) (w 0x6bc10281570d59 0x17b4332811b08b2 0x24023883b0d82 0xd40b4815b0326))) (q (q (w 0x41c0084047801e 0x41e2f686c30336 0xd4007816904c9 0x66c0084047808e) (w 0x46e05086b9037a 0x2f02023c047033d 0x6440ee415b8cca 0x14b429289e502b2)) (q (w 0x154c4e982f302ae 0x5a42f686650d72 0x28c41c8035001e 0x12c4284035808e) (w 0x56c0ae89fa808f 0x199428f8a4b09a2 0x1b0424c81690bda 0xd601a819e82af)))) (q (q (q (w 0x5662aa859f08a9 0x56e01a85531505 0x57601a855310e1 0x242e680191061) (w 0x66662b815c8033 0x20dc4208c93107d 0x6be2da8010833b 0x213a0dec2a710b1)) (q (w 0x4c609888571926 0x2b5a0e1c1e710ad 0x2412241dd85e6 0x2b620eec1dd05e6) (w 0x73a0f1c69d169a 0x79644788bb1926 0x4520f5c1ff0315 0x17b437a84970b4a))) (q (q (w 0x22ba08ac4590d82 0x1a1c0d741ed80c6 0x21c4541862d0c7a 0x199c28b81930d5e) (w 0x1e43608035001e 0x45444640798b22 0x3c2cc807906da 0x2c7441f4079806a)) (q (w 0x1a741868018822b 0xb1c02c80408033 0x1660ee89aa8083 0xc9c01fc6b9007d) (w 0x216202cc059006a 0x2d34333806515c2 0x2162032c52b0d3a 0x16403241f5862a))))))))) (q (q (q (q (q (q (q (q (w 0x17344d588ac83f7 0x7ee00181dd03f6 0x173400cc01903c5 0x1942e641e38006) (w 0x76c19940658006 0x20c0fd81dd001e 0x33a0ffc1fb0006 0x1a0401180c11896)) (q (w 0x8e2e685170d82 0x30600181c90b99 0x33e28b85ed0545 0x7fc2e680c103ea) (w 0x22f2060c1fb0006 0x5720e4c1dd1356 0x7240adc15b1926 0x18bc095415d8182))) (q (q (w 0x3c62b883516aa 0x5720e4c0350b22 0x16542cc819d0642 0xcca0aec0350182) (w 0x3042ca81dd01b2 0x66206cc15d006a 0x6740988859061e 0x16542cc8591001e)) (q (w 0x6f44204131806a 0x666020883e82bb 0x4c40dec0090b99 0x40a06cc0c101b2) (w 0x27940d989db05aa 0x21640f38a8310e2 0x36401a80c103ba 0x18bc23c410380b2)))) (q (q (q (w 0x644163858710ae 0x16440ee800f13ca 0x36401a80c10b2a 0x40c2f6866500b2) (w 0x213c2ec81068263 0x70c2f68c930306 0xd42ca85990b22 0x40c09881bd020f)) (q (w 0x30406c828d00b2 0x1e4190884080b3 0x36602c80c10012 0x66444684591261) (w 0x3c06c85ed0326 0xd42ca85990b22 0x30400480790d82 0xce40fa40d980b2))) (q (q (w 0xdb45418101026e 0x1e401a86c103ba 0x40602c80c10012 0x64c081c041115d) (w 0x1e406c828d0202 0x16442ca80590012 0x16601a800f0182 0x189412f83670f35)) (q (w 0x1e60b78c3b0ffe 0x3c01f863b08e9 0x6600c8327006a 0x18ec04b84f90a99) (w 0x6445840c1801e 0x1ae467440198006 0x57411f87b108b6 0x642c888711506))))) (q (q (q (q (w 0x6602c8231006a 0xd4193828d034d 0x17d425f40d98ce2 0x364080c17d0236) (w 0x76443b40d9801e 0xd400188c715ae 0x3c06c84750263 0x4de33881a681b3)) (q (w 0xc00c80d91161 0xcc08040d980ca 0xce00488b102fa 0x6406c81bb10e2) (w 0x6602c8035001e 0x46a06cc6510255 0x40600c85ed0c76 0xfc08080c103a5))) (q (q (w 0x30601a81e3064e 0x27f42ee832f038d 0x66c17984f90022 0x2842a9811b086a) (w 0x2862f682310d72 0x133443b8329052d 0x6405080588203 0x15f208dc0350182)) (q (w 0x91402084a70202 0x6402c800f0236 0xd4060828d0006 0x44c01f404180ca) (w 0xfe00c80350082 0x1062d2845b01e1 0x16542cc81c90339 0x3644574065806a)))) (q (q (q (w 0x164400780651076 0x912032c0350b2a 0x279408340c18206 0x3040ad80a105e6) (w 0x640048065051a 0x16401f81b70b2a 0x16642ca81e5006a 0x6601a8019007e)) (q (w 0x145c3608c570229 0x6400481ed0032 0x8cc0ed8078807f 0xd400788410a9a) (w 0x6428b803f00b2 0x74a01fc019019e 0xfe00c803f02e6 0x8e00c80090045))) (q (q (w 0x16540328c57118d 0x2401a8023007e 0x315c09882c88047 0x8c00c800f01de) (w 0x231a01fc019019e 0x16540dd81930066 0x64007803f0b22 0xce02c80350046)) (q (w 0x784446849706d9 0x2402c82310066 0x228c00cc0230032 0x6441c83f30047) (w 0xbcc16f89fc8067 0xd401980230aa6 0xce011800f0afa 0x228201fc1270045)))))) (q (q (q (q (q (w 0xb542c684cd01fa 0x1b0c0c781710022 0x1a1c0f3800f0fca 0x214436183151a42) (w 0x8c2f680350066 0x6441c8019007e 0x640198851054e 0x103c09789a88033)) (q (w 0x194c24484850162 0x2e00580188047 0x72006c00d0a19 0x1dc4dd40338196) (w 0x42441a4035826a 0xe5c1e4403f9506 0x218431d88aa80b3 0x1e627988aa80cb))) (q (q (w 0x28644b804b10b5 0x192060c04b109d 0x1502032c00b0096 0x5ec0e840cf89e6) (w 0x405e8a0f0dc2 0x1c4c0678533013a 0x2e641f08757178a 0x603284fd0a06)) (q (w 0x17142e080a100d9 0x28bc03284910002 0x2c6c051805a8003 0x22ac2a0805b85be) (w 0x7c45bf409d8016 0x14cc17b8d450166 0x273c04e833504fa 0x1c1c025885105be)))) (q (q (q (w 0x22945e185030e6e 0x22ac568857910ce 0x16c29e409d8016 0x274023800b1156) (w 0x269406040018002 0x222c2bd89ef0c4e 0x225c03640018002 0x1b6a02dc5c50b82)) (q (w 0xa5c37d84830052 0x9741f08043194e 0x42c000402983de 0x28609e8000813b) (w 0x30600081190139 0x120c23182e307b9 0x2f44f78a5102a2 0x14427885b05a6))) (q (q (w 0xd741f240cf851a 0x30402580ce81b3 0x124404e80a100ca 0x19409e804680cb) (w 0x5446340018002 0x96c0638a28808f 0x18ec5a681be80cb 0x59c16a84ca813b)) (q (w 0x6544b340a186b6 0x187c1ae82db00c2 0x27bc24181d108fa 0x30627e80bd0b8e) (w 0xb6c350821b0605 0x27bc0e8861f11ca 0xb4c06080bd0b8e 0x13cc31d849100da))))) (q (q (q (q (w 0x2c000809d07c2 0x2244050884e8183 0x120c37081d1018f 0x2fc2bd80150c76) (w 0x7f2060c0010182 0x27b417d89fd0086 0x36424140cf80b6 0xb4c05e85c713de)) (q (w 0x2564050848281b3 0x3b442d80bd14a2 0x7bc04e80cf01b2 0xf84005849109e6) (w 0x27600080c11a0e 0x29444ac80c70905 0x2fc2bd80150eda 0x27600080c1013a))) (q (q (w 0x211a050c0d718ed 0xb7c4d480bf8146 0x11ac25884890162 0x72060c8a90e02) (w 0x31e23580c5066e 0x1fa060c4f30181 0x30203fc00f0a56 0x21dc42340a18142)) (q (w 0x29f406388d48183 0x22a42358c750826 0x33e27984910e02 0x2c42c8832b0f4d) (w 0x35e36383450d66 0x28406b84f3074d 0x1b441f140a1819e 0x442298250819f)))) (q (q (q (w 0x12f400d86d1019e 0x4200dc0a10372 0x1b2c1a382bf01ee 0x230c067c4b70a32) (w 0x8a200dc0a10036 0x29f4242895515ea 0x1a0c27988a918ea 0x175c5fc82bb0c7e)) (q (w 0x28601784910ca2 0x104c05882a70181 0x1244454870108d6 0x2334279801b10be) (w 0x6c42f804b0142 0xa4442f40a19186 0x6c02880a10036 0x28602480108037))) (q (q (w 0xc22060c00f03d1 0x3c25f40d7801e 0x3b6007847481b3 0x2762077c00f14ad) (w 0x3c0a040f1801e 0x3f6007849281ef 0xe7a080c00f0859 0x3c03d4103801e)) (q (w 0x41e007822a80f7 0x1372084c00f0695 0x3c4b5410b801e 0x45600788da8227) (w 0x55a08cc00f02ed 0x1b2c0af400f801e 0x122453e80c68237 0x49e025885e818f))))))) (q (q (q (q (q (q (w 0x31d4063c46b018d 0x4ae45487010922 0x2f408c89531199 0x217c44c802f0256) (w 0x1bfa097c8d5024e 0x2ce12e80b30172 0x4aa05cc4cd1199 0x2354097801b00aa)) (q (w 0x19ac235893c80ab 0x4f416f8c688257 0x10140388174825f 0x2ec2098c5af030a) (w 0x12426f8bb30202 0x80c33584bb01ca 0x136a02ac05511aa 0x2540d24135828e))) (q (q (w 0x121434b84110ada 0x1b1c2ee809101f2 0x193c24482b5014a 0x6c41148067002e) (w 0x2942358c190356 0x39406f84bd0cc2 0x126c45140178806 0x16440528893118e)) (q (w 0x270400b80df0b5a 0x15425c807f097a 0xb7c17e40178036 0x184c2f880fc8037) (w 0x2e403d85d70b36 0xbc093808d11aa 0x5c45b80090e02 0x35c26b405590be)))) (q (q (q (w 0xbc033c23d01fa 0x2402a82d50e02 0x217c00b88b7028a 0x156470812f005f) (w 0x2fa019c0c50065 0x220c4bc407b80aa 0x22dc44c88e111b2 0x1fe017807b002e)) (q (w 0x6a046c0091151 0x2c406280cb0b52 0x233409f87b50902 0x24454890b010e) (w 0x238446c8883027a 0x1fc1d48017116e 0x211c071802f00f6 0xb2c4ce401b80aa))) (q (q (w 0x18e461a80c110da 0x2da408180f108c2 0xd7c34084770e02 0xd7c0da86b9014e) (w 0x22dc00d80091152 0x28b4461401b802e 0x5c45b808d0036 0x9ec50b827e8037)) (q (w 0x19743278106805f 0x72c53c801080ab 0x1ee2608c8109d6 0x1561af854b00a9) (w 0x2102028c0510035 0x29402882ab025e 0x29446b40518036 0x228a028c0510036))))) (q (q (q (q (w 0x14435f80a500aa 0x51c03d40518036 0x1440e7801b0da2 0x6c05288a3002e) (w 0x5e00b85bb0012 0x1d5200dc0431a81 0x138a010c24f0042 0xb41a640518cd6)) (q (w 0x187c68f40558922 0x227c000889c80f7 0x2c458407f802e 0x27445c409191ae) (w 0x5c00c88ab118a 0x20ec0058848812b 0x5c04e88a2814f 0x2fe04e88388173))) (q (q (w 0x316430800b10a5 0x32e456800b1189 0x37e459800b11b9 0x2b445e18bc70ead) (w 0x462078c13d0af2 0x3c405640f98d9a 0x3ac63240ad85be 0x9c44f40eb85ba)) (q (w 0xbec00d89ea8207 0x233c00588ae8037 0x64427c8bc8820f 0x49e17d89eb0836) (w 0x4fe62785f90449 0x222a0a0c16706c9 0x222a0a8c017013a 0x22ca0abc88d0012)))) (q (q (q (w 0x641a640d581aa 0x213c042888e82b7 0x240168026810b 0x57e0d0888c82bb) (w 0x226a040c0810039 0x22aa0b7c88d0016 0x20c0e741718032 0x741e2827082e7)) (q (w 0x11ac06083370066 0x12dc32b81630302 0x19ac2aa812d0136 0x1dc07a411b8236) (w 0xd8403740f582d2 0x3d441b883f1072 0x2cc4d240f58146 0xbec021825d07c2))) (q (q (w 0x1fbc16a810c8167 0xebc086c0110292 0x142c09380d3073a 0x19ac25b812b01ea) (w 0xb544d740d382d2 0x114c0a487ef0a9e 0x1dfc15f81970022 0x34e0b484b701a6)) (q (w 0x52207ac2911061 0x9c15f8011057a 0x1b2c0cb80f50256 0x5cc06980a3096e) (w 0x28c0598840804f 0x2162069c0170122 0x9c069c0d30522 0x2cc065402782e6)))))) (q (q (q (q (q (w 0x8d400b80a3107a 0x46a013c0270167 0x34c0b9411b82c2 0x9e01381730236) (w 0x2ca069c0a31075 0x1a7420e8027804e 0x2cc00780548167 0x3e00b80270382)) (q (w 0x5a02ac4910299 0x3c1dd40b3805a 0x3e0138491002e 0x92c01883750175) (w 0x9e0b68077072e 0x50c039403181a6 0x128c27c89d10f3e 0xcc051883701ca))) (q (q (w 0x19ac258846b066e 0x5c193867101a6 0x5c02a800f0062 0x50413d40318146) (w 0x15601882df04ba 0x12c4235866b1861 0x154c4e888b909f2 0xbcc218872d0482)) (q (w 0x4f44e78bcd0426 0x37c007825d0486 0x41c16f80170062 0x5c059816f00aa) (w 0x1ce097800e80ab 0x15602a80bb8062 0xbcc09f8a370021 0xc40d4819113ca)))) (q (q (q (w 0x131c01a866502da 0x15407080330bda 0xb402a80271172 0x31a013c0bb002e) (w 0x214c018c6530962 0x9e02580b3004e 0xd94022807b115d 0x107c02981670036)) (q (w 0x238c021807f03be 0xe241a682fb01d6 0x640b4815701aa 0x5c013800f0a62) (w 0x8c410c83cc806b 0x59c02980130036 0x227420f82970052 0x3ac4d988e30322))) (q (q (w 0x3541c4834d05f6 0x3c01a807702da 0x5c12e80270032 0x23c2388caa8027) (w 0x1dc5e98985070a 0x5b41cb81610976 0x3c01380130002 0xc6a009c04b002e)) (q (w 0x6e01380130146 0x12ec07283930141 0xe5c01ac9850053 0x425d807702da) (w 0x9c009801b00a2 0xeec000c017001e 0x155c185400f802e 0x68c62b846105e2))))) (q (q (q (q (w 0xbcc51c87d50842 0xd7c35c82df179a 0x1a0432988530cd2 0x12dc4a381348027) (w 0x1cc420401b907a 0x235c00088590002 0x5c007800b0002 0x2142000c0a30096)) (q (w 0x2b2007c8390a26 0x2013c13d038a 0x15a021c017026e 0x139411b83050252) (w 0x3a423581ab1832 0x2aec03281650cde 0x3a423582291832 0x42427284f90cde))) (q (q (w 0x12e0198980808b 0x11ac022805181e6 0x11ac02888590086 0x2b4c3d440458086) (w 0x120409e863b0002 0x4c4450405181d2 0x2c31d80011416 0xa402880b1002e)) (q (w 0x15602280430cde 0xe41e5813d1489 0x40427c805101a2 0x80c1cb811f09f6) (w 0x11402180e900aa 0x117c27c82a08073 0x4ec05e86d9145e 0x14607484810f42)))) (q (q (q (w 0x117c42b8c9b0261 0x14405886d9002a 0x2c01c88510052 0x402180e90cde) (w 0x9a01cc045002e 0x2144013c00107c2 0x11401c809d02a2 0x1244021828d00da)) (q (w 0x8543d64039802e 0x11607480010902 0x282c45d81591179 0x19bc01480450162) (w 0xe442a80010086 0x41198154808b 0xe2c69883bc80a3 0x144227896700c2))) (q (q (w 0x2f8c1ae862109de 0x1bc37b81d100a6 0xb7c28a889f017a 0x10c146806d07c2) (w 0x223c42a80010922 0x22f2022c039008a 0x14e45d816706ca 0x1140588a0b13ea)) (q (w 0xe6000803910aa 0xee45580790075 0x116455807903a1 0x231416f85150075) (w 0x5c24880c50016 0x84c227403b8072 0xcc01e83350676 0xa34036800107c2)))))))) (q (q (q (q (q (q (q (w 0x11416f80b10922 0xec058813d05be 0x124401c80c5118a 0xe602180170016) (w 0x1b404a802702a1 0x21442488043051a 0xe425884bb013a 0x282c029403b802e)) (q (w 0x416f80bd0502 0x12c401d8855113e 0x5e42a340398072 0x146414f84b703ae) (w 0xf610a80008077 0x10c33783af0075 0xe40a380e5096e 0x1ac02680b68073))) (q (q (w 0xee0008017009e 0x7603882030039 0xee2c8803b0731 0x400b813110e1) (w 0x741cb8984808b 0x2c014803b008a 0x763378591002e 0x166401dc63b1115)) (q (w 0x53a022c0170002 0x24f4077863106f6 0xfc022888f0a32 0x20d404d80490022) (w 0xe42cc801d1506 0x3a433780170002 0xec496401d8086 0x124400e84b10976)))) (q (q (q (w 0x5c00080390b32 0x326c31885b4803b 0x155433580e50052 0x213c42b88590077) (w 0xe42cc8595003a 0x4200ec001002e 0x253431a85230046 0x11ac1c984bb1316)) (q (w 0x8c0198aee8047 0x175c15d80288047 0x5c00580010262 0xce00e86cd0976) (w 0x401980471145 0x8e45e88410046 0x22ec083808b1141 0x124400083e110ee))) (q (q (w 0x13ec27c812316ca 0x3fc05880170016 0x26142cf801d028a 0x80c0728c9b0202) (w 0x19ac01483970976 0x20f44f788388017 0x326c5b2845f0016 0x7416080e50046)) (q (w 0x19a005c01d054e 0x1b340a2848915b6 0x8e00e846b0ca6 0x8c14880b91179) (w 0x2e2011c00b003a 0x12dc25888bd0016 0x2fc00b40238046 0x18d45c140338016))))) (q (q (q (q (w 0x4cc251833d01ae 0x3ec51f40398d9a 0x1e7c24480fd08ae 0x13e429480ab0022) (w 0x20dc36683eb0072 0x740a280e50016 0x20f4019865308d6 0x74011832701ea)) (q (w 0x12c4019883c8073 0x8e0118039096e 0x8c23583370095 0x17c45040398962) (w 0xc9c1f086cd0232 0x22940118001003a 0xe400b800b013a 0xa4407c88ba807f))) (q (q (w 0x1143668a0c808b 0x2c00e8327010a 0xfc01180170002 0xc9c01c803f0206) (w 0xc40194039803a 0x7419380f5107a 0x7415380390046 0x2a0c07c88348047)) (q (w 0x4011800b003a 0x52c017400b802e 0x2884280809308d2 0x5c00580d507c2) (w 0x7600089ed04ba 0x1b340a282d500cd 0x8c02e89da8047 0x3541f0805f0572)))) (q (q (q (w 0x5c00083270ca6 0x5c005814d0016 0x5041b640238086 0x5c00c834d083e) (w 0xeea018c00b113a 0xc41c486cd0232 0xae2018c00b002e 0x444e8031002a)) (q (w 0x8c005801703a6 0x74c00c834d003a 0x5c0058023039e 0x760058172802b) (w 0x54298836d083a 0x2c00b80230032 0x8e1538852802b 0x54043888d004e))) (q (q (w 0x2c0e7889d1166 0x1eac0718c7a8067 0x282c01e888d0162 0x2c4598015004e) (w 0xcc15c80230002 0x73c44e8015002e 0x154c00940238016 0x4f416f833505e6)) (q (w 0x8c45c80a90b96 0x2c0e7889d002a 0x8e04382b88027 0x9e24389871301) (w 0x4c019c5310039 0x18ec15383888027 0x4c23b8015039e 0x2cc009c0330016)))))) (q (q (q (q (q (w 0x6342f1853c8067 0xb7c09e8051038a 0x14045a588a507c2 0x22ac000800b039e) (w 0x4c00180330032 0x10741b64039802e 0x4c01980190016 0x4e01c8531002e)) (q (w 0x2c00a82a70399 0x4e00b80330026 0x1664005802302bd 0x400b80130b2a) (w 0x8e018801588ee 0x288423481f3005d 0x27b4011850111c6 0xeec06a859107c2))) (q (q (w 0x540ad80010026 0x8e12e80170016 0x1f141b281eb11fd 0xeec0a68023039e) (w 0x8e00080170016 0x4009859902ad 0xbe0058017002a 0x4c2ca80230571)) (q (w 0xbc00580170002 0xe2431d889c8047 0x2c00a8023054e 0xa5410384328063) (w 0xd9453583770316 0x165400489010056 0x19b400a81590ca2 0xeec01780230aaa)))) (q (q (q (w 0x4c00b80010016 0x8c018801c8047 0x4c2ca8015094e 0x600b80010016) (w 0x4274400b833e 0x5600085688027 0x30427c8223013d 0x1a141b1894f0882)) (q (w 0x23e434c86770d06 0xa4c1b280370506 0x1eac1dd859b0aaa 0x53417582fb0812) (w 0x7dc15285d702e6 0xb40cf847703ce 0x22e200bc001002a 0x54016801718ae))) (q (q (w 0xb8416c8414802f 0x21b406084f509da 0x1a0c342853d066a 0xde409e85bf0d32) (w 0xf8446a829307b2 0x54c17d85d70a02 0xa9200ec00105d6 0xa9442340238002)) (q (w 0x760008013003a 0x740098c5711c1 0x224085401d8b76 0x73c26180270966) (w 0x7600080cd003a 0x5c00e885d10bd 0x5e00081e7002a 0x7600082e90f81))))) (q (q (q (q (w 0x14ba013c00100d1 0x39421582ed050a 0x12ec17d84090f62 0x18dc014402b8002) (w 0x242014c44b080a 0xae01d85d70056 0x108c0828637035d 0xa1c0898473015e)) (q (w 0x13e425080290312 0x20e40728393012e 0x5c17584bb0056 0x2a7444b40298002) (w 0x7c1b285e70506 0x4f4078853a8057 0xac02d8893005f 0x400b85d705d6))) (q (q (w 0xa0c5d180c08057 0x7c1b282930be2 0x42eb801705d6 0xc401580908063) (w 0x1401480311082 0xa401888d48053 0xfec03e40298016 0x2f0c0c381890462)) (q (w 0x4f429d80e70672 0x175c06c812509e6 0x16bc03a845b147e 0x10243d5814305f6) (w 0x22cc00c88b91076 0x5c44e85310016 0x40148005116e 0xce017888c8057)))) (q (q (q (w 0x22cc00c88b90056 0x5c01488b71076 0x2582014c00b000a 0xc442c402b8002) (w 0x214a018c00103ce 0x8201bc00103ce 0xda010c483016a 0x1382014c0290062)) (q (w 0x13842cd82fb11c6 0x12440ad8491029a 0x232018c029002e 0xc60188029002e) (w 0x5c0f3800910a1 0xa601880290002 0xc600080171361 0x55a014c0130051))) (q (q (w 0x7c09c8083004a 0x1b2c00e80c10be2 0x228c0008293002e 0x5c44f80311152) (w 0x4061401d8052 0xc600080c8804b 0xbaa01bc0010591 0x41c640398002)) (q (w 0xf6000895c8077 0x36201fc00112fd 0x42ae40438002 0x11e00080ec808b) (w 0x832024c00101ed 0x4066404b8002 0x13e00081e6809b 0x47200fc001003d))))))) (q (q (q (w 0x10c54e40018002 0x7c2f385f10d46 0xbec00b80390bae 0x13c46188550196) (w 0x22f40e781c1014a 0x33c031401f8052 0x7600e801f0012 0x7e33c84d50d49)) (q (w 0xc6c00e80290035 0x22a200bc01d002e 0x32c461401b82e2 0x22dc00c88b8803b) (w 0x5e01180168053 0x2f3201cca6b0021 0x222a021c0f101b6 0x228c0078041005e))) (q (w 0x3e41c88a5000a 0xbe17d813d0085 0x3e00a800f0015 0x12041e9837501b9) (w 0x131c03a85a508b6 0x10243d58033009a 0x2274459803f1162 0x3e002800f1076))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,959370086669648020),(1,66527433515093),(2,1491011),(3,1026944424460492855),(4,712789),(5,40),(6,20937491126550655555676128851983368258),(7,58035154528355515424735297),(8,14631420108),(9,249),(10,1761493),(11,229),(12,17114497145),(13,136353669955668),(14,1117015861346697302),(15,69825230233662),(16,2109598405742043662599009495187522),(17,183),(18,1220755),(19,14362001462),(20,1117010369560166486),(21,524328),(22,14295179351),(23,38387305919397403180933175),(24,1220741),(26,74357498168445625978896520),(27,245),(28,9076838540038467322057),(29,14497259730),(30,136349442048084),(32,127008023060625),(34,2089133),(35,2089175),(36,2089182),(37,14295908548),(39,193),(44,8523368657784785150148),(45,69826169716801),(59,13490004008),(64,80274080784516),(72,126452293902422),(75,53332622876737),(83,819724409534857270),(103,1843415),(134,70125999554379638418972727),(135,140752589643860),(136,2150158270771006118245676865667116),(137,968384434159108228),(138,140754602811564),(139,9002857852327152099396),(144,4464598510128979419209),(166,117659958976566),(171,117661972889672),(174,123703179010112),(185,14362083414),(191,35738289045525),(214,5030572429837740226421118282539049),(224,15033172055),(226,35737148137504),(234,17614096561584327188257083269163991089),(342,3726656680789190975524),(361,572010485164662857),(375,172883715272945590596384958716261238841399),(431,17114505421),(436,16711843924),(469,1144031967391498361),(477,15436791929),(498,21103644581454906052675932435790618668),(516,4685909879623900274705),(533,118210990080145),(545,136353804877944),(552,140752589545673),(579,118761551593620),(617,35738288988177),(637,1040453574143320214),(669,14905446628855638204448),(700,53331481927712),(705,571992889958408224),(721,21103644608691097889752363336064270377),(734,31435797989182994966487072),(885,3984965149814021595204),(934,51131653275669),(939,14942340130748496445506),(961,38387305919405099762327593),(1012,468429892288651341),(1050,1026930674324283433),(1080,1035953266741813289),(1138,69825297276990),(1191,572024229194113079),(1228,69825498669118),(1263,454914145604223049),(1276,8412616123095850721344),(1302,1843413),(1343,7969930299079226622021),(1360,9371972920119111884869),(1368,8412616117600708796470),(1383,53332421550148),(1384,69825498669088),(1408,4021795574921199894572),(1416,2287643990610569142309),(1421,572010483352567863),(1451,103908211408928),(1679,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3c428801510a5 0x227c00a88ac801f 0x752007c023001e 0x150419c85030fd2) (w 0x2c6c01782d9012e 0xbec4cc84f3027a 0x224427d88c68067 0xbc04b803309f2)) (q (w 0x16c00280e5002e 0x4442d1402f801e 0x160c2a085030fd2 0x4f456881c5012e) (w 0x2c017883f09e6 0x5c007805b000a 0x102402087ae805f 0x2c2ca883510e2))) (q (q (w 0xd201fc017005e 0x19ac1cb84bb00ee 0x20fc4208ab10b2a 0x5c0178591007e) (w 0xd602088bc805f 0x347c30f82ef11c9 0xbec27b801f0e9a 0xd426987ac803f)) (q (w 0x2c440bf403585f6 0x11ec24182ad0c4e 0xd44478361003e 0x20f445f82fb0016) (w 0x3c002802f1176 0x13c42de401f802e 0x6b40128080805f 0x1d4215845b0132)))) (q (q (q (w 0x102411887b50286 0x12ec42382fb0672 0x4f400588c301ca 0x15e458040359186) (w 0xd8415686eb02d6 0x13cc29e850309e6 0x211c17d80051332 0x4f400b800b119a)) (q (w 0xfc2cb800a807f 0xd444c8017119a 0x7e00f88c3001e 0xc4241811314fd) (w 0x10ac03a80b1004a 0x14e409d84370f42 0x9625d84f30a7a 0x9427c84fb10b1))) (q (q (w 0x1fa4010402581ca 0x277c16981f907ca 0x213c4fc8121055a 0x13cc0158595004a) (w 0x216c4188857000a 0x3c00f885f10aa 0xca002c023002e 0x22bc435800b0b2a)) (q (w 0x22dc00788531166 0x9c00b8005115a 0x16009804f000a 0xe2007c6390911) (w 0x121c321846d06de 0x131c46a800f0076 0x191c0b38000801f 0xd6c2e7804b0aca))))) (q (q (q (q (w 0x19dc30e81170d32 0x4f42cb82fb16ae 0x14040078899129e 0x2401e88cd006e) (w 0x600b8005005a 0x217c0008023108d 0x6002800b005a 0x214445288670f05)) (q (w 0x14000800b0012 0x12000c04f0026 0x33c000c0010382 0x16000853102e6) (w 0x1694228810f0219 0x124400383bb02ae 0x4365802d0012 0x8c0a64007802e))) (q (q (w 0x1e0028491000e 0x1c002815d0001 0x45168442800f 0x4c00380050922) (w 0x4429280488003 0xd7c35c8045022a 0x41b4801a800b 0x400a83aa800f)) (q (w 0x3c00988e0801f 0x1c002c0050002 0xd6c02c8090800f 0x10dc20c8757159e) (w 0x4f429d8541005e 0x165400184f3012e 0x237400580070002 0xc05384bb110e)))) (q (q (q (w 0x2c00088cf0b2a 0x3e0118017000e 0x25c09e85790019 0x2b3c44d888711ba) (w 0xc430800f1542 0x1c00088cf0b2a 0xa400e80170016 0x238446785950006)) (q (w 0x2c0008005000e 0x33c014400d802e 0x238446785950006 0x14003800b0002) (w 0x11c000c00d002e 0x140008019116e 0x13c00980070012 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u120 Z2887 120)⟩,⟨⟨(R u79 Z331 79),Z4094,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z618,Z1571,Z2388,Z3428⟩,⟨Z922,Z1761,Z2633,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z414 1),Z4116,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1384,Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1598 79),Z2420,Z3517⟩,⟨Z972,Z1811,Z2677,Z3903⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4058 u51 51),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),Z2029,(R u121 Z2941 121)⟩,⟨⟨(R Z483 u12 12),Z4136,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u21 Z1458 21),Z2261,(R u120 Z3298 120)⟩,⟨(R (R Z802 u12 12) u15 15),(R u92 Z1644 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨(R (R Z1014 u28 28) u148 148),Z1845,(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩,⟨⟨⟨Z151,Z4078,Z151,Z151⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z3028 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4166,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u14 Z1514 14),(R Z2299 u173 173),Z3322⟩,⟨(R u85 (R u65 Z868 65) 85),Z1726,Z2560,Z3670⟩,⟨(R u85 Z1066 85),(R u37 Z1882 37),(R u120 Z2795 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R u120 Z2896 120)⟩,⟨⟨(R u79 Z344 79),Z4102,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1331,(R Z2166 u110 110),(R u121 Z3144 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1582 79),(R Z2404 u15 15),Z3470⟩,⟨Z929,Z1770,Z2643,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u76 Z1428 76) 92),Z2222,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z760 79),Z1608,(R u79 Z2426 79),Z3524⟩,⟨Z983,Z1818,Z2681,Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z499 76),Z4142,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1475 85),(R u76 Z2265 76),(R u126 Z3302 126)⟩,⟨(R u79 Z811 79),Z1659,(R Z2484 u110 110),Z3639⟩,⟨Z1022,Z1865,(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4082,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨(R u76 Z548 76),(R u126 Z1533 126),(R Z2325 u110 110),Z3327⟩,⟨Z894,Z1732,(R (R Z2566 u58 58) u178 178),Z3696⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),Z2826,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,Z1353,Z2170,(R u126 (R Z3205 u110 110) 126)⟩,⟨(R u14 Z681 14),(R u79 Z1587 79),Z2411,Z3491⟩,⟨Z936,(R Z1791 u51 51),Z2647,Z3867⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨Z459,(R Z4126 u51 51),Z459,Z459⟩,(R u92 (R u76 Z1436 76) 92),(R u76 Z2253 76),Z3261⟩,⟨(R u79 Z774 79),(R (R Z1627 u28 28) u160 160),Z2435,Z3547⟩,⟨Z992,Z1824,(R u120 Z2686 120),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1224 120),(R u120 Z2049 120),(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨(R Z510 u78 78),(R Z4148 u51 51),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u85 Z1490 85),Z2270,(R u120 Z3307 120)⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1678 1) 37),Z2488,Z3645⟩,⟨(R u21 Z1048 21),Z1869,(R (R Z2774 u56 56) u62 62),Z3993⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4086,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1280 121),(R u121 Z2102 121),Z3052⟩,⟨(R u79 Z557 79),(R Z1547 u78 78),Z2340,Z3378⟩,⟨Z899,Z1750,Z2589,Z3765⟩,⟨(R u21 Z1079 21),(R u101 Z1895 101),(R u120 Z2839 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u120 Z2910 120)⟩,⟨⟨Z404,Z4111,Z404,Z404⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R Z3209 u110 110) 126)⟩,⟨(R u14 Z687 14),Z1592,(R u79 Z2415 79),Z3500⟩,⟨(R Z959 u51 51),Z1800,Z2667,Z3872⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1193,Z2016,(R u121 Z2937 121)⟩,⟨⟨(R u14 Z476 14),Z4132,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u92 Z1442 92),Z2257,(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u14 Z791 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨Z1001,(R (R Z1840 u44 44) u164 164),(R u120 Z2692 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1229,(R u120 Z2054 120),(R u121 Z2981 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4156,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u14 Z1503 14),(R u37 Z2284 37),Z3318⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2541,Z3663⟩,⟨(R u85 Z1060 85),(R u37 Z1875 37),(R u120 Z2791 120),Z3997⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4090 u51 51),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,Z2135,(R u57 Z3117 57)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1558,Z2382,Z3422⟩,⟨Z904,Z1755,Z2593,Z3810⟩,⟨(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),Z2849,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z334 79),Z4097,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1325 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1574 u15 15),Z2390,Z3430⟩,⟨Z924,Z1762,Z2639,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z420 1),(R Z4117 u51 51),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1393,Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z693 14) u142 142),(R u79 Z1599 79),(R u79 Z2421 79),Z3519⟩,⟨Z980,Z1813,(R u120 Z2678 120),Z3904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1206 u56 56),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z488 76),Z4138,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1462 21),(R u76 Z2262 76),(R u120 Z3299 120)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u92 Z1650 92),Z2466,Z3613⟩,⟨(R (R Z1015 u28 28) u148 148),Z1846,(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩,⟨⟨⟨Z157,Z4079,Z157,Z157⟩,(R u57 Z1248 57),(R u57 Z2070 57),(R u121 Z3029 121)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u14 Z1517 14),(R u101 Z2317 101),Z3323⟩,⟨(R u85 (R u65 Z873 65) 85),Z1727,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨(R u85 Z1068 85),(R u37 Z1885 37),(R u126 Z2796 126),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R u120 Z2897 120)⟩,⟨⟨(R Z349 u69 69),Z4103,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1339,Z2167,(R u121 Z3150 121)⟩,⟨(R u14 Z672 14),Z1583,(R Z2406 u15 15),Z3471⟩,⟨Z930,Z1772,Z2644,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u76 Z1430 76) 92),Z2250,Z3258⟩,⟨(R u79 Z771 79),Z1609,(R u79 Z2427 79),Z3525⟩,⟨Z988,Z1819,Z2683,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1218 120),(R u120 Z2045 120),(R u126 (R u121 Z2973 121) 126)⟩,⟨⟨(R u76 Z500 76),Z4143,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1481 85),(R u76 Z2267 76),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1666 1) 37),(R Z2485 u110 110),Z3641⟩,⟨Z1038,Z1866,(R u101 (R u85 Z2745 85) 101),Z3990⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4083,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨(R u79 Z551 79),(R u126 Z1539 126),Z2330,Z3328⟩,⟨Z896,Z1734,(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨Z1076,(R u101 Z1891 101),(R (R Z2829 u51 51) u56 56),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨⟨Z400,(R Z4107 u51 51),Z400,Z400⟩,Z1355,Z2188,(R u126 Z3206 126)⟩,⟨(R u14 Z683 14),Z1588,(R u79 Z2412 79),Z3495⟩,⟨Z941,Z1796,Z2661,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨(R u14 Z465 14),Z4127,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u92 (R u76 Z1437 76) 92),Z2254,Z3262⟩,⟨(R u79 Z775 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z3551⟩,⟨Z993,Z1825,Z2689,Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1226 120),(R u120 Z2051 120),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z512,(R Z4149 u51 51),Z512,Z512⟩,(R u85 Z1493 85),Z2276,(R u120 Z3308 120)⟩,⟨(R u76 Z822 76),(R u101 (R u65 Z1692 65) 101),(R Z2511 u51 51),Z3649⟩,⟨(R u21 Z1050 21),Z1870,(R (R Z2775 u56 56) u62 62),Z3994⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4087,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1282,(R u121 Z2106 121),(R u92 Z3088 92)⟩,⟨Z558,Z1553,(R u14 Z2342 14),Z3384⟩,⟨Z900,Z1752,Z2590,Z3767⟩,⟨(R u21 Z1080 21),(R u101 Z1896 101),(R u120 Z2840 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u120 Z2911 120)⟩,⟨⟨Z405,Z4113,Z405,Z405⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R u14 Z689 14),(R u79 Z1595 79),Z2416,Z3501⟩,⟨(R Z962 u51 51),Z1801,(R u120 Z2674 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1194,Z2020,(R u121 Z2938 121)⟩,⟨⟨(R u14 Z477 14),Z4133,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1447,(R u76 Z2258 76),(R u126 Z3293 126)⟩,⟨(R u14 Z792 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3606⟩,⟨Z1002,(R (R Z1842 u44 44) u164 164),Z2697,Z3982⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,Z1235,(R u120 Z2056 120),(R u121 Z2982 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4157,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u14 Z1506 14),(R u37 Z2287 37),Z3319⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2548,Z3665⟩,⟨(R u85 Z1062 85),(R u37 Z1878 37),(R u120 Z2792 120),Z3998⟩⟩,⟨⟨⟨Z289,Z4091,Z289,Z289⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1560,Z2383,Z3424⟩,⟨Z906,Z1757,Z2625,Z3813⟩,⟨(R u21 Z1085 21),Z1905,Z2850,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4024,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨(R u79 Z335 79),Z4098,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1326 92),(R Z2164 u110 110),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u79 Z657 79),(R Z1577 u15 15),Z2394,Z3445⟩,⟨Z925,Z1763,Z2641,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨(R Z429 u137 137),Z4118,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 (R u76 Z1423 76) 92),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z695 14) u142 142),Z1601,(R u79 Z2424 79),Z3521⟩,⟨Z981,Z1814,(R u120 Z2679 120),Z3905⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z489 76),Z4140,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1467 21),Z2263,Z3300⟩,⟨(R u79 (R u76 Z809 76) 79),(R u92 Z1651 92),(R Z2482 u110 110),Z3632⟩,⟨(R u92 Z1017 92),Z1847,(R u37 (R u21 Z2720 21) 37),Z3987⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,(R u57 Z1251 57),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1522 u62 62),(R u101 Z2320 101),Z3325⟩,⟨(R u85 (R u65 Z875 65) 85),Z1728,(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R u126 Z2797 126),(R Z4003 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R u120 Z2900 120)⟩,⟨⟨(R Z376 u136 136),Z4104,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1341,(R Z2168 u110 110),(R u126 Z3193 126)⟩,⟨(R u14 Z674 14),(R u79 Z1585 79),(R Z2408 u15 15),Z3488⟩,⟨Z932,Z1774,Z2645,Z3865⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4047,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u76 Z1432 76) 92),Z2251,Z3259⟩,⟨(R u79 Z772 79),Z1614,(R u79 Z2428 79),Z3545⟩,⟨Z989,Z1821,(R u120 Z2684 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),(R u120 Z2047 120),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z501 76),Z4145,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1482 85),(R u76 Z2268 76),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1672 1) 37),Z2486,Z3642⟩,⟨(R u21 Z1044 21),Z1867,(R u101 (R u85 Z2746 85) 101),Z3991⟩⟩,⟨⟨⟨Z180,Z4084,Z180,Z180⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨Z554,(R u126 Z1541 126),(R u14 Z2333 14),Z3351⟩,⟨Z897,Z1735,Z2586,Z3755⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R u120 Z2837 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z1958,(R u120 Z2908 120)⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,Z1358,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 (R Z3207 u110 110) 126)⟩,⟨(R u14 Z684 14),(R u79 Z1589 79),Z2413,Z3496⟩,⟨Z942,Z1797,Z2662,Z3870⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨(R u14 Z466 14),Z4128,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u92 (R u76 Z1439 76) 92),Z2255,Z3263⟩,⟨(R u79 Z776 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439,Z3557⟩,⟨Z995,Z1831,(R u120 Z2690 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1227 120),Z2052,(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z528,(R Z4151 u51 51),Z528,Z528⟩,Z1500,(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3651⟩,⟨(R u21 Z1052 21),(R u37 Z1873 37),(R (R Z2777 u56 56) u62 62),Z3995⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4088,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1288,(R u121 Z2109 121),Z3099⟩,⟨(R u92 (R u76 Z594 76) 92),Z1554,(R u14 Z2344 14),Z3385⟩,⟨Z901,Z1753,Z2591,Z3773⟩,⟨(R u21 Z1081 21),(R u101 Z1898 101),(R u120 Z2841 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2201,Z3211⟩,⟨(R u14 Z690 14),(R u79 Z1596 79),(R u79 Z2417 79),Z3505⟩,⟨Z969,Z1808,Z2675,Z3901⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z1196,Z2022,(R u121 Z2939 121)⟩,⟨⟨(R u14 Z478 14),(R Z4134 u51 51),(R u14 Z478 14),(R u14 Z478 14)⟩,(R u21 Z1449 21),(R u76 Z2259 76),(R u126 Z3294 126)⟩,⟨(R u14 Z793 14),(R u92 Z1633 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2700,Z3983⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u57 Z1239 57),(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4160,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1511,(R u37 Z2290 37),Z3320⟩,⟨(R u21 (R u1 Z849 1) 21),Z1723,Z2551,Z3666⟩,⟨(R u85 Z1064 85),(R u37 Z1879 37),(R u126 (R u120 Z2793 120) 126),Z3999⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4092,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1562,Z2385,Z3425⟩,⟨Z908,Z1758,Z2626,Z3816⟩,⟨(R Z1102 u150 150),(R u37 Z1906 37),Z2851,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R u120 Z2893 120)⟩,⟨⟨(R u79 Z343 79),Z4101,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 Z1328 92),(R Z2165 u110 110),(R u121 Z3143 121)⟩,⟨(R u79 Z660 79),(R Z1579 u15 15),Z2399,Z3446⟩,⟨Z927,Z1765,Z2642,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4043 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u76 Z1426 76) 92),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z753 79),Z1606,Z2425,Z3522⟩,⟨Z982,Z1817,(R u120 Z2680 120),Z3906⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1215 120),Z2042,(R u121 Z2944 121)⟩,⟨⟨Z495,(R Z4141 u51 51),Z495,Z495⟩,(R Z1470 u157 157),(R u76 Z2264 76),(R u126 (R u120 Z3301 120) 126)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1656,(R Z2483 u110 110),Z3635⟩,⟨(R u92 Z1020 92),Z1849,(R u101 (R u85 Z2736 85) 101),Z3988⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4081,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1256,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨(R u76 Z547 76),(R u126 Z1530 126),(R u101 Z2322 101),Z3326⟩,⟨Z883,Z1729,(R (R Z2565 u58 58) u178 178),Z3694⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),Z2806,(R Z4004 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u101 Z1937 101),(R u120 Z2903 120)⟩,⟨⟨(R Z377 u136 136),Z4105,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1352,(R Z2169 u110 110),(R u126 Z3199 126)⟩,⟨(R u14 Z678 14),Z1586,Z2409,Z3489⟩,⟨Z934,(R Z1788 u51 51),Z2646,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u92 (R u76 Z1434 76) 92),Z2252,Z3260⟩,⟨(R u79 Z773 79),Z1620,Z2429,Z3546⟩,⟨Z990,Z1822,(R u120 Z2685 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4067,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1223 120),Z2048,(R u121 Z2975 121)⟩,⟨⟨Z505,Z4147,Z505,Z505⟩,(R u85 Z1487 85),(R u76 Z2269 76),(R u126 Z3306 126)⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1677 1) 37),(R Z2487 u110 110),Z3644⟩,⟨(R u21 Z1046 21),Z1868,Z2753,Z3992⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4085,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u121 Z3041 121)⟩,⟨(R u79 Z556 79),(R u126 Z1544 126),(R u14 Z2336 14),Z3359⟩,⟨Z898,Z1749,Z2588,Z3756⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),(R u120 Z2838 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u120 Z2909 120)⟩,⟨⟨Z403,Z4109,Z403,Z403⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 (R Z3208 u110 110) 126)⟩,⟨(R u14 Z686 14),(R u79 Z1591 79),Z2414,Z3498⟩,⟨Z944,Z1799,Z2663,Z3871⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4053,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,Z2011,(R u121 Z2936 121)⟩,⟨⟨Z469,Z4130,Z469,Z469⟩,(R u92 (R u76 Z1440 76) 92),(R u76 Z2256 76),(R u126 Z3291 126)⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),Z2450,Z3560⟩,⟨Z996,(R (R Z1839 u44 44) u164 164),(R u120 Z2691 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1228 120),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨⟨Z532,(R Z4153 u51 51),Z532,Z532⟩,Z1501,(R u37 Z2281 37),Z3317⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2537,Z3661⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R u126 (R u120 Z2790 120) 126),Z3996⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4089 u51 51),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1296,Z2117,Z3105⟩,⟨(R u92 (R u76 Z597 76) 92),Z1557,(R u14 Z2347 14),Z3418⟩,⟨Z903,Z1754,Z2592,Z3774⟩,⟨(R u21 Z1082 21),(R u101 Z1901 101),(R u120 Z2842 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4039,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1372 92),Z2217,Z3227⟩,⟨(R u14 Z691 14),Z1597,(R u79 Z2418 79),Z3506⟩,⟨Z971,Z1810,Z2676,Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4057,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,Z2026,(R u121 Z2940 121)⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,(R u21 Z1456 21),Z2260,(R u120 Z3295 120)⟩,⟨Z797,(R u92 Z1643 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨Z147,Z4076,Z147,Z147⟩,(R u57 Z1242 57),Z2064,(R u121 Z3027 121)⟩,⟨⟨(R u76 Z542 76),Z4161,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u14 Z1512 14),(R u37 Z2296 37),Z3321⟩,⟨(R u85 (R u65 Z862 65) 85),Z1724,Z2557,Z3668⟩,⟨(R u85 Z1065 85),(R u37 Z1880 37),(R u126 (R u120 Z2794 120) 126),Z4000⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4093,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨(R u76 Z613 76),Z1566,Z2387,Z3427⟩,⟨Z920,Z1760,Z2630,Z3817⟩,⟨(R u85 Z1103 85),(R u37 Z1907 37),Z2858,Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
