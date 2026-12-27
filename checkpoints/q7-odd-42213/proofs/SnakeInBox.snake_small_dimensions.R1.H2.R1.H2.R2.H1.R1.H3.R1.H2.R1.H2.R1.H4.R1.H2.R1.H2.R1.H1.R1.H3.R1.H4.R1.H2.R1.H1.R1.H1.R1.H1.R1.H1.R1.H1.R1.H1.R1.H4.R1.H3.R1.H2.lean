import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 1630279) (lf 13429788191944442740780)) (node (node (lf 756688309946753158) (lf 126455917625396) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449600047) (lf 7583965263) (lf 2023635)) (node (lf 47832446984199) (lf 32988906012708) (lf 16711950489) (lf 8188182590)) (node (lf 35736342749201) (lf 1135012671898730668) (lf 194620404039779) (lf 3244337))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 22542538801160) (lf 5436399625) (lf 7584211023)) (node (node (lf 927837190414786694) (lf 126456722931776) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 123709085556881) (lf 16443547861)) (node (lf 100615985488007) (lf 34088551858214) (lf 1126020867820241050) (lf 3162371)) (node (lf 106113677861009) (lf 106115691405495) (lf 8707908163813707907236) (lf 3260743))) (node (node (node (lf 11208302727) (lf 1867876) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 5436448837) (lf 62129789829200)) (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 14295916691) (lf 1007707)) (node (lf 10268876937) (lf 4094124059) (lf 139103322218701) (lf 3162391)) (node (lf 99517413531813) (lf 35738154827808) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 1677795333) (lf 138549069316126) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 14832738445) (lf 9445818464106941382832)) (node (lf 954862087250813074) (lf 8855301943827497320592) (lf 1761367) (lf 141304224768189)) (node (lf 4228112407) (lf 35738221977645) (lf 712735) (lf 3227941)) (node (lf 25841275035655) (lf 5704884293) (lf 136905372803241) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 5839052807) (lf 139104396091597)) (node (node (lf 112161729937549) (lf 116560447045686) (lf 112161729937549) (lf 112161729937549)) (lf 11879702671) (lf 5436448785) (lf 2056371)) (node (lf 87421443301523) (lf 4026966052) (lf 136354475983000) (lf 141304224686305)) (node (lf 53328528744465) (lf 4362592315) (lf 59930162520101) (lf 3178813))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 92919941079177) (lf 4698177544) (lf 13503521126143398363182)) (node (node (lf 2951623176328392572936) (lf 117661971955796) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941055115281) (lf 1008921229322190992) (lf 16712130775)) (node (lf 7895918115861830975622) (lf 105015642841255) (lf 68725718605909) (lf 3252619)) (node (lf 1351717) (lf 106115691307167) (lf 1892455) (lf 3195211))) (node (node (node (lf 11208417415) (lf 2064508) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 7315497029) (lf 132507192107241)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 1744981) (lf 16846119099)) (node (lf 1270064576834289691) (lf 12685107355) (lf 1135030266232520908) (lf 3293463)) (node (lf 125906229469349) (lf 141300197744801) (lf 9076843046387410583718) (lf 3211615))) (node (node (node (lf 2751602697) (lf 116559507521576) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 663631) (lf 1007667)) (node (lf 17044108140563) (lf 3557187603) (lf 14430134423) (lf 141304224522429)) (node (lf 87421577519247) (lf 11658630518499585720364) (lf 6510321745) (lf 3211559)) (node (lf 56627600613383) (lf 6778560517) (lf 1117024664621449384) (lf 3162479)))) (node (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (lf 1035927981531652230) (lf 12027736550504854511622) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 6510223377) (lf 9224480056518695862450)) (node (lf 100615985504407) (lf 1098981675319574676) (lf 6241869907) (lf 141303956250817)) (node (lf 10625756950164884619280) (lf 35738356146207) (lf 59380406698020) (lf 3350935))) (node (node (node (lf 1105927) (lf 1294366) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 745549) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 131955623329876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 6107603027) (lf 16577650871)) (node (lf 17593863946248) (lf 855784546461073558) (lf 68725718556749) (lf 3318163)) (node (lf 29139809902597) (lf 860289795624386718) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 14027432133) (lf 132507057856721)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 5704925252) (lf 68727731888189)) (node (lf 120409073868947) (lf 16845889723) (lf 6510272543) (lf 3326235)) (node (lf 125905692565637) (lf 141300197630113) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 126455112319016) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 909391) (lf 67076786634802)) (node (lf 30238650343447) (lf 12550840499) (lf 16711868629) (lf 9445872513900345000124)) (node (lf 855771900802187414) (lf 106115557187765) (lf 53332488618016) (lf 3162411)) (node (lf 10846928735012546469894) (lf 11953940565911115702276) (lf 62129722662957) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 92369177608216) (lf 2483134469) (lf 2483134469)) (lf 26940786663433) (lf 127008023044231) (lf 1957999)) (node (node (lf 96217938911367) (lf 116561118134336) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 132506252353743) (lf 16712114357)) (node (lf 118209782161559) (lf 1499191) (lf 16846135515) (lf 1157563659344281792)) (node (lf 123705863954585) (lf 4228309039) (lf 130307766132901) (lf 3342661))) (node (node (node (lf 2617434119) (lf 1572928) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 1794253) (lf 62129856946257)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191848) (lf 6107586579) (lf 2056315)) (node (lf 2147688456) (lf 1107989974220062870) (lf 12839492372788973043788) (lf 3178765)) (node (lf 55528894275589) (lf 35738221944865) (lf 60480052314150) (lf 3162451))) (node (node (node (lf 2751537159) (lf 125354929586206) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 99516071190661) (lf 138554572243056) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 14832803989) (lf 68727664771132)) (node (lf 119859250946194) (lf 1548349) (lf 6107619359) (lf 3293473)) (node (lf 1026915284316102788) (lf 9445602264933595480224) (lf 136904835915945) (lf 3228003))) (node (node (node (lf 92919001325701) (lf 100067638165556) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 13893165199) (lf 2007251)) (node (lf 47832447000599) (lf 12550824083) (lf 16711868569) (lf 1007727)) (node (lf 1318945) (lf 139101174472885) (lf 17248821409) (lf 3309867)) (node (lf 100617059377319) (lf 125908377182341) (lf 68726792429645) (lf 83572547584016))))) (node (node (node (node (node (lf 155653) (lf 100065222246416) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 5839118407) (lf 139104396091621)) (node (node (lf 756688309946753156) (lf 131953475846196) (lf 756688309946753156) (lf 756688309946753156)) (lf 4058562945784431820814) (lf 62128917192783) (lf 2023603)) (node (lf 84022336846697872777953286) (lf 4026966066) (lf 136354475983060) (lf 141304224751857)) (node (lf 53328528793617) (lf 1564735) (lf 15504023779) (lf 3260721))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 26391030841352) (lf 5436383241) (lf 7584210991)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 132505178579089) (lf 16443547829)) (node (lf 118208171532423) (lf 34088551858198) (lf 1810525) (lf 3187075)) (node (lf 123708011454617) (lf 106115691405471) (lf 9003056068993060733092) (lf 3293511))) (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 163831125229612) (lf 6241787981) (lf 62129789829168)) (node (node (lf 369322658980085779) (lf 125359358771296) (lf 369322658980085779) (lf 369322658980085779)) (lf 132503030849705) (lf 14698602707) (lf 1007675)) (node (lf 10805780617) (lf 8254890043) (lf 139103053717709) (lf 3211543)) (node (lf 95119098552453) (lf 106115691421857) (lf 9076870068535266394310) (lf 3277149))) (node (node (node (lf 2751537157) (lf 98967321215016) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 15906480269) (lf 9445818463007429755056)) (node (lf 954862087049461892) (lf 1466419) (lf 5839052823) (lf 139105067180253)) (node (lf 88521357615255) (lf 68723839311925) (lf 647199) (lf 3309861)) (node (lf 56628003282983) (lf 6778626117) (lf 1117024664621465828) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 6912794631) (lf 139104396091565)) (node (node (lf 112161729912964) (lf 117659958689846) (lf 112161729912964) (lf 112161729912964)) (lf 16040468655) (lf 62128917192781) (lf 1859795)) (node (lf 100615582834835) (lf 103915996881045) (lf 136354475966616) (lf 141304224686273)) (node (lf 53330676293657) (lf 35738356211759) (lf 55531981545509) (lf 3309885))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 5369282568) (lf 132507192058063)) (node (node (lf 2951695233922430500872) (lf 123159530176596) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695672361) (lf 1080978823360118928) (lf 16712130743)) (node (lf 7896026205551422750854) (lf 105015642841239) (lf 53332555767885) (lf 3260675)) (node (lf 29140078370853) (lf 105015911309471) (lf 61029808365639) (lf 3244363))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 12483674284) (lf 7315628109) (lf 141303419363565)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 51132995625029) (lf 138555311210682)) (node (lf 102815008776339) (lf 16845873339) (lf 1135030266232471756) (lf 3326231)) (node (lf 125905424130181) (lf 106115557105825) (lf 9076870068535266164902) (lf 3244383))) (node (node (node (lf 2751668233) (lf 117659019165736) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 7449747535) (lf 811091)) (node (lf 30238247673875) (lf 3959873587) (lf 14430036119) (lf 139104127525053)) (node (lf 105014032031895) (lf 11658900736126696767532) (lf 6510321697) (lf 3227943)) (node (lf 30239724199943) (lf 55531042086981) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 127008023109831) (lf 1080994217999302828)) (node (node (lf 96216999387271) (lf 131953610063926) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 7583965201) (lf 16980582645)) (node (lf 118208171548823) (lf 1098977826827436180) (lf 8255152219) (lf 141303956119745)) (node (lf 10625756967207516225552) (lf 4362592303) (lf 55531914428452) (lf 3178821))) (node (node (node (lf 1543577607) (lf 1376296) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957412) (lf 745551) (lf 131957436039342)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 5704933395) (lf 2039929)) (node (lf 2147688470) (lf 1107989974220161190) (lf 12839366271999406669900) (lf 3326211)) (node (lf 55528894308389) (lf 1581121) (lf 60480052543558) (lf 3178833))) (node (node (node (lf 1140924423) (lf 116558836432926) (lf 1140924423) (lf 1140924423)) (lf 7315267629) (lf 14832771277) (lf 141303419347121)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 6174711876) (lf 68726792364093)) (node (lf 102265185853586) (lf 12550824091) (lf 794703) (lf 3178785)) (node (lf 125906229436549) (lf 869299194305052832) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 92919001325703) (lf 131952670539816) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 14027448519) (lf 2023669)) (node (lf 47830836387863) (lf 12148170899) (lf 14430150809) (lf 9445872513899808129212)) (node (lf 855771900802187406) (lf 139101174472891) (lf 17248821469) (lf 3195179)) (node (lf 10847144907794660253702) (lf 125908377247941) (lf 68727060930637) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 117661570228358) (lf 7584211047)) (node (node (lf 113810124955783) (lf 117660629778496) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 123709085573265) (lf 16980549861)) (node (lf 100615985488019) (lf 34638307680295) (lf 14832853147) (lf 1157563659344150720)) (node (lf 106113677910161) (lf 4228309023) (lf 130307497435301) (lf 3162439))) (node (node (node (lf 4764917767) (lf 1736788) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 1794255) (lf 62129856946225)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 12470404365078758055954) (lf 1024123)) (node (lf 10805780631) (lf 9076653868811560468630) (lf 139103322218715) (lf 3211535)) (node (lf 10773132750418941878276) (lf 35738289143856) (lf 131407277777063) (lf 3227987))) (node (node (node (lf 13745036271621) (lf 126454441230366) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 15906480325) (lf 9445818464107210014896)) (node (lf 117110136316053) (lf 132504104607889) (lf 14295802005) (lf 563017030879117372)) (node (lf 1302559) (lf 35738222026805) (lf 745503) (lf 3326241)) (node (lf 1026919682631049348) (lf 1153027620231053472) (lf 136905372803301) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 105565196386356) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 16040714383) (lf 2007219)) (node (lf 30238650327059) (lf 837769598330101906) (lf 16711950549) (lf 8255299647)) (node (lf 18144022437905) (lf 139101174472877) (lf 1153045214430625952) (lf 3326251)) (node (lf 96218610196615) (lf 125358554316997) (lf 68726792429613) (lf 1179664))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 6912860231) (lf 132507057823949)) (node (node (lf 1207006484530044932) (lf 138550545711156) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879702695) (lf 6510223437) (lf 2056419)) (node (lf 84023517438318590189256710) (lf 3557179428) (lf 123159665344664) (lf 141304224751841)) (node (lf 53330676293663) (lf 35738356244535) (lf 15436906723) (lf 3309873))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 5369282628) (lf 7449927759)) (node (node (lf 26940249612297) (lf 136352327729216) (lf 26940249612297) (lf 26940249612297)) (lf 62126769446959) (lf 132506252353681) (lf 16443416757)) (node (lf 118209782210711) (lf 30239925518358) (lf 53332555817045) (lf 3195139)) (node (lf 123708011454609) (lf 106115691372719) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 11208351879) (lf 1966192) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 7315529805) (lf 62129789599792)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 14430134419) (lf 16980599003)) (node (lf 720660063086346376) (lf 4501284810151336230938) (lf 1008927827197329612) (lf 3227927)) (node (lf 125905692598437) (lf 106115691323553) (lf 9076870068535266394278) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 1695823) (lf 1007715)) (node (lf 954862087250813060) (lf 3691421747) (lf 47834259308566) (lf 139105067180221)) (node (lf 88521357582479) (lf 68723839311917) (lf 12913153246644708950046) (lf 3326245)) (node (lf 30239321546759) (lf 6778691653) (lf 1117020816129425576) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 819750800968704134) (lf 56630687948871) (lf 139104127590605)) (node (node (lf 9961593097067841052678) (lf 123157516910646) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12819226791) (lf 53331750395921) (lf 1859763)) (node (lf 118207768879251) (lf 846776247694688404) (lf 1794139) (lf 141304224555201)) (node (lf 53330676293649) (lf 35738356211743) (lf 59930162274341) (lf 3211583))) (node (node (node (lf 13221798021) (lf 136349643374616) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 5369266184) (lf 132507192058031)) (node (node (lf 97317584773263) (lf 125358553464916) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446957) (lf 1728595) (lf 16577781975)) (node (lf 1253401) (lf 100617327796375) (lf 68725987057749) (lf 3285391)) (node (lf 24741763391493) (lf 105015642808479) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 6241755149) (lf 141303419363505)) (node (node (lf 14161207443) (lf 131956697071716) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 50583239802948) (lf 2072701)) (node (lf 120407194820755) (lf 12819325107) (lf 794715) (lf 3244315)) (node (lf 99517413499013) (lf 141300197728433) (lf 9076870067985174806694) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 647239) (lf 811059)) (node (lf 47830433718291) (lf 3691405331) (lf 1108003719927611542) (lf 9445872513900345131228)) (node (lf 105014032031887) (lf 11658900734477227950124) (lf 6510223393) (lf 3309863)) (node (lf 56628540203047) (lf 46734412128261) (lf 68727060930661) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 118211393151111) (lf 1135039063399170220)) (node (node (lf 96217938927759) (lf 136351656640566) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 62128917192721) (lf 16712114405)) (node (lf 100615582834823) (lf 9002857884217955877012) (lf 745555) (lf 141303419248833)) (node (lf 88521357598865) (lf 4362592287) (lf 59380406452260) (lf 3227973))) (node (node (node (lf 2617319431) (lf 1474612) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 181425459019852) (lf 131407076245678)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 6107619411) (lf 17249018101)) (node (lf 1677901832) (lf 1107989974220161174) (lf 12839492374438441861204) (lf 3350935)) (node (lf 55528088969221) (lf 35738356260897) (lf 60480052543526) (lf 3211601))) (node (node (node (lf 22541666164743) (lf 117658348077086) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 15906513101) (lf 132507057660081)) (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 117112149942421) (lf 68727664902236)) (node (lf 119857371898002) (lf 16845856923) (lf 794655) (lf 3211553)) (node (lf 810742502202318980) (lf 1153027620231151792) (lf 136905372803303) (lf 3162467))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 16040730831) (lf 2056437)) (node (lf 30238247673863) (lf 12550856883) (lf 16711950551) (lf 9335178535360133824700)) (node (lf 855771900802154638) (lf 139100906021045) (lf 15101304993) (lf 3244331)) (node (lf 10847144912192706764806) (lf 117111747289221) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (lf 26391030841380) (lf 126457663250566) (lf 62129856897103)) (node (node (lf 113811198697607) (lf 123158187999296) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622121) (lf 132505178595473) (lf 16980549845)) (node (lf 118208171532435) (lf 30239992635415) (lf 14698569883) (lf 1157563658807279808)) (node (lf 123705863954577) (lf 4228243487) (lf 9003074085041039229124) (lf 3211591))) (node (node (node (lf 4765048839) (lf 1753174) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 14631420108) (lf 62129856716849)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 14430150867) (lf 8389615707)) (node (lf 10268893321) (lf 4228358203) (lf 139103053766869) (lf 3244303)) (node (lf 10773348923201055662084) (lf 35738289143840) (lf 128108608413863) (lf 3277139))) (node (node (node (lf 1140924421) (lf 131951999451166) (lf 1140924421) (lf 1140924421)) (lf 12685025453) (lf 13758931085) (lf 8892402629997261095088)) (node (lf 117110136283269) (lf 8855301943827497320616) (lf 121510330671253) (lf 68726725247036)) (node (lf 2214846487) (lf 68723839311931) (lf 712783) (lf 3178789)) (node (lf 1368103) (lf 1153027620096835744) (lf 132506789388457) (lf 3342691))) (node (node (node (lf 684626317392527492) (lf 123157382692916) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 1712209) (lf 2056439)) (node (lf 47832446984211) (lf 1482805) (lf 15101239449) (lf 1007679)) (node (lf 35736342749209) (lf 139100905971885) (lf 1859683) (lf 3178801)) (node (lf 127005338443943) (lf 116561924366468) (lf 13429734148748914294828) (lf 86871082516496))))) (node (node (node (node (node (lf 141838207991812) (lf 116557896908816) (lf 141838207991812) (lf 141838207991812)) (lf 127005875364007) (lf 6912925767) (lf 132507057823917)) (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 7583965261) (lf 2056403)) (node (lf 84023517546408279781031942) (lf 32988906012708) (lf 1117015867253227672) (lf 141304224751809)) (node (lf 35736342700049) (lf 35738356244511) (lf 1876069) (lf 3326257))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 43985163288584) (lf 7449927727)) (node (node (lf 44533509529617) (lf 138551351017536) (lf 44533509529617) (lf 44533509529617)) (lf 35737416605737) (lf 1080987069898670284) (lf 16712130791)) (node (lf 118209782145159) (lf 34088551759894) (lf 68725987057755) (lf 3227907)) (node (lf 1008911880453079192) (lf 106115691372703) (lf 9003074085041038983332) (lf 3162443))) (node (node (node (lf 13355835527) (lf 2031736) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 6241755205) (lf 62129655382064)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 981902380739747986) (lf 16980598971)) (node (lf 1270064574955216914) (lf 12819341499) (lf 1135030266232520916) (lf 3277079)) (node (lf 99517145063557) (lf 141300197744817) (lf 8781695141208057757862) (lf 3342685))) (node (node (node (lf 1677860873) (lf 105564391079976) (lf 1677860873) (lf 1677860873)) (lf 15906218149) (lf 5436465223) (lf 1007699)) (node (lf 1237015) (lf 3959857203) (lf 14430134471) (lf 141304224653533)) (node (lf 105014166282391) (lf 68723570810925) (lf 1843297) (lf 3162407)) (node (lf 56628540153895) (lf 5704818693) (lf 1117024664621465768) (lf 3342701)))) (node (node (node (node (lf 9798992004) (lf 126453501706256) (lf 9798992004) (lf 9798992004)) (lf 1035923583082487942) (lf 56630687883271) (lf 139104127590573)) (node (node (lf 9961593105864873598982) (lf 125356540198966) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 7584096337) (lf 1728691)) (node (lf 87421443301511) (lf 1098981675319574692) (lf 761947) (lf 141303956250849)) (node (lf 10625612834976808763408) (lf 4362592311) (lf 59380406698052) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 138548666662936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 647245) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 126458065109076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 5839167571) (lf 16577781943)) (node (lf 18143619768329) (lf 105015642742935) (lf 68725987057741) (lf 3293443)) (node (lf 55528357437477) (lf 864796144299262110) (lf 56631493189671) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 3984911095072614285324) (lf 132507191877809)) (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 6174711890) (lf 68727732019293)) (node (lf 120409073901723) (lf 12819325083) (lf 794711) (lf 3277083)) (node (lf 125906229502117) (lf 141300197728417) (lf 132506789404901) (lf 3293535))) (node (node (node (lf 84122371432583) (lf 125355600674856) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 7449731143) (lf 679987)) (node (lf 17044108140551) (lf 12282405043) (lf 15101255893) (lf 9445872513900345131196)) (node (lf 720663361889681550) (lf 11658900736126696718380) (lf 53332555735073) (lf 3326247)) (node (lf 56628540137479) (lf 55531042021381) (lf 62129722662989) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 127007486173319) (lf 1135037413527748780)) (node (node (lf 113810124972175) (lf 138550679928886) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 101553901350691461298487312) (lf 16712114389)) (node (lf 118207768879239) (lf 1098981675319459988) (lf 1007707) (lf 1157563659344281824)) (node (lf 106113677910169) (lf 4228341815) (lf 130307497681061) (lf 3293509))) (node (node (node (lf 4764803079) (lf 1490998) (lf 4764803079) (lf 4764803079)) (lf 1044928033423917192) (lf 1695949) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91880723694654925561987088) (lf 5839151123) (lf 1153058410315284712)) (node (lf 17593863946248) (lf 1107986125593821334) (lf 12839492374438441861196) (lf 3326217)) (node (lf 55528894341157) (lf 35738356162593) (lf 56631426072614) (lf 3293521))) (node (node (node (lf 1677795335) (lf 123155906297886) (lf 1677795335) (lf 1677795335)) (lf 7315234853) (lf 14027432077) (lf 141303419314385)) (node (node (lf 117110136283283) (lf 136355548954736) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 14832804037) (lf 68727664902204)) (node (lf 119859250970779) (lf 9224227824150620029082) (lf 745559) (lf 3244321)) (node (lf 1026919682631073957) (lf 1153027620231151776) (lf 132506789404841) (lf 3195235))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 16040714439) (lf 2007267)) (node (lf 47830433718279) (lf 12282388627) (lf 15101255833) (lf 9445872510601273245884)) (node (lf 855771350710796430) (lf 106115557138605) (lf 15101206689) (lf 3260715)) (node (lf 10847144912193109417990) (lf 125907840311429) (lf 62129722466349) (lf 3219847)))) (node (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 216195324652584968) (lf 4765294601) (lf 62129856897071)) (node (node (lf 113811198828687) (lf 125357211287616) (lf 113811198828687) (lf 113811198828687)) (lf 26941189333009) (lf 132506252353741) (lf 16980549813)) (node (lf 118209782145171) (lf 34638307581975) (lf 16846119067) (lf 1157561459784024256)) (node (lf 123708011454623) (lf 96111964126363120197550110) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 10134560903) (lf 1835104) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 1679437) (lf 62129722499121)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 14698586323) (lf 8389615675)) (node (lf 10805780629) (lf 4094124083) (lf 139103322218709) (lf 3260687)) (node (lf 10773348927599370608644) (lf 35738289045536) (lf 127008828350631) (lf 3342675))) (node (node (node (lf 22541666164741) (lf 136350046027806) (lf 22541666164741) (lf 22541666164741)) (lf 11879686285) (lf 15906611405) (lf 9445818464107209818288)) (node (lf 954846693886673028) (lf 8855234388183685070992) (lf 9003002017000365523092) (lf 141304224768237)) (node (lf 4228128799) (lf 68723570860085) (lf 5839118367) (lf 3195173)) (node (lf 30239724216359) (lf 1613893) (lf 136904835899561) (lf 3178861))) (node (node (node (lf 756683911430455428) (lf 125356405981236) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243471) (lf 6510223439) (lf 2023651)) (node (lf 30238650327047) (lf 33538661834789) (lf 16711852185) (lf 909375)) (node (lf 53328528793625) (lf 864795044787683500) (lf 6913040483) (lf 3211569)) (node (lf 100616656707719) (lf 125358017388676) (lf 13429788193594314162220) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcc619886830671 0xc36186867b062d 0x133219cc2ef0669 0x165246dc6d50cce) (w 0x19d437948dd87ca 0xb9418146f38dee 0x16dc33683248def 0x168433b85a691bf)) (q (w 0xe640ef83208b43 0x1d743ba81bd0486 0x1c8439387230e52 0xa5c05045a7800e) (w 0x1a0c34685c491c3 0x239607c813291c7 0x4da473c61b0e01 0x19a419148e980ce))) (q (q (w 0x23b6172832291d7 0x3a477c4af099d 0x1b62478c0d501b2 0x43c00748f38d76) (w 0x19f437648f58212 0x229c0cf886091ef 0xea412548f99192 0x15fc2d948fb8746)) (q (w 0x23fe3fb87a891fb 0x24060d1819710ad 0x164a481c7f70ee5 0x1ac419a49058cd6) (w 0x242635d8700920f 0xd5a396c72d0e7d 0x704125473f8d8e 0x20d406d883a9217)))) (q (q (q (w 0x243e3418310921b 0xc12488c2cb0495 0x245600a891385ca 0x9ee13f827b0641) (w 0xf7213fc38f077d 0x19a4380491785ae 0x246e30186f29233 0x1bba398c7310e91)) (q (w 0x22ca3a4c67b0d12 0x191248ec6930d3a 0x1f443d7491f8c36 0x248612184350ef2) (w 0xc42491c1ff066d 0x3a492c0d705e6 0xde4378492781ae 0x1dea495c69f1253))) (q (q (w 0xcc23bdc2430e6a 0x24be1d3892d83fe 0x92a498c66d0b25 0x1fcc3a249338d8e) (w 0x24d617783108e8b 0x92a3a5c7350e95 0x1824379493784b6 0x80435785ca9273)) (q (w 0x24f60fc83309277 0x20ba49fc61b0c81 0xb5c11d49418a5a 0x25162bf85929287) (w 0xcda4a3c5eb0de5 0x14824a4c6810d1e 0x19bc268494b8d8a 0x1de63bc8242929b))))) (q (q (q (q (w 0x8ea4a7c67b0dd9 0xf6a4a8c2cb0382 0x1ac419b495385ae 0x255e085800e92ab) (w 0x3744934959822a 0x256e1c783bc924f 0x25761c782b1077d 0x17ac4afc6bb0dad)) (q (w 0x258e1b188f292c3 0xb944b2c38f0641 0x25a622d861492cf 0xc0a4b5c6c90d21) (w 0x314007496d8cde 0x25c612486ca92df 0x1faa4b9c185102d 0x18a44bac43511fe))) (q (q (w 0x25e61ca83be92ef 0x1c9a4bdc0690ff1 0x99c30a497d8fe6 0x8ea4bfc59d0b46) (w 0x260630a826104ce 0x7524c1c37d0495 0xdd44c149858052 0x1eaa4c3c3111307)) (q (w 0x25f621a800712fa 0x1b2a4c4c5eb0dad 0x242c189498b86a2 0x263e1fc897e931b) (w 0xc4a4c8c2e50601 0x1b1c348499385de 0x92c4cbc2f9132b 0x167c1fb81c5001e)))) (q (q (q (w 0xc824ccc60d0b3a 0xb94190499b8cda 0x267e0d98592933b 0x34a399c7350e65) (w 0x194c4b4473585e6 0x167c11d85a304c2 0x19ac2c746538392 0x92a4d0c4cd12d3)) (q (w 0xc4c18883ab04c6 0x1a424d1c2ef0672 0x18a438049a585ea 0x1a4428f86ca934f) (w 0x26ae0d9821c9353 0x1b524d6c2f50495 0x1b1434849af8d76 0x26ce1f2889e9363))) (q (q (w 0x15c24dac35907b1 0x1ac21549b7891e 0x1b5a4ddc48f1373 0xac411149bd8bea) (w 0x270631d86d6937f 0x270e35b86971075 0x20d24e2c3e50999 0x1a5435b49c78d32)) (q (w 0x272e34c86b69393 0x167c4e6c5eb0da9 0x14b41b186d8939f 0x1dd412149d18d76) (w 0x1c39387290eeb 0x1ca4393800693a7 0x1ca634a859c8e4f 0xf524eac66f099d)))))) (q (q (q (q (q (w 0xc124ebc28d050a 0x1ac4df49d993aa 0x21bc44f88cd13b7 0x277e1f2842893bb) (w 0x277a4f0c47d0cc1 0x155442a49e380d6 0x11441fe49e58a9e 0x25ae261896a93cf)) (q (w 0x10a24f4c02d03a9 0xf9443f49eb80d6 0x27be3bd87f093db 0x1c3f587f70e49) (w 0xf9444749f18c52 0x27d622486d493e7 0x20ca4fbc29b077d 0x26b419a49f980d6))) (q (q (w 0x1ca24fec20713f7 0xbbc18749ff939a 0x280e29684d29403 0x1a42502c06b0445) (w 0x92c4fe82f506a2 0x7f41254a07840e 0x282e247842a9413 0x27fe29686bb13fd)) (q (w 0x27fe4ff83df1405 0x280e26983e51081 0x16f44ff8a0d8a5a 0x73c50049ff8b7e) (w 0x284622d83fc941f 0x19a41814a138046 0x133c33386d4942b 0x2866332858e942f)))) (q (q (q (w 0x10d250dc7111071 0xdc412547ab8f56 0x287e2f68840943b 0x123c510c3e50849) (w 0x1a241a5898c9447 0x133433386d8931b 0x92c2628996944b 0x265e0e581c5001e)) (q (w 0x1ada513c02d07f9 0x28a62de86a70d26 0x28ae43389bb1145 0xc42516c383077d) (w 0x276c4194a2f8052 0x7742008a2b13b7 0x205451487030e0e 0x28c613183109457))) (q (q (w 0x21124eec9e313b9 0x28ae51487031456 0x70417989950495 0x26544ce8882932b) (w 0x7744518893071e 0x21fa519c1fd0402 0x774510888f12ce 0x28d4510889e946b)) (q (w 0x1a4c4cb4a35891e 0x265c4ca8a34932f 0x1a9c200800f1466 0x80434985bf009a) (w 0x244c441499583fa 0x71c0e58a351126 0x139c5158201132a 0x6a451487070e06))))) (q (q (q (q (w 0x3c409949958802 0x28a638186b6932f 0x77441c8967106d 0x1ada515c8350402) (w 0x28d63498a338e0e 0x28ac4e587031089 0x28ae35385bd146a 0x1b8618786e10d21)) (q (w 0x5c251bc18b1071 0xd4c1a68177015a 0xb3412586c70d22 0x144033823b100a) (w 0x221c4cb88510272 0x5c606782fa815b 0x4e21a6ca231019 0x288e166823b00a2))) (q (q (w 0x27de11d838f13ed 0xbe40078077106e 0x288c12586c70d22 0x7f410085bf0b7a) (w 0xd4c1254a23809a 0x1b7c30785210d22 0x26642cf843d0dce 0x1b9c511834c8dcf)) (q (w 0x7f40268a37015a 0x10042de85bf0402 0x9fc510888e869b 0xd3415a84950dce) (w 0x13ac2738a37015a 0x104c2df804d0802 0x28d40fe82010d26 0x28ac4ca86a70b7a)))) (q (q (q (w 0x259c41a40ad902a 0x2b44e58839106e 0x7743538201146a 0x276c41c40ad8b7a) (w 0xd36056881503ba 0x1b9e03580670ffd 0x16f43538a330699 0x183c2cf434d8d26)) (q (w 0x276e07883269333 0x21cc503899913b9 0x100435b87070e06 0x16fc2de81dd0d4e) (w 0x277627384eb0d26 0x220c37082e312c9 0x228c449838f133a 0x1a9c35b87070e06))) (q (q (w 0xd344ee869303ba 0x16fc40a8995015a 0x1332056c4e70b7a 0x1c84003434d8a56) (w 0x1b8607a85bf8e46 0x2122390c39b13b5 0x23ba056c9ff015a 0x153c41e47238a5a)) (q (w 0x4da056c0ad132b 0x66c1e949dd81ea 0x288e079884e93ff 0x20f2056c0ad1075) (w 0xb941924a2b89e2 0x28d635386b69467 0x10f251cc55510a5 0x265229ec5430a7a))))))) (q (q (q (q (q (q (w 0x2b60568a3b89e2 0x168a4c3c2ef130d 0x19bc2724a3d87f2 0x2906016800e947f) (w 0x4da2a4c54909bd 0x6cc1104a4380d6 0xc0c33486d8948b 0x29160358a44948f)) (q (w 0x1a42524c54f10d5 0x1b6a525c4c105ee 0x29362f586db8d76 0x2c2527c2b11089) (w 0x27a42ce4a5180ea 0x2bc22b84a694a7 0x15544184a55816e 0x2966073832494af))) (q (q (w 0x90a52dc52d0db1 0x18a23b9c7f70ee6 0x14b441d4a5d93de 0x298627c883c94bf) (w 0x20ea056c54f015a 0xd4c3484a6389fe 0xd9c36b435586aa 0x23fc3e44a658bea)) (q (w 0xa3c05048ff886a 0x28761bb8a1c8143 0xe02533c2630701 0x167a534c2450492) (w 0x17ac2cf4a6b88b6 0xc14336859094db 0x29c6209850494df 0x29ce272866b0b65)))) (q (q (q (w 0xf6c1eb82c51439 0x29de06280de94eb 0x1bbc344825b061d 0x124c2154a7984c2) (w 0x90c481876894f7 0x29f638786b69207 0xeba53fc6a70baa 0x1722540c245048e)) (q (w 0x2a0e35385d10b06 0x2a1600580090251 0x2802543c2950761 0x1342517c2ef145e) (w 0x3a544c3e5120a 0x199436a4a8b823e 0x186c2dc4a8d8b1e 0x15fc2da4a8f880e))) (q (q (w 0xbc40ec830e9523 0x13419b4a93848e 0x11dc3194a958096 0x18943138920952f) (w 0x2a6e2c185c49533 0x252419a828d041d 0x79c2dc4a9d8d1e 0x2a8630d85b2953f)) (q (w 0x16ca551c61b0c85 0xb4c47d4aa58cca 0x1b5a553c3d707ba 0x10042e64aa98bda) (w 0x2ab607383369557 0xc4c188834714cd 0x2abe249842c94cf 0xa141ed4ab180d2))))) (q (q (q (q (w 0xddc50e88fb1567 0xf7416888fa956b 0x25414c4ab787ae 0x287455a88fb058a) (w 0xc4214ccab706ee 0xb4c1254ab58d12 0xf5c1ee83a1074a 0x2aee10383329573)) (q (w 0x1c34378853f01bd 0x2afe1d0824a957b 0x2b0600f80210619 0x22ba561c6030ddd) (w 0x1392562c8b10c36 0xa1c49b4ac7880e 0x2b2602185c8926f 0xc4418b82f1126d))) (q (q (w 0x17342f3431787ba 0x19dc346830e9597 0x19dc3468312959b 0x1cce3998006959f) (w 0x160c2e786ad0b91 0x2b4e034842c95a3 0xcca56ac2c71439 0xcda56bc3a51566)) (q (w 0xe9450e4ad98416 0x2b761ee83db15b7 0x217a56fc4070b71 0xd1c1d7485f8ac2) (w 0x1a8c0e9831295c3 0x2b96148833295c7 0xbbc19c828d066d 0x19f4363824b15cf)))) (q (q (q (w 0x2bae249891e95d3 0xce2576c6af1575 0x2b9c5704aef8d5e 0x28c41894ae18672) (w 0x2c004812a9463 0x2bc61c183308257 0xeb4198828f02e9 0x2bd6142833095e7)) (q (w 0x16da57bc4930c8d 0x2bee2038af98afe 0xb7257ec6b90de9 0x268c5704aff84b6) (w 0x2b86177831115ce 0x2c063fc82b31055 0x2c0e40382b31161 0x2c160208045015d))) (q (q (w 0x2c1e0cf88fb07b5 0x2c26006800901bd 0x1fe2585c0490665 0xdcc1254b0d8926) (w 0x15844264b0f86f6 0x2c4e2c185a49623 0xf6a58ac5830b85 0xcc257ac3a515ea)) (q (w 0x2b5455c4b17874e 0xb4c1ee4add95ba 0x1a142d24b1986ee 0xf5a58ec6ed1637) (w 0x1bc218bc379062e 0xf944684b1f9266 0x9413281d89643 0x238623d88e09647)))))) (q (q (q (q (q (w 0x2802050c0450141 0x1aac19c4b258d32 0x264e34c8992964f 0x272a0b8c35302e1) (w 0x4844974b298d56 0x266634d8998925f 0x2c7251ec6a11479 0xdf453c4b1d8d36)) (q (w 0x27f635789fc94f3 0x2ada4c6c6751319 0x1a0454e4ab78336 0x263e350898e953b) (w 0x281a14cc19b0531 0x2b9c4d14a078d5e 0x194e34c86529347 0x1a397c72f000d))) (q (q (w 0x1cac00347258e4a 0x1cae3b88242800f 0x10d2121c7770485 0x1ea421a47718f4e) (w 0x1e9e3d684348eef 0x10d23d4c7af0869 0x1eec25d44358f62 0x1ebe3de84ba8f5b)) (q (w 0x12ea3d8c7bf0975 0x1f642c044bb8f72 0x1eee3ee85808f73 0x16023dec7d70b01) (w 0x1f542c047bf8fb6 0x1d063fa87408b03 0x1e6a3b3c7f50ecd 0x1fd43f4479b8fea)))) (q (q (q (w 0x1cae3fa872a8fab 0x12ea3b8c7f50ee1 0x1fd42c044bb8fea 0x1d7e3fb875e8b03) (w 0x1c923ebc7f70fc1 0x1fdc3bb47258fee 0x1ef63fb87bc8eef 0x1daa3b0c7f30ec1)) (q (w 0x1fcc3ca476b8fe6 0x1e7e3f9879e8f2b 0x1ee23d6c7f30f59 0x1fb43c147b98fe6) (w 0x1e863f687a08f07 0x90a003c7ed000d 0x1fb43d342438fda 0x1d663e887588f4f))) (q (q (w 0x1e8a3cbc7d10f2d 0x1f443db47a38fa2 0x1f163e887c48f6f 0x1cba3e7c7d10f9d) (w 0x1f443d4472f8fa2 0x1d963c887648f53 0x1dba3a8c7910ea1 0x1e4439b476f8f22)) (q (w 0x1d6e3c8875a8e6f 0x28ba3c3c7910f0d 0x1a7c53c47918d32 0x1f664fe83308fa3) (w 0xc12329c5df0ca5 0x6cc53747db8cda 0x6cc49883008fbb 0xba417389d28fc3))))) (q (q (q (q (w 0xc2418181b10fd3 0x28c401081d88fdb 0x1abc2e447f38626 0x1bc23fbc2010feb) (w 0xb824fec61304d6 0xbcc18942e1850e 0xe541de4a2f8392 0x94c224892094df)) (q (w 0x220253cc5910b26 0xad41df4b2b880e 0x2cbe0e38312965b 0xc024fec9fd0dd9) (w 0xb4455f4b318366 0x2afe1ee83d7058a 0xb14599c3a507b5 0xcda59acabf161e))) (q (q (w 0x2c163588127160a 0x173459bc6190e01 0x26da59cc6850d72 0xa4c0574b3b8316) (w 0xa41874293850e 0x2a4e54982f1167b 0xf5c3e882870496 0xf0259fc31707ba)) (q (w 0x12c44be4b418562 0x123c2164b438966 0x2d1e1bc8838968b 0x20ec4fc83e51689) (w 0x2d2e24585709693 0xc3c22f82670c25 0x19f434186ef0de2 0x25364a68302969b)))) (q (q (q (w 0x1bcc37882611265 0x78c0f489d29267 0x2d4630c8642969f 0x2cfe1bc869f167d) (w 0xc44014826703b1 0x1bcc3788689061e 0x6a40ee821c96a7 0x2d561778a010666)) (q (w 0x2a4e1788a930621 0x2d5e16882c50495 0x29e25acc0eb0e4d 0x16d25adc66d05d6) (w 0x2d762bf861b03ce 0x120e241848b0869 0x154c5afc5ef0869 0x2d862a684830c8e))) (q (q (w 0x1bd25b1c6fb0ce1 0x17bc3204b658d12 0x153437f87a916cf 0xe5c3bc856d0aa6) (w 0x2dae075897c96d3 0xdb25b6c6ff0c89 0x200a1b6c72b0f12 0x1ac45aa4b6f96ae)) (q (w 0x2dc62a687aa96ab 0x2dce42c819b1019 0x2dd608380070e8d 0x2dde3d487e50c01) (w 0x1cca5bcc0eb0265 0xc8a5bdc05f00aa 0x1dec39982eb01d6 0x6d40d781e503be)))))))) (q (q (q (q (q (q (q (w 0xc8a5bec2250446 0x2e060758b7f85da 0x2dee5c08b7b16f9 0xcd25aac3a716a9) (w 0xbbc5bec125074e 0x162c3384b838d62 0x2e1e0748132970b 0x13425c4c66f0645)) (q (w 0x14ac5a54b8b9686 0x2e365ab83d29697 0x2db25c7c11d001d 0x2dec5b04b91891e) (w 0x20da5b0c8411722 0x20c434f8b6116aa 0x2d5641e8a3702fe 0x14e25b0c06b0271))) (q (q (w 0x14e628787710f82 0x3a5aacb5516c1 0x79c2db4b7b81ba 0x2a862bf8aa09723) (w 0x8945c9c58d0c8d 0x2e56035848f085a 0x28dc1ac83c11071 0xc825aacb5506f2)) (q (w 0x8545ad4b978cd2 0x13b407383270646 0xf942164b5b8aa6 0x84c5a44b9980d6) (w 0x17ac3204b499082 0x28dc5c188369737 0xf4a5cec17f1062 0x3bc09b4b9f874e)))) (q (q (q (w 0x10044dd4ba180aa 0xaac5b4854d16b6 0x2d7442186ad0542 0x2d6607a8b5896bb) (w 0x12f45cf8b5d106d 0x28dc420883d1062 0x2d5414d817902fe 0xc8a5a4cb611692)) (q (w 0x28dc5b04b5581e2 0x2d265a4837916bb 0x2aa25b4c52d135d 0x22d44568ba38d76) (w 0x2e9e2f68b68974b 0x2ea6395878906d1 0x11c43224bab8686 0x1b745d586d4975b))) (q (q (w 0xa8415585ed0ad6 0x2d8442482fd0562 0x1b625a4cb491082 0x2e544204bab8d7e) (w 0x17b44d74b499692 0x2a2e0938a8a972b 0x2ebe13a82770e01 0x133a59bc6b9166d)) (q (w 0x1f7c3b88bb18962 0x15c422284690bfe 0x1c0430c865e9767 0x4dc01c8220976b) (w 0x1ddc3da4bb780aa 0x2eee2b68b989773 0x17fe3b887df0bfd 0x26825d9c2531765))))) (q (q (q (q (w 0x2eec5d98bbd87ca 0x23ec1ec4bb39692 0x2d6c200842a9777 0x19f435c8baf0ada) (w 0x23ec2a6860b0dde 0x12f438583d90706 0x20ec4fc88451062 0xa6c1098379173a)) (q (w 0x28dc34f817f02f2 0x2e7612985fe96b7 0x2eba5dfc1a90441 0x2e5e13a8273172e) (w 0x8842bf803d0821 0xaf411f824f14f2 0x1ddc3bf879d172e 0x10ac1f1846d0a9a))) (q (q (w 0x1df253cc56d085a 0x2f0e15e8bc18e56 0x1ac5c18a79112d 0x6245ad88a710c2) (w 0x2ecc5a4818b02fe 0x2cde59b865e94f3 0xe5c1904b5b8dde 0x19409c4bb385d6)) (q (w 0x2f1e10d8138978b 0x2f2609b82190649 0x2d825e5c05f0271 0x19b42db4a7994f2) (w 0xaf43c38434979b 0x1b545d782510bf2 0x1aec479854d0aa6 0x2f460c58189179f)))) (q (q (q (w 0x2ebc5e7835d1241 0x15c423488f304a2 0x1aec36a85f90a9a 0x1b725e7cb49178a) (w 0xfac4d046dd84a2 0xd745d54bd38bf2 0x17e42208a8c97ab 0x2d245e88bce951b)) (q (w 0xec2db4a7994f2 0x2f462bf8590979f 0x16ca5ebca1d0619 0xde44244bd988e2) (w 0x1a7c1bc893497b7 0x2f3e01c8bce97bb 0x163a5efc7270f01 0x260c18a4be18afe))) (q (q (w 0x28025f1c8a70d3e 0x16525f2c69f06f2 0x1c025f3c4470896 0xaf4314823f073e) (w 0x1e3c3c387ef175e 0x1e9c21a87a90cca 0x2f9c5ce8bd10b22 0x154c287856b178e)) (q (w 0x29e42b58555178a 0x3ac392478f9692 0xaf409b877f01ea 0x1fbe127821b036a) (w 0x19b45e58b6b1791 0x2edc5f38b9d0b22 0x2a4226808496d7 0x16fc39d8739011e)))))) (q (q (q (q (q (w 0x4dc07a80eb0e4a 0x93c10d81b50fde 0x143c2aa855316d6 0x1e3c5cb856b0ad2) (w 0x1bc2042ca791692 0xde4054c3150d12 0x112c5ce421b8d3e 0x1ce60c58bc6889b)) (q (w 0x1ddc1c487eb134d 0x16445e886651242 0x113439c873b97ce 0x29e45a4850f0aa6) (w 0x21604282a7053a 0x2a2226c44b0b1d 0x1a9445a40a98d3e 0x1e3e2bf8bce8e73))) (q (q (w 0x1b5a3f5c4bd09bd 0xaf23f7c5fb04a2 0x154c3b8877d178a 0x2ebc293852f0ad6) (w 0xef24d3c6bb0fde 0x24843698b6b8712 0x62c2a98bc70e76 0x2ebc293852f134e)) (q (w 0x19c239dc6bb0fde 0x10b22c4c6cf0b12 0x1cec04246cf8922 0x2164208b4914f2) (w 0x277239dc2070675 0x30426747ef80aa 0x1b7612986dc934f 0x89253cc5531241)))) (q (q (q (w 0xefa0dac1b500be 0x85c1924bb78726 0x1ce634f8738978f 0x88a5e4c6b10671) (w 0x1eaa5f4c33b03ba 0x82c19d4beb8aa6 0x2fbe2b58b6097db 0x13b25f8c1250675)) (q (w 0x23ca5f9c33b009a 0x11144d04bf586b2 0x15b421649a18882 0x89435d86d50b1a) (w 0xf44be4bf780d6 0x12c425989a108fe 0x88c2668b990852 0x1c025fcc3e500d6))) (q (q (w 0x23cc5ed4bfb8d86 0x51c1a24bfd86b2 0x1dd418e86b906de 0x4d437787890e9a) (w 0x153430585bf0e4e 0xf641c188fb1702 0xbf416d88490e16 0x1fec0bf818b02f2)) (q (w 0x7940ef88450312 0x1ce44188a01106e 0x88c5fb81a9035e 0x2ff40358bf9044a) (w 0x2d840bf8b5d036a 0x2160428b4917de 0xdbe220844511b5 0x16fe3d487e50bf9))))) (q (q (q (q (w 0x11142df473984b2 0x21604288408e9b 0x1de23f2c35d16d5 0x17125a4c29d054e) (w 0x20f25b5c62d040e 0xe941ea4085810a 0x2fde25884cc97df 0x1bd25fcc3ab0495)) (q (w 0xfa42144bfd8d8e 0x30060f3822097ff 0x1de2601c6c50879 0x66c1ec4c05872e) (w 0x59405942db85b6 0x1b1c37741658172 0x30262aa8860980f 0x92c4c1860b0ddd))) (q (q (w 0x30365e587269817 0x10a25d0cba1170e 0x15343d44c0f87be 0x154c5b84c118aa6) (w 0x2482609cb5916e3 0x19a44b24c1584a2 0x30662788898982f 0x306e29584850ae1)) (q (w 0x287260ec4f11159 0x2adc14c8a75052a 0x12342b842998336 0x307e278883a891b) (w 0x308616982c70495 0x13b2611c491100d 0x309e0738c258802 0x3a614c3e509a5)))) (q (q (q (w 0x1a2c2e44c2b8f22 0x14b444b4c2d89da 0x2dec0918830985f 0x170c148820c96f7) (w 0x2cf41884c318b92 0x30ce35d88e6967b 0x164454882150c85 0x2aee1d68aba986b)) (q (w 0xc5261bc091015d 0x186c61a4c3989ba 0x11d43194c358afe 0x1b3e03386ce9877) (w 0x11fc61ec46d0849 0x2f662028bd8987f 0x31061f185f90b1d 0x310e078838d0645))) (q (q (w 0xc82622c0510469 0x31261c58c4783da 0x2d64625c1ef0649 0x31363bc87750e5e) (w 0x313e23584670b65 0x1092628c077001d 0x7e41994c538802 0x315e12b81ba98ab)) (q (w 0x151a62cc3630dad 0x17f22a3c54b0872 0x40a2a5c72b0fbe 0x22a003c0070e8e) (w 0x316e05a80b7003a 0xc5a62ec0e70661 0x317e38683178d3e 0x1bb2630c7090dd9))))))) (q (q (q (q (q (q (w 0x98416f4c638c06 0x319e58783d698cb 0x31961ee8c650de5 0xdcc5878c211665) (w 0x1abc56c4c699572 0x31ae2f585a095b3 0x163a564c0411591 0x17041074c6d8bd6)) (q (w 0x31a2637c04d0522 0x12543234c698e16 0x187420285b2892b 0x31c606a800e8c3b) (w 0x762639cacf0b45 0x31de1898c759462 0x31e614786af041d 0xc42168c2d107a5))) (q (q (w 0x73c2cf4c7b8d4a 0x175435b4c7d8c0e 0x12b42764c7f8d4e 0x170c05685c49903) (w 0x320e2c1859e815b 0x1ca2642c5db0d6d 0x2b92643c5d10b06 0x4840074ae5852a)) (q (w 0x82c5414c898236 0x1aac5858b269917 0x1c0c6424b0b85de 0x126024820e990b) (w 0x2b2646c1dd0661 0x323e35385d10b06 0x324635385d10d6d 0x1cca649c2570bfd)))) (q (q (q (w 0x321264ac0ed01ee 0x23de34a860311ee 0x164a64bc7610f55 0x326e2bf8c9987ca) (w 0x2ba5c6c19b1719 0x5640bb4c9d804a 0x32860338aae993f 0x5d2651c53f0de5)) (q (w 0x29ea652c331008a 0x69459a4a7b80ce 0x2ec62878bb0966b 0x1a42653c0f909c9) (w 0xc8a654c6950b06 0xbcc5204cab871e 0x4ca656c30d0622 0x32b426f4caf8316))) (q (q (w 0x27064e08700995b 0x5d2658c7071251 0x12942bd4cb3852e 0x126421e4cb58e12) (w 0x32e623e8424996f 0x752517c6a3145d 0x166c26f4cbb84ce 0x32f61728b548b37)) (q (w 0x32fe0ca807b0289 0xc42660c2af077d 0xb943384cc38d32 0x331e1cd8cbc998b) (w 0xefa664c38f11cd 0x13b2665c38d030a 0x180c2cf4ccd8246 0x105620a84ec999f))))) (q (q (q (q (w 0x318a668c8fb07a5 0x5f41de4c638d36 0x335616b866299a7 0x35417984c501a5) (w 0x180c6034cd7821a 0x33661368614980f 0x24a266dc5830b45 0x1a6c56149298e1a)) (q (w 0x33761c783ba9587 0x32aa4dec3651379 0x338607c8cdf85ca 0xad4671c4930c89) (w 0x339e135861499cb 0x196a674c2b10c89 0x1a546424ceb8c5e 0x168c65d859c990b))) (q (q (w 0x8da65dc6790d16 0x17ac3234ced8402 0x33c6384891a99df 0x28a2679c6b10675) (w 0x80419b4a298d26 0x36c352831299eb 0x33e62ea8a2899ef 0x33ee17786a30625)) (q (w 0x1a8c0e480d50625 0x33fe3b581f699fb 0xd5a680c26503a9 0x72467d4d038296) (w 0x341e1b183bc9a0b 0xc3a684c28b0c65 0x2442685c1c905e2 0xb0c11c4911857e)))) (q (q (q (w 0x1abc1994d0d83fa 0x112c28784349a1f 0x269635789a49a23 0x344e1cb83991241) (w 0x167c394826313d1 0x180c48d86ed0d0a 0x9f40f849e98e06 0x1fda68ac5b30b6e)) (q (w 0x111c2124d178b06 0x34662f984870daa 0x28924b9c18b12e5 0x35c39a4d1b8a5a) (w 0xd8c30047358982 0x130c4a54d1d8366 0xd3c0ac4d1f8a76 0x9ac1a3824a9a43))) (q (q (w 0x8c2691c6f10dda 0x8c200ec025003a 0xc0a692c029003e 0x34840b747e98fd2) (w 0x349e1b386d89a43 0x1dc0e182cd0469 0x345e2e98d1680ef 0x404192803d09c9)) (q (w 0x34ae2578ac69a53 0x3152696c25d1a49 0x148c4794d2f874a 0x1a9406e8b2e9a63) (w 0x248e09389229a67 0x34d60e3801f046d 0x2a6a69bc0510475 0x184c3774a9b840e)))))) (q (q (q (q (q (w 0x65c1eb4d398a82 0x17ac1ac86f49a77 0x34fe23d86329a7b 0x1b5a6a0c4490849) (w 0x39c2764d438bfa 0x33460cb8cd09a8b 0x351e35183711a15 0x35262e284770835)) (q (w 0x4546a5c0730289 0x353e6a487f69a9b 0x251a6a8c2f50665 0x9b43094d5386b2) (w 0x52c0694d5588c6 0x2a6e3578a9a8297 0x355e22584430c8d 0x198a6acc52d148d))) (q (q (w 0x33626adc609093e 0x1a9c0564cd988c6 0x2aee3578aba815b 0x32a2603c69b180d) (w 0x1c0c47b4ca98d4e 0x32c634c8cb091ef 0x248a494c69f1251 0x175c68649238d62)) (q (w 0x342e3518d0a9a1b 0x2dea5e9c53117a5 0x19cc5a64b7b818a 0x2d4e34f8b52969b) (w 0x2cd2656c6a51959 0x1a544f44b358e1a 0x347612a8d1c93d3 0x302a59cc67d1671)))) (q (q (q (w 0x240414c0b8d3e 0x2c07240818102 0x19fc2e5408381c2 0xbcc67e40e18b8e) (w 0x171e22189a081cb 0x2a322e5c5db13d1 0x14c41b749a18886 0x27a60d9891286df)) (q (w 0x10d2546c1c117c9 0x267a67ec5250a56 0x1a1c2cd499f8afe 0x2a637886f30152) (w 0xc124bdc06b12f5 0x1aac35b4d5d8372 0x28a62f08a289abf 0x1bca6b0c5850d21))) (q (q (w 0x18644f04d6388b6 0x3596035813493c3 0x11645134d6781f2 0x23dc2ce859f1ad3) (w 0x3b42724d6b8c06 0x357a6b6c407096e 0x3644ac4d6f8bc2 0xcf419f83209ae3)) (q (w 0x9d44cd85b49ae7 0x1cc007499b84ee 0x35de20385b29aeb 0x3e409a4d798afe) (w 0x35f61458c3a9af7 0x35fe305837d0de5 0x8da6c0c66b099d 0x38a6c1c07303fe))))) (q (q (q (q (w 0x163a071c00d0012 0x19ac1f18d858bde 0x3f417683249b0f 0x14c44fa84cc9b13) (w 0x363612781be9b17 0x36c3528c7519ed 0x13cc57d88b698eb 0x8c40ee81fd118a)) (q (w 0x1e44618a1d1222 0x36c0e3830d05e2 0x11840444d8f9a66 0x1092230c4d7005e) (w 0x11f441e8843080e 0x7f414885e30cbe 0xfe41fa8617143a 0x8ec23084df07be))) (q (q (w 0x6841e583cf0462 0xde41bb80790d4a 0x1a3c06d81c7061a 0xf3e27f84f31a66) (w 0x210a1fac91107b5 0x22e2230c83d15f6 0x1c5c2eb84610a9e 0xf34118823b03ba)) (q (w 0xbc41bc81c707ea 0x34cc177812b11f6 0x4ae0e3830d06ee 0x169401785dd19b1) (w 0x5121e6c3f9147a 0xf346c783cf0256 0x2b3c1bc84f309fe 0x1a9403c81c7061a)))) (q (q (q (w 0xffc26f412b81b6 0x13cc08789e4879b 0x3c08489e4879f 0xf3e09584f3079e) (w 0xf2c11881fb1439 0x11860078073028a 0x4ac06d80e50392 0xbcc2304cd9879e)) (q (w 0x4ac06d86a50626 0x65c27989e488c3 0x363e06d83cf028a 0x55c21c851b0799) (w 0xf3635284c10e6a 0x1c5a1ffc3ff0a91 0x32cc32e451b86f2 0x117c229851b0a93))) (q (q (w 0x152438b451b87b6 0x146c26f845b08a2 0x53447d83db07fe 0x3c2608735079a) (w 0x363c0a1822f00e6 0x33642308a1d1222 0xddc1bc8371079e 0x13fc09580db0d4a)) (q (w 0xafc66889e48287 0x50c18681c109e6 0xc44178824b01b6 0x36c0a1830d0382) (w 0x158442b41438d4a 0xbc40e0891119a2 0x36c3528311061a 0xf360a184f3116e))))))))) (q (q (q (q (q (q (q (q (w 0x13cc1e7c561116d 0x512230c14310ae 0xbcc0848cf70452 0x42606d81fb001e) (w 0x124c2f58549118d 0x15fc215859108fa 0x1c5a114c8b7080e 0x8a446280e10c5a)) (q (w 0x8bc1ff84370836 0x33dc461814d0352 0xbcc26080e50e6a 0x1ec039880b001e) (w 0x36c3528051027a 0xf6c27f837909e6 0xdc4488837711f6 0x287423081970212))) (q (q (w 0x4260958143079a 0x65c08488f50289 0x42609580db08c2 0x4ae41881830ff5) (w 0x133c26983e71685 0x19120a1c6d30be6 0x2dda0c1c27304fa 0x8a6320864504a6)) (q (w 0x1b62117c5150f5d 0xe408243cd86ca 0x1c021ffc3230642 0xfb4268446191d6) (w 0x155c2ae89208a37 0x1ebe17383028a93 0x1286250849b0879 0x32ce079817d026d)))) (q (q (q (w 0x234a669c39519a5 0x7ca66cc6210c4a 0xef26c7c72f0eda 0xcda6c8c395030a) (w 0x174c2e24d9391c6 0x92a6cac5830402 0x1b1c19b8d9783f2 0x1d8a6ccc67d0d12)) (q (w 0x7c26cdc1bd0e5e 0x19126cec7750ed6 0x19b42da4d9f891e 0xe644ce4da1864a) (w 0x11646b14da383da 0x1bcc36285449ac7 0x6cc1824da58dde 0x8e401082329b4f))) (q (q (w 0x253e344894e9b53 0x20c2586cb0d1055 0x28240704dab82f6 0x34428e81589b5b) (w 0x1dc43e0853281a3 0x9ac13083d88a3b 0x188423486409b5f 0x36ce1f284d09b63)) (q (w 0x5f46dac0f30265 0x80c20c85c89b6f 0x9dc3144db98d5a 0x36f606c8ae29b77) (w 0x33d26dfc3e112f9 0x7745554cf58d5e 0xb9407c83229557 0x370e0d989d89b83))))) (q (q (q (q (w 0x36526e2c1dd0b99 0x10c20d4dc78d5e 0x372e0d982249b93 0x37362e2804d0b85) (w 0xcda666c4191999 0x79c4ce4dcf8232 0x374e30d8d9e9ba3 0x2a624edc1e713b5)) (q (w 0x4da6eac7010ab6 0x17d44904dd782f6 0x376e0f382229bb3 0x12619980490669) (w 0x3826eec6ff064d 0xac1fe4ddf8802 0xc943378ca69bc3 0x294e529859e9bc7))) (q (q (w 0x25e26f2c6fd0ce1 0x2e246534de782fa 0x13d420d4b8981f2 0x1da412a87729bd3) (w 0x37b617783329bd7 0x16426f7c4e3064d 0x5126f8c25504b2 0xd843bd4df38226)) (q (w 0x19ec1994df586b6 0x26ae0f389aa9bef 0x37e617382e9169d 0x2f360f38bcd12c9) (w 0x8926fdc3e5133d 0x62c1df4dfd8362 0x38063b087749bff 0x380e35e85290da9)))) (q (q (q (w 0x13b2702c1190661 0x381e09289499292 0x38263398683061d 0x3172705c06b0449) (w 0x37bc5e64c5d8706 0x10726f7c1e7071e 0x6cc5e84e0d809a 0x384625784d09c1f)) (q (w 0x79c4b34e1387ca 0x385e1c78c329c2b 0xc2270cc5271531 0x101c5504e1b8352) (w 0x387e0f38a8e9c3b 0x191a710c1a90449 0x11c20e4e23890e 0x389e5ac87749c4b))) (q (q (w 0x1ec2714c52d1851 0x315c2c747b18e66 0x1e7c2084c578b26 0x2ece5d98bc29c57) (w 0x38b6399879907e1 0x25f2717c3e51299 0x14a45fb4e318aae 0x2dd271ac3e51c67)) (q (w 0xa9c1124e3785d2 0x2ee424b4e39835e 0x7a42078af89773 0x10b422385709c77) (w 0x15c5ef4e3d890a 0x2fea5efc2bb00c2 0x7741994e3f8712 0x390e31c89089c83)))))) (q (q (q (q (q (w 0x1b52722c35f0f5d 0x11a45d64e478a62 0x3926035842c975b 0x1c9a725c2790445) (w 0x393e3ba8e4d83ca 0x3882728c2b10775 0x143c36a4e2180d6 0xd7c36b4e538d7a)) (q (w 0x395e4908e558d7e 0x107272cc6230ee9 0xab41dd4e5b99ea 0x190272fc3651cbb) (w 0x341a730c64504a6 0x1f0c29b4d078316 0x398e2ae87c38f4e 0x1f0a732c3e30849))) (q (q (w 0xd46f14e67888e 0xef2734c0f9006e 0x17cc28e4e6b8706 0x1b5422186409cdb) (w 0x11a461e4e6f8be6 0x240e48181f2987b 0x39c61c983890ef1 0x239a739c3a707b5)) (q (w 0x12bc6c54aa5954a 0x39de24981829ceb 0xc9a73cc6c311cd 0x1fcc0a24e7b83ba) (w 0x39fe33285b49cfb 0x3a06395878906d5 0x1232741c5271241 0xa042da448d8a5e)))) (q (q (q (w 0x8541804e8584f2 0x1caa743c3bb133a 0x3a261b587890732 0x2412745c2590c8d) (w 0x396c276490587ca 0x15407b81349cb7 0x3a3e00d82249d1b 0x13325fbc50f17ed)) (q (w 0x19c2748c3eb089a 0x10cc29b45138a26 0x155c2f687c28867 0x3a4e5508aa3081a) (w 0x1b5a74ac6bd0db1 0x9cc0fb4e978bf6 0x37a74cc221044a 0x3a6e5ee8be50052))) (q (q (w 0x88274ec3831211 0x1c345a94e9f807a 0x1f0429b4ea186f2 0x350e35f8d429d47) (w 0x14a43b889210fbe 0x3a9e35f86d69d4b 0x6fc111823d03ed 0x215a0dfce991b1a)) (q (w 0xde45cf83dd0e1a 0x225c58b88609d53 0x26e423484349d57 0x398a756c4e3192a) (w 0x3abe2b58e638d9a 0x2fec758c5ad0ce1 0x3a942a4833d067e 0x1d6c0c982b30552))))) (q (q (q (q (w 0x229c2ae86bb086a 0x3abc139856b095e 0x1dc47528ea29d5f 0xac4153855d1d47) (w 0x9cc2b58eaf0772 0x6c112822101e6 0x111c7568bcb002e 0x133c70984d11762)) (q (w 0x15743bb4eaf895e 0x3e47578e990ed2 0x111c75680170036 0x13445d88e8d099e) (w 0x3ac44844eaf895e 0x2484751833d067e 0x64c15982a90d76 0x10d43b7875b1d32))) (q (q (w 0x884139856b095e 0x398c755855d044a 0xecc11081dd0ad6 0x5c00d8bcb1d5e) (w 0x39c07c80f31d5a 0x111c7468bb11c26 0x359425784cf09a2 0x350e1ae8d428553)) (q (w 0x1c02731c1d3001d 0x24d441b4ead871e 0x8846c682229d5f 0xaa615488329b1b) (w 0x1344272841f0269 0x39d421a4eb1895e 0x3ace2ab855d0d76 0x11c43b485b31d31)))) (q (q (q (w 0x89413989210ee6 0x6dc1844eb58442 0xd9474b41b786c2 0x3ade17587789d2f) (w 0x3a8a75cc7650f75 0x3a8e294892106ba 0x1dca753c35d1d4d 0x1da43ebc7d71a86)) (q (w 0xac4751840d1d32 0x8941108273054e 0x350e22380170036 0x25f61f3840312f9) (w 0x3aee1bc870d07b9 0x103620681e31241 0x3a3a75ec3430ce1 0x82c2e44e8f802e))) (q (q (w 0xe841d2824a9d7f 0x3a62761c3351d83 0x11bc3204ec58ed2 0xd841844ec788ce) (w 0x94c1124ec98356 0x2fe61d68bf89d97 0x18b42e64ecd8fb2 0x3b4629d843c9d9f)) (q (w 0x169e17281ab0b4d 0x169a769c60f0b49 0x24402745a78366 0x10343b58e989dab) (w 0x10f2206c2210eea 0x3b6624c8ed7893e 0x14dc3e084030ee1 0x1ea43df4edb888e))))))) (q (q (q (q (q (q (w 0x100e20184071dbb 0x3b6c3688edf8ce2 0xa843ba4edb888e 0x112c3004ee18556) (w 0x14c429487aa9dc7 0xe1c1c887749dcb 0x10be2178432870f 0x21ea219c1b11225)) (q (w 0x386c58e4be397c6 0x3b9e301891b06b2 0x3ba61f0840912f9 0x3a7a775c1991061) (w 0xcc1104e9f806e 0x3a7e74f84e50072 0x3bb62678e6709a1 0x3bbe2a785570aba))) (q (q (w 0x1c2c44e4ef1895e 0x11243234ef38e12 0x355e6ab87c29deb 0x355a680c0251a01) (w 0x10d26abcbad0a1e 0xeea77ac4831dea 0x12bc7764ef786c2 0x2d9277cc5570aba)) (q (w 0xba43994b658c1e 0x1f7418283ef1a22 0x3bee0d984cf09a2 0x1e2af800709c9) (w 0x3bec1f782e908da 0x6cc25784d1060a 0x16e21f7c1b31d3e 0x3bee0f38dd10dfe)))) (q (q (q (w 0x1ccc4be80070869 0x16e2003c4af05d2 0x24843dc81e31532 0x85c215497d8f56) (w 0x25f277ec7bb0b72 0x1b4476d86710aba 0xc1418181ab06be 0x133c298852d000e)) (q (w 0x1e25784d11762 0x88c150829f092d 0x1643da81e10856 0x7863bb89210812) (w 0x3a7c0d582e70aba 0x11a4019842a853f 0x3b6c0f08eff89ca 0x6ac14f830306be))) (q (q (w 0x14c429680071d3e 0x12bc2688bb1099e 0x9cc2068eb4800f 0x89433682e706ce) (w 0x5c18283090442 0x14c400380010362 0x12bc26784d11762 0xa741588ea4800f)) (q (w 0x39c41dd41e18a62 0x14c428787a903c2 0x3bc4154800683c3 0x1e15484af07de) (w 0x11a423887331df9 0x19c4272897d01fa 0x6ac1af86d11db6 0x2ec4181852d0a62))))) (q (q (q (q (w 0x10cc26784d11226 0x3bc425782e51a52 0x1e00389e9000e 0x1394563841f037d) (w 0x21f20dfc733017e 0x2324446889d17ca 0xfbe3cb8762853f 0x1392206c46d1dfd)) (q (w 0x102402c8d8d0072 0x420687a90ec6 0x1b460228c78881b 0x167263cc6850b39) (w 0x3f45bf4e9f8b9e 0x37961768de516ff 0x1efc6f283e70e65 0x5c1104de5895e))) (q (q (w 0x3a966c487330036 0x3a7a75ac60f03a9 0xbac3384e9f8b06 0x3bf61758ebc9db7) (w 0x51277fc2590bf9 0x1afc76d4f019202 0x20940cf88169db7 0x1c5456e4f039202)) (q (w 0x2b1a783c8451e0b 0x32341104f0981ce 0x3a940f38de4991b 0xcd436881749bcb) (w 0xbbc08883a70662 0xcc2368c8371062 0x1b4440a4ea58242 0x1b4641a8f030426)))) (q (q (q (w 0x3acc3d4840d1bc9 0x15742ab8007095e 0x1b446f2c5310426 0xaa425788ef09a2) (w 0x15842a78839000e 0x1b462a78ef90426 0x1d0a77cc2b10c8d 0x3a8c2af81030fae)) (q (w 0x139414e82a70562 0x6c00b8d43044a 0x134420687230006 0x1b445d884cf0a62) (w 0x12bc10982a9000e 0xd741b2897c8207 0x89403481908abf 0x1b5c15382570782))) (q (q (w 0x19c4201855f03c2 0x1d943b7875b037e 0x15842ae86bb1d66 0xaa4003840d0206) (w 0x14c43918bb109a2 0x84c36884af099e 0x40e1c58778800f 0x12bc2678de509a1)) (q (w 0xda2003cef1000e 0x9e448441bf9be2 0x384c00341e184fa 0xaa62a7883e800f) (w 0xda641c819b0ff5 0x2c1a1c5c2e51a51 0x100e38a82d71632 0x7242ee86a318e5)))))) (q (q (q (q (q (w 0x20fc0cf8830881b 0x714303859e8abf 0xdcc48846d18bba 0x25f60cb88308faf) (w 0x24cc6a386c71a71 0x245c15f87d11222 0x245e34f83791d76 0xf741eb83a11221)) (q (w 0x2c3c4888b3298e7 0x5d2599cc7306e6 0x26e087809b1a42 0x336a487c673121d) (w 0x16bc0f94d298ba6 0xd6c1b087789a73 0x379608d800e9a87 0x20fa785c1870ff5))) (q (q (w 0x6543fd4eeb9dd6 0xd741de4f0d9062 0x1a8c0e48d289e1f 0x3c4604a80ae9a53) (w 0x92a496c1151259 0x3ac2789c2c3059e 0x24bc0074f1581f2 0x3c5e43b8861114e)) (q (w 0x19c278cc19f109d 0x7245004d399a72 0x15fc68a4f1b8d46 0x1f5e3eb8e729a2b) (w 0x1bca739c44709a1 0x34144614f1d84c6 0x3940074f1f90fa 0x1cc03d8079101a)))) (q (q (q (w 0x224c20689f280f7 0x345c461440d87be 0xbdc67a4f21918a 0x187e30f86449e47) (w 0x20ca792c2ef19e9 0x9e40f94f27800e 0x36266c48b7f1e53 0x141a795c3e70851)) (q (w 0x132435984e10ace 0x3cb61008d0e8a0f 0x3cbe4188843074e 0x6fa798cc951d65) (w 0x2aa42bf8c33067a 0x34144228f2f1082 0x20fc41b8f0505de 0x1e2c793855f0d76))) (q (q (w 0x1aec73a855d0f52 0x3a4a0dfc5610aae 0x3c6c5cf88410536 0x2c5c692896e9d27) (w 0xdc450e891103f2 0x24bc4228f2f1d26 0x20dc4188f0505de 0x39d479381bf107e)) (q (w 0x157c25784cf0d76 0x20520dfc5610a0e 0x20d441c81bf1e2a 0x167c1ac8988837f) (w 0x262678c888c92df 0x23e45ee8e9391ca 0x245a78cc1791e06 0x209441789178e1a))))) (q (q (q (q (w 0x22345ee88c89e5f 0x3b0c08d8f169e67 0x317c430889705de 0xc3448781c1038e) (w 0x19cc5978f169e6b 0xbbc75583330236 0x218444b83a503f2 0x3ccc79a8379143a)) (q (w 0x1c78c8f2f1e2a 0x2c5c1ab8d96965f 0x15d44944d9791f6 0x31c6cc8d9710ae) (w 0xbbc5468e9b018a 0x23e474983790992 0x1cfa6cbc1791e06 0x71c0078911018e))) (q (q (w 0xe9c1778ea906f2 0x2234464829f125e 0x245c44b40c790ae 0x23bc14d8d56853f) (w 0x3c1443088d9173e 0x3c5a39fc561122e 0x7e47558d25018a 0x1cfc1b88a1d1222)) (q (w 0x1c063829f122e 0x15840df8b2f1b2e 0x3cbc78a8f270a0e 0x15840df8b2f1b2e) (w 0x3a92063cf270a0e 0x31c41c429f83fe 0x1cfe3eb8c72818f 0x1c340cf8f1510f2)))) (q (q (q (w 0x21ec40d8885109a 0x141c79380c710fa 0x34e2063c1bf0ac2 0xc8c19286fd0732) (w 0xde455a892a837f 0x14411845078d3e 0x1c340cf873e8faf 0x71c4ab8ec28e7f)) (q (w 0xbbc186890f0382 0x21042f68f06910b 0x22141ac86d7107e 0x15844808d4d1a0a) (w 0x3c02442c6bb0a9e 0x704668822b11ea 0x8ae418830d038e 0x152461987bf1db5))) (q (q (w 0x21142f685f51a26 0x9c4418883f0806 0x8ac1ac8a1d0dae 0x39d43d48901095e) (w 0x20dc2ae85570d76 0x8ae2a78561110a 0x1392442c9171091 0x1ccc07e82ed1dbe)) (q (w 0x134441b83e707ca 0x20c47598031125e 0x35406c8531001e 0x12bc35d822b11de) (w 0x2212115c5570ac2 0x8ac2a785611202 0x31e0638f270552 0x43e039810f0289)))))))) (q (q (q (q (q (q (q (w 0x31e41a80c71071 0xf74115c2cb11f5 0x244458348859a76 0x76a47ac37b06e6) (w 0x240611882390bba 0x2802497c0110e65 0xab46ab49579306 0x3acc1f68629099a)) (q (w 0x1ddc39287730fe2 0xf40f987690ede 0xc9c2d8827d05d6 0x12bc27284610646) (w 0x2dfc2ae85570a9e 0x13421f6c007071e 0xf9c6df4ab587ce 0x2e7e12783c0965f))) (q (q (w 0x31ce2578b2f09a1 0x3dc076855d0aae 0x34e668288409a4b 0x1a8c1868acf12dd) (w 0x30cc3138ea292df 0x20ac49f88289a77 0x20546928eb09a9b 0x365e31187009a4b)) (q (w 0x22440e485d312dd 0xf945638d3913e6 0x1e4007496f895e 0x1ec249840c958f) (w 0x1441f2842b1a72 0x25bc07384e3028a 0x12bc35d84d11dd6 0x349479385610a9e)))) (q (q (q (w 0x664579898680f7 0x3c7c59088590d3e 0x44442c440d9a0a 0x10361f28d05081a) (w 0x174c0a28f091121 0x2b3c00785a300f2 0x43c35181c901ca 0x223442789f30332)) (q (w 0x13441ef84af081a 0x15842a784af00f6 0x34ea03dcf271a4a 0x210c380824d07ca) (w 0x24b4792838317f2 0x20c441b800f0222 0x12bc26884470d76 0x1994473410f91de))) (q (q (w 0x43c3e1440d9aee 0x36447784d1088e 0x31c257807b01aa 0x15742ab85610a9e) (w 0x31ca03dcd251e4e 0x404063838f16fe 0x155c2ae807b07da 0x110c216407b818e)) (q (w 0x1aec2948ede818f 0x3c7c4464101895e 0xfb60e48cda821f 0x365203dc07b1069) (w 0x24b63578d17152e 0xeea4b7c57d0b99 0x299473887010c76 0x261e35d83630dae))))) (q (q (q (q (w 0x2bce3808dbb0775 0x31ce38484990af5 0xc2436b82570379 0x1c544a94cdb86c6) (w 0x210a4a9c839074e 0x2c5c0ee8201151e 0x336c4a988451072 0x44403d80070d76)) (q (w 0x254e1f283e70332 0x336e38a8709114d 0x1d942a789530f85 0x15742ab8447086a) (w 0x158441849539c22 0x34e65d783ba9a4b 0x20fc47789531a49 0x155c73349538a9e))) (q (q (w 0x40269dc54f0aba 0x4061f28ee905d2 0x20524a9c953106d 0xf9c08084e51e62) (w 0x12bc35d8e750aae 0x365631186428203 0x1ec70889530201 0x3842080c4af099e)) (q (w 0x20cc47781011a76 0x1a6c63c4101800e 0x23be63185dd0c06 0x31924a9c70b07a9) (w 0x9540de4c65961e 0x19c46d987ba98f3 0x6fc191876f0dfa 0xb9425784e3080e)))) (q (q (q (w 0x1bf62218424837f 0x3f43998b2f086a 0x1c0df84e5156a 0x1ec08084af0716) (w 0x12bc267855d0aae 0x17646a485c8800f 0x3f654b85c480f7 0x20c2080c007108d)) (q (w 0x3dc39741bf8236 0x2ad614a8a968717 0x161434880cd001d 0x28c47618ae09a77) (w 0x71c4ac4d4985de 0x9645d44d999326 0x34be6978a1c9b7f 0x158442c8c9b10b5))) (q (q (w 0x264c0d48d051937 0x1c14538841a9ccf 0x399c2ec8b2901c2 0x326a733c4e10992) (w 0x399c01f82390bb2 0xd1c4c1893715ca 0xecc1978bf914ce 0x28c41888d050d56)) (q (w 0x264c0d4869905de 0x34ea64dc1011b32 0xccc0fc8201131a 0xc440e38c9b1616) (w 0x1aac1778d051326 0x2fe24c6c1010d32 0x210a64dc32f1a5a 0xccc10084af1e12)))))) (q (q (q (q (q (w 0x37c3c88a851936 0x13244c680c51ae2 0x40435582ef09c2 0x326e3878d6e931b) (w 0x20fc64d8c331089 0x326e42488430a9e 0x16140648ae90d21 0x2c9478d80df0382)) (q (w 0x23c464d89830f22 0xcdc1c181ff1a92 0x26347928b2715ce 0x1a6435582ef0992) (w 0x45406f498d8202 0x299a64dc0c50012 0x3152696c3111306 0x330c5188a1d1d82))) (q (q (w 0x315634c86ab05de 0x30ac661c2ef1a5d 0x20e462a80c51936 0x30ae08086ab0992) (w 0x330c76181c11649 0x4043558c2b1072 0x8e24c6c2ef131a 0x11dc12582cf1b92)) (q (w 0x238c3fb8295152e 0xbd434683310bb2 0x20d2592c6ab066e 0x176451a498d931a) (w 0x31560e289989857 0x15ea64dc62d0b89 0x18bc32f4d2f88aa 0x35c63848c629a77)))) (q (q (q (w 0x342c56689990495 0x8dc11d82851306 0x366628081009a17 0x1e46ba4e678552) (w 0x39d6508859e9aeb 0x14041544e938b46 0x3a964f984d09d47 0x1c04754c6190b89)) (q (w 0x35d40e48d0a9d57 0x35d670988409a17 0x365253ec5e114f9 0x188c6c74eb3975e) (w 0x210a76dc70100c2 0x34aa76fc0f91a56 0x399c40a4ee981f2 0x194c509859e9dd7))) (q (q (w 0x1a642c183ed1856 0x18521f6c1c90bbe 0x1a0c135845b14fa 0xc4c18685a30b3e) (w 0x7242ef8699159e 0x167c0158a108ca7 0x186c6bb4a118b46 0x3c06414882b1427)) (q (w 0x210c2038ca7106d 0x15f453e84af1e02 0x1a643298a110cfe 0x13241f681c90bbe) (w 0x1a0c508831287db 0x1c141f646538cfe 0x72432989cb0a0a 0x13842648d750bbe))))) (q (q (q (q (w 0x399c0808699131a 0x2636138824a87db 0xc4418682f11215 0x29f62f98dd89217) (w 0x20d26bac52d1091 0x98c1ee43ed87da 0x1c026ecc19f160e 0x60c6c74e6784fa)) (q (w 0x191c23586429e03 0x3c1e1fe897e88d7 0x342a629c47d18a5 0x10f2072c0e50bba) (w 0x23ea685c53b0a82 0x1bbc1eb8f098c1e 0x3c666d4800e9e2f 0x365269cc3931a71))) (q (q (w 0x2aa44224d95854a 0x2aa635d83ed06c6 0x2aa278fc0570269 0x2d442e24f278e1e) (w 0x404793884896a3 0x2c961008b249e4f 0x31aa793cf271081 0xd8c4a68c5907be)) (q (w 0xb941b1830298d7 0x1ee100807a9e5f 0x177c70d86bb18d5 0x20da635c3ed06c6) (w 0x3cce1f68f319e5e 0x21240808c6b1e4d 0xfb44e8883e98d7 0x2a540074c6b98d6)))) (q (q (q (w 0x31ae63588489e4f 0x20e279ac2850421 0x31ac080883f0e26 0x186c2038a7298d7) (w 0x14c429489209e6f 0x162e2c584d09e73 0xb9425786711226 0x6c2684f3b8d76)) (q (w 0xe64395875d037a 0x31ae2a78c6a9e7b 0x354648883c71aa1 0xcea79fc727070d) (w 0x8044968f41875a 0x244c79e83229e87 0x1ea79ec35f06ce 0xd8c717407b8d56))) (q (q (w 0x35bc34a88391082 0x3d161f68c6b0202 0x4047a3c5011029 0x3d1467088369e93) (w 0x3d1641c83ed1e92 0x1a547a4cb2109a1 0x225a6b7c4af1ade 0x31ac6b78f4b99c2)) (q (w 0xfb40808501105e 0x357a6b7cf45114e 0x21027a2c5df0d2a 0x3d146b788391552) (w 0xcda554cc6b0202 0x3cbc40e4d6f8216 0x207a6ccc3ed1b32 0x4045548d990a02))))))) (q (q (q (q (q (q (w 0x3cec4434d999092 0x3cee1f68aa91e66 0x3e479d8f3d0ded 0x2aa4799888705ca) (w 0xfb46cc8213095e 0x12bc7a28f489553 0x366455488a71e96 0x2aa60808c6b07da)) (q (w 0xfb470989d11185 0x366663581011e8a 0x227444f852d1389 0x3d1455484af1b32) (w 0x22326cccc6b0202 0x177c4e44f2f9e5e 0xfb44e88f2e9e67 0x22726cccd991552))) (q (q (w 0x2aa46cc8f2f8a9e 0x3d1c41f4aa99092 0x3cee6d481da9b33 0x198c57284990c69) (w 0x157c1eb4f3d8cb6 0xc8c1ac83830736 0x20dc17280f90dee 0x2aa463588411e8a)) (q (w 0xfb47758e130202 0x274a391c8490e46 0x3a443e14aa983de 0x2cb60c68b2c98d7) (w 0xc0c18283610379 0x3bae04a824a9d23 0x3d0a700ce010379 0x106c2e64f438d5e)))) (q (q (q (w 0x40e1c281029e8b 0xdec1b988fb07e9 0x92a1c2c197110a 0xcec34682f51936) (w 0x3a021fac6af17f2 0x3d2619e8f4784aa 0xb5c3058ec107a9 0x1c8c382883e9e97)) (q (w 0x20e2080c54f0202 0x121c3e1472399be 0x3d3e1dc86469e9b 0xf5a7a8c8fb07ad) (w 0x67c47a83dd0456 0x23d66f581f28457 0x24ca2d3c1b10b4d 0x37ae1ee83d7050e))) (q (q (w 0x3d4e4628c911185 0x1adc51a86ab1121 0x3d562488ad2946b 0x21f27abc3791069) (w 0x15d45a94f598a9e 0x23ea7adc379167e 0x3aee75d83d70fa2 0xcda5e2c1891789)) (q (w 0x1dac7704f5d818a 0x2cba7afce99044a 0x2d5a7b0c55d0aae 0x66c55f83db06e6) (w 0x2f7441a4f63874e 0x29de53b8ec29ecb 0x354e1848d530fb9 0x2d27a8c19f1ea1))))) (q (q (q (q (w 0x1a4c6b54f6784ca 0x3da60cf884a9ad7 0x1a6c2ce8eb50b45 0x3dae58783d89d6b) (w 0x343a667c69b199d 0x244411c4f6d85ea 0x65c0888af49edf 0x3dce1458a9a9ee3)) (q (w 0x343a07ec0fd0b91 0x8045468f759d82 0x184c37a4f7785de 0x3dee304843c9ef3) (w 0x1bda7bec03f00f9 0x21627bfc91318f2 0x30827c0c8c30e7e 0x182c1254f83980e))) (q (q (w 0x1b1c5b586f31f0b 0x364a7c3c6f10d0a 0xa1432d4d938d5e 0x196631786589f13) (w 0x320a7c4c2911f11 0x61c09c4c838b9e 0x1cbc6a14f8b80ca 0x3e3e3d48e709f1b)) (q (w 0x3e46376868514a5 0x4da7c9c44516ed 0x62c5b0405580aa 0x3e5e17389209f2b) (w 0x3bba7cccf9319d1 0x3d02777c4af0d9a 0xff475a4f41840e 0x26627cec0091f37)))) (q (q (q (w 0x169278ec60f1e3a 0x1645054f9f84c6 0x3e8e1528d429f43 0xe341c88cff070d) (w 0xe360d58300870f 0x88a1c8c6af1e81 0xa5c7a24cff80b2 0x34ca04cc09f0132)) (q (w 0xbbc6de409f85de 0x356e3848d5a9a67 0x30b25b5c6af16d5 0x1ac47034c2d8d5a) (w 0x26e006809a9b7b 0x194a442c1971109 0x1c2c7a546538ce6 0x35ae2ed8d6a9c0f))) (q (q (w 0x266a04cc28f0131 0x146c4499b83da 0x3d063868f5a9b13 0x3c5a7a5c39717f5) (w 0x10ec04d4f178d36 0x100e0cf84028137 0x33e2115c70d0455 0x2a546454cf98d4e)) (q (w 0x321433f8d6a9eb7 0x321623985c28cff 0xcca6b5cf930c89 0x1b1c7c24f9397f2) (w 0x4e27c2c6f10de6 0x3e9e0c38fa580ce 0x3ea633e86890675 0xc127d5c2590c85)))))) (q (q (q (q (q (w 0x62c40a4fad8362 0x1a7c1ba8a929f5f 0xbbc0888e7c9f63 0x68c59f4e7d8332) (w 0x3ece73f88e6967f 0x326a7dac9831215 0x98c5294fb78cfa 0x1482131c5831906)) (q (w 0x1a7c7da4521829e 0x1a7c4c18b1e9f6b 0x34346e48dac963f 0x1bc2686c2490c5a) (w 0x24b26d6c6850cee 0x27e409c492d852a 0x354e0d98d529f73 0xc127ddceef1075))) (q (q (w 0x6e43f44fbd85d2 0x21b27dfc1b70612 0x7da7e0c86909f6 0x1b144fe4fc3806a) (w 0x3f1e27d883e9f8b 0x173c301826319e1 0x3f2e31686609f93 0x3f361ec82c51265)) (q (w 0x3f3e44187dd1199 0x3d7e7af82e70609 0x3b0410382e30675 0xd641bd8b0f0606) (w 0x81c1254fd18d5e 0xef47d183be9fa7 0x3f3a7eace711f47 0x182c307847d1df2)))) (q (q (q (w 0x1a2419b8a070af6 0x36b437885eb0d0e 0x14fc34e86af1946 0xeec14e87e8940f) (w 0xb8c0d883350706 0x281c1ac83030612 0x1abc0bc8ec9107e 0x1fb41c18d96940f)) (q (w 0x1bb41ac83350d72 0x183c4518ca3129e 0x354c126889f1f92 0x2274428853f1d9a) (w 0x1abc41d869d140e 0x21045b28336940f 0x89411181b303ba 0x1abc76688450562))) (q (q (w 0x26340fb4fcf8d3a 0xcdc3b48a8105ea 0x6c40ee87250662 0x217415882250446) (w 0x1fa41c98d969faf 0xc2442286690362 0x3f5c7e783590606 0x3b2441f853f0e12)) (q (w 0x3a627e7c6af0b52 0x138c2144fd78362 0x160c30785a507be 0x1a740d481b3113e) (w 0x3bcc76688a31ebe 0x281c41d8fcf10a2 0x3bbc2d48e8d0a9e 0x3ee409780ed01e6))))) (q (q (q (q (w 0x20cc6b2883501ce 0x25c0ba4a07906e 0x24cc1038fa8812f 0x3f447afc3d90de2) (w 0x183c3ee88589f73 0x2c3c1258ca30bd6 0x3ee41d383a50742 0x14fc34e80e701e6)) (q (w 0x5d23eecd650e1a 0x2c3c1c8868d0132 0x3cc42683a71ebe 0x1a7435784e101ce) (w 0x1f746b2870d0a7e 0x95c12786468133 0x26604c88328fbb 0x3cc42580650ff9))) (q (q (w 0x67c0d281390266 0x3eec154809902f2 0x26640a8837140e 0x211a503c5d91abd) (w 0x4cc27080e7164a 0x12c3fb4f5f946e 0x76a03dc5d900f6 0x3ee61198da904ce)) (q (w 0x8d27afcf5f0131 0xa1c1254fcf9a12 0x3d7e7af883e850f 0x20da7ecc2a51f7d) (w 0x1c145034f5f9ebe 0x3f6e777891d108e 0x353e10086af1a9d 0x19027eec35919a5)))) (q (q (q (w 0x30ec2e24fdf890e 0x225427d88889fc3 0x2647778f5f1fb6 0x3f6e3838a069ebf) (w 0x3b0437782670465 0x33d41988689078a 0x211a7f1cb330402 0x3f6e777891d1fb6)) (q (w 0x22547f2c7071855 0x3bbc48e8f5f1fb6 0xa6c62248958132 0x39c2622c3c10272) (w 0x386c6224f5f855a 0x160c0e58a3c988b 0x20ec29f8f869c37 0x14fc41d4f878d5e))) (q (q (w 0xa547c38a969fb7 0x36b47d485c50fee 0x3f6c10086af0de2 0x6a423b8fce9f0f) (w 0x1a3447183050fee 0x164a7e7c20105c6 0x1cbc00a80170fb6 0x3d0c42088451faa)) (q (w 0x113a3edc0511f9e 0x4c31e863b0a6a 0x1c042a48557002e 0xa9433487c50e5e) (w 0x6a442e83051faa 0xefc14d82350fb6 0x1c247e7833b0706 0xd641b0835b1f0e)))))))))) (q (q (q (q (q (q (w 0x3b407b8051188a 0x1b34099813901ce 0x8046db85671dde 0x12c6a740138d5e) (w 0x13847c38dad0fee 0x348a227ceef1fb6 0xe441c18eab0d0a 0x14d610086af0676)) (q (w 0x15ec070864f1af9 0x13940288401046a 0x2162327c66f026a 0x2ebc14a8fbf1b8e) (w 0xe0c1a383af0776 0x39c07b833b0a6a 0xb8c33481a90c9e 0x113c1ac83030612))) (q (q (w 0x1abc1008fdb1b6e 0x11242a443af9dde 0xbfc6cb85930b22 0x2d7a17fc6690cda) (w 0x1dd46ca855d0aae 0xbfc6ae8c950e4e 0x3dc07681b706b6 0x113c7ec83ba889f)) (q (w 0x1a147f0444f81ee 0x99c13286f50172 0xb3410086af046a 0x211422788408a6b) (w 0xcec7a183830b27 0x1fea327c2010d5e 0x4d40288bf90a6a 0x3f6c19d83910c9e)))) (q (q (q (w 0x14d677786af0402 0x1a347e78ac91a9d 0x164c09a464f8d5e 0x6a414d823500a2) (w 0xe0c1ac83090776 0x80419d8f430a6a 0x14d6270864f0d5e 0x184c25084630161)) (q (w 0xd5c37a814f02d2 0x327411a41698d8e 0x5a412582c1012a 0x3c70d87fb00ee) (w 0x1de08d81210402 0x3c5fc81c319d9 0x20ea0b4c1210236 0x1de0b48fdb00ee))) (q (q (w 0x38430c86451089 0x8d420084210536 0xc2433781a909ca 0x14403b83590606) (w 0x3bbc29a80e7026a 0x1de270864f0402 0x20c229ac92d1b8d 0x61c1d7870900ee)) (q (w 0x20d46db801302f2 0xc1417382fe8027 0x4c41c40778612 0x20ea009c2a90132) (w 0x3bbc00982ff8d3a 0x1acc27085088027 0x14266a18fbe875f 0x142415286230505))))) (q (q (q (q (w 0x1db439e81f5011a 0x191a046c72f0e4e 0x10841dc8b391a7a 0xba427283030802) (w 0x15c046c08d096e 0x1dc0998135002a 0x21042ae81f5889e 0x2fe41268fa7108a)) (q (w 0x84c2d4833b0706 0x3f6c6db85d30bae 0x12de77786af0402 0x113c16687d70269) (w 0x3d12227c38317f2 0x5d404a80910c66 0x1fec0ce844f012e 0x138442288411f4e))) (q (q (w 0x6a434682010d5e 0x175c25b82e3060a 0xed47df444f8ba6 0x15c04684b78726) (w 0x2114420855d00c2 0x4cc0c381350b52 0x175c109844f01ce 0x8042e98fdb1b6e)) (q (w 0x7d2046ceef0132 0x6dc7d38db70b52 0x3b41c541f58aba 0xc0c6ae83b50266) (w 0x4d402b84b68717 0xb8c19d80e70266 0x7d41c18e710716 0x23442e8859036e)))) (q (q (q (w 0x1abc1098eef1fb6 0x174c6db85d70402 0x3d7c1e0408d8132 0x23441a41b7877a) (w 0x4c77783af05fe 0x17bc7ef4013912a 0x24c2046c557086a 0x7d60dc8d5d07d2)) (q (w 0x1ff2009c0131071 0x4cc09c80f300ce 0x8ac59a8b3302f2 0x1dc46342ff8e1a) (w 0x10044f2824d1e42 0x13941c183a71d82 0xc141ac866f07a6 0x354411881a90612))) (q (q (w 0x4d40bc80511666 0x215a03bc4e10266 0x3cc58b838b93ca 0x16a4270807701ce) (w 0x3d6417f82010d5e 0x3f8a03bc5d705fe 0x39c67a8fd10cf6 0xbfe59981790266)) (q (w 0x8ac17f8db51099 0xebe3868b3302f2 0x1443278aad0269 0xbfc3858d510472) (w 0x13847ac82010d5e 0x2640098077075e 0x6dc11e8d428027 0x26639780779faa)))))) (q (q (q (w 0xe42009c013106d 0x4c40a41b78242 0xe5c73488f48027 0xc946bd86f70732) (w 0x3e417289130646 0x2dfc76d8d7a85ff 0x23ac5c48409064e 0x377c5c443af81f2)) (q (w 0x39ec07c84610c32 0xbfc41a444f81f2 0x12de00982130b52 0xb944898bc705fd) (w 0x359c431450981f2 0x16a425b8d7b0a12 0x2e7c18440138026 0x13ec41d44b786c2))) (q (q (w 0x4e00988148a13 0x10f22c9cf1d1f21 0x67465a464f88e6 0x253c32888e28e7b) (w 0x1f5e1f9843c8ca3 0x3b123edc04b0661 0x3dc02a48958e4a 0x1c8e07c872280ab)) (w 0x3a47ac4fb0551 0xf7c4f5492d9592 0xef41c48b489263 0xaad8782)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(9,1139537711398584407),(14,792726454290980997),(36,74357424264358147099312296),(42,391835709717291015),(59,1819516376227160096),(61,75264155684703895750516887),(64,92369178460297),(65,116560313385109),(66,8412530502476195242009),(70,15053052131384805220430),(75,7637807818416556523665),(76,34154552719551230071848964),(77,932333094467477639),(79,959367338091946117),(80,113260906021007),(84,5192923329947630627136762545610900),(86,9187550532977523703905),(99,51132458631176),(104,14161494171),(112,1071984270166769830),(113,116560313360519),(114,9335137994713458876569),(126,74357793388417197140197542),(128,141298586280021),(129,1819489987813892140),(132,8265100717857529208985),(135,67706081564503874487107636),(149,86871083065377),(161,37783101318056913930788870),(165,63475505413779753958277267),(178,62870636590030026458628232),(180,574474000741979680196294533256),(184,100067639189659),(193,62127776063527),(218,454889953395154949),(219,8523220018653901873287),(223,100615448584222),(240,8388993063),(250,6778429445),(269,77380587498735597255950484),(276,307043285955912527111399260236),(277,1139534413736255647),(279,1801487135586017298),(289,220455974060076),(305,4949504701725126823706373920293032),(317,30239925592079),(319,35737819283488),(323,105015844151468),(329,7047444454062500708488),(332,1153027619626934417),(335,855784545857036423),(340,1835095),(360,7121298999746791473297),(365,77380144655278989489987729),(368,8855301951524280041616),(383,3763527634444456624153),(390,103366241058964),(395,9445872482560035258516),(408,104465886920854),(412,1107989974220185750),(422,436895898602676292),(426,9076897086833086128283),(436,88521356869648),(438,4575067281746565644332),(439,68725181653069),(450,9445872482559229943961),(451,30830006760653594594369542),(453,123159664902174),(454,270245118056177705),(456,8523220018653901873302),(471,34155917931751567066988569),(486,563017029805154349),(487,123159664394271),(502,92914571714612),(503,2662693),(506,596757225156310956348273844374),(511,688320656035437137980463185938),(513,8892344059559182409887),(518,508967237945319486),(522,9076766473647597731975),(535,1567320846489067599),(537,30240126869509),(538,224306412503116),(550,454917444675936324),(551,8560329629548071542809),(560,60477300727830),(565,62129655373872),(577,1837530776884428881),(582,563003284902903825),(586,508966138030718993),(592,123709689569425),(603,35737685041184),(605,14351972260597132320786),(643,9445872497404247711892),(644,16711950420),(649,441403896880578610),(653,46734747738117),(654,3542193746401240399948),(656,9224362949183414952095),(666,8855477612801408032937),(668,558497486722416716),(670,139103053717710),(675,138553499295956),(676,391854952915779628),(677,33853944789819433645621292),(687,106113677393950),(704,213861857525859),(708,37782953708079925550268453),(709,454917993894920229),(713,42540427918933106160482620631105831080),(717,604186376475677435718452682900),(720,1062977070777794724),(723,17531453764973553806098438),(735,33853944789827131569438764),(739,55531042119757),(741,76473745654667421699965096),(767,37480832969667857997201452),(782,62129319985231),(783,508963388110798895),(807,119860794851527),(808,5192923329041268353362563037552806),(809,9113736533434378395812),(812,77380144848956864553672879),(831,1139547611097506004),(871,53330877554705),(872,9003096601389706879145),(877,68726725247036),(878,68725651152941),(880,14351814601070975533060),(883,92368640614409),(889,1153060608667254972),(891,4026982453),(894,51132458647620),(912,30239120154649),(913,864738960902365209),(914,216055242866692),(915,218254266122244),(916,9187541525778134745284),(917,213858904293420),(918,3285263),(919,222652312633348),(920,3318039),(921,224851335888900),(922,959366236768223379),(923,3350793),(924,33853944789827131569438781),(925,74357461157846294518423702),(926,9335137992517052784785),(927,9335065917328345866399),(928,3186967),(930,3252503),(932,1153060608666992819),(933,3350807),(934,33853944789827131770781740),(936,3350811),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(946,3350821),(947,3186983),(949,3252519),(951,3350823),(952,213861052039244),(953,216057927548972),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(961,3285297),(963,3350833),(967,56631627014151),(968,1121499673590669445),(970,3252549),(971,3318085),(973,3187015),(975,3252551),(976,3285319),(977,3318087),(979,220458121805900),(980,222657145061452),(981,217709342736460),(982,14647120165776485146642),(983,4027015221),(984,27204004159657834113449988),(987,3318097),(988,218259904036963),(989,224307217989731),(990,216060880781411),(991,222108194734179),(993,4575224926977527496780),(994,3318109),(999,3318111),(1000,1153060604975915181),(1002,3187055),(1003,1031444175731146949),(1004,1040435979809554582),(1005,896320791733649543),(1006,62127776047141),(1008,454900949786730537),(1010,68723839295520),(1012,2213848004917117108228),(1013,9003002018100078477460),(1014,2213848004917117394950),(1015,247720521641435143),(1017,73752887527039391577047177),(1018,8560329705973257527462),(1019,8560329705973257527465),(1071,136350046027863),(1090,9445602263832808644761),(1098,252556090025577527100190015492),(1133,563009333223923780),(1134,59380406591524),(1135,463909248217432086),(1136,131401304367238),(1137,1071984270166614182),(1138,47832447057945),(1139,67077793439806),(1140,17593863946257),(1141,67624126308374),(1142,34088551882774),(1143,77380587593330983257538729),(1144,99516071190662),(1145,8389361724),(1146,16711852119),(1147,1139547611097506012),(1148,9297884160865784561694),(1149,106115691282591),(1150,60480052568134),(1151,192970331111500),(1152,596741507091464576815783280772),(1153,30829748429675369062522886),(1154,55531042136100),(1155,968378385771675798),(1156,8389509182),(1157,9002857884217687482516),(1158,84122639433780),(1159,135802303979668),(1160,106115355779241),(1161,3691421732),(1162,30240126607365),(1163,9335065917328211648672),(1164,7382482995),(1165,9445872508951536042172),(1166,139104663568468),(1167,62129319837744),(1168,3320765255823988736044),(1169,968374537145360519),(1170,1098995419684708499),(1171,117110136283270),(1172,9335178524913699397813),(1173,9445872513898734166197),(1174,74357498236005664011919492),(1175,224859053506566),(1176,108306593292313),(1177,77380587606836832189685934),(1178,1098981675453816980),(1179,105015844151461),(1180,9445872508950931939516),(1181,8781695141206178586793),(1182,855784546259771542),(1183,62129655570512),(1184,9297843613625530097688),(1185,8892375584755768656008),(1186,56631627382820),(1187,1153060607593250925),(1188,9076766467048917483670),(1189,1139531666702352538),(1190,46733808074805),(1191,1153060608667254963),(1192,8560158544446727987336),(1193,9335137974922853712048),(1194,968374537145335958),(1195,9335151480223573590180),(1196,100615582834820),(1197,35738154885152),(1198,508942495712092192),(1199,8389492796),(1200,15905824828),(1201,68725651284021),(1202,35737819299878),(1203,35737819324454),(1204,59380406575172),(1205,74357940935341591244529842),(1206,5570527285),(1207,9076870067983295496291),(1208,138555311210671),(1209,711652310518341665),(1210,201766424133708),(1211,33854018585810625662386222),(1212,35737349390367),(1213,83572547723273),(1214,106113677860894),(1215,623995533130310267332200071364),(1216,76171182140357687318487176),(1217,139100905971886),(1218,810742502202318997),(1219,1819522976518250549),(1220,7121262956101197283358),(1221,138555311210687),(1222,12483657775),(1223,623994323909329235074650570885),(1224,32989040255012),(1225,1121496924677243028),(1226,1753185),(1227,30238717501465),(1228,9335097462319832473764),(1229,56628540219439),(1230,34088551882790),(1231,463926291520200745),(1232,68726255394893),(1233,74357940741665912788271252),(1234,75566866777478066511241399),(1235,50583239319571),(1236,623996137740766995190654582939),(1237,3800484172986658979881),(1238,100617327853740),(1239,8389492828),(1240,76473634987712128990462130),(1241,1026926273861558336),(1242,9445602264932790042685),(1243,62128917282848),(1244,43985163067417),(1245,508960088904769561),(1246,563017031214440493),(1247,508942494772543496),(1248,4612235519708495314993),(1249,1153058410315186260),(1250,55531511914578),(1251,16712114228),(1252,1153058410315186405),(1253,1153058410315186357),(1254,130300517498972),(1255,604184865318429912086009036892),(1256,563003285440045109),(1257,2140029502323630850052),(1258,6174711859),(1259,1153027620096827559),(1260,50583239565348),(1261,3800308532600386084889),(1262,247715573369208839),(1263,55531042029576),(1264,9445818460804647608401),(1265,454910296306556953),(1266,14362591329),(1267,116562259910788),(1268,55529028624425),(1269,38487470710809),(1270,1026919676791791668),(1271,201764276387884),(1272,277332120254906584634660798468),(1273,1026920776303419446),(1274,563017029805252677),(1275,70123933275810516003381280),(1276,11274493961),(1277,9076653868811292082326),(1278,633901773896676373164203933900),(1279,7121298999746992791697),(1280,1098981675453816996),(1281,15301574741),(1282,26391030841369),(1283,9445854496202427916457),(1284,1040433780048076967),(1285,62128917102600),(1286,125352714969173),(1287,9003042535651304448173),(1288,73753035317191154599231637),(1289,62129319985239),(1290,8254881845),(1291,68726725247061),(1292,67627213692996),(1293,141303956250688),(1294,106115557138606),(1295,125352715100269),(1296,55531042111558),(1297,6715326459403781218327),(1298,563000536661000252),(1299,116561924366501),(1300,1139547611433148585),(1301,16711852118),(1302,105007722922016),(1303,1031423831812767891),(1304,1098977826827509908),(1305,30240126844950),(1306,9445854496202494361654),(1307,105559626096665),(1308,116558836539476),(1309,16711852129),(1310,8560320698775009263749),(1311,47833453846550),(1312,108312969494662),(1313,22542136057878),(1314,454892702174330905),(1315,68725651243061),(1316,117659019255848),(1317,75566940623001156706558099),(1318,130300517253180),(1319,131945757810729),(1320,62870046267194771252543621),(1321,604186074354943536044875022504),(1322,594278926303732231058777817224),(1323,1294433),(1324,83016819294246),(1325,563017030140862524),(1326,33854018585804027250196524),(1327,116556621946973),(1328,16711360598),(1329,16711360596),(1330,563017031214342189),(1331,76171329511625752231428244),(1332,138551351550127),(1333,73753035317191154129739940),(1334,9003056068993060470893),(1335,35738154696735),(1336,8523404684932469547160),(1337,495452589698629654),(1338,9445602264933125587089),(1339,4989997707412391031999718294200452),(1340,3579073716051450904620),(1341,62127104794641),(1342,37783101318059662709833774),(1343,1121530463808970977),(1344,105565935476894),(1345,1121523316177813670),(1346,963857191877664901),(1347,1076465326785740958),(1348,6778691620),(1349,118209782145156),(1350,9334921796642577686697),(1351,62129319895078),(1352,60480052568102),(1353,9003038032051945513128),(1354,1107994922022486151),(1355,131957435981998),(1356,4095641104608263618604),(1357,8781695141208258961583),(1358,8486452634044358377606),(1359,495452588557656105),(1360,62129320009798),(1361,62129655570480),(1362,508967237945180222),(1363,9445818439364976574623),(1364,255033179546521786635035754500),(1365,9076870067985173766183),(1366,1819489987612450848),(1367,62126970511368),(1368,62126970707985),(1369,9445602264932722991264),(1370,131957435982015),(1371,1153027620096696465),(1372,9445818439364976763040),(1373,1040432131183337631),(1374,42041906573281625768097754890753949828),(1375,9445602263833748177041),(1376,103366240837765),(1377,9445872513900143747260),(1378,1080990368634101844),(1379,761192459464155270),(1380,9076843046387410083975),(1381,5030646720749273548753976197185702),(1382,124807187701924),(1383,124806717800596),(1384,8892371100950437871782),(1385,43985028849681),(1386,1085473625753428145),(1387,77380329122715877623849120),(1388,1040432131183132807),(1389,869299744128032949),(1390,9445818439364641202336),(1391,60480052453414),(1392,74357940782199410422628500),(1393,1031423832416747653),(1394,1108016912255041711),(1395,1107986125795221654),(1396,9335183005420965167254),(1397,62129319575569),(1398,1040435979809603759),(1399,1040435979809628310),(1400,100616455241791),(1401,906208985126926689974234890300),(1402,9445602261084432236694),(1403,62129655119889),(1404,56631627399206),(1405,56631627538470),(1406,9335151509363249086587),(1407,8855301943827497287845),(1408,8855121781692070961176),(1409,8855391997672062066729),(1410,532369531816794499237045960839),(1411,9445746381770133438623),(1412,116558434312327),(1413,1121500773102297223),(1414,1080947483116970008),(1415,139101174472878),(1416,98966650413108),(1417,9003074084491283169444),(1418,9076870068535266418886),(1419,869295344537821334),(1420,9445818439364506919072),(1421,9261364533069014925476),(1422,77380587570812985120686244),(1423,9445872497403442348204),(1424,1135032458745126981),(1425,125355601207437),(1426,9187518997881305768086),(1427,1121500773102297238),(1428,1153058409375260853),(1429,1035926876180766772),(1430,508960088569397265),(1431,3320796782121629925382),(1432,454896551270432809),(1433,9445872482560169549984),(1434,1139534413736370321),(1435,77380513806358535904559166),(1437,508960090381361177),(1438,1098981675319574661),(1439,633901773084934039686385827993),(1440,508942496047636512),(1441,3136320334185749331972),(1442,62128917086216),(1443,139100905971776),(1445,508960089911697440),(1446,77380587620358628872519861),(1447,31131979875570177766735876),(1448,609136625549358410579149946928),(1449,77380587534779238151790760),(1450,279253416822431769),(1451,106115355779217),(1452,1787959290313760772),(1453,5192923329948073421049376833667134),(1454,105559626162201),(1456,2751725593),(1457,499953440211329074),(1458,76473561133178539126186157),(1459,508967237811044429),(1460,68726725288021),(1461,8892375605650314944687),(1462,62127776194608),(1463,7121280982050014674960),(1464,26575904844),(1465,8412584580857035210768),(1466,25993897505195122300600324),(1467,37480722248671019093557292),(1468,30238717452307),(1469,7933059317931674083358),(1470,9076766464300138512543),(1472,34088551653395),(1473,968380035039142047),(1474,4501460462632102674469),(1475,17594266624019),(1476,391851654649405465),(1477,3136297815087563980804),(1478,7121298999747663880337),(1479,968361341193601156),(1480,463924642386993193),(1481,4169419068205819101221),(1482,68727060865116),(1483,3691388975),(1484,454910296977645593),(1485,130299712094288),(1486,37480832969667857997201457),(1488,1787951594202193945),(1489,68727060865084),(1490,9298185950420471021628),(1491,563012082607071317),(1492,2361457992901419450412),(1493,68725651243067),(1494,7583948848),(1495,8187682863),(1496,745557),(1497,277317913642401565425711497232),(1498,77380144848943668265959486),(1499,35737349513248),(1500,33853465129440271045066768),(1501,77378373745322217581052063),(1502,59380406648917),(1503,90712461066248),(1504,167679415926828),(1505,33852284393686771224117264),(1506,53329065615377),(1508,968378385771700374),(1509,22542136057861),(1510,463909248888660009),(1511,56631425687559),(1512,59380540940324),(1513,68726255427661),(1514,68725651284027),(1515,869294245563105428),(1516,6913015887),(1517,106115557138556),(1518,1139516820879220884),(1519,2271751207637107473953484406128649),(1520,59380540940356),(1521,475422778704764485921533329460),(1522,1139516820879220900),(1523,55531578957860),(1524,609123930057148844314129145864),(1525,217709812596812),(1526,74357461157846294518218887),(1527,9445602263833748308143),(1528,74356870862035935812698271),(1529,609131486839699677072982196359),(1530,12684599388),(1531,6107603012),(1532,105015642783903),(1533,7382483003),(1534,9335151509363249086651),(1535,55530034888709),(1536,463901000940683272),(1537,139105066926284),(1538,1819488887765319724),(1539,9445872508951535780027),(1540,138549069316193),(1541,77380587633869974691815598),(1542,14646899459703970086918),(1543,13221019656),(1544,27179884620),(1545,3579010654109580845060),(1546,27203708975711765798461486),(1547,67624327634982),(1548,1121514517600829504),(1549,53332018831392),(1550,1121521665970045012),(1551,16711868500),(1552,132504104681649),(1553,954842292349993041),(1554,1108003719927218247),(1555,1108003719926571031),(1556,6778749013),(1557,1153058410180960425),(1558,8560329699925943435414),(1559,9297978721614351212598),(1560,609136625549358428175966994566),(1561,68727060881470),(1562,508966138433806377),(1563,53198639737299335484866695),(1564,604181540181999570305777287332),(1565,131957436063918),(1566,647236),(1567,6510207044),(1568,68726255534157),(1569,292764215704543257),(1571,463904850171019311),(1572,463906499438460975),(1573,463901001544548359),(1574,2089231806845254059076751080964100),(1575,56631426162767),(1576,761188611106349190),(1577,14027382852),(1578,9335097462319832473769),(1579,88255311515560969450618884),(1580,563017030878896181),(1581,62871669684270893737582734),(1582,100616454529047),(1583,9335065917328211574932),(1584,76473782561672966145056988),(1585,9445872513900143747292),(1586,5192923328738372644510174840881296),(1587,9445872482560639352992),(1588,1139543209829392544),(1589,2515268884362967553689804870402126),(1590,130298906689604),(1591,131404995559591),(1592,815235655193903236),(1593,9335137992517053178016),(1594,68916630846258663591714948),(1595,73752887527039391577047172),(1596,10773348932546904498180),(1597,959370086871089300),(1598,73753367372096930460377261),(1599,1153058410181042407),(1600,1108003719121911891),(1601,9003096605238333579428),(1602,74357719601440902302277839),(1603,1121526065091354820),(1604,100615985488004),(1605,9187519006128649724039),(1606,7010586989207562256392),(1607,1121527164602982497),(1608,1153058410180960485),(1609,37480832969667857997201445),(1610,1842020078028251140),(1611,161084493905996),(1612,55531914567716),(1613,74357830281905344559308966),(1615,65893467769502251583946894),(1616,62126970576913),(1617,9445872506202488479932),(1618,7010586994713040175239),(1619,391858252256043033),(1620,9224493560170953719986),(1621,35737819299862),(1622,66498779337639292866560134),(1623,53330676228118),(1624,9335178538107838931125),(1625,391848903789715464),(1627,1085491219885859020),(1628,14026326084),(1629,70126147096801536703266948),(1630,279253417023758361),(1631,6235715653377287422097),(1632,292768063391268881),(1633,9076667382909313130665),(1634,549493036112338997),(1635,30240126787609),(1636,549501283858915383),(1637,436884901674221599),(1638,9076838533990616129671),(1639,9335137996365948010660),(1640,7121289985950399848601),(1641,35738154688537),(1642,77380144848956864553558185),(1643,968373436022988947),(1644,131956831281231),(1645,1157557610485874752),(1646,35738154885168),(1647,35737819324438),(1648,391848905400557593),(1649,62129789337617),(1650,62129789476881),(1651,1135039063399170237),(1652,508967236401635369),(1653,77380144848956864486310063),(1655,130299711848496),(1656,9335137994716412084412),(1657,7932955736241568268438),(1658,1040432131183288470),(1659,959366238378950809),(1660,139104932995303),(1661,1031424932129833108),(1662,1837521980522930254),(1663,26391030841351),(1664,98967322140813),(1665,75564874335441879278280851),(1666,1031424932129874068),(1667,4612122903329531928601),(1668,131957436039345),(1669,139103322218702),(1670,596757225156450586629024088233),(1671,1040435979809603750),(1672,224307687694414),(1673,3320765255824324354092),(1674,88859848225856477404135430),(1675,1040457421293019305),(1676,563017031214538822),(1677,563003285440069692),(1678,901253294632539205489865859109),(1679,1139534415481462938),(1680,65893504545896808691417230),(1682,1294423),(1683,563017029805056045),(1684,1040457421158785193),(1685,56630687997974),(1686,73751559406503730701779092),(1687,9445800442560800989344),(1688,14832083004),(1689,1031424932129742981),(1690,8560104494653659848837),(1691,1044931881915940873),(1692,67074571862063),(1693,77380144848943670346776751),(1695,131957435777167),(1696,59928753053766),(1697,1819489987679658030),(1698,1108003719927611415),(1699,1031430430090764457),(1700,9076897063191639670932),(1701,6235720156976914792583),(1702,8855473066865012113432),(1704,77682560577619534850367654),(1705,9445872497398072647721),(1706,131957302001805),(1707,558508482644123696),(1708,563003285440004149),(1709,9335137996365679403184),(1710,55528894382085),(1711,1153058410180968631),(1712,75566940623003356736667826),(1713,1153060606586691772),(1714,2751668246),(1715,47832447131673),(1716,121510263562405),(1717,2515298598551167508531403343396908),(1718,56630687506451),(1719,9076622340864584392851),(1720,9335178533710396661980),(1721,33539064520742),(1722,138544975421525),(1723,60480052543575),(1724,60480052568151),(1725,47832447000584),(1727,9445872508950931742893),(1728,6644531285),(1729,8560113501852780404871),(1730,508962289807368260),(1731,62129185644621),(1732,10847144930335655264275),(1733,563017029335531597),(1734,88255274414892394825711620),(1735,30829305680793252013326340),(1736,53330676514847),(1737,8781695141205171814550),(1738,62129655259183),(1739,67077793103919),(1740,16710893592),(1741,30224768984008543076139012),(1742,17531416839961858464342022),(1743,62129789739056),(1744,495452587550883862),(1745,56628540252207),(1746,633901773675279406685503455420),(1747,55528894382121),(1748,1044931881915957381),(1749,86863633391633),(1750,1153060608063275196),(1751,9445800424966601416864),(1752,7584186447),(1753,6778691666),(1755,47833118138393),(1756,8560329705974398263431),(1757,13503521126143398363185),(1758,968382783818088607),(1759,4021678471983831351342),(1760,391847256133115929),(1761,454914145603985449),(1762,9076870067985174806567),(1764,117661570228361),(1765,454892702644117512),(1766,9076870068535266394247),(1767,9076766458802244731033),(1768,463904850171043881),(1769,62129319977008),(1770,36876037869833034429464607),(1771,139625333820366856),(1772,9445746381770133381279),(1773,463901001410486280),(1774,61026586640406),(1776,116561924366485),(1777,3210048751038498021398),(1778,824246153117745284),(1779,35737349382169),(1780,1121520016099434630),(1781,77380587606836832525320352),(1782,1107989974220185766),(1783,463918594737496105),(1784,55531914371117),(1785,7932820615056929751176),(1786,1842007985816510510),(1787,1108020211259728038),(1788,31131795439656287464644612),(1789,463926292661051433),(1790,238717171281231877),(1791,436884902143983641),(1792,30225285519868054475153412),(1793,68726725238869),(1794,968378385771577497),(1795,76473450488728050480898217),(1796,135802303979684),(1797,26391030824985),(1798,126457663250599),(1799,486445391383273513),(1800,5839167556),(1801,6778708053),(1802,463906499438485545),(1803,563012082741026871),(1804,309518561313305554164793163820),(1805,8560329707623531487365),(1806,62129320009815),(1807,508963388580618281),(1808,90712930852889),(1809,62129655357488),(1810,126457663250575),(1811,17531453733450004876681220),(1812,68726255525973),(1813,14647174208971610841094),(1814,30226244885681618611650564),(1815,55531041947701),(1816,3210084791379046744068),(1817,68725584339012),(1818,68726255476821),(1819,212942009211234776664934236164),(1820,454899299512557576),(1821,463926292795170823),(1822,53331481591816),(1823,7382507579),(1824,1107989974220161063),(1825,563012083143811134),(1826,8389091381),(1827,563017030879060045),(1828,43985028849689),(1829,283753167957860360),(1830,14646962515047495122948),(1831,143617668984422448746939432964),(1832,508942496182009897),(1833,8389492827),(1834,68726724976693),(1835,309517654139239919536151314476),(1836,1783487582295244844),(1837,4990005140191410050392230133416070),(1838,508942496182009901),(1839,563012080190865453),(1840,62129789599789),(1841,1031423831544316038),(1842,55530706542662),(1843,67074370428967),(1844,391843405828792327),(1845,105007723020320),(1846,309519165997571786765207502926),(1847,563017031214809165),(1848,222105711403052),(1849,51132995616845),(1850,604184865318429938479120285828),(1851,62125561405457),(1852,62129319690299),(1854,4949472511957751393746254289903764),(1855,67627347927078),(1856,4575080794195117850668),(1857,309514329703916443748513726508),(1858,56631426015279),(1859,19647332235249081842548777),(1860,37479061875055254760251436),(1861,508950742452011053),(1862,47831507476487),(1863,37936372719621),(1864,88255274473445787856863236),(1865,73753035317191154599231620),(1866,68725651497020),(1867,563017030409134125),(1868,88859811120683203371794438),(1869,76472380379407893694447762),(1870,12818817134),(1871,9003096605238333579460),(1872,76472970819353782246613160),(1873,16711360599),(1874,1026920776303525942),(1875,68726725025851),(1876,9076843046387410321519),(1878,67077591801911),(1879,1098981675319328822),(1880,47834460266518),(1881,67077793480751),(1882,626467786025566774630070681732),(1883,1819484489450373164),(1884,161085299392611),(1885,633901772974109457307273527455),(1886,441397847553171506),(1887,74357498236005667501957255),(1888,106115691372716),(1889,9076667379610442629270),(1891,62129655373895),(1892,35737685041193),(1893,490917101146767368),(1894,1040432130780553366),(1895,74357830277398994273820838),(1896,1139534415615606988),(1897,76473561133181838197891236),(1898,59847953106111429574983815),(1899,1085491219885859022),(1900,132506252427473),(1902,3763586205431351590988),(1903,1035875748755726361),(1904,1783487578738401321),(1905,13429788191944442880044),(1906,1783494178157273166),(1907,77380587593330983257538613),(1908,463918596079673369),(1909,837764099362398351),(1910,4575224925327924543566),(1911,16979255381),(1912,8322211925),(1913,1157564208629153856),(1914,123314603001751481291939888),(1915,292768064196706349),(1916,508966136890007593),(1917,463909248217554985),(1918,441397847553171511),(1919,13429734148748914294845),(1920,279805279438555332391464910852),(1921,869283245211238424),(1922,8892344059559316725920),(1923,5111771407403501709985383521550468),(1924,9335119980315754881183),(1925,79169199546393),(1926,88520953937936),(1927,562985691710447648),(1928,53199193144132843315757192),(1929,132503634845865),(1930,47834460512281),(1931,633901773896608793328585277599),(1932,8560081976655522971782),(1933,1031427681043259561),(1935,1677901831),(1937,1040432130579153043),(1938,1040432131384615062),(1939,9076694401208206639236),(1940,10847144917140509089798),(1941,46733941866501),(1942,1040435979809603753),(1943,123158187925568),(1944,100063947268149),(1945,1153058410315161769),(1946,1035927981732978822),(1947,62129319895062),(1948,37782363340203724858834988),(1949,574473093641755076055350427813),(1950,42540285934638240363081874398340595888),(1951,19647369056666438735020036),(1952,9335079445720085209256),(1955,4575080794195117850661),(1956,4575080795294830805029),(1957,7382458423),(1958,37480869804610860333277262),(1959,4169450593402942365729),(1960,9445746381770938744991),(1961,77380440032886435764535392),(1962,53330877685777),(1963,139101174472756),(1965,75264709109552351511199879),(1966,9076622340864584360083),(1968,391859901456072710),(1969,9445872482560169468049),(1970,1139516820878950452),(1971,62870636653088118829883534),(1972,8301904120267162320926),(1973,77380587377136757714043040),(1974,1040435980078080166),(1975,8560158547195238596744),(1976,9445602261084432228505),(1977,8560329707621518287023),(1978,8523265057399156080806),(1979,9335092938926110187689),(1980,5132068673496845767985539390603436),(1981,1139543212782469326),(1982,684630166153011332),(1983,10773348929249242054660),(1984,626466575771387917061055053854),(1985,77380587593330981445533873),(1986,77380587606848379209351342),(1988,9445818463007429484711),(1989,35736879570961),(1990,19647295310230786880356356),(1991,3320765255824458637356),(1992,42540427918933106160482617329886527656),(1993,9076622340864987152543),(1994,53330676359193),(1995,27203708975707367282163756),(1996,20605326119331164229889256190248321065),(1997,5132024103121443089840328007811204),(1998,5132024103121443089840328007811207),(1999,73753182891143743202107565),(2000,508960088904769543),(2001,14905478154053499658272),(2002,2147688465),(2003,4362280977),(2004,1130507972356915350),(2005,508967235126427693),(2006,29140413915141),(2007,83569393803297),(2008,1139536062601142440),(2009,508967237945114662),(2010,1139510223205376148),(2011,75868987556423631027691686),(2012,71637415128336662732808358),(2013,16980279383),(2014,3557064723),(2015,3726535069854014488582),(2016,1121488672635125800),(2017,10847144912193109417993),(2018,633901773675297423283573186764),(2019,16711852128),(2020,5132053817309347941824291428270248),(2021,77380144830941916288123055),(2022,5192923329947298464133601450786961),(2025,1040433780786299047),(2027,727939572700690847966047551493),(2030,103908211154969),(2034,9335174031760170688681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3962511c0f91445 0x121c32386450bee 0x267259cc7ab1dc2 0x20fa5a4c39903be) (w 0x2dfe0098b5f89fa 0xad615882b50ffd 0x13a5cfc10b1e45 0x13e20b85cd08f6)) (q (w 0x37aa170ca8105c1 0x15844284bc78e1a 0x32760d18c68988b 0x20ea65acec10fb1) (w 0x320a5bfceef16fe 0xb945984ced8d36 0xb940f383249a47 0x353e0cb8c689a7b))) (q (q (w 0x98e30185cf04c5 0x3b3a6bec4851cc9 0x35fc6d68b1f0cfa 0xc3a6dac3791256) (w 0x30e42d24dc78382 0x377e3428ac29873 0x318c47786c50fad 0x1f5c3628c6291df)) (q (w 0x323c643862b09ae 0x14fc6a944d78c06 0x26e2732c8411cb3 0x22045958d7913c2) (w 0x278643f88630bca 0x137a732ce651065 0x2c3a4c2c5a5130a 0x308424c865f0c5e)))) (q (q (q (w 0x308469d4e7b86e6 0x2bea755c373161e 0x2cf40ec4afb83ce 0x3b161bc82ef17ca) (w 0x3b3e2b08f0318e5 0x3e1276dc53f1d41 0x33ac1254f1d961e 0x1a143638c551e26)) (q (w 0xc0a675c5dd0c06 0x1b143788f1386b2 0x197a790c53f0d3a 0x3c8421e8609093e) (w 0x19247dc449f85ae 0x14fc34e86c518c2 0x3c866bc88288c93 0x10f43048f131945))) (q (q (w 0xb9424f82910c92 0x1a7429f8f1d05ae 0x3df4480449f906a 0x3b040fc893d150a) (w 0x91416b873f166a 0x192424f88368c93 0x13f434e853f1e3a 0xa7c007449f89c2)) (q (w 0x33ac477464997f2 0x101c07c8de29203 0x32c0ac4a8583ce 0x1732675c17502e6) (w 0x105e3188209082e 0xc3a6f1c73f10b9 0xde449581c90d12 0x371c3098ca29e27))))) (q (q (q (q (w 0x14fc4fe868906f2 0x13f441449fd8d3a 0x3d0e6bf8b1e9e47 0xff277dc4071df5) (w 0x2c3a7a2ceb5086e 0x6846344f59858e 0xd641718b3098d3 0x3df614e83be9ebf)) (q (w 0x2d4a6a7cd4f106d 0x6144184f8586f2 0x3df61c98f7c9f0f 0x1f5c75584071971) (w 0x98c4c2887107be 0x1a1c362837b06f2 0x1a74631891b0d0a 0xc2c26f42638c06))) (q (q (w 0x872185c69d163a 0x36bc3094cb99f86 0x3ee65a388349b5f 0x343a7e7c5eb0b39) (w 0x105c21e4fd18416 0x79c6d04417801e 0x2a634e80a89b43 0x40a6d0c61b1b41)) (q (w 0x40e1e083bd055a 0x2e327eac2f51719 0x3f661d387d9048e 0x16942d085830bcd) (w 0x8941ef85eb0352 0xacc0348ad30c8e 0x3f6e0bc83da95a7 0x1fec4188111197d)))) (q (q (q (w 0x1c2c66a4cbf906e 0x109400b83f099ab 0x2fe414f4fdf8856 0x5400b8594853f) (w 0x1154228859c9fc3 0x12a27f1c4a708a3 0x196c23a88ef0a86 0xb5c3858cd518d2)) (q (w 0xb0c7e544a98c06 0xe847b645439e86 0x396440d48ef9ede 0x3bcc27e8819104e) (w 0x335676d881e98d3 0x153c1548c6909fa 0xb1c73289e09edb 0xaa429f869d1e3a))) (q (q (w 0x3db4359854f1de6 0x227c72c887a9ccb 0x3bcc1548e6510ce 0x18bc6014e658a9e) (w 0xb1c6ad85770cc2 0xa5465b86609807 0x1b146ad8c0307b2 0x14fc1bc892b058e)) (q (w 0x221c54288a09807 0x39947a18c0310ce 0x3bcc154853f1eda 0x39644134c038a9e) (w 0x223265bc7091032 0x153c462886d1bde 0x20a457d88269edb 0x2e227e5c819103a)))))) (q (q (q (q (q (w 0x21947f3c407071e 0x37bc4214fe990e2 0x13f47e58fe9106e 0x206a601cc031eda) (w 0x17946014cb7996e 0x3b6c4434c038d66 0x3db627e82a89bdf 0x206c7918efb1031)) (q (w 0x219a77dc2a91eda 0x2a1442d426384c6 0x228469e887a9e47 0x261463987d69f97) (w 0x3c8c7e5837b033e 0x158477d80f904c6 0x1a1c36286851946 0x14fc34e860318c2))) (q (q (w 0x3bee15487091806 0x39ee73d87d71309 0x3bec4438f2386f6 0x1b1434287091946) (w 0x1a743018c610d0e 0x3bee154853f1806 0x221c4508a85103d 0x3bec1bc84fd10ce)) (q (w 0x300c30187091946 0x3b5c2bd4efb8552 0xe3c1de817918e6 0x1b143848ca306b2) (w 0x14fc34e860318c2 0x3b9c498881c9daf 0x224443c840709fa 0x300c3848ed710ca)))) (q (q (q (w 0x3b5e77d82a90a7e 0xe3c1de817918e5 0x3fa620389ea9f97 0x3f2c4328891103a) (w 0x13f418583df0fae 0x1a1c3628efb1dae 0x1c246518c6106b2 0x300c30182a90a7e)) (q (w 0xabc6fe4c038d3a 0x1ed43ca849707e2 0x10ac22087770f56 0x31862ae85570852) (w 0x1a1434386c51cf5 0x180c6788d7106f6 0x153c34e8c69103e 0x3c8a634c7090a7e))) (q (q (w 0x33c430187090d3a 0x35c436286870d0a 0x303c7734dfd8a7e 0x37f443d840700d6) (w 0x13f463488331cca 0x303e15487090a7e 0x1a74634cec51071 0x303c29f87091afe)) (q (w 0x24c273dc2a91806 0x207c1858931880e 0x35c413183790d0e 0x13f473d860319e2) (w 0xaa4384853f181e 0x22846fe8e6484c7 0x2fba607c2a904c6 0x3c741638c0f06f2))))) (q (q (q (q (w 0x300c34e82631142 0x98e15487090a7e 0x3964203806b18c1 0x1c2431b854f1dde) (w 0xeec1c48b4e981f 0x38e44f5829b07d2 0x27840358d6d15f2 0x1acc6078b2b10fe)) (q (w 0x13f465b88330e12 0x21fe1ac82a904c6 0x1c244408e591195 0x92c1428f929103) (w 0x158460789e1109a 0x182c33e86890d8e 0x220443f8ca30de2 0x14fc34e8833196e))) (q (q (w 0x98c27e86b30e12 0x1ffa426c2a91806 0x10a46398067033a 0x101c77383df0fae) (w 0x21c440c88631096 0x14fc6b886c50e12 0x21fe0ce897a8fff 0x101c63087d718e6)) (q (w 0x206c41488171dce 0x1c2431b854f1dde 0x35c42b086c50b0e 0x3e7c4c248818a7e) (w 0x24c64988842930b 0x15843ff8881130a 0x33c46b886850d0e 0x1a7427e884d0c06)))) (q (q (q (w 0x98e13182a90a7e 0xaa43ffc4fd1029 0xfa46278e30909b 0x2206220857f1c76) (w 0x35b47f489b91082 0x20cc4268843080e 0x18bc142865e930b 0x32247a18bf91f52)) (q (w 0x10a24f0cd7f1096 0x205c2038c7310fe 0x12644f089311052 0x15841ef83f90fae) (w 0x35c434386c50616 0x13f44c2860319e2 0x1c2429f8c0304c6 0x3da443342638552))) (q (q (w 0x21cc70e886e8617 0x11f45cd859290ff 0xc2c2c9c57b0afa 0x21fc30d85611aee) (w 0x21c443388730e1a 0x1acc13185e70d3a 0x209a43fc2a90a7e 0x24c627e882b1c3a)) (q (w 0x26164518e1d113d 0x38742b08b730af5 0x26e423e88450926 0x14fc20389851262) (w 0x21fc15482631086 0x35dc78185929263 0x13f4415861b0ac2 0x164e29f854f0d3a))))))) (q (q (q (q (q (q (w 0x7a421a892f1d69 0x15746bb85b90afa 0x35b44dc83df0882 0x186c2ab84071fd2) (w 0x164e2c98845125f 0x24be27e892f103d 0x24c442185931146 0xaa435982630bce)) (q (w 0x24bc44f459390fe 0x1c3445088a31c3a 0x98c2f3887f0b26 0x3e122c9c2a90d66) (w 0x5ca43fc2a90a7e 0x1c04185884b0706 0x2c7c30d8561013a 0x27629f843d124e))) (q (q (w 0x2c041c181a507b1 0x186c55187010536 0x2d840bc8dea8617 0x56404e830b06f2) (w 0x1834307884501ae 0x1ae434e887f0152 0x328c2f586c50d8e 0x14fc49484fd06f2)) (q (w 0x27613182a90b26 0x22440738ec10671 0x21fc3078d67026a 0x274438882900d6) (w 0x24a4651867d09fa 0x164c154853f06f2 0x21440ce857a813b 0x11f424988050ac2)))) (q (q (q (w 0x101c27e881f1372 0x27443388a11146 0x276154853f04c6 0x19940ee8af10e01) (w 0x29cc6bb85b901ce 0x186c2038a9f110e 0x1c3443388a11146 0x2761548263013a)) (q (w 0x1ccc3cc8e1d07e1 0xc2e11281e90036 0x164e4398aa110dd 0x1bfc5ce8ef70bfd) (w 0x2f441f18cd90aae 0x23340d9899f1af2 0x13f441348719106 0x21fe36688711c3a))) (q (q (w 0x1104158830b1409 0x1ac7f489b910e2 0x101c2c9887f1ada 0x98c04e8eef0d9a) (w 0x36c73e430b8552 0x3fa444089b890e3 0x2174438882b1ada 0x233457d85611126)) (q (w 0x209a438c4070b26 0x2ddc27e82571c16 0x2a8c6748557088a 0xac430d8e1d0aba) (w 0x1b34203859310e2 0xaa404e82630d3a 0x11143bb430b8616 0xab43b48aa30c8a))))) (q (q (q (q (w 0xe4c1c78d9d03e2 0x199401c88e70712 0x35dc53985b90aae 0x101c439855d0c36) (w 0x7a400d8e2c8b27 0x26e45028225090e 0x101c6b6806b1fd2 0x9640c883c090e3)) (q (w 0x111421a8b770eb6 0x21c4672855719d2 0xac42ae861b1546 0x1b342c98561108a) (w 0xc2c2c3854f1dde 0x276421809d04c6 0x20e20c8c3df1639 0x48419d42638e1a))) (q (q (w 0x153c767849e8617 0x158440b45938a7e 0x3bcc2c9840310e3 0x27427e881f0a9e) (w 0x186c79045938552 0x164c7b688271056 0x12642af857a8b27 0x14fc2a78561093e)) (q (w 0x100c418449f85fa 0x27424f8561106a 0x20e42a78ef30552 0x127e70e88448807) (w 0x3e0444780f914e5 0x233430d84070ac2 0x164c04e854f093e 0x16ca201c8390806)))) (q (q (q (w 0x2ffa271c66509c6 0x3e9c3fd459380c2 0x158429f88310e7a 0x100e42684030552) (w 0x103e07b840f14e5 0x100e201849f1081 0x127e29f89011ae1 0x186c539831f0b71)) (q (w 0x215c1c2870b118e 0x1774254431f8736 0x77458b88568953 0x29cc2dc856101ce) (w 0x101c25488c70c36 0x19946bb44a98a9e 0x231c43fc61b0e02 0xc7c42b83850e16))) (q (q (w 0x101c254888d0ac2 0x2742a7889d104a 0x8ac438431f8806 0x27418f84fd103e) (w 0xc7e384849e8457 0xe3c66f84e311cd 0x17dc55143858c36 0x36743b482ad0eee)) (q (w 0x29cc2dc803903e2 0x186c2ab84070aba 0x239c24fc3930712 0x186c1c28d770cca) (w 0xaa418f8f6d1056 0x100c04e82130456 0x186c1c7840c8457 0x231c44e810f070b)))))) (q (q (q (q (q (w 0x21f4072810901b6 0x100c1158587104a 0x21fa087c54f013a 0x13f4087440d893e) (w 0x12a63868f12893f 0x205a1c2c3851055 0xdf40078561053e 0x341404f8f1b01ae)) (q (w 0x12a440f8385103a 0x14fc18f849f1036 0x27434e822b021e 0x1bfc539410f8806) (w 0x101c07c8dc10457 0x228c6f18892853f 0x121c030842a870b 0x7c43b487770e4a))) (q (q (w 0x16e4332870104f2 0x157420785571aee 0x158414f83850c36 0xc7c10984071ada) (w 0x8ac5c4429f8552 0x1cfc588422b81f2 0x21421c2c4a910f2 0x158406b837d0c92)) (q (w 0x221c682809f1e36 0x101c115838510f6 0xa7c154853f0d3a 0xa7e04e8403021e) (w 0x8f41528d6b1b29 0x3f9c2068844847b 0x100c154831f0426 0x276087829f013a)))) (q (q (q (w 0x11ec0b9410f9086 0x5640ee83830b9a 0xbcc17883250646 0x5ce34182e30d1a) (w 0xa7e2a78b7f021d 0xaa21c2c38f089d 0x359c43344039db6 0x31a46f744038806)) (q (w 0x3db434e8cd50806 0x14fc14f87091afe 0x27e46bd44038552 0xe42206cf6d102a) (w 0x20c21c8c84b1912 0x3d0c24fc2ef1576 0x103441b88151b6e 0x14fc08787090806))) (q (q (w 0x100e1548f6d053e 0x1a1c3098d6309bd 0x86c49486f304ce 0x14fc34e870d06f2) (w 0x3a8441c421b9072 0x12a6154829f0a7e 0x89226fc06b1965 0x7da271c06b149e)) (q (w 0x1ccc3b6808d04fa 0x15740da8a050e5e 0x3b442088450562 0x359c746806b026a) (w 0x100c25488151066 0x6d67b6810f0b52 0x3c0a185c20b0615 0x3db440f89170ac2))))) (q (q (q (q (w 0x6d414f82a90a9e 0x12a61248f428807 0x6946d4804300f9 0x245c16b8f6f1b6a) (w 0x35fc2548a091072 0x14fc08785d70e12 0x4b40da829f0552 0xa7c10d84a98806)) (q (w 0x3624399421b8552 0x18437f808d0ede 0x15741d781351cd2 0x29ec401408d81f2) (w 0x17342008b891126 0x2c7c1ea8383052a 0x1b1c3088a091222 0x1bcc6d68b4d034a))) (q (q (w 0xde448b892913fa 0x14fc087870d1eee 0x17de0da829f0552 0x221c79281211889) (w 0x227c451800f011a 0x86c06b80dd0bee 0x43c2d484030952 0x86e0da8213053e)) (q (w 0x3d0c2a184991a19 0x1c2429f8d7f0bae 0xa7c154810f09c2 0xab43144403836a) (w 0x1dbc66e87730fe2 0xc440f983590ed2 0xf417182eb04fa 0xc9c19184610aba)))) (q (q (q (w 0x1a7407c838f1712 0x84c14f810f0b52 0x12a6426821b036a 0x20c22a1c6af1bd9) (w 0x282441b854317f2 0x3abc2b0837d06ea 0xa7c087869d0952 0x23442244a9836a)) (q (w 0x150a046c5a91082 0x48479245f78402 0x23449388371062 0x100c42684a91b6e) (w 0x6d4109829f021e 0x166c37a408d8436 0xc3418886890d1e 0x2d1c13180a8836b))) (q (q (w 0x234154829f0a7e 0x86e1fc85a48153 0x183430784170495 0x1bcc33e86c70d8a) (w 0x20e42c183791252 0x2a406b80dd04c6 0x234154829f0a7e 0x3e247db40a9821e)) (q (w 0x160c6b885cf0c06 0x20cc5278cdc84c7 0x1c2413144038152 0x43c1ac89830806) (w 0xaa414f853f011a 0xa7c29f869d036a 0x20da0dac08d0552 0x20cc42684df093e)))))))) (q (q (q (q (q (q (q (w 0xa7c4c181b5021e 0x74c10d42638152 0x158417783908437 0x6dc40b439190ca) (w 0x292c5f6800e836f 0x212c36383ab1912 0x158435782ef0496 0x160c34e88650722)) (q (w 0x6da1c8c10f011a 0x1c9405d800f0ac2 0x16a41388fc30ed2 0x16645a840bb903a) (w 0x92c36386f50bd6 0x18c02c81dd0176 0x1abc1778225043a 0x1a74415881d0562))) (q (q (w 0x14fc678810f0b06 0x73c0e983910352 0xe44271829f011a 0xc340d481cf03a6) (w 0x14fc0da826319e2 0xaa4054829f09fa 0xbbc19b40bb811a 0x249c41b820b0d5e)) (q (w 0x20cc035813501ce 0xa7c05d840d109a 0xa2c11a40bb821e 0x28241258ac911c6) (w 0x1a0c17982f1001e 0x174c1c28814836b 0x13f468281b7906e 0x2ec14f82a90152)))) (q (q (q (w 0x1a42131c10f011a 0x167c37281b70d5e 0x174c62a81c9036a 0xebc42241b58b06) (w 0x84c2d48815071e 0x13540da8f1b106e 0x34a470d831f04c6 0xa7c27e85d30d3a)) (q (w 0x43c04682a90176 0x2a6423808d8152 0xaea05dca4910d9 0x13ec054410f9782) (w 0x8920dbc2a9036b 0xac45a28ef90b1a 0x6343fd4263891e 0xa7e1ac83c08517))) (q (q (w 0x2b8a18fc1b31931 0x18ac58a439181ba 0x57c0b08132875f 0x5864b684ce82bf) (w 0x872201c70309ad 0x77c727440d802a 0x127e22485fc882f 0x18ac2758a950835)) (q (w 0x12a62e285c9066e 0x17142e1804d0419 0x2a9c56a8b0689ab 0xa3455944d79632) (w 0x32c1a4815289bf 0x23441d416382c6 0x20f22ccceef09c7 0x1a6c309459b9dde))))) (q (q (q (q (w 0x2264046889a8c93 0x4dc613842a9037 0x1841728e36909b 0x4cc09c83030066) (w 0x138e271883c90cb 0x138c43cc4ef1075 0x2c3c0b1893c89c7 0x32c72d41638786)) (q (w 0x248c309824702a6 0x1bcc703867b0d36 0x58e35881630de2 0xbc007812717e5) (w 0x1bc434d83fb03ae 0xd3c1a483530112 0x1b1421c8153048e 0x92a0a9c4c30d62))) (q (q (w 0x4e20ebcec10e76 0x278c43a43498dce 0x1a6c48e882d119e 0x20641f28ab086a7) (w 0xd243fc882b104e 0x1004305835309c6 0xdec37986f10d36 0x33c276841d03ae)) (q (w 0x54c00680cb02a2 0x69404181630102 0x10e421d8179033e 0x1ac468f853b1256) (w 0x13dc27a84c30d8a 0x1bca0b1c70d09de 0x1cee305835386f6 0x33c276841d03ae)))) (q (q (q (w 0x54c00680cb02a2 0x10e421d84ab0102 0x24ac04184c30d62 0x13dc68f8b350d8a) (w 0x2ccc29d857b09de 0x2d5c7b540cb8e1a 0x194467940cf812a 0x33c25580a111c2)) (q (w 0x5d42768047083a 0x10ec0a783a7024a 0x32c26186b10872 0x14ec386857b1a3e) (w 0x19cc6fb40a182c6 0x286050883c8197 0x211a067c067100d 0x28477781518a12))) (q (q (w 0xf5a050c0a10b32 0x2f941bc81cf1d82 0x58e48883d482a7 0x2af20dac1b51075) (w 0xccc198867d018a 0xf547c182df13ae 0xde438681cf1d82 0x2f745f2802905de)) (q (w 0x13bc41e4029966a 0x6d60da883b03af 0x2a3474d811f1d85 0x55a328c6b105de) (w 0x47c19a80d30742 0xe8635882f7098a 0x178c09c82671a6d 0x15d4379860f1c0e)))))) (q (q (q (q (q (w 0x1c34599817909ea 0xcd476183c3078a 0x1c3459986b119ea 0xf0c49e8b0e90eb) (w 0x21ec2ba86f090f7 0x2ccc43a86890cf6 0xcac0b148758e1a 0xd5c488416385ea)) (q (w 0x144098432b87aa 0xcbc1abc2670462 0x1bbc1958ec1078a 0x1cfc0aa8b3302f2) (w 0x1c340b180e70142 0x70c00e826e90f7 0x70e371801d801e 0xcbc0e183570de5))) (q (q (w 0x1b1c48883d51d82 0x1c34599817910f6 0xd5a0e1c12701ce 0x743868b3302f2) (w 0xcac76083c5065e 0x2ccc0b181c30cea 0x1cfc38683a102aa 0x21d409380e70142)) (q (w 0x19c1818800803b 0x1f411c41318262 0xf945f041559b52 0xccc171813082c7) (w 0xd641e18b0f03f2 0x20c43a80e7003a 0x2ccc59a81790ca2 0x1ac40da84c90e1a)))) (q (q (q (w 0x4c623b865e803b 0x3bbc41e801d1029 0x166c0da401d836a 0x100430c8aca8387) (w 0xcbe27a88468657 0x27b21abc01d1e81 0x20cc42084d31b86 0x148c00e81b506ae)) (q (w 0x3a846a9883486af 0x2104386801d06ae 0x13442f589688743 0xf944a683590de6) (w 0xe84431886f0787 0xd5c75081b50e1a 0x36ac3fd4357803a 0x17321d0cd4d0266))) (q (q (w 0xe821e2c5831fa6 0x32ec27680e7024a 0xc241ef81a9005e 0x179c7c885eb129a) (w 0xdcc1bd8089078a 0x11cc0408deb06b2 0x15ec23e849b08ea 0x13d4358870d18e6)) (q (w 0x1a6c01484c90106 0x10dc0da801d06ae 0x2c3448f402f8386 0x33c2040c82b1602) (w 0x20a404086031d56 0x15dc1a4870d1032 0x2b4a040c1a502f2 0x20643fc882b161a))))) (q (q (q (q (w 0x6940408fc90692 0x70c27a802f02f2 0x741ab869b0052 0x25340d48190805f) (w 0x183437983590612 0x284386802f087a 0xa441a81b506ae 0xbe00e83570d36)) (q (w 0xd5c34d80291069 0x2d5c3fd4029803a 0xcec5ba82f502f6 0x4d411181dd0072) (w 0x20614d83190272 0x202041c39d1b2d 0xc0c1ac83d900d6 0x6c4267866f0966))) (q (q (w 0x39c6b2408193b2 0x183c589885a8113 0xc645ba8ec1179e 0x2cba0c8c3a70d36) (w 0x644077843d08ca 0x269c1ef866b0962 0x6a40d884d3099e 0x2240408d6513b2)) (q (w 0x1ac4050870d1066 0xbc2a085230386 0x6d4777801d06ae 0x6941a440298052) (w 0x7440a802902f2 0x22f457b8808803b 0x158442940299dde 0x2b5a040c8a9005f)))) (q (q (q (w 0x17ac4a786ed0cfa 0x32c14d80810052 0x3dc41d284df07b6 0x2ccc59a84f718ca) (w 0x740d1870d193a 0x2b4a014c01d09fa 0x2abc1f288b90d36 0x22f4404849300d2)) (q (w 0x32742808eef10d6 0x68c3868b33166a 0x54c59f40a1803a 0x740d1870d1666) (w 0x2dfc57588ae82a7 0x22c44348b03100e 0x28445441919dde 0x2ccc59a81530322))) (q (q (w 0xa429f8c9d0e1a 0x13dc2b3801d0346 0xd941e0401d803a 0xd742a44029854e) (w 0xdec47d40a186ca 0x1b1c1b98d0282a7 0x91c12482de8323 0xe361b3838c86af)) (q (w 0xe860e98acf1479 0x133c01980171685 0xce099813909a6 0x131417b811f01a5) (w 0x222c777888881a7 0x1946003889a8aef 0x124c56946c79036 0x1dec3f386008e7f))))))) (q (q (q (q (q (q (w 0x122e2458b668c03 0x364a400c5d10b45 0x91410387d9052a 0x21d61b18d9090c7) (w 0x4a243dc3630775 0xb3c5fc487d818a 0x8c4c048819b52 0x8dc6c18ac69107)) (q (w 0x22aa467cb9f0402 0xc02470ceef011a 0x371c760490186c6 0x24765e482ef1986) (w 0xc7e18f866b1b65 0x33b248fc5db1391 0x111c37e49238c06 0x17b431f8fde8dfb))) (q (q (w 0x24be225851c9253 0x109247fc8ff0ac9 0x1692498cc4f080a 0x11b4490493d8c1a) (w 0x7bc20585b892db 0x261625984ce9303 0x29ca0acc15902dd 0x5be30d8c3318ba)) (q (w 0x236a4cfcbc1056d 0x281246dc3e10be6 0x17ac4d749a783ce 0x275e1cd8b549393) (w 0x1aec1c789c119b9 0x27862ab85329383 0x251e29189470b1d 0x1ac409283a70675)))) (q (q (q (w 0x236e29888da93c7 0x17242e182910c65 0x27e633384e493db 0x104c348851f0879) (w 0xbbc57149fd8b06 0x1cd426083549413 0x292606d8c7a8983 0x1332183c9d5060d)) (q (w 0x104c1d74905920a 0x2756388891e875f 0x18142ce4a738d56 0x2ace158887a951b) (w 0x3b0a55dc2450c65 0x1ac60049ad935a 0x15c01c8136957b 0x2b2e035884c958f))) (q (q (w 0xf0248ec6b11239 0x277256ac25904a6 0xd7c20b49dd80ae 0x2bae22083f095af) (w 0x2002578c4811e99 0x339a400c6950b06 0x93c1844af986f2 0x6046604afb84a2)) (q (w 0x14b41b785708303 0x2c0e1588de69603 0x13ac4318a971b25 0x2c4e698857a9623) (w 0x5be2dc81dd02dd 0x2c5653e85330da9 0x220a58bc15d11fd 0x72c2cf85a308b6))))) (q (q (q (q (w 0x2c66030842c9107 0x2c761cb83991751 0x2df258fc48f0c81 0xaac3234b2b8d56) (w 0x2cd634a8c909667 0x3e0a1aac3551351 0xeba163c2c7161e 0x181474f43af8d5a)) (q (w 0x49435884ec9353 0x18402b8726967f 0x2c761c78b1c968f 0x312a552c61b1549) (w 0x1c2c1634b4d979e 0x1a3c19684ec858f 0x2d464758eac969f 0xd32168c2d10fb1))) (q (q (w 0x173c1d7434d87c2 0x2d9e2088428875f 0x109421680370821 0x160c2e98db896fb) (w 0x542a98b4296ff 0x2e760c5895a9737 0x1ac417b811f066d 0x2f462ee865c9783)) (q (w 0x1c022cac2550b29 0x9441df4bdd9d0a 0x23a60c488e897cb 0x2fb635083f90fd5) (w 0x31525f9c2950c65 0xff25ffc5830ba6 0x36ca22ec02708ba 0xf942f6896992d2)))) (q (q (q (w 0xd1c12e82869803 0x176469a8992850f 0xe32601c1c70402 0x4e21c6c9bd0cd2) (w 0x7747544c0f922a 0x88c30c8dc4984f 0x4d2622c2b119d2 0x49467a46e78dce)) (q (w 0x3a40778f3e9897 0x160c0e78e92989f 0xa5419d4c558d46 0x317635782071536) (w 0x2bba630c3471269 0x1a8c0648c61019a 0x24d40628aee8193 0x324348834b06a2))) (q (q (w 0x1a8c17785830d5e 0xc5406b8c548193 0x92c0e7859f04d6 0x1a8c1778583040e) (w 0x3d72066c0c90016 0x315635780cd05de 0x73c2cf826b0629 0x2b94125426b8d46)) (q (w 0x3342e28c5504d6 0xbbc2c186af0192 0x74c5088ae28193 0x2c0449040cd8d46) (w 0x73c508826a98ab 0x318635182ef0b06 0x1abc1058a950fe9 0x32400782ef0b06)))))) (q (q (q (q (q (w 0x3361778583019a 0x10f2632c6a318f9 0x1a4425f87d7151a 0x106c025833b06a2) (w 0x92c35182ef0b82 0x3342c18b6b18ca 0x398a25fc62b0d5e 0x28f400745c18416)) (q (w 0x170610585c1151b 0x160c06484bf0b92 0x2a3225fc6af019a 0x1712546c00f03a6) (w 0x33406485830b82 0x317454b45c18d5e 0x2a3410587f50096 0x33406482ef0b06))) (q (q (w 0x3362e084bf0b82 0x12fe2c180c91519 0x170635784191d7d 0x10f41ba862b0c29) (w 0x29041fb83150b3e 0x1a8c2c1800f0056 0x1fd473185a28feb 0x81c630824b12d6)) (q (w 0xbbc35785c90b86 0x170425f80c90d46 0x18523fac583019a 0x1a441038c9b0dca) (w 0x10f44b584c30496 0x167c50883f7062a 0x318400781d30b46 0x32435182ef0d5e)))) (q (q (q (w 0x104c2c185c1097e 0x2112064c0cd0fea 0x1b2a066c0c90b9e 0x12fe21c83510c1a) (w 0x24f2372c4c31361 0x1a8c0e9843d07ee 0x24f65e0800e8feb 0x160c35786e50fea)) (q (w 0x3242de86a305de 0x150a4d8c4130832 0x1a422a1c0c90b7a 0x160c35784bf09ce) (w 0x2a362a186a305de 0x1a8c0e983f70b49 0x13144c5869098bb 0x1abc5468c5d001e))) (q (q (w 0x106435182ef0b06 0x150e2a189b10872 0x2cf40158ce70b49 0x2f0479381d315c6) (w 0x1a8c17785830d5e 0x150c06485bd0b9e 0xe9c09445439362 0x1abc6878a95066e)) (q (w 0x12d4272498b85de 0x1e4c3cc8771192a 0x6c57584870902 0xac44f58e0b1372) (w 0x3b040628a3089cb 0x22644c58d0f066e 0xbbc357882109ca 0xcda4d8c8a90802))))) (q (q (q (q (w 0x21a44d88d3312b2 0x1a8c17786af0b0e 0x150c06485bd0ba6 0x34cc6b78f269363) (w 0x1c41e4a8d85de 0x208a630c84718bb 0x31a6003886b1c16 0x150c06485d118c1)) (q (w 0x27ac41149b19362 0x1c46b4c7b90d6 0x150c4d888b1117a 0x150e06485d10b9e) (w 0x2fe419d804b1bc9 0x26c617781d3039e 0x262c4928adb1a1d 0x139440a498b85de))) (q (q (w 0x20cc26484010b0e 0x16f454680cd0a86 0x139606485d30d5e 0x9f40fb80390269) (w 0x1e4c2f587670c86 0x6a400d8aeb0b4a 0xf7c5028e0b1372 0x208c63d82b100d6)) (q (w 0x161c18c84e510d6 0x10042e985830b52 0x1abc54685430992 0x33435180c90b7a) (w 0x400d8e9889cb 0x1dc43b4879307e2 0x26c42d247938eee 0x394c2ac85eb10a2)))) (q (q (q (w 0x26e424384810f26 0x229c03589eb07be 0x2294433881b1136 0x262c06684e5103e) (w 0x160c2d485870632 0x10042e985d10d46 0x1abc06485bd151a 0x10f2272c5430992)) (q (w 0x2fb410d851908be 0x26c40ab45198d46 0x147c1f984bf0b4a 0x1cd42608cf313fa) (w 0x1a4428c800f023e 0x106420984bd124e 0x1abc2de854309ca 0x32435182ef0b06))) (q (q (w 0x12fe08f84ec82af 0x130635784bd02ae 0xc54371845f19cd 0x1a8c5f681d30436) (w 0x1abc09384ec8437 0x86e06e821a89cb 0x139410d84c1001d 0x160c35784bd0d22)) (q (w 0x3242e786a305de 0x2b941e2421b82ae 0x28c41b88a1d078b 0x1a8c17786af126a) (w 0xf1412544c182ae 0xbbc4928a310696 0x1a8c52580d702ae 0x18ca272c5830d5e))))))))) (q (q (q (q (q (q (q (q (w 0x211a28cc6cb0876 0xc2a28fc0c90ba2 0x26fc45e430b8d5e 0xac4321454390d6) (w 0x3b0450e8a0e8ab3 0x242445345bd8d46 0xe0c30c88a50d8e 0x1cd648488488d8f)) (q (w 0x8f43b581f70a85 0x21ac45e8b3900d6 0x1c043608735011a 0x119442389091c7e) (w 0xa542de86c717e6 0x16a42c383190706 0x186401885cf0ba6 0x160c357820b0b9a))) (q (q (w 0x3242e8821b02ae 0x8f60be883083ef 0x82c17781f70665 0xc2c43841f78d5e) (w 0x23441789090706 0x17440fb882d1046 0x173430c821b0192 0x160c17781570416)) (q (w 0x45456c41f78d5e 0x7de17781f70437 0x7dc00780dd1411 0x2b942de41f789ca) (w 0x82c2e682ef1fa2 0xc2e0ab85830d5e 0x1abc5778ae70b79 0x28741bb83c489cb)))) (q (q (q (w 0x3140078b3d06e2 0x1abc260830b09ca 0xc2e0ab86a305de 0x3c1b8c12715b1) (w 0x130630c8e9c878b 0x20f4262835501a5 0x160c00382ef0d5e 0x86c00740d38d46)) (q (w 0x31a210dc2ef1a66 0x2b8c0d4800f024e 0xac435182ef0626 0x86c06485d3019a) (w 0x281440a435581a6 0xeec1c18cf303ba 0x1a8c177831506b2 0x2fcc19d44e58562))) (q (q (w 0x77402785438b9a 0x89410e800f00a2 0x160c35781a903a6 0x55c06485cf05de) (w 0x13c2728c60809f 0x1744069821b06aa 0x13e06682b10192 0x324069c5d31065)) (q (w 0x13e0fb883b009e 0x7742e684c10675 0x1abc45a8821140a 0x2ec45bb43558562) (w 0x190c1dd82570286 0x173419d86190706 0xe40ee8481090e 0x4d45028e0b188a))))) (q (q (q (q (w 0xac417786af00d6 0x50e1778355102a 0x20ca10dc0d50435 0x55c2c185870286) (w 0x3242e980cd03ee 0x212a066c04f0436 0x4cc435817d024a 0x39c4348819000e)) (q (w 0x50c04488148287 0x174c027821b019a 0x20e2027c1f70192 0x2b82027c04f0616) (w 0x1abc69989590436 0x211a066c30b0d46 0x13e06485d1009e 0x255a0a1c45d0b49))) (q (q (w 0x260c187421b840e 0x1fd410d85cd0c62 0x1b94093800f03a6 0x1a8c17785830d5e) (w 0x208a10dc04f02ae 0x20ea1aac8211dde 0x7dc10d84c18b36 0x47c260421b809e)) (q (w 0x86e02781f70436 0x13b2272cc5d1075 0x147c10d84e5098a 0x1696357815703ee) (w 0x1fd4007820b0a85 0x147c10d84e50dca 0x3242e7815703ee 0x160c17786a3009e)))) (q (q (q (w 0x3b4a2a1c5a50d5e 0x2262363c6a3039e 0x1b0477688b10ab2 0x15cc37a45598e02) (w 0x108c09c45738dde 0x212c268864102fa 0x21a443988671032 0x17ac3078bf90ab2)) (q (w 0xcec4c183830ae6 0xbbc30c85bb0c62 0x1a1c2b384650d9a 0x150c35784ed095a) (w 0x13c10d80cd09ca 0x1a8c2e781f70616 0x147c06485d302ae 0x260c59e800e8437))) (q (q (w 0x86c2e682070416 0xbbc351804f02ae 0x142c2d286af0b06 0x3242e881f7019a) (w 0x3264b88a96809f 0x18ec238850f12ed 0x112c1dd870104ee 0xd8c47986bb18b2)) (q (w 0x55e17a8936819b 0x1b5436c833d1b7d 0xde43868eba83ef 0xa24675421b833e) (w 0xd4a144c35705be 0x35a449142df8c22 0x25d2185c6031d3e 0x23cc36b8af30896)))))) (q (q (q (q (q (w 0x1aec36c850f0d76 0xc9219dc90908e2 0x27ba1a9c3231e52 0x1b5a1abcdbb172e) (w 0x147e1b283bb04a6 0x1bf44d784451a81 0x156607c83268a87 0x2722b9c6931fc9)) (q (w 0x1a94492409d8b52 0x16ee0ce80968b4b 0x6421d0c0dd0741 0x1ac45f841918746) (w 0x16f61d285bc8747 0x3f622e6c69f1e25 0x1c5426b45d38222 0x18461f2890489af))) (q (q (w 0x12a239ac6a31871 0x10ec0b944a98d5e 0x1cfe109873e82e7 0x13523c9cec11e59) (w 0x197632e85c5050a 0x19c23fac35912c1 0x72473a48199dba 0x212e2c186a31a52)) (q (w 0xd9c4af82571321 0x1f0435d8b1490e3 0x1c444e549058ee2 0x1af428786d8924b) (w 0x1845ac8cae8d7b 0x14940c587ab0272 0x2de439949578a56 0x258609c806100ae)))) (q (q (q (w 0x22624b8cec10665 0xc8a328c8a50ca2 0xc32452c33f067a 0x2c6c561497581b2) (w 0x262e34d870b0c06 0x74c0e489e70cb9 0x3a7c64185830d5a 0x4d232ec6a30b9e)) (q (w 0x23445749b180be 0x1ac444849bf9dde 0x1b46368824a93cf 0x1b424f7c3630781) (w 0x2122368c68d05ea 0x16e204ec83b013a 0x10a24fec2790502 0x2812504c42b15d6))) (q (q (w 0x106c4f64a0f83ba 0x12a610084a8951b 0x3dbc23b8b111b91 0x1a3417a88e30fee) (w 0x2478344778402 0x160c4f68c31086e 0x2bce7648b7695b7 0xbbc06c80d51e4d)) (q (w 0x12c42598b2e962b 0x25525bcc4d3099e 0x115c045495585de 0x2fc66078f8c97db) (w 0x36ec24186fd0ae1 0x1ddc3d187f10822 0x7cc3b4876d0ede 0xdb46b98e3f0aa6))))) (q (q (q (q (w 0x2fc4128854d0a9e 0x9fc5cb8caf01ea 0x62c5ce838f1702 0x14bc36a44838b52) (w 0x154c1ab892114fa 0x120c35d890906ba 0xe3c2a68b970b52 0x2e740c5827f04a2)) (q (w 0x112c5a143579086 0x120e1f284d31b66 0x1dbe29485311771 0x10d4689874b07fd) (w 0x1d2e33784b10966 0x185a3f8c20111dd 0x257a136c26d08c6 0x391a231c5fb1be2))) (q (q (w 0x5ec5d046178bf2 0xf8c4d0842c91df 0x268651f832287c7 0x33a251fc66d1721) (w 0x2e462478c8f0c32 0x380a4b0c9610869 0x2fc63f384350bfa 0x7da56acad512bd)) (q (w 0x1a8464141f78d76 0x1b4633d86d09873 0x88c2b680a7092d 0x104401d803d026e) (w 0x1eac3b8879f0f66 0x2e6471a89eb08ce 0x1ece5e983e500d6 0x27225e8c60717a1)))) (q (q (q (w 0x1dec5f84c458a46 0x2cce2fa8b3298c3 0x29f21a6c6670699 0x10046404c698a9a) (w 0x4ca63dca211b66 0x84263ec0f102fa 0x3d478f42118082 0x375a648cb791903)) (q (w 0x3d3c36b4c9580ce 0x267a64ec4870be6 0x267e320864504a6 0x3892659c0f91bb9) (w 0x26c2534cb788f2 0x1bc05b80af08ae 0x2fb405b44578122 0xb1612282c50526))) (q (q (w 0x1a7c1638a931841 0x2d4a549c2d706f2 0x287441a4b539236 0x30866a3883497db) (w 0x1c024fac44713e9 0x305e1c781e7182e 0x163a115c4070455 0x3ac62643e987d2)) (q (w 0x330627080849977 0x319259cc7271671 0xd12632c5830b9e 0xd1636182eb072e) (w 0x2de2661c9f51241 0x14d46874cd58aa6 0xbbc67b45358402 0x31c66388c7699b3))))))) (q (q (q (q (q (q (w 0xde61bc8a9307b9 0x8845a480651785 0x348c4d58d7304b2 0x1960f381b31c1e) (w 0x3ac07a85a71225 0x267469e83970b4f 0xe6462349ab83ce 0x31de6078b58988f)) (q (w 0x2eaa141cb970505 0x9e47a34bab86be 0x337e1928323114a 0x23b419282791551) (w 0x3ce42674aa985ca 0x2b7656e883499cb 0xcc2675cf051069 0x1792676c041007e))) (q (q (w 0x1796330865f0c0a 0x134c4fa84b10b7d 0x276412c81b3099e 0x198635d8a170db2) (w 0xc2250bcc0b1069 0x302e1b3895f04ae 0x205a0e6c1cd12e9 0x155442c4cf78aaa)) (q (w 0x26fe4df88ba9a07 0x20f2682c8e1116d 0x166441e4d0d8026 0x34a62978e189a47) (w 0xe7e3b9878d073d 0x18ca3c6c4fb0e39 0xfcc30a4d318e22 0x160c34a88010b3e)))) (q (q (q (w 0x272a1f9c1d50ba2 0xc2c47b4d358e0e 0x167c0e98a5291ef 0x10dc4bf861507fa) (w 0x170c12282090836 0x8262c184d50b8a 0x23da425c5d11095 0x100e20188f78d2a)) (q (w 0x2ab269bc35b0f5d 0x12a2556cf7d1a86 0x160c2e88b6b0da2 0x82c3ed8c8a8da3) (w 0x20d417189008fb7 0x3d6a5b5c1a9009e 0xe0c6834d3d8d4e 0x34f400781bf066a))) (q (q (w 0x167c016887516d6 0x1a54353864b0e52 0x20d42e88583015a 0x212440a8b35009e) (w 0x21aa0dfc54f14c2 0x1c7459a47299722 0x6fe0df83b30ace 0x292a03dc07b1649)) (q (w 0x160c34a86a70a32 0x13c1f98247048a 0x21ae30a8a5287e7 0x17442c18d3f0159) (w 0x129e23a84a69497 0x2b42538a4b0165 0x129e2b385d10b06 0x80468b8b1100f5))))) (q (q (q (q (w 0x2c42525c5d10b06 0x25cc5164b1198de 0x13a415a8ecd0fb2 0xb7415acca9094e) (w 0x9c2cf89990dbe 0xecc34a8a410046 0x159c28285c1166a 0x292c0278f9b0016)) (q (w 0x9e2c185d1037e 0x34040108aff0569 0x321c400860f0dbe 0x10dc7cd8b4f004e) (w 0x2c442e489ed040e 0x159c3538b350a0a 0xecc2e88583015a 0x9e0278a4b037e))) (q (q (w 0x20ac5258f9510e5 0x3d12013c837004e 0x218c4cc863303a2 0x155442a81111d9a) (w 0x13e441d8a4b1dde 0x160c056804f004e 0x9e41b81bf0ba2 0x4c45e8a4b0e51)) (q (w 0x13fc278804f037e 0x6fc2018837004e 0x13146544027906e 0x160c2e08a4105ee) (w 0x9c41c41bf8ba2 0x74641b8a73004f 0x322c4c783f3001d 0x160c6988a97086e)))) (q (q (q (w 0xad659a87070ba2 0xa5454187db0835 0x13c415a82070c62 0xb760d48304856b) (w 0x21ac171845b1002 0x1a9c1228ae514a6 0x20d459a87070d2a 0x17442c180ad009e)) (q (w 0x4b42b3850487e7 0x22c455888068807 0x98425384d110d2 0x1a442cf8023095a) (w 0x2d3c0df8f0708ba 0x91c1ef85190806 0x10dc2e4886b12fe 0xad41f98d31152e))) (q (q (w 0x2b402786950d4e 0x1c1c0e885d10b06 0x6fe0138837166a 0xfce2e884770a69) (w 0x100e27c8b2b19ed 0x100c263800b1e0d 0x21ac12385190d22 0x2b9469884370876)) (q (w 0xfcc15a804f0d4e 0x2cd43838583015a 0x2a32201c6950ba2 0x99c0ea84370012) (w 0x1a9c643880112fe 0x11de2e885830d2a 0xcb41948c9f13c9 0x2a5c21d847b0b92)))))) (q (q (q (q (q (w 0xfdc43582451a62 0x2b402786950d4e 0x2cd438385d10b06 0xfde17a82f707e6) (w 0x256421b88630c65 0x141423b83f71e0e 0xfcc15a8567009e 0x2cd43838583015a)) (q (w 0xad620186950ba2 0xad45888b4f0b91 0x9c1f981bf0806 0x160c35380ad03a2) (w 0x20fa013c8370ba2 0x74659a81bf8e26 0x20e415ac2b11c15 0xfde1b1830887e7))) (q (q (w 0x2052201c8351146 0x6a4424840307e6 0xfce02784f91002 0x21241f983f710cd) (w 0x13c0d4883503a2 0x3e9c40543f39002 0x22744128fe30166 0x3dcc54d829709ea)) (q (w 0x1b1426189a50496 0x13e42c1860d087a 0x8468081d10d2a 0x13c643826703aa) (w 0xfcc20985d11002 0x20947c5880a852f 0x2cc27a886d113a 0x2bfc4f68c3b08f6)))) (q (q (q (w 0xa5c2e485c3040e 0x340413381d50042 0x160c3538c871002 0x174427c81d1009e) (w 0x100450785c8840f 0x2094158806b0852 0x13d443688c7113a 0xf7c2e885830d4e)) (q (w 0x9c0e884f9040e 0x4c38e4207906e 0x19a462c4267916e 0x5d4708802e852f) (w 0xcb41948b350af2 0x91c26386cb0d22 0xf7c1fe886b0016 0x11dc21b843b08f2))) (q (q (w 0x13c34a84fb1bd2 0x17442e2820b0b86 0xbe41f85830d4e 0x1fec4198ab11089) (w 0x8c2cf82610166 0x11ec4358f07005a 0x1a9c4f6843708ea 0xf7c2e885830d2a)) (q (w 0x13ec027847708ba 0x294c22d886a8167 0x11dc0598a97048a 0x13c2e885830d2a) (w 0x2cc38e8f528167 0x1a542c385a9005e 0x20dc013820703a2 0x25341ef8476805f))))) (q (q (q (q (w 0x22dc1b184fb1152 0x13c41a802f1136 0x212441b820703a2 0x3bbc45b402f804e) (w 0x343428084ff1076 0x9c0278207005e 0x1a5453f402f906e 0x9e013802f107e)) (q (w 0x20dc01386d11495 0x1fdc55a85c4804f 0x176435386770196 0x13ac03d402f8402) (w 0xccc198868d0fee 0x1ee2ec82010d4e 0x1c7430985450de9 0x36a46a882871502))) (q (q (w 0x13c427a8dbd1516 0x10dc6af82010d4e 0x33d43428bf30876 0xa5454b87f70d1a) (w 0x1764013802f00f6 0x4c6cf88bc8167 0x3de2065c71d04ce 0x3ed418784d904b6)) (q (w 0xa6c282871d0196 0x22e42b088588197 0x40444d41d19932 0x96c5fc81d08203) (w 0x15f441d830f0352 0x354414380cb09f6 0x1a3405986a70402 0x10dc54b87f70d0a)))) (q (q (q (w 0x1ec30c829517e6 0x1764013802f1abe 0x1ec1c1887a83a3 0x357c38288490536) (w 0x81e41a85d9005e 0x74410381011131 0x354414380cb09f6 0x18646af82010d4e)) (q (w 0x1a343428bf3086e 0x1ec14a8a970fee 0x2cc2ec8027005e 0x9941e480b48167) (w 0xd1c48540cb9502 0x314065824b03b6 0xfc03e800f0236 0x2cc6d482330472))) (q (q (w 0x11ec61d8d5f0402 0x1fdc3468cf517e6 0xbc03d8295152e 0x2942059c5d9004e) (w 0x8e400782e1004a 0x4ec09e81150fe2 0x2cc4678b9f0222 0x11ec3fb868d19ea)) (q (w 0xa545f98a971876 0x2ce03d85d90402 0x8e401280b105c1 0x4ec09e8f270fe2) (w 0x8044678b9f0222 0x81c686871c822b 0x17640178d5f1aa2 0x1e3209dc6a70402)))))))) (q (q (q (q (q (q (w 0x40444d88990026 0x31449a81018276 0x17646af8d510252 0x1ec14386a70402) (w 0x28c40804129805e 0x5a45fc8f27003e 0x8046a881290236 0x11cc23c81151abe)) (q (w 0x1ec02584eb0836 0x40635385d9005e 0x1e4c62d8579034d 0x554007811b0196) (w 0x4540808da90466 0x1ec6af82010d4e 0x106c23c8473086e 0x12c2ec802f09d6))) (q (q (w 0x2cc49d8d9311c6 0xbe41b85d90402 0x20ca059cc1100ed 0xd943bd402f805e) (w 0x40614b83028197 0x210441e8e131075 0x45601384fb09ea 0x4a644f831f1131)) (q (w 0x210209dc3a515d9 0x13e440a4155863e 0x55452288ac82d3 0xe9c41a833103ba) (w 0x5a452b84f11706 0x69e0138837005e 0x74603582631131 0x2e620edc0851069)))) (q (q (q (w 0xbc0b48845091e 0x81c7ca889e840f 0x69c0b4802f004e 0x81c0e888ac840f) (w 0x211401381a709e2 0x30620d3c169005e 0x20d460e81b3056a 0x9c0b488451982)) (q (w 0xf41c341d1805e 0x26ec1df82230356 0x21640c582b1056a 0x76c035831f113e) (w 0x138442285a903a2 0x20dc0d3812502d2 0x28720e8c02f004e 0x4ee17787910276))) (q (q (w 0x13c4681831f1471 0x20d4013802f024a 0x69c54581d10276 0x6dc41d402f906e) (w 0xbc4ca413b9dde 0x45608a883e805f 0x314793402f805e 0x1934143893b126a)) (q (w 0x31679285f705de 0x219a0d3c1551075 0x19ec25441d18252 0x175441b8a070cee) (w 0x265408a4207805e 0x99e18f883284c7 0x5e41338b6110dd 0x20546ac83591572))))) (q (q (q (q (w 0x99c4b181d084cf 0x9c27c883b0a5a 0x20dc5948835022a 0xbc34b82070baa) (w 0xc7c45a41d184c6 0x1a4c0e888d110ee 0x2ca441a80270d2e 0x81c01785d5106e)) (q (w 0x81e563889483a3 0x31fa131c7a91559 0x286c0e8c02f03a2 0x104c0704267805e) (w 0x193478c42958c56 0xbc2ea80ad0b82 0x20dc5e081d1022a 0x20544e881da815b))) (q (q (w 0x99c4198115004e 0xbbc60183c4804f 0xa5e41b82011782 0x2b6625868d0159) (w 0x45414b89d11069 0x298441e802704ce 0x4547ca8266804f 0x299a14bc8151066)) (q (w 0x8e401f800f01ae 0x17dc792883b018a 0x20d434c82ef1806 0x1c4438185d50d4e) (w 0x20dc100802f03a2 0x1ec440800e807f 0x2c9442a811b0242 0x20dc100802f0baa)))) (q (q (q (w 0x13c4056885280f7 0x80401f887500f6 0x9c1338837022a 0xfc5318296807f) (w 0x1c0c4244027804e 0x9e013802f03a2 0x9e013854f0229 0x2482017c0e706a5)) (q (w 0x1754492403f86de 0x10dc7ce407b8d4e 0x160c54b86331862 0xbcc06b8314815b) (w 0x7f415f8232818b 0x746325859e822b 0x17642c188831095 0x299472b42678d6a))) (q (q (w 0x5a44ca8d98852f 0xb8627a883e856b 0x109a194c2e51d0d 0xd9c56b432d8822) (w 0x1a9c31880ac868f 0x2b62e880270632 0x2aea1b7ca6b1001 0xe1e34a8a530b96)) (q (w 0x3ab21e2c3e510d1 0xacc11243c98d76 0x2c412f808a87e7 0x323c41f40b1816e) (w 0xad46b3802684bf 0x1b2c12484d487ef 0xbcc21c8ca90192 0x2b6c2c1800f1e0e)))))) (q (q (q (q (q (w 0x1a9c01383190d32 0x100e36088fe8193 0x186441c8ead004d 0x20d434c8a7e884f) (w 0x11de15a812d0a0a 0xdbe2e8858306dd 0x11ee44c8eef1135 0x99c35d84270411)) (q (w 0x11dc59a87051092 0x9c18c86a70a0a 0x20d434c82b5025a 0x274a104c2e10ba2) (w 0x3df45c087ef1796 0x20f2213c38f0fca 0xb8410488411c26 0x129e1fb88a888ef))) (q (q (w 0x10d43b289bd0375 0x1aec3368c410b22 0x19b42f683e90bda 0xe3c2ae85570646) (w 0x29fc38288b11092 0x129c43485d91396 0x22ac45488ad01f2 0x82417084771132)) (q (w 0x1a6415a80270d4e 0x13d444d4209906a 0x3f1c10443e9913a 0x167c673830c8413) (w 0x3240e98a1106de 0x32656d84e70832 0x1a6461583f71065 0x20d4104883f0e26)))) (q (q (q (w 0x82641f84f5107a 0xc6435380c90a09 0x1a6415a812d004e 0x160c03d82090ace) (w 0x20d459a87070ba2 0x153453e86408193 0x1c047a583990aa6 0x212445e86bb091e)) (q (w 0x1c1c30c80c909e2 0x84c0428b35191e 0x1ec10482b5004e 0x2112064c833106a) (w 0x20d403d8209174e 0x20ec42085731092 0x1ec2b98c2b04ce 0x32451588350d32))) (q (q (w 0x1ec2a7820880f7 0x326248881080f7 0x154c0c58957136d 0x7240e88c8e84cf) (w 0x272c10486990b06 0x7462ec86a7106a 0x82403d8a371485 0x20cc01382b501f2)) (q (w 0xf24424436f907a 0x8246478619004e 0xf2447b88448793 0x13840428b9109e2) (w 0x82441a82b506de 0x216419807b1072 0xdbe4208d751851 0x28a41b78a3b1075))))) (q (q (q (w 0x214353820903a2 0x20ec1338844810b 0x824042899509e2 0x1ec41c8027056a) (w 0x2163108a7c80f7 0xbea0e8c90312c9 0xbf4686400b8016 0x82615a812d00f6)) (q (w 0xbf40b8868f1295 0x5c6013831900f6 0x1bd43838bff06fd 0x10f430686ed070e) (w 0x1ec17e868902e2 0x323c2e885830d26 0x1ae4756883882e3 0x27b42b984e71952))) (q (w 0x1b9421e860d070e 0xbf401386a702e2 0x1a4c647861900f6 0x5c610485d10b06) (w 0x62c09980f516f1 0x15cc41c85531076 0xad40b88523004e 0x133c20909e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(5,837769598330101893),(9,1139537711398584407),(14,139103321989303),(19,16711999542),(20,562985690569449504),(23,88861619117782906542817286),(25,3394583758416938008601),(31,309512213788597724866498904108),(36,74357424264358147099312296),(39,127008962437301),(42,391835709717291015),(50,277329702366310821784260517913),(59,1819516376227160096),(61,16711999540),(64,117661972545620),(65,67077792981023),(66,37783101327077308130345006),(68,10133774361),(70,139102516093015),(75,7637807818416556523665),(76,34154552719551230071848964),(77,932333094467477639),(78,558512881160347732),(79,959367338091946117),(80,4612077873380773568558),(84,139104865656919),(86,42041886280972734444650170122310680744),(88,62871669612198455084646532),(89,4169401051608017969184),(93,123159664984104),(98,9002970478057132163219),(99,51132458631176),(100,1080943082923106385),(101,15089999637986056552494),(102,563006032876912693),(103,954842291477094409),(104,14161494171),(105,128108608659496),(112,1071984270166769830),(113,116560313360519),(114,9335137994713458876569),(126,74357793388417197140197542),(128,563009331411779637),(129,14905478154053365456928),(132,8265100717857529208985),(135,33852062992223840661471248),(138,8560329687829772050596),(148,8412670166289969750057),(149,86871083065377),(152,77380144848943670346965168),(157,2072663),(161,73753182891143744275644557),(165,63475505413779753958277267),(168,15100477524),(169,1139516821416157343),(170,125350030254121),(171,860288146155643045),(172,65893320078456071595901070),(175,4228112409),(176,50583239622709),(177,59380540940373),(178,62870636590030026458628232),(180,16711868440),(183,55312968442354950076031046),(184,5132066196407509340720633407291489),(185,4685749185468306613876755190439958),(192,292768063391260689),(193,62127776063527),(200,9334921798841399500947),(211,125358553079849),(218,16980385876),(219,16980287575),(223,141303955857504),(225,16980386006),(230,846776247359053957),(232,2068966729309031234143860690321414),(235,15101239382),(237,8412152194057900466201),(240,8388993063),(250,6778429445),(251,4612100384781706362926),(259,16948752297899146146178560586592354308),(260,139104932913366),(264,1035927981531652233),(269,1139534413736353951),(276,307043285955912527111399260236),(277,56630687752217),(279,1801487135586017298),(286,86865780940825),(289,220455974060076),(303,1121527164602982624),(305,27203708975713964486107168),(307,5132066196407509340712935483580513),(309,70126147164347284642439316),(310,138554371768461),(317,30239925592079),(319,35737819283488),(321,4058562949632722518030),(323,12819341489),(324,4868318104164036681355680929800336),(325,79171347292193),(329,7047444454062500708488),(330,8892375605649576943782),(331,2535603291982183741980529763196974),(332,1153027619626934417),(335,103908211294240),(340,1835095),(346,2039832),(354,477902587829124466117000102020),(355,1139543212245393585),(360,571986635831251618216702820497),(365,77380144655278989489987729),(366,11073396786),(367,9445872497405053116589),(368,16711868512),(383,3763527634444456624153),(387,414377898989232164),(389,76473561187227784720392404),(390,103366241058964),(395,9445872482560035258516),(399,55531041890345),(404,2398355985748178935849),(405,5030646720749089049756153724919879),(406,807167736395668423811933470726),(407,15101255800),(408,104465886920854),(412,1107989974220185750),(413,4612190477665109000252),(418,32989308706842),(419,309503447969474753250602401796),(420,92368640671769),(422,67626475364429),(425,88859811125191751070040070),(426,1139528367697231896),(427,3763572675938422685721),(436,88521356869648),(438,4575067281746565644332),(440,1040449723704950919),(444,9445872508949119803552),(450,8560329629548272869401),(453,123159664902174),(454,4612194960922965811241),(456,1031441424804364421),(463,19345137664825822487609374),(464,1044961021927006341),(465,7932955736241568268447),(471,1085494519158989007),(481,9445872497398072909877),(482,954855486757838888),(486,563017029805154349),(487,123159664394271),(497,68726255362056),(500,1121501866774675520),(502,92914571714612),(503,2662693),(505,508929300297293832),(506,596757225156310956348273844374),(507,136904700518441),(511,688320656035437137980463185938),(513,4538331434981012373534),(518,216195324652363781),(519,495452589698260999),(522,9076766473647597731975),(523,17531453724441157293981700),(531,37781330187408915464192025),(535,1567320846489067599),(537,30240126869509),(538,224306412503116),(550,454917444675936324),(551,8560329629548071542809),(552,9003056068993060839629),(555,594278925196855528492947873927),(558,14228693133),(560,60477300727830),(561,68726255534125),(565,62129655373872),(573,1139528367697559616),(577,4021845118365525393412),(581,508967237811183693),(582,563003284902903825),(586,508966138030718993),(591,13429734148748914237484),(592,123709689569425),(603,35737685041184),(605,14351972260597132320786),(607,9076766473646994022547),(608,16980295892),(619,8892344059559182336159),(623,1153027619224346784),(625,139103321399380),(626,14363033721),(643,9445872497404247711892),(644,16711950420),(649,441403896880578610),(653,46734747738117),(654,3542193746401240399948),(655,563017027993190445),(656,9224362949183414952095),(668,558497486722416716),(670,139103053717710),(673,8389238854),(675,138553499295956),(676,391854952915779628),(677,33853944789819433645621292),(684,391847256132993049),(687,106113677393950),(697,1139547610426122409),(699,1139528367697477686),(704,213861857525859),(708,37782953708079925550268453),(709,454917993894920229),(713,55530035027973),(714,486444289657118765),(716,16979533911),(717,16980295765),(720,1062977070777794724),(722,117110606307475),(723,2140070039669623169047),(733,8301967182756440096913),(734,1031430430359216309),(735,33853944789827131569438764),(736,8560329705974398378119),(739,55531042119757),(742,77380587539282838114705577),(745,69822587372734632657363089),(754,5192910949640875495049617080713384),(767,37480832969667857997201452),(768,37480722248663321169739820),(776,55531511914532),(779,563017030409297997),(782,62129319985231),(783,508963388110798895),(804,9335156015163040694444),(807,119860794851527),(808,1117010369560707136),(809,9113736533434378395812),(812,77380144848956864553672879),(814,4888650045273899197649841059971253),(816,37783064348007572846321705),(831,1139547611097506004),(862,8389353532),(867,9335083949869669720237),(871,53330877554705),(877,68726725247036),(878,68725651152941),(880,14351814601070975533060),(882,76473634987712128990503090),(883,92368640614422),(889,1153060608667254972),(891,4026982453),(894,6241755206),(912,30239120154649),(913,864738960902365209),(914,216055242866692),(915,218254266122244),(917,213858904293420),(918,3285263),(919,222652312633348),(920,3318039),(921,224851335888900),(922,4787215711312250152694669966196900),(923,3350793),(924,33853944789827131569438781),(925,9445872508950931841197),(926,9335137992517052784785),(927,74962403908204791326908433),(928,3186967),(930,3252503),(932,1153060608666992819),(933,1744497700808810962489061729878040),(934,33853944789827131770781740),(936,3350811),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(946,3350821),(947,3186983),(949,3252519),(951,309518863286488021993932832784),(952,213861052039244),(953,216057927548972),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(961,3285297),(963,3350833),(967,56631627014151),(968,1121499673590669445),(970,3252549),(971,3318085),(973,3187015),(975,3252551),(976,3285319),(977,3318087),(979,220458121805900),(980,222657145061452),(981,217709342736460),(982,14647120165776485146642),(983,4027015221),(984,27204004159657834113449988),(985,309518863507884980225490362393),(987,3318097),(988,218259904036963),(989,224307217989731),(990,216060880781411),(991,222108194734179),(993,4575224926977527496780),(994,3318109),(999,3318111),(1000,1153060604975915181),(1002,3187055),(1003,1031444175731146949),(1004,1040435979809554582),(1006,62127776047141),(1008,454900949786730537),(1010,68723839295520),(1012,2213848004917117108228),(1013,9003002018100078477460),(1014,2213848004917117394950),(1017,73752887527039391577047177),(1018,15906349181),(1023,15101239320),(1024,1121523316177797284),(1036,302088200883787143912926838834),(1037,9335016377178527531072),(1062,74356870952051293712228360),(1071,136350046027863),(1074,3173110225794890973209),(1080,68723168157741),(1084,15101255764),(1085,562985691710398512),(1086,7895918115861831000198),(1087,62129319895102),(1090,9445602263832808644761),(1098,252556090025577527100190015492),(1106,33539064520726),(1133,68727060734029),(1134,59380406591524),(1135,463909248217432086),(1136,1139533859148005463),(1138,47832447057945),(1139,67077793439806),(1140,53327991848977),(1141,67624126308374),(1142,34088551882774),(1143,1787951594135035921),(1144,99516071190662),(1145,8389361724),(1146,16711852119),(1147,9335174030110903541972),(1148,9297884160865784561694),(1149,106115691282591),(1150,60480052568134),(1151,3542180233402932363294),(1152,562985691106394148),(1153,30829748429675369062522886),(1154,2535581003922877761965156278419502),(1155,968378385771675798),(1156,8389509182),(1158,84122639433780),(1159,135802303979668),(1160,106115355779241),(1161,3691421732),(1162,30240126607365),(1163,9335065917328211648672),(1164,7382482995),(1165,9445872508951536042172),(1166,73752407965739420308807830),(1167,1153058410315260133),(1168,3320765255823988736044),(1169,1139543212379906212),(1170,9187586566722411831477),(1171,117110136283270),(1172,802222928558244474498673328177),(1173,9445872513898734166197),(1174,74357498236005664011919492),(1175,4021822604766240997454),(1176,56631426146372),(1177,77380587606836832189685934),(1178,1098981675453816980),(1179,105015844151461),(1180,9445872508950931939516),(1182,968374536339767428),(1183,62129655570512),(1184,9297843613625530097688),(1185,8892375584755768656008),(1186,56631627382820),(1187,77380587354569826074599492),(1188,9076766467048917483670),(1189,1139531666702352538),(1190,46733808074805),(1191,1153060608667254963),(1192,8560158544446727987336),(1193,9335137974922853712048),(1194,968374537346662550),(1196,100615582834820),(1197,35738154885152),(1198,508942495712092192),(1199,8389492796),(1200,3320765255823787294745),(1201,68725651284021),(1202,35737819299878),(1203,35737819324454),(1204,59380406591556),(1205,74357940935341591244529842),(1206,3320756245875954925612),(1207,9076870067983295496291),(1208,9076667379610442629286),(1210,846776246755074181),(1211,33854018585810625662386222),(1212,35737349390367),(1213,83572547723273),(1214,106113677860894),(1216,60480052191239),(1217,139100905971886),(1218,6174711827),(1219,1819522976518250549),(1220,7121262956101197283358),(1221,76473450452700903064961188),(1222,12483657775),(1224,32989040255012),(1225,1121496924677243028),(1226,1753185),(1227,30238717501465),(1229,56628540219439),(1230,34088551882790),(1231,279807697290302658488111005712),(1232,391851654649405462),(1233,74357940741665912788271252),(1235,463901001410486297),(1236,9003096602489420095684),(1237,463901001746030617),(1238,9076667379610174193814),(1239,8389492828),(1240,22541666271237),(1241,1026926273861558336),(1242,9445602264932790042685),(1243,62128917282848),(1244,43985163067417),(1245,508960088904769561),(1246,563017031214440493),(1247,1139537163924217958),(1248,563012080190849079),(1249,1153058410315186260),(1250,55531511914578),(1251,16712114228),(1252,15905824860),(1254,130300517498972),(1255,604184865318429912086009036892),(1256,563003285440045109),(1258,1121531563320582337),(1259,30239925461017),(1260,50583239565348),(1261,3800308532600386084889),(1262,30238717452295),(1263,55531042029576),(1264,12839366271999205343308),(1265,7932969247040450379935),(1267,1112515566226948150),(1268,55529028624425),(1269,38487470710809),(1270,74357793388417197140459718),(1271,562985691106377760),(1272,277332120254906584634660798468),(1273,1026920776303419446),(1274,68727664648261),(1275,70123933275810516003381280),(1276,67625804152854),(1277,9076653868811292082326),(1278,56629546967087),(1279,7121298999746992791697),(1280,1098981675453816996),(1281,15301574741),(1282,26391030841369),(1284,11953940565910712549380),(1285,62128917102600),(1286,125352714969173),(1288,73753035317191154599231637),(1289,62129319985239),(1290,8254881845),(1291,77380587633869974691758132),(1292,67627213692996),(1295,125352715100269),(1296,55531042111558),(1297,819741999438700567),(1298,563000536661000252),(1299,116561924366501),(1300,1139547611433148585),(1301,16711852118),(1303,1031423831812767891),(1304,1098977826827509908),(1305,30240126844950),(1306,9445854496202494361654),(1307,105559626096665),(1308,116558836539476),(1310,8560320698775009263749),(1311,463909248217538601),(1313,22542136057878),(1314,454892702174330905),(1315,68725651243061),(1316,959370086871089305),(1318,130300517253180),(1319,131945757810729),(1321,604186074354943536044875022504),(1322,594278926303732231058777817224),(1323,1294433),(1324,83016819294246),(1325,563017030140862524),(1326,33854018585804027250196524),(1327,116556621946973),(1328,16711360598),(1330,563017031214342189),(1331,76171329511625752231428244),(1332,138551351550127),(1334,9003056068993060470893),(1335,35738154696735),(1336,8523404684932469547160),(1337,1121528813735911607),(1338,9445602264933125587089),(1339,4989997707412391031999718294200452),(1340,3579073716051450904620),(1341,62127104794641),(1342,37783101318059662709833774),(1344,105565935476894),(1345,1121523316177813670),(1346,463918594066292761),(1347,1076465326785740958),(1348,6778691620),(1349,118209782145156),(1351,62129319895078),(1352,60480052568102),(1353,1139543209829376177),(1354,1107994922022486151),(1356,4095641104608263618604),(1358,8486452634044358377606),(1359,495452588557656105),(1360,62129320009798),(1361,62129655570480),(1362,62129319755838),(1363,9445818439364976574623),(1364,255033179546553311831286497284),(1365,9076870067985173766183),(1367,62126970511368),(1368,62126970707985),(1369,4612194960923569856553),(1371,1153027620096696465),(1374,463901000940683289),(1375,9445602263833748177041),(1376,103366240837765),(1377,9445872513900143747260),(1378,1080990368634101844),(1380,9076843046387410083975),(1381,74356870952051294316265497),(1382,124807187701924),(1383,124806717800596),(1384,8892371100950437871782),(1385,5030641768988784073043443722821649),(1386,562985691576115232),(1388,1040432131183132807),(1390,9445818439364641030196),(1391,60480052453414),(1392,74357940782199410422628500),(1393,1031423832416747653),(1395,1107986125795221654),(1396,9335183005420965167254),(1397,11953940565911451246596),(1399,1040435979809628310),(1400,4575301489820661661777),(1401,2515288692007837601090940994756649),(1402,9445602261084432236694),(1403,62129655119889),(1404,8855504620655411175605),(1405,3557171245),(1406,9335151509363249086587),(1408,563003285440143392),(1409,508942494772486169),(1410,532369531816794499237045960839),(1411,9445746381770133438623),(1412,116558434312327),(1413,1121500773102297223),(1414,1080947483116970008),(1415,139101174472878),(1417,9445746390015396519996),(1418,9076694401208408023189),(1419,29017540472036821920129047),(1420,43985028718597),(1421,9261364533069014925476),(1422,283760315320401964),(1423,62129789829217),(1424,1135032458745126981),(1425,125355601207437),(1427,1121500773102297238),(1428,1153058409375260853),(1429,9187446928742395822239),(1430,508960088569397265),(1431,3320796782121629925382),(1432,454896551270432809),(1433,563012081197359145),(1434,140754200355045),(1435,77380513806358535904559166),(1436,279801652587390578101906882564),(1437,508960090381361177),(1438,1098981675319574661),(1439,968389381894627487),(1440,508942496047636512),(1441,3136320334185749331972),(1442,62128917086216),(1443,218254735982601),(1444,30240126918697),(1445,508960089911697440),(1446,463924641380319239),(1448,495431697299857430),(1449,77380587593326033307607208),(1450,279253416822431769),(1451,106115355779217),(1452,1787959290313760772),(1453,5192923329948073421049376833667134),(1454,105559626162201),(1455,14295441504),(1456,2751725593),(1457,499953440211329074),(1458,76473561133178539126186157),(1459,98531217821735767957897222),(1460,68726725288021),(1462,62127776194608),(1463,7121280982050014674960),(1464,26575904844),(1465,8412584580857035210768),(1466,25993897505195122300600324),(1467,37480722248671019093557292),(1468,50583239770118),(1469,7933059317931674083358),(1470,12027736550504988786756),(1471,1040457422433755271),(1472,34088551653395),(1473,968380035039142047),(1474,4501460462632102674469),(1475,17594266624019),(1476,391851654649405465),(1477,3136297815087563980804),(1478,7121298999747663880337),(1479,968361341193601156),(1481,4169419068205819101221),(1482,68727060865116),(1483,3691388975),(1484,454910296977645593),(1485,29319587445987841107107846),(1486,436884902009823257),(1488,1787951594202193945),(1489,68727060865084),(1490,9298185950420471021628),(1492,2361457992901419450412),(1493,68725651234869),(1494,7583948848),(1495,8187682863),(1496,745557),(1497,277317913642401565425711497232),(1498,77380144848943668265959486),(1499,35737349513248),(1500,33853465129440271045066768),(1501,77378373745322217581052063),(1502,59380406648917),(1503,90712461066248),(1504,118209782268051),(1505,33852284393686771224117264),(1506,53329065615377),(1507,76473561115164140952322208),(1508,968378385771700374),(1509,22542136057861),(1510,463909248888660009),(1511,56631425687559),(1512,72846562313399169212326057),(1513,68726255427661),(1514,68725651284027),(1515,869294245563105428),(1516,6913015887),(1517,106115557138556),(1518,549499634591744047),(1519,2271751207637107473953484406128649),(1520,59380540940356),(1521,475422778704764485921533329460),(1522,292768064733552672),(1523,55531578957860),(1524,609123930057148844314129145864),(1525,217709812596812),(1526,106115557081140),(1527,9445602263833748308143),(1528,1010196855121254340687550840876),(1530,12684599388),(1531,6107603012),(1532,105015642783903),(1533,7382483003),(1534,9335151509363249086651),(1536,68727060865109),(1538,1819488887765319724),(1539,9445872508951535780027),(1540,138549069316193),(1541,8389042221),(1542,14646899459703970086918),(1543,247727118711201797),(1544,27179884620),(1545,3579010654109580845060),(1546,27203708975711765798461486),(1547,495452588222111785),(1549,53332018831392),(1551,16711868500),(1552,1031430430090666036),(1553,954842292349993041),(1554,1108003719927218247),(1555,9076843046387409870887),(1556,6778749013),(1557,1153058410180960425),(1558,8560329699925943435414),(1559,9297978721614351212598),(1561,68727060881470),(1562,508966138433806377),(1563,53198639737299335484866695),(1564,8892393620049025999012),(1566,647236),(1567,6510207044),(1568,68726255534157),(1569,292764215704543257),(1570,15906611325),(1571,56628540227631),(1572,463906499438460975),(1574,2089231806845254059076751080964100),(1575,19647369056666439204921348),(1576,761188611106349190),(1577,14027382852),(1578,2535541388028047405901083754987552),(1579,88255311515560969450618884),(1580,563017030878896181),(1582,14362288213),(1583,9335065917328211574932),(1584,2535578529251540516355800075452460),(1585,9445872513900143747292),(1586,1085494519158710445),(1587,9445872482560639352992),(1588,37783101318063511000530990),(1589,2515268884362967553689804870402126),(1590,130298906689604),(1592,604183654621506695799505993860),(1593,9335137992517053178016),(1594,68916630846258663591714948),(1595,14646962521644095184919),(1596,10773348932546904498180),(1597,9076766440655134826576),(1598,35737819144217),(1600,3691192327),(1601,9003096605238333579428),(1602,74357719601440902302277839),(1604,100615985488004),(1606,7010586989207562256392),(1607,1121527164602982497),(1608,414377900197208089),(1609,37480832969667857997201445),(1610,17044108132369),(1611,161084493905996),(1613,74357830281905344559308966),(1614,4612235519709501988897),(1616,62126970576913),(1617,9445872506202488479932),(1618,7010586994713040175239),(1619,391858252256043033),(1620,9224493560170953719986),(1621,35737819299862),(1622,66498779337639292866560134),(1623,53330676228118),(1624,9335178538107838931125),(1625,499947391085232153),(1626,1040437629076996246),(1627,15436669071),(1628,727939572700668332718904606729),(1629,2089231806845254059076751081005060),(1630,279253417023758361),(1631,6235688629024300711952),(1633,309521885379608566890307633196),(1634,549493036112338997),(1635,30240126787609),(1636,549501283858915383),(1637,436884901674221599),(1638,9076838533990616129671),(1639,9335137996365948010660),(1640,7121289985950399848601),(1641,35738154688537),(1642,53332488658950),(1643,968373436022988947),(1644,959367338091905177),(1645,1157557610485874752),(1646,35738154885168),(1647,37479061866044756433608726),(1648,391848905400557593),(1649,62129789337617),(1650,37782068178787746623897644),(1651,1135039063399170237),(1652,508967236401635369),(1653,8892344059559316553780),(1654,104465886683271),(1655,130299711848496),(1656,9335137994716412084412),(1657,7932955736241568268438),(1659,86871619936280),(1660,139104932995303),(1661,1031424932129833108),(1662,1837521980522930254),(1663,26391030841351),(1665,125354929586273),(1666,1139533865389334624),(1668,131957436039345),(1669,139103322218702),(1671,1040435979809603750),(1672,224307687694414),(1673,3320765255824324354092),(1674,88859848225856477404135430),(1676,563017031214538822),(1677,563003285440069692),(1678,901253294632539205489865859109),(1679,1139534415481462938),(1680,65893504545896808691417230),(1681,16980295801),(1682,1294423),(1683,563017029805056045),(1684,37783027504065619404734508),(1685,56630687997974),(1686,73751559406503730701779092),(1687,9445800442560800989344),(1689,1031424932129742981),(1690,9335174032859749425333),(1691,4362559541),(1692,67074571862063),(1693,77380144848943670346776751),(1697,1819489987679658030),(1698,1108003719927611415),(1700,9076897063191639670932),(1701,6235720156976914792583),(1703,9335137974920773050422),(1706,131957302001805),(1707,558508482644123696),(1709,9335137996365679403184),(1710,55528894382085),(1712,75566940623003356736667826),(1714,2751668246),(1715,47832447131673),(1718,56630687506451),(1721,33539064520742),(1725,47832447000584),(1726,55531847393350),(1728,6644531285),(1730,508962289807368260),(1731,62129185644621),(1733,563017029335531597),(1734,88255274414892394825711620),(1735,30829305680793252013326340),(1738,62129655259183),(1739,67077793103919),(1741,30224768984008543076139012),(1742,17531416839961858464342022),(1743,62129789739056),(1744,508963386433019926),(1745,56628540252207),(1746,633901773675279406685503455420),(1747,55528894382121),(1750,1153060608063275196),(1751,633897844408075202315341512864),(1752,7584186447),(1753,6778691666),(1760,391847256133115929),(1761,454914145603985449),(1765,454892702644117512),(1766,9076870068535266394247),(1767,9076766458802244731033),(1768,463904850171043881),(1769,62129319977008),(1770,36876037869833034429464607),(1772,9445746381770133381279),(1773,463901001410486280),(1775,9445872508951536099516),(1776,116561924366485),(1778,824246153117745284),(1779,35737349382169),(1781,77380587606836832525320352),(1785,7932820615056929751176),(1786,1842007985816510510),(1788,31131795439656287464644612),(1789,463926292661051433),(1791,436884902143983641),(1792,30225285519868054475153412),(1793,68726725238869),(1794,968378385771577497),(1796,135802303979684),(1797,26391030824985),(1798,126457663250599),(1801,6778708053),(1802,463906499438485545),(1803,563012082741026871),(1806,62129320009815),(1807,508963388580618281),(1808,90712930852889),(1809,62129655357488),(1811,17531453733450004876681220),(1812,68726255525973),(1813,14647174208971610841094),(1815,55531041947701),(1817,68725584339012),(1818,68726255476821),(1822,53331481591816),(1823,7382507579),(1824,1107989974220161063),(1825,563012083143811134),(1826,8389091381),(1828,43985028849689),(1829,283753167957860360),(1830,14646962515047495122948),(1832,508942496182009897),(1833,8389492827),(1834,68726724976693),(1838,508942496182009901),(1839,563012080190865453),(1840,62129789599789),(1843,67074370428967),(1845,105007723020320),(1846,309519165997571786765207502926),(1847,563017031214809165),(1848,222105711403052),(1849,51132995616845),(1851,62125561405457),(1852,62129319690299),(1855,67627347927078),(1856,4575080794195117850668),(1857,309514329703916443748513726508),(1858,56631426015279),(1860,37479061875055254760251436),(1861,508950742452011053),(1862,47831507476487),(1863,37936372719621),(1864,88255274473445787856863236),(1866,68725651497020),(1867,563017030409134125),(1871,9003096605238333579460),(1873,16711360599),(1874,1026920776303525942),(1875,68726725025851),(1878,67077591801911),(1880,47834460266518),(1881,67077793480751),(1883,1819484489450373164),(1884,161085299392611),(1886,441397847553171506),(1888,106115691372716),(1889,9076667379610442629270),(1891,62129655373895),(1893,490917101146767368),(1896,1139534415615606988),(1898,59847953106111429574983815),(1900,132506252427473),(1903,1035875748755726361),(1904,1783487578738401321),(1905,13429788191944442880044),(1906,1783494178157273166),(1907,77380587593330983257538613),(1908,463918596079673369),(1909,837764099362398351),(1910,4575224925327924543566),(1911,16979255381),(1912,8322211925),(1913,1157564208629153856),(1914,123314603001751481291939888),(1916,508966136890007593),(1918,441397847553171511),(1919,13429734148748914294845),(1920,279805279438555332391464910852),(1924,9335119980315754881183),(1925,79169199546393),(1926,88520953937936),(1927,562985691710447648),(1928,53199193144132843315757192),(1930,47834460512281),(1931,633901773896608793328585277599),(1933,1031427681043259561),(1938,1040432131384615062),(1941,46733941866501),(1943,123158187925568),(1944,100063947268149),(1945,1153058410315161769),(1946,1035927981732978822),(1947,62129319895062),(1948,37782363340203724858834988),(1949,574473093641755076055350427813),(1950,42540285934638240363081874398340595888),(1955,4575080794195117850661),(1956,4575080795294830805029),(1957,7382458423),(1960,9445746381770938744991),(1962,53330877685777),(1963,139101174472756),(1964,1139543209829441713),(1967,851278742642139177),(1968,391859901456072710),(1969,9445872482560169468049),(1970,1139516820878950452),(1971,62870636653088118829883534),(1978,8523265057399156080806),(1981,1139543212782469326),(1982,35737282355232),(1983,10773348929249242054660),(1987,86867928686625),(1990,19647295310230786880356356),(1991,3320765255824458637356),(1994,53330676359193),(1995,27203708975707367282163756),(1996,20605326119331164229889256190248321065),(1997,5132024103121443089840328007811204),(2000,508960088904769543),(2001,14905478154053499658272),(2002,2147688465),(2003,4362280977),(2005,508967235126427693),(2006,29140413915141),(2007,83569393803297),(2008,1139536062601142440),(2009,508967237945114662),(2012,139100905013300),(2013,16980279383),(2014,3557064723),(2015,3726535069854014488582),(2016,1121488672635125800),(2018,633901773675297423283573186764),(2022,5192923329947298464133601450786961),(2023,9003056068993060733037),(2026,58337681405931214582571153),(2027,727939572700690847966047551493),(2029,1153027620231053345),(2030,103908211154969),(2032,59380405968901),(2036,463918594938707993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c7cd800b1951 0x9142738a530c1a 0xc64353863313da 0x1a4c03d82fd004e) (w 0x17442c1820909e2 0x2e647817104ce 0x5c610484f111ed 0x13d40b8800b107d)) (q (w 0x18cc12f400b8412 0x5c4005824909ea 0x259c44e400b8412 0x8c0c589f68493) (w 0x3c0e588010492 0x2a0c0ee8b7f098a 0x170c0568573004e 0xad409684f514e2))) (q (q (w 0x13c42e885830d4e 0x2c03d82fd0412 0x2b42b9883902e2 0x4b427a8a710b86) (w 0x17442c186a7056a 0x1ec17e820909e2 0x13b2056c1710016 0x2a0c0ee80ad14b2)) (q (w 0x4b4353800b14e2 0xad4013807b05ca 0x2e10484f109ea 0x4e2056cc1f0411) (w 0x2dc40758171968e 0x926614852b0266 0xe5c1cc8f471c5d 0xc8c097842c84bf)))) (q (q (q (w 0xc14124848f04be 0x26cc451824985ca 0x5c45b8425f913e 0x134a0b8c0eb0316) (w 0x5c4295826787c2 0x5c612f818b0266 0x21cc43783c50491 0x552124c1710766)) (q (w 0x92403d80ad0016 0x2b467c81710ae6 0x1b3410484f10016 0x5c601382b500f6) (w 0x4cc07580f50131 0xf946ab84d28133 0xc140dc80990772 0x15cc44e8e2f05ca))) (q (q (w 0x230c463831f10da 0x1ec0568cf902e2 0x13d436682b5004e 0x2124005c00b0412) (w 0x1aec16e89ce815b 0x8265ca884082e3 0x452124c3670ee9 0x9140fe82bf1e76)) (q (w 0x97e506883a822b 0x20c216ec4f1015a 0x14b40b842fb86d2 0x1ec056802705ca) (w 0xb742e885830d2a 0x20f417084f11076 0x2b20b8c3f7015b 0x6fc79942dd8a9e))))) (q (q (q (q (w 0x9c78a8fc10d4e 0x210439182b5015a 0x1ec013817105ba 0x3f20b8c2b5015a) (w 0x3e4172832503ba 0xbf42c381150c6e 0x2b4013807b0d4e 0x226208ac171056a)) (q (w 0x45470981bf99c2 0x1ec05682b5004e 0xb7441f84fb02e2 0x384c27d8868822b) (w 0x2ec08a8171015a 0x2ee05684e1022a 0x21b427d83c50b1d 0x15f40b885ed05ba))) (q (q (w 0x6fc01341158176 0x6fe056807b056a 0x13ec0df87131855 0x2ec70981150cee) (w 0xb7441f80ad02e2 0x2ec2ec88328177 0x9c17281711b4e 0x1ee005884900f6)) (q (w 0x2cd413640bb908a 0xb6425286630172 0x2c15a8869019e 0x3ac4028870f09f6) (w 0x359c09a813302f2 0xad4056802701f2 0x2e05d82dd107e 0x1ec00585d51089)))) (q (q (q (w 0x2112013c8430017 0x20dc03dc8431c2e 0x2ee79c8b94815b 0x1bc2067c4c30a41) (w 0x3f1208ac6f30c92 0x1e2c1b541718872 0x73c1bb830e837f 0xb7659e883484db)) (q (w 0x32521b7c0610269 0x3d641eb437f81e2 0xe64482438787b6 0x24247a58e6f0aba) (w 0xc121e2c6bb0aae 0xf26336866b0b16 0x150c52d8739135d 0x154c2a686bb0a5a))) (q (q (w 0x11de56a8e7087ef 0x20d2253c38f16a1 0xbcc41a44a9964e 0x12dc7cb830285e7) (w 0x131e1de83c104ea 0x2c6a26ac7911069 0x2ebc32244e78cea 0x2db41df44e98c46)) (q (w 0x1466385873a89d7 0x10b2290c2571545 0x20d229ac9f5090e 0xc3c41a41c18382) (w 0xc4e1898834861f 0x20d219cc3391069 0xddc41a43118622 0x36e06d883486ef)))))) (q (q (q (q (q (w 0x20d218ac3151069 0x35441a430d861a 0x35e06b883481ab 0x20d206cc0d91069) (w 0x1a7c41a40dd81ba 0x15e635288348ae7 0x20d22c5c6a31069 0xbbc41a41c7838e)) (q (w 0xbc6178883485df 0x20d21bac3751069 0x73c41a41c98392 0x74e0e98834839f) (w 0x20d20eac2fd03a9 0x254441a437d86fa 0x174650088348b97 0x20d22eac9a31069))) (q (q (w 0x2ca441a45d99326 0x184e56088348bef 0x20d2315c7d11069 0x299c41a46499462) (w 0x19364c188348c97 0x20d233acae11069 0x2b8c41a469195ce 0x1a6653a88348d2f)) (q (w 0x20d234fcacd1069 0xc5c41a46a3959e 0x1a965178834862f 0x20d2353c7f31069) (w 0x24d441a46b59792 0x1b465c188348d97 0x20d236fcbdb1069 0xa6441a46e3924e)))) (q (q (q (w 0x1bb658588348533 0x20d238ecb7b1069 0x24ac41a4723995a 0x1ce665888348e53) (w 0x20d239dccd71069 0x33ec41a478d91e2 0x42608488348f23 0x38a3c9cc751069)) (q (w 0x27c41a40e385fa 0x1f467048834813f 0x20d23edcd331069 0x352441a47ef95d2) (w 0x1fce57788348fe3 0x20d23fbcf251069 0x34b441a480197ae 0x218e78d88349097))) (q (q (w 0x20d2433c9171069 0x141c41a486998be 0x21ae48788348a0f 0x20d2329c6531069) (w 0x3ec441a40e581ca 0x21ce524883490df 0x20d22e6c5cd1069 0x5cc41a47358e6a)) (q (w 0xe861d0883482e7 0x20d243ac91d1069 0xbf400944d789ae 0xbf657c88348027) (w 0x20d22d2c5a51069 0x86c41a45bd8b7a 0x9ae13588348437 0x20d21c8c3911069))))) (q (q (q (q (w 0x13c41a46c78d8e 0x197632e8834809f 0x20d243bc9551069 0x2c5441a488192ea) (w 0x233e66c88349107 0x20d21bcc3791069 0x31441a48e3924a 0x7360e68834818b)) (q (w 0x20d2478cc711069 0x2d4c41a48f79526 0x243e63288349217 0x20d248bcd351069) (w 0x19bc182426d84da 0x5c00a883589a2 0x22cc00588ae802f 0x1c0423888fe9167))) (q (q (w 0x11b4215491d8d76 0x2d6409a492588d2 0x24ae5d888fe924f 0x168249acbb1162d) (w 0x10ac33b81dd0656 0xf7c0d485eb0c8a 0x2bdc249873f0446 0xacc0348aaf07e6)) (q (w 0xcae10986370d66 0xfce1118aab0855 0x389a33bc1ab0611 0xe5c17283251692) (w 0xc960d881ab133a 0x394c19e8baf1829 0x24244af8db10c86 0x22ea49dc6bb1cde)))) (q (q (q (w 0x32a4a8c8b31dde 0x33fc39740cb86ba 0x17b449d4417882e 0x1aec6ea49558c36) (w 0x17f24b9c2eb12af 0x394c3ef872f0b26 0x150c54c872b0ef2 0xc8c2d881ef05d6)) (q (w 0x2e044848627064e 0x113e37f844e8b27 0xc821e2c54f0789 0x3eec4544975947e) (w 0x1a246f0831492ff 0x246c561898b08b2 0x11662c58f570e16 0x14543d687cb0ac9))) (q (q (w 0x5421447cb8ce2 0x244c12a8c4d0036 0x1b0c31382e50dee 0x134c22180aa9307) (w 0x6404781930572 0x37d4607801b002a 0x1c943c1872d0eb6 0x9543e487cd0fa6)) (q (w 0xc1425888ff0aca 0x260c33887cb0dee 0x37440f785b10b5a 0xb9465e899d1b82) (w 0x6631386250c36 0x2342bb801d1035 0x2302047c4e111c2 0x2ae45a88c909de))))))) (q (q (q (q (q (q (w 0x7444c84ef1035 0x2224277888a8573 0x2ae055883f0572 0x23e055808f1091) (w 0x74386898918cd 0x2e3412389ac8157 0x49411180691016 0x22344368b0f0d62)) (q (w 0x3bc405588b710ae 0xb2c2af83d280d3 0x2c3c3588125135a 0x2ae45b8857111a) (w 0xb544498ce31005 0x262458783d905ae 0x1a4055801d0e1a 0x1a604788491de2))) (q (q (w 0x15ec40285bb1a15 0x228c322847d0926 0x49435889fa8157 0x241c44342b988f6) (w 0x13b423c8d0a8887 0x182c221868f129e 0x5d435880ab0572 0x2ae443847b024a)) (q (w 0x191424084451255 0x2ac66d88a30c86 0x1324424889d1de2 0x3e9440240ab90a2) (w 0x5e40cc819d103e 0x1a4428889d0156 0x9d413c8281011e 0x9c41c9839d0732)))) (q (q (q (w 0x1a0c18940698706 0x79c4ba408f8ce6 0x66627288468157 0x1d2a13ac1ab1d95) (w 0xae626784d30892 0x17f2221c70b070d 0xd8c36c8c590896 0x11ee2748c6888f3)) (q (w 0x1c2c1c38153154d 0x9f4140899c82a7 0xe1e15086450503 0xc9c01d82ed0209) (w 0x1d140f380ab12ca 0x16ee1c7877514ba 0x135a2fecb431b65 0x23441e44d7833e))) (q (q (w 0x187e150861e8c17 0x1932341ca4d0b41 0x125232cc6e90cb2 0x11dc1de44958566) (w 0x94c3f28a7888ef 0x34e41e0852f0a4e 0xd8c4798c590316 0xf46ce42538d76)) (q (w 0x190c12c83ba8dd3 0x3ce474a4643855a 0x257c2fa872d9242 0xf7c0d488348f07) (w 0x2df23e5c59d0b3e 0x60c73f481b8f3a 0xef241ac61b09d2 0x102c5bc486d97ca))))) (q (q (q (q (w 0x154c29683f7111b 0x2ebc1398e7e87ef 0x224e0e9831484e7 0x12fe35884c5097d) (w 0x6f425883e1192d 0x276426784d30036 0xc9c0f58ba891c3 0x23b20f5c0f5114a)) (q (w 0xca483c99d0072 0x2ea019c4d30882 0x26f47538d951b62 0x277a05dc5ed0d76) (w 0x1ddc40d49758802 0x260e2478af09037 0x1ae43328c6d0de9 0x165612c85949313))) (q (q (w 0x58c3ce856916f9 0x154c29585ff0eee 0x10b423389de8bff 0x116420f8bbe88cf) (w 0x20a40f38dd10156 0x209c34d86031d3e 0xf7c40e839b07ca 0x119421e40ab8992)) (q (w 0x148c2a0853b16f2 0x115432784ec883f 0x15ec33e86870d8a 0x133c29187290de6) (w 0xc9c19080e70cde 0x3d5c00e881d0e1a 0x96c2738f1688b3 0x3d441ee880d0c1e)))) (q (q (q (w 0x2c1a273c70d156e 0xdcc1bd86f716de 0x7438684e706b2 0x193e2a0893889cf) (w 0x3c44898cdf0605 0x13dc40a481d85ca 0x13ec054883c9273 0x13dc27240a989de)) (q (w 0x264e40a80a9131f 0x2a41aa84f51059 0x13dc26043559326 0x15921aac0a906aa) (w 0x107c5e349938a2e 0xb9418183591902 0x266634d8355036a 0x67c4d1cfa50ff9))) (q (q (w 0xd544cc8179034a 0x163c64084829333 0xf9448983c90372 0x11342fe49a590b2) (w 0xf941e481b909a6 0x8541f38d8e8373 0x2e0465086230032 0x20343208647133a)) (q (w 0x11f424d85eb0706 0x15ec37988cd1b5e 0x6e4648852318e6 0xc0c48983591902) (w 0x10dc172870d0ace 0xd544cc89a5033e 0x1b3440e81b508ca 0x20f200cc3550766)))))) (q (q (q (q (q (w 0x1bda09dc32f0276 0x150430486f306b2 0xf242c741b58e1a 0x6e640e885907ca) (w 0x1b343798cf10bd6 0x1bdc1ac870d0766 0x2eea1aac0191da2 0x1464379857b0caa)) (q (w 0xd641aa819f1da2 0x205400c870d0dee 0x263c09d81b509c6 0x2340eb41b58276) (w 0x314209dc13b036a 0x5b427680af0086 0x130c6aa8daf02d6 0x2be0a6814f16ae))) (q (q (w 0x17ac2c7860d1081 0x1c3426985230de6 0x134433586f706b2 0x21645b984e6829f) (w 0xfec466881d1942 0x10f436281150c1e 0x1bcc2f5858f029e 0x134c26885230cd6)) (q (w 0x6438683b30d9a 0x205437b83590276 0x67c1ee414f8152 0x183c130881d10b2) (w 0x14ec36286f3022a 0x1c341d986cd087a 0x1bdc1ac813b0032 0x67c2bd4115902a)))) (q (q (q (w 0x183422a8cc710b2 0x1c3408a85410de6 0x45640a86f706b2 0x5ae2a08d2f0de5) (w 0x15ec33980af0955 0x14ec68f81710de6 0x1c340cf816b087a 0x5b62c381b8815f)) (q (w 0x2bc0b6858d029d 0x4542c38da71066 0x1b3448986f706b2 0x4ec00c82e50766) (w 0x6619784e3102a 0x2a400c897f0b36 0x166c27e897e8033 0x20200cc01909ee))) (q (q (w 0x166c10d886901b6 0x20600c84f70346 0x15ec4df84751909 0x10f445f88bd186a) (w 0xb7c0db88b90bd2 0x328c2f58dad0c1e 0x13bc43388330cfa 0x1b147ab819f09f6)) (q (w 0x1c3400c853f0e52 0xf647e68288815f 0x3d5c2b980af11f6 0x1c3429f87290d8a) (w 0x242c00c819f10ce 0x3d5c386819f10ce 0x217a057c53f0032 0x2bc41e808d09f6))))) (q (q (q (q (w 0x2be41d84ef1076 0xc4208ac9971345 0xbcc0a7c5731eae 0x5c60e3830c82db) (w 0x10b439f83e5104d 0x15cc41587f9161a 0x3c441841a392f6 0x6d64bd81a3026e)) (q (w 0x6a408a88dd104d 0x173434485eb061e 0x67c2ba87290de6 0x1c344338179034a) (w 0x2bc00c85731eae 0x105c3bc41158102 0x2de40f28cfe836f 0x20cc05784650a46))) (q (q (w 0x79422c41b9822a 0x20400c8c9116f2 0x20cc05785750a46 0xa6c1ec8383022a) (w 0x1c347ab85750372 0x14ec21e801908ca 0x1b147bd41b98a82 0x3d5c38686f30e52)) (q (w 0x9861cd88308437 0x5e40d2819f0369 0x86c21e816b036b 0x1b147ab808109ea) (w 0x1c3400c81b90e52 0x5ae08a8833015e 0x13d405780810369 0x6d608a88330032)))) (q (q (q (w 0x1b9a10dcabd1085 0x126c23981a31a8a 0x20427a81b50af6 0x6e439486870cfa) (w 0x20cc057870d0032 0x25a20d1c16b022a 0xd2440b88270156 0x31cc0bc81a5033e)) (q (w 0xc640b581a319e2 0x2bc08a88330102 0x1c340dc86f30bd6 0x132426080191eae) (w 0x13ec2604019815e 0x2ae07c8f368103 0x13b42cb84190b09 0x117c2a284c30dca))) (q (q (w 0x399c4ce40af8a8e 0x19cc19541158732 0x5ae10986b315a6 0x39bc71f83930a91) (w 0x1aec4de861b1866 0x8141d68cf28347 0x186c7d941b5824e 0x81643188328373)) (q (w 0x1b82144c38f0199 0xd41a942df81d6 0x1d9c16f8a33026a 0x30121a4cf7f0eba) (w 0x22221a9c39910e2 0x297c4244355985e 0x105e172834887f7 0x10de21b843b0a89)))))))) (q (q (q (q (q (q (q (w 0x10ee5ab819b07b5 0x113600c801d1115 0x2eda0cac195012d 0x10d423b80cb175e) (w 0x634246854d0f52 0x8ec41944558d76 0x20f427b883e8477 0x117e6c58c6088b3)) (q (w 0x23ca23bc1c91065 0x1236309835914be 0x79c3be87d50c51 0x1c0431b8221057a) (w 0xc341c187170352 0x154c1ac83d307ba 0x159c1d986dd11e6 0x1aec14d86cd0d66))) (q (q (w 0x1fc0518a5f172e 0x13cc246814100a2 0x1a3c18840a39066 0xd6443584ed0cf2) (w 0x10c36683fb11e6 0x13cc0a0813d0146 0x4f62aa897c8147 0x15543fe40a38146)) (q (w 0x1164051883c857b 0xc465fa830c8147 0x6a42798a5f0282 0x116441e80a3044a) (w 0xc4a051c83300a2 0x123606a814185e6 0x2ebc42c85f912ed 0x154c2aa8701135e)))) (q (q (q (w 0x6a410f86bb0a9a 0x354007421f9002 0x126c1fd821e8937 0x68455f87170c6e) (w 0x16a4309887300fe 0x83c1c185bd06ee 0x1ad476083a503ba 0xbbc368811910ee)) (q (w 0x20cc3598567106e 0x20da03fc0510d9a 0x1fc08b804110ee 0x1fe22c883d0146) (w 0x2de2051c3770399 0x3c457803108fe 0x87e0188cd4839b 0x1e3422c80db14be))) (q (q (w 0x15542a9874a874b 0x115c1e381748937 0xe9448644ab8122 0x6846118570874b) (w 0x44c51c44e382f2 0x13cc1fd84e3028a 0x74c18844e38d9a 0x14b4714800f1a06)) (q (w 0x514089810d022e 0x123c064410d89c6 0x15c424882bc8193 0x4340bc81970342) (w 0x37ca086c4e30a5a 0xe9408642bd832e 0x1fe22c883d00fe 0x15cc7ab813f0d95))))) (q (q (q (q (w 0xf947aa87fa821b 0xc4622c88331082 0x20cc3fd816b1089 0x5ae22c80c90622) (w 0x17921d2cec10d69 0x4341858453150e 0x242c6d283d5032e 0x23dc3018379180e)) (q (w 0x159c188816b0e16 0x3d5c2b986b308b2 0x436264807f1092 0x7320b5c70b06f1) (w 0x1ab442286471546 0x1bbc08b85eb015e 0xbc41a8800f061e 0xa6c5ab80d901aa))) (q (q (w 0x1a641ee83170a46 0x3d5c2b985671bd6 0x2be0d0816b0992 0x12aa0e6ca5708b1) (w 0x3540b643118342 0xc5e0e9888082db 0x159c0e681130621 0x5b47ab8317001e)) (q (w 0x43405781a102d6 0x20f422c807f1092 0x7362de86b4815f 0xb745918b0511e1) (w 0xb12188c2ef0ba2 0x1bc22b83b10126 0x92a037c1a10012 0x28c44080250526)))) (q (q (q (w 0xc44037800f0c26 0x2bc4378b5707a6 0x15cc22c8567107a 0x6840b5816d1eae) (w 0x9603f8849021a 0x9441e84f31075 0x1fe0648570804b 0x97a049ca031075)) (q (w 0x9408489430bba 0x28e2051c4590ace 0x23cc1ac8cd11406 0x7040e480af94be) (w 0x159c08482d70146 0x201a051c459004a 0x21042b884910c22 0x5e42b3810901ca))) (q (q (w 0x6a4424816b0342 0x39609f85068193 0xa3434482f1142d 0x148c0648231061e) (w 0x1c2c0b583d501ca 0x28c42485731eae 0x28e01282d708b2 0xb5c18681c1015d)) (q (w 0x35435285670212 0x3241bb80ae8193 0x1a942b3810905ae 0x1e4039800f01aa) (w 0x212422c80250146 0x28e22c813d02d6 0x5c400781171a95 0x2d12057c16d1eae)))))) (q (q (q (q (q (w 0xf945448db31736 0xc3c5b28cd08193 0x15cc61081c91222 0x14ac06440e59eae) (w 0x32641d88451082 0x172c11882030bc5 0x4360398cd10382 0xc452b80e50191)) (q (w 0x148c05780d9001e 0x159c08483fb02da 0x68403f40c9827a 0x1fa072c0c902f2) (w 0x184451c407f8256 0xbc418781a91082 0xb541e9806f1842 0x4247ab857300fe))) (q (q (w 0x5b406c800f0ace 0x1a7c0a1826e80df 0x334408681c10c1e 0x367a03fcf570ae6) (w 0x38466a88b1158a 0x26c0ba8633008e 0xbc41878227045a 0xa6c1e38911057e)) (q (w 0x21d4037888500fe 0x3640078031022e 0x3d5c0b680e5015e 0x1acc2b381090ae6) (w 0x221452b40318192 0x1c5c06488f306b2 0xc442486b30ace 0x116441e80250146)))) (q (q (q (w 0x9427c8846804b 0x4643484025907a 0x11e27f88468063 0x1be41f854f0049) (w 0x138428084fd0331 0x5ba012c06f004a 0x20ca037c4070c36 0x3a8c530407380e6)) (q (w 0x26e11b883280ff 0x1dea051c33d17f5 0xef41e08389054e 0x9ba057cf7d1bea) (w 0x11c452e40c985a6 0x19a4072cead01c3 0x4360348d968213 0x37fc6f384450805))) (q (q (w 0xa946ca81830e02 0x11b401e8d9d04f2 0x4f622286008257 0x24fa0a1ccb90449) (w 0x2c45d416b8be6 0xb74534804882db 0x8f440a404985de 0x5c67d7883e82df)) (q (w 0x68628084f70331 0x2fe464641c989fa 0x162c3c886490352 0x19cc324422585de) (w 0x33b40208bf9066e 0x61441f422785de 0x4640c283ce845b 0x464088838b0392))))) (q (q (q (q (w 0xa2c41f41118392 0x5e406c814500ea 0x1fc203ac1110392 0x2c1211bc9c70d56) (w 0x72441f423d84ca 0x174449b823c84bf 0xce43268bf90756 0x15cc26086b1036a)) (q (w 0x87c48641b585de 0xa2c00781b507f6 0x5e406d80d51f0e 0x23ca0dac0750222) (w 0xee410fc84907f6 0x19d40ee82230ae6 0x14428186b11782 0xecc7c38227001e))) (q (q (w 0x51411b81c900ea 0x89e0bc8111036a 0x20cc11382250f25 0xbbc18c8f87197e) (w 0x514028818d00ea 0x44412f81b502f2 0x348203ac1c9045a 0x360488121001a)) (q (w 0xcdc3e8825b1ecd 0x3421c80b10082 0x2fe4090800905de 0x33a4095400d8122) (w 0x21fc55281b91c7e 0x11f425288450c36 0x97413480b48163 0x210c04880b1001a)))) (q (q (q (w 0x5c40bc83191e16 0x2b645fc824d0706 0x1d40b7812105de 0x4846528075102a) (w 0x3603a816f02f2 0x139453486e30e45 0xcc454e86b1041e 0x388404740b58672)) (q (w 0x3c2bc86e30092 0x2d4092811b09ca 0xecc10988f30a46 0x27c00740b58d9a) (w 0x446092811b09ca 0x21ac007814b0701 0x1394371809f0c92 0xce433986810d62))) (q (q (w 0x21aa04fc2ef0222 0x83c2728a690dc6 0x44619c83310d62 0x12940b2829b0169) (w 0x23c3538b2306b2 0x1a5c16e88450092 0x3c0d185790dc6 0x49408d883d09ca)) (q (w 0x20cc17788430222 0x23e1d986cd013e 0x2e8c10e83b70675 0xb7418983590352) (w 0x139400785790dc6 0x2104092811b03ba 0x16a402787f31a1e 0x1b3404f8833011e))))))) (q (q (q (q (q (q (w 0x5c40b783b305de 0x23e785800d00ea 0x348c35881250671 0x1d40b7808f1092) (w 0x73c5448840811f 0x15cc32685d10352 0x210405d87b2813f 0x20cc10785a9009e)) (q (w 0x38d447f40b589c2 0x2f4442080bb97a6 0x210c0588c33108a 0x11c405a87f7059a) (w 0x27c42489090c32 0x138427788771076 0xeb41c1815b0632 0x192a04fcbf9049a))) (q (q (w 0x139469185790dc6 0x2c4092809e8163 0xecc1778f0b011e 0x1d40b8816f1f5e) (w 0x23e03a8815001a 0x211204fc0751029 0x21c00f80b9094a 0x2fe442582871866)) (q (w 0xb740248a690706 0x7e42183b305de 0xbbc19b8691041d 0x2c00f88488093) (w 0x1246f286ab138e 0x142200fc6ab0016 0x20f4040801f07da 0x211c04f8f0b09ea)))) (q (q (q (w 0x5bc0b8800d011e 0x1592006c07502f2 0xf7c719401f8862 0xed472189ae8093) (w 0x11f42bd8b130a46 0x1c24327407582f2 0x222c0468576810f 0x2d1c5e78134811f)) (q (w 0x12cc1f087ab16f2 0x133c2698bb10c3a 0x241c5bc409f9b02 0x2d624181628163) (w 0x64205cca291065 0x15e4062411185f2 0x46e371883a818b 0x2542067c6c9019d))) (q (q (w 0x9441c4121937e 0x276778809c8257 0x2020a5c58b04d9 0x1a6c185408189ea) (w 0x636177897082cb 0x2120c8c27704e5 0xd8c08040858c46 0x6d6296876e8203)) (q (w 0x19620e4c6bb1a71 0x17cc49442258dd6 0x8b62f08832844f 0x20ca11bc2cb1065) (w 0x704419423d859e 0x96e15f88328383 0x20ca12fc2d51065 0x177c419426585ae))))) (q (q (q (q (w 0x9b62ee883284d3 0x20ca137c5d71065 0xb0c419427385b2 0xa2e160883284ef) (w 0x20ca03cc0791065 0x71c419407180e2 0x7e60fc8832838f 0x20ca0fdc1fb1065)) (q (w 0x80c41941fd83fa 0x80610088328407 0x20ca0e2c1c51065 0x7fc41941cb8396) (w 0x8ce119883283ff 0x20ca118c2311065 0x8d441942398472 0x836109820c846b))) (q (q (w 0x762107c213041d 0x84c0ea41d98426 0x84e10985e683ab 0x1cfa146c0070789) (w 0x16f419c42938c6e 0xd9c13a895e857f 0x162c23b85a284eb 0xb0e13282388583)) (q (w 0x1722162c0e9168d 0x189c5ee42cb8402 0xb3e1778872859b 0xb2a169c26d0581) (w 0x80419842cb8d5e 0x2ebc08742d5874e 0xbac13e8108821f 0x3ab474b8323064e)))) (q (q (q (w 0x8d2084c6bb071e 0x9cc16bc20104de 0x86010893c85b3 0x373a17cc0791279) (w 0x101405a430b8d62 0xc4600b8f2a816b 0xc5218bc2df19bd 0x154c67e43158af2)) (q (w 0x13a449043518ae2 0x1aec29785530ad2 0x2c03f882886f3 0x8f413b824a8703) (w 0x106c02587d88717 0x28ca025c2cb1d82 0x19ac07c8ca70b5e 0xadc2f98e228757))) (q (q (w 0x1cac3e3877d0a66 0x23409043ad8ef6 0x2124009c4e10026 0xec672287728243) (w 0x39721e2c1cb0465 0x385403243c786c2 0x37e401c889480cb 0x369c0fa813505d2)) (q (w 0xf3e522806b0366 0xee01b803b0269 0x233a185c2010615 0x72c51e43ed838e) (w 0x2d5220dc0d30b06 0x240a21cc39b1232 0x71c186445384fa 0x80417c445781b2)))))) (q (q (q (q (q (w 0x11662bc87f085f3 0x120e11d8f350135 0xcc419b81570471 0x12ae11e823a82af) (w 0xcea260c4770f21 0x8e2271c38f1382 0x244a273c20104de 0x112c2a544ff8036)) (q (w 0x141e0388c368a07 0x8ca0abc1570135 0x242229fc333050e 0x25b22a0c3930c4e) (w 0x2a6438088fd1d0a 0x4c22a2c6bb0afe 0x7e40c6413188e6 0x324a0c6c37717da))) (q (q (w 0x15fc0b189451262 0x11ce1f38d9a86ef 0x10412581c10475 0x1364378404183f6) (w 0x3d5c186830f0d12 0x4c427644d98d3a 0x9bc0fe8c9a8263 0x333c6ad8a268a8f)) (q (w 0xd2c342838b0b3a 0x1a6c301891b18c6 0x74444434b84da 0x25322bbc8990032) (w 0x246c773835907be 0x16166ef8cce8af7 0x19720eac02d03a9 0x16822cbc603009e)))) (q (q (q (w 0x8ca2cdc26d08ee 0x181c61c40418082 0x80c03e45af838a 0xb4c11d82330046) (w 0x1f6137858308ee 0x1a6c30781c50b3d 0x1cc03c800e8b93 0x17360e085d08b97)) (q (w 0x42e08580d50ce9 0x175e627872f1f45 0x17760ff812710ed 0x17362b9837d0b99) (w 0x3a2a2efc66d1d21 0x260c21645e184a2 0x134c26880150962 0x178a2f2c4ff1226))) (q (q (w 0x8e6118823908ee 0x179e7bf83170eb9 0x17a60de87610fc5 0x144a300c4b71975) (w 0x18462745138a22 0xf0409c8133055a 0x11e2304c17d077a 0x7bc46f44798bd2)) (q (w 0x179a0f7c40b01fe 0x179e48986f705ca 0x238202ec05d155d 0x24545a245e99e72) (w 0x31dc099460d89fe 0x12ae0e084aa8c1f 0x191a1f5c3eb1b09 0xfe701846b007e))))) (q (q (q (q (w 0x1684235c3df09a5 0x1a0a309c5eb0c23 0x29b2314ca2507be 0x13424146338afa) (w 0xd9c700404d8136 0x192637b89131c8a 0x80408c82f902ad 0x55e06985830b82)) (q (w 0xbe6306848f1e01 0x12043b4802f18f5 0x12cc6c38b430e4a 0x2c8446884d11aba) (w 0x17942f3402f85ca 0x2364640802f0b0e 0xbbc185402f905e 0x116c673830c8617))) (q (q (w 0x162c2cf85a31422 0x192e2c180d308ee 0x284412582f10625 0x243c23b858b0a8e) (w 0xc3a327c26f0b06 0xbf4186465585e2 0x167c2d18a1108b6 0x160c06984770b16)) (q (w 0x1c40918ed485fb 0x182220cc4190406 0x116c673460986c6 0x19ce0f48cfe8cb3) (w 0x83a33cc40b1f41 0x1afc52d4681851e 0x2eac3ba468386be 0xd1a34bc9850e4e)))) (q (q (q (w 0x1a666b28a0501d6 0x359434c8b591dc1 0x2ac419589f28d33 0x1a9e34f8a108d4b) (w 0x25aa35ac9a711a9 0x12cc33846bf85e2 0x11bc67446c985da 0x1b2e03584810856)) (q (w 0x49c545811b1125 0x1a02370c58b05de 0x147436a4681808a 0x103411146e59d8e) (w 0x17e02f8d7a881b 0xe341b2800d1681 0x2acc00683be871b 0xce608c83388dcf))) (q (q (w 0x14b468d849f0db5 0x1b6412c86d4893f 0x15c423f8bf084b3 0x1f7c24f83b91602) (w 0x14b45ea872b0ef6 0x38a429686dd053a 0x127e493877488ff 0x32ba36dc17f16c1)) (q (w 0x62c1728c490c02 0x105609184148c03 0x1fa236ec06717bd 0x3a4030872f1a86) (w 0x12dc099813901de 0x4cc07485d68ddf 0x4e40778061096e 0xd6c30040e98266))))))))) (q (q (q (q (q (q (q (q (w 0x3be0c58c0f0dee 0x107470680430471 0x267448382f88087 0x14411842399702) (w 0x14e629c85708463 0x16fa2ebcb591465 0x213a300c9af1a4e 0x1ee437c8157198a)) (q (w 0x132c1f2822910b2 0x14ac5b8879f16fa 0x1ab42d484e110a6 0x1bc62aa8553091e) (w 0x1c8e60d80b31071 0x102c05a473f9076 0xadc1f28aa100ba 0x20d46cf8e610452))) (q (q (w 0x33f442187870c36 0x154c41d848f1836 0x123c2b8873f0766 0x1cfc52f85708e7f) (w 0x1d2e2868845091e 0x160c34d81cb1421 0x288442082bd01a6 0x72e1fd848f0e46)) (q (w 0xaf610083a71c09 0x3c20081cb1075 0x33340a684ed0b96 0x297c4a586f10226) (w 0x123c2b8852307f6 0x1d2c35684c30a1a 0x12fa0a6c815108a 0x1442e5842b0802)))) (q (q (q (w 0x46410089488397 0x223a25fc4130d5a 0x1be466285c301a6 0x1ee4256868b0c32) (w 0x44c63d84ed0452 0x14b429586f116e2 0x143c35685a9091e 0xefc0c88df48227)) (q (w 0x172e25b8e71077a 0x1bdc6d983e718f1 0x20ea378cb7d1226 0x15c423284bf0226) (w 0x1cfc40a8413091e 0x123c2b8850f14be 0x44e0a6843d108a 0x2d1c2fe81bd1f79))) (q (q (w 0x1d9400b80570bc2 0xd4409c886516e2 0x154c2aa848f1696 0x2d1c63c8fbc829b) (w 0x154c5b885fd0ec2 0x2e2a00bc057002e 0x4b428543518846 0x44e2b386b30226)) (q (w 0x20da211c5ad0d91 0x205441886f1057a 0x15542b887230996 0x138424785a916fa) (w 0x1e7c39f883b0aa6 0x2dc42a68a5f0ec2 0x10fc422848f0ae2 0x53441d41138226))))) (q (q (q (q (w 0x44e422811309c2 0xa8c7488669021d 0x350c1f383e5077e 0x131c5be8e7106b6) (w 0x153421a85cb096e 0x108c0f942a39836 0x35cc7a583ff120e 0xdac68982410d86)) (q (w 0xb9448986f704aa 0x12dc0de89d88847 0x4640a244659852 0x244c7a386f6828b) (w 0x155400b8864897f 0x5e09c8c1b09c2 0x108c40a8d4f1061 0xa8c1fd8a5f1072))) (q (q (w 0x1d8c2aa86370ae2 0x1d1c3d4878b0eda 0x1e7c2a685530f4e 0x1192151cc1b16e2) (w 0x42a687a90ec6 0x108e2a98c1b16f2 0x20e20cbc19702a5 0x11964188f0d02a6)) (q (w 0x154c35d8e290c01 0x119442444c78a9a 0x108c26388150aaa 0x138415184910ad2) (w 0x5c0898c1b0c6e 0x33bc37940179076 0x512089c3590772 0xf845a241458396)))) (q (q (q (w 0x19144cf8d13014a 0x2961cb83991cc2 0xfdc1f087a316f9 0x154c2638e2906a6) (w 0xa8e09288168397 0x1d0c26984ff0e49 0x2614172890707fe 0xf9c1f285e687ef)) (q (w 0x14b466f812f085a 0x1bdc172818b0ade 0x30a423943ff9226 0x240a211c98509a6) (w 0x2f417c4465878e 0x1b0c1ad834511ce 0x32ac4b38039071e 0x186c11c40bd85ca))) (q (q (w 0x2c3a17ccf4b072e 0x2a64421447383f2 0x199c1f081570e02 0x21041da825506b6) (w 0x58426784d313b2 0x1ac42b5854d1852 0x131e41b856702e2 0x1ac44d981571141)) (q (w 0x203c0ca841c82af 0x16dc0ab82bd074e 0x10042158053006a 0x134c5bc84ad167e) (w 0x5140718d81099e 0x1acc418850b024a 0x15542a981790ace 0x131c2b5856d106e)))))) (q (q (q (q (q (w 0x15ac1fb4035802e 0x13840c2818b071e 0x5a029c035002e 0x110c42e40e38ad6) (w 0x65c42441459812 0x2940e58145108a 0x154c2b6817909c2 0x1bfc1c185550a9a)) (q (w 0x38c41c855507ee 0x138400b803500a6 0x9542114053902a 0x1bdc18283ff1902) (w 0x5c01a82e500a6 0x11742d040179076 0xd630381c50192 0x10fc20280631715))) (q (q (w 0xf7c1fe8425085a 0xb62cf859d005a 0x10b41f0854d16ed 0x15f430e85b50432) (w 0x2c7c73085eb005a 0x161c33c861b1b3e 0x123c23d402d891e 0x154c33080538d76)) (q (w 0x2962968683135e 0xb2064c0a31d01 0x2122016c6cd0d36 0x84c421802d014a) (w 0xb600b88450d66 0xb44218dfb1081 0x1d6c21a402d802e 0x63c15883f281c7)))) (q (q (q (w 0x2de430c875300b2 0x99c2a682290ee2 0x160c2c385530ae2 0x14ac5794059891e) (w 0x33a431080590a4a 0x161c24785551df2 0x20e40528b5d0656 0x174c41840598d5a)) (q (w 0x32d4424855506f6 0x1fec02c850b0232 0x1ab42b386b30656 0x5c01680a5106e) (w 0xb6422801702aa 0x154c2b580af19f9 0x2de41dc867280b3 0x98a052c57102c2))) (q (q (w 0x2942a684850ada 0x1f82052c0590aa6 0x14b41f285ff0b2a 0x1c2c2bd40af8a4a) (w 0x2bc42080591072 0x138400b852307f6 0x3a7a057c02d0c6e 0x1a6c052884308d6)) (q (w 0x274442488410c06 0x5c057802d1b86 0x21044c58838814b 0xf7c0d483591092) (w 0x134c4ec81610cc2 0x2bc6e18553014a 0xb600b802d0c6e 0x367c323846f16ed))))) (q (q (q (q (w 0x35cc10b82151416 0x1bdc48984bf0bc2 0x2062052c48f070e 0x154c6e889071686) (w 0xb9425f86c3072e 0x14ac292852d0866 0xf8405240af9692 0x2966e184d31762)) (q (w 0x2944d78bab00a5 0x27a405740538aa6 0xca44838f8c814b 0x126a057cb49071e) (w 0x2da41a38449064a 0x134c26784bf1816 0x2bc5a486f71226 0x2920a2c433130a))) (q (q (w 0x16600b802d00b2 0x261405780531089 0xe5c0a240538866 0x138402c85530162) (w 0x367a016c017005a 0xc1202cc6230542 0x16fa052c3031e92 0x39541af8b310aa6)) (q (w 0x149c297823f05ce 0x2c608c82a2815f 0x10f20a2cbcf020d 0x196c342862f08a2) (w 0x1aa405c41558cc6 0x13e40b880b282af 0x55c2b3852b108a 0x211c27888471076)))) (q (q (q (w 0x63e069859e830b 0x1a540cac2690d6d 0x211c27883fa832f 0x2fe44fd4185830a) (w 0x72e0138846838b 0x1a1466781d50b39 0x1a4c2ed860318c6 0x3e5440a41d58e06)) (q (w 0x6160c2884709f2 0x11e210ac5130a6d 0x614170421787ce 0x14b44534185908e) (w 0x7540d34219913a 0x2e4291851909e2 0x75635481851072 0x75411fc3fb107d))) (q (q (w 0x180c0aa41d589e2 0xe64052415598c6 0x3c42131c2e51ba2 0x98c41b42678516) (w 0xa2e36d883084c7 0x253c3fd85eb0929 0x98c3838b2b1ec6 0x1b3429188451086)) (q (w 0x75441c828b0016 0x1a4c3548195030a 0x6560c288390e0e 0x17ac37983591c5d) (w 0x210c2bf83e50b1e 0x148c0ca883b1082 0x13c441c87070016 0x61641f8815030a))))))) (q (q (q (q (q (q (w 0x65646c852d1161 0x19da0eac9411041 0x13c411f426386ce 0x5520c2c847030a) (w 0x6c1f841558d8a 0x333420d800e847f 0x3332145c4bd0d5a 0x8fc18242a38d5a)) (q (w 0x3c68483c4847f 0x17045e085c50826 0x1ac42c182010596 0xc961f38b18857b) (w 0x159215ec0d30579 0x331c41b4329880a 0x61619781848657 0x614197c07f108d))) (q (q (w 0x92c04a8a54830b 0x3c47d8111012e 0x34c2c1841b0b92 0x60c141409584be) (w 0xf5213dc39904f6 0x4941d3833108e6 0x9261af82488507 0x1b5425883e10b7d)) (q (w 0x35921a3c4cf09a6 0xe1e523835f0b4e 0x2cfc347868119e5 0x374a1e2c175196e) (w 0x3ec39342b38566 0xd7c53e40fb81fe 0x65c278809281ff 0x24e41c86a90e0e)))) (q (q (q (w 0x21121fbcf4b133d 0x24c0b8883f136e 0x24e42384f5030a 0x29f41d38da3106d) (w 0xc1c1ac835f07a6 0x30442fa8763037a 0x24fc12f85530a9a 0x20c43fd8c2902d6)) (q (w 0x5e451b81891092 0x210c2aa8325136e 0x61440a800b091e 0x13c441d8845108e) (w 0x13d441f8093108e 0x2946e84093908e 0x3d8c41b430785ca 0x1fec383861f060e))) (q (q (w 0x2c51b88431062 0x2cec36686db091e 0x2caa1ffc9b7178a 0x110e1ac83a71faa) (w 0x203c1c38a471122 0x2c45088d510b6 0x5842218896870f 0x229c4308813060e)) (q (w 0x1b6c5e283870c3e 0x153407f4161891e 0x58449f8a470aa6 0x2f141ff83870c3e) (w 0x13c441d8b3b0db6 0xf120b0c815091e 0x6441114307824a 0x58442241e383c6))))) (q (q (q (q (w 0x7a42dc416185c2 0x6140b0809283d3 0x30a44554093908e 0xe1e752888882c3) (w 0xf160928de710ad 0x24e42384f90125 0xffe35489d51071 0x20ea0abc1571091)) (q (w 0x210427884439c52 0x211c04983ff02ae 0x13d40b088c282af 0x6141ff815709e2) (w 0x8ea0abc8470126 0x22ba108c2330422 0xc7e00588cb063e 0x20821ffc9ab104d))) (q (q (w 0xc7c1ff80651bf6 0xc7e278884680cb 0x18dc03286a913a9 0x29cc41b406589e2) (w 0x55c2788065034e 0x19641c88470126 0x1aa405c89631091 0x24c40a82e11f2a)) (q (w 0x1fc0328185108e 0x18c40254065908e 0x80407e85c5048a 0x12e2c180d30d5e) (w 0x64a049c38311cd 0x1a840c741578526 0x34c2e241858b06 0x1b5a0c7c5830402)))) (q (q (q (w 0xb8635d88f3125e 0x38bc1848257042d 0x85e1b18101129a 0x24ca12bc20107e9) (w 0xf2e1e8825b0796 0x3a021e8c2370495 0x8dc30a43f58bc2 0x265211bc23b0b3e)) (q (w 0x26b21ffc83f00ca 0x9761eb83db04ba 0x186c2ab8f991545 0x7441b43d78562) (w 0x65c70e884087b7 0x210c77488370d56 0x1fc40a87130016 0xe9c57a825c88a3))) (q (q (w 0x3cc35588310abe 0x2a14695883701ce 0x1fc40a800b1086 0x1c4c27d883b08a2) (w 0x211c032883d0ace 0x211c040884880ff 0x2c03d408187fe 0x1bc421407b9072)) (q (w 0x1ec41b800b00df 0x2044238065107a 0x1ee42283ff00fe 0x154c14b80ff0ded) (w 0x368c247816b0a9a 0x29943f6407f8d76 0x102c247861f0d76 0x3fe2978e828103)))))) (q (q (q (q (q (w 0x3f6a0b5c0651079 0x9766e088e50706 0x20da0a8c15107fd 0x5ac03d826504ba) (w 0x210c0b1884084bb 0x1adc33d8f3d0bd6 0x2c12e86ab14e6 0x4b42828265045a)) (q (w 0x211c03d80650992 0x133a032c1511072 0x19438787110432 0x211c0a88eef095e) (w 0x5aa032c16b00f6 0x333a0b1c06519c2 0x318a10ccc630d0a 0x58c41b415582aa))) (q (q (w 0x58c35589c282c7 0x58e423807b045a 0x3bc435d8637042d 0x1ec032816b02c6) (w 0x19438783fe80cb 0x3d82032c84700f6 0x3fa469580ed1d1a 0x1940b581510396)) (q (w 0x2122032c32f102a 0x47404a407b8386 0xa8c1b487fb00a2 0xf7c3678b450516) (w 0x34c2c188310b46 0x211441c88430aaa 0x380204ac6a1097a 0x1eb45f541518732)))) (q (q (q (w 0x257c29785270b12 0x58e4c882e511e6 0x8e430682f902a1 0x66c775817482a3) (w 0xa2c408811d0222 0x17241ef88fb0d9e 0x217406985830b46 0x54446988bd1146)) (q (w 0x9540d485550d42 0xc120b5c2e5060a 0x54624785e102a2 0x5ae172816b11b2) (w 0x1ee4001822f0ce1 0x153c3ba82430c92 0xb9435d811510e2 0x153c0b5835f0992))) (q (q (w 0x5ac0a888cc82d7 0x35ca0a8c83f05ca 0xdac3b4824103e6 0xb7c07587890e4a) (w 0x175a0b5c25519be 0x45412481759206 0x9540b586bb06be 0xb9464083051aba)) (q (w 0x1dd20a8c1510387 0xa0413d417582ea 0x54440a41cb85ca 0x194359850b0dee) (w 0x2e5c483890282a3 0x62c1c7896704fe 0x62c4ad836106b6 0x2eb424388fe8473))))) (q (q (q (q (w 0x4345cb81830a2e 0xf1c181835b1206 0x33844b38289120e 0x310c11c88c7071e) (w 0x119211cc06505ca 0x2f44b381cb120e 0x20ac412848f071e 0xfd205ec1510472)) (q (w 0x311c03f848f05f2 0x150c608407f85ca 0x2d6471e8b7082a3 0x1bdc03f88448397) (w 0x311c25f407f81de 0x8e630d8f4b05ca 0x1b4c650809f047d 0x24ec0c98e6f0bda))) (q (q (w 0x331c30782390d76 0x1d643ba87950dee 0x311c30d8f4b0ef2 0x9447d5423985ca) (w 0x2f403f883e847f 0xec083407f902a 0x2d1c2a781350856 0x1554247830305d2)) (q (w 0xadc77a40bd8e8a 0x2f605e877484bb 0x163447482b70c8d 0x1dfc2478b7d16ea) (w 0x12ea13dc7250f3a 0x1d742c086710a2a 0x1ebc05e4281837a 0x2f450a84e8817b)))) (q (q (q (w 0x1abc0c7428b891e 0x63e4218841106e 0x22ec445804b1171 0x17c42c842979136) (w 0x1f74180866d031e 0x123c1458e610c32 0x10443cd875c8517 0x14e403086fd037a)) (q (w 0xb7e2478139136e 0xbe6030801b1689 0x1e040c4825d16f9 0x1d943b082df0f36) (w 0xa040de80050eba 0x123c14b80170992 0xc1417c86210c46 0x1e1c3d2425d80ca))) (q (q (w 0x35f43238411056e 0x5347d285390bde 0x5363108623091e 0x4d45a280c11709) (w 0xadc5c98b7c8503 0x1ea43d587850f3e 0xa0409780c31b0e 0x123c13d814d0312)) (q (w 0xbe431086230aaa 0xec215414d860a 0x53412e427b80ae 0x1b0c19f83410a9a) (w 0xa2c2f0854f1d02 0x536311848f04f6 0x15342a78cc316f9 0x1aec1af82490f3e)))))))) (q (q (q (q (q (q (q (w 0x17843118621029a 0x2df20a6c48f0516 0x6f4224875d0f36 0x163440d425d96ee) (w 0xc1417c825d0916 0x13a42a685530cd2 0x123c2f0854f1d02 0xe7a12ec0a3163e)) (q (w 0x97435d890909d2 0x17842aa814d0146 0xb520a6c48f0516 0x8c409c425d824a) (w 0x2112118c3050352 0x12a0a6c07f029a 0x111c5be404b857a 0x1dc05985530f46))) (q (q (w 0x62c2478b3b0a9e 0x10aa03bc14d108a 0x2f20a6c40b00ae 0x123c30d8e61106a) (w 0x3a041cf8c32817b 0x20d473080bd0146 0x2114247861b0aaa 0x2c7c22580b2817b)) (q (w 0x21140c5861b1676 0x20fc03f8077017a 0x72c5214077902a 0x23ec21d407f80d6) (w 0x2ce55b837306f6 0x12f427680e70269 0x1ac2b580531076 0x183403f89bb0802)))) (q (q (q (w 0x166441e88430d5a 0x14e03b884900ca 0x14c37b835f0d31 0x2b2a029c0770c1a) (w 0x14c41b40bd891e 0x194016883a80a7 0x1f641bd82d0805b 0x20c43fd83a7024a)) (q (w 0x6240bc85551086 0x194009883d16c2 0x4e02980771092 0x11b42a68e451241) (w 0x4c35d8b330a6a 0x164035848f1376 0x1fa009c83900ee 0x2112029c2e51f5a))) (q (q (w 0x4e03b8f950026 0x2ddc17380a31661 0x3984224854d1242 0x187c5a2861b163e) (w 0x26ec202806b091e 0xe7c19e808080b3 0x26ec4d582531866 0x1b6c2478b330c3e)) (q (w 0x211403b801300b2 0x1bdc18b89128027 0x20fa02cc2e50866 0xe43f640138026) (w 0x392c6cb4077940a 0xd8c3c1407f8542 0x1dcc3aa81930d96 0x29946b28e4502ba))))) (q (q (q (q (w 0x1ac35d807f0a6a 0x4e00988148103 0x21220e5c9bf11a9 0x41c1b742818c16) (w 0x3464689428b8006 0x27e430e84b514ca 0x3e46e083ab194e 0x1ab44f34297880e)) (q (w 0x2666078098857b 0x1bda168c4ef0025 0x303c16ac4170386 0x1bcc784838685bf) (w 0x213c1ac84b307b2 0x15c099886516ea 0x2df2180c13900c2 0x1e942b1855b165e))) (q (q (w 0x97c1808b870e66 0x1c3400e8803034a 0x4e403080571f4a 0x120424383508603) (w 0x18420f8301062f 0x4c2bb813900ae 0x19bc12f82308603 0x2c847d284d11026)) (q (w 0x225c45a82010096 0xb7c41c830111aa 0x1f1410a423185a2 0x6f43ae87630b02) (w 0x26142688db3088e 0x2dd41748fbd0966 0xc5a10ac32504f6 0x12dc10a805700c2)))) (q (q (q (w 0x20ec099813901d2 0x4c2b382310132 0x179416a409985a2 0x1ab401742158aee) (w 0x4c10a88d5116a 0x8561ed8848805f 0x4c01782319072 0x60c24085fc805f)) (q (w 0xd244ce83c907d6 0x32041da836102ea 0x34dc17286f70bca 0x134c1dc8d568307) (w 0x17ac3e542d5929a 0x1a6c2c180d30c82 0xf940c788410c32 0x60c2b382d51086))) (q (q (w 0x1204243892a8307 0x5f42b3883b0306 0xb4404c802f1092 0x55a017c83d0026) (w 0x3c409487530d36 0x159c359801900b2 0x1660328b611aca 0x1a9442780b31005)) (q (w 0x20e400e870d02ba 0x35945b08059057a 0x19400984ef0aee 0x266226889a80b3) (w 0x166009802f00b2 0xe4094cd5716f1 0x1b2c2b3883b1aca 0x1640eb82b1140a)))))) (q (q (q (q (q (w 0xbe4248013005e 0x303c08a8e4502e9 0xe635d8a6513ba 0x4e409982c50ee9) (w 0x1740c940599c8a 0x1de40ba875909fe 0x4544388e451902 0xd9c0ba405d8d76)) (q (w 0x34420abc6f71902 0x1e5c113877b08da 0x27bc3f281c911e6 0x29941b1898718b2) (w 0x331c02e41758d76 0x974418405d8512 0x19c20c1c843106e 0x3ef425981bd1d72))) (q (q (w 0x15c0308b7505d2 0x299460081330272 0x20c02c418f8d76 0x299401c88390306) (w 0x5d2113c02f0d76 0x89c01c8609031e 0x3ce434b4039805e 0xc94274827b08da)) (q (w 0x1aec532849314f6 0x1740c141759c8a 0xadc5d685e88307 0x300472283b10efe) (w 0xeb20c7c6bb14ca 0x2e945ca835f0ab6 0x22bc444804b115a 0x60c0bd8083031e)))) (q (q (q (w 0x75c02e86cd1072 0x299400985670072 0x2c4a025c02f0d76 0xb84403850d0942) (w 0xedc1c48bad0e5a 0x33464e87190392 0x12c1d98363030e 0x159c35986bb14ca)) (q (w 0x4c01781d70d9a 0x139401c817900ca 0xe6032801303ae 0xb947d68e45093d) (w 0x20ec0ba80808097 0x2d8416880130ace 0x1da017c039005e 0x1d640c982b106c6))) (q (q (w 0x1ac72281350ef2 0xbe017883c8073 0x7c41748a911d21 0x1d843b5860f168e) (w 0x18405187751d02 0x186c09c886500ae 0x1204243840280bb 0x17203bc835021a)) (q (w 0x159c03b8865047e 0x1fa202ec61b00ca 0x20609c805700c2 0x5d657d85210611) (w 0x19942d984210271 0x5ee30d88350106 0x3a430d80c90101 0x8fc0ba40e982f6))))) (q (q (q (q (w 0x186c02e80e902eb 0x22d202ec02f0026 0xe7c38040e98aee 0x324181866905ce) (w 0xca20bdc61b0472 0xe3c7568aa50d82 0x1ba42da41838c36 0xed4473418f8b66)) (q (w 0x63c33686650606 0x38fc3bc87cf0306 0x1dc30d817b0307 0x3a20bdc0650ace) (w 0x5d40bd41f189de 0x186c0c1417b8c36 0xbc0bd80128307 0xb9c0c7417b80ba))) (q (q (w 0x63e06483030cda 0x1b0418187a9037d 0x20c24084870cd2 0x186c0c78241106a) (w 0x2644604083998e 0x186c0ba80828133 0xbc02e817b02fa 0x20d421089fc80bb)) (q (w 0x21941b18239073e 0x29946198e450272 0x57c61940838d76 0x5ee14581bc82bf) (w 0x1d543a9875f0e82 0x19b42058193060a 0x20d474289fd0926 0x29946198239073e)))) (q (q (q (w 0x186c49d85ed0d76 0x63e722815f0106 0x1aec53285410305 0x1740c7815f0106) (w 0x17601780130ace 0x1fb2041c40b03d1 0x186c0ba41838192 0x186c041818282eb)) (q (w 0x1940ba856700ee 0x2a8c2438d1c8307 0x3ef40c182b119d2 0x1dec39887e7020e) (w 0x5d43f680a30ef2 0x20c4d5806b026a 0x1942b380770c36 0x1dc0ae8d6480ef))) (q (q (w 0x174017801316c2 0xe40c3839e80ef 0x299403f8b611c8a 0x30cc4d586bb02be) (w 0x159c02e807700d6 0x484017c02f0026 0x3f5c393403980ca 0xf5c6ce405d8ed6)) (q (w 0x43438080a3073e 0x103c33686650606 0x1574509817515be 0x8ac30d85611c3a) (w 0xbc00985670072 0x39b44af403980ca 0x1942ae800711e6 0x14d453e86e480ef))))))) (q (q (w 0x124c0338a7b09d2 0x96c1e840838d76 0xccc1e982f50147 0x1abc1008839074e) (w 0xd64041883706d2 0x159c2ae855700ee 0x210c0328e45000e 0x278203bcd2505fe)) (q (w 0x19400389870f8a 0x1dc08089630be6 0x39dc50240778ace 0x1d5c3ba8ee10326) (w 0x107 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8120885333),(5,2040039),(6,100609676443681),(9,131956428963893),(11,7933054781343073214504),(12,139103321989175),(14,139103321989303),(15,12913153244445148815390),(16,7932924201697455186054),(18,12953264180),(19,2039910),(20,562985690569449504),(22,118211727859765),(23,8855121764652123856921),(24,9076766458802043297844),(25,3394583760066339667993),(26,596757225082654595988977983528),(28,8855121770701249749017),(29,4764934151),(31,309519165960628739777614954540),(32,70124560519167615516966952),(33,614090803521155618943298601000),(35,14295441528),(36,108310284689493),(37,309501634506926831464012259336),(38,70126183936238790938525736),(39,127008962437172),(41,3578916077418968252441),(42,391835709717291015),(44,37780887425018749184630809),(46,982955220793479184595938246662),(47,391843406902665221),(50,983093),(52,558512880690389039),(55,1035928527998689367),(56,79723788034088),(57,84121834545192),(58,77379554053181517744054305),(59,557110800779707656518978830361),(60,84121834528808),(61,15101247612),(62,596756922851037540202156818472),(63,549501280100622344),(64,2213848004917117321241),(65,65799077941342380843423695846815023129),(66,4612194986215491715130),(67,1139543211977056444),(68,10133774361),(70,139102516093015),(71,1139528365683712054),(73,105011548659815),(74,2821370976740063099802226280759067392312934425),(75,7637807818416556523665),(76,1013427572224737344),(77,1044926384022028328),(78,68177841938519),(79,508963388916408345),(80,4612077873380773568558),(81,106115355779112),(82,4575080795294293966894),(84,16980386005),(85,508963388580618265),(86,1080990366620950593),(87,37783064370529967754616873),(88,968374535332282392),(89,1153060605781074065),(90,3800484189480541011972),(92,1139547611433148456),(93,37782658537652899971448862),(94,609131486839352852613479792665),(98,959370085729984564),(99,51132458631176),(100,4575287961427445661740),(101,1842040971433844782),(102,563006032876912693),(103,990912328974688415),(104,14161494171),(105,128108608659496),(106,84122639949876),(107,117107988783156),(108,84122639835188),(109,117108257234996),(110,117107988668468),(112,4132570628148563394604),(113,158885470650444),(114,302091223272010553594334265388),(116,1013426472713093184),(119,3800466164085841895449),(125,1787959290716413956),(126,74357793388417197140197542),(127,37782510950185111554211884),(129,14905478154053365456928),(132,37783064393052364340650006),(133,74357940782199408543555636),(135,36876369830154420143587344),(136,1139516821147476115),(137,633901772789281669218575032353),(138,67073900716079),(141,81922609545268),(144,5608368711288796930101),(148,37480869804606461481189382),(149,10268180532),(152,5192905997880644498999327881298070),(157,9335137992515239993397),(158,37480722248666069948809260),(160,1098968478965194804),(161,88859811120687052333850660),(162,688325795298475687249015136274),(165,1031430429486719028),(166,56630217744391),(167,1139516820543406132),(168,222659494027334),(169,1139543209829204127),(170,5192923329948073403046525343760559),(171,2535553757755926785545788618645508),(172,65893320078456071595901070),(176,1008922871542317148),(177,2535551293664018793779729302724626),(178,9335137995816192155860),(180,16711868440),(181,168797002947956995498287926625187227811844),(182,136903559790678),(183,86871619674145),(184,123155503390753),(185,4685749185468232741331510697033750),(189,397495997264963553525851135017966163402758),(192,292768063391260689),(194,8707903660213207859240),(198,9076667382909312073768),(200,6912614447),(202,9298239993615932465245),(203,1153058410315161640),(204,16644751572),(208,15101231257),(209,563012082741207105),(211,125358553079849),(218,37783064352511172675223568),(219,143617669058218433890434039812),(220,62129319690278),(224,95118829191208),(225,252570295752620836718301741081),(226,9076622338665963839638),(227,90718635196456),(228,68723839303727),(229,1035945570361876582),(230,8449577165794013528116),(231,125905692565556),(232,2068966729309031234143860690321414),(233,125905155432500),(234,9298113859840010592280),(235,15101239382),(236,1026915284114505769),(237,8412152194057900466201),(240,8388993063),(241,56628003282952),(245,158475065629483205501621837831),(247,56628540071943),(248,1013428121980534848),(250,6778429445),(251,4612100384781706362926),(252,100617059360808),(253,96218475716648),(254,127005338427432),(255,100616522227752),(256,127005875298344),(257,127004801294376),(258,1031427681042202664),(259,16948752297899146146178560586592354308),(260,125352715100252),(262,819750800901324841),(263,1035923583015108649),(264,70126183859674299409661992),(265,1117024664621465641),(266,123708011151414),(267,37783433372961038712348712),(268,77380587593332633129156772),(269,1035858153616736281),(271,138552692973628),(274,626470506219318860588716105780),(276,307043285955912527111399260236),(277,56630687752217),(278,136905372803112),(279,1801487135586017298),(280,123703380148278),(281,1044931881714614312),(282,8560081975006121230376),(283,343045172178530189379176508700729241829416),(285,1044931881580167208),(286,132503030833192),(287,62129789444141),(289,220455974060076),(292,1783494176009527342),(297,563003284097769497),(299,596757225156310956347804008488),(300,68727664771117),(301,106114751782952),(303,106114751537192),(304,10603716663),(305,68723033874473),(306,132504104607784),(307,52896408282395678191190056),(308,136904835899432),(309,70126147164345635039248436),(310,132506789388328),(311,132506789404712),(313,132503030603816),(314,562979093499682824),(315,132503030849576),(319,35737819283488),(320,117662039375993),(321,633901772605174573083967873064),(323,12819341489),(324,563006032876855349),(326,4612231016112089391159),(329,9150684064770681020433),(330,8892375605649576943782),(331,37783101291036414134624281),(332,1153027618150424628),(335,103908211294240),(337,1040449725516734599),(340,1835095),(345,508963389251592209),(346,2039832),(348,2211010453760302005698900166688792),(351,9076829514694921470004),(352,8560320698773867495464),(353,8892375584755567099944),(355,1139543212245393585),(357,8560329705973257527336),(358,67077122310191),(359,959370087005102132),(361,8892362092100639424552),(363,72846303851798961427906600),(364,72846303851792363083071528),(365,77380144655278989489987729),(366,1098981675117879348),(375,12282388532),(376,12550823988),(377,12013690932),(380,508960086690045957),(381,88514981249040),(382,72544072604080680148041768),(383,3763527634444456624153),(387,69521167583577417905856553),(389,8523364136589279526952),(390,103365100077108),(391,1098981675118133300),(392,46733942235141),(393,1098976176620339252),(394,7859159749997756579892),(399,14430150776),(402,46734613094405),(405,100059115151385),(406,807167736395668423811933470726),(408,104465886920854),(412,9076766462650870865972),(413,4612190477665109000252),(418,32989308706842),(419,309521886191364397971525976108),(421,633901773564567417596147302440),(422,67626475364429),(425,1819522973162725429),(426,9298113876332685008950),(427,3763572675938422685721),(436,88521356869648),(438,4575067281746565644332),(439,1677901829),(440,1040449723704950919),(442,139100906020916),(443,307042983466207710022134759492),(444,37783101264018117254135852),(446,139100905906228),(447,30238650343441),(448,16710942744),(450,8560329629548272869401),(453,132503634845736),(454,6752071343057886617641),(456,1031441424602669108),(463,19345137664825822487609374),(464,1044961021926613044),(465,7932955736241568268447),(466,7932969247040047595572),(471,1085494519158989007),(472,1769983376590487596),(481,9445872497398072909877),(482,554662124114843076775297548313),(484,55531981676597),(485,76473561092631298334531624),(486,563017029805154349),(487,3726485526409218695193),(497,68726255362056),(500,1121501866774675520),(502,7859137218253643218984),(503,2662693),(505,609138438938087785239549386760),(507,279807697290302656838843564048),(509,138552692973661),(518,26391030841349),(522,9076766473647597805703),(523,30831297996714905113403396),(524,8523364123394603802664),(525,1040457422299242536),(529,3394583739722824458246),(531,37781330187408915464192025),(535,1567320846489067599),(538,224306412503116),(539,123160135106767),(540,60476830769177),(545,116556621979745),(551,8560329642743888797721),(553,33551454891329966674599942),(554,563003284970283025),(555,846760851511083048),(556,9076757451601110794292),(558,14228693133),(559,20771662165439751099645084773223088172),(560,60477300727830),(561,68726255534125),(563,454910296910757896),(571,125905154768936),(575,37783064370525570110726185),(577,70126183859667699789512744),(582,1098968479300739124),(592,123709689569425),(595,60477502054422),(596,1121500773102043188),(597,8892375573758436868136),(603,35737685041184),(607,4575080792545649139758),(608,1031424929914322984),(618,1121499673590276148),(619,1085491218207727668),(620,9445872493555956875316),(623,1153027619224346784),(625,563006032876896311),(626,14363033721),(627,8892371075659052679208),(628,67077793251375),(629,508950742720446496),(639,37936842579973),(641,33853944789828779494457388),(643,53198639737299335484858408),(644,16711950420),(652,1139543211641413805),(653,46734747738117),(654,3542193746401240399948),(655,563017027993190445),(666,563017031214538760),(670,139103053717710),(671,609136623999638260204197675048),(672,68726389481519),(673,8389238854),(674,37782732347149391365619756),(675,9076883578784056729640),(676,391854952915779628),(677,33853944789819433645621292),(684,391847256132993049),(687,106113677393950),(697,16980549684),(700,16443416628),(706,77380587593332633128894628),(709,16443547700),(713,309518863544602810942260191254),(714,55529901105197),(715,626470506440724837014913581108),(716,16979533911),(717,8892393618947298459688),(722,117110606028852),(727,8892371100950303449128),(733,1248992830779410936190444986435887475871432728),(734,1031430430359216180),(735,33853944789827131569438764),(736,8560329705974398378119),(739,55531042119757),(740,9335097462319832473640),(742,1139511322648936488),(744,1098981675453677620),(746,74357940741653817556369460),(748,1121496923536261172),(750,968374534258720808),(751,88255274626574772458553348),(752,62127776178221),(763,1153058409375260724),(775,1787959292192882713),(776,8707908163809546305621),(777,8560320664683168890965),(779,563017030409297997),(788,70126146885093315647807548),(789,1153060604707446836),(793,9003056068988899270755),(801,508967235394977837),(804,37782621459499023270739972),(805,76171182113334440822734888),(806,139100905914420),(807,74357830277400644479778856),(808,1117010369560707136),(809,9113736533434378256436),(810,1098981675722113076),(812,1135039063399112893),(814,4888650045273899197649841059971124),(825,56628070391815),(826,74357940782199408342237236),(831,1139547611097506004),(840,1107986125392363572),(847,124807187562548),(849,124805576818740),(851,604184865318366874887982850100),(858,76170812696472137985499161),(862,8389353532),(863,74357940935341591244529716),(867,9335083949869669654580),(868,549493036313665555),(869,508950192964575257),(872,968380035038961716),(878,277313379838514095941587451913),(879,106115556671540),(880,69218936119666560752844852),(881,117107988676660),(883,55312968442330208312623145),(886,1121500773101920308),(887,2398315445653407522841),(889,1153060608667254972),(891,4026982453),(910,7933059301438864654366),(912,30239120154649),(914,216055242866692),(915,218254266122244),(916,9445872513898734166068),(917,213858904293420),(919,222652312633348),(920,3318039),(921,224851335888900),(922,4787215711312250152694669764755508),(923,3350793),(924,9335178538107838930996),(925,968358592548855860),(926,9335137992517052784785),(932,1153060608666992819),(934,33853944789827131770781740),(936,3350811),(940,3318049),(941,3350817),(944,3252517),(949,3252519),(953,216057927548972),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(966,84122639843380),(967,56631627014151),(971,3318085),(975,3252551),(976,3285319),(980,222657145061452),(981,217709342736460),(984,27204004159657834113449988),(987,3318097),(988,218259904036963),(989,224307217989731),(990,216060880781411),(991,222108194734179),(993,4575224926977527496780),(994,3318109),(999,3318111),(1000,135802303840308),(1003,1031444175731146949),(1005,1031424930250530868),(1006,62127776047141),(1010,68723839295520),(1012,2213848004917117108228),(1013,9003002018100078477460),(1014,2213848004917117394950),(1015,9335183005420361007156),(1018,15906349181),(1023,15101239320),(1037,30830929201459865328386116),(1062,74356870952051293712228360),(1078,35738289020960),(1080,68723168157741),(1083,968374536339898420),(1084,15101255764),(1085,562985691710398512),(1086,7895918115861831000198),(1089,9076694401206528942132),(1094,463921344858931271),(1106,33539064520726),(1113,116556286443604),(1133,68727060734029),(1137,9187586566722411831348),(1139,67077793439806),(1140,53327991848977),(1141,67624126308374),(1142,34088551882774),(1143,1787951594135035921),(1145,8389361724),(1146,16711852119),(1148,9297884160865784561694),(1149,106115691282591),(1151,3542180233402932363294),(1152,562985691106394148),(1153,30829748429675369062522886),(1154,2535581003922877761965156278419502),(1156,8389509182),(1158,84122639433780),(1159,1085494519158644788),(1161,3691421732),(1163,9335174032859749425204),(1165,9445872508951536042172),(1166,37782474043190564507598878),(1167,1153058410315260133),(1168,3320765255823988736044),(1169,1139543212379906212),(1170,647176),(1173,3542162218454667067422),(1174,74357498236005664011919492),(1178,29017392893580632616345623),(1180,15101255704),(1181,68727060938860),(1187,77380587354569826074599492),(1193,9335137974922853712048),(1194,68727060881509),(1195,37782732234544006310494239),(1196,100615582834820),(1197,35738154885152),(1198,508942495712092192),(1199,8389492796),(1200,3320765255823787294745),(1202,35737819299878),(1207,9076870067983295496291),(1209,309516142465384498046771232799),(1210,109408185655304),(1211,33854018585810625662386222),(1212,35737349390367),(1213,83572547723273),(1216,60480052191239),(1218,6174711827),(1220,76473561092628545931092036),(1222,12483657775),(1225,12913274847133182836766),(1226,1753185),(1229,56628540219439),(1230,34088551882790),(1231,279807697290302658488111005712),(1232,391851654649405462),(1236,9003096602489420095684),(1237,463901001746030617),(1239,8389492828),(1240,22541666271237),(1241,1026926273861558336),(1242,9445602264932790042685),(1243,62128917282848),(1244,43985163067417),(1245,508960088904769561),(1246,563017031214440493),(1248,563012080190849079),(1250,55531511914578),(1251,16712114228),(1252,15905824860),(1254,130300517498972),(1259,30239925461017),(1261,3800308532600386084889),(1265,7932969247040450379935),(1268,55529028624425),(1269,38487470710809),(1272,277332120254906584634660798468),(1273,1026920776303419446),(1274,68727664648261),(1278,56629546967087),(1279,7121298999746992791697),(1282,26391030841369),(1284,11953940565910712549380),(1288,73753035317191154599231637),(1289,62129319985239),(1291,77380587633869974691758132),(1292,67627213692996),(1295,125352715100269),(1296,55531042111558),(1297,819741999438700567),(1301,16711852118),(1305,30240126844950),(1306,9445854496202494361654),(1307,105559626096665),(1308,116558836539476),(1313,22542136057878),(1314,454892702174330905),(1319,131945757810729),(1323,1294433),(1326,33854018585804027250196524),(1335,35738154696735),(1339,4989997707412391031999718294200452),(1342,37783101318059662709833774),(1344,105565935476894),(1346,463918594066292761),(1348,6778691620),(1349,118209782145156),(1351,62129319895078),(1352,60480052568102),(1354,1107994922022486151),(1356,4095641104608263618604),(1359,495452588557656105),(1361,62129655570480),(1362,62129319755838),(1364,255033179546553311831286497284),(1371,1153027620096696465),(1374,463901000940683289),(1377,9445872513900143747260),(1380,9076843046387410083975),(1381,74356870952051294316265497),(1384,8892371100950437871782),(1390,9445818439364641030196),(1397,11953940565911451246596),(1405,3557171245),(1406,9335151509363249086587),(1409,508942494772486169),(1411,9445746381770133438623),(1412,116558434312327),(1422,283760315320401964),(1423,62129789829217),(1429,9187446928742395822239),(1430,508960088569397265),(1431,3320796782121629925382),(1433,563012081197359145),(1435,77380513806358535904559166),(1436,279801652587390578101906882564),(1440,508942496047636512),(1441,3136320334185749331972),(1442,62128917086216),(1443,218254735982601),(1444,30240126918697),(1446,463924641380319239),(1450,279253416822431769),(1452,1787959290313760772),(1453,5192923329948073421049376833667134),(1455,14295441504),(1456,2751725593),(1457,499953440211329074),(1459,98531217821735767957897222),(1464,26575904844),(1466,25993897505195122300600324),(1470,12027736550504988786756),(1472,34088551653395),(1476,391851654649405465),(1479,968361341193601156),(1482,68727060865116),(1483,3691388975),(1484,454910296977645593),(1486,436884902009823257),(1488,1787951594202193945),(1489,68727060865084),(1492,2361457992901419450412),(1493,68725651234869),(1494,7583948848),(1495,8187682863),(1496,745557),(1497,277317913642401565425711497232),(1498,77380144848943668265959486),(1500,33853465129440271045066768),(1502,59380406648917),(1504,118209782268051),(1505,33852284393686771224117264),(1509,22542136057861),(1510,463909248888660009),(1511,56631425687559),(1513,68726255427661),(1514,68725651284027),(1516,6913015887),(1520,59380540940356),(1521,475422778704764485921533329460),(1523,55531578957860),(1524,609123930057148844314129145864),(1526,106115557081140),(1527,9445602263833748308143),(1531,6107603012),(1532,105015642783903),(1534,9335151509363249086651),(1536,68727060865109),(1539,9445872508951535780027),(1541,8389042221),(1542,14646899459703970086918),(1544,27179884620),(1545,3579010654109580845060),(1547,495452588222111785),(1549,53332018831392),(1554,1108003719927218247),(1555,9076843046387409870887),(1556,6778749013),(1558,8560329699925943435414),(1561,68727060881470),(1562,508966138433806377),(1566,647236),(1567,6510207044),(1568,68726255534157),(1570,15906611325),(1571,56628540227631),(1574,2089231806845254059076751080964100),(1577,14027382852),(1578,2535541388028047405901083754987552),(1579,88255311515560969450618884),(1580,563017030878896181),(1582,14362288213),(1589,2515268884362967553689804870402126),(1598,35737819144217),(1600,3691192327),(1601,9003096605238333579428),(1604,100615985488004),(1616,62126970576913),(1621,35737819299862),(1623,53330676228118),(1625,499947391085232153),(1635,30240126787609),(1636,549501283858915383),(1637,436884901674221599),(1639,9335137996365948010660),(1641,35738154688537),(1645,1157557610485874752),(1646,35738154885168),(1650,37782068178787746623897644),(1651,1135039063399170237),(1653,8892344059559316553780),(1654,104465886683271),(1656,9335137994716412084412),(1659,86871619936280),(1662,1837521980522930254),(1665,125354929586273),(1666,1139533865389334624),(1669,139103322218702),(1673,3320765255824324354092),(1674,88859848225856477404135430),(1682,1294423),(1684,37783027504065619404734508),(1685,56630687997974),(1691,4362559541),(1693,77380144848943670346776751),(1697,1819489987679658030),(1710,55528894382085),(1712,75566940623003356736667826),(1715,47832447131673),(1718,56630687506451),(1721,33539064520742),(1725,47832447000584),(1734,88255274414892394825711620),(1735,30829305680793252013326340),(1738,62129655259183),(1742,17531416839961858464342022),(1744,508963386433019926),(1752,7584186447),(1765,454892702644117512),(1766,9076870068535266394247),(1772,9445746381770133381279),(1773,463901001410486280),(1779,35737349382169),(1781,77380587606836832525320352),(1791,436884902143983641),(1793,68726725238869),(1797,26391030824985),(1803,563012082741026871),(1807,508963388580618281),(1811,17531453733450004876681220),(1812,68726255525973),(1813,14647174208971610841094),(1818,68726255476821),(1823,7382507579),(1824,1107989974220161063),(1826,8389091381),(1828,43985028849689),(1830,14646962515047495122948),(1832,508942496182009897),(1833,8389492827),(1834,68726724976693),(1839,563012080190865453),(1845,105007723020320),(1847,563017031214809165),(1849,51132995616845),(1852,62129319690299),(1855,67627347927078),(1856,4575080794195117850668),(1858,56631426015279),(1860,37479061875055254760251436),(1862,47831507476487),(1863,37936372719621),(1864,88255274473445787856863236),(1867,563017030409134125),(1871,9003096605238333579460),(1875,68726725025851),(1878,67077591801911),(1881,67077793480751),(1883,1819484489450373164),(1886,441397847553171506),(1889,9076667379610442629270),(1900,132506252427473),(1903,1035875748755726361),(1904,1783487578738401321),(1905,13429788191944442880044),(1906,1783494178157273166),(1908,463918596079673369),(1910,4575224925327924543566),(1912,8322211925),(1913,1157564208629153856),(1916,508966136890007593),(1918,441397847553171511),(1919,13429734148748914294845),(1925,79169199546393),(1927,562985691710447648),(1941,46733941866501),(1943,123158187925568),(1944,100063947268149),(1948,37782363340203724858834988),(1957,7382458423),(1963,139101174472756),(1967,851278742642139177),(1970,1139516820878950452),(1978,8523265057399156080806),(1982,35737282355232),(1991,3320765255824458637356),(1994,53330676359193),(2003,4362280977),(2006,29140413915141),(2012,139100905013300),(2014,3557064723),(2015,3726535069854014488582),(2023,9003056068993060733037),(2030,103908211154969),(2032,59380405968901),(2036,463918594938707993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c502827910f5 0x3cc02e87751dc2 0x359c746813501da 0x1dc0358b6104c6) (w 0xe7a02ece450ace 0x39146198c0b13fa 0x1de02e8297080e 0xd8c181866d1425)) (q (w 0xe402e856100ee 0x64a009c02f0026 0x4c422402f81c6 0xe6151800e8027) (w 0x242202ecb490095 0x4d203bc39f01c2 0x1bba041c13902ba 0x27f448440e38322))) (q (q (w 0x150c6058a991242 0x3914203855d0aae 0x4e009881481e7 0x357446489231185) (w 0x19c09c816b0312 0x6a464086f705ca 0x124442641019226 0x12f4356810d8312)) (q (w 0x57e033883d107e 0x2124418870b0165 0x210c663815f0ff6 0x3e9c08040b38026) (w 0x20141ab880a8203 0x26746b98e8882bf 0x9cc11981dd12ca 0x9540d4810102be)))) (q (q (q (w 0x9bc17286f71226 0x20e41ab883e82bf 0x5c45d40b38166 0x22a20b5c065118a) (w 0x5d603288ab002e 0x19440580171011 0x230449188b88307 0x63e03280170386)) (q (w 0x23ec0b085230a31 0x3bcc49182db1186 0xecc0c788c910ae 0x57c1ac816b0026) (w 0x244c08081a90306 0x331c059816b0dee 0x62409c40b38026 0x2cc41b410180ce))) (q (q (w 0x25d20afc1d70167 0x234411a8c2d00a2 0x267401a80e703ba 0xf641c188fb0646) (w 0x1bdc48983590352 0x4ec074886111f2 0x159c1d9871504ca 0x251a01ac26f05ca)) (q (w 0x26cc44f84d30792 0x33c3fe416181d2 0x342c21e838b04e6 0x3e9c0ee82950466) (w 0x21c491816112ca 0xd413782e50e12 0x6a437b8359198e 0x9cc11940879226))))) (q (q (q (q (w 0x3e9c4b2881303ba 0x244c0d48087114e 0x331c01a826f05ca 0x4c41e815f1086) (w 0xdc201ac8370166 0x8cc01085c10d1a 0x80413782650586 0x1ff2043c8390043)) (q (w 0xb5c16c823d04ae 0x39c5ba8fbd0352 0x4cc028805700c2 0x9bc18c81010272) (w 0x2ce043883f0316 0x2cc067c555107d 0x20f401a80131086 0x20ec1e188408167))) (q (q (w 0x342c384834b0e12 0x4c1378201052a 0x2cc42184ef1092 0x194090883d006a) (w 0x7742008ad0806b 0x6a41ef822113d6 0x1a6c30189231d3e 0x54c41840b380d6)) (q (w 0x54c4f4889e82a7 0x331c0298f9502f2 0xd4009883f106e 0x1ac5e5820680a7) (w 0x54e0d98fbd148a 0x1fec4f18f5f156d 0x62451b870b1062 0x29140ee815302fe)))) (q (q (q (w 0xc6400980b31082 0x4c0598053107e 0x14e41e8843006a 0x20f427780b3034d) (w 0xd4009884300a6 0xd603281211092 0x19c4117800302ad 0xd7c12482430f72)) (q (w 0x45443882e50dee 0x70c0b140538d76 0x1324029412181d6 0x240c01e815080a7) (w 0x23b4519839706a6 0x21c426480530242 0x14e35d81150512 0x244c2968c810845))) (q (q (w 0x14e438805302ea 0xe5c2fc850f1239 0x55a090ce551756 0x14c41f415183ea) (w 0x20f2029c837006a 0x94c043c843010e 0x198c2c68c5282af 0x8f448082cb0a96)) (q (w 0x95c171868d049a 0x17ac22581250746 0x3164479838310ae 0x3341ca83930712) (w 0x8438d889d06c6 0x231445b826f0402 0x18dc359805302ae 0xd435d86cd0026)))))) (q (q (q (q (q (w 0x9d402e402180ca 0x8401a883700d6 0x2ebc0f0822280a7 0x2bc5d5405d8d76) (w 0x9d42aa825300ee 0x1da057c06b00ba 0x17413a80779c8a 0x57e31b815780d6)) (q (w 0x14c18c80af107d 0xd400986370042 0xc4423484108043 0x20ec20b8c81064a) (w 0x45443883b10f3a 0x542029c0350d76 0x331c2b380530242 0xd401086bb022a))) (q (q (w 0x20dc41e802109de 0x14c043801280a7 0x2be35d8216810f 0x10a208ac63710f2) (w 0x16345a38fbf0076 0xc243ba854b05d2 0x112c0e48c0b0606 0xd8c47986bb18b2)) (q (w 0x106c64482568077 0x14ca090c26f0b5e 0x1dec3e381518d7a 0xe2409088b91d2e) (w 0x22a445d8855019a 0x334c22580af022a 0xd8c62c88f30392 0x4c31b8053010e)))) (q (q (q (w 0x842b380350d76 0x18dc02580768043 0x4c195805d04ea 0x3cc4010806b006a) (w 0x20c0ab404b806a 0x1ac01a80130c6e 0x14e02583190042 0x152c6e583b702a5)) (q (w 0x334479844b0712 0xc64029836318b2 0x1ac13a805d0096 0x1aec00986370042) (w 0xbfc41b4021806a 0xaa4010404b8042 0x8cc6ec883080a7 0x994421826f0402))) (q (q (w 0x14c2b088390e2a 0x12e00980210096 0x12c2b08d6702bd 0x860098021006a) (w 0x18dc01dce450075 0x8601a80130042 0x18d201ac0670219 0x198c23a853d02aa)) (q (w 0x1a7413686030cb6 0x15343d88efc8097 0x29418181f51702 0x15fc5a682e5097e) (w 0x2124385804b1082 0x13241728c470b52 0x4c00b883904ca 0x20fc41e80650042))))) (q (q (q (q (w 0x1c2c1418836802f 0x20c441e884904ca 0x9b42c2404b8026 0x5c025883880a7) (w 0xd641ee4017819e 0x331c09d88f90dee 0x8541328cdb0ace 0x5e41c80170026)) (q (w 0x1512025c35f0ded 0x15fc62086710972 0x1aec1b78aa90c92 0x1761728c4710e2) (w 0x12142b7854b135d 0x4bc27f8d5d085a 0x1dd4307805d16b2 0x12c43882e5188e))) (q (q (w 0x1de2a58e528097 0x10b420284890f52 0x64c27f8d5d0852 0x1d643078b59025e) (w 0x39143bc877500ba 0x331c43882e5188e 0x5ea025c04b00bb 0x26bc24285f9029a)) (q (w 0x1d844848d291822 0x1de43ba839f0e62 0x4d2043cc0b1c8a 0x1dd43988b47028a) (w 0xc1433682cd0ef2 0xd641e940a59f7a 0x242433683830606 0x2940438627059a)))) (q (q (q (w 0x12c13286bb05f6 0x391408080130c6e 0x155400b80211816 0x31041c189568097) (w 0x3ef40de83d30afe 0x1fa4397876106b2 0x302c72287790eea 0x21e041806100ae)) (q (w 0x296313839d1211 0x302c043817900b1 0x12c41f4059814a 0x159c31b805c8097) (w 0x17ac76c8bb480bb 0x18942b2850d1ca6 0xe7c3bc89090f9e 0x26d2043c5670d76))) (q (q (w 0x3a1433683030abe 0x21c31389090706 0x302c72287150ace 0x21c1328058810f) (w 0x4c025805d04ca 0x5e41c80170042 0x10a4202801f092d 0x1f3c5a384ff085a)) (q (w 0x3bc3ba8c4d0f6e 0x2e0412a835b1a86 0x331c1c789130dee 0x7e7d382e5188e) (w 0x15fc5488b631bfd 0x1d843bf8e910576 0x12e3ba87731b3a 0x1660c883931bfd))))))) (q (q (q (q (q (q (w 0xd6c17480c10095 0x3e9c2aa808116ea 0x15c25b8133003e 0x1640c5813900c2) (w 0x1e3c2ef8bce8097 0x2d1c09a81070002 0x21e441f40578ec2 0x3a4468a80b500b3)) (q (w 0x15c001800505d2 0x1dd439887610ed6 0xe00b80210ef2 0x1b045ec8eed00b1) (w 0x1a438086650cce 0x4c31b804b0c4e 0xc03280170042 0x4c31b804b003e))) (q (q (w 0x20f401080171a6e 0x5f40718de68007 0x5bc39e8848800b 0x133c291801f9e16) (w 0x4c41f84ef1076 0x20f4181866f002e 0x140018361096e 0x18dc01080170096)) (q (w 0x18dc00b803b0026 0x23c44b40038026 0x194079809c800b 0xe0108003002f) (w 0xb9c0c88afb1d01 0x6c47d68e0b0612 0x3af201dcb610316 0x12e0648e810b56)))) (q (q (q (w 0x3ef406083030356 0x4d401d8b7505d2 0x5fc03581e31356 0xee2058b610316) (w 0x88c02bc5b11211 0x39141318bc3073e 0x1ac0f189ab0076 0x2d840c5817f0202)) (q (w 0x6ac57d8e0a8077 0xec2b689b880b3 0x3045ba403b96c2 0xb9c7d6804b02ba) (w 0x1fb409a8b611d02 0x1ac0f180590816 0x264c380404b9356 0xee43e78a050b62))) (q (q (w 0x12c0be8d43076a 0x2d8420584050fda 0xec03581e300b2 0xc0c3368bce8097) (w 0x29c111405d8fda 0x19c43ad85ad0326 0x23fc57585150f32 0xd0c7d6815d126a)) (q (w 0x324740862505ce 0x17401d83cf16c2 0x4d402c89ab03c6 0x27ac4dc844100d6) (w 0x10bc4c240618096 0x3a3c3938a09092e 0x1e5c3db87c50ce6 0x34dc6a183b90eea))))) (q (q (q (q (w 0x27ac22080611f4e 0xf3c5b0804b1372 0x26ac0f1805d0076 0x12e035813500b2) (w 0x18942b2843100ed 0x1de41cf87010f9e 0xd8c1af80830d76 0xf3c01d805d0096)) (q (w 0x1ac09a89ab03c6 0x84009863700b2 0x205401080170006 0x47c17b8ec28007) (w 0x26445b40138d62 0x8607488aa802f 0xe8a01dc4ef107d 0x234074404b97f2))) (q (q (w 0x5e6828017000e 0x15340428379135d 0x113c14640599212 0x27d42fc8be080bb) (w 0x1a625980c280c3 0x20f403bc4f70005 0x2d7c0014081907e 0x19404084e109ca)) (q (w 0x13cc14040658a9e 0x21e13e89768103 0x2122032c0651079 0x14a448e408f8b32) (w 0x13cc01640998a62 0x19403b883f0006 0xb630d8c168007 0x1c92032c11908b1)))) (q (q (q (w 0x16ec3a182a7081a 0x102c17580bf020a 0x2f343138965064e 0xe3c60b862503ce) (w 0x11e040804680ef 0x92c040c0030d7d 0xebc2a382d30fae 0x162c3568583121e)) (q (w 0x39e41b640a58006 0xc1c78b9d06ae 0x229401e8b38815f 0x2e245c083270c42) (w 0xe3c2538cdd0aae 0xf6158805f01f2 0x17e3718141001d 0x339c11b85a51259))) (q (q (w 0x61420d82c108b6 0x162c356858301a6 0x136205ac00308ee 0x11c40a40bf8e16) (w 0x177437184c08183 0x1bd426e83148187 0x5c41de40c98006 0xd642778fb9071e)) (q (w 0x333c342868d0192 0x11dc301859b04da 0x2112064c0030b16 0x37fc436899b015e) (w 0xec1c7818b06ae 0x212402380c9019b 0x123c1fb40e38182 0x254422861b188e)))))) (q (q (q (q (q (w 0xc3c3e882e3006a 0x162c2b388391eae 0x25600184bd08ee 0x10c363825b0495) (w 0x48c20a84ed09b6 0x231430d843910ae 0x1f4446384bd0d66 0x162c18782f10d3e)) (q (w 0x31418680dd001e 0x10e00184771eae 0x34c1018ac90135 0xc3406e800f0086) (w 0x3d5c062869f0fa2 0x10e0018477113a 0x25402180191071 0x30442480470192))) (q (q (w 0xc061404381c6 0x20f40218837008f 0x3682021c849011a 0xfe401c408d9826) (w 0xa8c5c74095897a 0x155403b40c3812e 0x1cd40d4821a80ef 0x246c56187490d0a)) (q (w 0x3e5441c870b1eae 0x302064c0030c06 0x200a071c0431f2a 0x18bc5f7865f093a) (w 0xd439a81cf0496 0x1bcc33e86850a7a 0x3d5c6038ac30e92 0x180c25e870b058e)))) (q (q (q (w 0x38c41c40e98006 0x30405980c901d2 0x9fa064c8490086 0x232071c18b149e) (w 0x2d1417c8b1f0892 0x1ac55e88450c36 0x39c0b98314811b 0x14f4061809703a6)) (q (w 0xc25e858b0fd6 0x25c38e84ec812f 0x10041ef86c711f6 0x1fec4dd8b450336) (w 0x160c01a88451062 0x3ee404688430d5a 0x12f42aa80e31072 0x211201ac00300d6))) (q (q (w 0x20dc0c586b1017a 0x2f2046c035097a 0x228c44386b1146e 0x1b840e64097897a) (w 0x25c7ab8003106e 0xc2648035011a 0x10c06088490192 0x47461240358076)) (q (w 0x12f41ef809513d6 0x37401c40438d5a 0xe600184bd01ae 0x2fa01ac0350501) (w 0xd418f408d8006 0xd601a8846812f 0x11dc384826d0431 0xdd460340bf8006))))) (q (q (q (q (w 0x23d441e40c18006 0x245a01ac035012e 0x25e0018f570fa2 0x20f4061c4f31029) (w 0x1ffc41f40c98a9e 0x1a7c2cf40c98192 0x2052071c3590bd6 0x168a074c003004a)) (q (w 0x162c06981850cb2 0xc23b80350d9a 0xc8c0ef8eb681df 0x3c3c08740f3864e) (w 0x37fc0c5851f08aa 0x252082c6bb071e 0x41441c4095818a 0xc4a062c0c9006a))) (q (q (w 0x17a082c2f301ae 0xe84119821103f6 0x162c13680c504ca 0x211400184770632) (w 0x17e41f85a90aa6 0x31602f80a51085 0x234c1ab80b51145 0x32401a86cd018a)) (q (w 0x29446340c580be 0x20f402f80c5118a 0xe5c080899e80bf 0x13a4619861b071e) (w 0x2142052c6bb091e 0x34c07782c1012a 0xd5c4218583016a 0x11dc3668555014a)))) (q (q (q (w 0x20fc0018637006a 0x17e064805f107a 0x9941ac89ff00f9 0x17ac44e88fb12be) (w 0x23140c283850b5e 0x231c42b826d0456 0x11dc09685610a9e 0x35ea03ec003006a)) (q (w 0x9b4132823b00a2 0x32204ac00308ee 0x32ba03ec05f00fa 0x1c5c14c40a581f2) (w 0x154479788310ff6 0xd436680a511d2 0x18dc064805f01f2 0x17e41f800300fa))) (q (q (w 0x1024229407d83ae 0x268428f832705d6 0x8ac1c78ead1956 0x20e401a80f90d76) (w 0x32403e8845012a 0x210c069805c80fb 0x1f40eb822b006a 0x17642380c900be)) (q (w 0x39202fc0030209 0x1f635d8f7d0fca 0xbac36c85030dad 0xedc1dc83210cd2) (w 0x2af46ed824f053a 0x256421806b03ce 0xee452e81df1409 0x3ab4492851f06ba)))))))) (q (q (q (q (q (q (q (w 0x1ac35d838f09c6 0xd42c380950b52 0x20fa04ac95d16c2 0x2540c580a583ae) (w 0x210a04ac0c900ba 0x173c1c240b5950a 0x25401e8845016a 0x2eca01ec05d0192)) (q (w 0x2af46ed81e3049e 0xfc204ac06b03ce 0x6c4fa8d8d07de 0x376c04a80a71c92) (w 0x1aec03581e7157a 0x2d84421801b8006 0x2562c384c9006a 0xe474f8c450fd5))) (q (q (w 0xd42c588310086 0x2942aa883d0006 0x6c5b04039812a 0xe601c88448037) (w 0x6a449d86330b69 0x162c0f38abd0c36 0xe442180438006 0xe431b8213006a)) (q (w 0x256064805d007a 0x7dc0f58e2b16e1 0x2ccc2b5800311e6 0x249405e848f1376) (w 0x1ac35d853500fe 0xe425e86ad0076 0x25441e85a9006a 0xe6064805d007a)))) (q (q (q (w 0x25628e89f5018d 0x16fc22289f51c91 0x25435d89af04b2 0x161c03589250a9e) (w 0xd42ab86bb0992 0x14d42a7802e812b 0x15740358293026e 0x1aec2b08557012a)) (q (w 0x3e401e805d0b16 0xc01a80c90072 0x1ea468980f2805f 0xf6093800e8073) (w 0xc35880db00c9 0x20dc032c81500bb 0x3be204ac02f107a 0xbc41b40a594fa))) (q (q (w 0x1ffc1548094805f 0x24ec2be8fce812b 0x186c509821307be 0xc2c585a91fd2) (w 0x26c1438cec814f 0x20f205ec1ff0466 0x1bc4224047808e 0x9b401a804f008e)) (q (w 0x162c02f800f017a 0x11dc10282ef0722 0x345b040478006 0xe4401e405f8006) (w 0x20e40a583a50026 0x17c00182ef107a 0x4e04a802f008e 0xf6479850312bd))))) (q (q (q (q (w 0x33aa037c54f0025 0x20e44228b6102f2 0x210a062c003107e 0xc31b804f014e) (w 0x4c02f806f018a 0xd404a802f008e 0xbe41e84f10027 0x4e01788f50025)) (q (w 0x2052017c613135d 0x9dc020800f01aa 0x1a8c32683750056 0x180c667859b0d3e) (w 0xae001826d08ee 0xc4c508868b09d9 0x8ec026838b05e2 0x193c2c58073022e))) (q (q (w 0x4c13684770ca6 0x1e424140358006 0x193c01a8041801e 0x4c2c5848d0ca6) (w 0xd6001826d08ee 0x7544d780e30c51 0x4c2c580351042 0xac424826d08ee)) (q (w 0x92a015c003107a 0x18ac0fd864d0caa 0xc039823b0136 0x26c0fe864c806b) (w 0x3c020807908ae 0xd6001848d006a 0x186c473834d0451 0x2114421848f0aa6)))) (q (q (q (w 0x20ec41b838f0a9a 0xd406980130b0e 0x1c7c23b858b1092 0xc2b383b30056) (w 0xd544e08194806b 0x2b2020c6cd11e6 0x4c01a86cd0c96 0xae40a80030056)) (q (w 0x16ea01ac077115d 0x305c2a083cd0aa6 0x332c2968bd50d76 0x18dc424803508fe) (w 0xd9415c40478026 0x11c27189af0aa6 0xd4296847f1996 0xd600988490c6e))) (q (q (w 0x1f432e856b1391 0xe3c756851f0c32 0x16a431b80130d76 0xd642480350006) (w 0x18dc023c0771085 0x1be5fe824a809b 0x180c2c58c830099 0x1934037404d8006)) (q (w 0x11c0b285970c5a 0xd4301804d039e 0xc00986370b16 0xd641e802b106e) (w 0x26bc4848bd50109 0x6541a340478a5a 0x147c1ae80591162 0xe3c35d80410aa6)))))) (q (q (q (q (q (w 0x10600988490b0e 0xae2026c0131075 0x3be42f081130a46 0x154c1df806f891e) (w 0x13442282b11ca2 0x155402085670e3e 0xd41d9802b071e 0xc095402b906e)) (q (w 0x39fc37d8320806b 0xac01a40418cd2 0xaea015c54f102a 0x4e40f9805b0c36) (w 0x30443b587270f0a 0xdb47a58d7316e2 0xc128852d0a56 0x15c42a9803280b7))) (q (q (w 0x2e5c07a805b0067 0x9fc09983bd1702 0x1d3202dc18b071e 0x1ce2a985710a9a) (w 0xac09685670a15 0x15344b0402b8026 0x1e64e6861080ef 0x1f600186bb08ee)) (q (w 0x62c4ad8365084d 0x1b5477f86d8812b 0xac27c89948137 0x1a9c18640a7902a) (w 0x4c33f8848815b 0x14b403e40c58056 0x20e404a804d0bb6 0x238c354850480fb)))) (q (q (q (w 0x1f406240958006 0x29c09685db012a 0x20dc00985670056 0x162c056407d908a) (w 0x20f204ac0030026 0x9a404a40ad82d2 0x29a062c00308ee 0xac0628359173a)) (q (w 0x29c03e818b12ba 0xc36f40c7906e 0x25c1fd88f30193 0x11dc06283591072) (w 0x31c001801304d2 0x51c1a240978056 0x1c1c55b87fa818b 0xfec36f88310566))) (q (q (w 0x223206dc0030a5a 0x155406d89bb080a 0x210c02680131072 0x1f401580970016) (w 0xc3a015c0c7014e 0xc189407d8006 0x29e001830c812f 0x35a063c00301a9)) (q (w 0xc06c40d58006 0x36600180dc81af 0x271a06dc0030375 0xc2b940dd8006) (w 0x396001857881c7 0xbba077c0030b15 0xc17840f38006 0x41e00181ce820b))))) (q (q (q (q (w 0xdf2086c0031ead 0xc486410f8006 0x45600185d08227 0x175208bc0030951) (w 0xc2ec411d8006 0x48e00184d48243 0x17da093c00317d9 0xc56e412b8006)) (q (w 0x506001864c8277 0x3d920a2c0030d21 0xc50b41478006 0x54e001836c829b) (w 0x1bb20aac00303b5 0xc16e41578006 0x586001872882bf 0x1cea0b1c0030e71))) (q (q (w 0xc3ed41698006 0x5be00187ee82d7 0x33aa0b8c00317c5 0xc5d441738006) (w 0x5ee001865282eb 0x16920bfc0031639 0xc2de41838006 0x6260018674830b)) (q (w 0x9aa0c7c00318ad 0xc37141918006 0x13e001804e832b 0x21da0cdc0030cb9) (w 0xc0fb41a78006 0x6c600188828357 0x1e320d9c00311c5 0xc08d41bb8006)))) (q (q (q (w 0x6f6001890e8237 0x1b420a5c0030295 0xc14c41bf8006 0x72600184d68387) (w 0xb020e6c0030449 0xc23b41cf8006 0x96001802483a7 0x53a0eac003057d)) (q (w 0xc0e3414f8006 0x36001800c838f 0xc20e0c0030381 0xc24640318006) (w 0x76e001859683af 0x13020f0c0030409 0xc16741e98006 0x7ce001845683d7))) (q (q (w 0x1732085c0030215 0xc25541f58006 0x7ee00185dc83ef 0xfb20c6c0030319) (w 0xc17e41fd8006 0x816001830a8407 0x20fa001c0030671 0x205401580130342)) (q (w 0x81e015883e8343 0x147c33782eb08bd 0xe3c4b2854108da 0x85635d81e7179a) (w 0x18b4380814115f9 0x180c0ed81650c32 0x26320b2c01301de 0xd9407041db8102))))))) (q (q (q (q (q (q (w 0x38619d890906ba 0x66210bc4f7040d 0x76c49042198026 0x380c753843d0a62) (w 0x17ac3028471135e 0x242430c819b0a3e 0x160c00980ef071e 0x1ab41d786bb037a)) (q (w 0x86e73984ce83b7 0x5fc01e42259256 0xbac672403d872e 0x5d2113c3210cde) (w 0x8841388d7304aa 0x17ac0ee820d12be 0x4c0cd8dcd0b8a 0x66e35685cf0b06))) (q (q (w 0x14c68584990399 0x9b40e98709017e 0x2fe103884900a7 0x20ec63e8099005d) (w 0x2661c7802b0026 0x9b40e984e10342 0x2d1c79540bf817e 0x1de43ba84050e5e)) (q (w 0x89441d41cd9e72 0x18944ed89650cde 0x13840158013182e 0x2122106c1e7071e) (w 0x8341c7884302ca 0x76c10a884282cb 0x59400985871076 0x139205fc1a1017e)))) (q (q (q (w 0x76e05f81658026 0x4c387817b032d 0x211c106c26d03a6 0x156210ac20703b6) (w 0x76c423422583ce 0xe3c112883c83b7 0x2fc0ed800b1086 0x109205fc2150342)) (q (w 0x2cbc2d88259036a 0x156c39081ef0b26 0x1aec42880f106fe 0x6d648486251702) (w 0x99404a87f50cb5 0x242430c81b50e2a 0x984026826d03a6 0x1e62948078812b))) (q (q (w 0x2540dac1c91071 0x81c05f80531092 0x21c39040958342 0x21e484891d08e2) (w 0x21c1cd81b51061 0x1e40178531012a 0x74c270802b0d76 0x14c424804d04da)) (q (w 0xbe0d08207017e 0x14e430801910a1 0x18943378bb11dd9 0xf641c187010642) (w 0x67c35a829b0192 0x10402988390032 0x336c2d481e70e42 0x4c05f8021040e))))) (q (q (q (q (w 0x27c2010c1a10056 0x2e040f281df0ac6 0xe6c39089b108c2 0x2cc453404181e2) (w 0x6442440799142 0x81c01080790033 0x860d0802f017e 0x89a00dc5870035)) (q (w 0x376c0f1824f007a 0x79c0358abd124a 0xbc05f85870036 0x23fa00dc0210342) (w 0x10f421f89a90092 0x66c316824b0102 0x160c270802b01de 0x249435683af037a))) (q (q (w 0x134020884300d6 0x2fc01780210036 0x8340cc401b8342 0x2a1445f40218026) (w 0x5ec0d48abc805f 0x8401785db0366 0x6c0b280131072 0x860d08207017e)) (q (w 0xbe450800b0ca1 0x6c01080270431 0x14a447f401b908a 0x26a010c1ab0a62) (w 0x9e3f384350a52 0x1cca00dc01b106d 0xf9c1f080271ada 0x1aec2ae8e8d1fd2)))) (q (q (q (w 0x19ac10d88fe804f 0x2a7c2da8bb108da 0x79c390803d8c36 0x11c41758b388083) (w 0x156c4d88b8103ca 0xe6c3908b550872 0x3b8c266404981e2 0x121c1f087df0c82)) (q (w 0x10140f689210e56 0x2a940dc86670d82 0x3d2c1c7864311ce 0x85c40a40798c36) (w 0x21e00c88388103 0x161c70b80791075 0x1c9203cc01b0026 0x23fc2b287c90a36))) (q (q (w 0x199c36085b308da 0x1c045c080f50cca 0x25630d843908c2 0x1e4043c087040d) (w 0x6ac3e081508137 0x24ec2fa872b02fe 0x1aec7378f4b0056 0x6c61983990c36)) (q (w 0x3ac17680688167 0x2ec404f81cd0292 0x17d4121874f1302 0x186c7a584391276) (w 0x26c0598c330732 0x210c040801b00f2 0x10e4613872080d3 0x121c28688fe80f3)))))) (q (q (q (q (q (w 0x10042098425087a 0x138430c86210b86 0x3d2c713409b8d5a 0x365404d8643094e) (w 0x4140b8409b871e 0x6742e482670496 0x26c02988a7100a 0x2040158ca100f2)) (q (w 0x17ac1018a110d5a 0x8c008845d07be 0x74c2cf845b07fa 0x18dc103801301de) (w 0x160c06981cf0036 0x344c190401180d2 0x226429885291b62 0x6c0098099135e))) (q (q (w 0x64407e82e303ba 0x1b3430a8245049a 0x73c2f5845b0022 0x34c50882030b3e) (w 0x20403485830d5a 0x18dc00980ef03a6 0x210a008c4e10036 0x8e008801b005a)) (q (w 0x281436581e50251 0xac401580131076 0x1a600880810036 0x23ac19386c91c99) (w 0x21a03cc7b901f6 0x64c5b0406980d2 0xa843bc40818eb2 0xc7409b40878556)))) (q (q (q (w 0x1d5c36081930ce2 0x121c3938b430f56 0x77c3bc87dd035a 0x2eb47058a0503ca) (w 0x124040806b010e 0x26e07581348133 0x40318e8f0659 0x145433882ed036e)) (q (w 0x1e943dd8ef9010a 0xefc1ae80cb00ea 0x2eb43118e511cbe 0x161c35989090e32) (w 0x1b3410384e10c6e 0x3324158838f0766 0x6c03486bb0022 0x8c0058846810b))) (q (q (w 0x1244144023810a 0xe6c61988a1004a 0x44034801b0046 0x2424310892a8093) (w 0x208402188ae810b 0x18dc35982130026 0x20a40f3803c8087 0x21646d8084807b)) (q (w 0x20604087bf0131 0x1ac04d8085072e 0xa4c021803d0082 0x3bc2c3804909ee) (w 0x1acc01184e10056 0x81c00880690036 0x18e431d83f2807b 0x242448e86191ca6))))) (q (q (q (q (w 0x88a020c6bb0a6a 0x1ef404386710636 0x64c28887550eb2 0xe5c35d807f0356) (w 0x20c0208397120a 0x2d8403f8535124a 0x94410829300d6 0x4c07785871132)) (q (w 0x8c35d84e10056 0x16a400880690d66 0x6c01e86ad0b06 0x18c1f38b668087) (w 0x1eac3cf80790002 0x1261cd85630ab6 0xe5c035809b0101 0x12449c806b0082))) (q (q (w 0x1ab4021829311b6 0x1acc01e85a90b06 0x138401580ef0b0e 0x6c03482070022) (w 0x81c27a88470046 0x8e42381650023 0x207a01ec16d117d 0xfa2020c8291c2e)) (q (w 0xf6359803d1c2e 0x10401e80ab1085 0x140438287131092 0x2c134817b032e) (w 0xac00981d30046 0xae00882070036 0x8c41e8e1f0701 0x2d400d80110056)))) (q (q (q (w 0xac011800b107a 0x2f2008c8370022 0x20840dd801b84da 0x7840e980131162) (w 0xcd2011c01103d2 0x3cc09980e71cd6 0x4400681e106b2 0x5ac0eb800e8057)) (q (w 0xf600881d301de 0x440fd8041902a 0x235c00d803c8087 0x440f081d3105a) (w 0x9a405e80408037 0x8c0218c5d0036 0x6e00881e103a6 0x22c413680bd0235))) (q (q (w 0x7840f481d30026 0x9b442240238022 0xa6c09c80510476 0x7841ac81d30782) (w 0x6e00d8011001a 0x99409381f90465 0x1060c68838807b 0x12600881e10d62)) (q (w 0x3cbc44d40638036 0x7840e9826d007a 0x2114031801b0022 0x83401e865080d3) (w 0x7840e9801304da 0x1a4031801b0022 0x63435588d6807b 0xf445e88a3000e))))))))) (q (q (q (q (q (q (q (q (w 0x78400d802300c6 0xac021401b8022 0x864011c0110d62 0x210c547883c8057) (w 0x1aac134853f03ba 0x13c07980230056 0x6c00881e103a6 0x8e10c80490037)) (q (w 0x6c01186ab0081 0x4f200dc01103c2 0x38fc3228aa3047e 0x342c38b411efa) (w 0x186c00d80110562 0xae03989ae8047 0x45408381c51061 0x1ac407780310282))) (q (q (w 0x33c05888150022 0x4201ec8490022 0xf600d803d00be 0x2cda020c38902a5) (w 0xd643fc8ac3094a 0x25e453781810536 0x180c384800d072a 0x532021c01b0022)) (q (w 0x342c31781310d0e 0x1fe4252873d0cbe 0x126384829b055e 0xe0c6788575060d) (w 0x18e1e083bf06b2 0x10c05888170092 0x13c00d86b1001a 0x30427b86030022)))) (q (q (q (w 0x12843fd40438e12 0x33c4361853b176a 0x60414d83590eea 0x25e45378ba110da) (w 0x10c3018709072a 0x6c008800d1efa 0x342c34381308093 0x443588cf11586)) (q (w 0x2b2a034c6030e12 0x197c0bb847d01a2 0x12c5fc8291051e 0xa6c034810f0282) (w 0x6c358800d01e6 0x49438480c10c06 0x12441880630022 0x6c00688490086))) (q (q (w 0xf44228011009e 0x87412a8040807b 0x1061c183a303ba 0x8c42d8f7d077e) (w 0x13c07989790782 0x6c1588011001a 0x14b40154023807a 0x1340148587107e)) (q (w 0xae00d8011001a 0x29f4001854d1049 0x1b9c5d6803f0706 0xa4358802b0562) (w 0x340268f7d0fca 0x6a015c01b0022 0x34015803d96c2 0x3401e89390022))))) (q (q (q (q (w 0x83a011c0230022 0x862015c1451612 0x158441e403d8046 0x8c41e403f8046) (w 0xcdc015811c8047 0x13c079801301de 0xae00886ab0036 0x3bc400d8587004d)) (q (w 0x247c38782a8804f 0x8c008803d0d56 0x9c280882a8087 0x10c469854f118e) (w 0x134008803d009e 0xa7c09140278046 0x16e2015c02b1912 0x30cc20383831c82))) (q (q (w 0x20fc28088290c36 0x153c355804f01e6 0x9c0268ef1007a 0x20c2011c0110046) (w 0x8c096802b007e 0xf400d82b1001a 0xd4011c0270022 0x8c41c4027902a)) (q (w 0x4404481d48057 0x1ac401188390036 0x7442440238022 0x4c01184e4803b) (w 0x20c2009c027108e 0x13d441e4023819e 0x20f2011c0130046 0x4c01580231656)))) (q (q (q (w 0xaa4011c01101e6 0x6944bd8220804f 0x6a4013871309be 0x754012887d0242) (w 0x1aac199820f03ba 0x55c00d804f01e6 0x44009802b030a 0x2c1a011c02309c2)) (q (w 0x52c01180270e26 0x1aac199820f050a 0x55c00d804f01e6 0x44009802b030a) (w 0x20f4061883a8023 0x6e36e81388027 0xef45c08b9704a2 0xe3c0c581551bfe))) (q (q (w 0x20e400988370022 0x17467b4013907e 0x60c0af800e8047 0x6540c4402781ca) (w 0x394032815503f6 0xae00881250d62 0x25a01eca571076 0xfe07280d9038e)) (q (w 0x2a2c00780d50311 0x4a021c1fb007e 0x5040134013807a 0x2fe419881f903fe) (w 0x20f201ec0f303ea 0x3cc02140138026 0x20fa021c6b101ca 0x55440f40138026)))))) (q (q (q (q (q (w 0x397c75380588093 0x385c1ab404d8bda 0xab41528837015e 0x5540c5848f09d6) (w 0x20ec00880130186 0x13e41c883f107a 0x10c0aa802b0045 0xe0c5f440238022)) (q (w 0x20941df806b078a 0x17435880f30046 0x10c158800d0086 0x2272011c013009e) (w 0x17402180230092 0x812011c011009e 0x6e41df88af0562 0x7740018383001a))) (q (q (w 0x1ac40798119066e 0x8040dc88ae8057 0xcd419b838303ba 0x5542aa8853024a) (w 0x2264455802b1042 0x3cc00986b10046 0xf2011c011009e 0x7f4424885512b2)) (q (w 0xd645a08ba314de 0x22e4006882303d6 0xe4c07f402b8022 0x2e544de87e50aa6) (w 0xf446086bb009a 0xfc2aa88551912 0x22dc006802b02aa 0x8c44d88a91172)))) (q (q (q (w 0x44009804f01e6 0x54c4bb8f4a8027 0xae00888408047 0x30fc5cb83770045) (w 0xefc1de886d1836 0x8e1f2838f0a9a 0xac011856b1851 0x1b542a982b88047)) (q (w 0x8c35d852d079a 0x8e41b80130aaa 0xf671a8bd31239 0x1f342e387a116f9) (w 0x3ab423885650f86 0xf94291850f1312 0x8c41f403f81c6 0x1b400a8a888047))) (q (q (w 0x2d1467e80370e6e 0x21041f28c291442 0xe3c5968553091e 0x1bc42440158022) (w 0xac47288047077e 0x155431b871f002a 0xe3c2a680230aa6 0x5641f88370026)) (q (w 0x440aa805b106d 0x560098015107e 0x9fc4368b970035 0x20e200dc38f1702) (w 0x15ac03b4015802a 0x92a011c5530a56 0x5a4053834f0382 0x11e0f9800f018e))))) (q (q (q (q (w 0x11c1ac8141043d 0x7ec40a80030062 0x3152023c6b10992 0x14b401488f306ba) (w 0x4fc26181588053 0x13b402282471502 0x6c408a800f03b2 0x42c0c4814101ae)) (q (w 0x1ac40018031034e 0x212440a801101c6 0x3df42a685530052 0x3402385550162) (w 0x7d41fd80328007 0x295c092833517f2 0x3cc264800302aa 0x5400680130d62))) (q (q (w 0x20f441c883f0022 0x43413289528007 0x4c0e088fa8027 0x71c0534013811a) (w 0x6340134015801e 0xa607986b103f6 0xea447d81c10421 0x97c20c83d30bc6)) (q (w 0xecc08083690ff6 0x46c00a40318022 0x60c42480130062 0x3a452b80290192) (w 0x57c53b40138006 0x3cc358814703ea 0x20ea018c10d004a 0x7dc04540138026)))) (q (q (q (w 0x1c5c05b86570946 0x97c04880710a0e 0x4041b487fb0386 0x52004c3b30012) (w 0x2e0406240158306 0x10d468989210ea2 0x149c29785fb0aa6 0x49c36c895f04e2)) (q (w 0x2408d801506b2 0xa435d8841106e 0x443668a5702b6 0xc07480131076) (w 0x5540744009907e 0x205200ac0030027 0x54004402982aa 0xa004c83f0022))) (q (q (w 0x8c614401581d2 0x5600480150056 0x4442c8e2910c1 0xc441b40238aaa) (w 0x8e264802301c6 0x5401181bf106d 0x37a004c0030012 0x414088814f02be)) (q (w 0x5608680e3004a 0x4a004c009107d 0x24001883f0022 0x38c4c44003907a) (w 0x2fe408b400987ca 0x2124221802a8027 0x20fc41e800309e2 0xc651580028047))))))) (q (q (q (q (q (q (w 0x26dc29180090e01 0x2b400140098c36 0x7d409280128067 0x40c1ac80088027) (w 0xe3c2a9854d0f52 0xf942c785ef0316 0x4c41b40098afe 0x155441d88310012)) (q (w 0x1aa405c802b108a 0x2c0198843107a 0x20e400180230062 0x8b40d94009907e) (w 0x8e35488450027 0x2122018c4f10005 0x8c01883fb0412 0x20fc00880030012))) (q (q (w 0xf2c04983d48047 0x3740b18deb0d72 0x340a018c707021a 0x30a451c40338022) (w 0xc601885230066 0x2c018855510b5 0x13b421b841c8063 0x1a243478b0902c2)) (q (w 0x59c0e0807d014e 0x28c1ea83dd11f6 0x9406e800b002a 0x13c4383810d0d52) (w 0x54018883e802b 0x4c01184f1108a 0x20f400480030d52 0x4427c80288013)))) (q (q (q (w 0x20f441f80030012 0x290a001c83f0a9e 0x13dc41e400981da 0x2d6a009c003102a) (w 0x56001870901c6 0x384011c0611241 0x24245d784710ab6 0x3a5c3f2839512f2)) (q (w 0x25ca012c02b0d76 0x574084832300c2 0xe3c35d8e97004a 0x126469d40298056) (w 0x5043848d0b0dd6 0x2122018c1410592 0x52019c0030152 0x12941398bbd0bd6))) (q (q (w 0x7c78585230062 0xcc41d88490036 0xac009812d0006 0x13bc0014015871e) (w 0x61c157827e8037 0x171c5fb8bb8803f 0x1ac5cc83e508ce 0x5400d883b003e)) (q (w 0xac00980030ace 0xc2b380ba802b 0xac484802908e2 0x540018879071e) (w 0x5bc1008d60802b 0x3c262811f1782 0x1ac40fd81f502be 0x3e00880e301e6))))) (q (q (q (q (w 0x334c1ac8849106e 0x7e27788888037 0x3c02581f90281 0xa607981f51062) (w 0x5400d8849106e 0x17c41b401b8026 0x6e00a80130036 0xa012c17d0049)) (q (w 0x10c41d401f803e 0x3e3a018c3b3003e 0x27cc01e8e35187a 0x1aec74b80030ace) (w 0x2482019c01117a6 0xf9471a8393187a 0x3a5c0018567007a 0x343f28bd30d76))) (q (q (w 0xac01880338066 0x4c00a801b004a 0x4c02f801e8063 0x4c01280310066) (w 0x5600d80150056 0x271200dc1f10005 0x19bc2b1855b18d6 0xc2b389d70cda)) (q (w 0x7c0da8052803f 0x5400980030036 0x8c52e401b8056 0x9f433682eb08c6) (w 0x1c844eb85630ab6 0x7e35d802b0872 0x82011c8790005 0xf41f28399187a)))) (q (q (q (w 0x4c00f80030ace 0x5400d80230056 0x5411880028037 0x15fc0c7401f8036) (w 0x20e2010c3251036 0x20c4184015802a 0x1ed4010849700ce 0x30f477287770ec2)) (q (w 0x7241f28e351852 0x7c5e980030ace 0x8c00a802b0026 0x157c0b988368043) (w 0x30f43d58bb911de 0x841f28e351732 0x8c00f8bd3002a 0xac00980030ace))) (q (q (w 0x139a00ac83d0036 0x4dc1df80510536 0xe0c19b80e7001a 0x3cc35782010666) (w 0x5600a88448037 0xc27084fd09c9 0x211c00fc815002a 0x4242d88b888043)) (q (w 0x96253838f1966 0x16c40e5826f0709 0xe3c23083271712 0x16270800501f2) (w 0xac00a80f90049 0x72a018c837004b 0x1384002801b013a 0x15042a44005802a)))))) (q (q (q (q (q (w 0x1f9435d8e9700c2 0x6c421802b002a 0x160028031001a 0x13842b380171091) (w 0x6e6928014802f 0x6a018c5610029 0x840028003036a 0x15c1934005908e)) (q (w 0x6e1c780f91342 0x3032010c08f0029 0x2602a87750012 0x347be87e5002a) (w 0x20dc01586bb1d2e 0x14010801f004a 0x5400b8002803f 0xd440a4017803e))) (q (q (w 0xe2012c01f0043 0x155c03583e3124a 0xce00a802b01f2 0x9645f3855d0a39) (w 0x1c2b38033035e 0xac2ab86bb0006 0x2d82019c837002a 0x214438a813b02f2)) (q (w 0x6d401980030062 0x7c00b80250006 0xad4002c847000a 0x7e270807a802f) (w 0x37451a8d2b1111 0x34ac42d40258256 0x2c511856110a6 0x1c3c116812b09f6)))) (q (q (q (w 0xc00a8005002e 0x222400d88b28063 0x2c76f401b802a 0x1dac68a4033802a) (w 0x9420387ab01ee 0x6c30b8033146a 0x13ec359855d0aae 0x1c3c116812b01ba)) (q (w 0x1400f86bb002e 0x6e0158003002a 0xbc44c8ee9110d 0x5c01881c90036) (w 0x1384116812b09f6 0xc002870f002a 0xf947f48014802f 0x20ec40a88430056))) (q (q (w 0x2c00b850109f6 0x164228003000a 0x18dc0664015805a 0x2544214017800a) (w 0xc2b380171076 0x6e0098005071e 0x31f41ac803f09a5 0xf9400980030ace)) (q (w 0x4bc6c78326803f 0xc94212842d006e 0x3ab2012c3e51702 0x9431e863f1432) (w 0x7c1de83bb054a 0x16a400b883b07ca 0xac1c788490036 0x5e41b80050026))))) (q (q (q (q (w 0x394401d801f1075 0xe3c00a88490056 0x5c00280030ace 0x287c7294015906e) (w 0x32c3e98c7d0aca 0x2424311862109c6 0xc2b3838f1c2e 0x4400a8013000a)) (q (w 0x3f740144015906e 0x3e0098849001e 0x2d041df80411061 0x3c1588b031efa) (w 0x340798013000a 0x3ce441d400f802a 0x17b45ca8db11b2a 0x10c3f289bd0056))) (q (q (w 0x5400680050766 0x4c02f800f0d76 0x20e4007c83d002a 0x1cac3ae80da8027) (w 0xc00c8012802b 0x7441c4013906e 0x3e00780030026 0xac0028c010045)) (q (w 0x23c007c83d001e 0x19b400081d08027 0x27d45f3858f002a 0xd741b286230a92) (w 0x17b44d7895f1212 0x1470b86bb001e 0x6015838f0026 0xefc1ae80750149)))) (q (q (q (w 0x2eb431185571ca2 0xe3c00082b11212 0xecc38c800f0006 0x4c36680050c6e) (w 0x2082000c8370d66 0x45405380e50226 0x3acc5f380a0802f 0x3c00985ed0d76)) (q (w 0x3f8400a4019800a 0x640d480170272 0xd641ae83651d66 0xac2f689af12be) (w 0x1aec0078007000a 0x56000800d0026 0x1dac0a181a9002d 0x3df40d187750012))) (q (q (w 0xe341e0835906ba 0xc6400680150562 0x3c00380050002 0x27d42ca40018026) (w 0x1c2b3890502ea 0x1aec7598db10006 0x1400780130bda 0x407c8557114a)) (q (w 0x4c00285ed12be 0x40158021001e 0x3dd44214007906e 0x1f40ff81c11072) (w 0x66407980e5004e 0x257c1ac893b0c36 0x1384002802b0bda 0x4009800f0d66)))))))) (q (q (w 0x25bc2c84001800e 0x9c0d4820b152a 0x39442181150d5e 0x24ec30c819901e6) (w 0x30d400386b309c2 0xac5d183590bda 0x14009800f0002 0x3bc42844001908e)) (q (w 0xe000800f0006 0x210400189550009 0x400588430022 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3901,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1765,(R Z2778 u53 53)⟩,⟨⟨(R Z192 u100 100),Z4043,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1144 21),(R u36 Z2017 36),(R u121 Z2937 121)⟩,⟨Z532,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2268 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z785,(R Z1550 u78 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z1825 36),(R u63 Z2814 63)⟩,⟨⟨(R Z349 u69 69),Z4072,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,Z2052,(R u121 Z2980 121)⟩,⟨Z555,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2325 u111 111),Z3317⟩,⟨Z820,Z1580,Z2590,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3953 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R u37 Z1906 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,(R u121 Z2100 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u108 Z606 108),(R u21 Z1455 21),Z2369,Z3422⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z3742⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3979,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),(R u101 Z1940 101),Z2910⟩,⟨(R Z508 u78 78),Z1232,Z2170,Z3188⟩,⟨(R u47 Z743 47),Z1511,(R u63 (R u47 Z2401 47) 63),Z3491⟩,⟨Z942,(R u36 Z1723 36),Z2691,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u36 Z1774 36),Z2793⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4054,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1158 85),(R u36 Z2024 36),(R u121 Z2941 121)⟩,⟨Z539,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u108 (R Z2274 u100 100) 108),Z3304⟩,⟨Z795,(R u63 Z1557 63),Z2548,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2829 u53 53)⟩,⟨⟨(R Z375 u136 136),Z4114,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1194,(R Z2059 u100 100),(R u121 Z3028 121)⟩,⟨Z560,Z1378,Z2335,Z3322⟩,⟨Z883,Z1587,Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3959 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2886⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,Z2117,(R u121 Z3150 121)⟩,⟨(R (R Z642 u5 5) u14 14),(R u85 Z1481 85),(R Z2379 u78 78),Z3428⟩,⟨Z924,Z1642,Z2644,Z3752⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4023,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1110 85),(R u47 (R u37 Z1960 37) 47),(R u57 Z2925 57)⟩,⟨Z513,(R u57 Z1245 57),(R u108 Z2200 108),Z3200⟩,⟨Z761,(R Z1521 u14 14),(R u47 Z2437 47),Z3500⟩,⟨Z946,(R u36 Z1728 36),(R Z2699 u100 100),Z3818⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,(R Z988 u81 81),(R Z1791 u33 33),Z2799⟩,⟨⟨Z331,Z4058,Z331,Z331⟩,(R u85 Z1168 85),(R u36 Z2029 36),(R u121 Z2945 121)⟩,⟨Z544,(R Z1337 u92 92),(R u37 Z2281 37),Z3308⟩,⟨(R Z799 u14 14),Z1561,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3940 u14 14) u78 78),Z88,Z88⟩,(R Z1036 u92 92),(R u37 Z1875 37),Z2851⟩,⟨⟨Z401,Z4120,Z401,Z401⟩,Z1200,(R u57 Z2070 57),(R u121 Z3041 121)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1388 u92 92),Z2346,Z3326⟩,⟨Z897,(R Z1605 u127 127),Z2613,Z3670⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2897⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3168⟩,⟨Z663,(R u85 Z1488 85),(R u47 Z2389 47),Z3449⟩,⟨Z928,Z1652,Z2675,Z3756⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,Z1129,(R u47 (R u37 Z1972 37) 47),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z518,(R u121 Z1268 121),(R u108 Z2252 108),Z3207⟩,⟨(R Z773 u111 111),Z1527,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨(R Z957 u17 17),(R Z1737 u33 33),Z2766,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3922,(R u1 Z41 1),(R u1 Z41 1)⟩,Z995,Z1811,Z2806⟩,⟨⟨Z343,Z4068,Z343,Z343⟩,Z1180,Z2045,(R u121 Z2976 121)⟩,⟨Z548,Z1341,(R u101 Z2310 101),(R Z3312 u127 127)⟩,⟨Z810,(R u63 Z1571 63),Z2580,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3946 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),(R u101 Z1891 101),Z2862⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,Z1204,(R u57 Z2083 57),Z3105⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1392 u92 92),(R Z2354 u14 14),Z3372⟩,⟨Z903,Z1620,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3973,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2906⟩,⟨⟨Z499,Z4163,Z499,Z499⟩,Z1227,(R u108 Z2156 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z669 u69 69) u78 78),Z1500,(R u47 Z2395 47),Z3473⟩,⟨(R Z932 u81 81),Z1656,Z2682,Z3769⟩⟩,⟨⟨⟨Z181,Z4034,Z181,Z181⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨Z522,(R u121 Z1280 121),(R u108 Z2259 108),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z777,Z1539,(R u108 Z2480 108),Z3524⟩,⟨Z967,Z1758,Z2770,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3902,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u36 Z1770 36),Z2790⟩,⟨⟨(R Z193 u100 100),Z4046,(R Z193 u100 100),(R Z193 u100 100)⟩,(R Z1154 u151 151),Z2019,(R u121 Z2938 121)⟩,⟨Z533,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u108 (R Z2270 u100 100) 108),Z3301⟩,⟨Z786,Z1553,(R u121 Z2516 121),Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z1831 36),(R u63 Z2815 63)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,Z1190,Z2053,(R u121 Z2981 121)⟩,⟨Z556,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3318⟩,⟨Z822,Z1582,Z2591,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3954 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4133,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1215,(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u108 Z609 108),(R u21 Z1456 21),Z2372,Z3424⟩,⟨Z921,Z1635,Z2641,Z3746⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4017,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2911⟩,⟨(R Z510 u78 78),Z1235,(R u47 Z2188 47),Z3192⟩,⟨Z751,Z1513,(R u63 (R u47 Z2402 47) 63),Z3495⟩,⟨Z943,(R u36 Z1724 36),(R Z2694 u100 100),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u36 Z1775 36),Z2794⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4055,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1159 85),Z2025,(R u121 Z2942 121)⟩,⟨Z541,Z1331,(R u108 (R Z2275 u100 100) 108),Z3305⟩,⟨Z796,Z1558,Z2551,Z3603⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2838⟩,⟨⟨(R Z376 u136 136),Z4115,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1195,(R Z2060 u100 100),(R u121 Z3029 121)⟩,⟨Z564,Z1379,Z2340,Z3323⟩,⟨Z894,Z1591,Z2606,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),Z2887⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2122,(R (R Z3155 u117 117) u127 127)⟩,⟨Z656,(R u85 Z1482 85),(R Z2381 u78 78),Z3430⟩,⟨Z925,Z1646,Z2645,Z3753⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4024,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z515,(R u57 Z1248 57),(R u108 Z2205 108),Z3204⟩,⟨Z762,(R Z1524 u14 14),(R u47 Z2439 47),Z3501⟩,⟨Z953,Z1729,Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,Z1808,(R Z2802 u117 117)⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,(R u85 Z1169 85),(R u36 Z2030 36),(R u121 Z2973 121)⟩,⟨Z545,(R Z1338 u92 92),(R u37 Z2284 37),Z3309⟩,⟨(R Z801 u14 14),(R u63 Z1562 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3943 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u92 92),(R u37 Z1879 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,Z1201,(R u57 Z2074 57),Z3052⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1389 u92 92),(R Z2351 u14 14),Z3327⟩,⟨Z898,Z1606,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3970,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z2900⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,Z1223,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3178⟩,⟨(R (R Z665 u69 69) u78 78),(R u85 Z1490 85),(R u63 (R u47 Z2390 47) 63),Z3469⟩,⟨Z929,(R Z1653 u92 92),Z2677,Z3757⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨Z519,(R u121 Z1271 121),(R u108 Z2253 108),Z3208⟩,⟨(R Z774 u111 111),Z1530,(R u108 Z2473 108),Z3519⟩,⟨(R Z959 u17 17),Z1755,Z2767,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R (R Z1813 u97 97) u100 100),(R u63 Z2811 63)⟩,⟨⟨Z344,Z4069,Z344,Z344⟩,Z1182,Z2046,(R u121 Z2977 121)⟩,⟨Z550,Z1352,(R u101 Z2311 101),(R Z3313 u127 127)⟩,⟨Z811,(R u63 Z1572 63),Z2586,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3950 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2863⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,Z1205,(R Z2086 u33 33),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u108 Z598 108),Z1393,Z2358,Z3384⟩,⟨(R Z904 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2627,Z3701⟩⟩,⟨⟨⟨Z152,Z3974,Z152,Z152⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2907⟩,⟨Z501,Z1228,(R u108 Z2158 108),(R (R Z3182 u64 64) u190 190)⟩,⟨Z724,Z1501,(R u63 (R u47 Z2398 47) 63),Z3475⟩,⟨(R Z934 u81 81),(R Z1657 u92 92),Z2684,Z3773⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2934 121)⟩,⟨Z524,(R Z1282 u81 81),(R u108 Z2261 108),(R u63 Z3226 63)⟩,⟨Z782,Z1541,(R Z2485 u111 111),Z3525⟩,⟨Z968,(R (R Z1759 u97 97) u100 100),Z2771,(R (R Z3896 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3903,(R u1 Z9 1),(R u1 Z9 1)⟩,Z979,(R u36 Z1771 36),Z2791⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4048,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1156 85),(R u36 Z2022 36),(R u121 Z2939 121)⟩,⟨Z534,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u108 (R Z2271 u100 100) 108),Z3302⟩,⟨Z787,Z1554,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 Z2823 63)⟩,⟨⟨Z370,Z4076,Z370,Z370⟩,Z1191,Z2057,(R u121 Z2982 121)⟩,⟨Z557,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3319⟩,⟨Z823,Z1584,Z2592,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3957 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R Z612 u92 92),(R Z1470 u157 157),(R Z2377 u78 78),Z3425⟩,⟨Z922,Z1640,Z2642,Z3747⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,(R u85 Z1108 85),Z1958,(R u57 Z2923 57)⟩,⟨(R Z511 u78 78),(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3193⟩,⟨Z755,Z1515,(R u47 Z2404 47),Z3496⟩,⟨Z944,(R u36 Z1726 36),(R Z2697 u100 100),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u81 81),Z1782,Z2796⟩,⟨⟨(R Z322 u5 5),Z4056,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1166 85),Z2026,(R u121 Z2943 121)⟩,⟨Z542,(R Z1335 u92 92),Z2276,Z3306⟩,⟨Z797,Z1559,Z2560,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2839⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,Z1197,Z2064,(R u121 Z3039 121)⟩,⟨Z565,Z1381,Z2341,Z3324⟩,⟨Z895,Z1596,Z2607,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u37 Z1914 37),Z2894⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨Z657,(R u85 Z1484 85),(R u63 (R u47 Z2385 47) 63),Z3445⟩,⟨Z926,Z1647,Z2646,Z3754⟩⟩,⟨⟨⟨Z162,Z4025,Z162,Z162⟩,(R u85 Z1112 85),(R u47 (R u37 Z1969 37) 47),(R u57 Z2927 57)⟩,⟨Z516,(R u57 Z1251 57),(R Z2222 u111 111),Z3205⟩,⟨Z764,(R Z1525 u14 14),(R u47 Z2444 47),Z3505⟩,⟨Z954,Z1730,Z2764,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3918 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,Z1809,(R Z2803 u117 117)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R u85 Z1170 85),Z2031,(R u121 Z2974 121)⟩,⟨Z546,Z1339,(R u47 (R u37 Z2287 37) 47),Z3310⟩,⟨Z808,(R u63 Z1563 63),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3944 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,Z1202,(R u57 Z2076 57),(R u108 Z3090 108)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1390 u92 92),(R Z2352 u14 14),Z3328⟩,⟨Z899,Z1609,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨Z149,Z3971,Z149,Z149⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2901⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,Z1225,Z2152,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u78 78),(R u85 Z1493 85),(R u63 (R u47 Z2392 47) 63),Z3470⟩,⟨(R Z930 u81 81),(R Z1654 u92 92),Z2678,Z3765⟩⟩,⟨⟨⟨Z178,Z4031,Z178,Z178⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z2931 121)⟩,⟨Z520,(R u121 Z1274 121),(R u108 Z2255 108),Z3209⟩,⟨(R Z775 u111 111),Z1533,(R u108 Z2474 108),Z3521⟩,⟨(R Z960 u17 17),Z1756,Z2768,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3924,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z1814 u97 97) u100 100),Z2812⟩,⟨⟨Z345,Z4070,Z345,Z345⟩,Z1187,Z2047,(R u121 Z2978 121)⟩,⟨Z551,Z1355,(R u101 Z2320 101),(R Z3314 u127 127)⟩,⟨Z812,(R u63 Z1573 63),Z2588,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3951 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2869⟩,⟨⟨(R u1 Z417 1),Z4129,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1206,(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨(R u108 Z600 108),(R u21 Z1449 21),Z2361,Z3385⟩,⟨(R Z906 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2630,Z3703⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3977,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2908⟩,⟨Z505,Z1230,Z2161,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u47 Z731 47),Z1504,(R u63 (R u47 Z2399 47) 63),Z3488⟩,⟨Z936,(R Z1658 u92 92),Z2686,Z3774⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4041,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2935 121)⟩,⟨Z528,Z1288,(R u108 Z2262 108),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z783,Z1544,Z2488,Z3545⟩,⟨Z969,(R (R Z1760 u97 97) u100 100),(R Z2776 u53 53),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3907,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z980,(R u36 Z1773 36),Z2792⟩,⟨⟨Z285,Z4050,Z285,Z285⟩,(R u85 Z1157 85),(R u36 Z2023 36),(R u121 Z2940 121)⟩,⟨Z538,(R (R (R Z1313 u10 10) u58 58) u154 154),(R u108 Z2272 108),Z3303⟩,⟨Z794,Z1556,Z2541,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,(R (R (R u36 Z1841 36) u52 52) u164 164),(R u63 Z2824 63)⟩,⟨⟨Z373,Z4077,Z373,Z373⟩,Z1193,(R Z2058 u100 100),(R u121 Z3027 121)⟩,⟨Z558,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3321⟩,⟨(R Z826 u78 78),Z1585,Z2593,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3958 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,(R Z2112 u97 97),(R u121 Z3138 121)⟩,⟨(R (R Z640 u5 5) u14 14),(R u85 Z1475 85),(R Z2378 u78 78),Z3427⟩,⟨Z923,Z1641,Z2643,Z3749⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4019,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z512,(R u57 Z1242 57),(R u108 Z2198 108),Z3198⟩,⟨Z756,Z1518,Z2435,Z3498⟩,⟨Z945,(R u36 Z1727 36),(R Z2698 u100 100),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3911,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z985 u81 81),Z1785,Z2797⟩,⟨⟨(R Z326 u5 5),Z4057,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),(R u36 Z2028 36),(R u121 Z2944 121)⟩,⟨Z543,(R Z1336 u92 92),(R u47 (R u37 Z2278 37) 47),Z3307⟩,⟨(R Z798 u14 14),(R u63 Z1560 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨Z87,Z3938,Z87,Z87⟩,Z1031,(R u37 Z1873 37),Z2842⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,Z1199,(R u57 Z2067 57),(R u121 Z3040 121)⟩,⟨Z570,Z1384,Z2343,Z3325⟩,⟨Z896,(R Z1603 u127 127),Z2610,Z3668⟩⟩,⟨⟨⟨Z139,Z3965,Z139,Z139⟩,(R u21 Z1077 21),(R Z1931 u166 166),Z2895⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1221,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3166⟩,⟨Z660,(R u85 Z1487 85),(R u63 (R u47 Z2388 47) 63),Z3446⟩,⟨Z927,Z1648,Z2674,Z3755⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1128,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z517,(R u121 Z1265 121),(R u108 Z2250 108),Z3206⟩,⟨(R Z772 u111 111),(R Z1526 u14 14),Z2450,Z3506⟩,⟨Z956,Z1732,Z2765,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,Z1810,(R Z2804 u117 117)⟩,⟨⟨Z335,Z4063,Z335,Z335⟩,(R u85 Z1171 85),Z2035,(R u121 Z2975 121)⟩,⟨Z547,(R Z1340 u92 92),(R u47 (R u37 Z2290 37) 47),(R Z3311 u127 127)⟩,⟨Z809,(R u63 Z1566 63),Z2574,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3945 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u92 92),(R u101 Z1889 101),Z2859⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,Z1203,(R u57 Z2080 57),(R Z3100 u92 92)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1391 u92 92),(R Z2353 u14 14),Z3359⟩,⟨Z901,Z1614,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3972,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1083 21),(R u101 Z1935 101),Z2902⟩,⟨⟨Z495,Z4162,Z495,Z495⟩,Z1226,(R u108 Z2154 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u78 78),Z1496,(R u63 (R u47 Z2394 47) 63),Z3471⟩,⟨(R Z931 u81 81),(R Z1655 u92 92),Z2680,Z3767⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨Z521,(R u121 Z1277 121),(R u108 Z2256 108),Z3210⟩,⟨(R Z776 u111 111),Z1537,(R u108 Z2479 108),Z3522⟩,⟨(R Z962 u17 17),Z1757,Z2769,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3925,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1012 u52 52) u148 148),(R u36 Z1822 36),Z2813⟩,⟨⟨Z346,Z4071,Z346,Z346⟩,Z1188,Z2051,(R u121 Z2979 121)⟩,⟨Z554,Z1358,(R u101 Z2322 101),(R Z3315 u127 127)⟩,⟨Z813,Z1574,Z2589,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3952 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z1905,Z2875⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R u108 Z604 108),(R u21 Z1452 21),Z2367,Z3386⟩,⟨(R Z908 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2636,Z3706⟩⟩,⟨⟨⟨Z155,Z3978,Z155,Z155⟩,(R u85 Z1105 85),(R u101 Z1939 101),Z2909⟩,⟨(R Z507 u78 78),Z1231,Z2168,Z3186⟩,⟨(R u47 Z734 47),Z1507,(R u47 Z2400 47),Z3489⟩,⟨Z941,Z1712,Z2688,Z3810⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4042,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1143 21),(R u36 Z2016 36),(R u121 Z2936 121)⟩,⟨Z529,Z1293,(R u108 Z2265 108),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z784,(R Z1547 u78 78),(R u57 Z2490 57),Z3546⟩,⟨Z970,(R (R Z1761 u97 97) u100 100),(R Z2777 u53 53),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
