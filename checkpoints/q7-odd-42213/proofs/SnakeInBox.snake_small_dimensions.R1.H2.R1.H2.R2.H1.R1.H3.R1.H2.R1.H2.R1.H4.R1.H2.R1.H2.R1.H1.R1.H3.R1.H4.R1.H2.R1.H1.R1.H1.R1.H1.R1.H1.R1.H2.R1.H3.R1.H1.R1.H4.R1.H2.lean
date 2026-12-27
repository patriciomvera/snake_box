import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2685575 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15302115428) (lf 286725) (lf 286725)) (lf 35737416572945) (lf 16175079633) (lf 1728691)) (node (node (lf 927837190414786694) (lf 12885450816) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228341811) (lf 16846151899) (lf 3162371)) (node (node (lf 1351843) (lf 131956831289446) (lf 1351843) (lf 1351843)) (lf 565315) (lf 1603336999258325028) (lf 3424567)) (node (lf 385059) (lf 1695949) (lf 132507057823949) (lf 3539303))) (node (node (node (lf 2483101701) (lf 1597603) (lf 2483101701) (lf 2483101701)) (lf 106114751766673) (lf 51132995625029) (lf 1153058410315186392)) (node (node (lf 945853788618653843) (lf 15033172035) (lf 945853788618653843) (lf 945853788618653843)) (lf 106115557187765) (lf 123709890928845) (lf 3293449)) (node (lf 125905692598437) (lf 13758931077) (lf 1612349146650951718) (lf 3342661)) (node (lf 3288703013) (lf 7315497029) (lf 7449927759) (lf 3359091))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 990909030104334484) (lf 139105067180253)) (node (node (lf 172041) (lf 14363033684) (lf 172041) (lf 172041)) (lf 516143) (lf 123710025097375) (lf 3440925)) (node (lf 127005338443943) (lf 127008023109831) (lf 16175145191) (lf 3293521)) (node (lf 15906218125) (lf 7449747535) (lf 1657386792662171728) (lf 3408255))) (node (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 846777897163456660) (lf 15101272277) (lf 210014908956734)) (node (node (lf 855771900802187406) (lf 2064598) (lf 855771900802187406) (lf 855771900802187406)) (lf 141300197744825) (lf 141302345474257) (lf 3195179)) (node (lf 101716168335525) (lf 1044953874766020804) (lf 1925227) (lf 3440993)) (node (lf 11745419407) (lf 62127843434513) (lf 1007715) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 16107421808) (lf 1204357) (lf 1204357)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 16577781975)) (node (node (lf 10035389090457605750792) (lf 123158187999296) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819325083) (lf 9224371956933029675162) (lf 3252619)) (node (node (lf 1351717) (lf 16108052592) (lf 1351717) (lf 1351717)) (lf 1614019) (lf 130307766132901) (lf 3350935)) (node (lf 10994736881380318609442) (lf 1695939) (lf 132507057627309) (lf 3342701))) (node (node (node (lf 4630683653) (lf 1753251) (lf 4630683653) (lf 4630683653)) (lf 132504104607913) (lf 1531274456545771540) (lf 1153058409375531192)) (node (node (lf 696341) (lf 15435874371) (lf 696341) (lf 696341)) (lf 139101174472885) (lf 1008927827197329612) (lf 3211535)) (node (lf 125906229502117) (lf 125908377247941) (lf 131407143297191) (lf 3293511)) (node (lf 7315234853) (lf 14027432133) (lf 132507192058063) (lf 3375481))) (node (node (node (lf 1122313) (lf 2064547) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 9076798002144061571270) (lf 139104127525053)) (node (node (lf 102815008776339) (lf 14227955796) (lf 102815008776339) (lf 102815008776339)) (lf 105015844126878) (lf 1008928926708908190) (lf 3227941)) (node (lf 1035920284480454790) (lf 14564253893) (lf 15638257833) (lf 3375445)) (node (lf 4228259887) (lf 6375989263) (lf 1657386792527724592) (lf 3539327))) (node (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106115288703145) (lf 1794139) (lf 141304224751841)) (node (node (lf 999903581552459918) (lf 15772418144) (lf 999903581552459918) (lf 999903581552459918)) (lf 141300197728441) (lf 9445746397716005126304) (lf 3457327)) (node (lf 101716705222821) (lf 1044953874766020744) (lf 1007723) (lf 3539297)) (node (lf 16040452239) (lf 62128917192721) (lf 811059) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 97318524493969) (lf 14430150867) (lf 3080313)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 6241869909) (lf 3350935)) (node (node (lf 55528894308389) (lf 2064619) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 1044961022799544484) (lf 3473729)) (node (lf 1925293) (lf 1925339) (lf 8855504637150434525356) (lf 3342703))) (node (node (node (lf 11074084997) (lf 15302156388) (lf 11074084997) (lf 11074084997)) (lf 8855301943827497320616) (lf 117112149942421) (lf 8255135803)) (node (node (lf 3556941829) (lf 1597547) (lf 3556941829) (lf 3556941829)) (lf 1135012671898730668) (lf 1826911) (lf 3408153)) (node (lf 8412526037914533249156) (lf 1630279) (lf 9076843046387410583718) (lf 3244363)) (node (lf 12685025453) (lf 15906480325) (lf 1080995317913796814) (lf 3473785))) (node (node (node (lf 1188972292932182020) (lf 13087604776) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 101716973740197) (lf 1108007568621101254) (lf 1139548160517701820)) (node (node (lf 119857371898002) (lf 16913170516) (lf 119857371898002) (lf 119857371898002)) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3260711)) (node (lf 22542605918217) (lf 14027382921) (lf 16712016101) (lf 3490133)) (node (lf 7449468967) (lf 14966972615) (lf 132507057660081) (lf 98965710602256))) (node (node (node (lf 148439304617999) (lf 123157382692916) (lf 148439304617999) (lf 148439304617999)) (lf 105565532881064) (lf 6376087635) (lf 141304224555201)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 141300197695649) (lf 6913040483) (lf 3375413)) (node (lf 8560118009301034123428) (lf 745549) (lf 2056427) (lf 3391845)) (node (lf 26941189333009) (lf 14027448465) (lf 2023651) (lf 11275583528)))) (node (node (node (node (lf 873787397950718084) (lf 12886237248) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849681) (lf 14430134419) (lf 141303956299961)) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (lf 35738221977645) (lf 6241820749) (lf 3514795)) (node (lf 88253503491431971867082756) (lf 11953868503918561476612) (lf 56631493189671) (lf 3178821)) (node (lf 1532067) (lf 6241787981) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 11074183301) (lf 1925155) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 121510330671253) (lf 1135045110511911098)) (node (node (lf 98966046916740) (lf 16643981379) (lf 98966046916740) (lf 98966046916740)) (lf 4362592303) (lf 123710025195735) (lf 3522841)) (node (lf 6912548903) (lf 13893165191) (lf 136904835916005) (lf 3178833)) (node (lf 11611185293) (lf 8707854109071898083468) (lf 62129856946257) (lf 3219847))) (node (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 846777897163571364) (lf 136903762043093) (lf 8255168575)) (node (node (lf 1279055281267048460) (lf 1753195) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 106115691421881) (lf 193520556802128) (lf 3424553)) (node (lf 1333088032240467976) (lf 14564237449) (lf 136905372803241) (lf 3318163)) (node (lf 11879702695) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 116557896908816))) (node (node (node (lf 113810124972175) (lf 15772057652) (lf 113810124972175) (lf 113810124972175)) (lf 4228358203) (lf 14967087323) (lf 141303419248833)) (node (node (lf 303139) (lf 136354743648356) (lf 303139) (lf 303139)) (lf 9445602264933595480224) (lf 1876069) (lf 3506485)) (node (lf 8560118009301034107016) (lf 876623) (lf 62129722466349) (lf 3408231)) (node (lf 35737416605737) (lf 16174948557) (lf 2056403) (lf 1597598))))) (node (node (node (node (node (lf 548869) (lf 15436333158) (lf 548869) (lf 548869)) (lf 62126769446953) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 8254873627) (lf 14967070875) (lf 3187075)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 581699) (lf 13134568224772871192612) (lf 3473719)) (node (lf 483375) (lf 1679555) (lf 132507057823917) (lf 3178861))) (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 132504104607917) (lf 46734814781461) (lf 1153058410315186360)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 139101174472891) (lf 139103322218709) (lf 3178765)) (node (lf 99517145063557) (lf 15369674949) (lf 13208364209366475784230) (lf 3162439)) (node (lf 4094042157) (lf 5167947789) (lf 7449927727) (lf 3391859))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 837768498751226002) (lf 990910679573102740) (lf 141304224653533)) (node (node (lf 18790645768) (lf 123159530176596) (lf 18790645768) (lf 18790645768)) (lf 106115691405471) (lf 122610245099679) (lf 3490077)) (node (lf 127004935774343) (lf 127008023044231) (lf 132506789404841) (lf 3342673)) (node (lf 8707709976289488437388) (lf 6375989319) (lf 1657386792662171696) (lf 3441023))) (node (node (node (lf 1140957189) (lf 136350717116456) (lf 1140957189) (lf 1140957189)) (lf 516147) (lf 136904298930389) (lf 210014103650366)) (node (node (lf 999887088878043278) (lf 125359358771296) (lf 999887088878043278) (lf 999887088878043278)) (lf 141300197744817) (lf 9445746397716005191888) (lf 3244331)) (node (lf 101716705222823) (lf 972891882010476680) (lf 893035) (lf 3473761)) (node (lf 16040452263) (lf 62128917192781) (lf 1007699) (lf 9664552976)))) (node (node (node (node (lf 1335429) (lf 16644292728) (lf 1335429) (lf 1335429)) (lf 91882494582086001678942224) (lf 1728595) (lf 2039929)) (node (node (lf 10035389090457605734408) (lf 125357211287616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550824091) (lf 1810525) (lf 3260675)) (node (node (lf 29140078370853) (lf 16643981419) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 128108474179749) (lf 3375425)) (node (lf 1433773) (lf 1794255) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 132503030800529) (lf 1531270608053633044) (lf 2056315)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 139101174472877) (lf 1135030266232520916) (lf 3457297)) (node (lf 125906229436549) (lf 125907840311429) (lf 9076870068535266394310) (lf 3342663)) (node (lf 7315365933) (lf 14832771277) (lf 132507192058031) (lf 3408249))) (node (node (node (lf 1140924421) (lf 98967321215016) (lf 1140924421) (lf 1140924421)) (lf 1387141674136125460) (lf 999917878962176198) (lf 1153060609606910172)) (node (node (lf 120407194820755) (lf 15772319828) (lf 120407194820755) (lf 120407194820755)) (lf 1581121) (lf 1004422578034032798) (lf 3309861)) (node (lf 1035923583015338118) (lf 15637995717) (lf 136905372803301) (lf 3391829)) (node (lf 7449485359) (lf 14027448519) (lf 132507192107185) (lf 10604380176))) (node (node (node (lf 112711552868493) (lf 13087703092) (lf 112711552868493) (lf 112711552868493)) (lf 136902151184565) (lf 6376104027) (lf 141304224751809)) (node (node (lf 106113677910161) (lf 131956428636256) (lf 106113677910161) (lf 106113677910161)) (lf 141300197728433) (lf 9445746397715736690848) (lf 3178801)) (node (lf 128104984289445) (lf 1044953874766004360) (lf 1941739) (lf 3162467)) (node (lf 8781505959783715618958) (lf 12396716465226540220432) (lf 679987) (lf 16912613392)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 14698586323) (lf 3080313)) (node (node (lf 7674638256168252850312) (lf 131954281152576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738222026805) (lf 53332555767885) (lf 3416479)) (node (node (lf 55528088969221) (lf 136355548954736) (lf 55528088969221) (lf 55528088969221)) (lf 55531042086981) (lf 1062975421309026468) (lf 3506497)) (node (lf 1433763) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3375473))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 8855234388183685070992) (lf 121510599237829) (lf 16980599003)) (node (node (lf 5704687637) (lf 1925315) (lf 5704687637) (lf 5704687637)) (lf 1564735) (lf 6510338139) (lf 3424537)) (node (lf 8412526040113556504708) (lf 179225630400578) (lf 9076870068535266164902) (lf 3260747)) (node (lf 11879686285) (lf 15906611405) (lf 1080995317913600174) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447589) (lf 1108007568553951430) (lf 1153060608667254972)) (node (node (lf 119859250970779) (lf 15034138720) (lf 119859250970779) (lf 119859250970779)) (lf 175926223028284) (lf 1585320401457348688) (lf 3309863)) (node (lf 26940786663433) (lf 15638143175) (lf 136904835899561) (lf 3539285)) (node (lf 4228243471) (lf 16040714439) (lf 141303419314353) (lf 105562780467216))) (node (node (node (lf 87420906365063) (lf 125356405981236) (lf 87420906365063) (lf 87420906365063)) (lf 136351858458792) (lf 8255168603) (lf 141303956250849)) (node (node (lf 105563922088080) (lf 15301697636) (lf 105563922088080) (lf 105563922088080)) (lf 7121298999747529801888) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 8560081976655523119240) (lf 876621) (lf 1941613) (lf 3457381)) (node (lf 62125695688745) (lf 132506252353743) (lf 2023635) (lf 12080889908)))) (node (node (node (node (lf 1089541) (lf 548899) (lf 1089541) (lf 1089541)) (lf 106114751766697) (lf 14698569875) (lf 136905775456473)) (node (node (lf 14161191059) (lf 14228676692) (lf 14161191059) (lf 14161191059)) (lf 4362575925) (lf 123709890978005) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 1612349146651181126) (lf 3195205)) (node (lf 1925307) (lf 7315529805) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1335403) (lf 13221666949) (lf 13221666949)) (lf 483379) (lf 990910679573217476) (lf 141304224768237)) (node (node (lf 116558232961156) (lf 16644595832) (lf 116558232961156) (lf 116558232961156)) (lf 532543) (lf 123710025195679) (lf 3244315)) (node (lf 6912598055) (lf 15503909063) (lf 15638257893) (lf 3211601)) (node (lf 15906218149) (lf 1695823) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 846777897163571348) (lf 15101272279) (lf 7449862207)) (node (node (lf 1279072873453092876) (lf 1925334) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 106115691421873) (lf 123710025212121) (lf 3457321)) (node (lf 1333091880732508168) (lf 15638143185) (lf 16175145129) (lf 3342687)) (node (lf 12819243183) (lf 1712209) (lf 9445818464107209818288) (lf 14362476560))) (node (node (node (lf 113811198713999) (lf 131953475846196) (lf 113811198713999) (lf 113811198713999)) (lf 4094124083) (lf 16846135515) (lf 1157563659344281824)) (node (node (lf 319523) (lf 16913301604) (lf 319523) (lf 319523)) (lf 9445602264933327044768) (lf 59930162274341) (lf 3522869)) (node (lf 385069) (lf 745539) (lf 13429734148749316948012) (lf 3424615)) (node (lf 26941055115281) (lf 14027432081) (lf 2056371) (lf 14228373588))))) (node (node (node (node (node (lf 141841429446660) (lf 1294443) (lf 141841429446660) (lf 141841429446660)) (lf 62125695639569) (lf 16174948497) (lf 16712130791)) (node (node (lf 44531361882121) (lf 116561118134336) (lf 44531361882121) (lf 44531361882121)) (lf 12819341499) (lf 14698569883) (lf 3195139)) (node (node (lf 1466531) (lf 16913317990) (lf 1466531) (lf 1466531)) (lf 680003) (lf 1603340847750348836) (lf 3506487)) (node (lf 876591) (lf 1794253) (lf 139104396091597) (lf 3195245))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (lf 132503030833297) (lf 51132995510293) (lf 1153058410315055288)) (node (node (lf 172037) (lf 15301640259) (lf 172037) (lf 172037)) (lf 139100906021045) (lf 139103322218701) (lf 3244301)) (node (lf 125906229469349) (lf 14295801989) (lf 128108608413863) (lf 3211591)) (node (lf 7315267629) (lf 7315628109) (lf 7449731119) (lf 3539315))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 122609976631495) (lf 141304224653501)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 106115691307167) (lf 122609976598687) (lf 3522845)) (node (lf 127005338427527) (lf 8486466157489704943750) (lf 16712016103) (lf 3162451)) (node (lf 1433647) (lf 7449731143) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 3020038157) (lf 16912810024) (lf 3020038157) (lf 3020038157)) (lf 516135) (lf 16711885013) (lf 1720442135247568958)) (node (node (lf 999903581619609754) (lf 126458870415456) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115557171377) (lf 8302034753247350751392) (lf 3309867)) (node (lf 128104984289447) (lf 1044949476048404616) (lf 909419) (lf 3490145)) (node (lf 12819226767) (lf 53331750395921) (lf 1007667) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 2064542) (lf 1597573) (lf 1597573)) (lf 91882494649641645491191824) (lf 6107603027) (lf 3080313)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845856923) (lf 53332555817045) (lf 3293443)) (node (node (lf 55528357437477) (lf 16644923512) (lf 55528357437477) (lf 55528357437477)) (lf 1728707) (lf 1062977070778040516) (lf 3408193)) (node (lf 1417379) (lf 1925327) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (lf 132504104607889) (lf 12544200348022960848916) (lf 1007707)) (node (node (lf 5704425477) (lf 876611) (lf 5704425477) (lf 5704425477)) (lf 139100905971885) (lf 1135030266232520908) (lf 3522833)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 9076870068535266394278) (lf 3162443)) (node (lf 7315234829) (lf 15906513101) (lf 132507191861423) (lf 3424633))) (node (node (node (lf 2751537157) (lf 105564391079976) (lf 2751537157) (lf 2751537157)) (lf 1387137825643986964) (lf 1108007568621101266) (lf 1153060609606910140)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 35738356260913) (lf 1843297) (lf 3326245)) (node (lf 1384489) (lf 14564335815) (lf 16175145189) (lf 3424597)) (node (lf 4228243495) (lf 14966989007) (lf 141303419363537) (lf 9663963152))) (node (node (node (lf 94567664820356) (lf 116560312827956) (lf 94567664820356) (lf 94567664820356)) (lf 136901614280873) (lf 6241869907) (lf 141304224686305)) (node (node (lf 123705863954577) (lf 136354475212896) (lf 123705863954577) (lf 123705863954577)) (lf 106115288670369) (lf 9445746396616225063072) (lf 3211569)) (node (lf 101716168319113) (lf 647245) (lf 1958123) (lf 3195235)) (node (lf 1450033) (lf 15101206735) (lf 1666398938913718322) (lf 1294371)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 106114751783057) (lf 14295916691) (lf 3080313)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362575931) (lf 6510321749) (lf 3449251)) (node (node (lf 55528894341157) (lf 16913399920) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128261) (lf 1062977070777794724) (lf 3522881)) (node (lf 1532079) (lf 1679437) (lf 1957999) (lf 3408241))) (node (node (node (lf 10000375941) (lf 15436374118) (lf 10000375941) (lf 10000375941)) (lf 1466419) (lf 121510599237781) (lf 16980598971)) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (lf 4362592315) (lf 6510338127) (lf 3473689)) (node (lf 1368103) (lf 14430101703) (lf 9076870067985174806694) (lf 3293515)) (node (lf 15906250925) (lf 14832738445) (lf 1076488969238724782) (lf 3539321))) (node (node (node (lf 9731907719) (lf 14362673192) (lf 9731907719) (lf 9731907719)) (lf 103916265447573) (lf 123709622509781) (lf 8255299679)) (node (node (lf 119859250946194) (lf 15302574180) (lf 119859250946194) (lf 119859250946194)) (lf 175926223028272) (lf 193520556818524) (lf 3375401)) (node (lf 26940786647049) (lf 14564335813) (lf 15638241449) (lf 3211615)) (node (lf 7449600047) (lf 16040845519) (lf 9445818464107210014928) (lf 9664225296))) (node (node (node (lf 113809185431687) (lf 126455917625396) (lf 113809185431687) (lf 113809185431687)) (lf 136352328261800) (lf 6376087579) (lf 141303956250817)) (node (node (lf 123156108132496) (lf 15772450916) (lf 123156108132496) (lf 123156108132496)) (lf 9445602264933595545776) (lf 15504023779) (lf 3424565)) (node (lf 8560118005452542083208) (lf 647235) (lf 62129722662989) (lf 3539301)) (node (lf 35737416622097) (lf 123709085573265) (lf 2023603) (lf 12886196288)))) (node (node (node (node (lf 872488965) (lf 1597475) (lf 872488965) (lf 872488965)) (lf 97318390276241) (lf 8043744303020015894674) (lf 141303956185273)) (node (node (lf 12013756563) (lf 1753155) (lf 12013756563) (lf 12013756563)) (lf 4362575917) (lf 139103322218715) (lf 3383707)) (node (lf 88255274414894044026257412) (lf 14295867589) (lf 1612349146651181094) (lf 3227973)) (node (lf 1053944579064430754) (lf 5436448781) (lf 7584211023) (lf 3506545))) (node (node (node (lf 13221798021) (lf 1925283) (lf 13221798021) (lf 13221798021)) (lf 12550840499) (lf 990910679573217428) (lf 141304224768221)) (node (node (lf 116560313360530) (lf 2064451) (lf 116560313360530) (lf 116560313360530)) (lf 4362592303) (lf 123710025162959) (lf 3277083)) (node (lf 10847144907794660253730) (lf 14430036103) (lf 128108608659625) (lf 3244369)) (node (lf 12684992653) (lf 5436465223) (lf 62129856716849) (lf 3359103))) (node (node (node (lf 11342585993) (lf 11275165736) (lf 11342585993) (lf 11342585993)) (lf 828761849185206420) (lf 136904298930391) (lf 210014909087838)) (node (node (lf 1279072875734843412) (lf 16107880560) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 106115691389105) (lf 123710025212065) (lf 3522857)) (node (lf 1333091880732491784) (lf 14564335753) (lf 16712016041) (lf 3375457)) (node (lf 16040468655) (lf 62128917192783) (lf 9445818464106941382832) (lf 123154966773776))) (node (node (node (lf 113811198828687) (lf 136351522422836) (lf 113811198828687) (lf 113811198828687)) (lf 4094124059) (lf 14832853147) (lf 1157563658807279808)) (node (node (lf 417827) (lf 15435915366) (lf 417827) (lf 417827)) (lf 9445602263833815416992) (lf 1603340847750594628) (lf 3359031)) (node (lf 483373) (lf 876635) (lf 13429720636300764741676) (lf 3457383)) (node (lf 62125695672361) (lf 132506252353741) (lf 1859795) (lf 1753246))))) (node (node (node (node (node (lf 1106053) (lf 1925278) (lf 1106053) (lf 1106053)) (lf 62126769446929) (lf 132506252353681) (lf 16712130775)) (node (node (lf 10035389073414974177288) (lf 14362869824) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685107355) (lf 16846119067) (lf 3227907)) (node (node (lf 1859747) (lf 16107044971) (lf 1859747) (lf 1859747)) (lf 811075) (lf 130307766132933) (lf 3522871)) (node (lf 876603) (lf 1925325) (lf 139104396091565) (lf 3309933))) (node (node (node (lf 2483200005) (lf 1753123) (lf 2483200005) (lf 2483200005)) (lf 106114751733905) (lf 1531274456545771588) (lf 1121531562716496056)) (node (node (lf 434197) (lf 15302418532) (lf 434197) (lf 434197)) (lf 106115557138605) (lf 139103053717709) (lf 3326221)) (node (lf 125905424130181) (lf 15369543813) (lf 127008828350631) (lf 3227975)) (node (lf 4094009381) (lf 6241755149) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 891803995215036551) (lf 2064419) (lf 891803995215036551) (lf 891803995215036551)) (lf 11363464594523139899412) (lf 135804653068487) (lf 141304224522429)) (node (node (lf 155037179789339) (lf 126458065109076) (lf 155037179789339) (lf 155037179789339)) (lf 105565935583406) (lf 1008928926708973774) (lf 3178789)) (node (lf 783718705347707014) (lf 14027382981) (lf 136904835915945) (lf 3277139)) (node (lf 3288719399) (lf 7449862223) (lf 1657386792661942320) (lf 3506559))) (node (node (node (lf 5167521805) (lf 105565196386356) (lf 5167521805) (lf 5167521805)) (lf 170428463464486) (lf 16711950553) (lf 141304224751857)) (node (node (lf 999903581619609742) (lf 15033262176) (lf 999903581619609742) (lf 999903581619609742)) (lf 106115557171361) (lf 9445746397716005191840) (lf 3326251)) (node (lf 101716168335497) (lf 1044953874094915720) (lf 876643) (lf 3514795)) (node (lf 16040583343) (lf 62127843418129) (lf 811091) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 1522266157712302146) (lf 3080313)) (node (node (lf 7674638247921714299016) (lf 12885778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9224227824150620029082) (lf 6510321755) (lf 3326211)) (node (node (lf 29139809902597) (lf 2064491) (lf 29139809902597) (lf 29139809902597)) (lf 1859779) (lf 1062977070778040484) (lf 3440961)) (node (lf 1532077) (lf 1794243) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 10000343173) (lf 15301640227) (lf 10000343173) (lf 10000343173)) (lf 7084346957107568115856) (lf 1531274456545656852) (lf 1007675)) (node (node (lf 5704687637) (lf 1925187) (lf 5704687637) (lf 5704687637)) (lf 864795044787683500) (lf 1135030266232471756) (lf 3375385)) (node (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3195211)) (node (lf 11879686309) (lf 14832738501) (lf 131407143362735) (lf 3449251))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 1387141674136010772) (lf 1108004270019068102) (lf 1153060609606779068)) (node (node (lf 102265185853586) (lf 136353669906516) (lf 102265185853586) (lf 102265185853586)) (lf 1441187619047702576) (lf 53332690051153) (lf 3211559)) (node (lf 26940786663461) (lf 15638077639) (lf 132506789388457) (lf 3473749)) (node (lf 3154436111) (lf 16040730831) (lf 141303419347153) (lf 10939924496))) (node (node (node (lf 112161729912964) (lf 14362771508) (lf 112161729912964) (lf 112161729912964)) (lf 136902151184553) (lf 8255152219) (lf 141304224686273)) (node (node (lf 123708011454623) (lf 16913268832) (lf 123708011454623) (lf 123708011454623)) (lf 141300197695665) (lf 1859683) (lf 3326257)) (node (lf 6789194545579406164104) (lf 630851) (lf 1925347) (lf 3375461)) (node (lf 35737416622121) (lf 16174948559) (lf 2056439) (lf 1335454)))) (node (node (node (node (lf 1597587) (lf 12885426211) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 14698602707) (lf 3080313)) (node (node (lf 10403094675) (lf 16913006656) (lf 10403094675) (lf 10403094675)) (lf 4094124085) (lf 6510321741) (lf 3482023)) (node (node (lf 55528894275589) (lf 16913465464) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 1892455) (lf 3547567)) (node (lf 1925295) (lf 5436448837) (lf 7584211047) (lf 3441009))) (node (node (node (lf 11074117765) (lf 876579) (lf 11074117765) (lf 11074117765)) (lf 434227) (lf 119311307415701) (lf 16846119099)) (node (node (lf 117110136283269) (lf 16107724912) (lf 117110136283269) (lf 117110136283269)) (lf 4362592315) (lf 1576312652513886286) (lf 3490073)) (node (lf 3154452519) (lf 15503843527) (lf 132506789404901) (lf 3342667)) (node (lf 12684992677) (lf 15906480269) (lf 1974385) (lf 3187075))) (node (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (lf 101716973625493) (lf 14564384981) (lf 8255299647)) (node (node (lf 6241296397) (lf 15436791910) (lf 6241296397) (lf 6241296397)) (lf 175926223011888) (lf 193520556818512) (lf 3408169)) (node (lf 1333091880732508196) (lf 15638143173) (lf 16712081641) (lf 3293535)) (node (lf 91277957943850287122137102) (lf 16040714383) (lf 9445818464107210014896) (lf 13087408144))) (node (node (node (lf 96217938927759) (lf 12080472116) (lf 96217938927759) (lf 96217938927759)) (lf 1531963) (lf 8255135771) (lf 141303956119745)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 9445602264933595545760) (lf 8634112179769926238370) (lf 3473717)) (node (lf 8560118009301034123400) (lf 745551) (lf 62129722662957) (lf 3359079)) (node (lf 62126769446959) (lf 15101206733) (lf 2056419) (lf 1294403)))) (node (node (node (node (lf 1409359877) (lf 1335363) (lf 1409359877) (lf 1409359877)) (lf 132503030833321) (lf 1744981) (lf 141303956054201)) (node (node (lf 14161240211) (lf 1753283) (lf 14161240211) (lf 14161240211)) (lf 4094074925) (lf 139103053766869) (lf 3178761)) (node (lf 99517413531813) (lf 15369609413) (lf 1612345298024710182) (lf 3293509)) (node (lf 1417261) (lf 6241755205) (lf 7584210991) (lf 3539313))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 972894631594852500) (lf 141304224768189)) (node (node (lf 116560313360516) (lf 2064579) (lf 116560313360516) (lf 116560313360516)) (lf 516155) (lf 123710025162911) (lf 3375389)) (node (lf 96218610196615) (lf 15503777927) (lf 136905372803303) (lf 3260753)) (node (lf 15906349229) (lf 6376005711) (lf 62129722499121) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 15771959336) (lf 756683911430455428) (lf 756683911430455428)) (lf 846776247694688404) (lf 16711885015) (lf 210014909087806)) (node (node (lf 1279072875734794252) (lf 16644751480) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 106115691389089) (lf 123709890961617) (lf 3162411)) (node (lf 97318121824421) (lf 15638143113) (lf 9150666052579048063144) (lf 3408225)) (node (lf 12819226791) (lf 53331750412305) (lf 9445818463007429755056) (lf 125353990062096))) (node (node (node (lf 927828394321764486) (lf 16912908340) (lf 927828394321764486) (lf 927828394321764486)) (lf 8254890043) (lf 14967070931) (lf 1157561459784024256)) (node (node (lf 811043) (lf 15772467302) (lf 811043) (lf 811043)) (lf 1597507) (lf 1603340847750594596) (lf 3408183)) (node (lf 876589) (lf 12175328519692063703106) (lf 139104396091621) (lf 3506535)) (node (lf 62126769446957) (lf 132505178579089) (lf 1859763) (lf 15033679968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246635987af0ec1 0x1dc248dc5e30cc1 0x247e3ca891d8f76 0x8dc490c0af0495) (w 0x24963df86fc9247 0x13400249278d5e 0xb0409b82669253 0x1b1c371811b0312)) (q (w 0x1a0434386830d12 0x165c32f492b800a 0x1bc03a808e925b 0x17e421e40758726) (w 0x1efc3de492f8c96 0x112c2f984509263 0x12f4228c3350897 0x2dc192843e9267))) (q (q (w 0x24de053824a926b 0x77c0a549398536 0x1b463c786d09277 0x24f634e87bd0cc5) (w 0x21ec43f857f10e5 0x25061368626927f 0x250e33586691111 0x250c4778677112d)) (q (w 0x251e2f7864a928b 0x23bc44b80ef1019 0xb0c162819c9293 0x2536278851a9297) (w 0x253e43e846510d9 0x25463de87bf0f51 0x1eb430949538c22 0x255e3b089558d2a)))) (q (q (q (w 0x23b440580ef1129 0x1bd43d786c092b3 0x91e12380df12b7 0x1eec386495d853e) (w 0x2586137862892bf 0x1d724b1c7b90e5d 0x135c4b2c7bd0f7e 0x1a743d085ec92cf)) (q (w 0x1bd63d786f48f43 0x1d2a4b4c55d0c51 0x25b63af896b8f76 0x14324b7c57f0a19) (w 0x24f43ae49718aaa 0x25ce19d8530927b 0x1c4c3b2c7670ec9 0x25de4af86f292eb))) (q (q (w 0xa0c0634979859e 0x1bcc126428388ee 0xcec22744778d26 0x25f600f824c92f7) (w 0x1b044bfc7af0e99 0x9324c0c0df085a 0x260e3a886990df2 0x13624c2c4bf0899)) (q (w 0x261e3a586930ebe 0x184a4c4c31d0875 0x2636349898b8f56 0x2646215898f8e96) (w 0x19824c9c33d0895 0x1efc38549958576 0x25564aa870e932f 0x1c2c16a499985aa))))) (q (q (q (q (w 0x1c2a4cdc7bd0d3a 0x155c314499d924a 0x26862fa825a933f 0x1bca4d1c21b0339) (w 0x8dc4c6c24d131a 0x269e010801f134b 0x73e0e981cf04cd 0x25540e9c2bb05a9)) (q (w 0x26ae11482fc9353 0x9324d6c6fd04cd 0x15cc32849af846e 0x179432e49b18916) (w 0x26d63df87929367 0x194a4dbc5c70eee 0x17ec32649b98afe 0x1a6634c86c29377))) (q (q (w 0x1cd2361c95709ad 0x6241bf86e50eb2 0x26fe3038624937b 0x270605a823f04b5) (w 0x189a4e1c0b50031 0xcf400c49c58aba 0x2726154864e938f 0x1b0434a874d085d)) (q (w 0x193a34ac49501b6 0x36c06c848b0522 0x62434886e681b3 0x1d3630386268dcf) (w 0x272e37987bb0f55 0x86c4e6c6350339 0x165c33149cf841e 0xd9c1d4836893a3)))) (q (q (q (w 0x274e3dd86f28753 0x22ee42288bb0031 0x1be24eac5850ca5 0x10aa4ebc7510ece) (w 0x113a4c1c2371306 0x265c3de49d9867a 0x266e4cd8662932f 0x10ba4edc97705ad)) (q (w 0x1d9c3a84987930e 0x277613686228ea3 0x5e24e3c30b138d 0x40c0ba49df8452) (w 0x15cc32949e18202 0x1eb63d787ac93c7 0x1efc3bb49e58e1e 0x27a6316866093cf))) (q (q (w 0x19824f5c57f0ba9 0x18cc24449ed8bca 0x27c625284e293df 0x6224f9c5eb0855) (w 0x26d43de46e58dca 0x27d623e84e6936b 0x1e6430786970f61 0x1ddc28d46978b8e)) (q (w 0x27de27885970d3a 0x1fe63f787f90031 0x27e62ad822902ed 0x270a4cec99d05a5) (w 0x276c12749c3816e 0xb4a4edc1110406 0x1a4c38689fb8576 0x27f611b824b0de6)))))) (q (q (q (q (q (w 0x23824ffc26f110e 0x19ac4704a018cce 0x276c502c8871407 0x27fc42a8a0111ba) (w 0x27fe14d8a0493b7 0x110c20983b30725 0x6ec0968039087e 0xc8c286851102c2)) (q (w 0x29c4ff89db11aa 0x189c46d810310de 0x97a4edc6050c42 0xeac158836b0062) (w 0x6418e8443094e 0x180420984150726 0x8fc23d86028563 0xc9418e80190726))) (q (q (w 0x270c158843f087a 0x9b40a3818b032a 0x236c08189db04d6 0xb5a158c6050c4e) (w 0x1241b549c383da 0xaec13349db87b6 0x281634e86fd1403 0x267615d899d04cd)) (q (w 0x281e37987bb0dad 0x282636c87af0e1d 0x10f2263c483098d 0x1c2a505c6030c7a) (w 0x1442502c1d3140a 0x18dc3014a0d8646 0x28462f5824a941f 0x284e20884810899)))) (q (q (q (w 0x1f0c380c7af0e01 0x285e3d38686942b 0x164a50cc0050dc6 0x286e28685110376) (w 0x1b6250ec2ad0339 0xa9450e46d98f5e 0x1450b8730943b 0x8dc1244a1786fe)) (q (w 0x28863d38730943f 0x13624d6c69d1359 0x162c2864a23892a 0x289e2f48266944b) (w 0x1402514c23704cd 0x25943304a2b8222 0x1a3e348868e945b 0x13f2348c23f0141))) (q (q (w 0x1d2c3b884270bce 0x4440ab47718d26 0x28c615d8a28945f 0x180a519c5e70855) (w 0x2cc2144a358c66 0xa4417c4a37892a 0x25de4bb82d29473 0x6d42ea4a3b8496)) (q (w 0x11643104a3d8bba 0x290610182d4947f 0x290e0ec8163028d 0x135a35cc69b0d71) (w 0x18143114a4587d2 0x29263438004948f 0x76417a4a4b8d12 0x17ac2144a4d83be))))) (q (q (q (q (w 0x1d2c528c24d149f 0x76417c4a538de6 0xaec5204a5583be 0xaec520885494af) (w 0x283e20b8a0e9483 0x10ba52cc6e70f21 0x28c2174a5b8152 0x1b7634d86dc94bb)) (q (w 0x26ba383c69b0e0d 0x1a6c37d4a5f815e 0x1bee50c81888d37 0x294a50cc0a90185) (w 0xc442884a61815e 0x1d2c530842f0212 0x1b8c0c44a61815e 0x2996398837e94c7))) (q (q (w 0x1e62533c2a10339 0x29a63b187998f36 0x97a535c4d90b92 0x1eec3584a6d8bf6) (w 0x80c51746f38de6 0x1d2c054842894df 0x6dc12d4a718f76 0x29d6057824c94e7)) (q (w 0x188a53bc29b1339 0x180a53cc66b04de 0x90a31fc2590c7e 0x17944ca4a7b813a) (w 0x1a7437e87bd1402 0x29fe11a8a0494fb 0x2a0634486871251 0x1352541c58d0a1d)))) (q (q (q (w 0x249c0614a85892a 0x2802493c0af1452 0x25ac3584a8793da 0x2a2e061842b1513) (w 0x12546c493084d 0x10ba340c6830d02 0x1d2c2144a8f892a 0x12542144a918d26)) (q (w 0x2a5619d88e09527 0x1ad436dc79b0db5 0x3e407e8a74952f 0x24a649480c29533) (w 0x221a54dc04f0fb5 0x2a7654a866b0676 0x2984529811111a9 0x845244a53815e))) (q (q (w 0x1bc43718a5f0d12 0xa640fb869d0312 0x267450286fd0526 0xaec11b8a01124e) (w 0x1ace3d786b28dc7 0x2a4438649278e1e 0xb542de84d89493 0x1d2c349870d0ebe)) (q (w 0x28042f284290cbe 0x237454e81350576 0x125454a86670676 0x29863de86fd0152) (w 0x2984548c5eb1401 0x298637e8a9d026a 0x1a7c343892900a1 0x1cb439886830d12))))))) (q (q (q (q (q (q (w 0x12cc1f183e906fe 0x135426c8023096a 0x1d243ae80c3085e 0x2a4530869d0d5e) (w 0x2364413889d092a 0x2a54333833b11ba 0x29042f58a488d07 0x277424a80a91402)) (q (w 0x1b8c4374687826a 0x227441388d90d0e 0x14943028683026a 0x290a343c6fd0676) (w 0x177446e46898206 0x14a402286870d12 0x1a0c310834d0c46 0x1a1e19d85250c0a))) (q (q (w 0x21ba398c95f0e95 0x23743718a4104da 0x177444e882711b2 0x1a1c34e870b0d12) (w 0x188c2948045026a 0x18143418621069a 0x2a4a1a6c33b0a4a 0x3ac3ed45298152)) (q (w 0x135402784b101ce 0x1ff4358875f0186 0x2bc24a8a530d26 0x7840ef885510de) (w 0x40c53c826b028e 0x1a0c1a688870c46 0x114302833b152a 0x29621a6c5270a4a)))) (q (q (q (w 0x19840ea85a7056e 0x29c06146838cba 0x30c379824c8d0f 0x51e08181468d13) (w 0x11943104693808a 0xd3419d88c08d3b 0xc2c19b82b0869b 0xcec2938525008a)) (q (w 0x149e2de84d68563 0xd3423282b10699 0xd3623286268563 0x30a371c32d0a21) (w 0x12c422646f38156 0x24a64ba84d88e97 0x1b524afc23504b9 0x1bf637e89758f7e))) (q (q (w 0x922520c6670bb9 0x1044226497792ee 0xa3414586029487 0xdfc4b187549493) (w 0x294e10082d692c7 0x170a52cc2a714cd 0x167c0f9865d136a 0x298639882d4936b)) (q (w 0x143a533c4bf09c9 0x55a53cc5110762 0x1efc3b74a9d8dba 0x2a7e2f484fe8f7f) (w 0x11643134aa1849a 0xbdc10a8a589547 0x142412c4aa585f6 0x18942f785f50c9a))))) (q (q (q (q (w 0x11744df45098c52 0x17ec0d78258937f 0x1972553c1b50c9a 0x1efc3de4aa98b2e) (w 0xd9c200855e8f7b 0x1f0a3dfc45b06c6 0x118c3124aab8f5e 0x14e427a8530955b)) (q (w 0x19dc4df4aaf8c0a 0x105c25c84489563 0xaa44888a589567 0x2ade2cb8520956b) (w 0x1cec38dc7b90e35 0x2aee2a886269573 0x63c11e812f04b1 0x2afe1e985b2957b))) (q (q (w 0x1e5a560c5450c4d 0x14743bd85c30f5e 0x247e48f85c28f2f 0x170a561c5970a35) (w 0x178428d4ac58b2e 0x12941fb84ec958f 0x2b2e2ab89089593 0x252a555caab0ef5)) (q (w 0x2b3617b82fd0446 0x13aa3bec79b0ef9 0x25d43bb4acf897e 0x25d64eb842c8eef) (w 0x189a3b9c79b0ee5 0xbea568c6050a72 0xa9c52c894b03b2 0xbf4110894a95a7)))) (q (q (q (w 0x1dc0f54ad585ee 0x2964569894b042a 0x147a569cad5054e 0x11545214ad78662) (w 0x2b662bf864c9487 0x14c256dc5970a39 0x17fc12c4add8082 0x2b862ff825c95bf)) (q (w 0x12571c3ad09d9 0x4e4481468f8d1e 0x2b9e25c844a95cb 0x1472574c0730125) (w 0x1ea43064aeb89e2 0x2bbe19f836895db 0x1642539ca7304b9 0x193c28481bb094a))) (q (q (w 0x17d412c85ef0c9a 0x8043f34af18c4a 0x1c5c38a4af38406 0x2bd6278851e8e2b) (w 0x97421f8323025d 0x3bc4a582fa95ef 0x3c00380ba95f3 0x2bf6555866295f7)) (q (w 0x10f23bdc7af0ef5 0xa8c0ce47af8946 0x13d42954aff8556 0x2c0e10288929603) (w 0x119c4cf4b058fa6 0xdfc510871c960f 0x88c17e4a218636 0x17dc28942a7854e)))))) (q (q (q (q (q (w 0x4ba585c64b1613 0x2c3608080370372 0x90a0a4c1030291 0x15c431c4243820a) (w 0x16d62b685b48c73 0xd122d8c56d0b61 0xc3c27b43458616 0x1076186841c89ef)) (q (w 0x24ca197c309065d 0x40c0a5493388b6 0x16ce2b685b28297 0x164a2c8c56b0b21) (w 0x40409745938ad6 0x4b6080812c825f 0x4ca098c1010261 0x40c49d41338202))) (q (q (w 0x28fe3038a3e9277 0x2a8a53dc28b14f5 0x15b455f4aa38c0e 0x2c1e3398b06957f) (w 0x15ea2bec5630af9 0x3ec09e457b8ac6 0x103e182840e827b 0xcca18dc3010635)) (q (w 0x3e408c43338606 0xc6618083188233 0x13ca2d3c5650b4d 0x3e408d44f38ace) (w 0x47607c811c8237 0x2a9a3a6c45f0e99 0x66455e4aa7855a 0x2b560758ad4957b)))) (q (q (q (w 0x1d2569c0eb15a5 0x3e449540758026 0x1a3634680049257 0x12342c6850009) (w 0x1b7c0c440058d16 0x62637081888d17 0xdfa0ebc6e903ad 0x1cbc1bf46df8e5a)) (q (w 0x1ba6399837e8dc3 0xdfa396c73506fd 0x1d1c207437f8e6e 0x103e3a2840e8e5f) (w 0x13ca399c76d09e5 0x1e8c2f644f38ed6 0x17b63d285ec8e6b 0x1aaa39ac7bb0e69))) (q (q (w 0x1e6c0eb46ab8f36 0x1ade3b386b683af 0x1ab2362c7170d89 0x1edc39146ad8e2e) (w 0x1a2e3db868a8e2f 0x103a36fc7b70dbd 0x1edc279440f8f6e 0x1c8e3dc878489e7)) (q (w 0x622342c7b90d09 0x1ee437041898f72 0x1cce3dc87328dc3 0x1c72364c7a70d91) (w 0x1e9c393471d8f4e 0x1cde3c7873e8e4f 0x1ba2002c78f0009 0x1d6435046e98f1e))))) (q (q (q (q (w 0x1c7e3ac871e8d43 0x1d02394c7590e51 0x1d643ab473f8eb2 0x1a363ac868c8e83) (w 0x1b32396c7590e59 0x1c2435346cd8e12 0x1bbe38486ee8d4f 0x62384c8b30031)) (q (w 0xc3400c43898712 0xc261848018861b 0x623a2c81d0031 0xbfc00c47479162) (w 0xc2e185801885ff 0x62187c30f0031 0xe3c00c43838706 0x1d5e4288018871f))) (q (q (w 0x623acc8a70031 0x220c00c47679136 0x1db645f80188ed7 0x623c2c8b70031) (w 0x22ac00c478f913e 0x1e8e45180188f37 0x623d2c86b0031 0x5c1c940198fae)) (q (w 0x1e9e4108392802f 0xe4a006c00d0725 0x20f43d340138026 0x1c2641e87088727) (w 0x29ea27bc10709ed 0x3dc3a247a7820a 0x1d1e41d87468e8b 0xc3a17fc81f05fd)))) (q (q (q (w 0x3fc279430f820e 0x1cce07f873289e7 0x1d623abc8110ead 0x20943b347599062) (w 0x1dae40c876a8ecf 0x1e123b6c8490ed9 0x20a43c747859082 0x1e6e41a879a8f1f)) (q (w 0x1e923d1c82d0f45 0x1f3c00c47a5902a 0x1ede2f78a128033 0x2a8203ac00700e9) (w 0x255416b47b98222 0x1f3e11c86fa8f77 0x10042a6832306d5 0x29cc018812e8faf))) (q (q (w 0x5c45d481d84ba 0x2086486800d0026 0x21462c881bf0c9d 0x10f422183b10bf2) (w 0x92a435c4a3125e 0x8dc441c60f1396 0x227e11f825c9137 0x279416948a3824a)) (q (w 0xe844de48a78c22 0x13fc2808563034a 0x21ec2cb88749157 0x22ce10389989163) (w 0x192a45bc12304b9 0xfcc271485190a2 0x24be24584d4917f 0x9624f2c457087d)))))))) (q (q (q (q (q (q (q (w 0x2af411e8a138072 0x2a8638c831894f7 0x261a587c40d142d 0x10ba4c3c4950152) (w 0x2a4544c0c31512 0xf8c5354b11892a 0x6ec2c84a6b8aea 0x193432782590766)) (q (w 0x114a589c5ef0bea 0x27cc1254b158962 0x27324f9c9d312d6 0x2736329864f036a) (w 0x185c3da871514ad 0xe40dd812e962f 0x193c2fd825904b6 0x29ec12d4b198ca6))) (q (q (w 0x8540ce4a7b847a 0x12404a42218442 0x5340848b0d02ba 0x2c7609c851c9637) (w 0x231c58fc4f10b2e 0x14d2591c6091643 0x197c2ca8b258676 0x231c53185ff0c5e)) (q (w 0x99409b8a4b04be 0x43408981350272 0x3040ae815b0212 0x226441188c50146) (w 0x24c43da86dd1192 0x2c9e46786170f52 0xafc0ab810d0dc9 0x27a2594c2c104ca)))) (q (q (q (w 0xf8c1bf49e98966 0x15d41bf4b2b87ba 0x2cac26b85c9096a 0x1a3c3468b2913d2) (w 0x231459380c3009a 0x1ae446488991046 0x1ea449887b50dba 0x1ec43cc87b30eca)) (q (w 0x2caa593c8cf0c2e 0x1972596c9e90d1e 0x15d42e04b2f8c5a 0x2cce2fc844e9663) (w 0x16f459584b3165d 0x196c598837e965f 0x2cbc26b84b50966 0x1b9a59ac2bf0dce))) (q (q (w 0x16f4595865f0c5e 0x2940614b3793d2 0x99c0a98a4b1673 0x1cb453286e50476) (w 0x136426b84b5092e 0x7f459a89e9166e 0x23145938b3583e6 0x1c1c46488991046)) (q (w 0x1ea449887b50d72 0x1ec43cc87b30eca 0x2baa593c8cf0c2e 0x2c8c5934b3b8272) (w 0x185c3d489e7118a 0x26c42e44b23919e 0x2c8c46049b189b2 0x2c9e132815a9647))))) (q (q (q (q (w 0x2c9259ec62b0c9d 0x4d40a784ff09de 0x44c11d86fa967f 0x2cfa5a0c15904ce) (w 0x2cfe30485950b76 0x2d0e2e3865b09ad 0x22145a2c20305ad 0x1c5459182910552)) (q (w 0x2c8e46786170f6a 0x2d1e2b185650b85 0x2d2607d80f902ad 0x2825a5c6b90f3d) (w 0x1b745934b4d8832 0x25ac5878528964f 0x2d1c36e8b490f56 0x1e645a183e307ba))) (q (q (w 0x1343d987650f62 0x10aa5a7c7b5164e 0xc141808b518152 0x1eac4b58b4f16a7) (w 0x200407587de969f 0x2d3e5a7861696ab 0x2c9c026868d1651 0x15dc3cf85c29653)) (q (w 0x103432d8b2b0dce 0x1d4c3b4842909aa 0x2d6636e8b2896af 0xb0424a80a916ae) (w 0x22e44858843057e 0x1da43cf8b4296af 0x210c5ab8b5916b7 0x2d5e47c88b91216)))) (q (q (q (w 0x2d5a5accb2716b5 0x1345874b4f969e 0x125405480c30852 0x2d3e5a78b2296af) (w 0x2d6e39687870af9 0x2d7606180ad0d1d 0x2d745afc04d0d1d 0x124c25a837e96bb)) (q (w 0x2d8659584d909ae 0x29b43284b6396ba 0x4242b9848b0146 0x140427e84270856) (w 0xc141808307114a 0x2d244f48b4716c6 0x247449887650f32 0x1ec435c86dd12d6))) (q (q (w 0x1ed43d587a90f66 0x259426a4a6d8c2e 0x2d9624684b313d2 0x171c2ba859d06fd) (w 0x1d8c3cc8b678b92 0x2da65ae8b631656 0x5745b5c1130d1d 0x2d8436d8b6d96be)) (q (w 0x2da435a86b30ec2 0x22e447c8b6f96ca 0x29b653688431216 0x185e30b86db0f61) (w 0x10aa5b8c8431692 0x29b45914b738146 0x12342134a6d969e 0x2dd625984d4969f)))))) (q (q (q (q (q (w 0x122c4f14b77891a 0x10a25bcc4d90b92 0x1d744b589311236 0x97a5bdc4d50ebe) (w 0x2da25bec0a30212 0xb545b2870f0d66 0x18d43274b698576 0x2d865bb8b6096ff)) (q (w 0x572535c49314d5 0x1b6435980c316fa 0x27a45958b6696fb 0x123c5ba4b6796da) (w 0x1a3c5c0cb2b16eb 0x17d42264b83809a 0x2c6c0d7812e970b 0x13542588b8504be))) (q (q (w 0x10f421f848b064a 0x1ed436e8411029a 0x2c6e22b87b30eca 0x2c9c3d987651705) (w 0x1e645a18b858f6a 0x2d0e3d987650f62 0x2cac5b68b1b0fbd 0x24c43da86dd13d2)) (q (w 0x2c6e1f483db0f52 0x28c061804d1659 0x1ea449886b91636 0x2d7c0ae4b1b8f6a) (w 0xdfc5b68b5b0352 0x135c2478497078e 0x2c6c2e485c709b2 0x1ec43cc86dd1686)))) (q (q (q (w 0x2c6e3da87b30eca 0x1852596cb83164d 0x2db45aa4b43970a 0x2d0c1f489e91656) (w 0x1ea449887b50dba 0x2d7c0614b438c2a 0xf1c12d837f0146 0x17ec178848f092e)) (q (w 0x26c45bc84d909ae 0x1e6458d8b430b8e 0x1ecc3d886b90eca 0xc6258dc6150f6a) (w 0x2d0e27e84ff0226 0xcec5afc4570891 0x2d1c5a48b1a9707 0x1ed436e87b10f32))) (q (q (w 0x2cb258dca6d0c2a 0x2cb65a386dd1692 0x2cb416a8b6d1115 0x2d2438a8b751656) (w 0x1d94596cb470dba 0x1ec43cc87b50f66 0x12c43304b858c2a 0x2de25c3c44d0c56)) (q (w 0x16dc266867f170a 0x1ec43cc87b30eca 0x298a58dcb1b0c2a 0xae4540cb271502) (w 0xb5c14e82d5056a 0x2de636e8b490e2a 0x13c45c2c1390a3d 0x112419d88a89713))))) (q (q (q (q (w 0x171c2f784b10b2e 0x25ea5c5c9b109ae 0x2e36454897b8c12 0x279c5c585b90a36) (w 0x1ec43cc87650f52 0xc0c22b83070822 0x247445284fd0f66 0xc0418386150f56)) (q (w 0x2d405b82fe9717 0x29b45c58b1a971f 0x2e2e5b6837e9637 0x2d241ee83e316ea) (w 0x235444e8b470dba 0xf1c2358b8a9723 0x135c2e485c7074a 0x2e2e5a38b4909b2))) (q (q (w 0x1b743d987651722 0x18543d887990f6a 0x2c6e58d88d5113a 0x240a5c8c33906c5) (w 0x1b745b64b9392f6 0x2e4e58f8b9296db 0x2cac4218b6d0f02 0x104445c890b16ea)) (q (w 0x279c5c94b9588ae 0x2e5422b84110eba 0x135c2588b829727 0x165c48186090822) (w 0xafc5404b958b8e 0x27a45b6837e9503 0x1da43ae89311502 0x15d42cf859d172a)))) (q (q (q (w 0x210c2e485c70aee 0x2a0647c88b91216 0x240c25886091705 0x279c3b28b1f09ae) (w 0x2e4c54087930f3a 0x26223c9c41111f2 0x130c410479d894e 0x1e4c46f4a81898a)) (q (w 0x11323c9cb1b14da 0x29b6208879d1502 0x26de2cb89b7163d 0x136258dc4f11585) (w 0x29ac24a8b5707ba 0x1b745968b8a94d7 0x4c00b876a965b 0x1d945964b57801a))) (q (q (w 0x1ec43cc888b1102 0xb5c30a87b50f66 0xa4430a87b50e2a 0x2e2a596c7930552) (w 0x29ac46788b91726 0x23e445c890b1086 0x1acc36c87990eca 0x1c3c388871312d6)) (q (w 0x237c44a82d70e1a 0x1e4c14882a9165a 0x2cb62f282668f27 0x13625b6c48b0851) (w 0x1cd25c1c49507c6 0x99c28086590842 0x3f407c80ff105e 0x24743da870701f6))))))) (q (q (q (q (q (q (w 0x15942e044218f56 0x10845b18b8b8ac6 0x1ed435c84d909ae 0x1d945bb87b10f32) (w 0x20ba210c6150f66 0x2e4e07c80ff09fe 0x30c13184230e69 0x197c27f84fd02aa)) (q (w 0x2d8c2b4856711e6 0x10842de85bf1726 0x24743da86b916ee 0x1d943d489310f56) (w 0x2d4c131c6150f66 0x1e4c30a87ab12d6 0x115c22644219646 0x55428244238822))) (q (q (w 0x10ec05183110186 0x165c4788457087a 0x182432885730b82 0x12c421184110bde) (w 0x247426c84d70916 0x1d943d887990f56 0x18543da86b90f66 0x2cdc15f86e69647)) (q (w 0x1a3c3904b2f965e 0x22ac5a18113166f 0x61c1be856711e6 0xf8c2df8b93165e) (w 0x7f40f98b2307ba 0x1ea449887ab123a 0x2e320c3c615083e 0xc0c4528b1b08ae)))) (q (q (q (w 0x10443d489e7030e 0x1d2c26b41878c2a 0x1c1c59a437d8822 0x1ea449887b50d72) (w 0x1ec43cc87b30eca 0x236444e88270c2a 0x10843c9818711aa 0xdf4304888c830f)) (q (w 0x7f40f98b2f163e 0x80c44788171102 0xaa4445888708ae 0x24c43b28421030e) (w 0x18543d487b313ce 0x240a0c3c7930406 0x99c58f865f167e 0x247449289e71262))) (q (q (w 0x1abc317823b057e 0x2d845b186e70d62 0x210c0fe81f316ee 0x108647c88b91216) (w 0x292c13382bf14c5 0x30c18b85eb02a6 0x125405489870852 0x1ae44b58931165e)) (q (w 0x1da43af875d0e0e 0x210c0fe81f30842 0x108647c88b91216 0x2d4455c9931175) (w 0x115c21d843d064a 0x2943474b238822 0x12c45914b358186 0x237c26c84d70916))))) (q (q (q (q (w 0x99c0a98b34967f 0x1c1c35c823b057e 0x2cbc59587c90dce 0x2dd459f81fd03e6) (w 0x2cbe45c890b1086 0x202c536c45714d9 0x279c58f89030c12 0x23e446f8b2f0eba)) (q (w 0x1e4c46f8421119e 0x98c4684187830e 0x2d82131c187117a 0x1d94210c6b916ba) (w 0x1b745a488bd0f66 0x1ec43cc8b470f6a 0x234413181870c2a 0x2d1c5354263830e))) (q (q (w 0x2c7c48247939692 0x115c21e4a6b8c12 0x2cfe535844c965f 0x2d405b89d90ed9) (w 0x12c426a848b087a 0x23ec5358457167e 0x1ecc3b287a913ce 0x61c13184110c2a)) (q (w 0x10fa131c18711c2 0x98c48b4a6b8146 0x72c32f4187830e 0xc0421342638392) (w 0x72c3314b3f860a 0x3ec3404b618392 0x13c05684fb02b2 0x10341f58429084e)))) (q (q (q (w 0x1e0c3c386df0e7e 0x13541cd83bf0af6 0x6942b18b3f09b2 0x1eac4b587b50dba) (w 0x13ee30a87b30eca 0x241c39fcb5d06fd 0x2e5e05180c2972b 0x1ed435c8b5d0e85)) (q (w 0x2e6e13a82609733 0x2e761f5804f1431 0xefc3da86b91732 0x1ecc3b284d909aa) (w 0x24745c9896b167e 0x61c27d87710626 0x1bb227dc6150f56 0xe6c106857b0e46))) (q (q (w 0x1e0c2bd4b99834a 0x6941cd8b9f8dbe 0x1340ac4ba18ac6 0x2e7e2b18b9e9747) (w 0x2e7a5d2c94b05f1 0x2cb41314ba7834a 0x19725d4c1c9038e 0x2eae2f084f10b4e)) (q (w 0x2eb6106868b0dd5 0x1ce25d7c0290a09 0x99a36fc3eb0dbe 0xc1c5a14739857e) (w 0xfac39d871b0dc2 0x17a40a782669763 0x1ed438384fd0a0a 0x2eb25d9c7ab123a)))))) (q (q (q (q (q (w 0x2ecc0d08bb5857e 0x2ede5d883970a0a 0x2ee6304833b0891 0x1ce25ddc1a50af5) (w 0x1404345814f0476 0x206c18083070f06 0x1c1c2b18b9f0af6 0x1ce63d5891d0f6a)) (q (w 0xc040148b370631 0xc1c0898a16966f 0x2cdc27e85050ace 0x1eac48e87391726) (w 0x2ef61f280c30966 0x2efe02781fb03e2 0x2eec5d885671685 0xfac39d871b0e46))) (q (q (w 0x28045da8bb28e37 0x17840d0814f04c6 0x13f42828b930bd2 0x1c6c1b983970736) (w 0x1eac48e87b50e0e 0x2efc30a87a91262 0x18543da86b90966 0xa40614bb1877e)) (q (w 0x13ec0c38bb09767 0x1ecc3b284d509b2 0x159c27f44fb8c2a 0x1eac48e8bb69763) (w 0x13c0fd8bbc976b 0xefc3da86b9176a 0x197a0fdcba90966 0x2ede3178bb58b4e)))) (q (q (q (w 0x5625dec5e90a3d 0xfaa5dfc0fb01f2 0x4245cd4ab99572 0x72c0e38aea9783) (w 0x83434286ec9787 0x13405680c2841b 0x2f1e3b987b0978b 0x2f26278861309fe)) (q (w 0x10a42178313161d 0xf1c28d4bcb967e 0x1345d94bcd8786 0x2f3e35c87b49767) (w 0x2eea5e8c3970631 0x2e645c94bd38736 0x13c427e41818302 0x2ebe0898bae97ab))) (q (q (w 0x1e243408b6b1745 0xdc41f54ba38f06 0xe942824bd786ee 0x19bc4404bd9873e) (w 0x21a5edc8bd116a 0x1044597408781ae 0x684089820c81af 0x2ecc50b4b2f81f2)) (q (w 0x2e4c27f85050ace 0x2f7635c8bd9174e 0x1a143548071010d 0x5540898b2f0186) (w 0x11ac25a8bdd01f2 0x1c635686b9099e 0x19743c683c10b4d 0x14142f08bb31496))))) (q (q (q (q (w 0x6045978bc909fe 0x1eac48e86b91732 0x1c1c3d489311752 0x13f2043c6150f6a) (w 0x2eac0c0cb43084a 0x2e8c390879117a6 0x1ed436e814f16d6 0x1ea449887ab123a)) (q (w 0x27a2212c3990c2a 0x10940ac8bdd04ca 0x13c1ef80c3177e 0x1c4043c4d7010e) (w 0x13ec0c38bdb1752 0x1ed436e86b90e0e 0x1ea449887ab123a 0x109630a87b30eca))) (q (q (w 0x1c2354c5871295 0x24743da87071752 0x18543d489310f56 0x97c2fd864e80e3) (w 0x2d84043478d8552 0x1ae427d818700e2 0x1eac48e87b50dba 0x1ecc3b287a91262)) (q (w 0xaa44f140718c2a 0x22f4440808789fa 0x10940388301060e 0x1eac48e84fb0916) (w 0xe945d340718c2a 0xadc3c58bb4884b 0x17842b389bd0dc2 0x24745ec84ff1792)))) (q (q (q (w 0x18543d489310f56 0x28c13a895e965f 0x5540a780c31402 0x10945c98b2f0212) (w 0x61c0a6846b096a 0x1ed435c870709f6 0xb2c30a87ab123a 0x257e03881f903de)) (q (w 0x158c5dd86e70f11 0x15a42b2865c9687 0x6042f0865c96c3 0x1c8424789bd0782) (w 0xb4c15b8b430dce 0x30c0518b9b0522 0x53408480f902aa 0x24743da86b90e2a))) (q (q (w 0x7e40f782cb0f56 0x1ecc3b284d70732 0x18543d4893116c2 0x109415b89e896d7) (w 0x178434144259686 0x247421284ff1792 0x1ea44988b610f56 0x2d0c27f44258c2a)) (q (w 0x198c32e82b70bc2 0x1eac48e84250782 0xe6430a87a91262 0x1c7c24a8318884b) (w 0x2e4c2808bbb0f0e 0x2dac212800101fe 0x61c4af84d70732 0x1d943d5891d09f6))))))))) (q (q (q (q (q (q (q (q (w 0x7e40f786150f66 0x13c40c0400180e2 0xadc317865f0b4e 0x29944de878b0e3a) (w 0x18bc33041818dc2 0x10922d3c2b709f7 0x13f2212c4d716d6 0xc1c1b7837b0e72)) (q (w 0x7e400083750602 0x1eac48e807103de 0x13f2000c1870c2a 0x125c1bf4071874a) (w 0x14aa1bac68f091e 0xa44169437b8676 0x135c1e0865c8d07 0x158c5d8471f896a))) (q (q (w 0x1e1e01e83088e73 0x10f419e80b50eb1 0x104422b844f126a 0x257e2c3812e8f17) (w 0xb4c34682950dc9 0x28c06182bb009a 0x20bc4798457087a 0x1c5435c8411114a)) (q (w 0x7bc0fc86150f6a 0x13459a4b6b8916 0x29941bf8a4b1733 0x1ae449887650e3e) (w 0x18543da87a90f66 0x193c315848f092e 0x2dac44582a90cde 0x122c452882f11e6)))) (q (q (q (w 0x2dac24a88c496d7 0x61c00088f711f6 0x2e8e21188c496d7 0x4e45d5c02702b1) (w 0x182402688f10186 0x22944178ba30d1a 0x1b7441788f30dca 0xa541694bb18d72)) (q (w 0x7e40f78bb1056a 0x2ec630a87b50e2a 0x99c13f81391769 0x1e4415a823b05a6) (w 0x2ec45e28b5d0df6 0x135426c84b1077e 0x1c1c35c89310eca 0x1ed43d487b30e2a))) (q (q (w 0x23cc0f781f90c2a 0x1a3a13fc8a5105e 0x2e66452882f1732 0x14842f4865b04cd) (w 0x23c409c83330a3e 0x2e643958ba30c12 0x13645ccc3bf0962 0x1ae44f3876509aa)) (q (w 0x1ed43d487b30e0e 0x4c3ac4ba38c2a 0x2e8a5d8c00d002e 0x252a5d1c00116d6) (w 0x2d5410682f9033e 0x19bc5bb837f07ca 0x20045d488fb0552 0x222c47988f51062))))) (q (q (q (q (w 0x2d7426c83bf0e0e 0x23dc26a882f114a 0x1d9435c8bc503da 0x1ed43d487b31262) (w 0x2dac13f8ba30c2a 0x572000c1870002 0x10ea0cfc113009a 0x44d4420d88ae)) (q (w 0x2dae05b876c84ff 0x2a5c0ae4ba391a2 0x212455a4a978186 0x130c3fa4ab58552) (w 0xc2419e80130896 0x1e7421e843b016a 0x224440c8457126a 0x292c53283bb0822))) (q (q (w 0x225c440888f110a 0x2cf659e871e9767 0x101411680eb15d1 0x24543f58ba3101a) (w 0xdf438f83ea95d3 0xdf622b85ef0c56 0x13f453285e10e3d 0x19443378573120e)) (q (w 0x2ba439e837d0c9e 0x35c05a87ab123a 0x1ea449887b30eca 0xaa4574437d8c26) (w 0xc6406b80b506fa 0xdf652586810e32 0xc1c45e8bdb010d 0xaa459e40878602)))) (q (q (q (w 0x23344688a650cde 0x13c1be4ae99192 0x21c5258ae90092 0x1d945d987ab123a) (w 0x184c3d489310f66 0x30c05180d686fb 0x21c5258ae906fa 0x67c24784971766)) (q (w 0x247449887651692 0x1ea43d986b90dba 0x61c30987b50f56 0x21e13f848b0002) (w 0x30c0ae80a31781 0x21e24a808684ff 0x9641bec1010f0d 0x112c2fa833d04ea))) (q (q (w 0x2d422b84230876 0x1d9426a84b101ae 0x10440a686150f66 0x2cf6258844a8f0f) (w 0x18543d9876509aa 0x2d43b5833d1747 0x1eec22b8935087a 0x1e1e20887870522)) (q (w 0x221430a8b790f69 0x1e1e3c388991192 0x53435c86dd04fd 0x2d5e4488b5684ff) (w 0x1e1e04380010f0d 0x1e6a5d9c4b30dc1 0x1824198833d1712 0x2d422b84231746)))))) (q (q (q (q (q (w 0x1ea44f380d7016e 0x1ecc3b284d50962 0x3ac3ec4b898c2a 0x85c57482f907ca) (w 0x1fec0ce8a4b1296 0x194c25986350b0e 0x2344154866f0c9e 0x1d940cf84d909aa)) (q (w 0x1ea43d986dd1262 0x208c46586150f6a 0x2e2441288cd1132 0x1e1c0438001030e) (w 0xe5c1cd87708f0f 0x292c39e83ea8ee3 0x1dc405480c3009e 0x2cfc26c84d5077e))) (q (q (w 0x1ae44b58765178a 0x2dc43da87ab0f66 0x2cf239ec1870c2a 0x439e4ae98662) (w 0x1e1e3c38b71810e 0x2ae65e883971571 0x1ce4280830716f1 0xfac35387429713)) (q (w 0xfaa353c39d00d2 0x1af439b800506de 0x1a9c06d8475018e 0x2e240848b9b0146) (w 0x9fc0278ab9053a 0x1eec16a829104f2 0x24743628715029a 0x1b740cf8b490f56)))) (q (q (q (w 0x136426a83bf0f6a 0x9fe30a87b30eca 0x127c22b845116ad 0x9fc4428897094e) (w 0x1ecc3b284d50962 0x1e1c00081870c2a 0x2ecc39d46a7810e 0x99a39bc3bf07d6)) (q (w 0x14142f481511652 0x1c1c39b839b09fa 0x13c55c8b49123a 0x1cde36e819f077e) (w 0x1e1e2b1856709f9 0xefc0278ab90e6e 0x1b743d5891d033e 0x15ea39bc6150f6a))) (q (q (w 0xfac086873b0e46 0xc1c1b784fd0a02 0x24740278ab90e6e 0x1ed436e819f0f56) (w 0x197a1f5c3bf0c2a 0x2edc53147238c5e 0x1cde59a8a4b0f22 0x1e1a39dc4231131)) (q (w 0x2cd439b872117a2 0x2c9c09c81370e76 0x1eac48e825f0bea 0x67c5a487a91262) (w 0x1ae406180a302b6 0x1b740ae810d0212 0x241239bc6150f6a 0x234421181390c12))))) (q (q (q (q (w 0xfac0ad87370552 0x12c430a87b50dba 0x1d9426c84d5077e 0x61c35386150f66) (w 0x12b2043c0870002 0x1ec21f5c43f075e 0x1cde30986a78efa 0x2e72043cb71010d)) (q (w 0xc2a39dcb5d0e86 0x26a44454787802e 0x2002000c0870002 0x13641f28b55174a) (w 0x2ddc5ae837f0926 0x67410b878b118a 0x17bc31586350e3e 0x20c4329864f0b0e))) (q (q (w 0x229441788f311ea 0x1ae415488f70cde 0x1c1c20f8b988f17 0x1ed435c87a913ce) (w 0xdfc1cb8a5a8f23 0x12cc3c888c516ba 0x122c26c84d5077e 0x20bc47988fb0f16)) (q (w 0x25ac3da86b9114a 0x1d943d489310f56 0x29923c5c6150f66 0x343ac47918e4e) (w 0x21c3c5800094b7 0x1aa42ef4001830e 0x7e4372408785f2 0x1d9421246a983de)))) (q (q (q (w 0x7e40f786150f66 0x5540c080c2884b 0x1ed435c8ba7165e 0x1ea449887ab123a) (w 0x12d40fc81ef0c2a 0x125c0e9842508d6 0x1c5446c889d104e 0x60644386150f6a)) (q (w 0x13f40a785e91401 0x2e8438d83970a0a 0xefc259827f0402 0x107c0c084d509b2) (w 0x1ed4383889d030e 0x1ecc3b287ab123a 0x446a88870c2a 0x8041df86de829f))) (q (q (w 0x1cf426a84d90ee2 0x53c4608b77092a 0x1eac46c889d030e 0x221c30a87b30eca) (w 0x1e3a0a7c00111aa 0x236c00b800d0026 0x30c5d783748303 0x1bc01a878c84ff)) (q (w 0xfbc03d808f161a 0x9fc024804f0fb6 0x6040ce871f042e 0x161c31586350c66) (w 0x194c32785730b0a 0x20a446d814d0916 0x1ae446c889d104e 0x24c43d5891d0f6a))))))) (q (q (q (q (q (q (w 0x18543d987650f52 0x23e33782a911aa 0x1c1c3d4893103f5 0x1cfa0fdc6150f6a) (w 0x209c5d081fb0ee2 0x1eac16588d9113a 0x13641df87b50d72 0x238404784d50966)) (q (w 0x18543d9876511ba 0x2bd446b41fb91aa 0xf6409a83310a4a 0x16b403e81eb0bba) (w 0x18cc0c0819d1296 0x193c2c285870c6a 0x19bc41488db0ca6 0x15042d48a3c84ff))) (q (q (w 0x13c417c88d71296 0xe5c3ed84fd01d6 0x292c532839b07ca 0x9fc253849f0302) (w 0x2274413882911b6 0x279c3d5891d11b2 0x237433782a90f52 0xf6c26a83bf0962)) (q (w 0x1ff43d9876509b2 0x18543da86dd033e 0xf9459a837e84ff 0x9fc11687db009e) (w 0x236444e882711ba 0x136426a83bf0d72 0x18543da87b30eca 0x23043b8873a84ff)))) (q (q (q (w 0xefc25981fb04fe 0x238404784d509b2 0x1eac3d986b90eca 0x23740a786150f6a) (w 0x235444e8827030e 0x28240ad40018002 0x29cc57b408f85aa 0x53e49a823f016a)) (q (w 0x211425882751156 0xd8a0fdc411126a 0x1c54169427f863a 0x109624a88ce86eb) (w 0xa54359870f05a5 0x14961bf89bd166a 0x2c4238dc6b91431 0x249c061473b8626))) (q (q (w 0x1cfe31a86508e7b 0x1aa20fdc45703f5 0x1c5416982950d1a 0x2a40268bcb0ea6) (w 0x2c4418985248f17 0x210c0f781f90f16 0x149624a88b91216 0x2d7426c877106fd)) (q (w 0x1c3c38986b30eca 0x125429282d50e1a 0x12d425981fb119e 0x22e44858843029a) (w 0x2c8a0fdc8950576 0x1496245880b1502 0x17943048ae51401 0x1c1c4988995089e))))) (q (q (q (q (w 0x149426a87690eba 0x24d43ce88bb067a 0x5342088457029e 0x245c212814f908a) (w 0x1e360548b7a8a4b 0x7ec0a788cf0a4a 0x245c47c82bb04ea 0x444a814d11be)) (q (w 0x7ee57e8b3a829f 0x56a292ca810895 0x1ddc0ac48ab8eee 0x19343198820924f) (w 0xbe44a5858700d6 0x243442289170cde 0x2964504c0eb045a 0x254049807700f2))) (q (q (w 0x1fa4116840501d6 0x24344228049009e 0x2b45444a3d9226 0x108c52588cf062e) (w 0x147a55cc8b91086 0x1a3c1998113124e 0xf62493c13909e2 0x16b403e833507de)) (q (w 0x18d4319819d1042 0x194c32785850b0e 0x2992572c90d108a 0x1cec45c890b1572) (w 0x12cc25a8a6d119e 0xaa43378ae50916 0x1cee48984b11016 0x29941bf8727124d)))) (q (q (q (w 0x68432d8b40924f 0x2df40ac8b3b1752 0x1c1c36e89e71262 0x13643b4875d0ec2) (w 0x3ac17c4a6d8272 0x1fa457bc22d1573 0x252c4938a6d07ca 0x182432689030b0e)) (q (w 0x122c39d85ef0bea 0x245c154866f15ca 0x24344858843108a 0x12cc25a84b11172) (w 0x1cee40588df1226 0x245c154866f15c9 0x3ac04349278916 0x21e337822d080a))) (q (q (w 0x23e44058a3d0e75 0x1cee0a781870002 0x13c459d83c50a3d 0x19bc48b4a3d8272) (w 0x2ee2572c91314db 0x22ea591c4570822 0x161c05a863300ea 0x2434329843d0c9e)) (q (w 0x19344af825e80eb 0xd8c2f785f50872 0x127c41083350892 0x245c154879d00ea) (w 0x104422b893515ca 0x10141168049029a 0x1d6489804f0fd2 0x8f401d803d04bd)))))) (q (q (q (q (q (w 0x161c2c2819d065e 0x17742ef83650b56 0xcca572c5410676 0x28f428f8b298e56) (w 0x1d7435c89e716ba 0x2cbe09c84f10ed2 0xccc3b887790a3d 0x2f5c39584f10dbe)) (q (w 0x282404a47438e86 0x8b41dd880b01d6 0x1d0a3b8c9170552 0x134c3b887438d1e) (w 0x240c09c8495165e 0x29b448b82a915ca 0x210c4228075119e 0x23e445c890d1216))) (q (q (w 0x13402488df0e76 0x1fa4202814f045a 0x61c0008913009e 0x1dc6198844a80eb) (w 0x18cc22483351041 0x11444104a098bde 0x1e74504864f093e 0x115c53689170552)) (q (w 0x78c0ce44518822 0x17dc31a85310a56 0x2826329864f0b0e 0x8f4147894b1015) (w 0x16ac410819d08fa 0x161c2c286410b52 0x243442285df0bba 0x172c32646418552)))) (q (q (q (w 0x67409a86350a66 0x7b4111821702b6 0x19041ed84d28b97 0x1acc36d85cb0ec2) (w 0x28242458a190d6a 0x211430485410676 0x13522e5c2a9121a 0x202c49386b5965e)) (q (w 0x29b448b85cb1206 0x22e44218451119e 0x23e403a891311be 0x1cec0a781870002) (w 0x150419d836880eb 0x104422b844e88a3 0x20822e5c33b0c12 0x202a493c3ef07f2))) (q (q (w 0x19342c28a199502 0x88c10b819d0c6a 0x282423c89270c82 0xcec53689170552) (w 0x243442286090a82 0x115c3ce89168c83 0x122c35a49278822 0x245c15485850ca6)) (q (w 0x2a045368927119e 0x210c32089031016 0x1cec03a88f91172 0x237c0c38913029e) (w 0x279c56b40018002 0x53e1c584ac80eb 0x1d0a0c3c6350c99 0x29845e546418272))))) (q (q (q (q (w 0x1ad602680a90f16 0xb5239dc66711f5 0x161c326473d8e7a 0xdf23a1c19d143a) (w 0x12cc396478b8026 0x12cc5324a09896a 0xc4c50b4a61896a 0xe5450b4a6d862e)) (q (w 0x1e3624a878c95af 0x1b52572c40d169d 0x24c432f49ad935a 0x23d40098a5a966b) (w 0x24944988a8694b7 0x104422c843c950f 0x2d3e3e486629683 0x2d5626184c516ad))) (q (q (w 0x13c409c88ab0a3d 0x1c5459382d49157 0x2c9e10184d70ed2 0x2b4c55281e714b1) (w 0x285a52cc0eb15aa 0x2a965bb84d50926 0x2b4e24983e509b1 0x88e11182170339)) (q (w 0x2d76082810104b1 0x14c25b8c0bb04b9 0x19725bec4530bfa 0xcf43c34b8994c2) (w 0x10442274787866a 0x2d8c19d87fb1733 0x1d9458f89e91006 0x1c4c4f389310d66)))) (q (q (q (w 0xaec16a870b0e1e 0x20325cdc8090406 0x20143f68b9b0cce 0x181c3fa88010fee) (w 0x4c3c24b9b88be 0x171a5cec909002e 0x2e6c0004ba19656 0x2e9620889349737)) (q (w 0xc861fd832106d5 0x135426c83bf0c81 0x22d419d8901165e 0x1122320c83f120e) (w 0x1e1a5d3c335098a 0x108c2278483063a 0x8fc05a80a1087e 0xda25d7cba50822))) (q (q (w 0xcbc1b34bb387e2 0x181c2274bb58752 0x120c1c384ac976f 0x2845d78b410846) (w 0x1db400a823f016a 0x10444ec8ba5099a 0xe4a5dfc60708be 0xc3c1858105146a)) (q (w 0x2ebc2b78a0a946b 0x28d400a823f016a 0x27645db8bbf0f3a 0x181c2088ba5174e) (w 0x1641b44baf88be 0x78c0a34bbf880a 0x1faa5e0c5310a56 0x2dba5dfc76d177e)))))))) (q (q (q (q (q (q (q (w 0x2f4e15d8bd18406 0x1d1417f87470f0a 0x1d163b3876b0eb2 0x17f400684c30891) (w 0x1641904bd78ade 0x4c02a83a88643 0xda25ecc8cb0fb2 0x1fac5eec055080a)) (q (w 0x2bcc5b44bdf8cce 0x1f7c5f0c7d50fc6 0x1543e987cd0fce 0x13145ec8bdf176a) (w 0xcf44ec844b082e 0x2f6622f8607000e 0x2efc5dbc419176d 0x2efe3338bd908be))) (q (q (w 0x10141fc87e5002d 0x10bc024831106d6 0x1d7c35c896b0186 0x12c426184d50ed2) (w 0x325efc419089a 0x11345f1c4171222 0x25ac3af84d50962 0xc841b58311085e)) (q (w 0x1db43f5840500b2 0x234424a80a917be 0x181c3338bbf066a 0x1d125dfcbd908be) (w 0x80c4db4bb7976e 0x231444288cd118e 0xc445eb8bc1130e 0xda41b383db07e2)))) (q (q (q (w 0x26de0a680590642 0x1f9c3ef8be10fb1 0x2eda3efc7d30f9a 0x26de22f8607136e) (w 0x231c15d859703f5 0x2ede4628885119a 0x2d8441c8bd111e9 0x2d5400b8b9d0576)) (q (w 0xc44180836b07f6 0x24c4061842f0092 0x1d7c3ae86b912d6 0x125405484d50ed2) (w 0x113425884c3176e 0x1e025b0c7450832 0x231c1018b1f16f2 0x232444c8885119a))) (q (q (w 0x2cfc3c94bb7918a 0x1acc36c87990eca 0x1c3c388871312d6 0x190410182d50e1a) (w 0x29fc3014793892a 0x80c20b86330272 0x23dc52d88f109ee 0xcec15d879311ea)) (q (w 0x1ae45b14793866a 0x11a458f8b2f0f02 0x223c4498b57111a 0x1e4c44588171102) (w 0x2400d8321176e 0x26dc19d833516c2 0x2f645df867d0fbe 0x181c2668b9b175e))))) (q (q (q (q (w 0xc86000861d08be 0x10261b483a90811 0xda423c83ef0991 0x13dc30147938892) (w 0x12b419d83910f6e 0x10fc5a0831d0f26 0x17c3b6823f016a 0x2e942088607099a)) (q (w 0x53433389d908be 0x1044041845f0c0e 0xf341b447938c3a 0x13da204c4490812) (w 0x2d450584f78ade 0xcec19a8a35047e 0x1e745d2805f0812 0x1e4c33e89d90822))) (q (q (w 0x181c0a684cd0822 0x1026041861d08be 0xd823c9c05f1769 0xfbc3dbc3690066) (w 0x113c22584170992 0x22ac40147df8f26 0xcec44b804f0402 0xcbc1b049b78662)) (q (w 0x13241c083ef1417 0x1c227844b082e 0x199c39d89b70fbe 0x117c303814d099a) (w 0x8045b444c98106 0x20143f688090ff6 0x13243fa88010fee 0xc84000861d0812)))) (q (q (q (w 0xaec09c808e8813 0x113a39dc8c70993 0x1edc1f783f917c6 0x1f7e041814d0f26) (w 0x1c2c54381391209 0x8044dbc2bb05aa 0x12c4298889714ff 0x2ed422585fd007e)) (q (w 0x1f7e3ef800713b2 0x296a5b0c8ab1209 0x23cc41788a515ae 0x113420c841716c2) (w 0xb5438786b3178a 0x12c415d84b50966 0x13c1008a7f0e76 0xcc419d8335112e))) (q (q (w 0x117c30386670fbe 0x296e1008b028fbf 0x1c4c3b28b3d09ad 0x1edc1ed82bb05aa) (w 0x2c9a3c9c14d0f26 0x240253fc04f07d2 0x12c42988a7f0992 0x2ed422585fd007e)) (q (w 0x20c3c9800713b2 0x2dba264ca5b009e 0x221444983e916b2 0x222c40b8881111e) (w 0x2dba3c9ca5b009e 0x240445488fd1066 0x2d8c47b48ab9156 0x22ac479882f114a)))))) (q (q (q (q (q (w 0x1c3c38986b30eca 0x1cec15d82d516ca 0x1e4c26483310676 0x10245d787df14b6) (w 0x181c30e8321009e 0x10fa190c00108be 0xd2c51a8409816a 0x1e745cc8335067a)) (q (w 0x189c2ab84cd0cfa 0x117c5d284110c0e 0x10a2264c0010642 0x96a39dc4d512da) (w 0x4e40ab47939426 0x20245e987fa8fbf 0x20043fb88050fda 0x12c43c648ab8fea))) (q (q (w 0xaec509c419089a 0xf043578b9494b7 0x135c54381fb072a 0x105c25884c5173a) (w 0x1d1419e89d90896 0x20fc45a88f71156 0x233415d8b650272 0xa4411a879294ff)) (q (w 0x1c5438382d31402 0x102c2944a878576 0x1e0428f8331089e 0x296c53f8a870ea6) (w 0x240409c84f1165e 0x23dc45a883f119a 0x189c2ab84c90a8a 0x422f86070642)))) (q (q (q (w 0x2c0e05d825a95af 0x2c0c156812f16e1 0x5a581c6010832 0x2c341a5834f0772) (w 0x15c431e86330c76 0x8fc301863f089e 0x5345d389d90e8a 0x53458184cd0cfa)) (q (w 0x18f6266867d09ee 0x4e458f8a870f01 0x22a45b7463f918e 0x1e6458f8b49168e) (w 0x1c3c38889e70db2 0x80c15d82d50e16 0x151431e863f0e8b 0x189c2ab84c91156))) (q (q (w 0x422f86070642 0x179459a463d95ae 0x4e416a8a050e16 0x18f447882bb0b2e) (w 0x189c2a28ad70406 0x422f86070642 0x2cbc21087808c7b 0x224c4468421963e)) (q (w 0x205c440888f110a 0x132431e863f9116 0xc8431385570a8a 0xc86000845f0c0e) (w 0xcf41a584090615 0x26da264cba50822 0x12c444b89150406 0x155c2a286070846))))) (q (q (q (q (w 0x24543a288d08c7b 0x18842ab85450c7a 0x422f86070642 0x113a31ec89711f6) (w 0x104442088ab8992 0x266c2cb8802936f 0x80c21184b10576 0xe4c45549b7936e)) (q (w 0x26dc5d384230986 0x1fd2455c4110f3a 0x2064264844916aa 0x22ae208879d1156) (w 0x112c50b84930c81 0x190641f8907116a 0x7ee25a85a103f5 0x2a32320c2010c81))) (q (q (w 0x1c345368a1712d6 0x1134205864105aa 0x2d9441f88b5120e 0x2a92320c2bb03f6) (w 0x6c0fd86410962 0xaec5978a5b14fe 0x241c41f88cd1202 0x18f445588f7116a)) (q (w 0xc8431085570a8a 0x7ee000860708be 0x2d8a320cb211189 0x2d1c3208745114a) (w 0x1e643b289e91692 0x279c49886b30db2 0x1c2c38787110e26 0x7ec10182bb05aa)))) (q (q (q (w 0x155c2a2863d1156 0x181c22f83210c42 0x18f4455863f0002 0xc8431085570a8a) (w 0x7ee000845f0c0e 0x10ec0cc847b0c71 0xc86208834b0992 0x19721a5c4190619)) (q (w 0x180a23dc4d512ca 0x10442648321020a 0x18943358411089e 0x9ac313854509ee) (w 0x2d8a190c45f0c0e 0x211c5bb88bd121e 0x1dfc35c876511a2 0x23ec4828b1f0f02))) (q (q (w 0x19ac2a28321122a 0x9ac31286270cea 0x422f860703f6 0xc8636280dc83f7) (w 0x2382264c77b0e1d 0x95421e463983f6 0x18a42f785f30c9e 0x230231ec4650c42)) (q (w 0x199c245863d092a 0xd8421c825e8c7f 0x161c32483d3025e 0x17d431e85df1482) (w 0x199c31085f3126a 0xda2320c3ef08ca 0x1e04024851f0662 0x19040f68b79011e))))))) (q (q (q (q (w 0x235c1f784f10272 0x127c30281810576 0x119431e8621094e 0x235446c889d029a) (w 0x29b4588463d8cce 0x209c3c684b50d6a 0x2d9446a88d9113a 0x18fc31e88c10576)) (q (w 0x7ec44380010c72 0x1b643cc8b668c73 0x1c2c38787111262 0x237410182bb05aa) (w 0x236444e88270c72 0x18e60fd888711aa 0xaec58f84c905a9 0x237446b84c98406))) (q (q (w 0x221c31c85570a8a 0x18e60fd88d50002 0x19343c9895f04b1 0x188a31ec5ef0bea) (w 0x2384154863d0aae 0x9ac0fd814d0cea 0x16ca31fc0010c72 0x10844604641879e)) (q (w 0x18942a2846511ae 0x19ac1548b130c46 0x9ac31f88dd11c2 0x227446c88d50c72) (w 0x600081fb104e 0x2262210cbc305a9 0x2f3426b463f967e 0x1d1602481728d6b)))) (q (q (q (w 0x22ae15c813b04cd 0x257e1e083bd0a35 0x263c59f46b58d6a 0xc5c056842e92cb) (w 0x296e2ca851c936f 0x12ae25783850955 0x4ba257c7650f65 0x19d43144a6d8646)) (q (w 0x11944cf4a7f8aae 0x24c016806e933f 0x1bc04a402d8122 0x2a361f684ea950f) (w 0x7940404aa58982 0x1892040c0e501c6 0xed403741e58cd2 0x23404981b3006a))) (w 0x6b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125356473065513),(2,220456510832644),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(22,62871669684270893737582734),(26,66800826099900788803485832),(56,13134536697925876686916),(58,1860096054423994406),(64,67102983767833649421090950),(67,5132046387553528776555256953954449),(71,2398355979150169522184),(107,120960709206164),(108,85843179065152557117767692),(140,10773132750418941878276),(141,10773348923201055662084),(142,10773348927599370608644),(150,810742502202318980),(151,1026915284316102788),(152,1026919682362613892),(153,1026919682631049348),(158,1324114368627277863),(163,95668787273862),(164,126455112851590),(165,126455515504774),(167,1135030266232430796),(192,119861130412236),(195,1153060608666992827),(196,14499618255385133416482),(207,1333121018260430853),(231,170427658133519),(233,21475369008),(235,128452426897000134244352014),(242,9335174032859279851704),(253,1026938924687958057),(262,990910129817403588),(272,8633945523490613641361),(273,8892384591956164354210),(289,102266662445202),(291,27807507699143586621849612),(305,210014908588079),(319,7969952820926124441736),(321,18925707291),(339,77380144655275690485457056),(344,1121523314164293729),(383,80273342496835),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(396,1459212463857246212),(397,1459221259950268420),(400,1950109220213047316),(407,1026937276964839556),(409,21878128711),(418,1035945575865442438),(421,968389929234120836),(422,1121531562716471480),(442,238048629997628),(445,9076870068535266394327),(446,108312969494662),(447,15053020595190753755202),(449,923326993851793540),(452,932334193106534532),(455,986377388634980484),(457,119860593524899),(468,1044953874564694152),(501,623989487800172861842882445460),(516,7969952822025031950483),(519,213861052088403),(526,981902380739747986),(528,108210667235642776568184879),(529,135254830145749),(530,1117009263874285661),(549,122060287959238),(552,8892371093803612373128),(571,1878030185027371028),(573,549499634189058140),(597,138553499295956),(599,3088737),(611,1008928926440472731),(612,508963389520224297),(633,1751956336851836994),(635,15436906723),(637,210013029646395),(644,633901773859715317825550090421),(658,74961370777932934717628536),(659,12987016795678822875185),(660,186923486978130),(701,1639371844329504812),(702,1639370194458083372),(712,1080994217999302828),(713,1135039063399170220),(723,210013029670971),(728,131957436235982),(729,131957436039342),(730,131407076245678),(741,15503909077),(758,1945622115810689074),(779,2433145),(796,1026926280304238633),(798,5192923330854767749720556311060648),(799,186931204554819),(800,131957436063918),(832,213859441065988),(833,175934544551998),(834,216058464321540),(835,18790916104),(836,238718270457413640),(837,14352044302795457003554),(838,222655534088196),(839,224854557343748),(840,945855437886095507),(841,109413085282471),(842,3579051193653119844364),(843,544997684701429808),(844,3514653),(845,3547445),(846,1153058410315186389),(848,3318025),(851,3088743),(852,122105418783587037975224354),(853,3481873),(854,3547409),(857,3449113),(858,13209454080476299665487),(859,3514649),(860,3547417),(865,66526963810384),(866,3547421),(868,3252517),(870,3350821),(872,3285287),(876,3449129),(877,3481897),(878,3547433),(879,277330608654923736974124138512),(880,14499618272979467206722),(881,8560320698775009263749),(882,14905446625006743552034),(883,15089914065743839068194),(884,14794766178158820032578),(887,3350833),(889,153935184723973),(890,3449141),(893,32038969451239472898523140),(894,2548009),(896,3449143),(899,3547447),(900,129202415255684),(906,3547457),(907,3187015),(909,29058834440),(910,3252549),(911,1720568579890094159),(913,210014103388219),(915,3252551),(916,3318087),(918,14942340130748496445506),(919,219908366041171),(920,2793793),(921,1769970735361318978),(922,1878068121400131634),(923,2941049),(924,195720251220004),(925,3579091739247865643028),(926,292768063860932616),(927,1139540462862303419),(928,3318111),(929,5192923331761462141452026243301538),(930,8560081976655523119113),(931,80273342496875),(933,1108004270019067999),(934,136904768676024),(936,3514709),(939,756685010740740136),(940,1026900988382969956),(946,3514721),(947,954843394345042004),(949,864771401797632064),(950,138548264091780),(952,122060287959111),(953,3481957),(955,2941225),(957,3449191),(958,3481959),(962,1080944183911415920),(963,70730204196258027511496836),(965,70730204155725630730969234),(966,53332622876734),(967,117657543164036),(968,12064648055249806393410),(969,846777897163571333),(971,34156213174254881468710950),(972,3481969),(973,1035908187637710950),(974,1139529467276443853),(976,1860053722890649650),(977,1008886589873487968),(978,810728206269186100),(979,12081062043),(982,3449209),(983,9335065929974743187604),(987,1044953874766020741),(988,107605761626495690282967060),(989,66524816048176),(990,3137893),(991,5030607103040759261315188863074440),(999,262463237560108840345925861380),(1003,8892362091552227106952),(1007,1333122117772058660),(1020,86871217586308),(1038,68915560935102388437680265),(1040,1117012568181407864),(1064,77380587633869427754893516),(1077,633901773527669425848832401556),(1089,544968543817842708),(1101,66524480446484),(1103,828761848245551251),(1105,8449437547607555735699),(1107,66524816064572),(1109,1396172513696170031),(1112,1080990366486618164),(1113,544997681681383441),(1115,6789217068525546537093),(1117,1116972980930379896),(1119,77380144799411771899838671),(1164,2892057),(1165,210013029818430),(1166,3416421),(1167,1607847196761096240),(1168,1387155418501259314),(1169,169330495422517),(1170,3383607),(1171,1117010919383736440),(1172,176478126571600),(1173,6287809450645927053861654672744452),(1174,1720442135448969278),(1175,193528878342238),(1176,3383679),(1177,15101255887),(1178,972894631594729605),(1179,169328817643570),(1180,169329153187890),(1181,126456656355462),(1182,194071185047614),(1183,1067452075250319412),(1184,9187586561773535666345),(1185,1157564209166024768),(1186,141303955062848),(1187,1153060609405583580),(1188,138549270413376),(1189,8633945526239057166495),(1190,1612349146651205702),(1191,977380083239649332),(1192,3137913),(1193,3137657),(1194,2629753),(1195,2891897),(1196,1116981226327769152),(1197,2531613),(1198,27807249431213007026946060),(1199,1612345298024800335),(1200,9445854489604351598761),(1201,12950091770787864870978),(1202,66526628192323),(1203,210562987049040),(1204,1153058408301527209),(1205,3416405),(1206,2892117),(1207,9335137996365948010692),(1208,1062975421309026473),(1209,9076843046387410722982),(1210,11400502215452968648724),(1211,2398355985748044693540),(1212,1391648023146627120),(1213,127008090284242),(1214,11363433067675541118981),(1215,3449173),(1216,27808430166961558508437516),(1217,3136315825087020564500),(1218,9076811512942943682719),(1219,53332018856004),(1220,990910679573217485),(1221,3407993),(1222,544964695325704212),(1223,2793593),(1224,544982289659494420),(1225,122060287959175),(1226,210014908956737),(1227,3137857),(1228,66524816064560),(1229,495447640419844144),(1230,35738154844198),(1231,1153058409979486392),(1232,1112492474403037332),(1233,70729281728435107755532450),(1234,66524010545172),(1235,66524010323973),(1236,8120705072),(1237,77380144655277889710006432),(1238,163281637883942),(1239,169328347742228),(1240,7464798320405253933127126395519024),(1241,210014103650355),(1242,4501514520122959978537),(1243,1531279404817883141),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,2150158270771006118241827568320546),(1247,1153058408905760952),(1248,959370087072440467),(1249,175933739245628),(1250,1121531561642492073),(1251,968383332164452484),(1252,9445872513898734166197),(1253,3088693),(1254,633901773306272447823716139170),(1255,76473819410098725051506850),(1256,1720437186975481918),(1257,3416373),(1258,9445872508950931939516),(1259,2793781),(1260,1108004270019068039),(1261,1044953873959755785),(1262,9445854497302006636713),(1263,72846340790327503502999688),(1264,1044936279962443912),(1265,1153060607593250925),(1266,968391031967482004),(1267,3383655),(1268,210013231210558),(1269,77380587593335931865440464),(1270,210013029646387),(1271,9335052421375286984858),(1272,77380587521269540660576461),(1273,15384967400829514850324),(1274,77379554490088964775739547),(1275,1860048775424024646),(1276,8892199939422498898056),(1277,21475369020),(1278,35738154868756),(1279,1157562007793672245),(1280,170428664791078),(1281,141303956029633),(1282,35737483739174),(1283,2531625),(1284,14942340134597927993410),(1285,574473094970082798742581854340),(1286,1044961022799683748),(1287,9076816018191838306482),(1288,1387154318989631508),(1289,74356907868094277270282302),(1290,3137847),(1291,32039854985043497655222276),(1292,1117015317564457080),(1293,623994323983129723818510745796),(1294,9335106447525834768546),(1295,169328817643556),(1296,262473514794756239832709087236),(1297,193520556744784),(1298,9335097462319832735940),(1299,170430946590758),(1300,170428463489062),(1301,13134536697924198768681),(1302,194071990353982),(1303,10920927384338698674214),(1304,170428664815654),(1305,1531278304836354068),(1306,5132058759699407531524040141357188),(1307,1531277205324841013),(1308,9445602264932790042685),(1309,2398355985748044693524),(1310,1612345298226110505),(1311,1153058409375523029),(1312,76473745654672370307825840),(1313,1108009218291196117),(1314,1585329197751713809),(1315,1153058409375654072),(1316,1108009767241474203),(1317,218257487577092),(1318,9445602263833815408807),(1319,1531274456545517588),(1320,102770058275970783453151252),(1321,1441187618913329169),(1322,9445602263833211363488),(1323,175929444278313),(1324,633896029395834130855070261393),(1325,1612420065151172646),(1326,1531305793096949828),(1327,169330495365156),(1328,14610298741271156064322),(1329,14610298719827390726178),(1330,14610298737421724516418),(1331,68010194893611054251901087),(1332,3023201),(1333,972894631594852373),(1334,7859200279096136605828),(1335,89464680070542517336350758),(1336,229254349103186),(1337,828761849185280148),(1338,1387155418031472676),(1339,35737685082150),(1340,1044961022799618212),(1341,8412562077158187901096),(1342,227055459901478),(1343,1121528812863496376),(1344,9150589481488032718968),(1345,9335097462319832473764),(1346,193520556818517),(1347,515044718053547161498277707908),(1348,414377899525832712),(1349,382851052866797576),(1350,9445746397715736682656),(1351,1531277205324726292),(1352,170429872873510),(1353,1531277205324840980),(1354,16913326279),(1355,216195324518236168),(1356,169330495365155),(1357,117657408184329),(1358,1950085029682266148),(1359,1603340847750209572),(1360,1747442840008957956),(1361,1121523864994226360),(1362,9445746394416597434527),(1363,9445872477612233072813),(1364,1720442135448969310),(1365,3137895),(1366,9445854497301537136824),(1367,1121523316177813670),(1368,1121520016703365304),(1369,9076811514592278274246),(1370,106115557138606),(1371,1612350795918393382),(1372,77378373754336014173986961),(1373,1121531562515169464),(1374,68915708536079875285778564),(1375,131957435981998),(1376,1121531562649387192),(1377,1612350795918622790),(1378,1657386792527913008),(1379,1612356293946564678),(1380,9445872500154570481824),(1381,136904970150000),(1382,5192893616363044919269152202686623),(1383,77379554463065167451390111),(1384,1121523316177961144),(1385,1585320400853245969),(1386,633896029395852146902847185041),(1388,9445872513900143747260),(1389,1612350795918622758),(1390,74357498236005665354096775),(1391,1022420481855627428),(1392,1022418282630906004),(1393,77379997225458082443272352),(1394,1531277205727518788),(1395,1013430327178879174),(1396,118761684983879),(1397,1612349146651205670),(1398,3375225),(1399,8560329700476370092167),(1400,42540427931313715552924994405894914229),(1401,1080943079768596521),(1402,1612345298226036774),(1403,77380144655278989489987729),(1404,5192876282482411811793592086970527),(1405,14228299911),(1406,197369719930942),(1407,9335106449725394895010),(1408,9076870068535266418886),(1410,8855301925678172479529),(1411,136905372737720),(1412,1130533264211607716),(1413,77380587570812985120686244),(1415,262468981064678267941168627716),(1416,53332018757640),(1417,633901773785977887723682726069),(1418,1108003719927611487),(1419,66528037314601),(1420,633901773084911518939671339176),(1421,1612350795918647366),(1422,1612349146651181097),(1423,1612350795918647337),(1425,127008492937429),(1426,9076870067985174945958),(1428,27381055559),(1429,123314603042287727034376258),(1430,170432557203494),(1432,13577312605488041033805),(1433,1130538760897487046),(1435,378344154771767317),(1436,18790547461),(1437,1612349146651205673),(1438,118761685827679),(1440,1121517267924459668),(1441,277331514832676015145776152610),(1442,1441214007528095785),(1443,202317723689008),(1444,162730942472227),(1445,3023129),(1446,968371786755506323),(1447,237501894344766),(1448,186922681647172),(1449,22817710147),(1450,8228216242957416915008),(1451,981897982156210240),(1453,269902968788186869195566759980),(1454,103366442524835),(1455,9076798001594171539654),(1458,53332421550142),(1461,9298118379386046660742),(1462,1531345375045763092),(1465,1531305792627163204),(1466,23623114843),(1467,193520556793941),(1469,3579091739247865479188),(1470,74357498236003469619675302),(1471,1153060607593251003),(1472,123323420617485105863729218),(1473,1585329197751640141),(1474,1612345298024710185),(1475,115461677146726358398419006),(1476,980563968031295383031058628674),(1477,202317723689040),(1478,972895731105710147),(1479,959366236432547907),(1480,7969930302377627287687),(1481,195728371449891),(1483,18791702536),(1484,1108004270019092678),(1486,8855419053362740494448),(1487,33853944744784538091667500),(1488,8276134276315008738097187422486576),(1489,7969961822622183071836),(1490,972895731307683973),(1491,9076770979996205965471),(1492,210027525054511),(1493,10920657160112907026437),(1494,2271892338242268744948661323317264),(1496,8634103167071704154212),(1497,8560262141533486194824),(1498,70126110225840184721735812),(1500,1040453574210543826),(1501,1639371844329504817),(1502,1612345296145506342),(1504,74357498236005667501834374),(1505,1612345298225864751),(1506,153937332477957),(1507,3088741),(1508,544994935452770340),(1509,6896281739058667973788144832249860),(1511,3088665),(1514,1603340847884836932),(1517,141294760910912),(1518,8892375597402098376839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2685575,get4 s2685575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2685575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a1dac3d10689 0x128c2214ad78cda 0x2c362bf864a9607 0x352590c03d025d) (w 0xfc56e4b27850e 0x2cbe2c0851495bb 0x2c6a59ac5810bbd 0x15cc27e4b3f8efa)) (q (w 0x2d86335862496b3 0x29a62e38a6909b1 0x2c4a5b1c9571509 0x142c097463d8c7a) (w 0xc945364b67807a 0x1a0438c831a94db 0x974539812e96d3 0x2dbe209844094e7))) (q (q (w 0x160e2c181290a1d 0x2dc6302853f0c45 0xac629582b10a59 0x188a5bcc4f50a1d) (w 0x13d42864b958a96 0x2d43ab4b9b8a72 0x199c5ca4baf816e 0x2efe0f685c2976f)) (q (w 0xac2516ca2d09a9 0x2f36302853909ea 0x2eda5e8c59d0cb9 0x10ea5dbc57f128e) (w 0x117c3134bd38822 0x117c5604bd78aa2 0x3ac11082f29583 0x1184191843a97b3)))) (q (q (q (w 0x2f86251865297bf 0x197a5f1c4010bbd 0x13c427f4be59556 0x2fa64a9865e97cf) (w 0x126c25089330025 0x2fb620084ea97d7 0x11c42144bef88b6 0x3f41334bf188d6)) (q (w 0x2f1c3064bf381f6 0xc14057899097eb 0x9a44d54bf78602 0x1eac4b58b509357) (w 0xc04182861116a3 0x2fee33888bc97f3 0x24943d44bfd89ce 0x13d43014bff8c22))) (q (q (w 0x300e11b824a9803 0x139a602c45f0899 0xec21e4c078cee 0x120c2264c098876) (w 0x302e22f84850c0e 0x2264547c0a9151d 0x303e33589c8981b 0x92a605cc0b1139)) (q (w 0x30460598a3713ae 0x304e44c8bf710d1 0x2272576c7a115d9 0x2e3c21e8c1588aa) (w 0x11f42428bf91132 0x100422d84e2982f 0x25c01d80b89833 0x11f4242843d0876))))) (q (q (q (q (w 0x2ff407787f69837 0x21a45fb8899182a 0x22e423e8483182e 0xa4449b4bfd9816) (w 0x306a60bc64f126f 0x2fdc44c889d08ae 0x306e60588b9048a 0x10f460ec4571139)) (q (w 0x2a3a610cb8f183f 0x18443d58c2392d6 0x21a46108899184b 0x11f424283011836) (w 0x22e45fe88a11837 0xa6c4fd4bfd9816 0x27ea613c7151843 0x30ae3288c298522))) (q (q (w 0x15cc2bf84fd1149 0x1eac48e83070602 0x1c544fd4c2d8c22 0x13f24fdc6110f6a) (w 0xa444fd4c2f978e 0x121c336864f1863 0x30bc3074c3388fa 0x30d61838301185f)) (q (w 0x97a61bc0cd0fed 0x21a404b809d024a 0x1394076829b019e 0x1f5444e840308b6) (w 0x80c103884f186e 0x30a415d899905a6 0x30ac2b98c35114a 0x121c30887b50e2a)))) (q (q (q (w 0x30cc45a847d0906 0x11f645e8c1b1142 0x121e336840709d1 0x2204605847d1171) (w 0xcdc295447d97fa 0x2ff628088a489cb 0x302e11e823f01a9 0x13d460dc60906f5)) (q (w 0x57e0af852c9853 0x30ae00b800d05fd 0x25924bac9750495 0x128c45e49658916) (w 0x25964b288991867 0x2f1e3098bc70a01 0x30de18383011455 0x10aa61cc1bb0259))) (q (q (w 0x30ee18083050166 0x30f618383031709 0x30fe092826904c1 0xaa423e8c0b04bd) (w 0xc1c1808bc69817 0x31064528109178f 0x2f02621c323087d 0x13d4304833b0a76)) (q (w 0x1ea44f38c3d1152 0x30fc4278611113a 0x302e1548c0b1882 0x22f25e3cbc71149) (w 0x264444c4c0b9816 0xc1460580a3171e 0x30b42c849918602 0x2264327864d094e)))))) (q (q (q (q (q (w 0x2c6c5c64c0b97ee 0x184c3d48c1d13ce 0xb2c1818c0b17b6 0x226444e8411114a) (w 0x18406d4b8d97ee 0x194410d81c30916 0x22f44d78109171a 0x1a6c053889b0522)) (q (w 0x1cd431587b50d8a 0x30dc4278305046e 0x1eac48e84fd0ae6 0x229418083070c1e) (w 0x70e4c88869018a 0x307a505c7b71415 0x193c14380d5012e 0x22745fb88990822))) (q (q (w 0xc143158aec971b 0x1b2408d4c0b860e 0x1a451486a502a2 0x136414f80850cb2) (w 0x30c12580d909aa 0x1a6c36287350eca 0x1eac3d987070d72 0x228430889a50f6a)) (q (w 0xc145c6848b0946 0x3141b783070006 0x226460580a709f2 0x22a206cc23717ee) (w 0x30744f3897b1586 0x3645ed86110f52 0x104416583070606 0x22f444e8bf71132)))) (q (q (q (w 0x11f44c888690386 0x70e053888281b3 0x9d40848125178d 0xb4c148825b04be) (w 0x1c5415d88810c16 0x36444086110f6a 0x1ed21b7c09d012e 0x21a4364c611184e)) (q (w 0x364440836f1107 0x264660a8c0886df 0x2644561c4111139 0x9d24c8c2ff0946) (w 0x2e3612d825f0246 0x26445e3cbf91131 0x30924c8c36f117a 0x2e3c5c64bf78602))) (q (q (w 0x35414582871106 0x2264440860b08fa 0xbfc4c888a117ee 0x3206cc0d906de) (w 0x302425380d1174e 0x227430384590822 0x19421b7c2ff115e 0xf2c00683ab0b16)) (q (w 0x220e2a8836b06ce 0xa6c216873105a5 0x264618083050166 0x227422f83271105) (w 0x213c58886390092 0x2644434879304da 0x1254143828d0576 0x220418088af01aa))))) (q (q (q (q (w 0x54428d813c9323 0x1b3c0578a5f1512 0xa645d486550312 0xb54514862f09aa) (w 0x24c43d0875f05a6 0x1c54383869b13ce 0x109c3a9874912d6 0x22b440d83050606)) (q (w 0x8dc15d83070602 0x2e362a288a88cab 0xc1c182862b0f41 0x5cc30e816e97ef) (w 0x4d40a881ed109e 0x193c15d8a3105aa 0x248c024829117ee 0x1c1c35c869b0186))) (q (q (w 0x1d4c3a481090e2a 0xc14057842b1306 0xbfa4c1c2370602 0x22e41b788991322) (w 0x22721b7c47d01b2 0x24cc44e499188ba 0xa3432784a5001a 0x22843348b2701aa)) (q (w 0x22e423e88af06de 0x3521b7c2ff01b2 0xdbe23e836f0516 0x10aa593c26b0f25) (w 0xc140578bf70e92 0x2264605c2370602 0x8cc1fa84ea982b 0x229444e857f08ba)))) (q (q (q (w 0x9bc126884f0222 0x1d4c17b82f90d36 0x12a421680ef0982 0xc04182841f0166) (w 0x8dc1d9848b0cd6 0x8a42a9859087eb 0x309613782f50c52 0x934613c69b0ee9)) (q (w 0xc040888503185b 0x17cc21f4c3f860e 0x220c2a8802f0c42 0x2292441c8af065a) (w 0x30944278883187e 0x193c32683b30ae6 0x116444e48838cd6 0x226411b80a71106))) (q (q (w 0x21a41d9800d07ea 0xa24593864f0c9a 0x6541458287051a 0x19ac06a80d1031e) (w 0x11f445782ff06de 0x113a068c0d91172 0x21a2145c44d07a2 0x1164226428d84b6)) (q (w 0xa2a1fac60706df 0x5c44e860708be 0x19ac327864d0766 0x1fda441c09f115e) (w 0x27c3038c05098a 0x13da593c8af002e 0x180c328858b12f6 0x309604f8607013a))))))) (q (q (q (q (q (q (w 0x226426a896d151d 0x122c25284a71142 0x260c146496d8602 0x2d0461288990c3e) (w 0x309604e80970c9e 0x113432a861f0519 0x228444c864d0962 0x129425383b312da)) (q (w 0x181c5938c250916 0x220404e809f012e 0x25b623284a8851b 0xa36441828d1139) (w 0x229433087bd09f9 0x129432985730b16 0x113425884bd002e 0x22bc334889d08ba))) (q (q (w 0xaec04f83070602 0x152c1ff85de8f7b 0x1f5445a858b0cce 0x213c100820303f6) (w 0x7b4434825b04da 0x1c5416982d50536 0x131433080170f92 0x301444e88af0962)) (q (w 0x22843fb82bb113a 0x27404f80970f7a 0x1ef6135825a87ff 0x2d02441c45d1309) (w 0x302c44c8985894e 0x22bc22684c5002e 0x116460a4b278bde 0x27c069889d164e)))) (q (q (q (w 0xffc44087bd10d2 0x2742f7862b0c6a 0x188204ec28d012e 0xffe2a2828d8c0a) (w 0xc0418280b312e9 0xb4c611870c8f7b 0x220c45089758576 0x2264303830101a6)) (q (w 0x113c1e88017130a 0x27c04b88af089a 0x2c9e30382870522 0x2a3c24a83210ea5) (w 0x116445088990152 0x3141808b2708ba 0x1ef2190c89d0522 0x131400b47bd892a))) (q (q (w 0x1ef444c83f5130a 0x227430388831142 0xaa40698869046e 0xa4414383211102) (w 0x34404b809f013a 0x36445c847d115e 0x3461f5843c813b 0x165c4968aab0a35)) (q (w 0x188206cc3070606 0x14fc310432188ce 0x26fc44e43eb8c0a 0x11f629c828c87eb) (w 0x22f23dec33b1139 0x444616409d813a 0x181c4ec4985986e 0x12fc3fb4aab8822))))) (q (q (q (q (w 0x27422c8aaa964f 0x30161d885909557 0x302e22e81fb1141 0x21a411b80af1309) (w 0x19324c2c8a51816 0x3541438abd0c3a 0x21a42b985f9082e 0x261461b84fd089a)) (q (w 0x3c1838301114a 0x15444278607000e 0x22841808a8e850f 0x25ac48e8287164e) (w 0xa1e4278c3d0ef2 0xc0c59f874f16a5 0x156445a8553114a 0x22642a288a9050e))) (q (q (w 0xa1e04e88bd1556 0x19524c2c45f1325 0x220432ac9830916 0x117413788691142) (w 0x181c310862313ba 0x19a432a88a09307 0x19564c1866b1102 0xdbe303841106dd)) (q (w 0x2ff24c1c45f0c41 0x2bf428d4aab824a 0x22d444085970576 0x188455ec6670cd6) (w 0x181c183830308be 0xc0c55e4afd8962 0x2bf445e4abd860e 0x2616143809d130a)))) (q (q (q (w 0x14ac0a283d50b65 0x105c0094afd8a62 0xea4227844b079a 0xfc303845f06d2) (w 0x11743398620964f 0x117c2274b3f8c0e 0x17f41a1860716a7 0x302e33488bc97fb)) (q (w 0x14c260ac57f0a1d 0xd0c5fe8c23964e 0x22bc14389851152 0x143a143c607013a) (w 0x3c05c425384a6 0x2c1c5784985800e 0x2802578c26b0552 0x17945fec7810e0e))) (q (q (w 0xc0c2cb80d90a46 0x36615d8139060e 0x1772291c3230a19 0x199c45e4c258456) (w 0xa1e143889c985b 0x1e724f2c41113c9 0x22f461fc41108ae 0x264c24184c50026)) (q (w 0x1fdc5e388af08ae 0x27414388b9113a 0xc1411b8aec813b 0x10441064287860e) (w 0x83626a848b113a 0x180a576c4c51325 0x17e42264c41846a 0x2b8c3294c458bde)))))) (q (q (q (q (q (w 0x311e25f899295c7 0x2272241c48313e9 0x8a42ef49f588b6 0x1054020830c9893) (w 0x2f7c506803106c2 0x207c20087d70646 0x2a40278a8a9897 0xc0418280ed0faa)) (q (w 0x1f5662588990fee 0x494287857f1179 0x1f564fa87d5109e 0x1004276866d1179) (w 0x312e19184429517 0x1f564fa87d51515 0x2a2e180830516a1 0x17f45fc8bdf1131))) (q (q (w 0x30f23eac54d0faa 0x22a44278b518e6e 0x1a2c13b819c989b 0x1764363821f0426) (w 0x6a42ca81d10232 0x13f428d851f0ae6 0x1ea448e89e70a02 0x213c2ad860d0f56)) (q (w 0x227422888a916a2 0x206c457881f0606 0xc1c1808003115a 0x10f213bc401048a) (w 0xbfc5e38b8f082a 0x9dc019805708a3 0x9de4fa87d5114a 0x22743eac41112f5)))) (q (q (q (w 0x184c4548a8b1132 0x27d413b884f16a2 0x15043de836084ef 0x10044278b511152) (w 0x15c02d84508f7b 0x9dc3de855b06d6 0x22a213bc9f50802 0x259413b44519646)) (q (w 0x1ef60098c2a84ef 0x22b629b854f1899 0x1ef20c3c57f030d 0x155462647bd915e) (w 0x105462149658a76 0x30ae27a85109517 0x22742088beb0875 0x286a5f5c8af171e))) (q (q (w 0x2c0c25085fd12ca 0xc8c5f584431886 0x27d44578bf91132 0x1ebc45e4b0384ee) (w 0x12e44f74ac39586 0x2c8c58d88a8989b 0x279c6268013097a 0x183c44e88bd0f52)) (q (w 0x2fac18e84390862 0x22bc1818ac3171e 0x2c0c45289f5013a 0x9de5e38277116a) (w 0x304a218c6711391 0x12f43de49f584ee 0x305c45e4ac38972 0x1ed434d862b046e))))) (q (q (q (q (w 0x24e649c88809607 0xa1e3088b03050d 0x8dc1438bfb1271 0x21a430887b50d36) (w 0x9de4fa8c3304ee 0x1ea41488bf70ca1 0xa1e11b860f1136 0x2e324fac5f90c95)) (q (w 0x9dc45c89e7187a 0x22a458d88a49607 0x2c0c42785470aa6 0x279c13b88b90606) (w 0x1884303889c9607 0x9dc45c8b0317d7 0x9dc5f588b89607 0x213c06c888097d7))) (q (q (w 0x2fde434826d04d6 0x2c0c378826f1271 0x24e611b82771172 0x1fdc0778acf1139) (w 0x24e442780d91102 0xfd413b88b917ee 0x2fac5c682771172 0x22721fac2771172)) (q (w 0x2cfc44e47f79586 0x22e41fa88b50aae 0x9dc45c8c0b04ee 0x24e619d8bc087eb) (w 0x1274561c3ed0f79 0x122420b889c9607 0x2745818ac30c66 0x1fde3fb88bd07ea)))) (q (q (q (w 0x1fda561c5470c4d 0x22e44c883f507ee 0x4450427784ee 0x117c31243f584ee) (w 0xfd443447f78c0e 0x30f43bc891d186e 0x154442788a9114a 0x260a1fac55d0a8a)) (q (w 0xfd444e89918c0e 0x2abc5938bc087eb 0x9b442781fb09ea 0x181c13b88a1115e) (w 0x2c0e2a2889d0676 0x2262593c707169d 0x21a413886550faa 0x117c1fa866b1606))) (q (q (w 0x22743038ac10a8a 0x308c5e04b03917a 0x2d3e2a2833b0c0e 0x112455ec4b11579) (w 0x21a432a88990822 0x181c22f862704da 0x22a406c884f0aba 0xfd433588811606)) (q (w 0x12225c6c89d117a 0x1ef4319849f157a 0x30fc2088b8d066a 0x9b443486551132) (w 0x364427855d0c4e 0x27422f8b031152 0x19ac440889d0c0e 0x198a06cc3f5117a)))))))) (q (q (q (q (q (q (q (w 0x13d45a743f592ce 0x155c61686208cab 0x117c30380d9116a 0x9ac31140d9913a) (w 0x3645fc88b892cf 0x165411485da957b 0x2d4428d8573109e 0xc1c180830309fa)) (q (w 0x177a581c0d91172 0x22b42bf81870446 0x2c8c4548b03114a 0x136426a83db0962) (w 0x2274457881f0916 0x1ea44f387ab123a 0x226430887b30eca 0x22e413b88a1157a))) (q (q (w 0x2d6445248a981b2 0x247445489b90ca6 0xc1c18086110f56 0x70a454c0d91172) (w 0xaa44348b03846e 0x22f45ed88a90522 0x22042db80d91172 0x22a660e8ba49103)) (q (w 0x22625a8c291114d 0xbfa454cabd1152 0x2745c788a90d22 0x22a655e88990822) (w 0x42418383011555 0x460e8c4296b3 0x9dc4508b59109e 0x2d6655e88990822)))) (q (q (q (w 0x29b460e833d06cd 0x213c00088ad0252 0x36445c8abd1132 0x2aac45482771142) (w 0x2d6405180c30092 0x1ae418383010212 0x29b63d5891d0f6a 0x122c2588c450911)) (q (w 0xfbc26c84d70f7a 0x15c1d4836907b6 0x27460e833d0ab6 0x226420882771142) (w 0x1ecc3b288a9157a 0x8342f8874a813b 0x22b460e8323141a 0x29b404e884f0002))) (q (q (w 0x9dc45080d91172 0x1d9455e88990822 0x36445c86110f66 0x1b24440409d913a) (w 0x36445c809d10d2 0x30c4ed84d8813b 0x83621d80a30916 0xea606c8bc71171)) (q (w 0xc8c208820d087d 0x1ae43b283a9183a 0x259444e87b50f66 0x22e413b88a10c22) (w 0x12c426b420d81b2 0x1a84028844b07d2 0x46419e86cb0186 0x21a460e8001171e))))) (q (q (q (q (w 0x28c21582871132 0x15dc2b98003060a 0x1ae445e889d186a 0x1ecc3b2896b0f6a) (w 0x18443d5891d0a02 0xc0418382771142 0x834452809d116a 0x307a001c0d91172)) (q (w 0x3034001889d0822 0x228430887ab12d6 0x36445c830104ee 0x2c6c25884508007) (w 0xc245863f09aa 0x1ecc4b589e70eca 0x184444e87ab0f52 0x27445a820d114a))) (q (q (w 0x22e413b88a10606 0xc8c1b0400381b2 0xcd41f7854d013b 0x4662d685d681b3) (w 0x2f4a106c3cd06c5 0x105c22642778646 0xc0e2fe850c850f 0xea62888c390a19)) (q (w 0x10041b544518bfa 0x1a8633689b88c7f 0x2bd23dec6670c45 0x128c21d48818e6e) (w 0x22a629f87bc914b 0x4b2456c48b0ca1 0x32414749658372 0x1edc1d8832e8193)))) (q (q (q (w 0x5c3b34a6d86c2 0x2aae4658013001a 0x112c22683430695 0x8f412c434b8c12) (w 0x83c4d14abd824a 0xf4c02083449347 0xcba57ac36106d6 0xdfa5acc03b0872)) (q (w 0x26f25c6c3a508d6 0x4b25c7c2bf0582 0x14340db8bc7807a 0x192c2fb8bd38a1e) (w 0x2f6e333857f1372 0x2fae24e84171899 0x4a06ac28901a9 0x2e72144c3ed07ee))) (q (q (w 0x5ba5cec909001a 0x92a0b7c039005e 0x12844c447cf8f9e 0x280437e8b489313) (w 0x3ec2ab883f0406 0x1ddc28e4bf781fa 0x13c100873c8eef 0x2b6e56d88328e7b)) (q (w 0x3ec2a6853b107e 0x2fe63d489e701fe 0x2e9245bc0b7116d 0x1a9c28e4ba588ae) (w 0x2fee2cb86a78c1e 0x2f3e3088bcf0185 0x15cc27f4c0b8092 0x304e22d836a981b)))))) (q (q (q (q (q (w 0x280260bc04f0185 0x3f407d8c1d97fe 0x308e1018b48983f 0x30b607e80fb1401) (w 0x30ce25285910c99 0x19c44218c1d102d 0x307607e80fb0cd2 0xcc419d851f1065)) (q (w 0x1fb422d84bf0896 0x184c3d489e7104e 0x18a261ac0ff01f6 0x181c4134c3788ce) (w 0x210c60e84670c42 0x2fdc40b4c39986a 0x307441c846715e2 0x2bc661c8c351086))) (q (q (w 0x30e4578855d101d 0x209a578cc351086 0x30761368bf78fee 0x2a0a61ac991104d) (w 0x154431c4c398252 0x203c61a8bf704d6 0x18e6578882b183a 0x13c0f68ab90f99)) (q (w 0x1ed436e81591692 0x203c07c80fb0c2a 0xaec40b82a904d2 0x2ae631c88430566) (w 0x2ae45fbcbff17e5 0x2ae63f686391086 0x307620884571885 0x205a61ac5fd1419)))) (q (q (q (w 0xacc5fb4c1f983e 0x2af44d182f517ef 0x210c55c883901ee 0x1932622c2a90c72) (w 0xacc2b982f5139e 0x1c1c48e8bf309fe 0x20bc30887b50f56 0x3e441c80f7188a)) (q (w 0x18e44218ab901fe 0x7b417a40f78552 0x1b745f98b490566 0x203c30887b50e0e) (w 0x210c55c82a901ee 0x18e44218c1f0c72 0x7a41eb85b281ef 0x205c33782f101ce))) (q (q (w 0x18343da8707185a 0xcec225861f1086 0x2fe4298463981ee 0x16cc40781fb03c6) (w 0x30b440b866f04d2 0x20ac30687b50e0e 0x20e630480f715e2 0x9b430e8afd1781)) (q (w 0x111441c88430cce 0x111630480f70bfa 0x205c13481fb101d 0x1ed427a8707185a) (w 0x187c421860d1072 0x3dc578882b089e 0x1314222833b0c12 0x2afc22541fb8c72))))) (q (q (q (q (w 0x210c25886670c3e 0x1ea43e486150cc6 0x79c5f989250e0e 0x209c0fd85950566) (w 0x308c40741fb81ee 0x199c1368817107e 0x1ea430a88430cd6 0x3dc38189250db6)) (q (w 0xdee27a837a888b 0x209c3f681fb1851 0x2bc4415800117f2 0x210c134880f0c1a) (w 0x1114500881704d6 0x279c56d80fb01fa 0x20fc421860d0f52 0x280440b866f04d6))) (q (q (w 0x3fc07e80fb088a 0x2fec42141fb81ee 0x3ec337866b107e 0x199c41f444581fe) (w 0x147430a85971086 0x1c0c492877d0f52 0x3fc07e80fb1402 0x209a222c445102e)) (q (w 0x1cba31cc6051582 0x2dd41cc86e98dd2 0x206c26a84d7150a 0x1cd4578882b106e) (w 0x16745f9865b0cae 0x1d943d580ff01fa 0x205c337883f0f66 0x18343da8707185a)))) (q (q (q (w 0x111441986391086 0x1f321ccc0f703f6 0x7b411385c707d2 0x3ac52287cc8caf) (w 0x195c5a4880e8cb7 0x2fdc421465783da 0x7ec22288330c72 0x1ba439a483981ee)) (q (w 0x136432c8495074a 0x12d41f48bf30b82 0x3ac32d87cd0966 0x1fb432b883905e6) (w 0xaa4337883f0732 0x1d943cc8c2d102e 0x1ecc3d887070dba 0x210c30687b50f56))) (q (q (w 0x7ec22288330c72 0x20dc40d80ff01fa 0x211c07b8af11056 0x7ee50a865e81ef) (w 0x2af21ccc4b11551 0x2e5a222c2690542 0x184c3da86b90092 0x195e053824c8c73)) (q (w 0x204a32cc3230881 0x3e407e80f70cae 0x1ba61d6836a8cb7 0x16423e6c29113c5) (w 0x26320e0c3b70382 0x3dc40980f901fa 0x3dc54c8812876f 0x206e23286288fdb))))))) (q (q (q (q (q (q (w 0x1b5a415c69b0f01 0xf34276447788ee 0xede05383b6906f 0x20e6200846109d9) (w 0x18824c6c45f104d 0x181c4c689cf8aae 0x199c42349e3904e 0x117c31449e393c6)) (q (w 0x16ec59d4a99904e 0x1514417883317ce 0x3e43358a3f0aa2 0x20fc1018817104e) (w 0x279c5a4884713c6 0x1bdc3b986db0de2 0x3ec53b465b8cb6 0x205c07b881301fa))) (q (q (w 0x203c4138aa304de 0x196c407855d0cb6 0x1bc44928c2c81fb 0x20be33588468cb7) (w 0x205c137855d1532 0x20bc40b48478cb6 0x209c30386210cb6 0x16ec28e465b931a)) (q (w 0x15442a28b931066 0x3fc07c80fb02ae 0x1bc44f389e3107e 0x203c37b87730db6) (w 0x208a07cc65b108e 0x3e607c80fd0fda 0x175c2ef83cf0b69 0x3f65ff8a2881f7)))) (q (q (q (w 0x3fe2c283fd0bbd 0x92232dc4a515c5 0x147a3f6c69b0522 0x1c5c38c480f8ee2) (w 0x3e41db88428e2f 0x13ca07bc0f71026 0xc1c39940f9860e 0xede1d78b58860f)) (q (w 0x9da279c45b188d 0x11843eb427788ae 0xac630282b08e33 0x220a399c6051581) (w 0x181460047d78c0e 0x205e3338bb69027 0x2e3206cc45701b1 0x158c5ad48238ac6))) (q (q (w 0x53e1c0814e904f 0x2f605e8009017d 0x2fe29785f10a65 0x1fa2297c54b17b5) (w 0x2692299c86300ba 0x124c1bf482f8222 0x13c45154833891a 0x3dc052868c907f)) (q (w 0x1e2e00b878a814b 0x1bea421cbf5107d 0x55c12481c904f2 0x1c1c36e869b1452) (w 0x211e07b8139046e 0x211c0ab81a30491 0x4e411b86dd0d36 0x7544d68156908f))))) (q (q (q (q (w 0x220e59d81391786 0x93428080290d19 0x8dc36b89d3123a 0x3dc08884f10006) (w 0x1a6c4be8846931b 0x2eea4bec003046e 0x140427f83a10b76 0x5640ab897d0eea)) (q (w 0x1b943458783131a 0x8dc44184f10272 0x3dc59d85650222 0x26361d08b9e9107) (w 0x17b4340840d1541 0x694441898d0c62 0x140427f83a10b76 0x28f4001897d0eea))) (q (q (w 0x5640ab8b3b0aca 0x17b607b84f10272 0x2da2318c1170499 0x8942ef498d81ee) (w 0x275c12749ad8b0e 0x28ae22f888693c7 0x194a51ec5590f79 0x28ac3104a778762)) (q (w 0x199c2ab88870c0e 0x93461385009457 0x2a862a981709533 0x9ee13c827b04cd) (w 0x724513ca270a39 0x23d45d841cb8396 0x161c15686529573 0x100423084e2855b)))) (q (q (q (w 0x183425784d89583 0x4760d0811c895f 0x4c00680170031 0x20dc2734adb8fca) (w 0x11b423884d0906f 0x71c0e885c695c7 0x2d262f18bd095e3 0x1ee25acc4551149)) (q (w 0x1eac34d8b5b923a 0x2da605786130f6a 0x17042e381a5104d 0x11c6238872e971b) (w 0x13fc1d085771379 0x2aca397c0f70a02 0x38a559c6090676 0xc542154b9381da))) (q (q (w 0x2ec611c8920972f 0x2ede428858d0c95 0x18825ddc5fd0881 0x1a025e1c6070cce) (w 0x3dc002468181ee 0x1a1607b8684800b 0x1a3a587c0f7161d 0x3dc525468f81ee)) (q (w 0x1a3607b868c9497 0x1b9a372c0f70dc9 0x3dc53146e781ee 0x1a2e07b868a94c7) (w 0x2f2a0c4c0f70311 0x3dc4de4bcb81ee 0x1aa607b86a8937b 0x285a5d6c0f71759)))))) (q (q (q (q (q (w 0x3dc59b4a1781ee 0x2d0e07b8b42966f 0x2e3a37dc0f70df5 0x3dc3e74b8f81ee) (w 0x234433388cc81ef 0x1a34369813c8f9f 0xdee29d837a97a3 0x21525edc0af1475)) (q (w 0x1f225f9c8d50222 0x6bc2ec437586ea 0x1a0434f4bf58376 0x18c4088805180a2) (w 0x1a34365469f849a 0x1a7c0aa80210236 0x79234fc0af14ea 0x4c3d14bf788ba))) (q (q (w 0x2fe64748017001a 0xb4c16b82b50d51 0xb040fd8a28856b 0x177a0fdc13b0b46) (w 0xebc53b4bfb8afe 0x194c31984a894ef 0x4441264bff8c9a 0x5dc01881709803)) (q (w 0x6fc0da82f8983f 0x248614d8920836b 0xc94221802f06c5 0x309e2a8850e9847) (w 0x45fc4c298212 0x1a6c4b58a50985b 0x1752528c7b50f56 0x31162b5856d0802)))) (q (q (q (w 0x311e2b585710c99 0x15bc2b6816b02bd 0x14b4022852a82bf 0x10fc1be815f16ce) (w 0x96c2fa8601047e 0x15bc2b6819104c2 0x2d9e1a9853482bf 0x116c0c04c4d8a5a)) (q (w 0xd0e1a18452989f 0x2a763078a9d0f69 0x28a2628c5f50f25 0xfa42574c538272) (w 0xb6c1718c4698ab 0x15ac29142db9222 0x311c48842e38ade 0x15ac61481568a47))) (q (q (w 0x15443114c298ade 0x9ac1aa862898af 0x143428785d5178e 0x15b40c886750a96) (w 0x12ba62cc56f0ad6 0xe345fc8c5b892a 0xb8c4658391070e 0x15b42ea83db188a)) (q (w 0x153462c890d0ad6 0x1ed436e87de988b 0x174c28781090c1a 0x15bc2b581ed188a) (w 0x174e62c890d10be 0x147c34785991651 0x22bc21585e70a3a 0x1ea44f387ab12d6))))) (q (q (q (q (w 0x98443c4b298c1e 0x232c59480a30166 0x2ca618889090646 0x144c5948c291219) (w 0x55c0ad81090042 0x4e442f856f0ad6 0x217c47a85d303da 0x2f5a594c2ef05d6)) (q (w 0x19ac4884bd78c0e 0x1ec430a890d188b 0x192a594cb290db6 0x15c426689110952) (w 0x31662b58391070e 0x21e462ec0b31135 0xbdc48882910552 0x232c62c88e901e2))) (q (q (w 0xb942914c59921a 0x8cc16d8c590a47 0x23d42e981970322 0xc8c28942db9652) (w 0x2e2262cc56f0ad6 0x171c2f283e31496 0x1a6c49887990492 0x183c3da87a90f62)) (q (w 0x4b4251801b17f2 0xaa4325829110f2 0xe1c2b88191188e 0x15ac2b08391071a) (w 0x24442cb8109115e 0x7b448682db18b2 0x2ca447a85d31212 0x174e2a882e285b7)))) (q (q (q (w 0x12a25c4c551186d 0x2e241c883870ba6 0xb942b8856b0c96 0xb6c5948911188e) (w 0x4e40ad42db91ea 0x4440cf88468ba7 0x43da88790dba 0x22bc2b081ed0c1e)) (q (w 0x211e16d885f09f2 0x157c1b483311635 0x1f9411684031212 0x217c28b8049009e) (w 0x116c39b82db09f2 0x185c2e94b298c16 0x7b442388e91652 0xe341c8818110be))) (q (q (w 0xbbc2914617870e 0xafc0d588828a47 0x274c11b8c530492 0x13fc36a89e7124a) (w 0x13c408886d7123a 0x1f7c16d885f108f 0x217c16d81ed0222 0x31144df8c2c8fbf)) (q (w 0xe341c8818109f2 0x1f7c43c4883870e 0x148c16d885f1106 0x311a16dc617121a) (w 0x185e0cb8911156a 0x44409c884702ad 0x92a441c8790fbf 0x1ea434d89311366))))))))) (q (q (q (q (q (q (q (q (w 0x21e4053860f0f6a 0x15c43268291156a 0x26ce488856b032e 0x19445fc848b18a9) (w 0x15c44d982eb0ce2 0xe341138adb0ad6 0x24442cb83870722 0x26ce16d82291212)) (q (w 0x19c45fc83e90d2d 0xe341138adb03da 0x24242cb83870722 0x285a34bc2db0452) (w 0x19c031847507c2 0x1e6406f80dd0b8e 0x183c3da87b10d8a 0x2ad42458879014e))) (q (q (w 0x15c4326864b0522 0x22bc2b58561032e 0x7b44d986971222 0xe441c6822715b6) (w 0x24244888597070e 0x25b2031c2db0452 0x1a5e1c8838708ce 0x2434335864b12d2)) (q (w 0x15ac2b8891100c6 0x23fa031c2db0a46 0x19dc233806307fe 0x15b42a282b111d2) (w 0xb6e03188ff0ade 0x15bc291cc1b11b5 0x15b403188ff12db 0x25b62b6896c9367)))) (q (q (q (w 0x56a56dc60911b5 0x15041194b29809e 0xe4462742338a92 0x21e261bc387071a) (w 0x14ec55c8a2f0002 0x7b409a816510be 0x23fc1c8838d070e 0x2b6c29a416580c6)) (q (w 0x15bc61b8bf902ca 0x23fc30987b50dba 0x24344d9856d00c6 0xe1c1c6839105b6) (w 0x201a517c9b306a6 0x100c27588db097e 0x65c0c8823301e2 0x28bc4d9806311fe))) (q (q (w 0x15b43048b248467 0x236c03188ff0ade 0x1b741198bf902ca 0xb6c48686130f6a) (w 0x26cc1c3838d0722 0x18c2a488fe82cb 0xe1c3388c2c8467 0x21e44888391071a)) (q (w 0xe4455c811109d7 0x14d24d9c38d070e 0x4bc19f82590bea 0x64405a80b70e12) (w 0x2d9a097c56f0ada 0x4bc12d815f0bea 0x4be29d856f0ada 0x21e40afc0a7105d))))) (q (q (q (q (w 0x14ec55c885f025e 0x4be1c683870722 0x4bc4658a5f09d5 0x14ec4d98a9d026a) (w 0x1a6c17782eb03da 0x18c47f86150f6a 0x59442f82db121a 0x15b42b785230466)) (q (w 0x1432031c06311fe 0x644097c50f178e 0x12ba0b2c56f0ad6 0x12a432842338916) (w 0x15c448886170ce2 0xb6e2b58391070e 0x6442a085490461 0x1752175c063032e))) (q (q (w 0xac44748673080e 0xbbe2b7856b0ada 0x26a21c6c4291195 0x101e448839183da) (w 0x8bc11882ef121a 0xbbe0cb819100c6 0x12d42678b0f084d 0xc2a275c8af0ac2)) (q (w 0xbba01dc03b012e 0xefc50b42ef85d6 0x15ac2b8864a8a47 0x26ce4d4890c8e13) (w 0x15bc2b682eb0562 0x18c44888e903da 0x24c44f6826685d7 0x28be3da87a90e0e)))) (q (q (q (w 0x7b44cc4a9d8c22 0x101e03184069573 0x58c56dc4670c4d 0x243430285470a5a) (w 0xbbc2b7856d080e 0x10445ac416385d6 0x69c0d584fe85d7 0x2c9622f88da85df)) (q (w 0x2d6614982990dcd 0x2d9e2038b251219 0x189c5e3c60711b5 0x274c31886fa985b) (w 0x1c3414982990276 0x158416a8bdb140a 0x58c47f81ed115e 0x2bc11b80631122))) (q (q (w 0x9b4287887911ea 0x15bc2b58c2d02d2 0x23a44978b4082c7 0x1f5c25882430132) (w 0x181c208836f0c06 0x1c4c3b288db100e 0x15c443c829b05a2 0xaec0f6856f0336)) (q (w 0x236a0b4c0631122 0x232c0b4826d1546 0x2d9c44882bb02c6 0x58e0318407121a) (w 0x1884339800111d1 0x65c0c8823104e2 0x30b45e3885f00c6 0xc3419e8bdc82d3)))))) (q (q (q (q (q (w 0x2f1c30188db0832 0x594616803d04a2 0x15c40b4850d0a1e 0x8bc2b7856b107a) (w 0x65c03181910462 0x28020b1cb2502c6 0x1ed43838139177a 0x24320b2c7a913ce)) (q (w 0x18c44881630722 0x8c42db8aca82c7 0x58c03181970322 0x2432031c1630aba) (w 0x962031c063080e 0x166c4de41638bea 0x15bc2b5850e82d3 0x8c64c888da845f))) (q (q (w 0x1c3c36c8c290001 0x8c2168c20305aa 0x1d3446d4391988a 0x217c1178000880f) (w 0x19a4474826d04a2 0x15c446d84110c06 0x8c420386190ade 0x9460538a3a845f)) (q (w 0x180c14d82350576 0x15bc2b888db0822 0xe4444884070c32 0x8be118822f10f2) (w 0x9b442f813905a1 0xac447f86671212 0x15bc2b6866911d2 0x224411882bb080e)))) (q (q (q (w 0x81c34f42b18722 0x1ae434d82d50186 0x102c21487530e2a 0x122c5bd84b1089a) (w 0x28ec14882990ca2 0xac443c80af046e 0x22bc2b585710576 0xe4444886671212)) (q (w 0x232c203861f0c32 0x8c433488e9045e 0x8dc4bb422f91b6 0x8bc48842318576) (w 0x93a158c545045f 0x1a5c31242d18212 0x19ac2b8856b0c96 0x279c58f8aca8723))) (q (q (w 0x217c08882490de2 0x23fc11b822f12d2 0x8bc30d82910562 0x311c15488790722) (w 0x154411742b18cd6 0xe4415888f48723 0xe46565822e8563 0x23d2158c2b11221)) (q (w 0x157442f44078aa2 0x44414619845e 0x224430c820311ea 0x23fc2a883910562) (w 0x26f230dc22f0a8a 0x2c7a34bc5770aea 0xa4416b870b13ce 0xe441018669188e))))) (q (q (q (q (w 0x186c47482b11122 0x151447f89110c32 0x8bc2a888f5045e 0x186608882488563) (w 0x311a30dc54511fd 0x2c7c48887810fda 0x44411b822f0c3a 0x9ac43c826f10be)) (q (w 0xe44117861b0562 0xaba30dc22f080e 0x186c0cd819104da 0x8bc158861d188e) (w 0x151458f88fe8db3 0xa4416b870b13ce 0x8bc158861d188e 0x224436c885f0406))) (q (q (w 0x8bc20383910c36 0xa440e1422f9222 0x236a0e1c22f121a 0xd6c26b84b10896) (w 0x176c1ed85d7069e 0x1d94031856b0ada 0xac6474860d0f66 0xe46484822f121a)) (q (w 0xe42203c2910495 0x15ac2b685db0802 0x99a1c8c90900c6 0x134379423b8476) (w 0xe4433789108c37 0x93a1c8c9091122 0x140230ec111015e 0x285a089c113062e)))) (q (q (q (w 0x22bc2b08bc516ee 0x1ecc3b287b50d72 0x461088788db3 0x15ac2b685d90a9a) (w 0x1ed438a885f00c6 0x19b447483910c2a 0x8bc48689091222 0x941d38a168e9b)) (q (w 0x804027808b0186 0x135c3f2846b096a 0x1d341ed840509b2 0x1ecc35c86ad0eca) (w 0x22bc2b086150f6a 0x19b4474839110be 0x8bc48689091222 0x185438d87b4804b))) (q (q (w 0x9420085da8723 0x2424031856b0ada 0x243448480250562 0x2b450b4025845e) (w 0x232c24988af0ac2 0x1ae406180a301ae 0x2982158c48b0f6a 0x22bc2b083a79496)) (q (w 0xb8c5ea88f48d5b 0x124c1cf83a51196 0x23fc158804b0d5a 0x11ac25a88db1836) (w 0x101425784d70fca 0x15b42ad85d907b6 0x2474031856f0ad6 0x18543d987650f56))))))) (q (q (q (q (q (q (w 0x19b4474822f121a 0x175a158c9091222 0x242401282b10ab6 0x96031856b0ada) (w 0x299a158c2b70e45 0x8bc4d942e388b6 0x1c6e012885f0406 0x192c24584a30719)) (q (w 0x311c0e185eb014e 0x15c4338861710f2 0x18241bd438d8ad6 0xefc2ce85c68e9b) (w 0x22441c689108fdb 0x18543d5896b0e36 0xe36117890d11d2 0x288238dc6e71655))) (q (q (w 0x18b42138429015a 0xf742dc865d0bc6 0x22bc2b084d107c6 0x2d8c486483d804a) (w 0x187443c4883845e 0x1ed434d84f90002 0x1876117890d0c2a 0x24261178c5b1219)) (q (w 0x24241f18a2109d5 0x2f1430e8a85096a 0x1ae4457856116ee 0x1d943d5896b0f6a) (w 0x243401286150f66 0x12d436c44eb845e 0x9430a85751106 0x26c230ec22f121a)))) (q (q (q (w 0x12cc25a882707c6 0x1874328848b107a 0x15c427582910356 0x1eac4b588af0ad6) (w 0x1ecc3b287a91262 0x9430a87b10f32 0x13ae117890d1222 0x1c8c43c82791761)) (q (w 0x12cc25a89bd0002 0xe3230ec8af0ac2 0x1b0e117890d0d86 0x1a6c27c85750c39) (w 0x18543d489310f6a 0x1876117890d004a 0x2e3436cc3a5095d 0x1b0c25984b50c3a))) (q (q (w 0x7cc0fe85bb0b7e 0x1ec43cc88af09d6 0x9442f838d0c2a 0x21e2275c22f121a) (w 0x19fc55a85e50386 0x16e438486510cba 0x15c426a84d70916 0x942db856b032e)) (q (w 0x16e6488822f099a 0xc64591884311fd 0x453088790e3a 0x158427c819f0aea) (w 0x18543da86dd115e 0x232c117890d004a 0x9da0cfc8db0962 0x1ecc3b284d90916))))) (q (q (q (q (w 0x1876117890d0c2a 0x6b40d580a301bd 0x133c41384571886 0x67c47a861d07c6) (w 0x12cc3da86c5115e 0x16e446d8411096a 0x1ea449887b30eca 0x94117890d0c2a)) (q (w 0xa040e1419f9196 0x26f455a872310f2 0x136424583a50ca2 0x7f42dd85bf1122) (w 0x12d40cf820303e6 0x15c427585b90966 0x22bc2b58561032e 0x1ecc3b287a91262))) (q (q (w 0x9442f838d0c2a 0x67e488822f121a 0x6b60008b6910f1 0x236c304837b11ea) (w 0x1e642b68ac511fe 0x243401286150f62 0x18bc4de4281845e 0xf742de865d0c5a)) (q (w 0x135c457856107c6 0x1ecc3b287a91262 0x7cc117890d0c2a 0xdee012828103fa) (w 0x8bc48684f90359 0x165c3a688fe835b 0x1ec43cc856d0b82 0x8bc48680250c2a)))) (q (q (q (w 0x15b615f872289d7 0xf8c2dcc5bd137a 0x6b447a84eb0b77 0xdec25984b511b6) (w 0x158414081f303fa 0x18543d48931115e 0x6b6117890d004a 0x93c4da810b0dcd)) (q (w 0x29c2f282391656 0x2ad443c81c316ea 0x1c24328867f0522 0x15c426a84d70916) (w 0x22bc2b58561032e 0x1ed434d84cd0b6e 0x9430a87b30eca 0xa06488822f121a))) (q (q (w 0xdee5628b2311fd 0x21e43048c410385 0x122c00088ff0ca2 0x170426c84eb0b2e) (w 0x1d942b7856b0ae2 0x18543d887990f66 0x236c117890d004a 0xdec0f981fd0b76)) (q (w 0x12cc25a88db0822 0x6b446582810962 0x22bc2b08911033e 0x1ec43cc87a91262) (w 0x9442f838d0c2a 0x1c220cfc22f121a 0x15244b641ad8946 0xdee0d285c08503)))))) (q (q (q (q (q (w 0x26f21c6c281033d 0x99428e44eb8926 0x279c2cb8aa90bc2 0x18543d485619262) (w 0x23fc012822f121a 0xa0447f438d871a 0x1ea4498819f13a2 0x8bc48680250c2a)) (q (w 0x70c3264281871a 0xe3630b8879046e 0x138406d80610129 0x15c462386510916) (w 0x39406280630ad6 0x22cc14887e501da 0xb2c15d82c705a6 0x12c4012819b032e))) (q (q (w 0x12436287150502 0x1ae405488070186 0x8bc486860d0f6a 0x2244338838c80c3) (w 0x24442b5857100c2 0x27ec448406191d2 0x6b432886710522 0x15c403088cb0946)) (q (w 0x2444117890d0ad6 0x7dc4de406191d2 0x15c433f864c818b 0xb2c26685b70ad6) (w 0x66e15d82d30522 0x243430a87b50e2a 0xa020d6c025045e 0x2ad416d42818d5a)))) (q (q (q (w 0x8414042c7832e 0x2bc4d280c30503 0x22445c182c710f2 0x1ae4488841f035a) (w 0x18543d987650f6a 0x94117890d00c2 0x8bc0cd8024835b 0x24d40758a868337)) (q (w 0xfa43f2845700ba 0x122c40384d907b6 0x66c4488ab50ca2 0x15c40c888db0822) (w 0x18c2b58387032e 0x1d943da8715033e 0x8bc48686150f66 0x24440d688cb004a))) (q (q (w 0xf8c140406380c2 0x29c26c80c3134a 0x8dc0e186510916 0x1ae43b2806310f2) (w 0x18430a87b50f66 0x8bc486856b0ae2 0x1b3a012c911004a 0x1b92030c13d0312)) (q (w 0x24b2031c2bd056e 0x178428e4191958e 0x66e2cb8aa9032f 0x26f20cfcb8109ad) (w 0x75428e41ad9706 0xf6c1b141c3839a 0x4444be8158839b 0x1cb408686e4845f))))) (q (q (q (q (w 0xa061018998821b 0x1c61898071084d 0x57215ec46f0f41 0x19c458c42c7809e) (w 0xc044c642db8552 0xe362e08906870f 0x56a237c2bb0cbd 0xd8208ec159023a)) (q (w 0x177a270c5410802 0xbf22b5c57f0a9a 0x2eaa2b7c2a90ce2 0xf142e04571803e) (w 0xafc27d43bd877a 0x8dc085892a878b 0x1cc02344fb8222 0x7f40f98a62808f))) (q (q (w 0x15fc2a6851483e7 0x10ac1cf898c8b77 0x43c4d745bd8852 0xa441688b0a8b7f) (w 0x1722168c57f1372 0xdc4b246178742 0x2cac30b837e8c3b 0x56e024815a86ff)) (q (w 0x185e085829f049d 0x21ea356c1390a41 0x1432361c8710cda 0x14dc28647098bee) (w 0x1f962c6812c8f43 0x21ec3d0c4f50f41 0x201e4398875127e 0x252a0cec0250339)))) (q (q (q (w 0x9450d483d804a 0x21e60128acc90bf 0x2be2441c02515a9 0x9457f4891804a) (w 0x232e0128a1c915f 0x2732006c0250019 0x9411048db804a 0x4e01280128443)) (q (w 0x21a00bc025002d 0x943a14087804a 0x23a60128a588e87 0x1e1a111c0250445) (w 0x945ec4787804a 0x23fe0128b4e91eb 0x1952484c0251345 0x941444655804a))) (q (q (w 0x96012878a8513 0x1e923c5c39709b1 0x5c3b6490d801a 0xfb4144800d1223) (w 0x4c3cd492f87ee 0x243249fc00d002e 0x1d5a486c0170026 0x30ca4a5c00d002e)) (q (w 0x242446d84450c6a 0x15bc4d5820f154e 0x14f461549658552 0x3400989108a7b) (w 0xa4c14c86e49223 0x25de057887092db 0x25f6082810104b9 0x2f8a4c6c4f10a01)))))))) (q (q (q (q (q (q (q (w 0x87c0ce49a38ab6 0xe7c215421f8426 0x73602481cc9357 0xd9a4d8c0c309ae) (w 0x156c2ee49b38ab6 0x45412449b58802 0x4c4a541158532 0xae40fb89989297)) (q (w 0x286e0848c0c939b 0x5e24b2c67112c9 0x49422285551212 0x287631a819c888b) (w 0x1a3a4b2cb5d12c9 0x167c32f4a3b815a 0x12ec260890c94b3 0x19b41f984e88977))) (q (q (w 0x19e4336889694cf 0x2a8e2cf85c2950f 0x153c565c57f0e11 0x69c08d4acd961a) (w 0x2b6e2ae8ada95ab 0x25a257ccabf0a59 0xfa45344aff88ce 0x291e2a38a469633)) (q (w 0x14b2592c1211505 0x13045334b4f8b56 0x84c2d685da94cf 0x2c325b3c8cb0c92) (w 0x165c5634b698cda 0x15fc2a7850e958f 0x2b7c541819c9757 0x5e40ec88cb157a)))) (q (q (q (w 0x8440bb4abd82ea 0x1e7e38a879e977b 0x2af609289e11579 0x2f1e2ac86670c51) (w 0x170a561c6051585 0x47c0ce4bd58342 0x2f6612d8261047a 0x19ac60785ef0c45)) (q (w 0x166c09d851c97bb 0x2f8e3348afe8b37 0xb52606c1d10cbd 0xfcc5b34c0f83ee) (w 0x160418f851496cf 0x308609281629837 0x30a624e84a51219 0xd12615c1f71545))) (q (q (w 0x30b61b3836b0796 0x52a619c5f10a21 0x5e40ba8c3783b2 0x31165c7865e9883) (w 0x189a623c1ed0b8d 0xfa426c4c4f8aa6 0x31661fc85de98ab 0xd925f6c46717d9)) (q (w 0x188a62fc0490662 0x40c0b846238aa6 0xac2154c618202 0x274c4b5824d0b7a) (w 0x318e10382d48b7b 0x672632c0790125 0x8440ce4c6780ee 0x167c4cd4211843a))))) (q (q (q (q (w 0x12742528820843b 0x236e10788da98d3 0x162c18f87090c95 0x28e61598a388e13) (w 0x2102635c05d02f1 0x17b2636c1011756 0x1bc418b8c6f93ce 0x13c4423824d1532)) (q (w 0x13ea638c2370222 0x1b7463744fb821e 0x44427f87750ede 0x20f23b7c23709e2) (w 0x15be2b782f7154e 0x252a637c5450641 0xa441274c73893a 0x9ac154863c98eb))) (q (q (w 0x30a4603463d8cd6 0x19ac56484bb154a 0x12ee3f980ef08ce 0x1ee2603c69b049d) (w 0xc823dcc24f0f9a 0x16a405f43218aa2 0xfc197836498ef 0xbd42c3883c86cb)) (q (w 0x3bc3f84c798c9a 0x31f60db812c98f7 0x2ffa63fc5a90bb9 0x1f942884c81863e) (w 0x4ac28847e58a1a 0xfbc2ef4c83864e 0x18cc111831f004a 0x5da642c50f0a1a)))) (q (q (q (w 0x3212484c9e11212 0x15fc56c81870bee 0x32163e4819a93c3 0x66e4f389310335) (w 0x14c2643c04f152d 0x9141394af995f2 0xe40984273829a 0x27862a689e09913)) (q (w 0xbe22b5c4010ad5 0x2b5449148db91b6 0x122c1684ad594be 0x322e0c3822285a3) (w 0x289263bc33718ed 0xfbc63f4a25863e 0x32362c3819c98ff 0x175a272c5a909c9))) (q (q (w 0x16b42ea45d783b2 0x175e0f185d6991f 0x143c1aa81af0bbd 0x2f4c56c412f825e) (w 0x199c2bf85ef0be2 0x4bc2864bd38a96 0x2b24639412f8a96 0x2de629b8b7898e7)) (q (w 0x31ba648c3f10119 0x247c5f34c6f8c0a 0xfb426084e2923f 0x32561ef84d69927) (w 0x4dc53786fd1451 0x1ac460b46fd8572 0x325e1cd882694df 0x56a64cc3ad10a1)))))) (q (q (q (q (q (w 0x3264325415b8dba 0x5a62cc81689933 0x27e04f84850839 0x8dc15d89790495) (w 0x121622d8ab2883b 0x306a2ccc60717ed 0x150463b4ab38a9a 0x3fe33680fe97ef)) (q (w 0x31b25eec26b17b9 0x19cc5f64c1b820e 0x15ae336856a97db 0x2c3a272c54109c9) (w 0x6945a14305860a 0x2d0e3048b7c961f 0x2592222c2690889 0x2d745ec496584d2))) (q (q (w 0x28861808a2096fb 0x5a234bc5630d2d 0x4ec0e541698aca 0x2d9e3368b668397) (w 0xdfa2f6c1110bd9 0x1ce439743018602 0x6fc4cf859086ff 0xec431485070c9e)) (q (w 0x192c23185f30876 0x19a455685ef0946 0x259615489648e5f 0x22a2180cb470601) (w 0x155c3de48a98c0a 0x15fc1298ad88f7b 0x9618f8024955b 0x32325eccc970b8d)))) (q (q (q (w 0x31b632786530c6a 0x31de1f785ad0bb9 0x32364f386db0bd9 0x25ba64bc9e70d59) (w 0x6ac2e1496f8a9a 0xfdc1f6800c9937 0xa3e066828e993b 0x51a64fc10f0499)) (q (w 0x15045fb8c7f03b2 0x31fe003800d03b3 0x2aba650c5ad0339 0xd9a0a2c33f028a) (w 0x318a651c3270aa2 0x3242494c3e91252 0x65c4964c9180f2 0x22aa653c139194b))) (q (q (w 0x2c9e15d85a3164e 0x198a654c66707d5 0x232c5be4cab8576 0x32be1cb8386995b) (w 0x2dfe4658b7f0339 0x4c00b800d061d 0x32ce2fb864e9963 0x1ee2344c1110d11)) (q (w 0x1ee608889d3123a 0x876031821d0dc9 0x21425adc9d316b5 0x18cc3254cb58c66) (w 0x199c2bf812e996f 0x252a097c4f51952 0x110a65cc49f094e 0xcb43718cbb8072))))) (q (q (q (q (w 0x32f610b82f88dc7 0x32fe260807901cd 0x2aae24e84a51555 0x330627a853b1419) (w 0x1e407383cd0125 0x307c0dd81329987 0x129c4104c1f82e2 0x76c0ce4cc5893e)) (q (w 0x242602e890883b7 0x291e137866b148d 0xb5c06181ed0e89 0x331e0ff80628e8b) (w 0x1b92664c1b70339 0xb5a665c295053a 0x1b92663c2d3198e 0x1402666c297053e))) (q (q (w 0x17e456b4ccf8046 0x11a56bc5850f3a 0x68416b404780a6 0x1a72029c299049e) (w 0x1072668c6050a8a 0x312a20ec29903fe 0x81c3dd4c4b88c2 0x121e076848699a7)) (q (w 0xe4c00980170611 0x2432194c32d0652 0x28a2196c49f094e 0x11a09bc2c1026e) (w 0x1cc0464cd58662 0x336608884fe99af 0x310a30cc9790c31 0x15fc191854d0606)))) (q (q (q (w 0x336e058863092f3 0x127c66ec4130875 0x300405885ec99bf 0x1c0c4e986db0efa) (w 0x131c07340b18dfe 0x38603b8cc301c2 0x131e114826905e9 0x9622f6c4b109a5)) (q (w 0x20f42fd8269023e 0x8a413484c718f2 0x9bc31145fb8552 0xc3405c84408c47) (w 0xe4c00b800d0026 0x3002220c58b0652 0x1dd436e869b0ae2 0x8dc088876f17ce))) (q (q (w 0x155c34e476f8272 0x31e62fb8ad88d3b 0x2c3456686330651 0x330e2328968959b) (w 0x9ac31285090c79 0x17e421d463d8552 0x31b64578c6c99c3 0x2c9410f81190339)) (q (w 0x153c2bf85f70c6a 0x2c960538c028233 0x414154826904b1 0x4645664ce38202) (w 0xaa41348c20959b 0x1ed435c86869843 0x3bc2654ce58c26 0xfb42714ce789c6))))))) (q (q (q (q (q (w 0x94a675c46119d3 0x205c4dc852f0bee 0x94e2a5857f161a 0x193c64c82e709d9) (w 0x11044fa88a4902f 0xc32220c4a30652 0xab45bf49f58726 0x1b7409c822e855b)) (q (w 0x33b666582b4845f 0xb52677c49709b1 0x33b40f7c2b903de 0xd603c803499db) (w 0x6f604881bd0059 0xb210cc2190339 0xa8c457822100f6 0x3384327407b8556))) (q (q (w 0x338609c819a8443 0x33ba5aecb5d1029 0x13459c4cf187c6 0xa740fc82d69673) (w 0x332c15c8c0e85af 0x303e39682b9998e 0xe32624c66f1891 0x331a1c6c5630aca)) (q (w 0x33c46074cf39996 0xf961f28cee99eb 0x17ea632c3f118c9 0x16c3c245fb8cde) (w 0x45c6674cef80ae 0x8c2824ccf8de6 0x175c4fc4cf78042 0x33e6006830c8baf)))) (q (q (q (w 0x2eec32880a318e9 0x31ec4264bbb8bee 0x11842518ad698eb 0x1ab639b86ac95af) (w 0x332a63dc0370259 0x1041b04cfb814a 0x12c46704cfd86d6 0x34060d08ac499ff)) (q (w 0x2da2681c1ff1589 0x16dc60d84a3159a 0x5b41b54acd8cda 0x7dc5ec8c2a96d3) (w 0x814163417b82f6 0x6640ca82ac858f 0x338e671881897b3 0x3416333866f1129))) (q (q (w 0x23ca53bca770b21 0x2f5c0004cd999b2 0x104422a84489a0f 0x159c2b286a69a13) (w 0x16a62d48b008d4f 0x14aa580ca110851 0x16d45fa4d0b8a8a 0x34360c5838107f2)) (q (w 0x147408484ef0a1d 0x343e36d877d02ae 0x14b629686930a55 0x21e444882a10445) (w 0x320c45d42a1854e 0x1004279834f1932 0x10045ef8c98854f 0xaba349c49d0c66))))) (q (q (q (w 0x17c43278bb7054e 0x32c06682870896 0x3bc319838517d6 0x1274271840109ce) (w 0x1a4e2098692854f 0xa9c46f4879919e 0xb543cf85c4854f 0x235c2cb82070576)) (q (w 0x181c44388dd0fb6 0x31bc2008c990642 0x1716325857307b6 0x138c1538633093a) (w 0x127427380ed01de 0x1e7e66988dc854f 0x30cc080812b071d 0x112c1a3834f050e))) (q (w 0x1e7c3ed489189e6 0x100464c8891110e 0xa4427180ed054e 0x3bc06682af0196) (w 0x193c32581bf09ce 0x157c633093a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125356473065513),(1,67),(2,26911195140),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,1031444175261311141),(22,62871669684270893737582734),(26,547232369144430752099806093448),(29,7342691439533838475398),(35,7305671852796144656519),(40,297259566712823812),(41,11807303351597028188180),(48,32040297616812779986288679),(49,1819512527936544812),(56,107606942186589563183054925),(58,1860096054423994406),(61,5131964675349653641390788703420561),(64,67102983767833649421090950),(67,626470506219192748801013309585),(71,2398355979150169522184),(78,8560320693277451485382),(79,117661972979867),(82,27179630613),(88,11474338740137854648361),(94,14228553877),(95,1071984270166769830),(98,18777495598732707710884520403124232236),(100,75564874335441879278280851),(104,76170591758970140204089492),(106,119859586490514),(107,120960709206164),(108,1085493418707820751),(112,4543789646985258791548579065503880),(123,6247244621162532862840330510303236),(124,213861857525859),(125,77380144848956866029813934),(126,66524614664230),(127,9335137996365679403184),(134,17614319690372888063741565640026431525),(137,13134536697925339521029),(138,11363649248705133297709),(140,633901773933556344464017268898),(141,10773348923201055662084),(142,732948758531360015135107252228),(150,810742502202318980),(151,76473745654668521815572648),(152,1026919682362613892),(153,1026919682631049348),(155,170427859460137),(158,1324114368627277863),(162,1121523316177625223),(163,95668787273862),(164,126455112851590),(165,126455515504774),(167,138553499295951),(173,1950133958419488806),(175,66527231909929),(177,1112492474403037348),(178,1697913689065660457),(180,279808000370424893023302664236),(183,6789194545579406041221),(189,7464206541841843005538611736617007),(192,119861130412236),(195,9445872508951535780027),(196,1769972931565568044),(200,115465624150921100168577086),(203,1612356293946564646),(205,1860048775423967270),(206,102266259734690),(207,123323420617485105863835714),(214,479136350120297424051801881389140933984300),(218,9445800424966601416864),(222,62871669742819887916654734),(224,131957302001805),(225,1612345298024652847),(229,1612459097813557295),(230,972886384317177865),(231,170427658133519),(233,21475369008),(235,128452426897000134244352014),(236,9445818460256972636294),(237,860289795288826018),(242,9335174032859279851704),(247,175926222905385),(249,14610330271413866733609),(253,67077121941551),(262,8228220748206714683528),(264,837766848812695697),(268,8892168410377017901201),(270,1000289707808124493122096201772),(271,1085469776657326242),(272,77380587498748243787415740),(273,1085473625552068770),(279,15975357806024600231977),(280,35738154868772),(281,121504155836496),(285,170428463538214),(289,102266662445202),(291,27807507699143586621849612),(296,292768064666509362),(297,77380587629366377950445736),(305,210014908588079),(313,136351857418281),(315,125908847091925),(317,170428396429350),(319,7969952820926124441736),(320,544997681681383465),(321,18925707291),(323,1108007568822436055),(324,123709689569415),(325,1108004270019068111),(326,1153058409375654104),(327,75565944255605904046964895),(336,5192893613642961807120188782674079),(339,633901772974240078741246304376),(342,77380587593326032837787810),(343,633901772974240078741246304411),(344,210014103412795),(346,14906410421716555104297),(348,1819630178902294593),(350,15237452008780970213426),(355,1333127614860394513),(360,6247616059698279057977398100664340),(363,175926222889001),(365,626466576952146184164456439976),(369,8302025743298779676831),(373,1139534415213011140),(375,1603336999258267693),(383,80273342496835),(384,1010270297401675909507230244912),(385,1062977070777917636),(386,3911092595229719101444),(387,216060880781411),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(396,1459212463857246212),(397,1459221259950268420),(400,1153058410315161825),(404,1031444175731146949),(406,9335047913926496256052),(407,1026937276964839556),(409,21878128711),(417,9076838537839242788999),(418,1035945575865442438),(421,8523395679932774629508),(422,1121531562716471480),(434,4706083592785844875714312574918788),(439,136904097587413),(442,210560839303228),(445,13577312605486631493677),(446,108312969494662),(447,59152937974807478921969944492704645156),(449,923326993851793540),(451,54980682227716),(452,932334193106534532),(454,202326246514768),(455,986377388634980484),(456,8120868872),(457,119860593524899),(460,1720497661390233703),(467,3911146645022183014404),(468,70126147164355531113824388),(474,1035950524204638342),(475,125359158239381),(478,1657386792527716423),(482,25636356155),(498,193520556679185),(501,1153058409979633880),(506,495449291633590334),(511,140754200355032),(515,1387212592636117012),(516,7969952822025031950483),(519,213861052088403),(526,508942495577907220),(528,108210667235642776568184879),(529,135254830145749),(530,1117009263874285661),(536,9335178524913699397813),(544,5192923325414011220623765154676916),(546,8449478080004202184840),(549,122060287959238),(552,70126147096801536703266948),(567,210014909087809),(568,219908701585491),(571,1337598229742911508),(573,549499634189058140),(574,1153058409308528856),(577,9445746396066468855963),(578,127008694296791),(579,76473450434700800018342033),(597,138553499295956),(599,66526963794000),(605,9335174021312259981364),(611,77380144655278989490167977),(612,508963389520224297),(624,8892371098751481725124),(626,1108018014988288207),(629,17614238568165740802326436309092384812),(633,123709487833223),(635,15436906723),(637,93695662027146852265435173),(644,633901773859715317825550090421),(657,32040039506530179729604612),(658,74961370777932934717628536),(659,12987016795678822875185),(660,186923486978130),(662,74357719601440902301991080),(663,76473745654667421699965096),(665,1116968032187777040),(670,1040457421158686884),(688,1860048775423967295),(693,1139543212245655728),(694,25636487227),(695,42540427871878387091561147708734701727),(696,1333088032240345093),(701,1639371844329504812),(702,1639370194458083372),(705,8892375604550803300525),(712,1080994217999302828),(713,1135039063399170220),(716,1139547610023649464),(717,1612350795918622767),(723,210013029670971),(724,74357830281905344760897734),(728,131957436235982),(729,131957436039342),(730,131407076245678),(732,519970234150792705786515481399957096087596),(733,1139543212245418148),(734,1032472219045813338982746308628),(735,1387137825039876101),(738,5192923331761757248843502526660752),(741,15503909077),(745,1333122117772058632),(747,5192893616968946697632215144407176),(758,1585389670891225168),(765,76473450290563068531589279),(779,1387137825308483604),(780,250083535267882063511752671273),(781,153935184994309),(782,98967322140813),(785,9445854497301805408425),(792,11363649242107861958661),(796,10000343161),(798,77380587629352631638859944),(799,8892375602351109079176),(800,131957436063918),(810,1121523316177952936),(811,169328347856932),(812,1031445275242807444),(813,77380587521266241387331744),(832,26105888772),(833,175934544551998),(834,26374324228),(835,18790916104),(836,3726481021160122384392),(837,1751958533056086060),(838,27179630596),(839,27448066052),(840,945855437886095507),(841,9445872500154771874001),(842,3579051193653119844364),(843,279807395833728110513388732462),(844,3514653),(845,3547445),(846,1153058410315260117),(847,6247192627680624608942603198660617),(848,9335137994716412084412),(851,66527634972710),(852,14905446628855839596585),(853,3481873),(854,544996034964144169),(857,3449113),(858,13209454080476299665487),(859,3514649),(860,3547417),(865,9482765963555997745204),(866,3547421),(868,8120705077),(870,3350821),(872,3285287),(876,544995484805759053),(877,3481897),(878,3547433),(879,277330608654923736974124138512),(880,14499618272979467206722),(881,70126147164368727669645445),(882,1819512527466643500),(883,1842030525603495980),(884,8744801644812892143752),(887,3350833),(889,153935184723973),(890,3449141),(893,3911007013090755969028),(894,4169419059958408142889),(896,3449143),(899,3547447),(900,9445872504003733717197),(906,3547457),(907,2679109),(908,1085493419378909320),(909,2292174757820739162940200808988716),(910,3252549),(911,1720568579890094159),(913,210014103388219),(915,3252551),(916,3318087),(918,14942340130748496445506),(919,1139547610023633080),(920,2793793),(921,136904701567160),(922,1878068121400131634),(923,2941049),(924,195720251220004),(925,3579091739247865643028),(926,292768063391170577),(927,1139540462862303419),(928,3318111),(929,633901773896662832675353378978),(930,6491064389714467633450172342042644),(931,80273342496875),(933,1108004270019067999),(934,130857387729111),(936,3514709),(939,756685010740740136),(940,1026900988382969956),(946,3514721),(947,954843394345042004),(949,864771401797632064),(950,138548264091780),(951,486445391383273513),(952,122060287959111),(953,3481957),(955,1337629569381580838),(957,3449191),(958,3481959),(962,1080944183911415920),(963,8043748802220791185540),(965,1585320401323008069),(966,53332622876734),(967,117657543164036),(968,12064648055249806393410),(969,846777897163571333),(971,34156213174254881468710950),(972,3481969),(973,1035908187637710950),(974,1139529467276443853),(975,8855400992225658109969),(976,1085497268072390852),(977,1008886589873487968),(978,810728206269186100),(979,12081062043),(982,3449209),(983,9335065929974743187604),(987,1044953874766020741),(988,1032519373351505834276999733268),(989,66524816048176),(990,1139547611433148600),(991,5030607103040759261315188863074440),(998,1153060607592603709),(999,1157562007659872340),(1002,127008090284245),(1003,1121520016703504543),(1007,463926290513526825),(1010,626467786025566774630070681732),(1014,1657386791655301168),(1019,140754200223928),(1020,86871217586308),(1027,7231934386406568001588),(1031,108207052182773762102149158),(1033,9224493560170953719986),(1035,42540427933789595410134828272080920761),(1037,1153058409375506616),(1038,68915560935102388437680265),(1040,1117012568181407864),(1041,15053034108739421585474),(1043,32946918338680239438708780),(1045,2941237),(1047,544991083806138388),(1049,123314344747336099095494722),(1051,9445746396616225054880),(1052,9445818456959310536864),(1054,869299742987010207),(1055,13134545706772720951337),(1057,4464575992129231691817),(1059,1337625720956297257),(1064,77380587633869427754893516),(1071,76171182117838041390874820),(1077,633901773527669425848832401556),(1084,633901773822803816930297708628),(1088,544992186539229222),(1089,77378373745326614956466321),(1101,66524480446484),(1103,828761848245551251),(1105,8449437547607555735699),(1106,9335065929974743187652),(1107,66524816064572),(1108,1139547611097522360),(1109,1396172513696170031),(1110,1139548160517439581),(1111,1139516821281816738),(1112,1080990366486618164),(1113,544997681681383441),(1115,7859141737249454235781),(1117,1116972980930379896),(1119,77380144799411771899838671),(1125,1139514621721690274),(1133,5192923322692747408753946417971360),(1140,77378373727310567179542673),(1146,477902286077402023408285507729),(1151,1121523315976626344),(1156,70124818818631641123307665),(1158,981897982156111924),(1160,138553096519884),(1164,2892057),(1165,210013029818430),(1166,3416421),(1167,34156213174254881670037540),(1168,1387155418836803634),(1169,169330495422517),(1170,3383607),(1171,1117010919383736440),(1172,4169401060404111065105),(1173,6287809450645927053861654672744452),(1174,1720442135448969278),(1175,138553566380241),(1176,3383679),(1177,15101255887),(1178,972894631594729605),(1179,169337474687026),(1180,74357498236005668642685062),(1181,126456656355462),(1182,194071185047614),(1183,1035947774888738918),(1184,9187586561773535666345),(1185,1157564209166024768),(1186,141303955062848),(1187,1153060609405583580),(1188,138549270413376),(1189,981897982156013608),(1190,1612349146651205702),(1191,977380083239649332),(1192,3137913),(1193,3137657),(1194,2629753),(1195,2891897),(1196,1116981226327769152),(1197,2531613),(1198,27807249431213007026946060),(1199,1612345298024800335),(1200,9445854489604351598761),(1201,12950091770787864870978),(1202,9335065917328211648672),(1203,9445854497302006735029),(1204,1153058408301527209),(1205,3416405),(1206,14905446628856040955950),(1207,1139543212245663940),(1208,1062975421309026473),(1209,9076843046387410722982),(1210,436895897663053884),(1211,1008905279020638229),(1212,9335137994715808047252),(1213,127008090284242),(1214,101167217795220),(1215,3449173),(1216,27808430166961558508437516),(1217,1153058410315186391),(1218,12080816263),(1219,53332018856004),(1220,1013428677710069965),(1221,3407993),(1222,1603338098971279396),(1223,2793593),(1224,140754200363223),(1225,122060287959175),(1226,210014908956737),(1227,3137857),(1228,66524816064560),(1229,495447640419844144),(1230,35738154844198),(1231,1153058409979486392),(1232,1112492474403037332),(1233,9445818463006959730857),(1234,66524010545172),(1235,66524010323973),(1236,8120705072),(1237,12544204851622588293140),(1238,77380587593332631719485585),(1239,169328347742228),(1240,871594420434165997898608394260),(1241,8892303529912321777800),(1242,9445818464106471358633),(1243,1531279404817883141),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,262470492037476332793191841836),(1247,1153058408905760952),(1248,959370087072440467),(1249,175933739245628),(1250,1121531561642492073),(1251,968383332164452484),(1252,9445872513898734166197),(1253,3088693),(1254,66528037314607),(1255,1153058410315260120),(1256,1720437186975481918),(1257,3416373),(1258,9445872508950931939516),(1259,2793781),(1260,1108004270019068039),(1261,1044953873959755785),(1262,9445854497302006636713),(1263,72846340790327503502999688),(1264,77380587593330981445533858),(1265,1535760461839237140),(1266,118211795779732),(1267,3383655),(1268,210013231210558),(1269,77380587593335931865440464),(1270,210013029646387),(1271,9335052421375286984858),(1272,77380587521269540660576461),(1273,15384967400829514850324),(1274,65894242622850078675615876),(1275,1860048775424024646),(1276,8892199939422498898056),(1277,8120705084),(1278,35738154868756),(1279,1157562007793672245),(1280,170428664791078),(1281,141303956029633),(1282,35737483739174),(1283,2531625),(1284,14942340134597927993410),(1285,70126110225840185393381574),(1286,1044961022799683748),(1287,9076816018191838306482),(1288,1387154318989631508),(1289,74356907868094277270282302),(1290,3137847),(1291,3911115110478942584836),(1292,1117015317564457080),(1293,1603411770545578082),(1294,1139548706112372898),(1295,169328817643556),(1296,32040223973969267557703684),(1297,193520556744784),(1298,1139538264443338957),(1299,13209264933140576059430),(1300,170428463489062),(1301,1139547611097202752),(1302,549492487162134590),(1303,207264250576934),(1304,170428664815654),(1305,1531278304836354068),(1306,5132058759699407531524040141357188),(1307,1531277205324841013),(1308,9445602257235134111805),(1309,224855832674325),(1310,9335174032860353331369),(1311,1153058409375523029),(1312,76473745654672370307825840),(1313,1108009218291196117),(1314,1585329197751713809),(1315,1139547610426122409),(1316,1108009767241474203),(1317,26642759684),(1318,9445602263833815408807),(1319,1531274456545517588),(1320,13909259409475521249300),(1321,1441187618913329169),(1322,9445602263833211363488),(1323,175929444278313),(1324,1720442135448633391),(1325,1612420065151172646),(1326,1531305793096949828),(1327,169330495365156),(1328,14610298741271156064322),(1329,1783483730447679532),(1330,14610298737421724516418),(1331,76473450434699699634307231),(1332,4169459609949858037808),(1333,972894631594852373),(1334,71637415128356456358346950),(1335,228701170204689),(1336,229254349103186),(1337,68915560935102388437680260),(1338,1387155418031472676),(1339,633901773527709959893470904492),(1340,1044961022799618212),(1341,8412562077158187901096),(1342,227055459901478),(1343,1121528812863496376),(1344,9150589481488032718968),(1345,9335097462319832473764),(1346,193520556818517),(1347,141303419248704),(1348,414377899525832712),(1349,1031443076219043987),(1350,9445746397715736682656),(1351,186923486978116),(1352,170429872873510),(1353,1531277205324840980),(1354,16913326279),(1355,216195324518236168),(1356,30528992813381748808515604),(1357,117657408184329),(1358,66526762221606),(1359,1603340847750209572),(1360,75264081708555524902273188),(1361,1657386792527462447),(1362,9445746394416597434527),(1363,9445872477612233072813),(1364,1720442135448969310),(1365,9335065932723455115348),(1366,5192923331761462132468469508546741),(1367,1121523316177813670),(1368,1121520016703365304),(1369,132506520756388),(1370,106115557138606),(1371,1612350795918393382),(1372,97314899763262),(1373,1121531562515169464),(1374,76473118411300978417803400),(1375,131957435981998),(1376,9445818456959444811989),(1377,1121523315305283753),(1378,1657386792527913008),(1379,1612356294147891270),(1380,9445872500154570481824),(1381,9335183037310225391812),(1382,9335137994716412027049),(1383,77379554463065167451390111),(1384,1121523316177961144),(1385,1585320400853245969),(1386,93098061459272188368846852),(1387,1139543211977121997),(1388,9445872513900143747260),(1389,1121531562246471849),(1390,9076843046387410083975),(1391,1022420481855627428),(1392,1022418282630906004),(1393,1585320401255948368),(1394,1531277205727518788),(1395,1013430327178879174),(1396,118761684983879),(1397,1612349146651205670),(1398,972895730904850567),(1399,8560329700476370092167),(1400,1657386790648406055),(1401,1080943079768596521),(1402,72241878047170970334658756),(1403,77380144655278989489987729),(1404,74357793388417197140197542),(1405,14228299911),(1406,609139043437913678975786860679),(1407,1153058408905506985),(1408,102770058275970783923052564),(1409,8120664117),(1410,8855301925678172479529),(1411,136905372737720),(1412,1130533264211607716),(1413,77380587570812985120686244),(1414,9445872513900143747292),(1415,4132561606655657517102),(1416,53332018757640),(1417,633901773785977887723682726069),(1418,1108003719927611487),(1419,66528037314601),(1420,4169459609949857775633),(1421,1612350795918647366),(1422,1612349146651181097),(1423,1612350795918647337),(1424,1026929028479910053),(1425,127008492937429),(1426,20670021685),(1427,463922443028152367),(1428,1333091880732508177),(1429,123314603042287727034376258),(1430,170432557203494),(1431,8892375604549394137252),(1432,13577312605488041033805),(1433,1130538760897487046),(1434,77380144830940816776732848),(1435,46184589205525),(1436,18790817797),(1437,1612349146651205673),(1438,118761685827679),(1439,1121528813937500375),(1440,1121517267924459668),(1441,8560329703775375245478),(1442,1441214007528095785),(1443,202317723689008),(1444,1720437186371412047),(1445,3023129),(1446,968371786755506323),(1447,74357830281905344559308966),(1448,103911969529918),(1449,1121531561575596230),(1450,8228216242957416915008),(1451,981897982156210240),(1452,15089914069593136472110),(1453,15385071001762416369684),(1454,103366442377268),(1455,9076798001594171539654),(1456,9335174032858675683512),(1457,66526963810389),(1458,53332421550142),(1459,5132046384833039917103665514881186),(1460,70125667467944821708365989),(1461,9298118379386046660742),(1462,1531345375045763092),(1463,990912328840544404),(1464,1153058409979633848),(1465,1531305792627163204),(1466,23623114843),(1467,193520556793941),(1468,1085497268072390820),(1469,3579091739247865479188),(1470,6936804533563708219540),(1471,77380587498728999716487330),(1472,123323420617485105863729218),(1473,1585329197751640141),(1474,1612345298024710185),(1475,115461677146726358398419006),(1476,1153058409174278328),(1477,202317723689040),(1478,7464206541841843005539712053641282),(1479,32039854985043497655459884),(1480,7969930302377627287687),(1481,8302034719708084838542),(1482,9445854497302611009720),(1483,12544168821175965876229),(1484,1108004270019092678),(1485,1121526065091354820),(1486,1080983771162443888),(1487,33853944744784538091667500),(1488,8276134276315008738097187422486576),(1489,7969961822622183071836),(1490,118211795656837),(1491,9076770979996205965471),(1492,210027525054511),(1493,9335137994716478775460),(1494,277330607695589446404865884176),(1495,7859128219301800099880),(1496,1387155418501308469),(1497,8560262141533486194824),(1498,70126110225840184721735812),(1500,1040453574210543826),(1501,6247608626919592062976466960687140),(1502,70124486727690471911596168),(1503,1657421977235603564),(1504,74357498236005667501834374),(1505,9335174030110970544343),(1506,153937332477957),(1507,9335174030109896540329),(1508,544994935452770340),(1509,841831266974935055394060533764),(1510,1121527164602982497),(1511,8120336392),(1512,3763433053903607095300),(1513,76473745681695617137934504),(1514,13577312605488510509093),(1515,136904567349432),(1516,9445872508950931792053),(1517,3136239260595290284082),(1518,9335174025162362724533),(1519,1031448024491663570),(1520,9445872506202488479932),(1521,1139547610023395497),(1522,197370525368382),(1523,1603340847884836900),(1524,67078330368062),(1525,1139534415481462938),(1526,1121528813467713696),(1527,9445818456959444770976),(1528,1531276106215890964),(1529,1026938374059368485),(1530,8892402627796626940069),(1531,132506654990502),(1532,1008926177124515936),(1533,77380587593332633129058480),(1534,197366699671590),(1535,77380587570810235804811452),(1536,11363649242107862130708),(1537,169328817643540),(1538,1080994217999245484),(1539,1950091627557322772),(1540,990910679573217413),(1541,9194905620),(1542,1720442132025958439),(1543,792315781208162599688567537729),(1544,3579051201351983210546),(1545,8560302678328850546824),(1546,9335137996365948010660),(1547,153934379515921),(1548,9445818456959444811991),(1549,1139536611148849264),(1550,125908511531156),(1551,586853704731351957705168593062),(1552,9335165016312028504233),(1553,8117540287063663362181),(1554,77380144857964063808102545),(1555,1121526064957112484),(1556,9335065932723052249140),(1557,1657386792527601711),(1558,70126184012817578937352326),(1559,544994935318528068),(1560,12684566593),(1561,1112516666678870180),(1562,1044961021927252132),(1563,126455716831366),(1564,9335097462319832539309),(1565,186922681524277),(1566,196819494133801),(1567,139102651064525),(1568,70126183868677649702387846),(1569,1031443076219551892),(1570,7748182559213894889247706624573484),(1571,1657421977235603536),(1572,76473450484245892672528553),(1573,1031448024491663508),(1574,9076870067985174962342),(1575,9187586560124268249257),(1576,1112492474403037317),(1577,1396172513494868009),(1578,1585329197751697425),(1579,1153058410315161784),(1580,9445818463007429730480),(1581,66526963736656),(1582,66526158225461),(1583,1044949475913162761),(1584,1044936280432255139),(1585,1441214007528112145),(1586,7637744768021773295752),(1587,6862963503626974273679),(1588,9335169517714511872120),(1589,8560118009301034107025),(1590,77380587593326033643094178),(1591,140754200355041),(1592,3800484189479333339156),(1593,5192923324204937818043846470402088),(1594,1013402285940146216),(1595,9445818460806728515759),(1596,9445872508951536099516),(1597,810742502202318989),(1598,851279296895164548),(1599,77380144826431169566670981),(1600,633901773380099976308758978748),(1601,1044961022799421573),(1602,15939599230480971186214),(1603,216195324518236177),(1604,1026919682362613909),(1605,633901773564567400001813487778),(1606,1052373858783932616013489971204),(1607,77380144848956864553672879),(1608,7637672709877039988872),(1609,9445746396616225054879),(1610,1585320401457242129),(1611,1860047126156329001),(1612,77380587633869427754893521),(1613,13577312605485356417069),(1614,123709689569413),(1615,11363433067675876753413),(1616,8892407117650882560162),(1617,9187509991782569017477),(1618,115465624150921100168511526),(1619,115465624150921100168511529),(1620,1139547611097522392),(1621,210014103650369),(1622,76471347307691621823561876),(1623,54981017772036),(1624,124809201172684),(1625,1153060608063275196),(1626,77380587588826833874542796),(1627,1153060608667255003),(1628,9335047913926496157736),(1629,8117540287062857785477),(1630,77380144655278989490118816),(1631,8301967182756507279505),(1632,127008962683044),(1633,1153058408100200617),(1634,9335169515514951745656),(1635,14906410425567597305916),(1636,851282595832701090),(1637,1819512527936528430),(1638,1819512527668027438),(1639,13135342843908778795013),(1640,140754200355029),(1642,6235747181872878248007),(1643,62870046294216368882516103),(1644,107602810147447198309589033),(1645,1387164214124494853),(1646,990912329042010308),(1647,1139531116745236676),(1648,1860048775423967273),(1649,1139510222869782592),(1650,8120606728),(1651,42539859952037641271460856831965405345),(1652,9445746397716005191887),(1653,9445746397716005167311),(1654,1819630178432196649),(1655,1080956829100482672),(1656,193521630584909),(1657,14906410425567597305902),(1658,7140200496266596183360915615793217),(1659,1603340847749865477),(1660,65894242622850079749456006),(1661,3911007016940053315605),(1662,1044953874766004359),(1663,1860109249234657321),(1664,13577312604388663336997),(1665,13577312604388663500845),(1666,1157564208629350464),(1667,9187446923794458615849),(1668,9076811516241478590662),(1669,9187586565073077551302),(1670,8892375605099149762725),(1671,8620608459376649271554172371935270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2685575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c3ed84010f3d 0x193c14882af17d6 0x3b407782a70c66 0xa9e24e84e309ce) (w 0x193a067c199019d 0xa9c3fe41998c66 0x4244d287f2855f 0xd1c1a78c990a22)) (q (w 0x113422580a90be2 0x100427380f31392 0xabc20b84e30806 0xabe24e82a70c66) (w 0x193c64c82e71711 0x202c20184010b8a 0x127427184e70c66 0x3ca157c2af054e))) (q (q (w 0x100c43c8b8905ce 0x18cc24e8c990c9e 0x2c0c43643478802 0x139c1a380f31392) (w 0xabc2018693054e 0x1274327829109c6 0x13c5e740f38c66 0xabe42a87db054f)) (q (w 0xd1e08281070c05 0x3ca067c015019d 0x19c41a7c4b908b6 0x1a4e15586528b8b) (w 0x2a4157479f8b0e 0x21e61e88c22855f 0x31ea448c3350891 0xee43298b0b0556)))) (q (q (q (w 0x19c41fb831f0b16 0x2c2e25e8ce89607 0x224625e845b1121 0x2a32581c4a51605) (w 0x1382546c45b097a 0x2e7449f83090f0e 0x116c0098017001a 0x30cc2fe8448927f)) (q (w 0x12e40794bb78a22 0x2fae25f844a81e7 0x25ea611c45b0ff2 0x12fc3fc4c7b88b6) (w 0x3cc3c38c2299a7 0x4a674c67108b6 0x116c0798ce91266 0x24cc1c94ce98ce2))) (q (q (w 0x19c422d80f319d2 0x113c2fc881699d3 0x202c30389bf0aae 0x2b2407784a51606) (w 0x202a40bc45b0ce2 0x2b2407788170aba 0x205e19e845b0ce2 0x205a4dfc5ef1665)) (q (w 0x116c19e89bf0862 0x26fc3254817894a 0x205c1c887fa9667 0x162c5368ac901de) (w 0xec41b18049187e 0x116c33884a51666 0x3bc3fc833d07ee 0x116c3388ce91592))))) (q (q (q (q (w 0x3cc00b800d102f 0x24cc599c45b0ce2 0x12d42ce866299d3 0x30c011842e9a23) (w 0x25ac3b486b9015a 0x155428a4d138ebe 0x2d1c4834d158646 0x345e4db8bca968f)) (q (w 0x5ca68cc67f0ca5 0xce09385110066 0x32631a82a30191 0x2e1e2f785f9170d) (w 0xc12241c48301a9 0x30c21784290046 0x34764a98ba89a37 0x347e2fa86010891))) (q (q (w 0x3486185830d0891 0x15f637387890af9 0x14423c4c3e31661 0x15644ef4b318a72) (w 0x348e000885493bf 0x41c2984d2590de 0x20a4304833b0206 0xea62a583a89a4f)) (q (w 0x3182694c5991051 0x1c9c5314c618452 0xef40d08d2b8666 0x2de2696cbe7158a) (w 0x258c25b4d2f8afe 0xc7c2c5851292c7 0x144a698c1070202 0x34ce08381010afe)))) (q (q (q (w 0x34d626184c50725 0x41c080854d1419 0x20541548b5c9a6f 0x41c0808a7896bb) (w 0x22ea2c9c50f0b26 0x6342c94a798c1a 0x1fe22c9c1070202 0x4400580151a6a)) (q (w 0x115c61f83350896 0x4400a800b0f1e 0x2ad444d87a49a6b 0x164433f86510522) (w 0x35c13b88510146 0x34d41c9849f0c66 0x64c0c685b7187e 0x2c45d878f099a))) (q (q (w 0x346a33fc011002a 0x33c454284d9077e 0x1ae441d80a9092a 0x1d943d5896b0f6a) (w 0xcca428c60d0f66 0xccc28d47918f22 0x19fc4288824956b 0x4400a800b1176)) (q (w 0x1c8639083188cff 0x164a33fc67f1091 0x33dc06145938aa2 0x1bdc37c87730d6e) (w 0x21460558117049e 0x1ac45e287451021 0x209418889f30e1a 0x20c42a88a0d0a22)))))) (q (q (q (q (q (w 0x41c081810110a2 0x5ec0d647458156 0x25ac1dd87990ebe 0x105c21583930e9e) (w 0x165c1a38b650816 0x1e6c310863b0576 0x1e3c693845f0c0e 0x143c28888250622)) (q (w 0x20c42a88d31141a 0x404008800b002a 0x212441d881f020e 0x8dc31841ad8cfe) (w 0x2ac67b87750d36 0x247454f8630868f 0x30a31dc11713a6 0xd1e31d86b1068e))) (q (q (w 0x1d141498299035a 0x4400580150ed6 0xd1a0d6c0ab0cfe 0x181c31043478156) (w 0x1d164c8878e8c77 0x19ac1a388310aa2 0x440058015035a 0x23a0d6c67f1092)) (q (w 0xaec09c804d0406 0x9b413587570ed6 0x1e3c6938bd70f36 0x4400580150aa2) (w 0x23e0d688150cfe 0x181c408855d1281 0x543c7800108be 0x23c1a3c0110016)))) (q (q (q (w 0x23e33f81ad102a 0x6b6122826b16b9 0x1dd60838101184d 0x19fc0478573068e) (w 0x20d66938834868f 0x1dcc35b8ccf09e2 0x8dc31886f70df2 0x20a2428c55d0156)) (q (w 0x4e441a49418fee 0x18c437b86db02b2 0x13408b80ab046e 0x18c45038158906b) (w 0x15143cd82370272 0x21443ab804d106a 0x2ac3ba8759022e 0x23c2b983470f4a))) (q (q (w 0x19fc008800b002a 0x1bc464686f6811f 0x8dc32b4347846e 0x1dd62a28d268caf) (w 0x20d608883470cad 0x2146335826f1281 0x4400580150e89 0x20d441887458aa2)) (q (w 0x1dd43cd88510eae 0x540d6866b0f4a 0x21240d6c0110016 0x62418c08f0cfe) (w 0x7b4103817300ba 0x404008800b002a 0x80c408855d0206 0x29840cf48358cfe))))) (q (q (q (q (w 0x19fe3ba867e90a3 0x207c4f485971741 0x24c43cc868f1076 0xaec16a870b0e22) (w 0x1e6c41a808f103e 0x54418876b0cfe 0x1d12047c0110016 0x2bfa2c9c5930cd6)) (q (w 0x56233fc67704de 0x21240d6804d108e 0x349c0d6c79b0272 0x1d5c13587a50222) (w 0x2c047882d0cfe 0x6b23bac0150022 0x1e9408887750a8a 0x44005875704d6))) (q (q (w 0x23c416867f002a 0x6b46948848835b 0x543ac808f105a 0x2b3a0d6c0110016) (w 0x164c0d6477581de 0x16dc57c41ad8b6e 0x18140c981070206 0x207e1d584e68b27)) (q (w 0x21aa2c9c5450b25 0x16dc00a800b0172 0x118c42486690e8a 0x882418c08f105a) (w 0x20d62518be114ee 0x21ac41a82551061 0x6342db84630e8a 0x20b442486691a52)))) (q (q (q (w 0xa6c5ed4463811e 0x6b43b582bb046e 0x443d28463104a 0x203a3a2c0150016) (w 0x99c3f785e9097e 0xb3c385892513ce 0x80c05d825f0522 0x9b43ab82bb0272)) (q (w 0x118c3c7845d0e8a 0x164c3cd88491a52 0x41400a81ad0ed6 0x20b408080110016) (w 0xc8c41a41ad811e 0x97c05d845505d6 0x2c0828015031a 0x20b42db8c310202))) (q (q (w 0x6b445d878f011e 0xb3e00580150022 0x20b416788171031 0x54005878f011e) (w 0x9dc3c742cf8022 0x128c00880150016 0x2e1a231c08f105a 0x24c460286510576)) (q (w 0xbac231860f0f52 0x97c05d84550946 0x404082818d0b6e 0x1dac0d688bb0f1e) (w 0x23c41682cf0ce2 0x30c400580150022 0x20b416786710ed6 0x440d688bb011e))))))) (q (q (q (q (q (q (w 0x416424800b002a 0x23c41688171091 0x4400a800b0f1e 0x1e94364876a811f) (w 0x2c0d688bb020a 0x23e0478011002a 0x1e6a082c40305c5 0x114a0c6c1350a6a)) (q (w 0x23c0d6c30d0616 0x118e02e8366859f 0x6322c9c45f1a41 0x266c53e89d10b2a) (w 0x24c4047830b061e 0x63615d82d50e16 0x634364c4b10b25 0x1d16303808f0406))) (q (q (w 0x1dae303808f0d91 0x6422f855d08c5 0x1d5c3b5818d040e 0xc2c18486070e8a) (w 0x2fe20c6ca79011e 0x12c425f86630a4e 0x1ca41e1833288c7 0x1c8c2f086e50a36)) (q (w 0x1e6c2cb89d1125a 0x1fe423184530c12 0x1d9416a81ff03ee 0x1ecc38a89e71262) (w 0xaec0c687b50f52 0xe24185838f0e8e 0x636047830d0706 0x109a231c95313a1)))) (q (q (q (w 0x149e1d08ab50bce 0x6943728b8f0e52 0xb0415f85c10b8e 0x2a468d47298b2e) (w 0x1d1c39483e30e8b 0x25ac3da86b905fe 0x1e643d489e70f56 0x12cc3cd86150f62)) (q (w 0x182422b8767096a 0x26f2394c6071176 0x124c2e085c7034a 0x115c3b38729099e) (w 0xbfc3a384b3096a 0x1e642cb82c1057e 0x18243cd86150f62 0x2fe2394c6071176))) (q (q (w 0xe3c1c4872908b6 0x112a394c08f0706 0x1ca4258808f0616 0x1d6435a86968e53) (w 0xbfc187857312e2 0x1dae3ab808f0612 0x17041de83e30f21 0x205c28d8bf90ed6)) (q (w 0x178431687650f32 0x2aa43d987b10eda 0x1d1c498860f19c2 0xafc0c68b5705fe) (w 0x165c30388bb0582 0xe3c39486090f36 0x279c04783830712 0x181c45d86150f52))))) (q (q (q (q (w 0x14ac0f185b28e53 0xc3c47f452b8a62 0x1ca42a4852a8f23 0xc3c047830b0712) (w 0x57c3ab47ef8b6e 0x14ec3ac88bb0fde 0xc2c1c487290a56 0x57e2db830f011e)) (q (w 0x14ac0af85470f21 0xe2418787290616 0x1d5a0afc5b7011e 0x57c3d280010a92) (w 0xc3c185852b0a76 0x23c1c487290b6e 0x57c63d8bf882bf 0xe0c1c78389061a))) (q (q (w 0x9ac558415f811e 0x1fbe1858c228f23 0x6945c7480f811e 0x171c23583a5096a) (w 0x1e6462a8a450b82 0x18543d987b10eca 0x2082235c3e90b2e 0x23a400c846b0fee)) (q (w 0xbfc3a382690ff2 0x57c3cd818d16ae 0xe0c1c4880f17f2 0x1fda416c08f071e) (w 0xe240c68b5704d6 0x20c6047838f0706 0x1ea441accff08a5 0xc2c41888bb0c2a)))) (q (q (q (w 0x1d5c0478729061a 0x20b60af879b105a 0x1ea44988b151551 0x1ca4186830b0c2a) (w 0x18ac047815f0f36 0x20c45a988209063 0xc34185830f0c06 0xe3c1c183890e52)) (q (w 0x19ac3b64831811e 0xe0c1c4818d16ae 0x20ee416808f071e 0x23d413488350ead) (w 0xaa430a80190f52 0x20ec45d867b08d6 0x20b43fc8831047a 0xc2c17f87470b6e))) (q (q (w 0xacc0c68b57061a 0x2fe40af879b0e52 0xe3c1c18389101e 0x1c9c55a446b811e) (w 0x6b23fcca650cf7 0x1582416c08f0e52 0x183c3d4882d0962 0x1d5a416c15f0f36)) (q (w 0x19342c8862319c2 0x180c121818f0546 0x1db43358aa90c56 0xc3418785b70962) (w 0x1e6c394818d16ae 0x20b4410846b02be 0x23c1c1838f0712 0x208439485931262)))))) (q (q (q (q (q (w 0xe0c1c78389105a 0x117c4e2418f811e 0x1ca40c68b5704de 0xe3c1c4882d1042) (w 0x3212311c08f0706 0x20c638187070efa 0x13ec22c8a750ecd 0x8dc17f8747089e)) (q (w 0x164c2588830906b 0x188c3ab8139106a 0xc2c15f818f0de2 0x57c3cd8729061a) (w 0x20b4410846b0f4a 0x23c1c1838f0712 0x63e3c6876682bf 0xc2c235c45d089d))) (q (q (w 0x164e303808f061a 0x181c186830b089d 0x11640c74623811e 0x164c5fc815f0c46) (w 0x23c1c783830712 0x63e04786070d92 0x6345ab82a90ed9 0x23c1c1838f0712)) (q (w 0x1e6c30482ce8b27 0x198432f84b10b2e 0x1a5c5f3462382be 0x30840b187590212) (w 0x4ec09c875704d2 0xb3c30482670f36 0x6345ab82ff0962 0x27a4688876d0b26)))) (q (q (q (w 0x1c1c31785e502be 0x18443d5891d0f6a 0xe0c4078bf90c46 0x22ec047838f0712) (w 0x4d451742cf831e 0x1e6c2ca86090a6a 0x184416789d10cc6 0x22ec0af830b061e)) (q (w 0x112a167c08f031e 0x12c4185859388ae 0x18543d4893113a2 0x57c304879b011e) (w 0x34b2311c18f1176 0x1d1c05785bd0ed6 0x1d943d5891d05fe 0x1c8c3d887990f66))) (q (q (w 0x166c629862d0bc6 0x1e944f385e10a36 0x1c1c32f85e5059e 0x18543d489310f6a) (w 0x57c304879b0b2e 0x188c3b3818f1176 0x13ae0d384ea8b7b 0x1db42de881717f1)) (q (w 0xe3c1c4818d16ae 0x6b42dec08f0706 0x13ac12541ad811e 0x18bc214859f14ea) (w 0x198448d866313da 0x1d1c05781ad0962 0x25ac3da869b05fe 0x344416787a50f56))))) (q (q (q (q (w 0xe244078bf913d2 0x57c047838f0706 0x22ec30787a91262 0x4d451441ad831e) (w 0x1e943cd85950a6a 0x24c416789d10cc6 0x18543da87a90e0e 0x16f4185830f0962)) (q (w 0x23c0af818f1176 0x16f40d6876716be 0x57e047830d0616 0x217a0d6c5451781) (w 0x91405c42cf8aa2 0x16f6302852a89d7 0x10ea0d6c6050359 0x57c0c0462388ca))) (q (q (w 0x23c1c18389071e 0x198603182d482bf 0x70e27881c30841 0x282a210c05519ad) (w 0x16a2364c545066e 0x6ec07d45a98682 0x4c20d7c18b035e 0x4c2285c03d0a16)) (q (w 0x1ca621d8c090646 0x142c2a88c890885 0x1d5e01e8cba8a17 0x142c3b5c32308a1) (w 0x4c63ab81310e52 0x310a285c6751729 0x80c0ab47298ed6 0x1dae26182868eaf)))) (q (q (q (w 0x89c17d81b71079 0xd320dbc0eb1106 0x2cf44d847a58aba 0xf4c1ea844a901f) (w 0x20b62788a989043 0x1022147c637051d 0x4444164409882a 0x10a418882d08c6f)) (q (w 0x12e414342d18856 0x10bc1d18d1a905b 0x20d627a8b309063 0x1442270c33b09c1) (w 0xc8c2a88c430bfa 0x2d421e483b88ca 0xe8c1c3485f882a 0x117c2ab8bc29283))) (q (q (w 0x94611b825092a7 0x162462c49918576 0x26c639b894c8b13 0x3204ec5510139) (w 0x14aa3c3c787066a 0x181c5e684f51042 0x1b224e2c33b08be 0x342c2958381079e)) (q (w 0x27b6226886e8d93 0x11e41e683ab1219 0x27ce5f28b3a879b 0x1cca503c1e70339) (w 0x22c4653473384e2 0x279c498873310ea 0xb2c15d82d50e16 0x254c43d8203029a)))))))) (q (q (q (q (q (q (q (w 0x2aa2399c87f10de 0x1c9c3708a610c5a 0x34440624a778e4a 0xb4c1778b830e46) (w 0x24743b287c505aa 0x1de43bf877d0e2a 0x2d942788b1b0f02 0x2e0c6888c0e818b)) (q (w 0x1df438a87650f8a 0x21dc43487810efe 0x27b23bfc2bb16ca 0x28943c384c3082e) (w 0x314439851b09de 0x21dc43488150662 0x10640c740c590de 0x1f44019844f008e))) (q (q (w 0x1c5416a8c6303da 0x13bc09a865f0f92 0x181c28d85210bc2 0x285450040338576) (w 0x17a42f085190cbe 0x1ad43fc418f8576 0x19ec53145199706 0x1c8c68881ff0cf7)) (q (w 0x1d7438a893105aa 0x2d942cd85190ed2 0xcc43947c58576 0x3143e284f1031e) (w 0x21a443a88b10efe 0x1fcc4a9887b10ee 0x212c15d845f0aba 0x21fc43786070e66)))) (q (q (q (w 0x1b242fe844e8067 0x1574019833b138a 0x117c30387331096 0x21fc20f886f12a6) (w 0x4e459689f28067 0x31659d87810e0e 0x1bec0f985770f2d 0xafc09c84f11496)) (q (w 0x247408980c50582 0x22c42788b3b0ef2 0x1514425887310ea 0x2d84310826f0aa2) (w 0x21a401988670cd6 0x21ec22f860710ee 0xce43f886f12a6 0x157413884bb10fd))) (q (q (w 0x21c433481e50c42 0x21bc303845f0066 0x1e1c227403390fe 0x104461f84230986) (w 0x12ee333869c831f 0x1fca190c6690641 0x21fc40a8607031e 0x182c019894f10da)) (q (w 0x9bc5b0403390de 0x1cce205874a831f 0x1d2e383877b144d 0x281a3bfc0ed159d) (w 0xa142ef85dd037e 0x175410b85b4837f 0x1fe6585890c8f8b 0xa9a4a7c0ef0fe5))))) (q (q (q (q (w 0x6845f349c58152 0x21d20d0c577158a 0x27b6198833b1636 0x25a24f9c09f1491) (w 0x8145944a0788be 0x1f163e285de942b 0x273e3038675139d 0x197c3e4874b0f85)) (q (w 0x289e019887c8e97 0x2cd2524ca771569 0x22bc6454a7987f2 0x12043014217842e) (w 0x16a204cc099089a 0x16043d044818c12 0x122c1ed84ae8b53 0x21c426f844a94fb))) (q (q (w 0x21bc1e583cd14fa 0x30a42578870879b 0x21fc24583db079a 0x17f416743cd944e) (w 0xb3e2328c430646 0x165c4f389310321 0x1ae443b87448323 0x289e3d5896b0f6a)) (q (w 0x212c200855b1825 0xc4424387d1182e 0x30c2178c290092 0x289c35c896b0776) (w 0x12fc05487b50f56 0x22ac665448790de 0xc5406f868d100e 0x10bc41885eb0622)))) (q (q (q (w 0x25ac1b68d170852 0x121c38386b90d8a 0x21a430987b50f56 0x16dc019887d10ee) (w 0x3bc5f743158152 0x12fc336831510ce 0x22bc4f0431590de 0x12d468b44878cde)) (q (w 0x20c624a8807950a 0x22ae26184c51219 0x21bc43886c3069d 0xcc4d4887c869f) (w 0x85e337821694fb 0x21bc13b80d90659 0x219c0f68a7c953f 0x21c253ec815042e))) (q (q (w 0x21b453e856b16c6 0x2ac6019887d153e 0x288257fc5e308dd 0x10a41cb8b298052) (w 0x17642ca8aff084e 0x12d443b83db099e 0x24c43d5896b1446 0x1ecc3b28b770f52)) (q (w 0x2ac4019887d0c2a 0x21c42a6857f09f2 0x2a7c4368a7d0ad6 0x24341e68cb69447) (w 0x121c53c85df18ee 0x29f451188670cde 0x121e40a857f0a9a 0x19c4511cc5b10e1)))))) (q (q (q (q (q (w 0xcc43e86330c96 0x29e61e683db10ce 0x1ec43cc88b11719 0x12bc3068493091a) (w 0xf3c1f6874d10e2 0x13e4434890d0776 0x21b41ed848710f6 0x21f443783cd04ee)) (q (w 0xfdc511448d8066 0x21b41ed8a79091a 0x21f443783cd04ee 0x1d344584a238066) (w 0x12bc43e4a798b2a 0x9dc43684950066 0x17144384a7d90de 0x288c1d6848d14fa))) (q (q (w 0x219c43783db079a 0x3cc38487f8891b 0x1716437845b0ce2 0xfa45c18b771719) (w 0x29e443d84f910d2 0x114a3fcc86f090e 0x288e32885ef0bf2 0x163453ec83d01cd)) (q (w 0x3ac03c807b1446 0x1fcc43788151156 0x1e641dd87f90fa2 0x18343d987650f62) (w 0x21b443385c510e2 0xcc43e886f04ee 0x20544868787091a 0x4d4484407b90de)))) (q (q (q (w 0xa8c2cb851d00da 0x21d463e812105d2 0x13d428a80370ca2 0x1c241dc85f709de) (w 0x279c2c58a25063e 0x121c43d860d0f52 0x6f201bc03310fa 0x1fcc10a80eb00ee)) (q (w 0x1b64338815115e 0x27bc01680cd18cd 0x7b43f988ab01d6 0x15cc2c68a790b86) (w 0x1e6440a806d0ca2 0x121c43d860d0f62 0x21f4437841710ce 0x316a016c6330066))) (q (q (w 0x1ec01687d107d2 0x21b42e28871006e 0xcc43e886f04ee 0x1234433848710f6) (w 0xcc43e8233005b 0x2a4c5948426806f 0xcec27a852a80db 0x29e455a88750c12)) (q (w 0x1c941c5848710de 0x21a443b84690dc2 0x25ac4f3806d0bce 0x1eac3d483e307ba) (w 0x127c436860d006e 0x122c27c887708d2 0x21f4243887b005a 0x292443a40378066))))) (q (q (q (q (w 0x13bc27a89e71262 0x12a43068a250f52 0x133443b8869083e 0xcc43e886f14f2) (w 0x121c43d83dd07c6 0xc8c3c3836080db 0x12ba03dc457187e 0x1ec436848b00da)) (q (w 0xcc43e881510de 0x109c594842880db 0x123401b806c80f7 0x1dd43f9402d805a) (w 0x21c422d8671006f 0x219c437848d005a 0x24344a78a8c805b 0x116c3388b0301e6))) (q (q (w 0xb42aa886710de 0x1ea459e819a80db 0x21f443781390c1e 0x178428c40cd8066) (w 0x24c43b2865d16ee 0x334425419b93ce 0xb429d88750aaa 0x21bc19a848710f6)) (q (w 0x1ea40cd87b2819b 0x21dc434886d0c1a 0x9da0cdc03310fa 0x1ea0dec86f065a) (w 0x14645c685e7099e 0x1d943cc807b9706 0x1ecc3d8896b13ce 0x12d430687ab0f52)))) (q (q (q (w 0x6f4436819b0966 0x13e443b8869019a 0x21c4016853b10ea 0x121c53c887b00da) (w 0x336019887d10de 0x187428984ef1639 0x212c43a80eb012a 0x8142b987d10fe6)) (q (w 0x212c2e385c103da 0x1974259807a8337 0xf7453b8ab50bc2 0x1d943cc819b07c6) (w 0x1ec44b589e71262 0x18343d587a90f66 0xd6c1ab835f10da 0x21c453c80cd08ae))) (q (q (w 0x14ec2aa887500da 0x21dc4348867005a 0x13e4019887d10de 0x1972016c48710f6) (w 0x14642f0871f00f6 0x1cb4679406d96ee 0x14ec29583bb02f6 0x21d4304833b09ea)) (q (w 0x21dc4348b7700da 0x25ac3da871509f2 0x1ea449889e70f56 0x1d945c187b10f32) (w 0x21ec01686150f66 0x21c422b886d090e 0xcc43e886f08b6 0x1ee24a8a2680db))))))) (q (q (q (q (q (q (w 0x121c4378a7900d9 0x121c53c886e80db 0x5ee198851a819b 0x66e20585e70892) (w 0x13d429d81e30a61 0x16c42d986090676 0x85615d8190837b 0x112c198833b10ea)) (q (w 0x1ea44988cab0962 0xb403680cd0c1a 0x21f4437848710f6 0x112c437402d8066) (w 0x1d945c1807a80db 0x21c443687b3096a 0x1b422d84570c1a 0x12c4019887d10de))) (q (q (w 0x1ee39b89ec80db 0xb4439886f00da 0x21ba036c03310fa 0x21f4016887300f6) (w 0x2544331407b8066 0x1b4066c2bb0c1e 0x432036c03310fa 0x21b427e884b0626)) (q (w 0x172c1bf86970a92 0x4d42f0862d017e 0x21a451785a7132a 0x167c2ca887310ee) (w 0x1b4458833b0b3a 0x1eac48e82bb10de 0x16dc30787a91262 0x8ce019887d005a)))) (q (q (q (w 0x116c43884b319e9 0x167443b88690896 0x21bc03688b10676 0x1ecc3b287b50e2a) (w 0xcc43e85b70c1e 0x3262036c2330962 0x263c2944233879a 0x21bc208886d0816)) (q (w 0xda174c03310fa 0x21c422d86710466 0xb443785f905d2 0x8ce03688670b6e) (w 0x116c33883f7006d 0x219c4378ce910de 0x2ddc28c403780da 0xba65b1886c80db))) (q (q (w 0x21d455485e30a51 0x21bc225897b0962 0x1eac4b5807b0466 0x21c430787a91262) (w 0xd5e019887d006e 0x21d445884f100d9 0x279c2db887710d2 0x183c3d987650f52)) (q (w 0xb4439803710e2 0x30fc455844a86b7 0x1fcc03d835710da 0xd6c436407b90de) (w 0x21f4437807b08ae 0x115c17443578066 0xdc438807b0962 0x114c019887d10de))))) (q (q (q (q (w 0x21bc1ab86090466 0xde43783570676 0x100422d8c2909c5 0x21ec43788710d86) (w 0xec4f7407b806e 0xcd41f2807a8467 0x8cc3c3435790de 0x21b42088c3f0876)) (q (w 0x8ce437833d102a 0xd6e119841f0179 0xd7e43684950e89 0x1ec43b835b01ae) (w 0x21b21adc86f066a 0x21dc245832d0e8a 0xd6c22b835e865b 0x25ac3b28357065a))) (q (q (w 0x1ed43d587b30d72 0x12c403d88770c1e 0xcec43a85a1066a 0x26c4019887d10de) (w 0x21d4198802d10e6 0xcc43e886f0676 0x115c11980d6865b 0x2a1426a886d0916)) (q (w 0x1ec30687b30eca 0xcc43e886f066a 0x30fc17488708467 0xcb411988ab097e) (w 0x1f44019887d10de 0x4e442542338fe6 0x19bc11685dd0ab6 0x13c428f8233080a)))) (q (q (q (w 0x253401b887b0b2a 0x21cc30687a913ce 0xcec43a8331005a 0xba6019887d10de) (w 0xcb6202855b1849 0xcc430681651095 0x21f4437833b10ea 0xba617488670066)) (q (w 0x1742ec8a1b02e5 0x4d4174855b0456 0x279c4a6851f0b2a 0x18343d587a9123a) (w 0xcec43a84f10662 0x21cc019887d10de 0x21ec1198405005a 0x12fc3f94233806e))) (q (q (w 0x21bc438838100f6 0xdc18a887a80f7 0x21c4251886d0916 0x1ec4868b0b0fe6) (w 0x116c01b86c3069e 0x112a01bc86f10e2 0x2a14436407b8986 0x1ec4868c3f05d3)) (q (w 0x1d94119886f0fe6 0x21f401b860d0f66 0x115c174407b8066 0x1ecc3b2886f00f6) (w 0xcc43e80370c1a 0x35c60480b880f7 0x27bc43680cb08ae 0x105c258848b092a)))))) (q (q (q (q (q (w 0xdc03d87f310de 0x21b40548d168173 0x21dc05c8b3d08ae 0x18343d5896b10e6) (w 0xdc03d84b5005a 0xcc43e886f0466 0x2a424a8d168173 0x243461f886d05d3)) (q (w 0x25ac03d84b50172 0x21bc43b860d0f56 0xcc43e802d10e6 0x21dc174407b806e) (w 0x2e42c9886c8173 0x25ac1dd823310e6 0x1ec016860d0f56 0xdc019887d10de))) (q (q (w 0xb426287f2805b 0x1202016c07b10de 0xc1421340338a6e 0xb443f4037815a) (w 0x10ec01d8488805b 0x27ec0d182d480f7 0x2e60518bce815b 0x2cc119ca11146d)) (q (w 0x1d7c4b587690d36 0x1d2c2f0879685d3 0x16ca18ac2bb0b2e 0x6c40ed434f83ce) (w 0x269c37941b1850a 0xd5e053886e83b7 0x10ac214839f070d 0x23c697884086b7)))) (q (q (q (w 0x21021afc8490202 0x1e121cfc08f1a6e 0x23c42043b982be 0xf965798b04879b) (w 0x10fa194c3290a19 0xd92234c413130a 0x278463f8bf7066e 0x15ba0ecc1d90a82)) (q (w 0xd9607782a90ce2 0x143a240c58f0d25 0x404243c57f0a9a 0x41e0478841020e) (w 0x10aa01bc037085d 0x23c60d448d93c6 0x13f669983cc811f 0xf32289c4a31555))) (q (q (w 0x3b465f451998c2 0x15be23089888a53 0x277a2c7c45b1615 0x181468545a184de) (w 0x32616180c88b8b 0x272082c0ed0209 0x116c270409d88ca 0x176633789e089c3)) (q (w 0x31b2047c08f0231 0x158c2be41198cde 0x6de08081b68afb 0x6fa098c4650261) (w 0x19e415041b18362 0xa861c9893e837f 0x1b2230ec201190d 0xc7c2d446938c0a))))) (q (q (q (q (w 0x1b0e00683b88b53 0xcc242831f0541 0xa862db851709c2 0x1dd425f8c9d0695) (w 0x1442270c48508b6 0x1b8629d86c9864e 0x182427a853b12e5 0x15fc5848ad88de7)) (q (w 0x7c54c47098cde 0x287c0ac83470046 0x13c411b8139108e 0x19b45f0401f8222) (w 0xaec1ba846e868f 0x1c7e2a58b3e86eb 0x2b3a39bc26d1585 0x17023a2c4bf103e))) (q (q (w 0x89c63547858afa 0x1f462ab8b3e8f2f 0xaec128c29b04a1 0x219433f88970fe7) (w 0x1f5e3eb880c8ff3 0x2194470860715b5 0x9b43fc887e902b 0x74a3fcc865102a)) (q (w 0x15cc6874815840e 0x165c09c8203062a 0x3162cb80c4862b 0x53447f85fd0fad) (w 0xc5438147d78ff2 0x23ec2f285511402 0x4e42cb80c50e96 0xebc50540c58576)))) (q (q (q (w 0x1f5c470431586c2 0x3163fc80c5120a 0x31448a87d111c1 0x20b44978774818b) (w 0x119c470880d0c0e 0x13340628945112e 0x104c24d8bde818b 0x18242618452875f)) (q (w 0x115c47047d7882e 0x32e06580d08ff3 0x2342068c4150d22 0x1a346764691892a) (w 0x2ce4420c715103f 0x212e30a87b50d72 0x12c1058d1119e9 0x1a3405286eb179e))) (q (q (w 0x27a468e8ccb0d16 0x1c1c498876503a6 0x1ecc14a829d0e2a 0x18544fd87b50f52) (w 0x296001884b0576 0x30ba33dc2b10cf5 0x89410c484b89e2 0x89602d836a8433)) (q (w 0x4c631181311869 0x17f422880311419 0x27c3d3860288a3 0x19e40778838813f) (w 0xa6014831a8c07 0x59218dc1350de5 0x2a45b647718ee2 0x219e1c987868f4f))))))))) (q (q (q (q (q (q (q (q (w 0x197414f83c1171d 0x1a6c4988c031236 0x18441cb87b50f52 0x28dc21785e3081a) (w 0x1d9426887510166 0x8f414743c1892a 0x29ec111428f91ea 0x134611482a9042e)) (q (w 0x602434c66d13d5 0xeb61d683cb8796 0x174a10bc2170ad5 0x174e0f6822d1536) (w 0x21b61548ad90001 0x226c1abc24506ad 0x20a410b486f8522 0x1a6c1ab8c00842f))) (q (q (w 0x85c46a860f0f6a 0x1ff210bc23710aa 0x194c2c38357907a 0x21bc11482f91052) (w 0x45c5e54871842e 0x184c3d58a5112d6 0x21ce1dd80af11b2 0x21cc46a808f15b1)) (q (w 0x122c24e84a50302 0x85c43788c110e2 0x21ce16287fc90e3 0xbe443884a30232) (w 0x20a443782170452 0x21be2518838842f 0x21c641488730559 0x6041dd80a91795)))) (q (q (q (w 0x122c24e84a5136e 0xaa446c82f910e2 0x7640c042f99182 0x2f6446b849d094a) (w 0x100417c82230ba6 0x1ed43d586dd12d6 0xaa441488d50c1e 0x766437896510aa)) (q (w 0xbe624e84a50301 0x2daa2e9c2a90059 0x2e94470486f816a 0x2382438c23f0eda) (w 0x1fe421f48738822 0x21c412e803d10e6 0x3074470403d90de 0x21bc438803d14e6))) (q (q (w 0xf4279880c807b 0x1ae43b2880e90e3 0x1ecc19e84570646 0x405186150f6a) (w 0x460e880f91de 0xf4432887111de 0x14dc2c1403d91c2 0x3074000453789ea)) (q (w 0x160c407886e8b07 0x21bc60e480f91de 0x2d454540438086 0x39c07182e10906) (w 0x12fc22a844b0086 0x241409c88808087 0x290c22586090662 0x115425f804311f6))))) (q (q (q (q (w 0x219440688e1101e 0x3bc407403d807a 0x2384432803d101a 0x23bc68388e0807b) (w 0xf448b826b018a 0x19b44f8403d90ca 0x246c5a48b8e8087 0x120e5638aa881c7)) (q (w 0xaa433585091625 0x134417e450996c2 0x9ac33a88e10552 0x13461358a7f08be) (w 0x25f453f84650175 0x9ac26880150016 0x203e22f88dc89a3 0x142640785091229))) (q (q (w 0xb4268802d04d6 0x21c633b8c6e89a3 0x281a439c5510c41 0x13c5d6487584de) (w 0x6ac0ac813710ef 0x211c3ef80b104f6 0x8dc09c876f003e 0x218408889070596)) (q (w 0x21ec1ff890090f7 0x181c43988f710ea 0x245243dc80f11ba 0x21ee268887b0cd6) (w 0x27e42d081df1991 0xbf414281b106ba 0x8a428c896905f6 0x6c62ab867504de)))) (q (q (q (w 0xbf41ab82ab11c1 0x29fc22f867505f6 0xa1616187fc83bf 0xa1417b82a311c1) (w 0x117c33a81df0446 0x29fc22f882914fe 0x1ff404387da83bf 0x297c37c86b7182e)) (q (w 0x20a405785d917e6 0x12407087da810f 0x1adc0618c170ffa 0xb64457824b0df2) (w 0x20a4043829105ca 0x2bc4708855046e 0x23040d88557099a 0xe41d440e183be))) (q (q (w 0x155c1918c43141a 0x28e400f41df88ca 0x1f7c0588a2903da 0x215446b82370272) (w 0x17c42f981df11aa 0x9140708cd10d3a 0x134443d81b10cea 0x4dc13d887681c3)) (q (w 0x7c0ac8563034a 0x1dbc3ef88470162 0x6c609c82370222 0x2c611b80b118a5) (w 0x181c2ab86751305 0x2152070c87b01c2 0x1f120efc853147e 0x155c1c083b307d6)))))) (q (q (q (q (q (w 0x119c33a840109da 0xa1655287fc8447 0x13b423c82230302 0x2fb423386750802) (w 0x1f141d988668447 0x1c7c4388a3f062a 0x13b423c8223151a 0x19d4233840117da)) (q (w 0x273c46942238aae 0xaac22f88d28557 0x38643d80e10446 0x235c45482e7010d) (w 0x2bc42a88d518e2 0x235a043c9530aae 0x334446a89530ede 0x15cc0ef867512a6))) (q (q (w 0x1a7417385ef0c9a 0x19d404388c1133e 0x1ef2043c9530aae 0x41c5e985d905ce) (w 0x2382043c245010e 0x19d431081df88be 0x181c47042238aae 0x21e07080870446)) (q (w 0x1c02b81330b41 0x1254032895c8447 0x230446987db14c6 0x99c15f8a4b11b2) (w 0x29c12786f1124a 0x424099801b046e 0xcb42ee835d0b42 0x71452681e30522)))) (q (q (q (w 0x161c09a82230296 0x19fc2ab8245183e 0x21d452389690452 0x19613786751986) (w 0x177c07d835d0bad 0x15fc03241338452 0x23840018a470266 0x9bc4b488750aae)) (q (w 0x2382032c675010e 0x19d44b385ef10da 0x20a42fd88e0810f 0xe2c0f385b48447) (w 0x131c07a84a9065a 0x23841548bdd0b0a 0x21c42a81330446 0x267c53f8b0711a6))) (q (q (w 0x9ac5b885570fee 0x38433a8065005a 0x21e135850900cb 0x181c22f818f1229) (w 0xbc443940f591ba 0x4ce22f860717ae 0x151431382f107fd 0x24020c7c45f0c0e)) (q (w 0x4cc47b818f0362 0xb407a886111ba 0xb2c0708065010e 0x3860608158810f) (w 0x1b7434d84fb135e 0x3f43da82bf0e0e 0x75a07ac1390c26 0x73c2d1813b0396))))) (q (q (q (q (w 0x76c52541338582 0x184c3da86b9031f 0x69c14b8a630397 0x279c0998657164a) (w 0x1ea43d887070d36 0x22d448386130f6a 0x79e48082371226 0xa5c111c1db1255)) (q (w 0x1ed435c8707046e 0x75a155c1a70c22 0x168c09d81d79752 0x2e7216cc2c1039e) (w 0x116c0798a8d0cb6 0x79e04381e685cb 0xf3446e84e11011 0xbc4338891485e3))) (q (q (w 0x114c25883c085e3 0x172c4668a370816 0x241c46e86090676 0x1eac4b587b3116a) (w 0xbc447589130c22 0xb920f3c08703ce 0x237448a82a90ce2 0xd82172c1e7005a)) (q (w 0x3bc40442f18672 0x30fc48a42e585ca 0x264c26284c3173a 0xbde0168ba50772) (w 0x2d44e082a901a1 0x345a068c02d05ee 0x25ac4f387650d6a 0x184c3d587a90f66)))) (q (q (q (w 0x23dc4bd890109e2 0x2a448384191146 0x5ac5da42f7892a 0xee441e833d05e6) (w 0x11141308123023e 0xaa448a416b879a 0xbdc677816b0553 0x1ccc269416b919a)) (q (w 0x1d945e583df1526 0x1eac3d9805112d6 0x6c6288613179e 0xbce05184950176) (w 0xeec4af85ed0101 0x20c1798d17012e 0x25ec02888f71202 0x102c2f38023088a))) (q (q (w 0x30c5498a8f0092 0x1ea435c896b13ce 0x241c1e687b50f56 0x125457d80a3116a) (w 0xb4154886102d6 0x237406888cd11d6 0x21c48981e705ca 0x244c30887b30eca)) (q (w 0x32bc26c4081810e 0x1ae424a8a8f1672 0x1d943d5896b0f6a 0x13e4041c6110f66) (w 0x204154c00102d7 0xb446e80d1119a 0x23ac043891303ce 0xaa4430408185ca))))))) (q (q (q (q (q (q (w 0x21c489808104d2 0xb9447581e7005a 0x2f3c0e684ae8553 0x2d424583b9067a) (w 0x160c19182770146 0x415488cd174a 0xb4040826910c2 0xb9447588dd03ce)) (q (w 0x160a040c0871226 0x13e404188cd0172 0x148a041c001009e 0x12c20681cd872e) (w 0x2a4c5478a8509b2 0x1ae44b587650186 0x18443da87ab0f66 0x34446684950152))) (q (q (w 0x1f9c041886104d2 0x22d4483808101d6 0x23ac46e81e7005a 0x206043891305ca) (w 0x30c20680230399 0x2a4c5478a8509b2 0x1ed435c84950152 0x1ecc3b287ab12d6)) (q (w 0x115c46680838c22 0x244c45a89070102 0x237417288eb010e 0xabc46040819012) (w 0x7362a08d2681a3 0x114a0f3c7430059 0x16545f442a98f0e 0x19ac4b342af8bb6)))) (q (q (q (w 0x7bc4b682b485cb 0xad620d881283df 0xbce334845d01e5 0x23ba17bc32b0019) (w 0x119c46942fb818a 0xcae49e84d485fb 0xcec4bd85fd0d25 0x1314229432d8a8a)) (q (w 0x401643418682 0xa4c15b861886af 0x17f44bd42b78472 0xda42e6864086bb) (w 0x2abc0d681e3007e 0x19d41f5403f89ea 0xe2e1378ac2835b 0xea620884590875))) (q (q (w 0xfa1e0c1351685 0x13d4302852d157e 0x60201fc47d0a72 0x340098017031a) (w 0x2b74577418d894a 0x117c1ae88fe87d7 0x13fc1f1810c8837 0xf1434b85e10b92)) (q (w 0x24743cc89e9132a 0x15942cf859d1262 0x266c385870d0e22 0xaec101800305aa) (w 0x106e39b841a821b 0xee4319823f0569 0x28940a285af0302 0x13d45e68c83007e))))) (q (q (q (q (w 0x234c2a28ca90e6e 0x41ff86690836 0x19a420d885511a6 0x238401fc3ff0e6e) (w 0x32743db4145805a 0xfc0008864856b 0x51417d87370caa 0x33e2000c02d007e)) (q (w 0xfe1fb83ed0512 0x1ba0a2c00d13e9 0x236049808d0366 0x6ce00b80130d85) (w 0x2994144c59d07e9 0x2e0c50b441b94c2 0x151c4ee4445978a 0x131e22f80008953))) (q (q (w 0x119c00044d191a6 0x117444344d189a2 0x181425445099112 0x51600981448953) (w 0x348a291c45f1181 0x1344000802d08be 0x2ab42d58a1c8a5b 0x13d45e6835f0a6e)) (q (w 0x22a4333826d0a5a 0x4016880f0a7e 0xd7e00081df09a2 0x292a29fc45f11b1) (w 0x21522c1c003178a 0x119429145a188be 0x7fc0fb85b88a47 0x2e0c26c81d31a22)))) (q (q (q (w 0x1c3400182bb16ee 0x14b22d1c7c10ebe 0xda2dcc5470a72 0x1d945e28b83070e) (w 0x1c3c38984b50d66 0x80c2ca81d31336 0x14b42d084f9179a 0x221c2d1896b0576)) (q (w 0xb42dc84c705ca 0xd7c0ef853f0c0a 0x2ef201bc00109a2 0xc1d3452d8282) (w 0x28c2178b7b0626 0x26dc29688cb16fa 0xdc02e8abd11aa 0xaec4b589290fb6))) (q (q (w 0x16dc1e6861f0b46 0xb94443835f0a7e 0x77c302802d0b72 0xb9626884c70002) (w 0xb417284a9006d 0x148a01bc0010a46 0x134400082e5892a 0x1a7c0614001806e)) (q (w 0x24c46558886806f 0x297c3f286f1148e 0x20d412181090012 0x14ac2d98349032a) (w 0x12c42ca85230c0a 0x60423f86331026 0x289417e8bcd07aa 0x91422f854509ea)))))) (q (q (q (q (q (w 0x199c58640098002 0x60431984790012 0x289417e8bcd07aa 0x2622f854509ea) (w 0x2e6c0b08349155d 0x22a4097857f1a5e 0x1ff2097c001048a 0x16cc1a781e901d2)) (q (w 0x18140c08633013e 0x289417e8bcd08ca 0x4bc004854509ea 0x27e000824508be) (w 0x1d945c184951a35 0x2bc37c86b70ea2 0x1ff415980e882c3 0x178c62241959452))) (q (q (w 0x2b94217842b0926 0x1bfc383896b0f92 0xc440ce89f3032a 0x69c08488351506) (w 0x4d40b0892314ea 0xcdc1eb85af155e 0x4bc407809f0776 0x13d45e685950012)) (q (w 0x119411b80030c0a 0x20a429180af0a7e 0x422f854505fa 0x1440fa8a628013) (w 0x74c14980c31496 0x69c5f98a47110e 0x248c53a8c010c62 0x24944e986b70e16)))) (q (q (q (w 0x8dc00186ff0e0a 0x27e00088d5015e 0x25ac3b28833100d 0x266c3868713096a) (w 0x1a3c0e381d103a6 0x221c15d8a0117a2 0x30043188bf3148e 0x8dc001851714ea)) (q (w 0x4be00088d5015e 0xa645d4815300c1 0xb4c14981d30186 0x54e11b82bb1402) (w 0x1d4446a80af1061 0x27c09786f90eca 0x148c22f82fd0012 0x221a004c0010a7e))) (q (q (w 0x1fcc44241618fe6 0x18942a38270832b 0x41228605051a 0x129c0d941e98012) (w 0x19ac1ff41f5893e 0x1e745aa42438012 0x172c0b0428d86de 0x6520b0c0010486)) (q (w 0x58600081610486 0x90c0f487f31289 0x6f40048820832b 0x7a60048ca9179a) (w 0x4d403081c515f1 0x1adc01b42998a2e 0x1bfc382820713a6 0xa4c14c8a29140a))))) (q (q (q (q (w 0x221c15d841d17b6 0x5340f488d911ba 0x2b4423e866b04e2 0xc30284f50a72) (w 0x246548245046e 0xde0b08001015e 0x24c435b870d02a5 0x4bc37886f913a6)) (q (w 0x5840578517013e 0x221c000803711b2 0x32a4196409f8486 0x27c01b841f0012) (w 0x29841e2400982c2 0x27e0778744806f 0x2600481950001 0xda2097c33b11c2))) (q (q (w 0x171429881670b9a 0x9140d68271025e 0x181431383ff0002 0x15142de40018a8a) (w 0x60048a950002 0xf3c097c3eb1781 0xcdc33e85c50716 0x18141ff800109ca)) (q (w 0xc22000c5450012 0x10ec6048489012e 0x41ae88e082a7 0x600480c50012) (w 0x20b0c3f70365 0x3152000c00903be 0xb2004cc171232 0x944016416784da)))) (q (q (q (w 0x227a0cac2bb04da 0x11320d6c26d016a 0x18ec44341df8832 0x157423380c50cd2) (w 0x3120f4c7f30cfe 0x7a4016826d17c6 0x90e334862083d3 0xfe418f8b691565)) (q (w 0x2c9c38d83f484a3 0x1d5a136c2bb0b2e 0x1ec21e42998272 0xb217ec633093e) (w 0x16dc032426b84d6 0x139c6398864865b 0x19dc0778467154a 0xcdc25f8854866f))) (q (q (w 0xe1465a43378fe2 0x279c3b4806c869f 0xd762cb86af0d72 0x29141fa85610eb9) (w 0x2a621afc59707d2 0x1e1a1c2c317022e 0x12c4530844b072a 0x1dac525805106be)) (q (w 0xe14057835d0186 0x217442780af0fe2 0xcdc42b88611022 0x181c31e802d046e) (w 0xcb4432866b0b42 0x442d885909e2 0xd3e24f834e866f 0xd3c4a58ba70fe1)))))))) (q (q (q (q (q (q (w 0xcdc4298411187e 0x19ac2d08607065a 0x181c439432d90ca 0x2194335832d066f) (w 0x11ea196c8550b42 0x1e4c016435d8bc6 0xe163ba87f086bf 0x215433c840108b6)) (q (w 0x12543c58d1a8717 0xe5642e80a9151e 0x213c2c9808310a5 0x2154262833510ba) (w 0x218c3f8838b10ae 0x213c04143f5865a 0xe2c42b83ff90ba 0x54a1c5c32d10c6))) (q (q (w 0x252c31984c31326 0x104422b8c3f01ae 0x20444328cb910aa 0x1fc41c5815390a6) (w 0x3cc4a5438b87ea 0x115c25186710b1e 0xfd64328855187e 0x54e20f81530fe1)) (q (w 0x215422b8aed0fe1 0x2dd40e58a6488f7 0x11ec5d7802d19e2 0x1ecc3b281530776) (w 0x217442780d70c1e 0x218c42a838b10c2 0x54e1fa8857065a 0xfd442b84571745)))) (q (q (q (w 0x215465c83350916 0x21940a9832d10c6 0x15dc5ea84fe82a7 0x12d41ca88528397) (w 0x11ee0578d1a87eb 0x252a1fec3fd0085 0x8fc016447d898a 0x167c13185c6847f)) (q (w 0x124e337879e88ff 0x5da029c0a700a5 0xb2254c17304ae 0x964016411f823e) (w 0x97612e802c84b3 0xb212dc25b0059 0x984016425f84be 0x2d605a802c84c3))) (q (q (w 0xb212ac2550059 0x95c01640b7816e 0x9a6134802c84af 0xb2091c1230059) (w 0xa94016423d847a 0x496092802c854b 0xb2094c1290059 0x914138412b8256)) (q (w 0x4b6122812c84e3 0xb2263c9dd0059 0x232c01644d1954e 0x14b656f802c89cf) (w 0xb2298cae10059 0x207401645399626 0x151649a802c8a7f 0xb22a3c8e90059))))) (q (q (q (q (w 0x10c401645619392 0x15de45b802c8863 0xb2297c2450a5d 0x91405e458f974a) (w 0x58e0b1802c817b 0x25da16dc2db0059 0x259401645b3848a 0x16f64d0802c8b73)) (q (w 0xb22e2cabd0059 0x9143f245cd96ce 0x177661c802c8baf 0xb22f6c24517a5) (w 0x18f401646059906 0x18ee5bf802c8c3f 0x307a31eccad0059 0x17ec0164641848a))) (q (q (w 0x110612284408bf7 0xb232acce30059 0xab4016465b97b2 0x6fe0df802c855b) (w 0xb233ac85f0059 0x102401646938f22 0x1a7e4e0802c8813 0x11a21b2c3650059)) (q (w 0x9144c24469848a 0x4c612281308d87 0xb2228c24508a1 0x21bc016428f851e) (w 0x91612287288e0b 0xb20ecc1d90059 0x14dc016403d807a 0x6b60d6802c8a6f)))) (q (q (q (w 0x231a016c4a90059 0xa12254c8cf0002 0x342142c2f90ce2 0x1ae40618049006a) (w 0x230405486110f6a 0x6e411f825e806b 0xb7441e80d50122 0x1e629480791726)) (q (w 0x342048c4f50dc1 0x1ff41b2803500f2 0x127441485b90ba6 0xa1426f84db05f2) (w 0x14ec04885d6806b 0x38a03cc53d09ea 0x1e446a831312c6 0x2364266821711ba))) (q (q (w 0x1ea44988671113a 0x69c08482f90776 0x1ed434d892314a2 0x10a4206842f0622) (w 0x25ac24580350166 0x1e646086110f56 0x1e446b81fb0df5 0xac0d3889d11b2)) (q (w 0x248c14b842f14a2 0x10a42f187b50d36 0x25ac24580350166 0xd646086110f56) (w 0xfb427484c10ff9 0x20f446d8bf280f3 0x194c41484810b16 0x6640c040d58ce2)))))) (q (q (q (q (w 0x297c14887fd01aa 0xd403c869b18ba 0x19c446086110f6a 0x19c435081d880f3) (w 0x14d446b40d58ba6 0x12c41e883d519c2 0x18ec1f68a5509d2 0x20a42c5858d0302)) (q (w 0x32cc32985b910aa 0x158431985ef0ba6 0x165462640e38ce2 0x295427484b10cba) (w 0x164431d8ac907ee 0x17bc2e98cb30ca6 0x66633885610c56 0x60426083ed09d1))) (q (q (w 0x62c24081b50592 0x235458f88d70332 0x18d406a88dd01c6 0x158442a86530c66) (w 0x20a403c85b90ba6 0x1ea449889e70ce2 0x1ff201ac0350c22 0x2ad201ac03501de)) (q (w 0x238203cc4f10b2e 0x2fc44b14035806a 0x38e491826a81ab 0x300446a85510a29) (w 0x93c0848649046e 0x248c46083230522 0x29c60088d50522 0x9bc42a826b046e)))) (q (q (w 0x66609b86fa8317 0x10b40dac5e70a39 0x1bfc381896b0efa 0xa5c08785970332) (w 0xc8c46080e314be 0x227446c8311010e 0x122c00088d70272 0x29c60088d50c2e)) (q (w 0x9bc42a826b046e 0x13bc2a8851081c7 0x1c2446e85970a3a 0x9bc42a81390212) (w 0x1c0c3be800111ae 0x8dc60088d5049a 0x6e6137885504d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,67),(2,26911195140),(4,4169401060402500108305),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,463926290983329833),(18,1031444175261311141),(20,1459221259950268437),(22,70124191552762044386181172),(25,1085494519158989007),(26,1013427578131193977),(27,119697749931755494309380155),(29,7342691439533838475398),(30,1135024217039110196),(31,8302016733900568805522),(33,76473450434700799750308045),(35,7305671852796144656519),(40,297259566712823812),(41,1441321209911746605),(48,32040297616812779986288679),(49,1819512527936544812),(50,136905372475504),(54,59490092499363168950143608080128712770),(56,107606942186589563183054925),(58,1860096054423994406),(60,13209336992383881748558),(61,340319257460493890709275695937201821098118),(64,16107708528),(65,544993835538358338),(67,16711688304),(70,62871669612198455084646532),(71,77380587638373577205080233),(72,127008962281605),(76,609134811717862121814629720211),(78,1121522215592526022),(79,77379554463065167250333855),(82,66527567814721),(86,1441218405574623277),(88,463926291117547561),(90,117107988783156),(91,117107988668468),(92,10000211976),(94,14228299829),(95,1071984270166769830),(98,16913473761),(100,9334921798841399500947),(101,5111721882547674315206581160149139),(102,66527836225601),(103,10940039323),(104,963886879765299321),(106,6896281737547621379734303440125972),(107,120960709206164),(108,1085493418707820751),(112,1333088032240467989),(113,93096475584288332424159417),(121,9445872500154771898583),(122,4464589504027491213353),(123,6247244621162532862840330510303236),(124,213861857525859),(125,77380144848956866029813934),(126,66524614664230),(127,9335137996365679403184),(130,1013430876867125393),(131,16980418723),(134,4169419077553345798185),(137,13134536697925339521029),(138,11363649248705133297709),(140,9335137989766461898914),(141,10773348923201055662084),(142,732948758531360015135107252228),(143,95119098552372),(145,92919806599220),(146,125905424130100),(148,125905692565556),(149,125905155432500),(150,774711505958502453),(151,609136625549358438073316720808),(152,616564265711256720180036042805),(153,15681344921750932439087),(155,170427859460137),(158,1324114368627277863),(162,981900731069595794),(163,95668787273862),(164,126455112851590),(165,126455515504774),(167,138553499295951),(169,117110941745192),(173,1950133958419488806),(175,80273342496881),(176,1080987620258488526),(177,1112492474402897972),(178,1697913689065660457),(179,136901614182452),(180,279808000370424893023302664236),(181,1031390841631580201),(183,6789194545579406041221),(189,1612398075388420194),(192,119861130412236),(195,9445872508951535780027),(196,1769972931565568044),(197,762647537945358836518864003257),(198,76472860120873842840051777),(199,1788082991814688821),(200,1860048775423770686),(202,136901614182465),(203,1612356293946564646),(204,767554863326387013758646296580),(205,886439425257565840973453123667),(206,102266259734690),(207,123323420617485105863835714),(208,13578406981846893895725),(214,9187437908347726225460),(215,9445818460808271995045),(216,4132534598802191327273),(217,131956026753228),(218,1612349146651058214),(219,77378373727303970311102609),(220,51679985944769452680388780177019576340),(222,1080995317578129614),(223,596755108134178579246958764084),(224,131957302001805),(225,13209309965288424874031),(229,111234309995293603084910637),(230,16175128739),(231,170427658133519),(233,21475369008),(235,1052364497245823186497387675662),(237,153939748495365),(239,1108007568621101203),(242,9335174032859279851704),(243,633901773896662832674883518516),(244,16711950505),(247,14906410421716555046953),(249,14610330271413866733609),(250,1139542661952872654),(262,8228220748206714683528),(264,837766848812695697),(266,1860048775423770689),(268,1085469776657268881),(270,1000289707808124493122096201772),(271,1085469776657326242),(272,77380587498748243787415740),(273,421996660416250202305897490199776244105253),(274,8560262142083107987589),(279,15975357806024600231977),(280,35738154868772),(281,102770058298488782059905044),(285,170428463538214),(286,12550823988),(287,12013690932),(289,9335174032859749687512),(290,574473397201542184005511708725),(291,27807507699143586621849612),(296,72846340952474684690473129),(297,77380587629366377950445736),(298,103916265185332),(299,101715899752500),(300,846777896962129972),(301,846777896961998900),(302,828760198978109492),(303,846774597487591476),(304,846777896022474804),(305,210014908588079),(308,106115288604724),(309,136902151184436),(310,153825244208536713577582187592972010668076),(312,105565532782645),(313,136351857418281),(315,125908847091925),(317,170428396429350),(319,7969952820926124441736),(320,544997681681383465),(321,18925707291),(323,1108007568822436055),(324,4169401061504629465150),(325,1108004270019068111),(326,5132066189153364055159407117590592),(327,4442325605485793215848562233057332),(332,10920981455023158665252),(336,1085494519159070935),(338,139100906020916),(339,66523205107729),(340,74357129242571351646634146),(341,36573917203482409674645541),(342,77380587593326032367927348),(343,633898146602546530434740592702),(344,210014103412795),(346,8560302679978654875781),(347,3726535069304258691113),(348,1819630178902294593),(350,15237452008780970213426),(355,1333127614860394513),(359,76171514195260164309352596),(360,56498437436918622877469716436381769748),(363,175926222889001),(364,15681453008141989330991),(365,626466576952146184164456333364),(369,8302025743298779676831),(370,136903761076317),(372,1589824000480477237),(373,1139534415213011140),(375,1603336999258267693),(376,8560262142083846406279),(377,1139547610023682263),(379,1031444175261311109),(380,1139534415615672526),(381,16913473632),(382,5131999341297973902823682334802054),(383,80273342496835),(384,1010270297401675909507230244912),(385,1062977070777917636),(386,3911092595229719101444),(387,216060880781411),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(394,70126110248360382821957830),(396,1459212463857246212),(397,127008962699303),(400,1139547611433050337),(404,71335183677961896652873934),(405,495449291633688638),(406,136902151045160),(407,1026937276964839556),(409,21878128711),(411,1153058409174204631),(416,9076838533990616522911),(417,9076838537839242788999),(418,1035945575865442438),(419,9335137998564702724284),(421,8523395679932774629508),(422,1121531562716471480),(423,9445872508401713111253),(427,125350835552297),(429,12544236376819979419652),(430,495449291633688659),(431,846777896961876020),(439,136904097587413),(442,67077591801916),(445,13577312605486631493677),(446,108312969494662),(447,59152937974807478921969944492704645156),(449,923326993851793540),(450,633893310161429851764002455592),(451,54980682227716),(452,932334193106534532),(453,132504104534056),(454,202326246514768),(455,986377388634980484),(456,8120868872),(457,119860593524899),(458,871612556682508296355599466536),(460,1720497661390233703),(463,15369674915),(467,3911146645022183014404),(468,1121517267924459716),(470,1067472972817244359),(471,125909182669013),(474,1035950524204638342),(475,125359158239381),(476,131951194325124),(478,1657386792527716423),(480,8560329703775375245351),(482,25636356155),(485,981902380538364103),(486,1966243),(498,1080969473349263401),(501,74357498236005668710121607),(506,871612556682706493772672000040),(510,9335137992517187469517),(511,756671264361979944),(515,1387212592636117012),(516,972894630654926900),(519,213861052088403),(525,8032114009535053277331163523334206),(526,508942495577907220),(528,7674566198024459092103),(529,135254830145749),(530,1117009263874285661),(536,9335178524913699397684),(544,5192923325414011220623765154676789),(546,58491711169031809867275666683622604841),(549,122060287959238),(552,574473397090852727758504665141),(561,544997684231782462),(564,8080646798915438436405),(565,9187586557925178097862),(567,210014909087809),(568,219908701585491),(571,1337598229742911508),(573,841883855432555732500256227381),(574,67405658192317795200655400),(575,14094969864054763028527),(576,9445872497405053116589),(577,14094924823110016024646),(578,127008694296791),(579,1139543212245663908),(582,25692699239116721896062996),(585,1139543211641413805),(596,116556286443604),(597,138553499295956),(599,66526963794000),(605,1139547611433148629),(611,9445854497302006538292),(612,508963389520224297),(616,9445872477611964604468),(624,77379775864526447605727391),(626,1108018014988288207),(627,1139514621251829812),(629,81923415244853),(633,123709487833223),(635,15436906723),(637,93695662027146852265435173),(638,139103590449315),(644,1121515617112555584),(645,9187586566722210504888),(649,1139534415615606868),(652,1044941228771451043),(657,16711884884),(658,74961370777932934717628536),(659,59489849637810381976350978963057262669),(661,74357793388417197140459718),(662,1022420481855488052),(663,76473745654667421699866677),(664,1022418281489924148),(665,1116968032187777040),(667,1085494519158644788),(668,633901773785977887723682725940),(671,68915560921586090655162420),(674,972894631594336308),(675,77378373727300121617637428),(688,9445872513898734166068),(693,1139543212245655728),(694,25636487227),(695,123709354033357),(696,1333088032240345093),(699,7859141735599582519348),(701,1639371844329504812),(702,4021840609816753848364),(705,218271849291817),(708,9445818460806594298029),(711,118211795263540),(712,1080994217999302828),(713,122060220833990),(716,1139547610023649464),(717,1612350795918622767),(720,136903761657896),(721,125732454681516985518039105),(723,210013029670971),(724,132506655170765),(728,131957436235982),(729,1008859098793811989),(730,131407076245678),(733,1139543212245418148),(734,1112492474402766900),(735,1387137825039876101),(738,76473118411300977612226612),(741,15503909077),(742,5132046384833039917103664709517364),(745,139101174472756),(748,9335137994714264338594),(750,9335097462319832473652),(758,76473745681695617137836085),(765,76473450290556470992035892),(769,8892344074404737065119),(770,1044961022799028276),(779,1387137825308483604),(780,250083535267882063511752671273),(781,153935184994309),(782,292756518183534609),(783,77380587629352631638753332),(785,1121517267790217412),(792,11363649242107861958661),(795,31133566403653505653219348),(796,10000343161),(797,77380587498725151291490356),(798,76471347276163675183022132),(799,8892375602351109079176),(800,586853704731351955505675550773),(810,1139503625396551732),(811,20669964324),(812,1031445275242807444),(813,9445872508950931791924),(816,14906410421716555005996),(826,990910679572701236),(829,63477898173746689206642683228249767980),(831,136904298733737),(832,26105888772),(833,175934544551998),(834,26374324228),(835,18790916104),(836,3726481021160122384392),(837,1751958533056086060),(838,27179630596),(839,27448066052),(840,138552692973661),(841,1121520016703365172),(842,3579051193653119844364),(843,279807395833728110513388732462),(844,3514653),(845,3547445),(846,1153058410315260117),(847,959370087072161844),(848,9335137994716412084412),(851,66527634972710),(852,14905446628855839596585),(853,3481873),(854,544996034964144169),(857,3449113),(858,13209454080476299665487),(859,3514649),(860,3547417),(865,10000326709),(866,3547421),(868,1044961022799282309),(870,3350821),(872,3285287),(876,544995484805759053),(877,3481897),(878,3547433),(879,277330608654923736974124138512),(881,70126147164368727669645445),(882,1819512527466643500),(883,1842030525603495980),(884,8744801644812892143752),(887,3350833),(889,127008962699430),(890,3449141),(893,3911007013090755969028),(894,4169419059958408142889),(896,3449143),(898,1135024214086041652),(899,3547447),(906,3547457),(907,2679109),(908,1085493419378909320),(910,3252549),(911,1121528813736173783),(912,1837514832556367876),(913,210014103388219),(915,3252551),(918,14942340130748496445506),(919,1139547610023633080),(920,2793793),(922,1878068121400131634),(924,195720251220004),(925,3579091739247865643028),(926,292768063391170577),(927,1139540462862303419),(928,3318111),(931,80273342496875),(933,549499634591449126),(934,130857387729111),(936,3514709),(940,1026900988382969956),(946,3514721),(947,954843394345042004),(949,1108005919353659551),(950,138548264091780),(951,486445391383273513),(952,113949449825943250681733161),(953,3481957),(954,77379554463065167451660447),(955,1337629569381580838),(957,3449191),(958,3481959),(959,77379554463065167451381905),(962,7464206541841842960501515414257708),(963,981902929958592674),(964,13577312605488041173069),(966,53332622876734),(967,117657543164036),(971,8560158546095726952593),(972,3481969),(973,1035908187637710950),(974,1139529467276443853),(976,1085497268072390852),(977,1008886589873487968),(978,1121531561441165481),(979,186931808477266),(982,3449209),(983,9335065929974743187604),(987,1044953874766020741),(988,1032519373351505834276999733268),(989,66524816048176),(991,5030607103040759261315188863074440),(998,1153060607592603709),(999,1157562007659872340),(1000,136905372737751),(1002,127008090284245),(1003,1040451924875853983),(1014,1657386791655301168),(1015,8302003196159423725700),(1017,532533),(1019,140754200223928),(1020,16913211605),(1034,175929444278289),(1035,9335065929423644672132),(1037,1153058409375506616),(1039,11806393625022860435460),(1041,15053034108739421585474),(1043,32946918338680239438708780),(1045,2941237),(1046,1108009218089877719),(1047,544991083806138388),(1048,106398016389494582217973780),(1049,123314344747336099095494722),(1051,9445746396616225054880),(1052,9445818456959310536864),(1053,1121522215592165524),(1054,869299742987010207),(1055,13134545706772720951337),(1056,15975357785681219100676),(1057,4464575992129231691817),(1059,1337625720956297257),(1061,544994935452770372),(1064,1010278768700028945536024936514),(1075,981902930092851399),(1076,76473450493253093336817872),(1077,633901773527669425848832401556),(1081,1153058410315161816),(1084,67405731983802640153305221),(1089,77378373745326614956466321),(1096,1108009217821393103),(1101,66524480446484),(1106,9335065929974743187652),(1107,66524816064572),(1110,1139548160517439581),(1111,1139516821281816738),(1113,544997681681383441),(1117,1116972980930379896),(1119,77380144799411771899838671),(1160,138553096519884),(1166,3416421),(1167,34156213174254881670037540),(1168,1387155418836803634),(1169,169330495422517),(1170,3383607),(1171,1117010919383736440),(1172,4169401060404111065105),(1173,6287809450645927053861654672744452),(1174,1720442135448969278),(1176,3383679),(1177,15101255887),(1179,169337474687026),(1180,74357498236005668642685062),(1181,126456656355462),(1184,54980212006916),(1185,1157564209166024768),(1186,141303955062848),(1187,1153060609405583580),(1188,138549270413376),(1189,981897982156013608),(1193,139104932995287),(1194,2629753),(1195,2891897),(1196,1116981226327769152),(1197,2531613),(1200,9445854489604351598761),(1201,32040076422541273222185026),(1204,1153058408301527209),(1205,3416405),(1206,14905446628856040955950),(1207,1139543212245663940),(1208,1062975421309026473),(1210,436895897663053884),(1212,9335137994715808047252),(1215,3449173),(1216,27808430166961558508437516),(1219,53332018856004),(1221,3407993),(1222,1603338098971279396),(1224,4362567733),(1225,122060287959175),(1227,3137857),(1228,66524816064560),(1230,35738154844198),(1233,9445818463006959730857),(1234,66524010545172),(1236,8120705072),(1237,12544204851622588293140),(1238,77380587593332631719485585),(1239,169328347742228),(1241,8892303529912321777800),(1242,9445818464106471358633),(1243,1531279404817883141),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,262470492037476332793191841836),(1247,138003206561990),(1249,175933739245628),(1250,66526158069777),(1251,968383332164452484),(1253,3088693),(1254,66528037314607),(1256,1720437186975481918),(1257,3416373),(1258,9445872508950931939516),(1259,2793781),(1260,1108004270019068039),(1261,1044953873959755785),(1266,118211795779732),(1267,3383655),(1268,210013231210558),(1275,1860048775424024646),(1277,8120705084),(1278,35738154868756),(1279,1157562007793672245),(1280,170428664791078),(1281,141303956029633),(1282,35737483739174),(1284,14942340134597927993410),(1285,70126110225840185393381574),(1286,1044961022799683748),(1287,9076816018191838306482),(1289,74356907868094277270282302),(1290,1333127614860410897),(1291,3911115110478942584836),(1292,1117015317564457080),(1295,169328817643556),(1296,32040223973969267557703684),(1298,1139538264443338957),(1300,170428463489062),(1301,1139547611097202752),(1302,549492487162134590),(1303,207264250576934),(1304,170428664815654),(1305,1531278304836354068),(1306,5132058759699407531524040141357188),(1307,1531277205324841013),(1309,224855832674325),(1310,9335174032860353331369),(1311,1153058409375523029),(1312,76473745654672370307825840),(1314,1585329197751713809),(1316,520010941900190011218965077561158903889986),(1317,26642759684),(1319,1531274456545517588),(1321,1441187618913329169),(1323,175929444278313),(1324,1720442135448633391),(1325,1612420065151172646),(1326,1531305793096949828),(1327,169330495365156),(1328,14610298741271156064322),(1329,1783483730447679532),(1330,14610298737421724516418),(1331,76473450434699699634307231),(1332,4169459609949858037808),(1333,972894631594852373),(1334,71637415128356456358346950),(1335,228701170204689),(1336,229254349103186),(1339,7748690115536696318428627797114946),(1342,67102504206532578171412622),(1344,9150589481488032718968),(1346,193520556818517),(1347,141303419248704),(1348,414377899525832712),(1349,1031443076219043987),(1350,1153045214095073440),(1351,186923486978116),(1352,170429872873510),(1355,216195324518236168),(1358,66526762221606),(1360,75264081708555524902273188),(1361,1657386792527462447),(1364,1720442135448969310),(1369,132506520756388),(1370,13209336990734614282318),(1371,1612350795918393382),(1372,97314899763262),(1373,1121531562515169464),(1376,9445818456959444811989),(1378,1657386792527913008),(1380,9445872500154570481824),(1381,9335183037310225391812),(1382,9335137994716412027049),(1383,77379554463065167451390111),(1385,1585320400853245969),(1386,93098061459272188368846852),(1387,1139543211977121997),(1388,9445872513900143747260),(1393,1585320401255948368),(1395,1013430327178879174),(1396,118761684983879),(1397,1612349146651205670),(1398,972895730904850567),(1400,1657386790648406055),(1402,72241878047170970334658756),(1403,77380144655278989489987729),(1405,14228299911),(1406,609139043437913678975786860679),(1408,102770058275970783923052564),(1411,136905372737720),(1412,1130533264211607716),(1414,9445872513900143747292),(1415,4132561606655657517102),(1416,53332018757640),(1418,1108003719927611487),(1419,66528037314601),(1420,4169459609949857775633),(1421,1612350795918647366),(1423,1612350795918647337),(1424,1026929028479910053),(1425,127008492937429),(1429,123314603042287727034376258),(1431,8892375604549394137252),(1433,9335065929424517562561),(1435,46184589205525),(1436,18790817797),(1437,1612349146651205673),(1440,1121517267924459668),(1442,1441214007528095785),(1443,202326246514736),(1444,1720437186371412047),(1445,3023129),(1446,968371786755506323),(1447,74357830281905344559308966),(1448,103911969529918),(1452,15089914069593136472110),(1453,15385071001762416369684),(1456,9335174032858675683512),(1458,53332421550142),(1463,990912328840544404),(1465,1531305792627163204),(1467,193520556793941),(1468,1085497268072390820),(1469,3579091739247865479188),(1472,123323420617485105863729218),(1473,1585329197751640141),(1474,1612345298024710185),(1476,1153058409174278328),(1477,202317723689040),(1478,7464206541841843005539712053641282),(1480,7969930302377627287687),(1483,12544168821175965876229),(1484,1108004270019092678),(1487,33853944744784538091667500),(1489,7969961822622183071836),(1491,9076770979996205965471),(1492,210027525054511),(1493,9335137994716478775460),(1496,1387155418501308469),(1497,8560262141533486194824),(1499,574473397422916649530787659940),(1500,1040453574210543826),(1501,6247608626919592062976466960687140),(1503,1657421977235603564),(1506,153937332477957),(1507,9335174030109896540329),(1508,544994935452770340),(1509,841831266974935055394060533764),(1511,8120336392),(1515,136904567349432),(1517,3136239260595290284082),(1519,1031448024491663570),(1525,1013428677844189343),(1528,1531276106215890964),(1529,1026938374059368485),(1530,8892402627796626940069),(1532,1008926177124515936),(1533,77380587593332633129058480),(1534,197366699671590),(1535,77380587570810235804811452),(1536,11363649242107862130708),(1537,169328817643540),(1539,1950091627557322772),(1540,990910679573217413),(1541,9194905620),(1542,1720442132025958439),(1543,792315781208162599688567537729),(1544,3579051201351983210546),(1546,9335137996365948010660),(1547,153934379515921),(1548,9445818456959444811991),(1550,125908511531156),(1557,1657386792527601711),(1558,70126184012817578937352326),(1560,12684566593),(1561,1112516666678870180),(1563,126455716831366),(1565,186922681524277),(1566,196819494133801),(1567,139102651064525),(1568,70126183868677649702387846),(1569,1031443076219551892),(1571,1657421977235603536),(1572,76473450484245892672528553),(1573,1031448024491663508),(1575,9187586560124268249257),(1577,1396172513494868009),(1578,1585329197751697425),(1579,1153058410315161784),(1582,66526158225461),(1583,1044949475913162761),(1586,7637744768021773295752),(1588,9335169517714511872120),(1592,3800484189479333339156),(1594,1013402285940146216),(1595,9445818460806728515759),(1596,9445872508951536099516),(1600,633901773380099976308758978748),(1607,77380144848956864553672879),(1608,7637672709877039988872),(1609,9445746396616225054879),(1610,1585320401457242129),(1611,1860047126156329001),(1613,13577312605485356417069),(1615,11363433067675876753413),(1616,8892407117650882560162),(1617,9187509991782569017477),(1618,115465624150921100168511526),(1621,210014103650369),(1624,124809201172684),(1625,1153060608063275196),(1630,77380144655278989490118816),(1632,127008962683044),(1633,1153058408100200617),(1634,9335169515514951745656),(1635,14906410425567597305916),(1637,1819512527936528430),(1638,1819512527668027438),(1641,8302039254093500825732),(1642,6235747181872878248007),(1644,107602810147447198309589033),(1645,1387164214124494853),(1646,990912329042010308),(1647,1139531116745236676),(1648,1860048775423967273),(1650,8120606728),(1651,42539859952037641271460856831965405345),(1652,1139534415212937409),(1653,9445746397716005167311),(1656,193521630584909),(1661,3911007016940053315605),(1662,1044953874766004359),(1664,13577312604388663336997),(1665,13577312604388663500845),(1666,1157564208629350464),(1668,9076811516241478590662),(1670,8892375605099149762725),(1672,1720437186572705854),(1673,194069977014277),(1674,1062975420436390052),(1675,102762605831901251879157780),(1676,626472622134718654160500687036),(1677,841883855432555732500256227348),(1678,170432422879279),(1679,999917878962077875),(1682,1026938374059728948),(1685,3911061063433915318316),(1687,1139543212379906212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2685575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7662cb877702b1 0x9bc42a85bf04d5 0x152c5658ad883f7 0xa5c0dc8198842f) (w 0x9ac30b889d11b2 0x6e60fd826f10aa 0x29c0c580e30496 0x662071c26b046e)) (q (w 0x6d4214418b84f6 0x7ee053826a836b 0x14742f3842b0a45 0x17bc46e86210b2e) (w 0x194c327852f0a0e 0x25ac188800111ae 0x9ee381877d0dfe 0x9ea142c42f1181))) (q (q (w 0x2354071866b0272 0x9ac11b81fb0c6e 0x235c188826f10aa 0x101c37f89d30002) (w 0x8dc0fd86ff13a6 0x1340cc427b84d6 0xb260ab815903fa 0x13ec12786f70db6)) (q (w 0x227446c8291057e 0x237409c827b1452 0x7ec31b88d50a5e 0x235c188826b046e) (w 0xb7613788550002 0x14742f3848d0a45 0x4e412786f113ce 0x13423b815886cb)))) (q (q (q (w 0x18841b2829f0316 0xafc27d85070bde 0xb74329864f0b2e 0x227446c852f11ba) (w 0x7ec31b88d50cd6 0x8dc13d8a290622 0x9bc42a813904d6 0xa120c5c00111ae)) (q (w 0x38c37c87510646 0xc440fd863711aa 0x9bc42a826b046e 0x62c245800111ae) (w 0x62e14881b881c7 0x1bfc4e980a70496 0x6e6071826b046e 0x38c053818b049d))) (q (q (w 0x236451482bf09f6 0x4e413581b9113a 0x446b826f10aa 0x1b6c164808681c7) (w 0xafc27d80e30dee 0x227446c81b91452 0x9bc42a813904d6 0x38e470800111ae)) (q (w 0x6620c5c0ab193d 0x43c0858a29057e 0x4e4159874a8217 0x43e00088d70b2e) (w 0x15cc0878bbf05e9 0x14742f089370c9a 0x42c381877d0f32 0x17bc2cb88e10cd6))))) (q (q (q (q (w 0x8dc071889d11b2 0x43e00088d70272 0x43c0718a0318ad 0x2382087c14d17e6) (w 0x43c46e850b0bda 0x195c0a680e317e6 0x6665c488d4821f 0x230433f885518e2)) (q (w 0x235c470872f014e 0x1bea0dcc0e30002 0x55c0ac81fd009a 0x1b6c099810b0ada) (w 0x1bdc49289e71262 0x236409c810f0de2 0x21c2cb8237113a 0x1e5a087c00111ae))) (q (q (w 0x344c37d41b7836e 0x24c416c8297053e 0x1d743b182e90e0e 0x6dc3ed8c550ed2) (w 0x15744b48523092a 0x280c071889d11b2 0x1ff40878855046e 0x43e043800111ae)) (q (w 0x43c46986770371 0x4ec0fb8a04821f 0x20cc6898b82836f 0x1a3413684b51412) (w 0x10744b6829316b2 0x7ee5b280af17b6 0x237a0b0c3ed02c1 0x7f646f8a19124e)))) (q (q (q (w 0x15ba112c3250449 0x1ec00b426d8822 0x13ac499844b002a 0x104422d85ef1812) (w 0x19b4382407b84da 0x113a13dc3b91582 0x116c448882d10ce 0xe4c25c8488850b)) (q (w 0x17bc1848933019e 0x2b9c00940cf850a 0x33c19e845b1266 0x104422d8c090876) (w 0x1ec14340cf84da 0x19d449980170972 0x3e136845b001e 0x116c03d8c0904f5))) (q (q (w 0x33c25f84f30822 0x28d4382407b801e 0x2244279826d0b1e 0x9b625f8d090822) (w 0x1ec1368c0909d5 0x104422d800f019e 0x3e208845b087a 0x1ee33c82291345)) (q (w 0x2442067c0811125 0x128c24d84a11266 0x12943c3400f801e 0x19e43ba426d893a) (w 0x2e1213dc45b0802 0x1c1c4f382670bd2 0x1fea133c7b50f52 0x231c338882509c2)))))) (q (q (q (q (q (w 0x17ec3fd42879182 0x9ec3fd4293904a 0x176446083571186 0xa4c42985d3104a) (w 0xb262e985d88527 0xa162fa86010509 0xcc419d8ab71119 0xc960de874c85bb)) (q (w 0x9721b2c4bf0fe9 0x279c16e425d8bea 0x4e4449860f0f52 0x99a16ec33b111a) (w 0x2fac3fa42678272 0x2a1c60c439388b6 0x1fd43d384bf05ba 0xe4c1988b850bce))) (q (q (w 0x1eac3d4896b13ce 0xb7600788850c26 0xe4e4e9896b1601 0xc7c2c0854d0a19) (w 0xf5614d888687a3 0xa6c4ff8961110d 0x23521f6c55d0a46 0x42437d883b022a)) (q (w 0x27f412480a30156 0x227446c85970562 0x235c11b899d0276 0x274c38589310002) (w 0x2ae15d82d30e1a 0x10fc01c81bb0259 0x17c42f98c330a1a 0x101457a8bf4822b)))) (q (q (q (w 0x2d1452988dd0fb6 0x4b412789d30e1a 0x23820ddc8550212 0x154428a84078c86) (w 0x6ea20ec8c10646 0x4051841d0072 0xa6c29181150c42 0x23042a883230262)) (q (w 0x1c0188c2c8073 0x401c82451076 0x230419185510a46 0xfbc19c809c8073) (w 0x190c1d98013059e 0x4ac310850d0f1e 0x110c2f985fd0826 0x10242a88c431076))) (q (q (w 0x27629188c10646 0x14340ddc4070875 0xd3431485f10be6 0x230419185510a46) (w 0x17f40dd8620859f 0x6ee5068c330a2a 0x148c04e82cf04ae 0x27646083230aa2)) (q (w 0xc8c2a885230375 0xeac1e541bb9182 0x30b41b5836708d2 0xe4313800102da) (w 0xc8c31380e3110e 0x143201cc1bb1182 0x17f41b58367075a 0x4c466e862302da))))) (q (q (q (q (w 0xc8c31381bb0072 0x145201cc09d1182 0x65a098c555024a 0x65a0ddc5e517fa) (w 0xb3e381874b0efa 0xce615d8a310b2e 0xeb609c82bb0e95 0x314a1d9c2051631)) (q (w 0x3f2167c139059e 0x1bea0eac1d103aa 0x26ba1e5c297053e 0x29c6008c030556) (w 0x236430887b50d36 0x21c46f8237113a 0x3bc0df42ab90aa 0x6fe1d584ac81df))) (q (q (w 0xca21f8c3f11721 0xca62568cb10afe 0x5b46618ce5122d 0x15344b88a0d0b9e) (w 0x245a203c3230092 0x245a20ec5cf0d3a 0x107468a816d1576 0x107c01c88de82db)) (q (w 0x17c4672816c8073 0x310c017805f080e 0xfbc1948413093e 0x1241d58401080a) (w 0x1534191836706c2 0x12bc4ed80c280bf 0x5b630887b50d72 0xc8c61f8cdf0651)))) (q (q (q (w 0x5b206cc0d90a9a 0x122c2a68323014e 0x23bc25188d282db 0x18e4545440782da) (w 0x101c38c839f0616 0x1144621441d80be 0x1074191805b005e 0x101e2a684070e32)) (q (w 0x101c00780d911dd 0xdbc48b416d82da 0x3434128812c86df 0x245c559854d0c4e) (w 0x6fc559836b0062 0xdbc23c8447095a 0xc8c007833b01b2 0x3660b6805f0a9a))) (q (q (w 0x4b606c816d11bd 0x7a433981150d39 0x175208ac54d0646 0x4540a7857f0cce) (w 0x30b41a2835107a6 0x17c06c812d0002 0x12b202fc54d0646 0x17f402b83d10e32)) (q (w 0x11a46218979048a 0xc8c02f80070d86 0x1b8c275405f8a9a 0x10ec22185fd082a) (w 0x17e2a6832300be 0x36600983ef05e1 0xd8421d84010651 0xc2c1c18389061a))))))) (q (q (q (q (q (q (w 0x17c204854d073e 0xfe467e41158646 0x17f42a240d981b2 0x36408a412d8c0a) (w 0x153402f812d0646 0x1f74153885681b3 0xebc01c83db095e 0x10142458c430146)) (q (w 0xe3c2f8844d19fa 0x10241cf854d025a 0xc8c02f843b08f2 0xb208ac0d90826) (w 0x11408a81310ba2 0x4b41c78cfd0082 0x104c6218409073e 0xc8c2a6805f01b2))) (q (q (w 0x28c5e78038805b 0x17c421d8479089a 0xd9c02484131886 0xc8c2a680d9005a) (w 0x1fac30e8864805b 0x494084803d112e 0x33f4202802d141a 0x337c1c78c430146)) (q (w 0x102409680d90826 0x1534191839f00be 0xfbc1fc8910805b 0x1fac15388648073) (w 0x122c01c8b6f0146 0x10141ed8323095e 0x127c05c86588073 0x6043ed85fd009e)))) (q (q (q (w 0xe42bf850d10aa 0xb422b854d0646 0xe61f783f9080a 0x42430889cb1775) (w 0x15fc2dd81310a1a 0x122c470854d0646 0x115c01c83db09b2 0x51201cc957005a)) (q (w 0x234a01ec4150826 0xb423084570072 0x118422b88d28073 0x1fe40164041805a) (w 0x31241ea40458afe 0x1ed434d824911c2 0x115c09882370c22 0x14540848039005a))) (q (q (w 0x17e2a68323008a 0x279c0ac8c5f0a3d 0x18543da87a90dba 0x17c42a88d70272) (w 0x1e8428a84ef0212 0x153419180450a1a 0xe601c802d08ae 0x1163238c8f09cd)) (q (w 0x115c232803911bd 0x1541f8402d805a 0xcd466289168073 0x237c22b81fd0896) (w 0xee202fc8df04ee 0xb460e858f016a 0x2e40fe89928173 0x215206cc8df08ae))))) (q (q (q (q (w 0x130c23e4115801e 0x215c42e80a4825b 0x4560a9884d022a 0x4b40d982fd0891) (w 0x12ec3ce8ba713b2 0x181c22c84111022 0x21943f8811510c6 0x332c0fb821c822b)) (q (w 0x1cb4663829d052a 0x1c2c3ae84d707ba 0x45608a8854825b 0x10c4327829118b9) (w 0x214c19688630ce2 0x29dc1994131822a 0x17041de83e302a7 0x30442e9416d8b2e))) (q (q (w 0x5b42b986510522 0x18ac2f1813110ae 0x1e6455484830bca 0x1ea43d889e71262) (w 0x217419688630c1e 0x4c608a8853109e 0x32aa066c5970199 0x2e0c096416d8b2e)) (q (w 0x214c427885d16ee 0x181c190412d822a 0x21540668863037f 0x7de4328131109a) (w 0x1d940fb812d10ad 0x21340b687c71262 0x94a096c8650262 0x218c43281318cce)))) (q (q (q (w 0x4b443087ad0c22 0x7dc3b08a8483ef 0x30620fbc11510a6 0x215c33687f1097e) (w 0x218442a886503ee 0x2a1442b412d825a 0x4ba0fbc11510a6 0x121422d82a102c2)) (q (w 0xcec304853b09ea 0x218c4ab81f6825f 0x216c42a812f0002 0x1f5c3f8412d825a) (w 0xe5442b41f78676 0x1eac4b587b50d72 0x218c30887b30eca 0x252c1dd811510a6))) (q (q (w 0x14ec00084f5144a 0x4be43281f7025e 0x165c23f8af1032d 0x1e643d4893113ce) (w 0x17ac16841f78f62 0xaa2059c0b31242 0x17dc2fc863307a2 0x20442bf86510bde)) (q (w 0x7f6432812d0962 0x116c22483310429 0x194468c85ef0bf2 0xcca10ac2cb10c2) (w 0xefc0c481910e4a 0x17046158d03059a 0xac410a8573158a 0x24c430584b110ba)))))) (q (q (q (q (q (w 0x183c3d887990f52 0x85643085970522 0x6242f087251569 0x34aa10ec7230cbe) (w 0x65a122c21d04f2 0x14820cbc263038e 0x65c10e824504ca 0x2b142e081a3077e)) (q (w 0x1ea449889e710ba 0x165c30787b10f32 0x12d45c18826838f 0x194c33888570966) (w 0x21340e385730356 0xa440fe8861042a 0x1d9409684f9109e 0x454429860f0f66))) (q (q (w 0x6ae432812f10b6 0x15f439288230a4d 0x15b20e3c1890dce 0xb8a0fec7a91262) (w 0xfa442b821598ea 0x2b142e0820907b6 0x7f40c481c70dda 0x1e643d5896b109e)) (q (w 0x279c2cb87f10f62 0x454429860f0f52 0x217410e82bb10ba 0x183c3d4893113ce) (w 0x7f42be41c78b2e 0x71c1b683bf0b82 0x165c30787b10f32 0xefc1bd87ec838f)))) (q (q (q (w 0x85610a87f083fb 0x179c21380290851 0x133c5308a490e3a 0x1eec10a40298b2e) (w 0x171c1ed802910ae 0x213c42e8579034a 0x24c44f387ab12d6 0x1e642cb81fd0f52)) (q (w 0x454429860f0f62 0x215c1f18028834b 0x170468183db042a 0x213c42e81fd034a) (w 0x24c44f387ab12d6 0x183c3d887990f52 0xa62cb811510a6 0x209c23982c10cbd))) (q (q (w 0x65c1df8ac50736 0x165c01481c703ee 0x1ea449889e7109e 0xa630787b10f32) (w 0x21841c589fb1099 0x4b427c81ab0052 0x1132014c12f10b6 0xdf4287412f8c0e)) (q (w 0x12c42fe812e832f 0xa443185a1025a 0x4b4258812e834b 0x6ae01488630b42) (w 0x2eda0e3c4b11325 0xc9c2a88ca30062 0x1e1c01886e883ef 0xc9c28681f70a22))))) (q (q (q (q (w 0x106420b81c7061a 0x16842a881a50356 0x12c4408802910c6 0x4541fa4029825a) (w 0xa601488548063 0x25d2096c29b13f9 0xc4418141a58622 0x25ac2588a8f025e)) (q (w 0x190c2cb85a30656 0x254c42d862110c2 0x430385510b42 0x217415d808310c6) (w 0x2154429848b109e 0x45426680290956 0x1d940188a84825f 0x6ae1ff88628063))) (q (q (w 0x71e21783971a35 0x6aa0fbca5d04bd 0x214c097884d065a 0xe640cd412f822a) (w 0x252a0cdc5970bc6 0x2194252849d1266 0x4bc42b88550052 0x4be4a988648053)) (q (w 0x12d43c481cb1379 0x1e640e182b10966 0x1c544f3893102da 0x21743b4875d0ec6) (w 0xa442c84f1109e 0x5b63af891d0b2e 0x6ae271826d0895 0x6ac10ac4bf0fe1)))) (q (q (q (w 0x219433482f302c2 0x6ae42a845f1022 0x12d410ec96b1a2d 0x2a403684d50ef2) (w 0x213c42e859702da 0x2164000885b09e2 0x214c24a88610052 0x21340d58857022a)) (q (w 0x4be42a812f065a 0x3cc4a582150085 0x215422d893310ca 0x1ae4018416d8802) (w 0x214c018c7b50f66 0x18440b68857022a 0x218a0b6c12f10c6 0x5b20d5c12f1316))) (q (q (w 0x21920b6c1ab12d6 0x18420b6c16d0cda 0x25ac09788630062 0x214c0b688570356) (w 0x1d941ca4031822a 0x1ecc1ee86b912d6 0x185425787b50f56 0x218c08a8853092a)) (q (w 0x5b60188861025e 0x2c6c2cb83c30cf5 0x13c406681a10386 0x2184014885910ba) (w 0x24743da87150062 0x1ea449889e70f56 0x4bc43187b10f32 0x216c19d844a819b)))))))) (q (q (q (q (q (q (q (w 0x218c30a845b019a 0x21540b68857025e 0x5b442b8855042a 0x5b624e818c819b) (w 0x116c07981610709 0x2a441888570ce2 0x1ecc4b5876510ca 0x334426860f0f56)) (q (w 0x215409788630062 0x454429802910b2 0x2c24326402990ba 0x13f441e858d0252) (w 0x12944ea40318ba6 0x17e426e8448819b 0x45632686530bde 0x4be19d845b137d))) (q (q (w 0x10c40578bcf12b1 0xa1c1b18049025e 0x133400085170676 0x12941fb800f0596) (w 0x19c422d8ac90762 0xb9c4df864e825f 0x636338855f0b32 0x193c05082a301a5)) (q (w 0x2f44df844f0bea 0x26fc2b040a18832 0x63402d88170142 0x3cc0078a6d06c6) (w 0xfdc25283b1013e 0x1614338845b1592 0x200a050c58b025e 0x1ea44f389310906)))) (q (q (q (w 0x27c26689590c1e 0xb2c2c280cf1592 0x284198812f0962 0xfdc22d84a509c6) (w 0x200205ec1e90ce2 0x7aa069c8030ede 0x18ec16d82ed05be 0x2f4014814901a6)) (q (w 0x16c4050833d00fe 0x162c07883cd025e 0x129456484810b0a 0x116c3388381013e) (w 0x256203fcce90ae6 0xb9c05385991136 0x2a3408a82910ba6 0x19c416584cd066a))) (q (q (w 0x1fea050c07f08b6 0xb9c5b0895918ba 0x194c4a382910ba6 0x2ccc04f84a51592) (w 0x3c22d807f0142 0x1fe33882cb099a 0x19c40dc409f806a 0x187c03f809f11be)) (q (w 0x27c46f81e908ce 0x1ff204fc07f0ce2 0x1fc0c080a19926 0x88418e85610c66) (w 0x118433884a30ba6 0x8a44da40bd813e 0x1fc23080a081a7 0x286338809f0946))))) (q (q (q (q (w 0x45623083af0881 0xd3c0b08ce709d9 0x4be23084a30ce2 0xb9c45781e30c81) (w 0x10f4275864f002a 0x132c01e82250c66 0x156c03d822901a6 0x180c200883915ae)) (q (w 0x28408a812f1582 0x1184251807f0ce2 0xaaa01ec0bd013e 0xf405e807f0b6e) (w 0x1b5c16387ca80f7 0x3c446a81110f72 0x21ac41b8c930146 0xb2c03d80cf025e))) (q (q (w 0x1184251807f0ce2 0xf401480bd013e 0x33ac43c84ea807b 0x312c08a8415007e) (w 0xf41cf8bdf075e 0x27c2518461017a 0x42c52f403d8ce2 0x1ee23984b6807f)) (q (w 0x8c2ba868f0e41 0x28a203fc50109fe 0xb044928931181a 0x186c34681ee813f) (w 0x279c4988ca48143 0xbdc59740bd8b2e 0x1c458740d3801a 0x7c44b5891d16b6)))) (q (q (q (w 0x17a42f58239040a 0x305c3448a970d62 0x13c1ab8111015e 0x237449487da80e3) (w 0x494550821f0422 0x4d409c82650052 0x221c24a82a51052 0x230400088d70ba6)) (q (w 0x17ac538870c81e3 0xaec148899d05a6 0xa6405e86d4822b 0x1f41ec412f8576) (w 0xd241aa84b10b5a 0x21cc51681810ffa 0x18ac319819d063e 0x61c10b848b0bde))) (q (q (w 0x2374333813115b2 0x20a40848129025e 0x53415d800111ae 0x143c2fb864c80fb) (w 0x4be2bf854b0cce 0x4bc098848b0229 0x6620a4c8c11a4a 0x53416580b104e2)) (q (w 0xfcc022418d8cd2 0x4bc2a5813105f2 0xbe2097c8290afe 0x6664148649008a) (w 0xed4003832f19f9 0x192c271858514da 0x18842f784010002 0x6ae334855708ce)))))) (q (q (q (q (q (w 0x1e040f6815b06d5 0x97c28f8a41076e 0xc540cc833107a6 0x18842fa81ab05f2) (w 0x13c42ab84670802 0x235c0c6812f11aa 0x4be334814d0002 0x80c05e870b03a5)) (q (w 0xaec00088d711ba 0x26b4590863e817b 0x155c233856b0802 0x7b410080490fb6) (w 0x199c0a6815702b2 0x1d436a41598212 0x4bc0d58159062a 0x4e401e88870aae))) (q (q (w 0x446b88d509e2 0x193a03ac40108ce 0x1d43d784a304aa 0x119c31085ef0be6) (w 0x235c46a80b1160e 0x1d62ab86670002 0x6bc43481871941 0x63409783f3008a)) (q (w 0x15fc09884a305f2 0x199c41482bb00ea 0x53401e88870aae 0x1d600088d70272) (w 0x1d603a81e90051 0x282097c2710c51 0x1be435b89d30e1a 0xa6c44e88d9049e)))) (q (q (q (w 0x296c2ea40a1814e 0x2a241aa877902a2 0x10cc27788c10726 0x1454287848b0622) (w 0x4245f9857f0262 0x4bc14d80a70142 0xb2c333800111ae 0x522050c557029a)) (q (w 0x143c2f886210866 0xd5c098857f0a2a 0x4e40a6807511a6 0x235c2ab86670142) (w 0x45403e412f8002 0xd5c098848b013a 0x4e40a6807511a6 0x4bc00088d70142))) (q (q (w 0x199c0b3881a80fb 0x27603e80290ab2 0x8c404e82cb07a9 0x2f1a04ec109013a) (w 0x28603e8029032a 0x1fcc0b3825d098d 0x156433380a1086a 0x28604e807d0052)) (q (w 0x15dc0b8813f0f1d 0x196c15685f5043e 0x20a40b384c7035a 0x2644097c5590cce) (w 0x28403e8029013a 0x274050812f0536 0x67204ec07d0052 0x161c10f818118ee))))) (q (q (q (q (w 0x194c31986350b0a 0x156433388290c9e 0x140a050c07d0052 0x1d3c53087730626) (w 0x4be25a8bcb1496 0xc5c3a787730a05 0x4242b9812f136e 0x28c15d8b7b0c9a)) (q (w 0x131c2de85ef02c6 0x2364278829b02ce 0xa42ac8667113a 0x230400088d700fa) (w 0x122c03a88d3013a 0x602050c2910142 0x18cc047812f87a2 0x28446a8ad90bee))) (q (q (w 0x1f401486670522 0x2eac012850c8143 0x199c2fb8633011e 0x2502012c57f0ab2) (w 0x30c06f8a8f003a 0x1be435886990ea2 0x2a426389230726 0x17c40d2850c8263)) (q (w 0x13e446088d30262 0x15fc0128b0d0916 0xa42ac80750cce 0x96050809d00fa) (w 0x2dec1898317074d 0x1f605482bb12ea 0x227446c8131892a 0x1d4469809d1182)))) (q (q (q (w 0x9601288d50142 0x16dc0128065110d 0xfa41728a68804b 0x1ff2032c597040a) (w 0x189403287db1106 0x235c414864f0bde 0x19ac01288dd0002 0x2d2c2e3406581c6)) (q (w 0x174a03ac3e9182e 0xa44698065021e 0x151c1d987da80cb 0x20a408785970ffa) (w 0x235c01288dd0052 0x234c071866b0002 0x19601e80650916 0x2f204ec35d0e75))) (q (q (w 0xa403288870272 0x196012800111ae 0x1f408a80f111a9 0x23040f488d3092a) (w 0x1940b3889d11b2 0x1574263407d8522 0x4940b140a180ca 0x1f444340bd8a72)) (q (w 0x9405080bd0ba6 0x59c661806502ce 0x1e244de407d80ca 0x247c48e81ff0f2a) (w 0x1c8c688869706fe 0x286278859713d2 0x205458d8cd50fb5 0x230205ec7150ef6))))))) (q (q (q (q (q (q (w 0x11c1dc869f00da 0x1f6c09a833102de 0x20545758b1b03da 0x1c543bd876503a6) (w 0x23643e487c30f8e 0x23742788597113a 0x14441ac8c4e808f 0x4942e281630a5a)) (q (w 0x3102036c1670aa6 0x1e9405d8007005e 0x58c12c823f0aba 0x17940db80a10212) (w 0x227446c80470cbe 0x235c15d81670b2e 0x2f2003c8dd0002 0x57c3e487c3027e))) (q (q (w 0x424091823f0142 0x18f4130825b038a 0x1ff403688d5000e 0x20a444e88d90576) (w 0x9446e800111ae 0x19ac443806502ce 0x1e03e866911a6 0xaec16989970141)) (q (w 0x2364084812511aa 0x221c00088d7113a 0xbe0e2829111a6 0x2922023c5530a1d) (w 0x11c46a806d8f12 0x279c49887991a22 0xb4c2f0870b0e22 0x236429882bb06ea)))) (q (q (q (w 0x446b8597113a 0x344403640a182ce 0x1c444f389310f32 0x165c15d82d30e16) (w 0x10dc627406d89e2 0x3c402385150be2 0x179446a899d0aa6 0x227446c837500da)) (q (w 0x59c00088d70b2e 0x20a4273802f0142 0x234c00382910c8a 0x1f433588870cd2) (w 0x1e01288dd00ca 0xaec0fd402f821e 0x2aa023c237036e 0x236402388c107da))) (q (q (w 0x235c0f488d3113a 0x1c01788870002 0x1e01288dd00ca 0x3b43ed895514a5) (w 0x128c4dc82910ffa 0x30c444340258cda 0x139446b402f807a 0x18cc18881811096)) (q (w 0x193c11085730bde 0x2b5c01783471966 0x19b425188d508c2 0xbc5a889b8805f) (w 0x221c33684a30576 0x16b4273402f807a 0x1a6c4b585db0166 0x1eec3da87ab03da))))) (q (q (q (q (w 0x20a417c83f30c22 0x19b42bf803d110e 0x11e00388df0522 0x18cc0978a670ff9) (w 0x23040238b0d0bee 0x10626680410cda 0x3443d583930b99 0x20a407680a90c22)) (q (w 0x230417c848b0522 0x1ff400388df0946 0x9401440478082 0x237c01e8887159a) (w 0x3fc0c04025800e 0x344047854f043e 0x18d401287fd01da 0x1040238b0d0c66))) (q (q (w 0x1c46f866d1052 0x34410c856a804b 0xbe404781871052 0xd1c3368ad90d42) (w 0x1c46f857f004a 0x1060bc8028804b 0x96a023c5d304b5 0x49401440658bfe)) (q (w 0x23e627802880db 0x26ba050c1750051 0xc2c4d940ab8d36 0x2fe2059c3b90612) (w 0x1e1a05ec4c50986 0xcf42088c3f05fa 0x38e1608a5881a3 0x17542ef82130b69)))) (q (q (q (w 0x14c0e480f681e3 0x1ed438a869b05a6 0x29c14d86110f76 0x3de00088d680a7) (w 0x43e200854d10d1 0xd5a066c66d0199 0x183c3d187b5045e 0x4563ac874708b6)) (q (w 0x1c43b38a6b179d 0x100400c87a3009e 0x13e3ac83b9080a 0x26941d080af166d) (w 0xd5c088876f1086 0x4961c8876680e3 0xd8c0248bf9001e 0x1c408a8145009e))) (q (q (w 0xee44a988bb0eb2 0x30fc092404f8052 0x4961dc89531176 0x12f405d8d1f0a7d) (w 0x1efc0248125009e 0x19b4079800f04ea 0xb7415d80b1022a 0x22ec03887a3007a)) (q (w 0x1d643cd83b912a6 0xcc4133404f8052 0xb7415d8613009e 0x1e6c03887a3007a) (w 0xee44a988bb0eb2 0x182449c404f8052 0x334c02141258a82 0x1e8c0078401065e)))))) (q (q (q (q (q (w 0x1d64027811500e2 0xc3c092879b0052 0x10e1dc89531176 0x15fc2a6819712dd) (w 0x10e18783b90086 0x19b4078404f8eda 0x10042ad876d0702 0x734007832f0762)) (q (w 0x13e02783090772 0xc2402781070ed9 0x20fc1ab404f8f1e 0x8a4029881880e3) (w 0xc2417f87470772 0x3c42ad80fa81e3 0x212c2b981930772 0x24743cd898d022e))) (q (q (w 0xc4418486110f56 0x169c34540f18eb2 0x15ec5cf87830966 0x3ec1cd86d881f7) (w 0x19bc40c81c30d6a 0x1d1c0af83b901e2 0x279c3da871505fe 0x1ecc3b287a91262)) (q (w 0x24744c681a909e2 0x1e6c42586110f56 0x1d6418488490622 0x1362078c04f0f46) (w 0x1ad407d839b074a 0xa407886550386 0x212c4c680710352 0x1d1c0af879b09e2)))) (q (q (q (w 0x1ed438a831105fe 0x24c44f387ab123a 0x18443d987650f52 0x212402787a30eb2) (w 0xc241dc81cd0612 0xee44a98848809f 0x1e3c184804f108a 0x1c61378518809f)) (q (w 0xc2402781071091 0x1db4021878e809f 0x9e402586fa81e3 0x1eec4cc801905de) (w 0x1240b981ed0456 0xbfc3a383b9179e 0x6630987ab123a 0x28c05489e51049))) (q (q (w 0x1c544f381c281f7 0x6430987b50f52 0x1e6c45d80fb09e2 0xee40e6855b12a6) (w 0x13f43ac81030202 0x3c440c876d009e 0x156403840198f1e 0x12407d8bce80e3)) (q (w 0x40c080804f02e6 0x1c445d88290452 0x641dc855b0772 0xd5c27589e481e3) (w 0x1e8c02784fd1052 0x211207dc029007a 0x3ec4124115810e 0x3c600c876d01e2))))) (q (q (q (q (w 0x454054882f06ad 0x156c605817281f7 0xa411480711176 0xee407880a901f6) (w 0x1d64081810102be 0xf43d1804f09fa 0xa200cc76d0032 0x13ac21f407186ae)) (q (w 0x11642a5855900e2 0x2e8a038c667147e 0x22ec185843b0916 0xee400c830d00e2) (w 0x1db402782eb0f46 0x1c63c784570f1e 0x1d9c0578c0b0165 0x60402189531176))) (q (q (w 0xe241c1838f00e2 0x10e1dc876d0032 0x10c22d80830f45 0x22ec3b382ff0e8e) (w 0x1c40c083b912a6 0x641c48383071e 0x156c01440438eda 0x3c60b38a3c8167)) (q (w 0xa41ab846b0f45 0xc2c1dc860701e2 0x1db41c78181061a 0x10c00c83890706) (w 0x3c620081608087 0x32200ac0150031 0x12fc05e40198482 0x32608385d8817b)))) (q (q (q (w 0x11204cc09b0131 0x86c01440458c92 0x3ee08f80288137 0xa2080c20f0051) (w 0x8a40144103844e 0x4562a98028820f 0xa208fc55d0051 0x155401441258a9e)) (q (w 0x4fe2a18028825f 0xa20a2c5490051 0x9a4014414984de 0x17602e802882b3) (w 0xa202bc0570051 0x50401441238246 0x50e0a180288283 0xa2090c1210051))) (q (q (w 0x16c0144127824e 0x56e0b3802880b7 0xa20afc1770051 0x5340a3402982e6) (w 0x5860a68274828f 0x20c20a6c14d04e1 0x1d1c04141678152 0x22ec038876705fe)) (q (w 0x1fbc3d140438086 0xe241c781810086 0xc3c4b780150706 0x10e3b683b9009e) (w 0x301a027c06d0a21 0x14c5e787b50042 0x14e053829b0c22 0x2a0422983490899))))))))) (q (q (q (q (q (q (q (q (w 0x1454287831f0be2 0xddc5e5838680e3 0x1600286bd018e 0x5f426983df00d1) (w 0xe8c182800514c2 0x1be43a88a8f146e 0x1a0452589230d46 0x248a002c0af05d2)) (q (w 0x2bc00280df12b6 0x91c2f58980800b 0x760108023003a 0x1b044bf86f50465) (w 0x30c00e800501ba 0x1605783930d62 0x74468b84b50cc9 0x1bd409b8a2915aa))) (q (q (w 0x1b04492893112fe 0x7616080af0d7e 0x4ec01481451205 0x4dc5148107026a) (w 0x333416087010043 0x42414d88950d1a 0x29842d2866481bb 0x37e54783a308f6)) (q (w 0x37c3a987070041 0x12408480dd0f86 0xb0452580af0186 0xa6c44a868d199a) (w 0x24c43a880de8043 0x106a06ec6f10df2 0x244c59589870746 0x374126868f0042)))) (q (q (q (w 0x292c3468ccd0582 0x1f2406f4021815e 0x37637f870712d6 0x19ac06fc1490fed) (w 0x4482888d11ae 0x5bc5b2802082df 0x374514813b026e 0xb0404182370536)) (q (w 0x8614b829f14c6 0x24c451481d10cc9 0x11ec3a987490e0e 0x31c1bb837108ea) (w 0x2bc00e802101b6 0xa7c53182c10d76 0x214269401d852e 0x863528a6100d2))) (q (q (w 0x36c010839d09b1 0x1d4c4b586c50ebe 0x742f182830852 0x1aec14f80af0186) (w 0x7445308664803b 0x28a449583130bc6 0x24c41268a8f146e 0x1abc4e9896b124a)) (q (w 0x1b1c160801d0d62 0x8dc525868114c6 0x7614f8297015e 0x86485800111f9) (w 0x33c0438a2b112d 0x336c4eb89b680d3 0x740024085846e 0xbd2042c085003b))))) (q (q (q (q (w 0x12fc3fd408782b2 0x5ec22540dd9182 0x10a09bc4b10bc2 0x6f41e783eb0f6e) (w 0x18243a6853b09ea 0x50c05f413b8676 0xcf45cc40bf867e 0x47c0ad862682df)) (q (w 0x2744574819082e3 0x12c451741739262 0x2820bac1390ee2 0x8ea050c041186e) (w 0x18e0fc86a900c6 0xce20bbc11f0699 0x4400a41798272 0x5045a7400b8016))) (q (q (w 0x5c0214011827e 0x1274006c00d0026 0x12f445f4013894a 0x5e01e8884802b) (w 0x1140bdcc791829 0x5f6005812500da 0x6062c681210a1d 0x63a0c6c46d0579)) (q (w 0x18443da86b90006 0x6460018082831f 0x143c18885ff03ed 0x122c08241938a2a) (w 0x65e4878082832b 0x1020ccc8050321 0x1f6a0d2c10300ba 0x5a43c241ab8206)))) (q (q (q (w 0x6b652581f282d3 0x6be27a853b1449 0x6de00589c708a5 0x4720dcc23d141d) (w 0x15c434080c10d8e 0x18e03186608183 0xa208ec49f0019 0x1020dec06d024a)) (q (w 0x70e02d812f024e 0x7162b4856508dd 0x72616081d50cc5 0x6ca0e6c4b50511) (w 0x74600587871766 0x30fc54080d10a49 0x13dc04c41e388ae 0x30fc13b8099801a))) (q (q (w 0x302420884eb0516 0x7a620884591682 0x7a20f5c4c30019 0x7a624586070002) (w 0x1b220f7c45f10e5 0x26208ac115024e 0x13ac1458277063a 0xea422c8b411812)) (q (w 0x26630380010822 0x90a0f8c14d0b31 0x3208fc2fb023e 0x19b41fe80f3002a) (w 0x222424a8884802b 0x7de34882fa81e7 0x224c3e983e500e9 0x148c335833680eb)))))) (q (q (q (q (q (w 0x1fcc0f480f3092a 0x1dbc3e6801e83f3 0x122c24a84a9118a 0x148c5b0401f8cd6) (w 0x7c24a86070292 0x1fcc0f480f303f2 0x7be30381ee803f 0x31c447141f98cd6)) (q (w 0x16cc00088e503f2 0x19ac00f80df1186 0x7e3f981e901e6 0x7c0fb848b0131) (w 0x202c00581e2803f 0x23b4212801f01bf 0x7e00f8917003e 0x245a079c6090685))) (q (q (w 0x1fcc0f1c895007a 0x133408f41e9803e 0x7a408fc45d0c0e 0xf406241f7803e) (w 0xbea0fdc01f03d2 0x7dc0fd84cd03e2 0x233a00fc01f03d2 0x1a1c0258457003a)) (q (w 0x1fa462a87690d72 0x242c00f880b01d6 0x1f5446741e99172 0x76689801c83e3) (w 0x202c07587e918aa 0x242c00f81e903e2 0x75a0f4c9131172 0x73e16081cf15e2)))) (q (q (q (w 0x75e467845703e1 0x14ac54083d714f9 0x13d40d7874d0302 0xcec0a2860911f2) (w 0x75c40580850016 0x22e4485801f03d2 0x233a0ebc91711da 0x6402141e981be)) (q (w 0x484093819d03e3 0x1dc039814b0052 0x4bc07581030126 0x23e43f4853307b6) (w 0x2144058c5509b2 0x22e4485801f003a 0x23b448981e90016 0x2fea081c91703ae))) (q (q (w 0x136447c83db024a 0x242c45c801d010a 0x41c06f88cf003e 0x23b448b82cb1a0a) (w 0x1fcc44a40df8206 0xac1cb83048207 0x297c214842f09b2 0x1ae44e9896b0ed2)) (q (w 0x40a015c0af0d62 0x2a0459140df81be 0x279c58f880b1206 0x23e411b8c010de2) (w 0x29c48b8c3f00be 0x160a090c91301be 0x135425a8a610056 0x22e4467801d1706))))) (q (q (q (q (w 0x300200ec01f1216 0xae4e9896b149e 0x484476801d1225 0x6c4481401d81be) (w 0x17c47c8a811646 0x16dc06f880b187e 0x245c053812d003a 0x2c139888280bf)) (q (w 0x1fa40158a6e8243 0xa44064812111f2 0x2bc45c890b000a 0x245c6828895003e) (w 0x17c46780df11da 0x40a002c80b003a 0x160f180050596 0x20f200ec00b0339))) (q (q (w 0x2c273402b8016 0x37e00581e680bf 0xea081c00b0f0d 0x2c08c403b8016) (w 0x486005834a8233 0x3ba093c00b051d 0x2c16440ef8016 0x676005826c825b)) (q (w 0x271a022c00b0089 0x2c06841b18016 0x163f980048017 0x3002068c19d0629) (w 0x79e58f81d79056 0x1a6c3838139007d 0x7a60a48b60807f 0x4e43a987810369)))) (q (q (q (w 0xf40a6403f807e 0x117c208828c836b 0x1d244fb888a83ef 0x17f41988429022a) (w 0x181c226844b0816 0xee4000888d08be 0x2214057899303be 0x117c0f487f503ee)) (q (w 0x12c404e41158c0e 0x2214057811503f7 0x22242cb87f503ee 0x181c00081e9111a) (w 0x214468411588be 0x5245eb817711f6 0xc3038897121e 0x47c08a88ef022a))) (q (q (w 0x45600f80050fe6 0x181c5d381f50131 0x33a04cc41108be 0x200a08ac1150fe6) (w 0x75c59d41498002 0x8dc0f3880082ef 0x19ac0a641d78aa2 0x5220f3c6270c42)) (q (w 0x33c04c80a703ae 0x266303845f03ce 0x23f4463808511e1 0x2312042c0030002) (w 0x5dc00188f3007e 0x33c04282370b2e 0x211c09c80e0810b 0x2bc46288c70222))))))) (q (q (q (q (q (q (w 0x79c2a88099010a 0x21622f86070002 0x292a04cc23702ed 0x8dc30b8a630316) (w 0xb3c16082bf0006 0x12c421141498b2e 0x243c0a4417799c2 0x448281770de2)) (q (w 0xfa0a4c0a70c0e 0x165c0a488d1015e 0x40428905121e 0x1400f8003019e) (w 0x38404c401f822a 0x4e42cb8111108e 0x18940da88e511c6 0x7c17d894510e6))) (q (q (w 0x1422f86070002 0x141200fc115019e 0x24743cc86970602 0x1c4425a84b316b2) (w 0x43415b86190e1a 0x23c416a81110dfa 0x8dc101817911fa 0x23da01fc2bb0006)) (q (w 0xfc042c9010162 0x794062403f8576 0x214000817911ca 0x5345eb82bb007e) (w 0xb2c22f86070002 0x7e00f8005022a 0x55c1b583fb07c9 0x1e040ec86dd0092)))) (q (q (q (w 0x13bc28a851d0212 0xc7c2cb8a250b16 0x7c2db8068807f 0x237c002c7f3000a) (w 0x21604d801c803f 0x124c08c802b1979 0x26e0f080e88133 0x14003c00711c1)) (q (w 0xe40064005803e 0x15c021401f99be 0x17dc60a403980b6 0xc37d405b961a) (w 0x2a8c2ba89628163 0x7245d484730fda 0xc14b80b101c6 0x1ec43cc87a91262))) (q (q (w 0x1430887b50e0e 0x7540e740b1834e 0x24c43da8707046e 0x18443d887990f52) (w 0x20c46040e1800a 0x43652586ba81d3 0x9c37d81a91a01 0xc11b8a1f0496)) (q (w 0x4560d18c9a8223 0x3e439a8ae3081d 0x1caa08cc11b0d8e 0x120a4c2090dde) (w 0xf4447405380a6 0x15a42b2890f08de 0x55e01e8886829b 0x23420bbcc3b1131))))) (q (q (q (q (w 0x55c4704017802e 0x216080808482af 0x5e62b1856719b1 0x520bdc12502f5) (w 0x298a00ac4550946 0x1a9c07a41a9831e 0x2aa07ac0050272 0x183c44d87b5034e)) (q (w 0x129c08e40ab800a 0x6360c684d4823b 0x29141048b810b91 0x1ecc3b2857d1412) (w 0x1430a87b10f32 0x62437686e70dca 0x18543d9876519e2 0x28240c641a7800a))) (q (q (w 0x1b341f180f91656 0x46c08c86c70d96 0x2ec4124824b004e 0xa5c31782390d36) (w 0x1ea43d587b5034e 0x1430a87b30eca 0x298c0c78004804f 0x12dc206847081f3)) (q (w 0x1b4418387410e6a 0x3f409e86cf0da6 0xf1415f856d078e 0x18543d489310f56) (w 0x3e43178239000a 0xf8c4134027804e 0x38431684b50b86 0x1c1c04f81c91752)))) (q (q (q (w 0x1e643d489310f6a 0x167c00286150f62 0xe6c4b140f9804e 0x2ea407085c30fda) (w 0x1ea449887b50e0e 0x1430a87b10f32 0xb0431686630b3e 0x167c07c80e181c6)) (q (w 0x18543d48931004e 0xf2c44d4027800a 0x8dc00280a719b6 0x8e414b824a81f3) (w 0x1b94504819e8233 0x29c67881190dce 0x1a6c3d987650237 0x4f600286150f6a))) (q (q (w 0x336c4d280b11135 0x18543da869b014e 0x234a058c237000a 0x5c461418d82ae) (w 0x9c09e80b0833f 0x72431883a68163 0x24c43da869b046e 0x1e2400286150f52)) (q (w 0x18543d887990b3e 0x167c07080a7000a 0x1ea449880270162 0x142013c0050c2a) (w 0x1ed435c8bcf03b6 0xe2058c0050c2a 0xd9422483690832 0x182422d848501e2)))))) (q (q (q (q (q (w 0x9a070c33b028a 0x3c463402780a6 0x464111413d91ae 0x1a6c35c870701f2) (w 0x269411b86150f6a 0x19c06d40f9800a 0x1aec53080c7092e 0x1ed4362818f0162)) (q (w 0x72431680050c2a 0x24c407c8183013e 0x29c00286150f52 0x12c41e080fc813f) (w 0x239413d880281b7 0x36c0e440f9911a 0x4640c78a630582 0x1ea4498869b014e))) (q (q (w 0x4fc00286150f6a 0x27c0c680f90676 0x9e0298027019e 0x1972029c00f1199) (w 0x1cd4498840b162a 0x182430787ab0f52 0x23f446c82370676 0x9c2b485650ace)) (q (w 0x2aa013c003000a 0x9e013809f814e 0x1c1c0858151179d 0x29c30889a50f6a) (w 0x36e001800511fa 0x5540bc8d2f168d 0xc08c8bcf1256 0x1e643d5891d0e0e)))) (q (q (q (w 0x8dc34d818b0f62 0x42430887b5105e 0x36c0538005134a 0x39a04fc09f004e) (w 0x1d3419283d7098a 0x42c18d88fa81b7 0x23440578a5f105e 0x1c1c48788bd0b96)) (q (w 0x1430887b50d36 0x9e013809f120a 0x9e013809f11c1 0x15b408881150235) (w 0x1d94498869b0b2e 0x8dc09987990f66 0x1ed438387a913ce 0x27e00286110f62))) (q (q (w 0xfa40a440f98006 0x159c1c68b47156a 0xde40bf81850aca 0x1ea44f385b701f2) (w 0x1430887b10f32 0x2ac0ed86fa81f3 0xc00280a70232 0x18443da86b90d36)) (q (w 0x1ea449882d9000a 0x1ed438382370f62 0x3f600280a78c22 0x45c18c87171569) (w 0x159c4798bc91096 0x158c1bc83730aca 0x3e4067802d01fa 0x1430887a913ce))))) (q (q (q (q (w 0x2c207cc027083e 0x23241c680af07d2 0x1ec43cc85b7013e 0x18443d5896b02ee) (w 0x29c013409f800a 0x99457540a7800a 0xa4406488f30163 0x2324447865f18ba)) (q (w 0x33c05385690aca 0x1ea449889e7013e 0x3e401380050c22 0x279c61e80f4813f) (w 0x27c00286110f52 0x112a04fc7f3004e 0x30fc22b80bd0016 0x6a2005c00f0ffe))) (q (q (w 0xb6400280af0232 0x1ec405782370156 0x24c43da869b0e0e 0x2c0cf86110f52) (w 0x534473400b800a 0x1ea4498800b014f 0x1fcc0c680050c22 0x2372002c027013e)) (q (w 0x243c07e400b804a 0x7aa002c005004e 0xad40904027898a 0xcec22d80dd013f) (w 0x221a055c00f090a 0x2212057c88d01c2 0x221a05ec887001e 0x13142254035806a)))) (q (q (q (w 0x35c24f811d0206 0xcec04f40c988ae 0x116c0a2809f890a 0x106444840d7897e) (w 0x116c30483250276 0x3fc14889c281bb 0x4c08240cd819a 0x32207ac93301c3)) (q (w 0x126406a40c9987e 0x140dc40f98852 0x276207fc01d01fb 0x2e422b812f1866) (w 0x1403684110646 0x164a085c8e10207 0x338435684b10662 0x245430a87a90b2e))) (q (q (w 0x9dc0a783248223 0xb40888905001e 0x1ea2085c10b11c2 0x1854088c2bb02e6) (w 0x45e23088a4822b 0x14b208cc8d90149 0x46444385d302b2 0x28342fe811711a6)) (q (w 0x40c0368323025e 0x1f2a081c0050216 0x47400f8aed182e 0xc8c05c84570146) (w 0x1460e8c3f04ee 0xc1d38ce0803f 0x1ed435c801e822f 0xa9c3ee401f8c2a)))))))) (q (q (q (q (q (w 0x40c00f810a8237 0x237452b8886803f 0x292c01b81f28243 0x95c093403782ba) (w 0x324408e800d16de 0x1f6c07580370092 0x4ac01582c700de 0x14ec0d785dd0212)) (q (w 0x45c46b84f51982 0x4842e98cf11672 0x1c5444e88d90ffa 0x24c43da86dd0d72) (w 0x18543d987650f52 0x7c081802d11ba 0xb600283230216 0x234c0818b170015))) (q (q (w 0x42c00f802d031a 0x140ad808e8017 0x11640b780b8803f 0x362016c0050c0e) (w 0xb4005c0050016 0xde3048340805b 0x1b4336812500b5 0xb4003405b800a)) (q (w 0xa940c3400b8016 0x165c1d6402d800a 0x14e02988dc811f 0x1a0c00288ad0325) (w 0x5d205ccc150bee 0x1cfc00e40d98576 0x23c09c81ba8207 0x133c5c6408f8b2e)))) (q (q (q (w 0x42e2cb8ce1096a 0x1ea449881c50105 0x232405241178c22 0x3fc00641218016) (w 0x3fe3a685a90b56 0x48600181170241 0x2344002800b0525 0x65a093c00b110a)) (q (w 0x223c04141338006 0x49c099812d0277 0x49e00280030242 0x292c50b8a611929) (w 0x4040e180ba827f 0x8fc130800b003a 0x5640368259047a 0x4bc0c04101800a))) (q (q (w 0x23442e9852d0202 0x14005806d02b2 0x52600588d08203 0x17740378421028d) (w 0x3ac30283cf0b5e 0x1bcc19281af0a76 0x1f6446084f50e9a 0x2ce4085813f118e)) (q (w 0x232427c848f092e 0x1ed435c87a90ff6 0x1ec43cc87b30eca 0x52446681010c2a) (w 0x2c0938121110a 0x1352037c0050006 0x1bc6788b39074e 0x1ed43d986b90eca))))) (q (q (q (q (w 0x233444281010c2a 0x48400580031192 0x406099806f824e 0x10bc188812f009d) (w 0x564130852d0146 0x1b424a813b0ba6 0x18443d5896b000a 0x484037810102d6)) (q (w 0x17f4038406f8006 0x1b448b857f090e 0x14489854d11be 0x31c026810c80e3) (w 0x1a54588897504fa 0x12d436f839d072e 0x2d9424a84d509b2 0x2102026c2bb0e7a))) (q (q (w 0x1c402687691a26 0x233c24a880b1216 0x1409640718016 0x22544898917018f) (w 0x233c054800300e2 0x303a038c06f0016 0x8c5c18a8f0e62 0x125406180511a26)) (q (w 0x1da45c18c0e8203 0x40435b86b90e26 0x4041ee81cc8203 0x2d9405484951252) (w 0x2c46788950576 0x174c48b410b9216 0x2a3c188804f0a5a 0x1fa462a875f12d6)))) (q (q (w 0x233c0ac81a5092a 0x14097806d0016 0x1c403780030216 0xc7c54081b68217) (w 0x43600285110c0a 0x2a3c5e28cf11441 0x25ac35987651a22 0x1c3438787131262)) (q (w 0xaec0e98b650e16 0x242c27c88950406 0x2c46780710216 0xd4c229412180de) (w 0x240c2cb81fb089a 0x180411f810d0a76 0x2c46785f50bfe 0x10d800a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,67),(2,53),(3,2040022),(4,4169401060402500108305),(5,1876181),(6,14631420108),(7,15101255893),(8,9076883578784056729640),(9,139103322218702),(10,9335137992517187461333),(11,123709285892160),(12,1139516821147476115),(14,12483674284),(15,1121531562515169320),(16,8053940326),(18,1139543212245655766),(19,122609976574111),(20,8560081975006121230376),(21,106115691282591),(22,1153060609002873019),(23,9335137992516650573945),(24,633901773121696923445282201652),(25,1085494519158989007),(26,1013427578130604096),(27,1040449725517127839),(28,9799016488),(29,896324638145159302),(30,16980385985),(31,344405636869949342375860748467878062530598),(32,8560118009300698333224),(33,9798992004),(34,626470506219318860588716105780),(35,9334921797192131969076),(38,7139685511094301185391239211851796),(39,8560320698773867495464),(40,297259566712823812),(41,131956495745108),(43,9195020328),(45,9335137994716412084264),(46,9731907624),(47,139100905914420),(48,32040297616812779986288679),(49,1000352277245615175449973170214),(50,1022420481855356980),(52,16711024704),(54,125905154768936),(55,15368921185),(56,136354810691681),(58,594269252609481776669936394260),(60,13209336992383881748558),(61,1576327495988011086),(62,1153060609539620916),(63,881447463852278570839091478537),(64,16107708528),(65,544993835538358338),(66,106115355779112),(67,77378373754336014173110312),(70,62871669612198455084646532),(71,62129319714857),(72,127008962281605),(76,633901773564526867605167014047),(77,8191210148874717225114),(78,4058720597063177510932),(79,8560329705425112596695),(80,70126183868674899044253736),(82,66527567814721),(83,25636462688),(85,1044962122244218964),(86,1441218405574623277),(87,1013415476120256552),(88,1612349146651205695),(89,16175145000),(90,117107988783156),(91,117107988668468),(92,462837193264354095103097466868574800322622),(94,123707943714880),(95,1071984270166253608),(96,89464200297563466299129877),(98,16913473761),(99,139104396026049),(100,1139528917520212116),(101,5111721882547674315206581160149139),(102,96723400707166699655897153),(103,16107044928),(104,5132024102819174781987519360303312),(105,72846340952475784269037701),(106,6896281737547621379734303440125972),(107,1040455223410417704),(108,13909817927300926677033),(109,72544072604082329215041695),(110,1080990919531700439),(111,77380587633869974691758132),(112,9335065929424517193873),(113,210014909112367),(116,7896161293196258451522),(119,8892344059559383654452),(120,15101280465),(121,1040453574143393927),(122,1139534415212568721),(123,16711860326),(124,6896281737547621379736502597599252),(125,95118829191208),(126,1108009767845683387),(127,609139345632466087285869887660),(128,153825244086824922074596353734754034679824),(129,9335115471767989502124),(130,1013430876867125393),(131,132504104607784),(133,136354810568744),(134,337598161498111595863527998645807505702932),(135,1139543212849668321),(136,13909817927301598076993),(137,13134536697925339521029),(138,7969961780290448580673),(139,544988886930571329),(140,117655865139265),(141,8264789929895116742676),(142,139103053717710),(143,136904298913832),(144,136354811347041),(145,90718635196456),(146,132506789388328),(148,125905692565556),(149,125905155432500),(151,15638241320),(152,32040260898986459987976252),(153,138546586067029),(155,108206830817290700895084639),(158,126458937524308),(160,127005338427432),(161,127004801294376),(162,15638257704),(163,95668719894569),(165,126455515504774),(169,7748160275084151283848884399956034),(171,15101247552),(172,106115287646248),(173,136901613223976),(175,8560118009300832550952),(176,136352328261673),(177,1112492474402897972),(178,1697913689065660457),(179,12988039110045725368405),(180,500914421542397684542554080826645390147628),(182,9335065932723051700289),(184,1121531561641410600),(185,15237983500608685793342),(189,77380587593330981109792808),(190,5192923329040936266926642786893864),(196,1769972931565568044),(198,14362083392),(200,66527567814741),(202,1013428124329844829),(204,86869539561557),(205,945894397951657019323762663507),(206,1139534415615680711),(207,116554675683392),(208,13578406981846893895725),(210,8560158546095391252520),(213,963876435007963152),(214,34156065411126365142720516),(215,139103724937421),(216,118210855846020),(217,131956026753228),(222,72846230033291969760231464),(223,1139547610292166871),(224,131957302001805),(226,25636462657),(227,841883855432555732500457570324),(229,111234309995293603084910637),(232,594281344598273492311780499592),(233,21475369008),(239,1108007568621101203),(241,136354542321728),(245,1004420928229703839),(247,140754200338647),(248,9334921798840124227716),(252,1139547610292084929),(254,13577312605487638372397),(262,8228220748206714683528),(270,126034427859482863492251668),(286,12550823988),(287,12013690932),(300,846777896962129972),(301,846777896961998900),(303,846774597487591476),(304,846777896022474804),(309,136902151184436),(317,1085491219684401311),(319,7969952820926124441736),(320,544997681681383465),(322,123709488201907),(329,9335137985368414650420),(336,1085494519159070935),(343,633898146602546530434740592702),(348,1819630178902294593),(363,175926222889001),(369,8302025743298779676831),(377,1139547610023682263),(380,1139534415615672526),(381,16913473632),(402,1080990919531618510),(409,21878128711),(427,125350835552297),(429,12544236376819979419652),(431,846777896961876020),(434,1013432526134837312),(456,8120868872),(488,132506520928461),(510,9335137992517187469517),(546,58491711169031809867275666683622604841),(549,122060287959238),(561,544997684231782462),(578,127008694296791),(596,116556286443604),(612,508963389520224297),(616,9445872477611964604468),(633,123709487833223),(644,1121515617112555584),(649,1139534415615606868),(658,74961370777932934717628536),(661,74357793388417197140459718),(662,1022420481855488052),(665,1116968032187777040),(667,1085494519158644788),(688,9445872513898734166068),(693,1139543212245655728),(694,25636487227),(705,218271849291817),(708,9445818460806594298029),(711,118211795263540),(712,1080994217999302828),(716,1139547610023649464),(717,1612350795918622767),(734,1112492474402766900),(741,15503909077),(745,139101174472756),(770,1044961022799028276),(799,8892375602351109079176),(834,26374324228),(837,1751958533056086060),(838,27179630596),(839,27448066052),(841,1121520016703365172),(847,959370087072161844),(853,3481873),(854,544996034964144169),(857,3449113),(858,13209454080476299665487),(860,3547417),(878,3547433),(882,1819512527466643500),(889,127008962699430),(893,3911007013090755969028),(899,3547447),(906,3547457),(911,1121528813736173783),(915,3252551),(924,195720251220004),(928,3318111),(934,130857387729111),(946,3514721),(949,1108005919353659551),(952,113949449825943250681733161),(959,77379554463065167451381905),(966,53332622876734),(972,3481969),(979,186931808477266),(999,1157562007659872340),(1000,136905372737751),(1014,1657386791655301168),(1019,140754200223928),(1034,175929444278289),(1039,11806393625022860435460),(1064,1010278768700028945536024936514),(1107,66524816064572),(1113,544997681681383441),(1160,138553096519884),(1166,3416421),(1170,3383607),(1174,1720442135448969278),(1176,3383679),(1177,15101255887),(1181,126456656355462),(1185,1157564209166024768),(1188,138549270413376),(1193,139104932995287),(1201,32040076422541273222185026),(1205,3416405),(1225,122060287959175),(1228,66524816064560),(1236,8120705072),(1237,12544204851622588293140),(1245,1153060608666992819),(1246,262470492037476332793191841836),(1247,138003206561990),(1250,66526158069777),(1254,66528037314607),(1256,1720437186975481918),(1260,1108004270019068039),(1267,3383655),(1280,170428664791078),(1285,70126110225840185393381574),(1289,74356907868094277270282302),(1290,1333127614860410897),(1305,1531278304836354068),(1309,224855832674325),(1317,26642759684),(1323,175929444278313),(1328,14610298741271156064322),(1329,1783483730447679532),(1330,14610298737421724516418),(1347,141303419248704),(1352,170429872873510),(1358,66526762221606),(1364,1720442135448969310),(1369,132506520756388),(1372,97314899763262),(1383,77379554463065167451390111),(1385,1585320400853245969),(1397,1612349146651205670),(1398,972895730904850567),(1403,77380144655278989489987729),(1405,14228299911),(1406,609139043437913678975786860679),(1419,66528037314601),(1421,1612350795918647366),(1423,1612350795918647337),(1444,1720437186371412047),(1446,968371786755506323),(1458,53332421550142),(1465,1531305792627163204),(1468,1085497268072390820),(1477,202317723689040),(1483,12544168821175965876229),(1484,1108004270019092678),(1491,9076770979996205965471),(1492,210027525054511),(1499,574473397422916649530787659940),(1500,1040453574210543826),(1506,153937332477957),(1509,841831266974935055394060533764),(1515,136904567349432),(1525,1013428677844189343),(1528,1531276106215890964),(1535,77380587570810235804811452),(1548,9445818456959444811991),(1561,1112516666678870180),(1567,139102651064525),(1571,1657421977235603536),(1578,1585329197751697425),(1586,7637744768021773295752),(1588,9335169517714511872120),(1600,633901773380099976308758978748),(1611,1860047126156329001),(1637,1819512527936528430),(1648,1860048775423967273),(1656,193521630584909),(1661,3911007016940053315605),(1672,1720437186572705854),(1673,194069977014277),(1675,102762605831901251879157780),(1678,170432422879279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2685575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x33c41998c970eb9 0x292c3428a610e4a 0x240c2cb809d096a 0x1254485801b0122) (w 0xc2048c00b119e 0xac170858d1902 0xc600285d30016 0x240c25885970139)) (q (w 0x25c01880db01ca 0x96457d80910086 0x16dc266810d04be 0x243f480eb0ba6) (w 0x2a424a880b11be 0xc6002800b119e 0x1cc048c1f10039 0x27425880e700ee))) (q (q (w 0xac06d89030b2e 0x3ac01881290256 0x16dc48b88df0242 0x125440580090fd2) (w 0x42c00588cf0152 0x14037800300e2 0x264c57681ea8013 0x141e886050086)) (q (w 0x1f3c0f780068063 0x1dac069406f8016 0x27645d380430256 0x284c00280310bfa) (w 0x254c22f82bb101a 0x1bc00380690c0e 0x2332018c0090a96 0x18a034c00b092a)))) (q (q (q (w 0x1c54383868d05ae 0x241c02687691a26 0x2a4067800b119a 0x2f5c0ad813900d2) (w 0x240400588cd000e 0xc400180050002 0x23c25440318012 0x2f5c0ad860b0016)) (q (w 0x23c0ad404d800a 0x1112031c00517ae 0x24c435987651a22 0x2d94385870f0e26) (w 0x8410182bb03a6 0x2f5c0ad804d00c6 0x2302010c0050c16 0x84003404d8016))) (q (q (w 0x8600180090062 0x16602a80590085 0x2c1358bd71181 0x18e0058885000a) (w 0x240ad8bd7000d 0x1640e84069800a 0x1fd425881df0ed6 0x125401f8075013a)) (q (w 0x19f409c85970152 0x2f5c22f826b111a 0x4266860703de 0x142a880630b6e) (w 0xc40048069000e 0x1412c40098042 0xc6002825a8043 0x97a01fc00504d5))))) (q (q (q (q (w 0x141304059800a 0x1a600280b480c7 0x8fa037c005016d 0x1411e4071800a) (w 0x1d600285d280e7 0x17a04bc00509a1 0x14296405f800a 0x2de00280de816b)) (q (w 0xd7a069c00506ad 0x142b040db800a 0x396002858e81bf 0x16f2073c00502c5) (w 0x14302410b800a 0x4860028692821b 0x14da093c0050d3d 0x140774129800a))) (q (q (w 0x4ae002829281df 0x13a022c0050089 0x140ad404f800a 0x1b6002806c825b) (w 0x11a09dc00502b1 0x1403e4047800a 0x196002806480fb 0x3ea091c0050245)) (q (w 0x1404340fb800a 0x4fe0028170810f 0x3020a4c00502f9 0x140de40c1800a) (w 0x1b409280b8800b 0x1eac4b587b50e2a 0xaec2bf88c30c22 0x26ac21440b98016)))) (q (q (q (w 0x17ac06080f8829b 0x5945008a9d0786 0x13e415d80b90272 0x1b7438388e70006) (w 0x18443d5896b0f6a 0x2e600580091186 0x2405c80c71111 0x2e600488eb11de)) (q (w 0xcc09484f501fd 0x23ac05c88e50c12 0x2e600488d30012 0x23b4063c95311dd) (w 0x234c00488eb0172 0xfcc0a440b98012 0x2344336805b0a26 0x11463440f98016))) (q (q (w 0x245c336805b02f6 0x52a07fc12500da 0x1401d893b0136 0x7b402c844b0c7e) (w 0x30c4cc82910092 0x12fc27980a905a6 0xa1422d8517101a 0x3fc092806d1566)) (q (w 0x1607c871f0802 0x16c0bd80450025 0x1c5435c80050cda 0x100407f86110f6a) (w 0xaec092806d0e3e 0x4c1f98044800b 0x1b4336805b02f6 0x1405c403b824a)))))) (q (q (q (q (q (w 0x160407e8910800b 0x18240088b79003a 0x241427a81290066 0x2e401d806d000a) (w 0x185422d8770800b 0x4e415d8a9d0962 0x25c0ee801c8023 0x19b4016810f0ad6)) (q (w 0x5840088917003b 0x2412008c2cb0e3e 0x58400882a1003a 0x2e400282cb0e3e) (w 0x2e401288e0800b 0x3bc4064005800a 0x1401d88970276 0xf43fa40118172))) (q (q (w 0x58400e4025901a 0x9ec406401d912e 0x2e438f801d007a 0x140ab8011000a) (w 0x12c10540058172 0x1b940c4868d0dda 0x30c14e82951a3a 0x1ae405482d31332)) (q (w 0x3643da87150e0e 0x233448380030c22 0x116c15d800b000a 0x6fc48a40118172) (w 0x1405c80111226 0x181c22e801e8023 0x4406e8900803b 0x1406780050172)))) (q (q (q (w 0x10aa002c00511ba 0x8c09a80119522 0x30c0f680510052 0x1f7402e80a903a6) (w 0x1c1c35c896b102a 0x18443da87ab0e2a 0x1b400588c30006 0x7e004812f000a)) (q (w 0x7c476812d17ad 0x43405d401f8012 0x84038800b025e 0x1d409d80b500c6) (w 0x24036801f1112 0x8e58b8004803f 0x23c472402d803e 0x2401688ed0002))) (q (q (w 0x244778005003e 0x4e437988e4805b 0x5344b14033826a 0x14745f883c30bce) (w 0x279c2cb8ce10d5a 0x23402a81468077 0xf3c1eb85af021a 0xc9437981af0a76)) (q (w 0xec47284f50e9a 0x1ffc3ee80a901d6 0x1ea436e896b142a 0xc30887b50f56) (w 0x2c46180050b6e 0xcc016888911ce 0x7e00488ef003e 0x23bc00f81f911d9))))) (q (q (q (q (w 0x7e004802d1112 0xb609c80c10075 0x7e00f800911a5 0xce33181370cbd) (w 0x1f8201dc12d0b31 0x81c499880301c2 0xaec08a89051332 0xc445db404588b6)) (q (w 0x178c28d842b0662 0x7f40b440518bc2 0x41406a87d307c2 0x1565f8848b0932) (w 0x10a41888c330335 0x1445548055085e 0x116c00184f90152 0x24053800b033e))) (q (q (w 0x14625f80050b2e 0x284024c0490721 0xb0427980510276 0x165c2b68033004a) (w 0x25ac097845b00da 0x1ea449889e70f56 0x67c30887b10f32 0x2c002801f008a)) (q (w 0xf448240338012 0x1140198051911a 0x5ca019c01f000a 0x31940b640558576) (w 0x1fa40f6810501da 0x225440a81d30a66 0xf24044405b807a 0xf9c045408987c2)))) (q (q (q (w 0x19e044896300ce 0x81c033804b06b5 0x24cc00981050fd2 0x24b44e885e30c5a) (w 0x1c44498896b0d56 0x16c054870b0e1a 0xf444a82bb1016 0x233c481890b122e)) (q (w 0xc00584f90066 0x7c00e80050012 0x1a1451d8b96803b 0x258c25b87550eb6) (w 0x178c316851b0786 0x25ac32f89d10bc2 0x1ea449889e70f56 0x72019c5970c2a))) (q (q (w 0x7c00285b701ba 0x142011c023003b 0x25ac49880a7005a 0x1ed43d587a90dba) (w 0x13e4011819f0c22 0x1400480030016 0x2412011c01f003a 0x140478903037e)) (q (w 0x76011801f003a 0x2252016c2fb122d 0x74016803d037e 0x37400f80090046) (w 0x2600285b7003e 0x7644681211205 0xaec0368ab90051 0x20543ed805d025e))))))) (q (q (q (q (q (q (w 0xd430887b50e2a 0x2dcc02c40238016 0x504027805f0622 0x17ac49688d709ea) (w 0x4d450082350bca 0x1c1c4b589310046 0x1ed43d587a911c2 0xd415d812f0c22)) (q (w 0x7c002800b009a 0x237a011c06d0012 0x240118029800e 0x140058035162e) (w 0x237a002c009003e 0x14014400b81ee 0x71c26c40058012 0x2635787490eba))) (q (q (w 0x202c00fc8050149 0x10a011c7ff0fea 0xa607284571326 0x1ea449881c50149) (w 0x9c01440358c22 0x9e0648c3f00d2 0x33ec105804b0185 0x298c3458a4b0dd6)) (q (w 0x2ea40e281a3052a 0x1ae449881d305a6 0x1ed43d487150e0e 0x9c48b404b8576) (w 0xd60118035009b 0x233c027c04b0c21 0x140698003006a 0xd402788de806b)))) (q (q (q (w 0xd6002800301a6 0x221c44b80271109 0x23ba01ac023006a 0x234c4618051804e) (w 0x2412011c023006a 0x9c2e5860d0222 0x7e011801f08ae 0x7e00f804d1015)) (q (w 0x7c46480a5119d 0x7c08c88de803f 0x8e02887fe803f 0x7e00f88c311a6) (w 0x221c3fa8027112d 0x45a00fc01f110a 0xc02740358006 0x13e5e2881e809b))) (q (q (w 0x18443da86b90e2a 0x24c40e28003009a 0x14600f86110f52 0x1a3403083170021) (w 0x238c05482b9052a 0x2b400282bb05a6 0x1eac4b58707139a 0x18443da87150576)) (q (w 0x1ed438a800314ae 0xd415d80330c22 0x1ea449881c500a2 0x46001801f0c22) (w 0x26f43468d1315a5 0xa7424a82951996 0x25ac3b28166806b 0x82a028c70d0e26))))) (q (q (q (q (w 0x1a2c01a86eb0202 0xa7402882d51752 0x24944988131052a 0x12543c684b50012) (w 0xaec0698b650152 0x4448588f911da 0x260028003003e 0x223c44a80831111)) (q (w 0x2600f80030012 0x37c328866f0b21 0x472008c00500ea 0x3ec0088439041a) (w 0x112c4df810b01ce 0x49c0d880391732 0x46072813b00ea 0x1d4083866f010d))) (q (q (w 0xd60918062803f 0x203422b8c3f0021 0x341ed827e8023 0x12c426284c309ae) (w 0x39401c81b10052 0x32c5a6400d88ae 0x1d94006807100d2 0x115c01386110f66)) (q (w 0x1ad40a9400d8822 0xd2014c4f11636 0x4201ac04300de 0x3ca006c009001a) (w 0x231c300814515fa 0xa4023810b00ca 0x231409d8afb067a 0x233403a88991192)))) (q (q (q (w 0x1a3c4284011800a 0x6e678801b1496 0x51419d80370a55 0xa427788c70c12) (w 0x28c08480c300fe 0x1c420c80310042 0x33c4008801b0086 0x24c43b2812b119a)) (q (w 0x1ecc35c891d13ce 0x1fec3da87ab0f52 0x226446880750c22 0x4ec00688c51192) (w 0xd2006c0050012 0x8c4614011824e 0x14069800d0037 0x311c0af400d8036))) (q (q (w 0x51405f81430b2a 0xc47980828037 0x99432f4003800a 0x15a42b288fd15d6) (w 0x24c44f380030322 0x2ffa011c6110f52 0x7c01585870b12 0xc603a81070cde)) (q (w 0x1f8a00dc0570035 0x1ce41f48109034a 0xc404081911716 0x4cc01181450006) (w 0x2474004813b0332 0x18443d887990f56 0x82001c00d083e 0xac07d85871376)))))) (q (q (q (q (q (w 0x1d409d866f003e 0x8600188ee803f 0x48c0a181410121 0x4ec020815f01f6) (w 0x11c06d80ba8047 0x6603a80730032 0x279c2cb80b10065 0x8a018c6110f52)) (q (w 0xc44728033828a 0x239c45088e30092 0x143ff801f11d6 0x1ffc0108019010a) (w 0xc09d800d083e 0x1406940038012 0x1fb2018c8ef0043 0x16742b68663035a))) (q (q (w 0xde075811a806b 0x18ac5ff83ab055d 0xb0c04c80b70b0e 0xdc15982c50056) (w 0x19bc11687ff15ee 0x2a403a841f11d6 0x2992015c9c50fba 0xde24c84910b06)) (q (w 0xd432f85e10225 0x1ea449887ab123a 0x167430787b10f32 0xc5c5198112806b) (w 0x17840e586fa8083 0x11e0fe86fa8087 0xb0402380430cb9 0xdc2ce856d006a)))) (q (q (q (w 0x1ec43cc87a91262 0x247402087b50d72 0xd630787ab12d6 0x1674071856d008d) (w 0x10a45e585e31692 0x2a40158041006a 0x25ac47388a10062 0x1ea449887ab123a)) (q (w 0x238c30787b10f32 0x3400180090042 0x364708003800a 0x6c01183e90355) (w 0xa446b8039028a 0x49c00888dd19e2 0x22740068075003e 0x1ff4069813b11b2))) (q (q (w 0x1ea449889e711a6 0x1ec43cc87b30eca 0x2400188d50c22 0x236444e80e9000a) (w 0x245c001c00311a6 0x4600f880a801b 0x2743af859d0439 0x125447c890b09aa)) (q (w 0xcc481401b800a 0x2984299872700f2 0x279c3af8cf118aa 0x242c45c874912d6) (w 0x345c00284b511f2 0x21424a88f91216 0x2a4002801b096a 0x202c01388cf0032))))) (q (q (q (q (w 0x237c47680111226 0xc004813b001a 0x1400188ed01a6 0x181c22f813e8007) (w 0x2600180070006 0x46002800d81a6 0x4400180c711d5 0xfc33587f68033)) (q (w 0x6426480088037 0x400888e511c6 0xbea004c0050006 0x4400488890036) (w 0x3446940038006 0x40a001c0050006 0x34460c400980be 0x19b422d84010166))) (q (q (w 0x2aa006c005002a 0x27a008c13d0a82 0x203448284bf0a82 0x334505401588b6) (w 0x116c00785410676 0x6600280030802 0x2b3c4e280ed0fc1 0x5433680191006)) (q (w 0x116c20080d90022 0x13430787b50e2a 0x27143e940118006 0x2b3c44b80ed001a) (w 0x5c01284bf04f6 0x116c0078011150e 0x67a006c0030802 0x12a007c4cd001e)))) (q (q (q (w 0x13c0068611113a 0x18443da87150d72 0xc470802f1182 0x221c00688d9113a) (w 0xb2c0c64011801a 0x3400184cd0022 0x33c45a804a801b 0x1f9a008c00d0c22)) (q (w 0x4440489c501ea 0x3402988dd122a 0x674292400d8006 0x202c25f8c1907fa) (w 0xb433687d108b6 0x46001800d099a 0x19b4008807d11bd 0x3400184cd005a))) (q (q (w 0x4a00ac8090023 0x3c4009c4e31266 0x12fc22e866905e6 0x244c00a80c511ba) (w 0x360088003001a 0x5141b44011811e 0x114201805d0676 0x56006800308b6)) (q (w 0x11400a80d70f95 0x1c5400688150006 0x34140860f0f6a 0x16c40540158576) (w 0x3400184cd005a 0x5c02a870a802f 0x5e001845b001a 0x5c48180d71015)))))))) (q (q (q (q (w 0x202a00bc0150006 0xc22d833b17d6 0x5400b80111206 0x200c25f8012802b) (w 0xbcc07880030022 0x406286690076 0x4600a800308ba 0x24319806b0365)) (q (w 0xbe40e080770ca2 0x7b463280950126 0x16dc45382d50522 0x183c3da87150806) (w 0xaec45987db01da 0x140018011001a 0x22cc3ed805d0ffa 0x3400388e111be))) (q (q (w 0x2a003c2bb0022 0x1c10184c91352 0x1400888d5001a 0x23ec01e888a800f) (w 0xf0c03d4005800a 0xc26684630cbe 0x1ea4498800d0b2e 0x1b943a082650c1e)) (q (w 0x684278859b0ada 0x1ec43cc87ab123a 0x2c6c2668931014e 0x183c3d489e715d6) (w 0x165c0018007000a 0x1c0574009801a 0x35c012400b8006 0x55c005803d120a)))) (q (q (q (w 0x78c00180070012 0x55c08f8003000e 0x1f4a005c003000e 0x27140548429032a) (w 0xd9422d8bb90816 0x25ac44680bd004a 0x2c30780090f56 0x46003800302ae)) (q (w 0x1e9a007c00f02ad 0x3c45dc82e30816 0x252425f845b090a 0xf4482800f004a) (w 0x1eac4b581570022 0xc26680070c1e 0x1dfc3e940098012 0x1e0436e8a15004a))) (q (w 0x7458f813901e2 0x6c000850905e6 0x2401681e31286 0x340058157099a) (w 0x18007000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h62 h63 h64 h100 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2685575 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3973 u15 15),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1199,(R u100 Z2054 100),(R u121 Z2944 121)⟩,⟨⟨(R Z349 u69 69),Z4065,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1458 21),(R u101 Z2316 101),Z3317⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4150,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨(R u21 Z1049 21),(R u101 Z1889 101),Z2791,Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1222,Z2122,(R Z3099 u122 122)⟩,⟨⟨(R Z455 u75 75),Z4085,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1527,Z2366,Z3357⟩,⟨Z922,(R u100 Z1751 100),(R (R Z2619 u52 52) u59 59),Z3641⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),(R u63 Z2823 63),Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),(R Z2168 u122 122),Z3192⟩,⟨⟨(R u12 (R u11 Z567 11) 12),(R Z4114 u43 43),(R u12 (R u11 Z567 11) 12),(R u12 (R u11 Z567 11) 12)⟩,(R u63 (R u27 Z1571 27) 63),Z2417,Z3454⟩,⟨Z969,Z1808,(R u100 Z2679 100),Z3694⟩,⟨(R u85 Z1112 85),(R u37 Z1961 37),(R (R Z2880 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,(R Z1340 u122 122),(R u100 Z2260 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z771 u75 75),(R (R Z4131 u43 43) u62 62),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1639,Z2475,Z3519⟩,⟨Z1017,(R u100 Z1865 100),Z2700,Z3760⟩,⟨(R u85 Z1167 85),Z2021,(R u57 Z2923 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3977 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1203,Z2061,(R u121 Z3039 121)⟩,⟨⟨(R Z378 u16 16),Z4070,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1487 85),Z2325,Z3322⟩,⟨⟨Z883,Z4155,Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),Z2580,Z3613⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2795,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u43 43),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1226,(R (R Z2140 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4089,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1539,(R Z2377 u78 78),Z3384⟩,⟨Z927,Z1755,Z2639,Z3649⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),Z2838,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4014 u62 62),Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),Z2217,Z3204⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,(R (R Z1605 u91 91) u127 127),(R Z2432 u127 127),Z3491⟩,⟨(R Z986 u91 91),(R u100 Z1846 100),(R u100 Z2683 100),Z3707⟩,⟨(R u21 Z1131 21),(R u37 Z1973 37),(R (R Z2885 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4036,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1431,Z2276,Z3302⟩,⟨⟨(R Z776 u75 75),Z4136,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1645,Z2485,Z3540⟩,⟨Z1026,(R u100 Z1869 100),(R u37 (R u21 Z2720 21) 37),Z3764⟩,⟨(R u85 Z1171 85),Z2031,(R u57 Z2927 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,(R u121 Z2093 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,Z1500,(R u14 Z2336 14),Z3328⟩,⟨⟨Z898,(R Z4159 u62 62),Z898,Z898⟩,Z1712,(R Z2591 u122 122),Z3617⟩,⟨(R u85 Z1064 85),(R u101 Z1901 101),Z2802,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1230,Z2152,(R u57 Z3124 57)⟩,⟨⟨(R u14 Z476 14),Z4093,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1550 u78 78),Z2382,Z3433⟩,⟨Z933,Z1765,Z2644,Z3665⟩,⟨(R u85 Z1104 85),(R u101 Z1937 101),(R Z2853 u127 127),Z3862⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4021,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1316,(R Z2221 u75 75),(R Z3209 u122 122)⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4122 u62 62),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3503⟩,⟨Z992,(R u100 Z1851 100),(R u100 Z2687 100),Z3713⟩,⟨(R u21 Z1142 21),(R u101 Z1995 101),Z2901,Z3901⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z4041,(R (R (R Z326 u3 3) u5 5) u15 15),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,(R (R Z1441 u76 76) u91 91),(R u37 Z2287 37),Z3306⟩,⟨⟨Z823,Z4141,Z823,Z823⟩,Z1651,(R u57 Z2490 57),Z3563⟩,⟨Z1037,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101),Z3776⟩,⟨Z1188,(R u100 Z2044 100),(R u121 Z2936 121),(R Z3963 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1218,(R u121 Z2106 121),Z3085⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1511,(R u14 Z2347 14),Z3337⟩,⟨Z904,(R Z1734 u36 36),Z2610,Z3632⟩,⟨(R u85 Z1069 85),(R u37 Z1907 37),Z2812,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2161,(R Z3155 u127 127)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4097,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u27 Z1558 27),Z2409,Z3439⟩,⟨(R u27 Z945 27),(R u100 Z1798 100),Z2675,Z3689⟩,⟨(R u85 Z1108 85),Z1957,Z2862,Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4026,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1336 u122 122),Z2252,(R u63 Z3227 63)⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R Z4127 u43 43),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,Z1633,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3510⟩,⟨(R (R Z1013 u28 28) u52 52),(R u100 Z1859 100),Z2691,Z3756⟩,⟨(R u85 Z1156 85),Z2009,Z2908,Z3907⟩⟩,⟨⟨⟨Z335,Z4045,Z335,Z335⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3310⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4145,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1656,Z2541,Z3569⟩,⟨Z1041,(R u37 Z1880 37),Z2769,Z3786⟩,⟨Z1193,(R u100 Z2049 100),(R u121 Z2940 121),(R Z3968 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1200,(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R u21 Z1467 21),(R u101 Z2317 101),Z3318⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4151,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3577⟩,⟨(R u21 Z1050 21),(R u101 Z1890 101),Z2792,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1223,Z2126,(R Z3100 u122 122)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1530,Z2367,Z3372⟩,⟨Z923,(R u100 Z1752 100),(R Z2620 u59 59),Z3642⟩,⟨(R u21 Z1078 21),(R u37 Z1912 37),(R u63 Z2824 63),Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u91 91),(R Z2169 u122 122),Z3198⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4115,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1582,Z2421,Z3456⟩,⟨Z972,Z1811,Z2680,Z3696⟩,⟨Z1128,(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4031,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u27 (R u11 Z1353 11) 27),Z2261,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z772 u75 75),Z4133,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1641,Z2482,Z3521⟩,⟨Z1020,(R u100 Z1866 100),(R u37 (R u21 Z2710 21) 37),Z3761⟩,⟨(R u85 Z1168 85),Z2025,(R u57 Z2924 57),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1205,Z2064,Z3052⟩,⟨⟨(R Z379 u16 16),Z4071,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1490 85),Z2329,Z3323⟩,⟨⟨Z894,Z4156,Z894,Z894⟩,(R u101 (R u65 Z1698 65) 101),Z2583,Z3614⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2796,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1227,(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨⟨(R u12 Z473 12),Z4090,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1541,(R Z2378 u78 78),Z3395⟩,⟨Z929,Z1757,Z2641,Z3651⟩,⟨(R u21 Z1085 21),(R u101 Z1933 101),Z2839,Z3859⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4017,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1311 u28 28) u58 58),(R Z2218 u75 75),(R Z3205 u122 122)⟩,⟨⟨Z657,Z4119,Z657,Z657⟩,Z1606,(R Z2434 u127 127),Z3495⟩,⟨(R Z988 u91 91),(R u100 Z1847 100),Z2684,Z3708⟩,⟨(R u21 Z1133 21),(R u101 Z1985 101),Z2889,(R Z3897 u15 15)⟩⟩,⟨⟨⟨Z289,Z4037,Z289,Z289⟩,Z1433,(R u37 Z2278 37),Z3303⟩,⟨⟨Z811,Z4137,Z811,Z811⟩,Z1647,Z2486,Z3545⟩,⟨Z1028,(R u100 Z1870 100),(R u101 (R u85 Z2736 85) 101),Z3765⟩,⟨Z1180,(R Z2034 u36 36),(R u57 Z2928 57),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,(R u121 Z2096 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z404,Z4075,Z404,Z404⟩,Z1501,Z2340,Z3331⟩,⟨⟨Z899,Z4162,Z899,Z899⟩,Z1729,(R Z2592 u122 122),Z3618⟩,⟨(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z2803,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1231,Z2154,(R u121 Z3137 121)⟩,⟨⟨(R u14 Z478 14),Z4094,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1553,(R u63 Z2385 63),Z3434⟩,⟨Z934,(R (R (R Z1787 u3 3) u36 36) u43 43),Z2645,Z3666⟩,⟨(R u85 Z1105 85),(R u101 Z1939 101),(R Z2856 u127 127),Z3863⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,Z1325,(R Z2222 u75 75),(R Z3210 u122 122)⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4124 u43 43),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2457 u16 16) u44 44),Z3505⟩,⟨Z995,(R u100 Z1852 100),Z2688,Z3715⟩,⟨(R u21 Z1143 21),(R u101 Z1996 101),Z2903,Z3903⟩⟩,⟨⟨⟨Z331,Z4042,Z331,Z331⟩,(R (R Z1444 u76 76) u91 91),(R u37 Z2290 37),Z3307⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4142,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,Z1653,Z2511,Z3564⟩,⟨Z1038,(R u37 Z1876 37),Z2753,Z3780⟩,⟨Z1189,Z2045,(R u121 Z2937 121),(R Z3964 u15 15)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,Z1219,(R u121 Z2109 121),Z3086⟩,⟨⟨(R u65 Z441 65),Z4082,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u14 Z1512 14),Z2356,Z3339⟩,⟨Z906,(R Z1735 u36 36),(R (R Z2615 u52 52) u59 59),Z3633⟩,⟨(R u85 Z1073 85),(R u37 Z1908 37),Z2813,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2164 u122 122),Z3186⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4098,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u63 (R u27 Z1560 27) 63),Z2412,Z3445⟩,⟨(R u27 Z954 27),(R u100 Z1799 100),(R u100 Z2676 100),Z3690⟩,⟨(R u85 Z1109 85),Z1958,Z2863,Z3875⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4027,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1337 u122 122),(R u100 Z2254 100),(R u63 Z3231 63)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4128 u43 43),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1634,Z2462,Z3512⟩,⟨(R (R Z1014 u28 28) u52 52),(R u100 Z1861 100),(R u100 Z2692 100),Z3757⟩,⟨(R u85 Z1157 85),Z2011,Z2909,(R Z3908 u43 43)⟩⟩,⟨⟨⟨Z336,Z4046,Z336,Z336⟩,(R u21 Z1452 21),(R u101 Z2310 101),(R Z3311 u127 127)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4146 u62 62),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1657,Z2560,Z3570⟩,⟨(R u21 Z1044 21),(R u37 Z1882 37),(R Z2777 u62 62),Z3787⟩,⟨Z1194,(R u100 Z2050 100),(R u121 Z2941 121),(R Z3970 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z3975 u15 15),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1201,(R u100 Z2056 100),(R u121 Z3027 121)⟩,⟨⟨Z366,Z4068,Z366,Z366⟩,(R u85 Z1475 85),(R u101 Z2320 101),Z3319⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4152 u62 62),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨(R u21 Z1052 21),(R u101 Z1891 101),Z2793,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1224,Z2135,(R Z3101 u122 122)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4087,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1533,Z2369,Z3375⟩,⟨Z924,(R u100 Z1753 100),Z2630,Z3644⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),(R u63 Z2826 63),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2207,Z3199⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,Z1587,Z2426,Z3458⟩,⟨Z981,Z1817,(R u100 Z2681 100),Z3697⟩,⟨Z1129,(R u37 Z1970 37),(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4032 u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u27 (R u11 Z1358 11) 27),(R u100 Z2263 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z773 u75 75),Z4134,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1643,Z2483,Z3524⟩,⟨Z1022,(R u100 Z1867 100),(R u37 (R u21 Z2716 21) 37),Z3762⟩,⟨(R u85 Z1169 85),Z2026,(R u57 Z2925 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3979 u15 15) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1206,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R u85 Z1493 85),Z2330,Z3325⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3615⟩,⟨(R u85 Z1061 85),(R u101 Z1896 101),Z2797,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1228,(R Z2142 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z474 12),Z4091,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1544,(R Z2379 u78 78),Z3399⟩,⟨Z930,Z1758,Z2642,Z3661⟩,⟨(R u21 Z1086 21),(R u101 Z1934 101),Z2842,Z3860⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4019,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1312 u28 28) u58 58),(R Z2219 u75 75),(R Z3206 u122 122)⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,Z1608,Z2435,Z3496⟩,⟨Z989,(R u100 Z1849 100),(R u100 Z2685 100),Z3710⟩,⟨(R u21 Z1140 21),(R u101 Z1986 101),Z2893,Z3898⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4039,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1435,(R u37 Z2281 37),Z3304⟩,⟨⟨Z812,Z4138,Z812,Z812⟩,Z1649,Z2487,Z3546⟩,⟨Z1029,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),Z3767⟩,⟨Z1182,(R u100 Z2042 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3961 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,(R u121 Z2100 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,(R u14 Z1503 14),(R u14 Z2342 14),Z3333⟩,⟨⟨Z901,(R Z4163 u62 62),Z901,Z901⟩,Z1730,(R Z2593 u122 122),Z3619⟩,⟨(R u85 Z1066 85),Z1905,Z2806,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1235,Z2156,(R u121 Z3138 121)⟩,⟨⟨Z495,Z4095,Z495,Z495⟩,(R u27 Z1554 27),(R u63 Z2390 63),Z3436⟩,⟨Z936,(R u100 Z1796 100),Z2646,Z3668⟩,⟨(R u85 Z1106 85),(R u101 Z1940 101),(R Z2858 u127 127),Z3864⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4024 u43 43),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1326,Z2250,(R u63 Z3225 63)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4125 u43 43),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3508⟩,⟨Z1001,(R u100 Z1855 100),(R u100 Z2689 100),Z3752⟩,⟨(R u21 Z1144 21),(R u101 Z1998 101),Z2906,Z3904⟩⟩,⟨⟨⟨Z333,Z4043,Z333,Z333⟩,(R (R Z1445 u76 76) u91 91),(R u37 Z2291 37),Z3308⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4143,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,Z1654,(R u121 Z2516 121),Z3566⟩,⟨Z1039,(R u37 Z1878 37),Z2765,Z3783⟩,⟨Z1190,Z2046,(R u121 Z2938 121),(R Z3966 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1220,Z2112,Z3096⟩,⟨⟨(R u65 Z449 65),(R Z4083 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u14 Z1514 14),Z2358,Z3341⟩,⟨Z908,(R u100 Z1749 100),(R (R Z2616 u52 52) u59 59),Z3635⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1909 37),(R u63 Z2814 63),Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z3187⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4099 u62 62),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u63 Z1562 63),Z2413,Z3446⟩,⟨(R Z959 u3 3),(R u100 Z1800 100),Z2677,Z3691⟩,⟨(R u85 Z1110 85),(R u37 Z1959 37),Z2869,Z3880⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4028,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1338 u122 122),Z2255,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R Z4129 u43 43),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1637,Z2465,Z3515⟩,⟨(R (R Z1015 u28 28) u52 52),(R u100 Z1862 100),(R u100 Z2693 100),Z3758⟩,⟨(R u85 Z1159 85),Z2019,Z2910,Z3909⟩⟩,⟨⟨⟨Z346,Z4047,Z346,Z346⟩,(R u21 Z1455 21),(R u101 Z2311 101),(R Z3314 u127 127)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4148,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1658,(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R u21 Z1046 21),(R u37 Z1885 37),(R Z2778 u62 62),Z3789⟩,⟨Z1195,Z2051,(R u121 Z2942 121),(R (R Z3971 u15 15) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1202,Z2057,(R u121 Z3028 121)⟩,⟨⟨(R Z375 u16 16),(R Z4069 u43 43),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3321⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4154,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2579,Z3579⟩,⟨(R u21 Z1057 21),(R u101 Z1892 101),Z2794,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3997 u43 43),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1225,(R (R Z2138 u44 44) u58 58),(R Z3102 u122 122)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4088,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1537,Z2372,Z3380⟩,⟨Z925,(R u100 Z1754 100),Z2636,Z3645⟩,⟨(R u21 Z1081 21),(R u37 Z1914 37),Z2829,Z3854⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4013 u62 62),(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1309 u28 28),Z2213,Z3200⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4117,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,(R (R Z1601 u91 91) u127 127),(R Z2429 u127 127),Z3488⟩,⟨(R Z983 u91 91),(R u100 Z1845 100),Z2682,Z3703⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4035,(R u14 Z262 14),(R u14 Z262 14)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u100 Z2266 100),Z3301⟩,⟨⟨(R Z775 u75 75),Z4135,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1644,Z2484,Z3525⟩,⟨Z1023,(R u100 Z1868 100),(R u37 (R u21 Z2719 21) 37),Z3763⟩,⟨(R u85 Z1170 85),Z2027,(R u57 Z2926 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,(R (R Z2086 u9 9) u43 43),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,Z1496,(R u14 Z2333 14),Z3327⟩,⟨⟨Z897,(R Z4158 u62 62),Z897,Z897⟩,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3616⟩,⟨(R u85 Z1062 85),(R u101 Z1898 101),Z2799,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1229,(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u12 Z475 12),Z4092,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1547 u78 78),(R Z2381 u78 78),Z3432⟩,⟨Z932,Z1763,Z2643,Z3663⟩,⟨(R u85 Z1103 85),(R u101 Z1936 101),Z2851,Z3861⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4020,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1314 u28 28) u58 58),(R Z2220 u75 75),(R Z3207 u122 122)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4121,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R (R Z1627 u16 16) u28 28),Z2437,Z3500⟩,⟨Z990,(R u100 Z1850 100),Z2686,Z3712⟩,⟨(R u21 Z1141 21),(R u101 Z1987 101),Z2899,Z3899⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4040 u43 43),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1438,(R u37 Z2284 37),Z3305⟩,⟨⟨Z813,(R Z4139 u62 62),Z813,Z813⟩,Z1650,Z2488,Z3551⟩,⟨Z1036,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101),Z3775⟩,⟨Z1187,(R u100 Z2043 100),(R u121 Z2935 121),(R Z3962 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3987,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,(R u121 Z2102 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4077 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u14 Z1506 14),(R u14 Z2344 14),Z3335⟩,⟨⟨Z903,(R Z4165 u62 62),Z903,Z903⟩,Z1732,Z2594,Z3620⟩,⟨(R u85 Z1068 85),(R u37 Z1906 37),(R u63 Z2811 63),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4005,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2158,(R u121 Z3150 121)⟩,⟨⟨Z505,Z4096,Z505,Z505⟩,(R u63 Z1557 63),(R (R Z2404 u15 15) u43 43),Z3437⟩,⟨(R u27 Z941 27),(R u100 Z1797 100),Z2674,Z3670⟩,⟨(R u85 Z1107 85),(R u101 Z1941 101),Z2859,Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4025,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1328,(R u100 Z2251 100),(R u63 Z3226 63)⟩,⟨⟨(R u14 Z689 14),(R Z4126 u43 43),(R u14 Z689 14),(R u14 Z689 14)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3509⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z1858 100),(R u100 Z2690 100),Z3755⟩,⟨Z1154,(R u101 Z2000 101),Z2907,Z3905⟩⟩,⟨⟨⟨Z334,Z4044,Z334,Z334⟩,Z1447,(R u37 Z2296 37),Z3309⟩,⟨⟨Z830,Z4144,Z830,Z830⟩,Z1655,Z2537,Z3568⟩,⟨Z1040,(R u37 Z1879 37),Z2766,Z3784⟩,⟨Z1191,(R u100 Z2048 100),(R u121 Z2939 121),(R Z3967 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1221,Z2117,Z3097⟩,⟨⟨(R u65 Z450 65),(R Z4084 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u14 Z1517 14),Z2361,Z3351⟩,⟨Z920,(R u100 Z1750 100),(R (R Z2618 u52 52) u59 59),Z3639⟩,⟨Z1076,(R u37 Z1910 37),(R u63 Z2815 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),(R Z2167 u122 122),Z3188⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4100 u62 62),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u63 (R u27 Z1566 27) 63),Z2415,Z3451⟩,⟨Z968,(R u100 Z1801 100),Z2678,Z3692⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),Z2875,Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4029,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1339 u122 122),(R u100 Z2257 100),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R Z4130 u43 43),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,Z1638,Z2472,Z3517⟩,⟨Z1016,(R u100 Z1864 100),Z2695,Z3759⟩,⟨(R u85 Z1166 85),Z2020,Z2911,Z3910⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4048 u62 62),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1456 21),(R u101 Z2313 101),(R Z3315 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4149,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1659,(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),Z2790,Z3791⟩,⟨Z1197,Z2053,(R u121 Z2943 121),(R Z3972 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
