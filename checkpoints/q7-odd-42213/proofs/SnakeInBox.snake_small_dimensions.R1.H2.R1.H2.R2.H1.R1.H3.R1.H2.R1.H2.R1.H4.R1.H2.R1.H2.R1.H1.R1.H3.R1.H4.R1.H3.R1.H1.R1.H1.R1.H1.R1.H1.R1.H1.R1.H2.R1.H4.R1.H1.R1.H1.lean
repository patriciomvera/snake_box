import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452239) (lf 14967070875) (lf 3342663)) (node (lf 110512261111943) (lf 1459208065542299652) (lf 141302345490641) (lf 15771828248)) (node (lf 1237015) (lf 1794243) (lf 1067481769849749676) (lf 131952670539816)) (node (lf 417827) (lf 123709085556881) (lf 140754603065566) (lf 136353804124246))) (node (node (lf 2483101701) (lf 29140480991253) (lf 6241755165) (lf 3228003)) (node (lf 112710479093893) (lf 43435608825863) (lf 61029808136231) (lf 15771861020)) (node (lf 100615582834835) (lf 15906480325) (lf 9372026984762365821102) (lf 13087719478)) (node (lf 56628540153895) (lf 50583239802900) (lf 3227907) (lf 15772467302))) (node (node (lf 2617319431) (lf 101717107974313) (lf 53332690001951) (lf 83572547584016)) (node (lf 10134659219) (lf 127008023044231) (lf 128108608659625) (lf 1925150)) (node (lf 84122774184073) (lf 14966989007) (lf 1007699) (lf 1867971)) (node (lf 2751782949) (lf 122060287959238) (lf 3293463) (lf 2751782949))) (node (node (lf 13745036271623) (lf 103915996946589) (lf 140202833862875) (lf 136349106503696)) (node (lf 46732801187861) (lf 8560226109437932765320) (lf 9150666052579047833768) (lf 1335403)) (node (lf 15944663597068) (lf 62128917192781) (lf 1153058409375531192) (lf 139651399532616)) (node (lf 1417379) (lf 123709622493337) (lf 3309867) (lf 1417379)))) (node (node (node (lf 1106053) (lf 925741) (lf 6510321755) (lf 3293515)) (node (lf 92919001325701) (lf 125908377215173) (lf 9445746397716005191888) (lf 10469228572)) (node (lf 17044108140551) (lf 5436448837) (lf 69826572574799) (lf 13087703092)) (node (lf 1351717) (lf 132505178546321) (lf 17114710238) (lf 15033262176))) (node (node (lf 4630683653) (lf 3557064724) (lf 121510733455517) (lf 3195245)) (node (lf 5435957257) (lf 56630687948871) (lf 60480052314150) (lf 1335326)) (node (lf 118209782161559) (lf 8707854109071898083468) (lf 7584211053) (lf 123157516910646)) (node (lf 10847144904496058220550) (lf 14564368533) (lf 3318163) (lf 16107044971))) (node (node (lf 4765048839) (lf 136901614297241) (lf 69825364451415) (lf 92368640737296)) (node (lf 29138736029715) (lf 1646665) (lf 136904835915977) (lf 11275624488)) (node (lf 7969822190145161576596) (lf 13893165199) (lf 679987) (lf 16107724912)) (node (lf 101716168335497) (lf 122060220711062) (lf 3227941) (lf 101716168335497))) (node (node (lf 22541666164741) (lf 1040443) (lf 140202699612375) (lf 10939990040)) (node (lf 86321931657363) (lf 647245) (lf 876643) (lf 17046986878)) (node (lf 2080595991) (lf 62127843385361) (lf 8523833435) (lf 126458065109076)) (node (lf 1532067) (lf 136904298930377) (lf 3244337) (lf 1532067)))) (node (node (node (lf 1204359) (lf 1369155862324903952) (lf 53332555767885) (lf 3293521)) (node (lf 110511187435657) (lf 117111747289221) (lf 9445746397715736690848) (lf 100066027552796)) (node (lf 47832447000599) (lf 7315497029) (lf 140203907735783) (lf 123157382692916)) (node (lf 10773132750418740527108) (lf 5839167571) (lf 141303956250849) (lf 139653010145376))) (node (node (lf 13221568645) (lf 30239992635415) (lf 121510330736797) (lf 3211631)) (node (lf 936836693155233932) (lf 12027736550504854511622) (lf 131407143297191) (lf 1597470)) (node (lf 963853893275631750) (lf 7449747535) (lf 141303419363537) (lf 15772074038)) (node (lf 100616656707719) (lf 52232641470535) (lf 3211529) (lf 17046683755))) (node (node (lf 13355786375) (lf 1116994424628740248) (lf 52232641437727) (lf 109960827043856)) (node (lf 46732801122323) (lf 43985364631620) (lf 132506789388489) (lf 1597603)) (node (lf 10404369013426501156891) (lf 8781650092566125265038) (lf 2039989) (lf 117661166649416)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 3211559) (lf 8560118005452542083208))) (node (node (lf 40133852274697) (lf 8523309087) (lf 1843297) (lf 13087473688)) (node (lf 117108525670547) (lf 876635) (lf 1941613) (lf 109962437656616)) (node (lf 123705863938201) (lf 123709085573321) (lf 999516) (lf 136353669906516)) (node (lf 368677) (lf 9150593986187843240136) (lf 3277119) (lf 368677)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 6510321693) (lf 3293535)) (node (lf 86321394720901) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 47832447049751) (lf 14027432133) (lf 140203773452495) (lf 15772057652)) (node (lf 125905424130181) (lf 5839151123) (lf 141303889133792) (lf 16107995248))) (node (node (lf 13221798021) (lf 12349530278) (lf 69825498701915) (lf 3342703)) (node (lf 1543675923) (lf 118210990497927) (lf 1071984270166769830) (lf 15033171998)) (node (lf 1677901844) (lf 7449862223) (lf 1153054011731837136) (lf 13423370312)) (node (lf 127005875298439) (lf 47834259308566) (lf 3326229) (lf 139654620758136))) (node (node (lf 11208417415) (lf 1007675) (lf 105784551419033653416149022) (lf 15302000656)) (node (lf 46730922074117) (lf 128107132035271) (lf 136905372803241) (lf 15033720928)) (node (lf 102265051635858) (lf 62128917192783) (lf 136354744402100) (lf 13422649416)) (node (lf 876589) (lf 136903762043081) (lf 3162411) (lf 876589))) (node (node (lf 79791760605864921497911300) (lf 1630403) (lf 53332622934096) (lf 123155503644696)) (node (lf 99516071190661) (lf 1794253) (lf 132507057823949) (lf 15302197288)) (node (lf 123156108116112) (lf 123709085556937) (lf 8523833439) (lf 126458199326806)) (node (lf 15906349229) (lf 8255152219) (lf 3293509) (lf 15906349229))))) (node (node (node (node (lf 155653) (lf 368681) (lf 122060556427418) (lf 3162443)) (node (lf 84122371432581) (lf 1459212463857246212) (lf 141302345490593) (lf 131951596797976)) (node (lf 17044108140563) (lf 1925339) (lf 1957999) (lf 136350717116456)) (node (lf 811043) (lf 132505178579089) (lf 17181958382) (lf 139652339056726))) (node (node (lf 4630585349) (lf 3557179428) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 112711552966797) (lf 56630687899719) (lf 60480052543558) (lf 131951865233436)) (node (lf 118207768879251) (lf 13758931085) (lf 9372022478413690945710) (lf 109963377180726)) (node (lf 56627600613383) (lf 46734747664404) (lf 3252619) (lf 131956831289446))) (node (node (lf 4764803079) (lf 101717107974297) (lf 69825498701903) (lf 85771570872336)) (node (lf 10403111059) (lf 7896134315035445444742) (lf 136905372803303) (lf 16107044894)) (node (lf 119309428007049) (lf 16040730831) (lf 1007667) (lf 15436636262)) (node (lf 2751782921) (lf 999917878962077846) (lf 3293467) (lf 2751782921))) (node (node (lf 22541666164743) (lf 103916332548268) (lf 123710025162959) (lf 139647641436176)) (node (lf 46732801122309) (lf 8560262138234951729288) (lf 1925227) (lf 1925283)) (node (lf 50579481247756) (lf 53331750395921) (lf 1040507) (lf 117661971955796)) (node (lf 1925293) (lf 136903762026697) (lf 3326251) (lf 1925293)))) (node (node (node (lf 1204357) (lf 335889) (lf 6241869909) (lf 3342667)) (node (lf 110511187370117) (lf 117111478853765) (lf 8302034753247350751392) (lf 10940022812)) (node (lf 47830836387863) (lf 6241787981) (lf 69826438291535) (lf 109963242962996)) (node (lf 29140078370853) (lf 132506252353681) (lf 141304358969585) (lf 15772418144))) (node (node (lf 4630814725) (lf 846777897163456660) (lf 123709890928845) (lf 3244397)) (node (lf 720655664502898824) (lf 56630151012359) (lf 131407277777095) (lf 11274616862)) (node (lf 118209782145171) (lf 1695823) (lf 7584194641) (lf 15302311990)) (node (lf 10847144912192639614982) (lf 14832804037) (lf 3326211) (lf 16108052592))) (node (node (lf 9597689991) (lf 101716973658265) (lf 52232909938719) (lf 98965710602256)) (node (lf 46730922074131) (lf 40136939708425) (lf 136904835915945) (lf 12080021539)) (node (lf 7969822186296669536392) (lf 16040845519) (lf 67076786634802) (lf 16644595832)) (node (lf 128104447402121) (lf 123709622509781) (lf 3260709) (lf 128104447402121))) (node (node (lf 40133852209157) (lf 450591) (lf 140202699579599) (lf 92369177608216)) (node (lf 99516071190675) (lf 745549) (lf 1007723) (lf 98967321215016)) (node (lf 6375596059) (lf 62128917192721) (lf 8523833403) (lf 14227955796)) (node (lf 1925307) (lf 123709622395033) (lf 3326257) (lf 1925307)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 6510321749) (lf 3178845)) (node (lf 110512261177481) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 13087506460)) (node (lf 47830836371475) (lf 5167947789) (lf 132507192058063) (lf 15302295604)) (node (lf 99517413531813) (lf 6107603027) (lf 141304291852528) (lf 15436906598))) (node (node (lf 10000375941) (lf 3691307031) (lf 1008927827197264028) (lf 3244399)) (node (lf 936836693155233928) (lf 118211393167559) (lf 130857454854342) (lf 13422362654)) (node (lf 963870385950048390) (lf 6375989319) (lf 9445818464107210014928) (lf 131953610063926)) (node (lf 127005875314855) (lf 52232641372183) (lf 3227913) (lf 17047576702))) (node (node (lf 10134610055) (lf 1116994424494424216) (lf 69825364418591) (lf 116557896908816)) (node (lf 29139004497941) (lf 40136872591368) (lf 132506789388457) (lf 13423108168)) (node (lf 102814874558611) (lf 1712209) (lf 1876181) (lf 123158724870216)) (node (lf 1044936279962468488) (lf 123709622509769) (lf 3227943) (lf 1044936279962468488))) (node (node (lf 40134926082057) (lf 8523276319) (lf 53332690051153) (lf 109961363914776)) (node (lf 86321931657349) (lf 1486246157188972620) (lf 7584194637) (lf 116559507521576)) (node (lf 123705863938193) (lf 114912858284177) (lf 8188166236) (lf 139652204838996)) (node (lf 892973) (lf 9150593986187843141784) (lf 3350935) (lf 892973)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 6241820749) (lf 3318163)) (node (lf 112709673787525) (lf 1630279) (lf 1892455) (lf 123155772080156)) (node (lf 47832446984199) (lf 14832771277) (lf 140203773452463) (lf 131953475846196)) (node (lf 6641602578041397330052) (lf 1744981) (lf 3162371) (lf 16644866168))) (node (node (lf 7231862348606289805445) (lf 12349530262) (lf 53332690034719) (lf 3252619)) (node (lf 3422740499) (lf 127007083520135) (lf 130857387475110) (lf 1867806)) (node (lf 13745371906056) (lf 7449731087) (lf 1153054011731804368) (lf 14228676692)) (node (lf 6715398561535624495238) (lf 51682885550102) (lf 3211543) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 12685107355) (lf 105785658228184424664121374) (lf 126453501706256)) (node (lf 46732801155093) (lf 128107668971721) (lf 132506789159081) (lf 1867811)) (node (lf 119859250954395) (lf 53331750412305) (lf 2039929) (lf 15772221512)) (node (lf 876603) (lf 119311441666201) (lf 3195179) (lf 876603))) (node (node (lf 84122371432583) (lf 1613893) (lf 6510329936) (lf 15302066200)) (node (lf 117108257235077) (lf 1695939) (lf 132507057627309) (lf 126455112319016)) (node (lf 123156108083344) (lf 132505178579145) (lf 8523735135) (lf 14362173526)) (node (lf 15906218125) (lf 6376087635) (lf 3342661) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 3020234769) (lf 1810525) (lf 3195211)) (node (lf 92918464454789) (lf 117111747322053) (lf 141302345474257) (lf 136349643374616)) (node (lf 30238247673875) (lf 1053962173398220994) (lf 69826572574823) (lf 139649252048936)) (node (lf 1351843) (lf 132506252353737) (lf 17181958366) (lf 15302656096))) (node (node (lf 2483134469) (lf 3557179412) (lf 123709890978005) (lf 3342691)) (node (lf 113261375774854) (lf 47833655336967) (lf 60480052543526) (lf 136349911810076)) (node (lf 100615582834823) (lf 14832738445) (lf 1974385) (lf 116560447045686)) (node (lf 56628540137479) (lf 50583239688212) (lf 3260675) (lf 136354877866086))) (node (node (lf 2617434119) (lf 101717107875993) (lf 53332689936415) (lf 9663922192)) (node (lf 84672462880915) (lf 8486430125394151096454) (lf 132506789404873) (lf 16643981342)) (node (lf 6789122479188201341064) (lf 14966972615) (lf 811091) (lf 1597547)) (node (lf 2751766537) (lf 122060287959190) (lf 3178789) (lf 2751766537))) (node (node (lf 40133852209159) (lf 483383) (lf 140202833862871) (lf 85772107743256)) (node (lf 83417800140907063963435012) (lf 8560262142083443769480) (lf 893035) (lf 16107462768)) (node (lf 8117288054694580748428) (lf 62128917192777) (lf 1007707) (lf 123159530176596)) (node (lf 1532079) (lf 119311307448473) (lf 3178801) (lf 1532079)))) (node (node (node (lf 1335429) (lf 925737) (lf 51133398294557) (lf 3178833)) (node (lf 110512261111941) (lf 125907571875973) (lf 9445746397716005191840) (lf 92369446043676)) (node (lf 30238247673863) (lf 7315529805) (lf 13503521126143666995278) (lf 116560312827956)) (node (lf 29139809902597) (lf 8855378520966094717072) (lf 141304358969569) (lf 131956428636256))) (node (node (lf 9463472261) (lf 1499191) (lf 123709890928797) (lf 3309933)) (node (lf 7674566190327676371080) (lf 56630687883271) (lf 131407277777063) (lf 12080021534)) (node (lf 118209782145159) (lf 5436465223) (lf 62129789829200) (lf 126456051843126)) (node (lf 100617059377319) (lf 990910679573102740) (lf 3350935) (lf 16643981419))) (node (node (lf 10134560903) (lf 136901614182553) (lf 69825364451359) (lf 100065222246416)) (node (lf 29139004465171) (lf 44535120453641) (lf 128108608430249) (lf 12080930868)) (node (lf 7969822190145161576584) (lf 14966972559) (lf 2040037) (lf 17047249022)) (node (lf 828755251310133384) (lf 119311441764553) (lf 3309861) (lf 828755251310133384))) (node (node (lf 40134925950981) (lf 1040439) (lf 1008928926708973774) (lf 98966247473176)) (node (lf 117108257235091) (lf 876621) (lf 1941739) (lf 100066832859176)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 8188166236) (lf 15772319828)) (node (lf 1053944579064430754) (lf 136904298930329) (lf 3277107) (lf 1053944579064430754)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 53332555767837) (lf 3293533)) (node (lf 110512261243017) (lf 8412634141899923931268) (lf 1594332549051342882) (lf 109961632350236)) (node (lf 47832446984211) (lf 7315628109) (lf 140203907735759) (lf 126455917625396)) (node (lf 99517145063557) (lf 5704933395) (lf 141304291852512) (lf 1867883))) (node (node (lf 13221601413) (lf 30239925518358) (lf 1826911) (lf 3285391)) (node (lf 936836693155217544) (lf 127007486189767) (lf 130857454854310) (lf 14227767326)) (node (lf 1253401) (lf 7449731143) (lf 1153054011731837160) (lf 136351656640566)) (node (lf 127004935774343) (lf 51682885648454) (lf 3178773) (lf 136355548954736))) (node (node (lf 11208351879) (lf 483379) (lf 69825364353055) (lf 117657408552976)) (node (lf 46731190542357) (lf 43985364631560) (lf 128108474212521) (lf 14228414548)) (node (lf 120407060603027) (lf 53331750412361) (lf 1876149) (lf 15302459464)) (node (lf 1044936279962452104) (lf 136904298930391) (lf 3309863) (lf 1044936279962452104))) (node (node (lf 79790579942186610048679940) (lf 1432213954629124126) (lf 53332622934096) (lf 116558433779736)) (node (lf 99516339658901) (lf 1695949) (lf 7584194605) (lf 117659019165736)) (node (lf 123705863905425) (lf 132506252353743) (lf 884828) (lf 123159664394326)) (node (lf 7315234853) (lf 9150593986187708924056) (lf 3178821) (lf 7315234853)))) (node (node (node (lf 1089541) (lf 92484965266054652776169490) (lf 51132995575837) (lf 3342687)) (node (lf 95118293082253) (lf 47834058006599) (lf 61029808365639) (lf 15302098972)) (node (lf 84022336846697872777953286) (lf 15906513101) (lf 131407143362735) (lf 136351522422836)) (node (lf 1368103) (lf 51132995510293) (lf 3187075) (lf 17047519358))) (node (node (lf 1105927) (lf 101167352037526) (lf 53332690001999) (lf 3187075)) (node (lf 5570224147) (lf 127008023109831) (lf 132506789404901) (lf 15435874334)) (node (lf 1677901832) (lf 4058707078566841466894) (lf 1153054011597586640) (lf 14362894422)) (node (lf 8486322024707295297670) (lf 122610110881943) (lf 3227927) (lf 8486322024707295297670))) (node (node (lf 13356032135) (lf 12617998490) (lf 105785658223678075989245982) (lf 15771762704)) (node (lf 29139004465157) (lf 8560262142083443769540) (lf 136904835670185) (lf 1867939)) (node (lf 119859250946194) (lf 53331750395977) (lf 17249018073) (lf 131954818023496)) (node (lf 1342130966965354530) (lf 136903762043033) (lf 3244331) (lf 1342130966965354530))) (node (node (lf 92919001325703) (lf 46734412161093) (lf 6510313552) (lf 126454038577176)) (node (lf 99516339626117) (lf 1794255) (lf 1080994218402152620) (lf 11275165736)) (node (lf 303139) (lf 114912724066449) (lf 69827176546398) (lf 15772336214)) (node (lf 11745419407) (lf 8255168603) (lf 3227975) (lf 11745419407))))) (node (node (node (node (lf 1161947396767268868) (lf 368657) (lf 53332555817045) (lf 3244363)) (node (lf 110510650499205) (lf 125907840344261) (lf 141302345441441) (lf 139648178307096)) (node (lf 47830433718291) (lf 1679437) (lf 62129856897103) (lf 100067638165556)) (node (lf 1368227) (lf 123709085524113) (lf 140754603065566) (lf 126458870415456))) (node (node (lf 2483200005) (lf 29140413874196) (lf 123709890977949) (lf 3178861)) (node (lf 1187857) (lf 56629748359175) (lf 56631426072614) (lf 139648446742556)) (node (lf 118207768879239) (lf 15906480269) (lf 62129856946257) (lf 117659958689846)) (node (lf 10846928731713944436742) (lf 14564368581) (lf 3293443) (lf 139653412798566))) (node (node (lf 4764917767) (lf 136901614297257) (lf 69825498701855) (lf 10939924496)) (node (lf 1220629) (lf 8486466157489704943750) (lf 132506789404841) (lf 17046683678)) (node (lf 7969714099905612644488) (lf 16040714439) (lf 811059) (lf 1925315)) (node (lf 22542538801160) (lf 118761685827734) (lf 3195173) (lf 22542538801160))) (node (node (lf 40134925950983) (lf 483359) (lf 140202833862863) (lf 10200793112)) (node (lf 83418980732527781374738436) (lf 8560262142083443753096) (lf 909419) (lf 16644333688)) (node (lf 8117414157133615890572) (lf 53331750363153) (lf 1007675) (lf 15302557780)) (node (lf 1925295) (lf 136903762026649) (lf 3211569) (lf 1925295)))) (node (node (node (lf 1597573) (lf 925713) (lf 6241869853) (lf 3211601)) (node (lf 92919001391241) (lf 125908377247941) (lf 9445746397716005126304) (lf 98966515908636)) (node (lf 47830433718279) (lf 6241755205) (lf 13503584177088541573198) (lf 117659824472116)) (node (lf 10773096719422698307588) (lf 8855446076609906966672) (lf 141304358904033) (lf 136354475212896))) (node (node (lf 10000343173) (lf 3691405335) (lf 123709890863261) (lf 3342701)) (node (lf 936828446616682632) (lf 12027736546106405347334) (lf 128108608413863) (lf 12214255646)) (node (lf 819738705199775878) (lf 6376005711) (lf 141303419363565) (lf 12214689846)) (node (lf 127005338443943) (lf 1761367) (lf 3178761) (lf 16644923512))) (node (node (lf 11208302727) (lf 1116994424628740264) (lf 69825364418639) (lf 13087408144)) (node (lf 46731190509587) (lf 44535120437257) (lf 136905372803301) (lf 12215148598)) (node (lf 7969822190145161560200) (lf 16040714383) (lf 2040021) (lf 116561655005256)) (node (lf 1044928033423917192) (lf 136903762043093) (lf 3326245) (lf 1044928033423917192))) (node (node (lf 22541666230281) (lf 1040415) (lf 1144037465621479630) (lf 100065759117336)) (node (lf 99516339626131) (lf 745551) (lf 1958123) (lf 13087604776)) (node (lf 88521223381137) (lf 101553901350691461298487312) (lf 999532) (lf 131955623329876)) (node (lf 1417261) (lf 136903761928345) (lf 3309875) (lf 1417261)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 6510321741) (lf 3211615)) (node (lf 7379454313395251101828) (lf 8412670170696942895236) (lf 130307497435301) (lf 116558702215196)) (node (lf 47830836371463) (lf 7315496973) (lf 140203907735727) (lf 12080472116)) (node (lf 125906229469349) (lf 6107619411) (lf 141304291786976) (lf 1925348))) (node (node (lf 11074183301) (lf 101167352037526) (lf 53332690034775) (lf 3309935)) (node (lf 1204243) (lf 127008023060679) (lf 127558852591782) (lf 14362001438)) (node (lf 13745439023113) (lf 5302181903) (lf 1085498367919587536) (lf 139650191573046)) (node (lf 127005875364007) (lf 51682885648406) (lf 3277077) (lf 139654083887216))) (node (node (lf 13355835527) (lf 483355) (lf 105785658228184424664186958) (lf 123154966773776)) (node (lf 29138736029701) (lf 43985364615176) (lf 136905372803273) (lf 14362632278)) (node (lf 120409073885339) (lf 62127843434569) (lf 1745077) (lf 126457259802696)) (node (lf 483373) (lf 123709622509721) (lf 3326247) (lf 483373))) (node (node (lf 79791760533807327459983364) (lf 1614019) (lf 6510329948) (lf 117657945423896)) (node (lf 117108525703317) (lf 1679555) (lf 13429734148749316948012) (lf 123156577386536)) (node (lf 88521156264080) (lf 123709085573265) (lf 2089087) (lf 15302574166)) (node (lf 15906218149) (lf 6376104027) (lf 3227973) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 6241820701) (lf 3162467)) (node (lf 112710479126669) (lf 56630151028807) (lf 56631493189671) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 14832738501) (lf 8855513644349823500462) (lf 139650057355316)) (node (lf 30239321546759) (lf 50583239802948) (lf 3195139) (lf 15435915366))) (node (node (lf 1543577607) (lf 12282282134) (lf 69825498701911) (lf 3219847)) (node (lf 3025491222364862709779) (lf 118211393151111) (lf 128108608659657) (lf 876574)) (node (lf 1677885448) (lf 14027448519) (lf 1007715) (lf 15033983072)) (node (lf 1384489) (lf 122609976533143) (lf 3277079) (lf 1384489))) (node (node (lf 1122313) (lf 103916399665309) (lf 123710025195735) (lf 131951059927056)) (node (lf 46731190509573) (lf 7969930299079227113608) (lf 9150666052579048063144) (lf 15436374118)) (node (lf 1286173) (lf 62127843418185) (lf 17249018041) (lf 136352864600136)) (node (lf 1433773) (lf 123709622493385) (lf 3260715) (lf 1433773))) (node (node (lf 110511187370119) (lf 46734143692805) (lf 141302345490649) (lf 10201423896)) (node (lf 117108525670533) (lf 1925327) (lf 1080994218401956012) (lf 15771959336)) (node (lf 319523) (lf 132506252353741) (lf 141304358887647) (lf 131955757547606)) (node (lf 16040452263) (lf 14967087323) (lf 3293511) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e23ddc2a30769 0x65411547bd81b6 0xe441db47bf81fa 0x15b42a0839e8f83) (w 0x1f1622083ba8f87 0x84c3e3c0db0449 0x1f2e23583c08f93 0x7723e6c41708ed)) (q (w 0x16842d185dd8bba 0x44409c47cf800e 0x59c12d815c8fa3 0x1c409e415d82ca) (w 0x1f562a483b68fa7 0x15c23ebc3910741 0x4641dc47d98ac6 0xacc1e147db8722))) (q (q (w 0x34c11247dd88c6 0x1f8608587c48fbf 0x1f8e1f783ed0ea5 0x1f8c3c783eb0ebd) (w 0x19cc1f486788fc7 0x18123f2c7e30d0a 0xf943b247e78c7e 0xf843a747e98ea6)) (q (w 0x1dd23f4c7e907d6 0x1d423f5c75307b6 0x1fae3f583d707d6 0x12da3f6c5110b05) (w 0xadc1e347ef8366 0x1fce2a0857c8fe3 0xfac3c847f5876a 0xae41e147f78ec2)))) (q (q (q (w 0x1fee2dd811c8ff3 0x124a3fec2850759 0x84c11347ff870a 0x16a62d485c09003) (w 0xbcc2f0861b0c11 0x145c0f645c183ba 0x6c411e451789de 0xcdc19d87f49007)) (q (w 0xcee15c801a866f 0x178e0ee85ad0bc5 0x1c1a2dec63b0b79 0x1bb23fac6eb048a) (w 0x1fd63fa824b0486 0x2016171831905c9 0x1d2e373874b0035 0x201e1ed83ef0f01))) (q (q (w 0x201c3af83dd0ea1 0x10c407883ac900f 0x9e419d4809850a 0x202e0b886b88677) (w 0xe8a3fcc45f0ff1 0x17840ee480d8a92 0x203e0d9823c8bc3 0xd141ff831f0609)) (q (w 0x100a408c4910926 0x48c00d415582aa 0x1ac400d4813824e 0x49c09186b18d52) (w 0x8f436748158d6e 0x48400d4817830e 0x20663a68737024a 0x206e15e82b50ea1))))) (q (q (q (q (w 0x1ff240ec4190ae1 0x2440a3481f8862 0x208e10982229043 0x199a412c20b0c89) (w 0x3cc0a7482784d6 0x20ae13586b49053 0x199a416c5490449 0x464333482f84de)) (q (w 0x181c31d85a09063 0x71a419c2f3000e 0x18ec30348358056 0x20e62238666906f) (w 0x16aa41dc1fd0149 0x153433d45ab8b5a 0x20f61c883b48b5b 0x158c2b6483f887e))) (q (q (w 0x105407083a09083 0x21161b2847a9087 0x11da423c4130fb1 0x104c23b4849886a) (w 0x892426c4351097 0xd9423e484f8426 0x214e109823490a3 0x160a42ac54f0d69)) (q (w 0x13d42b748578962 0x216e085813c90b3 0x15ba42ec07305a9 0x1dbc29a885f89e2) (w 0x9b43924861841a 0x12bc43086f30366 0x4f2430c5630962 0x153c43048638202)))) (q (q (q (w 0x218642b854f0ee6 0x1c4a432c0d50d1d 0x104c2b848678a9a 0x168c2d0800690d3) (w 0x168e2a6879c8b43 0x15343bb485790ae 0x89c2a483a090d7 0x158c434886090db)) (q (w 0xc74280486190ae 0x4fa18ec5350a76 0x1544433486f80e6 0x21ce03982d290e3) (w 0x15b243ac1010271 0x150c11248778622 0x21ee2b880db10f3 0x104c43d487d8dd6))) (q (q (w 0x104c43d85ac90ff 0x181e30382f29103 0x97e130825f03d9 0xe7c130c5410ae1) (w 0x162c428871a9107 0x211c2a8870b0e3e 0xadc43084131102 0x220608083c490c3)) (q (w 0x2192442c0db044d 0x294057486581b6 0x222604c8166910f 0x1a445c411073d) (w 0x4fa2cdc59d0b36 0x4441dc459d81b6 0x223e3f086ac911b 0x223a448c4410d59)))))) (q (q (q (q (q (w 0x223e2a8829b10fe 0x104c447887b0e1d 0x43409e488f8aa2 0x218444785ac9127) (w 0x223e13786b690c3 0x1aba44ac0c70271 0x9bc35748978216 0xee42a482349133)) (q (w 0x22762a687669137 0x1bca44dc1111135 0x8ea44fc1b3041a 0x35c09f48a18abe) (w 0x2186430889c9147 0x11ea452c26d0ee5 0x2182453c589086a 0x27405848618a9e))) (q (q (w 0x22ae2a185709153 0x20fc39248ad844a 0x20c05648af84da 0x22c61368732815b) (w 0x1c9a457c29b115d 0x22be45788b384da 0x1cdc45ac26b0d8d 0x22e60708224916f)) (q (w 0x1e7245dc54f1149 0x22ec20985710ac6 0x111c23b48bb8a9a 0x1cdc3578413117b) (w 0x22ee2a788bb0e4a 0x10d422083c50f05 0x104c363855d08ee 0x1e0a45fc54f0ee6)))) (q (q (q (w 0x22fc08081290f8a 0x1d8a3e2c29b0d8e 0x4a445e84130776 0x2284223829b0202) (w 0x1ada45fc7c50a9e 0x1ada460c129107e 0x212c21a843f078a 0x1f1445f86b51182)) (q (w 0xa6c2a7855d1176 0x111c1dd455d90c2 0x22ee08c86c68f8b 0xe4445fc4410769) (w 0x185a460c86b0536 0x11743f3c2f30fce 0x2b604c80ac88bb 0x1aea12dc25b04c5))) (q (q (w 0x2540a748c38a9a 0x231e08083b8918b 0x2154460c8c11185 0x23262a083b490ab) (w 0x1dba42ac26b10a9 0x21542a78725113e 0x2156460855d0b16 0x229a44fc1290789)) (q (w 0x162c3b7874f06ca 0x21264248588914f 0xadc2a788a70826 0x1576258855d10aa) (w 0xd142c088af116d 0x15841ee83ef0586 0x61c0dd824d0a9e 0x12c4257805d04f2))))) (q (q (q (q (w 0x1dda42ac55d10c2 0x1e741ee829b107e 0x4043e286b4907f 0x20fc3b187730476) (w 0xfbc16183450b02 0x153c2b0854d07ba 0x17413c829b0492 0x157443084b1095e)) (q (w 0x20fe106876e8f8b 0x1bcc2a7854d063a 0x79c0d788470a9e 0x15743e2885503be) (w 0x1eda430c4af0962 0x153418e88a7841a 0x6bc2c188610e0a 0x1f1442a81df03ce))) (q (q (w 0x6be25884af0aba 0x1dca18ec3911119 0x1c7a257c54f0f92 0x83438244b18aa2) (w 0x6bc3c885910f6e 0x12bc39b455d90ae 0xee2257c55d0366 0x204c3c1855d8722)) (q (w 0x53c0a480890202 0x31c07086a702e2 0x6cc39b8213044a 0x157c3b9820d0e0a) (w 0x12bc34383ed0a9e 0x1edc13c829b030e 0x215c0d787910b22 0x15343c244af8962)))) (q (q (q (w 0x157e106878c8963 0x12bc2c681af0b16 0x42c35c47c590ae 0x215613586b89027) (w 0x1bdc0d988618e52 0x215c257858d0f8a 0x107c2b844af835e 0x215e20f87d68f8b)) (q (w 0x4c09848af81c2 0x151425148c1802e 0x14142be48cb8772 0x233e20f83a0919b) (w 0xb7c171838509bd 0x118c1e048d187a6 0x235622f83c091a7 0x1d2a46bc12b078d))) (q (q (w 0xda432548d98256 0x1f162b187c491b7 0x237602d805d0479 0x129a46fc3470a41) (w 0x13c0a648e18a8a 0x2396094823a91c7 0x1242473c53f0945 0x109c24648e986ea)) (q (w 0x22c41448eb88be 0x140c14d84ba91db 0x23c6080823c91df 0x23ce0a6802f0291) (w 0xb5a47ac4050759 0x6dc11c436986d2 0x238647083b891ef 0xf1247cc2a30775))))))) (q (q (q (q (q (q (w 0xa8c1dc48fb8796 0x23fe02884b691fb 0x1a480c4bb09c1 0x6e411e45ab8b56) (w 0x1ccc08c86c28373 0x24160ff82389207 0xf12483c2bb05c9 0x82c32f490988ca)) (q (w 0x1314172490b841a 0x384467490d870a 0x244615d890c921f 0xa0417988370bed) (w 0x20ea489c4f3106f 0x13bc291405580aa 0xb1e13c82c68a47 0xb1228fc4ef0a3d))) (q (q (w 0x9e416142c584f2 0xa6613b82988587 0xa52149c2770525 0x9dc14b429584ee) (w 0x1f761e987dc852f 0x6f20ddc1870375 0x13bc29041bd830e 0x13fe27684fe8a43)) (q (w 0x140227ec4ed09f9 0x6140cd450189da 0x66e27788de830b 0x69a27bc4e509ed) (w 0x5fc0d541a782fe 0x5fe0bf81a88357 0x143a0d4c1810439 0x139c286421d89ce)))) (q (q (q (w 0x125627484948a1b 0x6420c7c17d031d 0x1ba440c419182fa 0x2b60b780ac8a1f) (w 0xcda408c2771021 0x106423b4337889e 0x20ee27289129033 0x1a2d3c5a7000d)) (q (w 0x1694003459f8b3e 0x16962ec81dc800f 0x7722ecc5db03b9 0x17b40d441dd8bbe) (w 0x6a62f781a88bb7 0xbca2efc60305e5 0x182417945ed8c0a 0xbce30582f28bdf))) (q (q (w 0x1252301c6210929 0x188c24a46058c4a 0x125630f84948c13 0x177a2d2c63d0b49) (w 0x18f424a45df8c7a 0x171e31f85c6892b 0x167a305c63f0c51 0x18fc2ec459f8c7e)) (q (w 0x17b631f85ec8bb3 0x17222d9c63b0b65 0x18ec2e945c98c76 0x17de31d85f68ba7) (w 0x180a2fec63b0bf9 0x18d42e546038c76 0x1e31a80068b97 0x170a0eec63503b9))))) (q (q (q (q (w 0x186c2fc45c38c36 0x17fe30d85fe8bf3 0x1852308c61b0c21 0x186c30c46158c36) (w 0x169e30d85a68c33 0x173a2f7c61b0bdd 0x17cc2eb45cf8be6 0x16e62f985b88baf)) (q (w 0x6a2f5c5f30bd5 0xbec00d45f38e8e 0x9de13b801a85f7 0x6a30dc7450035) (w 0xbdc00d427984f2 0xc06180801a85ef 0x6a30fc6ef0035 0x1ce400d46218e82))) (q (q (w 0x189639d801a8c47 0x6a314c74d0035 0x1cf400d46358e92 0x18f6390801a8c77) (w 0x6a31fc7430035 0x1cfc00d46718ce2 0x1c26384801a8ddf 0x6a327c64f0035)) (q (w 0x64182401b8d26 0x1a4e36883048033 0xc12007c00f0609 0x1b8c3494015802a) (w 0x17ce37185f2860b 0x181230dc6e10c35 0x60c30446058306 0x12560c184948c13)))) (q (q (q (w 0x187a0c1c1830c05 0x1b7431046038d92 0x188636986228c3f 0x18a2311c6d50c49) (w 0x1b9431a46258dd2 0x18d636b863a8c53 0x18fa31dc6cf0c79 0x19a4338463d8dbe)) (q (w 0x19c636c86ee8c7f 0x193a349c6cd0e11 0x1a2c00d46478c8e 0x193e03f89108037) (w 0x1b3610b82150f9d 0x1b3e1148225031a 0x3c00a80190e95 0xa3417346d18f5e))) (q (q (w 0x9da369c4d1070a 0x1d2a36bc1250242 0x14ca36fc1250242 0x52299c4f906fe) (w 0xb92370c46108ce 0x1c52371c38509b6 0x1682377c70b0546 0xedc1dd8399054a)) (q (w 0x114422585ee8e13 0x9bc13587368e43 0x119c1ba84888e73 0x1acc13587228e77) (w 0x6cc26381d28e7b 0x49409086928e7f 0xe541c988328e83 0x1d161b282d68e87)))))) (q (q (q (q (q (w 0x11f23a3c41310a1 0x2034112474986c2 0x41608285a08e9b 0xd861ac836105e5) (w 0x16fa3d7c43b08ed 0x11da3e7c11f000e 0x1eba406c4070872 0x40c09c4833880e)) (q (w 0x11a436848df8196 0x244e13586c49223 0x1d2248ac4470d89 0xacc3e547498822) (w 0x24660cf8234922f 0x1ecc00780150c49 0x26404380b49237 0x18c084813c810f))) (q (q (w 0x4160868104923b 0x1a7a086c0730279 0x189248fc695056e 0x13ac2b74921825a) (w 0xd414a492389ca 0x13ac2b649258646 0x24a62b38570924f 0x71a46cc12d11b1)) (q (w 0x24ae031813d008a 0xdb4306c5df0c19 0x24be15b83c0925b 0x1602498c3cd0789) (w 0x151c25349338a22 0x17ae2f582f2926b 0x15c2493c4e5124d 0x11c25349378aca)))) (q (q (q (w 0x1a406c813e9273 0xccc19c84a29277 0x24e60228938927b 0x14ea2f4c5a10bd1) (w 0x9a42e0493f8a22 0x13ac273857c9283 0x251615b84b29287 0x15f24a3c511098a)) (q (w 0x2526221847b0662 0x1d9a4a5c233038d 0x253e209894d8aae 0x71a4a8c0631125) (w 0x2f41d04953804e 0x64449540bd8196 0x17842ee85a70b92 0x87c05e892b9252))) (q (q (w 0x255649d86db0f2a 0x255409c80cb1255 0x80c36d8795043e 0x15d2495c94d1276) (w 0x253c495494d83e6 0x162428885989257 0xf343f8494f8b0a 0x12e628884b892ab)) (q (w 0x9e24abc5150b01 0x9bc35d49598032 0xc2418687c292b7 0x17bc31684f692bb) (w 0x258628884b492bf 0x80c2f04963898a 0x3c00a863492cb 0x9d24b3c77d0032))))) (q (q (q (q (w 0x245423b49698be2 0x25ae28884b2922b 0xf1a4b6c8d90789 0x25c615c896f825a) (w 0x1b441bd828505bd 0xf041e38469009a 0xe7a4b9c2b9122e 0xf3449749758726)) (q (w 0x25e614d83c292ef 0x247446f893b0b41 0x110c21c85ee923b 0x110c21c860692f7) (w 0x1ecc00c891a92fb 0x25fe13586ba9237 0x11f24c0c3470b11 0xa6c1e4436386c6))) (q (q (w 0xf1a4c2c1011307 0xae44ac49878582 0x5431449598566 0x11f24c4c7ab0032) (w 0xa64171498b86c2 0x7fc0dd498d900a 0xb724c7c4b70966 0xb724c8c2e50062)) (q (w 0x4b41e149938532 0x158c2be49958572 0x14ee28a853a932f 0x11ea2f5c5eb0421) (w 0x26661aa82d10666 0x18b249ec93d08f5 0x266e27b82810bf2 0x169c08281a50469)))) (q (q (q (w 0x128a4cec5e10bba 0x24f44cfc331065a 0x26860d68238927b 0xb6059802d0161) (w 0x15d2059c44508f5 0x11a41e049a389e2 0x12cc25784b4934b 0x16fc08e49a78aee)) (q (w 0xd9c23d49a9800e 0x26b61b884909357 0x2924d7c505132d 0x53a029c34d00a6) (w 0xb121a6c08b01f2 0x13c47f49b180a2 0x23fe27c853c809f 0x3cc4d9c083029d))) (q (q (w 0x26de09483c6936b 0xb124dcc44108ed 0xf1c1e289bb868a 0x26fe0418602937b) (w 0x2706283829f0945 0x53a4e1c1190f81 0xa024e2c149009a 0x12d24e3c59b0bea)) (q (w 0x11ea0d7c4b3035e 0x43c2d549c98882 0x181c1798709020e 0xcde19b833c9397) (w 0x11da19ec509053a 0x15d2284c409086e 0x12424e6c41709e6 0xfec1d049cf870a)))))))) (q (q (q (q (q (q (q (w 0x22441443fb87ee 0xe141e9848893a3 0x3fc14583ac93a7 0x275e1c5848e93ab) (w 0x276628c82b50965 0x65e12581970455 0x161a4edc0a102b9 0x277628a858788ce)) (q (w 0x12624c9c9911325 0xddc24849df8512 0xf141a283c693c3 0x279606d87d093c7) (w 0x20124f3c08f0289 0x128a4f4c2b70992 0x16c1e249eb8a06 0xafc1e149ed8782))) (q (q (w 0x1641ec83c6857f 0x27c6063822493df 0x27ce1bc828705bd 0x524fac2890759) (w 0x12223fcc7dd0ff2 0x49c15f49f788ca 0x1b4e04586d2857f 0x49c15c89f30ff1)) (q (w 0x7ec27f47f980fe 0x27ce230840289ff 0x12da4fcc08b05bd 0x132415b898f13de) (w 0xe0c04f80b493df 0x27f60c4849893f7 0xe7a4ffc2c50781 0xe141734a018826)))) (q (q (q (w 0x28160d981d09407 0x1fc0a64a078332 0x24ca505c1251413 0x1444db4a0d8b1e) (w 0x284617c846e941f 0x532509c3db0fe1 0xf5c4844a15812a 0xdbc30885d4942f)) (q (w 0x163c1ba853a9433 0x3c00c86228a77 0xbca50dc76d002a 0x129a50ec31507ee) (w 0x38c2d54a1f834e 0x104c4414a2181a2 0x5400c863e9447 0x52512c681001e))) (q (q (w 0x2622513c37106f2 0x7324c4c7ab001e 0x8920e6c037005e 0x158c40e46cd8d9a) (w 0x52404883f0903b 0xac4d44a29828a 0x8941148213042e 0xf5c1e149a9873a)) (q (w 0x13043f74a2b8252 0x46c48c818e945b 0x17842ee85a70b92 0x88c0fa8574945f) (w 0x77c0f282629463 0x8d402483b89467 0x6041114a358236 0x23f20bec6cb02fa))))) (q (q (q (q (w 0x6cc11c41818722 0x1b6e2aa86da8d97 0x28de0d881250479 0x4c251cc2410475) (w 0x8e412e81b10186 0x28ee121823a84bb 0x11ea3f9c7f3076d 0xc441684a3d86a6)) (q (w 0x158c21f857c947f 0x290e20987d69483 0x11f2522c4f70add 0x1f40a24a4786ce) (w 0x1b6c0be4a49824a 0x1b6e28889a682fb 0x28b2525c3ed0ac1 0xfac3ff4a4d8536))) (q (q (w 0x23161f588c48fff 0x5240a2809507e1 0x293e04a814687e3 0x1b6a1a0c3410925) (w 0x48c3f846db8986 0x5d41c5849094a3 0xeb42a9892494a7 0x21a52ac167124b)) (q (w 0x13fa043c173070e 0xf6c5284327864e 0x193e1f5864e89ff 0x27a239dc58f0e75) (w 0xfac36949e987b2 0x28762728a1c8da7 0x1fe2524c2451491 0xf344b947f987b6)))) (q (q (q (w 0xcf6227833c92e7 0xcf24aec41b12b9 0x1044179433d86ae 0x14642c34a51880e) (w 0x16ac302854a8b0f 0xa941518115045e 0x8be0be83b5076e 0x275a4e3c17d138d)) (q (w 0x41c1dc49d78b1e 0x29661518a578732 0x17a60be85e90421 0x122252dc2a30945) (w 0x69a52ec38507be 0x41c1db4a5f8082 0x49c091862494c3 0x299630b845a94c7))) (q (q (w 0x86c11a4a678bda 0x21dc1cf4a69822a 0x16d40724a6b8836 0xfc2536c17d0b36) (w 0xcbc16a43f18496 0x64241ec29d107a 0x3ac0a44a6f83e2 0x11043c14a718246)) (q (w 0x10fc3634a73888e 0x1d72539ca730d6e 0x12321b5c36b06ce 0x46c53643418682) (w 0xf2253ac111022a 0x119c2474a7788ca 0x1441e14a7986e2 0xadc46a4a7b809a)))))) (q (q (q (q (q (w 0x42c22583b694fb 0x180630082ae94ff 0x5f4224844f0b81 0x1f1e10a87c69503) (w 0x166a367c17d0d9d 0x5f4003459b82fa 0x167e0be859e800f 0x16aa3a1c17d0e85)) (q (w 0x5f42d045ab82fa 0x169e0be85a68b43 0x178a2f0c17d0bc1 0x5f42ee45e382fa) (w 0x16960be85a48bbb 0x7722ecc17d0bb1 0x5f438441dd82fa 0x1f3e0be87ce8e13))) (q (q (w 0x17024a0c17d1281 0x5f44b245c182fa 0x24760be891c92cb 0x2672082c17d0209) (w 0x5f44e5499d82fa 0x26a60be89a89397 0x2882366c17d0d99 0x5f45174a2182fa)) (q (w 0x28be1aa85c082fb 0x2a0e34283d10f01 0x2a0c1e783e70ced 0x3a4079874a87cf) (w 0x169c2ea817e9507 0xffe1ff846e950b 0x1782543c5530eed 0xa9c2534a898b4e)))) (q (q (q (w 0x2a3610385c09517 0xd943a8492d925a 0x2a460fb8536951f 0x1e4549c59b0b5d) (w 0x63c2d385cc952b 0x17742e981a6952f 0x1d2c03e814c9533 0x19c254dc9d10dbe)) (q (w 0x1e2c00c800f002a 0x2a7e2d582f2953b 0xf12550c26512c9 0x34c34b4aa38256) (w 0x7e40b34aa581b6 0x29ec0a341f983f6 0x184c21141fb824e 0x9c54b46138bbe))) (q (q (w 0x1fea53dc223044a 0x42c09c47fb8b3e 0x840f886cc954f 0x4e409f8229021e) (w 0x17c408482749553 0x9d62ee81dd0b42 0x17c60da82c1096d 0x29b2555c3db1041)) (q (w 0x10dc3034a6d8172 0x3844564aad887a 0x2a7a558c41f155f 0x37c0678ab384fa) (w 0xa741c88857073e 0xf941d64ab5854a 0xb7a55bc28b01f6 0x2ae614583ad005e))))) (q (q (q (q (w 0xb0a55dc19d0969 0x12f425a4abd80a2 0x181c2fe82ae957f 0x2b0e094823c9583) (w 0x2b160a680c1029d 0x2b1e09081250be5 0x53a564c4f50b81 0x16ac3004acb81f6)) (q (w 0x8d42a4888c8c03 0xa6c44d8730959b 0x12d4259819d0366 0x226e27789450efa) (w 0xb0a567c5890f65 0x1644714ad1824a 0x48c076814a91c7 0x2b5613786c095a7))) (q (q (w 0x53256bc5570ed9 0x3a413c4ad98252 0x2b6e0b7814701e6 0x1cc456ec26b0d81) (w 0x2b7e23285928e63 0x2b8627784650b11 0x2b84571cad50f65 0x11b6236858895cb)) (q (w 0xb92573c54d0f2d 0x27b44ff4ae98122 0x2bb62a9829295d7 0x8fa574c3db15d1) (w 0x2a4c03b4aef8202 0xab408d88e080ef 0x2a4e2e485dc91c3 0x2bc62b2840b0ad9)))) (q (q (q (w 0x51a579c4ef0b05 0xb124d8c3c71362 0x21d411d4af580ba 0x2be606d874c95ef) (w 0x211257dc5630add 0x169c2ea4afd887e 0x1eec2a28a5a95ff 0x2c0e22386c09603)) (q (w 0xb12582c5490f75 0x3244ce405780ae 0x1df2584c0d7160f 0x40421a843f0786) (w 0x1974037813d08f6 0xb6416d83890dfe 0x14e41a9853509b6 0x1772037c4ed09de))) (q (q (w 0x32454f42d9820a 0x2c2e10a822285b7 0x11ec21a84ef0b11 0x2b9c2388595161b) (w 0x13b4277853706a6 0x134c3cb4b0f8f56 0x1b02589c7ab1623 0x138c56e827504ce)) (q (w 0x4f409f80b90aee 0x1bfc03982031146 0x2b5a13ac6811626 0x13bc42487190826) (w 0x11c42ca8b0f04ea 0x112454f427595ce 0x2b5e20589749093 0xa8c1cb84490769))))))) (q (q (q (q (q (q (w 0x1e2c2c78ae295bb 0x1972589c7ab161f 0x189a58ac38b0416 0x1f3a58bc4f70b4a) (w 0x12840e34b19842e 0x2c6e2d389648943 0x2c4a306c60d06dd 0x10242b8427584ea)) (q (w 0x13443cb4b138aca 0x13bc58683530a6e 0x16543ad87ab09da 0x9d45878ae708e2) (w 0x1bc3d942758f56 0x1d6c1c2878b161a 0x13b4277853906a6 0x13bc58a853880df))) (q (q (w 0xccc303459589da 0x11f423d8409082e 0xa42d085950f16 0x4f409f80470172) (w 0x1bc42e807305ae 0x13bc29c835309c6 0x2c4437f406f89da 0x13bc13a853500de)) (q (w 0x1be34087ab09da 0x1ac032859f0bcd 0x1cc16b42758422 0x16561c3848a8a6b) (w 0x67e2ee819f0b41 0x2c362b283f70ad9 0xd82587c5990b05 0x2c4623b847b0812)))) (q (q (q (w 0x2c56083810f0b55 0x1bfa58ec5670add 0x168258fc06f041a 0x4e40218399003e) (w 0x42c2ee83bb076e 0x138c360885b04ce 0x2c8603782090d02 0x2c843be8ae50f15)) (q (w 0x226e266889a95cb 0x2c7c44d88450eb5 0x1a060378ae50d02 0xd843adc1f30a59) (w 0x12454c81a70bae 0x15a42b584a50946 0x1e8446685050a7e 0x2c7c0df84e30d02))) (q (q (w 0x15a60378ae5045a 0x13bc2b48b0f0f65 0x2b9c57284710a4a 0x14b22b4c73100de) (w 0x824540830b062a 0x1bc271857b04d2 0x104423e44e38ad2 0x10c0208acc8ad7)) (q (w 0x17642e8457b8222 0x15b4185852c8d03 0x138c3ec47a189e6 0x15a421a84ef159e) (w 0x2b543d98ae10efa 0x1a040bf44e38f16 0x138c58185688d03 0x1ecc2cc85809137))))) (q (q (q (q (w 0x10d429284ef1136 0x1bc27184710ad2 0x9a42f0406f95ce 0x15a61c88a6a89c7) (w 0x3b43508ab10ed9 0xeb244dc06f01d2 0x226c2f94a6b8062 0x8dc479814911c6)) (q (w 0x11fc2c445f380de 0x11fe3d98af309de 0x11fa3cbc5550f2d 0x14e223fc78b15aa) (w 0x1eac32e858f0716 0x13b4277820d0416 0x14c016865c89db 0x1eac2f9820f158e))) (q (q (w 0x16242c784830902 0x13b437f824515e6 0x1c6403781e709de 0x2b543d9878b0e62) (w 0x227a029c47f0f2e 0x3d41f841e787ae 0x120629f84a488ff 0xc0c17f84ef08d9)) (q (w 0x14c2388ae3075e 0xc0e20b836285ff 0x23821b1c2650bb9 0x4a451d446d834a) (w 0x120e17f877d00de 0x52a276c2450475 0x68c545453981f6 0x5bc5558a548347)))) (q (q (q (w 0x82c07b83d10cba 0x104c20286a10eda 0x1bfc13184771032 0x1bc09481eb03c6) (w 0x120c02982ff0efa 0x1df4037812909da 0x1702037c73105fe 0x111c56741e386b6)) (q (w 0x10d402984ef0d82 0x1524421405380de 0xf6c527406f9172 0xbfe07185a083d7) (w 0x120e031810f0275 0xed4277c04714d9 0x199a2f9c3910f82 0xccc1dc465d8226))) (q (q (w 0x16ac15683b88d43 0xfdc4ba46c1962a 0x1bfe2fd82f30502 0x13ac0ed85db0a95) (w 0x159c12a854a83b7 0x3641c885a70bc2 0x87425245db8196 0x18e411a826d0a8e)) (q (w 0x18e608886c10342 0x1aaa38cc335132d 0x13a40ed4731954e 0x1db6031813c83b7) (w 0x102c49b477d821e 0x1e5e10686c28f17 0x1aaa3b6c76d0b41 0xff42b847ab84de)))))) (q (q (q (q (q (w 0x6a244dc3f70f67 0x6ac0e3425584aa 0x238602481c68357 0x238e08780630772) (w 0x152c0c881d70351 0x17442e683f90356 0x1814039829d1396 0x2c544e3859f0b4e)) (q (w 0xed408781070222 0x24ec4e341a9861e 0x76c0d449758546 0x43c0838111000e) (w 0x159c52241a99276 0x177c2e086271477 0x25d2545c40b148b 0xe841d181a9061e))) (q (q (w 0x41c1c883b5043e 0x6aa0d4c7c1021e 0x9a44b2497594de 0x176a567c5a7158f) (w 0x29bc0e3849f0406 0x17442e681db12ea 0x4dc2cf85a7000e 0x44410f81a901b2)) (q (w 0xed43e0810f020e 0xcbc17941a98722 0x1c4e381db10ba 0xecc0838111162a) (w 0xe84187893b093f 0x87c0d483fb0906 0x1ea22edc3910746 0x176c09c4ad58a5a)))) (q (q (q (w 0x25941018a3a8bb7 0x1c0ed862d041a 0x36406585a70722 0x2b8610f8111021e) (w 0x1044571cac708b5 0x6a41fb8ae105d2 0x1c0ed86170216 0x32c2cf85a70722)) (q (w 0x44408785db01b2 0x8341b74ae1843e 0x271c177885d0416 0x16841d9849f155a) (w 0x167c00381db0c1e 0xdbe10f8111021e 0x76c30b810b15c5 0x43c2cf85a7000e))) (q (q (w 0xc2423e821f0222 0xe7c1b782e905d6 0x3640d4839115c2 0x238a1b7c5db0196) (w 0x183e2e785ab14de 0x172c003819111c5 0x2b3a0c8c1d903b6 0x116c0ecc13d00c6)) (q (w 0x32c30781910c3a 0xee4199821f01b2 0x6a41fb839106de 0xccc0c88a510bb6) (w 0xdbc30781a90772 0x87c2ed80d90196 0x116c13688e38722 0x6a41dc833307ee))))) (q (q (q (q (w 0x32c1b7860f0c3a 0xe4410f85db01b2 0x14b431c8600959f 0x11cc4a884e70a6a) (w 0xe744718acf14a2 0x364065860f143a 0xee4199821f0bb6 0x18e60d4839106de)) (q (w 0xbca471c26712c9 0x32c30781910836 0x9ac1c8821f01b2 0xee419983f70c72) (w 0xe442ed836f0352 0x17442e689748c73 0xa944a8c59f0b4e 0xbac37f80730546))) (q (q (w 0x6440ec4acf88b6 0x2b3c1c880d90196 0x18741dc83330322 0xe4406c80cb0c1e) (w 0x152c10c89648323 0xa8c15286050b4e 0xbc417583fd0dfe 0xccc0c8826d08b6)) (q (w 0x183c30e81a90772 0x176c06c80cb06de 0x71a0c8c391043e 0x17340d081a994de) (w 0xa020ecc5a70c02 0x4f423e80730612 0xdbc30785fb0322 0x87c2ed80d90196)))) (q (q (q (w 0x6461c88639073e 0xe7c14082ed11c5 0x18c2d3860f0bf6 0x87c06580d90722) (w 0x18e40c8885b00e6 0xb2c4e341918bb6 0xb2c41b42ed8046 0xee409d83330046)) (q (w 0xc3c3e083fb05e3 0xdbe1c883a10746 0x6441fec5550df1 0x176e184847c8323) (w 0xa7420589231395 0x1f040878107138e 0xe841d1830f076a 0x1ab2307c93b0722))) (q (q (w 0x42c307863981b6 0x1702307c1910f82 0x1bfe4cb8943066a 0x120c38b849f05e1) (w 0x41c43789c685e3 0xe841d1830f0906 0x85c2a5449f8722 0xdbc17684eb09d2)) (q (w 0xbc424f83b90276 0xe8c18783fb0906 0x1ab2178c3910742 0x644178436f8216) (w 0x15a417942f18c1e 0x127e224844f0ac6 0xbc406d81910d59 0x18c2d388e28c1f))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c30780cb10b6 0x24ec178819101b6 0x2944196847a80c7 0x183e2d384e285e3) (w 0x18c37580db0e61 0xe1416e41918322 0x131435e4731898a 0x240c1f5838505ba)) (q (w 0x159c4b24a6f8d66 0x173c3024acf8a96 0x17142e9897495c3 0x1bfa571c5df0c0e) (w 0xc3c134840b0406 0x271a37fc391076a 0x25d232ec0470cba 0x173c2eb85ab022a))) (q (q (w 0xa7416582a305e6 0x289232ec0470cba 0x29e44eb84f908c2 0x5cc2c784d10a7a) (w 0x8343208683070e 0x197413f86730416 0x1a1c42b840b0cca 0x10141da87c10dfe)) (q (w 0xe441d083a3061e 0x25d232ec67b0cf2 0x20dc16582a3045e 0xbcc2eb85cf0ac6) (w 0xac2508ac0845f 0xcd4117827f0046 0x25d2117c40b132e 0x125430285c50bae)))) (q (q (q (w 0x11c187822e8943 0x8be3e08391076a 0x12842a583f915c5 0x8f2250c9510176) (w 0x12fc25c45d78486 0x1d4c3c887870f1a 0x125456746058f0a 0xaa405d85f50bf2)) (q (w 0xc3c41b89c70502 0x28ec2ec4495808e 0x6ac2e885f58c16 0x80c1068a8b0552) (w 0x182e18780230056 0xa7416582a30941 0xc3c1c8860b092a 0x271a24ac40b008e))) (q (q (w 0xbb415181a1106a 0x9fc14e8a9e8943 0x83453786048dff 0x271c01581c7033a) (w 0x45417684a10dfe 0x102c24a822d1386 0xe8c187827b045e 0xed4023829b0742)) (q (w 0x64432e87c10722 0x1c5c2aa8794845f 0x19ea117c22f05db 0x128633684958aaa) (w 0xe441d08413045d 0x103420e8a9e845f 0x7c4a9460581be 0x16a4137811c8cbb))))) (q (q (q (q (w 0x20d602380b912ca 0x6444a1826904da 0x1f041c883b5045e 0x254e11f866e90af) (w 0xb5a512c19d0bad 0x1c8c51dc29d0c1a 0x1ccc0b8858f0ffe 0x1cbc39b87290d22)) (q (w 0x254c20d840b144a 0x71c105820d033a 0x10142f9801f004e 0xed43e08101073a) (w 0x76c47149538722 0x28963fd85a7000e 0x11c05c895301be 0x254e3e08391076a))) (q (q (w 0x13ae27584e90a95 0x240c2c787ff0d65 0x131425c4a6f82e2 0x29bc3c3878d0ea6) (w 0x106c20584eb1476 0x68433386c70d12 0x82c106819d0462 0x17cc00f8027038e)) (q (w 0xa6c3e0839d080a 0x270c1168391076a 0x5d432244b992a6 0x215c20f84b89477) (w 0x29e610f822f0322 0x169c10f81db158d 0x9b41da8047000e 0x29e41cf80290172)))) (q (q (q (w 0x87c11787c10722 0x29e60c5822883b7 0x2c6a567c02b0451 0x183a571c0e301a2) (w 0x183e1d18a79159e 0x1ab241ac2691069 0x8bc38b88351386 0xe441da81db0322)) (q (w 0x29e42ee41db8f82 0xa44a8483584e2 0x11c2d0883492a3 0x1fec3e08391076a) (w 0x1f041c883b5008e 0xb2c15181aa906b 0x2b9e10b822495cb 0x20d64a1818d106a))) (q (q (w 0x20d411382170c1d 0x1f041da80471286 0x9c4571460f8722 0x38c06887fb1286) (w 0xe441da860f008e 0x6440ed826d0f82 0x95419a85ee83b7 0x9564a185430afa)) (q (w 0x288423b894305e1 0xe441da80470c1e 0x64442b826d0f82 0x12f44b541db83b6) (w 0x152c10a85dc85e3 0xa8c37f860907f2 0x6342d085a7138e 0x8a4023830f0722)))))) (q (q (q (q (q (w 0xed41d083a314f2 0x248c57387c10722 0x5c43ff43f9845e 0x106c20586068c1f) (w 0x81610285dc906b 0x169c42bc21512c9 0x2bce13385dc95c7 0x254615182cb12a1)) (q (w 0x88a581c92315e5 0x248c581818b10ae 0x38c2d385a10ff6 0x88a42bc0b9008e) (w 0x64442b4ae395c6 0x1f041c883b507f2 0x8341858a1890af 0x9c16b81ab0416))) (q (q (w 0x1c5c30285f3003e 0xa8c4a8839f12a6 0x2bca302c391053a 0x2e45124a198b42) (w 0x1f041c883b5008e 0xfac0ba8820944b 0x1c44336870b0c96 0xa41cf820b12a6)) (q (w 0x76c0c88605144a 0xfe405c8101018e 0x1f041c883b5008e 0xc3c4e343f990ae) (w 0x2002302c3a10746 0x2a8242bc0e3031a 0x15d24a9c21309d6 0xe444a94a258622)))) (q (q (q (w 0x46c08a88570b4e 0x96612c854a9543 0x1dc102825702c5 0x271c174831303b2) (w 0x1e2c55a85a1073a 0x17cc20f839f124e 0xe441da8aa1045e 0x1f0408d8191022a)) (q (w 0x12e4356407787f2 0xe7c06f81190322 0x2a8411780770052 0xe441fc81db0f82) (w 0x13ba0ecc41300ef 0x1f041cf83b50052 0x76423b41db8722 0xb54140407780ee))) (q (q (w 0x9f415286fe83b3 0xee408b8a20840b 0xe4413e820505e6 0xfac4e7422f81a2) (w 0x1144225822e84af 0xc4e02188e0845f 0xbcc51081170772 0xfe61c884510896)) (q (w 0xee4022803f038d 0x45c1dc43138626 0x13be0c382388973 0x1b3a2f9c2170b55) (w 0x83458b48e194f2 0x150c10a856f139f 0x106c53c82251246 0x2ad61c883a11543))))) (q (q (q (q (w 0x271c3fd8ae50771 0x15cc272831107f2 0x167c2e88543073a 0x38c1c882210626) (w 0x1fec350457381a2 0xc4c2d083f9106a 0x106c06880e30722 0x15cc1cf892307f3)) (q (w 0x88655a83910442 0xe44275892912c9 0x2afe2888abe8ae7 0x34407185a70ae5) (w 0x15ce55a839d0442 0x24a42ba8311139d 0x17b41178a64939f 0x273a117c0e3106e))) (q (q (w 0xe742b983130316 0x2ad41c8822109d6 0xee2189c19100ee 0x16fc1998451023a) (w 0xe44510800705e6 0x2a2a003c0d101c6 0x16fe20d8573841a 0x18aa0eec1dd12d1)) (q (w 0x2c742a584f70306 0x12a40c1c1dd0ace 0x11441dc820d008a 0x16fc1998339089e) (w 0x1c20d839109d6 0xfdc20d83f90316 0x8842758313073e 0xe4403b8191156a)))) (q (q (q (w 0xc4e0d084a88443 0x213c06885a712a5 0x215c1c88213146a 0xb2c4ba42218442) (w 0x19c2165c3b911fa 0x12e422d43f9824a 0x17b441b8617054a 0x17e42e644b98002)) (q (w 0xb540d4828109d7 0xcbc1dc803f008a 0xee242bc0010666 0xa9403381a9008a) (w 0x215c2f788370b9a 0x114454f89538002 0x175416549698896 0x20dc165c0b90b9a))) (q (q (w 0xa44b4872112a6 0xee24b4c44b08a2 0xa41c887fb12a2 0x25424bac9c712a3) (w 0x9f44a985ef0596 0x1ab2165c3910052 0xb2c41b495188a6 0x15e42a542cb8052)) (q (w 0x8c41dc45798436 0x9fc01181c7055e 0x15e42a585ab0056 0x8c622783910c12) (w 0x16ac0158023038d 0x2afc38d41c794d2 0x15e6389871f0e2a 0x20420f6c05303d9))))))) (q (q (q (q (q (q (w 0x14c12f481180a6 0x3e029800e84bf 0x6200ac0530029 0x14c370401980a6) (w 0x256602989588dc3 0x289a3fcc0530ff1 0x86412c405380a6 0x96609083f88433)) (q (w 0x6a21fcc0b90ff5 0xccc1dc8045007e 0x16d42db85df0b96 0x1400080e505da) (w 0x16de55f867c8353 0x16e447e80b901c9 0x39601482f3106e 0xccc42b83f90771))) (q (q (w 0x40447e45cb85d2 0x17f40d0823090af 0x20d42f78953038e 0x11241108391093e) (w 0x158c0df8077089e 0x17bc4b241c78836 0x24a421b843d0463 0x104c50089270bb6)) (q (w 0x176e0df80770722 0xc444b4895312e9 0xbb41cf878b0aea 0xe4406780df083e) (w 0x6fc031822100ee 0x116c30c89648bfb 0x6fc49485db00ee 0x271e2aa878492eb)))) (q (q (q (w 0x88403b8a2512d1 0x25a61c881bf073e 0x1dc4b487b312e9 0x11442e54969837e) (w 0xe441cf802912d2 0x6fc110807700c6 0x16fe10185be8b97 0xe4453683b90666)) (q (w 0x6fc03b80630442 0x4742fa85ba92d3 0xccc22883b90b77 0xc101820d1516) (w 0xfdc20d81a912d2 0x88403b83910b96 0xbb42fe81bf00c6 0x2c6a0d4c1bf0442))) (q (q (w 0x24a42b88543146a 0xe4406780df083e 0xc4453345cb8352 0xccc2ed878b0aea) (w 0xe7c0148a750772 0xe440d485cb0442 0x6a413581bf00ee 0x9ac1998a668beb)) (q (w 0xe4453a85fd8772 0x172c0d485db0442 0x106c0df807707ee 0x8cc1dc45cb8bea) (w 0x80c1068a8b0666 0x17d420d85cb0cba 0x6a40df80770722 0x6a60df822105da))))) (q (q (q (q (w 0xb2c1cf82030ae5 0x114c03182210722 0x15a403b844f0892 0xbb40df81a90ac6) (w 0x6a413681bf0442 0xa040e182d48353 0x15bc27b862d0bf2 0x60c25184a90a7e)) (q (w 0x8343fd80bb0406 0xccc19783390772 0x16fa0c1c95314ce 0x18c110818308a2) (w 0x290c03b83fb0746 0xe440d483a10836 0x11442dd4183837e 0xee4101820d1516))) (q (q (w 0xe8c4a980030c16 0x6a41fd83a10836 0x6fc03180770442 0x113c2df40038722) (w 0xe8403b80030306 0xbb40df83910352 0x2592001c1bf0442 0x254c2d386090432)) (q (w 0x45419c83130442 0x71c53383330772 0x9ac52183fb0746 0x1dc0d483a10836) (w 0x18e0018391037e 0x18c01580231295 0x71c53383330772 0x106c52183fb0746)))) (q (q (q (w 0xc13583910742 0x1afc0df80770352 0x1622001c00304d6 0x8ac12f8063920a) (w 0x1ca434d824301ea 0x19e436c87110f22 0x60e29f856e80ef 0x18f20d4c5ef11c5)) (q (w 0x70e0078019002a 0x64600181910cd5 0xb420e3c2131469 0x288210cc333065e) (w 0x155435d4221838e 0xb2e2aa86dc8467 0xbb600780190c05 0x97611d825d03d9))) (q (q (w 0x882189c6390ccd 0x25342f042218722 0xc242f783fb9252 0xe441cf8437087a) (w 0x24e450f457388fa 0x16fe00186aa8b77 0x172e2d580430771 0x88a2edc5550e55)) (q (w 0x9040c845f58a86 0x172c42d46098486 0x172e1c880cb0216 0x182e357888d0ccd) (w 0xfea31cc26b14cd 0x2e408d865d8b4e 0xe7c01483330772 0x18e23fdc7d70722)))))) (q (q (q (q (q (w 0x176c3fd86398f16 0x18641fd47fb8ae6 0xbac174826b08b6 0xba62b987fb0bb6) (w 0x126425184c10e59 0x8bc39583330672 0x150c29f82230312 0x15d427885710f16)) (q (w 0x15cc00186ed0e0e 0xba41cf827b0742 0x28c453d42eb8722 0xe8406881c70426) (w 0x114435646198722 0xbac30c86390ff7 0x289417485730006 0x293a174c391073e))) (q (q (w 0x7c453d42eb87d6 0x18e62c785848c33 0x223653385cb05e5 0x2c5409b85fb03b1) (w 0x2234199832f0772 0xe7c014857311c7 0x125451287d70722 0xfea24ac391073e)) (q (w 0xfee00186ab0e42 0x33c07286cb0f25 0x114430384b90b42 0x15cc1fd85550d76) (w 0x1f5c1c8839f0052 0x4d41748609043e 0xe441cf8a25092a 0x36c38843fb8f66)))) (q (q (q (w 0x130433e44958cf2 0xce40c484a30932 0x8bc27882230666 0x19ec2a1853f0aea) (w 0x1f5c2b985710cda 0xfec1c8839f04f6 0xa42b988e30322 0x28943eb8391073e)) (q (w 0xc4a365c391073e 0xfec3eb86cb0896 0x1ece2fa85708d97 0x1bec25f82d50de1) (w 0xee42518499007e 0xccc19783390312 0x150c29f822f0446 0xc442b8878b000e))) (q (q (w 0x1bac37c857509e2 0x1b2c09a827b045a 0x1f5c1c8839f07f6 0x238e001857305d2) (w 0x3941dc8a4d0e29 0x12e42d080cf0172 0x1c4c01483910c0e 0x1ab4228844b144a)) (q (w 0xe441cf83fb026a 0x1b2c47185730fae 0x17e40ec40cf85d2 0x63c1dc85cd007e) (w 0x28c41118333065e 0x1e2c0038543045e 0x33c2ba83110ae2 0xe7c01486cb026a))))) (q (q (q (q (w 0x15cc00183910fae 0x1b8a014c2e9045a 0xee2067c3eb012a 0x36c38d40e5854a) (w 0x38433641d98d06 0x1a22117c8650cca 0x5bc32242e99016 0x104c01443fb8d12)) (q (w 0xccc1c8860a8897 0xa420d83f714ce 0x2a9c06c888c8ae7 0x19bc228802907ee) (w 0x3642bd85aa8c17 0x4643e8813d11be 0x106c135860a8af7 0x15ce22585730052))) (q (q (w 0xa41fb841b14cd 0xfc437b460b8896 0x17c41e86b287e3 0x16fc12588c5028a) (w 0xebc1cd80f507e2 0x40417480030ab6 0x20f21f8c3330aba 0xfc434446cb80be)) (q (w 0x107c2b9844b0c16 0x9ac2ed43f18052 0x3642e543f187e2 0x172e1798573954e) (w 0xfdc20d86b908a2 0x176e22586790052 0x9660ca82590475 0x4d412c841f00ed)))) (q (q (q (w 0x10d400186f70bb6 0x1824116844b0052 0xc1fe407787e2 0x67425486bc84b3) (w 0x1574080823d101e 0xfdc53383330672 0x182412c80290836 0x64c031825c87fb)) (q (w 0x268412f40638456 0x230411e406380c6 0x6c411c4193830e 0x18fc0d8823d0262) (w 0x31c07780fd154e 0x64c21a825900c6 0xfc4304844b07fa 0x172c3324063875e))) (q (q (w 0xfdc1fe845100c6 0xfc420f841b0896 0xa8c31e40638052 0xee412f87bf0c42) (w 0x40409081ad0366 0x29241658a390472 0xe4407a8171118a 0x155434e41318c12)) (q (w 0x6c0d885d68327 0x18c098819284bb 0xfc4014841f04b2 0xfac0a5406380ee) (w 0x15ec5334077812a 0xfdc209841b05e6 0x64e18e83330052 0x104c1fb83910bf9)))))))) (q (q (q (q (q (q (q (w 0x299a12cc0290836 0x40408c81450d96 0x9ac35643f184b2 0x112e08c86ac87fb) (w 0x224212cc06304b2 0x18409e457b80c6 0xbcc2b98a6680c3 0x1fec2b9c02907ee)) (q (w 0xa420d857b0cda 0x28b438945cb80c6 0xee42ebc29b0dde 0xb5a2edc6eb0202) (w 0x51402f808f11b6 0x1c2c37582450bb6 0x1bbc02f873e8bb7 0x123c1a982d105ae))) (q (q (w 0x1c2c2ed871b0b1e 0x176e3758245118a 0xee414d8a2d0ddd 0x9fc25c85ab0226) (w 0x231438585db0e26 0x91420284350722 0x172c0b880030dd6 0x964383841f0d1e)) (q (w 0xfdc53382f30e22 0x18c014857b0836 0x1d0440186928af7 0x176e12280e901e6) (w 0x172c2ed87fb0af5 0x1bac014841f0d1e 0x18c12c87070006 0xfdc5538a6680c7)))) (q (q (q (w 0x1ae212cc41b0826 0x884427457b88a2 0x28b43c2422185e6 0xee414d82ad0f0e) (w 0x1bdc1c88a21022e 0x16822e5c0030826 0x8a410b802b0972 0x172c2fec3a3044a)) (q (w 0x299c17982210e52 0x106c1fb8391106a 0x15ec03180290826 0xc4a2bdc0290826) (w 0x28841d145cb843e 0x299c22d830f0c3a 0xc4c554460b87ee 0x63a30ec21f0cce))) (q (q (w 0x166c0fa86cb8b8a 0x8a42a1802b0ade 0x43c0838af9044a 0x199c083c00301b6) (w 0xfdc53383330aba 0x106c2bd847100c6 0x36c12c455d8052 0x96622880630052)) (q (w 0xa6c1568a2d0cf9 0x1c08b867b0772 0x19bc0c883f70722 0x106c41a85fd0836) (w 0x11c401483f70722 0x15ec2ae825908a2 0x99c546425980c6 0x190c228855d8836))))) (q (q (q (q (w 0xfdc0b8817505d2 0x86439145fd88e2 0x1b8e063839d05d6 0x1c8c39584bf0931) (w 0x128c16a84f10e5a 0x151c0c4803f0ade 0x8a413d89a90a86 0x40437183a3044a)) (q (w 0xccc19783390772 0x11c41fb839114ce 0x15ec12c85fd026a 0xa420d80030dda) (w 0x27cc00c46e380c6 0x4cc40283710186 0xfac17584cd05ca 0xab4391872d012a))) (q (q (w 0x45c1dc829b054a 0xebc0638007007a 0x16aa099c1350722 0x8a410b802b0972) (w 0xbcc09983a3044a 0xe4420d86e308a2 0x17f423883f7080a 0xa4031857b04b2)) (q (w 0x182a099c0030dda 0x86416b82d10086 0xbac10c86b28973 0x1af2305c0c7073a) (w 0x8942a3880f0946 0x40435582450c16 0x299c19983390772 0x11c41fb80030722)))) (q (q (q (w 0x4cc2bd82590bfa 0x182e03180290836 0x392371c3eb0b29 0x9fc2f940e5822e) (w 0x39400383a3044a 0x17ce22882f30722 0x1cfe32486e30de1 0xab43ab8a2d0ea9)) (q (w 0x231408b83b90536 0x9141c880c7000e 0x157420d85f30e7e 0x10141fb813508a2) (w 0x20da003c003086a 0xe8c2aec2290056 0x182c22885f3000e 0x4d41fb83910836))) (q (q (w 0x18c2bd82590bfa 0xa420f81330052 0xfdc2288220800f 0x82453d41338836) (w 0xa4099861c8443 0x1a5212cc063000e 0xba42df82eb14de 0x31c10c822104b2)) (q (w 0x213c4d48101022a 0x4cc53383330772 0x1014001841b0326 0x15ec238802907ee) (w 0x8b41098391038e 0xa420f8063000e 0x1c7c2aa879c800f 0x143c0a64063800e)))))) (q (q (q (q (q (w 0x1fdc3b089d1012a 0xa6c51687a6838f 0x168408983b911fa 0xe44072827f0f3a) (w 0x15cc08386a081cb 0xa420d84130722 0xfc4d4422180c6 0xcbc10c83b905aa)) (q (w 0x71c2f98a670666 0x8843438171048a 0xfdc1c8873700c6 0x1e4420d80030e0a) (w 0xa420f86a70826 0xfc43b04063800e 0xfdc12580f5118a 0x5c420d80030e0a))) (q (q (w 0x1a9c03181930d0e 0xa42098791083e 0xbac3b041c7800e 0xe741dc84b90202) (w 0x213c199832f018e 0x71c38f813314ce 0x18c0c9868702e2 0x107c20d87910d4e)) (q (w 0xa41fb83910826 0x1e00380030e0a 0x1dc0758a370c49 0xe441d180e50ec2) (w 0x1c14122850f0f22 0xa636387370006 0x1f02031c0071095 0x20c43e040e58222)))) (q (q (q (w 0xd1c2c040e581ca 0x64e07481488267 0x19e20e3c9c70e21 0x225c33742219026) (w 0x40411d87c104b3 0x1f021f8c0070f82 0x182412c42218442 0xdbc33642598f82)) (q (w 0x1c1f887c104b2 0x197212cc00701ca 0xe441d080b901be 0x11c09a83a103b6) (w 0x37e3e08391076a 0x202c4e18a390e51 0xe6c37b869b08fe 0x1a7a0edc55b075e))) (q (q (w 0x4c440786950546 0xdbe11d86ec8263 0x97c28d84c10965 0x1a4415181970e5a) (w 0x1dc09887230e56 0xc1b788170536 0x3e412e86908263 0xdbc09880f501d6)) (q (w 0x107c08080030fea 0x1af4263896a81d7 0xa6c48186b30546 0x1962098c10100ee) (w 0x1aca0cbc08f0aaa 0xe74098819706d2 0x4040a2805f00ee 0xe8c37f86b28263))))) (q (q (q (q (w 0x4041c880770262 0x8b4205841b008e 0x45607581150232 0x16fc08a80f50d11) (w 0x107c075811905d2 0x45412586aa822b 0xc0ed80eb0232 0x1f041c883b50202)) (q (w 0x1bba075c0df083e 0x1c1c2ed8077101e 0x1a3c22586eb0fea 0x37c20f80eb0e22) (w 0xe443e08101076a 0x1c03182590006 0x3ae015860481bf 0x45603180070441))) (q (q (w 0x85c01582050c09 0xe4411282290746 0x13b439441318f16 0x186411141978202) (w 0x2e40cb81db8426 0x11c00186f70262 0x1c3e08391076a 0x45603180df022a)) (q (w 0x15d410283110501 0x65e3c58391073e 0x19cc33e84cd0fdd 0x65c41a829d0552) (w 0x38c51085a10bf6 0x41c098866f0172 0xed4023829b0322 0x37c00387c10722)))) (q (q (q (w 0xe7a072c00701ca 0xe4414e8205106a 0x6461038af2820f 0x19240b883eb1041) (w 0x190a0cbc68d0de2 0x279a102c17102ea 0xbac3918651048a 0xfe40c88197040a)) (q (w 0x76c0638101026a 0x34407185a1020e 0xe44487878b0262 0xbb2083c0470006) (w 0x41c1da4131802a 0x37c08a80e50f82 0x1a9a06fc0070722 0x28543b040e5882a))) (q (q (w 0x42c36341158fee 0x37c00386870f82 0x203c45d87368323 0xed43b082a30f4e) (w 0x1f043c8810100ee 0x92c00383911096 0xc06f87050322 0x22ec3e04197818e)) (q (w 0x1f5a0edc0df000e 0x4043e04205832e 0xaa401486068443 0x1e9c0cb8391076a) (w 0x1dc07c8737101e 0x1a9c20e840d0ec2 0x92c110811502e2 0x212c3c880030e0a))))))) (q (q (q (q (q (q (w 0x37c003819103b6 0x203c3d387bb040a 0x92c0ed87370442 0x37c38280070722) (w 0x1e42014c1910006 0x1f041da8063020e 0x37c0c880290e3e 0x2aca003c391000e)) (q (w 0x9b4003402984fe 0x32c06c85aa80c7 0x37e1ce857080ef 0xb4a07cc8c50d65) (w 0x41e15283b9007e 0x4742de88350ae1 0xed4023826f0ac6 0x45600387c10722))) (q (q (w 0x476003826f0465 0x102c17980d91629 0xe7c2b18569022a 0x1f041c883a30172) (w 0xed44cb8335000e 0x95208ac0070722 0x2b0424e854b0176 0xcd406f87d70816)) (q (w 0x11c2b189970ad2 0x1c3e08391076a 0x4744a880068177 0x1ab208ac11501bf) (w 0xb2405d419184de 0x1c1c1c883b50bae 0x45408e80030dd6 0x9cc35640bb81be)))) (q (q (q (w 0x2ee003811d0176 0x41c1d18a21093d 0x37e00380bb0722 0x87c1c883130745) (w 0x41e00384530176 0x384174824501f1 0x2ec1c883a3018e 0x1c06f8453087e)) (q (w 0x1c229843f0d72 0x3e60fa822281bf 0x4562b1885909c5 0x114c35780df020d) (w 0xdd424740df800e 0xc06f86aa820f 0x13da06fc00708a6 0x4542b7822903ea))) (q (q (w 0x17bc31680bb073a 0x112422785630ad2 0x63a06fc0df000e 0x15bc11481f50056) (w 0x158c06f8570823b 0x168441a40df800e 0xe8c1cf80d101c6 0x20d42e4811c832f)) (q (w 0xcd40cb8563073a 0xe441da8047132e 0x1c00187c10fb2 0xb42001c0df0176) (w 0x18c00140078616 0x66c25a40039246 0x18e2c68584808f 0x2ee24c83270075))))) (q (q (q (q (w 0x154400185550f35 0x47622086c481bf 0x1c420cbc26f0d89 0x219c38e419b9096) (w 0x1d2a06fc00301be 0x110442541db9006 0x88647e87a4840b 0x8ce39a82730d89)) (q (w 0x1b4212ac4270da1 0x1e9212cc3770702 0x26e436241818302 0xc3c7825d8826) (w 0xa9628288e6853b 0x1364175c5910ac1 0xc2e2d08aac85db 0x1b0a0dec1bd0399))) (q (q (w 0x13cc56441cd84e6 0x109c21780188627 0xda64898734866b 0x1c1a0c8c1910e3d) (w 0x10bc12a436f87fa 0x13e4143849884ab 0x118423386d086eb 0xfe60cb87b887e3)) (q (w 0xda21fec26b0e69 0x5c44e8814d0dbe 0x1d7c23887e3012a 0x105643c856e881b) (w 0x1b0a20ec0030f35 0x11fe3db844b84de 0xb1a24ec7c90e65 0x127e17182e7067e)))) (q (q (q (w 0x163425cc95b0f39 0xe4442b441d883a 0x146e00187a509f3 0x15a60a281cb0479) (w 0x15a407980e903b5 0x64c54d41db890e 0x22bc35281db02e2 0x1d7c06f84c10a36)) (q (w 0x22450341db8006 0xc3af86df0a36 0x1a920edc23b03b6 0x76c164840d121e) (w 0x76e00180df0722 0x1b12206c5190585 0x1a14243c0db154e 0xc20e81db0a37))) (q (q (w 0x91428d41db81be 0x76e06f800303b6 0x76e0ed800306d1 0x1aca28dc5ef0229) (w 0xac3a6456984de 0x76c2a6841c8ae7 0xa34502849e83b7 0x91436f81250332)) (q (w 0xa7220ec09509aa 0x9bc35c429d83b6 0x1aea2bdc791093f 0x1e142c0c4131372) (w 0x237413c41db83b6 0x16fe02084a68b7b 0x15340ed45d785a6 0x130450241db853a)))))) (q (q (q (q (q (w 0x176e1a482de853b 0x17ce20d840b0b81 0x1e6c0cc829d0441 0x22408082450722) (w 0x1e6a14ec0030dbe 0xa743f2875f083a 0x13b40018685075e 0xc1b480030d0a)) (q (w 0xc243800304ba 0xdfc249425d81be 0x10762a684b8853b 0x1aba276c26d1131) (w 0x17f64f280db154e 0x53456281250c3d 0x187c090823c8c0b 0x2744302807d0396))) (q (q (w 0x1534457869d02e2 0x19ec12383ed0ac2 0x76c12e80df0a9a 0x76e4bf872a8397) (w 0x72c12e86058a9a 0x182655386ba8397 0x974305c54d01b6 0x1b0a06fc0df0396)) (q (w 0x186639981cb84d6 0x1ae230ec54d0e55 0x230c12e465d954e 0x97425884131372) (w 0x1a862a6875484bb 0x2a7a06fc0df04b9 0x5fa12ec2ad0552 0x63a0bfc2350ba2)))) (q (q (q (w 0x3ac11442ad9526 0x8411440eb8e9a 0x1bfe10988b88ddf 0xd161a2833f091d) (w 0x130e26184cf0f25 0x12da39fc5470945 0x55c2014047808e 0x1d0610b822682af)) (q (w 0x1bec15187db0d55 0x189428781928f4b 0x64e39b88ed1416 0x143e39c826d0d5d) (w 0x17023dfc7390d5d 0x5c424947c1842a 0x141c2e047d187da 0x1f6e0c582228faf))) (q (q (w 0x1eea3f1c0f31111 0xf4c53e47e5886a 0x1fd623483c88fdf 0xdd23fbc3d1113d) (w 0xf44569437589a2 0x1b8e0ba86e28ff7 0xc4a401c39714fd 0x139c3eb431389ca)) (q (w 0xfbe1f785608faf 0x292a405c071027d 0xdc4007480f849a 0x119c4d6481386f2) (w 0x19a406a868a902f 0x20c604181469043 0x20de33580d50d19 0x20f634a80e10e15))))) (q (q (q (q (w 0x215e0c389610dd1 0x188a432caef0271 0x43c1db48898a9e 0xde01b83ac911b) (w 0x1a720d5c18d0355 0xc6414a48918aa6 0x22ee10a8224912f 0x230634188450ce5)) (q (w 0x1fce1dd88ef0fe5 0xf7c144838705cd 0x2316078874a8513 0x27d246dc1f10451) (w 0x19409e48e387be 0x23be18482d291cf 0x5f2473c10f11cd 0x620bec2130316))) (q (q (w 0xe5c1db490382aa 0x39a4a5c4491273 0x1c224a8c59b0b6a 0x19224a9c5a1022e) (w 0x25a61068961841e 0x209208dc11b1231 0x68411a482584de 0x24ca4b5c2131233)) (q (w 0x34c427497588c2 0x26a642d86c29343 0x44e384811312a5 0x228a4a9c0691629) (w 0x250c3d849ad80d2 0x1436286857c9287 0x15f61d686d70295 0x270e27284e715a9)))) (q (q (q (w 0xb5416880230505 0x271c2fb8aac938f 0x35c06485aa939f 0x15141d884a293a3) (w 0x2196069886493cf 0x8a410b810f152d 0x34c112813911b6 0x1bbe377813e93eb)) (q (w 0x21ca4fac0d313ea 0x2c542fd4a018546 0x281e21a88f8940b 0x2982505caff0b75) (w 0x5cc2ca4a158732 0x287e13586bc8b2b 0x1741614a278e5a 0x2542516c4b3096a))) (q (w 0x9b43764a378172 0x284e0948a129473 0x290e23283d30781 0x292615b84cd096d) (w 0x270e3d483651385 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(3,418877101442646084),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,262470492295739760873408970758),(22,936836693155233925),(27,8117540287062857785477),(35,9372026980913873535142),(39,127558852092039),(41,1013429776953188487),(42,13825794191),(43,1035941177416278159),(48,13745371881479),(49,140204444491998),(55,53332018634781),(59,1842018978516606982),(67,1013420427614232709),(86,7674552683927042113669),(89,53331683303455),(93,594281345004011761899538546821),(94,414377896640176147),(103,8892344063958369771673),(111,11342110805),(114,9371648620262064889941),(117,25692699257127269900107782),(124,59926940893229),(130,1787959290313760772),(131,77380144799411771899764896),(134,40134926082070),(137,14647138180724011819012),(138,222109872562282),(141,391843407506776071),(142,1116958684795887703),(152,981897982156013608),(153,1153061707239252167),(170,999920078253432979),(171,999920078253678749),(174,66498963579883003948712076),(190,2150150837085366486079794890031108),(191,118478493705750165850341382),(192,74961886858860704970645526),(193,884835),(194,810742502202318980),(199,1315075283132653572),(200,17047126068),(201,5152266890179807130077861703041078),(203,16644038776),(205,1008905278886420532),(207,262460819782225059435908317188),(209,463924642588205063),(211,1324087979945549830),(212,3911115110478942380063),(213,727939572700690847966047551493),(215,1121527164670107745),(220,1040432681274491015),(221,819750800968704134),(222,569508035374375761479805747333),(225,1035947774888738918),(227,15033172020),(229,16107044919),(230,131949919076407),(236,8855247886883912065045),(237,1867958),(238,4649056920024769724446),(241,262472608100405039658971791377),(243,1013431976378949785),(245,64987179156600257604927636),(246,102266259734690),(252,8744747577974843482260),(253,67103352950413652806238343),(258,53332153114655),(268,52232104517700),(270,1648386740367253582),(272,74961886858860704769318934),(279,810733705034899477),(280,3911115110478942519337),(281,136351656697976),(298,9150598491985956544632),(299,77380144799411770624311449),(300,9150598490336890331256),(301,103915929829531),(302,262474421489161483201370275844),(303,851279847053607069),(304,753747),(314,277320633319626784776481013769),(315,887298196832829572),(316,896305396087570564),(324,70126147159861278744387720),(329,954875284611965060),(330,1026932878649892996),(331,1026937276696404100),(332,1026937276964839556),(334,77380144799410672119685280),(338,572024780225306694),(342,3910970976596752900100),(351,8191327264457945718919),(353,963883583378350214),(354,1035941177416278150),(355,1035945575865442438),(357,1482915),(364,32038674289822393876799492),(365,2150158270771006059676888792612868),(372,725163659088871452),(373,9187564043776003080376),(374,9187564039927108141225),(376,1148550411634647238),(377,1837526928123871308),(379,923326993851793540),(381,932334193106534532),(383,14647097629632178044934),(384,986377388634980484),(385,6510190609),(386,119860593524899),(389,262472608284899501991146864644),(393,508966687317016634),(398,391859901523484697),(403,16108069005),(410,1013431426018943123),(411,38387453479846891496267846),(413,7933005284632488460420),(414,572019280922140745),(416,9445746396616225054880),(418,9445746396615621009568),(422,65289410679069454651039877),(432,15053052129185513554001),(433,217710416289836),(436,16644489336),(437,1080973868241920017),(439,12215287860),(442,1085493418036633764),(499,977398225181523992),(503,9445854489603344892057),(504,9408956494009484279928),(508,17047683192),(509,725163654659670032),(510,136351656640543),(511,1144037465621504206),(518,77077839584549018143350918),(522,7248191508),(526,2081017),(549,16107167856),(558,311992929939422362203222278174),(566,56630687752199),(575,17047617648),(576,67627347927078),(577,391835709247488007),(579,9150125540349682556953),(586,8264952076524132671509),(590,8855256872091122049049),(591,15033426016),(592,10200973336),(599,1121523314164293758),(600,16711942240),(604,2080996),(609,136905372803174),(625,222109872504876),(629,2662693),(630,1491071),(631,12349530275),(635,1639371844329504812),(636,680100174420942921),(638,131957302001836),(639,1040449724912705683),(640,130307430383788),(644,6510305367),(646,110621398517234025747955790),(647,17047142527),(651,9408924976506190790818),(653,4685981959760275685452),(655,1080995317645164718),(656,1144046262788145326),(657,1144045712428351662),(665,77380144857964065217847501),(666,360328106927792153),(668,65289853400911829846261893),(669,1148550411701723343),(686,262470492037476336092464979988),(687,131956428505129),(692,13422813256),(693,53332018856013),(697,382835107867820037),(700,6641575533350331662388),(701,17047486560),(702,36558151411977649341178535052953321604),(704,125350835839061),(707,1153061707843379407),(714,68010268698602296885616785),(717,213856219611140),(718,46732801155080),(719,216055242866692),(720,218254266122244),(721,17047691390),(722,213862125617196),(723,222652312633348),(724,3318039),(725,224851335888900),(726,16711352344),(729,3252489),(731,77077913362491722225729560),(732,3350805),(733,88859848212345678522023959),(734,7342632904284024488068),(735,463924642386616327),(736,3911115110478942519340),(737,3318043),(739,3219749),(740,3252517),(741,684593876161511445),(743,3350821),(745,3252519),(747,3800470672084522532871),(748,216061148872748),(749,65289669037080275546398856),(750,217710416314412),(751,1751958535203831884),(752,222108462825516),(753,224857241894956),(756,33851546442841985105575940),(757,277330608654910225073582702608),(758,1769972933713313868),(759,1824016129241759820),(760,1044962121572753543),(761,3911128625126249545772),(762,8254824484),(763,3252549),(764,3318085),(766,819702966641926169),(767,3318087),(768,30830486416546749686530052),(769,756685010740740136),(770,2039990),(771,1783483732595425356),(772,125350164242452),(773,1121444141675749401),(774,277330608876325199904686833680),(775,77380144799410671112659097),(776,3318097),(777,262472305979671137239970709532),(778,3318109),(780,16107618416),(781,80273342496875),(782,16711598134),(783,125354124558468),(784,900800198816596040),(785,954843394345042004),(786,1143994578694602878),(788,1080944183911415920),(794,963850593599782998),(796,140203907621086),(797,819735405523927094),(798,1035908187637710950),(799,684627416702812184),(803,657604719426961424),(807,8892371098750474723463),(814,1008859098927800340),(824,1008886589873487968),(832,32040297616811680206217222),(841,810728206269186100),(848,16711745608),(856,80273342496798),(864,123616465476733266517180420),(869,1747420847360221188),(870,3910948458597273616388),(871,3910948458598683017222),(872,1117012568181407864),(873,8892362091551219982469),(875,7268841412844082880644),(877,140204444623079),(879,9150409303414520447096),(880,1148541615004549255),(881,8302034753246343667857),(887,29138736021509),(895,46732935602205),(900,14647138180724011745284),(908,69825297244231),(912,14942340133497879494687),(920,72846304040972138493558980),(924,17047142431),(925,9408924968811891458255),(926,13423263816),(927,60480052314163),(928,29139474219027),(929,32039670540121858879045636),(930,508960089106317320),(931,62128917225545),(932,62128917225549),(933,1116972980930379896),(934,46733808017428),(941,62129789599789),(950,14646899455855478063108),(958,47831507476487),(965,745557),(971,16106463262),(976,67077793497165),(978,69519433125709845679759400),(981,11275329576),(983,53332488708127),(985,6174449700),(989,463922444504809545),(990,46732801155094),(991,17047142454),(992,32039854985043496782946348),(993,59379802611780),(994,8523522077),(995,46733204037657),(996,46732935602201),(997,1148536666665377990),(998,6510329933),(999,25993897505195122300600324),(1000,77380439947315850935247001),(1001,40133852315665),(1002,51682885394454),(1003,34156250045217882449068076),(1004,1040476),(1005,29140413947945),(1006,1013428127551529110),(1007,29140413816857),(1008,436896997308620825),(1009,66497856775238581711151237),(1010,1004359347591594057),(1011,1580821749363753036),(1012,977365238222061640),(1013,977365238222078024),(1014,140754603090151),(1015,1040455223679312073),(1016,1040450275608436886),(1017,8523143429417253658646),(1018,1148538315932745878),(1019,999917329071923353),(1020,8449622213886123122823),(1021,7933059319581075726472),(1022,8117540287063462060180),(1023,77380144799410671112683673),(1024,30240126828564),(1025,50033617788953),(1026,8560262140434176327816),(1027,977365239832690760),(1028,7969952819276588228755),(1029,40133852299281),(1030,69825498669141),(1031,9445854489604955381913),(1032,77379554463061318557016224),(1033,1013429776953188485),(1034,689133764974657566),(1035,77380661308242536359862432),(1036,6510329885),(1037,1040445326731427912),(1038,8523620381),(1039,7969952819276588228756),(1040,734172511369601045),(1041,3691421732),(1042,9664716841),(1043,10200997912),(1044,65288783381671362859958405),(1045,14227767351),(1046,5570469908),(1047,10201587736),(1048,65287897906426778783719557),(1049,53332421550111),(1050,1783483732796809294),(1051,6198808653876867432469),(1052,684616968859017240),(1053,34156176199688195116933124),(1054,7379508363184359145493),(1055,131955623100457),(1056,8523710556),(1057,436895898602479645),(1058,62128917299273),(1059,8523620437),(1060,2576128491667288945098401473675268),(1061,6510329941),(1062,14966071381),(1063,3691421716),(1064,62128917282889),(1065,30240126844950),(1066,15033172023),(1067,1085495069048594558),(1068,8188207149),(1069,47830836387848),(1070,360328107062009881),(1071,1941626),(1072,15033876576),(1073,10133643272),(1074,824249994830913561),(1075,16711581748),(1076,8188076117),(1077,16711860310),(1078,414377898519330836),(1079,40134926082068),(1080,2039860),(1081,328801260268757017),(1082,10133643284),(1083,67076383940677),(1084,8254824468),(1085,50583239565337),(1086,6641584521856076283929),(1087,53332018634777),(1088,122060287959063),(1089,6174711876),(1090,382835108740366361),(1091,62871743462225144571822214),(1092,1121476580557750356),(1093,436895898602676292),(1094,423386199231766535),(1095,14362337366),(1096,14295466012),(1097,30238247550983),(1098,9999425558),(1099,1026935627428962436),(1100,12214853686),(1101,778331),(1102,16711843924),(1103,999917878961954969),(1104,141303955775638),(1105,29138735923205),(1106,139652204494903),(1107,139654083887145),(1108,7674624745370176069774),(1109,753715),(1110,6174449684),(1111,47834460495901),(1112,131953610186864),(1113,117659959025750),(1114,17046683703),(1115,17047142526),(1116,46732801359901),(1117,3959857172),(1118,69825498677279),(1119,436896998114246687),(1120,8855337958875452915736),(1121,2039838),(1122,74961259836229473207877752),(1123,83018967040070),(1124,67626274054214),(1125,495452589698629654),(1126,572024230469492830),(1127,46734747344916),(1128,41210733388109899868707539066578862216),(1129,1013428677844263110),(1130,1013430327178879174),(1131,972895730301067411),(1132,9150553435095270719608),(1133,3557138452),(1134,109413756493959),(1135,46731324760083),(1136,477410700311035910),(1137,8449622216635707891860),(1138,118209849516185),(1139,47833654960135),(1140,77380144799411771631329440),(1141,77379554476576516559077533),(1142,65289410679057909577621637),(1143,364833905914200072),(1144,101167352037399),(1145,7969822190145161576581),(1146,972894630654935133),(1147,127005942538415),(1148,463922444504735766),(1149,1013431976379195542),(1150,463918595878494230),(1151,9445818460808205172941),(1152,614090803816425121863823589542),(1153,8191345273908451582099),(1154,131403989049519),(1155,70126220906302428157116551),(1156,1148541614534877334),(1157,16107307049),(1158,72846304040972138493558920),(1159,46734747541533),(1160,77078171589914098054824056),(1161,16643981367),(1162,1116962534630105180),(1163,1148536666665377993),(1164,463901001544704022),(1165,1144034165945630846),(1166,1787975784061984793),(1167,7932996253789706584092),(1168,76774722469722402436710526),(1169,107),(1170,8117540287063126081677),(1171,876636),(1172,753723),(1173,1026920227352682521),(1174,277330608654923736974124187706),(1175,1040453574210543817),(1176,999917329072070806),(1177,1153061708514517214),(1178,56629546868774),(1179,753755),(1180,51683154124822),(1181,46731995848709),(1182,56631426293839),(1183,9445881516150992199888),(1184,4685950425765985746988),(1185,17046528094),(1186,1071984270166909129),(1187,1148550411634532553),(1188,69827176439887),(1189,69825095983126),(1190,753709),(1191,1148554259925303518),(1192,25388475337673277540712452),(1193,15089828488003660734473),(1194,1040449725718405270),(1195,1153061708514443471),(1196,65894390187793823386845316),(1197,1867903),(1198,5704917069),(1199,33853944816848729333661740),(1200,92368641335336),(1201,1148550411634417830),(1202,222108462825513),(1203,981902380337037398),(1204,11275468913),(1205,463901001746030614),(1206,74961592143371465166717048),(1207,972895730301067399),(1208,972895730502393991),(1209,631424382328659081766752018552),(1210,9445881516150925041883),(1211,1040453574143418569),(1212,999917878961684551),(1213,14942434715138039472204),(1214,14610393321811267543116),(1215,1867831),(1216,140202632405191),(1217,122060220317767),(1218,122060219670551),(1219,1040450275608019079),(1220,1080983771162443888),(1221,15053052129185513570394),(1222,574473094970082794893887996036),(1223,8560329690579020873862),(1224,8560262142083443769477),(1225,574473094970082798742581878982),(1226,8191327264457543311495),(1227,8523726942),(1228,53331616145476),(1229,33853944681730844303654916),(1230,2150190451166623604739441242030084),(1231,56631426162767),(1232,30240126771225),(1233,1941596),(1234,1148538315999994054),(1235,1148554810150944999),(1236,1080925489058750472),(1237,53332622778385),(1238,29139809804293),(1239,69826572509278),(1240,4665489063924219245439207366377620),(1241,65288783381669163501232261),(1242,65288783381671362860032133),(1243,972895730301067417),(1244,53332488675359),(1245,1035950523265114246),(1246,8486475169636828758150),(1247,50780529785106249844572200),(1248,508963389319012425),(1249,131948576776265),(1250,7969822190145161560199),(1251,11953868506118054551622),(1252,53332153073695),(1253,2150168177918503742550628840448004),(1254,7584096333),(1255,2150175607069896756374361692774470),(1256,1842001386330562566),(1257,77380144799411771899830473),(1258,8117540287063193264261),(1259,77077913344508114605703313),(1260,1148545463832142025),(1261,544759511306622050728527675525),(1262,1153061708514468047),(1263,8707908163812835532964),(1264,77379554490087314904318097),(1265,118761685901462),(1266,391859900516835353),(1267,495452590235639891),(1268,9187518998432538239112),(1269,131398552535110),(1270,122060287959175),(1271,9187518998432269648040),(1272,9999654962),(1273,1148541614803345562),(1274,391842307323961369),(1275,77380661308244735987212496),(1276,65289669010057028514816133),(1277,8892253969423082332296),(1278,1062977070777794597),(1279,69521425955105635424600198),(1280,3800421132488487018521),(1281,72846340934460285912645768),(1282,1463717709329129476),(1283,1004359347591520278),(1284,65289410679057909309161607),(1285,2089330846582016259973048986288132),(1286,1148550411634614494),(1287,7969961814377993674887),(1288,1144037465621381325),(1289,1040449724912951449),(1290,51682885181459),(1291,1148541614467260566),(1292,3910907919053667483652),(1293,981901280825409620),(1294,1837528577726980174),(1295,15435874359),(1296,1842018980395655174),(1297,6510256196),(1298,6174646341),(1299,15436529766),(1300,41210611658986026705897795244264685713),(1301,8302034750497363517593),(1302,8781695141207252517064),(1303,262472608100405039659978539052),(1304,50581092057133),(1305,12685050031),(1306,391858251249369095),(1307,25388475337674377253666820),(1308,100066833457192),(1309,1013398437112299536),(1310,14026547294),(1311,490936345016475718),(1312,69826371133527),(1313,1148541614467653830),(1314,4132548103554699198508),(1315,53332488560657),(1316,1040449724912836774),(1320,15053020599040051159118),(1321,77380144799411771630887057),(1322,544758907139040309621623595156),(1323,47833453633555),(1324,463918595274121235),(1325,495452590436966473),(1326,77380144799411771899814089),(1327,1324087979945549833),(1329,9371914347487110922366),(1333,8117540287059636330629),(1336,65289927187903518518485139),(1337,139652338819167),(1339,1148541614467629206),(1340,29140078370836),(1341,1955580075986521309190),(1344,38387305910397901178617900),(1345,9150292209824074612856),(1346,3763315956463528099844),(1347,14363041878),(1348,3910970976595276251140),(1351,7896107245602079424593),(1352,8892402627796626940069),(1354,21762140573662811898560516),(1356,32038674285318795256193030),(1358,1008926177124515936),(1360,418881498146742292),(1361,999917878961954963),(1362,954848886466486293),(1363,47830836387860),(1365,64987179116064012466552977),(1367,50583239565341),(1368,5704687645),(1371,990909029500002437),(1372,66498890031625530464845957),(1373,130857454854183),(1374,963883583378350217),(1375,1148550411634647206),(1377,968375087236694169),(1378,7969822190145161552008),(1379,222109872504873),(1381,65289853400915678338285701),(1382,3210048751038498021398),(1383,37936708091909),(1384,64685132308770368345284759),(1387,6107603012),(1388,65289927187904618030112904),(1389,4381493223491685054086858595696774),(1390,572013783632502857),(1391,9482743478550794068183),(1392,19663732835),(1393,32038489759326863481683972),(1395,3556933651),(1396,70125630574459423940616337),(1397,8486502191785355886792),(1398,1031436478277263492),(1399,12282282007),(1400,7248502869),(1401,217710416199711),(1402,1035941177416278183),(1403,101167350882324),(1404,46733808017433),(1405,1040492),(1406,572019281593294921),(1408,495452590168531017),(1410,463922444504735795),(1411,17614360175956980680732999140562345988),(1412,2150190451166623618253539934150677),(1413,3959857188),(1414,7248535643),(1416,1837530777488466014),(1417,794715),(1418,1842020078028251140),(1419,4132561623149539967020),(1420,212942009211234776664934236164),(1422,884795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2525c4650b09 0x139c2514a4d8116 0xa6c1e344e989d2 0x18e2328062949f) (w 0x285a530c3cb0781 0x9bc35f4a178252 0xf4c15983c094cb 0x144e28984b294cf)) (q (w 0xe82534c16d0271 0x13242594a6d905a 0xdec2918a9094df 0x11e2291c1df05ea) (w 0x103c4a84479888a 0x25462d08607106a 0x13da53ac129047d 0x15141da4a7d8622))) (q (q (w 0x1ad24cfc99f065e 0x1ad253fc3651392 0x41411a4a8b8882 0x84c06480d7033e) (w 0x2a364f682c4833f 0x1672070c0e10e99 0x261416a459d80e2 0x84c58c4985827a)) (q (w 0x4fc112803f00d6 0x85c0754a918272 0x17411f40eb8a92 0x299e2318a669527) (w 0x70c13b89590e61 0x5400c800f1312 0x5416241c387a6 0x118c4f04a97867e)))) (q (q (q (w 0x1fc609787f093c3 0x12ca54dc009025d 0x9da54fc519057a 0x4e2554c12d0256) (w 0x1772556c13d003e 0x2afa559c94d1252 0xbca02ec2f100ba 0x4ac0624ab58812)) (q (w 0x2b2613c83c09583 0x188a569c26f0d61 0x1ad256ac4130aae 0x6dc11e4ae584de) (w 0x2bfe5728772836f 0xbb2581c2490475 0x217c24c42ed87aa 0x8a411281890a86))) (q (q (w 0x2c3e213830490bf 0x1b721f7c4d707dd 0x162c1f74b198a9a 0x2c7e10686029637) (w 0x1ac2590c26b0d51 0x1b9a591c63b04d6 0x2c8431d4b199632 0x10bc5874a7594ea)) (q (w 0x2c8613786a8961f 0x271a003c30f000d 0xc543094b258a56 0x29d60c38a748c27) (w 0x187a22cc7e708b1 0x2c8437447e78aa6 0x2c9e3f386228dd3 0x5c0068a750c69))))) (q (q (q (q (w 0x5c3f34a758026 0xc3118013001a 0x4c00680171632 0x1fdc4dd83c69633) (w 0x29d24ddc3d10252 0x93a334c6691632 0xbfa0f5c14903d6 0xe541d042ff81a2)) (q (w 0x2ca616283c894eb 0x21ba595c2610741 0x13cc3e14b2d81b6 0x21fc36a47c384fa) (w 0x342aa86930aa6 0x19a436e8013002e 0x2cbe21683ac8dbb 0x233a598c46511f5))) (q (q (w 0x187a467c41f04c2 0x2bbc31d4b338aaa 0x1aa6354826b0272 0x169c1cb84491119) (w 0x36c06980c90846 0xb0a446c61501ae 0x10941824345868a 0x5c3544aef8856)) (q (w 0x61e0c38013001a 0x1a4c36a866901b6 0x4c00b800d0596 0x122c1c38a548d53) (w 0x34c345842d02e6 0x83c0c38647018e 0x1b7436c83cb08ca 0x7a40f082630cd2)))) (q (q (q (w 0x1a4c58c86350d52 0x5c00680130596 0xf541e041878dd2 0x7a6599869283c3) (w 0x29dc080813901b6 0x188c56483d70c7e 0x61c13c846514c2 0xf34422862084c7)) (q (w 0x9e41e483c7086a 0x212c31142cb830e 0x9e41e482cb086a 0xbdc17d8263153a) (w 0x188a165c1870602 0xf741e7863f10fe 0x178c419898a879f 0x824358864784ce))) (q (q (w 0xbec54e861b15aa 0x61c131830105ee 0xeb2345c5570c46 0x9dc23b8405112a) (w 0x18fc43f8623030e 0xf1c21a81010252 0x98c54e82790782 0x61c18082f705f6)) (q (w 0x1612354c68b0d26 0xf3c2cc82cb077a 0xbec1318a9d0d52 0x14940c3830105ee) (w 0x98e591868b0d26 0x1f0a165c26d0c49 0x2b4c31243cf8836 0x1482131c2630d17)))))) (q (q (q (q (q (w 0x7fe25b84b303fe 0x782290c41308e9 0x31c47a41e188ca 0x1b5606f89668d53) (w 0xbdc18082630c46 0x834301818705f6 0xc31146d98fce 0x98c36a46dd8e96)) (q (w 0x61c18082f705f6 0x296a131c889163e 0x2c341da46d58a0a 0x10142b846e9872e) (w 0x22261f08b2e8f87 0x27b247ac46313d9 0x15041dc498b88be 0x296e189856e94ab))) (q (q (w 0x2b5609081250c69 0x98a2cfc0c90b3d 0x14c00c8989001e 0xd04249846106f2) (w 0x14e1f4858d091a 0x98e1bb83811235 0xd744c4c41708f9 0x144e15e8512961b)) (q (w 0x1dca01bc039006d 0xd2c1e04b198aa6 0x1cc4c2434b8966 0x24860958920963f) (w 0x2c8e2188429001d 0x3a597c2bd11a5 0xde01b842b084a 0xf1258ccb190f39)))) (q (q (q (w 0x10ac14e4b3388be 0x224e0328892853b 0xccc3d98a1d0add 0x1f5406b83b90d82) (w 0x8a42a18549042e 0x150c2b747d58446 0x43c0308210966b 0x17842ec85a70bce)) (q (w 0x11dc197836c966f 0x82c331436d88fa 0x59412d81669673 0x96e184828282cb) (w 0x2222398c2b70e61 0x163c49f488981ee 0x104c4ae847c927f 0x2cee2a9871292bb))) (q (q (w 0x25664ac82b3001d 0x276e17c842f13b5 0x29259ec0f3028d 0x83c32542018402) (w 0x2d063ec871e967f 0x2b25a1c26f0e3d 0xdce04583730bb6 0x1a4a2edc0771015)) (q (w 0x25ba405c12d0256 0xd942964b458582 0x23fe1bd88fe8a5b 0xf22546ca8d1349) (w 0xd3c1004b4790c6 0xd3e03285a08403 0xc3864b4980d6 0x2d2e1eb83e10e1e))))) (q (q (q (q (w 0xf025a6c5530529 0xf6c44f4b4f87a2 0xbc402e82c296a3 0x2d56428871096a7) (w 0x1f0a117c22f1655 0x161438f47c38ac6 0xcfe19f87ca96af 0x1c325a6cb4d0759)) (q (w 0x227c3834b599676 0x1c3c23283d304d6 0x107c5a086ad0006 0x1f6421a8b568e0f) (w 0x1c1c388859908ee 0x107c11785250ab6 0x2d2c44f470782be 0x57c117836f08ca))) (q (q (w 0x1c3c20f87d90e3e 0x1c1c3858b550006 0x25641e1422f883e 0x1c1e17a8a108787) (w 0x222a38fc0a10651 0x12f4289488b84fa 0xb5c02182b08a27 0xd5423a42b185a2)) (q (w 0x1d0c1cf4a118886 0x4ac11e439f81b2 0x29ae07d8a6a9683 0x1702028c051078d) (w 0xd3c3034b4b8876 0x2d560b9848a869f 0x16225abc3550165 0x2aa44aa45178a2e)))) (q (q (q (w 0x3cc4ed4aa98516 0xa4a4edc1710016 0x167a01ac0350646 0xcb44cf432381ae) (w 0x49409086228b3f 0x35c0108800933f 0x15142dd48019146 0xca22ddc3bb076a)) (q (w 0x286204dc2910136 0x80c50cc1030212 0x4242d04b5b827a 0x99c2d24b5d8206) (w 0x18a636c862896bf 0x6e25b0c1870dc9 0x3f431441b9824a 0x22e434c40ef81de))) (q (q (w 0x1c3a07ec7630e1e 0x1c3e386871d0006 0xb9a526c3e51499 0x2d8e142837b86f6) (w 0x24a42ba830d0b81 0x245c5874b65929a 0xe1423283d30912 0x61e0c386e50b1e)) (q (w 0x28ba244c17313ad 0x1f3423b847b0812 0xe7e1cf83a48dcb 0x2aca0d3c1a70951) (w 0x36406585a10e2e 0x14fc4f585888197 0x21041868a3e8953 0x215c5b04841800e))))))) (q (q (q (q (q (q (w 0x27ae0948ad490af 0x23fa3f1c16f0fc5 0xf4c39848ff89a2 0x28be1e58b328e63) (w 0x70a1a5c2bd0695 0x3243a041c3860a 0x26c64f189b08e83 0x2aca0f5c3db03d5)) (q (w 0x1cc5ad4a3f924e 0x249e4938b649567 0x27f256ac385127d 0xe742ba87b309e2) (w 0x7e40b249fd84f6 0x147c2c441f9864e 0x147e2c78974864f 0x296a4bac00f0c51))) (q (q (w 0xa1c0e14b0f8ac6 0x126c39885130fde 0x26dc31d4b5b8a4a 0xd742b54b6584f2) (w 0x28c27d83288ad7 0xc9e0f283268147 0x13ee008812b1651 0x122a594c46513d9)) (q (w 0x1c621bbc37708c6 0xcbc4cb47198666 0x96c16943318662 0xcfc248425b85aa) (w 0x2d9e19280b4867f 0x280a59ec08b1679 0x10b44ea48119022 0xe4c1ca802896d3)))) (q (q (q (w 0x28221c9c3a50742 0x24221d2c12707b6 0x1832504c3d70246 0x4fa306c40b0836) (w 0x26224a9c13912a6 0x10f421b82f306c2 0x23bc16a43619622 0x18c431985ed1692)) (q (w 0x163c52e4633843a 0x11941e9892e91df 0x247648e8af29313 0xeb252ec863078d) (w 0x83437542918522 0x2c4622285c08dd7 0x2b6e15c809115b5 0x11f25b5c35508f5))) (q (q (w 0xe5c1da4b6d86aa 0x2d2409e4b6f886e 0x239e47385aa96e3 0x2bc25b9c43d16d5) (w 0x2bc631782f309ee 0x28aa5bac1f315f5 0x2bca515c2bd08c6 0x202c11f4b779692)) (q (w 0x66404281ce9017 0x83c32584c11016 0x6442bb87130af2 0x1c3a2bcc49b0366) (w 0x219c2bc864b8aa6 0xd5411845798e26 0x272413387cd0812 0x192a118c4411372))))) (q (q (q (q (w 0x1baa325c71310ce 0x16222bcc71b0af2 0x15e60c885790a22 0x66e21a84650335) (w 0x64459d870d0af2 0x2c4442541918c96 0x15e6419826712ba 0x2d0a325c4651419)) (q (w 0x11945a146eb8c72 0x25342bc46eb8dd6 0x1c442bcc7170826 0x42403b46eb8dd6) (w 0x181c5a4813f027a 0x170203bc8df05e6 0x2d5c2098267129a 0x1c3a386c8330ad6))) (q (q (w 0x1bae1cd88670dd6 0x8bc3478087167d 0x1a4c433871d0e36 0x1c441e98aa3132a) (w 0x1bac387819b0af2 0x32a117c8670736 0xb52065c717106a 0x2d740658357053e)) (q (w 0x4fc09e80d90212 0x141c14f81a68d1f 0x20d406583a0834f 0x169c2ea81a70e86) (w 0x1a3c03580651692 0x79c336820d11be 0x1c44117870b079e 0x8b438b819b0af2)))) (q (q (q (w 0x1c6c1cd870f0e2a 0x32e43381910dd6 0x20cc2b58b5700ed 0x32e0658b4280ef) (w 0x1ab20c8c0f31061 0xbca065cb590196 0x249c23e419b8b3e 0x8be556825c834f)) (q (w 0x105c23a830d0ad9 0x42c50a822e861b 0xeea1d0c4410fc2 0x32c1b744758216) (w 0xdbe23286388197 0x15a2b6c7430745 0xc144ac40578692 0x15e623388e88693))) (q (q (w 0x21da083c467020d 0x119c4b345d5861e 0x104c2ba466d88c2 0x262c47a80148d1f) (w 0x1ab6088810c8d27 0xd8e0c785c906c5 0x26405746eb804e 0x1c3e23589108e17)) (q (w 0xb8a0ddc1bb1201 0x261c31447119552 0xa9615288cc8e27 0x161238ac42b0521) (w 0x55419d471788d2 0xc444cd415588d2 0x1c7623483c48e37 0x18a23a1c42b0ff9)))))) (q (q (q (q (q (w 0xd361a68a71074a 0xe963ef84191155 0xcb402183a10c01 0x14243f0847b0f9a) (w 0x1806556813d0882 0xbc15b84df05cd 0xde421587151572 0x18a226fc28b07a6)) (q (w 0x1dca3f0c12d0256 0x202e3c187fd8006 0x20c634c80030d2d 0x20d64b380031435) (w 0x2562433cb330609 0xf4c09588d71666 0x1d0e1ef87428257 0x21de3bc80030ed1))) (q (q (w 0x22ae57d81f50451 0x235e20984190d2d 0xb6a474c87f0cdd 0x223c3c142db81ae) (w 0x8940648a7a91eb 0x1a0c43f876e9203 0x6cc12382389223 0x35c06488e6929b)) (q (w 0x25364a6861c91cf 0x124a4b3c97b0229 0x83437c497b8702 0x26a24a6c94d0a9a) (w 0x25343cc498780e6 0x153c488494d8a9a 0x26a62a7889c9337 0xd5417988e712a5)))) (q (q (q (w 0x11dc23d87cd0812 0x1c4e3f0871291cf 0x32a4dcc54d0f31 0x20c36c492b9256) (w 0x5240a789c50242 0x21f610f887c8107 0x28362178427001d 0x1072408c3851021)) (q (w 0x24aa4a6c94d0db6 0x21fc4d44a1b90fe 0x1e0c10286c694e3 0x10de21b89389553) (w 0xa460078b230521 0x8d454280410279 0x35c06482130222 0x4e44a6849b037e))) (q (q (w 0x20aa020c94d0222 0x1eda49cc94d0a9e 0x37c49c41cd839a 0x1f642d140df8eea) (w 0x163440788269623 0x168a407c4cb129a 0x25344078b3b84da 0x153434e40df81be)) (q (w 0x21ac2a68580901f 0x253206fc0df1272 0x18c2d1458184da 0x2a6a2c0c581167f) (w 0x6241114a9b8016 0x48c314808903a2 0x15fc1e083c5095e 0x84c2d186db134e))))) (q (q (q (q (w 0xf741268561129a 0x16b413684cb0be2 0x37c4a685510196 0x12be09183c481bf) (w 0x2532265c1270c51 0x1e5c35545519676 0x15444a686db04d6 0x132c1e240df81be)) (q (w 0x155e2ab80ca8997 0x241a257c4af0995 0xdf417344cb809e 0x17c6409899086fb) (w 0x13e15d804f05c5 0x109c3cbc01512e9 0x1e5a409c42f066a 0x5cc4bd47978032))) (q (q (w 0x23ac4f08796920f 0x2d52475c173120e 0x27943ba43818702 0x21fc3b149758eca) (w 0x21c406f804112f7 0x21c406f894d12ea 0x29bc29889928083 0xa6402749918992)) (q (w 0x26441c7404f8012 0x12dc0e480930ac2 0x263c53789930686 0x8b42a6854f009e) (w 0x1021a1c4c9129a 0xd0c4c6800b0fe2 0x4d44a6822d131e 0x15342a7804f01be)))) (q (q (q (w 0xc743b2404f8992 0x1b6c41f431d8eea 0x21fc02085510de6 0xa6c15b831d0687) (w 0x13c4a680df10e2 0x25ec3ba404f8a9e 0x9b42bf85a2863b 0x27a40e48561071f)) (q (w 0x10452482b70782 0x13244a6854f035e 0x7244f44041809e 0x24c1be41af9492) (w 0x1b6c107878c86fb 0x195c4a6826d0b46 0x21c44ba828506fa 0x37c020804f0992))) (q (q (w 0xe3c1e04041929a 0xadc0d789450ac2 0x13c264894d0082 0x27bc2a789748083) (w 0x21c406f894d045a 0x153c4f783430082 0x104438894d045a 0x279435a404181be)) (q (w 0x21c406f894d04d6 0x13c3e48762809f 0x153c06f894d10e2 0x72417681fe809f) (w 0x27bc25b834b03c2 0x1fbc2f8854f131a 0x8b402782b70a9a 0x10602084c9129a)))))))) (q (q (q (q (q (q (q (w 0x12c2027c3790f2d 0xfa406f887110fe 0x1041f1889d0082 0x21c443f80de8083) (w 0x1f243b241af9272 0x21c406f894d0a9e 0x1ada0d7c1af0b02 0x6bc4a681c984d6)) (q (w 0x194191817e835f 0x444109813d0272 0x6bc24d86ad02ff 0x786438894d01be) (w 0x21c42a789e50e9d 0x6bc02080df129a 0x3e42b7404183c2 0x213c0cf85dc81bf))) (q (q (w 0x204a07cc2130fb6 0xfa42c68053102e 0xf040998aea80a7 0x67e1ea84650267) (w 0x2a620d7c26f0d79 0x15a43b040498092 0x7fe13d885e83c3 0x1692176c54d12b5)) (q (w 0x1043d2434384ca 0x1bb427c8b028697 0xd2e02086fb0696 0x207a1bec42f120d) (w 0x804055438f81ee 0x2854085860087ab 0xf344ea87e087c7 0x35c09d44c99262)))) (q (q (q (w 0xc37a455180d6 0x249a2c0c6f30aff 0x11041f146019136 0x16ee15185ba87c7) (w 0x1be2356c4c515a9 0x9cc35546db8aa6 0x1fc613586aa8f4b 0x53c4e28123137d)) (q (w 0x1fc437648178292 0x227c13586ec8fe3 0x3d40654927886a 0xbf42348a8c81eb) (w 0x236c3e082249273 0x251620484768f83 0x1c561f080fb0e29 0x21041dd8a571091))) (q (q (w 0x216410a89009093 0x1f7c0a8494d8ac6 0xec410b80c9017e 0x16842e184530892) (w 0x25342ee85e10e12 0x1942b188591092 0x46448c40bf867a 0x54606988da8233)) (q (w 0x7cc2b781f10be9 0x17541af82d68763 0x8ae11580ca86bf 0x32a2acc21f0ab1) (w 0x92c06545558aaa 0x6560ca80ca8497 0x32a120c2410195 0x87c12942438486))))) (q (q (q (q (w 0x94610f825084a7 0x612127c21f049d 0x97c0654185843e 0x170e10f8a3284bf) (w 0x76224ac21f0929 0x87c41e41d9843e 0x7ae10f81ea8bab 0x3f20b2c21f02c9)) (q (w 0x3bc06540fd843e 0x7e610f81f881df 0x2212065c34d0195 0x8c01083a30a92) (w 0xd361eb8938843f 0xe8e07185730451 0x115422c8271161d 0x154c3cd4271889a))) (q (q (w 0x11561078660889b 0x113222cc20f0cb1 0xdc402745738a9e 0xb7c02683c6809f) (w 0x275446245f58572 0x118421384888e13 0x20f61e689168fbf 0x23ba424c58f0fd9)) (q (w 0x3c417b488588ca 0x77c44348c593aa 0x2ae446a804e910f 0x119425c48d587a6) (w 0x24662a983d31546 0xcc04d888709f9 0x122c3148177005e 0x119444284c916a2)))) (q (q (q (w 0x299c1e989710aa6 0x26e3a183791232 0xcc19484f10829 0xa142ab80c70c4a) (w 0x221e2a9895a8993 0xde43a1809b0992 0x26e1e989711232 0x132624580af02ed)) (q (w 0xc9c0bb85930919 0x2942648385070e 0xbc019815903ca 0x3c1d6845f0806) (w 0x153c5b48ab70516 0x246453383d312e2 0x2d9431f402f8136 0x9bc31241598cd2))) (q (q (w 0x1ac4314888502ef 0x24641e98971005e 0x70c2928796805f 0xbc24d87ef0387) (w 0x1e4a017ca670136 0x213a04dc7ef0aa6 0x1d0c2ab8327818e 0x70a264c02f0e5a)) (q (w 0x132404dca670136 0xb7c02686288387 0x255415b88d50182 0xa143a181c30e62) (w 0x26e1e9809b06f2 0x13f40ef82510379 0x2adc01984df0652 0xbc2a980c10c52)))))) (q (q (q (q (q (w 0x153c3a1809b0936 0xde414285f50aae 0x213c39b41bd87a6 0x22c43db41c3854a) (w 0xf1c21a829b0386 0xbc0de8b3111f6 0x1d0c06385570136 0x213c3df41bd87a6)) (q (w 0x3b433482788387 0x70a0efc135156e 0x22140638557005e 0xf1a0dec743037a) (w 0x1a4c0978b330692 0x6f401783d314ce 0x1f7459980188387 0x70c0de83d30182))) (q (q (w 0x153c0a088d08183 0x18a413b83c7019e 0x154c1e9869303be 0x3b455b81bd0936) (w 0x30404d81350cd2 0x240c22f80188137 0x18ec44282ca8183 0x1a4c53380c1005e)) (q (w 0x26c1d6828b037a 0xa2c060862907a6 0x26c3498a67075a 0x19a2060c3d3037a) (w 0x18ec13b801b1342 0x155c1d6828b005e 0xf4c0de809b0d26 0x30c201402f8182)))) (q (q (q (w 0xbc00c845f078a 0xbe1e981bd14ce 0x5c00c895911a5 0xbc215842507a6) (w 0x290c3ec891a8137 0x54577800f04f2 0x1094215809b14ce 0x24aa017c02f080a)) (q (w 0x119419f409b8aaa 0x17b430b84568183 0x50612188e4819f 0x13da0dec20d0efd) (w 0x15c42b781c3862a 0xa964a485c083bf 0x288a165c86b0f01 0xca620988ad13fa))) (q (q (w 0x15c451885670559 0xd26547847c867f 0x70e0eb81c31639 0x217a0ebc31b0865) (w 0x16c549431b818e 0x100e4d1849886f3 0x274208ec11d0f01 0xe82219c9530efa)) (q (w 0x9411443a19006 0x1e94382402582c2 0x115e2c789dc82c3 0x842264c0430b55) (w 0x17942e0835b06b2 0x9a415244df96be 0x15bc20b840903e6 0x1c0a0f9c5630fb2))))) (q (q (q (q (w 0x212c37942a58a9a 0x20dc46744f78db6 0x13f636d86f30d1a 0x5d449c83770261) (w 0x16ae23283d70dc6 0x17b62e085f3126d 0xd341e08a970915 0x17ce23283d702e2)) (q (w 0xf5c2f982f515d5 0x2ac4346859d0cd6 0x126c36d86f30de2 0x227c3f845f388ca) (w 0x17d43de866a8beb 0x17cc1e989090202 0x17ce23286db0de6 0xf4c371859509f9))) (q (q (w 0x7fc57c44fd88ca 0xe042d541ff81b6 0x13840ff866b07ae 0x13f4558868d0912) (w 0x15542a685f30c92 0x126c36d86f308ca 0x1eac38284f70dee 0xc1a5870289fb)) (q (w 0xa921a5c6db0de6 0x13f437a85ab8006 0x1aaa27ec6db0de6 0x21640c785c516be) (w 0xe8c06d88790452 0x1c0433586fd0aaa 0x17b22f9c6db0de6 0x15522f6cafb09ea)))) (q (q (q (w 0x1b6c379864983fe 0x163c29981308d27 0x144c25e85110a3e 0x1b6c37980030dea) (w 0x1a4a289c0410e06 0x1bec33585f3097a 0x13dc37b469389fa 0x1eac382851309ef)) (q (w 0x1482289c4fd0df6 0x2b7c1c0452186ca 0x2ccc3468131120e 0x1bcc2aa81291562) (w 0xf5c1bb80410db6 0x1bdc3f8837782ea 0x1bcc37887010a42 0x1c0c28985810d26))) (q (q (w 0x1b6c27e86fb0082 0xe06289870112d2 0x1bcc020857f0e05 0xa1c09545138db6) (w 0x132c16e8603131e 0xf4c5ad804f0be2 0xadc25f86c90fde 0xe0428984f70257)) (q (w 0x15521c0c4fd0df6 0xf6c25fc66b10fe 0x10d436d86f30782 0x4ae09586f7056e) (w 0xe02265c87d0aa9 0xca42aa412b8256 0x19aa27bc6db0de6 0xe0421a81e703fe))))))) (q (q (q (q (q (q (w 0x1bcc2aa84f70dee 0x16240b044fd8db6 0xe0421a84fd0dda 0x36c53486aa82c3) (w 0x10d451c81e70cd6 0x1bdc36d86f30702 0xe3227ec55509ee 0x276c12780f3102e)) (q (w 0x5c40f384af0916 0x144454f85f307ae 0x2ac434684fd0e0a 0x10d436d86f30aaa) (w 0x1bdc09580410702 0x8e20b0c16109ee 0xe0421a8589095a 0x12b63f8870502c2))) (q (q (w 0x12b412984bd06ed 0x1fc42aa804102c2 0xddc3a386f686ef 0x1bc40b084bd0e02) (w 0x258436d86f30256 0x1eac0b084bd0e02 0x58610485c08257 0x19ac09c80db0aa9)) (q (w 0xf1408086db0de6 0xe021bbc381086a 0xdde1bb86ab124e 0x1bda256c4450d55) (w 0xddc1e983db097e 0x257a1bbc6db0de6 0x15d42708a310a4a 0xca42a185651116)))) (q (q (q (w 0x1534209886904c2 0x1bcc37886fd0aaa 0x12b41bb812b0db6 0x8942aa44ad8702) (w 0x151c29f8571073a 0x4ac37d84a30432 0x1b6c37983770de2 0x8661c083330672)) (q (w 0x2be444d827d019d 0x4cc2aa83d70cd6 0xebc1c084350dfa 0x1eac38284ad0dee) (w 0x1b6c379812b0432 0x33a095c3770de2 0x163c38083cf1136 0x12b437b82190256))) (q (q (w 0x1eac38283770de2 0x1b6c37986fd075e 0x1b6c379857f0702 0x2cac37940cf854a) (w 0x4ae06784050db6 0x1f6438284650be9 0x1014095883707ae 0x1c0c00186f5019e)) (q (w 0x4ae36d86f30a9a 0x25a405680570781 0x118c15f8a090c06 0x3042c78701090a) (w 0x33c21784270262 0x1eac382817107ae 0x1bc4095834b0dea 0x6ec0fe835080af))))) (q (q (q (q (w 0x2a7c28c8a2b0976 0x163c2428057057a 0xafc38280c10b1a 0x1bd423183d70f56) (w 0x4c437881710696 0x33c095842f084e 0x15c265866a80af 0x33c20286db0de6)) (q (w 0x159c15687b280af 0x2b645680e310d2 0x2b4060c5431461 0x1bcc37e80ad90d2) (w 0x1bdc06784050db6 0xe4a02bc55500ae 0xcbc300412b85fe 0x10140ddc47d08ee))) (q (q (w 0x16ac3794219819e 0x109c098427d8db6 0x86437b80cf085e 0x1b6c43e86f28263) (w 0x155433580cf080a 0x1fc45588242854b 0x1b6c379868d054a 0x1bd447282a4857b)) (q (w 0xaf615e87f104fa 0x48c301828d13f1 0x4c44ac83710fba 0x1fe415e842f084e) (w 0x9f437a83d3054a 0x33c02b82190dee 0x1f2a02bc6f90d92 0x83434140cf92b2)))) (q (q (q (w 0xbf417c838c8263 0x1e841348a808433 0x158c42c8505135e 0x142c227833684fb) (w 0xf4c2ca42a58662 0x24a41ce88ba857b 0xaac39f8222857f 0x172407182ff031e)) (q (w 0x1b945ab8b4a85f3 0xb4400f84c88663 0xe8c365433785ae 0xd2e10982230686) (w 0x12da1a8c4130e49 0x1dca1bbc4b5081a 0xc393438190fe 0x824361438d8e4a))) (q (q (w 0xd2e491826b0696 0x1ed20eac1d500ad 0x2a2c3b2440d841a 0x1f603e8056890b) (w 0x15a256c5530e55 0x154c3c241d183a2 0xb6613282d88977 0x12d414d819d1599)) (q (w 0x178a25fc1110966 0x1b32264c2690406 0x4fc09c803f02a2 0x354467415181a6) (w 0x132e0138a3681ab 0x267a270c3df16d1 0x49400d86d71112 0x1b744f5401b8242)))))) (q (q (q (q (q (w 0xc32944f78242 0x6a27ec6550cc2 0x1e5a00dc9eb0006 0x191a285c46908d6) (w 0x1ac05f45138412 0x14661a88850817f 0x117e22f84630609 0x118e1e987dd10cd)) (q (w 0x61c231882110e9 0xa1c3458669026a 0x9dc01786230c3e 0x188a231caed030f) (w 0x19a4231828f0c92 0xa6c530446384ee 0x9ec147845f10e6 0x118c33484d300ae))) (q (q (w 0x61c310862904ee 0x18342ed82f288bf 0xcb4153839f15ae 0xa4c183853505a6) (w 0x18f4039845f0c46 0x134c25e80570cd2 0x186c36c862908c6 0x1884238827704f6)) (q (w 0x163c4fb4293830e 0x18945908276873f 0xa54215839f08bf 0xa4c44b82970796) (w 0x187a0c3c629030e 0x11841824293851e 0x18a41d588ef0e76 0x117c1ef829304ee)))) (q (q (q (w 0xa4e2a98293052a 0x188c001854d0dcd 0x9dc0c386350526 0x135c190853c852b) (w 0xa5414b8299070a 0x188c00186e70b22 0x18a40c386350526 0x2ab44e5418784ee)) (q (w 0x9de08584411006 0x19c413d8a230c45 0x61e30f8553030e 0x13a149c4db00ad) (w 0x1194336404f870a 0x6e612181b8852b 0x41a0c8c16f0321 0x3fc14841078b1e))) (q (q (w 0xa46235892e81ff 0x2c5a065c3db0195 0x1044a7429789ca 0xc16272895e8533) (w 0x921cfc3db15b5 0xaa4152402581ba 0x5f60c6817c81bb 0x87a0c6c4f31649)) (q (w 0x93402b421f81b2 0xa9626c8056849b 0x15a154c4dd00ad 0x130402b43ab89a6) (w 0x118e26a805688bf 0x15a260c4c700ad 0x91c02b44c7899a 0x23e0478056848f))))) (q (q (q (q (w 0x15a049c09300ad 0x22402b4095812a 0x21604280568113 0x15a040c08100ad) (w 0x91402b4195832a 0x9061208056848b 0x15a0d6c1ad00ad 0x6cc02b41b5836a)) (q (w 0x6660cc80568367 0x15a046c08d00ad 0x92c02b41b18362 0x74e0e980568497) (w 0x61202bc1cf00ad 0x6fc04b4185837e 0x73e0df8252812f 0x18ca0dfc1bf049d))) (q (q (w 0x2134564424f89ce 0xa54139862484a7 0x13361d782f71592 0x1ac426682531539) (w 0x94e17d830105ee 0x18fc1e3807310c5 0x188413c825316ca 0x27ac086863e84a7)) (q (w 0x5da266c6210202 0x9e4425867114ee 0x9e426683c9086a 0x13441d58623075e) (w 0x18920bbc6b10c52 0xfd4097827314ee 0x4be31d86b104f2 0x4bc1eb870d1539)))) (q (q (q (w 0xbdc30d86b102ee 0x94c31082fb0602 0x13441d584cf0c46 0x1eba097c5530c52) (w 0x13c16e41778812 0xca4311425387a6 0x4be09785550aa6 0x18a4569836f0c49)) (q (w 0x12da266c67104e7 0x4bc26644cf8366 0xf6c04a82e2825f 0x134e13c8a5c899b) (w 0xa4c2668b470c7d 0x61c13c86210c52 0xf34311884b086a 0xd4c17082dd00be))) (q (q (w 0xc041298a9d08fa 0x18a414982f705f6 0xb760c382790c42 0xf34171805f09a5) (w 0x18fc16e84130c46 0xa4c1298a9d099a 0x9e431481870c42 0x94e17d830105ee)) (q (w 0x88a16ec1b10479 0xd9c16a42e1966a 0xbde001863485c7 0x4d4334861f025e) (w 0xbaa17dc7e70c46 0xa9612682a507da 0xbae3a5854d0c3d 0x73c27742fb85f6))))))))) (q (q (q (q (q (q (q (q (w 0x153411282130c76 0x18fc06d861f025e 0x36c42f412f85f6 0xeac0c382fb0c7e) (w 0x12ca097c629025e 0x18a4288885704f2 0x4bc30f41878c4a 0x13040c3412f964e)) (q (w 0x2d5c13b41878c52 0x70c51f427787c6 0x3242d385a112ca 0x1df44d6862f0d9e) (w 0x4bc17b42798866 0x4be17587e70c46 0x11f4197889b034d 0x7a609781e885ef))) (q (q (w 0x35c09d8021044d 0xc0612281d28277 0x2b0a197c09503a5 0x1bbc0a844b3848a) (w 0x201c1e1415181a6 0xbd41d786e70ebe 0xae44db42f585fa 0xf6c094814b1506)) (q (w 0x2ea17ec245012a 0xb921e1c199051a 0x2c2266c0950526 0x2c3a025c0b50096) (w 0x7a2207c7d9081e 0x134e562814d024a 0x406b86cf1299 0xecc03980be89ab)))) (q (q (q (w 0x146c2b1884106be 0xcf435f86670892 0x13542e040bf8d66 0xd7e2b188591396) (w 0xcf41af84f30add 0xac16b435f8ac6 0x15bc06b82290a4e 0x21642ee8b490b42)) (q (w 0xd7c4a5810f04d2 0x158c05f8997142a 0x9bc33386bf0d66 0x6cc47887f28057) (w 0x9a42078612817f 0x1afc2b187d90ade 0x2fc229844914e6 0xcf41d78577048a))) (q (q (w 0x403681aa867b 0xcf2036c5d30226 0xc01584ed041a 0x9f2015c1af0ad2) (w 0x6ae4d784530d7e 0x9c0c7402b8056 0x854585827d844a 0xcf62e385d9042b)) (q (w 0x7a21afc0e903d1 0x79405243b381e2 0x1e84491827083cb 0x9c62b18505135e) (w 0x5340a48a0f06bd 0xecc1d6435f8252 0x27521d9c3cd12e2 0x10a40aa440f9646))))) (q (q (q (q (w 0x55641e840f134a 0x16220a9c1530189 0x6cc25944298a2a 0x1444260853688a7) (w 0x136625d876489ab 0x9241e388dd0589 0x136e4f180410252 0xa3e218828f0759)) (q (w 0x1c4226ec0890a71 0x612277c4c7056e 0x13441bd41858a46 0x2b2c269437b850e) (w 0x13602680508a37 0x146092812105d5 0xcce1dc8333076d 0x1622141c5f70505))) (q (q (w 0x24d41114521940e 0x149e122823a8a47 0x148229ac1b30479 0x148615188cb0a06) (w 0x14de47e816d0f75 0x12c43c7800309b1 0x6cc22f84b689b3 0x1406486cc8a73)) (q (w 0x15fe52c8b48800b 0x2d4409482c50fe9 0x2141ea458188d2 0x2ca44ff43d58012) (w 0x12f4299459588ca 0x6400a812e8a67 0x118424745ab801e 0x3c0f4448f884a)))) (q (q (q (w 0x4ba007c019002a 0x5600b800d0026 0x4ba00cc461001d 0x1cca03ec07d0112) (w 0x146639487230a32 0x8f22e3c9c30eb1 0x4b612081b1025a 0x2b22ecc55b0b31)) (q (w 0x69a1a8c72506a2 0x1b0c3c5841316ae 0x104c28945db8e8e 0x1d742f9c6b30a27) (w 0x91447245db8bb6 0xd4649183510beb 0x270417c85470449 0xbe63eb85c10bba))) (q (q (w 0xd461a885f50e51 0x1d8a056c4130159 0x18063a7876f14fe 0x1dd2056c923015a) (w 0xd44056860389b2 0x2b40a08518815b 0x104c1a4877e815b 0xd2630186010006)) (q (w 0x99c19840ad815a 0x2c3428cc3b106a3 0x1d3c306c6b50c03 0x236c5bb45db8bb6) (w 0x19e424a88df027e 0x176c35c87650ea6 0x4ca2edc0ad1246 0x104c23b8613886a)))))) (q (q (q (q (q (w 0x99c21d81608c37 0x18864228b0d16ae 0x1d3c3b786238d6a 0xfd449181c70c36) (w 0x176405685db0ab6 0xe7419b40ad8692 0x1bac427433781a2 0x171c1a4c8230762)) (q (w 0x176e0568855015a 0x171c38687470d85 0x186c13586b28c37 0x176c0e380ad1056) (w 0x176e20981ba815b 0x186e0c785c90c55 0x1c92315c3b106c5 0x18d62fa86339056))) (q (q (w 0x18d20ddc8d70375 0x2dbc522463b8bb6 0xa8c1d88b0d16e6 0x15543b3463d8ed6) (w 0x18ec3b1863d0c7f 0x1d3c3b480ad0a4a 0x25e4171463b8bb6 0x1f4c03884350202)) (q (w 0xcf42f342e39356 0x18fc31ec3b10422 0x1dac056852505c6 0x18ec33a855b07ea) (w 0x271a171c5db0e9e 0x17dc58081a708e6 0x2c345b78607049e 0x1d8c1518a5916e6)))) (q (q (q (w 0x1da431d867505c6 0x15dc2ed874f0ed6 0x11e2171c0ad0a4a 0x17d43ba43f586aa) (w 0x18ac41144798006 0x11e623c88608c57 0x71c3c283ab03fd 0xb8c3b284790cf2)) (q (w 0x99c35740ad815a 0xf3c3c583b105f2 0x91456c42e38e66 0xf5c0b882e30757) (w 0x1a42171ca0900fa 0x1cb223cc46503ce 0x11e40b883ab05c6 0x282403e83d71562))) (q (q (w 0x1d2171c3a30c56 0x14ac16b82d10086 0xbe42d88b1d057e 0xe8c1d8820f067a) (w 0x21dc03ac3cf0f16 0xc49182e30efe 0xcfa16bc135015a 0x1e5c0d2832b12a2)) (q (w 0x9cc08089db10a6 0x31c06881fb028e 0x4d41d18823109e 0x696109807d07ae) (w 0x77a03ac0750d05 0x173c2ef862f1382 0x7d42a3818f0b8a 0x21e411282290836))))) (q (q (q (q (w 0x1d406d887b082a 0xab203ac78b0746 0x1f1c20a822903ea 0xe8c03a867d01b6) (w 0xcfa03ac2d71246 0x84c41181a50836 0x5c403e83ab0e46 0x11c43f58a09069a)) (q (w 0xc3a884650eb2 0x1d5c1d18ab10d2a 0x1f5c15584a2834b 0x7d441d854701d6) (w 0x105411282290836 0x36c3e3887b15f2 0x1d741d181a50ce6 0x2b403a87570f16))) (q (q (w 0x53c044827280eb 0xf5c07a817103f6 0x155439540eb8496 0x7ee1358688834b) (w 0xaae2328a0901d6 0x53c0a480891029 0x9ac4678a3b018e 0xf5c00182ab041e)) (q (w 0x5040d281cb0496 0x2862044c0ad00ea 0x4fc09c820900d6 0x28645b885dc8557) (w 0x99c06c820905af 0x1aec49188df0556 0x15543cc40d98aaa 0x5cc32240d981b2)))) (q (q (q (w 0x22406c84a085c7 0x15543bb408980ea 0x1d404480d98006 0x1d42aa87548113) (w 0x79c31940758112 0x35c16b408988ca 0xaac13383b10192 0xb5e3a786b50557)) (q (w 0x22433a876f0ed6 0x22605680750c7e 0xe5c2b789c10625 0x14dc13385410a8a) (w 0x1da43b186b505f3 0x1d4044874f0ede 0x226217800e80eb 0x21e4189c61b03bd))) (q (q (w 0xcfe1d180db0452 0xd36056836f00e9 0x8ea0e4c0030391 0x18e414a89db0036) (w 0xeae4188015048a 0x19dc06d88db067d 0x2ac40e4838d0756 0xc03a8525069a)) (q (w 0x4c1394075815a 0x362056c017001a 0x282a03ac075069a 0x8940138521022e) (w 0x15242a283990446 0xa8c35a863f0a6e 0x1da41a6882b0ec6 0xca203ac0750e9e))))))) (q (q (q (q (q (q (w 0x1d4394872b08c6 0x248c1a441178bea 0x2ca08bc1170393 0x87c54440b386b2) (w 0x237c09f88db0212 0x764139c7c70f7a 0x1f3a19fc5130d06 0x4fc10f803f15ce)) (q (w 0xcfc33385cb0f7a 0x87e08b83af1246 0x125433c82730d71 0x87e08b8923043e) (w 0x2be411481f50e35 0x19e424a84150746 0xb2410f85250bb6 0x9ca08bc11700ea))) (q (q (w 0x176c42a421f81b6 0x3cc1e14117822e 0x1cac3fc846302b2 0x25409a83d30d22) (w 0xcfe5048ab1142e 0x3844ac85810d21 0xc7c0b882b90566 0x274c24884cd04f6)) (q (w 0xe14149858f1406 0xf4c2328015067e 0x38c31540e1812a 0x45c0708923109e) (w 0xa3418d40e180ea 0x94c231808d0786 0x19bc4ca8aa30cf6 0x63a00ac0150592)))) (q (q (q (w 0x106c0fa828109d6 0x10541d182290e9a 0x54071c0db10f6 0x561e984650592) (w 0x5600a87c9104e 0x2ac40ac8a0d0cc9 0x19bc4ca8aa314ce 0x274c16480e307a6)) (q (w 0x172a140c4650b1e 0xa04146c84f04d6 0x1d408b80e1002a 0x840848078802b) (w 0x38609f82290272 0x63c52f80430a45 0x35c2d38b5d027a 0x17242e980e10192))) (q (q (w 0x99c57985e10b66 0x1ad408bc20f01c3 0x19d43b582c90762 0x1d43b4876f0c6a) (w 0x8245834281802a 0x2004109884f04ca 0x18d433a82810567 0x543b4876b0ede)) (q (w 0x7740108b5c8503 0x22ec11481390bba 0x1842d04021827e 0x18657980e11432) (w 0x7742b383131615 0x32406b80610637 0x14942bb83b10042 0x200431540218ed6))))) (q (q (q (q (w 0xb2431a86750042 0xa5c20a40218ed6 0x63c170431f9176 0x99c57982970b92) (w 0xc7c06b831b0762 0xcf42f382110606 0x8414042e18762 0x5600a876900ea)) (q (w 0xc3bd85130d6d 0x8600187750efe 0x5400185db0ee9 0xc0e0b888308503) (w 0x25412288ed09a5 0x51c13588148637 0xe3410989f10786 0x2ac441881710636))) (q (q (w 0x1ddc23183eb012a 0x87c35b433f8006 0x1dec19f821f8cee 0x5c418d433f8006) (w 0xcfc03a431b87d6 0x20445588302867f 0xe141f58095099a 0xcfc2c7821f0526)) (q (w 0xa04001877b00ea 0x167c2e0421f802a 0x1f341d8894504ce 0x1dac35a84851392) (w 0xa063b187690eca 0x2d2181c21f002a 0x5d404184d30066 0xfac1078653070e)))) (q (q (q (w 0xce1228075012a 0x7dc19084970a01 0x163c501853d03aa 0xcc3b783850526) (w 0x1d404a83eb048a 0xce181821f0c66 0xec455680c900c1 0x772030c10b154e)) (q (w 0x18435a40839176 0x1da43b1876b0592 0xccc22d406180ea 0x37c2a08565076e) (w 0x324191899d0c2e 0x213c236813b04ca 0x184088821304d6 0x1dac2bb80330cea))) (q (q (w 0x5410f87630ed2 0x84200ac30308e2 0x176c0e340338bca 0x6540f44061802a) (w 0x92c093812303aa 0x52c0638b2a81bf 0x2541ed824b01be 0x1cac3488463083e)) (q (w 0x128450480eb113e 0x28ea06fc3d308ca 0x92c065826b041e 0x32e06f88270a4a) (w 0x1d206fc465113d 0x32e00a80610196 0x8ac2c4890504bd 0x65434e80eb81de)))))) (q (q (q (q (q (w 0x4b41208aa304a6 0xb242aa80d50e56 0x14941e980ad08ca 0x49e2aa897e81df) (w 0x18403a80cb01de 0x37c34140cb802a 0x3be1e9836f0e66 0x1d4077836f0395)) (q (w 0x94c0ca80ea81df 0x186409682411546 0x119416480d50d46 0x3a075c3d3015a) (w 0x2b42178427019e 0x11942c789d307a6 0x3bc1b780ea815b 0x18400a80750196))) (q (q (w 0x7a2030c01501b2 0x3600b800d0026 0x4e441827b0805 0x5603080150c7d) (w 0xe8200bc09303a9 0x1dac35a84850f9a 0x1e541a440618eca 0x117c395845f00eb)) (q (w 0x1ca428986ae8197 0x802067c72f0e66 0x15425a84b70582 0x54065832881b3) (w 0x3ae28986668197 0x215406780cb00e9 0x3ac3414075819e 0x32e00a892308a6)))) (q (q (q (w 0x6cc06584b30cf1 0x7fa03ac075002a 0x33e00a80cb88be 0x33c49185130d75) (w 0x33c3c280cf0f32 0x2aa010c02100ea 0x2ec0078219006a 0x204c07989db0916)) (q (w 0x1f4558869102e2 0x12bc0cc80d91412 0x117c54f83d708ca 0x19ba03ac34b002a) (w 0x76c0108075051a 0x32c3e4872a80eb 0xd8a03ac01500ea 0x126401a816503de))) (q (q (w 0x4c0b8840503f2 0x19dc0c483a313e2 0x5422f81ff1046 0x20c410980030ef6) (w 0x1d4010838d0dfe 0xd600180750eee 0x15a03ac1b3047d 0x1d43f08199010a)) (q (w 0x114c341820f0c82 0x286203ac1b308be 0x2ae06d813911b6 0xd400a80cb00e9) (w 0x91403e814c80eb 0x5c450483d70252 0x2ee558869d0cf6 0x248c1d180ab0d75))))) (q (q (q (q (w 0x8401a80750176 0x9140ff867680eb 0x12dc1bb805b047a 0xc00a81b308be) (w 0xc01a80750eee 0xa444028796806b 0x131c04a83db134a 0x2541804075856e)) (q (w 0x20d2055c1b3098e 0x1264061828713e6 0xf0c0fc8147030e 0x31c0c4881302e2) (w 0x22e442782231062 0xe3410980950aee 0x26241f589d90156 0x5401a84c70042))) (q (q (w 0x131c25b82bb0177 0x2ea061c035002a 0x1ddc00a80c3036a 0xc00a80351312) (w 0xb2407140bb8042 0xd44c480bb0cee 0x860108003002a 0x215201ac3290e51)) (q (w 0x6cc26080350652 0xd600a8021157e 0x1cac05dc1b30969 0x130428880350392) (w 0x1ca201ac0150042 0x91411c40c391d2 0x6cc4b140cf8366 0x38e1bf800e81b3)))) (q (q (q (w 0x3ae26085110175 0xbc400984050689 0x5c43bb858f00ba 0x208c3e481890cee) (w 0x84c325800301fa 0xc07587270d5a 0x8426080350c96 0x3543514013802a)) (q (w 0x9040d982388043 0x4c00a81a5006b 0x174009812680bb 0x176001877e8027) (w 0x133a01ac0350029 0x18843a782b7098e 0x1dbc3b580150d6a 0xd0c2da40d58026))) (q (q (w 0x188a013c02701ce 0x4c3b2876f0ed6 0x83c00b865281df 0x1d3c263807504a2) (w 0x1c94411818901de 0x1d9400a855b01aa 0x178a00bc0130ede 0xd841d885cf042a)) (q (w 0x1dac00b876300eb 0x3ac009876f0eca 0x5e0098633002a 0x12dc1bb805b0479) (w 0x1d9c02dc1b308be 0x5c12280ab142e 0xb5a055c0150026 0x1dbc00b876b1312)))))))) (q (q (q (q (q (q (q (w 0x4c0558675002a 0x6242a48222802f 0x131c02180570772 0x3243a7805f152a) (w 0x2a9c155885b155a 0x1ad4107876b0216 0x1d8c00a81b30ede 0x4c0558675002e)) (q (w 0x88a00bc0130c66 0x1c92055c21306c6 0x1304288826b0176 0x4c00a80170d6a) (w 0x4e0098633006a 0x15ac00bcb570351 0x144c3ae80359066 0x4c2ed855e81ab))) (q (q (w 0x3f60688a7481df 0x1cca093c20d0025 0x25aa096c46503ce 0x11941eb812d1102) (w 0x61e20d831e825b 0x1a0c53c819590f6 0x49c09681a583b2 0x1e8a077c0ef0026)) (q (w 0x3be0778013041a 0x4c07780030379 0x4b617f86cc81df 0xd5c03382a105a9) (w 0x6d62b388688353 0x3bc0098a1301a9 0x1b0c093878d0f52 0x6f60938619024e)))) (q (q (q (w 0x1a42d088db15e5 0x4e409f81030212 0x4c0de81a480d3 0x26d432641bd824e) (w 0x1a8a0e3c1bf0d22 0x1c7400789db1562 0xf5c2578a2b0252 0x6f4093861908ca)) (q (w 0x4c09381a501de 0x176093805c81df 0x2cbc00740ef81de 0x26c0a08682834b) (w 0x49c3c680ef0e66 0x3be09381cb0026 0x242a0dec93b1565 0x26545518629010e))) (q (q (w 0x1b0c0de875d07a6 0x285c34184650f52 0x4c50b86830042 0x49c30c812701de) (w 0x2c34198402180ba 0x4c010883e80bb 0xe64186825c8043 0xedc1dd801d0a82)) (q (w 0x1dac080899f086e 0x15ac5ab85ee803b 0x251c3a940879066 0x49e188829681df) (w 0x104c5118a7d0ae9 0x86c05c8234837b 0x15bc20d829683b3 0x19c01441f78ae2))))) (q (q (q (q (w 0x7e610987da8053 0x6d434781271445 0x6d62928729024f 0x7fe094839f15d1) (w 0xc140e2829f05a5 0x24a415f8b0b062a 0x8063c58203163a 0x7dc096853f0345)) (q (w 0xe8c10182010bba 0x19e424a8194825b 0x1d4c268838903fe 0x1e1c32b869b025a) (w 0x82c2928ab1024e 0x8400681b50406 0x155400982031246 0xdb41aa8af0824f))) (q (q (w 0x178c308895d08fa 0x65620989290bc2 0x68e101820b1246 0x8429280130f0a) (w 0x80c0ca4127824e 0x248c09387750416 0x8429280130006 0x8429281a2824f)) (q (w 0x49c42a81958026 0x7140338ae2824f 0x19e06889fd05a6 0xe8c03381871159) (w 0xbc42aa80ef0536 0x14941018789097a 0x49c01080130f0a 0x19e00181950eea)))) (q (q (q (w 0x82044c4270111 0x1552068c06706de 0x1dec2928777025a 0x2445b3829481df) (w 0x3bc3a887ff04ae 0xe2c2c7800302ea 0x4c105855b09fa 0x19c06888770042)) (q (w 0x19dc48e86b681df 0xc3bd820301de 0x1dda077c01301a2 0xc077893f097a) (w 0x156c06884fd0716 0x8403380130416 0x1dac306814080cf 0x19c392876500ce))) (q (q (w 0x3445a8874e81a3 0x2bca068c0670e4a 0x1ad4077ca190eda 0x73c1d88af70192) (w 0x4c3b5855b135a 0x24f2093c0670cea 0x4b62e082970306 0x1c9433a81270135)) (q (w 0x1d94068801300ce 0x5dc09640d180ce 0x19c3b580210a4a 0x49e009820304ce) (w 0x3be4d680c901dd 0x10d435a87cd024d 0x19c3b4876501a2 0x49e033882a81a3)))))) (q (q (q (q (q (w 0x34207cc26501f1 0x19c14080d1824e 0x8ec242801c825b 0x19d200ec7650486) (w 0x1da4096801d00c2 0x19c06887250ec6 0xa6400ec0671056 0x26c0a0867480c3)) (q (w 0x1744a3874e8137 0x1dac35a82670762 0x19c3b28021003a 0xcb446481de81a3) (w 0x99c5af85c10c4e 0x1ad458987cd08f6 0x1dac01085250762 0x3443b18067086a))) (q (q (w 0x34603380610eca 0x4c033809b0ec5 0x1f8c27b8a288137 0x97c0f1865302de) (w 0x90c0dc80f511ee 0x156c13382770cea 0x26c1d7876b001a 0x80c35a80670eca)) (q (w 0x11ec3e684050812 0x18421a80d108ee 0x743b280130376 0x17200ec0670e4a) (w 0x7202ec2670406 0x841b7801d824e 0x1014130853680c3 0x5d452989d70fd2)))) (q (q (q (w 0x8400e858f08e2 0x19c009820b0ca6 0x216c0e287d48137 0x15411b40d18216) (w 0xdf400d80b10286 0x57c4ed809f13f6 0x9200dc1750716 0x9647c811302d2)) (q (w 0x943a788ff0ecd 0xec4579801b0d2e 0x82c329876b001a 0x118441a80d10cea) (w 0x19d404d843508ce 0x8400e858f01a2 0x1ad403387630026 0x6e033876900c2))) (q (q (w 0x9601086390039 0x8e44cf80550059 0xb612181750476 0x200c50a822f08e9) (w 0x194c01686750216 0x20d4183837f0416 0x119423087630d6a 0x6c012843508ce)) (q (w 0x19c3b580210ed2 0x1d9a009c013003a 0x24cc233800f0a66 0x4c28f85110b1e) (w 0x19c010801d0e4a 0xec413c4013824e 0xf4430988448037 0x1ccc39487230026))))) (q (q (q (q (w 0x2114361401d8bb2 0x21542c2843504d6 0x7600e85d90e7a 0x56c0bc81e5015d) (w 0xae41df80c503d6 0x75c01d82df0676 0x31c0c483ad064a 0x2542ad884f1046)) (q (w 0xf441c782850aae 0x1c5c3cb84ad0b0a 0x156c00e883d0b32 0x2d1a00ecb610026) (w 0x9d2012c29b059a 0xaac357402d80e2 0x211421a85848077 0x1cf430c80558bb2))) (q (q (w 0x99c0b0406190c2 0x11dc33383590812 0x19fc2c2843508f6 0x1c5c3cb83070d06) (w 0x99c0bb816080cf 0x248c35780b300e3 0x1c5c3cb83070e66 0x287a04dc013107a)) (q (w 0x19c33c40b18566 0x9ac05886c280cf 0x19c43089230136 0x4c41e855b0b32) (w 0x4c00e80610aae 0x1863108666803b 0x4c3fb86830ce6 0x25ba033c01d1246)))) (q (q (q (w 0x91400880090b7a 0x2d8400989bb07a2 0x19c21a88c10023 0x740088679003a) (w 0x42403586cc8023 0x19e46d8139027e 0x26e2ad85990b09 0x21141ac80710d65)) (q (w 0x1c621a847b0f9a 0xdac038863d0aad 0x4c04d843508f6 0xaac2ab40b19246) (w 0x4449180130d72 0x4605887530f1a 0x29341e387fb0675 0xf341228129012a))) (q (q (w 0x10144ea83b28163 0x19e440c84770cca 0x38448f40c5879a 0x2a41d283c70d12) (w 0x236c09c813f0202 0x10141d680c7118a 0x8b4491847b08ee 0xa141e689710592)) (q (w 0x10d45b080b1018a 0x155c3cb82850136 0x20f42ad85990e2e 0x2a6009801d0022) (w 0x1e1c35c8209022d 0x2c406280a90f1a 0x1e5c142809b086a 0x20f42cc87170aae))))))) (q (q (q (q (q (w 0x8b449180110592 0x4c2ad8b61003a 0x170413286ae8023 0x2c4c39e8b0d06a2) (w 0xb14195801d8762 0x4c1e88b4f13da 0x206420c82f68153 0x8c002802c8163)) (q (w 0x161aa8999130a 0x1cf45ab83490d5d 0x8e4308923003a 0x16657a80590791) (w 0x8e01185570025 0x1654009898114c1 0x31600880130796 0x4f44e680c9069d))) (q (q (w 0x154409c81770166 0x4c017801081a3 0x6640ea40c5818a 0x312070c08d08c6) (w 0x154c00940f58532 0x162425580568227 0xdc3958853033a 0x2824257807d0aa6)) (q (w 0x3141e58b2f14c2 0x4c07a8b310202 0x19bc491803a806f 0x3144bb87330e46) (w 0x19ea01dc0370026 0x4b601b81278226 0xeb42458a9b112d 0x2cc44bb842d0226)))) (q (q (q (w 0x31400980f50796 0x83c3614037806e 0x31c344803705c6 0x4b44d0826b109e) (w 0x18201bc03b01ea 0xee33c86831246 0x19ea030c2ab0d71 0xaac3aa412d8aa6)) (q (w 0xf542c441418d76 0x1f4c32f809902e6 0x21940a0875d0d46 0x40449181b312ee) (w 0x2cc43f081270aa6 0x31401b87f701ea 0xde00985570026 0x55419d880912b1))) (q (q (w 0x3441e83cd081e 0x3d60fd8690818b 0x10642b884a9144d 0xa6c062886101ea) (w 0x8c1e680f58782 0x180435740238026 0x214a0a0c9230e46 0xf441e281011576)) (q (w 0xec400241438026 0x9ac33386b3003a 0x14940a089230286 0x25dc01b84c10a22) (w 0x8e01188610026 0x155a082c10510a5 0x199a011c0130046 0x18f20a1cb0d06a2))))) (q (q (q (w 0xd44002845d1356 0xdc2928577075e 0x50c5868b130762 0xec449180130fee) (w 0x1601181130eaa 0x32450c802d0279 0x19e03383b101ae 0x143a986b90cf2)) (q (w 0x4c3fb80370a4a 0x1992002c0231246 0x101420c83ad112a 0xd4c00987f708fa) (w 0x19e40a8869a8287 0xa2c04682e70286 0x2a8c080812f018a 0xf3449889ed0782))) (q (q (w 0x1fdc01b80050526 0x155c01189230026 0x163c09940058026 0x141e5802f0c96) (w 0x19ca002c013006e 0xa6405440238076 0x6842db40379246 0x9c33d81d9033a)) (q (w 0xe6c411884f0162 0x19bc0fc867f0026 0x9e04d8005006e 0xd5443982830c0d) (w 0x2c7c0128b0d1626 0x14009839b135a 0x1bc923004b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1148539965199556648),(3,51132458672198),(6,163),(7,14631420108),(8,77077876473539064499216424),(9,17114497145),(10,1148544363044741160),(11,32040113293503725587210271),(12,1148541615004565708),(13,4132548101903753748505),(14,7379517342896628547637),(16,140203840405625),(17,1080987069294247960),(18,5172564159292846060735651855638553),(19,42373686175105776008014293747041214488),(20,2150158272886700121074967832051721),(21,7379269653164534194229),(22,33852616372024754001035273),(23,123709488275657),(25,1747458231024025616),(26,3911146639524423344159),(27,631416523351177492698981900313),(32,2040039),(35,9372026980913873535142),(36,32039153918684608040599591),(37,936836693155217543),(38,118761685328007),(39,123709689569481),(40,824242854582845560),(41,77078208559968936361459869),(42,77077876446460835040862281),(43,1044926384022028328),(44,69521425950597087591981191),(45,631419243951199351076136869928),(46,477434891714502687),(48,67704015340014234100998169),(49,140204444491991),(51,33853833987745155857506329),(52,3910948456948744527892),(54,8052369180830694199088212418568223),(55,53332018634781),(56,1004412675650568289),(58,4169441595551012790312),(59,3911146639524423262233),(62,689131016530862120),(64,110510113611816),(65,38085074270827965317365780),(66,79723788017704),(67,14942340134597256880159),(68,123709890871453),(70,110510113595432),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,7379346223155702169641),(81,72845898136035275568423069),(85,3910957470745941573636),(86,9408924968811555791005),(88,794653),(89,62128917176351),(93,1071984270166646824),(94,414377896640176147),(95,69822255308792517060386856),(96,67626139557933),(97,8264961083722648961077),(98,9408807868623234850973),(101,8523427133101281968153),(103,127005875183656),(104,279806488991712872011921563670),(106,72542928351942126822826015),(108,9408924972109151002664),(110,69825901289551),(111,9408852906269715390617),(112,1031434827935555624),(113,1085491219885859022),(114,9371648620262064889941),(117,1148550411634270248),(119,32038489772840412015435797),(122,5172583969057284458716694807388342),(124,477411800628142105),(126,50583239565331),(127,8043753310768690602117),(130,14646962521644497838084),(131,9408924968811891384480),(134,40134926082070),(137,17114636409),(138,222109872562282),(139,18777495630917334531859688022283116569),(140,3800421122591674408991),(141,391843407506776071),(142,1117010363385913439),(147,140197934080024),(149,982956431121395484359771201542),(150,14295433240),(152,131951596216344),(153,77380661330763833635692744),(157,238718269719232517),(160,900819987542229045),(168,58277673279513),(169,842259452048605331),(170,631415616694129672019758039197),(171,999920078253678749),(172,65289927016740892275294232),(174,66498963579883003948712076),(176,4169441591702118301754),(178,66497266479428222669914165),(187,6510305311),(190,262469584605147276132787462162),(191,30830818462434882341896217),(192,74961886858860704970645526),(194,42207877501359258044382718646785843241),(198,11953999126450703769670),(199,1315075283132653572),(200,7969700589106730508421),(201,5152266890179807130077861703041078),(203,16644038776),(205,123314344774356047726518348),(207,77380661416336625206223048),(210,8523409191831235911884),(211,53332488699982),(212,508950193501446151),(213,69826572509271),(214,100617059360808),(215,15436079206),(216,100616522227752),(217,127005875298344),(219,1040432681274695830),(222,1639371843524272172),(223,1116994424627699753),(225,200118633209915),(227,337596000833251883407731029616001449951248),(228,3691421736),(229,16107044919),(230,139654083772471),(232,8560118003803140194344),(233,1044936279760896040),(234,1044936279626678312),(237,1867958),(238,4649056920024769724446),(239,200119304454188),(240,17047289928),(243,1013431976378949785),(244,9798992004),(246,102266259734690),(249,8523694177),(253,10469433372),(258,53332153114655),(270,1648386740367253582),(272,74961886858860704769318934),(280,3911146640623934971935),(281,136351656697976),(290,101717107744808),(291,136901614297128),(294,136901614051368),(295,2555860942179922658159066190389266),(296,1116994424628510773),(298,9150598491985956544632),(300,9150598490336890331256),(301,11953868502269360668676),(302,262474421489161483201370275844),(304,753747),(305,9371959419221404950654),(312,4685981958111410962463),(313,3911092578733890150420),(318,10773137257317372592165),(324,70126147159861278744387720),(327,8449581680390233628820),(329,132506789158952),(331,504463086749958188),(332,140203236524254),(334,77380144799408472895103136),(338,1121528813467148328),(340,136904835670056),(341,4169441582354591375385),(342,3910970976596752900100),(344,98531217821736868141146180),(345,4169441598847400189977),(350,68010268698601747129802897),(353,963883583378350214),(355,1035945575865442438),(357,14362280022),(364,3910957465796864040964),(365,262470492037476325644151463942),(366,828762946817548328),(368,311994743734011661372122005529),(372,725163659088871452),(373,80273342496888),(374,2039935),(377,1837526928123871308),(378,614085362801569509209841533000),(380,508963388580765727),(381,84122438516868),(382,614083246664768265353086042152),(389,262472608284899501991146864644),(393,4501509981335336558596),(397,8301940157310250983464),(398,8265105231896140750873),(399,504444943264481300),(403,9999671349),(404,1044961014141591605),(407,8560194574892544499752),(410,1013431426018943123),(411,123616096532843496781291541),(413,7933005284632488460420),(414,1769972931230007336),(416,9445746396616225054880),(431,534855083523314630902953484420),(436,16644489336),(439,140203907621079),(441,534852666298923245296348700805),(442,1085493418036633764),(444,13356163207),(445,8892362086603686486152),(448,9371900821841197309977),(454,963886880704634934),(455,7969952819276588228761),(457,32039928803546089866297350),(463,532374972757682964120619630737),(465,5704687621),(466,53329870954521),(472,434221),(487,62128111853641),(497,3911146640623867781145),(499,977398225181523992),(503,9445854494551147217049),(504,9408956494009484279928),(506,436899746692014111),(508,17047683192),(509,725163654659670032),(510,136351656640543),(511,1144037465621504206),(518,136355548954665),(519,7969952819826344042629),(522,7248191508),(526,2081017),(532,140203907596495),(537,1842020079907446809),(549,16107167856),(550,16644743288),(553,1040449723704746024),(554,136349106503793),(555,140203907621071),(556,15302000753),(558,311992929939422362203222278174),(559,128108608659496),(561,128108474212392),(575,17047617648),(576,67627347927078),(577,391835709247488007),(579,9150125540349682556953),(580,77077913344508114605678737),(583,77380661308244186030014624),(590,8855256872091122049049),(591,15033426016),(598,14295679030),(599,8855437073259546484868),(600,16711942240),(604,2080996),(605,15034130528),(607,8781695141198728454169),(608,132506789404712),(609,136905372803174),(611,128108608430120),(612,224858651574313),(613,25388807397082652425232390),(614,72845750562080487002808360),(618,9408924974859943542824),(620,15033172055),(621,75263602232834391981367446),(622,65289853400911829846237224),(623,2150175605558518084886296915148831),(624,1013427027636887685),(625,222109872504876),(628,7181492294),(630,1491071),(631,4685771473528129174796431166341160),(636,680100174420942921),(637,69521425950597087592112275),(639,1040449724912705683),(644,6510305367),(645,1148549861341847756),(646,110621398517234025747955790),(647,17047142527),(649,508965038519394335),(651,9408924967160341954722),(652,3911146634576621117471),(653,65289853400928323191906440),(655,1148550411634614491),(659,100615582826536),(662,508967238280945737),(666,1040432681274490920),(667,463918595878494239),(668,1040457421293019176),(669,1148550411701723343),(680,328791911534084101),(682,1876020),(683,1744948),(684,136354744401973),(686,262470492037476336092464979988),(687,131956428505129),(692,13422813256),(693,53332018831433),(694,262468980880201815603684622340),(697,1745016),(700,77380661380305078804144288),(701,17047486560),(702,36558151411977649341178535052953321604),(703,14647178713120658104329),(707,1153061707843379407),(717,213856219611140),(718,382846104057880593),(719,56630687965263),(721,17047691390),(722,213862125617196),(723,222652312633348),(724,3318039),(725,119860593524789),(726,16711352344),(732,3350805),(733,88859848194340627136561192),(735,463924642386616327),(736,3911115110478942519340),(737,12685008949),(739,131954817982561),(740,3252517),(746,7379400237759766896661),(747,3800470672084522532871),(750,217710416314412),(751,1751958535203831884),(753,224857241894956),(756,33851546442841985105575940),(757,277330608654910225073582702608),(758,38387564214353429636153402),(759,1824016129241759820),(760,70125999554385140944257157),(761,7379206594522340040776),(762,118209782161448),(763,3252549),(764,3318085),(766,819702966641926169),(767,3318087),(768,477434891714600991),(769,15034138720),(770,2039990),(771,1783483732595425356),(772,125350164242452),(773,1121444141675749401),(775,77380144799410671112659097),(778,3318109),(782,16711598134),(783,125354124558468),(786,1143994578694602878),(805,1148550411634614487),(807,8892371098750474723463),(814,1008859098927800340),(832,32040297616811680206217222),(848,16711745608),(852,972894630654484501),(864,123616465476733266517180420),(871,3910948458598683017222),(872,1117012568181407864),(873,8892362091551219982469),(874,4685981958111545188425),(879,9150409303414520447096),(880,1148541615004549255),(884,59379735519302),(899,139653010940109),(900,5030582340612753309935096401281144),(901,7674552679528794226821),(903,9408956492909435781240),(905,72544072545535533589348484),(906,1013427027905290373),(908,8523472967),(910,1148538315999994006),(911,71334740861516989099909253),(912,14942340133497879494687),(924,17047142431),(925,9408924968811891458255),(928,29139474259987),(929,1013427027905683604),(930,508960089106317320),(932,62128917225549),(933,1116972980930379896),(934,46733808017428),(941,62129789599789),(958,47831507476487),(965,745557),(985,6174449700),(990,46732801155094),(992,3911115110478942478356),(993,1810559),(994,8523522077),(995,46733204037657),(998,6510329933),(999,25993897505195122300600324),(1000,77380439947315850935247001),(1001,40133852315665),(1004,1040476),(1006,1013428127551529110),(1007,9408924968811823866001),(1008,1080982120351064196),(1010,1004359347591594057),(1014,140754603090151),(1015,1040455223679312073),(1019,999917329071923353),(1022,1144030862041358423),(1024,30240126738437),(1025,50033617788953),(1026,8560262140434176327816),(1029,1144031967324389497),(1030,69825498669141),(1031,16711385116),(1036,6510329885),(1037,1040445326731427912),(1038,8523620381),(1039,7969952819276588228756),(1041,3691421732),(1042,9664716841),(1043,10200997912),(1044,65288783381671362859958405),(1045,14227767351),(1046,5570469908),(1047,10201587736),(1052,684616968859017240),(1056,69824156344390),(1057,436895898602479645),(1058,62128917299273),(1059,8523620437),(1060,140203907670241),(1061,6510329941),(1063,3691421716),(1064,62128917282889),(1065,30240126844950),(1068,8188207149),(1069,47830836387848),(1070,360328107062009881),(1072,15033876576),(1078,414377898519330836),(1079,40134926082068),(1080,2039860),(1081,328801260268757017),(1083,1035945576267456614),(1085,50583239565337),(1087,53332018634777),(1091,1745023),(1092,1013427027301343385),(1094,8214690355266556165292223898001429),(1095,14362337366),(1096,14295466012),(1097,40135865606151),(1099,1026935627428962436),(1100,12214853686),(1102,16711843924),(1103,999917878961954969),(1104,141303955775638),(1105,29138735923205),(1106,139652204494903),(1107,139654083887145),(1108,7674624745370176069774),(1109,69822545502228),(1110,6174449684),(1111,47834460495901),(1113,117659959025750),(1114,17046683703),(1115,17047142526),(1117,3959857172),(1118,69825498677279),(1119,436896998114246687),(1121,2039838),(1123,83018967040070),(1125,495452589698629654),(1126,572024230469492830),(1132,9150553435095270719608),(1133,3557138452),(1134,109413756493959),(1136,477410700311035910),(1137,8449622216635707891860),(1139,262472608248006012196809416729),(1141,633897843965317322347839201425),(1143,77077913344508114606137545),(1145,7969822190145161576581),(1146,17047404630),(1148,463922444504735766),(1150,463918595878494230),(1152,1955580075986521366534),(1158,72846304040972138493558920),(1159,46734747541533),(1160,8855392002071988019253),(1161,16643981367),(1162,1116962534630105180),(1163,1148536666665377993),(1168,9371914363979785339006),(1169,107),(1170,8117540287063126081677),(1172,753723),(1174,277330608654923736974124187706),(1180,9408875425917187055816),(1184,4685950425765985746988),(1185,17046528094),(1186,6510329947),(1187,1148550411634532553),(1189,69825095983126),(1190,38387564002666652413140998),(1194,1040449725718405270),(1195,1153061708514443471),(1197,1867903),(1202,222108462825513),(1203,4685981959760745586764),(1206,74961592143371465166717048),(1207,972895730301067399),(1208,972895730502393991),(1209,631424382328659081766752018552),(1211,1040453574143418569),(1214,14610393321811267543116),(1215,1867831),(1217,122060220317767),(1219,8854941606372505362457),(1221,1013430327178879111),(1227,8523726942),(1229,9187559496188326322229),(1236,2039892),(1237,53332622778385),(1238,29139809804293),(1240,569517707998534876020811677844),(1241,65288783381669163501232261),(1244,16712073328),(1245,69521167687169556727668870),(1246,8486475169636828758150),(1248,508963389319012425),(1249,131948576776265),(1250,7969822190145161560199),(1251,11953868506118054551622),(1252,53332153073695),(1254,7584096333),(1255,2150175607069896756374361692774470),(1256,1842001386330562566),(1258,8117540287063193264261),(1261,1013422626637553797),(1263,8707908163812835532964),(1265,118761685901462),(1267,495452590235639891),(1269,824242854582845526),(1274,391842307323961369),(1280,3800421132488487018521),(1281,72846340934460285912645768),(1282,1463717709329129476),(1288,572010485164662857),(1289,1040449724912951449),(1293,1026874047059009561),(1294,1837528577726980174),(1296,1842018980395655174),(1298,6174646341),(1299,15436529766),(1301,8523409190181364228249),(1302,8781695141207252517064),(1303,1013430327111753878),(1306,391858251249369095),(1310,14026547294),(1312,69826371133527),(1315,53332488560657),(1317,140754602959063),(1319,118761685434439),(1320,15053020599040051159118),(1322,67625804152854),(1324,463918595274121235),(1325,549501282986606650),(1329,9371914347487110922366),(1330,1040491),(1333,8117540287059971874949),(1334,50583239565332),(1336,136895707652121),(1340,29140078370836),(1341,1955580075986521309190),(1345,9150292209824074612856),(1346,3763315956463528099844),(1347,14363041878),(1352,3173168772589912530964),(1356,32038674285318795256193030),(1360,418881498146742292),(1362,954848886466486293),(1363,47830836387860),(1364,1144031961552789589),(1365,64987179116064012466552977),(1367,50583239565341),(1368,5704687645),(1369,3911038528941291937796),(1370,15053020599040051101772),(1371,990909029500002437),(1374,963883583378350217),(1376,968374535534575763),(1379,222109872504873),(1383,37936708091909),(1384,64685132308770368345284759),(1390,572013783632502857),(1392,19663732835),(1394,14228119636),(1401,217710416199711),(1404,46733808017433),(1405,1040492),(1406,572019281593294921),(1407,17047388244),(1410,463922444504735795),(1412,2150190451166623618253539934150677),(1413,3959857188),(1414,6510190665),(1416,17047691356),(1418,1842020078028251140),(1420,17046683732),(1421,9408961006403728113817),(1422,884795),(1430,382846104058011673),(1432,1148541614467752086),(1433,1013430327178879126),(1435,2271892345193592185211481130942468),(1436,139647641436201),(1438,65289410570969868984828037),(1439,136904298913918),(1440,968375087236694163),(1442,1040450275608289415),(1444,1787969185918369801),(1446,66498890031623331374071940),(1448,999917328266616985),(1449,77077913371533560258347208),(1451,53331616145439),(1455,213862125502495),(1457,72846340893926240267346056),(1461,53332622827593),(1462,53332488609865),(1463,53332421566534),(1464,1787969185918402578),(1465,53332153065545),(1466,1040429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc3ac80f90e45 0x3d2013c027000a 0x4c01383cd12ee 0x248c02e8666804f) (w 0x1fdc0028923004a 0x3ba012c013004e 0x1acc01bc0690406 0x1fdc49180250ce6)) (q (w 0x960028013004e 0x31434e83a50cf5 0xf342a983c10077 0x4c01387f7004a) (w 0x9e4d68ab2804b 0x155c00980250975 0x16e42fd40258026 0x5e0bb801680d3))) (q (q (w 0x25fa04dc4ad0025 0x26e04d80130aa6 0x143fb836f0261 0x434009809b004a) (w 0x4c5988101000a 0x154c3aa4005804a 0x4c012802f000a 0x9607d82fa800b)) (q (w 0xb244308b6b0039 0x1423284351246 0x13745a08712803b 0xf4412281290366) (w 0x119400980230022 0x4600e82c9000a 0xc1c28c80710d85 0xb242358469001e)))) (q (q (q (w 0x1e3200ec0051246 0x4400e86b90556 0x46491800508ca 0x11ec4a283550bd5) (w 0x11a400783070762 0x44292892308d6 0x4600284351356 0x119400ec4bb0025)) (q (w 0x155c0088023800a 0x17436140118026 0x10d416485c7108a 0x2592038c011000a) (w 0x177c2f786270386 0x1c429283071246 0xd542358469001e 0x4423b840908f6))) (q (q (w 0x119400e8005086a 0xec426f4011800a 0x11ec491817704ce 0x11a40078307086a) (w 0x1aea00ec00508d6 0x4c00e80718aa6 0xa4c04a8b62803b 0xc6419084d48137)) (q (w 0x3c21880f7075a 0x2a61e8846b08d2 0x3be07b828f0ea9 0x10d407788190d29) (w 0x142358469001e 0x3be00983d10022 0x154c21a88190d39 0x3c1e880ef071e))))) (q (q (q (q (w 0x4c002846b08d2 0x1d6401b40ef824e 0x4607780110d66 0x4e4080803b078d) (w 0x10142a983ad018e 0x3bc09a843508ee 0x740088285079a 0x142358469001e)) (q (w 0x8c00985570026 0x111c2898772800b 0x1ad43a489668023 0x1442280110d8e) (w 0x4600289c308fe 0x763b9806f0d4d 0x1892011c0e50ee5 0x259a01bc0e901e6))) (q (q (w 0x210a01dc52d062a 0x1d642f940e5905a 0x46008874f0eba 0x11ec1aa82cf0ad9) (w 0x1de03b86c681df 0x3d600287b10f81 0x11f42088a51066e 0xfdc22280050f62)) (q (w 0x3e600286c708fa 0x3ee0a282450e71 0x181c095803d006e 0x298c36387b10876) (w 0x23c0b780b50132 0xd9c1aa84730cc6 0x15ac00280f906a6 0x3d406380fa806f)))) (q (q (q (w 0x26453186c7000a 0x198c047816f016a 0xd4c1b38355080e 0x15ac01b847b08ee) (w 0xde00287730d0e 0x203417983370f81 0x266221847d0ad6 0x63c43640b594ca)) (q (w 0x4a40a240f591b6 0xfec35780f9848a 0x3ec047864481f7 0x57c07a80c704da) (w 0x42e48367088e 0x110c2b5897d0256 0x20e453280b508e6 0xa9c2eb40b5806e))) (q (q (w 0x88c2a185470a1a 0x236c510839d03e2 0x18dc17984771282 0x203423d83550bde) (w 0x4364a180fb8ad6 0x442928005016a 0xde01b8ae5006e 0x1de00287b100ed)) (q (w 0x36c1d784471521 0x2d44a180ee816b 0x1ac0328077016b 0x1406d856b027e) (w 0x3be0028afe80ef 0x78201bc03700ee 0xde01b8077800a 0x3e200ec0050039)))))) (q (q (q (q (q (w 0x190c1fd80c7011e 0x1bc07a86910cca 0x17bc2e6844704da 0x25f409580010872) (w 0x1a2207ac4430ad6 0x11cc07a40f9903a 0xdc00e809906ce 0x1400e810d1246)) (q (w 0x4601b80110a4a 0x1ec40118b6d0725 0x1ac032856b016a 0x140088aa5027e) (w 0x392008c0ef006e 0x443a786950baa 0x3543634011806e 0x211c0088923000a))) (q (q (w 0x248c01a86c6803b 0x226401ac011000a 0x110c2648a50806f 0x1324179409981f6) (w 0xb5205ac43906ba 0x262014c2d10052 0x260c01440999246 0x4a421a8439016a)) (q (w 0x26407e8a1101f6 0x7429289230022 0x199a00ec037006a 0xd400e826f165a) (w 0x22d200ec0770022 0x741368029800a 0xf7409484da803b 0x91c1228684806b)))) (q (q (q (w 0x1de02086bc806f 0x5ea04cc55d0e99 0x2d600480a50e16 0xdc4dd88dd12dd) (w 0xf9c342826b0e6a 0xa6206ac3af0ee2 0x1cd2054c6850152 0x2a406a826b05fa)) (q (w 0x1a9423886850d8a 0x7f411f40a98ee2 0xe0c04280af016a 0x2c050815d02f6) (w 0x7b451e80a28017 0x6b40d881e902a6 0xea41d3800b047e 0x1c3c21a813508e2))) (q (q (w 0x341de846b08d2 0x7bc5ab85c08017 0x1c7c36881570a2e 0x8fa042c00d0f5a) (w 0x21446c82eb00b2 0x1454297853109f6 0xe9c13385850b12 0xda400586c50ebe)) (q (w 0x1dc420c86a50152 0x101420b84090826 0xf1c1bc89bc8017 0x24e423580ff11b2) (w 0x25b421480fe80b3 0xda4005893900b2 0x10643dc87710d4a 0x207c368400b8826))))) (q (q (q (q (w 0x25cc48b81550e12 0x1cd202cc00d079a 0x1444260826b0176 0x1ee402c800b0d8a) (w 0x1a942098771080a 0x582005c1970832 0x1ed43d682670166 0x213c39a40598d8a)) (q (w 0xf1c40f88d9018e 0x245c06281550da2 0x341e6826f0f72 0x2161e689d50d8a) (w 0x105c204800b00b1 0xefc04688048017 0xaa4123823b0fc2 0x227202cc50b07b2))) (q (q (w 0x2c050c54f0826 0x1b143d680168017 0x1dc435280850ebe 0x104c20c84170142) (w 0x2aaa005c4050016 0x9fc189401782de 0x28600584b0810b 0x2cfa051c26d0f21)) (q (w 0x65c050c0a105da 0x2be22687708153 0x167433040b58142 0x1a1405684890ebe) (w 0x42409c40ad88ca 0x85c0c785c50b36 0x89411484f504fe 0x36c3af841515f2)))) (q (q (q (w 0xaf422a40c58d0a 0x2b43da840d018a 0x2a43dc84650d8a 0x2c3c78405016a) (w 0x9bc3dc40a98142 0x1982056c6c508ca 0x79c11940b58416 0x2b4246858f0f72)) (q (w 0x1e3c054817107ae 0x31605084050016 0x35609a803706bd 0x28400580ad0f1d) (w 0x2a0c0df89b2815b 0x9644c581e7095e 0x2d41eb81710916 0x1e3c05480ad018a))) (q (q (w 0x2b6202800b0142 0xdc09488f301a9 0x1b1405683fd026a 0x1e3c05483d702e2) (w 0x2ba005c00b0142 0x28400586a5083e 0xa7c15382da8017 0xf641548560806f)) (q (w 0x1ed4428875e8143 0x47a054c00b0f1e 0x45401f85a9017a 0x22f406d813f0f7a) (w 0x2be0058914815b 0x5dc303816d16e1 0x2f623b8b0d07ea 0x3a057c0af0f71))))))) (q (q (q (q (q (q (w 0x3161e987dd1666 0xe7a06ac00d0af9 0x3419d40e5801a 0x3600684ee81df) (w 0x2c226887b0ee1 0x2c3ec40f58d0a 0x3f63ec87b881f7 0x11f207fc0ed00f9)) (q (w 0x14d2084c3650016 0x11ac17a410d848a 0x244c2fa8734823f 0x1ed4106812781ea) (w 0x113455887708257 0x22c0c2412f8d4a 0x4c6268837b06ea 0x1f207ec00b01f9))) (q (q (w 0x50e0a6814901d2 0x18b43d9818b0379 0x1dc409386c5010e 0x3d43d6800b07a2) (w 0x26c2043c5250ebe 0x31c330812902de 0x9ac4568a470e6a 0x1d7c05480870d8a)) (q (w 0x1e3c09780f50016 0x198407283c6810f 0x4bc17e836881cb 0x1ed4106812781ea) (w 0x82c0724153810e 0x1ee413687350252 0x49c07a83db025e 0xdec3cd40e5810e)))) (q (q (q (w 0x55404880b482ab 0x1b4205ac0f507b6 0x2d4094811f0e3a 0x394362826b0e6a) (w 0xb241ed8153024e 0x1cd2043c0f5010e 0xfe4362826b01be 0x21e07a808707ae)) (q (w 0x1e6c25e83290ee1 0x2a43c78087089a 0x28ac59986d08153 0x276c13587350252) (w 0x1f643dc8465095e 0xf5c043800b0d8a 0x2d607a812f0152 0x2d4043864b01f9))) (q (q (w 0x2bc3c740a98152 0x193c2f8874a815f 0x13144a380af0fde 0xf6c27f82b70256) (w 0x21e07a80870152 0x19e4054c87b0ec9 0x2d62a78086815f 0x266a06fc54d010d)) (q (w 0x1d3a072c0870212 0x19cc005854f10f6 0x21a072c0e5010e 0x21ec3b740f5883a) (w 0x18c3c240fd8d06 0x39404380f50a9a 0x11942c6813281cb 0x47e215800e8213))))) (q (q (q (q (w 0x1e142a688510f31 0x49e043854d0016 0x2c09381091621 0x39404383dd0082) (w 0x396043854d0eaa 0x42613683810d0d 0x1534084895b0f21 0x1c92084c0870a9e)) (q (w 0x19bc39b8729015a 0x153c2cb80a1048e 0x3941d781091246 0x1dca056c00b010e) (w 0xbc2d687d910f6 0x394043800b015a 0x2d424e876e815b 0x2d60568683045a))) (q (q (w 0x1ccc12385970141 0x21c07280ad016a 0x28401780fc8143 0x286072800b015a) (w 0x153c0318a710151 0x21c050800b0b5a 0x28407d88a68143 0x153c1068910815b)) (q (w 0x834031878c816b 0x21c05080ad016a 0x76c02c8b5080c7 0x1e64106854d1622) (w 0x2c072806301be 0x30c3924059810e 0x28643f874e80c7 0x2f2056c87f1055)))) (q (q (q (w 0x248c35a88ad0192 0x21c2a780a110fe 0x1040cf40a18016 0x2842a780af0b16) (w 0x21c02c80f50016 0x1d9a050c0870b5a 0x2b403182471436 0x15842a6854f08e2)) (q (w 0x3d41ec84d70b16 0x18e04380590142 0x2a2050c58b1495 0x2842a7800b00c6) (w 0x19ec043805901ea 0x1e4a005c0870a9a 0x1812031c54d0082 0x22841f74035806a))) (q (q (w 0x22d2050c1290492 0xd4050861d04da 0x153412481da8143 0x2c01a80a11636) (w 0x2332005c08700b2 0x36c04c4035889e 0x2d244e8813e80b3 0x266005811c810f)) (q (w 0x2860d9845f0969 0x1e042b984870ee1 0x212054c6850016 0x10543a6822903ea) (w 0x2b621688ee810b 0x92057c245017d 0x2d616e802581da 0x264226884b0ee1)))))) (q (q (q (q (q (w 0x2d605a814a8133 0x91428d817508a9 0x2a43b883e10f6a 0x2f604c878f06d2) (w 0x2fe03e81210475 0x2a41b48245017a 0x30e090807c817b 0x37e0a282dd1505)) (q (w 0x3961b485270151 0x1d7c1c8805b0441 0x3943cd81010f02 0x91400580bd07f2) (w 0x1e6a02dc0a906d2 0x16c07286df01c2 0x16e0548369048a 0xda41f082450169))) (q (q (w 0x2d605480990f1e 0x1ee42c783f10b09 0x2d436f871504de 0x1e3c1b486c500b6) (w 0x91405f80a90132 0x37a05ac0a906d2 0x1e3c45786a502e2 0x2a41b482450132)) (q (w 0x2c3c080b50ee2 0x4040678180817b 0x1dc40548369017a 0x2c3c0875f016a) (w 0x2a41b48245017e 0x1ee422b82c6816b 0x1dc40e887c50366 0x1b7c092828b0072)))) (q (q (q (w 0x280c26686a501ca 0xe1404a82930636 0x91402d80b507d6 0x1e3c054800b06d2) (w 0x16e20680398132 0x274454804b0149 0x2760b381650b86 0x2a0a01cc20b0071)) (q (w 0x1b4404f809d0096 0xe4330838b0fbe 0xfe40548171020e 0x2643c7805b025e) (w 0x10bc1f889568073 0xe412a83f90b1e 0x2643c7805b025e 0xb2a025c54f0073))) (q (q (w 0x26a401c405b8016 0x29640780388133 0x16c01c88af1351 0x5d4047851a8153) (w 0x29605480a4811f 0x206046808103d1 0xe2054c2130231 0x26410280b59186)) (q (w 0x2f600586030596 0x16411285470da9 0x21ec205841b01b6 0x105201ac563006a) (w 0xd606d803509ca 0x16c01c860b0131 0x934463814280b3 0xe4441383ed02e2))))) (q (q (q (q (w 0x13e40a140bf8546 0x19bc1f68171049a 0x5cc107864081bf 0x1f441440e182e2) (w 0xfb40a1812100a2 0x91c070854d0cf6 0x26403180bf01be 0x29405e805b00b2)) (q (w 0x14601c86a10072 0xd6137803500ed 0x91c2b0858d0b45 0xfa444e80350bfa) (w 0xc6c2d640358552 0x9ac0c9407789da 0x5c412680530d8e 0xfa401a80770b5a))) (q (q (w 0x29401c805b00a2 0xe201ac0bd0096 0x83401a404b80c6 0x21201ac0391372) (w 0x154c3ce405181b6 0x16e23989ce80a7 0x2d2031c54d0071 0xe4402582a3117e)) (q (w 0x1de00582cb0132 0xa94031c0630cf5 0x2c02c80770c06 0x38a03ec0350072) (w 0xfb42c887d10682 0x12c05480b4810b 0x12e005807d0596 0x1f62b18a7903bd)))) (q (q (q (w 0x158202cc05900c5 0x10439682490986 0xfb402580350b22 0x1dc301803900b2) (w 0x9bc35340418016 0x2c301817105d2 0x12c3f2848c8097 0x26420f80410722)) (q (w 0xd42c884050596 0x180c01c805907da 0xe4588800b00ee 0x123423080848083) (w 0x2240b883ed0b22 0x1a74025c1710af2 0xb2c020854d115e 0xfb401a85910132))) (q (q (w 0x1dc301803900b2 0x2c6c35040418016 0x18c124861c80c7 0x1de02081e080c7) (w 0x2ac434887c30c1d 0xfbc124809904da 0xd405e859100ee 0xe203bc03900b2)) (q (w 0x12a03bc0770b46 0x7ea025c3ed0b22 0x1dc0258063121e 0xe440208059017a) (w 0xb2c01a80390132 0x1a04082400b8016 0x1ec444980358bba 0x208c0f8826d04ca)))))))) (q (q (q (q (q (q (q (w 0x9b434340399002 0x73201cc0390083 0x28c16485c70566 0xac201cc0410072) (w 0x259c22185ff061e 0x214457e8845022a 0xb242e3844b06ca 0x12e15586c68083)) (q (w 0x10602087b70f62 0x166153806505a9 0x1414428803b1089 0xb242e3826f0d86) (w 0x2c742fd818c8077 0x2a440ee89d1006e 0x21fc03a82ab139a 0x214442283f70762))) (q (q (w 0xec3db836500b2 0xe416480410b8e 0x20bc34340378af6 0x1dca01bc0370073) (w 0x1eda01dc00b003a 0xb242e3820d03e6 0xde01b855f006e 0x171c00282ab0d6d)) (q (w 0xdc03a800b0592 0xb82020c2c90b8e 0x5fc01b87a90aee 0xdc00280410efe) (w 0x1aa442840418016 0x18e3a2827b10de 0xdc00283f30042 0x10416480730ab6)))) (q (q (q (w 0x32418540778016 0x21bc586877d11ce 0x1dc3bf8085935a 0xdc00280410b8e) (w 0x181a020c00b0592 0x2cc08182f3010e 0x21442048b0d01a2 0x1d6c2a3890080ef)) (q (w 0x1dc22e85071382 0x2c3442288510812 0xd9402c82c90b8e 0x228c12d40598efe) (w 0x2dbc30385f70afe 0x1641518b0d16e6 0x841cd80050aee 0x10416485c7006e))) (q (q (w 0x18c3bf40418016 0x171c020808500e6 0xdc00283f30042 0x10600582c90ab6) (w 0x1043c6878900c1 0x19e402a86828083 0xde01b80410016 0xd2020c0d31521)) (q (w 0x21644498801129a 0x23ac32240358ac6 0xaac0208689085a 0x156c2c9820f0796) (w 0x28744cb40418016 0x63429485e30e32 0x15bc13487d90bf2 0x1562b18859022a))))) (q (q (q (q (w 0x10602087830736 0xe540c78ae10a95 0x1ac3e782170e82 0x36c09c813f00ca) (w 0xaac02a856310b2 0x32c3ce4035806a 0x10401a87a70ee6 0x293c4394035806e)) (q (w 0x1a7a020c3ad04f6 0x104216842b034a 0x1dca020c3cb145e 0x34c080804100aa) (w 0x21bc09e80c701b6 0x10601a803700e6 0x21bc06d8a870ec5 0xd649180350082))) (q (q (w 0x1063e382ad0451 0x12625180490949 0x9c454880db00a9 0xd401b84710096) (w 0x1dec15540359246 0x1435b800b000a 0x202a01ac0350016 0xb24015403780a6)) (q (w 0xd41d780370016 0x281412d402b8016 0x154c4fa869c806b 0x12e1078642806f) (w 0x248c2a982ab0d75 0x86005802b0042 0x11fa015c1370069 0xd60058021000a)))) (q (q (q (w 0x843d480670d85 0x8401a877f130e 0x210445585c08043 0x22ec15180dd15ba) (w 0xe60028038806b 0x2c01080558cee 0xc096867480b3 0x84005805900c3)) (q (w 0x17b40d486ce8043 0x22ec1e7856310b2 0x1e4400e878280b3 0x18e00580130ee6) (w 0x1ce39380050e6d 0x1de3d380050ef1 0x7ca042c53b1459 0x22624f80879246))) (q (q (w 0x1ad2028c56300a1 0x1494028826f110e 0xc54455829680a3 0x2663ec85630ade) (w 0xa5a028c0510041 0x1f6418a80a384d2 0x842928b750ade 0x29043c440a58ac6)) (q (w 0xec427140a989ce 0x248c1348099111a 0x158c2b787d9062a 0x1adc00286c68133) (w 0x1dd400287908167 0x14943bd8066816b 0x143d88066817b 0x2c29280b3017a)))))) (q (q (q (q (q (w 0x2c05280b2817b 0x8405e8923004e 0x2943634027814a 0x2f628884be814b) (w 0x144405e80bb0d5d 0x8435e84c1014a 0x3242f440a5804e 0x15443e980650762)) (q (w 0x294085885b154e 0x29601380210a4a 0x9c05289230035 0x2c22052c0210a4a) (w 0xa9c12d40bb8426 0x138c01685f90b4e 0x2f61e58924805b 0x2fe3bd80050f61))) (q (q (w 0x14405f80670165 0x14600580210a4a 0xd615184e90069 0x88c2a4802b11f9) (w 0x35c52c802d03e2 0x2c15184e90006 0x96a016c525006a 0x17342cd85f900ca)) (q (w 0x11454c40358b8a 0x151c2a484a711fa 0xa8c274818f044e 0x1ac56782d2808b) (w 0x236c02240658546 0x22ec4278065006a 0x2c52c80030546 0xe5c19c824e806b)))) (q (q (q (w 0xa8c47c88fd1196 0x35c015804594b2 0xa8c292802d006a 0x84028800b0006) (w 0x10cc179402d814a 0x167c500830915ba 0xd615184e910ba 0x11443780d70055)) (q (w 0x9c1518003006a 0x149400580a5005a 0x2c02a80218042 0x19dc01c800a804f) (w 0x984003805a8057 0xc15188f911fa 0x16c58240078016 0xa8c4568225005b))) (q (q (w 0x1eca01ac00b0006 0xa8c2658a7b005a 0xd405c800b0006 0x28941684039800e) (w 0x182022c35d082e 0x8600580270042 0x9e2c7858716a5 0xa5c4e386e90335)) (q (w 0x17ec151800b0006 0x9ac05940518bc6 0x1e74002877680ab 0x34046892080b7) (w 0x2ea006c955079a 0x213c41181f104ca 0x1d44002876080cb 0x1a9c002869880cf))))) (q (q (q (q (w 0x200416c813c80d7 0x6240f881d500be 0x156c116882304a2 0x343b9408d8016) (w 0x154c02d400d800a 0x1cc006831d014b 0x19c263887f011a 0x11c40108077017e)) (q (w 0x1dca006c0870016 0x1d459b408d8026 0x213c40082650192 0x1b0a065c3b11246) (w 0x1b1c357807501b2 0xf8c06586b30d7a 0x84043800d1246 0x1d623189de801b))) (q (q (w 0x2c740c484f100b6 0x32e005808d1616 0x32c0ee811705c1 0xec4032808700ce) (w 0x34010887f1246 0x2a40f940878016 0x105c55a40cb88e2 0x10f42cf847a81a3)) (q (w 0x15142df813c81b3 0x9744e886c1162a 0x35c20b840901a2 0x15c2068c0d90192) (w 0x248c06840c18182 0x1940ee88bb1252 0x32c49183b107c6 0x36010800d010e)))) (q (q (q (w 0x296a032c02f0d69 0x10c1dd8a5508a2 0xec45af85af00f2 0x2a9c0858803003e) (w 0x83c491885b04ce 0xed408782ae803f 0xbbc22483971296 0x36c1d180408087)) (q (w 0x17fc30a80430846 0x45442c89f509e6 0x248c2b187d915f6 0x10b447186ba8087) (w 0x1822043c68900f3 0x8a4278818900ea 0x23404380c7082a 0x7c359800b0006))) (q (q (w 0x1d40af803680eb 0x1ae40058003011a 0xa2201bc01f0086 0x12c34e809308c6) (w 0x20a021c0c700f2 0x1aca025c92311b6 0x12c35c80d30086 0xdc00181ab011a)) (q (w 0x28d200fc01f0016 0x2ac54288590a82 0x2ea01bc2131246 0x4ec06480370412) (w 0x444427826510a6 0x7e491801f0426 0x1f6420288e312b5 0xec459b4037818e))))))) (q (q (q (q (q (q (w 0x32406b892304ce 0x12e00f80988087 0x1b1c056873b0031 0x1a243a183df085a) (w 0x10c35980198d86 0xc04680c701a6 0x6c402b40758016 0x3c4149808103d2)) (q (w 0x1abc34484e10d86 0x6240a886b30032 0x1d44278aa70452 0x2c4918003011a) (w 0x6402186b88033 0x84006801f0096 0x7c02580190cba 0x1ada00cc00d0042))) (q (q (w 0x7e13786b300ca 0x10e06d80190042 0x23421688e300b5 0x84021806700d6) (w 0x36c06380190016 0x127c05a404381a6 0x64006800b0086 0x236c49180408087)) (q (w 0x47a00fc01f0746 0x6400f4041884a 0x3424f80430042 0x23bc29d8040801b) (w 0x294005401f8526 0x1dcc13986c68083 0x3405f80410026 0x3600580190086)))) (q (q (q (w 0x842b4802f111d 0x36c55088ac8033 0x22400c800d15ca 0xdc46d831e8033) (w 0x158c3ec856f062a 0x216424186ce8087 0x248c02180370ac6 0x10e24188e0806f)) (q (w 0x10c025c88d158d 0x158c3ec856f062a 0x2c001876b08e2 0x1d640214037806e) (w 0xc540254057806e 0x12e2b187d90ade 0xdc3ac847100ae 0x86010800d0032))) (q (q (w 0x12a01bc0a90085 0x8405480370196 0x2cc00cc00d0032 0x9cc3b940218016) (w 0x2c05f80410026 0x36c020808c806f 0x2c00c8021006e 0x6400d800c8033)) (q (w 0x36006820d1246 0x2c00680610056 0x49436982c2801b 0x180c3bf810d13d6) (w 0x28429c8453068e 0xcbc3a84019801a 0x3412281b308a6 0x206c1b882e48037))))) (q (q (q (q (w 0xae07588f48043 0x4c28f809b001d 0xac393826d0f06 0xb2404a83eb0042) (w 0x1de4260800d0016 0xae28880848043 0x3422980050a1d 0x1445b40378016)) (q (w 0x6bc03b40438016 0x9b405a404b8016 0x15e3c384530e52 0x1dc02184530019) (w 0x1ddc4ad800b0087 0x9b4013878280b7 0x1dfc00c80210e4e 0xdc010c05b0ef2))) (q (q (w 0x140258019116e 0x6602d800b0042 0x14741648ad1036d 0x28429c801b008e) (w 0x117c00682450366 0x14943bc85771166 0x1e0a00cc05b0032 0x16c00580190226)) (q (w 0x10c02580370033 0x180a00cc00b0032 0x2c00c800d00ae 0x6e067800c8033) (w 0x1cda010c26d0e56 0x1cca01bc01b1092 0xde0068037019e 0xad4007851f1169)))) (q (q (q (w 0xf8404a890d0136 0x2c0068003011a 0x10c01586c68087 0xdc1d784c104d6) (w 0xae00c84d90042 0x8401581cb006d 0x1162015c01909b2 0x2341f08245011e)) (q (w 0x76c005800d0006 0x6426c80210056 0x74a015c5530043 0x28429c8347157a) (w 0xde22f82450366 0x340a480ff0299 0x6cc19780368087 0x117c006838d048a))) (q (q (w 0x4c45240378016 0xc010802b006e 0x8600c83af0016 0xb9422b86e1058d) (w 0xe14149809b003e 0x88a00fc09507c2 0x189c0ef854304fa 0xec45798b5f0b92)) (q (w 0x23c32d86bd041e 0x21dc1f0879f048a 0x8400684d9075e 0x84513800b0032) (w 0x6c24d81410033 0x865af80328037 0x12b412281b303a5 0x6c263800d012a)))))) (q (q (q (q (q (w 0x132c112401b8392 0xae00681350446 0x9b400580131015 0x9b400580290036) (w 0x2bc42387248053 0x10fc00d8029001a 0x1dca019c49b0032 0x126c00c80131552)) (q (w 0xcc01bc00b0036 0x1ca019c037111e 0xebc0088a131132 0x6400d80290066) (w 0x46006800b0936 0x3428d80c30085 0x1d5c30086bc8037 0x66008879f0032))) (q (q (w 0xfc12d806901cd 0x302000c0b90002 0x401c802b005a 0xa8c0038045006a) (w 0x24b2000c00d026a 0x1f344a280d902c2 0x1acc22089c904ce 0x248c058839b0002)) (q (w 0x108402840018032 0x14dc13382610762 0x8744f3400785f2 0x1c417c853708a2) (w 0xcf42e886310b76 0x77a014c9230762 0x160c28180490a7e 0x1d745af858f0c4e)))) (q (q (q (w 0x1acc133820f040e 0x1d84122808f0ca2 0xf8449180290e46 0x640008603001a) (w 0x72425640018392 0x1f0406380d48033 0x69c2028417156e 0xfea014c00d07ca)) (q (w 0x11ec1ac835b0042 0xec44918029087a 0x6c04a80b10a12 0x6e006824507ca) (w 0x7e1cd801f1631 0x154c00f84590f31 0x180c1f28245011e 0x6400880010036))) (q (q (w 0x64438041001a 0x4400080150ff9 0xc57240198016 0x6600c80010016) (w 0x64000801511e9 0x1ca000c00b0022 0xebc276801180aa 0x17d40058001002b)) (q (w 0xf1a000c001001a 0x3a4079801981de 0x449188e08037 0x5600a800a803f) (w 0x100455b8ac101dd 0x863fb846f07fe 0x2c0028971004a 0x3409489e3078e))))) (q (q (q (q (w 0x7e063801e8053 0x1438383ff169a 0x26f401e80090016 0x343fb812913c6) (w 0x64441240098052 0x3e2015c001001a 0xffc5a6802b04de 0x245a280250e0e)) (q (w 0x1fdc00580050052 0x54006812913c6 0xa641280008013 0x9bc35a806f07f5) (w 0x22c0a38029014e 0x11bc2008ac102b2 0x1409a889f13c6 0x2c116800d0252))) (q (q (w 0xa600a800912e2 0x1a2200dc01b0019 0x6c13786b500de 0x5400681290052) (w 0x74572401b8012 0x2c004801b003b 0x1740334009893e 0x41e389e30042)) (q (w 0x2cc491800d0252 0x2c0028791075e 0xec00b8b388037 0x3409480010036) (w 0x5e00580050f22 0x343fb84351031 0x6e00580050f22 0x6c3b98023155d)))) (q (q (q (w 0x1e441d7801700d6 0xea00bc00b000a 0x3dc07480f30032 0x143c8800d0252) (w 0x238200cc0170016 0x340008025007a 0x29b200dc0c71246 0x6400d87730046)) (q (w 0x143c88017018e 0x2600a80090016 0xf441ed801d00c5 0x2c00483af001a) (w 0xebc1378062802b 0x3400483d107b6 0x71a004c0150d72 0x156c006826d0416))) (q (q (w 0x7a4008800b0002 0x6fc0a489c50246 0x2c1d780010ab6 0x240b8815f07ae) (w 0x27404b4011801a 0x278c05e8a6b112e 0x154c2168889009a 0xf5c0a38001005e)) (q (w 0x156200ac00d02e2 0x156c00685930262 0x124c27f80010016 0x2cf4027842f02b2) (w 0x1409a80c500fe 0xf5c0a38b33045a 0x4a400a800b02e2 0x5e0048011001a))))))))) (q (q (q (q (q (w 0x1acc35a805900f9 0x29e42d2862704de 0x6600088bb1246 0xb4c56387190bdd) (w 0x2bec3ec8315073a 0x9bc35986b50f16 0x400c805f1246 0x4a40a38015002e)) (q (w 0x44006817107ae 0x27c04e40158012 0x28ac0ac85ab066a 0x98c0c889b100f6) (w 0x4d400b820b0cc6 0x8b400580050002 0x4409481471666 0x34004817107ae))) (q (q (w 0xf400f4009802a 0x2407480f303d2 0x82c0004009801a 0x2ac403886b48023) (w 0x56004826f0d12 0x1455880a50ee5 0x5400583af00d6 0x15400540058012)) (q (w 0x132c0e088528013 0x4d442782230162 0x4109811b001a 0x12b41cd826d0012) (w 0x2c13680548013 0xc44448890802b 0xba44e2814f03d2 0x208c0be80b7019a)))) (q (q (q (w 0x9ac427832704ca 0x1430183e10002 0x248c0df8015001a 0x2400580010ab6) (w 0x9b41c64009895a 0x2c00480131016 0xdcc2074009800a 0x1454340158516)) (q (w 0x4c447880a802f 0x5e002800b002e 0x196200cc20d0001 0x6e000820b0aa6) (w 0x48409280150c3d 0x1d541f28091028e 0x340b780f70012 0x5411886ba802b))) (q (q (w 0x248c00286030aa6 0x224400d8001002e 0xa74247800e802b 0x12e400ec58f0af2) (w 0x1e640b8801b0716 0x541f085530d3a 0x2c400ac019001a 0x28a00dc0050c06)) (q (w 0x2bec3ec84210406 0x1d0c3ab401f8002 0x1184281800f0902 0x16142c180c70382) (w 0x150c11282230fda 0x169422b862703be 0x163c03882670406 0x6c00f80531246))))) (q (q (q (w 0x1e62007c001002a 0x4106800f0aa6 0x5400f8052801f 0x1914003865a803f) (w 0x5c0088923001e 0xe2c00e4021802a 0x8200ec3e102ea 0x7c00e8659004e)) (q (w 0x3c16480050022 0x15d2002c00d0036 0x5ac2108163062e 0x25942ee806d0e42) (w 0x8b400382670406 0x54491800f0012 0x1436180170002 0x4c57f40018032))) (q (q (w 0x2c00b80030002 0x21c2001c5570003 0x42aa40058002 0x1e72003c95b0003) (w 0x400380030026 0x280010f36 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h33 h44 h50 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1171 85),(R u101 Z2317 101),Z3651⟩,⟨Z177,(R (R Z1735 u33 33) u50 50),Z2469,Z3935⟩,⟨Z512,(R u101 Z1898 101),(R Z2804 u126 126),Z4030⟩,⟨(R u21 (R u1 Z847 1) 21),Z2052,(R (R Z3258 u123 123) u125 125),Z4130⟩⟩,⟨⟨(R u1 Z38 1),Z1296,(R u62 Z2349 62),Z3769⟩,⟨Z291,Z1772,Z2613,Z3956⟩,⟨Z541,(R u101 Z1937 101),Z2856,Z4052⟩,⟨Z945,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321,Z4149⟩⟩,⟨⟨(R u1 Z91 1),Z1422,Z2389,Z3895⟩,⟨(R u65 Z434 65),Z1811,Z2677,(R Z3976 u79 79)⟩,⟨Z593,(R u101 Z1986 101),(R u57 Z2924 57),(R Z4088 u50 50)⟩,⟨(R u24 Z990 24),(R (R Z2217 u105 105) u123 123),Z3428,(R u24 Z990 24)⟩⟩,⟨⟨Z146,Z1543,Z2411,Z3915⟩,⟨Z478,Z1867,Z2698,Z4007⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z2025,(R Z3103 u123 123),Z4113⟩,⟨(R u85 Z1061 85),Z2262,Z3524,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u24 Z1197 24) 32),(R u62 Z2332 62),Z3668⟩,⟨Z181,Z1752,Z2482,(R Z3940 u79 79)⟩,⟨Z517,(R u37 Z1906 37),Z2814,Z4037⟩,⟨Z883,Z2056,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4135⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2362,Z3811⟩,⟨(R u24 Z372 24),Z1782,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3962 u79 79)⟩,⟨Z548,Z1957,(R u24 Z2863 24),Z4056⟩,⟨(R Z959 u23 23),(R u122 Z2159 122),Z3326,Z4154⟩⟩,⟨⟨(R u1 Z104 1),Z1430,Z2394,Z3900⟩,⟨Z462,Z1818,Z2681,Z3982⟩,⟨Z614,(R u101 Z1997 101),(R u57 Z2928 57),Z4096⟩,⟨Z1023,(R (R Z2222 u105 105) u123 123),Z3491,Z1023⟩⟩,⟨⟨Z155,(R u32 (R u31 Z1557 31) 32),Z2420,Z3921⟩,⟨Z486,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z4016⟩,⟨(R u31 Z736 31),Z2030,(R u57 Z3117 57),Z4117⟩,⟨(R u85 Z1069 85),Z2266,Z3547,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u24 (R Z1205 u23 23) 24),Z2340,Z3694⟩,⟨Z185,Z1756,Z2486,Z3945⟩,⟨Z522,(R u37 Z1911 37),Z2837,Z4041⟩,⟨(R Z908 u50 50),(R u57 Z2067 57),Z3307,Z4140⟩⟩,⟨⟨(R u65 Z65 65),Z1355,Z2373,Z3820⟩,⟨(R Z403 u88 88),(R Z1791 u33 33),Z2639,(R Z3968 u79 79)⟩,⟨(R Z560 u79 79),(R u37 Z1961 37),Z2893,Z4060⟩,⟨Z970,Z2181,Z3352,Z4160⟩⟩,⟨⟨(R u65 Z118 65),(R Z1443 u96 96),Z2400,Z3906⟩,⟨Z469,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2685,Z3992⟩,⟨(R Z642 u5 5),Z2009,(R u122 (R u121 Z2976 121) 122),Z4104⟩,⟨Z1039,Z2253,Z3500,Z1039⟩⟩,⟨⟨Z159,(R u31 Z1569 31),Z2435,Z3927⟩,⟨Z492,(R u37 Z1885 37),Z2753,Z4022⟩,⟨Z816,Z2042,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z4121⟩,⟨(R u24 (R u21 Z1077 21) 24),Z2270,Z3610,(R u24 (R u21 Z1077 21) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),(R u62 Z2345 62),Z3755⟩,⟨Z284,Z1763,(R Z2590 u113 113),Z3951⟩,⟨Z531,(R u101 Z1932 101),Z2849,Z4045⟩,⟨Z925,(R u57 Z2080 57),(R (R Z3316 u96 96) u126 126),(R Z4144 u50 50)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2385,Z3825⟩,⟨(R u1 Z408 1),Z1800,(R Z2645 u123 123),(R Z3972 u79 79)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u37 Z1972 37),(R Z2909 u88 88),Z4080⟩,⟨Z982,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420,Z4166⟩⟩,⟨⟨(R u65 Z128 65),(R u31 (R u21 Z1462 21) 31),Z2404,(R Z3910 u50 50)⟩,⟨Z474,Z1850,Z2691,Z4000⟩,⟨(R (R Z665 u69 69) u79 79),Z2019,(R (R u122 Z2998 122) u126 126),Z4108⟩,⟨(R u21 Z1048 21),Z2257,Z3517,(R u21 Z1048 21)⟩⟩,⟨⟨Z164,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3931⟩,⟨Z499,(R u101 Z1891 101),Z2791,(R Z4026 u50 50)⟩,⟨(R (R Z827 u79 79) u96 96),Z2048,(R u31 Z3227 31),Z4126⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3639,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 (R u24 Z1193 24) 32),(R (R Z2325 u105 105) u125 125),Z3661⟩,⟨Z178,(R (R Z1737 u33 33) u50 50),Z2471,Z3936⟩,⟨Z513,(R u101 Z1901 101),Z2806,Z4031⟩,⟨(R u21 (R u1 Z849 1) 21),Z2053,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4132⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2351,Z3773⟩,⟨Z293,Z1773,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3957⟩,⟨Z542,(R u101 Z1938 101),Z2858,Z4053⟩,⟨Z946,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322,Z4150⟩⟩,⟨⟨(R u1 Z92 1),Z1423,Z2390,Z3896⟩,⟨(R u65 Z443 65),Z1813,Z2678,(R Z3977 u79 79)⟩,⟨Z611,(R u101 Z1987 101),(R u57 Z2925 57),Z4090⟩,⟨(R u24 Z995 24),(R Z2218 u105 105),Z3447,(R u24 Z995 24)⟩⟩,⟨⟨Z149,(R (R Z1548 u96 96) u126 126),Z2413,Z3917⟩,⟨Z479,Z1868,Z2700,Z4008⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z2026,(R u62 (R u57 Z3106 57) 62),Z4114⟩,⟨(R u85 Z1064 85),Z2263,Z3525,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u24 Z1199 24) 32),(R u62 Z2335 62),Z3670⟩,⟨Z182,Z1753,Z2483,Z3942⟩,⟨Z519,(R u37 Z1907 37),Z2823,Z4038⟩,⟨Z894,Z2057,Z3295,Z4136⟩⟩,⟨⟨(R u1 Z45 1),(R Z1335 u89 89),Z2366,Z3813⟩,⟨(R Z400 u88 88),Z1784,Z2626,(R Z3963 u79 79)⟩,⟨Z554,Z1958,(R u24 Z2875 24),(R Z4057 u50 50)⟩,⟨(R Z962 u23 23),(R u122 Z2160 122),Z3327,Z4155⟩⟩,⟨⟨(R u65 Z115 65),Z1434,Z2395,Z3901⟩,⟨Z463,Z1822,Z2682,Z3983⟩,⟨Z615,(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4098⟩,⟨Z1025,Z2250,Z3493,Z1025⟩⟩,⟨⟨Z156,(R u32 (R u31 Z1559 31) 32),Z2425,Z3922⟩,⟨Z488,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨(R u31 Z740 31),Z2031,(R u57 Z3118 57),Z4118⟩,⟨(R u85 Z1073 85),Z2267,Z3551,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),(R u62 Z2341 62),Z3742⟩,⟨Z186,Z1760,Z2487,Z3948⟩,⟨Z525,(R u37 Z1912 37),Z2838,(R Z4042 u50 50)⟩,⟨Z920,(R u57 Z2070 57),(R (R Z3312 u96 96) u126 126),(R Z4141 u50 50)⟩⟩,⟨⟨(R u65 Z66 65),(R u31 Z1358 31),(R Z2379 u126 126),Z3821⟩,⟨(R Z404 u88 88),Z1796,(R (R Z2641 u113 113) u123 123),(R Z3969 u79 79)⟩,⟨(R Z564 u79 79),(R u37 Z1969 37),Z2906,Z4061⟩,⟨Z971,Z2188,Z3353,Z4161⟩⟩,⟨⟨(R u65 Z125 65),(R Z1446 u96 96),Z2401,Z3907⟩,⟨Z471,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2686,Z3994⟩,⟨Z650,Z2011,(R u122 (R u121 Z2980 121) 122),Z4105⟩,⟨(R Z1040 u88 88),Z2254,Z3501,(R Z1040 u88 88)⟩⟩,⟨⟨Z161,(R u31 Z1572 31),Z2437,Z3928⟩,⟨Z496,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u62 Z2767 62),Z4023⟩,⟨Z818,Z2044,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z4123⟩,⟨(R u24 (R u21 Z1080 21) 24),Z2274,Z3613,(R u24 (R u21 Z1080 21) 24)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),(R u62 Z2346 62),Z3756⟩,⟨Z286,Z1765,Z2594,Z3952⟩,⟨Z532,(R u101 Z1933 101),Z2850,Z4046⟩,⟨Z930,Z2117,Z3317,(R Z4145 u50 50)⟩⟩,⟨⟨Z87,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2386,Z3854⟩,⟨(R u1 Z420 1),Z1801,(R (R Z2646 u113 113) u123 123),(R (R Z3973 u50 50) u79 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1974 37),(R Z2910 u88 88),Z4082⟩,⟨Z983,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424,Z983⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2406,Z3911⟩,⟨Z475,Z1861,Z2692,(R Z4001 u50 50)⟩,⟨(R (R Z668 u69 69) u79 79),Z2020,Z3052,Z4109⟩,⟨(R u21 Z1057 21),Z2258,Z3519,(R u21 Z1057 21)⟩⟩,⟨⟨Z172,Z1712,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3932 u50 50)⟩,⟨Z500,(R u101 Z1894 101),Z2795,Z4027⟩,⟨(R (R Z828 u79 79) u96 96),Z2049,(R u31 Z3231 31),Z4127⟩,⟨(R u85 Z1112 85),(R u37 Z2287 37),Z3641,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u24 Z1194 24),Z2329,Z3663⟩,⟨Z179,Z1749,Z2475,Z3937⟩,⟨Z515,(R u101 (R Z1904 u69 69) 101),Z2811,Z4033⟩,⟨(R u85 (R u65 Z862 65) 85),Z2054,(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4133 u50 50)⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2356,Z3774⟩,⟨(R (R Z352 u69 69) u79 79),Z1774,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3958⟩,⟨Z546,(R u101 Z1940 101),Z2859,Z4054⟩,⟨Z956,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323,Z4151⟩⟩,⟨⟨(R u1 Z102 1),Z1428,Z2391,(R Z3897 u79 79)⟩,⟨(R (R Z455 u89 89) u105 105),Z1814,Z2679,(R Z3978 u79 79)⟩,⟨Z612,(R u101 Z1995 101),(R u57 Z2926 57),Z4093⟩,⟨(R u24 Z1001 24),(R (R Z2219 u105 105) u123 123),Z3488,(R u24 Z1001 24)⟩⟩,⟨⟨Z150,(R u32 (R u31 Z1554 31) 32),Z2414,Z3918⟩,⟨Z480,Z1869,(R u37 (R u21 Z2710 21) 37),Z4010⟩,⟨Z719,Z2028,(R u62 (R u57 Z3111 57) 62),Z4115⟩,⟨(R u85 Z1066 85),Z2264,Z3545,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 (R u24 Z1200 24) 32),Z2336,Z3689⟩,⟨Z183,Z1754,Z2484,Z3943⟩,⟨Z520,(R u37 Z1908 37),(R Z2829 u23 23),Z4039⟩,⟨Z897,Z2060,Z3296,Z4137⟩⟩,⟨⟨(R u65 Z62 65),Z1341,Z2368,Z3816⟩,⟨Z401,Z1785,Z2627,(R Z3964 u79 79)⟩,⟨Z558,(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩,⟨Z967,(R Z2165 u105 105),Z3328,Z4156⟩⟩,⟨⟨(R u65 Z116 65),Z1440,Z2398,Z3902⟩,⟨Z465,Z1825,Z2683,Z3984⟩,⟨Z616,(R u101 Z1999 101),(R u122 (R u121 Z2974 121) 122),Z4102⟩,⟨(R Z1036 u88 88),Z2251,Z3495,(R Z1036 u88 88)⟩⟩,⟨⟨Z157,(R u32 (R u31 Z1560 31) 32),(R Z2430 u79 79),Z3923⟩,⟨Z489,(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨(R u31 Z743 31),Z2034,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4119⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2268,Z3559,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2342,Z3747⟩,⟨Z187,Z1761,(R (R Z2511 u33 33) u50 50),Z3949⟩,⟨Z528,(R u37 Z1913 37),Z2840,Z4043⟩,⟨Z923,(R u57 Z2074 57),(R (R Z3313 u96 96) u126 126),(R Z4142 u50 50)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3823⟩,⟨(R Z405 u88 88),Z1797,(R (R Z2642 u113 113) u123 123),(R Z3970 u79 79)⟩,⟨Z565,(R u37 Z1970 37),(R Z2907 u88 88),Z4062⟩,⟨Z972,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412,Z4162⟩⟩,⟨⟨(R u65 Z126 65),(R u31 (R u21 Z1458 21) 31),Z2402,Z3908⟩,⟨Z472,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3996⟩,⟨Z651,Z2016,(R u122 (R u121 Z2981 121) 122),(R Z4106 u50 50)⟩,⟨(R Z1041 u88 88),Z2255,Z3505,(R Z1041 u88 88)⟩⟩,⟨⟨Z162,(R u31 (R Z1579 u23 23) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3929⟩,⟨Z497,(R u101 Z1889 101),(R u62 Z2768 62),Z4024⟩,⟨Z821,Z2045,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z4124⟩,⟨(R u21 Z1083 21),Z2275,Z3632,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨Z35,Z1256,Z2347,Z3757⟩,⟨Z287,Z1770,Z2606,(R Z3953 u50 50)⟩,⟨Z533,(R u101 Z1934 101),Z2851,Z4047⟩,⟨Z936,Z2135,Z3318,(R Z4147 u50 50)⟩⟩,⟨⟨Z88,(R (R Z1391 u89 89) u123 123),Z2387,Z3866⟩,⟨(R u1 Z421 1),Z1808,Z2674,(R Z3974 u79 79)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1983 u167 167),(R Z2911 u88 88),Z4084⟩,⟨Z988,Z2203,Z3425,Z988⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2408,Z3913⟩,⟨Z476,Z1865,Z2693,(R Z4002 u50 50)⟩,⟨(R (R Z670 u69 69) u79 79),Z2022,(R u122 Z3090 122),Z4110⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u23 23),Z2259,Z3521,(R (R u21 (R Z1059 u5 5) 21) u23 23)⟩⟩,⟨⟨Z175,Z1723,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3933⟩,⟨Z502,(R u101 Z1895 101),(R Z2801 u126 126),Z4028⟩,⟨(R u21 (R u1 Z836 1) 21),Z2050,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4128⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),Z3645,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 (R u24 Z1196 24) 32),Z2330,Z3665⟩,⟨Z180,Z1750,Z2480,Z3939⟩,⟨Z516,Z1905,Z2812,Z4034⟩,⟨(R u85 (R u65 Z868 65) 85),Z2055,(R (R Z3261 u95 95) u125 125),Z4134⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3810⟩,⟨Z353,Z1775,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3960⟩,⟨Z547,(R u101 Z1941 101),Z2862,Z4055⟩,⟨(R Z957 u23 23),(R u122 Z2157 122),Z3325,Z4153⟩⟩,⟨⟨(R u1 Z103 1),Z1429,Z2392,Z3899⟩,⟨Z459,Z1817,Z2680,(R Z3980 u79 79)⟩,⟨Z613,(R u101 Z1996 101),(R u57 Z2927 57),Z4094⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2220 u105 105) u123 123),Z3489,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z151,(R u32 (R u31 Z1556 31) 32),Z2416,(R Z3919 u79 79)⟩,⟨Z481,Z1870,(R u37 (R u21 Z2716 21) 37),Z4012⟩,⟨Z723,Z2029,(R u62 (R u57 Z3112 57) 62),(R Z4116 u50 50)⟩,⟨(R u85 Z1068 85),Z2265,Z3546,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u24 Z1202 24) 32),(R u62 Z2339 62),Z3690⟩,⟨Z184,Z1755,Z2485,Z3944⟩,⟨Z521,(R u37 Z1910 37),(R Z2830 u23 23),Z4040⟩,⟨(R Z906 u50 50),Z2061,Z3298,Z4138⟩⟩,⟨⟨(R u65 Z63 65),(R u31 Z1353 31),Z2370,Z3817⟩,⟨(R Z402 u88 88),(R Z1788 u33 33),Z2630,(R Z3965 u79 79)⟩,⟨(R Z559 u79 79),(R u37 Z1960 37),Z2887,Z4059⟩,⟨Z969,Z2170,Z3351,Z4157⟩⟩,⟨⟨(R u65 Z117 65),(R Z1442 u96 96),Z2399,Z3905⟩,⟨Z466,Z1831,Z2684,Z3986⟩,⟨Z617,(R u101 Z2000 101),(R u122 (R u121 Z2975 121) 122),Z4103⟩,⟨(R Z1038 u88 88),Z2252,Z3496,(R Z1038 u88 88)⟩⟩,⟨⟨Z158,(R u32 (R u31 Z1563 31) 32),(R Z2432 u79 79),Z3924⟩,⟨Z491,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z814,Z2035,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z4120⟩,⟨Z1076,Z2269,Z3560,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),(R u62 Z2343 62),Z3752⟩,⟨Z190,Z1762,Z2586,Z3950⟩,⟨Z530,(R u37 Z1915 37),Z2841,Z4044⟩,⟨Z924,(R u57 Z2076 57),(R (R Z3314 u96 96) u126 126),(R Z4143 u50 50)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1388 u89 89) u95 95),Z2383,Z3824⟩,⟨Z406,Z1799,(R (R Z2644 u113 113) u123 123),(R Z3971 u79 79)⟩,⟨Z567,(R u37 Z1971 37),(R Z2908 u88 88),Z4064⟩,⟨Z980,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417,Z4164⟩⟩,⟨⟨(R u65 Z127 65),(R u31 (R u21 Z1461 21) 31),Z2403,Z3909⟩,⟨Z473,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2690,Z3998⟩,⟨Z654,Z2017,(R u122 (R u121 Z2982 121) 122),Z4107⟩,⟨(R u21 Z1046 21),Z2256,Z3506,(R u21 Z1046 21)⟩⟩,⟨⟨Z163,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3930⟩,⟨Z498,(R u101 Z1890 101),(R Z2776 u50 50),Z4025⟩,⟨(R (R Z824 u79 79) u96 96),Z2046,Z3211,(R Z4125 u50 50)⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3635,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R u62 Z2348 62),Z3765⟩,⟨Z288,Z1771,Z2610,Z3954⟩,⟨Z538,(R u101 Z1936 101),Z2855,Z4049⟩,⟨Z944,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319,Z4148⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2388,Z3868⟩,⟨(R Z429 u137 137),Z1809,Z2676,(R Z3975 u79 79)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u101 Z1985 101),(R u57 Z2923 57),Z4086⟩,⟨Z989,Z2214,Z3427,Z989⟩⟩,⟨⟨Z141,Z1532,Z2409,Z3914⟩,⟨Z477,Z1866,Z2695,Z4004⟩,⟨Z671,Z2023,(R u122 Z3091 122),Z4111⟩,⟨(R u85 Z1060 85),Z2260,Z3522,(R u85 Z1060 85)⟩⟩,⟨⟨Z176,Z1727,Z2467,Z3934⟩,⟨Z503,(R u101 Z1896 101),(R Z2803 u126 126),Z4029⟩,⟨(R u21 (R u1 Z842 1) 21),Z2051,Z3245,Z4129⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3649,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
