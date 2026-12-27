import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 50583239688212) (lf 8389615707)) (node (lf 13892968591) (lf 1499191) (lf 68725718556749) (lf 3178761)) (node (lf 12550643867) (lf 17114325167) (lf 9445746397716005191888) (lf 3277151)) (node (lf 125906229436549) (lf 7315529805) (lf 15638241449) (lf 138552693194836))) (node (node (lf 11074084997) (lf 16040452239) (lf 423386199232135190) (lf 8389607516)) (node (lf 3025491222364862709779) (lf 828762948696850582) (lf 123709890863261) (lf 3178785)) (node (lf 8117414155484147122316) (lf 15369674949) (lf 59930162274341) (lf 3187075)) (node (lf 127005338443943) (lf 5436465223) (lf 130307430383788) (lf 138553901154406))) (node (node (lf 11208302727) (lf 97318457409704) (lf 136904298930389) (lf 69827176546366)) (node (lf 46732801122309) (lf 16845873339) (lf 12913288357932669026382) (lf 3244331)) (node (lf 999903581619568782) (lf 15503909063) (lf 495453140528414790) (lf 2031736)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 131407076245678) (lf 101716168335525))) (node (node (lf 11342585993) (lf 837769598330101906) (lf 14967070875) (lf 141304224751841)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 17114587351) (lf 3293511)) (node (lf 55528894308389) (lf 972891882010476680) (lf 8121032807) (lf 139649252048936)) (node (lf 3288703013) (lf 6107603027) (lf 2056419) (lf 3288703013)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 990910679573217428) (lf 13946306041455445753914)) (node (lf 2951695233922430500872) (lf 34088551858214) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 51129505521685) (lf 507952) (lf 9445746397715736690848) (lf 3309923)) (node (lf 30239724216359) (lf 7315628109) (lf 8389501029) (lf 136353804124246))) (node (node (lf 11074183301) (lf 26941189333009) (lf 999917878962176198) (lf 141304224653501)) (node (lf 14161191059) (lf 136901614297269) (lf 139103053717661) (lf 3195173)) (node (lf 14966595735) (lf 117111747289221) (lf 486445941139210276) (lf 100065222246416)) (node (lf 100617059360903) (lf 7449731143) (lf 7449927759) (lf 139654889193596))) (node (node (lf 13355901063) (lf 3959857203) (lf 1794139) (lf 141304358887647)) (node (lf 117108525670547) (lf 12550824091) (lf 15101321435) (lf 3309875)) (node (lf 2214830097) (lf 118211393151111) (lf 128108608413863) (lf 100066027552796)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 7315529777) (lf 8560118009301034123428))) (node (node (lf 95118293082253) (lf 29140413874196) (lf 1810525) (lf 141304157634784)) (node (lf 12282159251) (lf 4228309039) (lf 53332690051153) (lf 3244363)) (node (lf 10773132750418941878276) (lf 1044953874766004360) (lf 7047258153) (lf 138550545711156)) (node (lf 11879686309) (lf 14430150867) (lf 1859763) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 1761367) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 123709890977949) (lf 3211543)) (node (lf 103914386186381) (lf 393248) (lf 194620404039779) (lf 3342697)) (node (lf 56627600613383) (lf 15906513101) (lf 8389500973) (lf 126458870415456))) (node (node (lf 1105927) (lf 3288703017) (lf 999917328870719638) (lf 1153060609606779068)) (node (lf 7748434236364146507923) (lf 136351858475188) (lf 1826911) (lf 3326245)) (node (lf 14966546583) (lf 56630687948871) (lf 1062977070778040484) (lf 1376296)) (node (lf 819750800968704134) (lf 14966989007) (lf 69826438291535) (lf 819750800968704134))) (node (node (lf 1188959098322862084) (lf 3959840787) (lf 8255168603) (lf 1153061709118554334)) (node (lf 117110136348821) (lf 139100906021045) (lf 140202833862863) (lf 3178821)) (node (lf 10805813393) (lf 14027382981) (lf 1071984270166999206) (lf 126454307012636)) (node (lf 8560118009301034107016) (lf 14027448465) (lf 59380607877168) (lf 8560118009301034107016))) (node (node (lf 918828891648401540) (lf 103916265447589) (lf 68725718605909) (lf 3219847)) (node (lf 14429642887) (lf 69823216672815) (lf 53332622934096) (lf 3211601)) (node (lf 95119098552453) (lf 181425459019852) (lf 136904835916005) (lf 123157516910646)) (node (lf 12684992677) (lf 14430134419) (lf 141303956054201) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 51682885648454) (lf 2072701)) (node (lf 1543675923) (lf 100617327796375) (lf 123709890928845) (lf 3326231)) (node (lf 6936696433977169445004) (lf 1459212463857246212) (lf 57731139264549) (lf 3285391)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 139104127590605) (lf 136354743648356))) (node (node (lf 2617434119) (lf 3288670225) (lf 15101272279) (lf 69827243663455)) (node (lf 46732801122323) (lf 4228341787) (lf 69825498701911) (lf 3309863)) (node (lf 14966841495) (lf 1468229558850871302) (lf 1892455) (lf 1753174)) (node (lf 468400752277372964) (lf 16040714439) (lf 140203773452463) (lf 468400752277372964))) (node (node (lf 11342520455) (lf 12148170899) (lf 14832853203) (lf 1148555359906676926)) (node (lf 954862087519248530) (lf 139100905971869) (lf 14967070935) (lf 3162439)) (node (lf 1351717) (lf 15637995657) (lf 1908841) (lf 100066832859176)) (node (lf 1532077) (lf 123709085556881) (lf 811091) (lf 1532077))) (node (node (lf 11745239183) (lf 846777897163571348) (lf 53332555767837) (lf 3293443)) (node (lf 1270046982634954770) (lf 17114325179) (lf 141302345490653) (lf 3277149)) (node (lf 125905424130181) (lf 14631420108) (lf 136904835915945) (lf 139650191573046)) (node (lf 15906218125) (lf 51132995510293) (lf 136904768684216) (lf 15906218125))))) (node (node (node (node (lf 155653) (lf 7449485359) (lf 121510599237843) (lf 8389615675)) (node (lf 927837190414786694) (lf 34638307680279) (lf 51132995575837) (lf 3293449)) (node (lf 14698127515) (lf 1144019321196298414) (lf 8302034753247350751392) (lf 3318163)) (node (lf 810742502202318980) (lf 6241755205) (lf 16712016041) (lf 139652204838996))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 119311441748119) (lf 8389492828)) (node (lf 10134659219) (lf 855785096552431766) (lf 139103322218653) (lf 3244321)) (node (lf 8117414157133615890572) (lf 14295801989) (lf 486445941139456068) (lf 3219847)) (node (lf 100616656707719) (lf 6376005711) (lf 138554371571884) (lf 139653412798566))) (node (node (lf 13355786375) (lf 97318457409680) (lf 16711885013) (lf 69827176415294)) (node (lf 10182836931262867980292) (lf 12819325107) (lf 12913288357382577635406) (lf 3260715)) (node (lf 999903581619536014) (lf 14430036103) (lf 495453140528414758) (lf 2064508)) (node (lf 101716168335497) (lf 1712209) (lf 139654017433774) (lf 101716168335497))) (node (node (lf 86321394720901) (lf 1482805) (lf 14698569883) (lf 141304291885304)) (node (lf 47832446984199) (lf 1564735) (lf 17114587343) (lf 3342663)) (node (lf 55528088969221) (lf 1044949476048404616) (lf 7047274537) (lf 100067638165556)) (node (lf 7315267629) (lf 5704933395) (lf 2056403) (lf 7315267629)))) (node (node (node (lf 1204357) (lf 4228243471) (lf 972894631594852500) (lf 17114833147)) (node (lf 97316511015049) (lf 34088551858198) (lf 105181121517887267174711324) (lf 3277077)) (node (lf 414348759850500108) (lf 507936) (lf 9445746396616225063072) (lf 3342691)) (node (lf 56628003282983) (lf 6241755149) (lf 7315693645) (lf 138552827412566))) (node (node (lf 13221666949) (lf 401455) (lf 999917878962176150) (lf 141304224522429)) (node (lf 14161207443) (lf 136901614297257) (lf 139103053652125) (lf 3227941)) (node (lf 14966841505) (lf 125908377182341) (lf 130307766132933) (lf 116557896908816)) (node (lf 127005875364007) (lf 7449862223) (lf 7449927727) (lf 127005875364007))) (node (node (lf 13356032135) (lf 3557187603) (lf 6376104027) (lf 141304358887615)) (node (lf 117110136283283) (lf 16845856923) (lf 123710025162959) (lf 3277119)) (node (lf 6509830173) (lf 127007486173319) (lf 127008828350631) (lf 116558702215196)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 60480388137040) (lf 8560081976655523119240))) (node (node (lf 112710479126669) (lf 3557064724) (lf 53332555817045) (lf 3162371)) (node (lf 14429642899) (lf 8523341879) (lf 53332690051105) (lf 3260747)) (node (lf 10773348923201055662084) (lf 647245) (lf 66527500738601) (lf 139650057355316)) (node (lf 12685025453) (lf 14698586323) (lf 1728691) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 52232641470535) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 105015777091751) (lf 139103053766869) (lf 3227927)) (node (lf 121506572230797) (lf 1613893) (lf 15504023779) (lf 3178861)) (node (lf 56628540203047) (lf 14832738501) (lf 68726792429645) (lf 136354475212896))) (node (node (lf 1543577607) (lf 401453) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 1220629) (lf 136351858475176) (lf 53332690034775) (lf 3162407)) (node (lf 12819062927) (lf 56630151012359) (lf 1044961022799544484) (lf 1474612)) (node (lf 1035923583082487942) (lf 16040730831) (lf 69826438291503) (lf 1035923583082487942))) (node (node (lf 1188972292462395396) (lf 11289668611578937106450) (lf 6376087579) (lf 1153061709118554302)) (node (lf 117110136283269) (lf 139100906021021) (lf 15101321423) (lf 3227973)) (node (lf 15100813469) (lf 14564253893) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 385069) (lf 123709085573265) (lf 1007715) (lf 385069))) (node (node (lf 918828892453707908) (lf 103916265447573) (lf 51133398294557) (lf 3227907)) (node (lf 14429905047) (lf 11732696719070832541742) (lf 53332622934048) (lf 3244369)) (node (lf 125905692598437) (lf 1695949) (lf 15638257893) (lf 125356540198966)) (node (lf 11611185293) (lf 14698569875) (lf 140754200363224) (lf 11611185293)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 51682885648406) (lf 68727732019293)) (node (lf 3422724115) (lf 105015642742935) (lf 139103322218709) (lf 3244315)) (node (lf 8117288054694580748428) (lf 1459221259950268420) (lf 59930162520133) (lf 3309935)) (node (lf 10847144912193109417990) (lf 15906480269) (lf 139104127590573) (lf 138553766936676))) (node (node (lf 4764917767) (lf 401425) (lf 136904298930391) (lf 69827243532351)) (node (lf 29139004465157) (lf 8254906427) (lf 69825498701903) (lf 3326247)) (node (lf 855771900466610318) (lf 14430101703) (lf 61029808365639) (lf 1835104)) (node (lf 468396903785332744) (lf 13893165199) (lf 131407143362735) (lf 468396903785332744))) (node (node (lf 92918464454789) (lf 12550856883) (lf 16846135515) (lf 141304359002361)) (node (lf 954862087049461892) (lf 139100905906333) (lf 17114587355) (lf 3211591)) (node (lf 29140078370853) (lf 14564237449) (lf 7047274597) (lf 125355600674856)) (node (lf 1532079) (lf 15101206673) (lf 811059) (lf 1532079))) (node (node (lf 13892722831) (lf 828761849185206420) (lf 68725987057741) (lf 3318163)) (node (lf 1270064576834273307) (lf 12819292335) (lf 141302345474209) (lf 3342685)) (node (lf 99517413499013) (lf 1679437) (lf 15638257833) (lf 125358553464916)) (node (lf 8707709976289488437388) (lf 50583239802948) (lf 1153058409375531192) (lf 8707709976289488437388))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 121510599237829) (lf 8523833435)) (node (lf 26940249612297) (lf 30239992635415) (lf 68725718556701) (lf 3326217)) (node (lf 102814874558611) (lf 4228259873) (lf 9445746397716005191840) (lf 3342687)) (node (lf 1026915284316102788) (lf 7315497029) (lf 1117020816129425576) (lf 123159664394326))) (node (node (lf 11074117765) (lf 1450033) (lf 122610110881991) (lf 141304224768189)) (node (lf 10403094675) (lf 855784546461073558) (lf 139103053717709) (lf 3326241)) (node (lf 10805797015) (lf 15369543813) (lf 486445941139456036) (lf 3309947)) (node (lf 127005875314855) (lf 7449747535) (lf 1957999) (lf 138555109113976))) (node (node (lf 11208351879) (lf 1466419) (lf 16711950553) (lf 69826371108926)) (node (lf 10182981046450943836164) (lf 12819325083) (lf 123710025195735) (lf 3309867)) (node (lf 999903581216882830) (lf 15503777927) (lf 468430992672604198) (lf 2080894)) (node (lf 101716168319113) (lf 6510223439) (lf 7449976881) (lf 101716168319113))) (node (node (lf 95117487743109) (lf 3557179428) (lf 16846119067) (lf 141304291885280)) (node (lf 1252030384766599174) (lf 4228341815) (lf 9371954918371161194702) (lf 3162443)) (node (lf 55528894341157) (lf 1044953874094915720) (lf 66527500754985) (lf 123157382692916)) (node (lf 3020201997) (lf 6107619411) (lf 2056371) (lf 3020201997)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 990909030104334484) (lf 16980599003)) (node (lf 6493974569610265067656) (lf 30239925518358) (lf 123709890978005) (lf 3293461)) (node (lf 103914386186389) (lf 4161142816) (lf 1859683) (lf 3211625)) (node (lf 30239321546759) (lf 14027432133) (lf 7315693613) (lf 139652339056726))) (node (node (lf 13221798021) (lf 3288703017) (lf 972895731106496662) (lf 1153060609606910172)) (node (lf 12013756563) (lf 136901614280873) (lf 8265136760400524181660) (lf 3260709)) (node (lf 10403111055) (lf 1026937276964839556) (lf 130307497435301) (lf 117657408552976)) (node (lf 127005338427527) (lf 6375989263) (lf 8523735119) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 8255152219) (lf 140204578824383)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 140202833862871) (lf 3326271)) (node (lf 6509830161) (lf 127008023044231) (lf 131407143297191) (lf 117658213859356)) (node (lf 8560118005452542083208) (lf 12396644407632502292496) (lf 60480388137008) (lf 8560118005452542083208))) (node (node (lf 95118293049477) (lf 101716973740197) (lf 68725987057755) (lf 3187075)) (node (lf 118209782145171) (lf 8523341871) (lf 53332689952801) (lf 3293515)) (node (lf 10773348927599370608644) (lf 745549) (lf 8121032745) (lf 116560447045686)) (node (lf 11879686285) (lf 14295916691) (lf 137454121795762) (lf 11879686285)))) (node (node (node (lf 2483101701) (lf 11879702671) (lf 47834326425623) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 105015777091735) (lf 121510733455517) (lf 3277079)) (node (lf 121508719730843) (lf 55531042086981) (lf 15436906723) (lf 3244397)) (node (lf 56628540137479) (lf 15906480325) (lf 68726792429613) (lf 139653010145376))) (node (node (lf 2617319431) (lf 3288670225) (lf 14564384981) (lf 1153060608667254972)) (node (lf 29139004465171) (lf 136351858458792) (lf 69825498701915) (lf 3211559)) (node (lf 14966841499) (lf 56630687883271) (lf 1062975421309026468) (lf 1490998)) (node (lf 1384489) (lf 14027448463) (lf 13503584176538181550126) (lf 1384489))) (node (node (lf 92918464454791) (lf 12282405043) (lf 4501428942933745877018) (lf 1153061709118423230)) (node (lf 810733704834072708) (lf 103915996946589) (lf 17114603743) (lf 3293509)) (node (lf 15100813457) (lf 13356277897) (lf 1071984270166769830) (lf 138548935098396)) (node (lf 163831125229612) (lf 15101206733) (lf 1007699) (lf 163831125229612))) (node (node (lf 9731956871) (lf 101716973625493) (lf 53332555767885) (lf 3252619)) (node (lf 118209782145159) (lf 12819325111) (lf 53332622835744) (lf 3178845)) (node (lf 99517145063557) (lf 1794253) (lf 128108608659625) (lf 126456051843126)) (node (lf 15906218149) (lf 981902380739747986) (lf 140754200363192) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 47834259308566) (lf 68727664902236)) (node (lf 5570207763) (lf 855785096552530086) (lf 123709890928797) (lf 3277083)) (node (lf 8117414157133615939732) (lf 14295867589) (lf 59930162520101) (lf 3342703)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 130307497500845) (lf 139653278580836))) (node (node (lf 4765048839) (lf 97318524493969) (lf 16711885015) (lf 69826438225983)) (node (lf 46731190509573) (lf 12819341499) (lf 69825364451415) (lf 3162411)) (node (lf 999887088542466190) (lf 15503843527) (lf 56631493189671) (lf 1867876)) (node (lf 468400752277372936) (lf 16040845519) (lf 140203773255855) (lf 468400752277372936))) (node (node (lf 9731907717) (lf 12282388627) (lf 14832853147) (lf 141304359002337)) (node (lf 954862087519248516) (lf 851282596235411612) (lf 140202699579599) (lf 3227975)) (node (lf 55528357437477) (lf 14564335753) (lf 66527500755045) (lf 126455112319016)) (node (lf 12483674284) (lf 1728595) (lf 679987) (lf 12483674284))) (node (node (lf 11745222791) (lf 846776247694688404) (lf 53332555702301) (lf 3326211)) (node (lf 1270064576834265106) (lf 140200551833775) (lf 141302345441489) (lf 3211615)) (node (lf 125906229502117) (lf 5436448837) (lf 16712016101) (lf 126458065109076)) (node (lf 1433647) (lf 50583239802900) (lf 2056315) (lf 1433647))))) (node (node (node (node (lf 141838207991812) (lf 3154436111) (lf 990910679573217476) (lf 8523833403)) (node (lf 44532435656713) (lf 34638307581975) (lf 68725718491165) (lf 3178773)) (node (lf 1286173) (lf 4161142816) (lf 9445746397716005126304) (lf 3228003)) (node (lf 1368103) (lf 5167947789) (lf 1941613) (lf 126458199326806))) (node (node (lf 13221601413) (lf 3288719401) (lf 119311441649815) (lf 141304224653533)) (node (lf 12013707411) (lf 101717107974313) (lf 121510330736797) (lf 3178789)) (node (lf 12819112087) (lf 125908377247941) (lf 468429893160960036) (lf 1179664)) (node (lf 127004935774343) (lf 6375989319) (lf 8523735143) (lf 139654620758136))) (node (node (lf 11208417415) (lf 3691421747) (lf 1117015867454570708) (lf 141304358985967)) (node (lf 99516339626131) (lf 16845889723) (lf 140202833862875) (lf 3326251)) (node (lf 1318945) (lf 127008023109831) (lf 495453140528185382) (lf 92369446043676)) (node (lf 6789194545579406164104) (lf 6510223437) (lf 7449747505) (lf 6789194545579406164104))) (node (node (lf 112709673787525) (lf 3557179412) (lf 9224371956933029675162) (lf 141304291852512)) (node (lf 1252047976952643590) (lf 8523341883) (lf 1843297) (lf 3195211)) (node (lf 55528894275589) (lf 1044953874766020744) (lf 8121032805) (lf 136351522422836)) (node (lf 7315234853) (lf 5839151123) (lf 1859795) (lf 7315234853)))) (node (node (node (lf 9798992004) (lf 4058562945784431820814) (lf 990910679573102740) (lf 16980598971)) (node (lf 7674566190327676371080) (lf 34088551759894) (lf 139103322218715) (lf 3326229)) (node (lf 121506572230805) (lf 4161142816) (lf 6913040483) (lf 3228009)) (node (lf 56628540153895) (lf 14832771277) (lf 8389501005) (lf 125359358771296))) (node (node (lf 7231862348606289805445) (lf 26941055115281) (lf 999917878962077846) (lf 1153060609606910140)) (node (lf 14161240211) (lf 101717040857256) (lf 9298167940976811278492) (lf 3309861)) (node (lf 12819062935) (lf 1630279) (lf 1062977070778040516) (lf 1277980)) (node (lf 127005875298439) (lf 14027448519) (lf 8523735087) (lf 127005875298439))) (node (node (lf 1122313) (lf 3691405331) (lf 6376087635) (lf 140203773386943)) (node (lf 117108525670533) (lf 103916399665309) (lf 15101321431) (lf 3350935)) (node (lf 1297089471455658000) (lf 1035945575865442438) (lf 1071984270166999238) (lf 125354795368476)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 60480119504944) (lf 8560118009301034123400))) (node (node (lf 112711552966797) (lf 99517816152213) (lf 53332555816989) (lf 3195139)) (node (lf 12282159239) (lf 69823216705591) (lf 53332555735073) (lf 3342667)) (node (lf 99517413531813) (lf 745551) (lf 13282196222757368004648) (lf 117659958689846)) (node (lf 15906250925) (lf 14698602707) (lf 2039929) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 52232641372183) (lf 1144052860663316666)) (node (lf 1204243) (lf 101717107859607) (lf 139103053766813) (lf 3293463)) (node (lf 103914654638229) (lf 55531042021381) (lf 1876069) (lf 3309933)) (node (lf 10846928735012546469894) (lf 13758931085) (lf 13429788191944442740780) (lf 126459138850916))) (node (node (lf 4764803079) (lf 401449) (lf 136903762043093) (lf 2089087)) (node (lf 46731190509587) (lf 4228341811) (lf 53332690001999) (lf 3227943)) (node (lf 12819030159) (lf 1468220762757849094) (lf 1062977070777794724) (lf 1736788)) (node (lf 26940786663461) (lf 14966972615) (lf 140203773452495) (lf 26940786663461))) (node (node (lf 9731907719) (lf 12550840499) (lf 14967087323) (lf 1153061708313116862)) (node (lf 954848892909928580) (lf 139100905971885) (lf 140202699612375) (lf 3342661)) (node (lf 123705863938193) (lf 14564253833) (lf 1071983720075411622) (lf 139648446742556)) (node (lf 1433773) (lf 14027432081) (lf 1007667) (lf 1433773))) (node (node (lf 113809185431687) (lf 846777897163571364) (lf 68725987057749) (lf 3260675)) (node (lf 963870385950048390) (lf 140200551866551) (lf 53332488618016) (lf 3244381)) (node (lf 125906229469349) (lf 1794255) (lf 16712016103) (lf 138550679928886)) (node (lf 15906349229) (lf 1744981) (lf 140754200232120) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 51682885550102) (lf 8389607532)) (node (lf 3422740499) (lf 855785096552530070) (lf 139103322218701) (lf 3326235)) (node (lf 8117414157133615939724) (lf 15369609413) (lf 55531981545509) (lf 3252619)) (node (lf 96218610196615) (lf 1695823) (lf 139104127393965) (lf 136354877866086))) (node (node (lf 10134560903) (lf 97318390276241) (lf 15101272277) (lf 69827176546398)) (node (lf 46732801187861) (lf 12685107355) (lf 69825364418639) (lf 3195179)) (node (lf 999903581619568790) (lf 13893165191) (lf 61029808136231) (lf 1884262)) (node (lf 468400752277356552) (lf 16040714383) (lf 139654017630414) (lf 468400752277356552))) (node (node (lf 11342520453) (lf 12550824083) (lf 16846151899) (lf 141304358969569)) (node (lf 1237015) (lf 1135011022429913260) (lf 14967038159) (lf 3260743)) (node (lf 29139809902597) (lf 1044953874766020804) (lf 57731273498665) (lf 138549740404776)) (node (lf 1417261) (lf 5839167571) (lf 67076786634802) (lf 1417261))) (node (node (lf 13892706439) (lf 846777897163456660) (lf 68725987057693) (lf 3350935)) (node (lf 10537361555) (lf 17114325175) (lf 141302345441441) (lf 3244383)) (node (lf 125905692565637) (lf 6241787981) (lf 136904835899561) (lf 136353669906516)) (node (lf 3288719399) (lf 46734747664404) (lf 8523849851) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eae19884b70831 0x3340bd82d504fd 0x1ebe12a829e8f5b 0x1ec6066817504fd) (w 0x106a3d9c5ff0c85 0x7cc08c47b587be 0x17541fd47b783e2 0x175432147b98c3a)) (q (w 0x1ef62bd83628f77 0x10a23dfc39700e1 0x176c14647c189ba 0x62414447c38a8a) (w 0x1b040b581d505e2 0x19cc33686750d4e 0xde23e2c0070cd6 0x17a42a847c788ae))) (q (q (w 0x1f2e2d386408f93 0x106a3e6c5e30ca1 0x32400747cf8bba 0x101c204802b0fa3) (w 0x18b42f184088fa7 0x1f5e123828a8fab 0xff23ecc60b0c59 0x31c08c47db87be)) (q (w 0xcec21747dd81fe 0xc8c20547df8996 0x1f623f1c0d30fc3 0x143c2a047e58cb6) (w 0x1d0422187368fcf 0x1fae222873a8fd3 0x160c2fd47ed8e82 0x1fc639186e68fdf)))) (q (q (q (w 0x18c23f9c60b0c61 0x1fd632e860b05ae 0x173a3fbc65b0be5 0xd0c02647f98ac2) (w 0x1ff617f82a28ff7 0x1d023ffc2ff053d 0x1cf2400c73d0afa 0xd042a948038b02)) (q (w 0x201e1a0842c900b 0x18fa404c4cf0855 0xc74203480b8baa 0x203e305862e901b) (w 0x10ba408c2550ffd 0x205627088138686 0x1fca40bc2eb0c85 0x1a4407248198cba))) (q (q (w 0x20760b781dc9037 0x81e10582070511 0x9a2105c31d081d 0x161c319481f848e) (w 0x160c2fc482188d2 0x19ee33d86969047 0xdc436287030dd9 0x68c150469783aa)) (q (w 0x209e12c8278904b 0xa7a414c0cb001d 0x19fc363482b85c6 0x176c29346c783aa) (w 0x20be16c8630905b 0x1022349c71f0d25 0x129c1bc48318952 0xe341b34833892a))))) (q (q (q (q (w 0x19fc34c483586ca 0x20de0f481dc8d33 0x1cf241cc3430859 0xb6413c483b8ace) (w 0x20fe0ce82a2907b 0x1cf217bc2f703b9 0x17ac20648418b12 0x210e0bb832104fa)) (q (w 0x1d0a422c65b0be9 0xab42fa484788ee 0x212e2f5842c9093 0x10ba426c3df07fd) (w 0x1814321484f899e 0x214e2f582a090a3 0xde242ac60d08cd 0x17741ff4857892e))) (q (q (w 0x1b1636281d490b3 0x216e2bd81a7039d 0xde242ec4a3105d 0x20f242fc4570726) (w 0x20cc3e9483d84aa 0x218606988288fa7 0x1882431c16104d5 0x8413e486588fe)) (q (w 0x12941c782e106d2 0xde4007831d081e 0x219e2f583eb07da 0x96422dc45b0bd9) (w 0xc8c18e800f06f2 0x2184433840b0812 0xc74067840e90cf 0xfb41bc800f094e)))) (q (q (q (w 0x82a434c7d307d6 0xfac1bc886b894e 0x21be11b831090db 0x1882438c1470621) (w 0x217c204487388d2 0x178c32c485f8816 0x21de2ff862090eb 0x21e639982a90e69)) (q (w 0x1cf243dc2eb0511 0x21f62c385890a62 0x168a43fc16104c9 0x11842724881872a) (w 0x13960a1813b076e 0x8ec441c14d0621 0x221e1908532910b 0x22260ac81610e7a))) (q (q (w 0x221c445c8630e79 0x129420780b30052 0x2cc135488d863a 0x2214393488f8816) (w 0xc741b483d71123 0x1f4c068886c9127 0x6c40eb81db10ce 0xa040da82ae8fa7)) (q (w 0x1cc40e1889290cf 0x1cf2433c44310ce 0x84443886d90fe 0x1d12449c4431126) (w 0x175c31048958cb2 0x1d0c23f8893112f 0x1cd41558731111a 0x110c2fc873310ce)))))) (q (q (q (q (q (w 0xab415487d2911b 0x223a3e9c4430bf2 0x2224446800f07da 0x219c39a82ab0e62) (w 0x110c2fc804b063a 0x177413348678e66 0x183443287429113 0xb8c144488d8bfa)) (q (w 0x21dc3a2888f8cb2 0x102423484930e86 0x17b4122844310be 0x21ec44a485f87d6) (w 0xc8c161840708ae 0x217c053800f04c2 0x17b412282910e6a 0x219c1bc83eb111a))) (q (q (w 0x17e4434872f0fa6 0x12c0c3833d0886 0x115e2a5854d0a92 0xaba3e9c2930289) (w 0x182c328485f8522 0x21a638f867290cf 0x2102446c0070d82 0x7d42d148418a5e)) (q (w 0x742449c52f0a66 0x22562d181ef03ea 0x6e244cc2d703b9 0xb4444c489b82c2) (w 0x1c43486e89133 0x161c30f486986e2 0x227e00e81ba913b 0x1c33786711035)))) (q (q (q (w 0x206e40e827a8ce3 0x992450c32b1125 0x1c7c37448a3848e 0x229e2e98524914b) (w 0x1062454c25504f5 0x125c23348ab8972 0x166429748ad8206 0x22c62cc8530915f)) (q (w 0x22ce12f860f0bd9 0xa2245ac5db0511 0xb6c0ee48b7848e 0x12ac42b48b985a6) (w 0x22ee0b0852690af 0x50c09e82c50605 0x19f633f867c858b 0x220233fc2590161))) (q (q (w 0x14c40e8853303de 0x148a45ec2ad02ee 0x77245fc3fb0bb2 0x9ec13c82f503e2) (w 0x3a460c2550f5e 0x17b2461c0cd018e 0x161c42048c584b6 0x231e1ef84189083)) (q (w 0x18442f6826d10bd 0x3c1bc81c107e6 0xd4c016831f0bf2 0x21f42c488410e7a) (w 0x1d0c33284770c46 0x152c2a4804b09ce 0x210622b8737067a 0x20f242fc0c7104d))))) (q (q (q (q (w 0x15a444d487d818e 0x232e12d81dc9193 0x1d12466c0cd1079 0xf7c420865b1156) (w 0x115c39b83410e72 0xd0439c4841865e 0x23462ff861c919f 0x17b2469c2eb116d)) (q (w 0x2fc1fe48d58c1a 0x167c0ee48d788f2 0xf7c19788aa91b3 0x1d1446784570e6e) (w 0x236e2ea8620919f 0x162431148dd88ee 0x14cc470c73d11bf 0x11dc2a581c106a6))) (q (q (w 0x17d42f984570e6e 0x1ce22a5c8410a92 0x195c25884250832 0xcbc157829311c7) (w 0x86447148e584c6 0x238e025832f0362 0x238c14088e510f1 0x1cdc46788dd0a96)) (q (w 0x17d42f9854d08ae 0x1cca2a5c8410a92 0x231c39c48dd855a 0x17cc32884250962) (w 0x1d0a463c32f0c16 0x210446788c70a96 0x15342a484570e6e 0x152e21b85f288af)))) (q (q (q (w 0x772420c4430be5 0x164430f48c78c26 0x238e26c842a919f 0x1872472c3cb09e9) (w 0xf0c27b48e78b12 0x19d4339800691d3 0x19d62ee83fc8ce7 0xa32475c101027d)) (q (w 0xe1430e48ed8bae 0x6ac465829e91df 0x23ce12a827691e3 0x75247ac1a103b9) (w 0x5f4479488d911a 0x23e615488a891ef 0x1872360c6c103a9 0x148a47dc3fd0baa))) (q (q (w 0x1ba41b848fd8ba6 0xb5416781dc8dd3 0x1794160881a91ff 0x240646d83fa9037) (w 0x119a481c4b10cb1 0x184426d89058206 0x242611b88c8920f 0x9e2485c02904f1)) (q (w 0x2b4130490d83e2 0x98615488f2815b 0x1eba487c1010599 0x166c29849118552) (w 0x24562eb86429227 0x19ac003491790f6 0x2ac2f6466b8cda 0x246623c84f28cdb))))))) (q (q (q (q (q (q (w 0x196248dc0df083d 0x17f4481491d85fe 0x247e30586529207 0xa32490c2e3051d) (w 0x110c2fc4923848e 0x249e1958532924b 0x99a494c0690121 0x9742f6492b912e)) (q (w 0x3fc058492d87da 0xfb412e892f8192 0x24ce17c86589263 0x235a49ac1030239) (w 0x2fc133493787be 0x24ee052813c9273 0x17b249ec3e90855 0x1bf2165c2cb0592))) (q (q (w 0x130e26183710fe2 0x24ca15fc2bf05bd 0x86c04142df8c26 0x24ce06f841c8fe3) (w 0x106249fc2350621 0x7c417049418baa 0x25162ff88169287 0x1fac2f949478972)) (q (w 0x17ca2a4c54908ae 0xaa42fa4949888a 0x253626785029297 0xda24a7c313081d) (w 0x197c39d49518042 0x115c2a4874512a7 0x25561f885ec8a93 0x255e13485db0a49)))) (q (q (q (w 0x10744acc5d90a81 0x17940f4827692b7 0x5024aec1ef0c5e 0x1e404940818102) (w 0x25862d3863e92bf 0x17da4b1c48507f9 0x144c2a949658882 0x1a409149678ae2)) (q (w 0x25ae265842892d3 0x242e12a890b04c1 0x25b61f784c50851 0x25be07683f10859) (w 0x150a4b8c4d50ca9 0x15f42fc49738a1e 0xa824bbc44512eb 0x170a4bcc0490096))) (q (q (w 0x16cc34b497b8772 0x17642a2497d8b62 0x2606289855092ff 0x11144c1c5770bf1) (w 0xa7c10c81b2930b 0x25ca4c3c5eb10a6 0x174c2a049898b4e 0x127c1ea850a9317)) (q (w 0x263e2c4861e931b 0x26462d2832f0aad 0x17e24c9c469081d 0xaf44a149958ae2) (w 0x88a4a1c27b04f2 0x6ac14e499780f2 0x25fe4bf841c9333 0x472219c4331279))))) (q (q (q (q (w 0x11c0d8493d8202 0x20da4cdc2190536 0x10c2a948378426 0x267e2f48276933b) (w 0x1a4d0c5e904f5 0x1334217467d8cfa 0x26960d782a09347 0x50a4d3c3db0125)) (q (w 0xbf417b49a980f2 0x26ae242862085ef 0x9ea4d6c1db05c1 0x87414e49af8302) (w 0x182c17e86531363 0x1ebc10c82a09367 0x183c0ee89b584aa 0x26e61ef8962936f))) (q (q (w 0x9ea4ddc34506cd 0xb8c151490d921a 0x26fe32289bd830e 0x19624e0c5a70b99) (w 0xbdc3d749c38b4a 0x271e2878544938b 0x1c9a460c9b51181 0x1ec1e042398472)) (q (w 0x9544d988988783 0x104022808c9367 0x272e05485ec9393 0x344e6c00901ad) (w 0x2746023829c939f 0x258a4e9c49b0811 0x17fc32049d5817e 0xdc445286d293af)))) (q (q (q (w 0x16242c788a58636 0x77417c865493b3 0x7cc0c249db918e 0x9c3df41f3804a) (w 0x1fc602287f08f7f 0x2b23efc4390fbd 0x3c440a40ad8592 0x205602c885a8593)) (q (w 0x208a42dc2a91215 0xb5c4ae490b8556 0x26262ad898892bb 0x1a33cc679000d) (w 0x19dc003466f8cde 0x19de35e81d4800f 0x75235ec6bf03a9 0x1b2412941d58d86))) (q (q (w 0x1afe372837084a7 0xdc2361c6e706e1 0x1bb41b846c98dd6 0xdc637783708dcb) (w 0x1442373c7070a21 0x1c2428846eb8e16 0x182639286088a23 0x1b62359c7210d65)) (q (w 0x1c8433b46d98e42 0x1afe39086be8cef 0x19ba354c7230d51 0x1c8c35e466f8e46) (w 0x1b0e39186c28d7b 0x1aaa344c71f0d11 0x1c7c35b46ab8e3e 0x1b4e38f86d28d6f)))))) (q (q (q (q (q (w 0x1c3a36ec71f0db9 0x1c7c37346ed8e3e 0x1ab638c86ac8dcf 0x1a36fc7190dbd) (w 0x1c640ea40078e32 0x1b2638c86c883ab 0x1a32341c7030d05 0x1c0c36a468d8e06)) (q (w 0x1b8638186e08dab 0x1b9233cc7030cf1 0x1b3c36646e58e06 0x1ac636786b08d9b) (w 0x1aea34fc6cf0d3d 0x1b3c34246bb8d9e 0x1a3e367868e8d0b 0xa8a352c6cf0d49))) (q (q (w 0x15fc45e46cf91e2 0x1c0e0b089568ddf 0x179c31185870a69 0x1c1e207840b08d2) (w 0x1c260b0882d04c9 0xfb4385c323001d 0x126c204840f0e1f 0x92c124888c8e33)) (q (w 0x1c7e135826702be 0x9ec48680210309 0x1c8e0d285528e43 0x25ca392c9430539) (w 0x18c2416c5a7137e 0x23c62d088bd83ee 0x103c4abc3950bc6 0x26fe24d87d50812)))) (q (q (q (w 0x184c48682e104f1 0x91c13346138bca 0x5dc12c827a93bb 0x278617b829e93bf) (w 0x9544f1c17504f5 0x214c0d1800e93cb 0x23c6478862c93cf 0x1f643058407072a)) (q (w 0xc4c20649e98936 0x263c2eb887e93d7 0x3d44e482a093db 0x155c2d2864093df) (w 0x9da4f8c5e10bfa 0x1b4418c49f38052 0x14942e9861c93eb 0xf8c1f0886893ef))) (q (q (w 0x27ee0fa85a093f3 0x22324fec85904cd 0x19524ffc18b0322 0x16942e64a018c16) (w 0x169c0c785429407 0x12d44284a058a1e 0xf141e3837090a3 0x16842f28632940f)) (q (w 0x7cc034806b04fa 0x178c21641f38246 0x282e0c789729413 0x208627b88210ba1) (w 0x22b2506c257121d 0x22b630684d907de 0x9641f880eb0161 0x165a507c0c701fe))))) (q (q (q (q (w 0xa2a38bc6e50e2e 0x15a43cc4a11849e 0x11ac1fd47998ada 0x285625a84f29427) (w 0x66c0dc4a1788d6 0xe642d04a198a3e 0x28762d285ce9437 0x285250fc51b0bbd)) (q (w 0x7a40c24a1588de 0x1ce1cb80729443 0x3441cbc4350811 0x289627084289447) (w 0xd82513c18f0a89 0x3442044a29867e 0xe643184a2b8952 0x28be19d87c0945b))) (q (q (w 0x1022518c4a51019 0x13641bc4a3381a6 0x150251bc4df146b 0x28ee2878a398b4e) (w 0xa3251ec5d70511 0x17404a4a3f831a 0x161c2e54a4180c6 0x1d4034808c9487)) (q (w 0x291e1e384f6948b 0x1d42524c3ab0b95 0x169c2e547518682 0x204e07888129497) (w 0x20e2526c5ff131d 0x180c310483981e2 0x3ac078800e949f 0x288e1f48a2294a3)))) (q (q (q (w 0x294e10082030c81 0x9fc13e82550565 0x7fc51e8a5294ab 0xd042144a3d8402) (w 0xfa421a842a94af 0x265e17d899694b3 0x226252dc2ff1401 0x176c2a24a5d843a)) (q (w 0x8040ff828e94bf 0x164c18a88be94c3 0x299601d854494c7 0x299e10181ff12e5) (w 0x27e2534c50f0a49 0x27e61fe8401062a 0x29ae1d383ab0a81 0x148a532c03914c9))) (q (q (w 0xe242944a6d8a1e 0x17943184a6f8706 0x181c3214a7184fa 0x148a53ac2e714e7) (w 0xd042a74a778712 0x29ee2878a6494f3 0x18fa53ec5870c59 0x29fe25d84f5074a)) (q (w 0x147630d851d0bbd 0x3a47ec8fd0c3d 0x143c2ef4a81805a 0x2a1600c81ba9507) (w 0x1952543c1e30c45 0x10d44034a898cd2 0xb8c3214a8b87d2 0x2a3e07982a4951b)))))))) (q (q (q (q (q (q (q (w 0x22fa548c4b1085d 0x2a42549c37d0702 0x14843114a91865e 0x181e3038640952b) (w 0x2a5e1be83810f71 0x1b1254cc60f121d 0xbca54dc227045a 0x3d421646cb8d96)) (q (w 0xf841fd4a9d8686 0x282c1d48544953f 0x2a860c7850f0abe 0x295e21a83e914ad) (w 0x10ba551c5a50c7d 0xd041b34aa5865e 0x23cc42d8184954f 0x17842a84aa98552))) (q (q (w 0x12ec25a86e49557 0x12ec25a86e8955b 0x284e1f08a12955f 0x1022558c4e10f05) (w 0x1912559c3e9086e 0x3cc3ff4ab58b4a 0x2ae632d880e956f 0x173255dc255156d)) (q (w 0x11a445f4abd8b6a 0x182c55c86310b0e 0x2afe2c485d0917f 0x13ca1e4c3c909ed) (w 0x179c2a94ac188fe 0xcec1bc4ac38862 0x2b1e1be8522958b 0x18723f1c3e90fc5)))) (q (q (q (w 0x137c2144ac98c02 0xf441b34acb8676 0x20d41968364959b 0x153c10e81b0959f) (w 0x8c1af41b18aa6 0xcb41af4ad186ce 0x2b56065840a95a7 0x17024f9c9f304f1)) (q (w 0x28044338ad7843e 0x28b65168ab895b3 0x2b6e1a180f5085d 0x18fa56ec3f1001d) (w 0x1ac0914adf8bfe 0x287650e865695c3 0x2aa615489b31551 0x9e24ccc2fb1331))) (q (q (w 0x982571c0d111fe 0x26cc554862f03ea 0x26ce154865b0c16 0x13d2554c3b30b85) (w 0xf419b4a6b94d6 0x164c18a87b895cb 0xba40c9828895cf 0x2bae0ca828c95d3)) (q (w 0x29ac1d283a10a81 0x2bb60ce829c94d7 0x1542577c1e702d1 0x152631b854f0a92) (w 0x2462578c3210309 0xf3c2844af38296 0x169c56f4af589a6 0x2be633085f695ef))))) (q (q (q (q (w 0xd3a57dc65f0bed 0x16242e643b7876e 0x2bfe1a0896e95fb 0x17b2580c1f5101d) (w 0x126c2074b0387ea 0x2c1e2c488fc960b 0x1d6a4cec0411339 0xf2c2e8475b8ace)) (q (w 0x2c2e1e584f69613 0x2bc2586c5a70c89 0x26842994af18646 0x19ac368831a961f) (w 0x153c22b85509623 0x2c4e289853088af 0x2c562b885130a5d 0x2c5e03c82110119))) (q (q (w 0x10b24d8c21f1361 0x2bc42074b1987d2 0x259a58dc44315e3 0x27444884b1d835e) (w 0x11c0d949d184aa 0x2c860c382a2963f 0x2c8e2b8851308ad 0x18fa592c5710be9)) (q (w 0xdcc2564b278b5a 0x10f41a0835e9653 0x2cb61f484069657 0x15f4597c43d0bf1) (w 0x2cce47483629663 0x101a59ac43d1305 0x2bc259bc43f0642 0x126c31a4af1887e)))) (q (q (q (w 0x23de16a88f69673 0x2c6259dc0cd135d 0x3bc1504b3d81ea 0x2d0611d85ce967f) (w 0x25e421d80f5109d 0x156c292484f84aa 0x4c408d4b438a1e 0x2a1c18841298252)) (q (w 0x112c22783fc950f 0x2d1628985ec889f 0x2d1e203802b0811 0x50a5a4c4b915e5) (w 0x2d3632b8b4b8442 0x2d3e0678323081d 0x2d462db833d0a9d 0x60a5a9c3210815))) (q (q (w 0x14b42064b5583ea 0x2d6626a865696af 0x18ca5adc34106c9 0x2b445694b5d8952) (w 0x2176305885c95a7 0x10b25afc3210a6d 0x10dc2154b618676 0x202621d880896c7)) (q (w 0x17ca5b2c65b1401 0xe4c2054b678aee 0x8940e54b698812 0xd1c3e04b6b82b2) (w 0x2dbe11a830e96db 0x17ca5b8c65f0be5 0xbac3204b738afa 0x2dde2b885f296eb)))))) (q (q (q (q (q (w 0x10aa5bcc1550a11 0x16825bdc4290092 0xd242174b7d872a 0x10dc5bd434981e2) (w 0xfbc1bc4b7f87d2 0x20d4216842f0762 0x104023843d06ce 0x2e0e07884309703)) (q (w 0x14125c0cb810aa5 0xbac1454b8582a6 0x17842a44b87848e 0xf0c25885009713) (w 0x2c1429585f29717 0x2b5c32a4b8d8faa 0x2cc38346518ca2 0x2b5e132826702b2))) (q (q (w 0x2e3e1f484351461 0x204a5c8c5d70515 0x69c2a94b9389be 0x177a5cac3450a26) (w 0x10e44094b97848e 0xf542814b99899e 0x2e76190840e9737 0x168a5cfc3ed0811)) (q (w 0x13242334ba183f2 0x2e961f68b529747 0x140a5d3c5130a65 0x131442a4ba989a6) (w 0x2eae175830890ab 0x2eb61d883b30cad 0x17e25bcc4d516f1 0x8dc2e74baf8af2)))) (q (q (q (w 0xd045c081b09763 0x2ece2898b818aee 0x14da5dac1870391 0x52c1884bb782b2) (w 0x2eee0a5830a9773 0xfea5dec1a70399 0xc845964bbf88ee 0x238e1f788e2965b)) (q (w 0x14ba5e0c3ef0855 0x2d562f3853316aa 0xc225e1c1a50399 0xbfc1524bc5846e) (w 0x2f2632d85f6978f 0x1f625e5c49b080d 0xa825e6c49b0cba 0xaec1844bcf834a))) (q (q (w 0x2f4e35b819a97a3 0x22a25eac2a704f1 0x7325ebc2a702ee 0x2f6e2bd8bd980be) (w 0xd7c56883950659 0x2f7e3e7828c97bb 0x2b72506c2f91419 0x2f86217842b069a)) (q (w 0xa3417280991119 0x170a5f1c28915d2 0x95c13b4be5842e 0xf7c20e4be782ee) (w 0xe24225837097d3 0x2fb622085f297d7 0x65a5f7c02d0305 0x2fc62a085450412))))) (q (q (q (q (w 0x148a5f9c5130e45 0xf441e04bf58b12 0x2e4060867c8783 0x240623b890097ef) (w 0x215249dc0a31275 0xde242ac48f07de 0x247a5fcc3cf07aa 0xaf40ee4bfb85ee)) (q (w 0x2ff6318862d03ee 0x71e014801f038d 0x19c25ffc5ff10c9 0x9ac123824b003a) (w 0x2fca600c3f904ce 0x12644064bf38aea 0x5aa602c5e71807 0x19e435580e3147e))) (q (q (w 0x188a603c6c50d82 0xefc2e04c0983ce 0x30241324c0b8442 0xa3401e841c9813) (w 0xe8419c4c0d81c6 0x30463728608981f 0x2be24e5c2c71395 0x111457d4c13888a)) (q (w 0x71e0f581c6982b 0x278a60bc5890a49 0x3d441249e381a6 0x1f8e21a87e29833) (w 0x73260dc2e3061d 0x260260ec175003e 0x202c20d49818356 0x307e2f5827a9017)))) (q (q (q (w 0xaca610c17d1225 0x10d45a942b3836a 0x144c53c4c2387d2 0x309e2f18430984b) (w 0x12c44b04c298cb2 0x30b632f85f49857 0x30be2ff84b912c1 0x10ba618c4770fb5)) (q (w 0xc842064c338872 0x69c1a28552986b 0x24ce1978932986f 0x14ba61cc39106d1) (w 0xaac2fc4c3b8722 0xe6c0fc85a0987b 0x291e23a8a46987f 0x310615585830be9))) (q (q (w 0x253a621c5e30819 0x1354282494f8166 0x257e11e895e988b 0x22aa623c37f0915) (w 0x29fe53f83a10baa 0x202a624c25b121d 0x37c2f4841f1322 0x264625c82a3053a)) (q (w 0xe5a625c4771255 0x17f432a439787d2 0x313e1cc85a2989b 0x2b408186170bd9) (w 0xe6c5d04c518596 0x274615489d09743 0x2cb25b1c3e916c5 0x10fc6024b2d886a))))))) (q (q (q (q (q (q (w 0x314e15389e4980b 0x25ca4e3c55d138d 0x157453d4c558aba 0x1c6621f871894f7) (w 0x28ea502c5631409 0x182c3094a3b8ab6 0x315e2ae8a688c27 0x28b2573c48115cd)) (q (w 0x19744f44a2d8c16 0x2fd62b38bf493d3 0x22fa62cc2330621 0x2c06e48bf8cb6) (w 0x157c50540d981b2 0x28b632d8a2c81bb 0x2a4a62dc48114c5 0x120454b4a9386fe))) (q (q (w 0x213e154884e952f 0x2b3e1b2802b159d 0xdc262ec161103d 0x22ea62fc46b08ea) (w 0x178c5ab48bb8a1e 0x12a4318863514e2 0x10325abc0d105b2 0x18d42f181f516fa)) (q (w 0x34416c882f14e2 0x30fc0914a718952 0x59c1344c618c6a 0x319632e886698c7) (w 0x20ba633c2ab0be9 0x18d2634c60d092e 0xaa42fb4c6b872a 0x22d645a85428bef)))) (q (q (q (w 0x17b2101c2030402 0x1bf42604c6d8c16 0xd4c2044c6f8d86 0x10c2638c861081a) (w 0x93c1464c7387de 0x23bc1fd4c7581c2 0x8242da48ef8902 0x19ac34380c298ef)) (q (w 0x31ee0f0816c98f3 0x17b263ec5b90aa9 0x16e432c4c7f8c8e 0x229e453898e9903) (w 0x31e2641c65b10cd 0x18ca642c0e101c6 0x8242e74c878946 0x17545934c8983fe))) (q (q (w 0x173c0f18716964f 0x9545ea4c8b8b96 0x206180808097ab 0xa2c144803901cd) (w 0x133c0758be081cf 0x163434b4c8d8016 0x323e2938525070a 0x18fa4b6c34112d9)) (q (w 0x1902648c605097a 0x1b8c19c4b919722 0x12f425f86969927 0xf641e98378992b) (w 0x325e32e8a5a87b3 0x13ca64cc5e70819 0x30f264dc4f506fe 0x10dc39c4c9d8afe))))) (q (q (q (q (w 0x1ae40cc4c9f8e82 0x1b2437c4ca18cf2 0x3092623cc471947 0x327c39b4ca58ae6) (w 0x15d42a84c9f8bde 0x1c9a653c513034a 0x19ac3404ca980c2 0x32b633c86ae9957)) (q (w 0x1adc0cb4caf82d6 0x12fc3224cb18d82 0x27e42268c109967 0x12e432249f98bbe) (w 0xc441728a9a9823 0x52c5604cb58616 0x32de12c800e9583 0x32e61f880ed0855))) (q (q (w 0x9a2635c39318d5 0x840e44cbb82c2 0x15ec2a84cbd839e 0x7dc0914cbf8bd2) (w 0x23d42aa4cc183f2 0x99c00c8cae9987 0x5fc29b4caf84ca 0x18fc1d185ca998b)) (q (w 0x76c16e4cc78b5a 0x7543654cc983ae 0x332e15388f28d97 0x33360d3834d0aa5) (w 0x1ba2667c09918f1 0x232a668c4b70966 0xa8c14f88cb833a 0x232c4f04cd38556)))) (q (q (q (w 0x2fc49548cb8546 0xbdc32c4cd5890a 0x278e15389e299af 0x336637486dd0671) (w 0x1f2a66dc18f116d 0x2a942a34cdd8bfe 0x337e2c88696954b 0xa7a670c18f0379)) (q (w 0x324a58fc29d163e 0xcbc48d4c938cfa 0x338e2ab891b854a 0x2fbe2988bef0a5d) (w 0x3a672c0e10835 0x1072052c02b014a 0x11142fc4ce78ce2 0x214e429842a99d3))) (q (q (w 0xa72675c46907f5 0x105c1474ced84aa 0x33c61898bf499df 0x33ce2af818f1135) (w 0x297e0c78a5f10f5 0x25fa655ccab00a1 0x9024bfc33501c6 0x1aac3604cf5836a)) (q (w 0x1804238861c99ef 0x33ee1718b5899f3 0x245a67ec0b90ce1 0x63c1758a5f19de) (w 0x33be363871c94bf 0x187a67fc5ab0d2d 0xbac66e4d018bfe 0x34161ef83fa9a07)))))) (q (q (q (q (q (w 0x341e2c6858b0d2d 0x305a684c3dd07f9 0x60a60bc50f02c2 0x9241324d0b8052) (w 0x12ec2d8863e9a1b 0x343e2388a9e8b63 0x34460ae822d037d 0xfb412e80e9125d)) (q (w 0x58c18b8526925f 0x64419a89c69a27 0x345e17386069a2b 0x10624a6c4391299) (w 0x19ca593c3a1164e 0x174268cc6c1031a 0x112c30e4d1b846e 0x180c30f4d1d8c02))) (q (q (w 0x348629082649a3f 0xc22691c2a70f5d 0xc4c4264d258466 0x34a633486529a4f) (w 0x141a695c43f0a05 0xae407d4d2d87b6 0xae61bf85d081f7 0x163c30e837f0b95)) (q (w 0x34c62c485ca9a5f 0x1b12219c0f30865 0x1f2a699c2ed05ce 0x29ec5f44d359316) (w 0x23be1ef88ee9a6f 0x34e6135815b0e3d 0x14da69dc3a906e1 0x65a1acc35906aa)))) (q (q (q (w 0x61c2a34d3d8d76 0x32bc0f082649a7f 0x350e2e985429a83 0xf226a2c5a712c2) (w 0x38c33943c988f6 0x2f7e63a8bdf1a8f 0x22da6a4c2e50d81 0x25fa6a5c309036e)) (q (w 0x8342a1497f832a 0x1c34a4d4d840a 0x58445140e781ce 0x2dbe0a68b6e9a9f) (w 0x354649c85dd11ad 0x173a6a9c0c10ce5 0xf40de4d558752 0x173a6abc339006e))) (q (q (w 0x333a6acc3ab0746 0x1ed420c8d5b8076 0x163464a4d5d87be 0x18f42e785cd1526) (w 0x28626afc2e705da 0x181464885df0b5e 0x19bc36186bb013e 0xec6ab86db0dc6)) (q (w 0x28645938d549433 0x135464b4a198832 0x358666c841c992f 0x1b8c6ab8c0f1aa9) (w 0x1ed420c803b0cfa 0x303e3da80e107be 0xfea6aac65d1401 0x112c54f4d639622))))) (q (q (q (q (w 0x2a7e36b83710636 0xcd40de803317d1 0x86c0d94d658322 0xc226b3c143008a) (w 0xfea6b4c253056e 0x1d5a53bc31514ee 0x34da6b5c749178e 0x1be42444d37866a)) (q (w 0xdbc2444d6d8d92 0x11c430086209adf 0xe8423586e89ae3 0x13d420c8c9b09e6) (w 0x165430f4d7387be 0x63c63a88689aeb 0xade15b82529aef 0x6ec0df81ff0335))) (q (q (w 0x35ee01e81ba9af3 0x6fa37ac6f50911 0x5c6bec01d046e 0x1ea412a8bc69aff) (w 0x74c0cd47a98eee 0x35e463d816d037a 0xa3c0c68c929b03 0x10741d382eb14be)) (q (w 0x31ec0dd4d8387be 0x324c357818f19c2 0x31ec0de4d858cf2 0xe0c5884d878376) (w 0x362e00b8b109b13 0xbac5c8853f051d 0x19bc64986fd0982 0x2a6c1884d8d874e)))) (q (q (q (w 0x325c3b54d8f94ea 0x1d963b187690eca 0x364656f83a90d2d 0x12fc2ff88ef06e1) (w 0x5941354d93897a 0x19142268d3a9b2b 0x19e4321cd330c86 0x1ecc1068d909a77)) (q (w 0x2a6c50c4d9195be 0x177c28783390dc2 0x29d440b8671013e 0x11341b784190076) (w 0xc5c1c187b507be 0xc246888d32902f 0x2a6c6c7814900a2 0x29d41b886e50d0a))) (q (q (w 0x6e237ac6bf0dea 0x2a6c0cd8d9782ba 0x190e53a86b90c86 0x32cc17582371431) (w 0x1bd637a83a90662 0x1b7404f8a830671 0xea41b886e90cfa 0x1bd401d8adf0bfe)) (q (w 0xec1fe8383102e 0xffc18b87b50832 0x197442e46f587be 0x1cec3a2872f0e86) (w 0x8dc6b448178e66 0x143c2ef809f0cf2 0x66c102830890bb 0x35e402882350372))))))))) (q (q (q (q (q (q (q (q (w 0x177c35d86850a3e 0x324c19c809f0dc6 0x1064371c03b10ba 0x93454d830890bb) (w 0x324c28785df0506 0xec42e80e10cf2 0xf7c1b7844d0832 0x1cd242ec3170f6a)) (q (w 0x2a0e0708a19992e 0x35a62dc8301123d 0x19f41b883310e7e 0x197440c88991506) (w 0x36661ef84190076 0x177c4fc82bb1789 0x1b7404f83390a1e 0xe0c1b886e90cfa))) (q (q (w 0xffc18b803b07fa 0xe845d849f987be 0x21744fc8d9b8752 0x1ed437a83fd07fe) (w 0x25ca4fcc3df0832 0xc24179818b041a 0x27c2ef86031536 0xdc437286cd0cfa)) (q (w 0xbce01d850f0662 0x1b361d083a91a61 0x36760a18c0b0cb1 0x35dc1794d9f85fe) (w 0x3362179c03b0662 0x21744fc82f30d9a 0xec1fe83830dea 0xffc18b87b50832)))) (q (q (q (w 0x14ec2ef42f387be 0xdbc2268c910672 0x36040a480508deb 0x229424483311b1e) (w 0x1ac434286f70dea 0x1b5436986b30db2 0xc6c04f86d10dae 0x106401d83831622)) (q (w 0x1acc0708b108d67 0xf7c20c803b0706 0x66a359cd7f0f6a 0x79c35d81b90a7e) (w 0x8b41d4861f06e2 0x2b7c4a285ff03a6 0x29d435984711b22 0xf7c20c803b0706))) (q (q (w 0x35f46cc419b8f6a 0x205c54184731b16 0xec1c184690e86 0x1ccc3da83df0832) (w 0x66e0cd87450e76 0x11c46bf8d9b1149 0xffc1c184190336 0x15520cdc3df07fa)) (q (w 0xa142ef41d3956a 0x1ace33d80e4850b 0x362c0c7889f1621 0x66e179819a8deb) (w 0x32ca179c67d1a75 0xe841d484f5060a 0x217653a82270d2e 0x227e198818b0d2d))))) (q (q (q (q (w 0x32cc1768bd30d81 0x6f444f8cd90752 0x251653a8d1110ba 0xa1c362815d0375) (w 0xea465982f105de 0x38433e867918be 0xf7c20c803b128a 0x21724a2c46b0f6a)) (q (w 0x220c028485d845a 0x220e1988c5f0d0a 0x14434286830c85 0x13d4659814d05da) (w 0x220c66c83a10752 0xf7c20c803b10ba 0x190e4a2846b0f6a 0xa1c342cd970d81))) (q (q (w 0x32cc04282f105de 0x317c1d083a909ea 0x384655867d0ce6 0x106401d89450c86) (w 0xc5c1c187b507be 0x1b8c5e88608810b 0x303a321cd9b0dca 0x38433e8c5f0f56)) (q (w 0xc5c04282370c86 0xf7c20c803b0706 0x21623b846b0f6a 0x229434c800301c9) (w 0x190e235838318be 0x336432180030de9 0xe0c0428d9b114a 0x1ed41ef84190076)))) (q (q (q (w 0xff41ff819b08d6 0x26f4586408587be 0x6bc2a9419b9a8a 0x17f4546829e8c87) (w 0x11cc24188688d33 0x4c54246e3817a 0x4c00c81be8deb 0x3574441c23710bb)) (q (w 0x19141d486e3128b 0x106401d809905d6 0x2a6a4dec7b507be 0x26442e86b38d66) (w 0x26f44fcc6710076 0xec042809914ea 0x2a0e3da83df0832 0x2644a280bd0ce1))) (q (q (w 0x1ed41ef84190076 0x57419886ea950b 0x6e42ef86e30d82 0xba414182870c12) (w 0x4241ef830705ca 0x19cc33e848508e6 0xec04c80bd0cf2 0x2a144a282370507)) (q (w 0x10643da80851506 0xea42e5430787be 0xec33844738742 0x1b0255ac4191507) (w 0x56c13542298452 0x2f4e00e826a97a3 0xbca607c0c119f9 0xffc5e8838317a6)))))) (q (q (q (q (q (w 0x19e454d8baa85e7 0x26401d89f897a7 0x6c64949f994ea 0x26f432283fb0752) (w 0x2644fc82eb14be 0xf7c20c803b010a 0x324445249bd8f6a 0x2c424fcc3310b4e)) (q (w 0xec070881f02c2 0xffc1c187b50832 0x2f4a52fc3df07fa 0xf7c20c803b14ea) (w 0x26f405c80c10f6a 0x207c0af8a5e94eb 0x2ad61ef8ab494bf 0x16bc3224bd38f6a))) (q (q (w 0x91c0ad87c499fb 0x92c13347c582c2 0x2f4e0af8bd31a23 0x2f4c134824b05e5) (w 0xff43da84190076 0xec60742f387be 0xf7c20c82f317a7 0x29d452f42f38f6a)) (q (w 0x132179c9bd05e6 0xea437249bd80ea 0x175c48a863f056e 0x8c611886c6856f) (w 0x297e01d815f0ce1 0x2a0c00b86b3037d 0xec52f82690492 0xf7c20c83ff0d67)))) (q (q (q (w 0x297e0428d110f6a 0x1ba253ac3890b2d 0x8a269dc48108e2 0x32ac0dd4229845e) (w 0x19cc360822903fe 0x8be1b58d6e8453 0x27fe4ff82290371 0xf7c20c8bd314bd)) (q (w 0x2643384d6f8f6a 0x35bc5428a5e9afb 0xff46c483fe94bf 0x2f8e0c78be2950b) (w 0x358e1b5822f1ac5 0x35be060815f103d 0x35bc1ef8c5d1509 0x19f437d8d629b03))) (q (q (w 0xaec17486c09ac7 0x144411a85df0612 0x56c65a8be3029e 0xaee35182471146) (w 0x2fc339867907be 0x3846b78d811a9e 0x5240854d8981c6 0xdb46c280fd1956)) (q (w 0xa0c1fd8b1106d6 0x384339869b07be 0xa1c18440fd81c6 0x2c441c380fc8d37) (w 0xa0c18483fb05ca 0x106407180e107be 0x8dc3da8d5d07be 0x297c3da8d89010a))))) (q (q (q (q (w 0xb9434240fd85e6 0x19cc184828705d2 0x1ed407080e301fa 0x187207ec23714be) (w 0x2f44a242838bae 0x1ed46c4808501fa 0x344435940fd94be 0xfe43da83df0832)) (q (w 0xec0708d8085e7 0xf7c20c87b505e6 0x1a6c0de42f387f2 0x35cc0a686711956) (w 0xec04c80c10ce6 0x8dc3da83df0832 0xbce1ef82f307fe 0x304588837d09e1))) (q (q (w 0xbcc1fe83fb0132 0x1ed41ef84190076 0xe1e18382f381fa 0x13cc00d814b1ab9) (w 0x356a342c3df07f6 0x1ed41fd84190036 0xe1c342469b87be 0xbce07e82f3010a)) (q (w 0x106401d88a30ce1 0x30405c87b507be 0xbce179816110c6 0x1a1407e4307860e) (w 0x2161798085060e 0x1dc207ec2491535 0xdc6bd42f394b6 0xe401981ba860f)))) (q (q (q (w 0xc22183c307083a 0x1be4244893901fa 0x3f637286c91a66 0xc241858235029d) (w 0x1c521c3c15b1a66 0x3f426046b38ce6 0x1b0c2e886fd09d2 0x113c5e883830e2e)) (q (w 0x8dc6ac83fd07fe 0x1b261c285d081fb 0xae237cc8a506fa 0x1d1215ccd6d0712) (w 0xbcc3ca47159432 0x19743a242f38e2a 0xbce25882f30e76 0xae66ac844b0571))) (q (q (w 0xdc2179c2f30e85 0x1c5a364ca070d92 0xc4427685d1070a 0x1b245fb830702b6) (w 0xf7c07e82371ab2 0x13ac18847958966 0xf7c11b879507f6 0x2ec431e83088f2b)) (q (w 0xe1c1834945846e 0xdc437286a517ee 0xfec25e894506fa 0x2fc3ca82b905e6) (w 0xf7c11b8d5901fa 0x92c33e40fd810a 0x1c0c134831717d6 0xbce0b083fd07fe))))))) (q (q (q (q (q (q (w 0x92c352c3a719cd 0xffc13482f3062e 0x27fa179c16107be 0x177c2c687038492) (w 0xdc42878c5708a2 0x19c420e83a71926 0x2fdc05c80c1062a 0xf7c0b0830705e6)) (q (w 0x112c6688488928b 0x1bec4a283fb14de 0x30405c8bf70ce6 0x58418382f3017e) (w 0x3f604283df01fa 0x1302050c0e10141 0xe1c22887051ac6 0x56c5f186eb0bbe))) (q (q (w 0x19e45fb80bf1146 0x277405c866b0d42 0x35bc1ef8247181a 0x2143ca80fd010a) (w 0xdc207ec0fd1a9e 0xeac5d843879ab2 0x1a8645284898746 0x113c240826b02be)) (q (w 0x1bae1ef83fd07fe 0xc1c33986a51a75 0x1a9605c80c107be 0x35c43118385070d) (w 0x1a821c3ca4f1536 0xfe46b88623070a 0x21407e86eb0182 0xe9c072841c8d43)))) (q (q (q (w 0x1c1b886950f2b 0x2e406083df17ee 0xc2469984c0800f 0x1b9436186fd046e) (w 0x1224240844b08ee 0x1a841fd86a502b6 0xf7c07e80850dd6 0x177c2ca87028d2b)) (q (w 0x1074649850f18ae 0x1c338836f08a2 0xc1c17980c10172 0xf7c34a816118b6) (w 0x151a179c0fd010a 0x11dc15d4695831e 0x2e4339867913aa 0xf7c1238c0d13ba))) (q (q (w 0xe1c1fd42bb9ade 0x2e45fb86790576 0x35bc07e808513ba 0xbcc1ef8247181a) (w 0x3f6179824710fe 0xaee244838318dd 0x2a6c29f8d330c0d 0x6fc0dd841d045a)) (q (w 0x7400b80e51af2 0x1a4445286b90006 0xaec25f86e50d86 0xffc1c18085089e) (w 0x1aba15dc3df07fa 0xe46c3831b0daa 0x41d3841d0066 0xe1e00088a505e7))))) (q (q (q (q (w 0xffc22783830576 0x3f404283df07fa 0x1a46275886e8577 0x21415d83df07fa) (w 0x1a8624182b88577 0x25c2352c1090621 0x1cec32e830905c6 0x1d0c11b87450c16)) (q (w 0x1be642e86f88dd7 0x1be41fd86a50571 0x6c45242b9846e 0x1c0e2f0852e8d4b) (w 0xae2371c0b70dc5 0x1bac25f84bd07be 0x1be215cc2bb010a 0x1bae25984b7046e))) (q (q (w 0xf7c375869107f5 0xae604282bb0572 0x31ba15dc5b918c9 0x38450846918912) (w 0xdc46bf867c8dd7 0xbac37584bf070e 0x5c0dd46f98d22 0x6ee63a867d003a)) (q (w 0xffc1c1844f0df1 0x361a37cc3df07fa 0x25160c68037806e 0x38c0c680370839) (w 0x60a01bc6a90cde 0x63c19c46a98b36 0x25140dd86d913ff 0x2a7c18d86b10da2)))) (q (q (q (w 0x2c424a2c01b06da 0x251420e809901c6 0x3f404283df06da 0x27fc20e49458036) (w 0x1b7c00280e118ea 0x130437e8701006e 0x3f404283df128a 0x26458846df8036)) (q (w 0xdac1d382f3083a 0x1be41ef801b0dbe 0x1b7e04280fd0572 0x112c11b86a118dd) (w 0x1b7c24483df07f6 0x1bac6c146a1810a 0xbac5e246df85d6 0x426084830a8df3))) (q (q (w 0x1a8615c86f90d41 0x30a4a2c24d0bbd 0x13da4ffcc750dea 0x19f40a5837106fa) (w 0x5b2508c01b18f2 0xcc6c3416d83ce 0x107250cc41d0072 0xe9c50c4a5f8672)) (q (w 0x1a1c34586bf0d5a 0x286600280010186 0x107454fc3a719b1 0x19ec3ca4be39afa) (w 0x35e435a86b90d86 0x2f8c00180130032 0x180c4a2467b9432 0x35943568c7a8f2b)))))) (q (q (q (q (q (w 0x30c63c868b060e 0x1072345c0fd07be 0xdac1d382f31afa 0x1ab607782a285e7) (w 0x1a944a2c3850c45 0x11dc04284b3096e 0x2c425dfc3df177e 0x35c43118385070e)) (q (w 0x2dc05e848507f6 0x2f8e07e808507be 0x21463dc94518dd 0x339e1ef83fb177e) (w 0x21467384510c41 0xf7c1fd801b05e6 0x31ba179c0fd010a 0x333c673c41d074e))) (q (q (w 0x112c5df80fd07be 0x28644418481010a 0xf7c179844b0902 0xbce5f180fd010a) (w 0x5b418482870371 0x19e420e86a71536 0x130460683a70cd6 0x188431186fd0bae)) (q (w 0x121452780371ae2 0x2141ef80b7017a 0xde1798bbf01fa 0xe9c5df8d7118f5) (w 0xfec00d8c85083a 0xf7c179803701fa 0x32146734287810a 0xbcc5df80fd07be)))) (q (q (q (w 0x1204042844b006e 0x34ca01bc883050e 0x177c29d89d7119e 0x1a2c667809b083a) (w 0x19ec25f86e51432 0x12f45f185ff11de 0x21401b83df01fa 0xde01b86f91106)) (q (w 0x30c4042844f0d21 0xf7c01b83fd0902 0xdc6bf83fe850f 0x12fc45242f387be) (w 0x113c1ff82f3050e 0xdc1fe8481010a 0xba4362403787be 0x2dc1c38a10850f))) (q (q (w 0x13dc1fe83fb06fa 0x3f41ef814b08f2 0x1a8404284b3096e 0x1a941fd42f3806e) (w 0x12cc25b83df07fa 0x19ee01b86a1010a 0x19ec1be83851a35 0x322a33dc3df07f6)) (q (w 0x1b9438d818f18ee 0xffc1c381ba8d17 0x317c347868b13fe 0xbcc33d84e908ea) (w 0x1a8425b84b90966 0x2141ef80370572 0x299c0dc403781fa 0x336434b81bb913e))))) (q (q (q (q (w 0xc1c667841d074e 0x188c30185210b2a 0x3f40428d710c42 0xf7c1fd831718b6) (w 0xcc0de42b9806e 0x35e21c3c03905e7 0x4c00c8d130a1e 0x1b12000c0c30002)) (q (w 0x16542ef82510376 0x4e28785250c36 0x30c20ddc61b143d 0x1f6a30dc4770572) (w 0x26c466b42b98572 0x1a2e2258c6e8cf7 0x1a861d183ab1a61 0x186c62d80850d16))) (q (q (w 0x148a30dc0370572 0x1a2e28780130a3a 0x634486b70001 0x14372801319b1) (w 0x27c0dd861e8027 0x4e2ff8013083a 0x94404f897d1ac1 0x147c69985df0c82)) (q (w 0x17fc1ef801302ba 0xdc62d84bf0dca 0x4e00280850896 0x26c20e868b19b1) (w 0x1400983ff0132 0x316c25f86e507be 0x186c15c844b006e 0x148430f4013810a)))) (q (q (q (w 0xffc18b8673060e 0x17fc37480130002 0xae4225861b097e 0x316c07e808507be) (w 0x8143604001806e 0x8a433983090372 0x2f42908595060e 0x26e41fd8623016e)) (q (w 0xf7c0008485149e 0x63c54f4001806e 0x140708c75083a 0xdc0008c5b07be) (w 0x6e2009c0850896 0x1e5411486c10312 0x6ee339851b0b2a 0x2f454a830713ee))) (q (q (w 0xff41fd82b9016e 0x8a601b800107be 0x6ee29083070375 0xeac0c482e9041d) (w 0x34ec3608a9b075a 0x339a128c6730cf2 0x1e5412880e30dbe 0x6ec453815d0a3e)) (q (w 0x462d83df062e 0x2142258477006e 0xda000c2290026 0xdc00088fd0b12) (w 0x3846bb8a5e8003 0x8043624013800a 0x934147815d1aae 0x6341838d15083a)))))))) (q (q (q (q (q (q (q (w 0x4c33980e3181a 0x12cc66886e50dba 0x344c6bb4013896e 0x143c5508d1514ee) (w 0xc420ddc03707be 0x8dc2d28bb109da 0x1cd430582ff0cb2 0x1682114c4b10e8a)) (q (w 0x48c319839b1982 0x1d0a128c60b05b2 0x21425c80010452 0xc5c18a80128453) (w 0xdc04283df07f6 0xc5c00942b98452 0x8a401b808507be 0x2ec2009c2b908ea))) (q (q (w 0x4c1ff89ff18ee 0x317c372868f0e36 0xae423c84e908ea 0x12e425982290376) (w 0x3f404283df096e 0x6ee00087428027 0x140431683d50b41 0x8a632e860b0fea)) (q (w 0x226215cc7150e75 0xae21d6ccd71362 0xc2215cc1bb0026 0xdc04282371abe) (w 0x75438042b98572 0xa2c26082e905ca 0x5741ff85db190a 0x29bc18a8a7702c6)))) (q (q (q (w 0xdc07e83df1ada 0x112c15c80130002 0x2c0452a4001810a 0xc0417c889903ba) (w 0x1cec3a2865d1402 0x12c407e85ef0e66 0x2cc0dd8013010a 0xde0da83df07fa)) (q (w 0x23c207ec4830d21 0x122400041638722 0x4c07e8085006e 0x1be404280370896) (w 0x4e39880018572 0xde201bc06106c1 0x91c60640858922 0x31bc1d18a4881fb))) (q (q (w 0x2fda0ddc5891a3a 0x291c45242b981fa 0x147e6048cae8913 0x2fdc65781e10d91) (w 0xf7c12380fd04ca 0x232a30dc0b90002 0xe142e5468b85fe 0x1a4618081dc8d1f)) (q (w 0xae2364cd370e7d 0x38c53042b987be 0xba4375830f0ce6 0x293c54386c48dbf) (w 0x2842380c6df0dfb 0x1c6e20e809901c6 0x177c30485950c45 0x66429e86c50d4a))))) (q (q (q (q (w 0x1bac63a82e905ca 0x1adc0618005049e 0x12dc66886e50d12 0x30e0a5801b0966) (w 0xc2a2cac063005d 0x182637e83110402 0x1bf43b446898eee 0x6c34482b90dbe)) (q (w 0x1a263ed83df07f6 0x1a9664280c30839 0x188c3bb46df8572 0xe1431187688dfb) (w 0x1a923b4c3df07f6 0x17bc33446a58296 0x1a94380488389ce 0x334437287430e6a))) (q (q (w 0xfec00d84b3096e 0x25141fd46a587be 0x1604587470187be 0x175c13248cb82ee) (w 0x1644310816b12fb 0x1d8c3bb86fd0b12 0x18843a146df8dbe 0x1a9438087428ec7)) (q (w 0x1a963ed800104c6 0x1aac344814b0dbd 0x466883710dca 0xfec00d84b3096e) (w 0x1a2635287db07be 0xe1437e861b0ed1 0x12dc3528689062a 0x1f6c1ef83fb0966)))) (q (q (q (w 0x1a9615380128d13 0x1d8c17f88831899 0x1a2634484b10e8a 0x31ba36fc2f9121d) (w 0x6ec18d46fd9ae2 0x264071866b0da2 0xfec00d83a7083a 0x1cd437e87db07be)) (q (w 0xf7c1fd89450d12 0x1c062ba8ba68dfb 0x1d0a3b4c3351b19 0x78418446fd8dfa) (w 0x662441c265195e 0x2f5c47049f78a7a 0x1bf43ed80b30026 0x27fe69086228dfb))) (q (q (w 0x28463b187330bae 0x1a2418a86a118dd 0x1cfa350c3df07f6 0x5642a085370aea) (w 0x161c13283a70756 0x175c2e9862318de 0x1a243b187330e7a 0x1bf41ef83fb0626)) (q (w 0xfec4a286a10026 0x11443b1468987be 0x25f431046898d12 0x3c47f87b08d43) (w 0xa7407780e9033a 0x1d5412a82ff0ffe 0x1a2634487428dfb 0xf0c1b080611121)))))) (q (q (q (q (q (w 0x98c19780c309ee 0x12cc223871b0626 0x17bc20884e7096e 0x2264407471b84c6) (w 0x31942e585b90b0e 0xe8c1d587e70e7e 0x1d5632e84b1074e 0x16dc5fe849f06f1)) (q (w 0x1d8e6328a010b72 0x203c36281fd1131 0xf324a2c5870b1a 0x78408585d10292) (w 0x2514292816903ca 0x19e412686f30d4e 0x34dc2ef86730cd6 0x6c13180010a1e))) (q (q (w 0xff405b83fb062a 0x2484500410b87be 0x1d8a0f2cc93007a 0x1cfa379c65d0c16) (w 0x114422986f30216 0x19743aa8c6f0892 0xfdc38d873b102e 0x98c30c84b10002)) (q (w 0xff43a280130d12 0x1cd41ef83fb062a 0xa2c18285d08217 0x9f40618245070a) (w 0x1cbc64282d9083a 0x4244814b09da 0x1cf40bb868904c6 0x6c05980130216)))) (q (q (q (w 0xf7c39a83fb07fa 0x792061c4b3096e 0xff400d84b10ed2 0x1cec32e83df07f6) (w 0x79620b87450d12 0x1bcc39f83351621 0x12c40f2836d0892 0xff400d87450d12)) (q (w 0x79639d83df07f6 0xde463285bd13b5 0x2064317849f0b36 0x28021b6c65d0c16) (w 0x11241b688990602 0x38c33986ff0982 0x6c25881e5083a 0x2dc3a2873b0cba))) (q (q (w 0x1cf41fd80c3102e 0x98c34486190216 0x7961ef873507fa 0x8cc07186b30b2d) (w 0xeac6ac841d0b96 0x7941b583a70746 0x6c0618817016e 0xf7c39a83fd07f6)) (q (w 0x42c13186890c32 0x2f5448683ac8187 0x1d1430587db0166 0x30c35282550026) (w 0x2d32061c6890962 0xc0432b410b8602 0xeb6305867a83cb 0xae41b883150c35))))) (q (q (q (q (w 0xfec25b84b30e66 0x11261ef83fd0e6a 0x114639780bf0e65 0x172c2d281e51171) (w 0x19740a985070786 0x206431685870946 0x128c32e860b0962 0x1d14224873b08a2)) (q (w 0x1a241ef80c307fa 0x1a403585a08893 0x3202229c1230c66 0x169432b44898602) (w 0x186e08589da8b2f 0x54427b83cb0e4d 0x1bc1bc467b828e 0x474080810303ba))) (q (q (w 0x16dc45c88570246 0x1a3a359c60b0912 0x17c1b080070786 0x1074007832f066a) (w 0x50c06f80ef01d2 0x19ec359873f1816 0x1ccc17f86590b4a 0xfdc0098451088e)) (q (w 0xa0425885ef0822 0x2cc25984e70c16 0xf7c1fd83130fb6 0x1a3e45c87f28cf7) (w 0x128c32e8a0105fa 0x19ec3ed84510e76 0x112406186890962 0xb9418540c38e8a)))) (q (q (q (w 0x208411582330d8e 0x182c39a872f05b2 0x13a423c84770e86 0x30c25b8c5f09d6) (w 0x24341d688988893 0xa721d6c25517aa 0x5bc17b800f0346 0xb6443e88cd1996)) (q (w 0x1bf433dc72f04aa 0x30c23c84770026 0xde2224c4490d4a 0x14c418f85e7120e) (w 0x161c0bb85810a6e 0x11a40dd85cb0e7a 0xeac1d1839f0026 0x30c240844b18de))) (q (q (w 0x1d0a344c7430e5e 0x1a260618689090a 0x18b237ec619102d 0xeac39d865d1486) (w 0x1bf42418c6f0746 0x182c061844b08d2 0x14a2224c4490d12 0x5dc38044838b12)) (q (w 0x1bf617b8aec8d13 0x1cca37fc15308a1 0x8f404644498892 0x46c091812d1172) (w 0x1e4046471b80c6 0x1a3e32e868e8eab 0x1d8e06184770e75 0x19cc37580fb0141))))))) (q (q (q (q (q (q (w 0xae413483ff003a 0x1a7c1ef80fd048e 0x3ee2d28b408143 0x54430587270cb2) (w 0x13a4258874305fe 0x12dc62f80a10e6a 0x112c23c847519a2 0x322a34fc4490186)) (q (w 0x19642d286b30d92 0x2fdc3a182ff0c16 0x1cd427484b10166 0x334425b8c5f0142) (w 0x30c225847908ea 0x323a34fc69f0892 0x146c11582690492 0x322c2e585cf0a42))) (q (q (w 0x182c17f86590b4a 0x12c41ef83ff0e86 0x1a7c22846b3896e 0x317c05087350d66) (w 0x11e4274847519a2 0x98c061844b096e 0x1a7e3b1873b0892 0xffc18b8d110ce5)) (q (w 0x1a408081dc8d67 0x1b2645c8123023a 0xe0c3828bf707fd 0x13062258c6f0982) (w 0x8bc37d80a10ded 0xf7c07e844b0982 0x16c1ec80948143 0x774007837900de)))) (q (q (q (w 0x3fc081807500f2 0x4fc11287270202 0xbfc6ac823b0286 0x5aa037c39f0962) (w 0x54c037422f8d4e 0x2fa406f872f0e6a 0x139c2258c6f074e 0x30c24080130d3e)) (q (w 0xf6638a874280df 0x1a7a037c69f00de 0x30c037848507b2 0x6ec6a08d5880df) (w 0x31bc1d3841d01c2 0x91c06184810896 0x139c03783df01fa 0x6ee00084490d3e))) (q (q (w 0x177a260c51d11f9 0x6ec050451d93ee 0x1bc34f84e70186 0x1bc12389390892) (w 0x5dc665406f8892 0xbec17a81dc8143 0x6ee2878bf08187 0x2a0a037c06f0e89)) (q (w 0x2641fd84190036 0xbd61ef87b50fb6 0x1d0c352867b0e69 0x11e400987330e6a) (w 0xbd603782f508ee 0x106401d8c0f0fb5 0x200a224c7b507be 0x2134189835f0d66))))) (q (q (q (q (w 0xf0c1d08c5f17ee 0x104422384f51ae6 0xcbc27383f70bde 0x213233dc3df0832) (w 0xec2248c0f1802 0xbd43da83df0832 0x1a141fe42f580de 0x16f41e0444987be)) (q (w 0x40c0ee837909c6 0x474660839b0202 0x11a431980b30246 0x11dc3a182d90c16) (w 0x11e439781510e66 0xc5c5ef86e88203 0x1cf439f85a90a7e 0xf0c2c0857b0b96))) (q (q (w 0xc4c030836106ca 0x161c3938101109a 0x182c16c8633110a 0x11e423a87430e5e) (w 0x1124234846b08ee 0x104422380130e66 0xcbc27383f70bde 0x1bc1ef82f50832)) (q (w 0xf0c01b87268203 0x13cc2788313029a 0x104422383df07f6 0xcbc27383f70bde) (w 0x122445c811c806f 0x20d41bc84db0206 0x1eac39f857b00c2 0x2cc15c8c5f073e)))) (q (q (q (w 0x17bc208844707be 0x11a419784e707ee 0x277423b87430c16 0x19ec0a3814d0e4e) (w 0x4046a8872f006e 0xbd43da80e30832 0xde03783df0026 0x132080c16f1995)) (q (w 0x18ca03ec19f00fa 0x534472419f9982 0x111e5e9841885eb 0x254091823d1171) (w 0x18c2224c3d700d6 0x204439a44759132 0xd8a33dc7b501be 0x230c39746858722))) (q (q (w 0x1ccc037867a8d3f 0x115630084548cf7 0x1ccc359c6a50e69 0x1b3469d467b8cf6) (w 0x1c9a366c3170ce6 0x55437bc3110476 0x1fd430d86fb828e 0x11a4382c65d09aa)) (q (w 0x1843de873e8ec7 0x1ba4393833107b6 0x188c30483850292 0xc4c6b886730cf2) (w 0xff41fd869b017a 0xf7c20c832f0026 0x3c02c83628c13 0x46c2d180ff0722)))))) (q (q (q (q (q (w 0x160429b8ba11982 0x4fc18088fe8d37 0x1da612c80ff04fa 0x9f45d085e90a61) (w 0x16403e88ff0246 0x1da400781770b02 0x64241873d02ee 0x2cc1fc8ccf0022)) (q (w 0x54c30c80df0e66 0x11a426a84850e5e 0x1645fc83628ed3 0x1a6c2f3869f120e) (w 0x16040bb80110a66 0xc4c366873d150a 0x1cbc0a9876907fe 0x18643048469090a))) (q (q (w 0x38c07087330026 0xcbc01b873b0f6a 0x1bc1ef867b0832 0x315c1b6873c8c13) (w 0x77c40781690b0e 0x1bec085861b1132 0x1c1424786f30e7e 0xff405e866b0d4e)) (q (w 0x1ccc26a800107be 0x1d0c40b87630cba 0x38406f87330c12 0x19ec39d87b501c6) (w 0x3a1b6c03700de 0x74542460984ba 0xde01b873a8c37 0x7430f85211509)))) (q (q (q (w 0x9ac1ff85d70496 0x99233dc3df04ce 0xe1418d469b82ca 0xf7c1fd8a110c46) (w 0x19ea366c61904c6 0xda33dc03b181e 0x1ed420c867b07b2 0xf661b683df00de)) (q (w 0x13040b5859108e5 0x1b3413283f91a76 0x1b5c33982470002 0x30433586a717ee) (w 0x3841ef84190076 0x1bc1b687b507b2 0x128c085868e8983 0x37c26087430cba))) (q (q (w 0x24e4397815309aa 0xdb43da8037048e 0x91c133806f07b2 0x53a01bc36d07b2) (w 0xdc3a2406f8112 0x22612a8bce806f 0x42e174822b061d 0x53e45c893d03b9)) (q (w 0x17a4391436d83fa 0x6621ecc57b179e 0x69414e44c1840a 0x1ab60d186ac8cf7) (w 0xa3431d82f10a39 0x30c41f451d8516 0x772366c2d71132 0x8240cc47058c1e))))) (q (q (q (q (w 0x1ae437083388ec7 0x82401e87698332 0x10745c8828f0a7e 0xdc17584bf07be) (w 0x8243b447ab8002 0x191448b83a90a7e 0x106401d800105d6 0x1da601b87b507be)) (q (w 0x1cea3f9c0ef001d 0x269a401c0370972 0x20460308079047a 0x146c2ef809b04a5) (w 0xfe44528a4f11a2 0x26e37285ff0036 0x4c129c9e5001d 0x1a9439a80ef01d2))) (q (q (w 0x64577451b8e6a 0x1cfc28785270a46 0x41ef809b0e7a 0x17fc47784bf097a) (w 0x2f5c01b8d930d62 0x26e00986a50112 0x19f404b882504a5 0x1cf439f8317066a)) (q (w 0xffc0448bd704aa 0x10746c980130136 0x1a9428d803707be 0x3a4007409b8e6a) (w 0x30c356883f04a7 0x314c5ea890d1132 0x1a9428dc2550e86 0x26e009809b0e6a)))) (q (q (q (w 0x1cf439f8a7b0375 0x46c986bb0377 0x2245eb8417006e 0x1cd4352809b01be) (w 0x1cd4352851b0026 0x120c39e409b8026 0x187c0f18baa8907 0x23fc13e45238bfe)) (q (w 0x177c64a824503fa 0x5dc66e85110f2a 0x6439784830a2e 0x4c1ef801b017a) (w 0xbac3758d930cfa 0x23bc37287ab01c6 0x148c25f84bd0bfe 0x1cfa241c0370136))) (q (q (w 0x5dc2c085330a26 0xc4c18b873d19ba 0x364c33e848307fe 0xbac375801307be) (w 0x26c3d580e3006e 0x144c525873e8907 0x1cf40bb85810a66 0xdc418a837d070a)) (q (w 0x1446189801b0cfa 0xcfc02c807d0589 0x3fc1bc800f00fe 0xdec008811d0206) (w 0x35b4642815305b2 0xfec23486e30e5e 0x4c31b83df0a22 0x12fc25e84b90962)))))))))) (q (q (w 0xbac37582811006 0x1d0c01b80e301be 0x1fe04d87ab0906 0x14342898a390e7d) (w 0x1cf40bb85810a66 0xe0c1b8867d062e 0x1fc3ed83ff0626 0x1bac3d5841701c6)) (w 0x4c1ef809b05d6 0x1fe01b84bf097a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(3,1927051767851252924138447939215366),(9,756671264831758421),(27,567520080482197589),(55,5841571674519511303467430418939912),(57,887303695062114436),(62,7305698876042572267655),(63,448179028941213893224546607156),(64,9408839390520346411162),(66,1013431426019328157),(68,8523224525002711048342),(80,1031427681043259561),(82,108312298430598),(86,100067639189659),(97,12819292332),(108,116560313417877),(110,495452590638030889),(115,25994192765705135744663556),(125,131398619496465),(126,391858251249393671),(128,846777347407716521),(132,51131451678741),(133,3691372576),(148,8228238735114278961292),(167,76472675441738631404036244),(177,77380587633867778487451857),(182,10773389486384832880644),(205,55617339886213689806479454),(207,626473225859542497703018864788),(216,70126220951332925597876358),(221,5963597944804898678079493922684951),(227,57128534157826009028796549),(233,70126220825214540153864254),(234,220455974060076),(242,1153061708313116847),(249,42041460300838040539006814173208412305),(257,3837386668333064380454),(259,30239925592079),(261,990910679573176468),(276,631425893006363295082123821237),(279,14315123785353289572356),(280,1842004136720449577),(284,9664077865),(296,631425893006340754539971584148),(297,100615448477828),(304,1121499673590669476),(321,68726725247027),(322,4501446951832280948759),(323,1819488887966720044),(345,136351858475049),(347,2576098779594782961546606078746642),(348,15089828512194930057237),(349,9408979015306290380975),(351,1135011022027194523),(354,76774980719648480066453646),(356,140202229817479),(357,124258908332187),(367,140203706269883),(377,3837138962656239214599),(378,6510329873),(379,140200551833772),(387,3837314625581896466439),(420,999917878962151559),(428,1062975419496824969),(438,76472675432724834878128175),(440,224306412503116),(451,468400752277250055),(459,120960709206164),(470,631425892784817697169792639124),(475,1035950524204638342),(480,1071978770998018193),(484,563003284902903825),(492,8523287575947384266902),(537,1013431976379195575),(547,232759024658543927256024277013),(548,5131994385304842159988531197517960),(551,52232909922324),(552,98966516178965),(553,5132068668660404439587100711616657),(554,4612109407376003186714),(555,9187550532977523703905),(557,1017935026519163058),(569,59380607868999),(570,9445872513898734067886),(580,1148555359436914863),(608,10847144917140509089798),(609,4649007398023202455628),(626,628941247698974383220416757902),(653,6789226077374068719740),(654,48851704946348715154568486831868002310),(655,309515236361275062287432040454),(676,9408961004756541432034),(677,1153058409375523029),(714,59243416400319521383055493),(715,1153061707239112815),(728,572024229798355023),(763,1153058408301519029),(771,69826370846779),(772,100617327526020),(777,9408969982265559056532),(781,247613700556319662654749818886),(801,8560329705973257527431),(808,9445881521098660233422),(821,213856219611140),(822,1126024163603177619),(823,216055242866692),(824,243207025469734916),(825,218254266122244),(826,50583239548948),(827,213858904293420),(828,222652312633348),(829,8523251547150365376681),(830,224851335888900),(831,7748447747163028619411),(833,3318025),(834,8744801638765108428936),(836,1040457421158785193),(837,9408668240540165546134),(838,3318037),(839,9408979012007419560093),(840,140200551858348),(841,3252503),(842,4058752127206894788649),(843,3320765255823988736044),(844,75866884406893704238850142),(845,55528894382125),(847,99515802632220),(848,68725651185700),(850,55919571480725637013626965),(852,76473302878739515617616004),(853,3252517),(854,855785096552456327),(857,55919497423524017543487542),(859,3252519),(861,3350823),(862,216057927548972),(863,213861052039244),(864,217707194990636),(865,216060075294796),(866,222105241501740),(867,224854020571180),(868,76472675441732034132869265),(869,4648863265240792809516),(870,76471531788648106408878230),(871,8523251547150365327510),(873,3252549),(874,3318085),(876,3187015),(878,3252551),(879,9408965480865357775005),(880,3318087),(882,222657145061452),(883,218259904036963),(884,217709342736460),(885,47832917008403),(886,3252585),(887,76171514145718916993065096),(889,9408979015306290381018),(890,468396903785209861),(891,1179680),(892,8523276329),(893,1843361),(894,77075810226508335091646633),(895,1013408883010084885),(896,1040457421158686884),(897,1130533264413204676),(898,139105066664108),(899,69218973125751846554730621),(900,468429891147571241),(901,117111210000518),(903,117112149942406),(906,139103321440310),(907,37480722248671019093557292),(908,1139534415078260870),(909,42041297915282863952277048821665562757),(911,1955562061588078952454),(912,68915560935102388437680265),(913,8560329705973257527465),(914,623977397139857511869121265812),(936,968383331761438748),(938,6494042131851214160008),(941,1026913082138239016),(945,10847185470977632165894),(946,6641395388264651079732),(948,4464580491881843695671),(972,136354743525417),(980,76169005104756330836492342),(981,36573843393999663182307350),(982,828761848849604741),(983,855785096552554646),(984,6936804533563372576901),(985,69827377741886),(986,51682885672982),(987,6383316631413488566420),(988,563009333223923780),(989,69825297276990),(990,8523332619641111781512),(991,108313439240333),(992,9408812373322977894598),(993,3837386676579804168214),(994,2576009637333004807194080471728132),(995,122610379243724),(996,1071984270166614182),(997,69827176489022),(998,1153061708313116883),(999,51682885394454),(1000,959353042293014660),(1001,67102209108169743096004750),(1002,77380587570808037050065044),(1003,34088551882774),(1004,1153061709319864540),(1005,50583374045204),(1006,6936791011218812985484),(1007,123709488226454),(1008,972894631594459269),(1009,118211795656837),(1010,1148557009912430812),(1011,495453140528439366),(1012,14563606612),(1013,16711884896),(1014,14563606624),(1015,1153058408301527209),(1016,113260906021007),(1017,100615448576132),(1018,9408979012007419617453),(1019,1148557009912398040),(1020,544996034964226096),(1021,7932847631706153353351),(1022,1148519072331514006),(1023,1148519072331612310),(1024,15637348452),(1026,1044962122311327910),(1027,1040450275608510614),(1028,1121520016703504534),(1029,572017632124526614),(1030,990910679573217485),(1031,1153061709319864508),(1032,1013406134768500881),(1033,122060287959175),(1034,1040432680804884615),(1036,1148557008301686972),(1037,75867068878839691840135316),(1038,837769048171552933),(1039,30240126828564),(1041,136903694680233),(1043,846777897163325587),(1044,959366236432547972),(1045,828762948696719423),(1046,455617248347862546894679744606),(1047,9445872513898734067869),(1048,9335025395928627650708),(1049,121510330744989),(1051,105015844151461),(1052,118761685926023),(1053,15301812329),(1054,9334881264245931221140),(1055,7010591510958125162646),(1056,140754200363221),(1057,69219120699700039325655188),(1058,1148557009912398008),(1059,138544975421525),(1060,1153058409375244457),(1061,972895730301034646),(1062,47834460618772),(1063,9187491976833297457287),(1064,69825498669118),(1065,67103352950426848959185046),(1066,1139534415481462938),(1067,139103053660317),(1068,46733808001044),(1069,1121499673590669445),(1070,468400752277233669),(1071,846777897163399315),(1072,117110136283270),(1073,55528894308372),(1074,68727664812061),(1075,1153061709319880926),(1076,3320765255821304053764),(1077,972894631258988692),(1078,125347882745897),(1079,335904),(1080,1318960),(1081,14832083066),(1082,1148548761763078334),(1083,8523849820),(1084,136901613240372),(1085,69822679760934),(1087,55528894382121),(1088,138554371514540),(1089,30225433125349140077887494),(1090,794641),(1091,1044961022799683748),(1092,5570469908),(1093,125347882672148),(1094,2140029502323630850052),(1095,77078245444448225459585062),(1096,1179745),(1097,9298203974172413624516),(1098,76171071437359852419358856),(1099,8389361715),(1100,139100905971886),(1101,3837377660034230853670),(1102,15905824890),(1103,2089311044680134223620899460161575),(1104,76170886956420413016080517),(1105,3691421732),(1106,3689754181594427990020),(1107,563009334029361188),(1108,828762948898160788),(1109,572010484829143110),(1110,139102919516317),(1111,9335097462319832735940),(1112,9335097462319832735908),(1113,1139534964633067667),(1114,4058752127206357917734),(1115,34088551882790),(1116,139100905914525),(1117,3837386693623106936873),(1118,9445872513899875238061),(1119,631425893780959848112539213892),(1120,828762948898046100),(1121,99516339626118),(1122,1126024165750956215),(1123,140204578291884),(1124,454892702644117542),(1125,8449491592453157101716),(1126,9334881264245931221125),(1127,8389607469),(1128,69827377856604),(1129,69822679785510),(1130,1139534965237235890),(1131,436895898602479645),(1132,1139541011611467950),(1133,8389361747),(1134,136901614182452),(1135,8389435484),(1136,15301845084),(1137,120411020517526),(1139,68727664844892),(1140,114905475416096),(1141,8191210155471317213334),(1142,67623656407062),(1143,563017029469773901),(1144,9445872513899271258316),(1145,846777897297813668),(1146,1040433780048076967),(1147,8449437548707872874653),(1148,1121496924677243028),(1149,563009333223923732),(1150,563009334029361220),(1151,103915996954781),(1152,68725986992196),(1153,1148548759614873695),(1154,9224371956933029675165),(1155,1148538865957093533),(1156,55528894308390),(1157,136903694672041),(1158,828761849185280148),(1159,9224227824150620029085),(1160,1121500773102297238),(1161,9335097462319832473764),(1162,69825297104947),(1163,572008833883758630),(1164,436900846605959197),(1165,60151070112832410555760727),(1166,1148555359906676919),(1167,1153061709319880894),(1168,105007051751446),(1169,30240126844950),(1170,136904768659640),(1171,8560320698775009263749),(1172,62870636653085369849487502),(1173,68725651185684),(1174,1126024165952250003),(1175,117110270566547),(1176,959367336481177747),(1177,109411541114962),(1178,8117553784115428565140),(1179,436896998315434013),(1180,46732801359901),(1181,999887088206897294),(1183,2751725585),(1184,67626274054214),(1185,76169374120719644240347284),(1187,572025878663061559),(1188,140754200363233),(1189,1153058409375260853),(1190,1013430876867526816),(1191,990910679572062229),(1192,8560262142083107954821),(1193,141304358969440),(1194,1126024166086426771),(1195,77380587575316034992365765),(1196,495453140528291910),(1197,4058752127208035762198),(1198,9445872477612233072813),(1199,7674633757517434462344),(1200,69827176489054),(1201,562996688168656916),(1202,1153058408905744568),(1203,1121523316177813670),(1204,66497856833787026402869393),(1205,8302007728900404797638),(1206,1040455223679320279),(1207,972895730301067411),(1208,1153061709118447806),(1209,495453140528439334),(1210,136904567357624),(1211,136904567431352),(1212,896317493198864519),(1213,139654017376430),(1214,8254824484),(1215,468430991934283783),(1216,8781695141208258961583),(1217,136904701575352),(1218,136904701649080),(1219,69521019982603231002017926),(1220,69825901404198),(1221,554003234286264390),(1222,9445872500154570481824),(1223,8389607525),(1224,571985728915503451014106456151),(1225,972894630654935133),(1226,1121523316177961144),(1227,8781474434586324025489),(1228,1040432681274720431),(1229,105014636109975),(1230,1044962122310688903),(1231,1022420481855627428),(1232,1022418282630906004),(1233,9408852906269715513494),(1234,8523224525002509566087),(1236,8191210148874247389329),(1237,68727664713757),(1238,1135011021691650204),(1239,8449437547608159715461),(1240,1076461478293684399),(1241,77078356174455570743861416),(1242,828762948898250902),(1243,76473819184913246393303190),(1244,562997787881611284),(1245,8560329700476370092167),(1246,7305658333200229924999),(1247,77380587534781988810170516),(1248,572016533284118576),(1249,1148555358832672879),(1250,9408668240540769550486),(1251,544992186539229222),(1252,6494006103054195196039),(1253,8338788611661828890771),(1254,954848892909928583),(1255,116558702747783),(1256,1121500773102297223),(1257,9335065929974743187604),(1258,562996688168853533),(1259,69827377872958),(1260,4612176960270029594628),(1261,1153061707238981804),(1262,3691421716),(1263,8449437547607555735699),(1264,9408668240540568223894),(1265,7859137233649826865285),(1267,63777626210742464689619076),(1268,77078356079878331516494034),(1269,990909030103941189),(1270,68726255165481),(1271,4361173682034490242070852326752391),(1272,9261305965378909757502),(1273,846777897163571333),(1274,1747442840008957956),(1276,314467903508082336221324943364),(1277,130307430383781),(1278,46733808017428),(1279,4612140932571918147634),(1280,1153061709319749822),(1281,131398888128560),(1282,572013784303329321),(1283,224306882363473),(1284,1130522268155822230),(1285,4058752127208975163433),(1286,9408965480865357799581),(1287,118209647976595),(1289,53332421550148),(1290,572010485097168925),(1291,572010485097603104),(1293,130307430523052),(1294,77380661294717436913385520),(1296,1026918033095172228),(1297,990910129817165981),(1298,1148536666665402566),(1299,3837386691973973729321),(1300,7969930302377627287687),(1301,9335025395928627847325),(1302,1148557009912176828),(1303,1148536666665402575),(1304,1139529467276443853),(1305,8117540287063797440645),(1306,122609976590540),(1307,14967038156),(1309,69825901404230),(1310,69822679752751),(1311,247725470047715335),(1312,7674638256169058181253),(1313,130299510718544),(1314,53199119357155448965890183),(1315,53332018831392),(1318,8523849829),(1319,8389361723),(1320,14429642884),(1321,69827176046639),(1322,9150431836806961201300),(1323,127008492937429),(1324,122060220833942),(1325,1153061709319749815),(1326,1139542110049312935),(1329,4612154448320146350157),(1330,468430992672219143),(1332,486445941273698340),(1333,3837386691975785865248),(1334,486445941273698372),(1336,9445872501803636400285),(1337,69825297104955),(1338,13429788191944442880044),(1339,3837377684775725842509),(1340,1071984270166999255),(1342,1153060609606778989),(1343,4685909891720273322016),(1344,108312969494662),(1346,30226281806164425760096260),(1347,68725651120160),(1348,77078319285482020820205758),(1349,127008023158934),(1350,105011884277854),(1351,968378385771675814),(1352,972895727079120967),(1353,468429892288651341),(1355,68725181653069),(1356,9334908288592877338781),(1358,972895731106373767),(1361,131400163344478),(1362,549710667369743584149977751590),(1363,8560329700476840444040),(1364,139654017458350),(1365,1130534363924848806),(1366,1824027674583752780),(1367,1783495277937418316),(1368,1004420928631717972),(1369,1121517267924459668),(1370,28412966877248267751669764),(1371,1148536114828992690),(1372,1148557009912430780),(1373,1148536114828992693),(1374,906210193905181372407999758382),(1375,563007134804607024),(1376,68725987065885),(1377,70126220933327874010955926),(1378,119861197504711),(1379,3984965149814424215629),(1380,68726725247067),(1381,118761685926095),(1382,8560262141533486194824),(1383,70126110225840184721842312),(1384,1044953874766020741),(1385,70126110225840185393381574),(1386,7969952822025031950483),(1387,69218973125751843936706610),(1388,9445881522747927675086),(1389,999917878961954951),(1390,118211661054084),(1391,69827377872990),(1392,66498484090639526938181777),(1393,7859141737249454276765),(1394,1468220762757849127),(1395,68726255427661),(1396,56628540227631),(1397,463901001544548359),(1398,7010591510958326538409),(1400,68010194880076613185478804),(1401,53332622876701),(1402,1153045214162182304),(1403,69827377815646),(1404,1139547610023657656),(1405,1148554809278398648),(1406,563010433540988976),(1407,1040450275608289427),(1409,75566202636138020875944082),(1410,9335065929974743072916),(1411,68726456885316),(1412,486445940870610961),(1413,53332488224785),(1414,69825901346878),(1416,3689691126247949647876),(1417,1062977070912282788),(1418,1121526065091354820),(1419,6457112614906776092808),(1420,972895731307823254),(1421,75263749797764388233715860),(1422,9187519006128649724039),(1423,69520245219352135872135336),(1424,855785096552300583),(1425,1121527164602982497),(1426,1153058409308528824),(1427,572008835561693263),(1428,8265136760400524206236),(1429,9187523510828929777860),(1430,125908847091925),(1431,136904768676024),(1432,136904567349432),(1433,70125003331081981381017632),(1434,136904701567160),(1435,1031448024491663570),(1436,9445872506202488479932),(1437,8449437547608159789189),(1438,7969961830873688367239),(1439,828762948696850567),(1441,59380540940324),(1442,1126026915805282482),(1443,990910679573217413),(1444,572010484829167645),(1445,8818543570815791923350),(1447,990910679572783237),(1448,1148545463832297679),(1449,1031443076219551892),(1450,70126147096801536703266948),(1451,9445872502353392214173),(1452,1153061708313141438),(1453,8560329700476840345736),(1454,9335178530960543547549),(1455,1062977070777933988),(1456,972895731106570390),(1457,1121518367436087446),(1458,1148557009912316094),(1459,140754200355032),(1460,972894631594926228),(1461,8560050449806849876005),(1462,9408879927867479834831),(1463,53330475032593),(1464,1148554809748234456),(1465,140754200338648),(1466,69827176546359),(1467,1153058409308528856),(1468,9445881507353825247377),(1469,999917878962176135),(1470,130307430326444),(1471,1121518367436087431),(1472,9187519004480523124904),(1473,999917328870719623),(1474,9445746397716005191837),(1475,69822679785494),(1476,9408970018003512787175),(1477,9445746396616224137297),(1478,5192923331458787924176897320853652),(1479,139102651064525),(1480,572017629976780822),(1481,118761685901447),(1482,1044962122512277639),(1483,549493036112338997),(1484,15101255815),(1485,8302034753247350726816),(1486,1031445275444158612),(1487,990910679572709523),(1488,16913375373),(1489,9224385467731911786650),(1490,1031443076219043987),(1491,1044962122512498852),(1492,8302025743848535875744),(1493,8523276336),(1494,1153061706366836926),(1495,1121523315305283753),(1496,60480119504937),(1497,9187519006129790566568),(1498,8560118009301034106919),(1499,1062977070777794597),(1500,6509953053),(1501,6510067741),(1502,70126220762165797121491079),(1504,999919528296767638),(1505,70126220762173494038659208),(1506,507945),(1507,1148518522240155798),(1508,1148557009912266936),(1509,9335065929974743187652),(1510,1148557009039925461),(1511,8523224525002509721750),(1512,29140078370836),(1515,1031424932129874068),(1516,8560118005452542083205),(1517,8523224517305122979973),(1518,71637415128356456358346950),(1520,8523395679932774531204),(1522,139654017433777),(1523,8449455565305607004329),(1524,47834460635158),(1525,1837528577726980174),(1526,1153058409375604949),(1527,71335183677961894102401192),(1529,1040457421293019305),(1530,563016480653590596),(1531,1842018980395655174),(1532,15101280465),(1533,9445881522748464226476),(1534,9445872513898734149806),(1535,69827377766429),(1536,3431477241615011209222),(1537,1013428677710069965),(1538,124809670992077),(1539,16617114660564635238629881849370001412),(1540,563000534513369133),(1541,16040902799),(1542,391858251249369095),(1543,3136189716049103593478),(1544,572017632325853246),(1545,139104932864184),(1546,140204444491960),(1547,4612154449420261695529),(1548,7932928714643804070023),(1549,12818186272),(1550,70124486754712069675851909),(1551,950360688592978068),(1552,9335097462319832539309),(1553,125908511531156),(1554,1071984270167023831),(1555,1130525566690705558),(1556,77077802650529023699435670),(1557,122604070322279),(1558,1148554809748234424),(1559,572025879065796695),(1560,563003285574426644),(1561,1013431976379072662),(1562,1031445275242807444),(1563,1044962122310951047),(1564,8744801644812892143752),(1565,8560320698774741164228),(1566,1121523865061089449),(1567,15906668685),(1568,140754199961769),(1569,1130524467044843668),(1570,9445881507354093748384),(1571,307037240588872628475169177628),(1572,9224227824150620070045),(1573,563003285439946772),(1575,138554371711148),(1576,628949710622483078592865738907),(1577,824258248953725061),(1578,544996034964398118),(1580,368672),(1582,454893802491289620),(1583,1837521980522930254),(1584,633901773084911518938060529812),(1585,454892702778163205),(1586,1148557009174143198),(1587,1153058409375260841),(1588,1153060607526084765),(1589,1153060606586691772),(1590,1148557008368713906),(1592,8117526774614909689990),(1593,999919528229519510),(1594,47832447107091),(1596,1918587496001439842308),(1598,9408884439712303276198),(1599,9482775003198496850098),(1601,1148557009912447198),(1602,26296165952668867930267652),(1603,9335178530961348853917),(1604,57179973738535),(1606,1040455223477985427),(1607,257522057164271571864060805156),(1608,69826371084375),(1609,3763487110841554223108),(1610,38386900045993434027507756),(1611,140204712927415),(1612,1022438075987951764),(1613,53332622811168),(1614,1121522215793647785),(1615,136903760986196),(1616,30829305680793252013326340),(1617,191870819483724),(1618,130857387729111),(1619,1071983720276615337),(1620,11342520336),(1621,81073589989720068),(1622,161079661477892),(1623,30225101070441715888963590),(1624,17531416839961858464342022),(1625,572017631654699070),(1626,222105040134176),(1627,99517815898244),(1628,999917878961954963),(1629,454892702778335252),(1630,8560118009301034123397),(1631,1071983716921057446),(1632,8744747577974843482260),(1633,71939646596761015184359593),(1634,8707908163811694452869),(1635,572024230133956687),(1636,103915929854108),(1637,846777347407683748),(1638,8560329705974398263431),(1639,1918587497101152796676),(1640,1783478785128718412),(1641,9187334333253415149718),(1642,68725181423645),(1643,9408965508355497320620),(1644,3763541157889266212870),(1645,463904850171043881),(1646,69827377815614),(1647,37782953658532082909397038),(1648,3837386668332997222408),(1649,4827785482278566801817606686490711),(1650,423386199232012307),(1652,136904768757944),(1653,121501739794500),(1654,855785096552554662),(1655,201764276387884),(1656,887277854189723746),(1657,3800484172986658979881),(1658,97318457409577),(1659,161082346160172),(1660,68726725238869),(1661,1153061708313141311),(1662,69825297104943),(1663,33551491928951996283306028),(1664,8523849836),(1665,69827377815607),(1666,50583374045252),(1667,4021845121114304888878),(1668,116004651442196),(1669,810742502202318997),(1670,3959857188),(1671,68725584339012),(1672,3556933651),(1674,4464575992130506661895),(1675,8523726907),(1676,143617668984422448746939432964),(1677,59380607877161),(1679,8389492795),(1681,855784546662424726),(1682,507949),(1683,108307734503444),(1684,77078319285482021759746238),(1685,8302034753247149424800),(1686,9445746397716004733073),(1687,563017031013433421),(1689,222109872152620),(1690,4685968447862754295870),(1691,4464575992130507022343),(1692,238716071769702406),(1693,1783494178157273166),(1694,15089679871965743341574),(1695,752161617890566214),(1697,554003234286264358),(1698,572014334193680422),(1699,14647106637931078631428),(1700,1783460090746355756),(1701,279253417023840293),(1702,468430992672546863),(1703,55529028624425),(1704,53332018634781),(1705,14647097629632178044934),(1706,1148557008301703358),(1708,57180980633648),(1715,69521425837986203972141206),(1716,1153061709319823535),(1717,53803323994527483543601180),(1718,37480242601799905253621788),(1719,382836208453361669),(1720,8389353557),(1722,68727664844845),(1726,243207025671061508),(1738,55528894341140),(1742,77078245408419437501218966),(1743,77078245408419437031456918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95435281a3167d 0x2cc4dc87350d3e 0x65c2d38c548137 0x35c4f9889903fa) (w 0x95419c867d012e 0x307406b40978e6a 0xf640d2857b0146 0xdc404b88a48907)) (q (w 0x1b0c36d86e50d72 0x144636680a0812f 0xc5c06b873d0146 0x1cfa008c3f70022) (w 0x12f404b8483066a 0x10741978735097e 0x1cd400883df07ee 0x2f3c28881ba812f))) (q (q (w 0x1a9404b80df082e 0x439a874304aa 0x12fc25e86e50d72 0x26c6b68107006e) (w 0x12f43ed83830972 0xf7c05983ff097e 0x18e41424097806e 0x144c39f85410a8a)) (q (w 0x16040bb85330a1a 0x38c33e83170e7a 0xbac3d586eb082e 0xc4c1c18371012e) (w 0x1fc05987db07fe 0x12fc25e801307be 0x34ec310407f806e 0xec2ff80e50d26)))) (q (q (q (w 0xdc3da83df0832 0x1ed41ef83ff0132 0x1cfc3528088812f 0xea404b409b8e6a) (w 0xdc1ef841915be 0xffc059851a812f 0x143c53b40e587be 0x1cd435280e48377)) (q (w 0x25e03f80970026 0xada072c3f90c41 0x336429d85df013e 0xea407287db08e2) (w 0xec2ff8adf11de 0xdc3da83df0832 0xec00d8d7c813f 0x25c3da83df0832))) (q (q (w 0x146c00940e580fe 0xa1604b807f013e 0x1cd215bc177174d 0xb640504285850a) (w 0xc5c3a1873d0022 0xea630289608023 0x4c14280110e69 0x1fc3da809f156a)) (q (w 0x1cd2008c6b3012e 0x26c35289f9105a 0x4c00880030e6a 0x1ed41ef841901be) (w 0x3943ed838300fe 0x1fc3b48097006e 0x2fcc4bd8ca68007 0xe00187328023))))) (q (q (q (q (w 0x1fe32085c50611 0x17fc30f88cf1a66 0x12f425f80978dca 0x29da04dc481006e) (w 0x329c2a8873d0a1a 0x169c39f81a50af6 0xe241bf85cb0b4a 0xf7c1ff80bf1ada)) (q (w 0x12fc25e84b90006 0xf7c1fd809b006e 0x77204dc0130e6a 0xc2204fc0c311d6) (w 0x36546998c9514a6 0x17fc477809681cb 0xa1601b84bd097e 0xc6a241c5af0b99))) (q (q (w 0x175c124801d01ca 0xfe4001893904d6 0xe0c35f86d10dca 0x35b401b84bd097e) (w 0x12fc25e84b90706 0x396142809b006e 0x16942d38ca70e7d 0xdf41c2873d0b96)) (q (w 0xf0c07d437d862a 0x1c6c1b185550e4e 0x1074007832f00be 0x15ec0d280df01d2) (w 0x30c45c819e81f7 0x17842f482a505f6 0x25ec17d8b4a833f 0x67c288c7230aa2)))) (q (q (q (w 0x1cfc0d2857b01f6 0x1c01888a51a6e 0xc4c25f84bd0c6e 0x54c06080b30136) (w 0x1d0c13184510946 0xf7c3ed873b050a 0x12c401b84b901ca 0x26c01b837d0006)) (q (w 0x34ea003c0130e6a 0xfec05c80c10ce6 0x111c1ff401387fe 0x1c00183df0f6a) (w 0xec60080028137 0x1c3da83df0832 0x315439f409b8136 0x1ba2072c187034a))) (q (q (w 0x1ed207dc1970d6e 0xf7c1fe8007088e 0xce2003c0030136 0x18ec37085df0a7a) (w 0x1474146828b0d72 0xc3a04dc4bf082e 0xbac51e820700de 0x6640dd888280df)) (q (w 0x1a0435a805300de 0x19bc1bf838b0d46 0x3046b686730cd6 0xbac46983ff0026) (w 0x12f460082471272 0x26c20e80e1097e 0x401b824701fa 0x4e00383df0006)))))) (q (q (q (q (q (w 0x14e45b87630c89 0x4a037c4c906f1 0x1c3b480370972 0x91c17588828027) (w 0x12f425f8371062a 0xae41fd80370002 0x4c1fe80b901fa 0x1da4001800707be)) (q (w 0x9543924001800e 0x23fc0618aec8007 0x1e12a8279121a 0x1542009c58319d1) (w 0x4c3a0403792f6 0x26e25c873b0002 0x197c0ccc4450fdd 0xfd41bb85c08377))) (q (q (w 0xba142c5ed0cb2 0xc5629b82b99742 0xa121b8c0070e65 0x26c40d285150cda) (w 0x271417b8cd70006 0x24343a28613075a 0x10441fb825517ae 0xdc422884b10166)) (q (w 0x1d0204dc0b30136 0x37c3da42858002 0x26c05988c106e3 0xdf610f897a8137) (w 0xf645e78cbf0546 0x26c399438b834a 0x17b4055800e8137 0x23fc08043ad8a2a)))) (q (q (q (w 0x1fca080c2fb0186 0x1e00380c7019a 0xa1400381011221 0x73c1ab8554800f) (w 0x206c1d641018bf2 0x30a1d6c19d034a 0x252a0e3c29b038e 0x14542f686250b06)) (q (w 0x15e4080429b84aa 0x3c4d880ab0536 0xc15e8899106e 0x95413c8bd7053a) (w 0x2f5c1d688f902ea 0x23e40ba825504f2 0x20dc2c181ce8007 0x27440d1803f057a))) (q (q (w 0x95447c82790006 0x28c0e380d68007 0x40442d800e8203 0x4060518255053a) (w 0x17d206bc3f701ad 0x71e2c180130cca 0x1d0c1ef89630e5d 0xc080819d1132)) (q (w 0xfdc14280070136 0x26c42d80d68137 0xa1400380030146 0x26c05189cc8137) (w 0x1c14283f70006 0x9e444c89428007 0x226417f81c68137 0x3a06bc911136a))))) (q (q (q (q (w 0x5bc28a81dd1396 0x35c42d82610142 0x26d415081a30136 0x1c00180891222) (w 0x502001c255050a 0x1b408c40079816 0x35e2c18bd880db 0x15e43e4837d0e45)) (q (w 0x40615085e90546 0xd8a001c0030e65 0x5cc48941c7869e 0xaac15387668537) (w 0x2832001c0010006 0x2aaa1bec1dd118e 0x6842bd84890b72 0x18b41c88506875b))) (q (q (w 0x182c32e84d511e2 0x12f626d837887b3 0x291225fc4b90f69 0x169c4c5405580aa) (w 0x147648981dc8a0f 0x1082291c57b1779 0xd145674421865e 0x267c28e453b8af6)) (q (w 0x744108889917ce 0x23fc1be451d839a 0x14cc440853086fb 0x28b42d08ab88a7b) (w 0x19042d285508a8b 0x14760bb851c8b43 0x324a241ca530905 0x7842e645c5807a)))) (q (q (q (w 0x8940ac8bb48beb 0x162457e8b430a86 0x1d1439f85a70a1e 0x664330873d0e86) (w 0xa142c181bb130a 0x148e02c85228377 0x188a302c0b307f9 0x18e62c4862588ee)) (q (w 0x1cf40dd873b0e86 0x297410b81c88c77 0x268413f84571132 0xdcc19687bc8cdb) (w 0x155410b8be51552 0x1640d38815068a 0x3c34f88268d27 0x1cbc16c87b10d26))) (q (q (w 0x160c1fb8b490d47 0x12e458646a58c6e 0x2c32359c2eb0d63 0x1acc39f46b785d6) (w 0x196c42446a58d4a 0x1a94366c7450d73 0xc39a873b0c76 0xe0dd82850b06)) (q (w 0x9e413f82571039 0x15231dc8ff0377 0x160c34946a5847e 0x1b461ad86ee8d27) (w 0x17e40bb88cb1342 0x1b4415b46e38b06 0x150a15bc5830a26 0x337a368c5ab0326))))))) (q (q (q (q (q (q (w 0x1c6e30086ef8b1e 0x1cec23b86050dc5 0xa1400983df0e86 0x19840cc46058006) (w 0x1c9625c89188dc7 0x277c34f81490e76 0x1d8e3a2800f0e4e 0x16402f80610dc6)) (q (w 0xc302851d0d72 0xde2302c2850b06 0x1cca3b3c4910942 0x82432046058c0a) (w 0x17441d285cc8413 0x1da62de8658874b 0x430282ad0e81 0x197c2c189488c0b))) (q (q (w 0x1eae2518b848f2b 0x12f2302c6050e65 0x28ec39f44bd89c6 0x263c2ff87448f63) (w 0xcbc20c47bd8cbe 0xda41d7834e8fdf 0x16942aa480386ca 0xa143de8742902f)) (q (w 0xc9429b47bd8e7a 0xae440dc58102f2 0x1cd215cc179064a 0x30c669481d970e) (w 0x209615580129043 0x91c17580e31105 0x27f2413c0b90e6a 0x277439a482d803a)))) (q (q (q (w 0x145c0da881d104e 0x1ef441287450c0a 0x24023dec2850cbe 0x2076123847713fe) (w 0x1ed414683a70b89 0x19a22e2c3df083a 0x11dc43b48258f7a 0x20de12385c4906b)) (q (w 0x2f3c151864b0f91 0x5345854849834a 0x1ef63de873a90b7 0x1cf240ec81d0e69) (w 0x22063de887d8c72 0x2122452c979001d 0x22043a148498af2 0xdcc1c881c69103))) (q (q (w 0xc9440d8bc3112a 0x3bc007817900be 0x15fc155841101d2 0x14cc192800e838f) (w 0x1ffc35685e904ba 0x1d14345817305fe 0x71c2bf82ab106a 0x71e41288810f7a)) (q (w 0x11dc0da83350a3d 0x1a2e30280b9048e 0x24ac06080b9106d 0x1074345881b88ee) (w 0x145c1ef87351256 0x1ef423b81c71102 0xa3241bc0df0c0a 0x1a2c20e4895830e))))) (q (q (q (q (w 0x181423b892b07be 0x147e071851e8d17 0x2e412381b50d16 0x1a2e30284771256) (w 0x50c07f8075001d 0x1840a882b9027e 0x239442d872691cb 0x1cfc59186490c96)) (q (w 0x1cbc3a280b30d16 0x1cd446b89471256 0x71c3de8477106e 0x145c412860507be) (w 0x2f0a0e3c7431102 0x2406d47bd8aea 0x1a5a412c0a301ee 0x17e241bc48108e2))) (q (q (w 0xbe447548818afe 0x23ae17d82a491cb 0x662477c1a50022 0x244e14281c70556) (w 0x1cd45c38a4d104d 0x277430281b50e8a 0x212413c6050e6a 0x2bd4284850507aa)) (q (w 0x43f684d502a6 0xf7c4ea872f09ce 0x244c4138605038e 0x13545c240858e86) (w 0xa140e38c40904f 0x181440e873a838f 0x1cd4345873e903b 0x206a345c81d0e76)))) (q (q (q (w 0x91c49580b90a3e 0x14e439d84770e6a 0x18140da881d0d16 0x2163a181c7010a) (w 0x6943918357039d 0x6660cc8770838f 0x147e19a833110d1 0x205a0cac1951119)) (q (w 0xf2c2e7468b865e 0x2a1400e83fe902f 0x8ec187481b84d2 0x2e52434c14d103b) (w 0x1ec04949138b02 0x1ad417580529233 0xc5c1ff40538cde 0x8fc11e81dc927b))) (q (q (w 0x25e667b816a928b 0x22324c5c3350839 0x2c224d3c2e505d2 0x6d402949b98476) (w 0x1126255844880a7 0xbac62f85ad1965 0xb9414349c58cfa 0x1a3e251868e850f)) (q (w 0x9aa4e5c59b101d 0x18b230dc9fd0c36 0x1c0e2cc831f0e06 0x2144e6c6610e75) (w 0x196c3a249e5850a 0xa144f284b913ef 0x27f63da89f9810a 0x18144fc83df088d)))))) (q (q (q (q (q (w 0x3fc08f444793fa 0x5c41e8800f10ae 0x8fc02a81d1012a 0x1c9c0a8806100d2) (w 0x20842c182db05ea 0xa1404282ab0e5e 0x1cd44f28b4913f2 0x196c3a289fd01be)) (q (w 0x14a02ac285010a 0x27f407080e30182 0x2c34302805513f2 0x27e602a82eb13f2) (w 0x24f649e89c507f9 0x38c07089f907be 0x206c4f2805513fa 0x181412383df13f2))) (q (q (w 0x1544fe80e101c6 0xa14042865b0e8a 0x1cec3d5872e80ab 0x425884b90fda) (w 0x181405f8055010a 0x1fb42c185f2938b 0xa144fcc00113cb 0x38c02949fd80aa)) (q (w 0x271405c80c1097e 0x27f42c18c670e6a 0x2c343028055050a 0x160c633873505d6) (w 0x14e02a8285138a 0x1541428c410e69 0x38449e881a938b 0x91c4fe84bf01c6)))) (q (q (q (w 0x18141ef8053138a 0x206e45c863080a7 0x24f639d868f08a1 0x1bcc15d848f17f9) (w 0x320a379c60b1402 0x215c4fec4e30b6e 0x1cbc6b488b90c62 0x235c3a2860b0e7e)) (q (w 0x15402989f907be 0x27fe3028085050a 0x276a029c0530e89 0x5440464a0d89c6) (w 0x320c3938c0b00c2 0x7bc0fc84e310b6 0x18bc2a2846910ae 0x2c0a508c60b0c62))) (q (q (w 0x172a50cc0ad01fe 0x46c0a887270796 0x18b42c3839b1432 0x138c2d2837910ae) (w 0xc045b2891f09b6 0x182c28a8a111172 0x215c2cd8a0c9433 0x182c45c86310c5e)) (q (w 0xde442b8702941b 0xc045b284db09c6 0x88448f4703941a 0x43441283010276) (w 0x284450c88b9022e 0x14c39785830e06 0x27e446b89ff0a72 0x98c1ef841107ee))))) (q (q (q (q (w 0xa0402a8285010a 0x1f12029c605138a 0x38c4c5405582be 0x7742dd8378810b) (w 0x4ee1758cda821b 0x16ec1de83bf0589 0x8842728966850b 0x13962e1821d043e)) (q (w 0x1f1620d80df0335 0x182c32983bd1401 0xa1614284e4904b 0xa8a272c5771291) (w 0x15f44a4498b843a 0x22644e589da9293 0x7724e2ca010602 0x1aa429949cb921e))) (q (q (w 0x60429946a98a5e 0x15b43ad49db864a 0x27e62dc85508eb7 0x1d724ffc56d0e61) (w 0x5e4380475d8ada 0xdc2a94a0d864a 0x26661228998806f 0x284615281ab1395)) (q (w 0x27e250fc5610f2d 0x22ba4fcc1dd11ea 0x16429d48af863e 0x28460618a108a77) (w 0x29a251ccc4903b9 0x21143a24a3d8abe 0x29946be4a45855e 0x6e40618b209493)))) (q (q (q (w 0x183424b86329497 0x29860c3868a94bf 0x1d1217cc2f90d21 0xf4464469193fa) (w 0x232611b88ab1926 0xe7c348873d0e76 0xf7c06080b906f2 0x1a461ef83fd0a72)) (q (w 0x2ae44fec5871479 0x299e0b0873f0e8a 0x143c09d8a490f69 0x30425c873f0abe) (w 0x299e5338a498e76 0x1cf2534c1f90231 0x336c39a4a6794ce 0xde441282e305ee))) (q (q (w 0x299c16d873f0e8a 0x125c25586910fb6 0xf440474a6788d2 0x2926524873c94df) (w 0x12ac34887db14ce 0x22e224bc469092e 0x35a445c46918b72 0x173253bc63114cf)) (q (w 0x4ac08d4a7b8b0e 0x1a4448f8c83026a 0x18c431688f10736 0x4ae05987450c16) (w 0x23241e285ad0b9d 0x1cec09ac569046e 0xf7c29c873d0256 0x18b2095c0b90182)))))))) (q (q (q (q (q (q (q (w 0x1cfc3a2860b13fa 0x125c445812b02c2 0x222c0958a490e7a 0x16e45fd412b892e) (w 0x1e3c46b874e8737 0x114409583df10c6 0x2634037412b8256 0x1be0a987ab15ea)) (q (w 0x4ae0958497888a 0x1142348c5c1123d 0x13d2095c88b0256 0x4ac398474f878a) (w 0x23c10a82408257 0x30c3674241812a 0xf7c607841a8d9f 0x1eaa464c4b90f57))) (q (q (w 0x353c09a88ab066a 0x2e406083df0972 0x27dc39e86610e76 0x4ae398812b1116) (w 0x52c09ac7030e5d 0x11e409a47ab8afa 0x15f43a287ab09e6 0x1d1452d8a44826b)) (q (w 0x4d609a84b10afa 0x4d43d5c7ed16e5 0x30c51c41358256 0x4d248fc6330b36) (w 0x12ac316413593ee 0x2c8c39f49fd8b32 0x22aa51cc5a50b4e 0xf7c30d8a458076)))) (q (q (q (w 0x12e428b83df0836 0x4ac09a87ab1a22 0x2916522841a8c37 0x12e41ef82811192) (w 0x23245d587349193 0x992524c731046e 0x29243d54a8380aa 0x186e09a812b0c36)) (q (w 0x34e23d5ca391821 0xf7c52287ab05da 0xa145914a398972 0x1cec51c8730948b) (w 0x51c5224a398cc2 0x4ec18680df0e7e 0x18dc2088735097e 0x29164648661046e))) (q (q (w 0x232452282eb0e69 0x198439d8a390e62 0x1ccc09581350c36 0x4d65338c608257) (w 0xb7230dc8250d21 0x58c3164691857a 0x23260d588ea82c7 0x260251cc2471271)) (q (w 0x4ac3a04a458b72 0x299e2d48cfe9493 0x12ac1eb806b0739 0x992255c599063e) (w 0x3fc06d4a8582b6 0x227e68b889e952b 0x118e057846307e9 0xb3612d88c5059a))))) (q (q (q (q (w 0x25b2013c02700e5 0x135c63940738872 0x278e12a89e292db 0x22ea044c2a70111) (w 0x138c04048bb8abe 0x2a6e2b089c08103 0x305a54fc56519c1 0xaac4244aa18ab6)) (q (w 0xae602f82b89093 0x279228dc2a70a35 0x15ec0e34aa98bde 0x80e0c98202838f) (w 0x1a6244dc55f1135 0x18422446998bca 0x2aae1d18b268893 0x1c0a336c2ad0cd9))) (q (q (w 0xb6442f47038afa 0x14b40fa8b7c90bf 0x179431985eb081a 0x34413f84a904f2) (w 0x19844b2452d85b2 0x29c65ab8a7092cb 0x1bca352c1510d49 0x15e433646f38cba)) (q (w 0x1c0e32d87028cdb 0x2cfa48fc8b9123d 0x19842724ab5835e 0x16dc27188669573) (w 0x280415d8bfc95db 0x11a426a82288577 0x11e4417872e8453 0x196c3ed882f88d2)))) (q (q (q (w 0x9c429b4aef8c16 0x2bd62cc831f145a 0x1fb44a4822907f9 0x196c1ef8aef0e76) (w 0x2712114c12b0e8a 0x2bf639d8aef89aa 0x1a7a580c5771295 0x2d24397883d156a)) (q (w 0x260a55ac2550552 0xaa41148ab50fda 0x158c3e249838256 0x1cfc15484b907be) (w 0x1fb457c873a956b 0x4ac1548983156a 0x16b432249838452 0xffc18b867d18be))) (q (q (w 0xffe25c83df07fa 0x51c186c2370619 0xffc39e8b23050a 0x12fc06f80e301c2) (w 0x18dc2088ab90e76 0x281439e428585d6 0x1fb42f943ff8e7e 0x15f4175873f0d62)) (q (w 0x260c39a828507fe 0x1ac439d4ab58452 0xa1455a86610e7e 0x8a44c1873505d6) (w 0x32b40b442298e62 0x260e1558734850b 0x22e43188aed10ad 0x182c32d872f1ad2)))))) (q (q (q (q (q (w 0x1ccc3a2873b11ae 0x156c39e4ab587be 0x235c029872f0e06 0x1ccc3a2873b0e7e) (w 0x235e11483df156a 0x235c27386611551 0xa6c0ee48d78452 0x2aa648f85e10c1e)) (q (w 0x139c3308c670331 0x35e0bc80d68333 0x12e431b83710715 0xe2e23487da86e3) (w 0x1ab407480d7001d 0x75c17d819d1042 0x2d24397838b1552 0xdc439f855b0e7a))) (q (q (w 0x1cd44c1858300a6 0x1dc43f68c3c81af 0x160c4c1819901ae 0x17ea06bc8d70452) (w 0x277406b4199939a 0xd6c29b40d78e66 0x35c2c186cc8717 0x17c3b147db8452)) (q (w 0x1a8c39f476380b2 0x1cf4302855b1692 0xab435c826307ee 0x147403087628c0b) (w 0xab42c186b90c0a 0x1fb40cc460589ce 0x35c15687db0c0a 0x2dc206bc2290b06)))) (q (q (q (w 0x14420ccc7451002 0x17c54a4229834a 0x7d40fc81cb023e 0x67c6438a1103de) (w 0x69411485e10bd2 0x23220cfc1530946 0x67c11488b90bd2 0x1794152419f82a6)) (q (w 0x35e06b874083f3 0x18ca114c8e513f1 0xed42e145118bc2 0x13403e83670aaa) (w 0x27a026c345034e 0xf0203ec0c31352 0x32aa1dac4e30b6e 0x158c0dc4605802a))) (q (q (w 0x16d667785b48d47 0x1cba3b1c103027d 0x2cc41e87450e4a 0x1f6e0a5872e8e4b) (w 0xaa441e873b0e4a 0x1c9609580d70166 0x13da410c04106c5 0x259a46bcc5f140e)) (q (w 0x33aa4d4c345035a 0xb640a881f3062e 0x1cf45a4872f18f2 0x26413180b307be) (w 0x21a439384bf01c6 0xbac3d541f385d6 0x1cd40f987350e8a 0x4ac392873b0e8a))))) (q (q (q (q (w 0x12cc46b41f381ae 0x1d02392c7b5096e 0x26cc39a41f383e6 0x6c2b488be8f57) (w 0xde245fcc850e7a 0xa2a46bc57716a2 0x196c46b861b05c6 0x9f412285e9117e)) (q (w 0x28b42a281d703ea 0x41c16c8c69101e 0x1eac32d82630166 0x52c33c8cb48a8b) (w 0x264071872f017a 0x2d940c68920901f 0x13cc39284b10cfa 0x1cbc05e80b70296))) (q (q (w 0x203c32d860b105e 0x12f20c6c7ab0a8a 0x200442289c515ea 0x292406b818d0a2e) (w 0x63639881f30cb6 0xb340ee85731489 0x1d020f9c2f70a26 0xc043b4418d831a)) (q (w 0x1ec537454589c6 0x1cea392c0690cfb 0x16dc2a4418d831a 0x304a3b4c5130ae2) (w 0x1cd4095818d0552 0x1cc455c83fe8f57 0x1eae0c687ab0e8a 0x1eac0c686611291)))) (q (q (q (w 0x31942d280dc8f57 0x2ae439e873f09aa 0x2bbc39889b30e6a 0x63409587ab0cc2) (w 0xe433840dd8e82 0x1f2a095c95b0a8e 0xcf41da418d9a86 0x1c9c09a8857076b)) (q (w 0x1cec22880b310d2 0x5444348726826b 0x1cfc39d8451026a 0x156c50c413581ae) (w 0x2cc1fb84110a72 0x35c39e845101ba 0x1cfc42b8a768f57 0x1eac09a82e3104a))) (q (q (w 0x114463387450c16 0x3742c180d70e76 0x29cc360413593ee 0x19cc5d582330456) (w 0x26407187330182 0xbac25c87ab897e 0x3742c18c670e6a 0x156c39f47cb81ae)) (q (w 0x1cd4155844706e2 0x1eaa223c0d701ba 0x12e43e5844705d6 0x35c39e873b026a) (w 0x1c44586856e826b 0xbac25f80e317ee 0x1ccc06b80dd036a 0xcd433844478972))))))) (q (q (q (q (q (q (w 0x12e41ef88ab0f6a 0x1cd44c183710e7e 0x2e40608745088e 0x1144399870300a6) (w 0x4d406e851701ae 0x125c22841358e76 0x4d606b81350cc2 0x1cba1b8c0dd0d9a)) (q (w 0x3a223c85f1692 0x5d422381770d26 0xab41fb873f0cda 0x160c35c80d70166) (w 0xdc439d80dd026a 0x3a1b8c0dd0b06 0x277c28e832500b2 0x156c00144479196))) (q (q (w 0x98c1b884470e7a 0x160c06b80b3055a 0xab437180dd026a 0xe3a080dd026a) (w 0x234a06bc8990375 0x76c4fc40dd9942 0x1cc42b2873e826b 0x245c53086448377)) (q (w 0xde21b8c4b91156 0x22e40f9859b14be 0x154a0f9ca450c16 0xf3c5d444478fde) (w 0xdc61758370892f 0xc25fc9ff0001 0x1a4e1a2800e8cdb 0x1ae63ce855d0f45)))) (q (q (q (w 0x169415282e30c89 0x37c2a985550bd2 0x12e4455841b065e 0xdb60a9836c8d9b) (w 0xbac12380fd1105 0x1cbc34f883c8dc7 0xf7c1b887348e07 0x287a388c0010ab2)) (q (w 0x178431847ab8ace 0x1f2e41d80008f6b 0x96c4fc47ef8006 0x69417b829d0bd2) (w 0x20f610f8010901f 0xa046b582a503e6 0x2fcc65383b9034a 0x9a44fc876a83e7))) (q (q (w 0x11e40f9824504b6 0x14bc1fe81590b32 0xc4c06f86cd0e02 0xfdc208884d17d2) (w 0x144c14d81a507be 0xcbc00180010ab2 0x7ce3f7866d17e6 0x7cc45fc5610e7d)) (q (w 0x7ce39d80030002 0x215c3a28a451551 0x232e5f98ca70772 0x15641ef81a50d9a) (w 0xc3f7866d0002 0x1cec2b0873f08a2 0x7ce001800103e6 0x564399881f0e69))))) (q (q (q (q (w 0x207e42683130e02 0xde400783f3120d 0x283448988af10ae 0x1144388874516a2) (w 0x19b40008559103e 0x1fbc289800303e6 0x22fc00041f38e76 0x7ce00181f30e23)) (q (w 0xc4c380815904d5 0x1c063f7866d109a 0x1c0422886f3033d 0x7cc000855907ee) (w 0x10642588be901be 0x1fbc3368bf3065e 0x23ba0cfc00307be 0x28341a286370c12))) (q (q (w 0x2fa406f819f0eca 0x19b430c8bf3065e 0xa040f984e70fde 0x67e0018001117e) (w 0x3f4251836d01b9 0xf7c39a84510e8a 0x14e40cf81f3036a 0x1fbc33685130536)) (q (w 0x2cc00180010ab2 0x37638080c10172 0x1c0406e81351279 0x144c14d81f309ce) (w 0x42ac87ef0cda 0x2e1a06ec7330006 0x37445f413581be 0x1a2206ec0030002)))) (q (q (q (w 0x19b43f780dd1a4e 0xc00088bf033f 0x2cc5eb873483e7 0x1fbc33680dd06db) (w 0x1cec1b887448c13 0x42ac83df0c12 0x1cba0f9c1f30006 0x27e431482590dbe)) (q (w 0x1cec417800f08f2 0x5dc2988a0d1226 0xf7c1fd81f30c16 0x144c14d86890626) (w 0x156433680dd0fde 0xc38880030002 0x48c408807083e7 0x1cbc0a9814f05b2))) (q (q (w 0xa6c0f982eb0212 0x5dc2ac85131162 0xf7c05983fb08d2 0x67c1b686890626) (w 0x2834001800101ba 0x2bf2038c66d0fde 0x1c427387450cba 0x1c443f780dd03e6)) (q (w 0x19845f640038006 0x37630688f080e3 0x53e399888b0e61 0x7d431380291635) (w 0x221c420852f0d52 0xa4582419f8642 0xc84443843f0d52 0xde20f9c5130ae6)))))) (q (q (q (q (q (w 0x67a1b6c493094a 0x144c3a087370ae2 0x20c20a7c003029e 0x26f2252c0c907da) (w 0xa4207460980ae 0x19b619589270c53 0x1f62354cd33061d 0x182236fc60b117a)) (q (w 0x1cc2304c1af068a 0x182400746f390de 0xb6c4988123019e 0x1cbc39380690952) (w 0x51c0a5814d0d9e 0x182600187370de6 0x48c45c899904cd 0x3c2548063019e))) (q (q (w 0x3bc074872f0e4e 0x1bcc0a3814b029a 0x1ccc39b82b50c12 0x53c39a80030bde) (w 0x18c0678122829f 0x1b3e03d81428c13 0x1c062898573110d 0x1c460f381e10ba1)) (q (w 0x9ac0b081f30e79 0x53c39d80030e6e 0x319a0a7c7310e66 0x212408041f38af2) (w 0x772080c1a50556 0x2dac13542138426 0x18c02d808c8ecb 0x1c8c5a386928fdf)))) (q (q (q (w 0x1a4e2f485eb04ba 0x18ca408c2331a65 0x5640e581ef06da 0x1f2413489f90b6e) (w 0x69412285e904b6 0x207e0d28bc70c16 0x20be2898179124d 0x16942aa87c91235)) (q (w 0x17543dd863f05c6 0x265a366c4b90d9a 0x1f2645c85b9047a 0xe6a41ec83d194d) (w 0x126c32e868f0dbe 0xc2c40883108737 0x197426a82ba8d1f 0x16402642bb8c16))) (q (q (w 0x3a026c57b01de 0x1082252c0cf094a 0x18428183670962 0x1cbc0a4872707b6) (w 0x13438c8889094a 0x10fc2bd81470936 0x18dc39a80030e6e 0x32a40e544218e2a)) (q (w 0x9ac112823b02b2 0x1cd42bd81a50622 0x10860a787330842 0x2f2c1bc80a51745) (w 0x15442f085e7180a 0x125c02685c30e32 0x15ec21f86931192 0x1cdc24d81a5028e))))) (q (q (q (q (w 0x13631b80df0006 0x1a4c15282e30615 0x694026857b087e 0x1cdc24d814f0e6a) (w 0xa92026c0df0006 0x1b7c16e82f704b6 0x1d1432e88190736 0x126c21080df009a)) (q (w 0x1cdc0a78735034a 0x15ec366404d8006 0x92413342dd834a 0x207c05187f28737) (w 0x1cd4305860908a6 0x232c3e4872f0952 0x52c393872f00c2 0x1cd40d28147029a))) (q (q (w 0xc42210c57b0e8a 0x221439380610eca 0x114e2bd8735034a 0x20bc489892d001d) (w 0x114a304c57b0a26 0x1cdc39a82dd0842 0x53c026873b0006 0x17a414e404d8e66)) (q (w 0xcbc2d282e30aae 0x106c20f880b0f76 0xb761ed8368829f 0x2102210c5771249) (w 0x1c0439e44538aee 0x1ccc4ee804c8e2b 0xa3401e841e809b 0x12a440d476581c6)))) (q (q (q (w 0x1fce32d84528f93 0x16862f085fd0b41 0x1f52408c43f1739 0x12a4418840f12ae) (w 0x1c8c1a9840c8fab 0x17f45518ce29037 0xc4240fc5e10bca 0x2a3440f48318476)) (q (w 0xf74223481f8bfa 0xe542068c990af6 0x111e254862d11e2 0x111a193c32706f1) (w 0x69440f86cd0aea 0xbec3e444478972 0xbee25c881f1322 0x1a6420680e90e15))) (q (q (w 0x6bc0d587c90bc6 0xbee25484b905f6 0x12a430683eb1209 0x5840ad8c068d33) (w 0x15e40808c668e17 0x11045bb89be8203 0xd1438747c98cc2 0x110c1b383690812)) (q (w 0x2674007470f8aee 0x103c01185e707da 0x15dc221870f0812 0xd44321800e8e1f) (w 0x1c3c19185e707da 0x1c3e2bb840f0812 0x1c2a15dc49b0575 0x20443ea470b848e))))))))) (q (q (q (q (q (q (q (q (w 0x1a4a3eac4a9087e 0x2f1c2f485eb1036 0x88a349c1a50af6 0x68411e80790602) (w 0x206e0a886c90b72 0x32641ee89330e45 0x3bc0078323081a 0x12a42bd869301d2)) (q (w 0x207e18e840c8d27 0x1c3a424c90f11b1 0x1bec24b470f8886 0x2c141f5831d06f2) (w 0x134059843f0812 0xc39b873b0936 0x19ac34380c48df7 0x19ac00c82648cd7))) (q (q (w 0x111c15a82fa9117 0xc39b804d0166 0x28541e286e485f7 0x52c3478c9b09ea) (w 0x1bac3b2888a888f 0xbec39a824705d6 0x13433384470e5e 0x12e427387330006)) (q (w 0x1c5217dc7450df6 0x3392223c15902c2 0x54436446fb87ce 0x35f41f3841a8d93) (w 0x1a2c45547158cd6 0x21ec3dd8645030e 0x2ee2345c2eb0972 0x22ae397887b846e)))) (q (q (q (w 0x1c3c61e84a90e62 0x1c3e2bb87c90e76 0x1c3c39a82470d15 0x17bc39987e90aee) (w 0x1cdc17d87c90e76 0x1d1402680b30006 0xc15d873685f7 0x12a440d42bb85f6)) (q (w 0xe1436a83188d17 0x92429385250d8a 0x72c0ac82650bb6 0xc2c11282010466) (w 0x1cbc05d814b0622 0x221439380610d26 0x18240d2873d1076 0xc39b80b30af6))) (q (q (w 0x12dc19c43858c16 0x26436c841b083a 0x144655868107ce 0x21740dc81bf006a) (w 0x27fc2238885046e 0x14e41c283398e62 0xaec39d8733009a 0x1d04001873705f6)) (q (w 0xf9e3458890870b 0x89411d8ca903a1 0x52c132831102b2 0x1ccc2bd83e70e5e) (w 0x2cc29c82b10672 0xbec0018737009a 0x1cd412382bb0e76 0x1363998741070a))))) (q (q (q (q (w 0x1cdc02687f305f5 0xf0c68d404d8006 0x18b428585870563 0xce603a808e8577) (w 0xe161c683b306f1 0x27aa1f3c0e3147d 0x182643187090166 0x1a06384894f04d5)) (q (w 0x1a2e24983eb080d 0x1a4e0c7892116c9 0x1cc439e81611685 0x6b41a585568dab) (w 0xf3c28041ad8b76 0x170432b434b887e 0x352348ccc90d22 0x45c3ea46d98146))) (q (q (w 0x140208bc43f131a 0x2f2a387c43f07aa 0x126c5c647c98bc6 0x14ac3e447d58882) (w 0x1c424d8b390c62 0x28c447840718882 0x11f623e84f68a57 0x1c523e4c227061d)) (q (w 0x29c439947f390ba 0xbb43e4481b8e5e 0x1bec1778a828f93 0x152177c24707ce) (w 0xbbc13283e714e6 0x1daa02ac2470df6 0xbbe3ce87610c12 0x1f3c00d83070ce1)))) (q (q (q (w 0x21fc13585dd0496 0x15602a870902c2 0x1f6431685e305dd 0x1ccc36a873e8497) (w 0x1d6c1258587009a 0x92c538872e8497 0x1d62125c6f30296 0xf1c52d869705ca)) (q (w 0x8dc10087610466 0x13dc25884b70966 0xbbe188830b09e6 0x8dc18482e31049) (w 0x52c1b687470eae 0x92c23484a905de 0xbbe64886e48497 0x29fc188868f0b8e))) (q (q (w 0xc1e25c84f51936 0x12e440d80550e79 0x1d6c39883070296 0x31d433540558496) (w 0x1bd412383e7031e 0x19aa125c18f13ba 0x17f453e43078df6 0x25842ea87c48bbb)) (q (w 0x6b60d683788c13 0x195a0f2c5bd03c9 0x16642e685a5097a 0x1cbc25487d90b0e) (w 0xc24171814b0e8a 0x181225ec2370ada 0x2a7c4bf81b918ea 0x182439f4605831e)))))) (q (q (q (q (q (w 0x1cd453882fb056a 0x18dc25c8bab0e5e 0x1cc411b856d097a 0x1542f786f30296) (w 0xbee10686ca80ab 0x2a6a02ac0550e75 0x202a25ec9610bba 0x169c51d87c5082a)) (q (w 0xc2c1198286882b 0xf1c23e45dd8622 0x12a4068825088fb 0x122e651848a8c5b) (w 0x1f9a338c24910fd 0x13d236ac5a90662 0x13bc437474794fe 0x32243388d0689df))) (q (q (w 0x17323abcd1b1212 0x21ec39847599386 0x13cc27784f48ec3 0x32ec122829c8ed7) (w 0x61c39a87f305fe 0x1cfc4848d4f1a2a 0x18b40268733056a 0x8dc3b581470e5e)) (q (w 0x1cc43b0856b0006 0x139c02a85ef0cce 0x1d5c31687328ed7 0x1bcc0a384ed0e5e) (w 0x199c39887610ad6 0x12dc27380550bde 0xc423abc76b0966 0x1d5c39e4761845a)))) (q (q (q (w 0x1dae19f83c08eaf 0x1f161eb83d106f1 0x11be259846f09e5 0xfac3ecc54506f1) (w 0x182c2548c350d92 0x7f438f47e78956 0x1cd2018cbd10062 0x1cfc018891f0496)) (q (w 0x324007804d0e66 0x1f9c05980cf01a2 0x1c9c25486670c16 0x17bc00187310e5e) (w 0x52c3ab84e700aa 0x30d2018c6f3029a 0xde2125c5ed04de 0x2d44313824b07d6))) (q (q (w 0x1c0402688af0a5e 0x1d74190860b0a26 0x1542f785610cce 0xc42ac875709ce) (w 0x15644589dc8063 0x8040f082e51119 0x994188830b0032 0x1772125c24713ba)) (q (w 0x2ec4ee426f8dca 0x1c7e06f841a8de7 0x1af2070c0e11a8d 0x11f4137475785ca) (w 0x7844bf888c8ebb 0x1cfc05a82e905ca 0x1bcc4ee830b04ca 0x1bce123814b0622))))) (q (q (q (q (w 0x1cfc4bf86fb0495 0x2462125c263009a 0x1c9c0a8806107a2 0xde42e88885044a) (w 0x13dc245837b0712 0xdee39780030c32 0x1a641bd83c704dd 0x92c25884b70966)) (q (w 0x13437980310e5e 0x91c02a424b84c6 0x25fc00186fb00ab 0x98c02686f30e7e) (w 0x1e42de822286f7 0x61c1718379047a 0x31d437584490d92 0x1a644ee80550166))) (q (q (w 0x25fc254837b0962 0x53439f872f0e4e 0x134379824b028e 0x156018800304c6) (w 0x942125c46f0eb9 0x34416c81511086 0x1c9c125872f04a3 0x13cc23483cb078a)) (q (w 0x154399803109ea 0x1cbc254825086f7 0x12dc442824b0e4e 0x154018873306f6) (w 0x34416c88428497 0x1ccc397862d0952 0x15412581470296 0x15ec1b840558062)))) (q (q (q (w 0x191420c853f0e7e 0x12e417589170f76 0x15602a80310e8a 0x2d405d851f0255) (w 0x8ac362824904ce 0xc4437285c70466 0xd8a095c3c508de 0xc42124c5810642)) (q (w 0x3945e3424b8b8e 0x143c2ef82450496 0x37c19782490e7a 0xf94226841b0832) (w 0x1c9c030812b188e 0xc30c8885078a 0x1cfc02a87350062 0xf0c64d8263009a))) (q (q (w 0xbba072c4f309ea 0x1d143a3868f0b4e 0x13439f8c9b01ca 0x160428e40e584c6) (w 0xf7438f89e68257 0xc428a892d18da 0x92e02a87350c16 0xa9c16b86fd1131)) (q (w 0xbdc14e425184aa 0x332c125816f034a 0x278c15382510142 0x15439a82550062) (w 0x68c41480d68497 0x278c15382a3107e 0x35c356825281af 0x1cf206bc9e3054e))))))) (q (q (q (q (q (q (w 0x1c9c030812b082a 0x53a095c2a705ea 0x1cfc04481a501be 0xa9c12587450256) (w 0x1cd401880e50e66 0x104c2a0408980aa 0x34f45f540e58bb2 0x4ae27b85cb1912)) (q (w 0x65c1158205061d 0x4ae0958a070d76 0xc841e18a430a5d 0x1cf428682490b02) (w 0xcd409589730a86 0x12cc25b81b5065e 0x151c01c812a829f 0x184072814f083a))) (q (q (w 0x13439f88850e4e 0x12cc25b8031036a 0x12c4305891d0b4a 0x12e43a280550e6a) (w 0x1ab441440e58112 0x39415389e30a36 0x22425c874505fe 0x15439a80310c32)) (q (w 0x99400c87148113 0x1ccc00187cf04ce 0x39602a80890296 0x1ac0678339001d) (w 0x138c1bc83d70892 0x182c6ce893109b6 0x392095c06105fe 0x4ac06f841f066a)))) (q (q (q (w 0x51c02a87350062 0x52c397814d0e4e 0x396026873f0112 0x199c58683050979) (w 0x13439f80e50e8a 0x1cbc25484e70bde 0x14b2072c0890296 0x8943f7412b854e)) (q (w 0x3a407787f9001e 0x24746ce85a51816 0x13b43a2860b05fe 0x39439f84b10972) (w 0x1cbc393812b009a 0x2240a3814b029a 0x15602a80310e6a 0x1c02044c581110d))) (q (q (w 0x38444a40e582ee 0x20ea070c6c10396 0xc445f804d01ca 0x5dc026403180aa) (w 0x21c415d40558e02 0x33ea072c2370c16 0x161c2e683090b4a 0x4ae11b8745179a)) (q (w 0xf341888087037d 0x1b0c38b86f103ce 0x2a6c5d883811556 0x21e2d382371922) (w 0x1cea0a7c5db1a99 0xfac48341978062 0x12f45c58bb08493 0x8dc07287450b4e))))) (q (q (q (q (w 0x65c2b0849b087e 0x2fe41b440e58e62 0x16342c5889e8497 0x2a6c51d89731922) (w 0x19742b087450b4e 0x1cf43988237032e 0x10c1af42bb81ca 0x21c3a242ef86d2)) (q (w 0x145c2b080310c32 0x21e07782a48063 0xaec072865d0061 0xc639f8731032e) (w 0x172c644858b01f5 0x3ee20b8b9081cb 0x2e1c51d84171619 0x3ec58642bb85d6))) (q (q (w 0x1a4207dc5a71476 0x1354478815306e6 0x197440c86df07b2 0x1d121b8c49b0c16) (w 0x1cf413183710576 0x135438788f08577 0xbac3a2860b0cba 0x7414243718936)) (q (w 0x2d0c536830903c2 0x1d12142cbcd0b0e 0xdc4375828501f6 0x6d44bf873d0576) (w 0x332207dc1970062 0x23c430d8251022e 0x197440c86df05ee 0xc439a87450c16)))) (q (q (q (w 0x45e07d81970936 0x32c464781650e65 0xb8c17382ed01ae 0x1c9a06bc735036a) (w 0x140c0a38155103a 0xf0c06b8b0d0962 0x25cc648833501ca 0x126c0da8a3b0daa)) (q (w 0x1cf421f85a70a1e 0x65c01880fb022e 0x54c24b40d78f56 0x22bc33680d506f2) (w 0x204434585e707da 0x10fc1908581166e 0x35c01881970936 0x179c04440e584c6))) (q (q (w 0x126c3998177166e 0x35c01880e5032e 0x22602680318e7e 0x35e2f3857b186d) (w 0x39631989fb04f9 0x3ee38c81ad1131 0x1cc43a2865d0255 0x4ae1ca8632822f)) (q (w 0x23c1b081ed004d 0x3ec07240278126 0x17ac2f383eb063a 0x126c4e98b050bc6) (w 0x15c01340fb887e 0x52439383db00ea 0x21a013c72f028e 0x1cd412a8087835e)))))) (q (q (q (q (q (w 0x9c18782e305d6 0x34c068800f068a 0x8dc08b80fb0196 0x224018843f0e62) (w 0xa9c6764027832e 0x35c38c40fb834a 0x72a08bc43f13a6 0x27a45f2881504ea)) (q (w 0x35c1b38555079e 0x3c1a281a700b2 0x15ec08b80cb01a6 0x22401380d7887e) (w 0x1d6a013c1970062 0x65c044802701ae 0x26433540278062 0x45e10b81ca81af))) (q (q (w 0x3c5fc834506bd 0x10fc578868b0196 0x2240c081970936 0x15cc29780550b36) (w 0x9c28987010642 0xb9c34b40278062 0x2d741ca80e48063 0x28ac20785e30bd6)) (q (w 0x34429682d90be2 0x59c13240558952 0x1bac14580e31942 0x1702044c247116e) (w 0x8742a680e58772 0x195c2f181f90862 0x10e421441978caa 0x15ec2a941ad899a)))) (q (q (q (w 0x193c2aa41cb8682 0x11dc31041ed9586 0x9462588644842f 0xa16151885305c6) (w 0xff215dc0f3053d 0x15dc2a743719112 0xe260c48d1886f7 0xf362c485690b99)) (q (w 0x2b621e7c5690a51 0x2cdc0b143d98cba 0x2f021eec48f0c1a 0x123c2828855024a) (w 0x1dfc1f583dc87cb 0xc1f2878887bb 0xf76247850107ba 0x1834247894902c5))) (q (q (w 0xf76247850107ba 0xc01388310e55 0x104e418872c87cb 0x51c1ee83e51782) (w 0x123c282812502aa 0x49442a8412824b 0x5540a383dd07ca 0x34b2092c48f0a0a)) (q (w 0x87c18143dd82aa 0x12e02582a48607 0x132c21c833b0851 0xf96568800e8677) (w 0x104e21485e70aad 0x922092c4c50249 0x3b40074249892a 0x293c360441581ea))))) (q (q (q (q (w 0x193c2e14417950e 0x11262668d54883f 0x18d4319860b0ccd 0xc1e1838714889b) (w 0x1db2245c5eb0851 0x14ca25ec76f0006 0x180c38d44cb8ae2 0xaac2bc8bc28a37)) (q (w 0x175c44e85368a3b 0x147e135826702b2 0x14a626e84d706f1 0x188a296c4cd18c9) (w 0x155e207853f88d2 0x155a2e0c5610001 0x2e6a2abc3130a42 0x30407344a18942))) (q (q (w 0x30a2073c2470172 0x17660a183bb077e 0xff230dc0b91aa5 0x2b942a043e387c6) (w 0x11b4564462d8a86 0x15445b8897a8c6b 0x258a327c57112ce 0x2f1a345c48511b6)) (q (w 0xfe4311468f81e6 0x1a661ed894c8d23 0x1fda356c0f300f9 0x152a35dc43d0b06) (w 0x163c30e46df8cb6 0x153c10e85c28c3b 0x10dc20546f18aa6 0x1bee21e88228de7)))) (q (q (q (w 0x264a37ec0690231 0x15f4449470f8166 0x1c6e22184068e2b 0x2bea38fc65f104d) (w 0xf5c1b1472b8882 0x1d7661d88928e8f 0xe4c095476f86be 0x197c622412b8bc2)) (q (w 0x15c19c47bb888a 0x15dc19e8ad28673 0x1f9e44b887e8f9f 0x26fa3f7c14d127d) (w 0x248a3f9c4410faa 0xb431447f9831e 0x1a8e11b86a28c53 0x2d0a405c5d7131d))) (q (q (w 0xfa437948198b12 0xb401486f29037 0xef4217402d87d2 0xd1c4b546f38772) (w 0x208e2468378903b 0x209e31488258932 0x2b520f1c1e30621 0x1644311482987da)) (q (w 0x46c15f8122907f 0x210e0a48310857f 0x132a262c4c51781 0x136419344cb8a26) (w 0x215624a840890a7 0x12ba438c49d1a55 0x1f3a257c37306ee 0xdec37883730766)))))))) (q (q (q (q (q (q (q (w 0x1bcc093850886f7 0x1b0c55783a88f9f 0xa921d4c6db0dba 0x15040c3832f1096) (w 0x2b1421646c38a86 0xfa45c78a5909b2 0x2d1c00746dd81e6 0x22265288be09097)) (q (w 0xaba004c00901a9 0x133c282488b81e6 0x16242ad8a6c8a0b 0x9361268388912b) (w 0x31421d4c3a90c59 0x117c2f6489788c6 0x28c053842b113b 0x227e0798430814f))) (q (q (w 0x1f02003c0070cb1 0xebe1d983af0f9a 0x1c523e0c1e9101d 0x110c5a983210bce) (w 0x22f62d38d348f9b 0x3a465ca6515d5 0xa6421848d7941a 0x8742a942998bd6)) (q (w 0x170c1a085130ae6 0xf6c5bc45bf8b7e 0xf6626683d891df 0x1ab2478c6f30781) (w 0x15d466646ad82a2 0xd3421649058a26 0x97407682a0885b 0xfb4064840c921f)))) (q (q (q (w 0x28c00749138642 0x10b248bcb7f16c6 0x34004442d81e2 0x101c05284668013) (w 0x24603a8090814b 0x219a48cc6110ca1 0x182c32a8bfd043e 0x2d1c48b8ab29237)) (q (w 0x63248bc3e9086e 0x2476175818d8b4e 0x2a2a48fc21f0b85 0xa6a490c323082a) (w 0x132a14dc5130aea 0x70c0e2855306aa 0x3a0e1c5130afa 0x716051801f007e))) (q (q (w 0x84e15e81eb0425 0xd5646785d71509 0x2a3a498c3d70671 0x10bc2f5832f1a7e) (w 0xc62499c0f30856 0x19c1ce4319802e 0xd1432140678652 0x5f4627840c873b)) (q (w 0x1c041f680cb0a5e 0xe744ed800f0642 0xfcc22d493d8a26 0x1e2c5018a7888b7) (w 0x1e9411b856d109a 0x28413080b30ebe 0xc4c2c381f704fa 0x144c0be85330a62))))) (q (q (q (q (w 0x15cc49e878104aa 0xbdc48f85508ebf 0x95416682790526 0x9e414b867e8f17) (w 0x87c152467f84aa 0x1e2a49ec1ab1302 0x154c15283b9057a 0x178c0ec82550a26)) (q (w 0x2ac05483f107da 0xaf414982788f17 0x9c429e42bd84aa 0x144c16687af05a2) (w 0xfc41f685e303b2 0x1e2c2a842cd8156 0x144c05482cd057a 0x17b44638036857b))) (q (q (w 0x76c2898255057a 0x9d429e42cd83b2 0xb3433f80a30f5e 0xb2c30782c1058e) (w 0x144c0ec82bd0bda 0x17f430f42bd84aa 0x9f4054875f0bda 0x3084298858703ee)) (q (w 0x144c0d581dd02fa 0x247a0d5c2bd04aa 0x2a415285ed0c9a 0x154c1dc82550146) (w 0x6ae28981ab0aa2 0x5f429881f704f9 0x774074893c8583 0x144c15e81ab0582)))) (q (q (q (w 0x144c1ce41ab84aa 0x144c4ed81ab001e 0x11a425883dc8357 0x604493800e857b) (w 0xd3432142c1801e 0xb2e1f788d4858f 0x6aa166c0cd005d 0xddc2e141ab8ae6)) (q (w 0xc39c42d18c2e 0xc9c29743dd8e6e 0xc7c3428b148a7b 0x144c2b8899d068a) (w 0x25ec0ed86168c87 0x19fe32f85f68c9b 0x11561f0847108a9 0x1fe2ff807f0c3d))) (q (q (w 0x224a11ac2351085 0xe0434b44718732 0xc4418586230402 0x9e2100ca87149e) (w 0xe0613f8181196e 0x130614584c10519 0x107a342c575105d 0x133c219421f843e)) (q (w 0x10ce33087d4883f 0x300a038c66100e1 0x55434c475f887e 0x1e2e33087f28d33) (w 0x17621d7c4dd075d 0x54403e45d989c6 0x193e289864e80fb 0x147a0ccc1990e81)))))) (q (q (q (q (q (w 0x1f5600085591a4e 0x188c3508587176d 0xafa3f9c31307f2 0xafa417cba11982) (w 0xc3a147bf8f7e 0x24f45e3801091ab 0x3c20e825d01be 0x2fcc0d2839d065e)) (q (w 0x135411440118a26 0x1d140a980df03be 0x91c37185c5195e 0xae4008873501fa) (w 0x2cc22880b90182 0xf7c29c85130faa 0x23540da80010ab2 0x145c0018263097e))) (q (q (w 0x441d8001117e 0x8a612e88d68023 0x121439781531981 0xfec2d180b308d2) (w 0x14c4189831f109a 0x1ccc28981770d12 0x42ac83df117e 0x4425f88d50006)) (q (w 0xc941b140118f96 0x12fe08183788573 0x171668081e71145 0x1bea344c1d71359) (w 0x112c31046e3855a 0x7c4017444b8c02 0xe3c1c682bf0246 0x15cc1928532805f)))) (q (q (q (w 0x144c2b9880483e3 0x144c238840e871b 0x11c60358930871f 0x2eba37dc0c9173d) (w 0x9c3be47cb855a 0x54c28247d58006 0x141621d86610946 0x151a1c1c3830c39)) (q (w 0x3da106c205041a 0xa41b2851d0682 0x14ec06d802b003e 0x63c48e40298146) (w 0x270207bc56301b7 0xdd41fa453b8ac6 0x179c5aa87150016 0x12745a7400b8afa))) (q (q (w 0x151e2508ac487eb 0x119e081849108cd 0x12461f5848d166d 0x1a30ec31f0e8d) (w 0x17e2003c6110206 0x5bc29147158552 0x18ee31d837d1186 0x1d1e61a8c711a15)) (q (w 0xd9a402c2550541 0x8ec421484d867e 0x1afe35f89f49087 0x106246bc5771655) (w 0x62c2a1447388e6 0x26c458f491d8b56 0x24c632f8948923f 0x13da056c0ad0bd9))))) (q (q (q (q (w 0x341249fc14b08fe 0xbac5dd494f88ee 0x2b623180ac92af 0xd624adc17117b5) (w 0x5cc0e487bd03de 0x6945f98575101e 0x7b61a081ec86b3 0x1ef60ee88c71189)) (q (w 0x203e218854d0cb1 0x2962462c60b0cd1 0x13da463c0f309c2 0xba433b42018402) (w 0x113c00d831a92c7 0x5c00e81be92d7 0x13540a98870802f 0x24661bb891890e3))) (q (q (w 0x22322a3c4390a8d 0xe9c2a040b7816e 0x260600d86be911b 0x31437582e91a91) (w 0x5ac35786ab0d1a 0x1d94183416b8032 0x125624a89348d1b 0x11c2355cd4b1145)) (q (w 0xd6441e46af82a2 0x25821acc1a5053a 0x184c39945078a0e 0x936127824c8c27) (w 0xff2127c4d71231 0x33c3e843fd88ee 0x33e06787e08ecb 0x119a3e8cb99001d)))) (q (q (q (w 0x3ac52c44678992 0x1324067800e8993 0x33e21a83e91026 0x16cc0c98203041d) (w 0x6520c9c2f1040e 0x91c3eb828d040a 0x80e24c820a832b 0x13da102c5bd0ed5)) (q (w 0x10d436e42078746 0x83e00887388417 0x443c144c98e6e 0xfc15145b38f1a) (w 0x10fc10145bd8082 0x1e1c008877c8407 0x1dae68f86968dbb 0x1e1a3f0c01f001d))) (q (q (w 0x161c31147d58faa 0x29a249acbef107b 0x1ede3db853103ee 0x4840ee8105001d) (w 0x2e840be83990c86 0xc4c58a84cb1126 0xf7c61883fb0166 0x15c428989db08ee)) (q (w 0xe3c58a410591fe 0x15c4380832104ea 0x10f457f438f932a 0xcac1cc8b1487f7) (w 0x15c4289866d1142 0x190e289892d001e 0x144c1a083250edd 0x2c0bf87bc8cdb))))))) (q (q (q (q (w 0x144c19281f10cda 0x15c45228c9d0356 0x2c18f83788cdb 0x97465c8c7f07e6) (w 0x6ac321866d001e 0x144c22b86470c92 0x139c5bb86650ed2 0x144c1ce8c9d0ae2)) (q (w 0xfcc5a246498ae2 0x2ac669466d8c22 0x167417b87bd0306 0xde418f8b150996) (w 0x144c3b48a450cda 0x167612e81ab0ae2 0x1f4a336c5a317dd 0x170c2a983bd077e))) (q (q (w 0x2bc005893d06a6 0x15c428984570156 0x2c94324844304ba 0x6ac273866503e6) (w 0x1bc41b9866c8017 0x17b430b864d03b2 0x144c22b81ab0016 0x19940f9825d0ae2)) (q (w 0xd4c449400b89ce 0x2c1bb83750de2 0x144c1ce800f0b3a 0x192421e86490ae2) (w 0x2ae23b89348017 0x7c43a1817f0e6e 0x19240058443141a 0x2e0d585710a26)))) (q (q (q (w 0xf74057c43d16b5 0x15c419281f10042 0xf720bfc5130016 0x2c0bf800f07f6) (w 0x1cd42898571073a 0x110c64e819e82ff 0x15c428981ab02fe 0x2d12005c7350016)) (q (w 0xb1c540825d07e2 0x1d8a0bfc5710a26 0x10ec092419f89b6 0x8405741258cc2) (w 0x2c5426581f50306 0x19b2057c5710356 0x15c461241f383ae 0x2824323897a858f))) (q (q (w 0x14c45f7817f03ae 0x2ddc0d585710a26 0xe54471837882ff 0xb1c21e86f302fe) (w 0x2be39a80af01e6 0x190c2f684630289 0xa4414983bd077e 0x193c2e182d1163a)) (q (w 0x5fe0eb81d912f6 0x265428986610cda 0x7665bb81ab0ae2 0xa4e3c2804d0cc9) (w 0x2fba0ecc39503b1 0xa4c33081d902fe 0x15c44ca8b770a26 0x17f8356))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(3,77077507502626042832748701),(4,98966516703367),(5,1121523316176986166),(8,123703179010133),(9,136904298660009),(11,468412297619251205),(19,139102516093015),(20,41376927459830768623181373310795702421),(22,1121514519010779269),(23,41874921398441836868142348497662836869),(24,38386715538020300621201452),(27,9371990951566763212966),(37,7342659925882862485639),(38,139103724535895),(41,92915712581717),(42,77682819084262887344480413),(51,71334740884036637108084869),(54,56825896815999337094086789),(55,1153060607929024669),(56,9335174023513430991036),(57,127008694296791),(62,8191178622027387027601),(63,8523849790),(64,1148531716178313370),(66,463918595878346759),(67,1040435979809603719),(68,252570296601175567708568535080),(72,7674638256168252833927),(75,572025878193225804),(77,57732997103667068974366868),(79,67102135280663800793243798),(80,1031427681043259561),(82,5071152112789361040432389019574406),(83,68312389455026564260602003),(85,4706086072896130653326253180592213),(86,75566202618122520841584795),(87,9187519006129790451766),(91,210467337800197687965095346180),(97,12819292332),(103,122060220833949),(107,3099179117818564100100),(108,116560313417877),(109,572014334193360937),(110,9445872501804106473676),(112,2587126029899132687973755186663384374950854660),(114,131407076188334),(115,25995041347460474903633926),(123,69825901027369),(125,1040435979809628329),(126,391858251249393671),(128,1121523313090568342),(130,343046002763478426369467819017180992430165),(132,51131451678741),(133,3691372576),(134,8818584118607547416748),(139,72241877799447149084442760),(146,1139547610023682263),(148,8228238735114278961292),(149,1139535514053419196),(154,83021651173429),(157,572013781216305193),(167,468430990323638319),(177,9445872513899271258321),(181,2028456387321474250498254615838741),(182,10773389486384832880644),(191,2832533601166214571419278863661640863423053920),(198,572014334193418278),(201,4685941425712012869679),(202,255033179546553311831286497284),(203,77380661294731186580938902),(204,1013428671870861412),(205,55617339886213689806479454),(207,9408825870374608806038),(213,127008962437301),(214,1148541614467727558),(216,70126220951332925597876358),(221,126455112474729),(225,9187519006127777194121),(226,10134659209),(227,69823804988448438048129193),(229,1040455773166313638),(233,70126220825214540153864254),(234,220455974060076),(241,7315234848),(242,1153061707239252143),(246,77077581330132535361192086),(248,1040457423171911813),(249,623991905946996018478319001768),(252,1130507972356915350),(256,4612122918174818156576),(257,123709353992340),(258,9408839390520346288263),(259,436901396831920160),(260,572024227046481959),(261,139102651064503),(262,468430990793498671),(263,123709420413013),(265,12819341489),(267,68727664812117),(271,131406606483647),(276,8523427186985808502918),(279,14315123785353289572356),(280,1842004136720449577),(282,2751701009),(284,9664077865),(288,62870489056614781230874760),(292,140202431127709),(293,8560302679978654859400),(294,2029371555881054167044),(295,1153061707776221399),(296,122604070223934),(297,100615448477828),(304,1121499673590669476),(311,405366852517552160),(321,68726725247027),(322,534855083523314634201018392686),(323,222105577119788),(329,77682855896684042514759776),(332,8191322751510859112615),(333,1139537714687090857),(344,114906213711913),(345,136351858475049),(347,76171514154727767931265193),(348,8560320688878397751429),(349,968378385838825650),(350,1153045209396535389),(351,623988277361513036796581281932),(352,70126147164364877029589126),(354,76774980719648480066453646),(356,140202229817479),(357,1139534965237276850),(358,59244043621148172366184581),(366,8560302678877800636552),(367,140203706269883),(375,1044953874766004359),(377,3837138962656239214599),(378,6510329873),(379,140200551833772),(380,17114325164),(381,4649079440771954163756),(385,1144045709810942134),(387,28412966872730374338822148),(390,4161085472),(394,623991905946860888497117528197),(396,1459212463857246217),(403,1031444175731146949),(412,936836693155217543),(413,123709488251087),(420,999917878962151559),(421,9445746397716005167311),(426,68723033874473),(428,8523427187535832826025),(438,139103053717710),(440,50583239565332),(445,5152348603593309367415021887979718),(446,1148517422460141725),(448,8449455563656137965702),(449,68727664648261),(450,131406270963909),(451,468400752277250055),(452,17531453724441157293981700),(453,8707908163813103665289),(454,127008962699430),(455,76171514154727767864418485),(459,120960709206164),(461,3959857172),(462,1044962122311065735),(466,59380607868976),(468,2576138397908276708167416998903884),(470,1148544913472086185),(471,9445881502405955821775),(474,140203236384913),(475,1035950524204638342),(480,1071978770998018193),(484,563003284902903825),(486,563010433339228201),(487,486444289656954916),(492,9408979014756534509774),(494,16980295892),(497,50583239294995),(498,8560262142083242016902),(499,391843407506776071),(506,1013428677709635717),(510,563003285440184340),(511,1035953267144056873),(521,71939609662750368669941926),(522,118209782145156),(523,1783494178089844768),(527,123709488275639),(528,136904701550776),(534,1040450275608510599),(537,9335174023513430990996),(547,1040448615468048421),(548,1148557008301646014),(549,8389386331),(550,9335169523762027266236),(551,52232909922324),(552,98966516178965),(553,140754200355029),(554,563001636575420442),(557,1017935026518900883),(563,1126023616599310493),(567,436899197472735261),(568,923325895078453383),(569,3984965145965395329103),(570,9445872513898734067886),(574,53331481591837),(577,572024230133956655),(580,1148555359436914863),(581,999917878962077875),(584,125909182669013),(586,8080633274370245238932),(587,1013430876934627488),(592,8302034751047588905117),(594,9335025395925070815366),(597,1139536613564719249),(599,1135030266232430748),(606,1139528367697477686),(607,113263389155483),(608,88859811125191751070040070),(609,4649007398023202455628),(610,1013430327178879126),(612,123709421158521),(613,1121523316177797284),(626,140754200355041),(631,53332555735081),(642,1139547610023649437),(643,572014334193680454),(648,1139540463332327612),(653,563017580701925422),(654,9187518980837935972488),(655,8560320682276428357652),(657,1040432680335081607),(660,140202699579596),(661,633901773896604304574244364498),(662,1148557009174143191),(669,572016533216559145),(670,71335183677961896652873934),(671,14832083052),(674,140204511453359),(675,68010268689594547740868765),(676,9408961004756541432034),(677,1153058409375523029),(683,65289853238766846809251877),(714,59243416400319521383055493),(715,1153061707239112815),(718,77078208519438737530314884),(720,9261310487120478986302),(728,572024229798355023),(729,9371959417022582866041),(730,38085258954455229361668140),(734,855785096552194183),(735,1144045712361316558),(736,66527366406229),(738,572025875844210733),(748,9408807865323961450646),(750,27112431648),(762,495455339618344997),(763,1153058408301519029),(770,299612925378793129475670614032),(771,69826370846779),(772,55617339782618253926056023),(777,9408969982263881269300),(781,1787975784867209222),(782,8560320687229130383496),(786,68726725288021),(788,990910679572848773),(790,98531513050719486512644174),(794,68726725288027),(796,68726255525973),(797,77077544224956512617177245),(808,9445881521098660233422),(821,3099179116718851145732),(823,216055242866692),(824,55529297059881),(825,218254266122244),(826,50583239548948),(827,213858904293420),(828,222652312633348),(829,8523251547150365376681),(830,932333093527847048),(831,9408960997608641716405),(832,544758907138607916221458620452),(833,3318025),(834,1040457422299537541),(836,138551150108828),(837,68725181227028),(838,232759024621528839717965176836),(839,1148536114761842854),(840,563009332754030613),(841,631425893781112969947026628630),(842,4058752127206894788649),(843,3320765255823988736044),(844,123709823836305),(845,55528894382125),(847,99515802632220),(848,68725651185700),(849,56627600605220),(850,779215654804922503),(852,1819524071667630112),(853,34088551882793),(854,8191322743263783526545),(855,112710479126663),(856,572013784035156030),(857,572013784035156023),(859,69825901346871),(860,9371981942711529709673),(861,1148557009912258729),(862,216057927548972),(863,3320792278522472734724),(864,217707194990636),(865,4381532846036382140717100620898402),(866,222105241501740),(867,224854020571180),(868,9335043388883103547537),(869,4648863265240792809516),(870,70126220757660545743331415),(871,8191286718314249896081),(872,468430992672481327),(873,3252549),(874,468430992874070095),(876,810733704968315012),(878,8486515701484524347494),(879,9408979025202364735701),(880,3318087),(881,136903627546793),(882,222657145061452),(883,218259904036963),(884,217709342736460),(885,47832917008403),(886,3252585),(887,4612176960270029504558),(888,9371990951566763475142),(889,1076479072627450006),(890,468396903785209861),(891,1179680),(892,8523276329),(893,990910679572783251),(894,56825896815999337094086801),(895,1013408883010084885),(896,127008962683044),(897,9334881264245931032604),(898,139105066664108),(899,69218973125751846554730621),(900,468429891147571241),(901,1764713253186938012756388855562244),(903,972894630654484501),(904,57179973722149),(906,1121523865061089461),(907,37480722248671019093557292),(908,1139534415078260870),(909,1121517267790217412),(911,9408960997608910422173),(912,68915560935102388437680265),(913,8560329705973257527465),(914,7637731257222756966536),(917,1148554809278374072),(931,4645216557236566517705732846297222),(935,53332622827552),(936,968383331761438748),(938,6494042131851214160008),(939,1769949291864244268),(940,77078245372373042792824880),(941,125355600846953),(942,9298203974172413665476),(943,123709354033357),(944,3020234784),(946,117108525670534),(947,123709890871453),(948,1148554809681158351),(949,37782916765043935490195500),(965,1139547610023633044),(970,140204444491945),(972,136354743525417),(980,76169005104756330836492342),(981,126459139006569),(982,828761848849604741),(983,855785096552554646),(984,126452360847430),(985,69827377741886),(986,1153060608063275196),(987,574473397570296917097165570196),(988,563009333223923780),(989,1148554809278431392),(990,9408857406568660320428),(991,5111711973283744732749792606847120),(992,631419546256306113693128925349),(993,3837386676579804168214),(994,14631444625),(995,122610379243724),(996,69822142816288),(997,1121523315305259177),(998,9298280535365206507668),(999,5192888661883874720889247201091775),(1000,123709487726724),(1002,1139537163924217958),(1003,34088551882774),(1004,1148555358564352175),(1005,10469777441),(1006,6936791011218812985484),(1007,123709488226454),(1008,81923415285894),(1009,118211795656837),(1010,1148557009912430812),(1011,563005484932964393),(1012,14563606612),(1013,16711884896),(1014,14563606624),(1015,6509895697),(1016,113260906021007),(1017,70126146709430938404036629),(1018,9408979012007419617453),(1019,1148557009912398040),(1020,463901001746030614),(1021,7932847631706153353351),(1022,1148519072331514006),(1023,1148519072331612310),(1024,15637348452),(1025,70126184012817578937352326),(1026,828762948898177174),(1027,1040450275608510614),(1028,1121520016703504534),(1029,8389435443),(1030,990910679573217485),(1031,5172633488774476053746941877870742),(1032,1031448024491663508),(1033,122060287959175),(1034,1040432680804884615),(1035,495453140125351953),(1036,68726389776420),(1037,1121514519011033236),(1038,8523409190731657134287),(1039,990909030104408212),(1040,8560226107788530868359),(1041,1013431426489106636),(1042,123709890928846),(1043,8302007727800624390277),(1044,972894630655205523),(1045,828762948696719423),(1046,382835107867820037),(1047,76171071383303461140668564),(1048,262161),(1049,121510330744989),(1050,69827377766485),(1051,37782363340203724858834988),(1052,118761685926023),(1053,15301812329),(1054,15905824860),(1055,8389361709),(1056,140754200363221),(1057,237585),(1058,1148557009912398008),(1059,138544975421525),(1060,5132068671379934140420398895186077),(1061,8117540287063797153926),(1062,8560262142083845914759),(1063,9187491976833297457287),(1064,69825498669118),(1065,8449613206687674122437),(1066,8080646798916378140820),(1067,139103053660317),(1068,46733808001044),(1069,6510313489),(1070,468400752277233669),(1071,1139511872942481555),(1072,117110136283270),(1073,55528894308372),(1074,68727664812061),(1075,1153061709319880926),(1076,6510067729),(1077,972894631258988692),(1078,125347882745897),(1079,335904),(1080,1148541614333493405),(1081,14832083066),(1082,1148548761763078334),(1083,8523849820),(1084,136901613240372),(1085,6509895709),(1086,125352714969173),(1087,55528894382121),(1088,1121522215793655977),(1089,30225433125349140077887494),(1090,794641),(1091,1044961022799683748),(1092,1040453574210543748),(1093,968375636791197847),(1094,4058752127208774164559),(1095,77078245444448225459585062),(1096,1179745),(1097,9298203974172413624516),(1098,68726389776452),(1099,5152356029419529088894435685802139),(1100,139100905971886),(1101,3800484171886811750438),(1102,1017936126030790834),(1103,999917328870719671),(1105,3691421732),(1106,7342632904285098229892),(1107,563009334029361188),(1108,828762948898160788),(1109,10469777449),(1110,139102919516317),(1111,1139538264443338957),(1112,9335097462319832735908),(1113,1139534964633067667),(1114,4058752127206357917734),(1115,34088551882790),(1116,139100905914525),(1117,463926291520200745),(1118,572014334193483838),(1119,15436030057),(1120,828762948898046100),(1121,99516339626118),(1122,1157565308813115616),(1123,140202162692279),(1124,1040432131183337622),(1125,3837386691972967055367),(1126,9334881264245931221125),(1127,8389607469),(1128,69827377856604),(1129,69822679785510),(1130,8322211925),(1131,1121523315238371524),(1132,1139541011611467950),(1133,8389361747),(1134,136901614182452),(1135,8389435484),(1136,15301845084),(1138,9408839379524223475862),(1139,68727664844892),(1140,114905475416096),(1141,824256600089084054),(1142,67623656407062),(1143,1153061707440652433),(1144,67103352950439494349406353),(1145,846777897297813668),(1146,1040433780048076967),(1147,8449437548707872874653),(1148,1121496924677243028),(1149,563009333223923732),(1150,563009334029361220),(1151,103915996954781),(1152,68725986992196),(1153,1148548759614873695),(1154,1040457422433755271),(1155,1148538865957093533),(1156,55528894308390),(1157,136903694672041),(1158,828761849185280148),(1159,968375087236694163),(1160,1121500773102297238),(1161,1031445275242373267),(1162,69825297104947),(1163,1121518367771648213),(1164,1153061707776245979),(1165,1153061709319749852),(1166,468430992672415785),(1167,72241804080033096134967464),(1168,1040449725718372535),(1169,30240126844950),(1170,136904768659640),(1171,8560320698775009263749),(1172,62870636653085369849487502),(1173,68725651185684),(1174,1126024165952250003),(1175,117110270566547),(1176,140204444524769),(1177,549710667369923768267649646695),(1179,436896998315434013),(1180,46732801359901),(1181,999887088206897294),(1183,68725986951197),(1184,67626274054214),(1185,76169374120719644240347284),(1186,102266461036689),(1187,572025878663061559),(1188,140754200338657),(1189,1153058409375260853),(1190,1013430876867526816),(1191,563003285574426692),(1192,8560262142083107954821),(1193,141304358969440),(1194,1126024166086426771),(1195,69825498374173),(1196,495453140528291910),(1197,8523224519504347578501),(1198,9445872477612233072813),(1199,7674633757517434462344),(1200,69827176489054),(1201,1751934893556162604),(1202,1139547610023633080),(1203,1121523316177813670),(1204,66497856833787026402869393),(1205,97926681165491703145660485),(1206,1148538315932745878),(1207,972895730301067411),(1208,1153061709118447806),(1209,495453140528439334),(1210,136904567357624),(1211,136904567431352),(1212,30225285519868054475153412),(1213,139654017376430),(1214,8254824484),(1215,468430991934283783),(1216,3320792278522472734741),(1218,136904701649080),(1219,69521019982603231002017926),(1220,69825901404198),(1221,8818399452329718177942),(1223,8389607525),(1226,1121523316177961144),(1229,105014636109975),(1230,1044962122310688903),(1231,1022420481855627428),(1232,1022418282630906004),(1233,9408852906269715513494),(1234,8523224525002509566087),(1235,2324537475457372700676),(1236,1121523316177625223),(1237,68727664713757),(1239,8449437547608159715461),(1241,77078356174455570743861416),(1242,828762948898250902),(1243,76473819184913246393303190),(1244,59380608016401),(1245,8560329700476370092167),(1249,1148555358832672879),(1251,544992186539229222),(1252,6494006103054195196039),(1253,75564874335436931207626909),(1255,116558702747783),(1256,1121500773102297223),(1258,562996688168853533),(1259,69827377872958),(1260,4612176960270029594628),(1261,1044961022799421573),(1262,3691421716),(1264,9408668240540568223894),(1265,959367338091946117),(1266,1153058405146886240),(1270,68726255165481),(1271,4361173682034490242070852326752391),(1272,9261305965378909757502),(1273,846777897163571333),(1276,77077581330138582339649705),(1278,9445872513899338244253),(1279,11275280489),(1280,1153061709319749822),(1282,572013784303329321),(1283,224306882363473),(1285,4058752127208975163433),(1287,118209647976595),(1289,53332421550148),(1291,572010485097603104),(1293,130307430523052),(1294,77380661294717436913385520),(1296,1026918033095172228),(1297,990910129817165981),(1298,1148536666665402566),(1299,3837386691973973729321),(1300,7969930302377627287687),(1302,1148557009912176828),(1303,1148536666665402575),(1304,1139529467276443853),(1305,8117540287063797440645),(1306,122609976590540),(1307,14967038156),(1308,46732935602205),(1309,69825901404230),(1310,486445391383175204),(1312,7674638256169058181253),(1315,53332018831392),(1317,455617249159622868925638058020),(1318,8523849829),(1319,8389361723),(1321,69827176046639),(1322,9150431836806961201300),(1323,127008492937429),(1326,1139542110049312935),(1329,4612154448320146350157),(1331,4095641104608263618604),(1333,3837386691975785865248),(1338,13429788191944442880044),(1340,1071984270166999255),(1341,130299510718512),(1346,29140413947945),(1348,77078319285482020820205758),(1351,968378385771675814),(1352,972895727079120967),(1353,468429892288651341),(1355,68725181653069),(1356,9334908288592877338781),(1358,972895731106373767),(1359,4464575966839121977352),(1360,563006585048571945),(1362,549710667369743584149977751590),(1363,8560329700476840444040),(1366,1824027674583752780),(1368,1004420928631717972),(1369,1121517267924459668),(1371,1148536114828992690),(1372,139104932913377),(1373,1148536114828992693),(1374,906210193905181372407999758382),(1375,563007134804607024),(1376,68725987065885),(1377,70126220933327874010955926),(1378,119861197504711),(1379,3984965149814424215629),(1381,118761685926095),(1382,8560262141533486194824),(1383,70126110225840184721842312),(1384,1044953874766020741),(1387,69218973125751843936706610),(1388,9445881522747927675086),(1389,999917878961954951),(1390,118211661054084),(1391,69827377872990),(1392,66498484090639526938181777),(1393,7859141737249454276765),(1395,68726255427661),(1396,56628540227631),(1401,53332622876701),(1403,69827377815646),(1404,1139547610023657656),(1408,1153058409308151989),(1411,68726456885316),(1414,69825901346878),(1416,3689691126247949647876),(1417,1062977070912282788),(1418,1121526065091354820),(1419,6457112614906776092808),(1420,972895731307823254),(1423,69520245219352135872135336),(1425,1121527164602982497),(1426,1153058409308528824),(1428,8265136760400524206236),(1430,125908847091925),(1431,136904768676024),(1432,136904567349432),(1433,70125003331081981381017632),(1434,136904701567160),(1435,1031448024491663570),(1437,8449437547608159789189),(1438,7969961830873688367239),(1439,828762948696850567),(1441,59380540940324),(1442,1126026915805282482),(1443,990910679573217413),(1444,572010484829167645),(1447,990910679572783237),(1448,1148545463832297679),(1449,1031443076219551892),(1452,1153061708313141438),(1455,1062977070777933988),(1456,972895731106570390),(1458,1148557009912316094),(1459,140754200355032),(1460,972894631594926228),(1462,9408879927867479834831),(1463,53330475032593),(1464,1148554809748234456),(1465,140754200338648),(1466,69827176546359),(1467,1153058409308528856),(1469,999917878962176135),(1470,130307430326444),(1472,9187519004480523124904),(1473,999917328870719623),(1475,69822679785494),(1476,9408970018003512787175),(1479,139102651064525),(1480,572017629976780822),(1481,118761685901447),(1483,549493036112338997),(1484,15101255815),(1488,16913375373),(1490,1031443076219043987),(1493,8523276336),(1494,1153061706366836926),(1496,60480119504937),(1497,9187519006129790566568),(1501,6510067741),(1506,507945),(1508,1148557009912266936),(1510,1148557009039925461),(1511,8523224525002509721750),(1518,71637415128356456358346950),(1522,139654017433777),(1526,1153058409375604949),(1530,563016480653590596),(1531,1842018980395655174),(1532,15101280465),(1535,69827377766429),(1540,563000534513369133),(1541,16040902799),(1542,391858251249369095),(1545,139104932864184),(1546,140204444491960),(1548,7932928714643804070023),(1549,12818186272),(1551,950360688592978068),(1552,9335097462319832539309),(1553,125908511531156),(1555,1130525566690705558),(1557,122604070322279),(1558,1148554809748234424),(1559,572025879065796695),(1560,563003285574426644),(1561,1013431976379072662),(1564,8744801644812892143752),(1566,1121523865061089449),(1567,15906668685),(1569,1130524467044843668),(1573,563003285439946772),(1577,824258248953725061),(1578,544996034964398118),(1580,368672),(1582,454893802491289620),(1583,1837521980522930254),(1585,454892702778163205),(1589,1153060606586691772),(1594,47832447107091),(1598,9408884439712303276198),(1601,1148557009912447198),(1606,1040455223477985427),(1610,38386900045993434027507756),(1611,140204712927415),(1612,1022438075987951764),(1614,1121522215793647785),(1615,136903760986196),(1618,130857387729111),(1621,81073589989720068),(1623,30225101070441715888963590),(1624,17531416839961858464342022),(1628,999917878961954963),(1629,454892702778335252),(1630,8560118009301034123397),(1633,71939646596761015184359593),(1634,8707908163811694452869),(1635,572024230133956687),(1639,1918587497101152796676),(1640,1783478785128718412),(1642,68725181423645),(1643,9408965508355497320620),(1645,463904850171043881),(1646,69827377815614),(1656,887277854189723746),(1657,3800484172986658979881),(1658,97318457409577),(1659,161082346160172),(1660,68726725238869),(1662,69825297104943),(1665,69827377815607),(1668,116004651442196),(1670,3959857188),(1671,68725584339012),(1675,8523726907),(1677,59380607877161),(1679,8389492795),(1681,855784546662424726),(1682,507949),(1684,77078319285482021759746238),(1687,563017031013433421),(1693,1783494178157273166),(1697,554003234286264358),(1698,572014334193680422),(1702,468430992672546863),(1703,55529028624425),(1704,53332018634781),(1708,57180980633648),(1715,69521425837986203972141206),(1719,382836208453361669),(1720,8389353557),(1722,68727664844845),(1742,77078245408419437501218966),(1743,77078245408419437031456918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fa0ecc5d70c3d 0x7ca0bfcb7712a6 0x1674149897b0cc2 0x12418f8325001e) (w 0x144c0bf829712ce 0x26545bb85710356 0x144c61c889282ff 0x7d40c180210ae2)) (q (w 0x7ce26581ab162a 0xb1e02686610f09 0x2c4281815301b1 0x116c5a2846508be) (w 0xd44007837907e6 0xc8418f8325067a 0xa5c14882930a26 0x15442a78549035e))) (q (q (w 0x265416381f302fe 0x6ac2b8851316ee 0x1cd400580af0fd6 0x185422c8b448017) (w 0xd641ce8228815f 0x15c439a800b0556 0x1f0428e400b8a26 0x71c1dc835717ca)) (q (w 0xaac2bc87230aa2 0x148c12940b1834a 0x30c0d2895b03d2 0x94a06cc5e90cf6) (w 0x69406c8cbd102a 0x15e461e80b10202 0x68463e40b18556 0x2c6058873481b3)))) (q (q (q (w 0x3a080c839001d 0x13ca0bfcb4f0df6 0x98c15741c78966 0x8a632f84e483e7) (w 0x2c4148c9ed0e61 0xa4c43c89848527 0x99a149c00b0e7a 0x2ae43a1429783b2)) (q (w 0x58434042938526 0xb1c23487e6858f 0xb463328b00858f 0xc7e4f6804d0e85) (w 0x1cc219ec73d0e72 0x1ccc005833d0162 0x2aca19ec7350552 0x23a446b43598952))) (q (q (w 0xc4c40d873707f2 0xd041bd43958166 0x1c221bdc577087a 0xaa4399833d072a) (w 0x1cc4005873d0ad2 0x21b21cac0b10e6a 0x1ccc05887310016 0xe762ed87350552)) (q (w 0x15dc21e87f706f5 0x149a1f9c3131036 0x15a40b083f3073a 0x1cf44f687430166) (w 0xcf405887310016 0xe7639a82a90e66 0x18bc42b85f116c1 0x179c46488b90d92))))) (q (q (q (q (w 0x1d0c1ce85e10bd2 0x1cc4005873d13da 0x1c9c3ed80b30e66 0xcf41ca888b029a) (w 0xe7605887350552 0x215c1a384df0861 0x17a42f388c90d92 0xfe41f983ce87f3)) (q (w 0x1c9c445839d0b0e 0x2cc1ca87db029a 0x27b43a18161067a 0x2c4398800b0e7a) (w 0x218c39a82a90e66 0x2c400587310e7a 0xcf639a82a90e66 0x2cd21cac43d16cd))) (q (q (w 0x98c18f439d867a 0x1ce218fc00b0e7a 0x2c4398831f073a 0x10841ee82d0863f) (w 0x21f43a142d18e66 0xf3c2108736879f 0xc7c39982d11366 0x2c4005833d073a)) (q (w 0x229a005c2930e6a 0xa4c39d40b18b12 0x179c403400b8016 0xb4647f81228527) (w 0xf3218fc833168d 0x2a5c34b433d846e 0xc6188742873b 0xf3e33085f2879b)))) (q (q (q (w 0xfce02e8057001d 0x140c4af84d30b85 0x10dc203415582aa 0x2e2432c43f987d2) (w 0x5aa1fdc5b709c6 0x8cc182822b0112 0x115e2c78622880f 0x184070445b88f6)) (q (w 0xba417282250466 0x640ac830b0622 0x386123826704ca 0x3c02d802f00cd) (w 0xafc08d86a501fe 0xbe253806b105e 0xb8c01783fb06f1 0x1f6c20382490612))) (q (q (w 0x1c9c07081470296 0x15e40da8539110a 0x98c13287370c32 0x1d1412382670166) (w 0xe141b3402f8016 0x1cca033c3650aaa 0x18dc22187cb005e 0x251c005402f8e6e)) (q (w 0xbe01780e18e8a 0xd62044c1ff0111 0x1f6c185411b894a 0x1ce41f4842d0236) (w 0x1b7c3a2800b05d6 0x1cdc0268739193e 0x46e2708888809b 0xfa45b6872f063e)))))) (q (q (q (q (q (w 0x1a1447041ff8e6e 0x19940ff847f0236 0x1cdc39c8c9f0a96 0x15e4026874309ce) (w 0x1343a1802f055a 0x992017c2ad0af2 0xc2c1848109080e 0x277429c8877048e)) (q (w 0x11a443b404d85d6 0x13602687328213 0x20745598b691045 0x2cc026873907d2) (w 0x197c3a1874513ba 0x1cec2208bed0cc2 0xab439b8733005e 0x10842bc81b50016))) (q (q (w 0x233c3b5402f8e6e 0x17fc1ef8b96809b 0x46c28c88a28237 0x17bc32f89e48237) (w 0x1d1408d805283ff 0x1ccc005802f03fe 0x154208dc73b0e72 0x1efc0e0835102aa)) (q (w 0x2c5429886f10f6e 0x20bc24b88970386 0x265443b84690dfe 0x15e4140873d0a26) (w 0x1d14005861907ee 0x1ccc05f872f0166 0x2c4ee8445005e 0x252439e40bf8e66)))) (q (q (q (w 0x1cec08d80bf0cbe 0x2fc3f687ca817f 0xf743a140bf8bde 0x2fe01783f7017e) (w 0x9a4073c03901cd 0x91c1758b8711a6 0x5344a287268237 0x12c41ab84f3039e)) (q (w 0x76c0d083ad01b2 0x15e43e582ad0c76 0x2c4a3874508ee 0xbc1fb83dd0e86) (w 0x106a0aac739017e 0x38c311858f19a2 0x15bc38686ed0cde 0x24ac05c80c111be))) (q (q (w 0x14e42f781550e66 0xf7c02981b50016 0xf743a184770e72 0x55605f802f07ee) (w 0x1ccc3e582b711c1 0x11dc0aa872f13aa 0xf7439c874307be 0x2fe01783f7017e)) (q (w 0x94421441558dc6 0x36445c41c185d6 0x1fdc48d8631084a 0x3662bc865b0c16) (w 0x179c0e1c5a50381 0xb6c0d081cb1986 0x72e1a088b905a6 0xe44090846106f1))))) (q (q (q (q (w 0x2f7461f80290762 0x179c31988070852 0x10f40e5837b0bc2 0xfdc2bc800b0682) (w 0x1cbc06c874502aa 0xbc23b874308f2 0xa628b80bf08d2 0x992090c8ad06f1)) (q (w 0x22b41bc88b102b2 0x72e28988b90b76 0xbac2cc85a10c65 0x72c2e181a10242) (w 0x61c46941cb848e 0x72c1a38967039f 0x1d14014873d1646 0x11e43a1872f01b2))) (q (q (w 0x2fc017857908ee 0x11a400581550e66 0x3660e787328053 0x3641c6898f0e79) (w 0x1d0c00585ff017e 0x15e405f843b079e 0x3660aa80290e76 0x3640e5c71f0e89)) (q (w 0x1cec21d89390e5e 0x91c05f802f0052 0x11a400581550e66 0xa2c07382888053) (w 0x2c4c39e40d9848e 0x56431185870b12 0x15e4005824704ca 0x39e0aa87330052)))) (q (q (q (w 0x135c16582c316c9 0x1f941c98b1483ff 0x27e40ff83790b32 0x144c05f85790ed2) (w 0x97c5a241ff8536 0x56408d42518c1e 0x2fc3998411005e 0x46e00581ff0e8a)) (q (w 0xfc412888f50719 0x45c2a842518536 0xda08bc8f503ba 0x8c08b81db039e) (w 0x46c2658251001e 0x241414d81ff0e8a 0x1ccc05f85790a26 0x39c3a1800b02aa))) (q (q (w 0x45e21d83ce8047 0xd0421e81c30aa9 0x1f6c27b411b8016 0x39c35d874282ab) (w 0x61c56141c3817e 0x73e5c388d301be 0x6840aa88570d91 0xd9c08d83c307a2)) (q (w 0x10f403085e7159e 0x21a4393834106f6 0x8c0e1874505d6 0xa4005802f07ee) (w 0x39c3a181170e76 0x1d12011c579017e 0x1be40cc40298452 0x1cc400585ef088a))))))) (q (q (q (q (q (q (w 0xbe28b873b0046 0x16d2014ca4d0051 0x1cf205fc2eb05d2 0x1d0c39d802f0052) (w 0xa2c126828e8053 0x1cec55c8028805f 0x51c3db80aa8053 0x24ac43780b308a2)) (q (w 0x24943f480ad08ee 0x15c428987310bde 0x2c943328647132a 0x2c1408263055e) (w 0x2c8c27386190046 0x110c1c740ab8052 0x2b40828736815b 0xa459185b90c32))) (q (q (w 0x2b44a38744815b 0xa405587331156 0x1ce4011800b0e62 0x2b607080288157) (w 0x143413e81590a49 0x2152070cb510bd2 0x151447f40e787d6 0xde45a880e10bc2)) (q (w 0x1fa4068886b01ce 0x1ccc2c485690e6e 0x2cc1e640e193da 0x2b431280e0820b) (w 0x1cf42c480290bde 0x22ac2bb80230e62 0x2b601480230e62 0x162447e85570161)))) (q (q (q (w 0x1ce405580ac81c3 0x2b64ce89ba8157 0xe542f38a250cc9 0xa0421e8b810682) (w 0xa427380230016 0x2e02055c0ab0c32 0x2c140843d0526 0x95c0578378822f)) (q (w 0x226423a81dd145a 0x21142dc82af1842 0x2c8c3b4860b0cb6 0x1cf43a185130ae2) (w 0xa4011800b0502 0x54416240af8156 0x16ec1df83bd0846 0x100c1bc83dd095a))) (q (q (w 0x109c0a2411b88b2 0x1bc41ee84d908ba 0x16ec110840506f2 0x9b418181dd0996) (w 0x1c9c08d8b4504ae 0x2ddc17584e710d2 0xa0415785131842 0x15c40558743164a)) (q (w 0x2c8c00580230e8a 0xd4c4b3411b8052 0x18c41388a5d0996 0x2c8c05587430236) (w 0x2c941578b770052 0x46e011800b0502 0x46c306860f0219 0xabc61080291646))))) (q (q (q (q (w 0x8c0058281164a 0x144c2b880ab0e86 0x2c541388c6a821b 0xabc08685991162) (w 0x8c0058281164a 0x15c428980ab0e86 0x15c428988ae821b 0xf7208dc0ab0e86)) (q (w 0x8c00582811766 0x51619080ab0e86 0x26a41ee83eb0e8d 0xddc2e186f11766) (w 0x8c2b885130502 0x132c0148b230016 0x2c542cd810d0c4e 0x4360558743028a))) (q (q (w 0xecc01b88210361 0x4341bc85bb0772 0x15c4591811b028a 0xa4140873d0a26) (w 0xde00580af0046 0xc32057c65b1235 0x1543ed810d85d6 0xa41408731055e)) (q (w 0xdc28b800b0046 0x196c3a28577124a 0xde055874308a6 0x17e202ac0ab0e85) (w 0x15dc0118281055e 0xf72055c00b04c6 0x230c08e411b887a 0x2b2c41c813110ae)))) (q (q (q (w 0x4340a387db05b2 0xd0408b85e70852 0x1ccc39883dd1702 0x46c3fb80ab0e8a) (w 0xa42bb803700aa 0x2e00582810046 0x8e03c83010281 0x8c1be88ff0df9)) (q (w 0xdf2014c0c701fe 0xde011811900d2 0x19a02acbf915a1 0x307a023c03f008e) (w 0x19e51980d30c52 0xa2c01785910505 0x2ae2d686ee805f 0x196c51687c70c61))) (q (q (w 0xebc3e740c78c16 0x3fe26683d90a5a 0x1cd2086cd030e7d 0x45e2f787ed1216) (w 0x46647e869104cd 0x17342e8837f14cd 0x45c005810c823b 0x11141e7874309ce)) (q (w 0x45e3ca87450b06 0x462098c49d0df5 0x10aa08cc5891016 0x92a0a2c3f101d6) (w 0x21320aac3210922 0x239a0d8c37917f2 0x11ec1d441c38bfe 0x156c28785b10386)))))) (q (q (q (q (q (w 0x2d0a0e1c5a70bfe 0x23c20edc58d02ca 0x7fe1bc8ac509be 0x258a110c18f0d45) (w 0x7bc662422985ca 0x124c05284088497 0xdd406e40a58c1a 0x2c263891881bb)) (q (w 0x37624980dc849b 0x19cc65785930dd1 0x180405a80bb181a 0x18844ee86230baa) (w 0x250205ac2471812 0x2ee05a86210742 0x1b3a128c9f30e65 0x178c205425f89c6))) (q (q (w 0x9b6409800e84d3 0x124421f8bf90a05 0x3ae075842e8507 0x87e2aa83bd043d) (w 0xa4e2c685f50a49 0x1cca14dc2eb1721 0x244439942ad81a2 0x96612c8732855f)) (q (w 0xade0a082130119 0x173a068c0d105a1 0x25f215fc5af14a6 0x78c188861f03c2) (w 0xb4616a87328587 0x1cca0bdc17b0e65 0x9dc399416f82de 0x9ee13d873284ef)))) (q (q (q (w 0x1cca169c7ad0e65 0x9e439942d58f5e 0xaa6154873284f3 0x1cca13ec27d0e65) (w 0x1f74399427f84fe 0x35613180d485b7 0x1cca066c0cd0e65 0x9cc39940cb8196)) (q (w 0x34e069873284e7 0x1cca13ac2750e65 0xa9c399417582ea 0x95612a8732854f) (w 0x1cca12bc2570e65 0x5dc39942cf859e 0x5f60be873282ef 0xad20c0c1810e65))) (q (q (w 0x98c0c142b584c6 0x9c613887328307 0x1cca16cc2d90e65 0x1fd439942d785ae) (w 0xc7e47987328607 0x1cca130c2610e65 0x233439943479182 0xd6647f873286a3)) (q (w 0x1cca1bbc8f90e65 0x2574399437b9296 0xe16486873286ff 0x1cca1c7c9430e65) (w 0x26d439943919132 0xe864d78732872b 0x1cca1d4c99f0e65 0x283c39943ad9342))))) (q (q (q (q (w 0xec63908732875f 0x1cca1dfca550e65 0x274439943eb95c6 0x100e55d873287f7) (w 0x1cca202ca230e65 0x23dc3994407909e 0x108e59d87328843 0x1cca212c7e30e65)) (q (w 0x218439944279152 0x114e4f18732885b 0x1cca22ccd230e65 0x1ea4399445d936e) (w 0x1146131845088bf 0x1cca230c69f0e65 0x26c399437d86fa 0x28605087328137))) (q (q (w 0x1cca231c85f0e65 0x1c0c399446593b6 0x3ee07d873288eb 0x1b6224bc5f70e65) (w 0x20a439944a584c6 0x131e33f8732895b 0x1cca166c2cd0e65 0x98c37f42c18582)) (q (w 0x134e46187328997 0x1cca004c2630011 0x6ac39942638702 0xe0640287328357) (w 0x1cca26bcc1f0e65 0x1c5439944e598a6 0xa601487328a33 0x1cca01bc0370e65)))) (q (q (q (w 0x344399406780ce 0xc5c42c8c6281a3 0x1dfc005877c862f 0x7c628981f08a3b) (w 0x331c67c84830099 0x159c57385ff0b12 0x5e00b89d8809b 0x120e060882d04d5)) (q (w 0x195a291cc990a69 0x2d2296c659118a 0x2ec27840b588fe 0x2d623f80b5096e) (w 0x2ee39e883b160d 0xd2c29ac5890a7d 0x1e2c1bc874309a2 0x252439e824d0406))) (q (q (w 0x252447042038cbe 0x20da126c4690cbe 0x51c311830b05ca 0x16a42d5824d0f76) (w 0x63c51e854302ba 0x16244f684c70e6a 0x156c28781170e62 0x80c39b800b0e7e)) (q (w 0x93632f89490e7a 0x37c14a86930e69 0x112426683d90fbe 0x9343a18af907ba) (w 0x45c39f87310406 0x139c3f687410016 0x147400187868407 0x197421c80fe849b)))))))) (q (q (q (q (q (q (q (w 0x298c34b40ff8892 0xd2e2c48cf9106e 0x131e1ac896906f9 0x9f2268c439154d) (w 0x1f42167c257059e 0x1cc48c453f875e 0x1426266850917f2 0x10b416085e716a5)) (q (w 0x12b41af83690086 0xb061d685328087 0x15ec209899b0cb1 0x178c2178b510b6e) (w 0x104e1a084290bce 0x8e01b802306b1 0x16242c88cf702d9 0x5960b28818806f))) (q (q (w 0x5b61f48435145d 0x20441f680090fc1 0x1d7a004cb3702aa 0x13141bc415587d2) (w 0x10e405183ed8fbe 0x10e442540a382aa 0x10240518b9907d2 0xde2051c3e90872)) (q (w 0x126424683e90676 0x176c51340a38146 0x16fc65241558512 0x5560c781548513) (w 0x55417185970d29 0x228c114822e82ab 0x2402117c0c101b2 0x102623b892b0fe6)))) (q (q (q (w 0x2eec3e487610061 0x16244bc40318296 0x188460486230c06 0x152623f892a891b) (w 0x147a2a5c3d11451 0xfc152454f8166 0x12a020c3630082 0xd141b140498092)) (q (w 0x10602480408097 0x19cc27a83c919a1 0xd160648ba48093 0x3a1e4c0570a95) (w 0x152e61184250196 0x16a419889590831 0x5ec1df4331896e 0xad4156441986b2))) (q (q (w 0x178c2f2881f0ffe 0x12dc3a74551894e 0x15be0bd827c8aaf 0x2b820bec17d04f9) (w 0x2fe42804571894e 0x9940f385cc8a03 0xf465841e78466 0x1974266891a8aef)) (q (w 0xbe42fe87588af3 0x77c46785910466 0xf6c21c85028467 0x119a0abc4cd02ae) (w 0x33f21edc61107de 0x334091446785da 0x784451458d80c6 0x174c36d862c83c3))))) (q (q (q (q (w 0x164630386410d7a 0x164e1f880ed0861 0xe645b80390fad 0x24ac1238c09045d) (w 0x165e4a388d4845f 0x188c48085210d41 0x1384057452188ee 0x16865fc894c8b3b)) (q (w 0x2ba18bc0c1062d 0x196c1278ad91652 0x114439b45b18016 0x1ad417487568b6f) (w 0x1404c84c10fae 0x286c3184005848e 0x82445b40998c5e 0x11744aa420985e2))) (q (q (w 0x94428a816f001e 0x2f3c1c880a1063e 0xbc61ca82551832 0x117645f81ab1075) (w 0x34bc68b82ed1929 0x233c2d38cdd15ee 0x293439e44c18bfe 0x1174260873f0356)) (q (w 0xf722ddc7430e8a 0x16ee20885bb004e 0x6a607a81a911d5 0x1140ac846104f9) (w 0x133c0c381430372 0xb8c0798a8f02a6 0x8dc5e2872f04aa 0x6e639782d908ba)))) (q (q (q (w 0x55a03fc2e300fd 0x281c1cf873b0ece 0x8ac39386c70d2e 0x299c2e685cb0476) (w 0x286050873082af 0x350c30d803d0a81 0x188449586c10ba6 0xbfc3a2403d949e)) (q (w 0x8e440b407f80fe 0x11dc47d422b8e4e 0x1e0c001878c8473 0x11761a081ac873f) (w 0xaba19bc3371475 0x7922e1c3fb04a6 0x1cc20f2c4c70cd2 0x5dc39841d183a2))) (q (q (w 0x17364a788d482ef 0x2de41f8a4f016d 0x22f6c8810e61 0x45c14845f38ada) (w 0x17d623f86228523 0x2af20e6c1cd0e61 0x6dc2ef85ff0a36 0x1b1c63a86e70e3a)) (q (w 0x57c123870b0d82 0x33413e41b782c2 0x22604488b68a37 0xfa45c780a51589) (w 0xb9c11840a58686 0x8c63e4830b0622 0xe406bc01901ad 0x1a2c23045df8fae)))))) (q (q (q (q (q (w 0x2c5a2fbc0b30e86 0x3c1be80630042 0x11840748377070a 0xaa41fd82af053a) (w 0x232303c2ff04aa 0x1e40ce82110762 0xb4c211806306fa 0x3bc0748461001e)) (q (w 0xbfc12a87ff053a 0x75c03a81b28763 0xbfc27086ad0286 0x34410e8d288847) (w 0x1cdc01384a70aa2 0x1ac21187390002 0xa940cf825f06f2 0x1d040dd82ff04aa))) (q (q (w 0x138c419812881a3 0x17413885948253 0x20cc1bc81230652 0x84047419f80c6) (w 0x19a408a8bad04fa 0x8c096819f03ca 0x1cdc01382490252 0x1184007800100c6)) (q (w 0x3cc07780e90e72 0xec415381bb01a2 0x1f6c17f86070e82 0x139c0a5814d0e4e) (w 0xfd2068c14704aa 0x3bc0078115887e 0x247c5ac412d81d2 0x1d04154865f09ca)))) (q (q (q (w 0x33409687370022 0x3cc39c82ff04aa 0x4b607480ef001e 0x2d642ac8053123d) (w 0x1d04154865f185a 0x14e17f82550022 0x2c7a0cfc2a90e55 0x79612a82510d12)) (q (w 0x38439e832b0e0d 0x97e21f873a843b 0x8401283d30481 0x97c10e882702f6) (w 0x114c0cf87410376 0x1c9c029873701a6 0x3c096872f0292 0x3cc07780e90e72))) (q (q (w 0x1cec64b8743028e 0x359c152402581a2 0x135417f802508b2 0x34439d814704aa) (w 0x14e21f8130804b 0xc2468f82fb0679 0x162411b80b102ba 0x1d0439e883b0e86)) (q (w 0x325c0d586370502 0xbfc07d87310016 0x10640ee40d1804a 0x16942da82df03fa) (w 0x162419e8d1f074a 0x8cc39882370c6e 0x18c01381290e86 0x53400087270e6e))))) (q (q (q (q (w 0x3c230873b0eb6 0x3ec3a0873d0e72 0x95417f808701d2 0x940d585390016) (w 0x3ee08380d101e6 0x3ec094c7db0e75 0x34409440fb81a2 0xb6c2b7800e825b)) (q (w 0x11840a6872700d2 0xdf40a381070e76 0xbfc04388c906b2 0x3ec12a812d01a2) (w 0x1ce42dd8025804a 0x3462dd8738810f 0x30c16988a51865 0x3cc26783af05aa))) (q (q (w 0x1cea043c255010e 0x199c1bf40fb829a 0x3c03f89ef0e86 0xb4c03485ef04aa) (w 0x3cc1d782d50186 0x3ec3938025028e 0x21e01280d1010e 0x1a944e48a2104c1)) (q (w 0x11841ac842100d2 0xa841ca80c3019a 0x9543a082af068e 0x1c9c0438107028e) (w 0x2c5c14e412d81f6 0x18c06183590042 0x3c1c2827904f6 0x3a4083825508c2)))) (q (q (q (w 0x3ec393812d01de 0x61c4c4412d828e 0xe84061873d053a 0x3a4230800f070a) (w 0x1d14005873f01de 0x41c01282550e82 0x162446a4131810e 0x143c2af87390a4a)) (q (w 0x10840ac873d080e 0x68c06182610e62 0xab423083590e6e 0xd1c39f82a1072a) (w 0x9543a0800b055e 0x4c40968087020e 0x107c4e78384810f 0x4a4012825501a2))) (q (q (w 0x1cfa096c0870186 0x1d0c3a2813199ba 0x1d041a389cf12ca 0x4a401282e3025a) (w 0x21c0778255134a 0x2222096c0ef05aa 0xbc412881b30872 0xb5403f87430722)) (q (w 0x3cc2678381072a 0x4a4012825501a2 0x1cf20cfc12d010e 0x261c64e81871312) (w 0x3cc404843b0702 0x6ca0ddc00b0e7e 0x9541508395022e 0xe3c0f241178016))))))) (q (q (q (q (q (q (w 0x2c12a842d12ca 0x19400f82b683fb 0x26c09c812f026e 0xf740f286890186) (w 0x3c128801303fa 0x1c9c0dd811701d2 0x9543a2872f0292 0x4b40948025028e)) (q (w 0x21c0cf87410016 0x123c3ef83788027 0x1c9c0798699093e 0x94068872f0292) (w 0x4c15487410252 0x1d0c2428876810f 0x1cbc20f8737010e 0x4a43a0874501a2))) (q (q (w 0x21e00982a9004a 0x3c1ac856f013d 0x50c022821b08c2 0xa941d78107099e) (w 0xb3204dc0f304aa 0xe641c981fb0116 0x3c1bc812302f6 0x40c168806908c2)) (q (w 0x4fc356804500f6 0xa941d781070286 0x1cda022c0f304aa 0x42420285ff042e) (w 0x51c03f809b0e76 0xaa43a080d10e8a 0x22e04380250026 0xde42c68471001d)))) (q (q (q (w 0xb641d784df10ae 0xac4494409b915a 0x11342c381ef13fe 0x1d04398811f0266) (w 0xd2204fc06905b2 0x3c494808d06ba 0x43c1df817b03d2 0x27c42b807b027a)) (q (w 0x26c356804500d2 0xa9c0a380fb0e4e 0xb6406883af01e6 0x940458743010e) (w 0x6e400982a90e82 0x1d04068808b0e86 0xa9c39882a9004a 0x4e04381070026))) (q (q (w 0x46a012c0690671 0x1f5412640458886 0x22e07d8726810f 0x104a046c55b0da9) (w 0x10e4284409b89ba 0x3462b1891c813f 0x29a074c00b1511 0x2c29640a78152)) (q (w 0x2ae2d780aa8153 0x71a003c4db000d 0x54401140fb88da 0x4260a884c68047) (w 0x1cc2004c43f0011 0x5c4398410f847e 0x46e0b78730822f 0x1cc208fc57f0e61))))) (q (q (q (q (w 0x15d439841238b06 0x4ce2c08730825b 0x1cc209bc57b0e61 0x8f439841398556) (w 0x1860308730827b 0x1cc202dc05b0e61 0x5d4398405980b2 0x5261538730827f)) (q (w 0x1cc20b7c19d0e61 0x69c39841718342 0x5ee0d2873082eb 0x1cc20b9c1730e61) (w 0x17c398417982f2 0x6760d1873080bf 0x1cc20cfc8dd0e61 0x6d40d941a18392))) (q (q (w 0x6160da81848347 0x16120c1c1b50305 0x6d415a41a5836a 0x6ce0da81f2834f) (w 0x60a0dac1770a65 0x60e297853303ea 0x9920dcc17b0aa5 0x19aa0ddc58703b2)) (q (w 0x27604e88db08fe 0x13dc1d1844b0401 0xa5408b81cc838f 0x45e02f81ed05ee) (w 0x194087805b0129 0x7260ce800e80cb 0x3c0a180650105 0xee40d384fd069a)))) (q (q (q (w 0x1ef4215889f09fe 0x122407489710cb2 0x7e42f485eb04ba 0xa043fe82a508be) (w 0x19617f86370016 0x30ca041c341113d 0x178c07486590a9a 0x19603282ff0106)) (q (w 0x20e18085b90151 0xbe409782d100d9 0xdf2036c0cd024e 0xd4c21540a98a8a) (w 0xafc34b40cd8862 0x17fc23d84bb09d2 0x5e41928314824f 0x22dc01d89a6825f))) (q (q (w 0x1d40d1403b851a 0x1d0c013873680eb 0xecc05683e483b3 0x32942b985130b7e) (w 0x12b400740ad8682 0x227456241e5884a 0x3c58c851504ba 0xc7420a8921019a)) (q (w 0x3361f48a9d0646 0xb1a0f4c833169d 0x176c44741ed8ad6 0x63c34a8a270b4a) (w 0x144c0bc892683e7 0x67c2fc41fd825a 0x3340f242018246 0x12c40c38aa4819b)))))) (q (q (q (q (q (w 0x7962d3819b050a 0x86e5868a911179 0x8764528b3d001d 0xb6069802d06ed) (w 0xaa40f2c0f303c9 0x67a119c5190ab2 0x17e211ec97501ee 0x152c066423f8246)) (q (w 0x8fa066c3e9153a 0x179c0c1423f8272 0xa7c10c81a28483 0x3b612e80ed121e) (w 0x96c151816f03b9 0x72210cc9e105ee 0x7263ff87fd04ba 0x77c0ad822d1495))) (q (q (w 0x9360bb8426845b 0x1bac57480891105 0x91c35580390612 0xe9c20d403985d2) (w 0x48c4924089883a 0xa7410981a084a3 0x976221823e84b7 0x15f419082410e35)) (q (w 0x97e0c788b48483 0x7ea03ac07900e9 0x9860b98069021e 0x5ce2cd81730a61) (w 0x7be0f781f503a1 0x367a0fac11b063d 0x3d41c0426589c2 0x7d207ac149033a)))) (q (q (q (w 0x65a0fac14905ae 0x65e27082ff01e6 0x8ba138c1490805 0x9f2117c52108ee) (w 0x134c0078245027e 0xebc06f80f10516 0x19542fe821684fb 0x16c047428585c6)) (q (w 0x173c00783c300c6 0x36742d28c0b01e2 0x51c17183050cb2 0x8bc3a1405b89c2) (w 0x4c39a40638002 0xa2e1998540845f 0xf601e858f14cd 0x3d40a485f70499))) (q (q (w 0x1ac03b8378852b 0x2da03bc0910126 0x175c2e98ae91196 0x33e40ab4091817a) (w 0x1cd414a873c816f 0x55e11d8816817b 0x3cc13281510e4e 0xb8c32c85a50e6a)) (q (w 0x544132429589c2 0x21a439a872701e6 0x1cd214ac60b052a 0x1cba150c669032e) (w 0x17bc6a882a1052a 0x367214ac8bf0e76 0x65439380df02a2 0x19642d281e702ae))))) (q (q (q (q (w 0x30406c82e305ca 0x1cfc12384110172 0x27742708a390e5e 0x1cec45f80630c16) (w 0x11446844063852a 0x15e4251833b08d2 0xc942a740d987b2 0x3c099805f025e)) (q (w 0x46456d8cb90e7a 0x10e426687350e86 0xf6c2d0419581b2 0x120c24684690996) (w 0x1d0c57489dd1146 0x91c06c873f0e5e 0x18c45f81951472 0x366334819680c7))) (q (q (w 0x1ce2031c0630e6d 0x10243d041958002 0x1eac2b08791010e 0x83c03181950ab2) (w 0x166c130406380c6 0xb0c2758c0884c3 0x99c0a786ca852b 0x18c39b414f8736)) (q (w 0x99e099812e80c7 0x91c0b582950d19 0x5ae4ee88a30032 0x98445687d906f9) (w 0x98630582d90956 0x5041e883d7097d 0x89432c8c0b0126 0x544185831105c6)))) (q (q (q (w 0x18c13887348127 0x134c1a18b828283 0x89613b827f0bd6 0x16942e38c1b0cb1) (w 0x177427b86e10c5a 0x9c6535800108f2 0x221439382610e79 0x6d618981b484c3)) (q (w 0xe8c261850d1426 0x11e4579827109ee 0x18dc39e872f0266 0x4a42708a470002) (w 0x24a130c60b04c2 0x24e03084e10c16 0x7ec33e859f06f1 0xbe408d810f00d2))) (q (q (w 0x24c02d827d1b3a 0x1384305806102a2 0x16e45683af05b2 0x16c09482710e5d) (w 0x98428784e10e4e 0x504031860b110a 0x194439282f880b7 0x1d0a049c1510caa)) (q (w 0x16e39f873b00b6 0x1b4c34b896b1a1d 0x316427b84170746 0x293c0858a4709e6) (w 0x17840da410b88ee 0x18409980931202 0x4a4045873d09c2 0x1cec23b88df0216))))))))) (q (q (q (q (q (q (q (q (w 0x16c2f786190cd2 0x16e0ca814100c6 0xcbc2d288750359 0xa740c389c718aa) (w 0x1cfc12a814900fe 0x1d0c26680bd0e6a 0x134c02f812e817b 0x42e0998b990a7e)) (q (w 0x12144d580910d15 0xb8c2fe89c28123 0x2dc6928d750526 0x2b9c2c4850f1a3e) (w 0x244397810b0e7a 0x1d0c26680bd0e7e 0x16e031805b01fe 0x33e41d2839d0ba1))) (q (q (w 0x35c422b86e880c7 0x16c0ca40919a76 0x236c1fe405b917e 0x52c23740b788ee) (w 0x16e02d8736817b 0x42e3a181190e79 0x4663c885c10f09 0x174c58885a90515)) (q (w 0x188c310858f13b2 0x46e23b89011ae2 0x1cd2032c0f300c9 0x25b412280df051a) (w 0x1d0c45783790596 0x7c2097c73b0812 0xfbc459800f02f2 0x22bc0b9837903ba)))) (q (q (q (w 0x5c40ba8513026e 0x61c0974141871a 0x4dc289838d16a2 0x192c424412f8682) (w 0x15542f487b50c66 0x65645c860b0aa6 0x203c2f588490c65 0x22dc49182e301be)) (q (w 0x215c1bc8195030e 0x22b445c84e10c16 0x6541da8890832b 0x13840418a390e5e) (w 0x1cd439d883b0216 0x42e0978341026e 0x5ec0dc85e90d1d 0x16c1a081370216))) (q (q (w 0x17ac45c89ca8217 0x241c26d808305f2 0x5cc457885706f2 0x23543a1874d0c16) (w 0x4dc289840916a2 0x42c39d8d5100b6 0x42c39c80011076 0xfc4023800e8217)) (q (w 0xd0422e89a300aa 0x1ce4023c43900e6 0x156008805b026e 0x2d440a0410b8216) (w 0x422097c1370a26 0x16e442b817509a6 0x4dc53c8b510aa6 0xc4c3dc41098682))))) (q (q (q (q (w 0x5dc29885330b0e 0x45c00741418a26 0x5ec48780f5053a 0x4dc39a82550292) (w 0x48208bc10b00b6 0x146a090c3d107ae 0x4ac293832d02b2 0x143409083630626)) (q (w 0x4dc03081090bd2 0xb6402d812f0682 0x17c00741098216 0x424393412180b2) (w 0x16c09788850e7a 0x11e40308b328213 0x4ae189872f0e4e 0x11e4579820704dd))) (q (q (w 0x284c0b9c72f148e 0x4dc08487db0256 0x45c02d88850682 0x42602d812f1076) (w 0x544034810f0129 0x1d0c084873a812b 0x45e09681408213 0x42c02d812b90fa)) (q (w 0x42639d810908ee 0x424097c8d50e71 0x5ec17f829c8213 0x42423b812a8283) (w 0x15439d810b00b6 0x8a434340558e6e 0x16e00c80c50bbe 0x356417281e3017d)))) (q (q (q (w 0x21a44dc815709ea 0x3160a6823b0796 0x2f423e855704dd 0x1402d40bd8296) (w 0x1e409e8222800b 0x16e2dc81710602 0x75c17e898b19ad 0x196407282988213)) (q (w 0x138408482a3053e 0x69c39a82ff01e6 0xf7430580550bde 0x4262f782a081cb) (w 0x2f143c38d4d0d95 0x174c301856d0be6 0x11dc350862102b6 0x15431b81090e86))) (q (q (w 0x65c08c410981ca 0x39433481090ee2 0x29d408e40e58bde 0x186c1f1871308d6) (w 0xcc01d82290d82 0x7cc172815b02be 0x336c3fc8221153e 0x91c0c78d4f15d2)) (q (w 0x15b411b860b0c32 0x15407284e10e7e 0x221434180508077 0x56c0af8033050e) (w 0x336c3fc8221153e 0x39411b803b010e 0x195201dc73b00aa 0xb8c06f832f184e)))))) (q (q (q (q (q (w 0x14666d87f902aa 0x1443d082851789 0xec33480e509c2 0x14602a856d0bde) (w 0x18945748a4f0079 0x1e1c23b8a851ae2 0x15b42f980510e86 0xec02a80e5048e)) (q (w 0xd5c65c403b8e76 0x17402b800f0b26 0x7e403a87f0807b 0x3cc13285d90286) (w 0x178c19781f280a3 0xf8a03ac42b085e 0xbfc02840e58172 0x51c02887348213))) (q (q (w 0x13345e2886f05c6 0x1d2028c03b00aa 0x1443fc80df0872 0x1542b2803b099a) (w 0x83c01d40518e7e 0x180c10b403b80a2 0x42e079873480a3 0xde447288d90c65)) (q (w 0x1ca41da815110ae 0x10c42f588850ffe 0x182c45688b90682 0x17ac44f411d8106) (w 0x4743a48751156e 0x13846a885390216 0x17bc02a81a70076 0x203a085c5ef0542)))) (q (q (q (w 0x2adc08ec7fd0bd6 0x69c27080f305fe 0x15401d85ef0c16 0x1dc406c810b0ee2) (w 0x65206cc5ef0216 0x1c9c1a08573076a 0x1cbc39e8489110a 0xec51c8d4f09c2)) (q (w 0x1d0c30580d900aa 0x17bc33482848217 0xe2427088b70c32 0x11dc0288a8501ca) (w 0x3646b782470216 0x11a06cc73b00aa 0x2f12023c7730ae6 0x15406c844905c6))) (q (q (w 0x42c03287768217 0x19606c84cd0076 0x2adc07985e50239 0x69c5e282e3008e) (w 0x15426685ef13da 0xee06c803b00ca 0xe2433c82f31245 0x120c05c82e5050e)) (q (w 0x2a1411b89dd178a 0x1542b6803b048e 0x1542f987388077 0x564110403b8076) (w 0x1cd416c8225008f 0x4c09482b30e7e 0xec02a85ef10de 0x152032c74309c2))))) (q (q (q (q (w 0xed41bc40d990de 0xdf4169800f0d5e 0xacc04183af115a 0x36400981290116) (w 0x19401d80550bde 0x18a032c74309c2 0x2a7c2d58015006e 0x349411b825f0442)) (q (w 0xa1439a873f0ada 0x21bc0098477149e 0x19430c85ef0cd2 0xde270803b00aa) (w 0x8e420085c9002d 0x333a00bc56d08ee 0x1bd40de828f0066 0x163c2618189089e))) (q (q (w 0x346c27883ab0b6a 0xce11b84771762 0xf141fe83e1002d 0xbc1c38cce802f) (w 0x3494019801710ba 0x8dc0a58a4f050a 0x11dc2b684110c6e 0xec11780d8802f)) (q (w 0x17bc3348016805f 0x15403285390c32 0xec01b80d9005e 0x5f200bc73b09c2) (w 0x151c0d6402f85a2 0xce26685e30c22 0xde39a801310dd 0x14fc1bc82d30151)))) (q (q (q (w 0x152031c2b307b6 0x1cd400b84cd0212 0x9ec07982b280cb 0xfc007801f0042) (w 0xde4281839306c2 0x122c4d183f117f2 0xd0422e80730136 0x1542f780650872)) (q (w 0x19600b84cd0076 0x10e4250803300c5 0xa04266803b0bde 0xce02a801700ca) (w 0x1d44d580df11d9 0x1cfc3978743031e 0x1334019843901fe 0x15400b856d00ca))) (q (q (w 0x18e26982628067 0x3c00f802109ad 0x140c1c98361007e 0xfc45fc83790566) (w 0x1174039809b085e 0xa0401984390682 0xec02a85ef00ca 0x36200bc017099a)) (q (w 0x17cc39c8017028e 0x6da00bc73700aa 0xe417284b70ff2 0x64183809d01ae) (w 0x277445180bd178a 0x91c54283e70ada 0x15b411b86048033 0x5341e58048803f))))))) (q (q (q (q (q (q (w 0x2a7c00f8c75002a 0x8dc0c7897f0442 0x40c011401f8ada 0x23bc393403389b6) (w 0x14a405284288073 0xee21a83e9171e 0x9a405989dd0859 0x13841f48b7b0ca2)) (q (w 0xc7421a80170e6a 0xec334824f06f2 0x231c00b816d0bde 0x11fc0e3403b802e) (w 0x28c01d403f9582 0x5e40e8403b802e 0xfa024c05f0266 0x295c01d403f8296))) (q (q (w 0x144ee403b802e 0x1cba002c8a3007e 0x138401d4055807e 0x1965c787428077) (w 0xbd45b7863d02ad 0x13ac1188c5e80eb 0xbac35540838976 0x48c09c8b2e8137)) (q (w 0x1d12054c741013b 0x48c21e80bd8fee 0xbac18540d98e82 0x13ac586873e81ff) (w 0x2c39a82eb01fe 0x2a605480d90e82 0xde42cc8511115d 0x1e0c55880ae81b3)))) (q (q (q (w 0x2b1456683788207 0x4762ce87448217 0x5ec0dc85e9151d 0xde428a80a68257) (w 0x2d845c78b2d014f 0x2d1c1f484a501aa 0x50e1f484371566 0x1992096c12d0a61)) (q (w 0x48c420831d0a52 0x139c234891707f2 0x53423b8736829b 0x2a43a180a90e82) (w 0x1d2406481008153 0x214a064c3e9087a 0x1cfc45d873d09be 0x2c48b83f90626))) (q (q (w 0x11a423b87410e6e 0x27f429441018152 0x2be30580af0cb6 0x1d040a6c00b0e7d) (w 0x22b425581fe82ab 0x2cc559873682b7 0x1dda0afc74108d2 0x2cb454e879b19e6)) (q (w 0xfa421b8ab30eca 0x14aa0b6c781046e 0xfa4305865b015e 0x31743bc40af886e) (w 0x2bc5968a9d0f3a 0xfa421b8ab30eca 0x2a7406440af8206 0x1d9421b83e90276))))) (q (q (q (q (w 0xfa421b8ab3168e 0x11a40b680af020e 0xc843cd40af8e6e 0x11a43c083f910c6) (w 0x11a400581428193 0x40c43d874a8207 0x2a40af80af0192 0x2be0aa87410202)) (q (w 0x3cc21e815b0455 0x1d0a064c73d0e6a 0x2ec2081c469023a 0x226c0c586c7140e) (w 0x169c2b1867103b6 0x158c0644107846e 0x1d0c23581070b4e 0x56a064c1030276))) (q (q (w 0x3243974103887a 0x40405480af08f2 0x2dca054c1550e82 0x4d410d40af887a) (w 0x2a439d40c985d6 0x3b208ec5050203 0x422006c00b001a 0x13145fc40ed89c2)) (q (w 0x133c21d850301e6 0x4d668187348213 0x2c39f81530212 0x42421d81ca8213) (w 0x11a408e87430202 0x2cb418e80a68203 0x2d1c25280d516c2 0xfa41fc84371566)))) (q (q (q (w 0x1402053c7370016 0x494330843b099e 0x35639d84690e86 0x29c06a84850e5d) (w 0x1d0408080a908d2 0x2a609e8754814f 0x17ea06ac8470e6d 0x29ec29b41018246)) (q (w 0x8619283690042 0x15f401083c30b9d 0x13142d041098876 0x49633a8cba823b) (w 0x2a7456581e9001d 0x50e21a83e9125e 0x168a0adc43907d9 0x4cc02485370496))) (q (q (w 0x17e02f82668093 0x57e122882b1229 0x3b20b6c4b50e2d 0x4e42f640ed828e) (w 0x70451b80a482e3 0x169c21e83e91462 0x5d62db89dc814b 0x42e03084ab0215)) (q (w 0x22b4085808b01fd 0x48c052843d02ea 0x156c06440a58e82 0x1d0421e80a50e7a) (w 0x1d0a052c1550e8a 0x2c39f87451a06 0x1cd2052c741014a 0x2943a0809d813a)))))) (q (q (q (q (q (w 0x3fe03082dc814b 0x1cf2085c10d0e89 0x5d6148813912ee 0x1d0c08581798e6a) (w 0x10f400580a5079e 0x3a052c7410246 0x42e27082c9028a 0x1fdc4ee80b300be)) (q (w 0x1d0c470843d0246 0x29c21e81230fee 0x1d0404e8741014a 0x158c11b8108813b) (w 0x42609d873e814b 0x424123887f0f39 0x2c14081b31662 0x169c61589328213))) (q (q (w 0x4a4081808a828b 0x169c2e986c28207 0x8dc2b1830f05c6 0x40c18782e3028a) (w 0x19940a6856301e6 0x1cd4273843d16e6 0xcda081c2370212 0x1af436d810706de)) (q (w 0x76c44d818b0322 0x40c0a6873d0ce2 0x1d0404e8411046e 0x2e6456e41038e8a) (w 0x169c05284151012 0x492052c00b0e7e 0x62c0c886c10c36 0x1cf433881db1136)))) (q (q (q (w 0x1cd40518737014a 0x29c11b873f0e76 0x1d0404e81090016 0x21ba052c7450206) (w 0x2c59881b301da 0x6cc0768310814f 0x1cf44f687431792 0x8dc005843d014e)) (q (w 0x2763a0809d014a 0x4b2052c5b710c5 0x2fe443840a78a26 0x2a40ee40ed8492) (w 0x1a5c30188648153 0x41e29088d48207 0x1d12084c09d0e71 0x48a094c73512ae))) (q (q (w 0x1fdc3a1412d8366 0x1fa4437817d8246 0x4a40a5874111aa 0x21bc12e41298212) (w 0x52c3a088d50e6e 0x14f2094c1090252 0xdcc1ba83990bce 0x2cc3e68b53081e)) (q (w 0x48c30c83210a92 0x1fa439b847f11c2 0x4a443789370e82 0x1fda084c14b0212) (w 0x1cba094cbc9025a 0xf3a084c73b0212 0x4b63a084450246 0xe7a0c4c1b312c9))))) (q (q (q (q (w 0x12f4043813b0252 0x2c04e812d0312 0x1d040848743088a 0x142c0a3886e810f) (w 0x252424d80dd17f2 0x1d04222823f0cc2 0xc04387370212 0xe3a1809d0e72)) (q (w 0x21e3b98d030f39 0x48c5b88d030e89 0x1d040a68735088a 0x1d0206ec0030212) (w 0xc08480dd02ea 0x1f3449d800e81bb 0x126417780210776 0xd7c27c84fb104a))) (q (q (w 0xc844a4800917f2 0x1864222857d0922 0x1cf42d38563046e 0x860a689ed0e8a) (w 0x111401086370331 0xc4f681090e82 0x335439b402181ba 0xe39780030042)) (q (w 0xda438d85e70eb9 0x1d12010c4430642 0x5f412e87350d66 0x1ce40a688d50fd2) (w 0x37604e873b0e82 0x22ea084cb4f0481 0x1b0436981bf0632 0x226c5a1818b0b16)))) (q (q (q (w 0x1cf40b0867103b6 0x12a411b81090ac6 0x5543a080030fd2 0x27439c88d501ba) (w 0xf743c040dd8e86 0x27439c88d501ba 0x1984220806e81bb 0x3743a183dd0e86)) (q (w 0x1be0018741013a 0xd94401833f1065 0xc841a281210042 0x8622181230016) (w 0x1abc1bc83d11099 0x237c275830a81bb 0x12dc25986e5050e 0x1cf439a845b02ca))) (q (q (w 0x1ce412e873b029a 0xc03786190042 0x5fa094c741013a 0xc03080dd0a6a) (w 0x1d04221812300de 0x4ee04586f6825b 0x2bdc3a28249025a 0x4a430c80210e7a)) (q (w 0x1d04001809d029a 0xf24045412980de 0x129c3e6876510de 0x1cf419081091066) (w 0x4a44f684430c32 0x4a603780030e82 0x9740108b71010d 0x1864001809d0246)))))))) (q (q (q (q (q (q (w 0x4a4148873f0882 0x863a0800b00de 0xa4401081090e79 0x12743a0844100de) (w 0x2582001c0030252 0x862ff8481192a 0x1cda043c2530391 0x3bc04341098006)) (q (w 0x312c08440878392 0x242077c06f0e76 0x186c060831b06d6 0x17340838bf70dae) (w 0x2161ef806f010a 0x4e4043805f11c1 0x11dc30c87450e6a 0x3bc04280b3185e))) (q (q (w 0x4243a0806f029a 0x21604e873b0e72 0x21e25884ed1439 0x24ac05c80c10235) (w 0x53404289ed0ac6 0x1d0439d810908ee 0x340c0bc408580de 0x11141488199029a)) (q (w 0x24603780850e82 0xbb42ff88cf0041 0x53443b8cdd05ce 0x111439c81990e6e) (w 0x1d0404e809113da 0xe042800300de 0x18fa010c25d0e69 0x293a037c5ad0976)))) (q (q (q (w 0x1cf2042c39b0e1e 0x161c2c48159014e 0x1b32048c29704d6 0x7845d5409d82f6) (w 0x89c1068308814f 0x162c56385ca8183 0x7f4489800e81df 0x13446468120820f)) (q (w 0x4dc21c807317f2 0x4264b780ac80e7 0x73c0c384b103a5 0xe7a08dc2eb11a6) (w 0x174c4464123802e 0xbac5ba85910c8a 0x29e05381930b4e 0x10e407981530239))) (q (q (w 0x3c02b8076823b 0x49c46841299482 0x275c3d988510156 0x4b600b8782824f) (w 0x56409cc13316bd 0x136026800282ab 0x102056cc8d0159 0x32642f5800f0eba)) (q (w 0x106190840d1226 0x148a084c3410211 0x347c23481590b0e 0x60a0acca4f1a1a) (w 0x1c04289857312a2 0x4a63e2812882cb 0x1cdc2db847906e1 0x4ae1a0812a82eb))))) (q (q (q (q (w 0x253434c81470ded 0x3cc0ad849f07aa 0x22fc056883a82f3 0x1d0a0bec4390076) (w 0x277439a8cd502f2 0x1cbc05187370b6e 0x5d60ba872e82f3 0x1ce401d8bff0e89)) (q (w 0x3ac00741838006 0xc8c56284df1726 0xe5c205849306da 0x2772075c3e9086a) (w 0x82c39a80eb0166 0x5d40c1874300ca 0x1cbc39c81790e76 0x56e079815a80cb))) (q (q (w 0x56c39a817d0191 0x10e403281530942 0x1d14039873f099e 0x32600187390076) (w 0x5ec095821f1585 0x4ae07981370682 0x119c2eb81e70aed 0x12c46a2850712c2)) (q (w 0x1843e280950d5a 0x169c0ab8d170e4e 0x22b4095873f117e 0x50c39b88350e86) (w 0x1ce401d87450502 0x32439d80650006 0x20cc406837880cb 0xfa406784df09b2)))) (q (q (q (w 0x3e422a40c9886a 0x1b14377869d155a 0x1bc07281d50b1e 0x1442e288d10412) (w 0x46a028c5ff08ee 0x19439a81370682 0xc39c803b0e8a 0x36642b80d8819f)) (q (w 0x33c39f88bf014d 0x1d140328735048e 0x19600187390076 0x1cd4123869b0009) (w 0x3840598296800b 0x2e9409040a78b12 0x147c5fc80b306d2 0x29c39e83210922))) (q (q (w 0x76420884c9087e 0x33e00180650022 0x29c39e40e1917e 0x41c00440a78266) (w 0x224c5fc849905de 0x10fc28983210922 0x19420884c9004e 0x33a004c1370006)) (q (w 0xc09b80091076 0x2407080028013 0x2445f80a70e76 0x1324008843f03b2) (w 0xc03284110e76 0x41c02c804a8013 0x161c1cc85f50e5e 0xc8429788930eba)))))) (q (q (q (q (q (w 0x4dc30c80090a26 0x260425884728097 0x17f42ea847b01d2 0x24430f8623160e) (w 0x139c03f809d0e8a 0x20ec1fb81370c32 0xc03285890c6a 0x246004804b0e7a)) (q (w 0x1afc07e80d70111 0x2ec00d85d508f6 0x2774451898f0c46 0xc2c486350bea) (w 0x244002401b8e7a 0x241fb804b0e7a 0x27439a40058a72 0x1cdc3a28b4900a2))) (q (q (w 0x2409b8005002e 0x240a002c00300ca 0x3bc1c184f10b4a 0x59c35f847b078e) (w 0x162444a85250c6a 0x552025c07f0a1e 0x11a431186a10b0e 0x147c059805f0082)) (q (w 0x4cc03f861900aa 0x1d14025873d0642 0x2445f8331185e 0x1439f85c10e6e) (w 0x6a020c00300ca 0x6e00185c10a2e 0x6c05a85c102d5 0x1cfc00180410e6a)))) (q (q (q (w 0x160328009000a 0x14004c8d503b1 0x1cfa002c00300ca 0x13439e8109028a) (w 0x142b685ff00fe 0x6e001803b0e8a 0x1405284a30239 0x28c39b801b0e86)) (q (w 0x79439f401b8872 0x69c00d873d0212 0x10e400285ef0ada 0xc01d87450e76) (w 0x10604d80048037 0x1cd2025c4390159 0xec3a2801b0082 0xc840b2401b8006))) (q (q (w 0x7b439e849117f2 0x1ce40048005087e 0x1cec001801b0992 0x242b684c08083) (w 0xc00d80050e72 0x21ca026c0410e7e 0x135406882830ba6 0xc8404283550d96)) (q (w 0x1cfc21f81ed0e7a 0x2f1402687450082 0x14004886f028e 0x6c39c873b0992) (w 0x91c56b40418006 0x7b439e83210082 0x1ce42648009087e 0xc002873b0036))))) (q (q (q (w 0x494041815e8037 0x106002801b1976 0x164c01e82b9001d 0xecc0d783bd0456) (w 0x32941c682890b4a 0xec00d83410ae6 0xf600280030ada 0x169c25a8d2f012d)) (q (w 0x1bc01e873f12c2 0x15b44f6873d0bfe 0xec3a2801b000a 0x14439b404d8006) (w 0x1cbc02687350192 0xec3a2801b17fe 0x2e4655404d8006 0x6fc07980350082))) (q (q (w 0x8dc4848075034e 0x1cdc18b81610bde 0x15b401d87450036 0x1d0c10580050006) (w 0x5b201ac73d009a 0xf1c1e2819b045a 0x8dc5d881a70a76 0x142b6801b0bde)) (w 0x1cfc2d38517009a 0xec3a28035007a 0xd639c80f30006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,983093),(2,434216),(3,9408875425915441774749),(4,8322490455),(5,2040039),(6,9187446923794593243177),(8,123703179010133),(9,12281348129),(11,17114497145),(12,309521583406448620907729952809),(13,786485),(15,37783396438947093193089065),(16,136903492288552),(17,77077212061951150754242612),(18,7674624745370176069767),(19,139102516093015),(20,77077212075463598836686900),(22,9187446939737511731252),(23,8449410521610939695156),(24,38386973846481628467372061),(25,9408825852231861542964),(26,12281626677),(27,3624304681),(28,1153061707440652304),(29,17114521721),(31,8389402653),(33,70126147119328882568233012),(34,16980582617),(35,90716621955113),(36,623990998330158984835948912680),(37,1144041314314887383),(41,123709353599123),(44,9195020328),(45,1148544910317723688),(48,9731907624),(49,8449455563654527238196),(51,8117540287062052216884),(54,9408699751442496397364),(56,9335174023513430991036),(57,127008694263848),(59,539804727765020336780639010951),(62,8191178622027387027601),(63,12819292285),(64,1148531716178313370),(67,633902376145346309061804949537),(69,15033565217),(70,56631627538511),(73,633902378359523120183638106248),(74,7674624743720103247912),(76,9445872513899270996140),(77,69822679785513),(79,1153061707440644256),(80,1031427681042202664),(81,15101255893),(84,56221397012697277078241320),(85,4686036005705858367546),(87,140754200338647),(88,68726456885284),(91,68725986992148),(93,125352715165764),(94,1139547610493419646),(95,33551454981412405790564396),(96,468430990793367593),(97,12819292332),(98,468430442849558545),(99,9408979025201760682172),(100,14430150813),(101,117107988783156),(102,972895731307700276),(105,117107988668468),(106,138552692973661),(108,76473118411319671793352861),(109,572014334193360937),(110,70125741290928470404169863),(115,986407079945412756),(117,1139528917520580756),(118,140202833780893),(122,968374534258720808),(123,69825901027369),(125,563003285842878496),(127,8560302678877800636456),(128,1153058408301527080),(129,309514329593235979305451094045),(130,81920126541909),(133,140202229817476),(134,126452361044023),(135,97318390079528),(138,123709353599109),(139,69823915254531130474790952),(140,8486511197878789865557),(143,136904835899432),(144,9799016488),(145,1139528367697019001),(147,38388006927210595406528556),(148,8043573137643249221777),(150,116556689252436),(151,14362312789),(152,126452361044030),(153,15638241320),(154,100064081977447),(155,15638257704),(156,1062975420436348968),(157,1835152),(158,97318524297256),(159,90718635196456),(160,9408879910273146044456),(164,101717106917416),(166,2039910),(167,311992325771538845284184719380),(172,69218862368699819735081013),(177,9445872513899271258321),(183,100617059360808),(184,1121522215793647656),(185,5755821049644962996256),(187,125905154768936),(189,127005875298344),(191,990910679572783238),(192,125905155432500),(194,1026915284114505769),(198,572014334193418278),(206,100616522227752),(207,136901613223976),(208,8560118009300832780328),(209,1035923583015108649),(210,1117020816129425449),(212,968374537145409671),(213,127008962437172),(216,70125999554385141145075847),(221,130300516933668),(225,4686036001307275042902),(226,10134659209),(230,8560118003803140194344),(232,8560118009300698333224),(247,8744801627218558124072),(250,1139511322648936488),(256,136903693598760),(257,140202833248376),(258,9408839390520346288263),(265,12819341489),(268,9408668240540165390376),(269,65289927034751440615432254),(270,534855084593230303423527796868),(272,56628540153892),(281,75263602232825042374025268),(282,2751701009),(286,75264081852643770513154100),(292,140202431127709),(294,8449437548705657290792),(296,136903493353512),(298,12282388532),(299,12550823988),(300,12013690932),(301,574461306762619314506298589224),(310,999917878961651844),(313,103916265185332),(314,101715899752500),(316,846777896961998900),(317,828760198978109492),(318,532371042199193122554918633512),(319,846777896022474804),(324,1144041314314805454),(333,69826370789398),(340,136901614297140),(342,117108525670452),(345,136351858475049),(349,968378385838825650),(350,1153045209396535389),(352,70126147029240944149037108),(354,76774980719648480066453646),(356,140202229817479),(359,842263300809064500),(363,139100905906228),(364,139100905775156),(375,1044953874766004359),(379,140200551833772),(380,17114325164),(385,9408979012007419551796),(387,28412966872730374338822148),(390,4161085472),(394,623991905946860888497117528197),(403,1031444175731146949),(412,936836693155217543),(414,68726859538473),(419,828762946817654836),(421,309516445619280200825825509420),(424,9334881264244320411700),(426,68723033874473),(428,103915527053364),(438,139103053717710),(443,1121496923536261172),(445,1153058409375260724),(446,1148513574035103796),(447,9445872477611964604468),(448,828762947891413044),(450,828760199582089268),(453,8707908163813103665289),(456,139100905914420),(458,828762948495392820),(466,59380607868976),(468,1022420481855488052),(470,1022418281489924148),(471,118208037281844),(474,140203236384913),(475,1035950524204638342),(480,1071978770998018193),(486,53332153114644),(501,7859141735599918260276),(505,9799082121),(509,1121500773101920308),(511,1035953267144056873),(522,118209782145156),(530,118211795263540),(534,117107988676660),(537,9335174023513430990996),(547,1040448615468048421),(557,8389402701),(561,1139511871331786804),(562,1044961022799028276),(570,9334881264242776244252),(584,125909182669013),(586,8080633274370245238932),(587,1153058408301518900),(599,1135030266232430748),(612,123709421158521),(617,86321663098932),(631,53332555735081),(652,1121523865061089332),(654,116556286443604),(677,1031442526463115316),(696,64382863906313925882445969),(710,66497856775238581174181940),(715,572010484829167671),(728,631425893781122042577962041500),(729,9371959417022582866041),(734,855785096552194183),(737,1121500773101895732),(758,1121522215793655848),(761,66526292647977),(762,68726725287965),(772,55617339782618253926056023),(777,9408969982263881269300),(782,8560320687229130383496),(794,68726725288027),(796,68726255525973),(827,213858904293420),(830,932333093527847048),(852,1819524071667630112),(855,112710479126663),(856,572013784035156030),(859,69825901346871),(860,9371981942711529709673),(863,3320792278522472734724),(869,4648863265240792809516),(872,468430992672481327),(878,8486515701484524347494),(889,1076479072627450006),(892,8523276329),(896,127008962683044),(898,139105066664108),(904,57179973722149),(908,1139534415078260870),(909,1121517267790217412),(942,9298203974172413665476),(972,136354743525417),(984,126452360847430),(993,3837386676579804168214),(994,14631444625),(1005,10469777441),(1012,14563606612),(1014,14563606624),(1015,6509895697),(1019,1148557009912398040),(1021,7932847631706153353351),(1024,15637348452),(1048,262161),(1049,121510330744989),(1053,15301812329),(1054,15905824860),(1057,237585),(1064,69825498669118),(1069,6510313489),(1070,468400752277233669),(1075,1153061709319880926),(1076,6510067729),(1077,972894631258988692),(1079,335904),(1083,8523849820),(1084,136901613240372),(1085,6509895709),(1091,1044961022799683748),(1098,68726389776452),(1110,139102919516317),(1119,15436030057),(1128,69827377856604),(1130,8322211925),(1135,8389435484),(1164,1153061707776245979),(1174,1126024165952250003),(1176,140204444524769),(1183,68725986951197),(1187,572025878663061559),(1202,1139547610023633080),(1209,495453140528439334),(1210,136904567357624),(1211,136904567431352),(1220,69825901404198),(1223,8389607525),(1244,59380608016401),(1255,116558702747783),(1259,69827377872958),(1270,68726255165481),(1272,9261305965378909757502),(1280,1153061709319749822),(1282,572013784303329321),(1285,4058752127208975163433),(1291,572010485097603104),(1306,122609976590540),(1310,486445391383175204),(1318,8523849829),(1319,8389361723),(1353,468429892288651341),(1356,9334908288592877338781),(1359,4464575966839121977352),(1360,563006585048571945),(1366,1824027674583752780),(1375,563007134804607024),(1388,9445881522747927675086),(1391,69827377872990),(1401,53332622876701),(1403,69827377815646),(1404,1139547610023657656),(1430,125908847091925),(1432,136904567349432),(1439,828762948696850567),(1441,59380540940324),(1449,1031443076219551892),(1466,69827176546359),(1470,130307430326444),(1479,139102651064525),(1481,118761685901447),(1488,16913375373),(1501,6510067741),(1506,507945),(1510,1148557009039925461),(1530,563016480653590596),(1532,15101280465),(1535,69827377766429),(1545,139104932864184),(1546,140204444491960),(1553,125908511531156),(1559,572025879065796695),(1569,1130524467044843668),(1580,368672),(1594,47832447107091),(1601,1148557009912447198),(1621,81073589989720068),(1646,69827377815614),(1656,887277854189723746),(1658,97318457409577),(1677,59380607877161),(1679,8389492795),(1682,507949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1cd201ecb8f01d5 0xec3a280350136 0xd600280030e72 0xc01a89ed0011) (w 0x6ec2974041800a 0x1cf42b985130642 0x17cc39b84470082 0xc01a8009000a)) (q (w 0x1b2c19a80c08083 0x2cc42e8159060e 0x19a4437814f010e 0x17bc11b8bc510f6) (w 0xa041aa861909ce 0x6c617874500fe 0x1cfc550873d0642 0x1cdc004856d0082))) (q (q (w 0x1400180350be6 0x10400c87348083 0x6c01a80090be6 0x19f2001c003000a) (w 0x15c41bc40058226 0x1d740214019892a 0x144c190843f0ae6 0xab4257401b8006)) (q (w 0x28c6118b2d0512 0x37c10d40358006 0x1062d382eb0536 0x9540bb813304b5) (w 0x13600180a10292 0x152c21a8b9306d9 0x1460018743165a 0x1443a180270e71)))) (q (q (q (w 0xc0cf85ec80ab 0x19602a874080bf 0x20043f485190e69 0x1cfc1fb84b90d6e) (w 0x1c2037c0030016 0xc219896504e6 0x15428b806e80e3 0x194038873b0e72)) (q (w 0x1fda028c0510e86 0x1443a288010fd2 0x19402a83f70a2e 0xea429840518e86) (w 0x10fc5fc804280ab 0xc19081330922 0x1be2d38b7480cb 0x1ce403780350e7d))) (q (q (w 0x1442ff86370c32 0x1bc00d873e806b 0x186401a89470e76 0x194a01ac0510bfe) (w 0xd6462185b90602 0x92400c83271066 0x18405440198006 0xab40a882cf005e)) (q (w 0xfc4dc872f0e4e 0x2e842c38701117e 0x17a402886190272 0xc0998177110e) (w 0xbe03287410e76 0xed415681510031 0x19a4393872f0e7e 0x18643f7803f003e))))) (q (q (q (q (w 0x1d1401d87390e76 0x1d040178051006a 0x38c65540198006 0x1cbc19782350f86) (w 0x13c00a80ed06c2 0x10fc11b8221153e 0xec39c818f18ea 0x22fc5fc80158e8a)) (q (w 0xc8400d84910e7e 0xbc00c80510c32 0x13200cc0350e82 0x524126842d033a) (w 0xc01b80030e6a 0x84c2de40198032 0x6740a481a1039a 0x10d4066401b8006))) (q (q (w 0x1bc39f401f8006 0x20f429b402f8e6a 0x1c6c13a8469006b 0x10c3ae85e716a6) (w 0x1864190857d12ea 0x110c001801900a2 0x4f416240198032 0x36409484df00f6)) (q (w 0x22b41d7815104fa 0xc099873505b2 0x10e3ed8172806f 0x5c3a282eb006d) (w 0xde39a80190e82 0x1d0c06a81170261 0x21443938043006e 0x5c3a282eb10d2)))) (q (q (q (w 0x1ce43a087350e6e 0x21da01bc0030032 0x5c3a1874501aa 0x15c3fd404d8032) (w 0x33d4108821501e2 0xb64094806306fe 0x1f6c0458463115a 0x8dc175830f028e)) (q (w 0xdc02682b30e8a 0x139c00c80170cce 0x293c05540378006 0x13623b88d113ae) (w 0x1d0439a80370e71 0x1d144a38008806f 0xdc00c80170e6a 0xba41e28102806f))) (q (q (w 0x52c5dd893f18b2 0x7ac0f7805480a3 0x156001817703a2 0x52c22d80fb00a1) (w 0xde01b874080a3 0x1cfa02bc0190e6d 0x2c0228065847a 0x1c601b87430006)) (q (w 0x1d62be80450179 0x1c601b874300e2 0x199405785970e71 0xd203dc4e70c6e) (w 0x19940858181064a 0x186427380af087a 0xb0201ac0030afa 0x5dc02c835b09a6)))))) (q (q (q (q (q (w 0x8441be40598006 0x1640e88055039a 0xb8202cc00302ee 0x95c298835b03de) (w 0x9ec13f83ad0582 0x2da041c00302ee 0x17c02c80830166 0x15f430c819f0e8a)) (q (w 0x216a02cc003006e 0xa4007408388ee 0xd9c1b483b7064a 0xc3e2815101ba) (w 0x13e02781bc810b 0x21400382e30619 0x63c11b8151009e 0x1e397873f0ac6))) (q (q (w 0xde467a84e30409 0xce4357807700d2 0x1192034c7c502a2 0xa4049800f0bc2) (w 0xde203bc00302a2 0x1dc27183b70c3a 0x136c48c407780d2 0x1c2f8807780ee)) (q (w 0x1cbc0418727009e 0x1d14028818f0ac6 0x186403d800b0e7e 0x11dc01a87390afa) (w 0x1a40074007846e 0xeb4019825908ca 0x414023800304f6 0x20c3978727009e)))) (q (q (q (w 0x1d14028818f0ac6 0x16411b80070e7e 0x2c2be80350e72 0x1c430c807b08ee) (w 0x162003c03700ae 0x2cc439c88d50b2e 0xc02b8037033e 0x1140328074806b)) (q (w 0x116001800b0e86 0x604192805d0629 0x1994164800f09a6 0x15f4057843d075e) (w 0x13c04240478006 0xc082803280a3 0x13e0c7804e8067 0x1ac088808106f1))) (q (q (w 0x18c1ac8079011e 0x13c03b80690be2 0x1d1401987c500a2 0x158c02387390b2e) (w 0x1cfc3ed808b031e 0xd411b80450c32 0xdc00584e70afa 0xc003814700ae)) (q (w 0xc13d40078e6a 0xd600182788067 0x32a01bc0030559 0xc06940458006) (w 0x13e0018168808f 0xb62028c00304a9 0xc16b40598006 0x18e001830280bb))))) (q (q (q (q (w 0x21e2032c003068d 0xc1a840698006 0x1c6001837680d7 0xdfa03ac00306f5) (w 0xc1c240778006 0x1ee001839080f3 0xeba040c0030729 0xc30940838006)) (q (w 0x21e00183ea810b 0x1092044c00307f5 0xc1be408b8006 0x2460018462811f) (w 0x125a049c00308e9 0xc21640978006 0x27600181aa8137 0x1462051c0030701))) (q (q (w 0xc15440a58006 0x8e0018022814f 0xa2033c00300cd 0xc2c640298006) (w 0x2ae001819e8153 0x170a056c00302ed 0xc09f40af8006 0x4e0018012816b)) (q (w 0x28205cc0030291 0xc12640a18006 0x30600181f4817b 0x8ca065c0030401) (w 0xc07a40cd8006 0xb6001802c819f 0x17a001c00300d9 0x1c39d406d8876)))) (q (q (q (w 0x1cfc45f804081a3 0x1d02069c0d10872 0x12c06880d300da 0x12e37c80d10c6e) (w 0x12c06880190991 0x1fb402f874080db 0x147202fc06d000e 0x1d02068c01901ee)) (q (w 0x17fc037814d00da 0x1b402f80d1025e 0x4b43bf404b8096 0x1b600b874480bf) (w 0x1be02587410032 0x16ca036c06d0e81 0x12c3a240d1802e 0x1bc003873b1262))) (q (q (w 0x1fc15d40078e6a 0x1c05c80510097 0x3cc040807a80df 0x1c05080b90e86) (w 0x7dc1c5406f80de 0x28405c80ad00aa 0xd3c30e4055800e 0xac121804906e6)) (q (w 0xbdc0e280af03a2 0xae33280550432 0x12602b806f025d 0x2cc04e80b70231) (w 0x1bc00380b9017a 0x1e4a02ac0570092 0x2cc02a8789079a 0x1bc00380b9017a))))))) (q (q (q (q (q (q (w 0xaf456f405580ae 0x20c42d388770e5a 0x4436e80d10cc6 0x4c04e8019002e) (w 0x186402b806f000e 0x463a080550092 0x1bc05e809d0055 0x1d40b880490c32)) (q (w 0x47c12d816f0036 0x14405080b9015a 0x444bb80070022 0x21ba008c0070172) (w 0x4400380198026 0x6a454c81dc800f 0x30c0288083001e 0x10d4136401180b2))) (q (q (w 0x2e4c51a401b8116 0x2e3c022809b0036 0x1e9200dc03d086a 0x32400d875317fe) (w 0x11c05a80328057 0x349468f81268067 0x6c3a1403d8b12 0x20ec39e82eb007a)) (q (w 0x1cdc01580070e6a 0x1cdc00f873b0e72 0x2a4c018401b8e72 0x4f43828098803f) (w 0x20c0948007021e 0xae456805902a2 0x26467a821113e1 0x164094834100ee)))) (q (q (q (w 0x36c159873f000e 0x5443a188ad0056 0x10c393804d0106 0xbac43488511076) (w 0x1c00d86370cce 0xae3a0873b0e6a 0x144049804b0e85 0x30a018c0cf0172)) (q (w 0x3cc3a1829f0182 0x2e40288031007e 0x96012800e8063 0x1c9c0a880a90022) (w 0xf0c02c80830fde 0x13cc27a846901aa 0x92008c01307ee 0x544054807d0f8a))) (q (q (w 0x20c45687ef0e4e 0x11a423b874300b2 0x1c39e402581e6 0x8dc0ef86a8807b) (w 0x2ab43f7872700fa 0x13dc01e856b1526 0x3cc00884b1004a 0x2bcc39740118026)) (q (w 0x11e400f84f6804b 0x12ec39e872f0ad6 0x4c50b8011004a 0xac00d8031000e) (w 0x244035800e8023 0x1d04008873a8037 0x10f406540118e72 0x960088739003f))))) (q (q (q (q (w 0x10dc028802d0439 0x2044e781a28057 0xb607980a300ca 0x2c018c00707fd) (w 0x11600880250087 0x28c17181870319 0x1ac00d84150112 0x1cd42af81c30e86)) (q (w 0x114034873d0e7e 0x1c01280110016 0x34015802c8037 0x1a400d800b0e6a) (w 0x3600880250086 0x28143b8843d0199 0x343c8878f004a 0x1ce400380110016))) (q (q (w 0x1cd400984f2801b 0x4639b84770972 0xd40c2862b00cd 0x29c028807100f2) (w 0x1d0200dc007012e 0xae00680258012 0xae0158a4d0079 0x1cfc17586b10019)) (q (w 0x2cfa016c02b0016 0x6c04d8989030e 0x2c39a873f00a2 0x1fa4010803d00d2) (w 0xb41fb85ef0e86 0x1fa4080401b8056 0xc405583f70bde 0x1864332802b0016)))) (q (q (q (w 0x1dd2010c6370036 0x12e43f4809715ee 0x841fb85ef0016 0x6c31b86190cca) (w 0x182200dc00d0056 0x156c35b876d014e 0x1044097877b0a3a 0xac2f7800d0972)) (q (w 0x42010c0070036 0x8400d800d005a 0x26c38c400d8e76 0x6e21c87388023) (w 0x10439f8bc500e5 0x1ce439e87410ace 0x1c175800d0036 0xd043d840218e6a))) (q (q (w 0x3400d842f065e 0x133c003873d0e72 0x84006873901e6 0x1cd401880ca8037) (w 0x6c39c843b0016 0xb8c66e4021801a 0xae4b98187053a 0x1d0c39e873f0b4e)) (q (w 0x29c0528af90ab2 0x1ce421d802100a2 0x1c006801b0016 0x19dc353804e8037) (w 0x2934004801a8043 0x2ac3a04009807a 0xb44b28740805b 0x1d0a016c00d0012)))))) (q (q (q (q (q (w 0x1d02016c02d026a 0xb40a640098012 0xc4034402d8012 0x17fc01740318016) (w 0x2c01889650e86 0xb6016800d0012 0x43400d88d50e6d 0x2401687350016)) (q (w 0x3460987428037 0x3600d8009014e 0x1442d3855b0055 0x3400d8009014e) (w 0x24005873f0e7a 0xec3a24009800e 0x1d04006c0090e72 0x1c42012c0250037))) (q (q (w 0x7435f8021078e 0x2d0c36886351a3e 0x143c2c4808d17ea 0x103a010c55d0002) (w 0x1cec21f849d19e2 0xdc012850f0042 0xf42ae800100be 0x1afa010c0090036)) (q (w 0x188c00e8601090e 0x16240468b43131e 0x1574000872f0176 0x6c0128021000e) (w 0x6e3a08735007a 0x3420880270245 0x24b200ec0090e86 0x21c04d800f010a)))) (q (q (q (w 0x1d1414e816f033a 0x14405c803300fe 0x1ae400040218012 0x34010805f002e) (w 0x6c29c8515003a 0x63a08009000e 0x1ce200dc0090e89 0x6c400740258076)) (q (w 0x39c43581150242 0x1cbc09b803700a6 0x254047400f8e7e 0xae03087c500b6) (w 0xac41d80c50e4d 0x1c39f80170492 0x1cec21f800e8057 0x5c000872f0056))) (q (q (w 0xc4c07f8726801f 0x1cec21f80bb1086 0x439f8137007e 0x5c0138743001e) (w 0x6c0068735000e 0x8400b400f8e82 0x1c00485150f46 0x5ec03f829c802f)) (q (w 0x2e4028801d002e 0x1e7a00bc00f0002 0x2e400b87a70282 0x24000800f00a2) (w 0x2ac12887368003 0x7c097400f8002 0x35431140178002 0x18641fb8c150e76))))) (q (q (q (q (w 0x6c00780170b12 0x1c39e80010156 0x411a80388003 0x2afc27788de801f) (w 0x9c3a182370e7a 0x1c000873b0ada 0x5fa00bc01b004a 0xa419f83f3000a)) (q (w 0x138c0a883c10046 0xdc073886b06f2 0x142fa872e800b 0x16242a185a50276) (w 0x1cf4287818f0ad2 0x31a002c0070002 0x194c27182f900ba 0x7632d860b1906))) (q (q (w 0x1d0c00e85a51415 0x15a4005873f000a 0x439d873d0e82 0x5c3f48735000e) (w 0x2c3cb40058036 0x43cc85690ac6 0x9c0064017800e 0x400c8004801b)) (q (w 0x2df417740058e6e 0x44305806302c6 0x10fc32e849b179a 0xf0c00a4011800e) (w 0x162444a8d1b0626 0x443a1873d0e6a 0x17bc29c81a5002e 0x6400380090002)))) (q (q (q (w 0x4600080050036 0x2c4184815d017d 0x162419e8d1f074a 0x8dc00b873d0e6a) (w 0x1c000800d0e86 0x340098310801b 0x360008011046e 0xdc32f800f0e5d)) (q (w 0x1fa400d82030e82 0x1639b8005001a 0x24036400d87ee 0x5741a54009801a) (w 0x150c2d585a9147a 0x5c2c4850f031e 0x162468f80050002 0x64378000801f))) (q (q (w 0x219c56c80030de5 0x2c32d8a010b62 0x35446f4003801a 0x1cf408580030e86) (w 0x1cec003800d087a 0xe00d800909c2 0x197c04f81470001 0x6004801b0006)) (q (w 0x14000800f025d 0x24005873f007a 0x431c812e8007 0x601e873b000a) (w 0x2400d80691829 0x30002 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u79 Z346 79),Z1341,Z2346,Z3351⟩,⟨(R u79 Z647 79),(R u79 Z1599 79),Z2482,Z3754⟩,⟨Z929,(R u37 Z1908 37),(R u100 Z2689 100),Z4122⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R (R Z2196 u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R Z1391 u123 123),Z2370,Z3469⟩,⟨Z722,(R u100 Z1752 100),Z2560,Z3866⟩,⟨Z969,(R u37 Z1959 37),(R (R Z2802 u117 117) u120 120),Z4152⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1230 u96 96) u120 120),Z2261,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z479,(R u85 Z1482 85),(R Z2406 u15 15),Z3521⟩,⟨(R u79 Z774 79),(R u100 Z1799 100),(R (R Z2615 u59 59) u179 179),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1017,Z2009,(R (R Z2855 u117 117) u120 120),Z1017⟩⟩,⟨⟨(R u100 Z186 100),(R Z1282 u81 81),(R u101 Z2317 101),Z3302⟩,⟨Z528,(R Z1550 u96 96),(R u79 Z2427 79),Z3649⟩,⟨Z898,(R u100 Z1866 100),(R u56 Z2652 56),Z4033⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2939 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R Z2166 u122 122),(R Z3129 u53 53)⟩,⟨(R Z376 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2353,Z3415⟩,⟨Z684,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2486,Z3773⟩,⟨Z941,(R u37 Z1913 37),(R u56 Z2764 56),Z4130⟩⟩,⟨⟨(R u65 Z69 65),Z1188,(R Z2217 u123 123),Z3199⟩,⟨(R u65 Z441 65),Z1424,Z2374,Z3489⟩,⟨(R u79 Z757 79),Z1756,(R (R Z2567 u58 58) u178 178),Z3902⟩,⟨Z979,(R u37 Z1970 37),(R u56 Z2812 56),Z4167⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2276,Z3245⟩,⟨Z492,(R u85 Z1490 85),(R u79 Z2412 79),Z3560⟩,⟨(R u32 Z791 32),Z1809,Z2630,Z3945⟩,⟨Z1037,Z2026,(R u56 Z2875 56),Z1037⟩⟩,⟨⟨Z287,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z550 79),(R u32 Z1558 32),Z2437,Z3665⟩,⟨(R Z904 u17 17),(R u100 Z1870 100),(R u56 Z2660 56),Z4048⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),(R u121 Z2943 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),Z2170,(R u121 Z3143 121)⟩,⟨Z403,Z1369,Z2359,Z3424⟩,⟨Z705,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3800⟩,⟨Z946,(R u101 Z1934 101),(R u56 Z2768 56),Z4134⟩⟩,⟨⟨Z88,(R u56 Z1195 56),(R Z2222 u123 123),(R Z3207 u122 122)⟩,⟨Z455,(R (R Z1443 u76 76) u96 96),Z2382,Z3496⟩,⟨(R u79 Z763 79),Z1782,(R Z2589 u122 122),(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z983 u81 81),(R u101 Z1986 101),Z2823,(R Z983 u81 81)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1254 57),(R u37 Z2290 37),(R Z3258 u123 123)⟩,⟨Z504,Z1533,Z2416,Z3632⟩,⟨(R u79 Z805 79),(R u100 Z1845 100),(R Z2642 u123 123),Z3954⟩,⟨Z1041,(R u100 Z2044 100),(R (R (R u56 Z2885 56) u64 64) u184 184),Z1041⟩⟩,⟨⟨(R Z296 u69 69),Z1325,Z2335,Z3320⟩,⟨(R u79 Z556 79),Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2675,Z4056⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3097,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u1 Z408 1),Z1381,Z2366,Z3430⟩,⟨Z718,(R (R Z1734 u33 33) u36 36),Z2545,Z3823⟩,⟨(R Z959 u17 17),(R u101 Z1939 101),Z2796,Z4145⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1201 56),(R u100 Z2254 100),Z3225⟩,⟨Z469,(R u21 Z1461 21),Z2388,Z3505⟩,⟨(R u79 Z769 79),(R (R Z1788 u33 33) u36 36),Z2594,(R (R Z3930 u12 12) u76 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),Z2850,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1271 121),(R u101 Z2307 101),(R Z3263 u123 123)⟩,⟨(R Z508 u76 76),Z1545,(R u79 Z2421 79),Z3642⟩,⟨Z883,(R u100 Z1854 100),Z2647,Z4018⟩,⟨(R u85 Z1062 85),Z2052,(R u57 Z2926 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1337 u122 122),Z2342,Z3325⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1595 79),Z2464,Z3746⟩,⟨Z925,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2682,Z4064⟩,⟨(R u85 Z1112 85),Z2135,(R (R Z3102 u122 122) u123 123),(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1133 21),Z2144,(R u57 Z3112 57)⟩,⟨(R Z349 u69 69),Z1353,Z2347,Z3357⟩,⟨(R u79 Z648 79),(R Z1601 u96 96),Z2483,Z3756⟩,⟨(R Z930 u81 81),(R u37 Z1910 37),(R u100 Z2693 100),Z4123⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2200,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R Z1392 u123 123),Z2371,Z3471⟩,⟨Z723,(R u100 Z1753 100),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z970,(R u37 Z1960 37),(R (R Z2803 u117 117) u120 120),Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1232 u96 96) u120 120),(R u100 Z2263 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),(R u85 Z1484 85),(R Z2408 u15 15),Z3522⟩,⟨(R u79 Z775 79),(R u100 Z1800 100),(R (R Z2616 u59 59) u179 179),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1023,Z2011,(R (R Z2856 u117 117) u120 120),Z1023⟩⟩,⟨⟨Z284,Z1288,(R u101 Z2320 101),(R (R Z3312 u96 96) u120 120)⟩,⟨Z532,Z1553,(R u79 Z2428 79),Z3651⟩,⟨Z899,(R u100 Z1867 100),(R u56 Z2654 56),Z4034⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u121 Z2940 121),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1143 21),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨Z385,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2354,Z3417⟩,⟨(R (R Z695 u30 30) u142 142),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2487,Z3774⟩,⟨Z943,(R u37 Z1914 37),(R u56 Z2765 56),Z4131⟩⟩,⟨⟨(R u65 Z70 65),(R u56 (R u32 Z1191 32) 56),(R Z2219 u123 123),Z3200⟩,⟨(R u65 Z447 65),Z1429,Z2375,Z3491⟩,⟨(R u79 Z760 79),Z1758,Z2579,Z3907⟩,⟨Z980,(R u37 Z1972 37),(R u56 Z2813 56),Z980⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u37 Z2278 37),Z3246⟩,⟨Z495,(R u85 Z1493 85),Z2413,Z3610⟩,⟨(R u32 Z793 32),Z1810,Z2636,Z3950⟩,⟨Z1038,(R u56 Z2031 56),(R (R (R u56 Z2880 56) u64 64) u184 184),Z1038⟩⟩,⟨⟨Z288,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2330,Z3317⟩,⟨(R u79 Z551 79),(R u32 Z1560 32),Z2439,Z3666⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),Z2662,Z4049⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),(R u121 Z2944 121),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),Z2181,(R u121 Z3144 121)⟩,⟨Z404,Z1372,Z2361,Z3425⟩,⟨Z706,Z1712,(R u121 Z2516 121),Z3810⟩,⟨Z954,(R u101 Z1936 101),Z2770,Z4138⟩⟩,⟨⟨(R u1 Z90 1),(R u56 (R u32 Z1197 32) 56),Z2250,(R Z3209 u122 122)⟩,⟨Z459,(R (R Z1445 u76 76) u96 96),Z2383,Z3498⟩,⟨(R u79 Z764 79),Z1784,(R Z2591 u122 122),(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),Z2824,(R Z985 u81 81)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z1256 u17 17),(R u37 Z2291 37),(R Z3259 u123 123)⟩,⟨Z505,Z1536,(R u79 Z2417 79),Z3635⟩,⟨(R u79 Z807 79),(R u100 Z1846 100),(R Z2644 u123 123),Z3958⟩,⟨(R u21 Z1044 21),Z2046,(R u57 Z2923 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1326,Z2336,Z3321⟩,⟨(R u79 Z557 79),(R Z1579 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3691⟩,⟨Z922,(R u101 Z1889 101),(R u100 Z2676 100),Z4057⟩,⟨(R u85 Z1108 85),(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨(R u1 Z414 1),Z1384,Z2367,Z3445⟩,⟨Z719,(R (R Z1735 u33 33) u36 36),Z2547,Z3824⟩,⟨(R Z962 u17 17),(R u101 Z1941 101),Z2797,Z4146⟩⟩,⟨⟨(R u1 Z103 1),(R u56 (R u32 Z1202 32) 56),Z2255,Z3227⟩,⟨Z476,(R u21 Z1462 21),Z2390,Z3506⟩,⟨(R u79 Z771 79),(R u100 Z1796 100),Z2606,(R (R Z3931 u12 12) u76 76)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),Z2851,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R u121 Z1274 121),(R u101 Z2310 101),Z3291⟩,⟨(R Z509 u76 76),Z1546,(R u79 Z2424 79),Z3644⟩,⟨Z894,(R u100 Z1859 100),(R u56 Z2648 56),Z4026⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),(R u57 Z2927 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1338 u122 122),Z2343,Z3326⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1596 79),Z2477,Z3749⟩,⟨Z926,Z1905,(R u100 Z2683 100),Z4116⟩,⟨Z1128,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3104 u122 122),Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2154,(R u57 Z3117 57)⟩,⟨Z370,Z1355,Z2348,Z3359⟩,⟨Z650,(R u32 Z1614 32),Z2484,Z3757⟩,⟨(R Z932 u81 81),(R u37 Z1911 37),(R Z2695 u120 120),Z4124⟩⟩,⟨⟨(R u65 Z67 65),Z1182,Z2201,Z3188⟩,⟨(R u65 Z437 65),(R Z1393 u123 123),Z2372,Z3475⟩,⟨(R u79 Z751 79),(R u100 Z1754 100),(R (R Z2563 u58 58) u178 178),Z3871⟩,⟨Z971,(R u37 Z1961 37),Z2806,Z4165⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u100 Z2266 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u12 12),(R u85 Z1487 85),Z2409,Z3524⟩,⟨(R u79 Z776 79),(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1029,(R u56 Z2019 56),(R u56 Z2863 56),Z1029⟩⟩,⟨⟨Z285,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1554 32),Z2429,Z3661⟩,⟨Z901,(R u100 Z1868 100),Z2656,Z4041⟩,⟨(R u21 Z1082 21),(R u57 Z2076 57),(R u121 Z2941 121),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨Z400,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2356,Z3418⟩,⟨Z703,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2488,Z3794⟩,⟨Z944,(R u101 Z1932 101),(R u56 Z2766 56),Z4132⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1193 32),(R Z2220 u123 123),(R Z3205 u122 122)⟩,⟨(R u65 Z449 65),Z1435,Z2377,Z3493⟩,⟨(R u79 Z761 79),(R Z1763 u97 97),Z2586,Z3908⟩,⟨Z981,(R u37 Z1973 37),(R u56 Z2814 56),Z981⟩⟩,⟨⟨Z139,(R u57 Z1248 57),(R u37 Z2284 37),Z3252⟩,⟨Z502,Z1496,Z2414,Z3612⟩,⟨(R u32 Z797 32),Z1811,Z2639,Z3951⟩,⟨Z1039,(R Z2033 u36 36),(R (R (R u56 Z2881 56) u64 64) u184 184),Z1039⟩⟩,⟨⟨Z290,Z1316,Z2332,Z3318⟩,⟨Z554,(R u32 Z1562 32),Z2444,Z3668⟩,⟨(R Z908 u17 17),(R u37 Z1875 37),(R u56 Z2665 56),Z4054⟩,⟨(R u85 Z1105 85),(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1158 85),Z2185,(R u121 Z3150 121)⟩,⟨Z405,Z1373,Z2362,Z3427⟩,⟨Z707,Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3813⟩,⟨Z956,(R u101 Z1937 101),Z2771,Z4140⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),(R u100 Z2251 100),(R Z3210 u122 122)⟩,⟨Z465,(R (R Z1446 u76 76) u96 96),Z2385,Z3500⟩,⟨(R u79 Z766 79),Z1785,(R Z2592 u122 122),(R (R Z3924 u12 12) u76 76)⟩,⟨Z989,(R u101 Z1988 101),(R Z2832 u53 53),Z989⟩⟩,⟨⟨Z173,(R u121 Z1265 121),(R Z2299 u173 173),(R Z3260 u123 123)⟩,⟨(R Z506 u76 76),Z1543,(R u79 Z2418 79),Z3639⟩,⟨(R u79 Z812 79),(R u100 Z1848 100),(R Z2645 u123 123),Z3959⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2048 100),(R u57 Z2924 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u79 Z331 79),Z1328,Z2340,Z3322⟩,⟨Z558,(R u79 Z1591 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z923,(R u101 Z1891 101),Z2677,Z4058⟩,⟨(R u85 Z1109 85),(R Z2112 u97 97),(R (R Z3100 u122 122) u123 123),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z415 1),(R Z1389 u123 123),Z2368,Z3446⟩,⟨Z720,(R u100 Z1749 100),Z2548,Z3825⟩,⟨Z967,Z1957,Z2798,Z4147⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u100 Z2257 100),Z3231⟩,⟨Z477,(R u85 Z1475 85),Z2394,Z3517⟩,⟨(R u79 Z772 79),(R u100 Z1797 100),Z2610,(R (R Z3932 u12 12) u76 76)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),Z2852,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1277 121),(R u101 Z2311 101),Z3293⟩,⟨(R Z511 u76 76),(R Z1547 u96 96),Z2425,Z3645⟩,⟨Z896,(R u100 Z1862 100),Z2649,Z4027⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u57 Z2928 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1339 u122 122),Z2344,Z3327⟩,⟨(R (R Z644 u5 5) u15 15),Z1597,Z2478,Z3752⟩,⟨Z927,(R u37 Z1906 37),(R u100 Z2687 100),Z4117⟩,⟨Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1141 21),(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨Z371,Z1358,Z2349,Z3412⟩,⟨Z671,(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2485,Z3769⟩,⟨Z936,(R u37 Z1912 37),Z2753,Z4126⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1187 32),Z2205,Z3198⟩,⟨(R u65 Z440 65),Z1422,Z2373,Z3488⟩,⟨(R u79 Z756 79),Z1755,(R (R Z2565 u58 58) u178 178),(R (R Z3895 u12 12) u76 76)⟩,⟨Z972,(R u37 Z1969 37),(R u56 Z2811 56),Z4166⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R Z2272 u76 76),Z3239⟩,⟨Z491,(R u85 Z1488 85),Z2411,Z3525⟩,⟨Z777,Z1808,(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨Z1036,(R u56 Z2025 56),(R u56 Z2869 56),Z1036⟩⟩,⟨⟨Z286,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2325,(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1557 32),Z2435,Z3663⟩,⟨Z903,(R u100 Z1869 100),(R u56 Z2658 56),Z4047⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u121 Z2942 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1154 u151 151),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨Z401,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2358,Z3420⟩,⟨Z704,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3795⟩,⟨Z945,(R u101 Z1933 101),(R u56 Z2767 56),Z4133⟩⟩,⟨⟨Z87,Z1194,(R Z2221 u123 123),(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),(R (R Z1441 u76 76) u96 96),Z2379,Z3495⟩,⟨(R u79 Z762 79),Z1765,(R Z2588 u122 122),(R (R Z3918 u12 12) u76 76)⟩,⟨Z982,(R u101 Z1985 101),(R u56 Z2815 56),Z982⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u37 Z2287 37),Z3257⟩,⟨Z503,Z1532,(R u79 Z2415 79),Z3613⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1817 u97 97),(R Z2641 u123 123),Z3953⟩,⟨Z1040,(R u100 Z2042 100),(R (R (R u56 Z2884 56) u64 64) u184 184),Z1040⟩⟩,⟨⟨Z293,Z1322,Z2333,Z3319⟩,⟨(R u79 Z555 79),Z1566,Z2450,Z3670⟩,⟨Z920,(R u37 Z1879 37),(R Z2671 u36 36),Z4055⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3052,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),Z2188,(R Z3155 u117 117)⟩,⟨Z406,Z1375,Z2365,Z3428⟩,⟨Z709,Z1732,Z2541,Z3816⟩,⟨(R Z957 u17 17),(R u101 Z1938 101),(R Z2778 u53 53),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u32 Z1200 32) 56),Z2252,Z3211⟩,⟨Z466,(R u21 Z1458 21),Z2387,Z3501⟩,⟨(R u79 Z767 79),(R (R Z1787 u33 33) u36 36),(R Z2593 u122 122),(R (R Z3929 u12 12) u76 76)⟩,⟨Z990,(R u101 Z1995 101),Z2849,Z990⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1268 121),(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨(R Z507 u76 76),Z1544,Z2420,Z3641⟩,⟨Z818,(R u100 Z1853 100),(R Z2646 u123 123),Z3960⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),(R u57 Z2925 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z333,(R Z1336 u122 122),Z2341,Z3323⟩,⟨(R Z562 u76 76),Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3745⟩,⟨Z924,(R u101 Z1895 101),(R u100 Z2681 100),Z4063⟩,⟨(R u85 Z1111 85),Z2117,(R (R Z3101 u122 122) u123 123),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R Z1390 u123 123),Z2369,Z3449⟩,⟨Z721,(R u100 Z1750 100),Z2551,Z3854⟩,⟨Z968,Z1958,Z2799,Z4151⟩⟩,⟨⟨(R u65 Z116 65),Z1220,(R u100 Z2260 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z478,(R u85 Z1481 85),Z2399,Z3519⟩,⟨(R u79 Z773 79),(R u100 Z1798 100),Z2613,(R (R Z3933 u12 12) u76 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),(R (R Z2853 u117 117) u120 120),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1280 121),(R u101 Z2316 101),Z3296⟩,⟨Z512,(R Z1548 u96 96),(R u79 Z2426 79),Z3647⟩,⟨Z897,(R u100 Z1865 100),Z2651,Z4032⟩,⟨Z1076,(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1076⟩⟩,⟨⟨(R u79 Z344 79),(R Z1340 u122 122),Z2345,Z3328⟩,⟨(R u79 Z645 79),(R u79 Z1598 79),Z2480,Z3753⟩,⟨Z928,(R u37 Z1907 37),Z2688,Z4121⟩,⟨(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
