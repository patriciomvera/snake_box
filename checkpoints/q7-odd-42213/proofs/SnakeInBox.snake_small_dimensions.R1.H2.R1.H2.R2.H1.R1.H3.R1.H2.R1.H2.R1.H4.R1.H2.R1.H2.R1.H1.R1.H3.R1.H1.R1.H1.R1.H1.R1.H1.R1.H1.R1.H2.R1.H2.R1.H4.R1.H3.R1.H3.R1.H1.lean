import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2727731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (lf 56628540153895) (lf 104466222547104) (lf 59930162520101)) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (lf 3288702989) (lf 1695939) (lf 68726792429645)) (node (node (lf 12147990677) (lf 15771959336) (lf 12147990677) (lf 12147990677)) (lf 12550840499) (lf 12470404365078690807826) (lf 17114800375)) (node (node (lf 8117414157133615939724) (lf 138553766936676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16845856923) (lf 15101305037) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 1876165) (lf 57731273252903)) (node (node (lf 11745239183) (lf 1597464) (lf 11745239183) (lf 11745239183)) (lf 8707709976289488437388) (lf 14832771277) (lf 1957999)) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (lf 828761849185206420) (lf 423386749323591750) (lf 2056315)) (node (lf 18143888220177) (lf 103916399665309) (lf 69825498701903) (lf 3227925))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 14430036103) (lf 1908841)) (node (node (lf 7674638256168252850312) (lf 117658213859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 7449862223) (lf 131407143362735)) (node (node (lf 50029725442067) (lf 15302418532) (lf 50029725442067) (lf 50029725442067)) (lf 9076653869361651925158) (lf 1794139) (lf 68727732019261)) (node (lf 417827) (lf 69823216672815) (lf 14967070935) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876589) (lf 127556637982856) (lf 15638241449)) (node (node (lf 7748434236364146507923) (lf 15301640227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 1712335) (lf 1007667)) (node (node (lf 51129505521685) (lf 14362173526) (lf 51129505521685) (lf 51129505521685)) (lf 1531963) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 99517145063557) (lf 17114325179) (lf 436899747296051232) (lf 3227955)))) (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (lf 56628540137479) (lf 565315) (lf 468429893160960036)) (node (node (lf 9887797121271134789636) (lf 126453501706256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 30238247673875) (lf 100067638165556) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 14698602707) (lf 17114783975)) (node (node (lf 10805764239) (lf 136354877866086) (lf 10805764239) (lf 10805764239)) (lf 68723570860085) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (lf 1035927981128999046) (lf 13758931077) (lf 495453140528414790)) (node (node (lf 13892968591) (lf 15435874328) (lf 13892968591) (lf 13892968591)) (lf 3288719375) (lf 13758931085) (lf 13503584176538450182222)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 34638307680295) (lf 423386199232135190) (lf 8523833435)) (node (lf 1297089471455658000) (lf 12685058205) (lf 12913288357932669026382) (lf 3293463))) (node (node (node (lf 2617434119) (lf 3277151) (lf 2617434119) (lf 2617434119)) (lf 101716168319113) (lf 127007486173319) (lf 66527500738601)) (node (node (lf 3422724115) (lf 10469859356) (lf 3422724115) (lf 3422724115)) (lf 26941189333009) (lf 14966989007) (lf 16040960177)) (node (node (lf 1270064576834265106) (lf 1925187) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 9076653868811560468630) (lf 6241869851) (lf 68727664902204)) (node (lf 55528357437477) (lf 1432213954964668462) (lf 17114587351) (lf 3244331))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (lf 483363) (lf 630851) (lf 16712016041)) (node (node (lf 29139004465171) (lf 16643981347) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 15101206733) (lf 67076786634802)) (node (node (lf 3394345040695296950284) (lf 139652339056726) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8254890043) (lf 68725718605853) (lf 69826371108926)) (node (lf 125906229502117) (lf 17114325167) (lf 1013431976714698912) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1614019) (lf 130307497435301)) (node (node (lf 112711552966797) (lf 138548129792016) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 6241787981) (lf 16980484301)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 32988906012692) (lf 14765670596) (lf 16577781943)) (node (node (lf 14966513807) (lf 16644923512) (lf 14966513807) (lf 14966513807)) (lf 68723570810909) (lf 16980353181) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3227987) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 56630687883271) (lf 495453140528185382)) (node (node (lf 1771031555610981269512) (lf 16912449560) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7449468967) (lf 8707854109071898083468) (lf 17114718439)) (node (node (lf 18143619768329) (lf 136351656640566) (lf 18143619768329) (lf 18143619768329)) (lf 34088551858214) (lf 1108007568553951382) (lf 16980599003)) (node (lf 1319057) (lf 16980091037) (lf 15101321435) (lf 3326241))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 13356277897) (lf 16712016103)) (node (node (lf 3025491222364862709779) (lf 139648446742556) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702697) (lf 16040845519) (lf 130857723298000)) (node (node (lf 120407060603027) (lf 16644595832) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 4501428942933745877018) (lf 139104127525053)) (node (lf 55528894341157) (lf 12819292335) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532077) (lf 745551) (lf 909419)) (node (node (lf 29139004465157) (lf 100066832859176) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 14027432081) (lf 2023603)) (node (node (lf 103914386186389) (lf 15772418144) (lf 103914386186389) (lf 103914386186389)) (lf 4501284810151336230938) (lf 68725718491165) (lf 1148555359906676926)) (node (lf 1026919682631073957) (lf 12819308721) (lf 123709823778976) (lf 3162431)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 1216014781417381894) (lf 11274616856) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 15906218149) (lf 7315497029) (lf 139104127590573)) (node (node (lf 10256777027746147745798) (lf 15772057652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973625493) (lf 14765555860) (lf 136905708339384)) (node (node (lf 999903581619568782) (lf 17047576702) (lf 999903581619568782) (lf 999903581619568782)) (lf 11658900734476825231388) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 468400752277372964) (lf 14430101703) (lf 8781695141208057757862)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 7449747535) (lf 17114718383)) (node (node (lf 396330512580509704) (lf 14362894422) (lf 396330512580509704) (lf 396330512580509704)) (lf 101717107859607) (lf 66526963769431) (lf 16846119099)) (node (lf 15100813469) (lf 139100905906333) (lf 140202833862863) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3260781) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 14027366537) (lf 136904835915945)) (node (node (lf 10403111059) (lf 548899) (lf 10403111059) (lf 10403111059)) (lf 1450159) (lf 53331750412305) (lf 130857454665904)) (node (node (lf 981886983818403986) (lf 17047249022) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622837) (lf 14832853147) (lf 1139548160517701820)) (node (lf 88255274414894044026257412) (lf 17114325167) (lf 436900847076180048) (lf 3309873))) (node (node (node (lf 9731907717) (lf 92368640737296) (lf 9731907717) (lf 9731907717)) (lf 128655344124076) (lf 1695949) (lf 1958123)) (node (node (lf 10537312403) (lf 123156577386536) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 1728595) (lf 1859795)) (node (node (lf 121508719730829) (lf 126459138850916) (lf 121508719730829) (lf 121508719730829)) (lf 16845873339) (lf 139103322218715) (lf 3187075)) (node (lf 1368103) (lf 12685025441) (lf 15504023779) (lf 3309887))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 104465954111648) (lf 486445941139456068)) (node (node (lf 42333143965709) (lf 117657408552976) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 1794255) (lf 68726792429613)) (node (node (lf 12147925125) (lf 136350717116456) (lf 12147925125) (lf 12147925125)) (lf 12148170899) (lf 1761491) (lf 16712130791)) (node (node (lf 8117414155484147122316) (lf 139653278580836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227824150620029082) (lf 16980386013) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 1613957) (lf 61029808365639)) (node (node (lf 13892722831) (lf 14362001432) (lf 13892722831) (lf 13892722831)) (lf 1433647) (lf 15906513101) (lf 69826438291535)) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (lf 846776247694688404) (lf 423386749323591702) (lf 8523849851)) (node (lf 53328528777241) (lf 139100906021045) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 15503777927) (lf 66527500755045)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 1270046982634954770) (lf 15435874371) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 9076653869361651925142) (lf 6376104027) (lf 68727731888189)) (node (lf 811043) (lf 1432179320012849198) (lf 17114587355) (lf 3326247))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 385059) (lf 127557309087880) (lf 16712016101)) (node (node (lf 1220629) (lf 15435874339) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 14027448465) (lf 811091)) (node (node (lf 33537050976269) (lf 15772336214) (lf 33537050976269) (lf 33537050976269)) (lf 4228358203) (lf 1810525) (lf 69827176546398)) (node (lf 125906229469349) (lf 12819292335) (lf 123710025212065) (lf 3277107)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 581699) (lf 486444291670442020)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 3984766962290204639244) (lf 1053962173398220994) (lf 16980484325)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 14430134419) (lf 17114783959)) (node (node (lf 14966595735) (lf 138553901154406) (lf 14966595735) (lf 14966595735)) (lf 68723570860061) (lf 139103322218653) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 15369543813) (lf 495453140528414758)) (node (node (lf 927837190414786694) (lf 876568) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 15906611405) (lf 13503584176538450182190)) (node (node (lf 963870385950048390) (lf 126456051843126) (lf 963870385950048390) (lf 963870385950048390)) (lf 34638307680279) (lf 135804653068487) (lf 8523833403)) (node (lf 10805813393) (lf 16980091061) (lf 12913288357382577635406) (lf 3326231))) (node (node (node (lf 4764917767) (lf 3293535) (lf 4764917767) (lf 4764917767)) (lf 128105521160357) (lf 127008023044231) (lf 15638257893)) (node (node (lf 5570207763) (lf 15771861020) (lf 5570207763) (lf 5570207763)) (lf 26941055115281) (lf 16040730831) (lf 15906709713)) (node (node (lf 10537361555) (lf 1597547) (lf 10537361555) (lf 10537361555)) (lf 12416639157) (lf 6376087635) (lf 68727664771132)) (node (lf 29139809902597) (lf 12819325111) (lf 17114587343) (lf 3260715))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 876603) (lf 745549) (lf 1908905)) (node (node (lf 15944596496389) (lf 16912449571) (lf 15944596496389) (lf 15944596496389)) (lf 1450153) (lf 1712333) (lf 2056439)) (node (node (lf 3394471143134332141580) (lf 125359358771296) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 4228341811) (lf 68725987057741) (lf 1148555360443678942)) (node (lf 125905692565637) (lf 12819341497) (lf 123709958095008) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 1630403) (lf 1062977070778040516)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 7315529805) (lf 16980484269)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 29140413874196) (lf 14765670548) (lf 16577650871)) (node (node (lf 855771900466610318) (lf 16912449643) (lf 855771900466610318) (lf 855771900466610318)) (lf 68723570745373) (lf 139103053652125) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3277139) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 12027664488512300269574) (lf 128108608413863)) (node (node (lf 2951623176328392572936) (lf 17046683672) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228243471) (lf 1695823) (lf 16040911055)) (node (node (lf 18143619751945) (lf 138550679928886) (lf 18143619751945) (lf 18143619751945)) (lf 34088551858198) (lf 1108003719927611542) (lf 16980598971)) (node (lf 15100813457) (lf 103915996946589) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 15638077639) (lf 1908967)) (node (node (lf 10134659219) (lf 11274616867) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 14966972559) (lf 130857723297968)) (node (node (lf 12550627475) (lf 16912449603) (lf 12550627475) (lf 12550627475)) (lf 16711622839) (lf 14967087323) (lf 139105000063196)) (node (lf 55528894275589) (lf 1564855) (lf 53332690051105) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 9663873040) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 876623) (lf 876643)) (node (node (lf 10182728842672787832836) (lf 11274838056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691421747) (lf 1843409) (lf 2056419)) (node (node (lf 121506572230805) (lf 136354475212896) (lf 121506572230805) (lf 121506572230805)) (lf 12819341499) (lf 12839366271999406604316) (lf 1148553160883421374)) (node (lf 1026915284316102788) (lf 12819243169) (lf 1859683) (lf 3211583)))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 1459208065340948484) (lf 1062977070777794724)) (node (node (lf 1216014783430647814) (lf 12080021528) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992653) (lf 7315628109) (lf 130307497500845)) (node (node (lf 10256777044238822162438) (lf 136351522422836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103915996881045) (lf 1761367) (lf 16712122552)) (node (node (lf 999903581619536014) (lf 138555109113976) (lf 999903581619536014) (lf 999903581619536014)) (lf 12685107381) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (lf 468396903785332744) (lf 15503843527) (lf 9076843046387410583718)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 6375989319) (lf 16040714415)) (node (node (lf 396334361072549896) (lf 15033172035) (lf 396334361072549896) (lf 396334361072549896)) (lf 105015642742935) (lf 53332287348761) (lf 9372081034554964132026)) (node (lf 15100813457) (lf 9298010295745849426076) (lf 15101321423) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 127557309087940) (lf 15638257833)) (node (node (lf 12013723795) (lf 1597475) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 53331750395921) (lf 129757943038128)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 16846151899) (lf 139104060407996)) (node (lf 99517413531813) (lf 2089151) (lf 3579091739248066953248) (lf 3326257))) (node (node (node (lf 11342520453) (lf 98965710602256) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 1679555) (lf 1925347)) (node (node (lf 12147925139) (lf 125355600674856) (lf 12147925139) (lf 12147925139)) (lf 3691405331) (lf 6107619411) (lf 1859763)) (node (node (lf 6936696433977169445004) (lf 15301697636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325083) (lf 16980353243) (lf 3195139)) (node (lf 30239724216359) (lf 855787295642878112) (lf 1053968771944571074) (lf 3326271))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (lf 30239724199943) (lf 103366442483872) (lf 486445941139456036)) (node (node (lf 9887797121270329483268) (lf 123154966773776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 1925327) (lf 68726792233005)) (node (node (lf 810733704834072708) (lf 138549740404776) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550856883) (lf 1794259) (lf 16712130775)) (node (node (lf 8117414157133615890572) (lf 15435915366) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 15101304989) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (lf 819750800968704134) (lf 15369543813) (lf 56631493189671)) (node (node (lf 113811198713999) (lf 15033171992) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 14832738501) (lf 69826438291503)) (node (node (lf 14429642887) (lf 117659958689846) (lf 14429642887) (lf 14429642887)) (lf 846777897163456660) (lf 396364601467912214) (lf 8389615707)) (node (lf 53328528777233) (lf 139100906021021) (lf 69825364418639) (lf 3211543))) (node (node (node (lf 1543626759) (lf 3211615) (lf 1543626759) (lf 1543626759)) (lf 97318121808009) (lf 127008023109831) (lf 57731273498665)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 16040960233)) (node (node (lf 1270064574820999186) (lf 15436636262) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 9076626847213796245654) (lf 6241869907) (lf 68726792364093)) (node (lf 1351717) (lf 1432213954964701238) (lf 140202699579599) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (lf 483375) (lf 127557309071496) (lf 15638241449)) (node (node (lf 15944596496403) (lf 876579) (lf 15944596496403) (lf 15944596496403)) (lf 1450157) (lf 15101206735) (lf 811059)) (node (node (lf 51129237020685) (lf 136353804124246) (lf 51129237020685) (lf 51129237020685)) (lf 4094124083) (lf 68725987057755) (lf 69827176546366)) (node (lf 125905424130181) (lf 140200551833775) (lf 123709890896033) (lf 3178813)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 680003) (lf 486445941139210276)) (node (node (lf 95118293082253) (lf 15771762704) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 1679437) (lf 15906676941)) (node (node (lf 30238247673863) (lf 13087703092) (lf 30238247673863) (lf 30238247673863)) (lf 33538661720085) (lf 14698569875) (lf 17114783927)) (node (node (lf 10403111055) (lf 139653412798566) (lf 10403111055) (lf 10403111055)) (lf 33538661785629) (lf 16980353229) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1630279) (lf 4058752127208773959718)) (node (node (lf 44531361882121) (lf 1925144) (lf 44531361882121) (lf 44531361882121)) (lf 4228243495) (lf 14832738445) (lf 13503516619794991923246)) (node (node (lf 18143619768341) (lf 12214689846) (lf 18143619768341) (lf 18143619768341)) (lf 30239992635415) (lf 1108007568553951430) (lf 114248139091603012690067514)) (node (lf 1319069) (lf 12684992669) (lf 123710025195735) (lf 3195163))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (lf 128105521160329) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 1369121227842879528) (lf 14966972615) (lf 15906709681)) (node (node (lf 12550643867) (lf 1925315) (lf 12550643867) (lf 12550643867)) (lf 101717107974313) (lf 8255168603) (lf 563017030879117372)) (node (lf 55528894308389) (lf 1564859) (lf 9371954918371161194702) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 876621) (lf 16712016041)) (node (node (lf 29139004497941) (lf 17046683683) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 14027432081) (lf 2023651)) (node (node (lf 121506840682651) (lf 126458870415456) (lf 121506840682651) (lf 121506840682651)) (lf 4228341787) (lf 53332555702301) (lf 1148555360443678910)) (node (lf 125906229436549) (lf 12819341489) (lf 1013431976714698912) (lf 3309885)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1728707) (lf 1062977070778040484)) (node (node (lf 918828892453707908) (lf 10469212184) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 5436448781) (lf 15906480301)) (node (node (lf 47832446984199) (lf 126455917625396) (lf 47832446984199) (lf 47832446984199)) (lf 32988905898004) (lf 14094467220) (lf 2039929)) (node (node (lf 999887088542466190) (lf 16913358972) (lf 999887088542466190) (lf 999887088542466190)) (lf 11658617006051033448476) (lf 9298167940976811278492) (lf 3260685))) (node (node (node (lf 13221601413) (lf 3293523) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 12027736546106338197510) (lf 9076870068535266394310)) (node (node (lf 2951695233922430500872) (lf 10469269532) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449600047) (lf 5436465223) (lf 16040911023)) (node (node (lf 144128933447761928) (lf 139650191573046) (lf 144128933447761928) (lf 144128933447761928)) (lf 30239925518358) (lf 1108007568553853078) (lf 17114816731)) (node (lf 1843361) (lf 139100905971885) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 14027382921) (lf 15638257833)) (node (node (lf 10403094675) (lf 12080021539) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (lf 136901614297257) (lf 14832853203) (lf 139105000063164)) (node (lf 88253503491431971867082756) (lf 17114325175) (lf 53332689952801) (lf 3244337))) (node (node (node (lf 9731907719) (lf 85771570872336) (lf 9731907719) (lf 9731907719)) (lf 1532079) (lf 745539) (lf 1007723)) (node (node (lf 10182836931262867980292) (lf 13087604776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959857203) (lf 15101206673) (lf 2056403)) (node (node (lf 103914386186381) (lf 138553498501216) (lf 103914386186381) (lf 103914386186381)) (lf 12685107379) (lf 12839492372788972978204) (lf 9408965512754617893054)) (node (lf 1026919682362613892) (lf 12685090993) (lf 6913040483) (lf 3244351)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (lf 100617059360903) (lf 1679557) (lf 1892455)) (node (node (lf 9731956871) (lf 12214255640) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 6241755149) (lf 139104127393965)) (node (node (lf 12282159251) (lf 138550545711156) (lf 12282159251) (lf 12282159251)) (lf 846777897163571364) (lf 52232641470535) (lf 136905708339384)) (node (node (lf 999903581216882830) (lf 139654620758136) (lf 999903581216882830) (lf 999903581216882830)) (lf 12685107357) (lf 53332690001999) (lf 3178773))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 468400752277372936) (lf 13893165191) (lf 9076870068535266164902)) (node (node (lf 7674638247921714299016) (lf 10469531676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 7449731143) (lf 140203773452495)) (node (node (lf 396334361072533512) (lf 15033983072) (lf 396334361072533512) (lf 396334361072533512)) (lf 135801968320663) (lf 66526426882073) (lf 2072701)) (node (lf 303139) (lf 1564735) (lf 17114603743) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 114362498449544) (lf 16712016101)) (node (node (lf 12013756563) (lf 14362001443) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 1513254010252525584) (lf 1007715)) (node (node (lf 33537319477275) (lf 125358687682646) (lf 33537319477275) (lf 33537319477275)) (lf 16711622825) (lf 14967070875) (lf 2089087)) (node (lf 95119098552453) (lf 12819325111) (lf 436900847076180000) (lf 3162419))) (node (node (node (lf 11342585993) (lf 100065222246416) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 1794253) (lf 2056427)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 92484965266054652776169490) (lf 5839151123) (lf 1728691)) (node (node (lf 8117288054694580748428) (lf 15772450916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845889723) (lf 14832853149) (lf 3227907)) (node (lf 56628003282983) (lf 104466222612656) (lf 1876069) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (lf 56628540203047) (lf 1597507) (lf 3984965149814424109092)) (node (node (lf 9887797121271134814221) (lf 125353990062096) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315234853) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 1728659) (lf 16712130743)) (node (node (lf 14966595739) (lf 15772467302) (lf 14966595739) (lf 14966595739)) (lf 33539064504349) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 2508919334607006007301) (lf 3260753) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1035923583082487942) (lf 15369609413) (lf 61029808136231)) (node (node (lf 11745222791) (lf 15301640216) (lf 11745222791) (lf 11745222791)) (lf 4228259887) (lf 15906480325) (lf 61029808201775)) (node (node (lf 14429905047) (lf 123157516910646) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 423386749323493398) (lf 8389615675)) (node (lf 53328528744465) (lf 12685058221) (lf 12913153249393756520526) (lf 3277079))) (node (node (node (lf 2617368583) (lf 3244383) (lf 2617368583) (lf 2617368583)) (lf 128104984289445) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14027448519) (lf 16040960209)) (node (node (lf 1270064576834273307) (lf 876611) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 9076653869361651826838) (lf 8255152219) (lf 68727664902236)) (node (lf 29140078370853) (lf 1432213954964701230) (lf 14967038159) (lf 3195179))) (node (node (node (lf 22541129293831) (lf 3309935) (lf 22541129293831) (lf 22541129293831)) (lf 876591) (lf 647245) (lf 2040041)) (node (node (lf 29138736029715) (lf 1925155) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 14027448465) (lf 679987)) (node (node (lf 2213753419977885646860) (lf 138552827412566) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 4094124059) (lf 53332555816989) (lf 69827176415294)) (node (lf 99517413499013) (lf 17114325175) (lf 123709958095056) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 811075) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 5436448837) (lf 15906676909)) (node (node (lf 47830433718279) (lf 117659824472116) (lf 47830433718279) (lf 47830433718279)) (lf 32988906012708) (lf 14832672917) (lf 16577781975)) (node (node (lf 14966546583) (lf 16643981419) (lf 14966546583) (lf 14966546583)) (lf 68723570810925) (lf 14832738461) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3195219) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 56630687948871) (lf 468430992672604198)) (node (node (lf 44533509398541) (lf 16643981336) (lf 44533509398541) (lf 44533509398541)) (lf 3154436111) (lf 15906480269) (lf 13503584176538449985582)) (node (node (lf 13745439023113) (lf 15772074038) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 999917328870719638) (lf 17114833147)) (node (lf 15100813469) (lf 16980091053) (lf 140202833862875) (lf 3244315))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 15637995717) (lf 128108608659625)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879504) (lf 16040714439) (lf 15906513073)) (node (node (lf 14698127515) (lf 16643981379) (lf 14698127515) (lf 14698127515)) (lf 136901614297269) (lf 6376087579) (lf 68726725247036)) (node (lf 55528088969221) (lf 17114325179) (lf 1843297) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3195259) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 647235) (lf 893035)) (node (node (lf 29138736029701) (lf 98967321215016) (lf 29138736029701) (lf 29138736029701)) (lf 1450129) (lf 15101206733) (lf 2023635)) (node (node (lf 86322065875085) (lf 15033262176) (lf 86322065875085) (lf 86322065875085)) (lf 8254906427) (lf 68725987057693) (lf 1148555360443547838)) (node (lf 810742502202318980) (lf 12819341473) (lf 123709957996704) (lf 3326269)))) (node (node (node (node (lf 106662426886276) (lf 3195211) (lf 106662426886276) (lf 106662426886276)) (lf 100616656707719) (lf 1859779) (lf 1044961022799544484)) (node (node (lf 1215997189231337478) (lf 286744) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 11611185293) (lf 6241755205) (lf 139104127590605)) (node (node (lf 10256632912558071889926) (lf 12080472116) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103916265447573) (lf 120960373522580) (lf 16712122600)) (node (node (lf 999903581619568790) (lf 17046683755) (lf 999903581619568790) (lf 999903581619568790)) (lf 11658900734477227884572) (lf 1826911) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (lf 216195324652584968) (lf 12027736550504384708614) (lf 9076870068535266394278)) (node (node (lf 2951695242168969052168) (lf 92369446043676) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4058562945784431820814) (lf 6376005711) (lf 17114718415)) (node (node (lf 396334361072549908) (lf 14362001475) (lf 396334361072549908) (lf 396334361072549908)) (lf 34088551759894) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 10805813393) (lf 139100905971869) (lf 15101321431) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 15638077637) (lf 16712016103)) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 1712209) (lf 130857723101360)) (node (node (lf 14698373275) (lf 17046683715) (lf 14698373275) (lf 14698373275)) (lf 12416622761) (lf 16846135515) (lf 139104999932092)) (node (lf 88255274378863047984037892) (lf 1564847) (lf 53332555735073) (lf 3260721))) (node (node (node (lf 11342520455) (lf 9663963152) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 1712273) (lf 2056371)) (node (node (lf 103914386137229) (lf 139653010145376) (lf 103914386137229) (lf 103914386137229)) (lf 12685107355) (lf 15101305051) (lf 3162371)) (node (lf 1026919682631049348) (lf 12685090977) (lf 106993846205060452603936802) (lf 3277119)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 15369609413) (lf 61029942616135)) (node (node (lf 113809185431687) (lf 548888) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (lf 846777897163571348) (lf 52232641372183) (lf 16712007864)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 16980091067) (lf 69825498701911) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (lf 468400752277356552) (lf 15503909063) (lf 9076870067985174806694)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 5302181903) (lf 140203773452463)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 66526963769369) (lf 68727732019293)) (node (lf 319523) (lf 69823216705591) (lf 140202699612375) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 1044949476048404616) (lf 1908965)) (node (node (lf 14161240211) (lf 15033172003) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 15101206735) (lf 1007699)) (node (node (lf 33537319477269) (lf 126458199326806) (lf 33537319477269) (lf 33537319477269)) (lf 1116994424628740264) (lf 14698569883) (lf 69827243532351)) (node (lf 125905692598437) (lf 140200551866551) (lf 436900846807679008) (lf 3195187))) (node (node (node (lf 756683911430455428) (lf 9664225296) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094042157) (lf 1925325) (lf 1941613)) (node (node (lf 10537312389) (lf 11275165736) (lf 10537312389) (lf 10537312389)) (lf 12282405043) (lf 6107586579) (lf 1126035161941164210)) (node (node (lf 8117414157133615939732) (lf 136354743648356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824091) (lf 139103053766813) (lf 3252619)) (node (lf 30239321546759) (lf 104466222612640) (lf 59930162520133) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1482396c6750e59 0xd1a4d0c42f0b3a 0xd0a19fc33f0de2 0x1c8c3b3434785fe) (w 0xa5414b817a9347 0xf3c1ec8278934b 0x269e36f8766879f 0x26a638585c50a59)) (q (w 0xcc24d5c56b0bb9 0x75c13683c103f6 0x1de43bf87b30f92 0x26b600587770efa) (w 0x26be37886fb0c6d 0x122c04a809f0179 0x1bbc37a876a813f 0x26ce37083329363))) (q (q (w 0x16c424549b58ece 0x1b9c29149b78b76 0x26ee37a85129373 0xbcc19949bd8ea6) (w 0x27063978752937f 0x1d2a4e1c70b0a61 0x1bbc29a49c58e46 0x16cc21c852f8a5e)) (q (w 0x27262118514938f 0x3b418849cb8206 0x1efe43287be939b 0x273e48e868b1225) (w 0x9e24e8c1b512e9 0x18a24e9c3cd07ae 0x1cbc3ab49d58bea 0x27660da897293af)))) (q (q (q (w 0xb124edc6670e3d 0x21c440b49dd8d72 0x20f4432885893bf 0x278627985e690b3) (w 0x270a4f1c3ab13ad 0x110403049e58b92 0x6761ed819c93cf 0xd0a336c66d0e3d)) (q (w 0x184a4f4c70d07ce 0x27b621089eb8d16 0x22624f7c6650c25 0xd0a4f8c89d06a2) (w 0x10fc29949f38e26 0x27de36f876293eb 0xd5c44c49f98a42 0x27f620e851093f7))) (q (q (w 0x14d24ffc72f0ea9 0x14d638585c90882 0x25aa500c4410a5d 0x21c43d64a038c86) (w 0x45e3d281168f5b 0x9e2502c6f1063d 0xabc1984a0785ba 0x107428c42af8566)) (q (w 0x282617584048567 0xc4a505c4f30be1 0x1c144b44a0d85e6 0x1c1c38e4a0f8e02) (w 0x284e345875a9423 0x1d523c2c7850f51 0x213440e47a98dee 0x285613684770f9a))))) (q (q (q (q (w 0xebc33c86b904f1 0x1c1438d4a17873e 0x286e10b83449433 0x287607d8303063d) (w 0x130e25f84c313f1 0x5a4fcc2eb07f9 0x76c1924a1f8882 0x288e1d587569443)) (q (w 0x59c2b183850ead 0x1e243e7416782d2 0x140c28947cf84da 0x289e3868342944b) (w 0x28a61e98217067d 0xeac0ed83cf07f9 0x28b637286089457 0x9e2517c3b70ead))) (q (q (w 0x16442894a318e66 0x118424f84629467 0x1eae3c487aa946b 0x5a51bc28d04f1) (w 0x1a443ad495192a2 0x11042994a398b26 0x163c07c85189477 0x84419f4a3d883a)) (q (w 0xf7e1ef8278947f 0x1d6a50fc413143d 0x16b45004a418cfe 0x29162c185ea9487) (w 0xd12523c7290ecd 0x1582524c6ef0dfa 0x1f341364a4b8e62 0x196c10d82568f9b)))) (q (q (q (w 0x162e2c58a2e949b 0x1b42527c4cf0d85 0x12942454a51894e 0x17bc2f884cd0aa6) (w 0x14340a8856094a7 0x295e175840294ab 0x296634982e10db5 0xd1252dc9a70a45)) (q (w 0x14e42934a5d8e26 0x2986175825694bf 0xe443a54a638cd6 0xbcc1884a658ade) (w 0x29a60e6831494cf 0xaca535c5570dfd 0x18c2324a6d8b1e 0x158c3a54a6f89ae))) (q (q (w 0x5be0b780b894e3 0x64c266855d0b99 0x108430b45cd8336 0x1074275846494e7) (w 0x29de179833094eb 0x1d2a53cc391061d 0xef41984a7b8dc2 0x11dc4ef886094fb)) (q (w 0x1daa540c6ad14ff 0x21ac3be4a838e5e 0x2a1e00587c9150b 0xe8e1d183b504f1) (w 0x11dc0058a851031 0x2a2633f8748950b 0x1812545c2f3061d 0xbfc1904a8d8dba)))))) (q (q (q (q (q (w 0x2a462cf8520951f 0x2a4e0a7857f0ac1 0xe961d283b904f1 0x3823c3c7890f0d) (w 0x21b440a47898606 0x2a5604484770f1e 0xc7c1ee829504f1 0x2a5e17f83470642)) (q (w 0x8e254cc3050dfd 0xc1413c4a9b839a 0x2a7e39886fe953b 0x1002550c3cb07fd) (w 0x1a542454aa3870a 0x104c36c86d3098e 0x1b6414986d0954b 0x2aa6368869f154f))) (q (q (w 0x149a555c73704f1 0x2abe2cf8aad8222 0x274a558c7030e2d 0x6b42028403075a) (w 0x2ad6083813a9567 0x1df63bf877d0015 0x1b4c36c84a30d3d 0x2ade1c2874a8eff)) (q (w 0x4da55cc06f0275 0x12643a34abb820e 0x87c54e8342957b 0x2afe17f831c953b) (w 0x1d92560c21504f1 0x2a1c1364ac3877a 0x2b1633f8746950f 0xcc23e4c7c904d9)))) (q (q (q (w 0x1b743014ac78dca 0x206640c84769593 0x9e2565c39b04f1 0x15821d0c3b30742) (w 0x1cd42e183b3829e 0x2b3e14a831e959b 0x1852568c2f10645 0x1b843b34ad38d32)) (q (w 0x1de43bb800a95ab 0x1de60d185dc8eef 0x1db256bc1110a49 0x41c2934ad987aa) (w 0x2aae33e8aaa95b7 0x220a56ec5970bb9 0x43409d4adf80de 0x2b8e0d883fa95c3))) (q (q (w 0x41c572c0e3026d 0x2ba6397876c95cf 0xcd2575c3531249 0x1b9c19a4aed85e6) (w 0x10ac30b4aef8a4a 0x2bce1f3877495e3 0x5fa57ac0ef0279 0x23405f4af78296)) (q (w 0x2bee53d831095f3 0x29924f2c10713c9 0xbc41a14afd8e46 0x2c06215851895ff) (w 0x2c0e47b859f120d 0x2c1607c814b01c1 0x177a583c11115dd 0x53c0bf4b09833e))))) (q (q (q (q (w 0x2c3606a81949617 0x1bfa587c5030a61 0x2112588c38106fe 0x16ac4efc47713be) (w 0x2ae15f80aa9627 0x2b2a58ac6df0a41 0x1bc4424acb874e 0x2c6620c8518962f)) (q (w 0x181258dc5030a29 0x2c7e1898b1d8dca 0x2c8636c84a30da5 0x18a2591c52d121d) (w 0x2b2a592c5250dc6 0x2c9e20183ff05ae 0xffc20282e3079d 0x1bdc146831c9653))) (q (q (w 0x302595c2930eaa 0x13cc22e4b2d8142 0xb9436282a0965f 0x2cc62d9852c8d8b) (w 0x2cce28485ad0a59 0x48459ac50b0a65 0x4844a84b378e26 0xf542da876e9673)) (q (w 0x26545654b3b8e26 0xeb413c4b3d8756 0x21c44004b3f873a 0xc725a0c8231003) (w 0x9c6138830103e6 0x2d0e02e805f0689 0x2d1635186a51429 0x18da5a3c6e30c5d)))) (q (q (q (w 0xb642014b498bf2 0x10141e88b3e9697 0x2cfc5504b4d8806 0x2d3417282d904f2) (w 0x2d3e27485f09543 0x1a0c3a64b518b0e 0x2d4e33f87548e9b 0x26de4868919136d)) (q (w 0xffc20282e513a5 0x2d5e27285ee96ab 0x1d325acc5b70bdd 0x16cc2f7474d8726) (w 0x41c1a24b5b89ca 0x158c28c4b5d83f2 0x2d86328871e96bf 0xffc20282e313a5))) (q (q (w 0x2d9605082c496c7 0xf3c56582e30809 0x2c9e0dd8b2707b2 0xf2c1e882e504f1) (w 0xd025b3c3ff080a 0x2d1c2924b69843e 0x2dae216862e968f 0xe0a5b6c3cb04f1)) (q (w 0xf541a04b6f829a 0xb8c0604b718e1a 0x10643044b738376 0x2dde350863496eb) (w 0x1d525bcc14d02fd 0xaec51b4b7b8d16 0x2df602a863a946f 0xc7c1928301146d))))))) (q (q (q (q (q (q (w 0xbc30b4b7f880a 0x2e0e37d83209703 0x18ea3c3c7870015 0x17e43258b858e1e) (w 0x2e2616c8aca970f 0x101420183d11595 0x2e3604e80c09717 0xd021efc3e507bd)) (q (w 0xf943b68b8f8582 0xd121f2c70d0e5e 0x2e4617f8347057a 0x2da25c9c5f50c55) (w 0x1c441a34b958e22 0x2b3e5678320972f 0x18ba5ccc5b51385 0x2e4454b4b9b8bea))) (q (q (w 0xf543868346952f 0x2e7e05184d4973b 0x7ca5d0caab0ed9 0xc8428a8ba38842) (w 0x13cc3298462974b 0x14c02b80b8974f 0x6d44e984029753 0x2eb62c185129757)) (q (w 0x2ebe346841f0c25 0x2ec61d7839f04f1 0xeea5bbc42d16ed 0x1db21ddc26f04ea) (w 0xf4c19f4bb38dee 0x2ede3918764976b 0x2aaa5dcc443174d 0x2eee3b9876f0d72)))) (q (q (q (w 0x1c8419983bd0edd 0x2e245b34bbd8dc2 0xb942024b899716 0x1bcc30c4b8b874e) (w 0x1bdc33b8754977f 0xeac1ff831f16fe 0x1dc4375877296ff 0xcc14b81f28ee3)) (q (w 0x2ae02b80aa8ee7 0x1b0a39dc67d0e75 0x104c22646c38cf2 0x17ee20b85fa889b) (w 0x293a34fc6770d3d 0x1c1438b4a4f8cf2 0x2e761a58b9c9783 0x1a1a344c66f0d11))) (q (q (w 0x6fc10546878cde 0x83e0df820e8417 0xbf2106c1bf0419 0x103428042fd8382) (w 0x10ce20584328a03 0x10d221bc40b086d 0x6f40ea44358816 0x1abe33886ae83ab)) (q (w 0x1aa220dc4090835 0x19c435546a98ce2 0x1ab633886ac8d57 0x75a2fbc6730bed) (w 0x6f40ec41d7837a 0x28a60918a2883b3 0x293229ac1250a69 0xed45954a4d80ee))))) (q (q (q (q (w 0x294e2088a529657 0x2a9254ec7111539 0x6c45b14aa584e6 0x130e2d284c296c7) (w 0x27a5a2c6711689 0x6f44d6409f8026 0x1e0e3c1800a935b 0x2a3bdc77b0015)) (q (w 0x1f14136400b8f02 0x1f163e3826c8f03 0xbf2136c7cb04d9 0x1f8c17e47c78fc2) (w 0x1f7e3ef82fc8f97 0x11da17ec7dd05f9 0x205c23b47dd902a 0x1f8e40d84768fc3))) (q (q (w 0x11da40ac81d08ed 0x20d42804477903e 0x206e4188500902f 0x140240ec8330a01) (w 0x20bc280481f906e 0x14064168500905f 0x17da416c8510bed 0x21bc39645f7909e)) (q (w 0x1fc643687f08e5b 0x1ee23ccc86d0f31 0x21b440547b990da 0x20c643688429017) (w 0x1e02419c86d10bd 0x21b417e478190da 0x1f7643687dc85fb 0x1e42280c86d0a01)))) (q (q (q (w 0x21c43cf479190e2 0x1f9e43887e68f3f 0x215241ac8711075 0x21c43bd483790e2) (w 0x1f1643887c48ef7 0x1f823efc8710fbd 0x21c441747e190e2 0x17de43885f6905f)) (q (w 0x1e82396c8710e59 0x21ac3da47a190d6 0x1ef643587bc8f6b 0x203a401c86b1005) (w 0x21ac3e3480f90d6 0x206e435881a8f8f 0x2012416c86b1059 0x21943ca480590ca))) (q (q (w 0x1f5e43287d68f2b 0x2a413c865104d 0x2194136400b90ca 0x1f8e43287e284db) (w 0x2042403c84d100d 0x21344144811909a 0x20ee426883e9053 0x1e0a41fc84d1095)) (q (w 0x213440a4783909a 0x205e4268816902b 0x1f0a3fdc7fd0ff5 0x1ff43f747c38ffa) (w 0x1e5e3fe87968fdf 0x1f6a3d8c7fd0f61 0x253400b47db8ffa 0x120624080168ffb)))))) (q (q (q (q (q (w 0x5a20ac415002d 0x236c00b44118822 0x212e4a580169087 0x5a203c407002d) (w 0x105c00b44138826 0x11ee23d8016882f 0x5a243c487002d 0x250400b484d91ea)) (q (w 0x21464aa8016909f 0x5a42ac959002d 0x248c00b485f9272 0x21ae4a2801690cb) (w 0x5a436c8a1002d 0x243400b486f927a 0x2206440801690e3 0x122a00bc8bf002d))) (q (q (w 0x3c2454015802a 0x4e009848a801f 0x17da245c3511451 0x70c41645f78386) (w 0x228654e833e905b 0x27a45fc3571455 0x73458f409f801a 0x4c007841491b7)) (q (w 0x141c4d886b711eb 0x248e0e6860c921b 0x24e60e68a2d061d 0x1a4448685b911e9) (w 0x26f428385050cee 0x105247ac5830a26 0x144c28c85070846 0xbd4543490d8b06)))) (q (q (q (w 0xc440e5893d85ee 0x10842324941862a 0x25424a2c4f30cbe 0x26440078013002a) (w 0x2536388863a9297 0xc0c19049558432 0xf7c513495983c6 0x13cc33584629363)) (q (w 0xa0c24c8a14937b 0x28ae30286090cde 0x28b632a86b10da5 0x179a54ec1e10641) (w 0xb8c5b64b1f89ca 0x2f0e20283ff05ae 0x145a5e2c3d10805 0x1a843b24bc78832))) (q (q (w 0x2f2e01b831c9793 0x9e4138c2710602 0x10141ff8b2b0576 0x1b743a34b7f96fe) (w 0x2c741994bcd8c0a 0x1d5c1498a30979f 0x80c54342938eb6 0x1cbc3b74a3183fa)) (q (w 0x2dfe1d58b7e97a3 0xc7c01b829903e5 0x1d6c3ab86f7063a 0x7140fc823897a7) (w 0x2f5617f8abf0682 0x9c61808271063d 0x2f5e17182d704f1 0x1dcc11f80630185))))) (q (q (q (q (w 0x1df25ecc22d038a 0x7243e64bdb8212 0xf0419783bf0472 0x291e2cd8a4697bb) (w 0x4f25efc6f50a65 0x8045c94be181d6 0x2f961808b6e97c7 0x10045eb8be78e66)) (q (w 0x4ec197823c97d3 0x2fb60848a8497d7 0x1d9c2b187210ead 0xbe45434bef8bb2) (w 0x2fc611d8331039e 0x2fce0df81bd0471 0x1cc42e085091525 0x142c08f80e09527))) (q (q (w 0x3dc0a5830317eb 0x21f44978bd697ef 0x2fee0d8888697f3 0x1a4084878317b9) (w 0x2f765f5813700da 0x2fae08d800b0f4d 0x6dc45d4bfd8092 0xd2c5ea4bff90fa)) (q (w 0x4343c34bd58e26 0x1b403487869803 0xbe408483329807 0x7fc0fd87cf0f0e) (w 0x8fc11e81cf0392 0x42417d8332980b 0x301c6018c04980f 0x24a41e98bd49807)))) (q (q (q (w 0x49c1e9834297ab 0x301638982ff0696 0xfea604c1fb0f91 0x22ea605c19f07a6) (w 0x10041a58bf917ce 0x67c0d181a707fe 0x30362cd85dc97cf 0x2d7611c8b5d026d)) (q (w 0x303e38585c917a1 0xf22608c70b17a1 0x24d21e2c3c504ca 0x2afa1e4c3d307b6) (w 0x16fc4a54c138696 0x305e3738332982b 0x306607181c50645 0x104260dc7330ead))) (q (q (w 0xf6c6084c1d813a 0x308600587a2983f 0x1042606c5671819 0x1bc41818531024a) (w 0x2f6414681f29847 0x17742cb8c230646 0x144c28a85630846 0x252611c503045a)) (q (w 0x3ac5fe44a98952 0x4f409d823d01ca 0x18140e7841a97fb 0x38c5ae4c258c06) (w 0xd2c55f831f038a 0x5a25aec71305fe 0x4042894c2781ca 0x140c615c5911853)))))))) (q (q (q (q (q (q (q (w 0x4240728136985b 0x30c6100862e985f 0x40c2034c338bea 0x41c4da4c3581f6) (w 0x10fc29685330b2e 0x12944a549b58e1e 0x30e621c89a8986f 0x144a61dc58d13f9)) (q (w 0x17044a54c3d8206 0x49c2988c3f8b8e 0x31062818c3b0e26 0xcc2621c0e50f05) (w 0x4c411d4c458dc2 0x6fc0e081bd066a 0x31260ff8334988f 0x2664007801310a9))) (q (q (w 0x22c03c80c29897 0x313e608898c989b 0x313a628c19f0801 0x10fc619898d0b92) (w 0x1d45c64c4f885a 0x23441ed8c5098a7 0xf6c2004c518346 0x315e1a583fa98ab)) (q (w 0x49404e816f0325 0x2fdc07e886500ea 0x5be27180c281fb 0x31660458079001e) (w 0x1862208ba900c1 0x2ea604e808d0171 0x22ea62dc34b0685 0x24a262ec1a3180a)))) (q (q (q (w 0xd2c6054c5f980a 0x315e1e98c569817 0x21f2630c3c90801 0x2382631c1b1180a) (w 0x31960de81c30c0a 0xcd45edc10d17b5 0xbec07a813898cf 0x8ec0e78c670656)) (q (w 0x71455f4c678f42 0x24fc49086090696 0x2802634c409081e 0x40c09b8411020e) (w 0x144c28880e301f6 0x10fc1ed898c98d7 0x313e281852d189e 0x165c2898ae70a61))) (q (q (w 0x140c2f085df0ac6 0x31be094885498db 0x2544638c1251401 0x1444289842301f6) (w 0x3ac6004c738a06 0x300609e8c2f0276 0x19bc33a87491325 0x31de3f2839498eb)) (q (w 0x31ee1b48c798f02 0x31f605c818d02f5 0x8bc3e48c670661 0x1b743938605046a) (w 0x9b43fb4c7f8dc2 0x144a640c363078e 0x19d463d4c8381c6 0x100263dc74f0e8e))))) (q (q (q (q (w 0x19d43a34c85877a 0x1d2c3928b12990f 0xd8c3b24c89938a 0x322e40a8b130f9a) (w 0x106a51dc1251475 0x323611f860d00da 0x14ba647c2f90dd1 0x49422080130b8e)) (q (w 0x163c211884f1923 0x140c28985150afa 0x1c9c3a54c9392fa 0x1dd264bc38b192b) (w 0x314c4a84c998e16 0x4944a84c9b989a 0x4a459c4c9d823e 0xa9c15587649673))) (q (q (w 0x311c60288d6993f 0xa9c15587689943 0x2f263908bc89947 0x314c4284ca5877a) (w 0x329e5fb84f7189a 0x1b5a654c08d13a5 0x99c1674cab8d42 0xf3c608426184c2)) (q (w 0x8ea656c9ff0d26 0x32be034813b0092 0x69c4678ca71121 0x3152653c19f0346) (w 0x20dc3e94cb1835a 0x124c659c2cf0d12 0x214c3444cb58506 0xa0c2498cb78fba)))) (q (q (q (w 0x1b411d4cb98cde 0x32de3378cb69977 0x10043aa8ca50dad 0x30b4628887509ee) (w 0xeac0d381a3033e 0x32964e9840098a3 0x314433b8cbd8d26 0x329c628c19f0756)) (q (w 0x32fe1418cb6994f 0xa9c1528c45193d 0x33063568762988b 0x9f451586dd0bea) (w 0x1f4c43082cf04be 0x1e043e84a2b8fc2 0x8c3064cc3859e 0x329e1638ca6998b))) (q (q (w 0x1a4c3aa8bc90dad 0x24bc20083bd13a6 0x13743ee88209793 0x33261df8330998f) (w 0x20043f0840f1849 0xcc2665c4dd1046 0x180c30686e5045e 0x20ac3ed8260999b)) (q (w 0x333424784dd1996 0x311465a8401077a 0x98626b82c71792 0x333413e83bf1985) (w 0x333e665848f0c1a 0x311443b888b196a 0x30141308c630362 0x10fc29642618756)))))) (q (q (q (q (q (w 0x166c130488b8e1e 0xa0c3444261896e 0x26343878c4e99a3 0x334461285f518aa) (w 0x13744118801106e 0x309616383ab18c2 0x9f415387d7059d 0x16ac3068ccd1092)) (q (w 0x3094235848f0926 0x12dc2cb82c718c2 0x307c44948498756 0x9842cb88490362) (w 0x10e400a841084c3 0x1454297857b0882 0x140c4e58c3b0a26 0xbe46644849925e))) (q (q (w 0x214c3048781045e 0x1a2446c8409081e 0x2022612c66f196e 0x8c627c41b0f0e) (w 0x73c5424cc98812 0x180c3068673081e 0x4346128c651992 0xd2c18f4a85818e)) (q (w 0x166c5424c2585fe 0x140c61588d0950b 0x255c4768c011857 0x19fc34489ff10ba) (w 0x5ac07a4cd38756 0x2c4c3bb854f0f3a 0x19cc20781cf1902 0x3324301860d199a)))) (q (q (q (w 0x4345428cd318ca 0x41c0638c251092 0x136c09e813b01c6 0x1bc05782cb0592) (w 0x165c18583ab04c2 0x14fc2f085dd096e 0x9861f18b64815f 0x2f42424c713161d)) (q (w 0x49c5874ccd87ce 0x8cc19a4cd38e26 0x8c09e4cd58276 0x1dec42285aa99af) (w 0x336e3858b0e99b3 0x2f22057cca7015d 0x32b25e4c3ab18c6 0x2b4266ec935125e))) (q (q (w 0x1eac23b4ad1838a 0x32bc302811b0ce6 0x337e33986048f57 0x1f1e1b587c70f91) (w 0x136c09e8a850275 0x14fc667806f0596 0x2a16622859b096e 0x23ac4c98c051266)) (q (w 0x254c25b859b1972 0x33863568764999f 0xf541fe83a71775 0x1b943174ce38696) (w 0x4ec66a898b0466 0x14b4083842d087e 0x2142672c503161e 0x272c673c1290242))))) (q (q (q (q (w 0x24cc674c503161e 0x33942cb899f0e16 0x2bc667899f0e16 0x329c2f085dd0b2e) (w 0x1f6c23b40af8a7e 0x9fc3378681059e 0x166c2d08747193e 0x24d2653c723138a)) (q (w 0xea41fd834b18aa 0x67c62e8ccf8792 0xa9c152833699cb 0x330c1b286e899d7) (w 0x103446c8947081e 0x27146538c9f04fe 0x9c3be4ced8e46 0x1804098812d021a))) (q (q (w 0x1ba419980870bfe 0x1f4c3ea83650f22 0x32041678cc3180e 0x73c11d40278506) (w 0x1fac098810d0016 0xa941ca8c07066e 0x152c0138265054e 0x1a045898c890e4a)) (q (w 0xcc2043cc470506 0x31fc11785ff854e 0x1d1c5e6827f0dc2 0x301c2804c7f8e9e) (w 0x1c9c3a580271902 0xa0c1678cc30fa2 0x1df43f440278d02 0x8ec3a581cf072a)))) (q (q (q (w 0xcc4098810d0dc2 0xa946038cef866e 0x11c40138265054e 0x311c63f8283010e) (w 0x31fe3378c86810f 0x255c45e83a918a9 0x69c6768ce5010e 0xb1c185819f0346)) (q (w 0x3d2043c53f18fe 0x240008a150716 0x1f8c3ce87a70236 0x4ec63480c70fba) (w 0xc2c676806f027a 0x166c2f084b718fe 0x271413f8385193e 0x14fc39187470d02))) (q (q (w 0x1ab42fa86e88003 0x285464582f918d3 0x8ea643c81510ce 0x321a645c1bf037a) (w 0x1ba2643c7e3103a 0x1034207860915a2 0x4346458cc9190e 0x4f409d80e3018e)) (q (w 0x1a040008ced00de 0x1d1c64f838504fe 0x31fc39189c50b36 0x629f85e1096e) (w 0x2b46341827f0e9d 0x20a43a3868109b9 0xb3c66187d90e4e 0x178425b8ad118fe))))))) (q (q (q (q (q (q (w 0x1f7c3744c878a7e 0x31c30084dd1046 0xc2c09e813b0476 0x21461383948fbf) (w 0x208c3c887e70ef6 0x1e46036806909ba 0x4343be882509b9 0x8ec3ef8109039e)) (q (w 0x153c3a387910276 0x2c4c64487250a96 0x1f7e25b8c7f0616 0x2b2c613c1b118a9) (w 0x1f7c4a4887f12ae 0x19fc35886d68fbf 0x255c31686031286 0x18b62058409081e))) (q (q (w 0x1f7e29f87df0bc1 0x1a042478ac90e8d 0x99415287de99db 0x2b441638c870546) (w 0x14fc04385e119da 0x106c40387d88fbf 0x70c1318609059e 0x2b443ef8005037a)) (q (w 0x14fc04385e119da 0x2d065a084dc8fbf 0x3d2643c6010dd1 0x1c3c5874c219842) (w 0x2c4a678ccdb131a 0x17d4374840d0a96 0x1c9c3a5836519e2 0x33ce083859718fe)))) (q (q (q (w 0x43465787cb190d 0x1d1c1ca80eb0efa 0x11d4392854b1912 0x1f2441f87e50b56) (w 0x33cc3e6878104da 0x322c0638c7f0616 0x1bc164813d0276 0x12dc0008ced0fbe)) (q (w 0x2bc56880870bc2 0x328466140878a7e 0x27144d18ca306c6 0x11bc23880268f97) (w 0x31ec3ec882909ba 0x9e5688c7f059e 0xa94603862d19dd 0xb1c13282a70556))) (q (q (w 0x69c0d1802715a2 0x33946238ced09ae 0x17742ec81a70f96 0x2bc63f8ad1010e) (w 0x9e163853f0616 0x2e4a043c04b0c5d 0x3352057c2ab054a 0x1f4c17c877b021a)) (q (w 0x18123e5c2cf1986 0x2cf419247df8bea 0xeac6564ca18696 0x12ec2608628995b) (w 0x33ce404841a99df 0x1e1a66bc06d19ad 0x73c09e813b018e 0xea44674cf5846a))))) (q (q (q (q (w 0xeac6124cf78756 0x33ee01b81f299f3 0x267a043c049010d 0x33dc20083db1856) (w 0x9f41e38bce9857 0x1f54167825f0506 0x30aa5e7cceb0fea 0x1812615c1a3033e)) (q (w 0x33ac11a86e5196a 0x106a67ec13b19aa 0x17244cf4cff891e 0x224c0d88ca49a03) (w 0x32d46324ca59332 0x10fc5c24d0384c6 0x34164c68b858ca6 0x180a683c6b10db1))) (q (q (w 0x73c6624d098bea 0x1ddc67a8cba998b 0x33fa65dc85310ba 0xeac55f4cf59002) (w 0x34364c98d0b8696 0x328609e80e31941 0x343e6858b9d133d 0x1372688c7d3059d)) (q (w 0x2192689c47108d6 0x17140078013002a 0x27fc66e85530956 0x24d449783ab13ae) (w 0xf541fe4d159266 0x1f842b680f49a2f 0x31c16787d30f3e 0x328409d813d0546)))) (q (q (q (w 0x9f411a81cf1a1a 0x18323cfc30b038a 0x15d2650c4970936 0x1f8c3be883d01ca) (w 0xf0c3b24d199032 0x327c16786ad04be 0x1b743fb87db10ce 0x19cc3f18477102a)) (q (w 0x328465f87df0c0a 0x150c2e9853f0f3e 0x59454a479f8b42 0x2fac02280b3093a) (w 0x31c0e281cf1a1a 0x328465f87aa8fb7 0x4f464580c70fb6 0x1e7c03782cb0276))) (q (q (w 0x174c2e885430b42 0x32c280479f8a7e 0x11c42ba47ab8a8a 0x1ba42fa86ad08ce) (w 0x1f6e41981390f56 0x41c1a3c34b068d 0x1d8c1de836b0fb6 0x1f4439588350ece)) (q (w 0x34341678cc30fa6 0x7140de827d046a 0x32ca3edcca30e26 0x49c1a448358506) (w 0x1dea54ac2ff0e26 0x330c3e9836d01a2 0x200420d436d859e 0x97c1e187f31967)))))) (q (q (q (q (q (w 0x4cc0988c6506da 0x7e411d806d00d2 0x19cc3b383bd152a 0x183437286dd0dc6) (w 0x1f6c65088350c0a 0xdb665181a3034e 0x1d8c3e384b918d1 0x31c41987ab0ece)) (q (w 0x4ec09e87d10e56 0x8d468682cf1986 0x328c18581c504fa 0x1ab467a88608fb7) (w 0x1b7466b87630972 0x1f6c3ef86050c1a 0x177c6518cb51a06 0x38c51247db8a7e))) (q (q (w 0x1bc634c13d152b 0x434084877a99eb 0xb3c09d87d31a1b 0x6f413e8235039e) (w 0x335c5f68cd49a37 0x181430686e50ce6 0x32bc6508cbf18ca 0x12740b2808897db)) (q (w 0x1e6c3c7809b0166 0x434084877b0eee 0x73c68d813b027a 0x2fb40de827d046a) (w 0x174c2e885430b42 0x8d4633833682cb 0x9f416787d5045e 0x73c16787d31a1a)))) (q (q (q (w 0x32cc430449d84fa 0x201420d478f8d5a 0x1e3c2388575107a 0xcd41198139198a) (w 0x4c4197823a8f1f 0x1b743b387630f1e 0x1f7c302860d0dca 0x311c24e8ca1106a)) (q (w 0x14fc62281a3034e 0x218c25c86ac893b 0x1b7466b877d0ec6 0x18143068caf0212) (w 0x340c68d8cfd0fbe 0x2f9a3c7cc45196a 0x24cc1d58bef077a 0x14fc185849d06da))) (q (q (w 0xdb601385d30bae 0x103c23488350c05 0x174c651836d0812 0x274a1b6c027034e) (w 0x32f43ad449d8d26 0x24cc49783ab18c6 0x1f562b182c70f3e 0x32ba0b2cc4502c9)) (q (w 0x33141918beb038a 0x38c063867f0dee 0x4ec09e875b0eae 0x24cc46b806f0756) (w 0x158c0b2879f0faa 0x159c5ff41658a7e 0xef425c84011456 0x1d5c39087670ec6))))) (q (q (q (q (w 0x1f6c499892d0756 0x158c1638d030f1e 0x14fc2ef84911946 0xc8c37b87568f1f) (w 0x33d23eac3ab0f3f 0x9c0b2878f0ac6 0x29020b2c36d0a7e 0x103c4a986030756)) (q (w 0x158c0b2836d8812 0x1f3c42e4165804e 0x1d8a3c7c66f19a2 0x3d23edc6750ce2) (w 0x278c4cb48358ace 0x343419a4a2b9326 0x330c16782f90fa6 0x10de21b84c497cf))) (q (q (w 0x2fbe0b282c71855 0x3082615cd0f1a29 0x1e8c41a84770ada 0x42408687870016) (w 0x20d629f813b027a 0x30ae29f8ab51855 0x3404623c6b10ee1 0x2f8a633c99f1316)) (q (w 0xf6c63387710d42 0x38c3ea899f1a02 0x71411a8c2b027a 0x4da615c5630a7e) (w 0x158c29f8a95952a 0x1c4c1e48c5a9947 0x328c68a810705fe 0xbec664860898b7)))) (q (q (q (w 0x32bc66a81370dca 0x1fbc1cc4ca39942 0x33443c7885d06e2 0x3ac2a485470506) (w 0x328441a8bed198a 0xcb419782a5027a 0xe6629f8ca30476 0x215c6688cc90c19)) (q (w 0x4246508caf0efa 0x15d22a4c13d1946 0x33140758cd110b2 0x4f41cc84710a92) (w 0x32842b18a2b0616 0x97c3e543998a7e 0x1b9419882a7078e 0x32ec3fb8cd10c0a))) (q (q (w 0x1b403782330016 0x328465181090732 0x2fbc6158c5b195e 0x5942b18a2b0a7e) (w 0x278c4764399804e 0x278c4ab454991d6 0x158c2a4839912a6 0x18d20b2c165004e)) (q (w 0x1ac43298399887e 0x38c2b18a248a93 0x1fbe2fa80868f97 0x4e242bc4f708bd) (w 0x1ba428087ab019e 0xdac1b187490c02 0x268c3ed87d11986 0x15940d385d3059e))))))))) (q (q (q (q (q (q (q (q (w 0x9f429f8723193e 0x174426c8cc0819f 0x1f5c04482cf0166 0x1e743d188330f2a) (w 0x308407a80450fde 0x33c09d813d018e 0x15ac13e8235039e 0x14fc3918c9f0ade)) (q (w 0x21f407e8a24819f 0xef41d483fb0696 0x69c2e98c5d1346 0x3f62b182c7033e) (w 0x83c3e087850235 0x308466b86090bea 0x4ec1b5c13d018e 0x32bc3918c9f0476))) (q (q (w 0x1a0c30645d18a7e 0x1f443ff82cf0836 0x177c25c87628f0b 0x19bc66f47ab8b42) (w 0x1a0c13f874890b3 0x330c1df89a290bb 0x327c0d385d301fa 0xcbc67040fd8e46)) (q (w 0x8ec09d85d10402 0x1f4443082cf00de 0x3f43d587dd0fc2 0x15ac18580cf10b2) (w 0x217464f856f0aca 0x30a2067c53f0e46 0x174645e80fd8a06 0x18242818101178d)))) (q (q (q (w 0x28ae0de81c3116a 0x9ac63a87e70729 0x2f9e1678be70fa6 0x1e1c409843708ed) (w 0x33ac0578c07021a 0x99c15382ab0552 0x175c2e98ce517ce 0x1cf4163830b034e)) (q (w 0x28ac06785650ad6 0x9f42b1856f0ba2 0x24b2117c1cf045e 0x13643ee8997173a) (w 0x1cfc64340b38166 0xaa6564874884cf 0xbf41ca841b04ce 0x22405982cf04ca))) (q (q (w 0x20143ca87d70fd2 0x1e8408680450a02 0x3d4610879d0f46 0x4ec09e8107018e) (w 0x15942b5830b045e 0x15bc2e88a2b019e 0x8d413e853f0ac6 0x31c6104045839e)) (q (w 0x3d601d84108167 0x30146318ccf1175 0x8ea11ac2c7045f 0x8d403782c906d6) (w 0x8ba11aca2b0616 0x32bc11a813b00de 0x1e12117c2c719ca 0x182411986e50bfe))))) (q (q (q (q (w 0x2cc6278777027a 0x1eb40a242358212 0x330c16783710fa6 0xcbc36e82830e8a) (w 0x182430682a5065a 0x8d40368cd70476 0x33c211ac10910b2 0xbf62f98d050b92)) (q (w 0x8040598cd70c12 0x1bc11d813d03f2 0x32bc6518107046a 0x17442b2856b0616) (w 0x8d62b1856f1456 0xdae3418a8d10b9 0x1f4c41782fd0dd1 0xcb466182cf0e4e))) (q (q (w 0x8ec0fc82a50402 0xbf608381310212 0x80404b86ab086d 0x1f843cc883303fe) (w 0xbe43e987d1066a 0x2f3c66182cf101e 0x174c1b582fd19d6 0x8bc11a81a70bae)) (q (w 0x28ac067804510b2 0x15ac2b2856f0ba2 0x14fc013856302ca 0x11607e88c4804f) (w 0x25e2b180270ade 0x213a067c21f0691 0x272c289844101f6 0x59608385030a66)))) (q (q (q (w 0x4da117c9290e26 0x8bc54a42359906 0x3002117c5630a7e 0x206423b877d00da) (w 0x2a5461787ab021a 0x231439085670ada 0x275c61687571306 0x25ec29f822f0756)) (q (w 0x8be2b1893f11c2 0x1a46578c190279 0xcb60348ae085fb 0x2fa2117c22f1301) (w 0x221c1db875b093a 0x67c0d181a7118a 0x158c04b8981045e 0x213a04bc02712fa))) (q (q (w 0x140c09481211396 0xede010823a845f 0x25e4225870f0a6d 0x8ec5fb8201109e) (w 0x4f46008021118a 0x23843c3801900da 0x424083832d127e 0x1b943b08330886f)) (q (w 0x804219862f0c62 0x1c2c387898312f2 0x41c21b8813161e 0x12dc2cb832d0a06) (w 0x5ac6898148886f 0xa0413f87af104a 0x1bc6108cc30efa 0x4dc17c82fb00da)))))) (q (q (q (q (q (w 0x10dc6758cd50276 0xc2c19685dd0bc2 0x24fc470897b0a7e 0x4c427416b98be) (w 0x324a140c00f002a 0x68c462810117ee 0x9c04b816b0a03 0x25e3588774804f)) (q (w 0x8fa0b5c5c9161d 0x33a22ebc1cf00da 0x8c419a46ab8e26 0x4f402480b28e7f) (w 0x2ce5f9823d0276 0x23423c2c0fd1175 0x30143c247a181fa 0xd1a3c2c5630ade))) (q (q (w 0x1cc404f47a38e26 0x1d6c3ab88650d26 0xeac08180fb1876 0x289417784f70a06) (w 0x1e8c497887d1266 0x201608188508fd3 0x1bc3f481071529 0x8f23f4c53f00c6)) (q (w 0x2ad417f834903f2 0x2d72417c7130a7e 0x4f242ec53f19ee 0x2a366128a2b81c6) (w 0x217445d8c2d1265 0xf4459e8b5c90bb 0x2a3255ac53f0fd2 0x2ad441783d1167a)))) (q (q (q (w 0x20be3c285630a7e 0x9e45fe83d70fd1 0x1d6c3ab86930e66 0x248449789330756) (w 0x21740ad882f11ae 0x158c013853f0f0a 0xaa41b183948f0b 0x8e43f581c904ce)) (q (w 0xcbc627800b103a 0x2fcc19681090656 0x1ac431e42a98bae 0x165c4d147e98e16) (w 0xaa44f2852f0f42 0x104409b8441020e 0x144c28880e301f6 0xc2c2e885031396))) (q (q (w 0x15ac2b2856f0ac6 0x27c20842a98a7e 0x1444349873101f6 0x1d5c4e58c3b0a26) (w 0x13dc17785030eb6 0x3f44658875119e 0x2cc031806f19ee 0x27e2eb830b0ba2)) (q (w 0x13dc17781b11719 0x312a2e8c891100a 0x2c3c26e84cd0f56 0x1c843988c6d0a66) (w 0x20943ab85030dd6 0x275c2818511083a 0x4dc08380fb0ba2 0x1e8629f8a2501c6))))) (q (q (q (q (w 0x3ec3d083ab0ba1 0x18c037877d144a 0x31a429f836d065a 0xaa404f856d185e) (w 0x14fc3c28bf30bae 0x307204fc563004e 0x144c28880c101f6 0x13dc17785031396)) (q (w 0x5a154c0fd10ea 0x1d4281851301f6 0xaa407e887500f2 0x140c08085168553) (w 0x67c2b182a886db 0x27e04f81a70346 0x31aa2e8c3bd0ecd 0x14fc2ee85970a06))) (q (q (w 0x41c2cb852e8f0b 0x42466d89348f43 0x165c3f0877b0b36 0x714306482f820e) (w 0x8f41c98c0890bb 0x209426e806f1912 0x12dc1968c2f0efa 0x14fc64b85e10bba)) (q (w 0x1e1604f878493cb 0xf3a04dc09b0161 0x21f2058c401011a 0x67c1544a8d85de) (w 0xaa63c281a70346 0x224a3c2c5a10ecd 0x123c5a04ab585de 0x1e5c4154ac999fe)))) (q (q (q (w 0x1e5e24a808509ba 0x27143a587250b55 0xd8c603820e95c3 0x17d41ca877b04ca) (w 0x2f343048683081e 0x1f9c2eb8bf30472 0x2fe45ff8cce9683 0x20bc2cd83371176)) (q (w 0x10343744b8d8fc2 0xd8c63d8601171a 0xd8413283650e4e 0x2d040e48231072a) (w 0x31fc2eb8bf30616 0x18063f3806f00d2 0x3414329843f0fd1 0x1d042f9892b0eca))) (q (q (w 0xab40fe82b103f6 0x8e45e6860903f2 0xf0423a85aa8fcf 0x177425b8bf313ca) (w 0x11d629f8c7f0bc2 0xf144908c0d0fc1 0x2fcc64b87c508ea 0x12dc570839318fe)) (q (w 0xf1629f85dd0bc2 0x24844a185031369 0xadc3548c0d0fba 0x1f9c1188b9b078a) (w 0x180464b83930f8a 0x10cc570838516ba 0x202c41888330132 0x20843f887990f72))))))) (q (q (q (q (q (q (w 0x1bc56484dd1046 0x12dc2eb8bf300d2 0x17846768c7f0bba 0x1bc419140998a7e) (w 0x2cc45e8b0f0752 0x38c09d81070616 0xf1611f81c5027a 0x1c2c23ac3db0edd)) (q (w 0x32244ab87210b57 0x31fc2cb89c50e96 0x1f140fd89208c03 0x7ec04d46a98ef6) (w 0x1e94411811b09ba 0x58c5ae86a90f36 0xf1464b8601070a 0x8f402480c70392))) (q (q (w 0x26409d813d047e 0x12dc2cb85d717e6 0x17846768c7f0bba 0x32ac31640998a7e) (w 0x21fc30482ef0462 0x208c33f87e1081e 0x1bc56484dd1996 0x3044633409b89ae)) (q (w 0x17cc2fa81f91a0a 0xccc3748335077a 0x153409b80c91a2a 0x1f84417859b0a96) (w 0x208c2cb853f0ef6 0x3362064c4b709ba 0xcc4097810917ba 0x18343728231066a)))) (q (q (q (w 0x32423584930c06 0x2b240348bf30a7e 0x3262eb84b700de 0x46e33786730c05) (w 0x21f466e82ef1791 0x165c26b80c91266 0x12dc0378ac90236 0x58e29f8b5d0bae)) (q (w 0x72441188370d11 0x11a4301860909ba 0x32449943c5881e 0xf140b183ab0d56) (w 0x175c0378ac90236 0x1d92064c4b70b2e 0x1bc458741638e56 0x38c09d81070646))) (q (q (w 0xf1611f81c5027a 0x2c3c100870f1315 0xf141d586ab1266 0x32409d823d020e) (w 0x177404c85970a7e 0x27c013853f0bc2 0x145425285948133 0xf1635b8a828193)) (q (w 0x11ae1da869313fd 0x1042252c4110a29 0x2fdc4e585150a6a 0x1822a6c1010a06) (w 0x2340518075024a 0x316428a8c4b0822 0x2ad44498bf7194a 0x15f42c7854d1332))))) (q (q (q (q (w 0x18628183a90202 0x272c29a811f0825 0x172438589c30a5a 0x67c281806111a2) (w 0x26415481a70346 0x28c27380be80c3 0x1bc451d84108a6b 0x272c28a8bd90646)) (q (w 0x40428182ef09ee 0x3244440454d97ee 0x2fdc2a6888d1396 0x1536281857d0b1e) (w 0x1b5c20086a11585 0x153443a84f705de 0x180639187470cfe 0x233c43a82ef18a1))) (q (q (w 0x68c0cf86010a9a 0x271467b454d834e 0x15360d1854d070a 0x180643a85911121) (w 0xaa404c854d00c1 0x2a52030c027013e 0x54209409982ca 0x2eec1728400813f)) (q (w 0x2620b2c3db035a 0x153638582a98a7e 0x1b6c296844f0a29 0x1d1c443867f05de) (w 0x4ec5de80e300de 0x178426b8437026e 0x1c2c28185dd0b2e 0x8bc5ce462d8a7e)))) (q (q (q (w 0x2602117c62d1252 0x17742cb822f195a 0x14fc4be854d0ac6 0x10dc1c28bd4845f) (w 0x15bc2f085dd138a 0x11629f8a95008a 0x153640a885b0d0d 0x1d1c2cd82890926)) (q (w 0x158c2f085dd138a 0x25ec39187ab008a 0x8bc4c1853f127e 0x8be43486ac808b) (w 0xeac3ab86eb0131 0x221c5fd8c228133 0x4dc09d80e300de 0x135c5ae8929086e))) (q (q (w 0x23434982a0886f 0x178421b85dc8543 0x26041d580990ac6 0x184280853f008a) (w 0x1c3c1544027804e 0x9c324864712f2 0x140c56e852c808b 0x1c3c29f80450ac6)) (q (w 0x19243238979087e 0xf3c3b64045804e 0x100424e86da80c3 0x192428080448133) (w 0x87c31b4027804e 0x2f8c4af40458d6a 0x1a8435889250553 0x258c5e88a8307be)))))) (q (q (q (q (q (w 0xb1c65844378c92 0x6dc0588184893b 0x2cc037888305de 0xea4080849d0bae) (w 0x278c4b3856f1182 0x258c29f830b0ac6 0x32c2058c649126e 0x1e443a5449d8752)) (q (w 0x1bc04d87250a9e 0x192467684b700da 0x1f241648d128137 0xcb4600877d1056) (w 0x3ac5ce8b13124a 0x4ec09e8107018e 0x12744608c970136 0x258449b88dd0616))) (q (q (w 0x33b42ee84b70eba 0x2c456882c70bc2 0x26e4ae853f0c92 0x127403782ef1105) (w 0x175c18588c10166 0x127649b86490a7e 0xf5467182e51775 0x279424e45018e1a)) (q (w 0x33b44b0893711ba 0x140449285d70bc2 0x14fc32485dd0b2e 0x26e4ae809b0162) (w 0x1dc438486a10551 0x217a058c649086e 0x258c00a800f0026 0x10de2a985cb0553)))) (q (q (q (w 0xf3c28080b11249 0x12ac21b896308d6 0x259c1d589e313fe 0x144a04dc95d0136) (w 0x6143b983230dfa 0xea408081ad0163 0x8b42b1856f1182 0x1bc64b8790886f)) (q (w 0x4f409b88c1019a 0xbf407181010efa 0x237418582ff184a 0xe5217ec385126e) (w 0x300c3be83bf185e 0x249224ec5d7065a 0x175c3f6849d05fa 0x1a0c40c881508ee))) (q (q (w 0x1d1c2cd800119da 0x10dc2ee85e1138a 0x237418587230f56 0x26c4b48961126e) (w 0x14fc013895d0c92 0xd2c1e883fc8003 0x4f4662883485fb 0x1f5221bc6490a7e)) (q (w 0x6dc3b980950062 0x138405280c1017a 0x10dc031806f1106 0x1eac16c82fd124a) (w 0x1ccc39882a904f2 0x19fc34886930e42 0xc2c2b1875b0eae 0x24dc46e8963045a))))) (q (q (q (q (w 0xeac29f895d12c2 0xd2c1e983fc814b 0x24943248a84817b 0x23741638cb9017a) (w 0x12dc1d58961126e 0x2942ee859b0bc2 0x25a429f895d12ce 0x2cac67d44378136)) (q (w 0xd2c67c8d0b017a 0x2e6c4af449d8756 0x13540fc842d0c66 0x1aec05482c50db2) (w 0x1cc4154827913a6 0x1d5c34886930e66 0x2a9a2a7c9630eb6 0x257c4e986530d66))) (q (q (w 0x180c0d885f50802 0x124c26d848f1106 0xaa4617877d1032 0x16442c6857b1182) (w 0x24dc46e89630a9e 0x12dc2cb83ab12c2 0x175c2f084d70bba 0x123e29f8649065a)) (q (w 0x136c0598c0108ed 0x123c177888300de 0x258449b88dd0616 0x175c2f085dd096e) (w 0x127449286490a7e 0x2942ee859b086e 0x26c4b4800112ce 0x9c4ae853f045a)))) (q (q (q (w 0x158c08080b08003 0xefc1ca409b833e 0x205423b87ed1806 0x27142d0859b194e) (w 0x19243a386830d02 0xf0463c40a58e46 0x1a0c05289a3077e 0x1c8c04d89c50e8e)) (q (w 0x24dc46e822d0616 0x2494658896912c2 0x68c46083a91816 0x25740d3888305de) (w 0x1d942738caa8137 0x164c2bf87210552 0x274c349875b0eaa 0x26c4b38be9077a))) (q (q (w 0xea41778cb112d2 0x68c0d388c11106 0x9c4b18001033e 0x15bc07e88cc8003) (w 0x6ac64d40278ac6 0x29634087468137 0x14c2058c6f30ee9 0x2e92059c7131672)) (q (w 0x272c18180fb159e 0x11040948532872b 0x10e461b44378e26 0x2cdc28985150aba) (w 0x254409080fb01c2 0x272c17f80b3086e 0x107422e40b38a06 0x1444a584eb091f)))))))) (q (q (q (q (q (q (q (w 0x30e429685330b7e 0x127622085030e16 0x24c224ac49502d1 0x30fc29740b38166) (w 0xf3c5dd454f993a 0xb641e78ba08c5b 0x17d4304463385ca 0xea40808c248d53)) (q (w 0x1e461df87cc8d57 0xbbc3ccc1b10801 0x14542ac8c368f37 0x11044a880fb01c2) (w 0x2c3c29786f10872 0x140c4e58c73193a 0x13dc0d880988f4b 0x12f4317409985de))) (q (q (w 0x8042fa864517c6 0x194c3588b208fab 0x14523f3c6b10c66 0x17243d2482b883a) (w 0x20be0008965133a 0x1d8a418c5031115 0x1e944b248358d42 0x10fc23147a58002)) (q (w 0x13ac4a549b58ca6 0x12b428849e589c2 0x30fc0d8841d0186 0x223c17784f70a06) (w 0x2a164b2806300de 0x1c3c21f8c9d0a65 0x1e4254ac5031396 0xb240e78bf10f06)))) (q (q (q (w 0x4d23c8c23d0476 0x1d444787910212 0x1d3401e844108ba 0x38c07d88cd12a2) (w 0x107428885150b1e 0x9c2e08c3f13ca 0x253c4c788e90e46 0x19144b285031396)) (q (w 0x30ec61f40278402 0x2a544c480271336 0x1e940598503150a 0x44b2897f105e) (w 0xbbc27b8c9a804f 0x69c466888f17ee 0x2594013819f0346 0xde413840018002))) (q (q (w 0x2ce3998754804f 0x1d5209ac6b50c79 0x1e4613c83a30d26 0x20523d2c01301e9) (w 0x2062417c5a10b36 0x18f2542c5a10b36 0x312a54ac6b30876 0x255a553c999002a)) (q (w 0x136c2f04ac38b92 0x2b462b785dc9593 0x2b8617282d904f1 0xff2589c46b079d) (w 0x40c00b4b3995c2 0x110404f4b418202 0x3ec209409f8872 0x2e3628189ca96bb))))) (q (q (q (q (w 0x2e8621c85c70a59 0x8925a0c0fb1681 0x2e9631d86350582 0x2ef603a84f708c5) (w 0x116a2fdc67b0bf5 0x14525e4c463005e 0x199c38e4bcf81f6 0x2f2e5e5831e97ab)) (q (w 0x11042278bcf0825 0x1c5a5eccb8d0a06 0x4a42974bdd8cce 0x1c8c3b14be78882) (w 0x1c141ac8bd497d3 0x23c0c24bed8002 0x1a442c689c097df 0xb6c05080be97e3))) (q (q (w 0x2da61f18b6897f3 0x1c7a5fec7010e2d 0x18b25ffc00106b2 0x2b761fe83a715ba) (w 0x2ffa59cc2711671 0x177a5ffc0010cce 0x1342194c0199de 0x302610483349807)) (q (w 0x1f343e4878317b6 0x12e425a86289817 0xd02600cc011823 0x8643f44c198422) (w 0x14b23f4c66b087e 0xa1c0ea4c1d8b7e 0x152638585489847 0x252615c6a10c55)))) (q (q (q (w 0xa605f80c10052 0x113204ac5bb16ad 0x1c345744b57899a 0x30be2c18518985b) (w 0x2f1261bc68b0ea5 0x2d9c1cf8bb115c2 0x1c24358863296cf 0x29c61c28a708c67)) (q (w 0x1b6a5bec05316f9 0xb45784c4b8d1a 0x17d433f8602989f 0xff436489fe98a3) (w 0x1b2657486b91762 0x1c72524ca490a65 0xf3c1ff4c598cc6 0x183c0f94c5b9716))) (q (q (w 0x108c5d1460f8076 0xc8456781f29747 0x317e282851698bb 0x318e34781e90c29) (w 0x1852633c7030e31 0xb0c5c74c698bf2 0x474091884c971f 0x31b6281853298d7)) (q (w 0x2132639cba30a31 0x89a63cc10301f6 0x2f5c5594c7b80b6 0x16444eb4c83873a) (w 0x130c2624c878762 0x131628185108987 0xfea641cc8316c5 0x2e2644c1b117ae)))))) (q (q (q (q (q (w 0x30145814c938066 0x328e21085109937 0x89a639cc730641 0x160c3ad4ca58572) (w 0x15942cc85dc994f 0x32be27985ee995b 0x32e60df81c10661 0x32ee206840b15ad)) (q (w 0x2db61fe82fd16d9 0x28da65ec3571411 0x32fe20283ff06f6 0x1442660c5f90dfd) (w 0x68c2f04cc58846 0x333e0a788bc9997 0x68c66ac0ed026d 0x333e0d18cce99af))) (q (q (w 0x331428980d5080d 0x1dc266cc5590abe 0x32ec49b4cdb8d72 0x32ee29e8cba99bb) (w 0x146266fc39114cd 0x22f2670c0ff0846 0xe141d8831101da 0x255a671c9530eae)) (q (w 0x1ba22d5c7230b56 0x1c2404b4ce58e46 0x33a621d8634812f 0x1822677c7090d7a) (w 0x1ac43b54cf18c92 0x102c5484cf58e12 0xda46474cfb881a 0x33f617986e886d3)))) (q (q (q (w 0xe62680c40f081a 0x90431b43998e1e 0x1adc2dc87709a07 0x5400784069a0b) (w 0x562687c4e51a1b 0x1aa268ac3770752 0x1c3c2994d1b839a 0x10240e68cf09a3b)) (q (w 0x17e45d24d1f881e 0x24fc690c70f087e 0x190432386491286 0x108428a4d2391e6) (w 0x349e68f893e9a4b 0x3492694c29903dd 0xec43ad4d2b81be 0x27d638789f49a5b))) (q (q (w 0x34be207840b1861 0x343a698c3b10ead 0x32fc1924d0f89de 0x2b2c1688baa997f) (w 0x32fe4a48cbf074e 0xc9418181e1080d 0x19344a14d33863e 0x348c2128d2f0c2e)) (q (w 0x23cc4908cbb126e 0x348c56b8bfe9a47 0x101c2c5893b0a7e 0xc0418188f302b2) (w 0xc8c1ab86f70df6 0x227c206840b064a 0x162e1d5892119b2 0x784691ccf111e5))))) (q (q (q (q (w 0x103c2048d35880e 0xd5c6914d37838a 0x24fc69b80dd063e 0x7141d5840f0812) (w 0x7b469584069a47 0x162e2c58d231a57 0x32fa691cba30a29 0x33c265fc357036a)) (q (w 0x16aa678c40f0812 0x24dc2cb874b0e42 0x15bc0d18cbb0bba 0x32fc69bc93b0a7e) (w 0xc7c1c283a9117a 0x37467888f306ae 0x2e3449b40dd927e 0x37469a4cbf8a7a))) (q (q (w 0x10240e28d2b127e 0x254c490889f081e 0x13cc5e440dd8b16 0x250c329893b087e) (w 0x2b5c697893717fe 0xd5c4798649197e 0x102c2038d15064a 0x9422c5c93f081a)) (q (w 0x7e417583570cd6 0x190c6978b9b11e6 0x250a65fc93f0816 0x32fe66e8cbf13ea) (w 0x271c28985810029 0x14fc29e893b126e 0x162c06f80d9197e 0x140c49b458b9292)))) (q (q (q (w 0xc8a65fc53d1a4a 0x349437e850b1a2a 0x248466c80dd0b16 0x162c65f8cdd113e) (w 0x248466c889f01ba 0x172c3b840dd986a 0x2b43cb458b8d6e 0x74409e81690bc2)) (q (w 0x24ec29f81a3141a 0x11bc3ab85630b06 0x27d2237c93f000e 0x190c4a18831031e) (w 0x11bc4a9418f8a06 0x3b453383850722 0x103417986e90e42 0x16443ac446f881e))) (q (q (w 0x255c1758cb08eb3 0x1c843ac89530e46 0x24fc20486030cfe 0x1d66206840f0dd2) (w 0x255c35c870b00c1 0xeb459f89530e46 0x11bc45e87590762 0x1ba468f872111e6)) (q (w 0x252465d8937031e 0x227c09f840f081a 0x374485892105e6 0xebc3aa418f927e) (w 0x303a237c6990e5e 0x11be4a4846f079e 0x10343cbc7210dd1 0x1ed40eb4c0f881e))))))) (q (q (q (q (q (q (w 0x21453b87930462 0x17841c680ad0ebe 0x4f418881670bba 0x14fc0d18a0d0dd2) (w 0x30dc2b185831276 0x11a42078007081a 0x11bc4ab85fd027e 0x22f40768cbb126e)) (q (w 0x101a042c2f3181e 0x338a056c0d501fe 0x2142c886e90e42 0xbcc207840d0e7a) (w 0x1c8456185aa810b 0x103c20686e90e46 0xc4209fccbb126e 0x254a0b3c0ed0722))) (q (q (w 0xbcc0c78085027e 0x248444f80dd1216 0x37617989cc810b 0x331209fccbb126d) (w 0x2f2a0c7c5030b06 0xd428b446986b2 0x1bd40d680ad030a 0x16441d884070eae)) (q (w 0x27361ae89f888df 0x103c20481cd0c15 0x27344798b7b127e 0x11a448587550cfe) (w 0xdfc1bb838106f6 0x3364203846f02b2 0x14ca0acc085129e 0x1c1429843778872)))) (q (q (q (w 0x25241bb801486f7 0xdfe38280d901be 0xdfc2c680d51449 0xe063338bfc86ff) (w 0x2ac2234c1110a51 0x195e4a1846f8cae 0x24ec4e6c53b15ad 0x24dc206840b175a)) (q (w 0x37e06f80d506fe 0xdfe206840b1399 0x24840ac80df113d 0x37e042894f19b2) (w 0x28920acc2f302cd 0x144a558c5030192 0xdfc49b40c98192 0x5644858c351562))) (q (q (w 0x227c4a988bd1276 0x101c05689c89563 0x248466c80df1562 0x250c69788f2815b) (w 0x140c4e68936981f 0x227c206840b015a 0x2ac40a5893b1242 0x2b606f8cd91242)) (q (w 0x343a558c6a10c51 0x1c8c6804cdd9292 0x34bc1ae88f299c7 0x195e32b86670e3e) (w 0x22f40ac83591215 0x5b62f785e702da 0x253a678c43f126d 0x195e49080850cae))))) (q (q (q (q (w 0x11a6206840b08d1 0x11a4687c5b7126d 0x33740b644698b2e 0x34ae320871f08d2) (w 0x195a69ac5810a31 0x336406f89531a56 0x253c49080ad113e 0x6cc2f74085810a)) (q (w 0x14b402e8530815b 0x140c3828a3a81bf 0x111c29741b3810a 0x1c1428180de888f) (w 0x336602d85328caf 0x17aa328c65117f9 0xc5c5d64d2b835e 0x1c7c37586ef0eae))) (q (q (w 0x4a18bc5830e2e 0x165c2944d3989de 0x276c44f811102da 0x5b6206840b09e6) (w 0x4c2ae85590bd5 0x254c0da809516a2 0x24dc49d894902da 0x5b649080850366)) (q (w 0x103420589cd113d 0x273621086128a53 0x24840d98529126d 0xbb436c416d82da) (w 0xbb62cb8c708367 0x140c28985630bba 0x30ee2818c3a8a53 0x1ba2176c2ed1345)))) (q (q (q (w 0x254c39182ed0656 0x15742e380131876 0x103c206894918e2 0x1576270846485db) (w 0x157e2af85590a25 0x19ac531805f1779 0x118a5dec07706ae 0x135c3358a6300be)) (q (w 0x2ef443f81a70bbe 0x2ef629f835700ee 0x24da69dccbb17fd 0x17742b18cbb098a) (w 0x32a42004d3d8a7e 0x5345eb80750172 0x345445e887f013a 0x67c66781a3034e))) (q (q (w 0x34f443fc0111292 0x2ef44798d3b0842 0x5ce0b98104977b 0x24fc21085111a4a) (w 0x32a6281890b1a3e 0x5ce28881730a29 0x1d0c667c4d70bb1 0x1d5c320895308c6)) (q (w 0x143c18881710eb2 0x1c8417980e3020a 0x14fc65488f31a02 0x24dc28181730842) (w 0x5c644f890b1976 0x32423a1c5c718e1 0x5cc20e81710abe 0x140c4a4844100ee)))))) (q (q (q (w 0x32ec49b8ca911e6 0x44006889f177a 0x1d7c176833282e3 0x16ac4a98c1f12ae) (w 0x165c1798d010e42 0x40443f852882e7 0x2b9c29742ed8a7e 0x22f40d184410a52)) (q (w 0x14fc0b9890b05da 0x227c0b8813f0b2e 0x24840b6894f010a 0x5c637a8756827f) (w 0x34920b9ccbb113d 0x16dc63842ed81c6 0x227c65d89370a53 0x5b44a7813f1276))) (q (w 0x1b6a042c921010a 0x15420a413f85d6 0x29cc016845b0a0e 0x13cc4a284211946) (w 0x16ae2818ca282db 0x14623acc01319b9 0x1be4651475f8842 0xb6c65f02da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961813346609485027024921),(5,14794586003383372529668),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,9261292448533922095272),(20,515044718053547161499015979150),(34,9076843046387410460847),(48,9408965512754617991340),(66,12215083075),(67,468430992672219143),(74,15101190304),(75,1148555359436914878),(76,1139539364155981969),(77,74961075454361527884324984),(79,8634058129426028748932),(82,563017030409355341),(85,113260906021007),(86,123709957996689),(87,468430992873758767),(88,9408947493957323702462),(89,139104060145851),(94,103366375415984),(100,9298167939327006572692),(103,74357461157846294518423702),(110,270246217769000985),(111,1108007568553951367),(122,108312969494662),(126,120960708944029),(139,14462490561363849658374),(141,58830852235332),(154,9076843046385531347110),(159,129757943038121),(172,562980193548083225),(177,69826370846779),(178,1148553159809400989),(179,562979093835128857),(181,140204243083414),(182,15369773276),(183,7637744768020833730696),(184,139102986592444),(185,66526292500535),(199,139103322169477),(206,1148539961106153614),(217,1071984268623028369),(234,10773132750418941878276),(235,10773348923201055662084),(236,10773348927599370608644),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912193109417990),(279,1837529677708247086),(282,8117513196734609825814),(304,8781474434586324025489),(307,37782953708079925550268453),(310,14794766160564486242338),(312,8412562077158187901096),(320,8634103167071704154212),(329,9335106464568734785710),(336,76471494859125663271723153),(340,981902380337037398),(343,30239925592079),(345,14765629588),(374,15369650197),(382,846777347407741103),(395,1139547610493493429),(406,3246874677494522519559),(415,855785096552431766),(419,1107989974220185750),(436,441397847553171511),(437,4612154448317260341284),(438,990910128676315293),(443,1108003719927685270),(445,1121518367436062870),(447,436896997107490841),(448,2089209),(458,945857088965640339),(460,1071984270166999255),(464,1053946228801650845),(465,1139539361270243502),(466,1139539361270186141),(473,9224371956933029675165),(475,3837107435808439205893),(477,1135011022027219100),(482,1148557009710989519),(484,12818825270),(487,140203437580460),(495,1148546560659218604),(498,9408978989464948195503),(515,80273342496835),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(525,178125984538628),(537,1468220762757849094),(538,1468229558850871302),(539,118211594346631),(547,999917328668999815),(550,1035945575865442438),(564,1013432516201603097),(565,140204712566957),(567,2040039),(570,140204511772894),(571,15053020595190753755202),(573,112709740839044),(576,113809252466820),(579,120406322233476),(581,12282306695),(583,114362968227976),(586,27808282570471177405546516),(590,1148554258850832504),(594,945837295407251588),(596,887303695062114436),(609,314470018906910242585411444806),(610,14765711556),(640,140202632208565),(660,15101255815),(663,122060220711062),(666,932341890627543180),(676,140203236540631),(678,269902968788186869195566759980),(679,9150553446643296927864),(686,127557241962632),(687,14698111124),(709,17114456254),(725,15369732311),(742,628941247698974383220416757902),(744,105011884277854),(747,3837377657284981891077),(763,1769970735361318978),(765,15436906723),(767,247725470584791078),(768,995374690807808016),(775,1049447026616762533),(790,1148553160614985900),(793,140203437908145),(808,17114800359),(811,136904097587335),(822,16711614633),(835,1639370194458083372),(836,1639378441399271468),(847,1135037413527748780),(852,468430992873914404),(853,12282405021),(854,1648378493358686254),(855,1648386740299874350),(865,1144045712428351662),(866,8818593109312047186060),(868,9408979023553231306936),(918,14499708363666732302394),(925,1144052860663316666),(927,2029367050631890780169),(929,14430101639),(934,4612235513113438691357),(940,70730462464188607576506435),(943,15369732244),(952,140203706269886),(953,125355601207437),(955,14351864145614343290884),(956,3579091739248066535449),(957,14499438098204019703812),(958,14647012050793696116740),(959,76171108339870595208839340),(960,14352044302795457003554),(961,14942159955973048942596),(962,572024229395554366),(963,15089733908562725355524),(964,7748447747163028619411),(967,307042075775525141743355133986),(968,9335178529859219923118),(970,3285261),(971,137995286626354),(972,104466222547089),(973,12752224401),(975,9335043396581295685780),(976,118210788319255),(977,968378385771700374),(978,70730204155725630730969234),(980,139104060145843),(981,4686022487208985485344),(982,3219739),(984,3350817),(986,3252517),(988,3186983),(990,3252519),(991,3285287),(993,3350823),(994,14499618255385133416482),(995,2150091414754444278743078294274066),(996,14610298719827390726178),(997,14429167637),(998,14905446625006743552034),(999,15089914065743839068194),(1002,463926292258414633),(1003,3285297),(1005,8523702366),(1006,14352044320389790793794),(1007,486445941273698340),(1008,14499618272979467206722),(1009,14794766178158820032578),(1011,1148553160615059661),(1012,1148544913002389673),(1015,468430992873545735),(1016,3187007),(1021,3350847),(1022,129202415255684),(1024,3219781),(1025,3252549),(1026,9297974246605583335548),(1027,3318085),(1029,3187015),(1031,3252551),(1032,3318087),(1034,14942340130748496445506),(1035,1824007332880343058),(1036,14610298737421724516418),(1037,1787978535861379090),(1038,1801489334743490578),(1039,1837518131762454546),(1043,3285329),(1044,3318097),(1045,14094540948),(1046,1787985133870800962),(1047,122408425186410819356295234),(1048,15503966423),(1049,3187055),(1050,131400163344478),(1051,3219821),(1053,3318109),(1055,3318111),(1057,80273342496803),(1060,122060220588182),(1061,80273342496875),(1062,756685010740740136),(1063,1026900988382969956),(1064,1134987379439861884),(1066,1143994578694602878),(1067,1044943978355630216),(1068,58830852235300),(1070,743153319124181060),(1071,963850593599782998),(1074,819735405523927094),(1077,1035908187637710950),(1078,80273342496792),(1079,1008886589873487968),(1080,810728206269186100),(1088,657604719426961424),(1093,127008492937426),(1104,70730683699002957085638806),(1119,77078356106875737340190885),(1133,3984965149811403989012),(1146,140204712927380),(1158,139103321620614),(1169,3984965149812410720297),(1180,3837377668281373466665),(1182,2150098842092411620113824656441348),(1184,17613609731752801004877586598912491526),(1186,15369773192),(1189,1117012568181407864),(1190,8560329705973257527462),(1192,1116972980930379896),(1194,8560329705973257527465),(1196,8449437547607555735699),(1232,3800466176732373336143),(1233,69827377741886),(1234,6383316631413488566420),(1235,69825297276990),(1236,1148536116574019782),(1237,4612122919274195558432),(1238,1416241616446957777358985134688689933623803908),(1239,1071984270166614182),(1240,77077654905422054654574742),(1241,67624126308374),(1242,127008023117960),(1243,1013432525396541492),(1244,423386749323337750),(1245,16846127252),(1246,123708347064456),(1247,34088551882774),(1248,140204713017564),(1249,1148539965200285846),(1250,69827377725500),(1251,123709488226454),(1252,14094073989),(1253,14094344325),(1254,129757943210210),(1255,1067452076055625780),(1256,138549270642784),(1257,15705039020),(1258,495453140528439366),(1259,140204712886460),(1260,136350247354464),(1261,2039992),(1262,9408695258289840373902),(1263,12950091770787864870978),(1264,15101313244),(1265,140204712886453),(1266,136354073288824),(1267,7932847631706153353351),(1268,1148519072331612310),(1269,1139538264443338948),(1270,139103792046306),(1271,1062975421309026473),(1272,101708449775640),(1273,7932955736791659724950),(1274,127008023134358),(1275,69826371108947),(1276,104466222612649),(1277,101716972601368),(1278,14765670605),(1279,140204713017532),(1280,122060220317831),(1281,8412724170455587283040),(1282,1112492474403037332),(1283,1053944579265773737),(1284,103366442426528),(1285,15101296800),(1286,30240126828564),(1287,136905774579798),(1288,136904768422071),(1289,139103590645948),(1290,2150158270771006118241827568320546),(1291,140204713042109),(1292,16711868600),(1293,74355727132375419045724295),(1294,103366442524819),(1295,118210855846020),(1296,6936804533563641110676),(1297,139104999932085),(1298,14765711508),(1299,9408695262688423854230),(1300,101167352062087),(1301,671084725137514504),(1302,1148547662855143593),(1303,1139548159443640477),(1304,17614360195764927671581866039235985412),(1305,139102315061396),(1306,127557107761288),(1307,1053947328648847525),(1308,139101979771037),(1309,135254360342663),(1310,13758603411),(1311,7010591510958125162646),(1312,139102986403949),(1313,1013430327111237767),(1314,139103322226848),(1315,69825498669118),(1316,74356870898065282923020438),(1317,9335052421375286984858),(1318,1040432680804884615),(1319,1144045712428294318),(1320,1071984268623323333),(1321,8634089650774794084512),(1322,9224371956933029240979),(1323,104465954054304),(1324,1139538263033618601),(1325,4685896381471549538326),(1326,7932928714643804045462),(1327,4464548966684451979286),(1328,1044936279962468488),(1329,101166412513416),(1330,563017030140600349),(1331,32989040254996),(1332,454896551270359060),(1333,9076816019291618558130),(1334,13758603412),(1335,127556502822921),(1336,121508719468666),(1337,127558718603428),(1338,15570935944),(1339,34088551882790),(1340,562979093835186205),(1341,68725651243059),(1342,105007051849766),(1343,13540387581146570522690),(1344,274854729019115366590001463342),(1345,1148557009711120606),(1346,119688342092277903713206338),(1347,2150098843603384418178676142686212),(1348,130300517498940),(1349,32989040255012),(1350,100067436838928),(1351,828762948898160788),(1352,4685909892270431813702),(1353,139102919516317),(1354,1108013067185807526),(1355,74357571811289139212632212),(1356,9224480046622017282231),(1357,3837377660034230853670),(1358,6789217068525546537093),(1359,9335160511064878760114),(1360,1053943480156684445),(1361,104465417109565),(1362,8781695134059420057773),(1363,1144034165945630846),(1364,76171108339870595209101516),(1365,140204578291884),(1366,3468384250458058186777),(1367,38386973837479376612417561),(1368,1076417492459208774),(1369,128655209922717),(1370,139649856028688),(1371,103912238432348),(1372,3246811622151467221009),(1373,680091924392255508),(1374,563017029805252677),(1375,846777897297813668),(1376,8634116660276118233255),(1377,122609975935043),(1378,130300517498972),(1379,54429986775078),(1380,3579082729849050365969),(1381,128655545508014),(1382,1148538865957093533),(1383,828761849185280148),(1384,4612122919274195189789),(1385,9335097462319832473764),(1386,69825297104947),(1387,3247018815225137127449),(1388,1148555360443678903),(1389,680095226685743174),(1390,347128892766781938982419431670117464473632),(1391,7895855029175781105673),(1392,15704998065),(1393,855787295642878097),(1394,671084725137514518),(1395,680125463255056409),(1396,1148557009711120574),(1397,1121513967375269942),(1398,30240126844950),(1399,3247018808627060588566),(1400,1044961022799282309),(1401,9408965512754617893047),(1402,3246865665346995552261),(1403,8117414157133615890579),(1404,62870636653085369849487502),(1405,563000534983155732),(1406,572025878662783005),(1407,9076653869361651695667),(1408,125908846542981),(1409,9371909852130196578344),(1410,945853788819996819),(1411,3247018808627060588569),(1412,725132872629551184),(1413,8117553784115428565140),(1414,8191075027140792705166),(1415,135254830145686),(1416,1108009767241474203),(1417,1148557008905429173),(1418,553994437119369286),(1419,8264789916147530276873),(1420,14765162565),(1421,14430011540),(1422,486445941139071012),(1423,123709958095055),(1424,130857454641328),(1425,74357129206533206764601396),(1426,33249297426088779860983830),(1427,9408893443612083658897),(1428,9408893423271118373009),(1429,1139511872942645421),(1430,7674638264415596716168),(1431,123708347285640),(1432,9076811512392852299974),(1433,1108009218089869510),(1434,1108003719121911955),(1435,118210789040275),(1436,70730573018540713918767272),(1437,1148555359034204343),(1438,103915996954748),(1439,128655545450653),(1440,99515802632220),(1441,9076694401758298259591),(1442,2576140873485644109582156943425570),(1443,31435871735624143372337174),(1444,9076870068535266418854),(1445,104465954103456),(1446,8633904989444632739997),(1447,123709823754400),(1448,139103322087584),(1449,139104999669869),(1450,128655478423712),(1451,1035950524204638342),(1452,123709488234656),(1453,123709488226464),(1454,896315841649361028),(1455,13154549853),(1456,16711999672),(1457,128655478423697),(1458,8781505959783715618961),(1459,1139539360934715552),(1460,9076838516946374115503),(1461,896273507364388902),(1462,70729097251990470409978028),(1463,9224227824150620029085),(1464,1148519072331612326),(1465,8301971677009279041672),(1466,887266307975430180),(1467,9076843046387409870919),(1468,8117414171977224265876),(1469,139105000005820),(1470,9076843046387410083975),(1471,76473192193773673628631200),(1472,8560320698771720708229),(1473,1022418282630906004),(1474,127008761372838),(1475,1040457422433992870),(1476,1053943480156856480),(1477,101167217877152),(1478,14429888645),(1479,9076874545743393079471),(1480,9076626847213997645974),(1481,495453140528439334),(1482,8523251547150365376687),(1483,8523251547150365401238),(1484,1148541614467727510),(1485,468430992873930790),(1486,140200014946454),(1487,8781650092566125265041),(1488,135254360342735),(1489,108313439436965),(1490,609136625549358428175966994566),(1491,127008694124680),(1492,53199119357155448965890183),(1493,1053966020212293804),(1494,139103322128532),(1495,127558718603469),(1496,139103925936302),(1497,1148553160883159219),(1498,101167352037526),(1499,69827377872958),(1500,127008693616775),(1501,1148553159809417388),(1503,1130533264211607716),(1504,16712007895),(1505,8633923004393367797905),(1506,828762948562706592),(1507,120960373129285),(1508,127557309087877),(1509,846777897163571333),(1510,4612172464368527310884),(1511,115461875736723),(1512,1148557009710989502),(1513,76472970796818191319736488),(1514,16712122552),(1515,128655344148625),(1516,128107534672053),(1517,119988322814686348131360772),(1518,2040054),(1519,1130538760830238870),(1520,3246771088105553330181),(1521,4058752127208975163433),(1522,9224227824150620053661),(1523,122060220588167),(1524,69827377872990),(1525,212945636025510543657585917956),(1526,68916704633190422705152025),(1527,66498484090639526938181777),(1528,17114833101),(1529,57177826205731),(1530,968371786755506323),(1531,118209647976595),(1532,936844940499099788),(1533,125355130912784),(1534,17114800360),(1535,8412530502476195242009),(1536,31435871780665638412476448),(1537,1468220762757849127),(1538,14429905077),(1539,34088551653395),(1540,463901001544548359),(1541,1182079702824601934319425318565267198053597188),(1542,4685909893919765954589),(1543,1035920280251818039),(1544,468430992672694351),(1545,103366375415972),(1546,77078171589914098054824056),(1547,45633893752854),(1548,74355948497810652570968233),(1549,139102986404027),(1550,9408947483511157833926),(1551,140204712902871),(1552,163423802475829895813851561988),(1553,10773389459995748507652),(1554,103366375415956),(1555,140200350449809),(1556,120960373399709),(1557,1076417492459208742),(1558,1148557009173856439),(1559,139103322013844),(1560,3837386691973973729321),(1561,3837386693623241170985),(1562,99515802632259),(1563,139105000005852),(1564,140202162667727),(1565,16980304077),(1566,120960373399685),(1567,1117015317564457080),(1568,1139547059596484728),(1569,1002751380351690879196421210116),(1570,69822679752751),(1571,140203236507838),(1572,247725470047715335),(1573,1044961021591658672),(1574,7674638256169058181253),(1575,1044961022799061125),(1576,1067410293204492356),(1577,936845490254913671),(1578,140200350449824),(1579,846777347407741088),(1580,136905708314808),(1581,9408893423271118545056),(1582,68915560935102388437680260),(1583,120960977502356),(1584,846773497707348022),(1585,1044961022799421613),(1586,125351574175779),(1587,136904768807096),(1588,1062977070912282788),(1589,824251100920053800),(1590,135254360244374),(1591,76774722469722402436710526),(1592,14899929223),(1593,66497709295873130356867220),(1594,16912310332),(1595,14314948152665208881180),(1596,815243901531111464),(1597,1035923583082487959),(1598,3813528808743168235908076846284936),(1599,8389484636),(1600,38085074311364760144543778),(1601,128655209767057),(1602,103365905481791),(1603,17114833053),(1604,8633932013791847317649),(1605,57177356394504),(1606,6571768138067424754081498210271257),(1607,549493036112371767),(1609,53198824209243672341971077),(1610,68725651243067),(1611,68725651234845),(1612,9408965508355497582782),(1613,76773541869103828330864680),(1614,1117010915222388856),(1615,69827176046639),(1616,468429892825489444),(1617,15369732306),(1618,1035925232349929606),(1619,139104060448956),(1621,129756332163183),(1622,4612122917624928198688),(1623,15101313184),(1624,140200350449821),(1625,216059135696900),(1626,4575283467172861820944),(1627,37480722203628425615786028),(1628,4161200163),(1629,544983388164382745),(1630,103366241099936),(1631,8449275385030252191769),(1632,9224480049372071608498),(1633,32038674262801896899362832),(1634,14765670533),(1635,32039854998555396720312336),(1636,2804215866271247515654),(1637,3579082729849251667993),(1638,1148557009710989495),(1639,941305654743367768),(1640,1639378441399271473),(1641,14899929271),(1642,3246865665347264126998),(1643,3579064696205866115094),(1644,9076766473646993891463),(1645,140202632265903),(1647,562980193548083220),(1648,14765236357),(1649,572025876649533493),(1650,572025878730129458),(1651,9298127387684947132540),(1652,9076870068535266394319),(1653,30239858483222),(1654,4612154448320146317389),(1655,1148545463832297679),(1656,127006948376643),(1657,224305472905220),(1658,140204511650014),(1659,103915996545052),(1660,139100503318676),(1661,572010484896292931),(1662,549493036112338997),(1663,178126320082948),(1664,67074706038837),(1665,609138438975003871658112262309),(1666,140202833731774),(1667,1148545463832150192),(1668,486445941273698372),(1669,139100503318692),(1670,8634058124478225891395),(1671,123710024106051),(1672,1765437995051483152),(1673,184724061036560),(1675,1148521271422017712),(1676,1382790497486574173689316830798016512346079236),(1677,3837386693623106936873),(1678,1040449725517054102),(1679,544991084745760809),(1680,70126220964853070328823942),(1681,945850491023433876),(1682,15369650324),(1683,1026887239990681641),(1684,1067452079008948356),(1685,123709958095005),(1686,139104060407965),(1687,468430990592106537),(1688,139104999932061),(1689,56826302738951147546001475),(1690,123708817047700),(1691,554634920996127160318302593049),(1692,8634089656273023385735),(1693,564555366272019919163053383705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727731,get4 s2727731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fe4e38a430025 0x2e9c4de8641181d 0x110443f805108c6 0x144c2888c35083a) (w 0x14f449b84f30a06 0x21fe4908949113e 0x10342058ad7113d 0x1e041b082789487)) (q (w 0x1b543d982e105aa 0xa1c35082b103aa 0x180c314862f0cfe 0x34bc479866b0c12) (w 0x24dc4da89430c86 0x23644a4840b1486 0x103c2048007128e 0x144a003c4f30616))) (q (q (w 0x101c61a89478a0e 0x1c0178077177b 0x24840b6893f10fe 0x32a628189f49923) (w 0x4ec56b8107126e 0x19246978943113e 0x1c0318c9111e6 0x5b449f840d0816)) (q (w 0x21fc27985f1033e 0x2b5c67840079242 0x250c329845b113e 0x102c47986491a5e) (w 0x2ef2648c4f3081a 0x19ac232807700f6 0x248427980071922 0x1e43f816d127e)))) (q (q (q (w 0x34320b6c73315c1 0x1984607487f8026 0x2ca5dec6410c96 0x25243ac40b38d16) (w 0x303e250875989ca 0x148449b8b5b10fd 0x160460785ef0b2e 0x252420581b50aee)) (q (w 0x21fa648c007081a 0x16ec2f7487f9292 0x16042bb8c0f10fe 0x34bc4a14c0f800e) (w 0x227c29e89371062 0x32440038c0f0bc6 0x24fc47986491242 0x337629e889e981f))) (q (q (w 0x21fc5ad8cf1926e 0x34ca5adc5770b02 0x26f422d80770a1e 0x1aec26783571596) (w 0x15dc2c08aa910fe 0x17944a4866b0b06 0x1c6488c0f16b6 0x30d465f889e800f)) (q (w 0x2514210845b00aa 0x3244003865f09e6 0x17962838d24800f 0x2d6e27785890be1) (w 0x165c2d68521126d 0x102c68087210ac2 0x1d642828085081a 0x6bc5ad85850be2))))) (q (q (q (q (w 0x1d6649080071216 0x2d6e26484cb0ee1 0x38c43f85051759 0xe141e7831116b6) (w 0x27044eb829d0946 0x3b444f44a39292 0x254c1c88c0f8622 0x128e17984a31923)) (q (w 0x254c3ab8385181d 0xbcc25189570e46 0x16c443f44a38e42 0x128c6804c0f8b76) (w 0x179c5218d0e8947 0x242c3ac88bd0946 0x3242251c921000e 0x1d6445e84a30b06))) (q (q (w 0x1c485892105e6 0x1d6606f84128947 0x3392521c43b08b5 0xcca648c40f081a) (w 0x1dc45cc83bd020e 0x1adc67885030b66 0x254c43f8c9112ae 0xbcc2c185770b02)) (q (w 0x16ec4858b1f1733 0x343c66e84a29923 0x337637a8752997f 0x103428287970ac1) (w 0x13bc2f34797881e 0x32fc3cb887f19cb 0xbcc2518b991922 0x21449080071216)))) (q (q (q (w 0x179c2348920800f 0x2b2234c89f0b02 0x338c4ab40ad8b7a 0x253c2c18bfd12a6) (w 0x199c490890b000e 0x11a460785e706b2 0x253c4ed8007129e 0x2f02003c4f3000e)) (q (w 0xdfc49044698cce 0x11a449b80071276 0x23c061437f913e 0xbac36b44a389e2) (w 0x18a433f88f30d42 0x102c32186031a5e 0xdfc4a7840f0812 0x2b8436d47979242))) (q (q (w 0x24fc5de868b0166 0x165c41889430f2e 0x68c2f085dd09ae 0x25242b18591117a) (w 0x24ec29f8cbb126e 0x24841bf894f000e 0x2e6627086d88f2f 0x9e430186bb0c82)) (q (w 0x1a4c348887f15c2 0x24fc39887330cfe 0x1e5c50987570eb6 0x1e5e20784091292) (w 0x21fe36d84cb0da5 0x37648580dd1179 0x1e5c1c283ab0762 0x18b23cbc92112a6)))))) (q (q (q (q (q (w 0x1c2c4a4826f1586 0x2cfc06e4c0f92ae 0x25241c28c0f1596 0xdfc4a78cbb126e) (w 0x1c69b40dd9242 0x2526490837f129e 0x2b0e45e8ac302c9 0x24dc4ab870b1292)) (q (w 0xdfc4a787971976 0x2b0a607c0dd1242 0x32ec49b89570e16 0x24841bf894f01ba) (w 0x2b0e39a80c881bb 0x1cf4648c3db0ede 0x17742cb815b0a06 0x14fc06e81a30ade))) (q (q (w 0x32ec49b89570e16 0x253c3cb80071276 0x67265fc92106fe 0x4dc083853700b2) (w 0x165c65f80e3186a 0xe440d185dd1216 0x21460780dd0ade 0x255c385853f0a06)) (q (w 0x1c49d8cbb126e 0x24841bf894f0f2e 0x32f44d28d2281bb 0xea4080819d8646) (w 0x2140cf81a3117a 0xbc465d89370a06 0x242c207840d0dd2 0x1e5c06e87231a02)))) (q (q (q (w 0xdfc4a780071276 0x6b40ce49a59242 0x24dc28180850752 0x103437482f11976) (w 0x1c8c680890b081e 0xdfc4a7879701ba 0x7a469d40859242 0xc7c1ab88f31a46)) (q (w 0x22f44a483850646 0x32ec49b8503010a 0x103c20686e905e2 0x3743918d011216) (w 0x253c003893b0f2e 0x23ca042c92106fe 0x1b441758bbd17da 0x1a8426b867f0dae))) (q (q (w 0x15bc5db85e10e8e 0x40409b88bd0656 0x242c4d2808501c6 0x3743918d010dd2) (w 0x32ec49b840f081a 0x1e5c003893b0a7e 0x1e490837f129e 0x197c042c42108b5)) (q (w 0x1b4a06ec43909c2 0x132422e419d8d76 0x1e003889e8657 0x20c44da8597199d) (w 0x1e5e2cb876e86ff 0x18d2490c5031871 0x142429849498886 0x14242e08530934b))))) (q (q (q (q (w 0x303e37c8612977b 0x30d630b8d290c25 0x13cc2324cbb8df2 0x32fe2c082b2997b) (w 0x1aba667c7130691 0x7e43174ce38562 0x2f563838bd499e3 0x2702686c5830a21)) (q (w 0x8641a249c18b06 0x21262cb88489a1f 0x83a1e2c5b90789 0xa5c0f74d158f7a) (w 0x14340a880e0852f 0xd340f18a8e82a3 0x34a64dc8334951f 0xc725f2c3e117c9))) (q (q (w 0x281a699c1e30602 0xb5412b4a0785a2 0x1c441a04d37842a 0x133c02a844c9a77) (w 0x18d269ec45b08ca 0x150c23b4d3f8e12 0x1c4454c4d418936 0x1ac4384863c9533)) (q (w 0xefc1e08a149a87 0x351e01d81ee9a8b 0x18a431782b10415 0x352e1aa866c9a93) (w 0x2e7a4aac5f912a9 0x544364b9f89c6 0x3536456800f0026 0x353e28380fb0f11)))) (q (q (q (w 0x34e2586c0d31619 0xf7c6164d3989be 0x35464dc8332985b 0xdcc13c4d538222) (w 0x35563ab8753053a 0x1d2401087871a81 0x355e187874b0622 0x356601b802b049d)) (q (w 0x307249ec93d0621 0x1d2a60ec70b0a12 0x1a6c30c4d5b871e 0x193e32789548d37) (w 0x75a4aac58113f9 0x1e0c3da81151892 0x1d3a3dac7cd0f92 0x27f61c7830f050e))) (q (q (w 0x45419a804d0a49 0x357e08883349abb 0x210a6b0c34f17a9 0x210a6b1c31f01a6) (w 0x40c4214d6581f6 0x30661e88c189acf 0x35a628b85631389 0x1a8c3ee84fb0865)) (q (w 0x202c471862b0c5e 0x1a0420d87ff0ca6 0x1ba44708c650c12 0x140e081bf0cbe) (w 0x23640e181bd0012 0x35ae391864111ca 0x286a54ec1031539 0x20cc3574a1b8252))))))) (q (q (q (q (q (q (w 0x2e4c20d842f0ffe 0x238c30486811736 0x197c32988e118ca 0x70c0de8005037e) (w 0x2cda419c64104c6 0x10dc4214bd997b2 0x20cc46e850317b2 0x35ac4194bd99ad6)) (q (w 0x20ce5ec8b8d11ba 0x2db25eccbcb1ac5 0xeac68581db048e 0xd3441988eb11ce) (w 0x30b461588e296db 0x239c0df865308d6 0x20cc47586410386 0x2d9c65a8b089857))) (q (q (w 0xd2c475826311ce 0x8ec302859f00de 0x197c470800117e6 0x225c29f8c2b11da) (w 0x6f40df866b11a6 0x19046b088e90386 0x160c5e94b099066 0xd2c1d58b6d0cbe)) (q (w 0x2c2446f883311d6 0x2c2654e88429067 0xbfc1a2821701f6 0xac12a4b6d869a) (w 0x48c4214c2b83c2 0xcec615cc2b185b 0xcee069834d1066 0xcec1a0805b1611)))) (q (q (q (w 0xd3417f8b6d01a6 0x34c19e8c2a8677 0xcf619d834d1066 0x167c5b6c1a70bbd) (w 0x13dc279887711be 0x1a8417586d509ae 0x6fc632862b0cfe 0x2384321853d0386)) (q (w 0x20cc6b088e903c6 0x237438688ed112e 0xcec38888e30e26 0x2b2c1e88a3e8677) (w 0xbfc473833b063a 0xcfa19dc33d069a 0x13e4289433d87c6 0x1c8c4e286e90ac6))) (q (q (w 0x239c0e083a311d6 0x30b2615c3850386 0x8441f1833f023a 0xc7c19081e11856) (w 0xcee19d834d05fe 0x27a408e81231611 0xd3417f833b11da 0xd3417f8a9c8677)) (q (w 0x158c5d1851693d3 0xcec67c88eb138a 0x23b419086ef1613 0xbfc18f83850e1a) (w 0x1a8413088769857 0x30ae1378c2a985b 0x210a584c3851611 0x23740948121171a))))) (q (q (q (q (w 0x32d66b088e90a7a 0x2b725a4c21f1691 0x2c9c46f856f0346 0x1ba256ec2c711ce) (w 0x23b43918b0909f2 0xea447588b515ba 0x70418f832119f2 0x21dc5f982ff04de)) (q (w 0x70c0de823b00de 0x225c65a833b11a6 0xaf40df8c2b1722 0x2b745c7826095bb) (w 0x8ec163806f10ee 0xbfc0de81bf17e6 0x30ac44b833b11a6 0x238c5a488e095bb))) (q (q (w 0x2e3c56e86470c92 0x358447482ff1856 0x2b7619d88d31066 0xbfc584c71116d1) (w 0xd0410e8d66964f 0x2e4406982ff07a2 0xb1c6164b6995ba 0x4e45f9862b00de)) (q (w 0x38c0e181bf020e 0x2c9c471864715ba 0x237429e833b11a6 0x35844748b690e26) (w 0x359219ec897067a 0x2b7419e821d0206 0x2b7621f8b86867b 0x3492593c64911c2)))) (q (q (q (w 0xd2c19e4b698a06 0x27b64f688ea867b 0x107c2858a9f0029 0x1a2c30a861301ea) (w 0x13e42cb852c953f 0x23ac39186e90ec6 0x23b435086b3153e 0x10fc2a482230c6a)) (q (w 0x70c47381c1164e 0x192447085f90e22 0x2b1254fc64711c6 0x328c562c6130ac6) (w 0x1c8c37484f90842 0x70c0e086b111da 0x1ce400a4b878bf2 0x7a4346884304f2))) (q (q (w 0x1084539861303da 0x18dc111833d11ce 0x23842fc86350876 0x238c38888330c92) (w 0x234c6b088e90c8e 0x2bcc476433d8676 0x1ba429087230b2e 0x10b419e86ff09f2)) (q (w 0x70c0e08b870c6a 0x191c47185f90e22 0x19244708a9f11ba 0x23a4419833b11a6) (w 0x20cc4f682ff1ac2 0x238c32488e10bf2 0x23a419d88d30c8e 0x14f444b433d9ac2)))))) (q (q (q (q (q (w 0x210a4f6cd6111d2 0x10fc1118b371792 0x13cc4f688dd164e 0x23a432388e31066) (w 0x27b619d88d31ac2 0x27b446f853f112d 0xcf619e8d6111d2 0x23824f6c9f70a45)) (q (w 0x119420c84210c12 0x20cc27b81c3037a 0x225c037887700c6 0xcf40de81bf0476) (w 0x152219dc33b11a6 0x2e6c471433d8bf2 0x118c0df842d087e 0x20ce037813c8a93))) (q (q (w 0x23824fbc00f1085 0x191c32488e31a42 0xcd254fc64111a6 0x210a579c1c1037e) (w 0x2c9e0078013002a 0x2e1e19a811111b9 0x238c42180771771 0x192432180fb11a6)) (q (w 0x140c5c688e1175a 0x23825c7c5830b56 0x343465184190c0e 0x329c511867f0dea) (w 0xeac0e181bd0b06 0x6fc5c78b868c0f 0xcec46b88970382 0xc5c47446078c0e)))) (q (q (q (w 0x199c47443178c0e 0x357a18bc3170c0e 0x225c303c1c1037e 0x2e3e19d8b8791ae) (w 0x199c5c78bc111b9 0xb1c3cc88769723 0x6fc11d8bf300de 0x1bd451d4799837a)) (q (w 0x1a2c47187550e1e 0x2fb43cc8a9f0c8e 0xef41d5835711a6 0x237c46e88970676) (w 0x32e45c888e9062e 0x225c6af833b11ae 0x7040df833b11ae 0x1e663848ae8862f))) (q (q (w 0xbac59c4a9f8d62 0x239c1d583fd16f6 0xef465c4b39862e 0x2ce40b683fc9723) (w 0x2e441d5831711ce 0x20720b6c33b11ae 0x76c12843178fc6 0x2e4632388e29673)) (q (w 0x2fb635085970ee1 0x2c9a4fbc01313ed 0x30ae47385c10b8e 0x30b6391859f0ec5) (w 0x1d2265ac35913b5 0x85409a4d218d0e 0x358665c88d6826b 0x41c29b4d638676))))) (q (q (q (q (w 0x165c374833509f2 0x22d429f856f0bba 0x67c0da81ad11be 0x1c8c6b183bd07f6) (w 0x7040df86b111da 0x1c3c0b688eb0386 0x235c65a88e9112e 0x32a26b1c43f0676)) (q (w 0x358c31a86fb17b2 0xbac52681351596 0xd5c21f870f11ce 0x16c65441358cb6) (w 0xcec387863b174a 0x2f663298135087e 0x237c5d380631915 0x17e447080010c92))) (q (q (w 0x10fc09a88d317b2 0x32d4474851b112e 0xcec30388d68003 0x45c788dc826b) (w 0xe5628383948003 0x2e3e1ab839b1a65 0x210a5d3c1a10279 0x14c4ac8b831702)) (q (w 0x281c330825104b2 0x78c1ab88e7171e 0x25640158d6492b3 0x198412c825100a6) (w 0xd5c0f18b8f140e 0x13b4615495991ce 0x108443b845d0a5e 0x18bc031806f085a)))) (q (q (q (w 0x6fc57981071916 0x235c09a88dd0386 0x256446986470676 0x32d4474800111c6) (w 0x32cc406433b912e 0x18bc34084bd0866 0x6fc63286090c56 0x70c0de8009000a)) (q (w 0x190c09a816d11d6 0x4471833b11c2 0x2d2a000ccb511d2 0x316c5c58acb079e) (w 0x60008896826b 0x182430286810835 0x160e181bd000a 0x2fca0b6c3d514ad))) (q (q (w 0x19ac46983fd058e 0x19046b588ed07aa 0x446a830f070a 0x238219dc1c1037a) (w 0x13e440080051a4a 0xc4c07181c30dd2 0x446a81bd0382 0x256627c8d249003)) (q (w 0x2c9a421c0131085 0x295e473858f0afa 0x1ffc3ee84b30a32 0x182434080050832) (w 0x23644ac88e118ca 0x70c37484fb11ca 0xc4c07688b501c6 0x446a81bd0382)))))))) (q (q (q (q (q (q (q (w 0x86454a4005912e 0x190c32488e311a6 0x191c09f88d291b3 0x108430985f911c6) (w 0x1d1c33f88d911c2 0x144c2b18a5709c2 0x70c37484f9000a 0xc4c07688b501c6)) (q (w 0x446a81bd0382 0x225c5ea88e90676 0x2396210851691b3 0x238428984211589) (w 0x238c19d80050c86 0x38c46c86ed0e22 0x6f45ea88e90626 0x446a86e909f2))) (q (q (w 0x2b12002c1c10386 0x238421088e50bf2 0x1904323864911c6 0x9744008d108677) (w 0x8ec0378bf304c6 0x23a418980e30676 0x235437484f906a6 0x6fc0e081c30002)) (q (w 0x141a888d3037a 0x357c46b4005912e 0x7040df8897000a 0x182c52b8b18800b) (w 0x28b436c867f09c2 0x238432188e30d62 0x19040e181bd1a4a 0x22d439188ed05d6)))) (q (q (q (w 0x6f40e0830f0722 0x2e62400c00111aa 0x79442148d98d6e 0x190c4708a730d1a) (w 0x1b6436d86b111c6 0x141c28286f911ce 0x27da421c64111b2 0xbac46c884309d6)) (q (w 0x141c282864111ce 0x200407183129087 0x23540de81c11086 0x200639188ed0002) (w 0x23a4380835d0e39 0x190439188ed1002 0x184c34780609003 0x1c2435884210bf2))) (q (q (w 0x191c32488e311c2 0x20044698bfd11d2 0x1c8c476872111ce 0x198c63240618c82) (w 0x6f40e0830f0e82 0x2ff4030800111aa 0x10023a0c72311da 0x1bc43b8801836e)) (q (w 0x234c5f9823b058e 0x181c46b83d506a2 0x22d444b81bd037e 0x70418783850722) (w 0x23b400088d5037a 0x210e00280610e46 0xf5438687970a45 0x234c50383fa8f2f))))) (q (q (q (q (w 0x289c6458305035a 0xf543cb8107025e 0x225c29e860711ae 0xc3c1c28391116a) (w 0x6f447381c10626 0x1b7c390800111aa 0x23a4030872311da 0x1642180050e82)) (q (w 0x2902030c3050681 0x7041894741870a 0x446a8797837a 0x1c7c1a98b869087) (w 0x27de37a851692b3 0x2562503c0e31631 0xe1418749598cce 0x2ec2520c401145b))) (q (q (w 0xb4c5964a578d72 0x5c60b88bac85a7 0x177254ac4c90be1 0x1ca43744ac58b3e) (w 0x2bce0e181c109f6 0x234a58cc4910ae9 0x6d45054b4b86a2 0x23ac5c1c5831703)) (q (w 0xf0c4d34b87800a 0x4b43f285230fe2 0x181c18785dd072e 0x237c2cf884301da) (w 0x9740de81c1170e 0x2354002826904c6 0x23a444b853d0002 0xf0c52d4b9992b2)))) (q (q (q (w 0x20ec58c85df025a 0xe5c3f287ed0fe2 0x14134826304ba 0x167c4ac88e90a7a) (w 0x97600088d501da 0x1eac25a86df1521 0x181c12e830e84c7 0x6f40e0884315e6)) (q (w 0x2e6444b800111aa 0x9a63888b4884bb 0x97612e8b8711bd 0x1d5a303c30516dd) (w 0x3b41c288b50b22 0x23b43978313061e 0x6f40e0889704ba 0x446a800511d6))) (q (q (w 0x1423488dc800b 0x1fb64738b2684bb 0x1b6c3f8c4cb0d85 0x127c3f6483b8da6) (w 0xb5436986db0d76 0x1854309803b03de 0x1bcc39883b9074a 0x239c3458c371426)) (q (w 0x28b23f6c5910002 0x446a81bd0382 0x145c20c860a91bf 0x6f442180e30a06) (w 0x19fc00288dd0386 0x1fb447088df0eb6 0x3b43cb460b8b22 0x446a860b116a)))))) (q (q (q (q (q (w 0x202c219460b912e 0x18bc3158853097a 0x8e4304849919a2 0x234c4708c6511c6) (w 0x6fc335865f0ca6 0x140e181bd0012 0x26475860b0c82 0x16aa305c3b11471)) (q (w 0x161450547978ac6 0xd446b047ed8372 0xbac2008405077a 0x34942a488e091bf) (w 0x35ac27b800511ba 0x322c031806f10ee 0x70c37484f90676 0x704391825d11d2))) (q (q (w 0x234c0d688de8677 0xe4445a83850676 0x446a81bd061e 0x38c44b81c10012) (w 0x2e445f9433b9086 0x237c163863311a6 0xc3c1de83850802 0x6f447381c11972)) (q (w 0x446a825d11d2 0x29022a4c33b11da 0x239c0e0873715c2 0xf5400088d5037a) (w 0xcec476854911ae 0x2a843238b4a90ef 0x210c07688b50c56 0x1db435086b111c6)))) (q (q (q (w 0x152446b83d510ee 0x1c2c0e188e7037e 0x1446e833b11da 0x235412e88e9112e) (w 0x6b445a40058002 0x6f40e0800514f2 0x6004800111aa 0xbb2002c80b0ffd)) (q (w 0x103c41640098a06 0x6fe20785f6837b 0x2e6a0e0c50306f5 0x190c5c941c38c86) (w 0xbb632187ee84bb 0x286a19dc2ef184d 0x195469b437b8e26 0x15263378d40881f))) (q (q (w 0x2e222fbc6430fbd 0x1c243f3480b8696 0x29624880a48fcf 0x1aa2416c64517c5) (w 0x9f41b548438c8a 0x21de2cf85de86d7 0x18f244bcacf18e5 0x1f9a31cc6390dda)) (q (w 0x1244676463d88fe 0x191c32489788fcf 0x240c03b8950916b 0x23560698b3491a7) (w 0x342a46bc1cd1419 0x3ac62148dd83b6 0x543d248df8002 0x4044dd8a2e8f4b))))) (q (q (q (q (w 0x190c68d48e18b22 0x31c0438a8691c7 0xc4c18782a706c6 0xbcc53b83350472) (w 0xc3a473c0010402 0xbcc473823904fe 0x6c18948e78402 0xc9c00382f311ce)) (q (w 0x7c24c841a91cf 0x239e473823a91d3 0x7342fa82010c8a 0x23b6416867111d7) (w 0x256640c88030835 0x8ea4ddc1d30625 0x1c6250dc20300d2 0x1b6a38cc70706aa))) (q (q (w 0xcd2516c69305ce 0x20a442d4a2f8402 0x28e627a85f09053 0x290627e810b0a49) (w 0xcc252dc70d1999 0x18aa53cc36306ca 0x2a1e15582a7158e 0x25a550c1110271)) (q (w 0x25f41404ac78e5e 0x1a4c1da875a8503 0x4ec0638cc8876b 0x148a579c001027a) (w 0x19244834b278216 0x1f8442285a8966b 0x21160818b5c8b53 0xbec19a4b498a26)))) (q (q (q (w 0x9f40ec4b4b8226 0x2d760888d2883b3 0x15bc4484b878a7a 0x14e42914b8990ea) (w 0x3c00a88809723 0x17aa5ccc88d0026 0x16242f64a95952a 0xd4419f458989de)) (q (w 0x152c40e45ed87a6 0xcc402481189737 0x15429741198666 0x10fc5994bd580a2) (w 0x168c3b14b338e1e 0x26cc3b24bd98e52 0x2fce409843497c7 0x42d185a51429))) (q (q (w 0x30ae37c8516984f 0x12462ef84910bb9 0x25025a2c0011689 0x451849418002) (w 0x1dde00087769463 0x1dea005c0010015 0x43c3477b8002 0x1df6000877c8f0f)) (q (w 0x1f323c1c0010f05 0x43e747cd8002 0x1f2600087c88f9f 0x1f123c0c0010f01) (w 0x413647c58002 0x2fae0008bea84db 0x1f1a50ac0011429 0x466147c78002))))))) (q (q (q (q (q (q (w 0x316e0008cc89887 0x3082632c0011a31 0x43c74c218002 0x31ce0008c808f1f) (w 0x302a5edc00117b5 0x46a24c0b8002 0x24f6000893c9903 0x1ed2645c0011aad)) (q (w 0x2f0447b40018002 0x32ce381892a8f6b 0x32e63c187c10419 0x330e49486431255) (w 0x2c64664c7e31079 0x33363c187cc9633 0x23da668c77d10c5 0x1a22676c95d039a))) (q (q (w 0x17d468d86050932 0xa3436a4689839a 0x1ddc3c54d118532 0x1e0c3db4d1980e2) (w 0x82a0ebc1d71a67 0x2632105c7c90f7a 0x21ba69bc7010e06 0x25c400a800f0026)) (q (w 0x35163c384769a83 0x27e26abc5391521 0x22924fdc89913f6 0x176a6afc5390b06) (w 0x178c3ff88a519fe 0x10c43b887770b2e 0x2d2c416862f0d42 0x227c38588a31abe)))) (q (q (q (w 0x67c2fa86450ac6 0x13446a645e38402 0x12ac3168ae90aa6 0x2c4c1d589ff13c6) (w 0x116a255c46b115a 0x10b420086cd0d9e 0x143c301862f0bc6 0x17dc0e281cf0646)) (q (w 0x1c34457889d0402 0x17d425586f10e02 0x2a7c4fd88a90c8a 0x19fc4f188ad1626) (w 0x2dec45383ab13fe 0x18aa255c3ab0e5e 0x29da2f1c3350dca 0x14c24fdc2070782))) (q (q (w 0x357e28587130242 0x60e0c181870309 0x2ba20c3c1cd0625 0x1ec4364a5794ae) (w 0x358632d8a4d04ae 0x358e12b802d04a1 0x20e63ee88390ae5 0xc3c188802103ad)) (q (w 0x45e3bd811683af 0x206255fc34d157d 0x343a6b2c59d0b32 0xac22e4d0f8e22) (w 0x35ae21185191acf 0x35b637986fb0705 0xbcc6b7c1110665 0x2d861f88b609ae3))))) (q (q (q (q (w 0x19246b9c2eb1201 0x19e427986d09aeb 0x19f43aa46d18cee 0x19344e64d778cee) (w 0x268a6bcc67b0cee 0xf6c4cc8d7b8b3e 0xbbc4464d7d877a 0xccc0838ca89aff)) (q (w 0xaa41e9892f05e6 0x12146a083bd1afa 0x35dc4ca848908fe 0x194c3684d7787da) (w 0x35e44be4d779aee 0x192c31b4d759aea 0x19e41238d029afb 0x183c4a442478cf6))) (q (q (w 0xc0c28a80f5048e 0xc9418f86f10dfa 0x183e33d867904e6 0x252633d86791291) (w 0x18fc1de81f90661 0x19e437882f10886 0x19340f94d038cf6 0x91e13982471292)) (q (w 0x35e444682e903e5 0x44429e81370342 0xc74123870f12c6 0x2d844c882731a06) (w 0x11fc24284891a9a 0x3ec08187fd01c6 0xfb430781011196 0x91e6bb891907e2)))) (q (q (q (w 0x1c441118b430c7d 0x1ff4123892f05fe 0x19e4307810301f6 0x24641f683f10cf6) (w 0x203c21a42479aee 0x1bc45e543ed9032 0x1ff63238d728c1f 0x8f44a4c06f1afd)) (q (w 0xb1c1e9892f0402 0x11fc24284891a9a 0xbac4808247130e 0x19ec33b89cc9687) (w 0x261c3fe8b42939b 0x80411e47fd848e 0x2d0c3228d7296c3 0x1c7a123c247130e))) (q (q (w 0x2644123897d0cba 0x2732123c3f10ffa 0x1db23fec97d0cbe 0x2e1c45647018e02) (w 0x165c4b1892f0402 0x1db43b8870b0e1a 0x91c38089911202 0x2e1a380c67d0cf2)) (q (w 0x39c62d49cd8402 0x25264a489009687 0x8f25c3c2011535 0x340e100864500de) (w 0xbfc1a38c7b0681 0x35ce3b0833698f7 0xbbc5cc8d031159 0x1224242847f058e)))))) (q (q (q (q (q (w 0x35de480892f0ffa 0x2cf44e285631989 0x1bbc13b860f070a 0x15bc50589709b03) (w 0xea44e288cb0ac6 0xc744ca838507f2 0x31ec6c081f31a16 0x9dc1398d7705fe)) (q (w 0x1ff42fe861d048e 0x22b2139c7011332 0x1914163823f1292 0x9de48087fd039a) (w 0x35fa139c2731232 0xd2c6a6892f1a06 0x1ff413982771232 0x121423f82c71202))) (q (q (w 0xe62139c2eb0912 0x19e429e82a90ca6 0x19ec244848508fe 0x9cc237898684ef) (w 0x261c13b89910e03 0x1c243b6427784e6 0x35d454d82808ffb 0x41c1a38d791232)) (q (w 0x864216890114be 0x1c4431b863503f2 0x1224242847f058e 0x26642cf87011322) (w 0x258c33e82470ffa 0x261c33c867b0732 0x10b431c48cb84e6 0x34a452f81f91293)))) (q (q (q (w 0x167c465892f0222 0xe644b186d11a82 0x1c044c882770cf6 0x11fc24284891a9a) (w 0x9cc4c387fd1332 0x91e33e8679048e 0x246213bc59f16b9 0x1e1c5f9439997fe)) (q (w 0x1216391874688ff 0x91c1398653130d 0xd242168ada848f 0x1226388863f04e7) (w 0x19ee19a86e715ad 0x1b4630a8d470c25 0x1ba2380c4fd0dd1 0x44c29141bd837a))) (q (q (w 0x24662c285e89197 0x265601c80d50825 0x2b5a56dcad50661 0x34325f9c111182e) (w 0x2dd428b4c178a06 0x340e17f834096eb 0x7526bac51f066d 0xa2430241d58042)) (q (w 0x161407e4d77850a 0x35e615a8a1481fb 0xc60c0803102fd 0x28c20c0c645170d) (w 0x2d1a5c3c2f505ee 0x1dc25a3c431022a 0x1bc418e4d7f8b7a 0x336602f8cd89b03))))) (q (q (q (q (w 0x1b4a6c1c7230e91 0x361612386770cf2 0xc3a6c3c5651689 0x199c6c24d89839a) (w 0x362e2cf85d89b0b 0x19dc33c86530da5 0x1c3456c4d8d848e 0x1b4a33ec6790cfa)) (q (w 0x91c33b86790cd6 0x734088839895b3 0x1bc0d3823b0276 0x197c27b897d111a) (w 0x36144c8853f0c82 0x19e412386d30dae 0x2b6448082010cee 0x36344c3867d125e))) (q (q (w 0xe6427989708733 0x91c33b86790dae 0x3bc0738c0a8733 0x167c29789628cfb) (w 0x4ec2ef81070b2e 0x2404446806f034e 0x1b4c335845309ee 0x19dc33c86d709ae)) (q (w 0x36144c8853f048e 0xe661cc899912e2 0x7ba229cbdb0f91 0x13cc1cc488d806e) (w 0x91c33b86790dae 0xd2c63d4247915a 0x19de3c3881e8733 0x19e63048c230c05)))) (q (q (q (w 0xc3a456c0e71a89 0x1a8c3b1490185ea 0x474582492f8b42 0x70a4b1c507060e) (w 0x18224b8c2030862 0xac43e7497d8042 0x1f240ff877c930f 0x42c087878683ff)) (q (w 0x1c9c1c487489323 0x2b662b787789333 0x44402180410cf5 0x8343e287ba960b) (w 0x2c0607f8b009847 0x18aa6c2c1f9066d 0x159450a4d8d8dba 0x2b262b58ac89b1f))) (q (q (w 0x2d1a6c8c59908ed 0xad43154b478412 0x2c3d34d93855a 0x135c22e400b8232) (w 0x7342fa88e68233 0x239e02c81948f4f 0x3656034810f0271 0x14926cbc1150f0d)) (q (w 0x36664c887870862 0x2fa26cdc5470dd1 0x16942908d9d897a 0x36861f38a9e9b3f) (w 0x8ec11f82a5041d 0x3696037823e9b47 0xf1a6d3c04d0475 0xeac5e94da98fe6))))))))) (q (q (q (q (q (q (q (q (w 0x2b1e1ed8ac69b57 0x2ed6499834b1769 0x8f26d6c6250dd1 0x1faa0ecc23b03b2) (w 0x9fc3f5c39704da 0x5941d68bba9b5f 0x2eee279845a82cb 0x34543e44db18ca6)) (q (w 0x22c425588b29a2b 0x88c31d44ab9136 0x1c842e883429b67 0xf4413c4db58dd6) (w 0xd0e12383430796 0x1d6c3cf867f10b9 0xcbc00d83b68797 0x6c010823e865f))) (q (q (w 0x19d433986e8876f 0x21763298d428f3f 0x8fa6dbc72908ed 0x197c22d4db98506) (w 0xbcc0e389ac9b77 0x36fe17784009b7b 0x22726dec1cd1b79 0x1d9a67cc89b19f2)) (q (w 0x34fa6e0c72b06c6 0x34fe32586b10bf2 0x2ba26e1c3b11175 0x186a6e2c70d07aa) (w 0x24026e3c68b0cbe 0xec420049018712 0xdbe1b786e89b93 0x1b843a34dcb8662)))) (q (q (q (w 0x369e0218da69b9b 0x1494024803f0475 0xcc14b4da79b4e 0x71c1c68314852f) (w 0x44e08980d09b9f 0x35f26e8c6b10ff9 0x35f638485f90d62 0x374e38683d50edd)) (q (w 0x2422318c2010c61 0x184a6eac91f14b6 0x192c3094dd78de6 0x9400f823a9bb3) (w 0x24526edcb4b0f0e 0x35f6489891f1afa 0x10d26eec69903dd 0x17e46ec4ddf8402))) (q (q (w 0x244c48a89cf1bb3 0xf3e12383ce939f 0x294a13cc24704f1 0x91c4e94a53848e) (w 0x22fe12388be93a7 0x2a5a450c2471141 0x91c5594a97848e 0x1dfe123877e9567)) (q (w 0xe821d2c2470749 0x91c56543a1848e 0x2cfe1238b3e9597 0x2d32554c2471551) (w 0x91c5aa4b4d848e 0x202e123880a96ab 0xf7a51bc247146d 0x91c5b143df848e))))) (q (q (q (q (w 0x2eae1238baa96c7 0xe8a5d8c2471761 0x91c4d843a3848e 0x3e123800e9363) (w 0x2f0a5bfc24716fd 0x91c5944bc3848e 0xa4e12382929653 0x4a5ebc24717ad)) (q (w 0x91c00a4013848e 0x2661238098802b 0x18b23c8c2470f21 0x91c364462d848e) (w 0x2b861238ae08d93 0x2c4a09ac2470269 0x91c3194b13848e 0x2d9e1238b668c67))) (q (q (w 0x322204fc247013d 0x91c6414c89848e 0x35561238d549907 0x1e9269cc2471a71) (w 0x91c56047a5848e 0x91e1238a569583 0x245252bc2f91b95 0x264a563c91f158e)) (q (w 0x31c08b4dcb98fe 0xd2c44e4117913e 0x323e3938c8e9bc3 0x21c26f1c1b51149) (w 0x48c19f4de5801e 0x31de3c08c769bcf 0x21926eacdd51239 0x34e46f4c00f002a)))) (q (q (q (w 0x98635a82609bd7 0x3c6f6c01510a1 0x13a627484df1a72 0x3c00a801310d5) (w 0x6c40d688749a73 0x37c635c8aca9bdf 0x2eaa6f9c2f31ab9 0xff26fac2eb1716)) (q (w 0x6d44614df19be2 0x8445654df7835a 0x32c435c8b3e9bf3 0xf6c17587711bf7) (w 0x37fe34783ce9bfb 0x379600a80131bc9 0xfea700c68f0c29 0x22fa701c9d305d6))) (q (q (w 0x22fe1d5832505d6 0x2132702cb1313f1 0x3812703c00f002a 0xbac5e24e058756) (w 0x336a5e2ca091762 0x382e1d18e0987d2 0xc3a706c0871a91 0x4c6f64e0f8dc2)) (q (w 0x383c3a54ded801e 0x384635087709c1f 0x4ea705ce0b13ad 0xb8413c406580ca) (w 0x19ac12982d585aa 0x38560a682789c27 0xe940c2817f011a 0x2afe0f18abe9c2f)))))) (q (q (q (q (q (w 0xf8e1f183dd04f1 0x4f42ef80630231 0x386635089d48233 0x5a70dc6b90dad) (w 0x387600780150026 0x387e279866b0db1 0x289e08383c9144d 0x195435882e10da5)) (q (w 0x381e0098e069c43 0x8326f4c0131bd1 0x86469d4e23855a 0x389e0da89269c4b) (w 0xbac3358d3d1c3d 0x38a603b8a629a7b 0x38ae1d782eb1755 0x38b608e812310dd))) (q (q (w 0x375a717c287061d 0x375e61b86610d16 0x38c66b181f704a1 0x1002719c3bf0f91) (w 0x18ac4c24e3595c2 0x19cc33881f90432 0x48c08e89509c6f 0x38ee1448c769c73)) (q (w 0x30645654e3d856a 0x39061f18a3e9c7f 0x319a71fc2ff1c7d 0x77c5694c678cb2) (w 0x4ae028812a95a7 0x28861d48a211c05 0x2f92721c6b50c6d 0x4da5f2c2791556)))) (q (q (q (w 0x37c43b84e458222 0x16ec4a54df185d6 0x392635d86d69c8f 0x2ea2725c5c31295) (w 0x76c13c4ba980e6 0x393618f83250602 0x66216fc2df1751 0x69c4494ba98296)) (q (w 0x39463418c269c9f 0x239a729c3b11171 0xac43b248e780ba 0x1a3420f861a9cab) (w 0x392e2e58e4a9caf 0x2cfc1d686b90efd 0x15e42c38de49cb3 0x1194263844c8b0f))) (q (q (w 0x1a8431c44c788c2 0x397637686169cb7 0x214272fc0410c5d 0x31ca730c11d0246) (w 0x35c4731c335055a 0x399e27586da9ccb 0x5f2695c5bd1a55 0x67c1ff4e69829e)) (q (w 0x10bc6a24e6b877a 0x8246664e6d8862 0x396e2168e5a9cdf 0x2ba2738c0a30181) (w 0x39ce38486bf07d2 0x264273ac2d10525 0x1ac57a4e7780d6 0x390e72182789cf3))))) (q (q (q (q (w 0xf8c1a486fb060a 0x296c4ce4e7b8e22 0x2a8a73ec5970b3e 0xa143f54aa3877a) (w 0xff2740c3631cff 0xd44175869307c6 0x3a1637880e09d07 0x3a1e2e185cb1bd1)) (q (w 0x2822744c3a50ead 0x36f2504c1b51c56 0xaec1494dbd8396 0x1d6c33f89229c57) (w 0x17d40e686049d17 0x1db42688bd09d1b 0x158c1494e8f8e5e 0x3a4e0d38ab89d23))) (q (q (w 0x1b6a74ac1a71065 0x15e46f54e9789ee 0x2d442f585ef012a 0xe7c5eb4deb9c4e) (w 0xf4c0d88bc30806 0x3a6671380949787 0x3a646f585b11bd1 0x161c2f54deb96a2)) (q (w 0x3a665a889b7012a 0x373c4a04e9b836a 0xd641a989089283 0xc543a088da9d3b) (w 0x3a7e33187168e83 0xf3a750c6b30c71 0x87c73d4ea38d26 0xb4e03e82d29cf7)))) (q (q (q (w 0xff4752c69313a5 0x1acc36c4ea78eaa 0x184c6ee86169d53 0x2a7c75186d29bbb) (w 0x185a751c6330d62 0x18ea212c42503da 0x1acc3d24eab80b6 0xb945bd86d30e62)) (q (w 0x184c20f8d47075e 0x229c2fc868b0c2a 0x3ab632088990c92 0x2b8420f887f0f49) (w 0x21fe30a86130e62 0x3abe47c864912d5 0x2dec05986f310fd 0x2cd44c1487f8d16))) (q (q (w 0x1e6635f8798966b 0x23ba758c6bf0c6d 0x3a8a759c9130c92 0xf3c3cc4ea38ca6) (w 0x2e9a3cccbb1075e 0x197c43f4eb580de 0xf541f28c7a90ff 0xf961a582ff0e1a)) (q (w 0x25aa46ec8dd07c5 0x274c71a4c7b90fe 0x39d673a84009d6f 0x260a75cc1111c4d) (w 0x67c6424ebb90fe 0x3afe1a883fc9d7b 0x38c61a882111c61 0x2b82760c2a31281))))))) (q (q (q (q (q (q (w 0x10ec7504ec38166 0x38863498e209d43 0x1c2413c8ac11d61 0x3aa62708ea89d63) (w 0x1d5a762c6910db5 0x1acc553457f8afe 0x1a4c13c4ec78d62 0x1ccc022875b1d93)) (q (w 0x9e2765c7570de6 0xb6c59643e187c2 0x2cb63598ce885b7 0x1f7a674c2b90da5) (w 0xb0467447df8c8a 0x1b4414a86148583 0x1a2c37586ed16f6 0x7e472d4ce98cba))) (q (q (w 0x1ccc02282789cb7 0x192c6344ecd8de6 0x3b3e1f188a098d3 0x164e34b85930ea5) (w 0x3b463a986f30da1 0x1862769c0690275 0x1afc1344ed5852a 0x3b660e3830e9daf)) (q (w 0x395a01ac0350951 0x194c75044a98cbe 0x3a8624b8c5a9caf 0x22fa68dc6451a35) (w 0xd5c70248bf86ae 0x11638880449c0b 0x1e3a596c6531659 0x14f4550478f8506)))) (q (q (q (w 0x2d863238b609543 0x11fa4e7c73d139d 0x14ec557447f8816 0x44e17d8112955f) (w 0x2f9271fc3571c7d 0xd445e24be58742 0xfb620583ec978b 0x37d26f8c3571be1)) (q (w 0xd5c5104df586ae 0x39b62058e6c9443 0x1a22543c207150d 0x1bdc6da46898c8a) (w 0x5961ed81649b6b 0x380a513c327144d 0x19147464e03835a 0x44e27e81129d1b))) (q (q (w 0xb7a0b6c35102d9 0x6d46fa42df8356 0x28860d68a209beb 0x3962513c75d144d) (w 0x170c6a64e598762 0x1ccc7644edb8b96 0xe94764c7570eb6 0x138435d86d89dbb)) (q (w 0x3b861a9871a9dbf 0x1bdc1a44ee38e0e 0x16c47234ee58dd6 0x27ae32f89ea9c8f) (w 0xc4a0abc1570705 0x1a8441641cb8396 0xb4e27b82d29dcf 0x22d447d864311f9))))) (q (q (q (q (w 0x23e4323896c9dd3 0x241c323898c9dd7 0x2b6c72d87689ddb 0x17aa777c59f1522) (w 0x1b42778c5790b62 0x3bce2fc8c69052a 0x388654f8e2107bd 0x3bd64c186431319)) (q (w 0x3bde48986431229 0x1da2501ca0312d9 0x1bec3508349077a 0x10b4083863b0c72) (w 0x167c3888a910a46 0x3be609188549523 0x3bee45386431151 0x9e277ec6431189))) (q (q (w 0x105a1d1c3a31836 0x3bfe0098015001e 0x331a780c6f30ead 0x12442ef8c0d096a) (w 0x1d060e687409e07 0x4da782c2f70625 0x43c09b4f078216 0x377401b8c2e9e13)) (q (w 0x17e4326842114e6 0x15ec2c68e069bbb 0x3e42838a329e17 0x3c3e1ea8e8e9e1b) (w 0x2b1e2cb859f158d 0x3c460d08bc31109 0x3c4e2cb8a5b1605 0x165c2cf8a5b1165)))) (q (q (q (w 0xec40d288949e2b 0xf4c5e183ff10e6 0x16446964bc3833e 0x2d360db8b4c9a5b) (w 0x1b6278bc79913ad 0xbbc5d88f198d6a 0x3a544478f1b8132 0x14ec32985df09ae)) (q (w 0xbbc6e44e7d9cfa 0x68c44788cd07a6 0x22bc73e819f034e 0xdc28c4dc99206) (w 0x2bc62158af11cfb 0x37262378dc91261 0x3b2c5d883f91e31 0x1c442798a0b0ca6))) (q (q (w 0x391c2f543f98b06 0x160c4b989d916a2 0xb5c1494e4792e6 0xfe44b94f198802) (w 0x372623789311b92 0x3b2e38886531d95 0x3c6a6dac59f1b69 0x296c4498f1b8ca6)) (q (w 0x17842cb859f09ae 0x3c7629c8e950bba 0x3c7e44984f71e35 0x20d254fc3c9153e) (w 0xfd418886d90dc2 0x3c863298ecb070a 0x22846da83af0ead 0x22862cf83d31e42)))))) (q (q (q (q (q (w 0x135c4508f1b10f5 0x41c54f859f0bbe 0x158c29c8e95026e 0x2ec2450cdc91e3a) (w 0x194c76583af1cf6 0x177454fc1070ac6 0x146c4508f13026e 0x2ec2450cdc90a72)) (q (w 0x36d61c28dc31d82 0x3a546ca887d16c6 0x23c4484892d06be 0x14e438a88a1000e) (w 0x3c6c30048a19b92 0x87c1304e7b8e7a 0xbbc20082619762 0x3b061e9873d0c02))) (q (q (w 0xec476e82d90801 0x3c6417782609e27 0x3b041e98f1310ea 0x9860d181a7033e) (w 0xd7c43e8dc316c5 0x22840d381a304c2 0x355a130cdc90e2a 0x177c25a87ab0dbe)) (q (w 0x355e17883489143 0x355a78cc4bd08fd 0x2ec418883e3043e 0x355e3888385075e) (w 0x3c542ee85631d95 0x3c6e44d85391aae 0x21cc6dfc3d31b7d 0x3b2c2c88895034a)))) (q (q (q (w 0x3c866ab8f1d833e 0x3c8e2bd858d1a99 0x226c0838f211e35 0x3c6e130889d1b92) (w 0x27b44d38dc11af1 0x158c25a8f171166 0x227c2ee84910bbe 0x3c7429184fb1156)) (q (w 0xc4c18881c7070a 0x3c5478d8a5f1372 0x98444d8899113a 0x236a130cdc90a72) (w 0x3fc0c24d798c92 0x12ec23f4f1b8116 0x1b9c17b89b90a4a 0x3c86051819a9e3b))) (q (q (w 0x1bc6dfcdbf1109 0x41c6ab88f9027a 0x29ca792c9110a7a 0x36fa793c5f90c9a) (w 0x3b926dfc9111aae 0x10043ab8293043e 0x68446185910527 0x355c1e98f251b7e)) (q (w 0x37241308911020e 0x734793896a9b7f 0x1b478e8313038a 0x3b966ca861d0272) (w 0x67c0d88b170279 0x23e44888ee51b7e 0x2c5e6e482610a7a 0xf4c149cd570525))))) (q (q (q (q (w 0x3b962c18dbf820e 0x73451c8ddd110d 0x1bc0368f1d0626 0x160c30e8ee50272) (w 0x3b9674c853d1b2a 0x160c3ab86f51989 0x3c96021847e9e3b 0xbdc4dc85250976)) (q (w 0x3c741c283110dce 0xf4c1498c6b0032 0x4e42c18dbf0c3a 0x14f477288ef1b7e) (w 0x372458b81b50b06 0x24b40038db48527 0xffc7158404962f 0x67c75c81369b6b))) (q (q (w 0x36542c18b171b6a 0x23c4484835f124e 0x372438a853d0526 0x3774453429384c2) (w 0x3b2a58bc315039a 0x2c5c4524dbf8b06 0xa4c44c889b04c2 0x2c5c1c28dbe962f)) (q (w 0xa4c13088a5113a 0xa4e32c871884c3 0x19662bd858d1295 0x93a15dc2bb04f1) (w 0x356428a802f01ea 0x47471c86fd05d6 0x122c1e985ed0682 0x3d610c871106a2)))) (q (q (q (w 0xf8c3aa829904a1 0x343c19f86f707e6 0xfce5e2821906a2 0x17b61758e830db5) (w 0x319a07ac29301e9 0x3d4498829386ba 0x163470e40f584c2 0x2c5e2c887198af6)) (q (w 0x1a8431c89af04e5 0x1b7c4d38763077a 0x9ce388859f1522 0x15424d7c5831415) (w 0x2a462d184fb0e52 0x319e1c3838d0f99 0x343e18a81d11279 0x4dc0838d5707e5))) (q (q (w 0x28221f9cbc5033e 0x9cc48f4a0986a2 0x86429e83f31222 0x98432d8e211412) (w 0x163474343f381ea 0xf243848f1717a2 0x7c3044a09926a 0x355e2e78dea97a3)) (q (w 0x356629e8137033e 0x173c6ac8eb91aad 0x34b47528f129aaf 0x67c0d188bb0b22) (w 0x306a6accd57124e 0x296435a82791762 0x135c2b182eb0db2 0x167c6ac85df0bba)))))))) (q (q (q (q (q (q (q (w 0x19546ab89271412 0x98407a853d07e6 0x51e3d6814681eb 0xfce10c865504e5) (w 0x2292504c2f50621 0xf8a60dc53907f2 0xc1c26b834114b2 0xbac5e18d6110ee)) (q (w 0x1c4432d83f9114a 0x388445983510432 0x98407a889d1836 0x21dc6a588ae90ef) (w 0x3d613080f5113a 0x2f8c350894917e5 0x4446c2853d0222 0x21de27e8cb884c3))) (q (q (w 0x1eec27e879f0f89 0xa141b1820d1972 0x299c156801d160a 0x28346b883351542) (w 0x444193800705e6 0x396c4f6479f8a7a 0x2f0e5578d291293 0x67c74c8911158e)) (q (w 0x14f4088861d026e 0x141c69881049837 0x160c65185190dea 0x3e44384d4b8842) (w 0x1e7c32d8c1a9aaf 0x356630e80f5045a 0x16346f283db1d1d 0x247c3848f170af6)))) (q (q (q (w 0x8b43cf8d591ac3 0x1e7a6acc0f50c3a 0x4441798a0d0e7e 0x1cfc3298c1a8e7f) (w 0x2ca260dc61d1542 0x21ec60d891f0f32 0x67c39f88ef00de 0x35641af8aa1026e)) (q (w 0xc9c30e87150a7a 0x2bda39fc0f50222 0x3e44a8479981f2 0x148c1e0887695ef) (w 0xc9c0038d531a52 0x4445e148778222 0xa4c7234b298b3e 0x39d260dc5cf1787))) (q (q (w 0x254416fc2df13a6 0xec42c88f1b0f32 0x68c0d388cd111e 0x25cc0888137033e) (w 0x3d439f82931836 0xa4c29d8bc28527 0xe7c57042938e7e 0x27646da84031787)) (q (w 0x160c2e78d71077a 0x223c64188cc9837 0x14ec09b8e930346 0x240c1af8c1b12e6) (w 0xa4c39f8111064e 0x246a149c46f01ea 0xa4e39f829308de 0x235c39fcf27114d))))) (q (q (q (q (w 0x2d446a64c1b9132 0x173c6f180951de2 0x1a746a64b518526 0x18d431b843b1582) (w 0x1ccc39887630d42 0x1d6c78086eb0e42 0x39c234ec65b0eae 0x135c43982e900fa)) (q (w 0x22546a6819f034a 0x15ec2c685dd0bb2 0x14e434e85630b22 0x1a76452859f115e) (w 0xe1450681c51836 0xa4c44d8b5114ce 0x3a3c79140f581ea 0x2d4638483db1e2e))) (q (q (w 0x3d614980f51166 0xa4e2cf89a71ddd 0x45419a804d14bd 0x3d623780f49837) (w 0x144a641c5911d11 0x20d42444d598df2 0x174437986f70e42 0x6bc50544898e42)) (q (w 0x165c4f041af8b06 0x4c00a84108ba3 0x3b72215c42b084e 0x12f47924835843e) (w 0x3bc0978a5f13da 0x36162cf853b01ce 0x12f409d806908fd 0x2f126dfc52713da)))) (q (q (q (w 0x1bd45194dc99bee 0x37761d885910eae 0x16446f5c1b91b69 0x22ec4938dc306be) (w 0x370c2c881709c43 0x37266e488bb124e 0x3b46ee83f91185 0x372471080f501c6)) (q (w 0x372607a80ed01c6 0x3b2c139821f1761 0x69c7604e218ca6 0x38842b185dd033e) (w 0x377429e859f1176 0x3d407680e31b92 0x37766ee88cc9b93 0x3d407680e31b92))) (q (q (w 0x388627c8a329b93 0x331a715c10f1da5 0x148c4f684bd09f6 0x167c29e8a5f1d26) (w 0xfe41f989109cb7 0x177454f8dbe9ceb 0x23bc07280eb0346 0x2a7e30e8ac71cea)) (q (w 0x16443ab88350911 0x2b1c54f88b90762 0x242429e83f91222 0x3d430e8dc91236) (w 0x1cc428283b287f3 0x194c13044898b22 0x291451988c2906b 0x2abc293819f0b2e)))))) (q (q (q (q (q (w 0x10402684f90276 0x1c1168cb91be6 0x44419a853d064e 0x29166b883c105e6) (w 0x60e681c70001 0xec418788c9116e 0xbcc1938007070a 0x37261d88dea953f)) (q (w 0x37ae1fd82d71c2d 0xffc6fb86531651 0xef41e083bf153e 0x14f4522835f1ae2) (w 0xfe419380e30c3a 0x3d407380ef01da 0x3d407180ed1bba 0x21dc0268526948b))) (q (q (w 0x5c243bc1111a52 0x21da0b8c5830762 0x8b429e861d0ba2 0x3ac45c45d18b06) (w 0x2ca448881710ba2 0x5c629e80e30caa 0x6c41d885911bd5 0x3ac0d18dbe8ba3)) (q (w 0xef427e85d11172 0x3a4c6a9852310f6 0x2a7e08880e3158e 0xebc1cf8ae11755) (w 0x24442c181b51b6a 0x5c41af88ef153e 0xc9c522891b0a7a 0x11bc07a861d07f2)))) (q (q (q (w 0x1c179800082e3 0x39cc6414001864e 0x16bc70e43f98e5e 0x270467a83c50d22) (w 0x2344461872f0e12 0x6bc1fc8976878b 0x5c407a80ed078a 0x14942ce8f24835f)) (q (w 0xab465c43c58a46 0x6b478943f99be6 0x368446885910792 0xc9c07a80ed02e2) (w 0x291625a8c649383 0x224a54fce211be5 0x8b4749835f0ba2 0xef41568a9f1972))) (q (q (w 0x4441798d71066a 0x38c30e88d1126a 0x39c07780ed02e2 0x270400381af01ea) (w 0x23d44b941af9d46 0x6bc29e853b133a 0x11bc07a817101c6 0x17462c68de4835f)) (q (w 0x5c60d781711ac1 0x148a2e8c57b0ba1 0x27062d188f589f6 0x2ee437786f916f9) (w 0x38c48686530a26 0x5c4452858301ea 0x1ddc3ce80f2921b 0x73439f40f3913e))))) (q (q (q (q (w 0x13f4465473f838a 0x16347548d4c8f3b 0x8e476582c70af6 0x1cfc3298ead1762) (w 0x7e410f889b1132 0x22bc1f9865304e6 0x115470948cb82e2 0x1ad40e286d90c72)) (q (w 0xe7c5d8830f1582 0xbac34e8385075e 0x3a442ee469d8ca6 0xffc1fe819f05b2) (w 0xd7c39f830f070a 0xa4c1de869d1132 0x232c44e82f30ca6 0x22cc48685cf0b3e))) (q (q (w 0x3532149c1711136 0x1be4282841d165a 0x22945d68c2f0dde 0x38c45782930a72) (w 0x148a07ac17101ea 0x45e079811709fa 0xa4e1e081fb14ed 0x285207ac46f01e9)) (q (w 0x5c45a8469d8ada 0x27405d417181ea 0x127c26580128e7f 0x45608a8c48893f) (w 0x3622465c3851271 0x25ac33f81cd163a 0x2f1a486cc370ea6 0x2a7e3a0893901c6)))) (q (q (q (w 0xc52560c0e30a31 0x281e0e68939140e 0x3ada117c7cf045d 0x1d5c3ad87330d26) (w 0x3a40788782958f 0x2d463458c68963b 0x362258ecb1d18cd 0xf543644b7d85e6)) (q (w 0x206040828a8d93 0x3492145c70d1e1d 0x1a2c210865f181e 0x303e07889ba9773) (w 0x30be18a82f718b5 0x12644ff8385061e 0x7342fb89710cfe 0x14142884c4991c6))) (q (q (w 0x3b47224c838af6 0x17dc18681369ac3 0x2dec4ff88c50cfe 0x335a6d0c72f070a) (w 0x19ac1294db58222 0x4ec1878063038a 0xbac19a81f91b42 0x36861798111190e)) (q (w 0x2ec44eec0a113b9 0x67c0d3840110ea 0xbac19a81f91b42 0x4441ed8c8705e6) (w 0x36fe1798a2e9b43 0x231c6df8da1116d 0x368664381111b6a 0x2ec46a6857b13ad))))))) (q (q (q (q (q (w 0x1dc26eec6b90d6e 0xf6c6d08ddd1db6 0x285c3b84da197e2 0x381c78585c313ae) (w 0x285e1ed858b17e2 0x275c5bd857b0501 0x1b5a6eecbf10e5e 0x7342fb4deb89c2)) (q (w 0x38243868e869be7 0x384e1ed8bb1048e 0x5420a81050949 0x275c2bd8013001e) (w 0x162c6438bf11c26 0x12966d0830b07b6 0x192c7794da19d46 0x6b45634e138d16))) (q (q (w 0x1bf41a04e178b22 0x2aec51f4e1d8dde 0x358449a83511577 0x23444e980ed0346) (w 0x38861d883af1762 0x358449a83c91d7d 0x388470b88d10346 0x2502710c2eb1166)) (q (w 0x3b409b80ed021e 0xf243cd88929ce7 0x68c0768d611d2a 0x3a0e0d18e449ceb) (w 0x39ca743c1111b7d 0x2ec446882a30346 0x255c4cb83850762 0x13e43718b749ce7)))) (q (q (q (w 0xbac1ab83fc96eb 0x3a3e1de8d509d13 0x379413c85c31c11 0x162c1d583af073e) (w 0x165c2ed4e9187b6 0x1a84404877119fe 0x180c5a3882d1bb6 0x1c10085f7039e)) (q (w 0x176e2fa8643064e 0x285c2ed83e510c9 0x5400781a51c0a 0x2e640098d391bca) (w 0x158c2bd87190cfe 0x275c4ff833b1bba 0x2fc4751858b1d22 0x3a4a2edc3db190e))) (q (q (w 0x224c45986038222 0xeac744879b120e 0x76c18e4b99923e 0x27342554cff86ae) (w 0x8040e18d750e7a 0x1e4437b8cff120e 0xef44e983cd07ae 0x3aec48f83ab1732)) (q (w 0x33fa1e6c91f0756 0x3a2475389d30dee 0x1bde1d582eb06ae 0x22cc0888e931e3d) (w 0x1bdc1e6898d120e 0x7ca1e6c5db123e 0x2f45e58b2b1d86 0x1bdc1a58d0b05fe))))) (q (q (q (q (w 0xf3c12347918756 0x41428b4247875e 0x540078013082a 0x61a595c6970856) (w 0x1c1c6594b9981da 0x32ce1528c428e0f 0x10aa698c5911a61 0x35d661b8dd70e62)) (q (w 0x23e44b58df312d9 0x282a6ebc91112e6 0x36544a04a0b87ee 0x2a7c37a890c9b2b) (w 0x248e20c8922921b 0x1d6c37a867f0a2e 0x38c48683850eae 0x3b4452490d8e82))) (q (q (w 0x2bcc4524a9f862a 0x5043bb815d003e 0x126465b88531522 0x375c471868912e2) (w 0x2a7c1c6893b12da 0x25cc47c896b039a 0x45458e41419222 0x1a261798293141a)) (q (w 0x365254fc6bb1bd5 0x2ec446282a301da 0x24fc4bd83850762 0x365607688c4996f) (w 0x1442505c5831415 0x197c7684dd78dea 0x35026edc3af0d16 0x376c2bd858d153e)))) (q (q (q (w 0x1a2c1cf8bb115c2 0x145a54fc5fd18f6 0x3922446c619111a 0x376e1cf8bb115c2) (w 0x2292040c2cb0101 0x1adc3b88597139a 0xf944b68d41124e 0x278c5898ea30af6)) (q (w 0xb2e4b98bf111f2 0x342c1a58bcb03e5 0x1e6a1f2c3ab05fe 0x278e0d0888513a6) (w 0x2c4e2fe83ab18f5 0x2b9263dc5cb1c11 0x2f1c1e54ddd833e 0xf2e51186f50756))) (q (q (w 0x249a5e3cbb11d91 0xb14108831105e6 0x350435d89d30152 0x230c1c2869101da) (w 0x141469887570ea6 0x9bc17585130dea 0x37ae4528911178e 0x67c0d082d31109)) (w 0x14f45e38111026e 0xf8c7888aba9be7 0x9bc6f9892706a2 0x55dc53d178e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614035657403322253988199937570127876),(2,2679109),(3,1491011),(4,15369691157),(5,1744450652739608897723787269685252),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,9261292448533922095272),(20,515044718053547161499015979150),(24,8117414157133615939717),(26,108313439338637),(34,1044962122311065775),(48,9076653871010986516646),(50,3246771085906328821767),(64,32643210941568358499459089),(66,127558718456006),(67,468430992672219143),(74,15101190304),(75,1148555359436914878),(76,139103791710353),(77,74961075454361527884324984),(79,981902929958592644),(82,563017030409265229),(85,113260906021007),(86,140202833739921),(87,468430992873758767),(88,9408947493957323702462),(89,139103590383803),(94,103366375415984),(100,9298167939327006572692),(103,74357461157846294518423702),(110,15369691343),(111,1108007568553951367),(121,1033125766064871882756),(122,1144053409076641879),(126,123709488013469),(137,391843405895991315),(138,391843407506776071),(139,1906764406486300197871554163425284),(140,490283496501263442734898946068),(141,58830852235332),(149,963870385950048393),(154,140200082055328),(159,129757943038121),(160,185596643530355236215570126735058958053178346226434077),(163,1769964135472398363),(168,8080475631340185878675),(171,9224358429639392583858),(172,562980193548083225),(177,69826370846779),(178,140204243140765),(179,562979093835128857),(181,140204243083414),(182,140200014848160),(183,7637744768020833730696),(184,139103724535895),(185,66526292500535),(192,3800484172986658979881),(193,8228238752157111845004),(195,454892702778335252),(199,139103322169477),(206,1062977069301235887),(215,9335092931772841107481),(217,1071984268623028369),(222,14647264289761727758386),(223,216060880781411),(224,136904097587350),(225,544992186539229222),(229,238718270792957957),(234,10773132750418941878293),(235,2028404386586195586886435954900998),(236,722988418703555085364703068164),(255,17613609726801645310645872814238875652),(261,262460819745340580137078677510),(262,10847144907794660253702),(263,10847144912193109417990),(279,33551602663459632861003820),(282,8117513196734609825814),(291,140204713099453),(302,544996034964398118),(304,574473998380517170498087870489),(305,38386973837479377350811680),(307,37782953708079925550268453),(308,8781695141208258961583),(310,1806001728584532012),(312,8412562077158187901096),(313,574474000446755190729370959959),(315,38386973837479375605645337),(316,12483674284),(320,1026940575633997924),(325,140204712779959),(329,571987392802971689),(331,98967322140813),(336,76471494859125663271723153),(340,981902380337037398),(343,30239925592079),(345,14765629588),(349,105015844151468),(352,129757942767783),(357,631425893744228531887399501911),(361,96218610139281),(362,12483698857),(365,936844940499099784),(367,626464157735218191726850220167),(374,544992186538844167),(382,846777347407741103),(395,262470492332655769768214151186),(405,1004416529646256264),(406,3246874677494522519559),(407,31434395847454166983286789),(413,17114300561),(414,140203236565207),(415,855785096552431766),(417,9076626847213796294806),(419,1107989974220185750),(436,441397847553171511),(437,563007134804353069),(438,990910128676315293),(439,441397847687389234),(443,1108003719927685270),(445,7932928714643804070023),(447,8523364110746998505560),(448,2089209),(458,101167217836179),(460,74357424264358147300638888),(464,103915996954781),(465,1139531664151920812),(466,139100905914525),(473,9224371956933029675165),(474,139102986346669),(475,468400752277233669),(477,1135011022027219100),(482,2069045966539669881313882647109636),(484,12818825270),(485,9335043392730789904485),(486,626435745506269243303877074996),(487,17114325164),(495,140200551833772),(496,140200551760044),(497,12819292332),(498,9335079422629535645864),(502,32040297760945562395926534),(505,69822218352253975059431511),(508,1137457798975235725733048091280235451706916868),(515,80273342496835),(519,1040432680737775752),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(525,178125984538628),(530,1044961022799421573),(533,125908712800453),(537,1468220762757849094),(538,1468229558850871302),(539,118211594346631),(547,999917328668999815),(550,1035945575865442438),(553,2150098843603716468584700197396484),(564,2040023),(565,140204712566957),(567,2040039),(570,140204511772894),(571,15053020595190753755202),(573,112709740839044),(575,3763487110841554223108),(576,113809252466820),(578,69827377856604),(579,120406322233476),(580,139103120875677),(581,12282306695),(583,114362968227976),(584,436900846807654432),(586,27808282570471177405546516),(590,1148554258850832504),(591,1076480171736342663),(593,7563957791726800871560),(594,631425893079681828287379333173),(596,15369609380),(597,69277554475032),(609,314470018906910242585411444806),(610,14765711556),(611,8560325195776425787526),(628,1135030815786934396),(640,140202632208565),(660,15101255815),(663,122060220711062),(666,932341890627543180),(676,15053034108739421585474),(678,269902968788186869195566759980),(679,9150553446643296927864),(686,127557241962632),(687,14698111124),(703,1139548159376588957),(707,9335065932723052249140),(708,1013431975707672733),(709,17114456254),(713,1139548160047816861),(724,311992929976338370547801489474),(725,15369732311),(742,628941247698974383220416757902),(744,1139532215585505332),(747,3837377657284981891077),(749,77078355597922794052706356),(753,4058752127205888016406),(754,15369142419),(758,9335097450772410327209),(763,544994935452770340),(765,15436906723),(767,247725470584791078),(768,995374690807808016),(769,29319698144455137270374417),(771,9224227824150620070045),(773,16980222109),(775,1112492474403037317),(790,140204243140780),(792,4058752127206894788649),(793,17114652849),(796,1071984270166769830),(798,17114652877),(807,1040457421293019305),(808,17114800359),(811,136904097587335),(812,1139547059999326328),(822,16711614633),(827,27204004155144888637243396),(828,722988418740655753939327975428),(829,26599578080272880341557270),(830,144296838723706290810587421937615168020501),(835,1639370194458083372),(836,21103644583925042921843188816297623581),(845,8449626711987856973988),(846,17614238568165740544017971682778382365),(847,1135037413527748780),(852,468430992873914404),(853,12282405021),(854,1648378493358686254),(855,1648386740299874350),(865,1144045712428351662),(866,8818593109312047186060),(868,1148557009710678199),(872,71335183677961894102401192),(891,16980025513),(896,549493036447842323),(899,136905774383158),(908,1139532215585308700),(918,14499708363666732302394),(925,1144052860663316666),(927,7674566190327542120583),(928,76472675126447617643716628),(929,14430101639),(934,4612235513113438691357),(940,74357129229057803246780548),(943,15369732244),(952,140203706269886),(953,125355601207437),(955,1751936540138848260),(956,3579091739248066535449),(957,1769950938648330244),(958,1787965337157812228),(959,9298230997419579277484),(960,1751958533056086060),(961,1823994134176776196),(962,572024229395554366),(963,1842008532686258180),(964,7748447747163028619411),(967,4575283464424686755886),(968,16980041909),(970,3285261),(971,15369691229),(972,990895282853224595),(973,12752224401),(974,423386749323370515),(975,299612320325443395514253123604),(976,118210788319255),(977,968378385771700374),(978,981897982156251301),(979,262474724200294771623815618598),(980,139104060145843),(981,4686022487208985485344),(982,3219739),(984,3350817),(986,1121523861839069224),(988,3186983),(990,3252519),(991,3285287),(993,3350823),(994,1769972931565568044),(995,262462330902642123870004674578),(996,1783483730447679532),(997,14429167637),(998,1819512527466643500),(999,1842030525603495980),(1002,463926292258414633),(1003,3285297),(1005,8523702366),(1006,14352044320389790793794),(1007,486445391383175204),(1008,14499618272979467206722),(1009,14794766178158820032578),(1011,563007134804615245),(1012,1148544913002389673),(1013,37480611392548597035008028),(1014,1843357),(1015,468430992873545735),(1016,1144045712428376238),(1021,3350847),(1022,1148555359906750654),(1024,855787295105851537),(1025,3252549),(1026,9297974246605583335548),(1027,3318085),(1029,12282405024),(1031,3252551),(1032,3318087),(1034,14942340130748496445506),(1035,1824007332880343058),(1036,14610298737421724516418),(1037,1787978535861379090),(1038,1801489334743490578),(1039,1837518131762454546),(1043,3285329),(1044,2990417),(1045,14094540948),(1046,495452590638030889),(1047,122408425186410819356295234),(1048,15503966423),(1049,3246811622151467204625),(1050,69820152100722944894230553),(1051,3219821),(1052,262472305979671133941301526556),(1053,9372008966515296960686),(1055,3318111),(1057,463926291520102436),(1058,109413554888838),(1060,118209782136927),(1061,80273342496875),(1062,756685010740740136),(1063,1026900988382969956),(1064,1134987379439861884),(1066,1143994578694602878),(1067,1044943978355630216),(1068,58830852235300),(1070,140203236311206),(1071,963850593599782998),(1074,819735405523927094),(1077,1035908187637710950),(1078,80273342496792),(1079,1008886589873487968),(1080,810728206269186100),(1083,2576118587844780141161545656901636),(1087,16980418748),(1088,657604719426961424),(1093,127008492937426),(1094,4787215711312213245700121644335272),(1099,8117396154281387950228),(1104,314473343563621669405888995360),(1110,17614096554156082120614521895129235460),(1114,1035953266741813289),(1119,1148557005348479124),(1125,6973337689753358082089),(1129,9150242661430939549736),(1130,1108003719121903763),(1131,454893802491289620),(1132,140203303493808),(1133,3984965149811403989012),(1134,1139515721367593129),(1135,14942159953224739758086),(1136,16980025501),(1137,4464575992129231691817),(1138,125908847050900),(1139,999908529421893767),(1140,178128199131145),(1141,3911173669917072728105),(1142,463926290647785513),(1146,423388398658183190),(1152,68723436593188),(1158,626465367841336660657969733673),(1164,1013431975908999325),(1168,17114521807),(1169,7268503610982702424105),(1175,572024229798355023),(1180,3837377668281373466665),(1182,2150098844208105591415719610859524),(1184,2150098844208105591414070947512326),(1186,15369773192),(1187,14765162643),(1188,4706090994732200541057700115832854),(1189,1117012568181407864),(1190,8560329705973257527462),(1192,1116972980930379896),(1194,15101214925),(1196,32039854985043497856811012),(1201,12282208403),(1208,4464575992130506661895),(1214,3837377684774584492037),(1219,15089936610131060293671),(1224,15089828501747556081668),(1226,896324638145159302),(1228,68726724976693),(1232,3800466176732373336143),(1233,69827377741886),(1234,1108007568822427798),(1235,69825297276990),(1236,1148536116574019782),(1237,4612122919274195558432),(1238,1416241616446957777358985134688689933623803908),(1239,16980385952),(1240,9408668240540568223894),(1241,67624126308374),(1242,127008023117960),(1243,1013432525396541492),(1244,423386749323337750),(1245,454892702778163205),(1246,123708347064456),(1247,34088551882774),(1248,572007186361409558),(1249,1148539965200285846),(1250,69827377725500),(1251,123709488226454),(1252,14094073989),(1253,14094344325),(1254,36573806496007914122453017),(1255,9334935305786890158132),(1256,138549270642784),(1257,1564844),(1258,495453140528439366),(1259,140204712886460),(1260,136350247354464),(1261,2039992),(1262,9408695258289840373905),(1263,12950091770787864870978),(1264,15101313244),(1265,67706782648862863255642137),(1266,136354073288824),(1267,7932847631706153353351),(1268,100617462030469),(1269,139103590695108),(1270,4685968442364189663254),(1271,1062975421309026473),(1272,101708449775640),(1273,7932955736791659724950),(1274,127008023134358),(1275,138003474841748),(1276,104466222612649),(1277,572013781216305199),(1278,563000534513369133),(1279,140204713017532),(1280,122060220317831),(1281,8486529217774857560160),(1282,1112492474403037332),(1283,8117035822322813411369),(1284,32989308690452),(1285,139103321956537),(1286,30240126828564),(1287,136905774579798),(1288,136904768422071),(1289,139103590645948),(1290,262470492037476332793191841836),(1291,140204712460328),(1292,16711868600),(1293,3837386660635610390535),(1294,103366442524819),(1295,118210855846020),(1296,99517144998036),(1297,139104999932085),(1298,14765711508),(1299,1148519072331612183),(1300,101167352062087),(1301,671084725137514504),(1302,1139538263033618577),(1303,463901001544704022),(1304,2150190453584585897409895756611588),(1305,139102315061396),(1306,127557107761288),(1307,105015844151461),(1308,123709823385745),(1309,135254360342663),(1310,13758603411),(1311,7010591510958125162646),(1312,396364600662237203),(1313,1044962121103302852),(1314,1382790497486574181116957251121854086912196612),(1315,69825498669118),(1316,74356870898065282923020438),(1317,9335052421375286984858),(1318,1040432680804884615),(1319,1144045712428294318),(1320,1071984268623323333),(1321,1013424278723928224),(1322,9224371956933029240979),(1323,441397847418920998),(1324,1139538263033618601),(1325,140204712902839),(1326,7932928714643804045462),(1327,4464548966684451979286),(1328,1044936279962468488),(1329,101166412513416),(1330,563017030140600349),(1331,32989040254996),(1332,454896551270359060),(1333,9076816019291618558130),(1334,13758603412),(1335,127556502822921),(1336,121508719468666),(1337,127558718603428),(1338,15570935944),(1339,34088551882790),(1340,33539064520742),(1341,68725651243059),(1342,105007051849766),(1343,13540387581146570522690),(1344,274854729019115366590001463342),(1345,1148557009711120606),(1346,119688342092277903713206338),(1347,468430989786751023),(1348,130300517498940),(1349,32989040255012),(1350,100067436838928),(1351,1031424932129874068),(1352,572007736318550042),(1353,139102919516317),(1354,123709823770784),(1355,9076626847213997441172),(1356,9224412492627606724791),(1357,3837377660034230853670),(1358,828761849185247365),(1359,9335083948769084244064),(1360,4464503909243540373512),(1361,96767761178685),(1362,8781695134059420057773),(1363,1144034165945630846),(1364,9298230997419579539660),(1365,140204578291884),(1366,3468384250458058186777),(1367,4685909891719534927897),(1368,1076417492459208774),(1369,12349472925),(1370,139649856028688),(1371,103912238432348),(1372,3246811622151467221009),(1373,42041379171193881320748360736541188116),(1374,563017029805252677),(1375,1031427681043259561),(1376,14765555733),(1377,77078319289972425367978132),(1378,4685909894469522219040),(1379,139102986404000),(1380,4612122915974922108945),(1381,12685058222),(1382,1148538865957093533),(1383,828761849185280148),(1384,4612122919274195189789),(1385,9335097462319832473769),(1386,69825297104947),(1387,3247018815225137127449),(1388,4612122919274195165209),(1389,572008833883758630),(1390,127008962699430),(1391,7895855029175781105673),(1392,1523889),(1393,855787295642878097),(1394,671084725137514518),(1395,680125463255056409),(1396,1148557009711120574),(1397,1121513967375269942),(1398,30240126844950),(1399,3247018808627060588566),(1400,1044961022799741061),(1401,26599172247387013847777286),(1402,3246865665346995552261),(1403,9150292207624044707960),(1404,62870636653085369849487502),(1405,563000534983155732),(1406,572025878662783005),(1407,9076653869361651695667),(1408,125908846616709),(1409,9371909852130196578344),(1410,3247018800378709876743),(1411,3247018808627060588569),(1412,1040432681274720431),(1413,8117553784115428565140),(1414,999887088206897294),(1415,135254830145686),(1416,1108009767241474203),(1417,1139536614839984224),(1418,553994437119369286),(1419,139103053660188),(1420,2515281262251981717995589676318748),(1421,14430011540),(1422,262463237855265752723526688774),(1423,123709958095055),(1424,130857454641328),(1425,74357129206533206764601396),(1426,33249297426088779860983830),(1427,3468384250458863247379),(1428,574473998380409084658464514073),(1429,626469297182814283415147675804),(1430,135255434215631),(1431,123708347285640),(1432,9076811512392852299974),(1433,127008694296791),(1434,9371972902526926135401),(1435,118210789040275),(1436,70124486754715918436475046),(1437,1148555359034204343),(1438,103915996954748),(1439,12685000861),(1440,99515802632220),(1441,2804215876716876439558),(1442,314470321470415540720478142508),(1443,3837386686477556441095),(1444,990907380098572422),(1445,47832447107091),(1446,828762948562559121),(1447,123709823754400),(1448,139103724937380),(1449,139104999669869),(1450,12617973920),(1451,1035950524204638342),(1452,123709488234656),(1453,140201759989950),(1454,3468384250457051414553),(1455,13154549853),(1456,4464575966839121977352),(1457,12617973905),(1458,8781505959783715618961),(1459,139100570443936),(1460,15369691284),(1461,896273507364388902),(1462,3579091737048506376209),(1463,9224227824150620029085),(1464,1148519072331612326),(1465,8301971677009279041672),(1466,8117233982358436864036),(1467,9076843046387409870919),(1468,8117414171977224265876),(1469,139105000005820),(1470,454896551404675113),(1471,9335079423179291426976),(1472,1843420),(1473,2072801),(1474,127008761372838),(1475,2150190453584401461496005454520324),(1476,9297861653862831333392),(1477,101167217877152),(1478,14429888645),(1479,125906632220841),(1480,4464548966684452077590),(1481,495453140528439334),(1482,8523251547150365376687),(1483,8523251547150365401238),(1484,3726481021160122458137),(1485,1801492083522560018),(1486,140200014946454),(1487,1071978770998018193),(1488,135254360342735),(1489,108313439436965),(1490,609136625549358428175966994566),(1491,3246757575107312492552),(1492,8191210140627708829838),(1493,123707407597740),(1494,139103322128532),(1495,127558718603469),(1496,16980091054),(1497,1148553160883159219),(1498,9297974255951700525110),(1499,69827377872958),(1500,16980418708),(1501,127558449938628),(1502,135254628819094),(1503,1130533264211607716),(1504,16712007895),(1505,16980091057),(1506,139100503220384),(1507,16980345006),(1508,127557309087877),(1509,846777897163571333),(1510,4612172464368527310884),(1511,115461875736723),(1512,3837377684772436910085),(1513,76472970796818191319736488),(1514,122060220211335),(1515,12483698833),(1516,69826371084375),(1517,14647012062339038109700),(1518,2040054),(1519,1130538760830238870),(1520,3246771088105553330181),(1521,572017629976780822),(1522,1148517422460141725),(1523,122060220588167),(1524,69827377872990),(1525,25994340335139282386731012),(1526,140200484135007),(1527,66498484090639526938181777),(1528,17114833101),(1529,3247018808627530489881),(1530,968371786755506323),(1531,118209647976595),(1532,936844940499099788),(1533,125355130912784),(1534,17114800360),(1535,8412530502476195242009),(1536,31435871780665638412476448),(1537,1468220762757849127),(1538,14429905077),(1539,34088551653395),(1540,463901001544548359),(1541,144296838723706290810476723457673614475268),(1542,4685909893919765954589),(1543,454892702778236933),(1544,468430992672694351),(1545,103366375415972),(1546,77078171589914098054824056),(1547,139103322169540),(1548,9076626847213796319401),(1549,36573585135079029607907335),(1550,140202431144134),(1551,140204712902871),(1552,19949194611137382822494212),(1553,262474118076930293647676858374),(1554,103366375415956),(1555,2576128491667288936085707345477676),(1556,120960373399709),(1557,124809335308436),(1558,572025879535558743),(1559,22972136493605244360753158),(1560,3837386691973973729321),(1561,3837386693623241170985),(1562,70126147164355531113824388),(1563,139105000005852),(1564,140202162667727),(1565,16980304077),(1566,120960373399685),(1567,1117015317564457080),(1568,1139547059596484728),(1569,3910970979345934680080),(1570,69822679752751),(1571,140203236507838),(1572,631425889058210557624360280105),(1573,1044961021591658672),(1574,7674638256169058181253),(1575,1044961022799061125),(1576,1067410293204492356),(1577,936845490254913671),(1578,140200350449824),(1579,846777347407741088),(1580,136905708314808),(1581,342311506240749574),(1582,68915560935102388437680260),(1583,120960977502356),(1584,846773497707348022),(1585,1044961022799421613),(1586,168797668150216573936684183442075429158916),(1587,14905446626656480772125),(1588,129757876101284),(1589,824251100920053800),(1590,135254360244374),(1591,76774722469722402436710526),(1592,14899929223),(1593,4649056922774018572332),(1594,16912310332),(1595,32038784983802034472189980),(1596,815243901531111464),(1597,17114456239),(1598,3813528808743168235908076846284936),(1599,8389484636),(1600,2576128490155799620174094440783916),(1601,16980336836),(1602,103365905481791),(1603,17114833053),(1604,855787295777161361),(1605,170161456337575601869779096912309474443270),(1606,6571768138067424754081498210271257),(1607,563003834994483255),(1608,631425591438986674478075052180),(1609,53198824209243672341971077),(1610,68725651243067),(1611,68725651234845),(1612,9408965508355497582782),(1613,76773541869103828330864680),(1614,1117010915222388856),(1615,69827176046639),(1616,468429892825489444),(1617,15369732306),(1618,1035925232349929606),(1619,139104060448956),(1620,15503909014),(1621,129756332163183),(1622,4612122917624928198688),(1623,15101313184),(1624,140200350449821),(1625,3910970979345800421392),(1626,2039989),(1627,5132014187507221472634578512715801),(1628,252559716987521837668862312452),(1629,70126147096801536703266948),(1630,127558449922184),(1631,15101173908),(1632,9224480049372071608498),(1633,8486529194685113376822),(1634,14765670533),(1635,32039854998555396720312336),(1636,12876304794493026664514),(1637,3579082729849251667993),(1638,262463237744553761983627837444),(1639,7932955736241568268438),(1640,1652857348336697348),(1641,14899929271),(1642,3246865665347264126998),(1643,3579064696205866115094),(1644,1108003719927357575),(1645,140202632265903),(1646,139104060408019),(1647,562980193548083220),(1648,14765236357),(1649,1648386740299874343),(1650,123709958095053),(1651,9298127387684947132540),(1652,9335174033409303806120),(1653,30239858483222),(1654,8412679160296561352741),(1655,1148545463832297679),(1656,752158319288533062),(1657,224305472905220),(1658,140204511650014),(1659,103915996545052),(1660,1139492073209495576),(1661,572010484896292931),(1662,549493036112338997),(1663,846776247694762153),(1664,67074706038837),(1665,9076653869361651949734),(1666,140202833731774),(1667,1148545463832150192),(1668,486445941273698372),(1669,139100503318692),(1670,139103322128580),(1671,2150185501824502583400235148558340),(1672,1071984268623061157),(1673,184724061036560),(1674,262474118076966323544475885574),(1675,1148521271422017712),(1676,19948751844240868136501252),(1677,463926291520200745),(1678,1040449725517054102),(1679,544991084745760809),(1680,110016861820443817507520556),(1681,945850491023433876),(1682,15369650324),(1683,1026887239990681641),(1684,3468384250457051414550),(1685,140202833838237),(1686,16980476061),(1687,468430990592106537),(1688,16980590749),(1689,1319590975911280644),(1690,123708817047700),(1691,136905774579814),(1692,1035947774888738918),(1693,8523251547150365376678),(1694,8486515701484256526505),(1695,140203236565190),(1696,1008926177124515936),(1697,1148545463832068262),(1698,262470492037476332790507159556),(1699,887308094182588581),(1700,727940178971584252433408524294),(1701,1139536614907084932),(1702,119860593524760),(1703,99516138307731),(1704,3468384250457521315862),(1705,3468384250457521315865),(1706,1139548159443722414),(1707,6641535013599545688116),(1708,15235514516),(1709,563017029805056045),(1710,3247018815224130453511),(1711,122060220588179),(1712,26599578012717786016751641),(1713,8560118009301034123397),(1714,119687567288493311217205314),(1715,936857587298771077),(1716,7748515297857360601148),(1717,120960239321221),(1718,1022421581635739802),(1719,391847256133091353),(1720,391847256133115929),(1721,4685972946511357853718),(1722,1139536614571753641),(1723,468429893160902701),(1724,4464598510126361813012),(1725,572025878663061566),(1726,6641575533349660557364),(1727,140203706294462),(1728,1112492474403037348),(1729,69827377856572),(1730,2576165631984456666233476426670089),(1731,21104030009139818081447655068085469228),(1732,454896551270432809),(1733,4685909894469522219088),(1734,554003234286264358),(1735,20771337609745775615891122542405337132),(1736,1010191112170186332089059213378),(1737,468430992672546863),(1738,8412417914132563697685),(1739,123615875086332472095555588),(1740,8295760570141204126053177307054084),(1741,441403896880578610),(1742,572025878461669447),(1743,4686035993059998187599),(1744,77078355597922794052706357),(1745,727940178934492589958258294790),(1746,3837138962656105013265),(1747,31435318328795581733175303),(1748,1765480327390117934),(1749,9335079442970702160040),(1750,4501469469831491633191),(1751,37480611392548597236351004),(1752,127008694124740),(1753,74357498236005667501957255),(1754,29319698144455138075713561),(1755,123315119627687931564097602),(1756,4021858607171692167176),(1757,125908041646276),(1758,21103644531929143198848045331077283846),(1759,463901001746030614),(1760,69825297096763),(1761,1139514621787815964),(1762,140204713033911),(1763,139103590449316),(1764,1139534415548317853),(1765,16912310364),(1766,68726725247027),(1767,238715522013962260),(1768,140204511649982),(1769,140204511576247),(1770,8191165085937522098228),(1771,16846127300),(1772,129757876101316),(1773,1139540462057152701),(1774,725161459528704022),(1775,98530332310453589293457414),(1776,101716972716056),(1777,10805313560),(1778,981897982156111924),(1779,855785096552431751),(1780,981897982156128310),(1781,76472823222861202589909088),(1782,1135026966690889852),(1783,10804756496),(1784,1148539963522326697),(1786,15100977321),(1787,10805313564),(1788,851280947035054247),(1789,140203773001885),(1790,140202632093853),(1791,140203639218367),(1792,1044961022799356068),(1793,846777896559517853),(1795,981897982156013608),(1797,1148557008100360373),(1798,727940178971584252433408524311),(1799,563000534983155748),(1800,140202632265839),(1801,9335092958717722132648),(1802,95669055627419),(1803,16980082845),(1804,1076417492459233350),(1805,1148547661311639727),(1806,950363987329343654),(1807,130856984641705),(1808,628950010750630808743152640053),(1809,10847144917140509089798),(1810,8523251547150365376681),(1811,100066363441206),(1812,101166412513415),(1813,3247018792682598375431),(1814,1008906931979452512),(1815,490925348289396781),(1816,574473093752453557095543177385),(1817,119688342092259209330933804),(1818,104466222629024),(1819,824251651749404776),(1820,1116993323036344440),(1821,32947139568993738032529436),(1822,274855635860932423614562992156),(1823,1107989424464371881),(1824,6789226074075735335062),(1825,74357498236005666696560806),(1826,3247018800379179769876),(1827,139104864895072),(1829,1148554259388268664),(1830,6936804533563708219540),(1831,9371594577066535952409),(1832,172884213794315999365151217887529065201710),(1833,1139514621653581852),(1834,572024227046481959),(1835,15503843494),(1836,9408884438062431862941),(1837,172883549119448590943795690836847870812182),(1838,1112516666678870180),(1839,3837386691973973352455),(1840,1135007721545826428),(1841,311992928758700120052307689494),(1842,20937491084450417059085756914458632214),(1843,129757943013552),(1844,8117553768722064375948),(1845,103366441558049),(1846,262474421489161483201370275844),(1847,17614360195764928077432756408097587204),(1848,7674777876553801015432),(1849,42208120783780222429569452448523034649),(1850,42206802271166775076795859559480795161),(1851,123615875086315979421130761),(1852,3246865665346995625989),(1853,9335092954320949444624),(1854,120959433744517),(1855,37480611392548597034950684),(1856,37480611401557445557133340),(1857,29319698144455136465068052),(1858,9113637413006729183379),(1859,3800421122591875735577),(1860,104466222588073),(1861,626464157734925425309504675881),(1862,486445391383273513),(1863,7047079622906372087830),(1865,3579064689608527888401),(1866,3579064689608527872017),(1867,129757942775953),(1869,139103321882676),(1870,136901613240372),(1871,16712122597),(1872,418872699906048006),(1873,17114833127),(1876,127558852665520),(1877,74357498236005667501695111),(1879,8412724196295184293984),(1880,77077581330138582339649705),(1881,8412526037911579992116),(1882,3246811620502199762961),(1886,103365904687137),(1889,139103590383793),(1890,1139538263033880752),(1891,1076487319165960318),(1894,76473819464163364680687788),(1895,1040432681274671254),(1898,8707894651363545030829),(1899,9408884439714383716527),(1900,270245118056177705),(1903,127557241798831),(1904,16712122551),(1905,2039991),(1907,1076416942568824873),(1908,1035953269896061033),(1909,8486511172590022500448),(1910,9371981909726180876393),(1912,139103322202272),(1914,9371981942711529709673),(1915,8486529193585601749044),(1916,9371770231199187894398),(1917,1035953266741813272),(1918,8412417925680926089244),(1919,124809201172684),(1920,139103456428220),(1921,21103644608692307184484341439078309904),(1922,29139474219027),(1923,3247018787734326247443),(1924,3247018787734326247431),(1925,1139532215585407016),(1926,16979828883),(1930,9334876713361531920408),(1932,4095636590559383044100),(1933,8117414157133615865989),(1936,8191286718314249896081),(1939,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c6f9c3b11c2d 0x22946f580e31576 0x162a55dc6f712e6 0x3af409b4deb87b6) (w 0x381629e81111ae2 0x38262bd858d1a81 0x2b4c16a819d04f1 0x198434586f30e66)) (q (w 0xbac3358e30833b 0x1ef443142d584de 0x6760ce8d748f7b 0x18fa569c201160d) (w 0x88636082210892 0x35c41af8e6b0275 0x3512224c3270222 0xef4708463f89f6))) (q (q (w 0x38460888bf3164a 0x343270bc0d30209 0x160c2158b2b19ba 0x164c00984149657) (w 0x34347868b010dea 0x164e2c1842b1656 0x91c595c3511a2d 0x149a66ec70d05d6)) (q (w 0x34360888e110b2e 0x1f323d3c2010f4d 0x30bc6c44d17877e 0x126433f89ff070a) (w 0x7344b88d1b0c0a 0xb2c4884e118bea 0x162c63d83e08597 0x162e1de8bec87c3)))) (q (q (q (w 0xeda5f6cda70f05 0x37043ce80f31b5e 0x5cc2cf82930d12 0x39d21dbc2f3022a) (w 0x34b445988d11ce6 0x31ee07a898c8d13 0x24d26d7c2b11429 0x392648f83cd0f22)) (q (w 0x39ae46381a31151 0x28c36b86930051 0x353443986b305de 0x23bc3c888f09ceb) (w 0x37840d188ba9d23 0x17825bfcb7f0696 0x3ac4c84e998ada 0x3a9e50b89069d4b))) (q (q (w 0x11dc663806b0f0d 0x4f47838f091d5b 0x177c2488c0d01da 0x37cc45b4eb78b3e) (w 0x17d46008eb71d73 0x3d444c8ee911fa 0x23bc3ae88ff11e6 0x68c75c4ebb9d4e)) (q (w 0x32e275ccebb1132 0x1341e080eb0c4e 0x354c09b8d2913da 0x22640888aaf0346) (w 0x238474888b70f3a 0x3a9c2cf8eb90616 0x158c74540eb91e6 0x3a2e24885dd18b6))))) (q (q (q (q (w 0x31ea748cdf311a1 0x73442c87a71b42 0x316c4654eb98c92 0x2e446d380c71d16) (w 0x158c3a080e316ea 0x73432484910bba 0xf2455a84009197 0x67c4598e73034e)) (q (w 0x24aa55acda11196 0x1cbc6248cf514b6 0x1a2433f87de96eb 0x2ad42cb8b7518f6) (w 0x392255ac1cd1d72 0x3ac55a8b758bb6 0x312618585da956b 0x2ad655a830b1c92))) (q (q (w 0xe141db8d850891 0xbcc3d388d71b12 0x19243ed87150e7a 0xede0e6830b0b3e) (w 0x1d043a980e313ed 0xbbc6558bd88893 0x6940d18873198e 0x1e6c30047a789ae)) (q (w 0x1c641e981a71bb6 0x30443d388bb112a 0x11242b185d909ae 0x1f7c20c867f0932) (w 0x3d473585f511c6 0x33ec3ae873d1be6 0x73418586490fb6 0xede1db859f1196)))) (q (q (q (w 0x167c3ed81111cb5 0x7243ef88a88893 0x21b46a68c810442 0x19fc34887ab0ece) (w 0x1cc407d8103181a 0x1d6c78086eb0e42 0x288c1e583a3112a 0x226c47083ab076a)) (q (w 0x177c2ee85630892 0x167c3ed8cfb0922 0x273448a42218c92 0x2b6a1d1c89b01ea) (w 0x39ac3cd8201077a 0x22540d28e7510e6 0x39ec7354601833e 0x18044e681a3034e))) (q (q (w 0x15ec2c685d909ae 0x23841d58ac70ac6 0x1d74110819f0746 0x88607583b70b3e) (w 0x3a52040c1c90101 0x300466384771d4a 0x245445c85f5181a 0x226c07a8df31cb6)) (q (w 0x12443ed8cfb0eba 0xe8e324859f0bbe 0x1eac74a8c0d198d 0x1c840718de11176) (w 0x288c1e58bd307ca 0xe8c47083ab076a 0x12442ef85dd0ac6 0x167c32487db19f6)))))) (q (q (q (q (q (w 0x37cc0d188b88747 0x23845bf43b59136 0xedc1d1819f076a 0x3ae55a822101d6) (w 0x8864c18da10bb5 0x124449f8449114d 0x3a521d1c59f0bbe 0x10045fd81ad1b2a)) (q (w 0x24a41e888a7196e 0x158c5e382d90746 0x229a1d1c59f0bba 0x37cc46283b58346) (w 0xf966f988c4876f 0x88447d83b70745 0x3a4c7818aae8747 0x25ec45381110b3e))) (q (q (w 0x24a21dbc8fb127e 0x238446283b70f22 0x244c47088c5076a 0x3ae07582210746) (w 0x3a8c1658e1112d9 0x3abc4b588f90e2a 0x230c25981408443 0x5c42b185911c12)) (q (w 0x1c5439e830b121a 0x25dc4b58eaf11f2 0x39c20a0c0eb0442 0x382417784f70362) (w 0x18c03783cb110a 0xb2e09b813b01c6 0x1b5c1de86a117c5 0xb9434984f70f36)))) (q (q (q (w 0xb2c0d089e3110a 0x22943c889270222 0x244447083ab1186 0x25ac75788f90282) (w 0x3ae075822112ee 0x22920a0c6531d51 0x3ae07585390a7a 0x2232110c41d1a81)) (q (w 0x1bd41d783ab0842 0x1a2c61b8a130de6 0x17740d188988597 0x3a9c2cf82cb0ac6) (w 0x3ac3458d2d116e 0x33d425243a38a72 0xed62cb85390e5e 0x1a2c4ff8e130949))) (q (q (w 0x14e434586890a72 0x31221dbc53916ea 0x7a413c43cb8a72 0x2cc7618d0b05fa) (w 0xf2c1e683ab126a 0x2ce1db85390616 0x3c00a81a310d9 0x16446ed87190026)) (q (w 0x1b5a17ec58d0af6 0x1c843b186a11d86 0x167c34582fd16f6 0x2fc14d802885fb) (w 0x176426b82fc8053 0x14e416585630bba 0x1b42059c0b30b3e 0x284c37983af0756))))) (q (q (q (q (w 0xe8a14dc68b186e 0x2a7a059c0eb0166 0x2ce05980eb1626 0x3ae44a81a510e5) (w 0xb2e205840d0a41 0x3ca17ec3ab1ca5 0x68c25543a38f3a 0x1cf448f88e111a2)) (q (w 0xf2e6eb8756876f 0x2ca1e6c2010bc5 0x39e4689440b8b9e 0x3134629884c881b) (w 0x33242ba44498356 0x362461789388bb7 0x1b44c84601839a 0xb2c3ce8d968d13))) (q (q (w 0x1c644dc8c1a8e33 0x14e43ce82cb0f0e 0x1d6e0368be08e33 0x22823c8c06d15e9) (w 0x1f6c4cb47a78a72 0x1d8c15a86ac9143 0x232e36f89a70d5b 0x138e27684e3154d)) (q (w 0x3ca252c5390949 0x158c2f040f38042 0x1b4c26b84cb1aea 0x1a2c33082eb027e) (w 0x132e29c8da0827f 0x238607780e70f0d 0x3192486c8bf122d 0x124429384b50ace)))) (q (q (q (w 0x3a624d3c5df0bba 0x269c6b289e389b6 0x1df43bd878d00e2 0x22e24d3c01b01ca) (w 0x24344d388bf190e 0x4dc09d80e3160a 0xc9c003822d0e7a 0xba443a48bf8222)) (q (w 0xbf41ed8c870802 0x22fc0cf81a3034e 0x14e439e84cb0956 0x229a17ec75d0816) (w 0x11dc38c813f181e 0xc9c003840b181a 0x167c24887a71156 0xbcc29c82fd1166))) (q (q (w 0x148431186e88957 0x176c27d854717b2 0xbcc07a88a90956 0xc9c003873d0616) (w 0x12442ee87a71156 0x14e417e88b30b3e 0x3d437b889a81eb 0x13ec52240f58816)) (q (w 0x148c2ef85dd0922 0x3212255c8a10a4e 0x6b448f8d7105d6 0x269c46883b11442) (w 0x6c255859f132e 0x4dc09d80e3160a 0x14e439e80f50222 0xc9c003840b045a))))))) (q (q (q (q (q (q (w 0x2ec404c40f585fa 0x19ac6f980eb05a6 0x26607a840b033e 0xb4e20585391c41) (w 0x189c23f80ef0f3d 0x388223fc04d097a 0x102c116847f13da 0x44429c85270f3a)) (q (w 0x232c3de820c88ff 0xedc4f684bd0c4e 0x148c205822d08fe 0x44429c8527009a) (w 0x11fe0808a20876f 0x354c69482ad076d 0x26407a811105fa 0x138c06043b78a72))) (q (q (w 0x3c6c42a8073013a 0x16443cc848905d2 0x167c46888930762 0x68c0d383b70b2e) (w 0x102c07a819f0132 0x2964718407385fa 0x4fc175866b178e 0x177426b85630133)) (q (w 0x14e418580f58bbe 0x1cc44e840b1e2a 0xcfc0288a62827f 0x27a407d886d042e) (w 0x27c444d8cf911ba 0x1cc44e840b045a 0xede0cf8b6685fb 0x8b44f882fd027e)))) (q (q (q (w 0x4fe039889d0816 0xbf6332842108bd 0x2422244c1710949 0x1cc205848919ba) (w 0x1dec413840c8913 0xbd41e187f30fee 0x188c087810b0dd2 0x2f645c88521056a)) (q (w 0x2c6427d8547148e 0x124416987a71d6e 0xb2c45085df0bba 0x4fc244873d0a72) (w 0x14e407a42cb80e6 0xb2c03989090816 0x24ac04c840a81eb 0x158c2ef84d700e6))) (q (q (w 0x3d40b885390bba 0x2bd40e98bd08133 0xb2e52d892c81eb 0x1cf46ea83b505a5) (w 0x2642cf859700e6 0x26437b840a8133 0xeac46e8e888133 0xed608e8ef885a7)) (q (w 0x3c6c3cc82df10c9 0x22ec6e1887d0b22 0x68c0cf80730816 0x1ce09f8099034e) (w 0x2642058351076d 0x5c4454407380e6 0x34a431085268133 0x141c07d8512827f))))) (q (q (q (q (w 0xede76a888c85bf 0x2b32059cb830165 0x15422d440b8a0a 0x1cc452440d88ca) (w 0x17b449344899706 0x138436d87511c0a 0x1bdc48880ed0cd6 0x2aec2c88e091186)) (q (w 0x1224059871505d6 0x2212039cb8300e6 0x14f472240b38342 0x12960fc8b6a8913) (w 0x3a255c10310d9 0x149a265c4e109d6 0x2c9a271c10f0862 0x67461b454789fa))) (q (q (w 0x1d84293419d8b06 0x14f40888bf3164a 0x17b612484648bb7 0xd2310c2e915c5) (w 0x1c4468140358522 0x1d9a148c219069a 0x258238cc72b077e 0x24b44cb89850fd2)) (q (w 0x1e9e324875191fe 0x9e23dec5b50a59 0x1cdc0228635154a 0x18cc3fe86f30e6a) (w 0x372a3f4c3d50d62 0x2e744cb47978f2e 0x25ec0e688588ffb 0x1c4c3f4864b104f)))) (q (q (q (w 0x24b44b08997130a 0x10fc32d863a911b 0x194632889968c77 0x265c4c2833d12f5) (w 0x22343a8433d92c2 0x19443d3898e8ea3 0x1ff219ec33d130a 0xcf43a88917024e)) (q (w 0x265a19ec961125a 0x7e412e46518d92 0x1b2633882ff068a 0x275471b842d1491) (w 0x245c2fb81cd11fe 0x19c433786430d92 0x19443cb46c98e26 0x49c38986c912f6))) (q (q (w 0x194619e8961125a 0x25843288a19131d 0x190433188268ca3 0xd3c47f89171782) (w 0xd4447f434f86aa 0x10641b68917039a 0x19bc32185f70236 0x46c3cb897a8237)) (q (w 0x372c2b1856f1192 0x19441a7898f1326 0x46e19e892d12c2 0x265c08d85c90595) (w 0x10b43de411b92c2 0x23fc37a86470c52 0xd4c1a88b3b131e 0xb2e38986730ce2)))))) (q (q (q (q (q (w 0x24b21a7c5030a59 0x194408d896f0596 0x46e19e899712c2 0x19cc33886470c55) (w 0x228409388488597 0x24b44b0811b0eba 0xcf61a9871e8237 0x11e427586c31a21)) (q (w 0x7ec0ff435584de 0xbcc000830e83ff 0x12dc37185208003 0x2f6c19a436d9822) (w 0xbcc07380ef03fe 0x1b0e1038b928ca3 0x18dc31a805f0449 0x1bac3788b6e8d93))) (q (q (w 0x2eac1cd8ae08e3f 0x27823a8cb8b16aa 0xd4451f45798af2 0xf8c06782788f2f) (w 0x15e62d68578819f 0x3bc23d3c5af1ba5 0xb545e347bd836a 0xf2a169c58305a6)) (q (w 0x342c1d58ca70c22 0x173c72342d58b06 0x36aa308cee300e6 0xb561a582d50b06) (w 0xd1413789f5044d 0x1c4c28581210686 0x1d02285c3070022 0x2594460864901da)))) (q (q (q (w 0x160c7718dc90ffb 0x243c45188f712ba 0x142e16a86110a16 0x2eb2424c4390a59) (w 0x140c0c7888d820a 0x23dc3fe895c9143 0x3724450890f1146 0x184428585831dc6)) (q (w 0x2cdc208450b85aa 0x63c61d8437013e 0x1ff63de8503182e 0x160c5d680e30e81) (w 0xd4c4b28649121e 0x22323a0c50712ba 0x1d5c1e586f50846 0x23dc3a087ed1416))) (q (q (w 0xb5428585830ffa 0x16cc58f43cb8c22 0xd3c6af87588a17 0x140c0c785930b66) (w 0x160c58f418f8e26 0x160c6b58d4a8b27 0x164e2c984cd0992 0x329c37986f5076d)) (q (w 0x10ac15486970ea6 0xf2c2c1818f0b26 0x63e30887bd05aa 0xb4c0c7419d833a) (w 0x28fc5d8418f833a 0x21220cec35107de 0x2f2420a42d38b66 0x10e41698be71abe))))) (q (q (q (q (w 0xb4e2d9871309be 0x23dc4b2864912b9 0xede3758bde85ab 0x186a1e5c57d0815) (w 0x27a205c4210cca 0x164e46a8b0f0aa6 0x184609481210821 0x6e09d801b026d)) (q (w 0x1a5e1048431160d 0x30a3a0cac908ed 0x302061c4f705ce 0xebc4e947598376) (w 0xbbc2018b630f7b 0x21261e989f28ffb 0x2b42446c38f1db1 0xe8c08b48a1834a))) (q (q (w 0xe8e2b28476822f 0x4ec02080430c5d 0x105429642ed85da 0x3a0c5a048bf8826) (w 0x2b2c72648dd81c6 0x2ffc47b490d86ae 0x27ce039890e934f 0x1f224ffc65d1869)) (q (w 0x8e2505c433101e 0x284e0e487df0506 0x169a41cc49b1071 0x1cbc5bd49df93be) (w 0x291625d8a149443 0x58a524c581169d 0x300c3144163877e 0xd743364a598c56)))) (q (q (q (w 0x2a7e0da8b5894b7 0xd22552c5770bd5 0x2ad6389812707a6 0x5ea55dc80f14b1) (w 0xf6c3104acd811a 0x2c1e2d980de95b7 0x1492589c5ad01bd 0x85c1274b198dbe)) (q (w 0x16c5b84b1f869a 0x2c9e17f834b173a 0x34aa59dc0e70ef5 0x1d439f4b4f8b0a) (w 0x2d6653d8d888e7f 0x19b25b3cbff1165 0x2dae4ce891f06b6 0x34425bacb6917fd))) (q (q (w 0x2dee3d28ec709c2 0x2dfe23284f71125 0x20ea5c5c06300de 0x20ee137828d0532) (w 0x349420c88431305 0x241c3778d370a2a 0x276c0e283190e2e 0x267448f8b6b0cce)) (q (w 0x2e460da809496d7 0x2eae07683910629 0xcd40888a0f17b9 0x24d44c682f30402) (w 0x22cc4838ee308de 0x2eb629d8db4941f 0x39f2507ca0f1339 0x108465d4bd18076)))))))) (q (q (q (q (q (q (q (w 0x1974346861297a7 0x2f4e5e98d248cbb 0x7da5efc4cb08c9 0xec692883b9076) (w 0x2f86377830b0a2a 0x20ee18584211075 0x1284082857d154d 0x11842328011087a)) (q (w 0xdc41d8511098e 0x19b4125824917c2 0xc2c37787050e06 0x92c33487168497) (w 0x3a0a125c99d141e 0x49442a46698a76 0xdc28a4703823e 0x140c507c03b1077))) (q (q (w 0x92e1258b6a97c3 0x2dae1a1830504f1 0x15dc5538703138d 0x4da5f1c50312aa) (w 0x14fc0d181190f42 0x16341c8899e8233 0x34c07c859311a2 0x24d4389843710aa)) (q (w 0x38c2818315141a 0x215422081188b27 0x247c08080fb11a2 0x22cc5f189770b26) (w 0x16ac210824b038a 0x164e5b4803701c6 0x1e8626784d10a5d 0x2e925f3c12118dd)))) (q (q (q (w 0x15f40074ba59d56 0x67c05c4bfb8b1e 0x158c74985dd1126 0x14b45e885970322) (w 0xb429f81070a06 0x7d40f8828d087e 0x1dcc483851b17fe 0x2cc23b9c8b30e1e)) (q (w 0x2552222c70f088a 0x2ccc5534b318a06 0x1dcc4bb84451662 0x106442147738a06) (w 0x2f8c4c185030a22 0x1dcc4c68907038a 0x2c6a3b9c503141e 0x146c5b348438076))) (q (q (w 0x2d9e5b381f4941f 0x146c3b9897717c2 0x146c5b34773920e 0x383a5b3c593120e) (w 0x2f845b34be38722 0x20ee281883a96cf 0x2a9c42a85b3088d 0x14542c0857701f6)) (q (w 0x140c41d81f50a22 0x16b44aa87a4888f 0x3ec42a8a010b66 0x111c01d81f50a06) (w 0x92c3b98b6712ee 0x271c3d241f58b26 0x7d4289882b0aee 0x1dcc5b38977088e))))) (q (q (q (q (w 0x7d62c985030496 0x110437880e110a9 0x154c2ac852f0a62 0x263477a86a8888f) (w 0x140c0e289f50ee7 0x1c0a3d2c4191306 0x260a381c7a50076 0x1c0c12547738ee6)) (q (w 0x34c61547038b26 0x2a9c42a863b0aa6 0x13ac01680510486 0x20c422d846109c2) (w 0x3bd43878ca9087e 0x111c28c463b8c82 0x4ec09e810701c6 0x2a9c4bb853f034e))) (q (q (w 0x116c27084f309d6 0x293c68844478a06 0x2f3c0fb47a584de 0x111c21f84550f4a) (w 0x1dc459889310aa 0x140c031802d00fa 0x3a842f044478cd6 0x14fc0d38a0d0412)) (q (w 0x95c1a888b3126a 0x2f3c48f81f7051a 0x26340e28855018a 0x23423d2c1f912ee) (w 0x15f44038e0f18ce 0x2f4420d891f0ac6 0xac43d2801903c2 0x181431789d50932)))) (q (q (q (w 0x17d4641899f0c12 0x13ac4c68893154e 0x10fc22084d709ee 0x119465e842d0872) (w 0x265c335844708c2 0x18ec4c18503038a 0x92c2c981f50e06 0x287410b885483eb)) (q (w 0x164e0f083b4888f 0x18ee09b80e518b5 0x1a0431d819f1015 0x26343b987df12e2) (w 0x1aac4688107038a 0x1cc4cf8593120e 0x92c0fa89690a7a 0x2b2c5e545939306))) (q (q (w 0xd2c17f8b09076a 0x7b41da45938b26 0x34c2f245938b26 0x17e44a6463b90aa) (w 0x3bb41a88a628e07 0x16c028805d0e06 0x1ce40ab47038c82 0x1a3413c8aa7060a)) (q (w 0x1c446ec8045165a 0x7ac77683e30bf2 0x1c0c31d803b03ca 0x358c1da41578c82) (w 0x3bd41a8821905d6 0x55e3208157166a 0x23444498def18f9 0x41c09d8cd500de)))))) (q (q (q (q (q (w 0x1bc06188928c77 0x3a4c44940c3833e 0x16140c689770172 0x3b4468818502f6) (w 0x18ec0cf80c30272 0x41c48381f1051a 0x36c42a40b9923e 0x193c1f1805d1c4a)) (q (w 0x5ea02ec1df06a2 0xb12061c0d301b2 0x87c360889317ae 0x25dc55382791d26) (w 0x163c2be814d031a 0x6b40c2817b0b0a 0x2e206cc3e3020e 0x9e405cc1eb03ba))) (q (q (w 0x5ec3e6814d0546 0x6401980370f06 0x2eac4688957132e 0xbd417b8137033e) (w 0x10c0318315071e 0x267c18986e70a4a 0x41c09c81c500e6 0xed44b4853d123e)) (q (w 0xcc01680b881b7 0x36450d898c8173 0x241c1a88e0281b3 0xa8c3e4877d01b2) (w 0xe3c1c480b904f2 0x5ec2b1814d1c1e 0xed401981ad030a 0x36c07180e701de)))) (q (q (q (w 0x265c0ab8bab11a2 0x1cc4cf81c512ae 0xce48f89690a7a 0x1dcc70784311d41) (w 0x7941a88e25131a 0xc3c17b82f1062a 0x15243a440b9838a 0x369c3c380d99c1e)) (q (w 0x149425d80b9120e 0x1b8437382f71372 0x267c0e28957061e 0x41c4b4853d00e6) (w 0xa541f18385123e 0x6412585930066 0x36644c640b983ea 0x12ec06c804505ee))) (q (q (w 0x26e46158b3f0a4a 0x158c46886e10dce 0x19047078bab061e 0x6401d80370172) (w 0x1cc4cf81c512ae 0x247c08389690a7a 0x7d42c98033070a 0x12ec06c40b98496)) (q (w 0x26e407785251b32 0xc5437086e705ee 0x263406cc53d061e 0x2e40fb81ef00ba) (w 0x247c0198385052a 0x7144ab81070b26 0x7d44b48073133e 0xf241fd40338496))))) (q (q (q (q (w 0xd4419382eb035a 0x267c48f8bab11a2 0x1760e2896900e6 0x17414a8e41167d) (w 0x247c5d588d106a2 0x7144b48073133e 0x8ec09780d880bb 0x33c32081f9131a)) (q (w 0x19fc37786130692 0x38c61587490a2e 0x351c2b182f10dc2 0xc3c18a83e303e2) (w 0xe1414a839d1c1e 0x247c5d588d112ae 0x241c0e28073133e 0x177405d8e4e8173))) (q (q (w 0x2a40cd85970992 0x25dc553814d04f2 0x15642b185850b1e 0xb401b817b030a) (w 0x2a614b83e303de 0x318205dcd910bb9 0x2e40d680a9051a 0x247c5d588d100ba)) (q (w 0x14f4039899f038a 0x348a02ec32712d2 0xb1c62b82950636 0x3bb437781f90472) (w 0xf245cb8347067e 0x1741a58327038a 0x7a476740a9920e 0x2e61a58eed166a)))) (q (q (q (w 0x33e03781b11125 0x3660cf853d027a 0xcfc0fc80cf0475 0x3640718c2507de) (w 0x71448380a90172 0x2a602e834b12d2 0x28fc19f8acb088d 0x2a40ed81e107c6)) (q (w 0x92c019805d0696 0x3774726403383ea 0xd5c120821307f6 0x25a4088853d1c52) (w 0x92c019893503ea 0x7841ab8a1d10aa 0x316a02ec1db13a6 0x1dcc2fb80a98932))) (q (q (w 0x18c582840f131a 0x71409b813b01ca 0x25a429e89830222 0x100a05cc24b03ea) (w 0x274c1ab80b9033e 0x2b2c16883a911a2 0x24d40f181db00ba 0x141c5e7405d8066)) (q (w 0xab41c78c728173 0x265c6b883351516 0x1cc4cf82f30222 0x25a402e891f038a) (w 0x92c019893503ea 0x3bc1c481fe80bb 0x2834545888d01ce 0x247c067c2f3066a))))))) (q (q (q (q (q (q (w 0x267c0e28957132e 0x366483811100e6 0x2a840af81610e9d 0x1fb44688b8b0276) (w 0x44429e8073133e 0x110c03a845e81b7 0x215446e85e482af 0x3a4c44984f702ae)) (q (w 0x184c33f80db12ee 0x2cd40f685f90842 0x241c08886411dda 0x2e20c6c53d01b2) (w 0x3344357419b8842 0x8ec2f18ceb00da 0x8042178b4b0472 0x796088853d15a6))) (q (q (w 0x25da0abc4f702ad 0x55c44980db1d26 0x7944c68dd90cfe 0x10840cd8855007a) (w 0x7144ab81ed0cbe 0x36e4b481110a7a 0x224c7498db112ed 0x7ae221865302ae)) (q (w 0x148c29284bb07d9 0x1b8c340854103e3 0x1074304860d16f6 0xf40f981eb0832) (w 0x241c0e28997001a 0x7ae329861d1306 0x1a042a0811503e1 0x18345bd86e50dc6)))) (q (q (q (w 0x10645d1841d0c12 0x7c6329861d038a 0x79e0f380b910a9 0x2dfc7498cbd12ed) (w 0x7c40f381f3005a 0x267c4cb865303d6 0x36c4c1811100e6 0x25a406c853d031a)) (q (w 0x25c40f241e7920e 0x36c4c181e7131a 0x36448381c512ae 0x24d402e8969031a) (w 0xce12581f50066 0x137202ec5070a29 0x3662f085dd096e 0x22ca06dce630665))) (q (q (w 0x16b44d240338066 0x7961758250831b 0x22ca0f3c43f1b61 0x276c0f5c99d0a7e) (w 0x14fc38b899c83e3 0x197c53986ed1166 0x15f428941f58066 0x92e29d88b28483)) (q (w 0xd7a14ac4191a35 0x25a40f8832708d2 0xed6116830b0496 0x14fc1f6cee31339) (w 0xed645983b5126a 0x22cc29f835d1339 0xed60f883b5120e 0x241a0f5c35b03d5))))) (q (q (q (q (w 0xed448f81eb141e 0x7c40fa824b12d2 0x73c27e863e83d7 0xc520f8c6090dd2) (w 0x104a0fac27f04fa 0x399a125c03701ae 0x120c2ca427d8d2a 0x198c042435b88f2)) (q (w 0x27c21c800e810b 0x13242508de4813f 0x109c69a43b58aa6 0x111e2bb8de487df) (w 0x17bc2f5845f89ca 0x14ca2a4ca49136e 0x30ec58785c1013e 0x9da2c9c1270a06))) (q (q (w 0x247c74d89110a76 0x11bc48a82010702 0x11a4487891d11de 0x296c4ed889b1d3a) (w 0x2c842738de484ef 0x13c45fc463b8db2 0x6ac35d8de5011e 0x13c4762463b8c76)) (q (w 0x193e00681048c7f 0x198e4848e9d1421 0x32bc4db841f0cb9 0x197674f86ed036a) (w 0x13cc4aa8ee71551 0x197438b89130dde 0x199c52d88ef0cc6 0x197648a82770e7a)))) (q (q (q (w 0x142e2c1850b1bc9 0x379435c827d1555 0x1cd457088d90db2 0xe0448d46638e6e) (w 0x24541008b5c8d83 0x167c1ae88ef08de 0x14ec74e86c1123e 0x243a360c91b1136)) (q (w 0x1b0648d86c108d2 0x1b0636089db1235 0x1c0e2cb859f1645 0x2cfc1d686b50efd) (w 0x2840a781988ee7 0x6c43cd8b3f0c76 0x69c43d463b85de 0x18ee0d188b90c76))) (q (q (w 0x2cfa3d2c4f11bc9 0x6b4403cb5505b2 0x11bc32e483b9566 0x197648d86c11222) (w 0x1b065f48b770a41 0x3b0a46ec4eb1895 0x37924dbc2d91762 0x11140f38b33083a)) (q (w 0x255422341e78a06 0x79c77b85ab01ba 0x156c37f41e78a06 0x111e3468dd8888b) (w 0x20c421f83b508b5 0x156e29f85e0876b 0x15f445c81a51136 0x13dc275887b1bca)))))) (q (q (q (q (q (w 0x16ac06e856309ae 0x283e0d3813c9403 0x1f444d887b0a7e 0x38c500846500c6) (w 0x191c477842116d2 0x10842d583b5122a 0x69c09d43b58c82 0x1f444d887b0a7e)) (q (w 0x27d408389b500c6 0x17046f249b58a06 0x20c44da84eb0992 0xed61da8ef71d66) (w 0x79e1da81e71221 0x7bc2b180370a2d 0x247433f868f090a 0x17f44e78dd90c2e))) (q (q (w 0xed632585f90c3a 0x145e09387130a6d 0x226a29bc4590a31 0x128422f49b5834e) (w 0x22e40d1889a88bf 0x27d629f889a939f 0x117e4fa845f1221 0x2444500c1a70bc1)) (q (w 0x226c27b84f310f6 0x117e22f856309ae 0x37621a7c705069d 0x117c32e468f8d1e) (w 0x21e0438c0888bf 0x28462e085c71bc9 0x246c4f985791221 0x21c22bcc73d04ee)))) (q (q (q (w 0x79c4f94a3f823e 0x293e39e82771236 0x27cc2d580dd0ba1 0x2c8e39e82771236) (w 0xb5c0d880a10051 0x2b627a80ac8053 0x9dc48d8c3b13e5 0x1c2c5414b338e7a)) (q (w 0x2a4c61d809e966b 0x1cf413b891b13e6 0x13cc2c385e696cf 0x265452545879222) (w 0x9dc4fa891a9497 0x292c04f4b778e7a 0x11042818c3b0a22 0x1cf413b891b13e6))) (q (q (w 0x246c4f98a4b944a 0x165c2e8873d04ee 0x9dc48d89f30872 0x158c5254b7b8e7a) (w 0x161c0d28b770bba 0x9dc48d89f30872 0x30ec50845878e7a 0x2d9c45c8b7b0b0e)) (q (w 0x1cf413b891b13e6 0x320c04f458790f6 0x1b5c36c8691089e 0x1a842c384f705de) (w 0x10b4591891313aa 0x27cc21f8915149e 0x113e39e82771236 0x6ce27b866b0365))))) (q (q (q (q (w 0x142a2c3ce190db1 0x27cc48885791666 0x142e39e82771236 0x15e62978c71147d) (w 0x17042bc46918b2e 0x9dc48d89f3089e 0x27cc2848cc50e7a 0x174439e82771236)) (q (w 0x2002525cb331bca 0x8046b9480185de 0x19ac48a88ef105a 0x14bc5e4870f020e) (w 0x145c48486910e06 0x113c48989f30b2e 0x2c8c2858a4b09c2 0x1a4639e82771236))) (q (q (w 0x247a381c6b71669 0x27cc52587030d22 0x1a4639e82771236 0x17742b18d6b0af1) (w 0x113c5cf887b136a 0x27cc525853f09c2 0x142c39e82771236 0x1f8431d8490936b)) (q (w 0x2964477880d0cd6 0xef436e8729105a 0x1acc3b48763122a 0x242c29f89b50d42) (w 0x244c527851b122e 0x1c0c48f84b31646 0x9dc48d89f31496 0x242444d850b0e7a)))) (q (q (q (w 0x9dc48d89f30a2e 0x171c348844f0e7a 0x1cf413b891b13e6 0x171459a444f9496) (w 0x140c227450b8d6e 0x1cf413b891b13e6 0x145e3568766889f 0xd8c3a38e3d17d1)) (q (w 0x18ee39189a3138a 0x17aa348c44f1239 0x3472356c5ef08be 0x2f1c48e444b8896) (w 0xbf2381c5630ade 0x348217ec077087a 0x26d6391825f1b82 0x20ac288858f0209))) (q (q (w 0x442978a11083a 0x4942818441001a 0x1ab62da86ac9497 0x355a527c7150cb9) (w 0x34c2094b2381fe 0x7061a786570382 0x158c2c787791171 0x246c44d8a110a7e)) (q (w 0x37921a7c597149e 0x24442d986578b02 0x28fa1a7c553069e 0x54c5fa4779824a) (w 0x28fe142860c82a7 0xd3e1a782b31421 0x27c29885591d09 0x108c43885790ef2))))))))) (q (q (q (q (q (q (q (q (w 0x144c1a785031496 0x68c31d434f8a06 0x36ba2bcc53f0bba 0x2edc199833705f2) (w 0x1de62bc859b1902 0xd3e281834f0a29 0xd3a508cd930ec9 0x323a1a7c5031056)) (q (w 0x24545a286870bea 0x4243878bb7103a 0x14c43f18c8110b6 0x165c2cd882f0ef2) (w 0x242c24285790512 0x246c281851b122e 0x2c8a3bcc89b149e 0x207645c87e39496))) (q (q (w 0x2cce1a7882f8ade 0x1de659987791389 0x2fa415a8dc10785 0x20543fc87230ece) (w 0x165c41785789667 0x1de448487130a62 0x12341a78503122e 0x293c48d89111136)) (q (w 0x22e42258b22905f 0x1eac49781a3122a 0xd3c2818723105e 0x246c488889b0a7e) (w 0x140c4aa8691149e 0x22e40928b22905f 0x15e259ac89b0346 0x2cd409b4b678ade)))) (q (q (q (w 0x41c59889110a7e 0x293c48d889b105e 0xeca417c34f01c6 0x1f8c1a743b38afa) (w 0x46008864e8fc7 0x168424284930ef1 0x17442ee8ccb123a 0x242404f84830ac6)) (q (w 0x14bc28185310e26 0xd3c0718137020e 0x14fc3f188b90346 0x226c4178a4f1236) (w 0x14444ca85608ba3 0x1bac04f85d10c9f 0x20bc281852f0a62 0x22e40d18137020e))) (q (q (w 0x246c071889b0a7e 0xd3c3f18011149e 0x165c5b386908ba3 0x245c3f188b90ba2) (w 0x1746527891b1136 0x16b62d685b31bc9 0x137c70b80391acd 0xd3c6f2809f138e)) (q (w 0x56c41785d11222 0x20bc2d685e68073 0x174448880390aee 0x20742e8891109e6) (w 0x15f47344039869e 0x137e0aa8bf4869f 0x60c2d6cbf9167d 0x60e0d88b23011e))))) (q (q (q (q (w 0x1ff41af824d0c7d 0x15bc381891d05b6 0x2fa126c1b105de 0x22e40478183013a) (w 0x158c17781b1049a 0xe4356891e849b 0x68c3f188b88b67 0x226c0cf85b31222)) (q (w 0x22e42b786908b67 0x247c2da89e08ba3 0x2c8c28945e78072 0x24442e885031496) (w 0x2a0a2e8c5630bce 0x1cbc3b78d550586 0x195e2bb86568bcf 0x1ab621186111951))) (q (q (w 0x17d405782ed1999 0x1c0e0778b3a815f 0x177a1b6c4b506d9 0xaea131c59f04c6) (w 0x2832147c373051e 0xaee57a80ef003a 0x1d621b9c4ed0e7d 0x2ac0c9477997ae)) (q (w 0x2ae182814d0692 0x1f8e45180ed1181 0x7c20d47fd921e 0x14843718e0c903b) (w 0x1cc4a9482f8a4e 0x1c442218db2932b 0x14362868a6a9497 0xbfc18f83390f11)))) (q (q (q (w 0x9a416183488673 0x52134c711043e 0x523c4c4cf175e 0x185c30a84a7165a) (w 0x25343c48636894f 0xbfc28386ff0e72 0x129a3c4c7110bf2 0xce40698b970632)) (q (w 0xde439c837d0f12 0x1c4428386ff1622 0x9e219cc2ff0bf2 0xce42fc821f18c6) (w 0x9e418c8e0086fb 0xbfc0698269068a 0x1c442fc837d0672 0x185414e832284d3))) (q (q (w 0xdf41348e4303d2 0xbfc2fc87110672 0x88c212841284d3 0x17e438886370c6a) (w 0x1b1c22d429d84d2 0x109421084130c26 0x9a42fc829d1496 0x7a434d42698c9a)) (q (w 0x2b2c0f48c12853b 0x10ac309433987c6 0xa5e14b84b086fb 0x1454288857d0021) (w 0x1604703442b8a0a 0xc1451b44a78aee 0x12ae07d84aa8c2b 0x38ea347c4210d1d)))))) (q (q (q (q (q (w 0x1d1c3a5869b86c6 0x2d7429182ad0dbe 0x2bba3c4c1111aa6 0x2e9a4a6c0430082) (w 0x38ac3be4a3781da 0x1cdc7584a6b8eb6 0x338c4ea4aef8de6 0x388c19a4b118386)) (q (w 0xd4460c4b318666 0x1b745588774966b 0xad45f44ab18e42 0xafc1124b3b9346) (w 0x18e426a871100ae 0x5340cc40578c6a 0x2d9e2c18e0889ab 0x2c8a5bbc5b719a5))) (q (q (w 0xc240a94b238202 0xc261e8879682a7 0x33923cbc3a719fd 0x1cd43d34b7b8b02) (w 0x212609388488f4f 0x2372589c5091625 0x194c0ab48dd8cbe 0xece28283b282af)) (q (w 0x1fa219cc3d10671 0x19bc34d43d18e1a 0x180e29d86028d37 0x3b32117c671045d) (w 0x9bc71847e98dd6 0x284e3228a1296ff 0x2ca25c5c0e71e09 0x190c1764b298a76)))) (q (q (q (w 0x2cce3ed8b3285db 0xaca057c643015d 0x190c4c042b381f2 0xbac59c4b979316) (w 0xa4610c829107c6 0x389259cc3851b05 0x12a25d3c3e306a2 0x111a14bc68d052e)) (q (w 0xc1c0a84447883e 0x1861ef806082a3 0x2ebe45988d91a99 0x2f3e4c086491209) (w 0x341a528ca511551 0x168c28b4be18c66 0x300e6db886908ee 0xe3c6c182871515))) (q (q (w 0x25ac68d896c9813 0x4447718928982f 0x24434a84b09833 0xd2c1f183408963) (w 0x17fe2ff82388d2b 0x2d1415a84b9045d 0x30ae4d18be90bb2 0xd961b283630665)) (q (w 0x251a1b9c08f06e5 0x1c4c495494781f2 0x30d625d8d9c985f 0x57e0af81611389) (w 0x58625c84b717d1 0x188225cc129199d 0x1cc482462186ae 0x2a962d88aa4986f))))) (q (q (q (q (w 0x24141ae866d1209 0x9dc1ac87509893 0x173c19a89d105e6 0x2a7a13bcc490402) (w 0x259c382818d09d2 0x22c413b81070222 0x9dc237898a84ef 0x9dc771893284ef)) (q (w 0xd66037889084ef 0xbe4065836f180d 0x19e43d987810eee 0x1aa46848021050e) (w 0x197c212436f8bea 0x10f40768851123a 0x161437c8ded119e 0xfbc2f28d250aee))) (q (q (w 0x328a1f7c0e30ebe 0x2a822f2c5050aee 0x266c1f7894500c6 0x267a1f7c96704ee) (w 0x2c9429387611a1a 0xfbc5cb875197e6 0x14f4088861d085a 0xfbe4b382771336)) (q (w 0x18745cb81110ea1 0x1d4613b899b0a7a 0x16c42f4819f0469 0x14f408885050aee) (w 0x8d627982771336 0xcdc52b82b50f99 0x80441681c90a3a 0x10644828609139a)))) (q (q (q (w 0x237c031845d137a 0x67c46781370276 0x264c4f085ef0b0a 0x26042fa811112a6) (w 0x14f430e8b970d2e 0x13cc3a882771336 0x29442688dec8bd3 0x2414335845b083a)) (q (w 0x8d42f48597139a 0x8d613b899b09e6 0x10842f284e91b75 0x8d64b383ef046a) (w 0x7961ab81e303c9 0x4ec13bc1a71121 0x27b21f7c06300fa 0x176c2cf85e98c4e))) (q (q (w 0x28322edc53b0222 0x233c23f891d0e06 0x254c3bd801b0346 0x36b23a8c3c70fe6) (w 0x13f43f985250e5a 0x4441948751078e 0x2472194c2070a76 0x35442cb89bf1be2)) (q (w 0x167c4cf83db0222 0xca2396c1111aa2 0x1e743a843298b32 0x241434b81110652) (w 0x1aa2194c5db040e 0x26042fa86050152 0x4ec031824f03c6 0x233c0d1866901ca))))))) (q (q (q (q (q (q (w 0x2a2c48e835708fe 0x7e4194836305d6 0xca648286970222 0x2d2c2cf82f90ea1) (w 0x178c15a8b5d066a 0x241434b81110652 0x1a5e08883368653 0xca648283290e59)) (q (w 0x4f2396c66103c9 0x1dba1acc4f706b2 0x25323a8c7350b86 0x2c74506475f807e) (w 0x66c0f747b39516 0x1a3c793807910a2 0x262c5e7842102ae 0x267a03cc9050c8e))) (q (q (w 0xc0c6608709155e 0x317c49988510aae 0x17e41348425108a 0x55e282842d0842) (w 0x1904210807908c9 0xd6203cc4f7179e 0x24742be88cf01da 0x3c9c01b81ed11ca)) (q (w 0x13846f685050a7a 0x180c499419b888e 0x69c0cd81ef04d2 0x1a3c79384f312ea) (w 0x262c45880791122 0x66e5e789050c8e 0xc1439c85051981 0x11459682791bda)))) (q (q (q (w 0x111c34785f90e22 0x1e4301889083db 0x262c0f689331162 0x19045e789050c8e) (w 0x17945218dec80f3 0x111c0cd807912ea 0x262c5e786410842 0x2e9203cc9050c8e)) (q (w 0x10fc2fc8ca903da 0x1e44b3819b8e1e 0x19045e786471316 0x165c6944079920a) (w 0x1384359805703f2 0x2ca44ba40579cae 0x44402b8ded0bca 0x259c22388b10a7a))) (q (q (w 0x267c0f689330336 0x239202bc5f91a7e 0x335c01b88cf0afa 0x25d40ab891d03de) (w 0x14f408885e50a0a 0x111c45889331bda 0x259c793868f03da 0x15c21f843b0886)) (q (w 0x55e59e8c1280af 0x11720cdc1c51e4d 0xbfc52e41ed8996 0x21440288b1e86b3) (w 0x109c14e44cb8612 0x109e3218d08853b 0x1a2609b86890279 0x22e447785971bf9))))) (q (q (q (q (w 0x1ce6227891d0ade 0x1a7a4a6c65317c1 0x152214fc29f095e 0x35dc6c144af836a) (w 0x57431d45498d06 0x159454885dd138a 0x2cea34fc59f0a72 0x2d1450849bd8b3e)) (q (w 0x2b9c5b44a438bea 0x261c4344a57961e 0x70c144836510d3 0x1d2c3a38b1113aa) (w 0x49c55889131212 0x174448b83db14ae 0x10b458781071136 0x247c38585030a5a))) (q (q (w 0x79c41889150072 0x17742f084b70cba 0x247c2e889f50b92 0x1a4432e85b30072) (w 0x1a24404881c8b67 0x17467158c5b15e6 0x32ea214c4290a31 0x145a32ec6f9189e)) (q (w 0x2054433859f0e46 0x187448589170f56 0x24742b585650e46 0x293c48d853d02e2) (w 0x293c48d853d0bba 0x1a6c3a546918b3e 0x23ba34dc723090a 0x1efc098820f046e)))) (q (q (q (w 0x1fdc293803d0916 0x30d4438827f050a 0x2ccc78d8c770786 0x242c48b838506c6) (w 0x268c0cf853d064e 0x22e44b18a4f1236 0xa0c107823684ff 0x1fdc3e287bf050e)) (q (w 0x3aca107c3c30fe6 0x8dc11e81c518d2 0x8de4778a4f1236 0x1a1c0e786491b45) (w 0x1f4441b877b0f72 0x194c13941cf8fa6 0x73c167823703f2 0x43c098820f04be))) (q (q (w 0x19fc2a38c350a4e 0x15942b5827f1b06 0x26f44d1869b0ac6 0x167c0d181a710f6) (w 0x242c19386910c3a 0x14f40b8891d122e 0xfcc4778a4f1236 0x1a6c2b2856b1502)) (q (w 0x68c61689bd1346 0x242c48b859f0d22 0x5c448e853d0c3a 0x4c648f8a4f1236) (w 0x2aa20e7cb811221 0x1c443298b2d0bf2 0x160432b86b302e2 0x73e48881cf08be)))))) (q (q (q (q (q (w 0x73a0eccd3303b1 0xe448741318262 0x4c644d891f0262 0x4c40e7c65307a1) (w 0x83e2b78cca8263 0x8de13c8aab1531 0x5aa11ec5b31221 0x39b20b5c70d024e)) (q (w 0x124c3a3427f8036 0x374a1f9c56b0bb2 0x16cc48746638cc6 0x167c331891e8d23) (w 0x17742cb85b3121e 0x27d40cf85e109ae 0x22e4227891d0ade 0x198e527891b035a))) (q (q (w 0x31c3be8d6517d5 0x3a4c74a85f505da 0x197c47789130eb6 0x15bc2ee86630cd6) (w 0x245c227891d1592 0x4c448a83271216 0x67c527891b13ea 0x22e40d8887b1136)) (q (w 0x13dc62940c7835a 0x32ec472466385de 0x1aa4489865f0842 0x3a542e880e30042) (w 0x191c331887b034e 0x64438848b11de 0x27d409889151216 0x15ac2b18a4f1236)))) (q (q (q (w 0x15bc44d88b912c6 0x60a3dcc44f123a 0x13ac43d818386e6 0xf2c4778de51d2a) (w 0x247c386816502da 0x148425986df125e 0x1e1c7368c2108ee 0x245c27185470f72)) (q (w 0x27d409889151216 0x158c0638a4f1236 0x226c45c85650ad6 0x4c6227891d0ade) (w 0x167c48f870d02c9 0x15bc45c81310b2e 0x3152098c44f123a 0x374c1728721156e))) (q (q (w 0x167c48f870d0c5a 0x113c48e80c70b2e 0x5944e7416d8262 0x1a7c59943738e1a) (w 0x58439183f30e96 0x2474193890b122e 0x246c4fa85d9089e 0x163c0c147b9949e)) (q (w 0x68c0d388b910f6 0xdcc3a88de51136 0x1ee448f870d1bd6 0x5b42ee85d909ae) (w 0x293c48d89f50262 0x31e34880c707a6 0x31e06384af1221 0x9600f8025047d))))) (q (q (q (q (w 0x341c0f7845f17a1 0x197c3478f270c66 0x2424686889a8263 0x1974288416d818e) (w 0x108422d846108be 0x4c448a816d085a 0x246c4fa89130cbe 0x16cc487891f149e)) (q (w 0x18f43a88de48263 0x5b61ed8deb0e12 0x1dc42cb89cd1135 0x5b448a882d0d42) (w 0x2424527891b07b6 0x4c42d9890f018e 0x4c648f88ef1222 0x2a020b6c85d1229))) (q (q (w 0x167c55789cd186a 0x284a0c1cc2d137a 0xdce6408a810402 0x242c48b81831135) (w 0xe4487859f07e6 0x27d439180c71212 0x243c34f8a4f1236 0x245c527891b0072)) (q (w 0x4c6488813111de 0xaf439a85c3012d 0x35f467782251bca 0x192432080c7123e) (w 0x7bc00684470bf2 0x191c48a868f1e4e 0x24740988eb311de 0x25e527891b089e)))) (q (q (q (w 0x167c37784f90d81 0x17e44878097076a 0x3acc0f389150842 0x247409886410c8e) (w 0x24444fa88ef089e 0x226a04bca4f1236 0x243c06389091652 0x25c33589110072)) (q (w 0x4fc2ed8d288263 0x4c448a889b0222 0xe4487859f13ea 0x246c06389091222) (w 0x139c3d24039949e 0x10b4217816c8263 0x4445ae852703f2 0x31c484859d1136))) (q (q (w 0x246c01c891f13ea 0x22e209fc911149e 0x60e072816d9bfa 0x25c116890b1a32) (w 0x6c09b8039123e 0x4ec3af85dd0b2e 0x24444fa889b0222 0x293c48d80c71212)) (q (w 0x11dc0c1878683cf 0x165c3af81e709b6 0x32b409d81370036 0x25c48589170bba) (w 0x44409f8039123e 0x242448889f51136 0x146c4f9891d018e 0x1e2209fca4f1236)))))))) (q (q (q (q (q (q (w 0x245c09f85d50346 0x242448889f51136 0x146c4f9891d018e 0x5b209fca4f1236) (w 0x17642f085970346 0xe448f8097027e 0x246c48889f51136 0x9346f2413f949e)) (q (w 0x21ec6f58dfd0262 0x24440638a4f034e 0x247c1e5889b012e 0x1ce43ce41318072) (w 0x4dc00d875f1842 0x15bc45c81310276 0x242c44d8111027e 0x8b44fa80c71212))) (q (q (w 0x247401c891f012e 0x293c48d851b13e6 0x8f448740399222 0x14c11540398072) (w 0x19840ef825104b2 0x2e0401c409785c2 0xe45c88656818f 0x35cc5ae4039818e)) (q (w 0x9c457040c78222 0x4c617583ab136e 0xaa209fc1fb0bfd 0x192c364416d8d6e) (w 0x60e38486b10bf2 0xb1c1778adf16c1 0x7ee565803883cf 0x5b2112c4f31299)))) (q (q (q (w 0x27845bd87710aee 0x8ae5c7803882db 0x20211ec4f31a79 0xe2040c6831aee) (w 0x125c55e424d8756 0xe43fe8a6684a3 0xb861c28acb167e 0xed62d785b90551)) (q (w 0x27a40ab80fb0995 0x2142227c2eb151e 0x2a7459e80fb0426 0xcd4178831d0642) (w 0x22c4088872d03f2 0x117e0f1835700e6 0x2b2c4868a1d1009 0x114402e449786ae))) (q (q (w 0x1ec31c8851108a 0x125c20782150d6a 0x19045cb82eb149a 0x684448405d86ae) (w 0x2984031807d0276 0xbac127440f8cb6 0x25d419483ef038a 0x44422f823500ba)) (q (w 0x22c429e822d0a36 0xcfa127c35700e6 0xbfc3cb83e31cc2 0x93c49989e906ae) (w 0x24ca127c0731316 0x1cc0f1845f089e 0x167c6fa89748653 0x12221f7c073133e))))) (q (q (q (q (w 0x2b6c07188910342 0x22c41ab8acb121a 0x113e039847f119e 0x117e10d8215092d) (w 0x14f45ae844f07dd 0x2e9a23fc0731162 0x3a3a257c2ff0f2e 0x2244227862107de)) (q (w 0x40446781370342 0x14f4565890d01c6 0x22c425789330222 0x103c67b444f80e6) (w 0x32e400d819f07f6 0x2d743ce83bd009a 0x14f44a98d510a4e 0x44430e8357045a))) (q (q (w 0x196c577440f9162 0x1c241ec86bf0eea 0xb44207859707de 0x24cc227826f0546) (w 0xfbe039845f095e 0x2d744cf85971be1 0x14f402e85e3018e 0x22c408881f91316)) (q (w 0xfbc12782bd00e6 0x93c0fc847f0652 0x85c24b405d87de 0x93c02e89330422) (w 0x117202ec07307de 0x331a127c5e509d2 0x177c606849106da 0x167c0d1813d00de)))) (q (q (q (w 0x7a45d1824f12ea 0x1aac46789531326 0x22c429e890500f2 0x267c61280e302ae) (w 0x262c029805f164e 0xbfc5e588510446 0x14e1a58acb143a 0x6c44e88e951121)) (q (w 0x14c0f9828d18ae 0x55c458853d120a 0xbfc5e58c2501c6 0x2ed2029c34b1596) (w 0x14c0abc9331cc2 0xbfc1a58acb1796 0xec28a40539266 0xd2c0ab81030642))) (q (q (w 0x1a54377893305fe 0x324a0abc93305fe 0x7e411d42238362 0xa361ca8850849f) (w 0x88c44842bd8696 0x93c031806f057a 0x1e44588905038a 0x88e15c82bf043a)) (q (w 0xc82127c0fb1009 0xbfc10e824f0446 0x14c13781570696 0x3b8c4cd40539266) (w 0xc82029c93300a6 0x4a4673824f1086 0x93a0abc96705fe 0x55c1a28a9719b2)))))) (q (q (q (q (w 0x14c4b385030e26 0x14e499834b05fe 0x27427a8b7313a5 0x2a840d080631122) (w 0x14f474189750912 0x88e294897482af 0x88a137c1370346 0x2b2c18e81e917fe)) (q (w 0x259c45883d713a6 0x93c46788b102ae 0x274a0abc0e30202 0x24140298157159e) (w 0x4c14e8bfe82af 0x274c2db8bbd12ea 0x37c137810706ee 0x88e28d88b101c6))) (q (q (w 0x2ffc4ba85b7161d 0x274c565832503d2 0x49428d88b107ae 0x2dd44ba42238446) (w 0x88c46780fd0202 0x259a07ec8b10a36 0xef445880fd1ade 0x2c1c4aa801281fb)) (q (w 0x14f44ba89671626 0x3f645880fd0a7e 0x3f4111c9cb10a1 0xbc437d86fd0606) (w 0x14c48281570de2 0x1bf4181822281fb 0x1284274859482af 0x14f456b842d08ba)))) (q (q (q (w 0x13e4281855512ce 0x12642e842239162 0x1452137c6090c0a 0xea4016803b0446) (w 0x93c0ab8321063e 0xf1c17c83348077 0xf142cf82010d2e 0x88e03681110a46)) (q (w 0x88a02bc64d00ad 0x237c5ae87f90a3a 0x14c01d828c8447 0x93c0ab88968077) (w 0x14a44b3403b8076 0x22c429f853d12ea 0x14a401d41578076 0x11042108118849f))) (q (q (w 0x2ffc0718101119e 0x2da4458851b12ea 0x146c127897517fe 0x46601d88b1120a) (w 0x4dc15a80e50445 0x2b4c34b85e30276 0x68c08889530402 0x8c4137422392ea)) (q (w 0xf1417886e3066a 0x1b407180e518ba 0x15c4c0813b026e 0x25d40d182231316) (w 0x44403c890512a6 0x799162 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17614035662355989179312936250324959236),(2,2679109),(3,1491011),(4,15369691157),(5,1744450652739608897723787269685252),(7,119860593524869),(8,98966516703367),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,396334361072549893),(18,468412297619251205),(19,9261292448533922095272),(20,7674764372902751207569),(24,8117414157133615939717),(25,17047003262),(26,108313774882957),(28,1474612),(29,76169115852784663645880441),(34,1044962122311065775),(41,1135006623174983734),(43,9298199470568893284473),(46,815244449609097303),(48,77078097640791172657283238),(50,3246771085906328821767),(57,16979533911),(60,23021148721901855636486898011413041980243221651462),(64,309516445619338729477898477585),(66,136904567292102),(67,3837386691972967055367),(74,15101190304),(75,69521684065389335192903849),(76,1139509668617052184),(77,74961075454361527884324984),(79,119861197504711),(82,563017030409265229),(84,490930293943975942),(85,4989982851225372839189438702731408),(86,17114603665),(87,11053788212023593901830770188056120536301184368644),(88,9408947493957323702462),(89,8264789916146993438745),(92,13154820243),(93,67792777960636872757392821310898847776),(94,103366375415984),(97,6936696433976968110220),(99,38387490346313439473090585),(100,9298167939327006572692),(103,2535563663694092707814497113546774),(108,101553347930358699658575888),(109,38085074302354262623354902),(110,15369691343),(111,1108007568553951367),(117,702640713216827416),(121,1365185175439622160390),(122,257522057164262550919165714437),(126,76169374120719643568996473),(137,391843405895991315),(138,391843407506776071),(139,232759326963542596333456113668),(140,76170259564435181627474041),(141,7181353014),(149,963870385950048393),(152,139100570427569),(154,140200082055328),(159,3837170492802037260324),(160,15503843504),(163,1769964135472398363),(168,8080498149338322731155),(169,118210050556051),(171,76169115852784662974767193),(172,562980193548083225),(175,572025874367619093),(176,69827377635407),(177,69826370822199),(178,140204243140765),(179,562979093835128857),(181,17114521783),(182,9408852909568183222358),(183,7637744768020833730696),(184,139103724535895),(185,66526292500535),(192,3800484172986658979881),(193,9408879935012090527912),(195,454892702778335252),(198,1108009218089869462),(199,16980385975),(205,15504023589),(206,9334903782243262800022),(215,9335092931772841107481),(217,15973294225),(222,14647264289761727758386),(223,216060880781411),(224,1121518367435563140),(225,544992186539229222),(229,238718270792957957),(231,17114652855),(234,10773132750418941878293),(235,2028404386586195586886435954900998),(236,17281992349588074248921233700893540356),(242,1044961019779424422),(243,529891836246236688879827886105),(245,139646433239129),(246,981893583572369541),(248,11145132065717905004778349907746407223985650868230),(250,29140346839060),(253,12685000756),(255,2150098843603716459575852614696964),(261,262460819745340580137078677510),(262,10847144907794660253702),(263,4612122915975123410969),(272,1008926177124458592),(274,17114652897),(277,125906632122420),(279,4095636594410358423596),(282,76170628634393304195588121),(283,77077544414123640489361580),(286,1035951623716241577),(288,120410617389204),(291,140204713099453),(293,896314743211597958),(294,16980090932),(296,68727664648261),(302,544996034964398118),(304,574473998380517170498087870489),(305,4685909892270431789088),(307,37782953708079925550268453),(308,127008962437301),(310,1806001728584532012),(311,141574248130451230265008907234256777060370),(312,8412562077158187901096),(313,574474000446755190729370959959),(315,9297807599672186118169),(316,12483674284),(318,127557107581101),(319,144296839210558407372839836641161501655058),(320,1026940575633997924),(325,140204712779959),(327,12819341489),(328,8560329682882506694825),(329,571987392802971689),(330,887265758219247657),(331,69219120677191388044361896),(333,1139538264443289768),(335,138554371768461),(336,76471494859125663271723153),(340,981902380337037398),(343,30239925592079),(345,120960037658771),(349,3246874684091592286213),(352,129757942767783),(357,544994385696464934),(361,1044958823038181559),(362,9150611998933997396054),(365,936844940499099784),(367,14765432979),(368,963874235783757879),(374,299612623073600807260307791879),(382,1031438677770051719),(388,100617059377302),(395,262470492332655769768214151186),(405,1004416529646256264),(406,3246874677494522519559),(407,31434395847454166983286789),(412,125906900672693),(413,17114300561),(414,16712007863),(415,855785096552431766),(417,9076626847213796294806),(419,1107989974220185750),(423,986376289861664908),(426,9371990951015598104741),(428,7932928714644005372054),(429,1135030266232430748),(434,33539064520726),(436,441397847553171511),(437,563007134804353069),(438,3837386686477556654159),(439,9683608126280673479743481142049248843134893465606),(441,1416248423091927156538183912380439050125164585),(443,1108003719927685270),(445,7932928714643804070023),(446,8707908163813708087502),(447,8523364110746998505560),(448,2089209),(458,101167217836179),(460,74357424264358147300638888),(464,103915996954781),(465,1010196854899879905402200621122),(466,139100905914525),(473,137453853434013),(474,9408852910117939150934),(475,138003139313814),(477,1135011022027219100),(484,12818825270),(485,17114554525),(486,4058752127205888040982),(487,17114325164),(488,140203303690423),(495,140200551833772),(496,17114456236),(497,12819292332),(498,139103522553884),(502,139650258681976),(505,4612235510914550005837),(508,1137457798975235725733048091280235451706916868),(515,80273342496835),(517,129757741392036),(518,127557309071495),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(525,178125984538628),(530,1044961022799421573),(531,544994935452770372),(532,120960037585029),(533,120409678053511),(537,1468220762757849094),(538,1468229558850871302),(539,118211594346631),(546,9076816020391130185906),(547,15504023757),(548,62870636630565721706995752),(549,1040449725516660871),(550,1035945575865442438),(553,2150098843603716468584700197396484),(564,2040023),(565,140204712566957),(567,2040039),(570,140204511772894),(571,15053020595190753755202),(573,112709740839044),(576,113809252466820),(578,69827377856604),(579,120406322233476),(580,4464503909244010176532),(581,12282306695),(583,114362968227976),(584,436900846807654432),(586,27808282570471177405546516),(587,9297974260351022186620),(590,1148554258850832504),(591,1076480171736342663),(593,7563957791726800871560),(594,896308142047813730),(595,1013431426019033128),(596,15369609380),(597,99515802632216),(600,8117504253867792375965),(604,7932955736241568268423),(609,314470018906910242585411444806),(610,14765711556),(611,8560325195776425787526),(618,8191210155471317213326),(623,986406527840714899),(625,3800452665933490757639),(640,140202632208565),(645,140204712845519),(646,9076816019291618295955),(651,13503588686185123004494),(663,122060220711062),(666,932341890627543180),(667,120960306020489),(675,423386749323124755),(676,4686036001857030864941),(678,269902968788186869195566759980),(679,9150553446643296927864),(685,4464548965584470278169),(686,127557241962632),(687,14698111124),(700,2576175541247500678897031730069529),(703,1139548159376588957),(707,70125372175873871241322566),(708,1013431975707672733),(709,140195182403647),(713,139104731455671),(724,311992929976338370547801489474),(725,15369732311),(726,7674696802964213997708),(742,628941247698974383220416757902),(744,1785067469660319174095434340835346),(747,3837377657284981891077),(749,2576165632589140982024365513433113),(753,4058752127205888016406),(754,15369773275),(755,1148557009710989532),(756,314467903286725916983751401494),(758,8560226106688281059493),(763,544994935452770340),(765,15436906723),(768,31435797894589808457883654),(769,3579060193706555678737),(771,9224227824150620070045),(773,16980222109),(775,1112492474403037317),(776,968382234062151812),(778,860288146155643045),(790,140204243140780),(792,4058752127206894788649),(793,17114652849),(796,1071984270166769830),(797,38388006936216147407044636),(798,17114652877),(799,1139538262832316561),(807,619037123143232545581431955590),(808,65965089389670053909351535265074847765),(812,1139547059999326328),(814,70126147096801536703266953),(817,10738606215),(820,3579060193705750372372),(822,16711614633),(827,27204004155144888637243396),(828,722988418740655753939327975428),(829,26599578080272880341557270),(830,144296838723706290810587421937615168020501),(835,1639370194458083372),(836,1012661551713503315652331642900),(842,9076622342514657296550),(845,38388006873148707509223452),(846,17614238568165740544017971682778382365),(847,314474553374939047716721451060),(852,468430992873914404),(853,12282405021),(854,127008023027895),(855,1648386740299874350),(865,4058752127208975163439),(866,8818593109312047186060),(872,71335183677961894102401192),(891,16980025513),(896,549493036447842323),(897,14499438108649850052614),(899,136905774383158),(908,69825297080375),(911,1112493574183149725),(925,1144052860663316666),(927,936836693155217543),(928,67793163348703774077333719437120110609),(929,14430101639),(934,4612235513113438691357),(936,140204243116222),(940,8301971678658546483336),(941,3246811622151735681029),(952,140203706269886),(953,76170886965428710171607197),(955,1751936540138848260),(956,8301971684156104622216),(957,1769950938648330244),(958,1787965337157812228),(959,9298230997419579277484),(960,1751958533056086060),(961,1823994134176776196),(962,572024229395554366),(963,1842008532686258180),(967,4575283464424686755886),(968,3246865670295267778565),(970,3285261),(972,990895282853224595),(973,12752224401),(974,423386749323370515),(975,299612320325443395514253123604),(976,131406069620886),(977,968378385771700374),(979,140202833830071),(980,139104060145843),(981,4686022487208985485344),(982,3219739),(984,3350817),(985,262463237633904823839481896966),(986,1121523861839069224),(990,16980107453),(991,3285287),(993,3350823),(994,1769972931565568044),(995,262462330902642123870004674578),(996,1783483730447679532),(997,14429167637),(998,1819512527466643500),(999,1842030525603495980),(1002,463926292258414633),(1003,3285297),(1005,8523702366),(1006,14352044320389790793794),(1007,486445391383175204),(1008,14499618272979467206722),(1009,963856087936049173),(1011,563007134804615245),(1012,9335183032362355581100),(1013,37480611392548597035008028),(1014,1843357),(1015,468430992873545735),(1016,1144045712428376238),(1021,3350847),(1022,963869286773473301),(1024,104466222391441),(1025,3252549),(1027,101166949335197),(1029,12282405024),(1031,3252551),(1032,3318087),(1034,14942340130748496445506),(1035,1824007332880343058),(1036,14610298737421724516418),(1037,1787978535861379090),(1039,1837518131762454546),(1043,1026879545892315177),(1044,2990417),(1045,14094540948),(1046,495452590638030889),(1047,5963285946135070703064830202789928),(1048,15503966423),(1049,3246811622151467204625),(1050,69820152100722944894230553),(1052,269902968640626434001976442908),(1053,1507485),(1055,3318111),(1058,109413554888838),(1060,118209849516210),(1061,80273342496875),(1062,756685010740740136),(1063,1026900988382969956),(1064,1134987379439861884),(1066,1143994578694602878),(1067,1044943978355630216),(1068,58830852235300),(1070,140203236311206),(1071,963850593599782998),(1074,819735405523927094),(1076,13540410107939457957927),(1077,1035908187637710950),(1078,80273342496792),(1079,1008886589873487968),(1083,2576118587844780141161545656901636),(1087,16980418748),(1088,657604719426961424),(1093,127008492937426),(1094,562979093835259945),(1104,4612122919274195165201),(1110,17614096554156082120614521895129235460),(1114,1035953266741813289),(1119,9076798001589674623108),(1125,13503588675189469765710),(1129,9150242661430939549736),(1130,1108003719121903763),(1131,454893802491289620),(1132,140203303493808),(1133,3984965149811403989012),(1134,15369609392),(1136,15089733919008555704326),(1137,4464575992129231691817),(1138,125908847050900),(1139,999908529421893767),(1140,178128199131145),(1141,3911173669917072728105),(1142,463926290647785513),(1146,423388398658183190),(1152,68723436593188),(1158,99517480640660),(1164,1013431975908999325),(1168,17114521807),(1169,7268503610982702424105),(1175,572024229798355023),(1180,3837377668281373466665),(1182,2150098844208105591415719610859524),(1184,2150098844208105591414070947512326),(1186,15369773192),(1187,14765236371),(1188,4706090994732200541057700115832854),(1189,1117012568181407864),(1192,1116972980930379896),(1196,32039854985043497856811012),(1201,12282208403),(1208,4464575992130506661895),(1214,3837377684774584492037),(1224,15089828501747556081668),(1226,68177841807427),(1228,68726724976693),(1232,3800466176732373336143),(1233,69827377741886),(1234,1108007568822427798),(1235,68916667739741308687400985),(1236,1148536116574019782),(1237,4612122919274195558432),(1238,1416241616446957777358985134688689933623803908),(1239,16980385952),(1240,9408668240540568223894),(1241,67624126308374),(1242,110016935620930912435929147),(1244,423386749323337750),(1245,454892702778163205),(1246,572025878663061551),(1247,34088551882774),(1248,572007186361409558),(1249,1148539965200285846),(1250,69827377725500),(1251,123709488226454),(1252,14094073989),(1253,14094344325),(1254,36573806496007914122453017),(1256,138549270642784),(1257,1564844),(1258,495453140528439366),(1259,140204712886460),(1260,136350247354464),(1261,2039992),(1262,9408695258289840373905),(1263,262472306053458114634320543810),(1265,3579064709400207007761),(1266,136354073288824),(1267,7932847631706153353351),(1269,139103590695108),(1270,4685968442364189663254),(1271,1062975421309026473),(1272,101708449775640),(1275,138003474841748),(1276,104466222612649),(1277,572013781216305199),(1278,563000534513369133),(1279,75264081897717705106325636),(1280,3579082729849251635217),(1281,8486529217774857560160),(1282,1112492474403037332),(1283,8117035822322813411369),(1284,32989308690452),(1285,262469283111634195767028449286),(1286,30240126828564),(1287,3579064680812099280904),(1288,38387896273771601955930159),(1289,463926289976598566),(1290,262470492037476332793191841836),(1291,140204712460328),(1292,16711868600),(1293,3837386660635610390535),(1294,103366442524819),(1295,118210855846020),(1296,140204712960188),(1297,139104999932085),(1298,14765711508),(1299,1148519072331612183),(1300,101167352062087),(1301,671084725137514504),(1302,1139538263033618577),(1303,463901001544704022),(1304,2150190453584585897409895756611588),(1305,139102315061396),(1306,127557107761288),(1307,3246865663697728184328),(1308,123709823385745),(1309,135254360342663),(1310,13758603411),(1311,3984965149812410785837),(1312,396364600662237203),(1313,172883715232398104363020297572664717205548),(1314,2150170653798176453410861072367660),(1315,69825498669118),(1316,15101173920),(1317,1044962122311065735),(1320,9298230997419579539653),(1321,1013424278723928224),(1322,9224371956933029240979),(1324,98531513050719486512644174),(1325,2039977),(1327,4464548966684451979286),(1329,101166412513416),(1330,563017030140600349),(1331,32989040254996),(1332,454896551270359060),(1333,8052334516393199116736534071681042),(1334,13758603412),(1335,127556502822921),(1336,121508719468666),(1337,127558718603428),(1338,15570935944),(1339,34088551882790),(1340,33539064520742),(1341,68725651243059),(1342,105007051849766),(1343,13540387581146570522690),(1344,274854729019115366590001463342),(1345,1148557009711120606),(1346,119688342092277903713206338),(1347,468430989786751023),(1348,130300517498940),(1349,32989040255012),(1350,100067436838928),(1352,572007736318550042),(1353,139102919516317),(1354,123709823770784),(1355,9076626847213997441172),(1357,3837377660034230853670),(1358,828761849185247365),(1359,15101255888),(1360,4464503909243540373512),(1361,96767761178685),(1362,15101288608),(1363,1144034165945630846),(1364,9298230997419579539660),(1365,140204578291884),(1366,3468384250458058186777),(1367,4685909891719534927897),(1369,12349472925),(1370,118209782366374),(1371,103912238432348),(1372,3246811622151467221009),(1373,119989946348879154363678798),(1375,1031427681043259561),(1376,14765555733),(1377,77078319289972425367978132),(1378,4685909894469522219040),(1379,139102986404000),(1380,4612122915974922108945),(1381,12685058222),(1382,56825896815999337094086801),(1384,4612122919274195189789),(1386,69825297104947),(1387,3247018815225137127449),(1388,4612122919274195165209),(1390,127008962699430),(1392,1523889),(1393,855787295642878097),(1394,671084725137514518),(1396,1148557009711120574),(1397,1121513967375269942),(1398,30240126844950),(1400,1044961022799741061),(1401,26599172247387013847777286),(1402,3246865665346995552261),(1403,9150292207624044707960),(1404,62870636653085369849487502),(1405,563000534983155732),(1406,572025878662783005),(1407,9076653869361651695667),(1408,125908846616709),(1409,9371909852130196578344),(1410,3247018800378709876743),(1412,1040432681274720431),(1413,8117553784115428565140),(1414,999887088206897294),(1415,135254830145686),(1416,906210194384796718875747663942),(1417,1108009218089869447),(1418,553994437119369286),(1419,139103053660188),(1420,553991138517237782),(1421,14430011540),(1422,262463237855265752723526688774),(1424,130857454641328),(1425,86321663098932),(1426,33249297426088779860983830),(1427,140200014946439),(1428,70126220505421030774726681),(1429,1148521271354851497),(1430,135255434215631),(1431,123708347285640),(1432,88859811125191751070040070),(1433,2576175533086661015109635825705014),(1434,1107986125593895081),(1435,118210789040275),(1436,103912372674668),(1437,69827377741871),(1439,12685000861),(1440,99515802632220),(1441,2804215876716876439558),(1442,314470321470415540720478142508),(1443,3837386686477556441095),(1444,990907380098572422),(1445,47832447107091),(1446,828762948562559121),(1447,17114603677),(1448,139103724937380),(1449,139104999669869),(1450,12617973920),(1451,1035950524204638342),(1452,4612140932571314167849),(1453,140201759989950),(1454,3468384250457051414553),(1455,13154549853),(1457,12617973905),(1458,8781505959783715618961),(1459,139103053660256),(1460,15369691284),(1461,9076626847213527859350),(1462,3579091737048506376209),(1463,9224227824150620029085),(1464,1148519072331612326),(1467,15101255863),(1468,8117414171977224265876),(1470,454896551404675113),(1471,70126110077203803356389545),(1472,1843420),(1473,2072801),(1474,127008761372838),(1475,2150190453584401461496005454520324),(1476,9297861653862831333392),(1477,29139474259987),(1478,14429888645),(1480,1843407),(1481,495453140528439334),(1482,8523251547150365376687),(1483,9298194966416557285481),(1484,3726481021160122458137),(1485,1801492083522560018),(1486,140200014946454),(1487,1071978770998018193),(1488,135254360342735),(1492,8191210140627708829838),(1493,562979092895604761),(1494,3579060193707361017881),(1495,8560271147081996943384),(1496,16980091054),(1497,1148553160883159219),(1499,69827377872958),(1500,16980418708),(1501,127558449938628),(1502,135254628819094),(1503,1130533264211607716),(1504,16712007895),(1505,16980091057),(1506,139100503220384),(1507,16980345006),(1508,127557309087877),(1509,846777897163571333),(1510,4612172464368527310884),(1513,8560320673483221794948),(1514,122060220211335),(1515,12483698833),(1516,69826371084375),(1517,14647012062339038109700),(1518,2040054),(1519,1044954973471834245),(1521,563000534513254429),(1522,1148517422460141725),(1523,9371914363979785339006),(1524,69827377872990),(1525,25994340335139282386731012),(1526,67294276875113889915846157713799266308),(1527,66498484090639526938181777),(1528,17114833101),(1529,3247018808627530489881),(1530,968371786755506323),(1531,118209647976595),(1532,936844940499099788),(1533,121509860581509),(1534,17114800360),(1535,8412530502476195242009),(1536,31435871780665638412476448),(1537,1010197459362812227416389943362),(1538,14429905077),(1539,34088551653395),(1540,572025875844210733),(1541,144296838723706290810476723457673614475268),(1542,4685909893919765954589),(1543,454892702778236933),(1544,468430992672694351),(1545,103366375415972),(1546,77078171589914098054824056),(1547,69521647351997886754103337),(1548,9187505424403817242647),(1549,36573585135079029607907335),(1550,140202431144134),(1551,140204712902871),(1553,262474118076930293647676858374),(1554,103366375415956),(1555,2576128491667288936085707345477676),(1556,120960373399709),(1557,172884213550897370840120766603511359553580),(1558,572025879535558743),(1559,1112515566226948150),(1560,3837386691973973729321),(1561,3837386693623241170985),(1562,69827377619015),(1563,756672915240050728),(1564,140202162667727),(1565,16980304077),(1566,120960373399685),(1567,1117015317564457080),(1568,1139547059596484728),(1569,3910970979345934680080),(1570,69822679752751),(1571,140203236507838),(1574,7674638256169058181253),(1576,1067410293204492356),(1578,140200350449824),(1579,846777347407741088),(1580,136905708314808),(1581,342311506240749574),(1582,68915560935102388437680260),(1583,120960977502356),(1588,129757876101284),(1589,824251100920053800),(1590,135254360244374),(1592,14899929223),(1594,16912310332),(1595,32038784983802034472189980),(1596,815243901531111464),(1599,8389484636),(1600,2576128490155799620174094440783916),(1601,16980336836),(1603,17114833053),(1604,855787295777161361),(1605,170161456337575601869779096912309474443270),(1606,6571768138067424754081498210271257),(1607,563003834994483255),(1608,631425591438986674478075052180),(1610,68725651243067),(1611,68725651234845),(1612,9408965508355497582782),(1613,76773541869103828330864680),(1614,1117010915222388856),(1615,69827176046639),(1616,468429892825489444),(1618,1035925232349929606),(1620,15503909014),(1623,15101313184),(1624,140200350449821),(1625,3910970979345800421392),(1626,2039989),(1628,252559716987521837668862312452),(1629,70126147096801536703266948),(1630,127558449922184),(1631,15101173908),(1632,9224480049372071608498),(1633,8486529194685113376822),(1634,14765670533),(1635,32039854998555396720312336),(1637,3579082729849251667993),(1638,262463237744553761983627837444),(1642,3246865665347264126998),(1643,3579064696205866115094),(1645,140202632265903),(1647,562980193548083220),(1648,14765236357),(1652,9335174033409303806120),(1654,8412679160296561352741),(1655,1148545463832297679),(1656,752158319288533062),(1657,224305472905220),(1658,140204511650014),(1659,103915996545052),(1661,572010484896292931),(1662,549493036112338997),(1664,67074706038837),(1666,140202833731774),(1667,1148545463832150192),(1668,486445941273698372),(1670,631380855907279564341925830681),(1671,2150185501824502583400235148558340),(1672,1071984268623061157),(1673,184724061036560),(1674,262474118076966323544475885574),(1675,122106193731488467680346156),(1676,19948751844240868136501252),(1677,463926291520200745),(1679,544991084745760809),(1682,15369650324),(1683,1026887239990681641),(1684,3468384250457051414550),(1687,468430990592106537),(1688,16980590749),(1692,1035947774888738918),(1693,8523251547150365376678),(1696,1008926177124515936),(1697,1148545463832068262),(1698,262470492037476332790507159556),(1700,727940178971584252433408524294),(1702,119860593524760),(1703,99516138307731),(1708,15235514516),(1709,563017029805056045),(1710,3247018815224130453511),(1711,122060220588179),(1712,26599578012717786016751641),(1713,8560118009301034123397),(1714,119687567288493311217205314),(1716,7748515297857360601148),(1717,120960239321221),(1718,1022421581635739802),(1720,391847256133115929),(1723,468429893160902701),(1724,4464598510126361813012),(1725,572025878663061566),(1727,140203706294462),(1728,1112492474403037348),(1729,69827377856572),(1731,21104030009139818081447655068085469228),(1732,454896551270432809),(1733,4685909894469522219088),(1734,554003234286264358),(1735,20771337609745775615891122542405337132),(1737,468430992672546863),(1740,8295760570141204126053177307054084),(1741,441403896880578610),(1743,4686035993059998187599),(1746,3837138962656105013265),(1747,31435318328795581733175303),(1748,1765480327390117934),(1752,127008694124740),(1754,29319698144455138075713561),(1756,4021858607171692167176),(1758,21103644531929143198848045331077283846),(1759,463901001746030614),(1760,69825297096763),(1762,140204713033911),(1763,139103590449316),(1765,16912310364),(1766,68726725247027),(1767,238715522013962260),(1768,140204511649982),(1769,140204511576247),(1775,98530332310453589293457414),(1776,101716972716056),(1777,10805313560),(1779,855785096552431751),(1780,981897982156128310),(1781,2089167),(1782,1135026966690889852),(1785,2072733),(1787,10805313564),(1788,851280947035054247),(1789,140203773001885),(1790,140202632093853),(1791,140203639218367),(1795,981897982156013608),(1797,1148557008100360373),(1799,563000534983155748),(1802,95669055627419),(1803,810733704968315012),(1805,1148547661311639727),(1806,950363987329343654),(1807,130856984641705),(1811,100066363441206),(1813,3247018792682598375431),(1814,1008906931979452512),(1815,490925348289396781),(1817,119688342092259209330933804),(1818,104466222629024),(1820,1116993323036344440),(1823,1107989424464371881),(1826,3247018800379179769876),(1829,1148554259388268664),(1832,172884213794315999365151217887529065201710),(1834,572024227046481959),(1835,15503843494),(1836,9408884438062431862941),(1838,1112516666678870180),(1839,3837386691973973352455),(1842,20937491084450417059085756914458632214),(1845,1035913683048079393),(1846,262474421489161483201370275844),(1847,17614360195764928077432756408097587204),(1851,123615875086315979421130761),(1855,37480611392548597034950684),(1856,37480611401557445557133340),(1859,3800421122591875735577),(1860,104466222588073),(1862,486445391383273513),(1864,139654956302364),(1865,3579064689608527888401),(1866,3579064689608527872017),(1867,129757942775953),(1871,16712122597),(1878,17614096561584327188230039128256880646),(1882,3246811620502199762961),(1899,9408884439714383716527),(1903,127557241798831),(1904,16712122551),(1905,2039991),(1907,1076416942568824873),(1908,1035953269896061033),(1909,8486511172590022500448),(1910,9371981909726180876393),(1914,9371981942711529709673),(1917,1035953266741813272),(1918,8412417925680926089244),(1919,124809201172684),(1923,3247018787734326247443),(1925,1139532215585407016),(1926,16979828883),(1932,4095636590559383044100),(1933,8117414157133615865989),(1936,8191286718314249896081),(1939,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27439f80350eb1 0x22440dd84f508ba 0xd6458806300de 0x13d403a83010ef1) (w 0x38c4488c5d013a 0xd409d8aa10342 0x8d44c580570886 0x56c4588111120a)) (q (w 0x55c08c896700f2 0x14c01d800d007a 0xee57083fa806b 0x67c0db8ab91121) (w 0x40418f83010076 0x44401a8cf7119e 0x3f40ab811912ce 0xd602988b1120a))) (q (q (w 0x2d92011c02312b1 0xdd4070403b8d6a 0xa0413c884f0a0a 0x64c05180a1013a) (w 0xecc1bc827880af 0x28c0c880a10502 0x213a03ac08f011a 0x2d7203cc9630246)) (q (w 0xe745eb82c503f2 0xa04268853b167e 0x229c0bc85130a0a 0x6642cb80791252) (w 0x22c0bb805700ea 0x23c0ba81ab011a 0x16c42dd828080f3 0x49408f884e813b)))) (q (q (q (w 0x2744b5807912ba 0x6ac02b80750332 0x5dc045808f011a 0x1704140405782ea) (w 0x274c02b40758b8e 0x15f45854057811a 0x274c02b880080f3 0xf2c1404057811a)) (q (w 0x26044e289830b1e 0x5f41c283a50ac6 0x28c05080f902f6 0x2760a580570356) (w 0x2fc25084c90501 0x5ec0be828f0aa6 0x6ac04e819501f2 0x2cfa04ec14b00ae))) (q (q (w 0x27406180e187ae 0xa0204ec0570356 0x13240be85530942 0x6640c980bf01a6) (w 0x6ac59f80a105ae 0x27604e814b00ae 0x52c04e80f902f5 0x135202bc0570356)) (q (w 0x2765eb82e313a6 0x2aca05fc5c51829 0x282c61840c3900e 0x466071832081fb) (w 0xe2091c627155d 0x1bc6214157996a 0x5de07f89c882eb 0x13dc2008dff0db5))))) (q (q (q (q (w 0x3a1c483417985de 0x5ee49a8969131a 0x1b6c59f829f17f1 0x5f617784f70f36) (w 0x34c40be86031111 0xbcc2fe8b99118e 0x29cc01b89fe82fb 0x64633384211a4a)) (q (w 0x24a44bc8c191b7d 0x1bb4377819108de 0x1452111c30b17ba 0x26e40c380e3052a) (w 0x2a3474b42358b3e 0x9bc33f81a710fa 0x17d432280070fbe 0x7d60fa8c42849f))) (q (q (w 0x8d408581cd049d 0x5ec11186ef1d0e 0x199c2378bfd17ba 0x55c52d89db06a6) (w 0x35c41de817c849f 0x1bac111824f0e0e 0x276c1a9846f17ba 0x5f60ab866714b6)) (q (w 0x100445b871f15c1 0x2a2c189838501da 0x69c038424f85e6 0x1e2c0738f070272) (w 0x7440e987811816 0xef41e083bf049e 0x44417988ff1ae2 0x93c2188aac849f)))) (q (q (q (w 0x5f447888fb11fa 0x2ff40bd80070b3e 0x199c4ed835308de 0x2f7437686ef0322) (w 0x5f60ab830b14b6 0x29dc1638aa316f9 0x2bac4af82010302 0x6440be895d11ee)) (q (w 0x11bc5ee86ed0dde 0x55c4ed8a5b0616 0xa4c53c817482fb 0x2df411d866f0506) (w 0x7343228e8d0302 0xb0c3f841758402 0x93e1f886d30db6 0x5f63338bc102f9))) (q (q (w 0x257a137c3f50ee5 0xa0e23787170e0a 0xa0c1c0817503d5 0xa0e29d86670f6a) (w 0x1bb4377819112b9 0xa363338bdd1782 0xa341418bc115d5 0x14ec3338a5b13b6)) (q (w 0x5f60ab830b02fa 0xb1c1c2824f0801 0x3a340c08b7d0cfe 0x22642378bfd1152) (w 0xcf444e89db14b6 0x1bbc0c841818cce 0x229c146ce9f0dda 0x5f452d81570616)))))) (q (q (q (q (q (w 0x5f60ab817d0302 0x1bb43778191114d 0x296c1858bdd0302 0x2d5c02a8cbc8303) (w 0x5ea147c4f314a6 0x296c2378bfd1782 0x55c0c083270cce 0x2ff41a98934852b)) (q (w 0xa5614a866713b6 0x2aa214ec5810be1 0x13442668583010a 0x17c42a9829d1bd2) (w 0x199c49384f3195e 0x34e214ec17d1dc6 0x1344703828102ea 0xa3c22d808514a2))) (q (q (w 0x154c333846f0b06 0x296c65784f30be2 0x2f0427985f10b02 0x36fc47c40858cce) (w 0x11bc4b642818222 0xa06234895b0502 0x60452d829d010a 0x21614a815702fa)) (q (w 0xbcc7468b99118d 0x5f43ef892a82fb 0x25720becee3039a 0x11a4237817d0446) (w 0x2f743758d311dc6 0x22dc1418d6082fb 0x23e43da88f111f6 0x34c433f858302fa)))) (q (q (q (w 0xfdc37587550eae 0x199c0cf89db17ba 0xfdc38d417d9dc6 0xc2c0be8ce910fe) (w 0x606185828c82fb 0x7340dc8bab1175 0xa0614089268507 0x88c11a81ad118d)) (q (w 0x1bbc4ed835308de 0x6b445b422397ba 0x231a111c53b0446 0x231445b88bb02ea) (w 0xe44146c1ad046b 0x2f042378bfd02f6 0xa3e33389db06a6 0x26044c581751265))) (q (q (w 0x28bc4bc4295920a 0xbcc5be895d1832 0xa3c3338bc108de 0x167c568828c851f) (w 0x2bac14182810a76 0x5ec0cf828f1252 0xd4c5e0846f17fa 0xa02141c66713b6)) (q (w 0x5ec11a82230372 0x23dc088846f17fa 0xa0c47886671782 0xbcc0b389db06a6) (w 0x5ec14a828311e2 0x11bc5fe8bc106a6 0x2140be818113b6 0x22520bdca5b0cce))))) (q (q (q (q (w 0x2df41c8817d835a 0x1bb43778191114e 0x227444c830b17ba 0x5ec52d89db06a6) (w 0x2d4c7464181810a 0x21fc5ee88a70dd6 0xc2c0c088b10132 0x296c4ed83f71132)) (q (w 0x228a042c17b010a 0x5ec33380851782 0x4bc11d408582ae 0x4240868dbd141a) (w 0x80453b8dbf077e 0x268c1f98c808133 0x2fd20abc7231812 0x3e40a58b0f0de2))) (q (q (w 0x176c5ae417b823e 0x2a1c15b41818b3e 0xf0415786a5040e 0x88e15d8bda8323) (w 0x1a941038c45056d 0x287a11ac3c1055e 0xa0639a85bf14aa 0x3bc1e3838914cd)) (q (w 0xfcc40a8e6d0ff2 0x297c36f84fb085e 0x81c6b885230a8e 0xa0e1798111066a) (w 0x17aa067c1cd019d 0xa3e0dc828d8b0a 0xccc1b282ad1cfd 0x248c28c4295866a)))) (q (q (q (w 0x39ba14ec5630e8a 0xbcc4df8335055a 0x1c2c2df89a4855f 0xae621e845a856f) (w 0x9e41ed8aab0705 0x7966fc81e4857b 0x59c1c8856f14f5 0xb0e00e8d18857f)) (q (w 0x64e0cb84d30325 0x1c0216bc34b0071 0x10fc5e442e385ee 0x13cc54f43298ca6) (w 0xd4e1c88d82867b 0x2e021b2c2e504f9 0x194c65e43758b02 0x35ac28c844d0056))) (q (q (w 0x34279800f0aee 0x10ec6d843838846 0xf160da85ee874b 0xcf41ba8b910705) (w 0x1174056807e8707 0x8942088413047a 0x1e9c6828013002a 0x1e6a1f7c4f307aa)) (q (w 0x28e42b183d3156e 0x117411e807f0376 0x1c8c20884131b62 0x4c6f68aa7002a) (w 0x2e441f784f3031e 0xfbc2bb8b8087df 0xfc63508bb687df 0x116a1f7c38307dd))))))) (q (q (q (q (q (q (w 0x4a409086110826 0x54208845a87ef 0xfdc0c6809f0026 0x27a169c71305a6) (w 0x1c4c0908b37031a 0x2c4c4e38012831b 0x2d621fbc7130252 0x158c2008039070a)) (q (w 0xbbc51c83bd1016 0x215403f89a30376 0x21342cb85b5165e 0x22fc428884f0826) (w 0x634208866b0cbe 0x1c4c279818f05a6 0x6361c183ef07ee 0x6320c7c5010071))) (q (q (w 0x1aac01c418d86ea 0xdd616d8bb085a7 0x27e21c1c67f1af1 0xa1c18a43ef86a2) (w 0x103e1c78d8307ef 0xb645708b3f16f1 0x14fc2ee443b835a 0x79455f443d8346)) (q (w 0x2d1455d8a8483cb 0x271405283930716 0x25742fa86430bc2 0x167c391893712be) (w 0x79460285a10b36 0x14fc1a5866b0522 0xc9c2cf811b0346 0x13744148686814b)))) (q (q (q (w 0x178474a81e58926 0xe4c61280e3090a 0x2ffc3a585fd070a 0x167c2d080a51936) (w 0x1d7401c81a3087a 0x21d2052c7230a7e 0xbbc57083990e3e 0x17840cf83fb05b2)) (q (w 0x121474a828903ca 0xe1461280e30672 0x2ffc3a585fd04d2 0x14fc3ae834b1936) (w 0xa462d0859f0e46 0x301462b83a91181 0x10f60d688c08673 0xa441758c050672))) (q (q (w 0x6b462b42918b3e 0x23242bc43398752 0xe41758339089f 0x2b8438f839888bf) (w 0xf4c1d4833905b2 0x11bc464863a88df 0x113a23fc03904d2 0x2dba257c03908de)) (q (w 0xd2c19c8ae1004e 0x2b2c22783d305fe 0x117c23f84af1612 0xbfc1a580a50522) (w 0x3a545c440278072 0x9c46128c8901c6 0x175a052c3d30696 0x25643ec81a7059e))))) (q (q (q (q (w 0x24bc0f888150ba2 0x231c3e385f509c6 0x2b2c3a48b950d06 0x151c4de80a5070a) (w 0x22dc46286491346 0xc9c46088c9117a 0x1c8c29f82ff0696 0x9c2b2856f0ad6)) (q (w 0x1aac01c8c0507a6 0x47418440a58072 0x2a745a08017121a 0xd2c175848b0672) (w 0x26d41e1411d85fe 0x20543fc885b03e3 0x231c4d189bd125e 0x11bc46088c9117a))) (q (q (w 0xc9c05285fd04d2 0x30142b2856b0e46 0xe4013856f023a 0x167c35588c0814b) (w 0x15bc01c8c05014a 0x17401a4027804e 0x2cd424b403592ce 0xd438982ff06f6)) (q (w 0x9c19380530696 0x301445140278072 0xe4355889480a7 0x14e2cf805280bb) (w 0xe2c34f83f31855 0x1c8c29c89c50726 0x48454b40a58ade 0x2e3421b886d0956)))) (q (q (q (w 0x29445187130a06 0xd2c455805d00a6 0x9c458889f0072 0x108c0818b5e804f) (w 0x2f2c39183850e96 0xe52029c2ff0696 0x21bc069831f1c7e 0x16c17f834b00a6)) (q (w 0x38b2029c2ff0d2a 0xd2c02983a71796 0x183c716405385fe 0x158c472405d8696) (w 0x9a662e89c5023b 0x38b421181031ad1 0x14c377805d070a 0x3ec43740538072))) (q (q (w 0x1d2c2b18c3d04d2 0xc24377833f043a 0xe9c565834307c6 0x1c8c17f834b070a) (w 0xb1c571888480bb 0x7e411d823900de 0x23e477583d3067e 0x1c4450e886f1452)) (q (w 0x8761a58d81038a 0x17410e83d3068d 0x2294029805d1796 0xd2c0c6802712ea) (w 0x3292013c03905fe 0x14e1fe8e890c66 0x4d4280818b1739 0x8761a5897700bb)))))) (q (q (q (q (q (w 0x1f1202ec34b00b9 0x1abc43087e10d0a 0x1c94315862f097a 0x1d3c3a58c970dba) (w 0x267c468898d0ade 0x1744cb89571dda 0xf8c1518b950422 0xbfc1a581f91596)) (q (w 0xe9c1d48385043a 0x4dc019811880bb 0x2dc40f588b30346 0xcfc08382ff0696) (w 0x1745b888d107c6 0xbfc1a583a9074e 0xcc609405d843a 0x2dc208cc18d00ba))) (q (q (w 0x4641ea8b2700a6 0xd2c0c6802700ba 0x2f2013c03905fe 0xd2c01383ab0262) (w 0x32a415440278072 0x3a3445340539cae 0x1cc4af405d9132 0x876039895a8233)) (q (w 0x3a54134c4991685 0x346c50d87df0a7e 0x257467688a31106 0x874039827191ee) (w 0x164a148cee90232 0xa4614882cf8e26 0xfbc013818d0f36 0xe0a184c87f07a6)))) (q (q (q (w 0x25742c887550ffa 0x21fc5e382cf11ee 0xce6185817107de 0x350426b855b10d9) (w 0x67c36d800f002a 0x38d434983650ac6 0x2f1c5258b2d15c2 0x1bcc39987310fd2)) (q (w 0xc2432987110672 0xc261e98027031a 0x1bec16281890691 0x1c4402286b5043e) (w 0x1ff46bc40458ca6 0x62618588f712ba 0xa4202ec05d1151 0x114013818d0362))) (q (q (w 0xc2416c82751c6a 0x11643f83d307de 0x335409e803f1281 0x231429f81a301da) (w 0x24fc4bd896b11f6 0x126450d8c5a84eb 0xbdc0768605118e 0x362449c83150dca)) (q (w 0x3d46874291839a 0x17d40d180ed05da 0x23fc47988fd116e 0xc52148c53f0522) (w 0x23e446181cd01da 0xe1477482750522 0x9d65d882a30762 0x18e433f843f0311))))) (q (q (q (q (w 0x1ad410f81710da6 0xc2c13a81898ca6 0x87e5d882d90762 0x62616c830b0311) (w 0x1761d88bb100ba 0x18043c782030471 0x24e46c4849905ea 0x226445388a9039a)) (q (w 0x87c0c4805d1dd2 0xec41c2873d031a 0x9c0228bb10546 0x6260378a3680bb) (w 0x23dc44188c10a7e 0x80e10e80731146 0x48420b857b001d 0x13dc1a482030972))) (q (q (w 0xb0436d86ed0df6 0x237476f829b0da2 0x63402e865f0d16 0xebc1e980270616) (w 0x1145d882d90762 0x358c70b8bb880bb 0x2f140ce821116fe 0xb6402e83510cd6)) (q (w 0xc2c02283b11762 0x23a43544045804e 0x15ac6c3405d8bee 0x1f143f983c2833b) (w 0x167c4de89a30407 0x8e607788ac843f 0x75a13ac5c11a99 0xa72148c31101ce)))) (q (q (q (w 0x7345e688db01c6 0xa76092844a8537 0xb06503856316b1 0x379a162cbff0071) (w 0x15bc0be42ed87a6 0x2eaa0bec19f0bc2 0x3ec1914309839a 0x166447a43398606)) (q (w 0x3c5fd84288687 0x18e424f8462868f 0x1a84616434988c2 0x90628282408697) (w 0x28605083e90331 0x2845f283a11599 0x1052050c0f70296 0x16c1a440f7801e))) (q (q (w 0x269c4ad419980a2 0xd96603877c8693 0x104207bc01301ed 0x1444662856101aa) (w 0xdee5ed89be81ab 0x4da1c1c1f91a85 0xe443a4439581ce 0xe3c71787488743)) (q (w 0xfa632887c88757 0xc9c003888d14ce 0x17b425443ef85e6 0x3382214c4eb083e) (w 0x193c289444b8b22 0x1d5a227c7310af6 0xea401c445f9e16 0xde61bc873a88c7)))))))) (q (q (q (q (q (q (q (w 0x2a9452480951c0d 0x239c2264095836a 0x4ae09580c088df 0x17144d484cf1505) (w 0x91c22f447f8e16 0x117e2e48906848f 0x122e48282bf1131 0x122c01c8c791921)) (q (w 0x37c50b815b0b9e 0x241c22f85030e16 0x75c340881888bf 0x3a40788d5d0efa) (w 0x299c3a786df0e4a 0xbcc1c889fd0e96 0x122e2ce85d883af 0x75c3a586df1341))) (q (q (w 0x125e29c856f0722 0x7a447d8ee90d51 0x2b2c19182bd038a 0x157c20c84970072) (w 0x1bbc37880c90a2a 0x33d466d876f11fa 0x56c2e788ff11e6 0x2144818a17120a)) (q (w 0x1bd456142bd81c6 0x56c2e780e3057a 0x226215eca1707b6 0x2c5215ec2bd0cd2) (w 0xe440eb874b096a 0x165c56c88988647 0x117c47b8539057a 0x2144818a17120a)))) (q (q (q (w 0x1c2c0b242bd920e 0x241c15e85c9116e 0xea61d4835e88bf 0x2140618ae11962) (w 0xc9c1b08497835a 0x1efc2178b3086c3 0xf1c3f987f70fc2 0xab436f83f306c2)) (q (w 0x34a44dc8523009a 0x23fc479834314be 0x241422f88f70a72 0x241c15e88b7190e) (w 0x22621b0c0851206 0xd84199449f8222 0x240c29c849f1372 0xcce22f88f7010a))) (q (q (w 0x125c0b2839d0e3d 0x241c2cb832707b6 0xaf619982bd116e 0x1db433f87210e91) (w 0xe1459f86b90dae 0xbbc2b788b71002 0xa2c39782468667 0x30046a242478e1a)) (q (w 0x138c2fa81a701ea 0x151c43c88fb1dd2 0x27c4199829711fa 0x30c275863d083a) (w 0x37ac0d683cb1c0e 0xf5438688ff11e6 0x1aac01c856b0aca 0x241429c856f116e))))) (q (q (q (q (w 0x240c4788563048e 0x165c0b240c3810a 0x22dc38680c30517 0x23c412389050ade) (w 0x28f415b809e8187 0x33844268121166e 0x23dc14bc503086e 0x24142b788b70186)) (q (w 0x30e4788563048e 0x381a14bc29711e1 0x140c2c7857d1872 0xafc0c74297852e) (w 0x2c9c5c6884c8667 0xafc01c87a30242 0x91c48283d5116e 0x91e47882971132))) (q (q (w 0x241214bcbcb0071 0x177450b85970666 0x30c47888990346 0x240c12388f70a72) (w 0x2b846584333810a 0xe762e58f2086c3 0x21e4400808f0b59 0x17742ec81a709ae)) (q (w 0x5946f585971c0e 0x1bd428a408f835a 0x22641e5808e82cb 0x23dc29c8333116e) (w 0x1c341ea80c3048e 0x21448182bd11e2 0xea4201408f920e 0x16e425340c38802)))) (q (q (q (w 0x17aa123c5ef0be2 0x13942538e070b5e 0x23e40da8a49048e 0x9e2047c907011e) (w 0x3ba20a9cb0d02a6 0x54a123c0dd1062 0x2e7c2248af90d76 0x22dc43c82ef0146)) (q (w 0x25447c81a3034e 0x240a0a9c43909c2 0x7c2123c085048e 0x187c3f98853155e) (w 0x2a043f087dd0c86 0x14fc2ee84910aca 0x7c64d189bd185a 0xbbc0518ba90891))) (q (q (w 0x22dc0cf81a710f2 0x268c1de8ad903e2 0x91c47b8b03186e 0x23fc47988990a7e) (w 0x240c04a88f90eba 0x1384259808f010a 0xd0c30f8a80848f 0x91a15ec53914be)) (q (w 0x52c22443338b8e 0x41c43c819305de 0xef445b819f034e 0x268c56c81f1057a) (w 0x1c8c61689bd07e6 0x12cc47f88f3186e 0x91c29c859709c2 0x23e4047833311ee)))))) (q (q (q (q (q (w 0x22640428903012a 0x91e27d8cfc83e3 0x9c4da81d31201 0x138c47883c30f0e) (w 0x2a043f988530302 0x23cc3f087dd08ee 0xfcc4d1854711fe 0x26f4616859f0e46)) (q (w 0x214481853f186e 0xd9c10f4181811e 0x2a446ad89c50222 0x60434f85650686) (w 0x14fc47f8c370e46 0x60604780851206 0x2854521883111f9 0x1774249859b0a9a))) (q (q (w 0x22dc0d681530bc2 0x23fc47982bf0712 0x12cc0c088f70b8e 0x271424282890e46) (w 0x226429f808f03e2 0x214481809511f2 0x14bc08f884c82a7 0xe410fcb8d18e2)) (q (w 0x23dc2e3843902a6 0x12cc0f888990302 0x87a0a9c09511f2 0x60447b85c70872) (w 0x23e425981f11132 0x41c29742bd812a 0x20ec45b833399ae 0x11415e803906be)))) (q (q (q (w 0x240c29f8153120a 0x23dc2e38439010a 0x12cc0f888990302 0xcca0a9c09511f2) (w 0xaf604289030a7e 0x5ec6708c711099 0x10e401c82bd116e 0x22640c088f70b8e)) (q (w 0x25447c84b303e2 0x171c10f81530ac6 0x23e40c088f70872 0x22640f884b3012a) (w 0x100c5e183fe82a7 0xfcc6e08a1482f7 0x23cc47b8b03137a 0x1d2c144875d11fe))) (q (q (w 0x60604787230e8e 0x7c64d18c811665 0x6b403c882b1c0d 0xe2c1c488b71646) (w 0x3ba42fa8a59168a 0x165c4188c7111fa 0x1f842fe880d03e2 0x240c47f88f30a9a)) (q (w 0xe140a9808f010a 0x87e281851b0512 0x1bb401b8e17161d 0x184c30d857d18f2) (w 0x108432f85ab16d2 0x381c2cb88fb18e2 0x87c24683f30d02 0x19fc3a581530302))))) (q (q (q (q (w 0x1c8c04a88f90e8e 0x69c44c4181811e 0xad43e288231a26 0x2fa42ee85d91b82) (w 0xa2447f859b148e 0x25447c87470e96 0x176210fc08f0e46 0x87c0c081610b42)) (q (w 0x606047809511f2 0x69c43c82ef0891 0x25447c84eb1132 0x69c3318878843f) (w 0x1e407f8899109a 0x23e43cc821f1c0e 0xaf60d68153012a 0x1d2416c867f0da5))) (q (q (w 0x194c15e8385167e 0x1eac5f488fd0d42 0x23c39185a1125e 0x6042b788b70ac6) (w 0x24a15ec09511f2 0x6b403c834f075a 0x10dc47b409388fa 0x1ac5ed899111e2)) (q (w 0x24c071813d026e 0x21343318879034e 0x11dc40c8505128e 0x15ac4798565057a) (w 0x22dc0d6889911fe 0x158c04a88f90ade 0x11042e640938302 0x4f4031845d00b2)))) (q (q (q (w 0x87c42680e313a6 0x10741598a6d0962 0x1d740498e0709d6 0x22dc0d68899011e) (w 0x158c04a88f90ade 0x2b9202cc1530302 0x22641598a6d043e 0x25447c856f116e)) (q (w 0x299a049c1810ac6 0xe42e9840f03e2 0x15940718101026e 0x24c70382410ad6) (w 0x1640838c6b11e2 0xaf404788ff11e6 0x23e42b788b71132 0x33840a98181012a))) (q (q (w 0x6042b1856f116e 0x35202cc09511f2 0x381c39885c118e2 0x23dc2818c3b144a) (w 0x23e4828c371e16 0x23c02c853f1131 0x240c04a88f902a6 0x47c2974059810a)) (q (w 0x24e0808038811f 0x2bea04ac5c90c59 0xc0c01c40d58ade 0x54e2b285dc8203) (w 0x1e320c0c0731325 0xc6412b4147828e 0x76c01c41f184a6 0x87e18e803883b7))))))) (q (q (q (q (q (q (w 0xe2159c3210071 0xe6c01c42bd863e 0xc761d380388607 0x41218fc3250071) (w 0x3ec01c41058616 0x40e081803881f7 0xe218cc3190071 0x78401c432186ae)) (q (w 0xc961a6803883c3 0xe217fc2ff0071 0x78c01c43018602 0x7a60f4803883c7) (w 0x7ba199c30b06bd 0xc2c0fb41ef8616 0xc6e18d803883ef 0xeea1a6cb9d0071))) (q (q (w 0x2fdc01c434f8616 0xd7e235803886af 0xe205ec0bd0071 0x2d0401c43679396) (w 0x4d609a80388717 0xe21cdca230071 0xc2c65d43a79a9e 0xeee5c680388753)) (q (w 0xe2224cb490071 0xe6401c445f908a 0x11ae6c080388733 0xe224bcde10071) (w 0x38fc01c449f9c16 0x12be5028038894f 0x6ba212c4250071 0x3a2401c41af8616)))) (q (q (q (w 0x12d637b80388963 0x385a0b8c30b02e1 0xb7c01c44b98616 0x2e605c803885bf) (w 0x10aa264ca1d0071 0x12ac01c442b8616 0x4618580108957 0xe2265c6950071)) (q (w 0xc2c32e435986b2 0xd601a8038899b 0xe219cc3390071 0xc2c5e941318262) (w 0x28605080388617 0xe21a4c3490071 0x7c401c44d19852 0x60e0c1895e8073))) (q (q (w 0x1d944d184c113bd 0x2f6c09c41f18e46 0x2cfc1fa8e1a89a7 0x10141eb82e087eb) (w 0x63449281b50806 0x20fc2d343d785d6 0xe2415487cd0a82 0x162448c8c8b09ca)) (q (w 0x230415885970982 0x59c3918bb71346 0x26bc4e9896704f6 0x26fc1988969021a) (w 0x173c1de83db180e 0xc84179893712c2 0x63449288a307ae 0x268c3518c8a89ab))))) (q (q (q (q (w 0x37f226dc723176e 0x32e426d89690b7a 0x25844df8331021a 0x2a2c01082f3126e) (w 0xe1453380e70fc6 0x26bc4b382e10546 0x63449283d70642 0xbac26a84011146)) (q (w 0x16f466d433191ee 0x1954634826e89b7 0xefc33f8c0b12be 0x136c4b48c091b06) (w 0x39c17082a30662 0x259c0e280210fc6 0xe144d78a8b14ce 0x24dc4b084d50802))) (q (q (w 0xf5c19082f305d6 0x63449288f71146 0x57c09d4331836a 0x72e07781ca82bf) (w 0xe141d887e30621 0x15bc29c81d687af 0x167419185d883af 0x15bc3a5867503ae)) (q (w 0xe4419380070a72 0xa601481fa83af 0x11ea191cce115ed 0x12e226acce101f2) (w 0xe4457d44db998a 0x10cc61844e581da 0x14060e286a889d3 0x14a669489490a4d)))) (q (q (q (w 0x14a2063c0c70bc5 0x155608882610ec2 0x1c2c39a85bf0ed5 0x206c42385a68abf) (w 0x152e37487670a96 0x4b43be84911031 0x175424a456181de 0x71e0e38db8892b)) (q (w 0x107c346865f0c25 0x1d940e78968883f 0x257c68a82b1055a 0x2a6c0128041170e) (w 0x1b8449b8961047e 0x249418a8d7705ea 0x61c3728609141a 0x9647b8649039a))) (q (q (w 0x17822bbc2eb1655 0x1a411f4495892a 0x19940f1861a8b13 0x169e16c83fc8b27) (w 0x2d522d6c65f17bd 0x25920bdc17b0f7a 0x60c16a45b1810a 0x60e47b87150c8e)) (q (w 0xb5615882b514ed 0x114e1c3838d08a5 0xc840fd83db07f9 0x9a435445b385d6) (w 0x17d43218605141a 0x2d40d0808884d3 0x119c60884bf016e 0x1e4c40982cd14b2)))))) (q (q (q (q (q (w 0x1e0c3be87870fb2 0x1dc441885f018a 0x94c031807b00fa 0x9a40e281d103a6) (w 0x81c104866b0b66 0x17d412e89d503f2 0x228c49289370c86 0x1ae435082eb045a)) (q (w 0x10f205bc6b112be 0x1004510896702ce 0xbcc45183db05c2 0x25c13c443d924a) (w 0x257421e83210456 0xbac35886b9016e 0x14fc70f895a812f 0x135c5b640b79146))) (q (q (w 0x19ac0d986d91106 0x2d6c2e182a88367 0x165c0d9422b89e2 0xcc44ad83db0ee2) (w 0x8b41758097016e 0xd3c17040979146 0x100c1fe81b707ae 0x2de49287150666)) (q (w 0x6ce2e7865f0691 0x259c07385650ac1 0xf5c74a8e9309b2 0x24dc4b080b71106) (w 0xccc1fe88f71146 0x17740d982f30e2a 0xcb43b885970bbe 0x2de451892511ee)))) (q (q (q (w 0x67c0d180c31181 0x228c38a83db016e 0x35fc4ad40b78db2 0x35fa05bc3db016e) (w 0x2dc29f895b07b6 0x13cc4ad40b79146 0x220a061c8a30a7e 0x165c26b84f716da)) (q (w 0x256c27783b48367 0x30c1ed87710366 0x79c4af41b39146 0x79e47b89250c66) (w 0x5b44ae88dd0769 0x1a844af83db105a 0x30c4ad80b7044a 0x79c47b89250a7e))) (q (q (w 0x6cc05b416d9146 0x76205bc8a303ce 0x2304441875b00de 0x1004658833b033e) (w 0x20b44ae843d03f6 0x178c086810907b6 0x1ae44af81830402 0x5b405b86a10d62)) (q (w 0x249404b88f703ce 0x317a04bc8a3126e 0x108446e82a90afa 0x228c74a80e30fc6) (w 0x259c15f88c0816f 0x60e510880102db 0x5b65d88b3f02d9 0x14fc05b81831105))))) (q (q (q (q (w 0x9c205bc8a302da 0x920c1c8f70c8e 0x20043f1813d0466 0x2dc4ae8b930306) (w 0x191c0b68401033e 0x1adc358895f0732 0x14fc38683d50d42 0x2302012c8a311ee)) (q (w 0xe640b682bf1962 0x259c0e7870d07aa 0x1c341ea802515d2 0x2dbc46040259146) (w 0x220c0b6806f146e 0xbbc18287370732 0xf540128ae10c66 0x23dc4ad853f0e1a))) (q (q (w 0x47413840259146 0x69c74a85dd01c6 0x23dc29f86471106 0x2a241fa40b79146) (w 0x20041158b4d070a 0x165c56c88c107aa 0x47405b8026823b 0xb64451895b0a7e)) (q (w 0x1c8437a8cdb0b2e 0x63401286b90eda 0x257a05bc70d07aa 0x37144b380b7039e) (w 0x25c0c680250d72 0x1ae45d98b34804b 0x942bb84a702da 0x6341ea870d12b6)))) (q (q (q (w 0x962d888a3012e 0x165204bc6e10e91 0xe4406a40b78942 0x4762b3869c81ab) (w 0x256c46080d512cd 0x60e06a899a82db 0xdf20d9c19f08dd 0x7662ca8eff0d16)) (q (w 0x23044b382bf1145 0x8961c8874e83cf 0x8ae44a8a0110e9 0x8ce4488a371161) (w 0x79c29c822b044a 0x68429e813c844b 0x256c4618885114a 0x1c344ce4225844a))) (q (q (w 0xe445458ac51262 0x23344b2853b0346 0x894457899b12e6 0x19fc0e282490cda) (w 0x197c4f78a730dfe 0x13dc27984d700c6 0x167c45042258842 0x26744cd88cd111e)) (q (w 0x13dc363876b17ba 0x24c41c88a8a84e3 0x31641a2899b119a 0x102c0e282490486) (w 0x27140f5424384e2 0x22bc44a83910702 0x90e121853b1162 0xe041c889c512ed))))))))) (q (q (q (q (q (q (q (q (w 0x90c4b989751186 0x28da121c4f30b62 0x230c44288a50a7a 0x3ac2f0427192b6) (w 0x18c1198539057e 0x79c29c822b0a72 0x894376824304e2 0x1fc25c80d70a5e)) (q (w 0x3494071802b020a 0x14142a9857b0aae 0x13cc27b84e103b2 0x116c03184d70942) (w 0x158c32f842108c2 0x24cc06a88ba81af 0x92c6608711141a 0x14142ab8d2501c6))) (q (q (w 0x3c9c22381c50b2a 0x146c039835b089a 0x24ca112c5cf01ae 0x357c0198485141a) (w 0x154c08284b9056e 0x1654071803703ce 0x34940e2867f0d16 0x1bbc72e8613083e)) (q (w 0x158c32f84210dda 0xd540f741e78b9e 0x2ef4424859506a2 0xdc50684b91176) (w 0x184c30d86fb038a 0x158c3ae84850cfe 0x197c5b480e30b9e 0x108406e8b17119e)))) (q (q (q (w 0x1784537813c8457 0x5e443a42338a7e 0x2344119819f034e 0x233c57d83850456) (w 0x197c2108895162e 0x2da407180dd0ac6 0x35607180d482f3 0x108461d8c8303b1)) (q (w 0x8ca06ec0dd0cbe 0x374458822b8346 0x10fc071817901aa 0x158c32f842116d2) (w 0x8ac45140d58b9e 0x79c06a87e31182 0x158c32f8421044a 0x160c10e40d581ae))) (q (q (w 0x79e0e28baa82f3 0x22941ad844d1e4e 0x5e406b89751186 0xac03f417981aa) (w 0x17bc26681bb1a4a 0x197c2108b57047a 0x34920ddc94509e6 0x108403d802b099a)) (q (w 0x541d281ba843b 0x17942c0821d0826 0x197c2108179128a 0x19fc1d0417981ae) (w 0x1bb44bb86130e46 0x140c2108b0f1386 0x9140f741bb867a 0x16540f384a8844b))))) (q (q (q (q (w 0x12e40dd81e78aa6 0x25d45b4865f043a 0xcf445288c301ba 0x6ea115c0d502f2) (w 0x25da0ddcb6901a6 0x19fc363855f06a6 0x6ec24380370c36 0x8ac23280b70aa6)) (q (w 0xcf406e89751186 0x108406a817916d2 0x2bf44ce40d58cbe 0x5e64cd8973119a) (w 0x186c3638bc10abe 0xac01b85ad08ca 0xcf45b4865f0842 0x7044e181788377))) (q (q (w 0xcf45b481bb0972 0x3740f341798a06 0x10a40f741bb867a 0x197c1c0871d06aa) (w 0x6ec46641c18952 0xb40e088af1336 0x165405b84a908ca 0x3740bc85530a56)) (q (w 0x197c210833d087e 0x22ba016c0d501ae 0x266c0e288cd1756 0x89436a40dd81aa) (w 0xdc26784c71a22 0x1a2c32c81af13ca 0x108406e8c831772 0x259445780d70cbe)))) (q (q (q (w 0x2bea016c02d01aa 0x266c1c880ed0ac6 0x22bc466802d1b8e 0xb604280d50842) (w 0x1dc20f89450b29 0x34945dc830b0df2 0xb400680110856 0x412006c65f0842)) (q (w 0x146437c850715e2 0x197c210800d0a22 0x1dc2ae8012801b 0x14141d48415083e) (w 0x144458089470df2 0x46006865f0842 0xea420a84e105f9 0x197c210850701ee))) (q (q (w 0x4c27082b8805b 0x276c119895081ab 0x1fc4408249034e 0x118422d8a7309ee) (w 0x104c436841710de 0xb469280e301f2 0x15f406a85850ac6 0x197c00680110b1e)) (q (w 0x8742d6402d8842 0x34008857d005a 0x1202006c65f0842 0x1be407b80d5084a) (w 0x24c5368d250482 0x108400680b90cbe 0x144427981d88023 0x11ec240841508b6)))))) (q (q (q (q (q (w 0x3405c865f0826 0x1032016c0110842 0xd9a06ac0d509d6 0xb206bc4250df2) (w 0x3406b842101aa 0x14e42f0402d8cbe 0x228c45280eb01ab 0x3ae0d9855a81bb)) (q (w 0x230c4428eb511f1 0x30a075c0eb02f3 0x37407580c38a7a 0x14ec66540eb89ae) (w 0x16c446688af12e6 0x1794241801101d6 0x15642b18d2501c6 0x17e420684f709ae))) (q (q (w 0x35c24386ed01be 0x14442a980b90cbe 0xb42828421001a 0x164c367803881d7) (w 0x1c5c02a805f01d6 0x35c243840d0dda 0xb42828d250172 0xe6210865f001a)) (q (w 0x4f202ac19f0329 0x135c06e80550186 0x223c29d8e9480ab 0x16c446988af12e6) (w 0x18c028804f00aa 0x37c38b803908c2 0x38c2f280110dda 0x15642a985631a4a)))) (q (q (q (w 0x103427b85050a22 0x2e406b802d090e 0xe6210865f001a 0x22bc037853b0279) (w 0x11045ea8460809f 0x25940d1804e80ab 0x22bc4b9888f1206 0x67c202404f919a)) (q (w 0x23dc419888280bf 0x30c0bc805f01aa 0x276c02a804f01ba 0x78c18c831b0d9e) (w 0x13dc01c8a730c26 0x158c2a9840d09ae 0x121c692851101c6 0x35c01685e50a0a))) (q (q (w 0x108400680b90022 0x9dc458400d8cbe 0x228c0d388828023 0x3da016c01100e6) (w 0x21da01cc5070a0a 0x4445ae8aaf0bd2 0x156077804f8b3e 0x4443238201018d)) (q (w 0x2c637680b080bf 0x283c44040c38b96 0x3ab42ef40d590da 0x303409e82630922) (w 0x35e2cf85470346 0x3762ef8ac91ac9 0x3ae53580e50d11 0x29207bc59f13d9))))) (q (q (q (q (w 0x4441e140a58b3e 0x300c27d87fb0a46 0x163c5f741799502 0xec40db8f1a832b) (w 0x13410541af8b22 0x327c1528d8c8367 0xf041028a768377 0x29dc02489be8383)) (q (w 0x76637089fc8093 0x1d520f1c289147d 0x274c34c81e9177e 0x2144ce41e7849a) (w 0xcf44b4807303d3 0x82e3c38cf2840b 0x8761e08e5514ed 0x58435185a50985))) (q (q (w 0x8ae0158b1a844b 0x8ce084810d0eed 0x8f61e08c091a2d 0x9065eb81b10805) (w 0x162121c02512d1 0x118c18f424584b2 0xe442b7874e8497 0x95612a805884b3)) (q (w 0x4a138ccdf12e9 0x16213bc58d0af6 0x2d6c6a042a594c6 0x1cd43198b211a0e) (w 0x1ac438483db0eda 0x7e433d42a98ca6 0x44431a8637085a 0xcdc2168382856f)))) (q (q (q (w 0xadc05883bd17e6 0x2c638486b10222 0x280a15cc00d12d5 0x1f5427442d9801a) (w 0x17046a042e18bea 0x113c04f42fd8b8e 0xc2e22085031876 0x8ba18cc3cf0801)) (q (w 0x1cc46043498982 0x1a041288426869f 0xd5600682c486a7 0x14fc1bec33d12ed) (w 0xe6603989248707 0x3ae6b280eb08ed 0x2c6a1d0c33d10dd 0xb121d2c411020a))) (q (q (w 0x105c258805913d6 0x9345c1886f0822 0xb1402c43a990a2 0xe941d484b503ce) (w 0x217c5c1886f0822 0x21446f9885100e6 0x79c042894a83cf 0x353423d84870902)) (q (w 0x79e23d84870902 0x1621d2c0630279 0x16dc17e43a98cd6 0xed60d8866285fb) (w 0x169a1a3c0ff068d 0xbfc26543cf87b2 0xa861dc82a087af 0x1b0a04ac70b0129))))))) (q (q (q (q (q (q (w 0x14fc66b43b98d4a 0x10163388a8087eb 0x2562205c66f0a99 0x1024011440d8812) (w 0x2760d6809c8047 0xa20ddc2ab0375 0xf74055402988c6 0xf763218b108157)) (q (w 0xb02112c42f0449 0xb7402c429b8536 0x7760ee805885bb 0x1620edc1db00b1) (w 0xba402c42d185a2 0xbae175805885d3 0x162204c66100b1 0xd7402c44158caa))) (q (q (w 0xd461a8805886bb 0x162190c32100b1 0x1dc02c407d80fa 0x7860f0805880ef) (w 0x162192c32500b1 0x84c02c42118422 0x85610a80588427 0x16210dc21b00b1)) (q (w 0x77c02c42198432 0x1ee03d805883bf 0x162124c24900b1 0x95c02c4217842e) (w 0x166129805884af 0x89a114c22d0451 0x8b40f94227845a 0x7be11681ee83e7)))) (q (q (q (w 0xcca03fc22d00fd 0x4241ca422d845a 0xe3c0e38d8284a7 0x185c14c81ee8667) (w 0xbac12b42998c26 0x10445158b1a872b 0x1f442b441f8a7e 0x18c20f44218752)) (q (w 0x108444081a708c2 0xea45dd8d4110da 0x121c23d84130822 0x1a94508441f8902) (w 0x10262048616884b 0x18aa214c00d109d 0x10a2215c2d5040e 0x104c31a443d8c92))) (q (q (w 0x104e42a84170d62 0x14fc223c08512a1 0x113e436833d10de 0x200c037882501b1) (w 0x238c50d841b15e6 0x17742cb883110d6 0xa6c0e686810e8a 0x1e44006884f0582)) (q (w 0x79c436844f087a 0x254206cc46912a2 0x364232c469083e 0x8641a8833e81b3) (w 0x1d14302446f87a6 0x11ee18983150dca 0x121e46b812d019d 0x8fc11d836b1965))))) (q (q (q (q (w 0x2ad416d8226894f 0x11ec178837f09ee 0x129c0318133030e 0x734480848710ca) (w 0x113c4258407087a 0x67c234895103ce 0x21b406c81a71102 0x84459f40d98852)) (q (w 0x364232437f87f6 0xf4c1bf833e81b3 0x104a1bfc351024e 0x3641d04413882a) (w 0x27142de885481b3 0x14642b181e70722 0x10443f68105002e 0x17bc27a88808743))) (q (q (w 0x2194722819f0342 0x14f44e288551ba6 0x3b41c8856312a2 0x5c28c8165010a) (w 0x79c1d0828f020a 0x36442f886d0822 0xbac1a88402820b 0x21940e683d3051f)) (q (w 0x219218aca67062a 0x21b41de83d31ae2 0x18621d0c0d910be 0xb9414c81ef0d9a) (w 0x19fc6c141ef85d6 0x10a620086d7070a 0xbac440806f01a9 0x2bec1c284010f36)))) (q (q (q (w 0xafc00b81ad0a76 0x217c0f3886d0742 0x10f46d240d581b2 0x1e6c16382eb1102) (w 0x6b41c2830d0802 0x21b41d082bf002e 0x41443780d503ce 0xabc1fc8aec889f)) (q (w 0x2194157c1111ae2 0x2d64175840306a2 0x19fc1438619109e 0x1d3c0e286df0e4e) (w 0x39c2278e0f0e96 0x6b41d080d501de 0x105c208884b080e 0x21b415f80170a76))) (q (q (w 0x21bc06c885f03ce 0x37ec36940d5820a 0x5c33f82eb0752 0x21bc0f3886d057e) (w 0xaba143c1cd020a 0xc5443286df01ce 0x100c1c283510e92 0xbac14389991962)) (q (w 0x14ec0e881cd03a6 0xe8415f8017035a 0x79c203884b10da 0x41443780d910be) (w 0x14443468038850f 0x714143884f0c32 0x37ac2b184170822 0xbac658403981aa)))))) (q (q (q (q (q (w 0xc5423d83850c92 0x2192143c1ad03ce 0x100c1c283511516 0xabe0d682eb1962) (w 0xc3c30086e71b4d 0xb1c2c48c5a862b 0xe143a28cb10c1a 0x39c157843d062a)) (q (w 0xe4006884f050e 0x14ec06a856b0742 0x79c43682bf002e 0x41443780d910be) (w 0xf0c3288a0c8073 0x3563e487c50fe6 0x3bc3738bed0ff1 0x302420783ab0786))) (q (q (w 0x151c4de843d01aa 0x2154391859f1346 0x212c436853b0072 0x217c0f38901080e) (w 0x356082886f01b2 0x1f1408789b90755 0x13c1e187f30e06 0x26f4391853b01de)) (q (w 0x80a143c59f1346 0xa1c50682af881e 0x268c4de890101aa 0x21bc01c88550b3e) (w 0x21b406c885f020a 0x356203884b03ce 0xc4449e810f1371 0xe144e285631582)))) (q (q (q (w 0x13c432835107f6 0x102442781d103a6 0x26f420b841105d6 0x167c0d689a3077a) (w 0x217c29d803910aa 0x5c203884b01b2 0x41443781e7057e 0x10a2143c1c510da)) (q (w 0xa6430c81ef0d96 0x71414381cd109e 0x1a841de81ad01aa 0x21542cf8c2d1346) (w 0x104415f80170072 0x41443781e7082e 0x111c06c885f10da 0xe63848412802f))) (q (q (w 0x146c436835508c9 0x35600b833d10de 0xf1201cc03910a9 0x14a4437859709e6) (w 0x217c29e81111652 0x366223886d01aa 0x364082c02710c9 0x190c435803901b3)) (q (w 0x111c00b8641087a 0x111c00b80d883df 0x19e206cc039082a 0x2a840824287881a) (w 0x5c0ea801d0533 0x111c06a885f10da 0x174011829883ab 0x1ffc14381d50d52))))) (q (q (q (q (w 0x101c40a87dd0f6e 0x17d42a480171096 0x21ac112872306a6 0x14f40f381ef01b2) (w 0x21b422380d510be 0x151c08887c680bb 0x1ba435285231346 0x17427d8bd90b46)) (q (w 0x5c42587230a92 0x7bc06c886b0bea 0x217c0f3886d0a7a 0x111a02ec44701aa) (w 0x21ba0eac017004e 0x2b5c1a1842d1776 0x13ec0ea88650222 0x35442f853d0822))) (q (q (w 0xa1e1d4886d088e 0x21bc0d3835304fd 0x10b421088811776 0x1b8437382fb15ae) (w 0xa1c1d484111096 0x79c29e80d910d6 0x35442f8111088e 0x8c1b7427f90da)) (q (w 0x21bc0d384891592 0x10bc2108bbb1102 0x10444258407085a 0x2d1c14383a9002e) (w 0x44413f8335040e 0x14f40f780d910d6 0x35442f81e710da 0x29fc1ee4023888e)))) (q (q (q (w 0x2c6429384c106a6 0x101c0888023164a 0x21ac02e82871096 0x21b429e81ef01b2) (w 0x111c06a885f03ce 0x8e2238017020a 0xcda02ec1d510c9 0x20b406cc9cd0b16)) (q (w 0xada082c1110402 0x21ac35887090ca6 0x111c29e8417020a 0x21b406a885f0046) (w 0x1c6425e8178820b 0x26f46168aaf07e6 0x756391859f1af6 0x215402f883510d5))) (q (q (w 0x35442f853d020a 0x9fe4368023088e 0x111c29e86530aa9 0x21ac43680d510be) (w 0x15c40f18c76850f 0x1a0412884851b06 0x1ffc64641e38e46 0x1f74341836b0392)) (q (w 0x2fa42d281e3184e 0xf041df828717b2 0x41442a805f04fe 0x101c0f7802300ba) (w 0x14f40f380171096 0x21b422380d510be 0x221a011c00d109e 0xd202bc8c500ae)))))))) (q (q (q (q (q (q (w 0x9744c040358642 0xbac1d4824480bb 0x4e400e831281ab 0xd441ca410581de) (w 0x34ec0ee83e283c7 0x15fa0eec35104aa 0xff20f3c7310762 0x1a8c4ea41ef8642)) (q (w 0x8641a88b7084a3 0x92e049824a84ff 0x44456b862515d9 0x1cc45842878dc6) (w 0x3fc07c80228533 0x2e1c5a1818681ff 0x117403181c70476 0x305c3ef84190932))) (q (q (w 0x25b44b7893b1436 0xea44b581cd1406 0x8c00c83291792 0xea20e3cb370252) (w 0xca45e4896d1b7e 0x249c08f81250046 0xade4528107038e 0x142444542fb98da)) (q (w 0x13ac27082fd1a82 0x5d44b6870f05f6 0x25b421f896b114a 0xbee452896b02ea) (w 0x82e32485d70415 0x10e021804b0271 0x21bc2a980d30a31 0x138403b807b1a82)))) (q (q (q (w 0x12e22d846109d6 0xbf2194cc1d1a81 0xd56281888b083a 0x350401585530a31) (w 0x138427b805100fe 0x116c230804b09d6 0x32a4445843f06aa 0xea203fc5030ca6)) (q (w 0xac1c884610582 0x338428c89751186 0x344b585531906 0xc244ba402b8776) (w 0x7b461d88c300f6 0x344b58d41068e 0x38c13843558776 0x5dc28a89271186))) (q (q (w 0x320c015852d0e26 0x256c28183bb06aa 0x8a015c53f0a7a 0x14bc28a80d3024a) (w 0x14fc29e895b0a06 0x204401e82e082ef 0x1d3405c87cd0046 0x1c8c13883bf0782)) (q (w 0x1c4c4bb89271346 0x25d44ad896f0e16 0x2354028802284e3 0x230c1d4827118da) (w 0x12842c7845d08b6 0x158c2a980e31a82 0x256c28185110a2a 0x9c62cb800d12d6))))) (q (q (q (q (w 0x3e40e68be31185 0xb862b189750172 0x9c402884e108b9 0xb8450f802318da) (w 0x1444006896b12b6 0x256c03f896d0a06 0x256a03fc53f0a7a 0xb8629f853d098a)) (q (w 0x2e61dd80b910dd 0x10dc170856309ca 0x14fc4ad8503124e 0x111404f42e18a7a) (w 0x21bc63685fb060e 0x107430886ad0a62 0x140c21b87130846 0x3504270845a86ab))) (q (q (w 0xdae61d8c83013e 0xd541b582e112e9 0x256c1d4800d124e 0x302a170c53f0a7a) (w 0x25bc49d854b077e 0x301c27f8c8086d7 0x1ba41a9825106d6 0x14f439189fb1812)) (q (w 0x74c29f896f1276 0x17d4179808704d2 0xd4e5fd8ce084a3 0x35041b5c3a91469) (w 0x21bc50f8077183a 0x14f44ad892106a6 0x192403f436f8a7e 0x16ac1b780df12d6)))) (q (q (q (w 0x29b42c78a3d09aa 0xd4c3858503083a 0x1cf429e895b1242 0x30742be828080ff) (w 0x25d2140c92106a6 0xa046a0807f1876 0x229429e895b1242 0xd761ae8a1880ff)) (q (w 0x1fc1b7c38112e5 0x275c23f8b6680ff 0x140c1c2839112ea 0x1b9453e8c98872b) (w 0x8043188c310d42 0x110c10d86388743 0x144405b845c8787 0x30746a08c3b083a))) (q (q (w 0x143205bc9210a06 0x404064843f0bf6 0x287c22f800d16ce 0xd9c05b84410892) (w 0x2de49085030e16 0x35042df873508e9 0x248438583a914ea 0x10b422a858686cf)) (q (w 0xf16006896b0752 0x31b429682210095 0x2484281870b183a 0x25b450183c50752) (w 0x25cc15482eb001a 0x1144194404b86ba 0xd9a110c921083a 0x29a44b5404b8096)))))) (q (q (q (w 0xca60768395001a 0x146220805118d9 0x1c2c11083290172 0x88419480b68443) (w 0x229403f804b1186 0x256c29e836e8097 0x9da025c8a50096 0x8c375839b0e86)) (q (w 0x28ec1dd824d0992 0x140c12684c90046 0xde437f407f8776 0xb7c08084c90a1a) (w 0x140c0258a3b10de 0x140415940b78776 0x21bc05c80fb0832 0x29c415e42218776))) (w 0x3b9c1d442778a26 0x16fc6db0dae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17614035662355989179312936250324959236),(2,2679109),(3,1491011),(4,15369691157),(5,1744450652739608897723787269685252),(6,229),(7,119860593524869),(8,1134986279256858657),(9,119860593524871),(10,119860593524883),(11,80273342496821),(13,396334361072549893),(17,9798992004),(18,17114513494),(19,12281913396),(20,936860885363859508),(21,4543769842363219545283758893244441),(22,7895855050071871332385),(24,8117414157133615939717),(25,17047003262),(26,9298122851647712821288),(28,8523053361275547402280),(29,8523251542751781896337),(33,396355801549275143),(34,16980041849),(36,34088551882759),(37,140202765713497),(39,314466089676631044961580818436),(40,135254359744647),(41,8523377658933906948182),(42,2576106206630961520332417897013269),(43,1026901535856230416),(44,8560081975006121230376),(46,76170738909532131192266790),(47,314473343784955576140735782937),(48,77078097640791172657283238),(50,3246771085906328821767),(57,16979533911),(58,1026943325017047140),(59,9195020328),(60,986391683225854100),(61,9195003944),(62,9731907624),(63,139102650826804),(64,309516445619338729477898477585),(66,249),(67,3837386691972967055367),(71,122060220711059),(73,10537312308),(74,17114521772),(75,68726724984883),(76,2576128494387962280986937770975257),(77,74961075454361527884324984),(78,999896434592587918),(79,119861197504711),(80,77077212075463598836686900),(82,2576175541247500678893181694541853),(84,490930293943975942),(85,609128765908023778923515134096),(86,17114603665),(87,11053788212023593901830770188056120536301184368644),(88,631419546256477198246125953049),(89,8264789916146993438745),(91,5111776354932123271876609340809268),(92,8265109726702896676916),(93,67792777960636872757392821310898847776),(94,103366375374900),(95,9408956492909435781240),(97,1148548762098589886),(99,2576123542325020376815560762269718),(100,9298167939327006572692),(103,2535563674272599466825920662413334),(106,101166076723240),(107,21103644608690493758838893008325345286),(108,42371596812060057072120834740201922582),(109,38085074302354262623354902),(110,65799321355026400194186530051745644561),(111,1108007568553951367),(112,12819341469),(117,9683530062781615598298443183774455424034529320985),(121,1365185175439622160390),(122,257522057164262550919165714437),(123,4685968444013457104918),(125,10000425012),(126,1182081070102560471723406510263045880218460166),(127,10537312390),(128,12013690932),(129,10000310324),(130,3246865675242600316933),(137,391843405895991315),(138,391843407506776071),(139,232759326963542596333456113668),(140,1139537163924217958),(141,7181353014),(142,2150175606465101724096830399414301),(145,314470321470447071964445335577),(149,4340950693250418955957606328443022),(152,139100570394676),(154,140200081883188),(159,3837170492802037260324),(160,15503843504),(163,1193503383168974875),(168,8080498149338322731155),(169,4612122919274396975136),(171,172884213733446485517684422509100114829365),(172,562980193548083225),(175,314474552157107122093533863944),(176,69827377635407),(177,69826370822199),(178,16845930644),(179,562979093835128857),(181,17114521783),(182,76170591740922747821662228),(183,7637744768020833730696),(184,139103723774005),(185,66526292500535),(186,38387195256937462955843609),(187,554664240288632406365839237145),(188,95042822815491960840312227963583228531816377482592281),(189,16980050080),(190,5940414595020117114904),(192,68177841971287),(193,76171476761267483099504660),(195,454892702778335252),(196,3246865670295066451985),(198,1843383),(199,140202632208436),(200,4685941425712012869679),(201,932349587209011350),(202,7564011834922329342097),(204,8560329701575210754183),(205,15504023589),(206,2576175538225075449395465035399212),(215,139098758193285),(217,262464748901864310168371920935),(221,572014334193311791),(222,14647264289761727758386),(223,216060880781411),(224,571987392802971655),(225,544992186539229222),(227,310374741377010964013071067283669993824281),(229,238718270792998917),(231,17114652855),(234,21104029996760115457116436710977626137),(235,309521583406448604964677025821),(236,563017579560869933),(237,95118829191208),(238,574474000446809255367993761832),(239,125905692565544),(240,90718635196456),(241,1044935730005082152),(242,4021840612566875078672),(243,16980336797),(244,17046683768),(245,139646433239129),(246,981893583572369541),(247,855787295104991272),(248,2576175536713659888931101622157374),(249,1026915284114505769),(250,32038674280817944810389520),(251,1026915284114505781),(253,12685000756),(255,2150098843603716459575852614696964),(257,3910993502292410744876),(258,139654957113470),(261,20106622147804563773335467650491498502),(262,10847144907794660253702),(263,4612122915975123410969),(264,100617059360808),(265,96218475716648),(266,127005338427432),(267,100616522227752),(268,127005875298344),(269,127004801294376),(270,572024226576769071),(271,846777896962129972),(272,37222745055658166150636381255062257716),(273,982950989995841404960120184855),(274,4686036001306402545743),(275,1035923583015108649),(276,1035927981061619753),(277,118210654445701),(278,1116994424627699753),(279,4095636594410358423596),(281,14351864157159685283844),(282,572013781216280623),(283,77077544414123640489361580),(284,2150158270771006118239077379776518),(286,122106193817080500637327413),(288,104466088394897),(289,14362329174),(290,8560118009300698333224),(291,4501446956782230888501),(292,101715899654184),(293,101166076895284),(294,16980090932),(295,9372008966515297083577),(296,2497856346449467491815453944937810384237535257),(297,3246874684091592286227),(298,8560118003803140194344),(299,8560118009300832550952),(300,563009333559205917),(302,544996034964398118),(304,574473998380517170498087870489),(305,4685909892270431789088),(307,37782953708079925550268453),(308,299612623073407133235145809926),(310,1806001728584532012),(311,76170886965428710171680925),(312,343041848763675381575090781235776305496150),(313,574474000446755190729370959959),(314,1004420928229703704),(315,63475394733309262709080116),(316,12483674284),(318,127557107581101),(319,1148544910854864936),(320,140202431144093),(321,11510719355270048594807108448369251933020077072409),(323,31133492706767895395737625),(325,140204242608223),(326,123709957603485),(327,104465886871592),(328,2028404386586195586886435954958342),(329,571987392802971689),(330,307041168527744598310457147414),(331,846777896961876020),(332,68177841807384),(333,4612172464368526991401),(334,127008023134343),(335,138554371768461),(336,9334845229950213267601),(338,101166210940968),(340,140203236524128),(343,2576175536712442259689454986182676),(345,828760198978109492),(347,4624944051757618248639856883007541),(348,15033204832),(349,3246874684091592286213),(350,846777896961998900),(351,563003283292266521),(352,4612154448317998604329),(353,19948751929810361037955078),(354,8412152194057900466201),(357,544994385696464934),(359,16980304055),(360,11879702568),(361,12282208308),(362,61026586763311),(363,12416639028),(364,1035951067718557792),(365,936844940499099784),(366,11879686184),(367,8707800048277337710647),(368,67704310411335127829553177),(369,549493036447866899),(372,11879456808),(373,1450024),(374,101167352037511),(381,4624944051754629529292503628816425),(382,122609976574048),(383,12282388532),(384,12550823988),(385,12685107252),(388,4612140911129562161177),(389,139103120842951),(394,2109620689267287478203271648452644),(395,262470492332655769768214151186),(396,1148521270885056672),(397,103914923008052),(398,12684992564),(399,846777896022474804),(400,12415565864),(401,9150575938799622209656),(402,101717106917416),(405,1004416529646256264),(406,3246874677494522519559),(407,31434395847454166983286789),(408,123709420126248),(409,38388006927186405009727496),(412,103365100068916),(413,17114300561),(414,1843415),(415,855785096552431766),(417,436899197540294678),(419,119860593139845),(420,4095636603756207259692),(421,1076430138319315031),(422,140200014692404),(423,1139528363938881564),(424,12416639016),(425,13825712261),(426,8412724222138808459360),(427,118208037281844),(428,7932928714642998607924),(429,1135030266232430748),(431,140204712501300),(432,140200350531741),(434,119988322846223090394906628),(436,441397847553171511),(437,112713230516264),(438,3837386686477556654159),(439,140202765910112),(441,1416248423091927156538183912380439050125164585),(442,9334989353934113611912),(443,1108003719927685270),(445,119988322846223092274110468),(446,139652406165600),(447,7932924207194677944360),(448,2089209),(449,9371914332641690329113),(453,81922609283100),(460,1139528365683712054),(461,139104999931956),(462,9408771827179080302737),(464,5172633486054134205238603736866857),(465,1010196854899879905402200621122),(466,617041529609068564),(467,84672462872628),(468,1908776),(469,563017027187785773),(473,137453853434013),(474,1187975),(475,138003139313814),(476,4685941425715099918383),(477,14429495348),(481,1071984270166253608),(484,12818825270),(485,17114554525),(486,4058752127205888040982),(487,140200350515375),(488,140203303690423),(491,1107986125191168052),(494,110621361619237330831917126),(495,140200551833772),(496,17114456236),(498,139103522553884),(500,17613609726801645568909298694829056021),(502,139650258681976),(503,2535563661880814667870792604524569),(504,131400163369022),(505,4612235510914550005837),(506,4464548944140570927126),(507,490925348289355796),(514,33551455035463848864268334),(517,32946918338680239438708780),(519,572025875709927444),(522,15638257704),(525,178125984538628),(527,7932757550916841709608),(530,4686022491058282971183),(531,544994935452770372),(533,3837386691972967079983),(537,1468220762757849094),(538,1468229558850871302),(539,118211594346631),(541,120958158610580),(548,990907380098187316),(549,16979828869),(550,1035945575865442438),(553,17613609734229285804621572096812834820),(559,109411407282228),(561,12684861492),(565,1112492474402897972),(567,127005875159080),(571,15053020595190753755202),(573,37782769240639186508480532),(576,113809252466820),(580,4464503909244010176532),(581,3579082729849721847887),(583,114362968227976),(584,436900846807654432),(586,1967628967970217078263323547615252),(587,101708449873944),(590,1148554258850832504),(591,1148557008100360244),(593,7563957791726800871560),(594,896308142047813730),(595,2535563675180585117126253688782856),(597,81922609283096),(599,1112492474402766900),(604,702644564997996597),(612,103366442246196),(616,120960373202996),(617,982950989995841389566151950340),(618,990904628500668550),(621,8117513234125992140853),(623,986406527840714899),(625,3800452665933490757639),(626,563000534513197081),(645,140204712845519),(646,9076816019291618295955),(651,13503588686185123004494),(660,574473998380395573859582402582),(663,122060220711062),(666,932341890627543180),(667,120960306020489),(675,423386749323124755),(676,4686036001857030864941),(679,9150553446643296927864),(682,4706090994733196768821022690828313),(687,140203706245335),(700,2576175541247500678897031730069529),(724,311992929976338370547801489474),(725,15369732311),(755,1148557009710989532),(763,544994935452770340),(765,15436906723),(768,31435797894589808457883654),(769,3579060193706555678737),(771,9224227824150620070045),(773,16980222109),(778,860288146155643045),(790,140204243140780),(793,17114652849),(798,17114652877),(799,1139538262832316561),(808,65965089389670053909351535265074847765),(812,1139547059999326328),(820,3579060193705750372372),(827,27204004155144888637243396),(830,144296838723706290810587421937615168020501),(845,38388006873148707509223452),(852,468430992873914404),(866,8818593109312047186060),(897,14499438108649850052614),(908,69825297080375),(928,67793163348703774077333719437120110609),(929,14430101639),(936,140204243116222),(952,140203706269886),(957,1769950938648330244),(958,1787965337157812228),(959,9298230997419579277484),(960,1751958533056086060),(961,1823994134176776196),(962,572024229395554366),(963,1842008532686258180),(967,4575283464424686755886),(968,3246865670295267778565),(970,3285261),(972,990895282853224595),(973,12752224401),(974,423386749323370515),(975,299612320325443395514253123604),(976,131406069620886),(980,139104060145843),(981,4686022487208985485344),(982,3219739),(984,3350817),(985,262463237633904823839481896966),(993,3350823),(994,1769972931565568044),(996,1783483730447679532),(997,14429167637),(998,1819512527466643500),(999,1842030525603495980),(1002,463926292258414633),(1003,3285297),(1005,8523702366),(1006,14352044320389790793794),(1007,486445391383175204),(1009,963856087936049173),(1011,563007134804615245),(1013,37480611392548597035008028),(1014,1843357),(1015,468430992873545735),(1024,104466222391441),(1031,3252551),(1032,3318087),(1034,14942340130748496445506),(1035,1824007332880343058),(1036,14610298737421724516418),(1037,1787978535861379090),(1039,1837518131762454546),(1043,1026879545892315177),(1045,14094540948),(1047,5963285946135070703064830202789928),(1048,15503966423),(1052,269902968640626434001976442908),(1053,1507485),(1060,118209849516210),(1061,80273342496875),(1068,58830852235300),(1070,140203236311206),(1076,13540410107939457957927),(1079,1008886589873487968),(1083,2576118587844780141161545656901636),(1087,16980418748),(1114,1035953266741813289),(1125,13503588675189469765710),(1129,9150242661430939549736),(1131,454893802491289620),(1132,140203303493808),(1133,3984965149811403989012),(1136,15089733919008555704326),(1141,3911173669917072728105),(1142,463926290647785513),(1152,68723436593188),(1168,17114521807),(1175,572024229798355023),(1189,1117012568181407864),(1201,12282208403),(1208,4464575992130506661895),(1214,3837377684774584492037),(1224,15089828501747556081668),(1226,68177841807427),(1228,68726724976693),(1232,3800466176732373336143),(1233,69827377741886),(1237,4612122919274195558432),(1238,1416241616446957777358985134688689933623803908),(1240,9408668240540568223894),(1241,67624126308374),(1245,454892702778163205),(1246,572025878663061551),(1247,34088551882774),(1248,572007186361409558),(1250,69827377725500),(1256,138549270642784),(1257,1564844),(1258,495453140528439366),(1260,136350247354464),(1262,9408695258289840373905),(1265,3579064709400207007761),(1266,136354073288824),(1267,7932847631706153353351),(1275,138003474841748),(1277,572013781216305199),(1278,563000534513369133),(1281,8486529217774857560160),(1284,32989308690452),(1286,30240126828564),(1289,463926289976598566),(1290,262470492037476332793191841836),(1293,3837386660635610390535),(1295,118210855846020),(1298,14765711508),(1299,1148519072331612183),(1301,671084725137514504),(1302,1139538263033618577),(1304,2150190453584585897409895756611588),(1305,139102315061396),(1306,127557107761288),(1309,135254360342663),(1310,13758603411),(1312,396364600662237203),(1314,2150170653798176453410861072367660),(1315,69825498669118),(1316,15101173920),(1324,98531513050719486512644174),(1327,4464548966684451979286),(1330,563017030140600349),(1331,32989040254996),(1332,454896551270359060),(1333,8052334516393199116736534071681042),(1334,13758603412),(1338,15570935944),(1339,34088551882790),(1340,33539064520742),(1346,119688342092277903713206338),(1349,32989040255012),(1353,139102919516317),(1354,123709823770784),(1357,3837377660034230853670),(1360,4464503909243540373512),(1362,15101288608),(1367,4685909891719534927897),(1369,12349472925),(1370,118209782366374),(1378,4685909894469522219040),(1379,139102986404000),(1380,4612122915974922108945),(1386,69825297104947),(1388,4612122919274195165209),(1390,127008962699430),(1392,1523889),(1398,30240126844950),(1401,26599172247387013847777286),(1402,3246865665346995552261),(1404,62870636653085369849487502),(1405,563000534983155732),(1406,572025878662783005),(1407,9076653869361651695667),(1410,3247018800378709876743),(1415,135254830145686),(1419,139103053660188),(1422,262463237855265752723526688774),(1424,130857454641328),(1430,135255434215631),(1435,118210789040275),(1436,103912372674668),(1437,69827377741871),(1439,12685000861),(1442,314470321470415540720478142508),(1443,3837386686477556441095),(1445,47832447107091),(1447,17114603677),(1448,139103724937380),(1452,4612140932571314167849),(1454,3468384250457051414553),(1457,12617973905),(1459,139103053660256),(1460,15369691284),(1461,9076626847213527859350),(1467,15101255863),(1470,454896551404675113),(1472,1843420),(1473,2072801),(1474,127008761372838),(1475,2150190453584401461496005454520324),(1477,29139474259987),(1481,495453140528439334),(1483,9298194966416557285481),(1485,1801492083522560018),(1487,1071978770998018193),(1488,135254360342735),(1493,562979092895604761),(1494,3579060193707361017881),(1495,8560271147081996943384),(1496,16980091054),(1499,69827377872958),(1502,135254628819094),(1507,16980345006),(1508,127557309087877),(1510,4612172464368527310884),(1514,122060220211335),(1517,14647012062339038109700),(1523,9371914363979785339006),(1524,69827377872990),(1525,25994340335139282386731012),(1528,17114833101),(1530,968371786755506323),(1533,121509860581509),(1536,31435871780665638412476448),(1539,34088551653395),(1540,572025875844210733),(1541,144296838723706290810476723457673614475268),(1542,4685909893919765954589),(1543,454892702778236933),(1544,468430992672694351),(1549,36573585135079029607907335),(1551,140204712902871),(1553,262474118076930293647676858374),(1555,2576128491667288936085707345477676),(1558,572025879535558743),(1559,1112515566226948150),(1560,3837386691973973729321),(1561,3837386693623241170985),(1562,69827377619015),(1564,140202162667727),(1565,16980304077),(1567,1117015317564457080),(1568,1139547059596484728),(1569,3910970979345934680080),(1571,140203236507838),(1574,7674638256169058181253),(1576,1067410293204492356),(1578,140200350449824),(1581,342311506240749574),(1590,135254360244374),(1592,14899929223),(1594,16912310332),(1599,8389484636),(1600,2576128490155799620174094440783916),(1601,16980336836),(1607,563003834994483255),(1610,68725651243067),(1611,68725651234845),(1614,1117010915222388856),(1615,69827176046639),(1616,468429892825489444),(1620,15503909014),(1623,15101313184),(1624,140200350449821),(1628,252559716987521837668862312452),(1631,15101173908),(1633,8486529194685113376822),(1634,14765670533),(1635,32039854998555396720312336),(1638,262463237744553761983627837444),(1642,3246865665347264126998),(1643,3579064696205866115094),(1645,140202632265903),(1648,14765236357),(1655,1148545463832297679),(1656,752158319288533062),(1661,572010484896292931),(1664,67074706038837),(1668,486445941273698372),(1670,631380855907279564341925830681),(1674,262474118076966323544475885574),(1676,19948751844240868136501252),(1677,463926291520200745),(1679,544991084745760809),(1683,1026887239990681641),(1684,3468384250457051414550),(1687,468430990592106537),(1693,8523251547150365376678),(1696,1008926177124515936),(1700,727940178971584252433408524294),(1702,119860593524760),(1708,15235514516),(1709,563017029805056045),(1710,3247018815224130453511),(1711,122060220588179),(1714,119687567288493311217205314),(1718,1022421581635739802),(1720,391847256133115929),(1723,468429893160902701),(1725,572025878663061566),(1729,69827377856572),(1732,454896551270432809),(1733,4685909894469522219088),(1734,554003234286264358),(1735,20771337609745775615891122542405337132),(1737,468430992672546863),(1740,8295760570141204126053177307054084),(1741,441403896880578610),(1743,4686035993059998187599),(1746,3837138962656105013265),(1748,1765480327390117934),(1754,29319698144455138075713561),(1759,463901001746030614),(1765,16912310364),(1766,68726725247027),(1767,238715522013962260),(1768,140204511649982),(1769,140204511576247),(1775,98530332310453589293457414),(1777,10805313560),(1781,2089167),(1785,2072733),(1787,10805313564),(1802,95669055627419),(1806,950363987329343654),(1811,100066363441206),(1813,3247018792682598375431),(1817,119688342092259209330933804),(1820,1116993323036344440),(1829,1148554259388268664),(1832,172884213794315999365151217887529065201710),(1835,15503843494),(1836,9408884438062431862941),(1839,3837386691973973352455),(1842,20937491084450417059085756914458632214),(1845,1035913683048079393),(1846,262474421489161483201370275844),(1851,123615875086315979421130761),(1855,37480611392548597034950684),(1856,37480611401557445557133340),(1859,3800421122591875735577),(1864,139654956302364),(1865,3579064689608527888401),(1866,3579064689608527872017),(1899,9408884439714383716527),(1903,127557241798831),(1904,16712122551),(1907,1076416942568824873),(1914,9371981942711529709673),(1917,1035953266741813272),(1918,8412417925680926089244),(1926,16979828883),(1932,4095636590559383044100),(1939,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727731 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11643698ee70489 0x158c28882df08ae 0x360c3a58ae10cfe 0x1c8c1c283030636) (w 0xd6c1388176848b 0x71435484190a22 0x9dc049824508d6 0x2dc37882210882)) (q (w 0x25dc03f89750e46 0x256c1dd85030096 0x187450185fb0a7a 0x344b58027124e) (w 0x21ba03fc08512e6 0x2de638852f023e 0xbf42e3841d04e1 0x256c618842d016e))) (q (q (w 0x17d430e8a030a7a 0x256a0bbc00d12d6 0x2f5422e422185fa 0x138468484190172) (w 0xe6c3aa8b670cfe 0x884185852d0dd6 0xc840bb824d1876 0x249c4b58a0300fe)) (q (w 0x140c30e8027001a 0x25cc29e895b0776 0xbf4418407f810a 0x2144b9853d12b6) (w 0x2e20bbc07f12da 0x5dc23e841d0332 0x256c654843f0ca6 0x25b404289730a7a)))) (q (q (q (w 0x13ac17e407f80fe 0x32a421f8831056e 0x1fc0428973001a 0xb845c381668173) (w 0xd4c21688c30c5e 0x25bc49d80190056 0x25ac4b685f51406 0x4845de4177801a)) (q (w 0xc9c241817710de 0xd5428184370e26 0x25b450185f50a92 0x12c4bb800d12d6) (w 0x13840e383768243 0x71e3898d41013e 0xc1c2168cf11569 0x11e40bb886f166e))) (q (q (w 0x25d42a48121038e 0xc9c21b804506aa 0x280c02589770a06 0x25b42fa808512e6) (w 0x942090c00d12d6 0x13ac4ba845b085a 0xea44b58c3b083a 0x34025897705f6)) (q (w 0x2de17e80b682ef 0x350404f84e11792 0x12c4bb82fb0752 0x280c090892702ee) (w 0x25cc05c896d001a 0x1d4a0e3c07f010a 0x2d9c398841918a2 0xaa110c4831906))))) (q (q (q (q (w 0x94421680b70846 0x71c241822112ea 0x280c090892702ee 0x25ac4b980b912da) (w 0x12c4bb800d010a 0x2144b9402b80fe 0xac4ad853d0097 0x9e418281dc8057)) (q (w 0x95416e82d103ee 0x1fe20a821904ae 0x8aa015c02b1149 0x185412b402f805e) (w 0x9e205bc33f068a 0xf7c182833f0422 0x73418a40b99362 0x5de3248a9a8243))) (q (q (w 0x28220e3c7c51b51 0x12ec29141dd8712 0x1c3403041f78a4a 0x2de05b825480c3) (w 0x27545f48d931489 0x1c8c2fa8b450eca 0x1a0c0e886048443 0x14ec2cf84e28457)) (q (w 0x8ec0338c42848b 0x1ecc07481ff1536 0x61c09f838d070e 0xbcc6078b7d039a) (w 0x7fe022892680cf 0x1845b5805b044d 0xf3c1758ae105ca 0xf5a113c3d507fa)))) (q (q (q (w 0x94618e81fb0422 0x78a113c351044d 0x9c603b83a9042e 0xade1d486b10785) (w 0xb7e3c782f5030d 0x3b40838aff0621 0x345cb42e187ea 0xbee006898285cb)) (q (w 0xf72181c1a31d21 0xc560e189d510d2 0x1afc18dc2dd04f1 0x1dbc3b884010e6e) (w 0x22a40ac88c6863b 0x3c01143299316 0x16ec007c0150026 0x7e45764013954a))) (q (q (w 0x16bc007401580b2 0xd165248caf0b72 0x1b1439a84ad001d 0x17ba1aac7710ede) (w 0xd62009ca490026 0x4a619282170252 0x3a192c5451b35 0x88c09b43598146)) (q (w 0x1aa2111c327000e 0x7e402c401f803e 0x4dc73b813c86b7 0x1d4413e800e86bb) (w 0x1c2c46c83db012a 0x3a04ac3a905d6 0x1ae466d8b210b86 0xd9e46c81fb07b2)))))) (q (q (q (q (q (w 0xe603b807b0071 0xe821bbc29f0da9 0x14c429786f5085a 0xde66df81070e16) (w 0x71a118c2311419 0xbe619b833505f2 0x1d1a19ac3e71265 0x3252144c74b0512)) (q (w 0x134c3e443958712 0xf162bd800e8743 0xf3e49382bf1175 0xf5e46783f51161) (w 0xf664c589d51301 0xa0450f8a3d013d 0x22721eec92106a6 0xf644df83cf879e))) (q (q (w 0x157c3b786a1077a 0x27c21683dd0e6a 0x2c3c13e852d020e 0xbac31683a9001a) (w 0x20c460f85030e16 0xf665ed8aec84fb 0x1124080850d0191 0x17ec50f845f07ba)) (q (w 0x341dd80df0a5a 0x307c281870b07bf 0x9f6418827d07c7 0xf7415f8efd118d) (w 0x1c2c006852d1df6 0xb6460f82e50a06 0x9f641883e304fa 0xf8e12f840b1331)))) (q (q (q (w 0x9f21ebc3d712e9 0xca20b5c33d02d6 0xde44c5427d86f2 0x9f41e743299266) (w 0xf740b58c1f0652 0x20c4006852d116a 0x5ae0b585030e16 0x29d41aa838515f5)) (q (w 0x27c07180370ac6 0x1cd40b28cc5005e 0xf5c31683d51ba6 0x41c00b83dd0846) (w 0x2c3c06f852d1abe 0x140c385816b1242 0x20c41ef4017983e 0x5c60f85030e16))) (q (q (w 0x12e200bc5c9067a 0x1ec250853709aa 0x32a4230845b0332 0x3a017c41d087e) (w 0x39fc53340378a82 0xd6406040df941a 0x2002060c1ab0946 0x139c00741658762)) (q (w 0xba425180c102d7 0xf0416a87688183 0x92415089d28333 0x2a4c0bd81650182) (w 0x8445d8416585d2 0xc44740831282f7 0x3060d580c08493 0x1c2c2f38bf1017d))))) (q (q (q (q (w 0x30fc185854e817f 0x6ae2818c3b198a 0xa041918a6d1295 0x9f6281849d1872) (w 0x144a150c5c1001d 0x3840cb42d589b6 0x6b408f814b0f32 0x38450f852e81c3)) (q (w 0x234c53a40e199c2 0x32740708c3f147a 0xdfa070cce10752 0xb445b54323835a) (w 0x1c4c191812705ba 0x2f242a7432386a2 0x15ec185832993ca 0xea461d81ab187e))) (q (q (w 0x6ac0b3899a8357 0xff20d5c8cd05e6 0xf4c0bdc33f02f6 0x5ea1aac351024e) (w 0xbac1aa417b86a2 0x2bf404a899c86ab 0x6ac49883551336 0x25645788cd12e6)) (q (w 0x3a0d5c5911449 0xca21aac58f0afa 0x3842c7857d013e 0x1f2204ac0950752) (w 0x2f6c070c389071e 0xa042c7800e8653 0x7b213ec27d1242 0x1ec21184830872)))) (q (q (q (w 0x196405f41ed86a6 0x5d44c440bf8a16 0x310461f89311062 0x25461d800d12fe) (w 0x60c05f899d115e 0x25cc45788cd01da 0x1e6c1e9822c817f 0xd4c011418396c6)) (q (w 0x1c4c4b184371742 0xd4c64e42818a06 0x26243878ca91742 0x140c140893102ea) (w 0x9f44ce800d12fe 0x25605f8095115e 0x2fe0c181b106e9 0x2a04ac33d0129))) (q (q (w 0x2e17980e901e2 0x153a0bac9d307fd 0x5d20c1ca1f146a 0x5d655981ad05ba) (w 0x285213ec7430901 0xa0446743538932 0xdd650d878286b3 0x9ca04ac0850129)) (q (w 0x2cec10143798a76 0x2cfa1bfc5a31346 0x6e418e87710d7e 0xbcc73241b98e12) (w 0xe403f431d8222 0x1d7413f830706a2 0x1fe0ef82368073 0x5ea0efc2e31815))))))) (q (q (q (q (q (q (w 0x2cfc1fd417b85d6 0x64c0554237835a 0xf4c1778ae1029a 0x2eb449840ab835a) (w 0x26720c9c09512ca 0xeb472c877f0696 0x266c04a89650802 0xf6c6bd899c84ff)) (q (w 0x6b44cd827f077a 0x340c988cd1be6 0xea4457809512ca 0x24c40888dbf05d6) (w 0x262404a8965115e 0x4e27980128327 0x64c13fc97313b2 0x26741de8d7a8327))) (q (q (w 0x20ec1378c550802 0x26a183c1ad1336 0x69c032434b89ee 0x1e416d8b3e80cb) (w 0xbac18343ad89ee 0x36d4466800d0ca6 0x22bc29d81711262 0x20ea183c09512ca)) (q (w 0x36d44668307045a 0x259445789310a76 0x64e0c9827f012a 0x78e108807b03c5) (w 0xf4c0bd8bb11c72 0x107422d417b8752 0x1d4422689e51296 0x2b144ce8deb0e1a)))) (q (q (q (w 0xff40bd899b0ade 0xea41e9809512ca 0x2334138835105d6 0x14ec0c988cd0346) (w 0x5ee04a8965115e 0x258c11b81e30045 0xbac1d483d302f6 0x5ee0c9827106a2)) (q (w 0x2fa0f1c0ed1d29 0x223a05fc4f7074a 0x14ec4cd80bf03c6 0x68c076809512ca) (w 0x5ec4578309115e 0x26443518476817f 0x26ac0a9813b185a 0x167c29d81a700de))) (q (q (w 0x54c1a5888e82a7 0x10041c28a6901de 0x6b4457898f129e 0x223a0a9c09512ca) (w 0x78e16382ef1b4a 0x27dc44780e31d29 0xd544f2841d0136 0x1c343a88e4b0eda)) (q (w 0x267466d86b91bd6 0x78c2008153167e 0x2594457853b07a6 0x25fc0e68645012a) (w 0x266c4b181ad001a 0x25fc05f88cd1be6 0x5ec4c48193001a 0x2cb45fd80308137))))) (q (q (q (q (w 0x2ac0a68d6d1c72 0x20ec137840115c2 0x6b4388865307a6 0x167c56c88cd001a) (w 0x5c44cd83d1133a 0x2544b288af0a76 0x9fc0c9809b0ca6 0x26e10c8378812b)) (q (w 0x1ac410c8d590c6d 0x2cfa055c3a90e1a 0x2fe559817505a2 0x31546f583550875) (w 0xc3c58e831282a7 0x5ee178816682eb 0x258c011821705d9 0x78e2b283948327))) (q (q (w 0x2abc08283431cd9 0x14ec2a382f30222 0x1dc01142178b3e 0x4b4293407b80f6) (w 0x9fe2b58d8e84df 0x15ac2e985471cd9 0xc343a742c78a76 0x21404a42ed979a)) (q (w 0xc1e006895c812b 0x14ec07b81231a51 0x14ec01541238b3e 0xc440798a8a8613) (w 0x3445340f385e6 0x25402a879e861f 0x9941068a7880ab 0x1f943bd83970f76)))) (q (q (q (w 0x1c14a82330212 0xf62119c285064e 0xc9c00387c91846 0x5145ed87ae8697) (w 0xefc1b8859b137e 0xc9c003872b0e32 0x39c0768a8b0042 0x11ba010c2f30622)) (q (w 0x274c1204145824e 0x9065b1839f075e 0x262a1b8c02107dd 0xd3c46741198232) (w 0x5c0398024869f 0x71c1bd4025812a 0xbcc1ca89fd0f92 0xdee3878c2e86f3))) (q (q (w 0xe5e46381451175 0xe821cfc3231255 0x6cc31543a183ba 0x2e0c4b341b38c52) (w 0xc14168831a874b 0xd441e9834107f6 0x25e04b8310860b 0x80c4d18349176d)) (q (w 0x15ec0b58a2c8637 0x6c43cd8ac713a6 0xfac10a803a8683 0x18fc1a082411762) (w 0x24d201dc41505d6 0x257a10ac925002e 0x259a120c98d002e 0x24ca1a0c99f002e)))))) (q (q (q (q (q (w 0x146c08c80550136 0x11c4465409b812a 0x7c21a4c81b1736 0xefc38c86810a86) (w 0x99a0f8c999072a 0x1a0c6c14267862e 0x2a1428b4317871e 0xe7c46343af90c6)) (q (w 0x77418d439f92be 0x5ec69d43d1881e 0x8dc4b688c30432 0xf4c1a882a3137a) (w 0x19c4616896e8547 0x266441c839487ab 0xf6667d893a87af 0xf764ad801712ed))) (q (q (w 0x1c54116883b079d 0x19dc1b443df812a 0x24ca1f3cc07148e 0xfae6f989670646) (w 0x19f21f7c3890041 0x99c1f143f985e6 0x24044cc83950aca 0x5ec461426785ea)) (q (w 0x5ee1a883231092 0xf8e4b08017132d 0x101e49b801712ad 0x24ca204c07312e9) (w 0xa5453343998732 0xa561798111141a 0x25e1c783f7012d 0x25410082cb0131)))) (q (q (q (w 0x299c1428a0c87ef 0x102e2fa822a850b 0x5dc15882ad176d 0xac63918095193e) (w 0xda21e2c58d0789 0x1eec3e081bf102e 0x301c53b8049041a 0x1c641df80210b36)) (q (w 0x303c2298a66837f 0xbcc04a80ed07ea 0x9240248232841b 0xbcc5068a671376) (w 0x29dc0248cb886d3 0xbd41c38310881b 0x335401f813c8823 0xe944ad441381da))) (q (q (w 0x26ec1b28a84874b 0xbcc0cc83c10382 0x5c102897686cb 0x3462102c341074a) (w 0x257220bc13d0576 0xe9220cc983002e 0x25429f802b067a 0x108603e8058883b)) (q (w 0x25a2214c33d12cd 0x278c20b43838706 0x834209825306ca 0x25e44638e6b01da) (w 0x114495800d1be6 0x26b21b2c0951316 0x104420982bb04a6 0x283417981a3041a))))) (q (q (q (q (w 0xda40df80de84a7 0x20c0b441bf84a6 0x1ebc54281490ada 0x20e0d18223082e) (w 0x25744628165110d 0xaec0e9819f034e 0x1ca460380830466 0x8740cc83c10382)) (q (w 0x7145a881bf04ca 0x20e1798a0d14ce 0x2c5c512803b0059 0x7e4020813b1cae) (w 0x1f241a58bdb15da 0x38c04a840d077e 0x20c07380ed01de 0xecc3f1402d86ca))) (q (q (w 0x7e4246883100a6 0x29dc470810708ee 0x1ca44d985970b42 0x6641e081c10e42) (w 0xd94041802d043a 0xee0228924805b 0x41c1fa83eb072d 0x254016803b1952)) (q (w 0x29b4007402d86ca 0x233c07185c70b82 0x24cc0cc83f5037e 0x32a40a28597020e) (w 0x25401689671062 0x1f4060402d86ca 0x20e19e896c80a7 0x3064188c3b05f9)))) (q (q (q (w 0xcf44ba40838106 0x11449540838106 0x20c1d241499316 0x37cc16a402d805a) (w 0x5042818ca9078a 0x904121834105d6 0x1772016c095005a 0x41c2cb81370f96)) (q (w 0xaa041cca91062 0xaa0b2c53f067a 0x10a404a853f1706 0x254016853f0056) (w 0x1d8c2cb8830805b 0x19c44c2896107c6 0xb604a802d0cea 0x1c4a18145126d))) (q (q (w 0x3a016c02d028b 0x30ec0f68f0d04fa 0x2b7403a41699526 0x3a03acaed03f2) (w 0x20c42e385c1005e 0x165c146834e805f 0x44429480ed13a2 0x14f404d84090f3e)) (q (w 0x25428d8119082a 0x6fe0c683988333 0x14f404d84090332 0x25428d8119082a) (w 0x4417484208137 0x6e45458409038a 0x4ec2938597063a 0xab465c8b05009a)))))))) (q (q (q (q (q (q (q (w 0x2bb41de834f03f2 0x35c407780ed01ce 0x26540c0879f0222 0x26c4cf853d082a) (w 0xb4039851b0232 0x1fc7934011812a 0xe470e85f91dae 0xe6419a821906a2)) (q (w 0x26c4cf84150022 0xb4039851b0232 0x1af40614011812a 0x3fc055402d99de) (w 0x86472b82b706aa 0x3b40d588c680ff 0x52404a40ab81c6 0x30e4c580ab050a))) (q (q (w 0x30c07fc415005d 0x10a401540c38022 0x37cc3f141498a7e 0x5c400882850303) (w 0x66604a80c30232 0x5c40d5c03b0129 0x25406181190332 0x13414585268333)) (q (w 0x39c576834f1972 0x1e7c08880ef01da 0x267c384895304b6 0x259c29e81190136) (w 0x3b5c13c41b9812a 0x10541a8803900c2 0x267c0dc83990432 0x4640cc89670136)))) (q (q (q (w 0x254008827b0186 0xc441c2887e8023 0xbcc05588d712f2 0x1c643f58d8880c3) (w 0x165c66b80750fb6 0x20c461d80c1020e 0x107414982f31952 0x1d600880610a36)) (q (w 0x146c1c183030105 0x146c1028095002e 0x440308075012a 0x1d6055828480c3) (w 0x20c451285c7162d 0xa1407180ed0107 0x24aa030c06100ea 0x8a03ac061059e))) (q (q (w 0x21f445d81af1476 0x20c06980450a06 0x41c04a8e9319ae 0x5aa041c0c11952) (w 0x20c03a409b89da 0x594030837b0022 0x1144944061812a 0xd1c66b88ce80eb)) (q (w 0x47c4ba85c10046 0x20c414e8ba1020e 0x1c3c2818ca9067a 0x146c030898b0292) (w 0x66c4ae4061812a 0x5c40c088d7141a 0x25403081190022 0x18408c81710076))))) (q (q (q (q (w 0x3c6407b403b812a 0x4540888aaf0396 0x14f42cf854705e6 0xa9c0fa4083812a) (w 0x61c0bb82f515aa 0x34139898103f2 0x14f44c98e950ca6 0x2ae4b3859f012a)) (q (w 0x177424888410ae9 0x4bc09988e11382 0x734324823b00d2 0x34139898103f2) (w 0xe6405580ed0ca6 0x464008859f0106 0x1844b3853d12a6 0x2a82041c03b012a))) (q (q (w 0x2540888aed0462 0x2a5403c800e8157 0xd3c0008585070a 0x38c07680e7197e) (w 0x72c1df89d10156 0x264c1798d710526 0x6fc04a89670812 0x259c00880830812)) (q (w 0x604a80610076 0x2df40e28f271301 0xe141ff40839516 0x22441a781b70106) (w 0x180c1168cd7077a 0x1c5419381111ae2 0x259c29e81190022 0x4601d809500c2)))) (q (q (q (w 0x46400881cf0731 0x44cf809500c2 0x27441a240118076 0x259c00884090107) (w 0x44cf809500c2 0xaec66640018076 0x1044142810d0212 0x14fc0768cd70346)) (q (w 0x461938007012a 0x299c06f824907cd 0x44193800705e6 0xfe418680208077) (w 0x9a40e881d30076 0x1c32185f5010e 0x2541798235064e 0x8d400883e50043))) (q (q (w 0x834748401185e6 0x3bd417d85f50856 0x1c04a861d0022 0x1452c4011864e) (w 0x109c32181d30836 0x19c4339897b0bee 0x44337847308da 0x1604a8017001a)) (q (w 0x1772008c2cf1175 0x74408e8a15092a 0x3d45f580cd1716 0xb3c49485f51802) (w 0x4f401f84110236 0x14fc66b80ed0346 0xd6c5c9403b812a 0xec0e286a505d6)))))) (q (q (q (q (q (w 0xfc07a8beb1716 0x68c606813d00c6 0xea429f80ed19ae 0x3403a85f50c86) (w 0x5a4008403b812a 0x4600080050076 0x4401dc045000d 0x11410a4011812a)) (q (w 0x40028011007f 0x841834005812a 0x40d5824312c2 0x1604a8073000a) (w 0x171c3d08b9f1125 0x15ec1e28e95013e 0x30ec5b485ab01c6 0x41c1fb89690832))) (q (q (w 0x14fc6df88ed1a5e 0x4604a80730c8e 0x61c0dd82f51885 0x316c1058d771d2a) (w 0x2e2c3ef84990c02 0x73468d85f51436 0x14fc00680751a3e 0x94008811b0c8e)) (q (w 0x2540398001000a 0x4404a8073007e 0x160008005004a 0x230c04d80b319a9) (w 0x108c225845d1906 0x41c08f807b083e 0xbf41858c710a5e 0xcf40158c3b012a)))) (q (q (q (w 0x9603983a48023 0x7fa008c0950022 0x191c19e896f0132 0x2540088025012a) (w 0x146c10280950076 0x10ca008c095004a 0x6cc6a480258d46 0x1f143dd87cd1022)) (q (w 0x26004896a8077 0x10c09c80410385 0x40028010807f 0x4600b837c800b) (w 0xea42168cf1016d 0x41c09e853300c6 0x14fc0768cd70346 0xd441ac8713012a))) (q (q (w 0x26042fa80211266 0x264c30e800d172e 0x140c28d80950002 0x6ec16f4021800a) (w 0x1f7c24c820b18b6 0x73468d8a1b1716 0x84323800d1302 0x1404a800112a6)) (q (w 0x14fc07680d68043 0x84412b4043812a 0xf4c4b1823700f6 0xa54499806186a2) (w 0x1d600288cf1326 0x184077804f1265 0xea402188cf00ea 0x9144c9895305d6))))) (q (q (q (q (w 0x1429f802112ce 0x8a027c0950002 0xed427b8075989a 0x14fc74a889105de) (w 0x26646781ad012a 0x73468d80a90fbd 0x258c04c800d1302 0x3a1c4998043119e)) (q (w 0x167c1228547009e 0x264c4a9802112ce 0x254000853f000a 0x7f46c687628043) (w 0x44c68c40438d4a 0x2d1c0ae81a1003a 0x283453384891542 0x13e07680950a7a))) (q (q (w 0x13c04cc18d1265 0xcf44b3897512a6 0x25430e82e512ea 0x2a61a88192809f) (w 0x25d402787ed119d 0xb941fb8098809f 0x25d402789530c3a 0x140108001012a)) (q (w 0xe1416e83fc8043 0x1c341a882e10172 0x19a419a81071266 0x14f44cf80ed19ae) (w 0x3152027c0950682 0x17f417583a91cb2 0xf1c12f83630522 0xa546c987030fe6)))) (q (q (q (w 0xbcc6b88287168e 0xd0429e899312a6 0xb9402788cf035a 0x26604a861d133e) (w 0x24cc059c351017d 0x8402788cf0132 0x25d2027c0050002 0x267c02780838106)) (q (w 0x5da027c0050042 0x1743e489810556 0x1e445188a6b001a 0x335c0d184110216) (w 0x14f44c989531b9e 0xed403a405d812a 0x26c03ac1b105de 0x17446783cb12c6))) (q (q (w 0x24cc29e8e951122 0x48202ec0951d0e 0x26040078385091a 0xf2c0068deb02a6) (w 0x38c07688cf035a 0x14f430e82e500ba 0xd04000804f133e 0x20c00280950042)) (q (w 0x60028021133e 0x1646380ff1181 0x864c280ff12c1 0xe845ed804115d9) (w 0x299c07081dd0696 0x26ec1a481bc809f 0x9b4430804f0006 0x103c0ee80e10f8a))))))) (q (q (q (q (q (q (w 0x1c8c10e8a6705e6 0x51401080950a7e 0xbac03040038002 0x140178925009f) (w 0xc02ec39f082a 0xa82001c001057e 0x17040cb40838b8e 0x107c029814b023e)) (q (w 0x2665c281ed1112 0x220c03e83ad00a5 0xd2437485f30132 0x10409d819f000a) (w 0x21841de8aed03f2 0xf4024810d00ca 0xd2c3e2826d0f92 0xbcc07382bf0042))) (q (q (w 0x1c8c10e83ef1812 0x38c07780950a7e 0xafc02e80010006 0x77415740038002) (w 0x30d41378262800b 0x5e2010c59f0a7e 0x14010840503c6 0x26f461689a307e6)) (q (w 0x33ec1ea80550b3e 0x439185cf0006 0x2302001c0950a7e 0x90a029c8d1002e) (w 0x254001824101fe 0x71c024834a80ab 0xe600680388093 0x4ec2e98c7f06f1)))) (q (q (q (w 0xab465c8b051836 0x44407780e715da 0xbcc3cf81731ae2 0x24aa02ec0950a7e) (w 0x17415f88c70166 0x234401c83ce80fb 0xb431e800e8133 0x105449a83db0796)) (q (w 0xcc1a88254805b 0x8644b1807b00fe 0x17404c8415005a 0x15403e85cf057e) (w 0xe82001c0010006 0x17d44dd808700e2 0x8d419380070c86 0xb604a8c0905e6))) (q (q (w 0x231402ac4f700e9 0x3402bc057110e 0x88c0d3802d00bb 0xfe43c087c90f16) (w 0x8d41938007057e 0x14fc1f78c0905e6 0x31c4425402d812a 0xe142cb8ce10f32)) (q (w 0x1f6c46481ad0ac6 0xb44b08c7f18ea 0x302a016c2bf0e7a 0x190c2fa89bb0856) (w 0x424121801705f6 0x299c14281dd01b6 0xf8c193800705e6 0x207a03ac095005a))))) (q (q (q (q (w 0xde44708c8f0aca 0x8ac215808707f2 0x2da417d8ef50bea 0x3bc0738243002e) (w 0xbcc30e807501c6 0xb41f18327000e 0x1294636402d812a 0xd4432185f5067e)) (q (w 0x2314093871307a6 0x1d604a88c1079e 0x109401d87ef007d 0x14fc66189290bea) (w 0x1d4027811b0c3a 0x103c0ee83a9001a 0xb404a82bf0b9e 0xee00080030e46))) (q (q (w 0x291c23b868105d9 0x6cc10187cf033a 0x330c49485f5084a 0x1c8c04a892f0c3a) (w 0x1f60a8809e807f 0xfc1ca856b04cd 0x2cc0038929062e 0xec073800d00ea)) (q (w 0xb408d82bf0b9e 0x40018723125e 0x3e403e8b368077 0x7b420f8be7147a) (w 0x854121801704e2 0xafc016803b00a6 0xb604a80030002 0x11dc07085651389)))) (q (q (q (w 0x1407788e10efa 0x151c4d183f3042e 0x24bc1ea89bd0b3e 0x173c391824519f6) (w 0x1fd2002c0950a7e 0x9ac17183c70efa 0x8e4244403b8cea 0xde42ce85d30ad6)) (q (w 0x35c40b9803b0506 0xbcc0828343050e 0x44457682070412 0xee00280950a7e) (w 0x50a01fc56b0745 0x13ec39285510a8e 0xb1c52f40758b32 0x1f629f83430ba6))) (q (q (w 0x1fe2ce836d0bbd 0xc4c28f86e51a91 0x208426e801d0bbe 0x1f743e1835d1322) (w 0x4f42b58565007e 0x14fc03f8137021e 0x37341894099812a 0x76035801d03ca)) (q (w 0x744c887411a31 0x166428f8315003b 0x1fc04c85dd0bc2 0x43c09e81dd000a) (w 0x25429f81370216 0xfc1ae805c80d7 0x26604a853f057e 0x1b9c26c82c30625)))))) (q (q (q (q (q (w 0x2de2ce89a10bbe 0x17742f085990039 0xec03586430132 0x4dc087810b016e) (w 0x7604a853f027a 0x1e1c02e81d308f5 0x1a9c3e2406b807e 0x20bc37187bb0c52)) (q (w 0x151c035842f1342 0xec15f85d309c6 0x25c00e81a703ba 0x7a035c0950a7e) (w 0x51c068401f83a6 0x7c68c807105ee 0x166428f851d0272 0x7e21880950a7e))) (q (q (w 0x137403a87ad1045 0x7c2ec87e7198e 0x77400282bf062a 0x7e04a853f012e) (w 0x7c038cc110915 0xafc035805d0bea 0x14fc04b801d034e 0x190c02e401f812a)) (q (w 0x25c00e81a7003e 0x19200ec095057e 0x25429f88e11322 0xfc05d401f81de) (w 0x25429f8ac9003e 0x1b8c72f813a803f 0x39b44708d991322 0x3bc2b58565007e)))) (q (q (q (w 0x25429f807f01ce 0x331c3f3805c80cb 0x1942ee85e10b32 0x14fc15f807f003e) (w 0x172032c01d012a 0x190c00e82bf003e 0x172035c09500ca 0x1ac2ce85df09b2)) (q (w 0x14fc15f80650c86 0x1a047364065812a 0x3bc02e831505da 0x1ae04a839501ce) (w 0x1aa03ac1d91ab5 0x17432185f500e2 0x4b41a1807d00ea 0x740778065034e))) (q (q (w 0x25429f8005057e 0x1c05988bc803b 0xb400082bf003a 0xb7470a401d8006) (w 0x2a41fd82110062 0xe1438681ad060a 0x23241e483510ac6 0x31fc63a892d132e)) (q (w 0x1415f873d003a 0x4001802d0076 0x760da80128007 0x256a016c01112b6) (w 0x3fc4ad40318662 0xc018833d12da 0x1c5bb893a8077 0x2f6c031801480bb))))) (q (q (q (q (w 0xbac4b589bb0742 0x1f24179800d0752 0x8d450681c503ba 0xcf40bd892705e6) (w 0x249a00ac05d012e 0x54018405d82f6 0x19600e802a802b 0x19401880150021)) (q (w 0x7c41fc4011812a 0x2402e840b0772 0xc419e893b05b2 0xec30e8011005a) (w 0x260018001012a 0x25b44bb8039124d 0x249c17582a28023 0x6347138cae802b))) (q (q (w 0xf4459d8597002a 0x4a00ac0950f3e 0x44016c18d1c4e 0x4604a879f002a) (w 0x3c3408b3900f1 0x230c0068e5712d6 0x67c009848d12da 0x309c0fc80410276)) (q (w 0xf0443b8aed1846 0x35c40888c09077e 0x38c04a853d02e6 0x5600880ed01de) (w 0x230c4938415009d 0x6a2018c02d12da 0x1ec404482cd016a 0x20f442087950fae)))) (q (q (q (w 0xf5c24d84b70ae6 0xeac18e80490e92 0x4ec2a286df0a4e 0x11c1bc8d5d009a) (w 0x2bb41568cb90082 0x5cc6b88111002a 0x3b4073803105e6 0xc000801101de)) (q (w 0x4604a80090a7a 0x30241df810503bd 0x35c4088828713f6 0x25429e82f302e6) (w 0x15c427240158e46 0x1844b588c30442 0x187404a82d9001a 0x249c17583a91276))) (q (q (w 0x5404b81dd06fe 0x230a018c015005a 0x3b401689270166 0x299a00ac0150062) (w 0xf5a018c097063a 0x21041e3857308ce 0xc438188e10fe6 0x8241038379064a)) (q (w 0xa1c0ac810515da 0xbcc0b98d710222 0x148a018c0950a7a 0x15c451381f70b52) (w 0x139417886e70ad2 0xd4404a853d02ce 0xb449d8977124e 0xf246fb828e8073))))))))) (q (q (q (q (q (q (q (q (w 0xc401c802d124e 0x40048011002a 0x744b740098006 0x22ea001c0030012) (w 0x260c68935169e 0x2704290810f0869 0x4623885a309f6 0xaa00ac65101c1)) (q (w 0x154441402d8a7e 0x24940b68e9512c6 0xc604a802d12b6 0xa040e68bab1185) (w 0x1df201cc92712d6 0x38403680691a3e 0xac41608b8b094e 0x3a5402b81cd0c92))) (q (q (w 0x340188039057e 0xb40ee811b0e7a 0xdd418d4031812a 0xac418b89010f9a) (w 0x24dc4ae81cd0c92 0x32a201dc11b012a 0x192445a8929024e 0x268c48082028083)) (q (w 0x23142cb81cd0562 0x1c4c0938281161e 0x291c3c28814808f 0x240410187cd0d02) (w 0x1260e682b10536 0xc5c199806f00ad 0x11c0248928809b 0x11e04a80410e46)))) (q (q (q (w 0xe4020804d1a4e 0x46c04a800d0076 0xc407380ed01de 0x33c1948b7c8063) (w 0x5201cc2f30396 0x25ac74a837107de 0x1c8c680803900ae 0xb4604829302b2)) (q (w 0x19244bd4015812a 0x2540068015104e 0xd4a018c031002b 0x24bc68d87df148e) (w 0xc5c480831b0406 0xee39181cd0562 0x400e80310005 0xdfc34082208063))) (q (q (w 0xc5c14d89010636 0x2540e686490562 0x340c689288083 0x3449f40418082) (w 0xfa2024c0951a3e 0x2ac1498c09077e 0x10602480411ae2 0x10463f85631701)) (q (w 0x10601880030002 0x236c34082210635 0x77404b86490562 0x141e84049812a) (w 0xdfc02482b9137a 0xf54055809703ba 0x1f244b8877c8093 0xac418b89010636))))) (q (q (q (q (w 0xf54006896b039a 0x13607380ef012a 0xebc202880f0021 0x167c002802107e6) (w 0x14f439189bd185a 0x540264005812a 0xf641ea8049000a 0xc402080950a7a)) (q (w 0xe2002c0030002 0xa0410a82f3027e 0x10640e686490486 0x14c20383e3001a) (w 0x741ee8095057e 0x140018001012a 0xe3c18e80088023 0x192416088591756))) (q (q (w 0x221a004c095039a 0x2d3c05688c50312 0x14f4004800d1306 0x440018001012a) (w 0x15ac0904009800a 0x5604a864916b2 0x38ac16480af1a29 0x69c57a823f0476)) (q (w 0x258c02a889300de 0x541c7831d126a 0x192468f897711a2 0x7344808b8b1756) (w 0x48200ac0950a7a 0x19240e68b591942 0x2bc4634021812a 0x69c31e8af5047e)))) (q (q (q (w 0x1d4443a800f00de 0x230c6f583db0676 0xc604a8649039a 0xe61b087370c0d) (w 0xf7c38680310792 0x841c2838f063a 0x2eac5c58901002a 0xc0008d1f039a)) (q (w 0x254008853d000a 0x136406e40158012 0x39c00f8e2b0efa 0x1bc74a81a715ea) (w 0x25ac49f82bf00ae 0xc000800d002a 0x2404a80110a7a 0x20ec01c822c8023))) (q (q (w 0x9641ed83851192 0x19bc4b78c75132e 0x439e87150022 0x2404a80050006) (w 0x22cc57e88948003 0xe0008095002e 0x21c37480cb01e5 0x22a477d85f514ce)) (q (w 0xbcc187800d005e 0xc0ad8323113a 0x5c45987230752 0x419e88a5012a) (w 0x13ac27080368007 0x19fc34086d50442 0xfc52c87470d42 0x3843e7892f101e)))))) (q (q (q (q (q (w 0x22a477d83b90bea 0x227c191802f113a 0x22cc39183a91156 0xe3c04a88a3002e) (w 0xbac1c888950712 0x2294000800d061e 0x228c19e80030002 0x74471940038002)) (q (w 0x2a2c0c8877d0016 0x299c07880e9010e 0xbc4548efb0bea 0x22ac44f830f001a) (w 0x25445180171166 0x225417980010752 0xc4588045113a 0x93a002c0950002))) (q (q (w 0x10040a089d30d26 0x2a4c0d680bf001e 0x5c002860b0762 0xbac1d480951146) (w 0x1600080031162 0x79c5e38edf001d 0x70a004c60b0b22 0x1640fc825d004a)) (q (w 0x20343be80c500f6 0x5d43e287c9038a 0x17d40438c0f0322 0x227c01788a91df6) (w 0x228c00b88b31156 0x229c17583a9012a 0xe341c382f30002 0x11444e838510fe)))) (q (q (q (w 0xc4588005112a 0x22002c0950002 0xc458800505d6 0x8a001c0010752) (w 0x27c2e38743011e 0x14542bd83c50846 0x4a002c503144a 0x2600088a51bc6)) (q (w 0x1e62005c21904e5 0x3cc2b18385035a 0x58400c8d8b0046 0x1c6411e822f0f06) (w 0xbcc3ce8c091836 0x1a841e1800b113a 0x22544de8c2d0ece 0x242cf853914ca))) (q (q (w 0x254455889f0e46 0x5c4458861d0752 0x2eba005c0010006 0xf6c31e8dd10e6a) (w 0xea400588b305d6 0x13c44a400b8002 0x41d4829915fa 0x460048003012a)) (q (w 0x17d444e824702ad 0xc3c0088723044a 0x22ac44f859f0532 0x14e4000800b1152) (w 0x4604a80030012 0x225436d867f04b1 0x89c0be8e5909ae 0xf4c17583510806))))) (q (q (q (q (w 0x14e400583a90e1a 0x22cc14c800d0012 0xc04a80010022 0xbac72c8cb08017) (w 0x2c44e81d7112a 0x44459800d0532 0xc00083a90012 0x227c0234003812a)) (q (w 0xc5c455800915fa 0x5c4598003114e 0x2e19380950002 0x29b403c8ba1001d) (w 0xe1438781ad0a06 0x283454588a901c6 0x2254005889d11d6 0x73400488ab15fa))) (q (q (w 0x5c4598003114e 0x2e04a80011146 0x38c51980671129 0x140c167889d141a) (w 0x19240e688ab113e 0x22c404a80010006 0x445188a70016 0x227c01d400b801a)) (q (w 0xa6400180091156 0x4604a80010016 0xf4c00880391165 0xe4444a8385064e) (w 0xc00485390042 0x404a800b0532 0x14a419781168023 0x4e29c859f1af6)))) (q (q (q (w 0x22cc1ed863307f9 0x235c45486530026 0x8b4179811511d6 0xe141c88011113a) (w 0x22ac38a86490042 0x2400082990a72 0xc3c04a80030016 0x30ec00240018002)) (q (w 0x1e40ca800e8007 0x6140b78354800b 0x12004c08d05ce 0x4aa002c00108c6) (w 0x28c1ce809d0142 0xf2c002809b0b96 0x41ed8093036e 0x40407d82b2800b))) (q (q (w 0x4190824a8017 0x1c09181d48023 0x2a009c111064e 0x7dc6ef400b8002) (w 0x1df427e8b4b1482 0x4441938007101e 0x4440af8aa0802b 0xf5400940198a7a)) (q (w 0x2222009c53d0b9e 0x146c4c688c7000a 0xd5c13e8354800b 0x7e000850309a2) (w 0x860d3833b111d 0xaf2012c001043d 0x416b402f8002 0xde000831e8063))))))) (q (q (q (q (q (q (w 0x3ea01cc0010125 0x4081403b8002 0x1060008100807f 0xc02022c00105fd) (w 0x412640478002 0x13600081fa8093 0xd7a027c0010699 0x405e40538002)) (q (w 0x176000818e80b3 0x4d2030c0010589 0x414b40658002 0x1ae000839a80cf) (w 0xeea038c001074d 0x424b40758002 0x1fe000849e80fb 0x1322043c001095d))) (q (q (w 0x42bc40898002 0x23e00084aa811b 0x9a049c0010d35 0x419c40278002) (w 0x25e000838a812b 0x29204cc0010261 0x4169409b8002 0x27e0008462813b)) (q (w 0xc82014c0010051 0x40f040a18002 0x2a600081da814b 0x7ba01ac0010069) (w 0x41b340ab8002 0x2be0008276815b 0x942059c0010251 0x1ad413c40018002)))) (q (q (q (w 0x1d46388022816b 0x2dc3a18274816f 0xc61d803b011e 0x7e03a801e8173) (w 0x20c05b40bb912a 0xe0018c3b0076 0x8a041c01f1185 0x95a033c08900ce)) (q (w 0xb4410980510752 0x21c011804704f2 0x2a40528089005e 0x28401c8011013e) (w 0x143c19583c48023 0x14bc1db808700d6 0x22450f807b18da 0xbe03a80a10092))) (q (q (w 0x16c023c0a10549 0x1d403d8023005e 0xbe05080490112 0x14602482eb0155) (w 0x8c01bc0a5006d 0x22c202dc089011e 0xdac007406b805e 0x287c05b87430b82)) (q (w 0x1d4044805b00f6 0x32402084de80b7 0x21e281808f0046 0x49410980a713cd) (w 0x16c026808700ee 0x1ac39e80110142 0x4033401180ea 0x28402287130166))))) (q (q (q (q (w 0x3c26b848e8003 0x165c2e385c10bbe 0x1d403d8a1f016e 0x19e0aa80c880b7) (w 0x1ae020803b17ea 0x7c46781a300b6 0x23e281802d0006 0xde011803f006d)) (q (w 0x2fa01fc08f0021 0x152413f408f8142 0x17d41dc892f011a 0x165c46387190c86) (w 0x23243918c71053a 0x2ba046c00d118a 0x23404b80230082 0x140c3918075003e))) (q (q (w 0x400380a11176 0x22402d4001811e 0x68c05089c5070a 0x1ac011401f8ade) (w 0xb400f800080b7 0xbf2000c011007e 0xea403b8c7114ea 0x10401d80ae8023)) (q (w 0x140c03a80110046 0x7e04480368023 0xbc4ba87230021 0x2e2000c0a10002) (w 0x3f2008c00d00c2 0x22a43ea85f50086 0xf4638829d0b2e 0x140c4558075010e)))) (q (q (q (w 0x1d1c64b86830c92 0x4445887230ade 0x18445380bb02b6 0x1144244011801a) (w 0x184008889d00fa 0x20aa008c00d0002 0xbf403781a11456 0xac1da8c71110a)) (q (w 0xc02d88a50a06 0x20c0ad850300ea 0x11a000c0010022 0x92001c0770436) (w 0x274c05486930f52 0x4602480a100a2 0x13ac04880b50da9 0x5340a7829f001e))) (q (q (w 0x27c21d817f030a 0xfc2011c00d0ca6 0x1a041d486d51902 0x1d1c14482eb0cfe) (w 0x15bc3d58c0d09ae 0x1c8c46081a3041e 0x258449b8967011e 0xb44ae895b00c2)) (q (w 0x4400680011146 0x4451895b00c2 0x9c4924025801a 0x60a000c001004a) (w 0x1c2012c07511a6 0x3274012803b00ce 0x1d428183a9011e 0x25cc030800112ca)))))) (q (q (q (q (q (w 0x440068001115e 0x44b988af00c2 0x25f2000c085001a 0x3a543c385f515e6) (w 0x331c23b840500de 0x151c71585df04c6 0xa6445740258b3e 0x4401a899a805f)) (q (w 0x262a008c0010a36 0x262201ac99b00be 0x44401a80730246 0x194c2944035805e) (w 0xbc2cf8111006a 0xde1cc8930806b 0x266c024809900b1 0xd401b8031004e))) (q (q (w 0xbc184851b0022 0x26c44a40118002 0x1c45788ab011e 0x167c56c402f864e) (w 0xd404788cc806b 0x401783090026 0x9c44e402f8022 0xc00f403b915e)) (q (w 0x26c45d4003870a 0x23c0138007125a 0xf601a88cc803f 0xc2401d808f003e) (w 0x44000802f0076 0xc9c0038372803f 0x13e4415402f856a 0xbc2598d9f1a9a)))) (q (q (q (w 0x24c1f980790aca 0x22540d6809f0072 0x268c04d8be9056a 0x22bc45388ab0a72) (w 0x4439180010b3e 0x341938007003e 0x154301888e805f 0xfe04f81ad0f32)) (q (w 0x25457c808b03e5 0xbbc02a80a30a6a 0xd5456281a7111e 0x1e44f2803f0ac6) (w 0x233401c809f035a 0xc24009800d006a 0x7c0088001005e 0x69c02a887c8027))) (q (q (w 0x27c0d680250f32 0x9c49488bb0c92 0x24c2b18565001a 0x26f44d18ad907e6) (w 0x167c1ec83d5185a 0xec184801f0e46 0x7e00080110026 0x7c498809d0079)) (q (w 0x44009803b0612 0x12a008c0850002 0x4e00880010812 0x18c02381f9018d) (w 0x4444b586430032 0x400888a50056 0x15c4728401f801a 0x24ec4b589c51b06))))) (q (q (q (q (w 0x34000801112de 0x14a40b183c10006 0x25b420a855504c2 0x28404788c3003e) (w 0x445280130222 0xe008802b12e6 0x20640e48ca10511 0x5200fc6490f92)) (q (w 0x6e088832d0036 0x61427086b306ed 0x24c2b1843b0046 0x1cf40ad809f0072) (w 0x52011c00d0ca6 0x230c00c806900da 0x7c00d819f0046 0x14a40b183c10b4a))) (q (q (w 0x24ec329855504c2 0x4c4e0872312de 0x17c4b6896b0222 0x4400088a50056) (w 0x444b98003001a 0x401389268003 0x74042801112e6 0x228c00b88b28003)) (q (w 0x170c03f40038002 0x14c1f083c5001e 0x10b442e400f97e2 0x165c5ae852703f2) (w 0x352008c1110162 0x284005807b0142 0x2aa005c0010066 0xbac1d480ad07b6)))) (q (q (q (w 0x4459400b8016 0x4c00788b08027 0xcdc6c982f8801f 0x5600580010402) (w 0x17d461980810a3e 0x6b40a940198016 0x22a200dc09f0072 0x17742cb8019188e)) (q (w 0x229c32488ab034a 0x2c2b780030a72 0x8a44ee4003801a 0xa41da804d0c7a) (w 0x21cc17784f70f36 0xf6c00d88950006 0x2294009800f115e 0x4c1c0889d0016))) (q (q (w 0xc01388ae8007 0x4c001870d1dc2 0x25402a4003803a 0x1843018893013e) (w 0xcc006800b0002 0x3592007c0010006 0x29ac56c820f0fce 0x1cc09b899f01ca)) (q (w 0x260c4ab89970c92 0x2c0d180610222 0x23440f4800d0002 0x40f58003001e) (w 0x40138934801f 0x4007893507da 0x3c00e8976801f 0x284c00a400f8002)))))))) (q (q (q (q (w 0x34341e6862300ae 0x194c00282010596 0x18430181110c82 0x4006800b005a) (w 0x6c416d804c800b 0x4ec03180138676 0x233c44881a309ee 0x2c03086030222)) (q (w 0x1a841e64015801a 0xbbc00886d9118e 0x21d4002864909ee 0x1843018111118a) (w 0x16006800b005a 0x1d3c6e6839301b5 0x372c25b8cc70926 0x142b7820f15b2))) (q (q (w 0x4443018343002a 0xb40308073000e 0x4001800f0036 0x3aa000c00d0016) (w 0x2b643f384b70b32 0x22ec32481a3041e 0x44968929006e 0x1c5400380610036)) (q (w 0x3c00b8003005a 0xf32000c00d0016 0xaa44b6820101b2 0x25ac4ad81110c92) (w 0x3c00b8001124e 0x6006800b0006 0x16005800d00c1 0x6dc17780090631)))) (q (q (w 0x180c09d888f00c6 0x27c01080390222 0x4a003c3810016 0x4ec447806309ee) (w 0x23340d181110c06 0xc0078381000e 0x24c400180050016 0x14184800f0702)) (q (w 0x41b780010006 0x62c0324001801e 0x4018804f00ba 0x1d001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h76 h79 h81 h96 h100 h106 h108 h120 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,(R (R u96 Z1656 96) u128 128),Z2548⟩,⟨⟨Z261,Z3905,Z261,Z261⟩,(R u21 Z1079 21),(R u101 Z1894 101),Z2770⟩,⟨⟨(R u106 Z504 106),Z4029,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1268 121),(R Z2086 u42 42),(R u121 Z3026 121)⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,(R u85 Z1493 85),(R u106 Z2366 106),Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R u106 (R u100 Z1752 100) 106),Z2604⟩,⟨⟨(R u79 Z334 79),(R Z3927 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1128,(R u101 Z1933 101),Z2806⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,(R Z1338 u122 122),(R (R Z2191 u59 59) u171 171),Z3105⟩,⟨Z788,Z1532,Z2390,Z3415⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u100 Z1800 100),Z2647⟩,⟨⟨Z404,Z3951,Z404,Z404⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2851⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,Z1389,Z2276,Z3167⟩,⟨(R u21 (R u1 Z847 1) 21),Z1571,(R u79 Z2421 79),Z3505⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u21 Z1048 21),(R (R u100 Z1868 100) u108 108),(R u120 Z2686 120)⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,(R u120 Z1221 120),(R u120 (R u100 Z2043 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z684,Z4127,Z684,Z684⟩,Z1447,Z2325,Z3231⟩,⟨Z923,(R u79 Z1595 79),(R (R Z2461 u64 64) u176 176),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,Z956,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z272 u5 5),Z3911,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z755 79),Z4151,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1507,Z2370,Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z986 u81 81),(R u106 Z1756 106),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u79 Z346 79),(R Z3933 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1132 21),(R u101 Z1938 101),(R Z2827 u56 56)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,Z1352,(R (R Z2196 u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z801 u15 15) u32 32),(R u96 Z1538 96),(R Z2406 u15 15),Z3428⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3754,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1029,Z1810,Z2662⟩,⟨⟨(R u1 Z414 1),Z3955,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1188,(R u101 Z1986 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4092,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1393,(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z896,(R (R Z1578 u15 15) u32 32),(R u79 Z2427 79),Z3521⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,(R u21 Z1053 21),(R u37 Z1874 37),(R u120 Z2691 120)⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,(R u96 Z1225 96),(R u100 Z2048 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z693 u142 142),Z4132,(R Z693 u142 142),(R Z693 u142 142)⟩,(R u21 Z1456 21),Z2339,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z927,(R u79 Z1599 79),(R Z2483 u108 108),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u101 (R u65 Z1692 65) 101),Z2586⟩,⟨⟨Z293,Z3916,Z293,Z293⟩,(R u85 Z1105 85),(R u37 Z1907 37),(R u120 Z2793 120)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u79 Z768 79),Z4157,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1519,(R u106 Z2374 106),Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,Z1785,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z374 u136 136),(R Z3938 u76 76),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1142 21),Z1957,(R u120 Z2837 120)⟩,⟨⟨Z570,Z4062,Z570,Z570⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2219 u108 108),(R u121 Z3137 121)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u96 Z1542 96),(R u79 Z2412 79),Z3475⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u100 Z1848 100),(R u120 Z2678 120)⟩,⟨⟨(R Z429 u137 137),Z3960,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 Z1213 96),(R u101 Z1998 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z651,Z4098,Z651,Z651⟩,(R u96 Z1425 96),(R Z2299 u173 173),Z3204⟩,⟨Z901,(R u96 Z1584 96),Z2437,Z3545⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z476,Z4018,Z476,Z476⟩,Z1235,(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨⟨Z703,Z4136,Z703,Z703⟩,(R Z1470 u157 157),Z2349,(R Z3261 u128 128)⟩,⟨(R Z931 u81 81),(R u96 Z1637 96),(R (R Z2487 u108 108) u128 128),Z3606⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,Z971,Z1712,(R Z2592 u122 122)⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z3922 u76 76),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2797⟩,⟨⟨(R Z534 u15 15),Z4045,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1328,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u79 Z774 79),Z4161,(R u79 Z774 79),(R u79 Z774 79)⟩,(R Z1526 u32 32),Z2383,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1796 100),Z2643⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u120 Z2841 120)⟩,⟨⟨(R (R Z589 u28 28) u140 140),Z4084,(R (R Z589 u28 28) u140 140),(R (R Z589 u28 28) u140 140)⟩,Z1375,Z2229,(R u121 Z3150 121)⟩,⟨(R u96 Z819 96),Z1546,Z2416,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,(R u100 Z1857 100),Z2682⟩,⟨⟨(R u65 Z443 65),Z3989,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 (R u96 Z1217 96) 120),Z2020,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4102,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1433 96),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨Z908,(R u96 Z1588 96),(R (R Z2456 u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3900,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z492 106),Z4025,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1248 57),Z2064,(R u121 Z2942 121)⟩,⟨⟨Z717,Z4141,Z717,Z717⟩,(R u85 Z1482 85),Z2358,Z3318⟩,⟨Z936,(R u96 Z1646 96),(R u121 Z2516 121),Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R (R u96 Z1657 96) u128 128),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z262,Z3908,Z262,Z262⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2771⟩,⟨⟨(R u106 Z505 106),Z4031,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),(R u121 Z3027 121)⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,Z1496,(R u106 Z2367 106),Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u106 (R u100 Z1753 100) 106),Z2606⟩,⟨⟨(R u79 Z335 79),(R Z3930 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1129,(R u101 Z1934 101),Z2823⟩,⟨⟨(R u79 Z555 79),Z4052,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1339 u122 122),(R (R Z2193 u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z790,Z1533,Z2394,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,(R u100 Z1801 100),Z2649⟩,⟨⟨Z405,Z3952,Z405,Z405⟩,(R u85 Z1170 85),(R u37 Z1974 37),Z2858⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4089,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1390,(R u37 Z2278 37),Z3168⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1574 u15 15) u32 32),(R u79 Z2424 79),Z3506⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R u21 Z1049 21),(R (R u100 Z1869 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R u96 Z1222 96),(R u100 Z2044 100),(R u57 Z2926 57)⟩,⟨⟨Z688,Z4128,Z688,Z688⟩,(R u21 Z1449 21),Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z924,(R u79 Z1596 79),Z2465,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,(R u37 (R u1 Z1672 1) 37),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R Z1102 u150 150),(R u101 (R Z1904 u69 69) 101),(R u120 Z2790 120)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,Z1288,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨(R u79 Z757 79),Z4152,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1510,Z2371,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R u106 Z1758 106),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),(R Z3934 u76 76),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R Z2828 u56 56)⟩,⟨⟨(R Z562 u76 76),Z4058,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1353,Z2213,(R u57 Z3118 57)⟩,⟨(R u79 Z805 79),(R u96 Z1539 96),(R Z2408 u15 15),Z3430⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3755,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1030,Z1811,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z415 1),Z3956,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1194,(R u101 Z1987 101),(R u120 Z2897 120)⟩,⟨⟨(R u79 Z645 79),Z4093,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u96 Z1421 96),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z897,(R u96 Z1580 96),(R u79 Z2428 79),Z3522⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,(R u21 Z1057 21),(R u37 Z1875 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,(R u120 (R u96 Z1226 96) 120),(R u120 (R u100 Z2049 100) 120),(R u121 Z2935 121)⟩,⟨⟨(R Z695 u142 142),Z4133,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u21 Z1458 21),Z2343,(R Z3258 u128 128)⟩,⟨Z928,(R u96 Z1633 96),(R (R Z2484 u108 108) u128 128),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u120 Z2794 120)⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z771 79),Z4158,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1520,Z2375,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R Z1787 u36 36),Z2630⟩,⟨⟨(R Z375 u136 136),(R Z3939 u76 76),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1143 21),Z1958,(R u120 Z2838 120)⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2220 u108 108),(R u121 Z3138 121)⟩,⟨(R u79 Z812 79),Z1543,Z2413,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u100 Z1850 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u65 Z434 65),Z3981,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u101 Z1999 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u79 Z656 79),Z4099,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u96 Z1427 96),(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z903,(R u96 (R u79 Z1585 79) 96),Z2439,Z3546⟩⟩,⟨⟨⟨Z173,(R Z3895 u76 76),Z173,Z173⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z481 u42 42),Z4020,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1239 57),(R u120 (R u100 Z2054 100) 120),(R u121 Z2939 121)⟩,⟨⟨Z704,Z4138,Z704,Z704⟩,(R u85 Z1475 85),(R Z2351 u42 42),(R Z3262 u128 128)⟩,⟨(R Z932 u81 81),(R u96 Z1640 96),Z2488,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,(R (R Z1734 u36 36) u42 42),(R Z2593 u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z3923 u76 76),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u37 Z1913 37),Z2798⟩,⟨⟨(R Z538 u15 15),Z4047,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1331,Z2170,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R u79 Z775 79),Z4165,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u96 Z1527 96),Z2385,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1797 100),Z2644⟩,⟨⟨Z401,Z3945,Z401,Z401⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u120 Z2842 120)⟩,⟨⟨(R (R Z590 u28 28) u140 140),Z4085,(R (R Z590 u28 28) u140 140),(R (R Z590 u28 28) u140 140)⟩,Z1384,Z2230,Z3155⟩,⟨(R u96 Z823 96),Z1551,(R u79 Z2417 79),Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R (R u100 Z1865 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z446 65),Z3990,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1218 120),Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1435,(R u101 Z2316 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z920,(R u96 (R u79 Z1589 79) 96),(R Z2457 u176 176),Z3551⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3901,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z495 106),Z4026,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1251 57),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,(R u85 Z1487 85),(R u106 Z2361 106),Z3319⟩,⟨Z941,(R u96 Z1653 96),(R Z2537 u81 81),Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,Z953,(R (R u96 Z1658 96) u128 128),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z3909,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1896 101),Z2773⟩,⟨⟨(R Z506 u76 76),Z4032,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,Z1500,(R u106 Z2368 106),Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z983 u81 81),(R u100 Z1754 100),Z2610⟩,⟨⟨Z336,(R Z3931 u76 76),Z336,Z336⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2824⟩,⟨⟨(R u79 Z556 79),Z4055,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1340 u122 122),(R (R Z2194 u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z792,Z1536,Z2399,Z3424⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3752,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,Z1808,Z2651⟩,⟨⟨Z406,Z3953,Z406,Z406⟩,Z1180,(R Z1983 u167 167),(R u120 Z2886 120)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4090,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1391,(R u37 Z2281 37),Z3178⟩,⟨Z883,(R (R Z1576 u15 15) u32 32),Z2425,Z3517⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,(R u21 Z1050 21),(R (R u100 Z1870 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z460,Z4005,Z460,Z460⟩,(R u120 (R u96 Z1223 96) 120),(R u120 Z2045 120),(R u57 Z2927 57)⟩,⟨⟨Z689,Z4130,Z689,Z689⟩,(R u21 Z1452 21),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z925,Z1597,Z2476,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R u85 Z1103 85),Z1905,(R u120 Z2791 120)⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,Z1305,(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z761 79),Z4153,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1517,(R u106 Z2372 106),Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,Z1765,(R Z2617 u179 179)⟩,⟨⟨Z366,(R Z3935 u76 76),Z366,Z366⟩,(R u21 Z1140 21),(R u101 Z1940 101),(R Z2829 u56 56)⟩,⟨⟨Z566,Z4059,Z566,Z566⟩,Z1355,(R Z2217 u108 108),Z3129⟩,⟨(R u96 (R u79 Z806 79) 96),(R u96 Z1540 96),Z2409,Z3443⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1035,Z1817,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z417 1),Z3958,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1204 u32 32) u56 56),(R u101 Z1995 101),(R u120 Z2898 120)⟩,⟨⟨(R u79 Z647 79),Z4094,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1422,(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z898,(R u96 (R u79 Z1582 79) 96),Z2429,Z3524⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1876 37),(R u100 Z2693 100)⟩,⟨⟨Z471,Z4015,Z471,Z471⟩,(R u120 Z1227 120),(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨⟨Z701,Z4134,Z701,Z701⟩,(R u21 Z1461 21),Z2344,(R Z3259 u128 128)⟩,⟨Z929,(R u96 Z1634 96),(R Z2485 u128 128),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122)⟩,⟨⟨(R Z298 u69 69),(R Z3918 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1909 37),(R u120 Z2795 120)⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3052⟩,⟨⟨(R u79 Z772 79),Z4159,(R u79 Z772 79),(R u79 Z772 79)⟩,(R Z1521 u32 32),Z2379,Z3376⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R Z1788 u36 36),Z2641⟩,⟨⟨(R Z376 u136 136),Z3941,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4064,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2221 u108 108),(R u121 Z3143 121)⟩,⟨(R u96 (R u79 Z813 79) 96),Z1544,Z2414,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u100 Z1851 100),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3983,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),Z2009,(R u120 Z2908 120)⟩,⟨⟨(R u79 Z657 79),Z4100,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1429,(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z904,(R u96 Z1586 96),Z2444,Z3547⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3896,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1066 85),(R u37 Z1882 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z484 u42 42),Z4021,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u57 Z1242 57),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨Z705,Z4139,Z705,Z705⟩,(R u85 Z1478 85),(R Z2354 u42 42),Z3263⟩,⟨(R Z933 u81 81),(R u96 Z1643 96),(R u57 Z2490 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,Z979,(R u106 (R u100 Z1749 100) 106),Z2594⟩,⟨⟨(R u79 Z331 79),(R Z3924 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1111 85),(R u37 Z1914 37),Z2799⟩,⟨⟨(R u79 Z550 79),Z4048,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1336 u122 122),Z2181,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u79 Z776 79),Z4166,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u96 Z1529 96),Z2387,Z3412⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1798 100),Z2645⟩,⟨⟨Z402,Z3947,Z402,Z402⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2849⟩,⟨⟨(R (R Z591 u28 28) u140 140),Z4086,(R (R Z591 u28 28) u140 140),(R (R Z591 u28 28) u140 140)⟩,Z1387,Z2233,Z3158⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R u79 Z2418 79),Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1045 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z449 65),Z3997,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1219 96),(R (R Z2034 u36 36) u56 56),(R u57 Z2923 57)⟩,⟨⟨Z674,Z4125,Z674,Z674⟩,(R u96 Z1438 96),(R u101 Z2317 101),Z3211⟩,⟨Z921,(R u79 Z1591 79),(R (R Z2458 u64 64) u176 176),Z3553⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3902,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,Z1256,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨Z719,Z4143,Z719,Z719⟩,(R u85 Z1488 85),(R u106 Z2362 106),Z3321⟩,⟨Z943,(R (R u96 Z1654 96) u128 128),Z2541,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,Z954,Z1659,(R Z2564 u178 178)⟩,⟨⟨(R Z271 u5 5),Z3910,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R u121 Z1277 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z3029 121)⟩,⟨⟨(R u79 Z754 79),Z4149,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1506,Z2369,Z3327⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3692,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z985 u81 81),(R u106 Z1755 106),Z2613⟩,⟨⟨(R u79 Z343 79),(R Z3932 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2825⟩,⟨⟨(R u79 Z557 79),Z4056,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1341,(R (R Z2195 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z795,(R u96 Z1537 96),(R Z2404 u15 15),Z3427⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3753,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1028,Z1809,Z2656⟩,⟨⟨(R u1 Z408 1),Z3954,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z1985 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4091,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1392,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z894,(R (R Z1577 u15 15) u32 32),(R u79 Z2426 79),Z3519⟩⟩,⟨⟨⟨Z147,Z3824,Z147,Z147⟩,(R u21 Z1052 21),(R u37 Z1873 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z462,Z4006,Z462,Z462⟩,(R u120 Z1224 120),(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨⟨(R Z692 u142 142),Z4131,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u21 Z1455 21),Z2333,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z926,(R u79 Z1598 79),(R (R Z2482 u108 108) u128 128),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u37 (R u1 Z1678 1) 37),Z2583⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2161 106),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z763 79),Z4156,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1518,(R u106 Z2373 106),Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,Z1782,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z369,(R Z3937 u76 76),Z369,Z369⟩,(R u21 Z1141 21),(R u101 Z1941 101),(R Z2830 u56 56)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1358,(R Z2218 u108 108),(R u121 Z3132 121)⟩,⟨(R u79 Z807 79),(R u96 Z1541 96),Z2411,Z3445⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R u100 Z1847 100),Z2677⟩,⟨⟨(R u1 Z421 1),Z3959,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1206 u32 32) u56 56),(R u101 Z1996 101),(R u120 Z2901 120)⟩,⟨⟨(R u79 Z648 79),Z4097,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1424,(R u37 Z2291 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z899,(R u96 Z1583 96),Z2435,Z3525⟩⟩,⟨⟨⟨Z158,Z3867,Z158,Z158⟩,(R u85 Z1060 85),(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R u120 (R u96 Z1228 96) 120),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,(R u21 Z1462 21),Z2345,(R Z3260 u128 128)⟩,⟨(R Z930 u81 81),(R u96 Z1635 96),(R (R Z2486 u108 108) u128 128),Z3604⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3663,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z970,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z3920 u76 76),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1108 85),(R u37 Z1910 37),Z2796⟩,⟨⟨(R Z533 u15 15),Z4044,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1326,(R (R u106 Z2168 106) u122 122),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R u79 Z773 79),Z4160,(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1524 u32 32),Z2382,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1010 u28 28) u148 148),(R Z1789 u36 36),Z2642⟩,⟨⟨(R Z378 u136 136),Z3943,(R Z378 u136 136),(R Z378 u136 136)⟩,(R Z1154 u151 151),(R u37 Z1960 37),(R u120 Z2840 120)⟩,⟨⟨(R (R Z588 u28 28) u140 140),Z4083,(R (R Z588 u28 28) u140 140),(R (R Z588 u28 28) u140 140)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,(R u121 Z3144 121)⟩,⟨(R u96 Z817 96),Z1545,(R u79 Z2415 79),Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u100 Z1856 100),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z440 65),Z3985,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1216 96),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u79 Z660 79),Z4101,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u96 Z1431 96),(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨Z906,(R u96 (R u79 Z1587 79) 96),Z2450,Z3548⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3898,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,(R u57 Z1245 57),(R u120 (R u100 Z2056 100) 120),(R u121 Z2941 121)⟩,⟨⟨Z714,Z4140,Z714,Z714⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3317⟩,⟨(R Z934 u81 81),(R u96 Z1644 96),Z2511,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,Z980,(R u100 Z1750 100),Z2600⟩,⟨⟨Z333,(R Z3926 u76 76),Z333,Z333⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2804⟩,⟨⟨(R u79 Z551 79),Z4049,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1337 u122 122),Z2188,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R u96 Z1530 96),Z2388,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1799 100),Z2646⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,(R u85 Z1167 85),(R u37 Z1971 37),Z2850⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,Z1388,Z2242,Z3166⟩,⟨(R u21 (R u1 Z842 1) 21),Z1566,Z2420,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u100 Z1867 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z450 65),Z3999,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1220,(R u100 Z2042 100),(R u57 Z2924 57)⟩,⟨⟨Z683,Z4126,Z683,Z683⟩,(R Z1444 u76 76),(R u101 Z2320 101),Z3227⟩,⟨Z922,Z1592,(R (R Z2460 u64 64) u176 176),Z3555⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3904,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1078 21),(R u101 Z1892 101),Z2753⟩,⟨⟨(R u106 Z503 106),Z4028,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1265 121),(R u57 Z2083 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,(R u85 Z1490 85),Z2365,Z3322⟩,⟨Z944,(R (R u96 Z1655 96) u128 128),Z2547,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
